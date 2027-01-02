//! Minimal deterministic proposition text rendering and safe bounded Lean
//! name rendering for statement-comparison diagnostics and downstream check
//! records.
//!
//! Name safety escaping matches `con-ron`'s `display_unsafe_char` set so raw
//! control, format, and Bidi override characters never leak into rendered names
//! or propositions. Rendered proposition text is strictly for human display and
//! may be truncated at [`MAX_RENDERED_PROPOSITION_CHARS`]; structural statement
//! equality is decided solely by [`crate::compare`].

use std::fmt::Write as _;

use crate::canon::{self, CanonError};
use crate::export::{
    DeclRecord, ExprId, ExprNode, LevelId, LevelNode, NameComponent, NameId, ParsedExport,
};
use crate::sha256::Digest;

/// Maximum Unicode scalar values written before appending the omission suffix
/// when rendering a Lean constant name.
pub const MAX_RENDERED_NAME_CHARS: usize = 512;

/// Maximum Unicode scalar values written before stopping expansion and
/// appending the truncation suffix when rendering a proposition type.
pub const MAX_RENDERED_PROPOSITION_CHARS: usize = 4096;

const MAX_BINDER_NAME_CHARS: usize = 64;

define_unit_enum! {
    "Machine-readable reason standalone proposition rendering failed.",
    RenderErrorKind {
        MissingTarget => "target declaration not found in export",
        DuplicateLevelParam => "declaration has duplicate universe level parameter",
        UndeclaredLevelParam => "declaration references undeclared universe level parameter",
    }
}

define_error!(
    "Error returned when rendering a target proposition fails closed.",
    RenderError,
    RenderErrorKind
);

/// Bounded rendered text together with explicit truncation metadata.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BoundedText {
    text: String,
    truncated: bool,
    omitted_chars: usize,
}

impl BoundedText {
    pub fn as_str(&self) -> &str {
        &self.text
    }
    pub fn is_truncated(&self) -> bool {
        self.truncated
    }
    /// Number of omitted input characters when [`Self::is_truncated`] is `true`
    /// for exact-count renderings (such as bounded name rendering).
    ///
    /// Note two intentional boundaries:
    /// - Proposition rendering stops expansion immediately at its cap and
    ///   reports `0` here even when [`Self::is_truncated`] is `true`.
    /// - For a quoted name segment whose opening guillemet plus body fills
    ///   `cap` characters so only the closing guillemet (which carries 0 raw
    ///   input characters) does not fit (e.g. a 511-char quoted constant name
    ///   or a 63-char quoted binder name), `omitted_chars()` is `0` and the
    ///   rendered suffix is `\u{2026}[0 more characters]`, matching `con-ron`'s
    ///   `display_acc_component` accounting.
    ///
    /// Callers must always check [`Self::is_truncated`] to detect truncation.
    pub fn omitted_chars(&self) -> usize {
        self.omitted_chars
    }
    pub(crate) fn from_parts(text: String, truncated: bool, omitted_chars: usize) -> Self {
        Self {
            text,
            truncated,
            omitted_chars,
        }
    }
}

/// Minimal deterministic human-display rendering of a target proposition
/// together with its canonical `krino.canon/0` target-type digest.
///
/// [`RenderedProposition::target_type_digest`] covers only the target's
/// `levelParams` arity and canonical type expression (not depended-on
/// definitions) under a dedicated `krino.canon/0` domain tag; downstream policy
/// must never treat it alone as a standalone statement identity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RenderedProposition {
    target: BoundedText,
    text: BoundedText,
    target_type_digest: Digest,
}

impl RenderedProposition {
    pub fn target(&self) -> &BoundedText {
        &self.target
    }
    pub fn text(&self) -> &BoundedText {
        &self.text
    }
    pub fn target_type_digest(&self) -> Digest {
        self.target_type_digest
    }
}

/// Returns `true` iff `ch` belongs to the `con-ron` `display_unsafe_char` set.
pub fn is_display_unsafe_char(ch: char) -> bool {
    matches!(
        ch as u32,
        0x0000..=0x001F | 0x007F..=0x00A0 | 0x00AD | 0x0600..=0x0605 | 0x061C | 0x06DD
            | 0x070F | 0x0890..=0x0891 | 0x08E2 | 0x1680 | 0x180E | 0x2000..=0x200F
            | 0x2028..=0x202F | 0x205F..=0x2064 | 0x2066..=0x206F | 0x3000 | 0xFEFF
            | 0xFFF9..=0xFFFB | 0x110BD | 0x110CD | 0x13430..=0x1343F | 0x1BCA0..=0x1BCA3
            | 0x1D173..=0x1D17A | 0xE0001 | 0xE0020..=0xE007F
    )
}

fn is_display_letter_like(v: u32) -> bool {
    matches!(v, 0x03B1..=0x03C9 if v != 0x03BB)
        || matches!(v, 0x0391..=0x03A9 if v != 0x03A0 && v != 0x03A3)
        || matches!(
            v,
            0x03CA..=0x03FB
                | 0x1F00..=0x1FFE
                | 0x2100..=0x214F
                | 0x1D49C..=0x1D59F
                | 0x0100..=0x017F
        )
        || matches!(v, 0x00C0..=0x00FF if v != 0x00D7 && v != 0x00F7)
}

fn is_display_subscript_alnum(v: u32) -> bool {
    matches!(v, 0x2080..=0x2089 | 0x2090..=0x209C | 0x1D62..=0x1D6A | 0x2C7C)
}

fn is_display_id_first(ch: char) -> bool {
    ch.is_ascii_alphabetic() || ch == '_' || is_display_letter_like(ch as u32)
}

fn is_display_id_rest(ch: char) -> bool {
    let v = ch as u32;
    ch.is_ascii_alphanumeric()
        || matches!(ch, '_' | '\'' | '!' | '?')
        || is_display_letter_like(v)
        || is_display_subscript_alnum(v)
}

/// Returns `true` iff a string segment follows Lean 4.37.1's `isIdFirst` /
/// `isIdRest` (`Init/Meta/Defs.lean`) identifier ranges and can be printed
/// unquoted without colliding with numeric segments, `.` separators, `#`
/// binder tags, invisible fillers, non-Lean scripts, or guillemet quotes.
pub fn is_display_id_shaped(seg: &str) -> bool {
    let mut chars = seg.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    is_display_id_first(first) && chars.all(is_display_id_rest)
}

struct BoundedWriter {
    buf: String,
    cap: usize,
    written: usize,
    omitted: usize,
    full: bool,
    stop_at_cap: bool,
}

impl BoundedWriter {
    fn new(cap: usize, stop_at_cap: bool) -> Self {
        Self {
            buf: String::with_capacity(cap.min(256)),
            cap,
            written: 0,
            omitted: 0,
            full: false,
            stop_at_cap,
        }
    }
    fn is_stopped(&self) -> bool {
        self.stop_at_cap && self.full
    }
    fn push_piece(&mut self, piece: &str, raw: usize) {
        let n = piece.chars().count();
        if self.full || self.written.saturating_add(n) > self.cap {
            self.full = true;
            self.omitted = self.omitted.saturating_add(raw);
        } else {
            self.buf.push_str(piece);
            self.written += n;
        }
    }
    fn push_char(&mut self, ch: char) {
        let mut tmp = [0u8; 4];
        self.push_piece(ch.encode_utf8(&mut tmp), 1);
    }
    fn push_str(&mut self, s: &str) {
        for ch in s.chars() {
            self.push_char(ch);
            if self.is_stopped() {
                break;
            }
        }
    }
    fn finish(mut self, exact_count: bool) -> BoundedText {
        let truncated = self.full;
        let omitted_chars = if !truncated {
            0
        } else if exact_count {
            let _ = write!(self.buf, "\u{2026}[{} more characters]", self.omitted);
            self.omitted
        } else {
            self.buf.push_str("\u{2026}[truncated]");
            0
        };
        BoundedText {
            text: self.buf,
            truncated,
            omitted_chars,
        }
    }
}

fn write_escaped_quoted(w: &mut BoundedWriter, s: &str, open: char, close: char) {
    let mut obuf = [0u8; 4];
    let mut cbuf = [0u8; 4];
    w.push_piece(open.encode_utf8(&mut obuf), 0);
    for ch in s.chars() {
        if w.is_stopped() {
            return;
        }
        if ch == '\\' {
            w.push_piece("\\\\", 1);
        } else if ch == close || is_display_unsafe_char(ch) {
            w.push_piece(&format!("\\u{{{:04X}}}", ch as u32), 1);
        } else {
            w.push_char(ch);
        }
    }
    w.push_piece(close.encode_utf8(&mut cbuf), 0);
}

/// Renders an untrusted diagnostic string safely within `max_chars`, escaping
/// every `is_display_unsafe_char` atomically as `\u{XXXX}` so diagnostic errors
/// never leak unbounded or raw control text.
pub(crate) fn truncate_diagnostic_text(s: &str, max_chars: usize) -> BoundedText {
    let mut w = BoundedWriter::new(max_chars, false);
    for ch in s.chars() {
        if is_display_unsafe_char(ch) {
            w.push_piece(&format!("\\u{{{:04X}}}", ch as u32), 1);
        } else {
            w.push_char(ch);
        }
    }
    w.finish(true)
}

fn is_reserved_render_keyword(seg: &str) -> bool {
    matches!(
        seg,
        "Prop" | "Type" | "Sort" | "fun" | "forall" | "let" | "in" | "proj"
    )
}

fn write_name_components_mode(
    w: &mut BoundedWriter,
    comps: &[NameComponent<'_>],
    embed_disambig: bool,
) {
    if comps.is_empty() {
        return w.push_str("[anonymous]");
    }
    let single = comps.len() == 1;
    for (i, &c) in comps.iter().enumerate() {
        if w.is_stopped() {
            return;
        }
        if i > 0 {
            w.push_char('.');
        }
        match c {
            NameComponent::Str(s)
                if is_display_id_shaped(s)
                    && !(embed_disambig && single && is_reserved_render_keyword(s)) =>
            {
                w.push_str(s);
            }
            NameComponent::Str(s) => write_escaped_quoted(w, s, '\u{00AB}', '\u{00BB}'),
            NameComponent::Num(n) => {
                if embed_disambig && i == 0 {
                    w.push_str("[anonymous].");
                }
                w.push_str(&n.to_string());
            }
        }
    }
}

fn write_name_components(w: &mut BoundedWriter, comps: &[NameComponent<'_>]) {
    write_name_components_mode(w, comps, true);
}

/// Renders a hierarchical Lean name safely with a character cap of `max_chars`
/// (appending `\u{2026}[N more characters]` when truncated).
pub fn render_name_components_bounded(
    comps: &[NameComponent<'_>],
    max_chars: usize,
) -> BoundedText {
    let mut w = BoundedWriter::new(max_chars, false);
    write_name_components_mode(&mut w, comps, true);
    w.finish(true)
}

/// Renders a [`NameId`] inside `export` safely using [`MAX_RENDERED_NAME_CHARS`].
pub fn render_name_bounded(export: &ParsedExport, id: NameId) -> BoundedText {
    render_name_components_bounded(&export.name_components(id), MAX_RENDERED_NAME_CHARS)
}

/// Renders a hierarchical Lean name using `con-ron`'s standalone name format
/// (matching `render_name_components_bounded` except without quoting the eight
/// proposition keywords and without prefixing root numeric components with
/// `[anonymous].`).
pub fn render_name_con_ron_components_bounded(
    comps: &[NameComponent<'_>],
    max_chars: usize,
) -> BoundedText {
    let mut w = BoundedWriter::new(max_chars, false);
    write_name_components_mode(&mut w, comps, false);
    w.finish(true)
}

/// Renders a [`NameId`] inside `export` in `con-ron`'s standalone name format
/// using [`MAX_RENDERED_NAME_CHARS`].
pub fn render_name_con_ron_bounded(export: &ParsedExport, id: NameId) -> BoundedText {
    render_name_con_ron_components_bounded(&export.name_components(id), MAX_RENDERED_NAME_CHARS)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum OwnedNameComponent {
    Str(String),
    Num(u64),
}

fn parse_quoted_segment(rem: &str) -> Option<(String, &str)> {
    let mut s = rem.strip_prefix('\u{00AB}')?;
    let mut out = String::new();
    while let Some(ch) = s.chars().next() {
        s = &s[ch.len_utf8()..];
        if ch == '\u{00BB}' {
            return Some((out, s));
        }
        if ch != '\\' {
            out.push(ch);
            continue;
        }
        if let Some(rest) = s.strip_prefix('\\') {
            out.push('\\');
            s = rest;
        } else if let Some((hex, rest)) = s.strip_prefix("u{").and_then(|r| r.split_once('}')) {
            if !(4..=6).contains(&hex.len()) || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                return None;
            }
            out.push(char::from_u32(u32::from_str_radix(hex, 16).ok()?)?);
            s = rest;
        } else {
            return None;
        }
    }
    None
}

/// Inverts an untruncated [`render_name_components_bounded`] string back into
/// its exact [`OwnedNameComponent`] sequence, rejecting non-canonical syntax.
pub(crate) fn parse_rendered_display_name(text: &str) -> Option<Vec<OwnedNameComponent>> {
    if text == "[anonymous]" {
        return Some(Vec::new());
    }
    let (anon_prefix, mut rem) = match text.strip_prefix("[anonymous].") {
        Some(rest) => (true, rest),
        None => (false, text),
    };
    let mut comps = Vec::new();
    loop {
        if rem.is_empty() {
            return None;
        }
        if rem.starts_with('\u{00AB}') {
            let (seg, rest) = parse_quoted_segment(rem)?;
            comps.push(OwnedNameComponent::Str(seg));
            rem = rest;
        } else {
            let (seg, rest) = rem
                .split_once('.')
                .map_or((rem, ""), |(h, _)| (h, &rem[h.len()..]));
            if seg.is_empty() {
                return None;
            }
            comps.push(if crate::json::is_nat_decimal(seg) {
                OwnedNameComponent::Num(seg.parse::<u64>().ok()?)
            } else {
                OwnedNameComponent::Str(seg.to_string())
            });
            rem = rest;
        }
        let Some(rest) = rem.strip_prefix('.') else {
            break;
        };
        rem = rest;
    }
    if matches!(comps.first(), Some(OwnedNameComponent::Num(_))) != anon_prefix {
        return None;
    }
    let borrowed: Vec<NameComponent<'_>> = comps
        .iter()
        .map(|c| match c {
            OwnedNameComponent::Str(s) => NameComponent::Str(s.as_str()),
            OwnedNameComponent::Num(n) => NameComponent::Num(*n),
        })
        .collect();
    let rerendered = render_name_components_bounded(&borrowed, MAX_RENDERED_NAME_CHARS);
    (!rerendered.is_truncated() && rerendered.as_str() == text).then_some(comps)
}

fn write_level(w: &mut BoundedWriter, export: &ParsedExport, root: LevelId) {
    enum Step {
        Level(LevelId),
        Str(std::borrow::Cow<'static, str>),
    }
    let mut stack = vec![Step::Level(root)];
    while let Some(step) = stack.pop() {
        if w.is_stopped() {
            return;
        }
        match step {
            Step::Str(s) => w.push_str(&s),
            Step::Level(mut lid) => {
                let mut succs = 0u64;
                while let LevelNode::Succ(inner) = export.level(lid) {
                    succs = succs.saturating_add(1);
                    lid = inner;
                }
                match export.level(lid) {
                    LevelNode::Zero => w.push_str(&succs.to_string()),
                    LevelNode::Param(p) => {
                        if succs > 0 {
                            w.push_char('(');
                        }
                        write_name_components(w, &export.name_components(p));
                        if succs > 0 {
                            w.push_str(&format!(" + {succs})"));
                        }
                    }
                    LevelNode::Max(a, b) | LevelNode::Imax(a, b) => {
                        let op = if matches!(export.level(lid), LevelNode::Max(..)) {
                            "max("
                        } else {
                            "imax("
                        };
                        let close = if succs > 0 {
                            w.push_char('(');
                            format!(") + {succs})").into()
                        } else {
                            ")".into()
                        };
                        stack.extend([
                            Step::Str(close),
                            Step::Level(b),
                            Step::Str(", ".into()),
                            Step::Level(a),
                        ]);
                        w.push_str(op);
                    }
                    LevelNode::Succ(_) => unreachable!("drained above"),
                }
            }
        }
    }
}

fn format_binder_tag(export: &ParsedExport, name: NameId, depth: usize) -> String {
    let safe = render_name_components_bounded(&export.name_components(name), MAX_BINDER_NAME_CHARS);
    // Append `#<depth>` outside guillemets so every binder is unique across
    // shadowing levels and syntactically disjoint from every constant name.
    format!("{}#{depth}", safe.as_str())
}

fn render_expr_bounded(export: &ParsedExport, root: ExprId, cap: usize) -> BoundedText {
    use std::borrow::Cow;
    enum Step {
        Expr(ExprId),
        Str(Cow<'static, str>),
        Push(String),
        Pop,
    }
    let (mut w, mut binders, mut stack) = (
        BoundedWriter::new(cap, true),
        Vec::<String>::new(),
        vec![Step::Expr(root)],
    );
    while let Some(step) = stack.pop() {
        if w.is_stopped() {
            break;
        }
        match step {
            Step::Str(s) => w.push_str(&s),
            Step::Push(tag) => binders.push(tag),
            Step::Pop => {
                let _ = binders.pop();
            }
            Step::Expr(eid) => match export.expr(eid) {
                ExprNode::BVar(idx) => {
                    if let Ok(i) = usize::try_from(idx)
                        && i < binders.len()
                    {
                        w.push_str(&binders[binders.len() - 1 - i]);
                    } else {
                        w.push_str(&format!("bvar#free({idx})"));
                    }
                }
                ExprNode::Sort(lid) => match export.level(lid) {
                    LevelNode::Zero => w.push_str("Prop"),
                    LevelNode::Succ(in_l) if matches!(export.level(in_l), LevelNode::Zero) => {
                        w.push_str("Type")
                    }
                    _ => {
                        w.push_str("Sort ");
                        write_level(&mut w, export, lid);
                    }
                },
                ExprNode::Const { name, levels } => {
                    write_name_components(&mut w, &export.name_components(name));
                    let ls = export.const_levels(levels);
                    if !ls.is_empty() && !w.is_stopped() {
                        w.push_str(".{");
                        for (i, &lid) in ls.iter().enumerate() {
                            if i > 0 {
                                w.push_str(", ");
                            }
                            write_level(&mut w, export, lid);
                            if w.is_stopped() {
                                break;
                            }
                        }
                        w.push_char('}');
                    }
                }
                ExprNode::App { func, arg } => {
                    w.push_char('(');
                    stack.extend([
                        Step::Str(")".into()),
                        Step::Expr(arg),
                        Step::Str(" ".into()),
                        Step::Expr(func),
                    ]);
                }
                ExprNode::Lam { name, ty, body, .. } | ExprNode::ForallE { name, ty, body, .. } => {
                    let lam = matches!(export.expr(eid), ExprNode::Lam { .. });
                    let tag = format_binder_tag(export, name, binders.len());
                    w.push_str(if lam { "(fun (" } else { "(forall (" });
                    w.push_str(&tag);
                    w.push_str(" : ");
                    let sep = if lam { ") => " } else { "), " };
                    stack.extend([
                        Step::Str(")".into()),
                        Step::Pop,
                        Step::Expr(body),
                        Step::Push(tag),
                        Step::Str(sep.into()),
                        Step::Expr(ty),
                    ]);
                }
                ExprNode::LetE {
                    name,
                    ty,
                    value,
                    body,
                    ..
                } => {
                    let tag = format_binder_tag(export, name, binders.len());
                    w.push_str(&format!("(let {tag} : "));
                    stack.extend([
                        Step::Str(")".into()),
                        Step::Pop,
                        Step::Expr(body),
                        Step::Push(tag),
                        Step::Str(" in ".into()),
                        Step::Expr(value),
                        Step::Str(" := ".into()),
                        Step::Expr(ty),
                    ]);
                }
                ExprNode::Proj {
                    type_name,
                    idx,
                    struct_expr,
                } => {
                    w.push_str("proj(");
                    write_name_components(&mut w, &export.name_components(type_name));
                    stack.extend([
                        Step::Str(")".into()),
                        Step::Expr(struct_expr),
                        Step::Str(format!(", {idx}, ").into()),
                    ]);
                }
                ExprNode::NatVal(lit) => w.push_str(export.nat_val(lit)),
                ExprNode::StrVal(lit) => {
                    write_escaped_quoted(&mut w, export.str_val(lit), '"', '"')
                }
            },
        }
    }
    w.finish(false)
}

pub(crate) fn render_decl_proposition(
    export: &ParsedExport,
    decl: &DeclRecord,
) -> Result<RenderedProposition, CanonError> {
    Ok(RenderedProposition {
        target: render_name_bounded(export, decl.name()),
        text: render_expr_bounded(export, decl.ty(), MAX_RENDERED_PROPOSITION_CHARS),
        target_type_digest: canon::canonical_target_type_digest(export, decl)?,
    })
}

/// Renders a declared target's minimal proposition text and `krino.canon/0`
/// target-type digest from a retained [`ParsedExport`].
pub fn render_target_proposition(
    export: &ParsedExport,
    target: NameId,
) -> Result<RenderedProposition, RenderError> {
    use {CanonError as C, RenderErrorKind as E};
    let Some(decl) = export.decl(target) else {
        return Err(RenderError::new(
            E::MissingTarget,
            format!(
                "target {} undeclared",
                render_name_bounded(export, target).as_str()
            ),
        ));
    };
    render_decl_proposition(export, decl).map_err(|e| match e {
        C::DuplicateLevelParam { decl, param } => RenderError::new(
            E::DuplicateLevelParam,
            format!(
                "duplicate level param {} on {}",
                render_name_bounded(export, param).as_str(),
                render_name_bounded(export, decl).as_str()
            ),
        ),
        C::UndeclaredLevelParam { decl, param } => RenderError::new(
            E::UndeclaredLevelParam,
            format!(
                "undeclared level param {} in {}",
                render_name_bounded(export, param).as_str(),
                render_name_bounded(export, decl).as_str()
            ),
        ),
        C::UndeclaredConstant { .. } | C::MissingImplicitLiteralDep { .. } => unreachable!(),
    })
}
