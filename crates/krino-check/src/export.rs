//! Streaming validator for Lean export format 3.1.0 body records and
//! declaration dependency closure.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::error::Error;
use std::fmt;
use std::io::{self, BufRead, Read};

use crate::header::{self, ALL_REJECTION_KINDS, HeaderErrorKind, LineError};
use crate::json::{self, JsonErrorKind, JsonObj, JsonValue};
use crate::sha256::{Digest, Sha256};
use crate::whitelist::ExportHeader;

/// Maximum permitted JSON nesting depth for export body records.
pub const MAX_BODY_NESTING_DEPTH: usize = 32;
/// Default maximum byte length of a single export body line (16 MiB).
pub const DEFAULT_MAX_LINE_BYTES: usize = 16 * 1024 * 1024;
/// Default maximum total byte length of an export stream (256 MiB).
pub const DEFAULT_MAX_TOTAL_BYTES: u64 = 256 * 1024 * 1024;

/// Byte-size limits enforced while streaming an export.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExportLimits {
    pub max_line_bytes: usize,
    pub max_total_bytes: u64,
}

impl Default for ExportLimits {
    fn default() -> Self {
        Self {
            max_line_bytes: DEFAULT_MAX_LINE_BYTES,
            max_total_bytes: DEFAULT_MAX_TOTAL_BYTES,
        }
    }
}

/// Summary produced when an export stream passes header, body, and closure checks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedExport {
    pub header: ExportHeader,
    pub bytes: u64,
    pub lines: u64,
    pub sha256: Digest,
    pub declaration_count: u64,
    pub name_count: u64,
    pub level_count: u64,
    pub expr_count: u64,
}

macro_rules! define_export_error_kinds {
    ( $( $v:ident => $l:literal, )+ ) => {
        /// Machine-readable reason an export stream was rejected.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum ExportErrorKind { $( $v, )+ InvalidHeader(HeaderErrorKind) }
        impl fmt::Display for ExportErrorKind {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                match self {
                    $( Self::$v => f.write_str($l), )+
                    Self::InvalidHeader(k) => write!(f, "invalid export header ({k})"),
                }
            }
        }
        const UNIT_KINDS: &[ExportErrorKind] = &[ $( ExportErrorKind::$v, )+ ];
    };
}

define_export_error_kinds! {
    IoError => "io error",
    EmptyTargets => "empty target list",
    InvalidTarget => "invalid target constant name",
    DuplicateTarget => "duplicate target constant name",
    TotalSizeExceeded => "export total byte limit exceeded",
    LineTooLong => "export body line too long",
    MissingNewline => "missing trailing newline",
    CarriageReturn => "carriage return in export body line",
    InvalidUtf8 => "invalid UTF-8 in export body line",
    EmptyLine => "blank export body line",
    MalformedJson => "malformed JSON in export body",
    InvalidEscape => "invalid JSON string escape in export body",
    LoneSurrogate => "unpaired UTF-16 surrogate in export body",
    NestingTooDeep => "JSON nesting depth exceeded in export body",
    TrailingContent => "trailing content after JSON record",
    NotAnObject => "export body record is not a JSON object",
    DuplicateKey => "duplicate JSON object key in export body",
    UnexpectedMeta => "meta header record after line 1",
    UnknownRecordKind => "unknown export record kind",
    InvalidSchema => "export record violates format 3.1.0 schema",
    DuplicateIndex => "duplicate table index",
    NonSequentialIndex => "non-sequential table index",
    DanglingIndex => "dangling table index reference",
    UnsupportedMData => "unsupported mdata expression record",
    UnsafeDeclaration => "unsafe or partial declaration is forbidden",
    DuplicateDeclaration => "duplicate constant declaration",
    UndeclaredConstant => "reference to undeclared constant",
    EmptyExport => "export contains no declarations",
    MissingTarget => "requested target constant was not declared",
}

use ExportErrorKind as E;

const ALL_KINDS_ARR: [ExportErrorKind; UNIT_KINDS.len() + ALL_REJECTION_KINDS.len()] = {
    let mut arr = [E::IoError; UNIT_KINDS.len() + ALL_REJECTION_KINDS.len()];
    let mut i = 0;
    while i < arr.len() {
        arr[i] = if i < UNIT_KINDS.len() {
            UNIT_KINDS[i]
        } else {
            E::InvalidHeader(ALL_REJECTION_KINDS[i - UNIT_KINDS.len()])
        };
        i += 1;
    }
    arr
};

/// Every export validation rejection kind, including all header rejection kinds.
pub const ALL_EXPORT_ERROR_KINDS: &[ExportErrorKind] = &ALL_KINDS_ARR;

/// Error returned when streaming export validation fails.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportError {
    kind: ExportErrorKind,
    line: Option<u64>,
    message: String,
}

impl ExportError {
    pub fn kind(&self) -> ExportErrorKind {
        self.kind
    }
    pub fn line(&self) -> Option<u64> {
        self.line
    }
    pub fn message(&self) -> &str {
        &self.message
    }
}
impl fmt::Display for ExportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.line {
            Some(l) => write!(f, "{} at line {l}: {}", self.kind, self.message),
            None => write!(f, "{}: {}", self.kind, self.message),
        }
    }
}
impl Error for ExportError {}

fn eerr(kind: E, line: Option<u64>, msg: impl Into<String>) -> ExportError {
    ExportError {
        kind,
        line,
        message: msg.into(),
    }
}
fn lerr(l: u64, k: E) -> ExportError {
    eerr(k, Some(l), k.to_string())
}
fn lmsg(l: u64, k: E, msg: impl Into<String>) -> ExportError {
    eerr(k, Some(l), msg)
}
fn req(ok: bool, k: E, msg: impl Into<String>) -> Result<(), ExportError> {
    ok.then_some(()).ok_or_else(|| eerr(k, None, msg))
}

/// Returns `true` if `target` is a non-empty dotted Lean constant name with no
/// empty segments or control characters.
pub fn is_valid_target_name(target: &str) -> bool {
    !target.is_empty()
        && !target.chars().any(char::is_control)
        && target.split('.').all(|seg| !seg.is_empty())
}

/// Validates a format 3.1.0 export stream while hashing every consumed byte
/// and enforcing declaration dependency closure for `targets`.
pub fn validate_export_stream<R: BufRead>(
    reader: &mut R,
    targets: &[&str],
    limits: ExportLimits,
) -> Result<ValidatedExport, ExportError> {
    req(!targets.is_empty(), E::EmptyTargets, "targets is empty")?;
    let mut seen = HashSet::with_capacity(targets.len());
    for &t in targets {
        let msg = || format!("target {t:?}");
        req(is_valid_target_name(t), E::InvalidTarget, msg())?;
        req(seen.insert(t), E::DuplicateTarget, msg())?;
    }

    let mut ctr = CountingReader {
        inner: reader,
        hasher: Sha256::new(),
        bytes: 0,
        max: limits.max_total_bytes,
        exceeded: false,
        io_failed: false,
    };
    let header = match header::read_and_verify_header(&mut ctr) {
        Ok(h) => h,
        Err(_) if ctr.exceeded => return Err(lerr(1, E::TotalSizeExceeded)),
        Err(e) => return Err(eerr(E::InvalidHeader(e.kind()), Some(1), e.message())),
    };

    let mut st = State {
        line: 1,
        canon: vec![0],
        next_il: 1,
        ..State::default()
    };
    let mut buf = Vec::with_capacity(limits.max_line_bytes.min(4096));
    let mut line_no: u64 = 1;
    while header::read_bounded_line(&mut ctr, limits.max_line_bytes, &mut buf).map_err(
        |e| match e {
            LineError::TooLong => lerr(line_no + 1, E::LineTooLong),
            LineError::MissingNewline => lerr(line_no + 1, E::MissingNewline),
            LineError::Io(_) if ctr.exceeded => lerr(line_no + 1, E::TotalSizeExceeded),
            LineError::Io(io) => eerr(E::IoError, Some(line_no + 1), io.to_string()),
        },
    )? {
        line_no += 1;
        st.line = line_no;
        st.process_line(&buf)?;
    }

    req(!ctr.io_failed, E::IoError, "buffer failed during consume")?;
    req(st.decls > 0, E::EmptyExport, "zero declarations")?;
    for &t in targets {
        let ok = st.is_target_declared(t);
        req(ok, E::MissingTarget, format!("target {t:?}"))?;
    }
    Ok(ValidatedExport {
        header,
        bytes: ctr.bytes,
        lines: line_no,
        sha256: ctr.hasher.finalize(),
        declaration_count: st.decls,
        name_count: (st.canon.len() - 1) as u64,
        level_count: st.next_il - 1,
        expr_count: st.exprs.len() as u64,
    })
}

struct CountingReader<'a, R> {
    inner: &'a mut R,
    hasher: Sha256,
    bytes: u64,
    max: u64,
    exceeded: bool,
    io_failed: bool,
}

impl<R: BufRead> Read for CountingReader<'_, R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let a = self.fill_buf()?;
        let n = a.len().min(buf.len());
        buf[..n].copy_from_slice(&a[..n]);
        self.consume(n);
        Ok(n)
    }
}

impl<R: BufRead> BufRead for CountingReader<'_, R> {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        if self.io_failed {
            return Err(io::Error::other("underlying buffer failed during consume"));
        }
        if self.exceeded {
            return Err(io::Error::other("byte limit exceeded"));
        }
        let buf = self.inner.fill_buf()?;
        if !buf.is_empty() && self.bytes >= self.max {
            self.exceeded = true;
            return Err(io::Error::other("byte limit exceeded"));
        }
        let rem = (self.max - self.bytes).min(usize::MAX as u64) as usize;
        Ok(&buf[..buf.len().min(rem)])
    }
    fn consume(&mut self, amt: usize) {
        if amt > 0 {
            match self.inner.fill_buf() {
                Ok(buf) => {
                    let take = amt.min(buf.len());
                    self.io_failed |= take < amt;
                    self.hasher.update(&buf[..take]);
                    self.bytes = self.bytes.saturating_add(take as u64);
                    self.exceeded |= self.bytes > self.max;
                }
                Err(_) => self.io_failed = true,
            }
        }
        self.inner.consume(amt);
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum NameSeg {
    Str(String),
    Num(u64),
}

#[derive(Clone, Copy, Default)]
struct ExprNode {
    children: [u32; 3],
    const_ref: u32,
    child_count: u8,
    needs_nat: bool,
    needs_str: bool,
}

#[derive(Default)]
struct State {
    line: u64,
    canon: Vec<u32>,
    intern: HashMap<(u32, NameSeg), u32>,
    lit_ids: [Option<u32>; 5],
    lit_ok: [bool; 3],
    next_il: u64,
    exprs: Vec<ExprNode>,
    verified: Vec<bool>,
    stack: Vec<usize>,
    declared: HashSet<u32>,
    decls: u64,
}

impl State {
    fn ok(&self, cond: bool, k: E) -> Result<(), ExportError> {
        cond.then_some(()).ok_or_else(|| lerr(self.line, k))
    }
    fn okm(&self, cond: bool, k: E, m: impl Into<String>) -> Result<(), ExportError> {
        cond.then_some(()).ok_or_else(|| lmsg(self.line, k, m))
    }
    fn bad<T>(&self, opt: Option<T>) -> Result<T, ExportError> {
        opt.ok_or_else(|| lerr(self.line, E::InvalidSchema))
    }
    fn obj(&self, val: JsonValue, keys: &str) -> Result<JsonObj, ExportError> {
        self.bad(JsonObj::exact(val, keys))
    }
    fn u64v(&self, v: JsonValue) -> Result<u64, ExportError> {
        self.bad(json::parse_u64_value(v))
    }
    fn name(&self, idx: u64, anon: bool) -> Result<u32, ExportError> {
        self.ok(idx < self.canon.len() as u64, E::DanglingIndex)?;
        self.ok(anon || idx != 0, E::InvalidSchema)?;
        Ok(self.canon[idx as usize])
    }
    fn level(&self, idx: u64) -> Result<(), ExportError> {
        self.ok(idx < self.next_il, E::DanglingIndex)
    }
    fn expr(&self, idx: u64) -> Result<u32, ExportError> {
        self.ok(idx < self.exprs.len() as u64, E::DanglingIndex)?;
        self.bad(u32::try_from(idx).ok())
    }
    fn o_u64(&self, o: &mut JsonObj, k: &str) -> Result<u64, ExportError> {
        o.u64(k)
            .ok_or_else(|| lmsg(self.line, E::InvalidSchema, format!("field {k:?}")))
    }
    fn o_name(&self, o: &mut JsonObj, k: &str, anon: bool) -> Result<u32, ExportError> {
        self.name(self.o_u64(o, k)?, anon)
    }
    fn o_expr(&self, o: &mut JsonObj, k: &str) -> Result<u32, ExportError> {
        self.expr(self.o_u64(o, k)?)
    }
    fn child_exprs(&self, o: &mut JsonObj, keys: &[&str]) -> Result<([u32; 3], u8), ExportError> {
        let mut ch = [0u32; 3];
        for (slot, k) in ch.iter_mut().zip(keys) {
            *slot = self.o_expr(o, k)?;
        }
        Ok((ch, keys.len() as u8))
    }
    fn o_names(&self, o: &mut JsonObj, k: &str) -> Result<Vec<u32>, ExportError> {
        self.bad(o.arr(k))?
            .into_iter()
            .map(|v| self.name(self.u64v(v)?, false))
            .collect()
    }
    fn cv(&self, o: &mut JsonObj) -> Result<(u32, u32), ExportError> {
        let cid = self.o_name(o, "name", false)?;
        self.o_names(o, "levelParams")?;
        Ok((cid, self.o_expr(o, "type")?))
    }
    fn take_idx(
        &self,
        map: BTreeMap<String, JsonValue>,
        key: &str,
        exp: u64,
    ) -> Result<(u64, String, JsonValue), ExportError> {
        let mut rec = JsonObj(map);
        let idx = self.o_u64(&mut rec, key)?;
        self.ok(idx >= exp, E::DuplicateIndex)?;
        self.ok(idx == exp, E::NonSequentialIndex)?;
        self.ok(rec.0.len() == 1, E::InvalidSchema)?;
        let (kind, val) = rec.0.into_iter().next().expect("len == 1");
        Ok((idx, kind, val))
    }

    fn process_line(&mut self, raw: &[u8]) -> Result<(), ExportError> {
        let body = &raw[..raw.len() - 1];
        self.ok(!body.contains(&b'\r'), E::CarriageReturn)?;
        let text = std::str::from_utf8(body).map_err(|_| lerr(self.line, E::InvalidUtf8))?;
        self.ok(!text.bytes().all(|b| b == b' ' || b == b'\t'), E::EmptyLine)?;
        let val = json::parse_json_line(text, MAX_BODY_NESTING_DEPTH).map_err(|e| {
            let k = match e.kind() {
                JsonErrorKind::MalformedJson => E::MalformedJson,
                JsonErrorKind::InvalidEscape => E::InvalidEscape,
                JsonErrorKind::LoneSurrogate => E::LoneSurrogate,
                JsonErrorKind::NestingTooDeep => E::NestingTooDeep,
                JsonErrorKind::TrailingContent => E::TrailingContent,
                JsonErrorKind::DuplicateKey => E::DuplicateKey,
            };
            eerr(k, Some(self.line), e.message())
        })?;
        let JsonValue::Object(map) = val else {
            return Err(lerr(self.line, E::NotAnObject));
        };
        self.ok(!map.contains_key("meta"), E::UnexpectedMeta)?;
        if map.contains_key("in") {
            return self.on_name(map);
        }
        if map.contains_key("il") {
            return self.on_level(map);
        }
        if map.contains_key("ie") {
            return self.on_expr(map);
        }
        if map.len() != 1 {
            let decl = ["axiom", "def", "opaque", "thm", "quot", "inductive"]
                .iter()
                .any(|k| map.contains_key(*k));
            let k = if decl {
                E::InvalidSchema
            } else {
                E::UnknownRecordKind
            };
            return Err(lerr(self.line, k));
        }
        let (key, val) = map.into_iter().next().expect("len == 1");
        match key.as_str() {
            "axiom" | "quot" | "def" | "opaque" | "thm" => self.on_simple_decl(&key, val),
            "inductive" => self.on_inductive(val),
            _ => Err(lmsg(
                self.line,
                E::UnknownRecordKind,
                format!("record {key:?}"),
            )),
        }
    }

    fn on_name(&mut self, map: BTreeMap<String, JsonValue>) -> Result<(), ExportError> {
        let (idx, kind, val) = self.take_idx(map, "in", self.canon.len() as u64)?;
        let (pre, seg) = match kind.as_str() {
            "str" => {
                let mut o = self.obj(val, "pre str")?;
                (
                    self.o_u64(&mut o, "pre")?,
                    NameSeg::Str(self.bad(o.str("str"))?),
                )
            }
            "num" => {
                let mut o = self.obj(val, "pre i")?;
                (
                    self.o_u64(&mut o, "pre")?,
                    NameSeg::Num(self.o_u64(&mut o, "i")?),
                )
            }
            _ => return Err(lerr(self.line, E::InvalidSchema)),
        };
        let cpre = self.name(pre, true)?;
        let raw = self.bad(u32::try_from(idx).ok())?;
        let cid = *self.intern.entry((cpre, seg.clone())).or_insert(raw);
        self.canon.push(cid);
        if let NameSeg::Str(ref s) = seg {
            match (cpre, s.as_str()) {
                (0, "Nat") => self.lit_ids[0] = Some(cid),
                (0, "Char") => self.lit_ids[1] = Some(cid),
                (0, "String") => self.lit_ids[2] = Some(cid),
                (p, "ofNat") if self.lit_ids[1] == Some(p) => self.lit_ids[3] = Some(cid),
                (p, "ofList") if self.lit_ids[2] == Some(p) => self.lit_ids[4] = Some(cid),
                _ => {}
            }
        }
        Ok(())
    }

    fn on_level(&mut self, map: BTreeMap<String, JsonValue>) -> Result<(), ExportError> {
        let (_, kind, val) = self.take_idx(map, "il", self.next_il)?;
        match kind.as_str() {
            "succ" => self.level(self.u64v(val)?)?,
            "param" => {
                self.name(self.u64v(val)?, false)?;
            }
            "max" | "imax" => match val {
                JsonValue::Array(items) if items.len() == 2 => {
                    for item in items {
                        self.level(self.u64v(item)?)?;
                    }
                }
                _ => return Err(lerr(self.line, E::InvalidSchema)),
            },
            _ => return Err(lerr(self.line, E::InvalidSchema)),
        }
        self.next_il += 1;
        Ok(())
    }

    fn on_expr(&mut self, map: BTreeMap<String, JsonValue>) -> Result<(), ExportError> {
        self.ok(!map.contains_key("mdata"), E::UnsupportedMData)?;
        let (_, kind, val) = self.take_idx(map, "ie", self.exprs.len() as u64)?;
        let mut n = ExprNode::default();
        match kind.as_str() {
            "bvar" => {
                self.u64v(val)?;
            }
            "sort" => self.level(self.u64v(val)?)?,
            "natVal" | "strVal" => {
                let JsonValue::String(s) = val else {
                    return Err(lerr(self.line, E::InvalidSchema));
                };
                if kind == "natVal" {
                    self.ok(json::is_nat_decimal(&s), E::InvalidSchema)?;
                    n.needs_nat = true;
                } else {
                    n.needs_str = true;
                }
            }
            "const" => {
                let mut o = self.obj(val, "name us")?;
                n.const_ref = self.o_name(&mut o, "name", false)?;
                for u in self.bad(o.arr("us"))? {
                    self.level(self.u64v(u)?)?;
                }
            }
            "app" => {
                let mut o = self.obj(val, "fn arg")?;
                (n.children, n.child_count) = self.child_exprs(&mut o, &["fn", "arg"])?;
            }
            "lam" | "forallE" | "letE" => {
                let is_let = kind == "letE";
                let keys = if is_let {
                    "name type value body nondep"
                } else {
                    "name type body binderInfo"
                };
                let mut o = self.obj(val, keys)?;
                self.o_name(&mut o, "name", true)?;
                if is_let {
                    (n.children, n.child_count) =
                        self.child_exprs(&mut o, &["type", "value", "body"])?;
                    self.bad(o.bool("nondep"))?;
                } else {
                    (n.children, n.child_count) = self.child_exprs(&mut o, &["type", "body"])?;
                    let bi = self.bad(o.str("binderInfo"))?;
                    let ok = ["default", "implicit", "strictImplicit", "instImplicit"]
                        .contains(&bi.as_str());
                    self.ok(ok, E::InvalidSchema)?;
                }
            }
            "proj" => {
                let mut o = self.obj(val, "typeName idx struct")?;
                n.const_ref = self.o_name(&mut o, "typeName", false)?;
                self.o_u64(&mut o, "idx")?;
                (n.children, n.child_count) = self.child_exprs(&mut o, &["struct"])?;
            }
            _ => return Err(lerr(self.line, E::InvalidSchema)),
        }
        self.exprs.push(n);
        self.verified.push(false);
        Ok(())
    }

    fn settle(&mut self, root: u32) -> Result<(), ExportError> {
        if self.verified[root as usize] {
            return Ok(());
        }
        self.stack.clear();
        self.stack.push(root as usize);
        while let Some(id) = self.stack.pop() {
            if self.verified[id] {
                continue;
            }
            let n = self.exprs[id];
            let cok = n.const_ref == 0 || self.declared.contains(&n.const_ref);
            self.okm(cok, E::UndeclaredConstant, format!("id {}", n.const_ref))?;
            let lok = (!n.needs_nat || self.lit_ok[0])
                && (!n.needs_str || (self.lit_ok[1] && self.lit_ok[2]));
            self.okm(lok, E::UndeclaredConstant, "literal dep undeclared")?;
            self.verified[id] = true;
            for &c in &n.children[..usize::from(n.child_count)] {
                if !self.verified[c as usize] {
                    self.stack.push(c as usize);
                }
            }
        }
        Ok(())
    }

    fn register(&mut self, cid: u32) -> Result<(), ExportError> {
        let fresh = self.declared.insert(cid);
        self.okm(fresh, E::DuplicateDeclaration, format!("id {cid}"))?;
        for (i, s) in [(0, 0), (3, 1), (4, 2)] {
            if self.lit_ids[i] == Some(cid) {
                self.lit_ok[s] = true;
            }
        }
        Ok(())
    }

    fn on_simple_decl(&mut self, kind: &str, val: JsonValue) -> Result<(), ExportError> {
        let keys = match kind {
            "axiom" => "name levelParams type isUnsafe",
            "quot" => "name levelParams type kind",
            "def" => "name levelParams type value hints safety all",
            "opaque" => "name levelParams type value all isUnsafe",
            _ => "name levelParams type value all",
        };
        let mut o = self.obj(val, keys)?;
        let (cid, ty) = self.cv(&mut o)?;
        let mut val_expr = ty;
        match kind {
            "axiom" => self.ok(!self.bad(o.bool("isUnsafe"))?, E::UnsafeDeclaration)?,
            "quot" => {
                let qk = self.bad(o.str("kind"))?;
                let ok = ["type", "ctor", "lift", "ind"].contains(&qk.as_str());
                self.ok(ok, E::InvalidSchema)?;
            }
            _ => {
                val_expr = self.o_expr(&mut o, "value")?;
                self.o_names(&mut o, "all")?;
                if kind == "def" {
                    match self.bad(o.take("hints"))? {
                        JsonValue::String(s) if s == "opaque" || s == "abbrev" => {}
                        v => {
                            let n = self.o_u64(&mut self.obj(v, "regular")?, "regular")?;
                            self.bad(u32::try_from(n).ok())?;
                        }
                    }
                    match self.bad(o.str("safety"))?.as_str() {
                        "safe" => {}
                        "unsafe" | "partial" => return Err(lerr(self.line, E::UnsafeDeclaration)),
                        _ => return Err(lerr(self.line, E::InvalidSchema)),
                    }
                } else if kind == "opaque" {
                    self.ok(!self.bad(o.bool("isUnsafe"))?, E::UnsafeDeclaration)?;
                }
            }
        }
        self.ok(!self.declared.contains(&cid), E::DuplicateDeclaration)?;
        self.settle(ty)?;
        self.settle(val_expr)?;
        self.register(cid)?;
        self.decls += 1;
        Ok(())
    }

    fn on_inductive(&mut self, val: JsonValue) -> Result<(), ExportError> {
        let mut o = self.obj(val, "types ctors recs")?;
        let types = self.bad(o.arr("types"))?;
        let ctors = self.bad(o.arr("ctors"))?;
        let recs = self.bad(o.arr("recs"))?;
        self.ok(!types.is_empty(), E::InvalidSchema)?;
        let (mut block, mut crefs, mut erefs, mut rhs_erefs) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let mut common =
            |item: JsonValue, keys: &str, nums: &str| -> Result<JsonObj, ExportError> {
                let mut x = self.obj(item, keys)?;
                let (cid, ty) = self.cv(&mut x)?;
                for k in nums.split(' ') {
                    self.o_u64(&mut x, k)?;
                }
                self.ok(!self.bad(x.bool("isUnsafe"))?, E::UnsafeDeclaration)?;
                block.push(cid);
                erefs.push(ty);
                Ok(x)
            };
        let tk = "name levelParams type numParams numIndices all ctors numNested isRec isReflexive isUnsafe";
        for item in types {
            let mut t = common(item, tk, "numParams numIndices numNested")?;
            self.bad(t.bool("isRec"))?;
            self.bad(t.bool("isReflexive"))?;
            crefs.extend(self.o_names(&mut t, "all")?);
            crefs.extend(self.o_names(&mut t, "ctors")?);
        }
        let ck = "name levelParams type induct cidx numParams numFields isUnsafe";
        for item in ctors {
            let mut c = common(item, ck, "cidx numParams numFields")?;
            crefs.push(self.o_name(&mut c, "induct", false)?);
        }
        let rk =
            "name levelParams type all numParams numIndices numMotives numMinors rules k isUnsafe";
        for item in recs {
            let mut r = common(item, rk, "numParams numIndices numMotives numMinors")?;
            self.bad(r.bool("k"))?;
            crefs.extend(self.o_names(&mut r, "all")?);
            for rule in self.bad(r.arr("rules"))? {
                let mut ru = self.obj(rule, "ctor nfields rhs")?;
                crefs.push(self.o_name(&mut ru, "ctor", false)?);
                self.o_u64(&mut ru, "nfields")?;
                rhs_erefs.push(self.o_expr(&mut ru, "rhs")?);
            }
        }
        block.into_iter().try_for_each(|cid| self.register(cid))?;
        crefs.into_iter().try_for_each(|cid| {
            self.okm(
                self.declared.contains(&cid),
                E::UndeclaredConstant,
                format!("id {cid}"),
            )
        })?;
        erefs
            .into_iter()
            .chain(rhs_erefs)
            .try_for_each(|e| self.settle(e))?;
        self.decls += 1;
        Ok(())
    }
    fn is_target_declared(&self, target: &str) -> bool {
        let mut cur = 0u32;
        for seg in target.split('.') {
            let key = if json::is_nat_decimal(seg) {
                let Ok(v) = seg.parse::<u64>() else {
                    return false;
                };
                NameSeg::Num(v)
            } else {
                NameSeg::Str(seg.to_string())
            };
            let Some(&next) = self.intern.get(&(cur, key)) else {
                return false;
            };
            cur = next;
        }
        self.declared.contains(&cur)
    }
}
