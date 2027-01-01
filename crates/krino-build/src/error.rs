//! Compile stage taxonomy, error attribution, UTF-8 byte ranges, and
//! `@[extern "..."]` link-symbol reverse lookup.

#![forbid(unsafe_code)]

use std::fmt;
use std::path::Path;

use crate::jcs::{LenientJson, parse_json_lenient};

macro_rules! str_enum {
    ($name:ident { $($var:ident => $str:literal),+ $(,)? }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum $name { $($var),+ }
        impl $name {
            pub const fn as_str(self) -> &'static str { match self { $(Self::$var => $str),+ } }
        }
        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(self.as_str()) }
        }
    };
}

str_enum!(CompileStage {
    Elaborate => "elaborate", LowerIr => "lower_ir", EmitC => "emit_c",
    CCompile => "c_compile", Link => "link",
});
str_enum!(CompileErrorClass {
    Source => "source", Dependency => "dependency", ExternC => "extern_c",
    Link => "link", Toolchain => "toolchain",
});
str_enum!(CompileSeverity {
    Error => "error", Warning => "warning", Info => "info",
});

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Utf8ByteRange {
    pub start: usize,
    pub end: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompileDiagnostic {
    pub stage: CompileStage,
    pub class: CompileErrorClass,
    pub severity: CompileSeverity,
    pub file: Option<String>,
    pub byte_range: Option<Utf8ByteRange>,
    pub line: Option<u32>,
    pub column: Option<u32>,
    pub kind: Option<String>,
    pub symbol: Option<String>,
    pub message: String,
}

use CompileErrorClass as Class;
use CompileStage as Stage;

fn diag(stage: Stage, class: Class, file: Option<&str>, msg: &str) -> CompileDiagnostic {
    CompileDiagnostic {
        stage,
        class,
        severity: CompileSeverity::Error,
        file: file.map(str::to_owned),
        message: msg.to_owned(),
        byte_range: None,
        line: None,
        column: None,
        kind: None,
        symbol: None,
    }
}

/// Maps 1-based line and 0-based Unicode column (`lean --json`) to a UTF-8 byte
/// offset in `source` (LF and CRLF).
pub fn line_col_to_byte_offset(source: &str, line_1based: u32, col_0based: u32) -> Option<usize> {
    if line_1based == 0 {
        return None;
    }
    let mut off = 0usize;
    for (idx, raw) in source.split('\n').enumerate() {
        let line = raw.strip_suffix('\r').unwrap_or(raw);
        if idx + 1 == line_1based as usize {
            let d = line
                .char_indices()
                .nth(col_0based as usize)
                .map_or(line.len(), |(i, _)| i);
            return Some(off + d);
        }
        off += raw.len() + 1;
    }
    None
}

pub fn span_to_byte_range(
    source: &str,
    start_line: u32,
    start_col: u32,
    end_pos: Option<(u32, u32)>,
) -> Option<Utf8ByteRange> {
    let start = line_col_to_byte_offset(source, start_line, start_col)?;
    let end = end_pos
        .and_then(|(l, c)| line_col_to_byte_offset(source, l, c))
        .unwrap_or(start)
        .max(start);
    Some(Utf8ByteRange { start, end })
}

fn same_basename(a: &str, b: &str) -> bool {
    a == b
        || Path::new(a)
            .file_name()
            .zip(Path::new(b).file_name())
            .is_some_and(|(x, y)| x == y)
}

fn has_module_artifact_ext(path: &str) -> bool {
    path.ends_with(".olean")
        || path.ends_with(".olean.server")
        || path.ends_with(".olean.private")
        || path.ends_with(".ir")
        || path.ends_with(".ir.sig")
}

fn quoted_module_artifact(after_open_quote: &str) -> bool {
    let Some((idx, _)) = after_open_quote.match_indices('\'').find(|&(idx, _)| {
        let rest = &after_open_quote[idx + 1..];
        rest.is_empty() || rest.starts_with(": ") || rest.starts_with(", ") || rest.starts_with(' ')
    }) else {
        return false;
    };
    has_module_artifact_ext(&after_open_quote[..idx])
}

fn is_lean_dependency_msg(low: &str) -> bool {
    // Lean 4.37.1: src/Lean/Util/Path.lean:153,163;
    // src/Lean/Environment.lean:2472,2482,2488-2506,2804,2808;
    // src/library/module.cpp:447,453,461,465,472,562,611.
    let region_prefixes = [
        "failed to open file '",
        "failed to stat file '",
        "failed to read file '",
        "failed to read '",
    ];
    low.starts_with("unknown module prefix '")
        || (low.starts_with("object file '")
            && low.contains(" of module ")
            && low.contains(" does not exist"))
        || region_prefixes
            .iter()
            .any(|p| low.strip_prefix(p).is_some_and(quoted_module_artifact))
        || low.starts_with("missing data file for module ")
        || low.starts_with("missing ir data file for module ")
        || (low.starts_with("import ") && low.contains(" failed, environment already contains '"))
}

fn is_lean_import_toolchain_msg(low: &str) -> bool {
    // Lean 4.37.1: src/library/module.cpp:540 (host allocation/mmap failure while loading module region).
    let Some(rest) = low.strip_prefix("failed to allocate ") else {
        return false;
    };
    let Some((size_str, after_file)) = rest.split_once(" bytes for file '") else {
        return false;
    };
    !size_str.is_empty()
        && size_str.bytes().all(|b| b.is_ascii_digit())
        && quoted_module_artifact(after_file)
}

fn classify_lean_msg(kind: Option<&str>, msg: &str, fb: Class) -> (Stage, Class) {
    if let Some(k) = kind {
        if k.contains("dependsOnNoncomputable") {
            return (Stage::LowerIr, Class::Source);
        }
        return (Stage::Elaborate, Class::Source);
    }
    let low = msg.trim_start().to_ascii_lowercase();
    if is_lean_dependency_msg(&low) {
        return (Stage::Elaborate, Class::Dependency);
    }
    if is_lean_import_toolchain_msg(&low) {
        return (Stage::Elaborate, Class::Toolchain);
    }
    // Lean 4.37.1: src/Lean/Compiler/IR/Checker.lean:29, src/Lean/Compiler/LCNF/Main.lean:122,
    // and src/Lean/CoreM.lean:941.
    let is_ir = low.starts_with("failed to compile definition")
        || low.starts_with("failed to compile `")
        || low.starts_with("code generator does not support ");
    if is_ir {
        return (Stage::LowerIr, Class::Source);
    }
    (Stage::Elaborate, fb)
}

fn lean_pos(obj: &LenientJson, key: &str) -> Option<(u32, u32)> {
    let p = obj.get(key)?;
    Some((
        p.get("line")?.as_u64()?.try_into().ok()?,
        p.get("column")?.as_u64()?.try_into().ok()?,
    ))
}

fn build_lean_diag(
    obj: &LenientJson,
    src_path: &str,
    src_text: &str,
    stage: Stage,
    class: Class,
    severity: CompileSeverity,
) -> CompileDiagnostic {
    let get = |k| obj.get(k).and_then(LenientJson::as_str);
    let msg = get("data").unwrap_or("");
    let file = get("fileName").filter(|s| !s.is_empty());
    let kind = get("kind").filter(|s| !s.is_empty() && *s != "[anonymous]");
    let mut d = diag(stage, class, Some(file.unwrap_or(src_path)), msg);
    d.severity = severity;
    if let Some((l, c)) = lean_pos(obj, "pos") {
        (d.line, d.column) = (Some(l), Some(c));
        if file.is_none_or(|f| same_basename(f, src_path)) {
            d.byte_range = span_to_byte_range(src_text, l, c, lean_pos(obj, "endPos"));
        }
    }
    d.kind = kind.map(str::to_owned);
    d
}

/// Parses `lean --json` NDJSON output and stderr into attributed error
/// diagnostics, returning `(stage, class, diagnostics, attribution_indeterminate)`.
///
/// Post-frontend `EmitC` attribution applies only when no JSON error
/// diagnostics were emitted, `stdout_truncated` is `false`, and `has_olean` is
/// `true`. When `stdout_truncated` is `true` and no JSON error line survived,
/// returns `(Elaborate, Source, ..., true)` so callers see that source vs.
/// toolchain/EmitC failure could not be distinguished without a larger output
/// limit.
pub fn attribute_lean_diagnostics(
    src_path: &str,
    src_text: &str,
    stdout: &str,
    stderr: &str,
    has_olean: bool,
    stdout_truncated: bool,
) -> (
    CompileStage,
    CompileErrorClass,
    Vec<CompileDiagnostic>,
    bool,
) {
    let mut diags = Vec::new();
    for line in stdout.lines().map(str::trim).filter(|l| l.starts_with('{')) {
        let Ok(obj) = parse_json_lenient(line) else {
            continue;
        };
        let get = |k| obj.get(k).and_then(LenientJson::as_str);
        if get("severity") != Some("error") {
            continue;
        }
        let msg = get("data").unwrap_or("");
        let kind = get("kind").filter(|s| !s.is_empty() && *s != "[anonymous]");
        let (st, cls) = classify_lean_msg(kind, msg, Class::Source);
        diags.push(build_lean_diag(
            &obj,
            src_path,
            src_text,
            st,
            cls,
            CompileSeverity::Error,
        ));
    }
    if let Some(f) = diags.first() {
        return (f.stage, f.class, diags, false);
    }
    if stdout_truncated {
        let msg = "lean --json stdout was truncated before any error diagnostic; \
                   source vs. toolchain/EmitC failure cannot be distinguished without a larger output limit";
        return (
            Stage::Elaborate,
            Class::Source,
            vec![diag(Stage::Elaborate, Class::Source, Some(src_path), msg)],
            true,
        );
    }
    if has_olean {
        let detail = [stderr.trim(), stdout.trim()]
            .into_iter()
            .find(|s| !s.is_empty())
            .unwrap_or("C emission failed");
        let low = detail.to_ascii_lowercase();
        // Lean 4.37.1: src/Lean/Compiler/LCNF/EmitC.lean:235,663,1099,1102.
        let is_user_decl = low.contains("expected lean function declaration")
            || low.contains("invalid main function, incorrect arity when generating code")
            || low.contains("invalid export name '")
            || low.contains("failed to emit extern application '");
        let cls = if is_user_decl {
            Class::Source
        } else {
            Class::Toolchain
        };
        return (
            Stage::EmitC,
            cls,
            vec![diag(Stage::EmitC, cls, Some(src_path), detail)],
            false,
        );
    }
    let detail = [stderr.trim(), stdout.trim()]
        .into_iter()
        .find(|s| !s.is_empty())
        .unwrap_or("lean failed");
    let low = detail.trim_start().to_ascii_lowercase();
    let cls = if is_lean_dependency_msg(&low) {
        Class::Dependency
    } else {
        Class::Toolchain
    };
    (
        Stage::Elaborate,
        cls,
        vec![diag(Stage::Elaborate, cls, Some(src_path), detail)],
        false,
    )
}

/// Extracts `warning` and `information` diagnostics from `lean --json` NDJSON
/// stdout for retention in [`crate::CompileRecord`].
pub fn collect_lean_non_error_diagnostics(
    src_path: &str,
    src_text: &str,
    stdout: &str,
) -> Vec<CompileDiagnostic> {
    let mut diags = Vec::new();
    for line in stdout.lines().map(str::trim).filter(|l| l.starts_with('{')) {
        let Ok(obj) = parse_json_lenient(line) else {
            continue;
        };
        let sev = match obj.get("severity").and_then(LenientJson::as_str) {
            Some("warning") => CompileSeverity::Warning,
            Some("information") => CompileSeverity::Info,
            _ => continue,
        };
        diags.push(build_lean_diag(
            &obj,
            src_path,
            src_text,
            Stage::Elaborate,
            Class::Source,
            sev,
        ));
    }
    diags
}

fn split_c_diag(line: &str) -> Option<(&str, &str)> {
    let e = line.find(": error: ").map(|i| (i, ": error: ".len()));
    let f = line
        .find(": fatal error: ")
        .map(|i| (i, ": fatal error: ".len()));
    let (idx, len) = match (e, f) {
        (Some(a), Some(b)) => {
            if a.0 <= b.0 {
                a
            } else {
                b
            }
        }
        (Some(a), None) | (None, Some(a)) => a,
        (None, None) => return None,
    };
    Some((&line[..idx], &line[idx + len..]))
}

/// Attributes `leanc -c` / `clang` compilation stderr to `ExternC` or `Toolchain`.
pub fn attribute_c_compile_error(
    gen_c: &str,
    stderr: &str,
) -> (CompileErrorClass, Vec<CompileDiagnostic>) {
    let hdrs = ["include/lean/", "include/clang/"];
    let mut diags = Vec::new();
    for (loc, msg) in stderr.lines().filter_map(|l| split_c_diag(l.trim())) {
        let msg = msg.trim();
        if matches!(loc, "clang" | "leanc") {
            diags.push(diag(Stage::CCompile, Class::Toolchain, None, msg));
            continue;
        }
        let mut p = loc.rsplitn(3, ':');
        let parsed = if let (Some(c), Some(l), Some(f)) = (p.next(), p.next(), p.next())
            && let (Ok(col), Ok(ln)) = (c.parse::<u32>(), l.parse::<u32>())
        {
            Some((f, ln, Some(col.saturating_sub(1))))
        } else {
            loc.rsplit_once(':')
                .and_then(|(f, l)| Some((f, l.parse::<u32>().ok()?, None)))
        };
        if let Some((file, ln, col)) = parsed {
            let tc = same_basename(file, gen_c) || hdrs.iter().any(|h| file.contains(h));
            let cls = if tc { Class::Toolchain } else { Class::ExternC };
            let mut d = diag(Stage::CCompile, cls, Some(file), msg);
            (d.line, d.column) = (Some(ln), col);
            diags.push(d);
        }
    }
    if diags.is_empty() {
        let msg = match stderr.trim() {
            "" => "C compilation failed",
            t => t,
        };
        return (
            Class::Toolchain,
            vec![diag(Stage::CCompile, Class::Toolchain, Some(gen_c), msg)],
        );
    }
    let has_ext = diags.iter().any(|d| d.class == Class::ExternC);
    (
        if has_ext {
            Class::ExternC
        } else {
            Class::Toolchain
        },
        diags,
    )
}

// Lean 4.37.1: src/Init/Meta/Defs.lean:101-135 (`isLetterLike`, `isSubScriptAlnum`, `isIdRest`).
fn is_lean_letter_like(c: char) -> bool {
    let v = c as u32;
    ((0x03b1..=0x03c9).contains(&v) && v != 0x03bb)
        || ((0x0391..=0x03a9).contains(&v) && v != 0x03a0 && v != 0x03a3)
        || (0x03ca..=0x03fb).contains(&v)
        || (0x1f00..=0x1ffe).contains(&v)
        || (0x2100..=0x214f).contains(&v)
        || (0x1d49c..=0x1d59f).contains(&v)
        || ((0x00c0..=0x00ff).contains(&v) && v != 0x00d7 && v != 0x00f7)
        || (0x0100..=0x017f).contains(&v)
}

fn is_lean_subscript_alnum(c: char) -> bool {
    let v = c as u32;
    (0x2080..=0x2089).contains(&v)
        || (0x2090..=0x209c).contains(&v)
        || (0x1d62..=0x1d6a).contains(&v)
        || v == 0x2c7c
}

fn is_lean_id_first(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || is_lean_letter_like(c)
}

fn is_lean_id_rest(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || matches!(c, '_' | '\'' | '!' | '?')
        || is_lean_letter_like(c)
        || is_lean_subscript_alnum(c)
}

fn skip_quoted_string(bytes: &[u8], mut i: usize) -> usize {
    i += 1;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i = (i + 2).min(bytes.len());
        } else if bytes[i] == b'"' {
            return i + 1;
        } else {
            i += 1;
        }
    }
    i
}

fn skip_char_literal(b: &[u8], start: usize) -> usize {
    let mut j = start + 1;
    if j >= b.len() || b[j] == b'\n' || b[j] == b'\'' {
        return start + 1;
    }
    if b[j] == b'\\' {
        j += 1;
        if j >= b.len() || b[j] == b'\n' {
            return start + 1;
        }
        match b[j] {
            b'x' => j += 3,
            b'u' => j += 5,
            _ => j += 1,
        }
    } else {
        j += 1;
        while j < b.len() && (b[j] & 0b1100_0000) == 0b1000_0000 {
            j += 1;
        }
    }
    if j < b.len() && b[j] == b'\'' {
        j + 1
    } else {
        start + 1
    }
}

fn try_skip_raw_string(b: &[u8], start: usize) -> Option<usize> {
    let mut j = start + 1;
    let mut hashes = 0usize;
    while j < b.len() && b[j] == b'#' {
        hashes += 1;
        j += 1;
    }
    if j >= b.len() || b[j] != b'"' {
        return None;
    }
    j += 1;
    while j < b.len() {
        if b[j] == b'"' {
            let mut k = j + 1;
            let mut seen = 0usize;
            while seen < hashes && k < b.len() && b[k] == b'#' {
                seen += 1;
                k += 1;
            }
            if seen == hashes {
                return Some(k);
            }
        }
        j += 1;
    }
    Some(b.len())
}

fn find_extern_attr(src: &str, sym: &str) -> Option<(usize, usize)> {
    let b = src.as_bytes();
    let q = format!("\"{sym}\"");
    let mut i = 0usize;
    while i < b.len() {
        if b[i..].starts_with(b"--") {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if b[i..].starts_with(b"/-") {
            let mut depth = 1usize;
            i += 2;
            while i < b.len() && depth > 0 {
                if b[i..].starts_with(b"/-") {
                    depth += 1;
                    i += 2;
                } else if b[i..].starts_with(b"-/") {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
        } else if b[i] == b'r'
            && let Some(next) = try_skip_raw_string(b, i)
        {
            i = next;
        } else if b[i] == b'"' {
            i = skip_quoted_string(b, i);
        } else if b[i] == b'\'' {
            i = skip_char_literal(b, i);
        } else if b[i..].starts_with(b"@[") {
            let start = i;
            i += 2;
            while i < b.len() && b[i] != b']' {
                if b[i] == b'"' {
                    i = skip_quoted_string(b, i);
                } else {
                    i += 1;
                }
            }
            if i >= b.len() {
                break;
            }
            let end = i + 1;
            if src[start..end].contains("extern") && src[start..end].contains(&q) {
                return Some((start, end));
            }
            i = end;
        } else if src[i..].starts_with('«') {
            i += '«'.len_utf8();
            if let Some(end) = src[i..].find('»') {
                i += end + '»'.len_utf8();
            } else {
                i = b.len();
            }
        } else if let Some(c) = src[i..].chars().next() {
            i += c.len_utf8();
            if is_lean_id_first(c) {
                while let Some(next_c) = src[i..].chars().next() {
                    if is_lean_id_rest(next_c) {
                        i += next_c.len_utf8();
                    } else {
                        break;
                    }
                }
            }
        } else {
            break;
        }
    }
    None
}

/// Attributes `ld.lld` / `leanc` link errors and reverse-searches `src_text`
/// for `@[extern "<symbol>"]` declarations (skipping comments and strings) to
/// populate source locations.
pub fn attribute_link_error(
    src_path: &str,
    src_text: &str,
    stderr: &str,
) -> (CompileErrorClass, Vec<CompileDiagnostic>) {
    let mut diags = Vec::new();
    for line in stderr.lines().map(str::trim) {
        let sym = line
            .split_once("undefined symbol: ")
            .and_then(|(_, r)| r.split_whitespace().next())
            .or_else(|| {
                let t = line.split_once("undefined reference to ")?.1.trim();
                Some(
                    t.strip_prefix(['\'', '`'])
                        .and_then(|s| s.split(['\'', '`']).next())
                        .unwrap_or(t),
                )
            })
            .filter(|s| !s.is_empty());
        let Some(sym) = sym else { continue };
        let mut d = diag(Stage::Link, Class::Link, Some(src_path), line);
        if let Some((start, end)) = find_extern_attr(src_text, sym) {
            let pre = &src_text[..start];
            let ls = pre.rfind('\n').map_or(0, |p| p + 1);
            d.byte_range = Some(Utf8ByteRange { start, end });
            d.line = Some(pre.bytes().filter(|&b| b == b'\n').count() as u32 + 1);
            d.column = Some(pre[ls..].chars().filter(|&c| c != '\r').count() as u32);
        }
        (d.kind, d.symbol) = (Some("undefined_symbol".to_owned()), Some(sym.to_owned()));
        diags.push(d);
    }
    if !diags.is_empty() {
        return (Class::Link, diags);
    }
    let t = stderr.trim();
    let pats = [
        "ld.lld:",
        "linker command failed",
        "undefined symbol",
        "undefined reference",
    ];
    let is_link = pats.iter().any(|p| t.contains(p));
    let cls = if is_link {
        Class::Link
    } else {
        Class::Toolchain
    };
    let msg = if t.is_empty() { "linker failed" } else { t };
    (cls, vec![diag(Stage::Link, cls, Some(src_path), msg)])
}
