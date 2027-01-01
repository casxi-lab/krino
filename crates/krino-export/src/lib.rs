#![forbid(unsafe_code)]

//! Untrusted Lean export and statement-side orchestration crate for krino.
//!
//! Runs the pinned `lean` and `leanexport` executables inside bounded
//! `Compile(ExecRight::None)` jobs through `krino-job`, extracts theorem
//! proof-body byte spans via an embedded Lean script, delegates pure-byte
//! source rewriting and sealing validation to `krino-check`, and binds both
//! proof-side and optional statement-side exports into a single canonical
//! `krino.seal/0` manifest.

use std::collections::BTreeSet;
use std::error::Error;
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read};
use std::path::{Path, PathBuf};

use krino_check::export::{ExportError, ExportLimits, is_valid_target_name};
use krino_check::json::{JsonValue, parse_json};
use krino_check::rewrite::{RewriteError, validate_rewrite_spans};
use krino_check::seal::{
    OLEAN_MAGIC, RewriteSpan, SealError, SealedBundle, is_forbidden_olean_path,
};
use krino_check::sha256::{Digest, Sha256};
#[cfg(target_os = "linux")]
use krino_job::HostJobRecord;
use krino_job::{JobBudget, JobId, TerminalState};

#[cfg(target_os = "linux")]
mod runner;
#[cfg(target_os = "linux")]
pub use runner::{ExportDispatch, export_and_seal, make_export_resolver};

/// Embedded Lean helper run via `lean --run` inside a `Compile(ExecRight::None)`
/// job to extract theorem full environment names and `declVal` byte spans.
pub const EXTRACT_PROOF_SPANS_LEAN: &str = include_str!("../lean/extract_proof_spans.lean");

/// Maximum raw byte length accepted for the untrusted span-extraction JSON report.
pub const MAX_SPAN_REPORT_BYTES: usize = 256 * 1024;

/// Maximum UTF-8 byte length captured for bounded elaboration diagnostics.
pub const MAX_ELAB_DIAGNOSTICS_BYTES: usize = 16 * 1024;

/// Maximum JSON nesting depth permitted when parsing the span-extraction report.
pub const MAX_SPAN_JSON_DEPTH: usize = 8;

/// Exit code emitted by `krino-export-worker` when `lean` returns an elaboration error.
pub const WORKER_EXIT_ELAB_ERROR: i32 = 2;
/// Exit code emitted by `krino-export-worker` when `leanexport` exceeds `max_total_bytes`.
pub const WORKER_EXIT_EXPORT_OVERSIZED: i32 = 3;
/// Exit code emitted by `krino-export-worker` when `leanexport` output is empty or misses `\n`.
pub const WORKER_EXIT_EXPORT_TRUNCATED: i32 = 4;
/// Exit code emitted by `krino-export-worker` when the span extractor fails (non-elaboration error).
pub const WORKER_EXIT_SPAN_EXTRACTOR_ERROR: i32 = 5;
/// Exit code emitted by `krino-export-worker` on invalid/unknown CLI arguments.
pub const WORKER_EXIT_USAGE: i32 = 64;

/// Which orchestration step produced an error or output.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExportSide {
    /// Proof-side compilation and export.
    Proof,
    /// Proof-body span extraction (`lean --run` over user source).
    SpanExtraction,
    /// Independent statement-side compilation and export after rewriting spans to `:= sorry`.
    Statement,
}

impl fmt::Display for ExportSide {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Proof => f.write_str("proof"),
            Self::SpanExtraction => f.write_str("span-extraction"),
            Self::Statement => f.write_str("statement"),
        }
    }
}

/// Whether to also produce an independent statement-side export in the same bundle.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum StatementSideMode {
    /// Export only the proof side (`statement: null`, `rewrite_spans: null`).
    ProofOnly,
    /// Extract target theorem `declVal` spans, rewrite them to `:= sorry` via
    /// `krino-check`, and re-elaborate/export in a fresh clean `Compile` job.
    #[default]
    RewriteToSorry,
}

/// Pinned Lean toolchain paths and expected binary SHA-256 digests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToolchainPaths {
    pub root: PathBuf,
    pub lean: PathBuf,
    pub leanexport: PathBuf,
    pub expected_lean_sha256: Digest,
    pub expected_leanexport_sha256: Digest,
}

impl ToolchainPaths {
    /// Verifies that `root` is a real directory and that `lean` and `leanexport`
    /// are regular files whose SHA-256 digests match the expected pinned values.
    pub fn verify_digests(&self) -> Result<(), ExportRunError> {
        let root_meta = fs::symlink_metadata(&self.root).map_err(|e| {
            ExportRunError::ToolchainMissing(format!(
                "toolchain root '{}': {e}",
                self.root.display()
            ))
        })?;
        if !root_meta.is_dir() || root_meta.file_type().is_symlink() {
            return Err(ExportRunError::ToolchainMissing(format!(
                "toolchain root '{}' is not a real directory",
                self.root.display()
            )));
        }
        verify_binary_digest("lean", &self.lean, self.expected_lean_sha256)?;
        verify_binary_digest(
            "leanexport",
            &self.leanexport,
            self.expected_leanexport_sha256,
        )?;
        Ok(())
    }
}

/// Execution options for [`export_and_seal`]. Command arguments passed to `lean`
/// and `leanexport` are fixed by this crate and cannot be overridden by callers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportOptions {
    pub budget: JobBudget,
    pub limits: ExportLimits,
    pub worker_bin: PathBuf,
}

/// Inputs for one proof (and optional statement-side) export-and-seal run.
#[derive(Clone, Debug)]
pub struct ExportRequest<'a> {
    pub module_name: &'a str,
    pub source: &'a [u8],
    pub targets: &'a [&'a str],
    pub output_dir: &'a Path,
    pub statement_mode: StatementSideMode,
}

/// Metadata recorded for one exported side (proof or statement).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportSideOutput {
    pub filename: String,
    pub bytes: u64,
    pub lines: u64,
    pub sha256: Digest,
    pub compile_job_id: JobId,
    #[cfg(target_os = "linux")]
    pub host_record: HostJobRecord,
}

/// Result returned when export orchestration and canonical sealing succeed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportOutcome {
    pub bundle: SealedBundle,
    pub proof: ExportSideOutput,
    pub statement: Option<ExportSideOutput>,
    pub rewrite_spans: Option<Vec<RewriteSpan>>,
    pub statement_source: Option<Vec<u8>>,
}

/// Typed failure returned by export orchestration and sealing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportRunError {
    /// Request parameters failed static validation (empty/duplicate/flag-like names, CR in source, invalid budget).
    InvalidRequest(String),
    /// Pinned toolchain directory, binary, or worker binary is missing or not the expected file type.
    ToolchainMissing(String),
    /// Pinned `lean` or `leanexport` binary digest did not match the expected SHA-256.
    ToolchainDigestMismatch {
        binary: &'static str,
        expected: Digest,
        actual: Digest,
    },
    /// Lean elaboration failed with bounded diagnostics on the indicated side.
    ElaborationFailed {
        side: ExportSide,
        diagnostics: String,
    },
    /// Underlying `krino-job` worker reached a non-success terminal state (preserving exact [`TerminalState`]).
    JobFailed {
        side: ExportSide,
        terminal: TerminalState,
        detail: String,
    },
    /// `leanexport` output exceeded `ExportLimits::max_total_bytes` (no partial file sealed).
    ExportOversized { side: ExportSide, max_bytes: u64 },
    /// `leanexport` output was empty or lacked a terminating LF byte (no partial file sealed).
    ExportTruncated { side: ExportSide, detail: String },
    /// Untrusted span-extraction report was missing, malformed, oversized, or did not match `targets` 1-to-1.
    SpanExtractionFailed(String),
    /// Trusted `krino-check` source rewrite or verification rejected the spans or source.
    RewriteFailed(RewriteError),
    /// `leanexport` output failed `krino-check` header/body/closure validation.
    InvalidExport {
        side: ExportSide,
        error: ExportError,
    },
    /// Trusted `krino-check` sealing rejected the export bytes or manifest.
    SealFailed(SealError),
    /// Host filesystem or runtime I/O error.
    IoError(String),
}

impl fmt::Display for ExportRunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidRequest(m) => write!(f, "invalid export request: {m}"),
            Self::ToolchainMissing(m) => write!(f, "toolchain missing: {m}"),
            Self::ToolchainDigestMismatch {
                binary,
                expected,
                actual,
            } => write!(
                f,
                "toolchain digest mismatch for {binary}: expected {expected}, got {actual}"
            ),
            Self::ElaborationFailed { side, diagnostics } => {
                write!(f, "{side} elaboration failed: {diagnostics}")
            }
            Self::JobFailed {
                side,
                terminal,
                detail,
            } => write!(f, "{side} job failed ({terminal:?}): {detail}"),
            Self::ExportOversized { side, max_bytes } => {
                write!(f, "{side} export exceeded {max_bytes} byte limit")
            }
            Self::ExportTruncated { side, detail } => {
                write!(f, "{side} export truncated: {detail}")
            }
            Self::SpanExtractionFailed(m) => write!(f, "span extraction failed: {m}"),
            Self::RewriteFailed(e) => write!(f, "rewrite failed: {e}"),
            Self::InvalidExport { side, error } => {
                write!(f, "{side} export failed validation: {error}")
            }
            Self::SealFailed(e) => write!(f, "seal failed: {e}"),
            Self::IoError(m) => write!(f, "io error: {m}"),
        }
    }
}

impl Error for ExportRunError {}

/// Validates a Lean single-file module name (non-empty ASCII identifier, never
/// starting with `-` or containing path separators or dots).
pub fn validate_module_name(name: &str) -> Result<(), ExportRunError> {
    if name.is_empty() {
        return Err(ExportRunError::InvalidRequest(
            "module_name must not be empty".to_owned(),
        ));
    }
    if name.starts_with('-') {
        return Err(ExportRunError::InvalidRequest(format!(
            "module_name {name:?} must not start with '-'"
        )));
    }
    let valid_first = name
        .as_bytes()
        .first()
        .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_');
    let valid_rest = name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
    if !valid_first || !valid_rest {
        return Err(ExportRunError::InvalidRequest(format!(
            "module_name {name:?} must be an ASCII identifier"
        )));
    }
    Ok(())
}

/// Validates target constant names: non-empty, unique, valid dotted names, and
/// never starting with `-` or containing ASCII whitespace.
pub fn validate_export_targets(targets: &[&str]) -> Result<(), ExportRunError> {
    if targets.is_empty() {
        return Err(ExportRunError::InvalidRequest(
            "targets must not be empty".to_owned(),
        ));
    }
    let mut seen = BTreeSet::new();
    for &t in targets {
        if t.starts_with('-') {
            return Err(ExportRunError::InvalidRequest(format!(
                "target {t:?} must not start with '-'"
            )));
        }
        if t.bytes().any(|b| b.is_ascii_whitespace()) || !is_valid_target_name(t) {
            return Err(ExportRunError::InvalidRequest(format!(
                "invalid target constant name {t:?}"
            )));
        }
        if !seen.insert(t) {
            return Err(ExportRunError::InvalidRequest(format!(
                "duplicate target constant name {t:?}"
            )));
        }
    }
    Ok(())
}

/// Converts a memory byte budget (preferring hard over soft, matching `krino-job`)
/// into the MiB integer expected by `lean --memory` (minimum 1 MiB).
pub fn budget_memory_mb(budget: &JobBudget) -> Option<u64> {
    budget
        .memory_hard_bytes
        .or(budget.memory_soft_bytes)
        .map(|bytes| (bytes / (1024 * 1024)).max(1))
}

/// Fixed argv passed to `lean` when compiling `<lean_file>` to `<olean_file>`.
/// Never includes `--plugin`, `--load-dynlib`, or caller-supplied extra flags.
pub fn build_lean_compile_args(
    olean_file: &str,
    lean_file: &str,
    budget: &JobBudget,
) -> Vec<String> {
    let mut args = vec!["-j".to_owned(), budget.parallelism.max(1).to_string()];
    if let Some(mb) = budget_memory_mb(budget) {
        args.push("--memory".to_owned());
        args.push(mb.to_string());
    }
    if let Some(hb) = budget.max_heartbeats {
        args.push(format!("-DmaxHeartbeats={hb}"));
    }
    args.push("-o".to_owned());
    args.push(olean_file.to_owned());
    args.push(lean_file.to_owned());
    args
}

/// Fixed argv passed to `lean` when running the embedded span-extraction script.
/// User source `maxHeartbeats` is forwarded as a positional argument rather than
/// `-DmaxHeartbeats` on `lean --run` itself so tight budgets do not abort the helper script.
pub fn build_lean_extract_args(
    script_file: &str,
    module_name: &str,
    source_file: &str,
    out_json: &str,
    targets: &[&str],
    budget: &JobBudget,
) -> Vec<String> {
    let mut args = vec!["-j".to_owned(), budget.parallelism.max(1).to_string()];
    if let Some(mb) = budget_memory_mb(budget) {
        args.push("--memory".to_owned());
        args.push(mb.to_string());
    }
    args.push("--run".to_owned());
    args.push(script_file.to_owned());
    args.push(module_name.to_owned());
    args.push(source_file.to_owned());
    args.push(out_json.to_owned());
    args.push(
        budget
            .max_heartbeats
            .map_or_else(|| "default".to_owned(), |hb| hb.to_string()),
    );
    args.push("--".to_owned());
    args.extend(targets.iter().map(|t| (*t).to_owned()));
    args
}

/// Fixed argv passed to `leanexport`. Never includes `--export-unsafe`,
/// `--export-mdata`, or `--ignore-missing`.
pub fn build_leanexport_args(module_name: &str, targets: &[&str]) -> Vec<String> {
    let mut args = Vec::with_capacity(targets.len() + 2);
    args.push(module_name.to_owned());
    args.push("--".to_owned());
    args.extend(targets.iter().map(|t| (*t).to_owned()));
    args
}

/// Parses the untrusted JSON output of `extract_proof_spans.lean` using
/// `krino_check::json::parse_json`, enforces exact schema and byte bounds,
/// verifies the reported theorem names match `targets` 1-to-1 with zero extras,
/// omissions, or duplicates, and validates the sorted spans against `source`.
pub fn parse_and_verify_extracted_spans(
    raw: &[u8],
    targets: &[&str],
    source: &[u8],
) -> Result<Vec<RewriteSpan>, ExportRunError> {
    validate_export_targets(targets)?;
    if raw.len() > MAX_SPAN_REPORT_BYTES {
        return Err(ExportRunError::SpanExtractionFailed(format!(
            "span report exceeds {MAX_SPAN_REPORT_BYTES} bytes"
        )));
    }
    if raw.contains(&b'\r') {
        return Err(ExportRunError::SpanExtractionFailed(
            "span report contains carriage return".to_owned(),
        ));
    }
    let text = std::str::from_utf8(raw)
        .map_err(|e| ExportRunError::SpanExtractionFailed(format!("invalid UTF-8: {e}")))?;
    let val = parse_json(text, MAX_SPAN_JSON_DEPTH)
        .map_err(|e| ExportRunError::SpanExtractionFailed(format!("invalid JSON: {e}")))?;
    let JsonValue::Object(mut root) = val else {
        return Err(ExportRunError::SpanExtractionFailed(
            "root must be a JSON object".to_owned(),
        ));
    };
    if root.len() != 1 {
        return Err(ExportRunError::SpanExtractionFailed(
            "root must have sole key 'theorems'".to_owned(),
        ));
    }
    let Some(JsonValue::Array(items)) = root.remove("theorems") else {
        return Err(ExportRunError::SpanExtractionFailed(
            "'theorems' must be an array".to_owned(),
        ));
    };

    let expected: BTreeSet<&str> = targets.iter().copied().collect();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut spans = Vec::with_capacity(items.len());
    for (idx, item) in items.into_iter().enumerate() {
        let JsonValue::Object(mut obj) = item else {
            return Err(ExportRunError::SpanExtractionFailed(format!(
                "theorems[{idx}] must be a JSON object"
            )));
        };
        if obj.len() != 3 {
            return Err(ExportRunError::SpanExtractionFailed(format!(
                "theorems[{idx}] must have exact keys name, start, end"
            )));
        }
        let Some(JsonValue::String(name)) = obj.remove("name") else {
            return Err(ExportRunError::SpanExtractionFailed(format!(
                "theorems[{idx}].name must be a string"
            )));
        };
        let parse_u64 = |v: Option<JsonValue>, field: &str| -> Result<u64, ExportRunError> {
            let Some(JsonValue::Number(raw_num)) = v else {
                return Err(ExportRunError::SpanExtractionFailed(format!(
                    "theorems[{idx}].{field} must be a non-negative integer"
                )));
            };
            if raw_num.is_empty() || !raw_num.bytes().all(|b| b.is_ascii_digit()) {
                return Err(ExportRunError::SpanExtractionFailed(format!(
                    "theorems[{idx}].{field} must be an unsigned integer"
                )));
            }
            raw_num.parse::<u64>().map_err(|_| {
                ExportRunError::SpanExtractionFailed(format!(
                    "theorems[{idx}].{field} overflows u64"
                ))
            })
        };
        let start = parse_u64(obj.remove("start"), "start")?;
        let end = parse_u64(obj.remove("end"), "end")?;
        if !expected.contains(name.as_str()) {
            return Err(ExportRunError::SpanExtractionFailed(format!(
                "unexpected theorem {name:?} not in requested targets"
            )));
        }
        if !seen.insert(name.clone()) {
            return Err(ExportRunError::SpanExtractionFailed(format!(
                "duplicate theorem {name:?} in span report"
            )));
        }
        spans.push(RewriteSpan { start, end });
    }
    if seen.len() != expected.len() {
        let missing: Vec<&str> = expected
            .iter()
            .copied()
            .filter(|t| !seen.contains(*t))
            .collect();
        return Err(ExportRunError::SpanExtractionFailed(format!(
            "missing target theorem spans: {missing:?}"
        )));
    }
    spans.sort_by_key(|s| (s.start, s.end));
    validate_rewrite_spans(source, &spans).map_err(ExportRunError::RewriteFailed)?;
    Ok(spans)
}

/// Truncates UTF-8 diagnostics to at most `MAX_ELAB_DIAGNOSTICS_BYTES` on a valid char boundary.
pub fn bound_diagnostics(bytes: &[u8]) -> String {
    let text = String::from_utf8_lossy(bytes);
    if text.len() <= MAX_ELAB_DIAGNOSTICS_BYTES {
        return text.into_owned();
    }
    let marker = "\n...[truncated]";
    let keep = MAX_ELAB_DIAGNOSTICS_BYTES.saturating_sub(marker.len());
    let mut end = keep.min(text.len());
    while end > 0 && !text.is_char_boundary(end) {
        end -= 1;
    }
    let mut out = text[..end].to_owned();
    out.push_str(marker);
    out
}

/// Opens a regular file without following symlinks or blocking on FIFOs, rejecting
/// `.olean` paths and magic, and enforces `max_bytes` plus optional exact `expected_size`.
pub fn read_handoff_file_checked(
    path: &Path,
    expected_size: Option<u64>,
    max_bytes: u64,
) -> Result<Vec<u8>, ExportRunError> {
    if is_forbidden_olean_path(path) {
        return Err(ExportRunError::IoError(format!(
            "refused forbidden .olean path '{}'",
            path.display()
        )));
    }
    let mut file = open_regular_no_follow(path)?;
    let limit = max_bytes.saturating_add(1);
    let mut data = Vec::new();
    let mut buf = [0u8; 8192];
    loop {
        let n = match file.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => {
                return Err(ExportRunError::IoError(format!(
                    "read '{}': {e}",
                    path.display()
                )));
            }
        };
        data.extend_from_slice(&buf[..n]);
        if data.len() >= OLEAN_MAGIC.len() && data.starts_with(OLEAN_MAGIC) {
            return Err(ExportRunError::IoError(format!(
                "refused forbidden .olean file magic in '{}'",
                path.display()
            )));
        }
        if (data.len() as u64) >= limit {
            return Err(ExportRunError::IoError(format!(
                "handoff file '{}' exceeded limit of {max_bytes} bytes",
                path.display()
            )));
        }
    }
    if let Some(exp) = expected_size
        && data.len() as u64 != exp
    {
        return Err(ExportRunError::IoError(format!(
            "handoff file '{}' length {} does not match reported size {exp}",
            path.display(),
            data.len()
        )));
    }
    Ok(data)
}

fn open_regular_no_follow(path: &Path) -> Result<File, ExportRunError> {
    #[cfg(not(unix))]
    {
        let meta = fs::symlink_metadata(path)
            .map_err(|e| ExportRunError::IoError(format!("stat '{}': {e}", path.display())))?;
        if !meta.file_type().is_file() {
            return Err(ExportRunError::IoError(format!(
                "'{}' is not a regular file",
                path.display()
            )));
        }
    }
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    }
    let file = opts.open(path).map_err(|e| {
        #[cfg(unix)]
        if e.raw_os_error() == Some(libc::ELOOP) {
            return ExportRunError::IoError(format!("refused symlink '{}'", path.display()));
        }
        ExportRunError::IoError(format!("open '{}': {e}", path.display()))
    })?;
    let meta = file
        .metadata()
        .map_err(|e| ExportRunError::IoError(format!("fstat '{}': {e}", path.display())))?;
    if !meta.file_type().is_file() {
        return Err(ExportRunError::IoError(format!(
            "'{}' is not a regular file",
            path.display()
        )));
    }
    Ok(file)
}

fn verify_binary_digest(
    binary: &'static str,
    path: &Path,
    expected: Digest,
) -> Result<(), ExportRunError> {
    let mut file = open_regular_no_follow(path).map_err(|e| {
        ExportRunError::ToolchainMissing(format!("{binary} '{}': {e}", path.display()))
    })?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 16 * 1024];
    loop {
        let n = match file.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => {
                return Err(ExportRunError::IoError(format!(
                    "hash {binary} '{}': {e}",
                    path.display()
                )));
            }
        };
        hasher.update(&buf[..n]);
    }
    let actual = hasher.finalize();
    if actual != expected {
        return Err(ExportRunError::ToolchainDigestMismatch {
            binary,
            expected,
            actual,
        });
    }
    Ok(())
}
