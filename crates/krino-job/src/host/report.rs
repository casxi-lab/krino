//! Per-job sideband structured report protocol parsed strictly from
//! `KRINO_REPORT_FILE` (never from truncatable stdout/stderr).
//!
//! Digests carried in sideband reports are self-reported by test workers and
//! compared for equality only; this crate does not compute cryptographic
//! hashes over exported proof bytes.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Component, Path};

use crate::host::scratch::read_regular_file_bounded;
use crate::port::SnapshotDigest;
use crate::role::WorkerRole;
use crate::types::{CompletedOutcome, CompletionKind, FailureReason, FinishReport, SemanticError};

/// Environment variable pointing a worker to its dedicated structured report file.
pub const REPORT_FILE_ENV: &str = "KRINO_REPORT_FILE";

/// Maximum size in bytes allowed for a per-job structured report file.
pub const MAX_REPORT_BYTES: usize = 16 * 1024;

/// Default maximum size in bytes allowed for an exported handoff artifact.
pub const DEFAULT_MAX_EXPORT_BYTES: u64 = 4 * 1024 * 1024;

/// Kind of `final` line recorded in a worker's structured report.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FinalReportKind {
    Ok,
    CheckAccepted,
    CheckRejected,
    ElaborationError,
    NeedsExecRight,
}

/// Structured sideband handoff summary attached to [`crate::HostJobRecord`].
///
/// Any digest recorded here is self-reported by the worker for equality binding
/// in host tests and is not independently hashed from export bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandoffReport {
    pub final_kind: Option<FinalReportKind>,
    pub digest: Option<SnapshotDigest>,
    pub export_relpath: Option<String>,
    pub export_size: Option<u64>,
    pub stages_reported: usize,
    pub protocol_error: Option<String>,
}

impl HandoffReport {
    pub fn protocol_error(message: impl Into<String>, stages_reported: usize) -> Self {
        Self {
            final_kind: None,
            digest: None,
            export_relpath: None,
            export_size: None,
            stages_reported,
            protocol_error: Some(message.into()),
        }
    }
}

/// Observed OS exit classification of the worker process.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProcessExitStatus {
    Exited(i32),
    Signaled,
}

/// Formats a [`SnapshotDigest`] as 64 lowercase hexadecimal ASCII characters.
pub fn format_digest_hex(digest: SnapshotDigest) -> String {
    let mut out = String::with_capacity(64);
    for b in digest.as_bytes() {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

/// Parses 64 hexadecimal ASCII characters into a [`SnapshotDigest`].
pub fn parse_digest_hex(text: &str) -> Result<SnapshotDigest, String> {
    let bytes = text.as_bytes();
    if bytes.len() != 64 {
        return Err(format!(
            "digest must be 64 hex chars, got {} bytes",
            bytes.len()
        ));
    }
    let mut out = [0u8; 32];
    for (i, pair) in bytes.as_chunks::<2>().0.iter().enumerate() {
        let hi = decode_hex_nibble(pair[0]).ok_or("invalid hex digit in digest")?;
        let lo = decode_hex_nibble(pair[1]).ok_or("invalid hex digit in digest")?;
        out[i] = (hi << 4) | lo;
    }
    Ok(SnapshotDigest::new(out))
}

const fn decode_hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

enum ParsedFinal {
    Ok {
        digest: Option<SnapshotDigest>,
        export: Option<String>,
        size: Option<u64>,
    },
    CheckAccepted {
        digest: SnapshotDigest,
    },
    CheckRejected {
        digest: SnapshotDigest,
    },
    ElaborationError,
    NeedsExecRight,
}

struct ParsedReport {
    stages: Vec<(u32, CompletedOutcome)>,
    final_entry: Option<ParsedFinal>,
    trailing_partial_err: Option<&'static str>,
}

fn parse_u32_strict(s: &str) -> Option<u32> {
    if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) {
        s.parse().ok()
    } else {
        None
    }
}

fn parse_u64_strict(s: &str) -> Option<u64> {
    if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) {
        s.parse().ok()
    } else {
        None
    }
}

fn parse_i32_strict(s: &str) -> Option<i32> {
    let digits = s.strip_prefix('-').unwrap_or(s);
    if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
        s.parse().ok()
    } else {
        None
    }
}

fn stage_outcome_allowed(role: WorkerRole, outcome: CompletedOutcome) -> bool {
    match role {
        WorkerRole::Compile => matches!(
            outcome,
            CompletedOutcome::Succeeded(CompletionKind::Standard)
                | CompletedOutcome::NeedsExecRight
                | CompletedOutcome::SemanticError(SemanticError::ElaborationError)
        ),
        WorkerRole::Run => matches!(
            outcome,
            CompletedOutcome::Succeeded(CompletionKind::Standard)
                | CompletedOutcome::SemanticError(SemanticError::NonZeroExit(_))
        ),
        WorkerRole::Check => matches!(
            outcome,
            CompletedOutcome::Succeeded(CompletionKind::Standard)
        ),
    }
}

fn parse_stage_line(role: WorkerRole, tokens: &[&str]) -> Result<(u32, CompletedOutcome), String> {
    if tokens.len() < 3 {
        return Err("stage line requires stage index and outcome".to_owned());
    }
    let stage = parse_u32_strict(tokens[1])
        .ok_or_else(|| format!("invalid stage index '{}'", tokens[1]))?;
    let outcome = match (tokens[2], tokens.get(3).copied(), tokens.len()) {
        ("ok", None, 3) => CompletedOutcome::Succeeded(CompletionKind::Standard),
        ("needs_exec_right", None, 3) => CompletedOutcome::NeedsExecRight,
        ("semantic_error", Some("elaboration"), 4) => {
            CompletedOutcome::SemanticError(SemanticError::ElaborationError)
        }
        ("semantic_error", Some("check_rejected"), 4) => {
            CompletedOutcome::SemanticError(SemanticError::CheckerRejected)
        }
        ("semantic_error", Some(detail), 4) => {
            let Some(code_str) = detail.strip_prefix("non_zero_exit:") else {
                return Err(format!("unknown stage semantic_error '{detail}'"));
            };
            let code = parse_i32_strict(code_str)
                .ok_or_else(|| format!("invalid non_zero_exit code '{code_str}'"))?;
            if code == 0 {
                return Err("stage non_zero_exit code must be non-zero".to_owned());
            }
            CompletedOutcome::SemanticError(SemanticError::NonZeroExit(code))
        }
        _ => {
            return Err(format!("malformed stage outcome in '{}'", tokens.join(" ")));
        }
    };
    if !stage_outcome_allowed(role, outcome) {
        return Err(format!(
            "stage outcome is not permitted for {role} worker role"
        ));
    }
    Ok((stage, outcome))
}

fn parse_final_line(tokens: &[&str]) -> Result<ParsedFinal, String> {
    if tokens.len() < 2 {
        return Err("final line missing status tag".to_owned());
    }
    match tokens[1] {
        "ok" => {
            let (mut digest, mut export, mut size) = (None, None, None);
            for &kv in &tokens[2..] {
                let Some((k, v)) = kv.split_once('=') else {
                    return Err(format!("invalid final ok token '{kv}'"));
                };
                match k {
                    "digest" => {
                        if digest.is_some() {
                            return Err("duplicate digest field in final ok".to_owned());
                        }
                        digest = Some(parse_digest_hex(v)?);
                    }
                    "export" => {
                        if export.is_some() || v.is_empty() {
                            return Err("invalid or duplicate export field in final ok".to_owned());
                        }
                        export = Some(v.to_owned());
                    }
                    "size" => {
                        if size.is_some() {
                            return Err("duplicate size field in final ok".to_owned());
                        }
                        let parsed = parse_u64_strict(v)
                            .ok_or_else(|| format!("invalid export size '{v}'"))?;
                        size = Some(parsed);
                    }
                    other => return Err(format!("unknown field '{other}' in final ok")),
                }
            }
            Ok(ParsedFinal::Ok {
                digest,
                export,
                size,
            })
        }
        "check_accepted" | "check_rejected" => {
            if tokens.len() != 3 {
                return Err(format!("final {} requires exact digest=<hex>", tokens[1]));
            }
            let Some(hex) = tokens[2].strip_prefix("digest=") else {
                return Err(format!("final {} missing digest=<hex>", tokens[1]));
            };
            let digest = parse_digest_hex(hex)?;
            if tokens[1] == "check_accepted" {
                Ok(ParsedFinal::CheckAccepted { digest })
            } else {
                Ok(ParsedFinal::CheckRejected { digest })
            }
        }
        "elaboration_error" => {
            if tokens.len() != 2 {
                return Err("final elaboration_error takes no extra fields".to_owned());
            }
            Ok(ParsedFinal::ElaborationError)
        }
        "needs_exec_right" => {
            if tokens.len() != 2 {
                return Err("final needs_exec_right takes no extra fields".to_owned());
            }
            Ok(ParsedFinal::NeedsExecRight)
        }
        other => Err(format!("unknown final tag '{other}'")),
    }
}

fn parse_report_bytes(role: WorkerRole, bytes: &[u8]) -> Result<ParsedReport, String> {
    if !bytes
        .iter()
        .all(|&b| b == b'\n' || (0x20..=0x7E).contains(&b))
    {
        return Err("report contains non-printable, control, or non-ASCII bytes".to_owned());
    }
    let text = std::str::from_utf8(bytes).map_err(|_| "report is not valid ASCII".to_owned())?;
    let (complete_slice, trailing_partial_err) = match text.rfind('\n') {
        Some(pos) => (
            &text[..pos + 1],
            (pos + 1 != text.len()).then_some("unterminated trailing report line"),
        ),
        None => {
            let err = (!text.is_empty()).then_some("unterminated report line without newline");
            return Ok(ParsedReport {
                stages: Vec::new(),
                final_entry: None,
                trailing_partial_err: err,
            });
        }
    };

    let mut stages = Vec::new();
    let mut final_entry: Option<ParsedFinal> = None;
    for raw_line in complete_slice.split('\n') {
        if raw_line.is_empty() {
            continue;
        }
        let tokens: Vec<&str> = raw_line.split(' ').collect();
        if tokens.iter().any(|t| t.is_empty()) {
            return Err(format!("malformed spacing in report line '{raw_line}'"));
        }
        match tokens[0] {
            "stage" => {
                if final_entry.is_some() {
                    return Err("stage line appeared after final line".to_owned());
                }
                stages.push(parse_stage_line(role, &tokens)?);
            }
            "final" => {
                if final_entry.is_some() {
                    return Err("duplicate final line in report".to_owned());
                }
                final_entry = Some(parse_final_line(&tokens)?);
            }
            other => {
                return Err(format!("unknown report record tag '{other}'"));
            }
        }
    }
    Ok(ParsedReport {
        stages,
        final_entry,
        trailing_partial_err,
    })
}

/// Validates a worker-declared relative export path under `handoff_root`.
/// Rejects path traversal, absolute paths, symlinks (at any component),
/// non-regular files, missing files, size mismatches, and oversized artifacts.
pub fn validate_export_artifact(
    handoff_root: Option<&Path>,
    relpath: &str,
    declared_size: Option<u64>,
    max_export_bytes: u64,
) -> Result<u64, String> {
    let root = handoff_root.ok_or_else(|| "export declared without handoff_root".to_owned())?;
    if relpath.is_empty() || relpath.starts_with('/') || relpath.contains('\\') {
        return Err(format!("unsafe export relative path '{relpath}'"));
    }
    let rel = Path::new(relpath);
    let mut cur = root.to_path_buf();
    let mut count = 0usize;
    for comp in rel.components() {
        match comp {
            Component::Normal(part) => {
                cur.push(part);
                count += 1;
                let meta = fs::symlink_metadata(&cur)
                    .map_err(|e| format!("export path '{}' inaccessible: {e}", cur.display()))?;
                if meta.file_type().is_symlink() {
                    return Err(format!("export path '{relpath}' traverses a symlink"));
                }
            }
            _ => return Err(format!("unsafe export path component in '{relpath}'")),
        }
    }
    if count == 0 {
        return Err("empty export relative path".to_owned());
    }
    let meta = fs::symlink_metadata(&cur)
        .map_err(|e| format!("export artifact '{relpath}' missing: {e}"))?;
    if !meta.is_file() {
        return Err(format!("export artifact '{relpath}' is not a regular file"));
    }
    let actual_size = meta.len();
    if actual_size > max_export_bytes {
        return Err(format!(
            "export artifact '{relpath}' size {actual_size} exceeds limit {max_export_bytes}"
        ));
    }
    if let Some(expected) = declared_size
        && actual_size != expected
    {
        return Err(format!(
            "export artifact '{relpath}' size {actual_size} != declared {expected}"
        ));
    }
    Ok(actual_size)
}

/// Incrementally polls newly completed `\n`-terminated `stage` lines while a
/// job is running. Ignores any unterminated trailing fragment and verifies
/// per-role stage whitelists as well as immutability of previously emitted
/// stage lines.
pub fn poll_stage_reports(
    report_path: &Path,
    role: WorkerRole,
    already_emitted: &[(u32, CompletedOutcome)],
) -> Result<Vec<(u32, CompletedOutcome)>, String> {
    let Some(bytes) = read_regular_file_bounded(report_path, MAX_REPORT_BYTES)
        .map_err(|e| format!("report read failed: {e}"))?
    else {
        if !already_emitted.is_empty() {
            return Err("report file disappeared after emitting stage lines".to_owned());
        }
        return Ok(Vec::new());
    };
    let parsed = parse_report_bytes(role, &bytes)?;
    if parsed.stages.len() < already_emitted.len() {
        return Err("report file shrank during execution".to_owned());
    }
    if parsed.stages[..already_emitted.len()] != *already_emitted {
        return Err("report file rewrote previously emitted stage lines".to_owned());
    }
    Ok(parsed.stages[already_emitted.len()..].to_vec())
}

/// Performs the final bounded report read after teardown confirmation (or
/// timeout) and maps the worker's structured report + OS exit status into
/// remaining `StageDone` events, the final [`FinishReport`], and an optional
/// [`HandoffReport`] for [`crate::HostJobRecord`].
///
/// Enforces strict per-role `stage` and `final` tag whitelists, unconditional
/// structured reporting for [`WorkerRole::Check`], emitted-stage prefix
/// immutability, deterministic precedence (observed protocol violations such as
/// malformed/forbidden complete lines, shrink/rewrite, or oversized/non-regular
/// files always yield `ProtocolError`, while a worker signaled before writing a
/// `final` line with only valid `stage` lines or an unterminated trailing
/// fragment yields `WorkerCrash`), and rejection of `check_accepted` or
/// exported artifacts whenever `teardown_confirmed` is `false`.
#[allow(clippy::too_many_arguments)]
pub fn resolve_final_report(
    report_path: &Path,
    role: WorkerRole,
    require_structured: bool,
    teardown_confirmed: bool,
    exit_status: ProcessExitStatus,
    expected_digest: SnapshotDigest,
    handoff_root: Option<&Path>,
    max_export_bytes: u64,
    already_emitted_stages: &[(u32, CompletedOutcome)],
) -> (
    Vec<(u32, CompletedOutcome)>,
    FinishReport,
    Option<HandoffReport>,
) {
    let emitted_count = already_emitted_stages.len();
    let must_have_report = require_structured || role == WorkerRole::Check;
    let read_res = read_regular_file_bounded(report_path, MAX_REPORT_BYTES);
    let bytes = match read_res {
        Ok(Some(b)) => b,
        Ok(None) => {
            if !already_emitted_stages.is_empty() {
                return (
                    Vec::new(),
                    FinishReport::Failed(FailureReason::ProtocolError),
                    Some(HandoffReport::protocol_error(
                        "report file disappeared after emitting stage lines",
                        emitted_count,
                    )),
                );
            }
            if exit_status == ProcessExitStatus::Signaled {
                return (
                    Vec::new(),
                    FinishReport::Failed(FailureReason::WorkerCrash),
                    None,
                );
            }
            if must_have_report {
                return (
                    Vec::new(),
                    FinishReport::Failed(FailureReason::ProtocolError),
                    Some(HandoffReport::protocol_error(
                        "missing required structured report file",
                        emitted_count,
                    )),
                );
            }
            let report = match exit_status {
                ProcessExitStatus::Exited(0) => FinishReport::CompletedOk,
                ProcessExitStatus::Exited(code) => {
                    FinishReport::SemanticError(SemanticError::NonZeroExit(code))
                }
                ProcessExitStatus::Signaled => FinishReport::Failed(FailureReason::WorkerCrash),
            };
            return (Vec::new(), report, None);
        }
        Err(err) => {
            return (
                Vec::new(),
                FinishReport::Failed(FailureReason::ProtocolError),
                Some(HandoffReport::protocol_error(
                    format!("report file read error: {err}"),
                    emitted_count,
                )),
            );
        }
    };

    let parsed = match parse_report_bytes(role, &bytes) {
        Ok(p) => p,
        Err(err) => {
            return (
                Vec::new(),
                FinishReport::Failed(FailureReason::ProtocolError),
                Some(HandoffReport::protocol_error(err, emitted_count)),
            );
        }
    };
    if parsed.stages.len() < emitted_count {
        return (
            Vec::new(),
            FinishReport::Failed(FailureReason::ProtocolError),
            Some(HandoffReport::protocol_error(
                "report file shrank before finalization",
                emitted_count,
            )),
        );
    }
    if parsed.stages[..emitted_count] != *already_emitted_stages {
        return (
            Vec::new(),
            FinishReport::Failed(FailureReason::ProtocolError),
            Some(HandoffReport::protocol_error(
                "report file rewrote previously emitted stage lines",
                emitted_count,
            )),
        );
    }
    let total_stages = parsed.stages.len();
    if let Some(partial_err) = parsed.trailing_partial_err {
        if exit_status == ProcessExitStatus::Signaled && parsed.final_entry.is_none() {
            return (
                Vec::new(),
                FinishReport::Failed(FailureReason::WorkerCrash),
                Some(HandoffReport::protocol_error(
                    format!("worker signaled with incomplete report: {partial_err}"),
                    emitted_count,
                )),
            );
        }
        return (
            Vec::new(),
            FinishReport::Failed(FailureReason::ProtocolError),
            Some(HandoffReport::protocol_error(partial_err, total_stages)),
        );
    }
    let remaining_stages = parsed.stages[emitted_count..].to_vec();
    let Some(final_entry) = parsed.final_entry else {
        if exit_status == ProcessExitStatus::Signaled {
            return (
                remaining_stages,
                FinishReport::Failed(FailureReason::WorkerCrash),
                Some(HandoffReport::protocol_error(
                    "worker signaled before writing final report line",
                    total_stages,
                )),
            );
        }
        return (
            Vec::new(),
            FinishReport::Failed(FailureReason::ProtocolError),
            Some(HandoffReport::protocol_error(
                "structured report missing final line",
                total_stages,
            )),
        );
    };

    let fail = |msg: String| {
        (
            Vec::new(),
            FinishReport::Failed(FailureReason::ProtocolError),
            Some(HandoffReport::protocol_error(msg, total_stages)),
        )
    };

    let role_allowed = matches!(
        (role, &final_entry),
        (
            WorkerRole::Compile,
            ParsedFinal::Ok { .. } | ParsedFinal::ElaborationError | ParsedFinal::NeedsExecRight
        ) | (WorkerRole::Run, ParsedFinal::Ok { .. })
            | (
                WorkerRole::Check,
                ParsedFinal::CheckAccepted { .. } | ParsedFinal::CheckRejected { .. }
            )
    );
    if !role_allowed {
        return fail(format!(
            "final report tag is not permitted for {role} worker role"
        ));
    }

    match final_entry {
        ParsedFinal::Ok {
            digest,
            export,
            size,
        } => {
            if exit_status != ProcessExitStatus::Exited(0) {
                return fail(format!(
                    "final ok contradicts non-zero or signaled exit ({exit_status:?})"
                ));
            }
            if export.is_none() && size.is_some() {
                return fail("size declared without export path in final ok".to_owned());
            }
            if export.is_some() && !teardown_confirmed {
                return fail(
                    "unconfirmed teardown: exported artifact result is untrusted".to_owned(),
                );
            }
            let validated_size = match export.as_deref() {
                Some(rel) => {
                    match validate_export_artifact(handoff_root, rel, size, max_export_bytes) {
                        Ok(sz) => Some(sz),
                        Err(err) => return fail(err),
                    }
                }
                None => None,
            };
            (
                remaining_stages,
                FinishReport::CompletedOk,
                Some(HandoffReport {
                    final_kind: Some(FinalReportKind::Ok),
                    digest,
                    export_relpath: export,
                    export_size: validated_size,
                    stages_reported: total_stages,
                    protocol_error: None,
                }),
            )
        }
        ParsedFinal::CheckAccepted { digest } => {
            if !teardown_confirmed {
                return fail("unconfirmed teardown: check_accepted result is untrusted".to_owned());
            }
            if exit_status != ProcessExitStatus::Exited(0) {
                return fail(format!(
                    "final check_accepted requires exit 0, got {exit_status:?}"
                ));
            }
            if digest != expected_digest {
                return fail("final check_accepted digest mismatch".to_owned());
            }
            (
                remaining_stages,
                FinishReport::CompletedOk,
                Some(HandoffReport {
                    final_kind: Some(FinalReportKind::CheckAccepted),
                    digest: Some(digest),
                    export_relpath: None,
                    export_size: None,
                    stages_reported: total_stages,
                    protocol_error: None,
                }),
            )
        }
        ParsedFinal::CheckRejected { digest } => {
            if exit_status == ProcessExitStatus::Signaled {
                return fail("final check_rejected contradicted by signal exit".to_owned());
            }
            if digest != expected_digest {
                return fail("final check_rejected digest mismatch".to_owned());
            }
            (
                remaining_stages,
                FinishReport::SemanticError(SemanticError::CheckerRejected),
                Some(HandoffReport {
                    final_kind: Some(FinalReportKind::CheckRejected),
                    digest: Some(digest),
                    export_relpath: None,
                    export_size: None,
                    stages_reported: total_stages,
                    protocol_error: None,
                }),
            )
        }
        ParsedFinal::ElaborationError => {
            if exit_status == ProcessExitStatus::Signaled {
                return fail("final elaboration_error contradicted by signal exit".to_owned());
            }
            (
                remaining_stages,
                FinishReport::SemanticError(SemanticError::ElaborationError),
                Some(HandoffReport {
                    final_kind: Some(FinalReportKind::ElaborationError),
                    digest: None,
                    export_relpath: None,
                    export_size: None,
                    stages_reported: total_stages,
                    protocol_error: None,
                }),
            )
        }
        ParsedFinal::NeedsExecRight => {
            if exit_status == ProcessExitStatus::Signaled {
                return fail("final needs_exec_right contradicted by signal exit".to_owned());
            }
            (
                remaining_stages,
                FinishReport::NeedsExecRight,
                Some(HandoffReport {
                    final_kind: Some(FinalReportKind::NeedsExecRight),
                    digest: None,
                    export_relpath: None,
                    export_size: None,
                    stages_reported: total_stages,
                    protocol_error: None,
                }),
            )
        }
    }
}
