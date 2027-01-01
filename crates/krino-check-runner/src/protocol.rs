//! Structured worker result file protocol, bounded pipe draining, atomic
//! result writing, bounded `ETXTBSY` retry helpers, and runner-side
//! reclassification cross-checks against `krino-check` and `krino-job`.

use std::collections::BTreeMap;
use std::error::Error;
use std::ffi::OsString;
use std::fmt::{self, Write as _};
use std::fs::{self, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

use krino_check::checker::{
    CON_RON_ZERO_DECLS_PREFIX, CheckerKind, CheckerProcessStatus, ConRonOutcome, ParanoidOutcome,
    classify_con_ron, classify_leanchecker_paranoid, con_ron_reports_zero_declarations,
};
use krino_check::json::{JsonValue, parse_json};
use krino_check::sha256::Digest;
use krino_job::{
    BoundedReadError, CompletedOutcome, CompletionKind, FinalReportKind, HandoffReport,
    SemanticError, SnapshotDigest, TerminalState, read_regular_file_bounded,
};

use crate::budget::MAX_WORKER_RESULT_BYTES;

/// Schema identifier written to every `krino-check-worker` JSON result file.
pub const WORKER_RESULT_SCHEMA: &str = "krino.check-worker-result/0";
/// Maximum JSON container nesting depth permitted when parsing a result file.
pub const WORKER_RESULT_JSON_DEPTH: usize = 4;
/// Maximum UTF-8 byte length kept for `pre_exec_error` or `spawn_error` notes.
pub const MAX_ERROR_NOTE_BYTES: usize = 4 * 1024;
/// Maximum bounded retry count inside `krino-check-worker` on `ETXTBSY`.
pub const MAX_ETXTBSY_RETRIES: u32 = 8;
/// Base backoff step in milliseconds between `ETXTBSY` spawn retries.
pub const ETXTBSY_RETRY_STEP_MS: u64 = 5;
/// Exit code emitted by `krino-check-worker` on non-accepted or error outcomes.
pub const WORKER_EXIT_NON_ACCEPTED: i32 = 1;
/// Exit code emitted by `krino-check-worker` on invalid CLI arguments.
pub const WORKER_EXIT_USAGE: i32 = 64;
/// Sibling filename created by `krino-check-worker` immediately after spawning the checker.
pub const LAUNCH_MARKER_FILENAME: &str = "checker.launched";

const RESULT_KEYS: &str = "argv checker elapsed_ms exit_code peak_memory_bytes \
    pre_exec_error proof_sha256 schema signal spawn_error stderr stderr_truncated \
    stdout stdout_truncated";

/// Bounded output captured while draining a stream completely to EOF.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundedStreamCapture {
    pub text: String,
    pub truncated: bool,
    pub total_bytes: u64,
}

/// Reads `reader` to EOF, retaining at most `cap_bytes` raw bytes and discarding the rest.
pub fn drain_stream_bounded_to_eof<R: Read>(
    mut reader: R,
    cap_bytes: usize,
) -> io::Result<BoundedStreamCapture> {
    let mut kept = Vec::with_capacity(cap_bytes.min(8192));
    let (mut total_bytes, mut truncated, mut buf) = (0u64, false, [0u8; 8192]);
    loop {
        let n = match reader.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        };
        total_bytes = total_bytes.saturating_add(n as u64);
        if kept.len() < cap_bytes {
            let take = (cap_bytes - kept.len()).min(n);
            kept.extend_from_slice(&buf[..take]);
            truncated |= take < n;
        } else {
            truncated = true;
        }
    }
    let text = String::from_utf8_lossy(&kept).into_owned();
    Ok(BoundedStreamCapture {
        text,
        truncated,
        total_bytes,
    })
}
/// Returns `true` when `err` represents `ETXTBSY` (`ExecutableFileBusy` / errno 26).
pub fn is_etxtbsy(err: &io::Error) -> bool {
    err.kind() == io::ErrorKind::ExecutableFileBusy || err.raw_os_error() == Some(26)
}
/// Failure returned by [`retry_verified_spawn`].
#[derive(Debug)]
pub enum VerifiedSpawnError<E> {
    /// Pre-spawn verification failed before `attempt` (0-indexed); `spawn` was not called.
    VerifyFailed { attempt: u32, error: E },
    /// `spawn` failed after `retries` bounded `ETXTBSY` retries.
    SpawnFailed { error: io::Error, retries: u32 },
}

/// Verifies before the initial `spawn` (`attempt == 0`) and before every
/// bounded `ETXTBSY` retry (`attempt == 1..=max_retries`).
///
/// If `verify(attempt)` returns `Err(error)`, spawning aborts immediately
/// without calling `spawn` for that attempt.
pub fn retry_verified_spawn<T, E>(
    max_retries: u32,
    mut on_retry: impl FnMut(u32),
    mut verify: impl FnMut(u32) -> Result<(), E>,
    mut spawn: impl FnMut() -> io::Result<T>,
) -> Result<T, VerifiedSpawnError<E>> {
    let mut attempt = 0u32;
    loop {
        if let Err(error) = verify(attempt) {
            return Err(VerifiedSpawnError::VerifyFailed { attempt, error });
        }
        match spawn() {
            Ok(val) => return Ok(val),
            Err(err) if is_etxtbsy(&err) && attempt < max_retries => {
                attempt += 1;
                on_retry(attempt);
            }
            Err(error) => {
                return Err(VerifiedSpawnError::SpawnFailed {
                    error,
                    retries: attempt,
                });
            }
        }
    }
}
/// Parses an exact 64-character lowercase hexadecimal SHA-256 digest.
pub fn parse_strict_lowercase_digest(hex: &str) -> Result<Digest, String> {
    if hex.len() != 64 || !hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(format!("expected 64 lowercase hex digits, got {hex:?}"));
    }
    Digest::from_hex(hex).map_err(|e| format!("invalid sha256 digest: {e}"))
}
/// Parses a checker name (`"con-ron"` or `"leanchecker-paranoid"`).
pub fn parse_checker_kind(name: &str) -> Result<CheckerKind, String> {
    match name {
        "con-ron" => Ok(CheckerKind::ConRon),
        "leanchecker-paranoid" => Ok(CheckerKind::LeanCheckerParanoid),
        other => Err(format!("unknown checker kind {other:?}")),
    }
}

/// Structured JSON result written atomically by `krino-check-worker`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkerResultFile {
    pub schema: String,
    pub checker: CheckerKind,
    pub proof_sha256: Digest,
    pub argv: Vec<String>,
    pub pre_exec_error: Option<String>,
    pub spawn_error: Option<String>,
    pub exit_code: Option<i32>,
    pub signal: Option<i32>,
    pub stdout: String,
    pub stdout_truncated: bool,
    pub stderr: String,
    pub stderr_truncated: bool,
    /// Peak memory read from the worker's dedicated `krino-job-*.scope` cgroup
    /// v2 `memory.peak`, when available.
    ///
    /// Includes `krino-check-worker`'s own memory footprint alongside the
    /// checker process (not the checker process alone) and may omit cached
    /// clean file pages.
    pub peak_memory_bytes: Option<u64>,
    pub elapsed_ms: u64,
}

impl WorkerResultFile {
    /// Constructs a result file representing a pre-exec or spawn/wait failure.
    pub fn launch_error(
        checker: CheckerKind,
        proof_sha256: Digest,
        argv: Vec<String>,
        pre_exec_error: Option<String>,
        spawn_error: Option<String>,
        peak_memory_bytes: Option<u64>,
        elapsed_ms: u64,
    ) -> Self {
        Self {
            schema: WORKER_RESULT_SCHEMA.to_owned(),
            checker,
            proof_sha256,
            argv,
            pre_exec_error,
            spawn_error,
            exit_code: None,
            signal: None,
            stdout: String::new(),
            stdout_truncated: false,
            stderr: String::new(),
            stderr_truncated: false,
            peak_memory_bytes,
            elapsed_ms,
        }
    }

    /// Validates structural invariants of the worker result payload.
    pub fn validate(&self) -> Result<(), String> {
        if self.schema != WORKER_RESULT_SCHEMA {
            return Err(format!("unexpected schema {:?}", self.schema));
        }
        if self.pre_exec_error.is_some() && self.spawn_error.is_some() {
            return Err("pre_exec_error and spawn_error are mutually exclusive".into());
        }
        if self.exit_code.is_some() && self.signal.is_some() {
            return Err("exit_code and signal are mutually exclusive".into());
        }
        if self.signal.is_some_and(|sig| sig <= 0) {
            return Err(format!("signal must be positive, got {:?}", self.signal));
        }
        let has_err = self.pre_exec_error.is_some() || self.spawn_error.is_some();
        if has_err == (self.exit_code.is_some() || self.signal.is_some()) {
            return Err("must have either a launch error or an exit/signal status".into());
        }
        Ok(())
    }
    /// Maps raw termination fields to [`CheckerProcessStatus`] for `krino-check`.
    pub const fn process_status(&self) -> CheckerProcessStatus {
        if self.pre_exec_error.is_some() || self.spawn_error.is_some() {
            CheckerProcessStatus::ExecutionError
        } else if let Some(code) = self.exit_code {
            CheckerProcessStatus::Exited(code)
        } else if let Some(sig) = self.signal {
            CheckerProcessStatus::Signaled(sig)
        } else {
            CheckerProcessStatus::ExecutionError
        }
    }

    /// Caps `pre_exec_error` and `spawn_error` to [`MAX_ERROR_NOTE_BYTES`]
    /// UTF-8 bytes and then trims `stderr` followed by `stdout` in a single
    /// pass by exact JSON-escaped byte budget when the encoded payload exceeds
    /// `max_bytes`.
    ///
    /// For `con-ron` exit-0 runs reporting zero declarations, preserves a
    /// `con-ron: accepted 0 declarations` line so downstream classification
    /// retains `zero_declarations` fidelity. If fixed metadata (such as an
    /// oversized `argv`) still causes the encoded JSON to exceed `max_bytes`,
    /// [`read_and_validate_worker_result`] rejects the file fail-closed with
    /// [`ResultFileReadError::TooLarge`].
    pub fn fit_within_byte_limit(&mut self, max_bytes: usize) {
        if let Some(err) = self.pre_exec_error.as_mut() {
            truncate_utf8_bytes(err, MAX_ERROR_NOTE_BYTES);
        }
        if let Some(err) = self.spawn_error.as_mut() {
            truncate_utf8_bytes(err, MAX_ERROR_NOTE_BYTES);
        }
        let preserve_zero_decl = self.checker == CheckerKind::ConRon
            && self.exit_code == Some(0)
            && con_ron_reports_zero_declarations(&self.stdout);
        let cur_out = json_str_escaped_len(&self.stdout);
        let cur_err = json_str_escaped_len(&self.stderr);
        let total = self.to_json_string().len();
        if total <= max_bytes {
            return;
        }
        let overhead = total - cur_out - cur_err;
        let available = max_bytes.saturating_sub(overhead);
        let err_budget = available.saturating_sub(cur_out);
        if cur_err > err_budget && truncate_to_escaped_bytes(&mut self.stderr, err_budget) {
            self.stderr_truncated = true;
        }
        let rem_out = available.saturating_sub(json_str_escaped_len(&self.stderr));
        if cur_out > rem_out && truncate_to_escaped_bytes(&mut self.stdout, rem_out) {
            self.stdout_truncated = true;
            if preserve_zero_decl && !con_ron_reports_zero_declarations(&self.stdout) {
                let suffix = format!("\n{CON_RON_ZERO_DECLS_PREFIX}");
                let suffix_esc = json_str_escaped_len(&suffix);
                if suffix_esc <= rem_out {
                    truncate_to_escaped_bytes(&mut self.stdout, rem_out - suffix_esc);
                    self.stdout.push_str(&suffix);
                } else if json_str_escaped_len(CON_RON_ZERO_DECLS_PREFIX) <= rem_out {
                    self.stdout = CON_RON_ZERO_DECLS_PREFIX.to_owned();
                }
            }
        }
    }

    /// Serializes this result file into strict RFC 8259 JSON.
    pub fn to_json_string(&self) -> String {
        let mut o = String::with_capacity(512 + self.stdout.len() + self.stderr.len());
        o.push_str("{\"argv\":[");
        for (i, arg) in self.argv.iter().enumerate() {
            if i > 0 {
                o.push(',');
            }
            write_json_string(&mut o, arg);
        }
        let put_s = |o: &mut String, k: &str, v: &str| {
            o.push_str(k);
            write_json_string(o, v);
        };
        let put_os = |o: &mut String, k: &str, v: Option<&str>| {
            o.push_str(k);
            match v {
                Some(s) => write_json_string(o, s),
                None => o.push_str("null"),
            }
        };
        put_s(&mut o, "],\"checker\":", self.checker.binary_name());
        let _ = write!(o, ",\"elapsed_ms\":{},\"exit_code\":", self.elapsed_ms);
        write_opt_num(&mut o, self.exit_code);
        o.push_str(",\"peak_memory_bytes\":");
        write_opt_num(&mut o, self.peak_memory_bytes);
        put_os(
            &mut o,
            ",\"pre_exec_error\":",
            self.pre_exec_error.as_deref(),
        );
        let _ = write!(o, ",\"proof_sha256\":\"{}\"", self.proof_sha256);
        put_s(&mut o, ",\"schema\":", &self.schema);
        o.push_str(",\"signal\":");
        write_opt_num(&mut o, self.signal);
        put_os(&mut o, ",\"spawn_error\":", self.spawn_error.as_deref());
        put_s(&mut o, ",\"stderr\":", &self.stderr);
        let _ = write!(o, ",\"stderr_truncated\":{}", self.stderr_truncated);
        put_s(&mut o, ",\"stdout\":", &self.stdout);
        let _ = write!(o, ",\"stdout_truncated\":{}}}", self.stdout_truncated);
        o
    }

    /// Parses and validates a worker result file strictly via `krino_check::json::parse_json`.
    pub fn from_json_str(input: &str) -> Result<Self, String> {
        let JsonValue::Object(m) = parse_json(input, WORKER_RESULT_JSON_DEPTH)
            .map_err(|e| format!("invalid result JSON: {e}"))?
        else {
            return Err("result JSON root must be an object".to_owned());
        };
        if m.len() != 14 || !m.keys().all(|k| RESULT_KEYS.split(' ').any(|r| r == k)) {
            return Err("result JSON keys do not match exact schema".to_owned());
        }
        let parsed = parse_fields(m)?;
        parsed.validate()?;
        Ok(parsed)
    }
}

/// Returns the sibling temporary path `<target>.tmp` used for atomic writes.
pub fn temp_result_path(target: &Path) -> PathBuf {
    let mut raw: OsString = target.as_os_str().to_os_string();
    raw.push(".tmp");
    PathBuf::from(raw)
}

/// Returns the sibling launch marker path alongside `result_file`.
pub fn launch_marker_path(result_file: &Path) -> PathBuf {
    result_file.with_file_name(LAUNCH_MARKER_FILENAME)
}

/// Creates the diagnostic-only launch marker file using `create_new(true)` (no `sync_all`).
pub fn write_launch_marker(result_file: &Path) -> io::Result<()> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let _file = opts.open(launch_marker_path(result_file))?;
    Ok(())
}

/// Returns `true` if the sibling launch marker exists and is a regular file
/// (rejecting symlinks and directories).
pub fn read_launch_marker(result_file: &Path) -> bool {
    fs::symlink_metadata(launch_marker_path(result_file)).is_ok_and(|m| m.file_type().is_file())
}

/// Atomically writes `result` to `target` via `<target>.tmp` created with
/// `OpenOptions::create_new(true)` (`0o600` on Unix), `sync_all()`, and `rename`.
pub fn write_result_file_atomic(target: &Path, result: &WorkerResultFile) -> io::Result<()> {
    result
        .validate()
        .map_err(|msg| io::Error::new(io::ErrorKind::InvalidInput, msg))?;
    let json = result.to_json_string();
    let tmp_path = temp_result_path(target);
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let mut file = opts.open(&tmp_path)?;
    let res = file
        .write_all(json.as_bytes())
        .and_then(|()| file.sync_all());
    drop(file);
    if let Err(err) = res.and_then(|()| fs::rename(&tmp_path, target)) {
        let _ = fs::remove_file(&tmp_path);
        return Err(err);
    }
    Ok(())
}

/// Error returned when reading or validating a worker JSON result file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResultFileReadError {
    Missing,
    NotRegularFile,
    TooLarge {
        max_bytes: usize,
    },
    Io(String),
    Malformed(String),
    CheckerMismatch {
        expected: CheckerKind,
        actual: CheckerKind,
    },
    ProofDigestMismatch {
        expected: Digest,
        actual: Digest,
    },
}

impl fmt::Display for ResultFileReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Missing => f.write_str("worker result file missing"),
            Self::NotRegularFile => f.write_str("worker result file is not a regular file"),
            Self::TooLarge { max_bytes } => write!(f, "worker result exceeds {max_bytes} bytes"),
            Self::Io(msg) => write!(f, "worker result I/O error: {msg}"),
            Self::Malformed(msg) => write!(f, "malformed worker result: {msg}"),
            Self::CheckerMismatch { expected, actual } => {
                write!(f, "worker result checker mismatch: {expected} != {actual}")
            }
            Self::ProofDigestMismatch { expected, actual } => {
                write!(
                    f,
                    "worker result proof_sha256 mismatch: {expected} != {actual}"
                )
            }
        }
    }
}
impl Error for ResultFileReadError {}

/// Safely reads a worker result file bounded to [`MAX_WORKER_RESULT_BYTES`] via
/// [`read_regular_file_bounded`] and verifies `checker` and `proof_sha256`.
pub fn read_and_validate_worker_result(
    path: &Path,
    expected_checker: CheckerKind,
    expected_proof_sha256: Digest,
) -> Result<WorkerResultFile, ResultFileReadError> {
    use ResultFileReadError as E;
    let bytes = match read_regular_file_bounded(path, MAX_WORKER_RESULT_BYTES) {
        Ok(Some(b)) => b,
        Ok(None) => return Err(E::Missing),
        Err(BoundedReadError::NotRegularFile) => return Err(E::NotRegularFile),
        Err(BoundedReadError::TooLarge { max_bytes }) => return Err(E::TooLarge { max_bytes }),
        Err(BoundedReadError::Io(e)) => return Err(E::Io(e.to_string())),
    };
    let text =
        std::str::from_utf8(&bytes).map_err(|e| E::Malformed(format!("invalid UTF-8: {e}")))?;
    let parsed = WorkerResultFile::from_json_str(text).map_err(E::Malformed)?;
    if parsed.checker != expected_checker {
        return Err(E::CheckerMismatch {
            expected: expected_checker,
            actual: parsed.checker,
        });
    }
    if parsed.proof_sha256 != expected_proof_sha256 {
        return Err(E::ProofDigestMismatch {
            expected: expected_proof_sha256,
            actual: parsed.proof_sha256,
        });
    }
    Ok(parsed)
}

/// Output of runner-side reclassification and cross-checking against `krino-job`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReclassifiedOutcome<O> {
    pub outcome: O,
    pub zero_declarations: bool,
    pub discrepancy: Option<String>,
}

#[derive(Clone, Copy)]
struct ExpectedResult<'a> {
    checker: CheckerKind,
    proof_sha256: Digest,
    argv: &'a [String],
}
fn verify_completed_result<'a>(
    handoff_report: Option<&HandoffReport>,
    expected_kind: FinalReportKind,
    exp: ExpectedResult<'_>,
    result: Result<&'a WorkerResultFile, &ResultFileReadError>,
    label: &str,
) -> Result<&'a WorkerResultFile, String> {
    let hr = handoff_report.ok_or_else(|| "missing sideband HandoffReport".to_owned())?;
    if let Some(err) = hr.protocol_error.as_deref() {
        return Err(format!("sideband protocol_error: {err}"));
    }
    if hr.final_kind != Some(expected_kind) {
        return Err(format!(
            "sideband final_kind {:?} != {expected_kind:?}",
            hr.final_kind
        ));
    }
    if hr.digest != Some(SnapshotDigest::new(*exp.proof_sha256.as_bytes())) {
        return Err("sideband digest does not match sealed proof_sha256".to_owned());
    }
    let rf = result.map_err(|e| format!("{label} job lacked valid result file: {e}"))?;
    if rf.checker != exp.checker {
        return Err(format!(
            "worker result checker {} != {}",
            rf.checker, exp.checker
        ));
    }
    if rf.proof_sha256 != exp.proof_sha256 {
        return Err(format!(
            "worker result proof_sha256 {} != {}",
            rf.proof_sha256, exp.proof_sha256
        ));
    }
    rf.validate()?;
    if rf.pre_exec_error.is_none() && rf.argv != exp.argv {
        return Err(format!(
            "worker result argv {:?} != {:?}",
            rf.argv, exp.argv
        ));
    }
    Ok(rf)
}
fn reclassify_checked<O: Copy + Eq + fmt::Display>(
    exp: ExpectedResult<'_>,
    terminal: TerminalState,
    handoff_report: Option<&HandoffReport>,
    result: Result<&WorkerResultFile, &ResultFileReadError>,
    accepted: O,
    classify: impl Fn(CheckerProcessStatus, &str) -> O,
) -> ReclassifiedOutcome<O> {
    let err_out = |msg: String, zero_decl: bool| ReclassifiedOutcome {
        outcome: classify(CheckerProcessStatus::ExecutionError, ""),
        zero_declarations: zero_decl,
        discrepancy: Some(msg),
    };
    let (expect_acc, kind, label) = match terminal {
        TerminalState::ResourceExhausted(_) => {
            let note = match result {
                Ok(_) | Err(ResultFileReadError::Missing) => None,
                Err(e) => Some(format!("result file note during resource exhaustion: {e}")),
            };
            return ReclassifiedOutcome {
                outcome: classify(CheckerProcessStatus::ResourceExhausted, ""),
                zero_declarations: false,
                discrepancy: note,
            };
        }
        TerminalState::Failed(r) => return err_out(format!("check job failed ({r:?})"), false),
        TerminalState::Cancelled(_) => {
            return err_out("cancelled job must not enter classification".into(), false);
        }
        TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::Standard)) => {
            (true, FinalReportKind::CheckAccepted, "succeeded")
        }
        TerminalState::Completed(CompletedOutcome::SemanticError(
            SemanticError::CheckerRejected,
        )) => (false, FinalReportKind::CheckRejected, "rejected"),
        TerminalState::Completed(o) => {
            return err_out(format!("unexpected completed outcome {o:?}"), false);
        }
    };
    let rf = match verify_completed_result(handoff_report, kind, exp, result, label) {
        Ok(rf) => rf,
        Err(msg) => return err_out(msg, false),
    };
    let out = classify(rf.process_status(), &rf.stdout);
    let zero_decl = exp.checker == CheckerKind::ConRon
        && rf.exit_code == Some(0)
        && con_ron_reports_zero_declarations(&rf.stdout);
    let trunc_exit0 =
        exp.checker == CheckerKind::ConRon && rf.exit_code == Some(0) && rf.stdout_truncated;
    if trunc_exit0 {
        let base =
            "con-ron stdout was truncated on exit 0; zero-declaration defense cannot be confirmed";
        let msg = if expect_acc {
            format!("contradictory result: job succeeded but {base}")
        } else {
            base.to_owned()
        };
        return err_out(msg, zero_decl);
    }
    if expect_acc && out != accepted {
        err_out(
            format!("contradictory result: job succeeded but worker classifies as {out}"),
            zero_decl,
        )
    } else if !expect_acc && out == accepted {
        err_out(
            "contradictory result: job rejected but worker classifies as accepted".into(),
            false,
        )
    } else {
        ReclassifiedOutcome {
            outcome: out,
            zero_declarations: zero_decl,
            discrepancy: None,
        }
    }
}

/// Reclassifies a `con-ron` job strictly via [`classify_con_ron`] and cross-checks `krino-job`.
pub fn reclassify_con_ron_outcome(
    terminal: TerminalState,
    handoff_report: Option<&HandoffReport>,
    proof_sha256: Digest,
    argv: &[String],
    result: Result<&WorkerResultFile, &ResultFileReadError>,
) -> ReclassifiedOutcome<ConRonOutcome> {
    let exp = ExpectedResult {
        checker: CheckerKind::ConRon,
        proof_sha256,
        argv,
    };
    reclassify_checked(
        exp,
        terminal,
        handoff_report,
        result,
        ConRonOutcome::Accepted,
        classify_con_ron,
    )
}

/// Reclassifies a `leanchecker-paranoid` job strictly via [`classify_leanchecker_paranoid`].
pub fn reclassify_paranoid_outcome(
    terminal: TerminalState,
    handoff_report: Option<&HandoffReport>,
    proof_sha256: Digest,
    argv: &[String],
    result: Result<&WorkerResultFile, &ResultFileReadError>,
) -> ReclassifiedOutcome<ParanoidOutcome> {
    let exp = ExpectedResult {
        checker: CheckerKind::LeanCheckerParanoid,
        proof_sha256,
        argv,
    };
    reclassify_checked(
        exp,
        terminal,
        handoff_report,
        result,
        ParanoidOutcome::Accepted,
        |s, _| classify_leanchecker_paranoid(s),
    )
}
const ERROR_NOTE_TRUNC_SUFFIX: &str = "...[truncated]";

fn truncate_utf8_bytes(text: &mut String, max_bytes: usize) {
    if text.len() <= max_bytes {
        return;
    }
    let suffix = if max_bytes >= ERROR_NOTE_TRUNC_SUFFIX.len() {
        ERROR_NOTE_TRUNC_SUFFIX
    } else {
        ""
    };
    let prefix_cap = max_bytes - suffix.len();
    let mut cut = 0usize;
    for (idx, ch) in text.char_indices() {
        if idx + ch.len_utf8() > prefix_cap {
            break;
        }
        cut = idx + ch.len_utf8();
    }
    text.truncate(cut);
    text.push_str(suffix);
}
const fn json_char_escaped_len(ch: char) -> usize {
    match ch {
        '"' | '\\' | '\u{0008}' | '\u{000C}' | '\n' | '\r' | '\t' => 2,
        c if (c as u32) < 0x20 => 6,
        c => c.len_utf8(),
    }
}
fn json_str_escaped_len(s: &str) -> usize {
    s.chars().map(json_char_escaped_len).sum()
}
fn truncate_to_escaped_bytes(text: &mut String, max_escaped: usize) -> bool {
    let mut used = 0usize;
    for (idx, ch) in text.char_indices() {
        let need = json_char_escaped_len(ch);
        if used + need > max_escaped {
            text.truncate(idx);
            return true;
        }
        used += need;
    }
    false
}
fn write_opt_num<T: fmt::Display>(out: &mut String, val: Option<T>) {
    match val {
        Some(v) => {
            let _ = write!(out, "{v}");
        }
        None => out.push_str("null"),
    }
}
fn write_json_string(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{0008}' => out.push_str("\\b"),
            '\u{000C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}
fn is_unsigned_dec(s: &str) -> bool {
    matches!(s.as_bytes(), [b'0'])
        || matches!(s.as_bytes(), [b'1'..=b'9', r @ ..] if r.iter().all(u8::is_ascii_digit))
}
fn parse_fields(mut m: BTreeMap<String, JsonValue>) -> Result<WorkerResultFile, String> {
    fn take(m: &mut BTreeMap<String, JsonValue>, k: &str) -> Result<JsonValue, String> {
        m.remove(k).ok_or_else(|| format!("missing field {k:?}"))
    }
    fn opt<T>(
        m: &mut BTreeMap<String, JsonValue>,
        k: &str,
        f: fn(JsonValue, &str) -> Result<T, String>,
    ) -> Result<Option<T>, String> {
        match take(m, k)? {
            JsonValue::Null => Ok(None),
            v => f(v, k).map(Some),
        }
    }
    fn as_s(v: JsonValue, k: &str) -> Result<String, String> {
        match v {
            JsonValue::String(s) => Ok(s),
            _ => Err(format!("field {k:?} must be a string")),
        }
    }
    fn as_u(v: JsonValue, k: &str) -> Result<u64, String> {
        match v {
            JsonValue::Number(r) if is_unsigned_dec(&r) => {
                r.parse().map_err(|_| format!("field {k:?} overflows u64"))
            }
            _ => Err(format!("field {k:?} must be an unsigned integer")),
        }
    }
    fn as_i(v: JsonValue, k: &str) -> Result<i32, String> {
        let JsonValue::Number(r) = v else {
            return Err(format!("field {k:?} must be a signed integer"));
        };
        let ok = r.strip_prefix('-').map_or_else(
            || is_unsigned_dec(&r),
            |d| matches!(d.as_bytes(), [b'1'..=b'9', t @ ..] if t.iter().all(u8::is_ascii_digit)),
        );
        if !ok {
            return Err(format!("field {k:?} must be a signed integer"));
        }
        r.parse().map_err(|_| format!("field {k:?} overflows i32"))
    }
    let bool_f = |m: &mut BTreeMap<String, JsonValue>, k: &str| match take(m, k)? {
        JsonValue::Bool(b) => Ok(b),
        _ => Err(format!("field {k:?} must be a boolean")),
    };
    let argv = match take(&mut m, "argv")? {
        JsonValue::Array(it) => it
            .into_iter()
            .map(|v| as_s(v, "argv"))
            .collect::<Result<_, _>>()?,
        _ => return Err("field \"argv\" must be an array".into()),
    };
    let schema = as_s(take(&mut m, "schema")?, "schema")?;
    let checker = parse_checker_kind(&as_s(take(&mut m, "checker")?, "checker")?)?;
    let proof_sha256 =
        parse_strict_lowercase_digest(&as_s(take(&mut m, "proof_sha256")?, "proof_sha256")?)?;
    let (stdout, stderr) = (
        as_s(take(&mut m, "stdout")?, "stdout")?,
        as_s(take(&mut m, "stderr")?, "stderr")?,
    );
    Ok(WorkerResultFile {
        schema,
        checker,
        proof_sha256,
        argv,
        pre_exec_error: opt(&mut m, "pre_exec_error", as_s)?,
        spawn_error: opt(&mut m, "spawn_error", as_s)?,
        exit_code: opt(&mut m, "exit_code", as_i)?,
        signal: opt(&mut m, "signal", as_i)?,
        stdout,
        stdout_truncated: bool_f(&mut m, "stdout_truncated")?,
        stderr,
        stderr_truncated: bool_f(&mut m, "stderr_truncated")?,
        peak_memory_bytes: opt(&mut m, "peak_memory_bytes", as_u)?,
        elapsed_ms: as_u(take(&mut m, "elapsed_ms")?, "elapsed_ms")?,
    })
}
