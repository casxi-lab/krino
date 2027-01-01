#![forbid(unsafe_code)]

//! Untrusted host dual-checker orchestration and worker protocol for krino.
//!
//! Runs the pinned `con-ron` and `leanchecker-paranoid` proof checkers
//! serially over a sealed [`krino_check::seal::CheckedHandoff`] through
//! `krino-job`'s [`krino_job::WorkerRole::Check`] jobs, stages verified
//! binaries outside the checker cgroup scope, performs a second digest check
//! inside `krino-check-worker` immediately before `spawn`, delegates all
//! exit-code classification and 5x4 six-state synthesis exclusively to
//! `krino-check`, and re-verifies the sealed handoff before committing any
//! parent check conclusion.

pub mod budget;
pub mod protocol;
#[cfg(target_os = "linux")]
pub mod runner;

use std::error::Error;
use std::fmt;
use std::path::{Path, PathBuf};

use krino_check::checker::{CheckerKind, ConRonOutcome, ParanoidOutcome, SynthesisResult};
use krino_check::seal::{CheckedHandoff, SealError};
use krino_check::sha256::Digest;
#[cfg(target_os = "linux")]
use krino_job::HostJobRecord;
use krino_job::{CancelDetail, JobId, SessionId, TerminalState, Versions};

pub use budget::*;
pub use protocol::*;
#[cfg(target_os = "linux")]
pub use runner::{
    CheckDispatch, make_check_resolver, run_dual_check, run_dual_check_with_hook,
    run_single_checker, run_single_checker_with_hook,
};

/// Source path and expected SHA-256 digest for one proof checker binary.
///
/// Production callers should construct this via [`CheckerBinarySpec::pinned`]
/// or [`CheckerBinaries::from_toolchain_dir`] so the compiled digest constants
/// from `krino-check` govern both outside-cgroup staging and pre-exec worker
/// verification. [`CheckerBinarySpec::with_digest`] supports test doubles
/// while still enforcing full two-stage SHA-256 verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckerBinarySpec {
    pub path: PathBuf,
    pub expected_sha256: Digest,
}

impl CheckerBinarySpec {
    /// Uses the compiled SHA-256 digest pinned for `checker` in `krino-check`.
    pub fn pinned(checker: CheckerKind, path: impl Into<PathBuf>) -> Self {
        Self {
            path: path.into(),
            expected_sha256: checker.expected_digest(),
        }
    }
    /// Uses an explicit SHA-256 digest (intended for deterministic test binaries).
    pub fn with_digest(path: impl Into<PathBuf>, expected_sha256: Digest) -> Self {
        Self {
            path: path.into(),
            expected_sha256,
        }
    }
}

/// Pair of checker binary specifications for a dual-checker run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckerBinaries {
    pub con_ron: CheckerBinarySpec,
    pub leanchecker_paranoid: CheckerBinarySpec,
}

impl CheckerBinaries {
    /// Builds pinned checker binary specifications from `<toolchain_root>/bin/`.
    pub fn from_toolchain_dir(toolchain_root: &Path) -> Self {
        let bin = toolchain_root.join("bin");
        Self::from_pinned_paths(
            bin.join(CheckerKind::ConRon.binary_name()),
            bin.join(CheckerKind::LeanCheckerParanoid.binary_name()),
        )
    }
    /// Builds pinned checker binary specifications from explicit paths.
    pub fn from_pinned_paths(
        con_ron: impl Into<PathBuf>,
        leanchecker_paranoid: impl Into<PathBuf>,
    ) -> Self {
        Self {
            con_ron: CheckerBinarySpec::pinned(CheckerKind::ConRon, con_ron),
            leanchecker_paranoid: CheckerBinarySpec::pinned(
                CheckerKind::LeanCheckerParanoid,
                leanchecker_paranoid,
            ),
        }
    }
}

/// Host execution options for a serial dual-checker run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckRunOptions {
    pub worker_bin: PathBuf,
    pub budgets: DualCheckBudgets,
    /// Optional absolute parent directory for staging and handoff dirs (defaults to `temp_dir()`).
    pub staging_parent: Option<PathBuf>,
}

/// Host execution options for a single-checker measurement or diagnostic run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SingleCheckOptions {
    pub worker_bin: PathBuf,
    pub budget: CheckerBudget,
    /// Optional absolute parent directory for staging and handoff dirs (defaults to `temp_dir()`).
    pub staging_parent: Option<PathBuf>,
}

/// Inputs for a dual-checker run over a sealed [`CheckedHandoff`] (raw paths unrepresentable).
#[derive(Clone, Debug)]
pub struct CheckRunRequest<'a> {
    pub session: SessionId,
    pub versions: Versions,
    pub handoff: &'a CheckedHandoff,
    pub binaries: &'a CheckerBinaries,
    pub options: &'a CheckRunOptions,
}

/// Inputs for running one checker over a sealed [`CheckedHandoff`].
#[derive(Clone, Debug)]
pub struct SingleCheckRequest<'a> {
    pub session: SessionId,
    pub versions: Versions,
    pub handoff: &'a CheckedHandoff,
    pub checker: CheckerKind,
    pub binary: &'a CheckerBinarySpec,
    pub options: &'a SingleCheckOptions,
}

/// Resource usage observed for a single checker execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckerResourceUsage {
    /// Elapsed logical time measured by the injected [`krino_job::JobClock`] in nanoseconds.
    pub elapsed_clock_ns: u64,
    /// Elapsed duration measured inside `krino-check-worker` in milliseconds, when reported.
    pub worker_elapsed_ms: Option<u64>,
    /// Peak memory from `krino-job-*.scope` cgroup v2 `memory.peak` (includes
    /// `krino-check-worker` itself and may omit cached clean file pages).
    pub peak_memory_bytes: Option<u64>,
    /// Configured checker parallelism (`--jobs` or `LEAN_NUM_THREADS`).
    pub parallelism: u32,
}

/// Execution record exposed for one checker invocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckerRunRecord {
    pub checker: CheckerKind,
    /// Compiled pinned upstream revision requested by the binary spec when its
    /// expected digest matches `krino-check`'s pin; `None` for non-pinned test
    /// binaries. Whether the binary actually passed two-stage SHA-256
    /// verification is reported solely by `verified_binary_sha256`.
    pub pinned_revision: Option<&'static str>,
    /// Verified SHA-256 digest of the checker binary.
    ///
    /// `Some` means both outside-cgroup staging and worker pre-exec digest
    /// verification were confirmed. `None` means no confirmed verification
    /// result is available (including verification failure,
    /// `TerminalState::ResourceExhausted`, or a missing/contradictory worker
    /// result file).
    pub verified_binary_sha256: Option<Digest>,
    pub argv: Vec<String>,
    pub job_id: Option<JobId>,
    pub terminal_state: Option<TerminalState>,
    /// Checker exit code when reported; left `None` under
    /// `TerminalState::ResourceExhausted`.
    pub exit_code: Option<i32>,
    /// Checker termination signal when reported; left `None` under
    /// `TerminalState::ResourceExhausted` (inspect
    /// `host_record.termination_signal` for any host-observed worker signal).
    pub signal: Option<i32>,
    pub stdout: String,
    pub stdout_truncated: bool,
    pub stderr: String,
    pub stderr_truncated: bool,
    pub zero_declarations: bool,
    /// Diagnostic-only flag populated from the untrusted worker's post-spawn
    /// `create_new(true)` launch marker (`checker.launched`); never
    /// participates in exit-code classification, synthesis, or acceptance.
    pub checker_launched: bool,
    pub resource_usage: CheckerResourceUsage,
    pub diagnostic_notes: Vec<String>,
    pub cleanup_errors: Vec<String>,
    #[cfg(target_os = "linux")]
    pub host_record: Option<HostJobRecord>,
}

/// Complete report of a non-cancelled, post-check-reverified dual-checker run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DualCheckReport {
    pub proof_sha256: Digest,
    pub seal_digest: Digest,
    pub parent_job_id: JobId,
    /// Terminal state of the composite checking parent `P`.
    ///
    /// When the runner converges an uncommitted `P`, it cancels `P` with
    /// `CancelReason::SessionClosed` as a fixed placeholder reason; that does
    /// not mean the caller's session was closed. Inspect `CheckRunOutcome`,
    /// `synthesis`, and per-checker `diagnostic_notes` for the real cause.
    pub parent_terminal: TerminalState,
    pub conclusion_committed: bool,
    pub synthesis: SynthesisResult,
    pub con_ron: CheckerRunRecord,
    pub leanchecker_paranoid: CheckerRunRecord,
}

/// Three-way top-level outcome of a serial dual-checker run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckRunOutcome {
    /// Both checkers finished serially and post-check handoff reverification succeeded.
    Synthesized(Box<DualCheckReport>),
    /// Post-check reverification failed; parent conclusion was never committed.
    Invalidated {
        error: SealError,
        cleanup_errors: Vec<String>,
    },
    /// Whole-run cancellation stopped checking before completion; no synthesis occurred.
    Cancelled {
        detail: CancelDetail,
        cleanup_errors: Vec<String>,
    },
}

/// Single-checker classification returned by [`SingleCheckReport`].
///
/// Intentionally carries no [`SynthesisResult`] and no combined acceptance verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SingleCheckerVerdict {
    ConRon(ConRonOutcome),
    LeanCheckerParanoid(ParanoidOutcome),
}

/// Report of a single-checker measurement or diagnostic run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SingleCheckReport {
    pub proof_sha256: Digest,
    pub seal_digest: Digest,
    pub verdict: SingleCheckerVerdict,
    pub record: CheckerRunRecord,
}

/// Three-way outcome of a single-checker run over a sealed [`CheckedHandoff`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SingleCheckOutcome {
    /// Single checker finished and post-check handoff reverification succeeded.
    Completed(Box<SingleCheckReport>),
    /// Post-check reverification failed.
    Invalidated {
        error: SealError,
        cleanup_errors: Vec<String>,
    },
    /// Caller cancelled the run before completion.
    Cancelled {
        detail: CancelDetail,
        cleanup_errors: Vec<String>,
    },
}

/// Configuration, dispatch, or orchestration error returned before starting or
/// mid-run (for example, unwired dispatch or a second-checker submission error).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckRunnerError {
    /// Invalid budget, missing worker binary, or invalid static option.
    InvalidConfig(String),
    /// Caller's `HostBackend` resolver did not consume the configured `CheckDispatch` slot.
    UnwiredDispatch(String),
    /// Underlying `krino-job` submission error (for example, shut-down layer).
    JobLayerError(String),
}

impl fmt::Display for CheckRunnerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidConfig(msg) => write!(f, "invalid check runner config: {msg}"),
            Self::UnwiredDispatch(msg) => write!(f, "unwired check dispatch: {msg}"),
            Self::JobLayerError(msg) => write!(f, "job layer error: {msg}"),
        }
    }
}

impl Error for CheckRunnerError {}
