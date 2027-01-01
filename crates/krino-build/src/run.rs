//! Managed host execution of compiled native Lean binaries and interpreted
//! Lean modules (`Lean.runMain` driver and `lean --run <source>` fallback),
//! strict environment whitelisting, run admission policy, mutually exclusive
//! exit classification, and type/label isolation from proof checking.

#![forbid(unsafe_code)]

use std::fmt;
use std::path::{Path, PathBuf};

use krino_job::{
    BudgetKind, CancelReason, CompletedOutcome, ExecutionMode, FailureReason, JobBudget, JobId,
    MAX_INITIAL_STDIN_BYTES, MemoryEnforcement, SemanticError, StreamSnapshot, TeardownScope,
    TerminalState,
};

use crate::compile::{BuildError, PinnedToolchain, validate_compile_source_path};
use crate::panic::{PanicCount, PanicPolicy};

/// Fixed module driver (16 non-empty lines) for Lean 4.37.1 executing a
/// pre-elaborated module's `main` via `Lean.runMain` without re-elaborating
/// user `.lean` source files.
pub const RUN_MAIN_DRIVER_SOURCE: &str = concat!(
    "module\n",
    "\n",
    "public import Lean\n",
    "import all Lean.Shell\n",
    "\n",
    "public unsafe def main (args : List String) : IO UInt32 := do\n",
    "  match args with\n",
    "  | modStr :: rest =>\n",
    "    let userArgs := match rest with\n",
    "      | \"--\" :: tail => tail\n",
    "      | other => other\n",
    "    if let some root ← IO.getEnv \"LEAN_SYSROOT\" then\n",
    "      Lean.initSearchPath root\n",
    "    Lean.enableInitializersExecution\n",
    "    let env ← Lean.importModules #[{ module := modStr.toName }] {} (loadExts := true)\n",
    "    Lean.runMain env {} userArgs\n",
    "  | [] =>\n",
    "    return 2\n",
);

/// Caller-supplied admission policy governing whether program runs may launch.
///
/// This belongs strictly to `krino-build`'s run admission layer and is **not**
/// a third `ExecRight` tier on [`krino_job::RunRoleConfig`]. Both fields
/// default to `false` (native execution denied by default; restricted mode off).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct RunAdmissionPolicy {
    /// When `true`, unconditionally denies both native and interpreted runs.
    pub restricted_mode: bool,
    /// When `true` (and `restricted_mode` is `false`), allows native binaries.
    pub allow_native_run: bool,
}

impl RunAdmissionPolicy {
    /// Sets whether restricted mode is active.
    pub const fn with_restricted_mode(mut self, restricted: bool) -> Self {
        self.restricted_mode = restricted;
        self
    }

    /// Sets whether native compiled executables are permitted when not restricted.
    pub const fn with_allow_native_run(mut self, allow: bool) -> Self {
        self.allow_native_run = allow;
        self
    }

    /// Checks whether `mode` is permitted to launch under this policy.
    pub fn check_mode(&self, mode: &RunMode) -> Result<(), String> {
        if self.restricted_mode {
            return Err("program execution is disabled in restricted mode".to_owned());
        }
        if matches!(mode, RunMode::NativeCompiled { .. }) && !self.allow_native_run {
            return Err("native execution is denied by default admission policy".to_owned());
        }
        Ok(())
    }
}

/// Logical execution stage recorded on a [`RunRecord`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RunStage {
    /// Elaboration of Lean source (merged with `Interpret` in `InterpretedSource`).
    Elaborate,
    /// Interpreted execution through the Lean IR interpreter.
    Interpret,
    /// Direct execution of a compiled native binary.
    NativeRun,
}

impl RunStage {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Elaborate => "elaborate",
            Self::Interpret => "interpret",
            Self::NativeRun => "native_run",
        }
    }
}

impl fmt::Display for RunStage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Execution mode for a managed host run request.
///
/// Interpreted execution is not compilation; `InterpretedSource` merges
/// [`RunStage::Elaborate`] and [`RunStage::Interpret`] in a single `lean --run`
/// process and records that merge in [`RunRecord::merged_stages`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RunMode {
    /// Executes a compiled native ELF binary.
    ///
    /// `manifest_sha256` is optional caller-declared metadata and is **not**
    /// re-verified against a build manifest file on disk; by contrast,
    /// [`RunRecord::binary_sha256`] is computed directly from the regular
    /// binary file's contents before launch. Because hashing happens before
    /// process execution, `binary_sha256` does not prove the kernel `exec`s
    /// the exact same bytes if the file is modified or replaced in the
    /// pre-launch TOCTOU window on the A0 host bench.
    NativeCompiled {
        binary_path: PathBuf,
        manifest_sha256: Option<String>,
    },
    /// Executes a pre-elaborated module (`.olean*` and, for `module` files,
    /// `.ir` / `.ir.sig`) via `Lean.runMain` without user `.lean` source files.
    ///
    /// `prepare_run_command` binds this mode's `SnapshotDigest` only to the
    /// requested `module_name` and does **not** hash module artifact or
    /// transitive dependency file contents.
    InterpretedRunMain {
        module_name: String,
        olean_dir: PathBuf,
        extra_lean_paths: Vec<PathBuf>,
    },
    /// Fallback interpreted execution via `lean --run <source>`, merging
    /// elaboration and interpretation in one process.
    InterpretedSource {
        source_path: String,
        source_bytes: Vec<u8>,
        extra_lean_paths: Vec<PathBuf>,
    },
}

impl RunMode {
    /// Returns the canonical mode tag recorded on [`RunRecord`].
    pub const fn mode_tag(&self) -> &'static str {
        match self {
            Self::NativeCompiled { .. } => "native_compiled",
            Self::InterpretedRunMain { .. } => "interpreted_run_main",
            Self::InterpretedSource { .. } => "interpreted_source",
        }
    }

    /// Returns the logical stages merged in a single run of this mode.
    pub fn merged_stages(&self) -> Vec<RunStage> {
        match self {
            Self::NativeCompiled { .. } => vec![RunStage::NativeRun],
            Self::InterpretedRunMain { .. } => vec![RunStage::Interpret],
            Self::InterpretedSource { .. } => vec![RunStage::Elaborate, RunStage::Interpret],
        }
    }
}

/// Request for a managed host program execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunRequest {
    pub mode: RunMode,
    pub args: Vec<String>,
    pub initial_stdin: Option<Vec<u8>>,
    pub budget: JobBudget,
    pub panic_policy: PanicPolicy,
    pub admission: RunAdmissionPolicy,
    pub stack_size_kb: Option<u32>,
}

impl RunRequest {
    /// Creates a run request with default [`PanicPolicy::Continue`] and
    /// restrictive default [`RunAdmissionPolicy`].
    pub fn new(mode: RunMode, budget: JobBudget) -> Self {
        Self {
            mode,
            args: Vec::new(),
            initial_stdin: None,
            budget,
            panic_policy: PanicPolicy::Continue,
            admission: RunAdmissionPolicy::default(),
            stack_size_kb: None,
        }
    }

    pub fn with_args(mut self, args: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.args = args.into_iter().map(Into::into).collect();
        self
    }

    pub fn with_initial_stdin(mut self, bytes: impl Into<Vec<u8>>) -> Self {
        self.initial_stdin = Some(bytes.into());
        self
    }

    pub const fn with_panic_policy(mut self, policy: PanicPolicy) -> Self {
        self.panic_policy = policy;
        self
    }

    pub const fn with_admission(mut self, admission: RunAdmissionPolicy) -> Self {
        self.admission = admission;
        self
    }

    pub const fn with_stack_size_kb(mut self, kb: Option<u32>) -> Self {
        self.stack_size_kb = kb;
        self
    }
}

/// Mutually exclusive exit classification for a managed program execution.
///
/// `StackOverflow`, `InternalPanic`, and `UncaughtException` are stderr
/// heuristics applied only on non-zero exit / crash; exit code `0` always
/// classifies as [`ExitReason::Exited`]`(0)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExitReason {
    /// Process exited normally with the given exit code.
    Exited(i32),
    /// Exit code `1` with an `uncaught exception: ` line on stderr (heuristic).
    UncaughtException { message: String },
    /// Exit code `1` or crash with an `INTERNAL PANIC: ` line on stderr (heuristic).
    InternalPanic { message: String },
    /// Crash with `Stack overflow detected. Aborting.` or exit code `1` with
    /// `deep recursion was detected at 'interpreter'` on stderr (heuristic).
    StackOverflow,
    /// Terminated by a POSIX signal observed by the host backend.
    Signaled { signal: Option<i32> },
    /// Stopped because a job resource budget was exceeded.
    BudgetExceeded(BudgetKind),
    /// Cancelled or stopped before completion.
    Stopped(CancelReason),
    /// Refused before launching any worker process.
    LaunchRefused { reason: String },
    /// Worker infrastructure, protocol, or unattributed crash failure.
    WorkerLost { reason: FailureReason },
}

fn find_line_after_prefix(stderr: &str, prefix: &str) -> Option<String> {
    stderr.lines().find_map(|line| {
        line.trim_end_matches('\r')
            .strip_prefix(prefix)
            .map(str::to_owned)
    })
}

/// Classifies a completed `krino-job` terminal state, optional POSIX signal,
/// and captured stderr into a mutually exclusive [`ExitReason`].
///
/// Precedence guarantees that [`CompletedOutcome::Succeeded`] (exit code `0`)
/// always returns [`ExitReason::Exited`]`(0)` regardless of stderr text.
pub fn classify_exit_reason(
    terminal: TerminalState,
    termination_signal: Option<i32>,
    stderr: &str,
) -> ExitReason {
    match terminal {
        TerminalState::Cancelled(detail) => ExitReason::Stopped(detail.reason),
        TerminalState::ResourceExhausted(detail) => ExitReason::BudgetExceeded(detail.kind),
        TerminalState::Completed(CompletedOutcome::Succeeded(_)) => ExitReason::Exited(0),
        TerminalState::Completed(CompletedOutcome::SemanticError(SemanticError::NonZeroExit(
            code,
        ))) => {
            if code == 1 {
                if stderr.contains("deep recursion was detected at 'interpreter'") {
                    return ExitReason::StackOverflow;
                }
                if let Some(message) = find_line_after_prefix(stderr, "INTERNAL PANIC: ") {
                    return ExitReason::InternalPanic { message };
                }
                if let Some(message) = find_line_after_prefix(stderr, "uncaught exception: ") {
                    return ExitReason::UncaughtException { message };
                }
            }
            ExitReason::Exited(code)
        }
        TerminalState::Failed(FailureReason::WorkerCrash) => {
            if stderr.contains("Stack overflow detected. Aborting.") {
                return ExitReason::StackOverflow;
            }
            if let Some(message) = find_line_after_prefix(stderr, "INTERNAL PANIC: ") {
                return ExitReason::InternalPanic { message };
            }
            if let Some(sig) = termination_signal {
                return ExitReason::Signaled { signal: Some(sig) };
            }
            ExitReason::WorkerLost {
                reason: FailureReason::WorkerCrash,
            }
        }
        TerminalState::Failed(reason) => ExitReason::WorkerLost { reason },
        TerminalState::Completed(_) => ExitReason::WorkerLost {
            reason: FailureReason::ProtocolError,
        },
    }
}

/// Execution record for a managed program run.
///
/// Strictly distinct from [`crate::CompileOutcome`] and from proof-check
/// conclusions: there are no conversions between them, program output is
/// marked non-terminal (`non_terminal_output == true`), and a run never
/// authorizes check-conclusion submission (`may_submit_conclusion == false`).
///
/// Field notes:
/// - `teardown_scope` is `None` on pre-launch refusal
///   ([`ExitReason::LaunchRefused`], when no process was spawned) and
///   `Some(scope)` whenever a job was submitted to `HostBackend`.
/// - `memory_enforcement`, `teardown_note`, and `core_dump_caveat` forward
///   host-backend honesty diagnostics (`None` on pre-launch refusal).
/// - `binary_sha256` is computed directly from the regular native binary file's
///   contents before launch (`Some(hex)` for [`RunMode::NativeCompiled`],
///   `None` for interpreted or refused runs). Because it is computed before
///   process launch, it does not prove the kernel `exec`s the exact same bytes
///   if the file is modified or replaced between hashing and execution
///   (pre-launch TOCTOU window on the A0 host bench).
/// - `manifest_sha256` is caller-declared metadata forwarded from
///   [`RunMode::NativeCompiled`] and is not re-verified against a build
///   manifest file on disk.
///
/// ```compile_fail,E0277
/// use krino_build::{CompileOutcome, RunRecord};
///
/// fn run_to_compile(r: RunRecord) -> CompileOutcome {
///     r.into()
/// }
/// ```
///
/// ```compile_fail,E0277
/// use krino_build::{CompileOutcome, RunRecord};
///
/// fn compile_to_run(c: CompileOutcome) -> RunRecord {
///     c.into()
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunRecord {
    pub mode: String,
    pub merged_stages: Vec<RunStage>,
    pub exit: ExitReason,
    pub terminal: Option<TerminalState>,
    pub job_id: Option<JobId>,
    pub execution_mode: ExecutionMode,
    /// `None` on pre-launch refusal; `Some(scope)` once submitted to a host backend.
    pub teardown_scope: Option<TeardownScope>,
    /// Memory-budget enforcement status reported by `HostBackend` (`None` on pre-launch refusal).
    pub memory_enforcement: Option<MemoryEnforcement>,
    /// Optional teardown or spawn diagnostic note from `HostBackend`.
    pub teardown_note: Option<String>,
    pub panic_policy: PanicPolicy,
    pub panic_count: PanicCount,
    pub termination_signal: Option<i32>,
    pub core_dumped: Option<bool>,
    /// Non-`None` when core-dump suppression cannot be verified or guaranteed
    /// (piped `core_pattern` with parent hard `RLIMIT_CORE == 0`, unreadable
    /// `/proc/sys/kernel/core_pattern`, or an `@` abstract socket target).
    pub core_dump_caveat: Option<String>,
    pub stdout: Option<StreamSnapshot>,
    pub stderr: Option<StreamSnapshot>,
    /// Content SHA-256 of the regular native binary measured before launch (`None` for interpreted/refused; subject to pre-launch TOCTOU).
    pub binary_sha256: Option<String>,
    /// Caller-declared build manifest SHA-256 (not re-verified against a manifest file on disk).
    pub manifest_sha256: Option<String>,
    /// Always `true`: program stdout/stderr are non-terminal output, never proof verdicts.
    pub non_terminal_output: bool,
    /// Always `false`: program runs never submit proof check conclusions.
    pub may_submit_conclusion: bool,
}

impl RunRecord {
    /// Constructs a pre-launch refusal record with zero worker execution.
    pub fn launch_refused(req: &RunRequest, reason: impl Into<String>) -> Self {
        let manifest_sha256 = match &req.mode {
            RunMode::NativeCompiled {
                manifest_sha256, ..
            } => manifest_sha256.clone(),
            _ => None,
        };
        Self {
            mode: req.mode.mode_tag().to_owned(),
            merged_stages: req.mode.merged_stages(),
            exit: ExitReason::LaunchRefused {
                reason: reason.into(),
            },
            terminal: None,
            job_id: None,
            execution_mode: ExecutionMode::HostSimulated,
            teardown_scope: None,
            memory_enforcement: None,
            teardown_note: None,
            panic_policy: req.panic_policy,
            panic_count: PanicCount::default(),
            termination_signal: None,
            core_dumped: None,
            core_dump_caveat: None,
            stdout: None,
            stderr: None,
            binary_sha256: None,
            manifest_sha256,
            non_terminal_output: true,
            may_submit_conclusion: false,
        }
    }

    /// Returns a program-only status label that never uses proof-check phrases.
    pub const fn status_label(&self) -> &'static str {
        match &self.exit {
            ExitReason::Exited(0) => "program exited (0)",
            ExitReason::Exited(_) => "program exited (non-zero)",
            ExitReason::UncaughtException { .. } => "program threw uncaught exception",
            ExitReason::InternalPanic { .. } => "program aborted with internal panic",
            ExitReason::StackOverflow => "program hit stack overflow",
            ExitReason::Signaled { .. } => "program terminated by signal",
            ExitReason::BudgetExceeded(_) => "program exceeded budget",
            ExitReason::Stopped(_) => "program stopped",
            ExitReason::LaunchRefused { .. } => "program launch refused",
            ExitReason::WorkerLost { .. } => "program worker lost",
        }
    }
}

fn bad_run_req(msg: impl fmt::Display) -> BuildError {
    BuildError::InvalidRequest(msg.to_string())
}

/// Validates a Lean module name (`A` or `A.B`) for `InterpretedRunMain` and
/// `elaborate_unit_for_interpret`.
pub fn validate_module_name(name: &str) -> Result<(), BuildError> {
    if name.is_empty() || name.starts_with('.') || name.ends_with('.') {
        return Err(bad_run_req(format!("invalid module name '{name}'")));
    }
    for seg in name.split('.') {
        if seg.is_empty()
            || seg.starts_with('-')
            || !seg
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
        {
            return Err(bad_run_req(format!("invalid module name '{name}'")));
        }
    }
    Ok(())
}

fn join_lean_path(paths: &[&Path]) -> Result<String, BuildError> {
    let mut parts = Vec::with_capacity(paths.len());
    for p in paths {
        let s = p
            .to_str()
            .ok_or_else(|| bad_run_req("LEAN_PATH entry must be valid UTF-8"))?;
        if s.is_empty() || s.contains(':') || s.contains('\0') {
            return Err(bad_run_req(format!("invalid LEAN_PATH entry '{s}'")));
        }
        parts.push(s);
    }
    Ok(parts.join(":"))
}

/// Builds the strict whitelisted `extra_env` entries for a run request.
///
/// - Native runs receive `LEAN_BACKTRACE=0`, optional `LEAN_ABORT_ON_PANIC=1`
///   (only under [`PanicPolicy::Terminate`]), and optional `LEAN_STACK_SIZE_KB`.
///   `LEAN_SYSROOT` and `LEAN_PATH` are strictly omitted for native runs.
/// - Interpreted runs additionally receive `LEAN_SYSROOT` and `LEAN_PATH`.
pub fn build_run_env(
    tc: Option<&PinnedToolchain>,
    req: &RunRequest,
) -> Result<Vec<(String, String)>, BuildError> {
    let mut env = vec![("LEAN_BACKTRACE".to_owned(), "0".to_owned())];
    if req.panic_policy == PanicPolicy::Terminate {
        env.push(("LEAN_ABORT_ON_PANIC".to_owned(), "1".to_owned()));
    }
    if let Some(kb) = req.stack_size_kb {
        if kb == 0 {
            return Err(bad_run_req("stack_size_kb must be non-zero"));
        }
        env.push(("LEAN_STACK_SIZE_KB".to_owned(), kb.to_string()));
    }
    match &req.mode {
        RunMode::NativeCompiled { .. } => {}
        RunMode::InterpretedRunMain {
            olean_dir,
            extra_lean_paths,
            ..
        } => {
            let tc = tc.ok_or_else(|| bad_run_req("interpreted run requires a PinnedToolchain"))?;
            let sysroot = tc
                .dir()
                .to_str()
                .ok_or_else(|| bad_run_req("toolchain dir must be valid UTF-8"))?;
            let mut dirs: Vec<&Path> = Vec::with_capacity(1 + extra_lean_paths.len());
            dirs.push(olean_dir.as_path());
            for extra in extra_lean_paths {
                dirs.push(extra.as_path());
            }
            let lean_path = join_lean_path(&dirs)?;
            env.push(("LEAN_SYSROOT".to_owned(), sysroot.to_owned()));
            env.push(("LEAN_PATH".to_owned(), lean_path));
        }
        RunMode::InterpretedSource {
            extra_lean_paths, ..
        } => {
            let tc = tc.ok_or_else(|| bad_run_req("interpreted run requires a PinnedToolchain"))?;
            let sysroot = tc
                .dir()
                .to_str()
                .ok_or_else(|| bad_run_req("toolchain dir must be valid UTF-8"))?;
            env.push(("LEAN_SYSROOT".to_owned(), sysroot.to_owned()));
            if !extra_lean_paths.is_empty() {
                let dirs: Vec<&Path> = extra_lean_paths.iter().map(PathBuf::as_path).collect();
                env.push(("LEAN_PATH".to_owned(), join_lean_path(&dirs)?));
            }
        }
    }
    Ok(env)
}

/// Validates a [`RunRequest`] (budget, stdin bound, NUL-free args, and
/// absolute mode-specific paths).
pub fn validate_run_request(
    tc: Option<&PinnedToolchain>,
    req: &RunRequest,
) -> Result<(), BuildError> {
    req.budget.validate().map_err(bad_run_req)?;
    if let Some(tc) = tc
        && !tc.dir().is_absolute()
    {
        return Err(bad_run_req("toolchain directory path must be absolute"));
    }
    if req.args.iter().any(|arg| arg.contains('\0')) {
        return Err(bad_run_req("run argument must not contain NUL"));
    }
    if let Some(stdin) = &req.initial_stdin
        && stdin.len() > MAX_INITIAL_STDIN_BYTES
    {
        return Err(bad_run_req(format!(
            "initial_stdin size ({}) exceeds MAX_INITIAL_STDIN_BYTES ({MAX_INITIAL_STDIN_BYTES})",
            stdin.len()
        )));
    }
    match &req.mode {
        RunMode::NativeCompiled { binary_path, .. } => {
            if binary_path.as_os_str().is_empty() || !binary_path.is_absolute() {
                return Err(bad_run_req("native binary_path must be absolute"));
            }
        }
        RunMode::InterpretedRunMain {
            module_name,
            olean_dir,
            extra_lean_paths,
        } => {
            validate_module_name(module_name)?;
            if !olean_dir.is_absolute() {
                return Err(bad_run_req("interpreted olean_dir must be absolute"));
            }
            if extra_lean_paths.iter().any(|p| !p.is_absolute()) {
                return Err(bad_run_req("extra_lean_paths entries must be absolute"));
            }
        }
        RunMode::InterpretedSource {
            source_path,
            source_bytes,
            extra_lean_paths,
        } => {
            let _ = validate_compile_source_path(source_path)?;
            if std::str::from_utf8(source_bytes).is_err() {
                return Err(bad_run_req("source_bytes must be valid UTF-8"));
            }
            if extra_lean_paths.iter().any(|p| !p.is_absolute()) {
                return Err(bad_run_req("extra_lean_paths entries must be absolute"));
            }
        }
    }
    let _ = build_run_env(tc, req)?;
    Ok(())
}

#[cfg(target_os = "linux")]
use crate::{
    panic::lean_panic_prefix_vecs,
    sha256::{FileHashError, sha256_bytes, sha256_regular_file_bounded},
};
#[cfg(target_os = "linux")]
use krino_job::{
    CgroupPolicy, CompileRoleConfig, HostBackend, HostBackendConfig, HostCommandSpec, JobBackend,
    JobClock, JobLayer, JobSpec, OutputLimits, RunRoleConfig, SessionId, SnapshotDigest,
    StreamLimit, Versions, WorkerBudgetEnv, WorkerRoleConfig, parse_digest_hex,
};
#[cfg(target_os = "linux")]
use std::{
    cell::RefCell,
    fs::{self, OpenOptions},
    io::{self, Read, Write},
    os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt},
    rc::Rc,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

/// Default upper byte ceiling when hashing a native binary before launch (512 MiB).
pub const DEFAULT_MAX_RUN_BINARY_BYTES: u64 = 512 * 1024 * 1024;

#[cfg(target_os = "linux")]
const MODULE_ARTIFACT_EXTS: &[&str] = &[
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ir",
    ".ir.sig",
];

#[cfg(target_os = "linux")]
static RUN_SCRATCH_SEQ: AtomicU64 = AtomicU64::new(1);

/// Options controlling Linux host execution via `krino-job`.
#[cfg(target_os = "linux")]
#[derive(Clone, Debug)]
pub struct HostRunOptions {
    pub cgroup_policy: CgroupPolicy,
    pub scratch_parent: Option<PathBuf>,
    pub working_dir: Option<PathBuf>,
    pub output_limits: OutputLimits,
    /// Upper byte ceiling enforced when hashing a regular native binary before launch.
    pub max_binary_bytes: u64,
    /// Upper byte ceiling per module artifact when elaborating for interpreted runs.
    pub max_interpret_artifact_bytes: u64,
    /// When `true`, unconditionally refuses program runs and pre-interpretation elaboration.
    pub restricted_mode: bool,
}

#[cfg(target_os = "linux")]
impl HostRunOptions {
    /// Sets whether restricted mode is active for host runs and
    /// pre-interpretation elaboration.
    pub const fn with_restricted_mode(mut self, restricted: bool) -> Self {
        self.restricted_mode = restricted;
        self
    }
}

#[cfg(target_os = "linux")]
impl Default for HostRunOptions {
    fn default() -> Self {
        let s = StreamLimit::new(256 << 10);
        Self {
            cgroup_policy: CgroupPolicy::AutoWithFallback,
            scratch_parent: None,
            working_dir: None,
            output_limits: OutputLimits::new(s, 256, 4096, 64, 4096, 100),
            max_binary_bytes: DEFAULT_MAX_RUN_BINARY_BYTES,
            max_interpret_artifact_bytes: crate::compile::DEFAULT_MAX_ARTIFACT_BYTES,
            restricted_mode: false,
        }
    }
}

#[cfg(target_os = "linux")]
fn validate_host_run_options(opts: &HostRunOptions) -> Result<(), BuildError> {
    if let Some(parent) = &opts.scratch_parent
        && !parent.is_absolute()
    {
        return Err(bad_run_req("scratch_parent must be absolute"));
    }
    if let Some(wd) = &opts.working_dir
        && !wd.is_absolute()
    {
        return Err(bad_run_req("working_dir must be absolute"));
    }
    Ok(())
}

#[cfg(target_os = "linux")]
pub(crate) struct ScratchGuard(Option<PathBuf>);

#[cfg(target_os = "linux")]
impl ScratchGuard {
    pub(crate) fn new(dir: PathBuf) -> Self {
        Self(Some(dir))
    }

    pub(crate) fn path(&self) -> &Path {
        self.0.as_deref().expect("active scratch dir")
    }

    pub(crate) fn disarm(mut self) -> PathBuf {
        self.0.take().expect("active scratch dir")
    }

    pub(crate) fn cleanup_now(mut self, prior: Option<&BuildError>) -> Result<(), BuildError> {
        let Some(dir) = self.0.take() else {
            return Ok(());
        };
        if let Err(err) = fs::remove_dir_all(&dir)
            && err.kind() != io::ErrorKind::NotFound
        {
            let msg = match prior {
                Some(p) => format!("clean '{}': {err} (after prior error: {p})", dir.display()),
                None => format!("clean '{}': {err}", dir.display()),
            };
            return Err(BuildError::Io(io::Error::new(err.kind(), msg)));
        }
        Ok(())
    }
}

#[cfg(target_os = "linux")]
impl Drop for ScratchGuard {
    fn drop(&mut self) {
        if let Some(dir) = self.0.take() {
            let _ = fs::remove_dir_all(dir);
        }
    }
}

#[cfg(target_os = "linux")]
pub(crate) fn make_run_scratch(
    parent_opt: Option<&Path>,
    tag: &str,
) -> Result<PathBuf, BuildError> {
    let tmp = std::env::temp_dir();
    let parent = parent_opt.unwrap_or(&tmp);
    let ns = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let seq = RUN_SCRATCH_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = parent.join(format!("krino-{tag}-{}-{seq}-{ns:x}", std::process::id()));
    if !dir.is_absolute() {
        return Err(bad_run_req("run scratch directory path must be absolute"));
    }
    if dir.to_str().is_none() {
        return Err(bad_run_req(
            "run scratch directory path must be valid UTF-8",
        ));
    }
    fs::DirBuilder::new().mode(0o700).create(&dir)?;
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700))?;
    Ok(dir)
}

/// Command slot paired with a [`HostBackend`] created by [`create_run_backend`].
#[cfg(target_os = "linux")]
#[derive(Clone, Debug)]
pub struct RunCommandSlot(Rc<RefCell<Option<HostCommandSpec>>>);

/// Creates a Linux [`HostBackend`] and its companion [`RunCommandSlot`] for
/// driving managed program runs through [`JobLayer`].
#[cfg(target_os = "linux")]
pub fn create_run_backend<C: JobClock>(
    clock: &C,
    opts: &HostRunOptions,
) -> Result<(HostBackend, RunCommandSlot), BuildError> {
    let slot = Rc::new(RefCell::new(None));
    let cb = Rc::clone(&slot);
    let cfg = HostBackendConfig::new(opts.cgroup_policy, opts.output_limits);
    let backend = HostBackend::new(clock.fork(), cfg, move |_| {
        cb.borrow_mut().take().expect("run command spec")
    })?;
    Ok((backend, RunCommandSlot(slot)))
}

/// Prepared host run specification ready to submit to [`JobLayer`].
#[cfg(target_os = "linux")]
#[derive(Debug)]
pub struct PreparedHostRun {
    spec: HostCommandSpec,
    mode_tag: &'static str,
    merged_stages: Vec<RunStage>,
    panic_policy: PanicPolicy,
    budget: JobBudget,
    binary_sha256: Option<String>,
    manifest_sha256: Option<String>,
    digest: SnapshotDigest,
    scratch_dir: Option<PathBuf>,
}

#[cfg(target_os = "linux")]
impl PreparedHostRun {
    /// Returns a read-only reference to the prepared [`HostCommandSpec`].
    pub const fn spec(&self) -> &HostCommandSpec {
        &self.spec
    }

    /// Returns a mutable handle to the prepared [`HostCommandSpec`].
    ///
    /// Mutating the command after [`prepare_run_command`] invalidates
    /// pre-launch admission checks, execute-bit checks, and pre-launch digests
    /// (`binary_sha256`, `SnapshotDigest`); intended only for host test
    /// wrappers.
    #[doc(hidden)]
    pub fn spec_mut_unchecked(&mut self) -> &mut HostCommandSpec {
        &mut self.spec
    }

    /// Returns the [`SnapshotDigest`] prepared for this run.
    pub const fn snapshot_digest(&self) -> SnapshotDigest {
        self.digest
    }
}

#[cfg(target_os = "linux")]
impl Drop for PreparedHostRun {
    fn drop(&mut self) {
        if let Some(dir) = self.scratch_dir.take() {
            let _ = fs::remove_dir_all(dir);
        }
    }
}

/// Handle to an active run job submitted to [`JobLayer`].
#[cfg(target_os = "linux")]
#[derive(Debug)]
pub struct PendingHostRun {
    pub job_id: JobId,
    mode_tag: &'static str,
    merged_stages: Vec<RunStage>,
    panic_policy: PanicPolicy,
    binary_sha256: Option<String>,
    manifest_sha256: Option<String>,
    scratch_dir: Option<PathBuf>,
    finalized: bool,
}

#[cfg(target_os = "linux")]
impl PendingHostRun {
    /// Returns the active private scratch directory path, if not yet removed.
    pub fn scratch_dir(&self) -> Option<&Path> {
        self.scratch_dir.as_deref()
    }
}

#[cfg(target_os = "linux")]
impl Drop for PendingHostRun {
    fn drop(&mut self) {
        if let Some(dir) = self.scratch_dir.take() {
            let _ = fs::remove_dir_all(dir);
        }
    }
}

/// Enforces `req.admission`, validates `req` and `opts`, prepares any private
/// driver/source scratch files, computes pre-launch digests, and returns a
/// [`PreparedHostRun`] ready for [`submit_prepared_run`].
///
/// Admission refusal returns [`BuildError::LaunchRefused`] before touching the
/// filesystem or creating any scratch directory. For [`RunMode::NativeCompiled`]
/// and [`RunMode::InterpretedSource`], the `SnapshotDigest` binds binary/source
/// bytes before launch (for native binaries, `binary_sha256` and the execute-bit
/// check are subject to a pre-launch TOCTOU window on the A0 host bench if the
/// file is modified or replaced before `exec`). For
/// [`RunMode::InterpretedRunMain`], the `SnapshotDigest` identifies only the
/// requested `module_name` and does not bind module artifact or transitive
/// dependency file contents. Any error after creating the scratch directory
/// removes the directory before returning and reports removal failure honestly.
#[cfg(target_os = "linux")]
pub fn prepare_run_command(
    tc: Option<&PinnedToolchain>,
    req: &RunRequest,
    opts: &HostRunOptions,
) -> Result<PreparedHostRun, BuildError> {
    let effective_admission = req
        .admission
        .with_restricted_mode(req.admission.restricted_mode || opts.restricted_mode);
    if let Err(reason) = effective_admission.check_mode(&req.mode) {
        return Err(BuildError::LaunchRefused(Box::new(
            RunRecord::launch_refused(req, reason),
        )));
    }
    validate_run_request(tc, req)?;
    validate_host_run_options(opts)?;
    let env = build_run_env(tc, req)?;
    let budget_args = WorkerBudgetEnv::from_budget(&req.budget)
        .map_err(bad_run_req)?
        .cli_args();
    let guard = ScratchGuard::new(make_run_scratch(opts.scratch_parent.as_deref(), "run")?);
    let scratch = guard.path().to_path_buf();

    let built = (|| -> Result<_, BuildError> {
        let wd = opts.working_dir.clone().unwrap_or_else(|| scratch.clone());
        let (program, args, digest, binary_sha256, manifest_sha256) = match &req.mode {
            RunMode::NativeCompiled {
                binary_path,
                manifest_sha256,
            } => {
                let (_, hex) = sha256_regular_file_bounded(binary_path, opts.max_binary_bytes)
                    .map_err(|e| match e {
                        FileHashError::Io { source, .. } => BuildError::Io(source),
                        other => bad_run_req(other),
                    })?;
                let meta = fs::symlink_metadata(binary_path)?;
                if !meta.is_file() || (meta.permissions().mode() & 0o111) == 0 {
                    return Err(bad_run_req(format!(
                        "native binary '{}' is not executable",
                        binary_path.display()
                    )));
                }
                let dig = parse_digest_hex(&hex).map_err(|e| {
                    bad_run_req(format!("computed binary SHA-256 digest malformed: {e}"))
                })?;
                (
                    binary_path.clone(),
                    req.args.clone(),
                    dig,
                    Some(hex),
                    manifest_sha256.clone(),
                )
            }
            RunMode::InterpretedRunMain { module_name, .. } => {
                let tc = tc.expect("validated toolchain");
                let driver_path = scratch.join("KrinoRunMain.lean");
                let mut f = OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(&driver_path)?;
                f.write_all(RUN_MAIN_DRIVER_SOURCE.as_bytes())?;
                let driver_str = driver_path
                    .to_str()
                    .ok_or_else(|| bad_run_req("driver path must be valid UTF-8"))?
                    .to_owned();
                let mut argv = budget_args;
                argv.push("--run".to_owned());
                argv.push(driver_str);
                argv.push(module_name.clone());
                argv.push("--".to_owned());
                argv.extend(req.args.iter().cloned());
                let dig = SnapshotDigest::new(sha256_bytes(module_name.as_bytes()));
                (tc.dir().join("bin").join("lean"), argv, dig, None, None)
            }
            RunMode::InterpretedSource {
                source_path,
                source_bytes,
                ..
            } => {
                let tc = tc.expect("validated toolchain");
                let src_file = scratch.join(source_path);
                if let Some(p) = src_file.parent()
                    && p != scratch
                {
                    fs::DirBuilder::new()
                        .recursive(true)
                        .mode(0o700)
                        .create(p)?;
                }
                let mut f = OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(&src_file)?;
                f.write_all(source_bytes)?;
                let src_str = src_file
                    .to_str()
                    .ok_or_else(|| bad_run_req("source path must be valid UTF-8"))?
                    .to_owned();
                let mut argv = budget_args;
                argv.push("--run".to_owned());
                argv.push(src_str);
                argv.extend(req.args.iter().cloned());
                let dig = SnapshotDigest::new(sha256_bytes(source_bytes));
                (tc.dir().join("bin").join("lean"), argv, dig, None, None)
            }
        };

        let mut spec = HostCommandSpec::new(program)
            .with_args(args)
            .with_forward_budget_args(false)
            .with_parse_sideband_report(false)
            .with_working_dir(wd)
            .with_extra_env(env)
            .with_stderr_line_prefixes(lean_panic_prefix_vecs());
        if let Some(stdin) = &req.initial_stdin {
            spec = spec.with_initial_stdin(stdin.clone());
        }
        Ok((spec, digest, binary_sha256, manifest_sha256))
    })();

    match built {
        Ok((spec, digest, binary_sha256, manifest_sha256)) => Ok(PreparedHostRun {
            spec,
            mode_tag: req.mode.mode_tag(),
            merged_stages: req.mode.merged_stages(),
            panic_policy: req.panic_policy,
            budget: req.budget,
            binary_sha256,
            manifest_sha256,
            digest,
            scratch_dir: Some(guard.disarm()),
        }),
        Err(err) => {
            guard.cleanup_now(Some(&err))?;
            Err(err)
        }
    }
}

/// Submits a [`PreparedHostRun`] onto `layer` under `WorkerRoleConfig::Run`,
/// using the budget validated and bound when `prepared` was created.
#[cfg(target_os = "linux")]
pub fn submit_prepared_run<C: JobClock>(
    layer: &mut JobLayer<HostBackend, C>,
    slot: &RunCommandSlot,
    session: SessionId,
    mut prepared: PreparedHostRun,
) -> Result<PendingHostRun, BuildError> {
    *slot.0.borrow_mut() = Some(prepared.spec.clone());
    let job_id = match layer.submit_single(
        JobSpec::single(session, Versions::new(1, 0, 0)),
        WorkerRoleConfig::Run(RunRoleConfig::new()),
        prepared.budget,
        prepared.digest,
    ) {
        Ok(id) => id,
        Err(submit_err) => {
            let _ = slot.0.borrow_mut().take();
            if let Some(dir) = prepared.scratch_dir.take()
                && let Err(clean_err) = fs::remove_dir_all(&dir)
                && clean_err.kind() != io::ErrorKind::NotFound
            {
                return Err(BuildError::Io(io::Error::new(
                    clean_err.kind(),
                    format!(
                        "submit run failed ({submit_err}) and clean '{}' failed: {clean_err}",
                        dir.display()
                    ),
                )));
            }
            return Err(bad_run_req(submit_err));
        }
    };
    Ok(PendingHostRun {
        job_id,
        mode_tag: prepared.mode_tag,
        merged_stages: std::mem::take(&mut prepared.merged_stages),
        panic_policy: prepared.panic_policy,
        binary_sha256: prepared.binary_sha256.take(),
        manifest_sha256: prepared.manifest_sha256.take(),
        scratch_dir: prepared.scratch_dir.take(),
        finalized: false,
    })
}

/// Checks admission policy, prepares, and submits a run job onto `layer`.
///
/// Returns `Ok(Err(record))` with `ExitReason::LaunchRefused` and zero launched
/// processes when `req.admission` denies the request.
#[cfg(target_os = "linux")]
pub fn submit_run_job<C: JobClock>(
    layer: &mut JobLayer<HostBackend, C>,
    slot: &RunCommandSlot,
    session: SessionId,
    tc: Option<&PinnedToolchain>,
    req: &RunRequest,
    opts: &HostRunOptions,
) -> Result<Result<PendingHostRun, RunRecord>, BuildError> {
    let prepared = match prepare_run_command(tc, req, opts) {
        Ok(p) => p,
        Err(BuildError::LaunchRefused(rec)) => return Ok(Err(*rec)),
        Err(err) => return Err(err),
    };
    let pending = submit_prepared_run(layer, slot, session, prepared)?;
    Ok(Ok(pending))
}

/// Finalizes a terminal, settled [`PendingHostRun`] into a [`RunRecord`] and
/// removes any private run scratch directory.
///
/// Calling this before the job reaches a terminal state or before
/// `layer.backend().is_job_settled(pending.job_id)` returns `true` returns
/// [`BuildError::InvalidRequest`] without mutating `pending` or removing its
/// active scratch directory; callers driving `JobLayer` directly must poll
/// until both conditions hold. Calling it again after finalization also returns
/// [`BuildError::InvalidRequest`]. If scratch removal fails after completion,
/// returns [`BuildError::RunCleanupFailed`] carrying the completed
/// [`RunRecord`] so callers do not lose execution results.
#[cfg(target_os = "linux")]
pub fn finalize_run_record<C: JobClock>(
    layer: &mut JobLayer<HostBackend, C>,
    pending: &mut PendingHostRun,
) -> Result<RunRecord, BuildError> {
    if pending.finalized {
        return Err(bad_run_req("run job was already finalized"));
    }
    let Some(terminal) = layer.terminal(pending.job_id) else {
        return Err(bad_run_req("run job is not terminal yet"));
    };
    if !layer.backend().is_job_settled(pending.job_id) {
        return Err(bad_run_req("run job backend teardown is not settled yet"));
    }
    pending.finalized = true;
    let host_rec = layer.backend_mut().take_record(pending.job_id);
    let execution_mode = layer.backend().execution_mode();
    let teardown_scope = Some(
        host_rec
            .as_ref()
            .map_or(TeardownScope::Unconfirmed, |r| r.teardown_scope),
    );
    let memory_enforcement = host_rec.as_ref().map(|r| r.memory_enforcement.clone());
    let teardown_note = host_rec.as_ref().and_then(|r| r.teardown_note.clone());
    let termination_signal = host_rec.as_ref().and_then(|r| r.termination_signal);
    let core_dumped = host_rec.as_ref().and_then(|r| r.core_dumped);
    let core_dump_caveat = host_rec.as_ref().and_then(|r| r.core_dump_caveat.clone());
    let stdout = host_rec.as_ref().and_then(|r| r.stdout_snapshot.clone());
    let stderr = host_rec.as_ref().and_then(|r| r.stderr_snapshot.clone());
    let panic_count = stderr
        .as_ref()
        .map_or_else(PanicCount::default, PanicCount::from_stderr_snapshot);
    let stderr_text = stderr
        .as_ref()
        .map_or_else(String::new, StreamSnapshot::render_with_marker);
    let exit = classify_exit_reason(terminal, termination_signal, &stderr_text);

    let record = RunRecord {
        mode: pending.mode_tag.to_owned(),
        merged_stages: std::mem::take(&mut pending.merged_stages),
        exit,
        terminal: Some(terminal),
        job_id: Some(pending.job_id),
        execution_mode,
        teardown_scope,
        memory_enforcement,
        teardown_note,
        panic_policy: pending.panic_policy,
        panic_count,
        termination_signal,
        core_dumped,
        core_dump_caveat,
        stdout,
        stderr,
        binary_sha256: pending.binary_sha256.take(),
        manifest_sha256: pending.manifest_sha256.take(),
        non_terminal_output: true,
        may_submit_conclusion: false,
    };

    if let Some(dir) = pending.scratch_dir.take()
        && let Err(source) = fs::remove_dir_all(&dir)
        && source.kind() != io::ErrorKind::NotFound
    {
        return Err(BuildError::RunCleanupFailed {
            path: dir,
            source,
            record: Box::new(record),
        });
    }

    Ok(record)
}

#[cfg(target_os = "linux")]
pub(crate) fn shutdown_and_check_backend<C: JobClock>(
    layer: &mut JobLayer<HostBackend, C>,
) -> Option<String> {
    let unterminated = layer.shutdown();
    let rt_err = layer
        .backend()
        .runtime_dir_cleanup_error()
        .map(str::to_owned);
    let mut parts = Vec::new();
    if !unterminated.is_empty() {
        parts.push(format!(
            "unterminated jobs after shutdown: {unterminated:?}"
        ));
    }
    if let Some(err) = rt_err {
        parts.push(format!("runtime_dir cleanup failed: {err}"));
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join("; "))
    }
}

/// Runs a managed Lean program (native binary, `Lean.runMain`, or `lean --run`
/// fallback) to completion on Linux using the supplied `clock` (for example
/// [`krino_job::HostMonotonicClock::new`]).
///
/// Always shuts down its [`JobLayer`] before returning on every exit path and
/// reports any backend shutdown or `runtime_dir` cleanup failure honestly
/// without losing a completed [`RunRecord`].
#[cfg(target_os = "linux")]
pub fn run_host<C: JobClock + 'static>(
    tc: Option<&PinnedToolchain>,
    req: &RunRequest,
    opts: &HostRunOptions,
    clock: C,
) -> Result<RunRecord, BuildError> {
    let effective_admission = req
        .admission
        .with_restricted_mode(req.admission.restricted_mode || opts.restricted_mode);
    if let Err(reason) = effective_admission.check_mode(&req.mode) {
        return Ok(RunRecord::launch_refused(req, reason));
    }
    let (backend, slot) = create_run_backend(&clock, opts)?;
    let mut layer = JobLayer::new(backend, clock);
    let res = (|| -> Result<RunRecord, BuildError> {
        let session = layer.open_session().map_err(bad_run_req)?;
        let mut pending = match submit_run_job(&mut layer, &slot, session, tc, req, opts)? {
            Ok(p) => p,
            Err(refused) => return Ok(refused),
        };
        while layer.terminal(pending.job_id).is_none()
            || !layer.backend().is_job_settled(pending.job_id)
        {
            let _ = layer.poll_backend();
            layer.tick_clock();
            if layer.terminal(pending.job_id).is_none()
                || !layer.backend().is_job_settled(pending.job_id)
            {
                let _ = layer.wait_one_event();
            }
        }
        finalize_run_record(&mut layer, &mut pending)
    })();
    if let Some(detail) = shutdown_and_check_backend(&mut layer) {
        return match res {
            Ok(record) => Err(BuildError::RunCleanupFailed {
                path: PathBuf::from("<host-backend-runtime-dir>"),
                source: io::Error::other(detail),
                record: Box::new(record),
            }),
            Err(BuildError::RunCleanupFailed {
                path,
                source,
                record,
            }) => Err(BuildError::RunCleanupFailed {
                path,
                source: io::Error::other(format!("{source}; {detail}")),
                record,
            }),
            Err(prior) => Err(BuildError::Io(io::Error::other(format!(
                "{detail} (after prior error: {prior})"
            )))),
        };
    }
    res
}

#[cfg(target_os = "linux")]
fn rollback_copied_artifacts(paths: &[PathBuf]) -> Vec<String> {
    let mut errs = Vec::new();
    for p in paths {
        if let Err(e) = fs::remove_file(p)
            && e.kind() != io::ErrorKind::NotFound
        {
            errs.push(format!("rollback '{}': {e}", p.display()));
        }
    }
    errs
}

#[cfg(target_os = "linux")]
fn attach_rollback_errors(err: BuildError, rollback_errs: Vec<String>) -> BuildError {
    if rollback_errs.is_empty() {
        err
    } else {
        BuildError::Io(io::Error::other(format!(
            "{err}; {}",
            rollback_errs.join("; ")
        )))
    }
}

#[cfg(target_os = "linux")]
pub(crate) fn attach_shutdown_err(err: BuildError, shutdown_err: Option<String>) -> BuildError {
    let Some(detail) = shutdown_err else {
        return err;
    };
    match err {
        BuildError::InvalidRequest(msg) => {
            BuildError::InvalidRequest(format!("{msg} (shutdown: {detail})"))
        }
        BuildError::Io(io_err) => BuildError::Io(io::Error::new(
            io_err.kind(),
            format!("{io_err} (shutdown: {detail})"),
        )),
        other => BuildError::Io(io::Error::other(format!("{other} (shutdown: {detail})"))),
    }
}

#[cfg(target_os = "linux")]
fn copy_regular_file_bounded_create_new(
    src: &Path,
    dst: &Path,
    max_bytes: u64,
) -> Result<(), BuildError> {
    let lm = fs::symlink_metadata(src)?;
    if lm.file_type().is_symlink() || !lm.is_file() {
        return Err(bad_run_req(format!(
            "elaboration artifact '{}' is not a regular file",
            src.display()
        )));
    }
    if lm.len() > max_bytes {
        return Err(bad_run_req(format!(
            "elaboration artifact '{}' exceeds size limit ({} > {max_bytes} bytes)",
            src.display(),
            lm.len()
        )));
    }
    let mut reader = fs::File::open(src)?;
    let fm = reader.metadata()?;
    if !fm.is_file() || (fm.dev(), fm.ino()) != (lm.dev(), lm.ino()) {
        return Err(bad_run_req(format!(
            "elaboration artifact '{}' changed during open",
            src.display()
        )));
    }
    let mut writer = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o644)
        .open(dst)?;
    let mut buf = [0u8; 16 * 1024];
    let mut copied = 0u64;
    let copy_res = (|| -> Result<(), BuildError> {
        loop {
            let n = reader.read(&mut buf)?;
            if n == 0 {
                break;
            }
            copied = copied.saturating_add(n as u64);
            if copied > max_bytes {
                return Err(bad_run_req(format!(
                    "elaboration artifact '{}' exceeds size limit (> {max_bytes} bytes)",
                    src.display()
                )));
            }
            writer.write_all(&buf[..n])?;
        }
        Ok(())
    })();
    if let Err(err) = copy_res {
        drop(writer);
        let rollback_errs = rollback_copied_artifacts(&[dst.to_path_buf()]);
        return Err(attach_rollback_errors(err, rollback_errs));
    }
    Ok(())
}

/// Elaborates a single Lean source unit into `.olean*` (and `.ir`/`.ir.sig`
/// for `module` files) inside `output_dir` without leaving any `.lean` source
/// files in `output_dir`, for use with [`RunMode::InterpretedRunMain`].
///
/// Rejects relative paths, pre-existing output artifacts (regular files,
/// directories, or symlinks for any module artifact extension), symlinks in
/// scratch, unconfirmed backend teardown (refusing to copy artifacts unless
/// teardown is `ProcessTreeConfirmed` or `ProcessGroupOnly`), and artifacts
/// exceeding `opts.max_interpret_artifact_bytes`, rolling back partial copies
/// on error and preserving written artifact paths via
/// [`BuildError::ElaborateCleanupFailed`] if cleanup fails after output.
#[cfg(target_os = "linux")]
pub fn elaborate_unit_for_interpret<C: JobClock + 'static>(
    tc: &PinnedToolchain,
    module_name: &str,
    source_bytes: &[u8],
    budget: JobBudget,
    output_dir: &Path,
    opts: &HostRunOptions,
    clock: C,
) -> Result<Vec<PathBuf>, BuildError> {
    if opts.restricted_mode {
        return Err(BuildError::RestrictedModeRefused(
            "elaboration for interpreted execution is disabled in restricted mode".to_owned(),
        ));
    }
    validate_module_name(module_name)?;
    if !tc.dir().is_absolute() {
        return Err(bad_run_req("toolchain directory path must be absolute"));
    }
    if !output_dir.is_absolute() {
        return Err(bad_run_req("elaboration output_dir must be absolute"));
    }
    validate_host_run_options(opts)?;
    if std::str::from_utf8(source_bytes).is_err() {
        return Err(bad_run_req("source_bytes must be valid UTF-8"));
    }
    budget.validate().map_err(bad_run_req)?;
    let sysroot = tc
        .dir()
        .to_str()
        .ok_or_else(|| bad_run_req("toolchain dir must be valid UTF-8"))?
        .to_owned();

    let rel = module_name.replace('.', "/");
    for ext in MODULE_ARTIFACT_EXTS {
        let existing = output_dir.join(format!("{rel}{ext}"));
        match fs::symlink_metadata(&existing) {
            Ok(_) => {
                return Err(bad_run_req(format!(
                    "output artifact '{}' already exists",
                    existing.display()
                )));
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(BuildError::Io(e)),
        }
    }

    let guard = ScratchGuard::new(make_run_scratch(
        opts.scratch_parent.as_deref(),
        "elab-interp",
    )?);
    let scratch = guard.path().to_path_buf();

    let res = (|| -> Result<(Vec<PathBuf>, Option<String>), BuildError> {
        let src_file = scratch.join(format!("{rel}.lean"));
        let olean_file = scratch.join(format!("{rel}.olean"));
        if let Some(p) = src_file.parent()
            && p != scratch
        {
            fs::DirBuilder::new()
                .recursive(true)
                .mode(0o700)
                .create(p)?;
        }
        OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&src_file)?
            .write_all(source_bytes)?;

        let mut args = WorkerBudgetEnv::from_budget(&budget)
            .map_err(bad_run_req)?
            .cli_args();
        args.extend([
            "-R".to_owned(),
            scratch.to_string_lossy().into_owned(),
            "-o".to_owned(),
            olean_file.to_string_lossy().into_owned(),
            src_file.to_string_lossy().into_owned(),
        ]);

        let (backend, slot) = create_run_backend(&clock, opts)?;
        let mut layer = JobLayer::new(backend, clock);
        let run_res =
            (|| -> Result<(TerminalState, Option<krino_job::HostJobRecord>), BuildError> {
                let session = layer.open_session().map_err(bad_run_req)?;
                *slot.0.borrow_mut() = Some(
                    HostCommandSpec::new(tc.dir().join("bin").join("lean"))
                        .with_args(args)
                        .with_forward_budget_args(false)
                        .with_parse_sideband_report(false)
                        .with_working_dir(&scratch)
                        .with_extra_env([("LEAN_SYSROOT".to_owned(), sysroot)]),
                );
                let job = layer
                    .submit_single(
                        JobSpec::single(session, Versions::new(1, 0, 0)),
                        WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
                        budget,
                        SnapshotDigest::new(sha256_bytes(source_bytes)),
                    )
                    .map_err(bad_run_req)?;
                while layer.terminal(job).is_none() || !layer.backend().is_job_settled(job) {
                    let _ = layer.poll_backend();
                    layer.tick_clock();
                    if layer.terminal(job).is_none() || !layer.backend().is_job_settled(job) {
                        let _ = layer.wait_one_event();
                    }
                }
                let term = layer.terminal(job).expect("terminal");
                let rec = layer.backend_mut().take_record(job);
                Ok((term, rec))
            })();
        let shutdown_err = shutdown_and_check_backend(&mut layer);
        let (term, rec) = match run_res {
            Ok(pair) => pair,
            Err(prior) => {
                if let Some(detail) = shutdown_err {
                    return Err(BuildError::Io(io::Error::other(format!(
                        "{detail} (after prior error: {prior})"
                    ))));
                }
                return Err(prior);
            }
        };

        if !term.is_succeeded() {
            let err_txt = rec
                .as_ref()
                .and_then(|r| r.stderr_snapshot.as_ref())
                .map(StreamSnapshot::render_with_marker)
                .unwrap_or_default();
            let out_txt = rec
                .as_ref()
                .and_then(|r| r.stdout_snapshot.as_ref())
                .map(StreamSnapshot::render_with_marker)
                .unwrap_or_default();
            let msg = match shutdown_err {
                Some(detail) => format!(
                    "elaborate_unit_for_interpret failed ({term:?}): {err_txt} {out_txt} (shutdown: {detail})"
                ),
                None => {
                    format!("elaborate_unit_for_interpret failed ({term:?}): {err_txt} {out_txt}")
                }
            };
            return Err(bad_run_req(msg));
        }

        let copy_res = (|| -> Result<Vec<PathBuf>, BuildError> {
            let scope = rec.as_ref().map(|r| r.teardown_scope);
            if !matches!(
                scope,
                Some(TeardownScope::ProcessTreeConfirmed | TeardownScope::ProcessGroupOnly)
            ) {
                return Err(bad_run_req(format!(
                    "elaborate_unit_for_interpret teardown was not confirmed ({scope:?})"
                )));
            }

            let mut copied = Vec::new();
            for ext in MODULE_ARTIFACT_EXTS {
                let src = scratch.join(format!("{rel}{ext}"));
                let meta = match fs::symlink_metadata(&src) {
                    Ok(m) => m,
                    Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                    Err(e) => {
                        let rb = rollback_copied_artifacts(&copied);
                        return Err(attach_rollback_errors(BuildError::Io(e), rb));
                    }
                };
                if meta.file_type().is_symlink() || !meta.is_file() {
                    let rb = rollback_copied_artifacts(&copied);
                    return Err(attach_rollback_errors(
                        bad_run_req(format!(
                            "elaboration artifact '{}' is not a regular file",
                            src.display()
                        )),
                        rb,
                    ));
                }
                let dst = output_dir.join(format!("{rel}{ext}"));
                if let Some(p) = dst.parent()
                    && let Err(e) = fs::create_dir_all(p)
                {
                    let rb = rollback_copied_artifacts(&copied);
                    return Err(attach_rollback_errors(BuildError::Io(e), rb));
                }
                if let Err(err) = copy_regular_file_bounded_create_new(
                    &src,
                    &dst,
                    opts.max_interpret_artifact_bytes,
                ) {
                    let rb = rollback_copied_artifacts(&copied);
                    return Err(attach_rollback_errors(err, rb));
                }
                copied.push(dst);
            }
            if copied.is_empty() {
                return Err(bad_run_req(format!(
                    "elaboration of '{module_name}' produced no module artifacts"
                )));
            }
            Ok(copied)
        })();
        match copy_res {
            Ok(copied) => Ok((copied, shutdown_err)),
            Err(err) => Err(attach_shutdown_err(err, shutdown_err)),
        }
    })();

    match res {
        Ok((copied, shutdown_err)) => {
            let scratch_dir = guard.disarm();
            let scratch_err = match fs::remove_dir_all(&scratch_dir) {
                Ok(()) => None,
                Err(e) if e.kind() == io::ErrorKind::NotFound => None,
                Err(e) => Some(e),
            };
            match (scratch_err, shutdown_err) {
                (None, None) => Ok(copied),
                (Some(source), None) => Err(BuildError::ElaborateCleanupFailed {
                    path: scratch_dir,
                    source,
                    artifacts_written: copied,
                }),
                (None, Some(detail)) => Err(BuildError::ElaborateCleanupFailed {
                    path: PathBuf::from("<host-backend-runtime-dir>"),
                    source: io::Error::other(detail),
                    artifacts_written: copied,
                }),
                (Some(source), Some(detail)) => Err(BuildError::ElaborateCleanupFailed {
                    path: scratch_dir,
                    source: io::Error::other(format!("{source}; {detail}")),
                    artifacts_written: copied,
                }),
            }
        }
        Err(err) => {
            guard.cleanup_now(Some(&err))?;
            Err(err)
        }
    }
}
