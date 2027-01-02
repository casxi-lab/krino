//! Linux host process [`JobBackend`] with unprivileged `systemd-run --user --scope`
//! cgroup v2 enforcement and honest process-group fallback.

#![cfg(target_os = "linux")]
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::io::{self, Read, Write};
use std::os::fd::AsFd;
use std::os::unix::{
    fs::{DirBuilderExt, OpenOptionsExt},
    process::CommandExt,
};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStderr, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::{Duration, Instant};
use std::{fmt, fs};

use crate::channel::{
    ControlMessage, DrainOptions, DrainPolicy, DrainStopReason, OutputChannel,
    drain_reader_to_channel,
};
use crate::host::budget::{
    HostJobRecord, MAX_INITIAL_STDIN_BYTES, MemoryEnforcement, ScratchCleanup, TeardownScope,
    UNENFORCED_MEMORY_PHRASE, WorkerBudgetEnv,
};
use crate::host::cgroup::{self, CgroupPolicy, DoneInfo, HostError, VerifiedScope};
use crate::host::report::{self, HandoffReport, ProcessExitStatus};
use crate::host::scratch;
use crate::host::sys;
use crate::output::{OutputLimits, OutputPipeline, StreamKind, StreamLimit};
use crate::port::{
    BackendEvent, BackendJobRequest, JobBackend, JobBudget, JobClock, SnapshotDigest,
};
use crate::role::{ExecutionMode, WorkerRole};
use crate::types::{
    BudgetKind, CompletedOutcome, FailureReason, FinishReport, JobId, SemanticError,
};

static RUNTIME_DIR_SEQ: AtomicU64 = AtomicU64::new(1);
static SCOPE_UNIT_SEQ: AtomicU64 = AtomicU64::new(1);
const SYNC_STOP_TIMEOUT: Duration = Duration::from_secs(5);
const START_WAIT_FOR_STOP: Duration = Duration::from_millis(500);
const FALLBACK_PIPE_EOF_WAIT: Duration = Duration::from_millis(150);
const SYNC_POLL_STEP: Duration = Duration::from_millis(5);
const MAX_KILL_SCOPE_RETRIES: u8 = 5;
const DEADLINE_POLL_STEP_MS: i32 = 10;
const FINALIZE_DRAIN_CHUNK: usize = 4096;
const FINALIZE_DRAIN_MAX_CHUNKS: usize = 8;
const TEARDOWN_TIMEOUT_NOTE: &str = "process cleanup not confirmed empty within teardown timeout";
const FALLBACK_OPEN_PIPES_NOTE: &str = "fallback process group empty, but inherited pipes remained open \
     (escaped setsid descendant not confirmed stopped)";
const FALLBACK_CLOSED_STDIO_NOTE: &str = "fallback mode confirmed process group empty and pipes closed; \
     setsid descendants with closed stdio cannot be observed without cgroup v2";

const FALLBACK_PGRP_NOTE: &str = "process group not confirmed empty";
const UNVERIFIED_SWEPT_NOTE: &str =
    "unverified scope metadata; attached via /proc and swept with cgroup.kill";
const UNVERIFIED_DIRECT_NOTE: &str = "unverified cgroup scope path; direct launcher killed via pidfd, \
     unverified descendants may remain";

const CHECK_SCAN_MAX_DEPTH: usize = 4;
const CHECK_SCAN_MAX_ENTRIES: usize = 1024;

fn internal_err_ev(job: JobId) -> BackendEvent {
    BackendEvent::Finished {
        job,
        report: FinishReport::Failed(FailureReason::InternalError),
    }
}

fn append_note(slot: &mut Option<String>, msg: String) {
    match slot {
        Some(existing) if !existing.is_empty() => {
            existing.push_str("; ");
            existing.push_str(&msg);
        }
        _ => *slot = Some(msg),
    }
}

fn contains_olean_token(text: &str) -> bool {
    text.to_ascii_lowercase().contains(".olean")
}

fn is_forbidden_check_env_key(key: &str) -> bool {
    let upper = key.to_ascii_uppercase();
    upper.starts_with("LD_") || (upper.starts_with("LEAN_") && key != "LEAN_NUM_THREADS")
}

fn dir_contains_olean_bounded(
    root: &Path,
    max_depth: usize,
    max_entries: usize,
) -> Result<bool, String> {
    let norm_root: PathBuf = root.components().collect();
    let root_meta = fs::symlink_metadata(&norm_root).map_err(|e| {
        format!(
            "unable to stat check working_dir '{}': {e}",
            norm_root.display()
        )
    })?;
    if root_meta.file_type().is_symlink() {
        return Err(format!(
            "check working_dir '{}' is a symlink",
            norm_root.display()
        ));
    }
    let mut visited = 0usize;
    let mut stack = vec![(norm_root, 0usize)];
    while let Some((dir, depth)) = stack.pop() {
        let entries = fs::read_dir(&dir)
            .map_err(|e| format!("unable to scan check working_dir '{}': {e}", dir.display()))?;
        for entry in entries {
            visited += 1;
            if visited > max_entries {
                return Err(format!(
                    "check working_dir '{}' exceeded scan entry limit ({max_entries})",
                    root.display()
                ));
            }
            let entry =
                entry.map_err(|e| format!("dir entry error in '{}': {e}", dir.display()))?;
            let name = entry.file_name();
            if contains_olean_token(&name.to_string_lossy()) {
                return Ok(true);
            }
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)
                .map_err(|e| format!("metadata error for '{}': {e}", path.display()))?;
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "check working_dir '{}' contains symlink '{}'",
                    root.display(),
                    path.display()
                ));
            }
            if meta.is_dir() {
                if depth >= max_depth {
                    return Err(format!(
                        "check working_dir '{}' exceeded scan depth limit ({max_depth})",
                        root.display()
                    ));
                }
                stack.push((path, depth + 1));
            }
        }
    }
    Ok(false)
}

/// Validates that a host command specification has a non-empty program path
/// without `=` or `\0` bytes and that all `extra_env` keys and values are
/// valid for `/usr/bin/env -i` and `Command::env`.
pub(crate) fn validate_host_command_spec(spec: &HostCommandSpec) -> Result<(), String> {
    let prog_bytes = spec.program.as_os_str().as_encoded_bytes();
    if prog_bytes.is_empty() || prog_bytes.contains(&b'=') || prog_bytes.contains(&0) {
        return Err(format!(
            "invalid host command program '{}'",
            spec.program.display()
        ));
    }
    for (k, v) in &spec.extra_env {
        if k.is_empty()
            || k.starts_with('-')
            || k.contains('=')
            || k.contains('\0')
            || v.contains('\0')
        {
            return Err(format!("invalid host command env entry '{k}'"));
        }
    }
    if let Some(stdin) = &spec.initial_stdin
        && stdin.len() > MAX_INITIAL_STDIN_BYTES
    {
        return Err(format!(
            "initial_stdin size ({}) exceeds MAX_INITIAL_STDIN_BYTES ({MAX_INITIAL_STDIN_BYTES})",
            stdin.len()
        ));
    }
    for prefix in spec
        .stdout_line_prefixes
        .iter()
        .chain(spec.stderr_line_prefixes.iter())
    {
        if prefix.is_empty() || prefix.contains(&b'\n') {
            return Err(
                "invalid line prefix: must be non-empty and must not contain '\\n'".to_owned(),
            );
        }
    }
    if !spec.parse_sideband_report
        && (spec.require_structured_report || spec.handoff_root.is_some())
    {
        return Err(
            "parse_sideband_report=false is incompatible with require_structured_report or handoff_root"
                .to_owned(),
        );
    }
    Ok(())
}

/// Validates that a check-worker launch specification carries no dynamic
/// plugin flags, `.olean` paths, poisoned loader/Lean environment variables,
/// or `.olean` files inside its working directory.
pub(crate) fn validate_clean_check_launch(spec: &HostCommandSpec) -> Result<(), String> {
    let prog = spec.program.to_string_lossy();
    if contains_olean_token(&prog) || prog.contains('=') {
        return Err(format!("forbidden check worker program '{prog}'"));
    }
    for arg in &spec.args {
        if arg == "--plugin"
            || arg.starts_with("--plugin=")
            || arg == "--load-dynlib"
            || arg.starts_with("--load-dynlib=")
            || contains_olean_token(arg)
        {
            return Err(format!("forbidden check worker argument '{arg}'"));
        }
    }
    for (k, v) in &spec.extra_env {
        if k.is_empty() || k.starts_with('-') || k.contains('=') || k.contains('\0') {
            return Err(format!("invalid check worker env key '{k}'"));
        }
        if is_forbidden_check_env_key(k) {
            return Err(format!("forbidden check worker env key '{k}'"));
        }
        if v.contains('\0') || contains_olean_token(v) {
            return Err(format!("forbidden check worker env value for '{k}'"));
        }
    }
    if let Some(dir) = &spec.working_dir
        && dir_contains_olean_bounded(dir, CHECK_SCAN_MAX_DEPTH, CHECK_SCAN_MAX_ENTRIES)?
    {
        return Err(format!(
            "check working_dir '{}' contains .olean artifacts",
            dir.display()
        ));
    }
    Ok(())
}

fn teardown_outcome(
    cg: bool,
    empty: bool,
    closed: bool,
) -> (bool, TeardownScope, Option<&'static str>) {
    use TeardownScope as Ts;
    match (cg, empty, closed) {
        (true, true, _) => (true, Ts::ProcessTreeConfirmed, None),
        (true, false, _) => (false, Ts::Unconfirmed, None),
        (false, false, _) => (false, Ts::Unconfirmed, Some(FALLBACK_PGRP_NOTE)),
        (false, true, false) => (false, Ts::Unconfirmed, Some(FALLBACK_OPEN_PIPES_NOTE)),
        (false, true, true) => (true, Ts::ProcessGroupOnly, Some(FALLBACK_CLOSED_STDIO_NOTE)),
    }
}

/// Command specification resolved for a submitted host job.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostCommandSpec {
    pub program: PathBuf,
    pub args: Vec<String>,
    pub extra_env: Vec<(String, String)>,
    pub working_dir: Option<PathBuf>,
    /// Whether [`HostBackend`] appends [`WorkerBudgetEnv::cli_args`] at the tail
    /// of `args` (set `false` when flags must precede positional args or `--`).
    pub forward_budget_args: bool,
    /// Whether [`HostBackend`] polls and parses `KRINO_REPORT_FILE` for
    /// structured stage and final reports (default `true`). Set `false` for
    /// untrusted user programs or plain compilers that do not speak the
    /// sideband protocol; incompatible with `WorkerRole::Check`,
    /// `require_structured_report`, or `handoff_root`.
    pub parse_sideband_report: bool,
    /// When `true`, the worker must write a valid structured sideband report
    /// to `KRINO_REPORT_FILE`; missing or malformed reports fail with
    /// [`FailureReason::ProtocolError`].
    pub require_structured_report: bool,
    /// Coordinator-owned handoff directory under which worker-declared relative
    /// export paths are validated.
    pub handoff_root: Option<PathBuf>,
    /// Maximum size in bytes allowed for a worker-declared export artifact.
    pub max_export_bytes: u64,
    /// Optional bounded initial standard input bytes (at most [`MAX_INITIAL_STDIN_BYTES`]).
    pub initial_stdin: Option<Vec<u8>>,
    /// Optional domain-agnostic raw-byte line prefixes counted on `stdout`.
    pub stdout_line_prefixes: Vec<Vec<u8>>,
    /// Optional domain-agnostic raw-byte line prefixes counted on `stderr`.
    pub stderr_line_prefixes: Vec<Vec<u8>>,
}

impl HostCommandSpec {
    pub fn new(program: impl Into<PathBuf>) -> Self {
        Self {
            program: program.into(),
            args: Vec::new(),
            extra_env: Vec::new(),
            working_dir: None,
            forward_budget_args: true,
            parse_sideband_report: true,
            require_structured_report: false,
            handoff_root: None,
            max_export_bytes: report::DEFAULT_MAX_EXPORT_BYTES,
            initial_stdin: None,
            stdout_line_prefixes: Vec::new(),
            stderr_line_prefixes: Vec::new(),
        }
    }

    pub fn with_args(mut self, args: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.args = args.into_iter().map(Into::into).collect();
        self
    }

    pub fn with_extra_env(
        mut self,
        extra_env: impl IntoIterator<Item = (impl Into<String>, impl Into<String>)>,
    ) -> Self {
        self.extra_env = extra_env
            .into_iter()
            .map(|(k, v)| (k.into(), v.into()))
            .collect();
        self
    }

    pub fn with_working_dir(mut self, dir: impl Into<PathBuf>) -> Self {
        self.working_dir = Some(dir.into());
        self
    }

    pub const fn with_forward_budget_args(mut self, forward: bool) -> Self {
        self.forward_budget_args = forward;
        self
    }

    pub const fn with_parse_sideband_report(mut self, parse: bool) -> Self {
        self.parse_sideband_report = parse;
        self
    }

    pub const fn with_require_structured_report(mut self, require: bool) -> Self {
        self.require_structured_report = require;
        self
    }

    pub fn with_handoff_root(mut self, root: impl Into<PathBuf>) -> Self {
        self.handoff_root = Some(root.into());
        self
    }

    pub const fn with_max_export_bytes(mut self, max_bytes: u64) -> Self {
        self.max_export_bytes = max_bytes;
        self
    }

    pub fn with_initial_stdin(mut self, bytes: impl Into<Vec<u8>>) -> Self {
        self.initial_stdin = Some(bytes.into());
        self
    }

    pub fn with_stdout_line_prefixes(
        mut self,
        prefixes: impl IntoIterator<Item = Vec<u8>>,
    ) -> Self {
        self.stdout_line_prefixes = prefixes.into_iter().collect();
        self
    }

    pub fn with_stderr_line_prefixes(
        mut self,
        prefixes: impl IntoIterator<Item = Vec<u8>>,
    ) -> Self {
        self.stderr_line_prefixes = prefixes.into_iter().collect();
        self
    }
}

/// Configuration for [`HostBackend`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostBackendConfig {
    pub cgroup_policy: CgroupPolicy,
    pub output_limits: OutputLimits,
    pub channel_max_chunks: usize,
    pub channel_max_bytes: usize,
    pub drain_chunk_size: usize,
    pub drain_max_chunks_per_call: usize,
    pub poll_slice_ms: i32,
}

impl HostBackendConfig {
    pub const fn new(cgroup_policy: CgroupPolicy, output_limits: OutputLimits) -> Self {
        Self {
            cgroup_policy,
            output_limits,
            channel_max_chunks: 64,
            channel_max_bytes: 256 * 1024,
            drain_chunk_size: 4096,
            drain_max_chunks_per_call: 8,
            poll_slice_ms: 10,
        }
    }
}

impl Default for HostBackendConfig {
    fn default() -> Self {
        let lim = OutputLimits::new(StreamLimit::new(64 * 1024), 256, 4096, 64, 4096, 50_000_000);
        Self::new(CgroupPolicy::AutoWithFallback, lim)
    }
}

type CommandResolver = Box<dyn Fn(&BackendJobRequest) -> HostCommandSpec>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReapedExit {
    Known(sys::WaitExit),
    MissingEchild,
}

struct JobState {
    role: WorkerRole,
    launcher_pidfd: Option<sys::PidFd>,
    launcher_exit: Option<ReapedExit>,
    exit_observed_at: Option<Instant>,
    kill_requested_at: Option<Instant>,
    pgrp_confirmed_empty: bool,
    fallback_pipe_eof_wait_started_at: Option<Instant>,
    worker_pidfd: Option<sys::PidFd>,
    unit_name: Option<String>,
    state_prefix: Option<PathBuf>,
    scratch_dir: Option<PathBuf>,
    report_path: Option<PathBuf>,
    stdin_path: Option<PathBuf>,
    parse_sideband_report: bool,
    require_structured_report: bool,
    handoff_root: Option<PathBuf>,
    max_export_bytes: u64,
    expected_digest: SnapshotDigest,
    emitted_stages: Vec<(u32, CompletedOutcome)>,
    report_protocol_error: Option<String>,
    scope: Option<VerifiedScope>,
    known_scope_pids: Vec<u32>,
    owned_pgid: Option<u32>,
    stdout: Option<ChildStdout>,
    stderr: Option<ChildStderr>,
    stop_flag: AtomicBool,
    saved_done: Option<DoneInfo>,
    kill_retry_count: u8,
    teardown_note: Option<String>,
    start_seen: bool,
    started_emitted: bool,
    scope_closed: bool,
    coop_req: bool,
    coop_sent: bool,
    kill_req: bool,
    kill_issued: bool,
    kill_fallback_direct: bool,
    sweep_issued: bool,
    soft_mem_sent: bool,
    saw_oom: bool,
    unverified_scope: bool,
    unverified_reason: Option<String>,
}

impl JobState {
    fn new(role: WorkerRole) -> Self {
        Self {
            role,
            launcher_pidfd: None,
            launcher_exit: None,
            exit_observed_at: None,
            kill_requested_at: None,
            pgrp_confirmed_empty: false,
            fallback_pipe_eof_wait_started_at: None,
            worker_pidfd: None,
            unit_name: None,
            state_prefix: None,
            scratch_dir: None,
            report_path: None,
            stdin_path: None,
            parse_sideband_report: true,
            require_structured_report: false,
            handoff_root: None,
            max_export_bytes: 0,
            expected_digest: SnapshotDigest::zero(),
            emitted_stages: Vec::new(),
            report_protocol_error: None,
            scope: None,
            known_scope_pids: Vec::new(),
            owned_pgid: None,
            stdout: None,
            stderr: None,
            stop_flag: AtomicBool::new(false),
            saved_done: None,
            kill_retry_count: 0,
            teardown_note: None,
            start_seen: false,
            started_emitted: false,
            scope_closed: false,
            coop_req: false,
            coop_sent: false,
            kill_req: false,
            kill_issued: false,
            kill_fallback_direct: false,
            sweep_issued: false,
            soft_mem_sent: false,
            saw_oom: false,
            unverified_scope: false,
            unverified_reason: None,
        }
    }
}

struct ActiveHostJob {
    id: JobId,
    budget: JobBudget,
    launcher_pid: u32,
    pipeline: OutputPipeline,
    st: JobState,
}

impl ActiveHostJob {
    fn new(
        id: JobId,
        role: WorkerRole,
        budget: JobBudget,
        launcher_pid: u32,
        pipeline: OutputPipeline,
    ) -> Self {
        Self {
            id,
            budget,
            launcher_pid,
            pipeline,
            st: JobState::new(role),
        }
    }

    fn state_file(&self, suffix: &str) -> Option<PathBuf> {
        self.st.state_prefix.as_ref().map(|p| {
            let mut os = p.as_os_str().to_os_string();
            os.push(suffix);
            PathBuf::from(os)
        })
    }

    fn cleanup_state_files(&self) {
        for s in [".start", ".start.tmp", ".done", ".done.tmp"] {
            if let Some(p) = self.state_file(s) {
                let _ = fs::remove_file(p);
            }
        }
        if let Some(report) = &self.st.report_path {
            let _ = fs::remove_file(report);
        }
        if let Some(stdin) = &self.st.stdin_path {
            let _ = fs::remove_file(stdin);
        }
    }

    fn require_mem(&self) -> bool {
        self.budget.memory_hard_bytes.is_some() || self.budget.memory_soft_bytes.is_some()
    }

    fn record_scope_pid(&mut self, pid: u32) {
        if pid > 1
            && pid != std::process::id()
            && pid != self.launcher_pid
            && !self.st.known_scope_pids.contains(&pid)
        {
            self.st.known_scope_pids.push(pid);
        }
    }

    fn refresh_scope_pids(&mut self) {
        if let Some(scope) = &self.st.scope
            && let Ok(pids) = scope.read_pids()
        {
            for pid in pids {
                self.record_scope_pid(pid);
            }
        }
    }

    fn set_scope(&mut self, records: &mut BTreeMap<JobId, HostJobRecord>, sc: VerifiedScope) {
        if let Some(rec) = records.get_mut(&self.id) {
            rec.scope_path = Some(sc.scope_dir().to_string_lossy().into_owned());
        }
        self.st.scope = Some(sc);
        self.refresh_scope_pids();
    }

    fn is_scope_empty(&self) -> bool {
        self.st.scope_closed
            || self
                .st
                .scope
                .as_ref()
                .is_some_and(|s| s.is_procs_empty().unwrap_or(false))
    }

    fn confirm_pgrp_empty(&mut self) -> bool {
        if self.st.pgrp_confirmed_empty {
            return true;
        }
        let empty = self
            .st
            .owned_pgid
            .is_none_or(|pg| sys::is_pgrp_empty(pg).unwrap_or(false));
        if empty && self.st.launcher_exit.is_some() {
            self.st.pgrp_confirmed_empty = true;
        }
        empty
    }

    fn pipes_closed(&self) -> bool {
        self.st.stdout.is_none() && self.st.stderr.is_none()
    }

    fn fallback_pipes_ready_for_finalize(&mut self, wait: Duration) -> bool {
        if self.pipes_closed() {
            return true;
        }
        let started = *self
            .st
            .fallback_pipe_eof_wait_started_at
            .get_or_insert_with(Instant::now);
        started.elapsed() >= wait
    }

    fn teardown_timed_out(&self, uses_cg: bool) -> bool {
        let limit = if uses_cg && self.st.scope.is_none() && self.st.launcher_exit.is_some() {
            START_WAIT_FOR_STOP
        } else {
            SYNC_STOP_TIMEOUT
        };
        self.st
            .kill_requested_at
            .or(self.st.exit_observed_at)
            .is_some_and(|t| t.elapsed() >= limit)
    }

    fn mark_exit(&mut self, exit: ReapedExit) {
        self.st.launcher_exit = Some(exit);
        self.st.exit_observed_at.get_or_insert_with(Instant::now);
    }

    fn reap_launcher_now(&mut self) {
        if self.st.launcher_exit.is_some() {
            return;
        }
        match sys::try_wait_pid(self.launcher_pid) {
            Ok(Some(exit)) => self.mark_exit(ReapedExit::Known(exit)),
            Err(e) if sys::is_echild(&e) => self.mark_exit(ReapedExit::MissingEchild),
            Ok(None) | Err(_) => {}
        }
    }

    fn kill_and_reap_launcher(&mut self, timeout: Duration) {
        if self.st.launcher_exit.is_some() {
            return;
        }
        if let Some(fd) = &self.st.launcher_pidfd {
            let _ = fd.send_signal(sys::SIGNAL_KILL);
        }
        let dl = Instant::now() + timeout;
        while self.st.launcher_exit.is_none() && Instant::now() < dl {
            self.reap_launcher_now();
            if self.st.launcher_exit.is_none() {
                std::thread::sleep(SYNC_POLL_STEP);
            }
        }
    }

    /// Peeks with `WNOWAIT` in fallback mode so `owned_pgid` stays pinned
    /// while `SIGKILL` sweeps background descendants.
    fn poll_exit(&mut self, uses_cg: bool) {
        if self.st.launcher_exit.is_some() {
            if !uses_cg && !self.st.pgrp_confirmed_empty {
                if let Some(pgid) = self.st.owned_pgid {
                    let _ = sys::reap_owned_pgrp(pgid);
                }
                let _ = self.confirm_pgrp_empty();
            }
            return;
        }
        if uses_cg {
            return self.reap_launcher_now();
        }
        match sys::peek_child_exited(self.launcher_pid) {
            Ok(true) => {
                if let Some(pgid) = self.st.owned_pgid {
                    let _ = sys::signal_owned_pgrp(pgid, sys::SIGNAL_KILL);
                }
                self.reap_launcher_now();
                if let Some(pgid) = self.st.owned_pgid {
                    let _ = sys::reap_owned_pgrp(pgid);
                }
                let _ = self.confirm_pgrp_empty();
            }
            Err(e) if sys::is_echild(&e) => self.mark_exit(ReapedExit::MissingEchild),
            Ok(false) | Err(_) => {}
        }
    }

    fn try_kill_scope_with_retry(&mut self) -> bool {
        self.refresh_scope_pids();
        let Some(scope) = &self.st.scope else {
            return self.st.scope_closed;
        };
        let Err(err) = scope.kill_scope() else {
            return true;
        };
        self.st.kill_retry_count = self.st.kill_retry_count.saturating_add(1);
        if matches!(err, HostError::UnverifiedScopePath(_))
            || self.st.kill_retry_count >= MAX_KILL_SCOPE_RETRIES
        {
            self.st.kill_fallback_direct = true;
            for fd in [&self.st.worker_pidfd, &self.st.launcher_pidfd]
                .into_iter()
                .flatten()
            {
                let _ = fd.send_signal(sys::SIGNAL_KILL);
            }
            self.st
                .teardown_note
                .get_or_insert_with(|| format!("cgroup.kill failed: {err}"));
        }
        false
    }

    fn issue_kill(&mut self, uses_cg: bool) {
        if self.st.kill_issued || self.st.kill_fallback_direct {
            return;
        }
        if uses_cg {
            if self.try_kill_scope_with_retry() {
                self.st.kill_issued = true;
            }
            return;
        }
        if self.st.launcher_exit.is_none()
            && let Some(pgid) = self.st.owned_pgid
            && let Err(err) = sys::signal_owned_pgrp(pgid, sys::SIGNAL_KILL)
            && !sys::is_esrch(&err)
        {
            self.st.kill_retry_count = self.st.kill_retry_count.saturating_add(1);
            if self.st.kill_retry_count >= MAX_KILL_SCOPE_RETRIES {
                self.st.kill_fallback_direct = true;
                if let Some(fd) = &self.st.worker_pidfd {
                    let _ = fd.send_signal(sys::SIGNAL_KILL);
                }
                self.st
                    .teardown_note
                    .get_or_insert_with(|| format!("killpg failed: {err}"));
            }
            return;
        }
        if let Some(fd) = &self.st.worker_pidfd {
            let _ = fd.send_signal(sys::SIGNAL_KILL);
        }
        self.st.kill_issued = true;
    }

    fn drain_pipes(&mut self, ch: &mut OutputChannel, chunk: usize, max: usize, quiet: bool) {
        use DrainStopReason as R;
        let (id, pipe, stop) = (self.id, &mut self.pipeline, &self.st.stop_flag);
        let mut step = |mut r: &mut dyn Read, k| {
            let o = DrainOptions::new(k, DrainPolicy::DiscardAfterBudgetUntilEof, chunk)
                .with_max_chunks_per_call(Some(max));
            drain_reader_to_channel(id, &mut r, pipe, ch, stop, o).reason
        };
        let done = |r| matches!(r, Some(R::Eof | R::StopRequested | R::IoError(_)));
        for _ in 0..(if quiet { 64 } else { 1 }) {
            let ro = self.st.stdout.as_mut().map(|r| step(r, StreamKind::Stdout));
            let re = self.st.stderr.as_mut().map(|r| step(r, StreamKind::Stderr));
            if done(ro) {
                self.st.stdout = None;
            }
            if done(re) {
                self.st.stderr = None;
            }
            if ro != Some(R::Yielded) && re != Some(R::Yielded) {
                break;
            }
        }
    }
}

fn reap_known_adopted_pids(pids: &[u32], unit: &str) {
    let dl = Instant::now() + Duration::from_millis(25);
    loop {
        let mut progress = false;
        for &pid in pids {
            if sys::reap_adopted_child_in_unit(pid, unit).unwrap_or(false) {
                progress = true;
            }
        }
        if !progress || Instant::now() >= dl {
            break;
        }
        std::thread::sleep(Duration::from_millis(2));
    }
}

fn create_private_runtime_dir() -> io::Result<PathBuf> {
    let mut b = [0u8; 8];
    fs::File::open("/dev/urandom")?.read_exact(&mut b)?;
    let hex: String = b.iter().map(|x| format!("{x:02x}")).collect();
    let seq = RUNTIME_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("krino-host-{}-{seq}-{hex}", std::process::id()));
    if !dir.is_absolute() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "host runtime directory must be absolute",
        ));
    }
    fs::DirBuilder::new().mode(0o700).create(&dir)?;
    Ok(dir)
}

fn prepare_initial_stdin_file(
    runtime_dir: &Path,
    job_id: JobId,
    seq: u64,
    bytes: &[u8],
) -> io::Result<(PathBuf, fs::File)> {
    let path = runtime_dir.join(format!("job-{}-{seq}.stdin", job_id.get()));
    let mut writer = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .custom_flags(sys::O_NOFOLLOW_FLAG)
        .open(&path)?;
    let reopened = (|| -> io::Result<fs::File> {
        writer.write_all(bytes)?;
        drop(writer);
        let meta = fs::symlink_metadata(&path)?;
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "initial stdin path is not a regular file",
            ));
        }
        let reader = fs::OpenOptions::new()
            .read(true)
            .custom_flags(sys::O_NOFOLLOW_FLAG)
            .open(&path)?;
        if !reader.metadata()?.is_file() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "reopened initial stdin is not a regular file",
            ));
        }
        Ok(reader)
    })();
    match reopened {
        Ok(reader) => Ok((path, reader)),
        Err(err) => {
            let _ = fs::remove_file(&path);
            Err(err)
        }
    }
}

/// Linux host [`JobBackend`] running single- and multi-stage structured
/// workers under unprivileged `systemd-run --user --scope` cgroup v2 limits or
/// honest process-group fallback mode. Always reports
/// [`ExecutionMode::HostSimulated`].
pub struct HostBackend {
    clock: Box<dyn JobClock>,
    config: HostBackendConfig,
    resolver: CommandResolver,
    uses_cgroup_v2: bool,
    fallback_reason: Option<String>,
    cgroup_root: PathBuf,
    #[cfg(test)]
    proc_cgroup_override: Option<String>,
    #[cfg(test)]
    fallback_pipe_eof_wait_override: Option<Duration>,
    self_cgroup: String,
    core_rlimit_bytes: u64,
    core_dump_caveat: Option<&'static str>,
    runtime_dir: PathBuf,
    runtime_dir_cleanup_error: Option<String>,
    channel: OutputChannel,
    active: BTreeMap<JobId, ActiveHostJob>,
    records: BTreeMap<JobId, HostJobRecord>,
    finished_jobs: BTreeSet<JobId>,
}

impl fmt::Debug for HostBackend {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HostBackend")
            .field("uses_cgroup_v2", &self.uses_cgroup_v2)
            .field("active_jobs", &self.active.len())
            .field("finished_jobs", &self.finished_jobs.len())
            .finish()
    }
}

impl HostBackend {
    /// Creates a new Linux host backend, probing `systemd-run --user` per
    /// `config.cgroup_policy`, enabling `PR_SET_CHILD_SUBREAPER` in fallback
    /// mode, and creating a private `0o700` runtime directory.
    pub fn new(
        clock: Box<dyn JobClock>,
        config: HostBackendConfig,
        resolver: impl Fn(&BackendJobRequest) -> HostCommandSpec + 'static,
    ) -> Result<Self, HostError> {
        config.output_limits.validate().map_err(|e| {
            HostError::Io(io::Error::new(io::ErrorKind::InvalidInput, e.to_string()))
        })?;
        let (uses_cgroup_v2, fallback_reason) = match config.cgroup_policy {
            CgroupPolicy::RequireSystemdUserScope => {
                cgroup::probe_systemd_user_memory_delegation()?;
                (true, None)
            }
            CgroupPolicy::AutoWithFallback => {
                match cgroup::probe_systemd_user_memory_delegation() {
                    Ok(()) => (true, None),
                    Err(e) => (false, Some(format!("{UNENFORCED_MEMORY_PHRASE}: {e}"))),
                }
            }
            CgroupPolicy::ForceFallbackNoCgroup => (
                false,
                Some(format!("{UNENFORCED_MEMORY_PHRASE}: fallback mode forced")),
            ),
        };
        if !uses_cgroup_v2 {
            sys::enable_child_subreaper()?;
        }
        let (core_rlimit_bytes, core_dump_caveat) = sys::desired_no_core_rlimit();
        Ok(Self {
            clock,
            config,
            resolver: Box::new(resolver),
            uses_cgroup_v2,
            fallback_reason,
            cgroup_root: PathBuf::from("/sys/fs/cgroup"),
            #[cfg(test)]
            proc_cgroup_override: None,
            #[cfg(test)]
            fallback_pipe_eof_wait_override: None,
            self_cgroup: if uses_cgroup_v2 {
                cgroup::read_self_cgroup_path()?
            } else {
                String::new()
            },
            core_rlimit_bytes,
            core_dump_caveat,
            runtime_dir: create_private_runtime_dir()?,
            runtime_dir_cleanup_error: None,
            channel: OutputChannel::new(config.channel_max_chunks, config.channel_max_bytes),
            active: BTreeMap::new(),
            records: BTreeMap::new(),
            finished_jobs: BTreeSet::new(),
        })
    }

    pub fn record(&self, id: JobId) -> Option<&HostJobRecord> {
        self.records.get(&id)
    }

    /// Removes and returns the stored [`HostJobRecord`] for `id` once the job
    /// has finalized. Active or unknown jobs return `None` without removal.
    pub fn take_record(&mut self, id: JobId) -> Option<HostJobRecord> {
        if self.finished_jobs.contains(&id) && !self.active.contains_key(&id) {
            self.records.remove(&id)
        } else {
            None
        }
    }

    pub fn channel(&self) -> &OutputChannel {
        &self.channel
    }

    pub fn channel_mut(&mut self) -> &mut OutputChannel {
        &mut self.channel
    }

    pub const fn uses_cgroup_v2(&self) -> bool {
        self.uses_cgroup_v2
    }

    /// Returns the `RLIMIT_CORE` byte ceiling applied to every spawned worker.
    pub const fn core_rlimit_bytes(&self) -> u64 {
        self.core_rlimit_bytes
    }

    /// Returns a caveat when core-dump suppression cannot be verified or
    /// guaranteed (piped `core_pattern` with parent hard `RLIMIT_CORE == 0`,
    /// unreadable `/proc/sys/kernel/core_pattern`, or an `@` abstract socket
    /// target).
    pub const fn core_dump_suppression_caveat(&self) -> Option<&'static str> {
        self.core_dump_caveat
    }

    /// Returns `true` when `id` is no longer active in this backend (settled
    /// after finalization or rejected before spawning).
    pub fn is_job_settled(&self, id: JobId) -> bool {
        !self.active.contains_key(&id)
    }

    /// Returns any error observed while removing the backend's `runtime_dir`
    /// during [`JobBackend::shutdown`].
    pub fn runtime_dir_cleanup_error(&self) -> Option<&str> {
        self.runtime_dir_cleanup_error.as_deref()
    }

    fn send_ev(&mut self, ev: BackendEvent) {
        self.channel.send_control(ControlMessage::Backend(ev));
    }

    fn emit_internal_error(&mut self, id: JobId) {
        self.finished_jobs.insert(id);
        self.send_ev(internal_err_ev(id));
    }

    fn memory_enforcement_for(&self, budget: &JobBudget) -> MemoryEnforcement {
        if self.uses_cgroup_v2 {
            return match budget.memory_hard_bytes {
                Some(_) => MemoryEnforcement::UnenforcedNoCgroup {
                    reason: format!(
                        "{UNENFORCED_MEMORY_PHRASE}: cgroup scope pending verification"
                    ),
                },
                None => MemoryEnforcement::UnenforcedNoCgroup {
                    reason: format!(
                        "{UNENFORCED_MEMORY_PHRASE}: job budget declared no hard memory limit"
                    ),
                },
            };
        }
        let reason = self
            .fallback_reason
            .clone()
            .unwrap_or_else(|| UNENFORCED_MEMORY_PHRASE.to_owned());
        MemoryEnforcement::UnenforcedNoCgroup { reason }
    }

    fn record_acked(&mut self, id: JobId, killed: bool) {
        if self.finished_jobs.contains(&id) || !self.active.contains_key(&id) {
            return;
        }
        let now = self.clock.now_ns();
        if let Some(rec) = self.records.get_mut(&id)
            && rec.stop_timeline.publishing_stopped_ns.is_none()
        {
            rec.stop_timeline.record_acked(now);
            if killed {
                rec.stop_timeline.mark_killed();
            }
        }
    }

    fn attach_from_start(
        records: &mut BTreeMap<JobId, HostJobRecord>,
        cgroup_root: &Path,
        self_cg: &str,
        job: &mut ActiveHostJob,
        info: &cgroup::StartInfo,
        req_mem: bool,
        open_fd: bool,
    ) -> bool {
        let Some(unit) = job.st.unit_name.clone() else {
            return false;
        };
        let cg = &info.cgroup_path;
        let hard = req_mem.then_some(job.budget.memory_hard_bytes).flatten();
        match VerifiedScope::verify_under(cgroup_root, unit.clone(), cg, self_cg, req_mem, hard) {
            Ok(sc) => {
                job.record_scope_pid(info.worker_pid);
                // Must open pidfd BEFORE checking cgroup membership to prevent PID reuse.
                if open_fd
                    && let Ok(fd) = sys::PidFd::open(info.worker_pid)
                    && sc.contains_pid(info.worker_pid).unwrap_or(false)
                {
                    job.st.worker_pidfd = Some(fd);
                }
                if let Some(hard_bytes) = hard
                    && let Some(rec) = records.get_mut(&job.id)
                {
                    rec.memory_enforcement = MemoryEnforcement::CgroupV2 {
                        soft_bytes: job.budget.memory_soft_bytes,
                        hard_bytes,
                    };
                }
                job.set_scope(records, sc);
                true
            }
            Err(err) => {
                let dir = cgroup_root.join(cg.trim_start_matches('/'));
                let gone =
                    fs::symlink_metadata(&dir).is_err_and(|e| e.kind() == io::ErrorKind::NotFound);
                job.reap_launcher_now();
                let done = job.st.launcher_exit.is_some()
                    || job.state_file(".done").is_some_and(|p| p.exists());
                if done && gone && cgroup::verify_scope_path_lexical(&unit, cg, self_cg).is_ok() {
                    job.record_scope_pid(info.worker_pid);
                    job.st.scope_closed = true;
                    if let Some(rec) = records.get_mut(&job.id) {
                        rec.scope_path = Some(dir.to_string_lossy().into_owned());
                        if job.budget.memory_hard_bytes.is_some() {
                            rec.memory_enforcement = MemoryEnforcement::UnenforcedNoCgroup {
                                reason: format!(
                                    "{UNENFORCED_MEMORY_PHRASE}: scope exited before kernel ceiling verification"
                                ),
                            };
                        }
                    }
                    return true;
                }
                let reason = match err {
                    HostError::MemoryCeilingMismatch(_) => {
                        "cgroup memory ceiling verification failed"
                    }
                    _ => "scope path verification failed",
                };
                job.st.unverified_reason = Some(reason.to_owned());
                false
            }
        }
    }

    fn proc_cgroup_override(&self) -> Option<String> {
        #[cfg(test)]
        {
            self.proc_cgroup_override.clone()
        }
        #[cfg(not(test))]
        {
            None
        }
    }

    fn read_launcher_cgroup(pid: u32, override_cg: Option<&str>) -> io::Result<String> {
        if let Some(cg) = override_cg {
            return Ok(cg.to_owned());
        }
        cgroup::read_pid_cgroup_path(pid)
    }

    fn attach_from_proc(
        records: &mut BTreeMap<JobId, HostJobRecord>,
        cgroup_root: &Path,
        self_cg: &str,
        override_cg: Option<&str>,
        job: &mut ActiveHostJob,
        req_mem: bool,
    ) -> bool {
        let hard = req_mem.then_some(job.budget.memory_hard_bytes).flatten();
        if job.st.launcher_exit.is_none()
            && let Some(unit) = job.st.unit_name.clone()
            && let Ok(cg) = Self::read_launcher_cgroup(job.launcher_pid, override_cg)
            && let Ok(sc) =
                VerifiedScope::verify_under(cgroup_root, unit, &cg, self_cg, req_mem, hard)
        {
            job.set_scope(records, sc);
            return true;
        }
        false
    }

    fn try_poll_start(&mut self, id: JobId) {
        let Some(job) = self.active.get_mut(&id) else {
            return;
        };
        if !self.uses_cgroup_v2 || job.st.start_seen || job.st.unverified_scope {
            return;
        }
        let Some(path) = job.state_file(".start") else {
            return;
        };
        let info = match cgroup::read_start_file(&path) {
            Ok(Some(info)) => info,
            Ok(None) => return,
            Err(_) => {
                job.st.unverified_scope = true;
                job.st.unverified_reason = Some("start file malformed or unreadable".to_owned());
                return;
            }
        };
        job.st.start_seen = true;
        let req_mem = job.require_mem();
        if !Self::attach_from_start(
            &mut self.records,
            &self.cgroup_root,
            &self.self_cgroup,
            job,
            &info,
            req_mem,
            true,
        ) {
            job.st.unverified_scope = true;
            return;
        }
        if !job.st.started_emitted {
            job.st.started_emitted = true;
            self.channel
                .send_control(ControlMessage::Backend(BackendEvent::Started(id)));
        }
        if job.st.coop_req && !job.st.coop_sent {
            if let Some(fd) = &job.st.worker_pidfd {
                let _ = fd.send_signal(sys::SIGNAL_TERM);
            }
            job.st.coop_sent = true;
        }
        if job.st.kill_req {
            job.issue_kill(true);
        }
    }

    fn monitor_memory(&mut self, id: JobId) {
        let Some(job) = self.active.get_mut(&id) else {
            return;
        };
        let Some(scope) = &job.st.scope else { return };
        if scope.read_oom_kill_count().is_ok_and(|n| n > 0) {
            job.st.saw_oom = true;
            job.st.kill_req = true;
            job.st.kill_requested_at.get_or_insert_with(Instant::now);
            job.issue_kill(true);
        }
        if !job.st.soft_mem_sent
            && !job.st.kill_req
            && !job.st.saw_oom
            && let Some(soft) = job.budget.memory_soft_bytes
            && let Some(scope) = &job.st.scope
            && scope.read_memory_current().is_ok_and(|cur| cur > soft)
        {
            job.st.soft_mem_sent = true;
            self.channel
                .send_control(ControlMessage::Backend(BackendEvent::BudgetExceeded {
                    job: id,
                    kind: BudgetKind::Memory,
                }));
        }
    }

    fn process_exit_status(&self, job: &ActiveHostJob) -> Option<ProcessExitStatus> {
        if self.uses_cgroup_v2 {
            let done = job.st.saved_done.or_else(|| {
                job.state_file(".done")
                    .and_then(|p| cgroup::read_done_file(&p).ok().flatten())
            })?;
            Some(if done.killed_by_signal {
                ProcessExitStatus::Signaled
            } else {
                ProcessExitStatus::Exited(done.exit_code)
            })
        } else {
            match job.st.launcher_exit {
                Some(ReapedExit::Known(sys::WaitExit::Exited(code))) => {
                    Some(ProcessExitStatus::Exited(code))
                }
                Some(ReapedExit::Known(sys::WaitExit::Signaled { .. })) => {
                    Some(ProcessExitStatus::Signaled)
                }
                _ => None,
            }
        }
    }

    fn poll_job_stage_reports(&mut self, id: JobId) {
        let new_stages = {
            let Some(job) = self.active.get_mut(&id) else {
                return;
            };
            if !job.st.parse_sideband_report
                || !job.st.started_emitted
                || job.st.kill_req
                || job.st.unverified_scope
                || job.st.report_protocol_error.is_some()
            {
                return;
            }
            let Some(path) = job.st.report_path.as_deref() else {
                return;
            };
            match report::poll_stage_reports(path, job.st.role, &job.st.emitted_stages) {
                Ok(stages) => {
                    job.st.emitted_stages.extend_from_slice(&stages);
                    stages
                }
                Err(err) => {
                    job.st.report_protocol_error = Some(err);
                    return;
                }
            }
        };
        for (stage, outcome) in new_stages {
            self.send_ev(BackendEvent::StageDone {
                job: id,
                stage,
                outcome,
            });
        }
    }

    fn finalize_job(
        &mut self,
        mut job: ActiveHostJob,
        mut ev: Option<BackendEvent>,
        confirmed_empty: bool,
        killed: bool,
        extra_note: Option<String>,
    ) {
        let id = job.id;
        job.refresh_scope_pids();
        if !self.finished_jobs.contains(&id) {
            job.drain_pipes(
                &mut self.channel,
                FINALIZE_DRAIN_CHUNK,
                FINALIZE_DRAIN_MAX_CHUNKS,
                true,
            );
        }
        let pipes_closed = job.pipes_closed();
        job.st.stop_flag.store(true, Ordering::Release);
        job.drain_pipes(&mut self.channel, 1, 1, false);
        (job.st.stdout, job.st.stderr) = (None, None);
        if !job.st.known_scope_pids.is_empty()
            && let Some(unit) = job.st.unit_name.as_deref()
        {
            reap_known_adopted_pids(&job.st.known_scope_pids, unit);
        }
        let (chunks, bytes) = self.channel.take_job_drop_counts(id);
        let summary = job
            .pipeline
            .finish_summary()
            .with_channel_drops(chunks, bytes);
        let (out_s, err_s) = (
            job.pipeline.stdout().snapshot(),
            job.pipeline.stderr().snapshot(),
        );
        self.channel.discard_pending_data_for_job(id);
        self.finished_jobs.insert(id);

        let now = self.clock.now_ns();
        let mut note = job.st.teardown_note.take().or(extra_note);
        let (ok, scope, def) = teardown_outcome(self.uses_cgroup_v2, confirmed_empty, pipes_closed);
        if let Some(msg) = def {
            note.get_or_insert_with(|| msg.to_owned());
        }

        let mut scratch_cleanup = ScratchCleanup::Pending;
        if let Some(scratch_dir) = job.st.scratch_dir.as_deref() {
            scratch_cleanup = scratch::cleanup_job_scratch(scratch_dir, ok);
            match &scratch_cleanup {
                ScratchCleanup::Pending | ScratchCleanup::Cleaned => {}
                ScratchCleanup::RetainedUnconfirmedTeardown { path } => {
                    append_note(
                        &mut note,
                        format!("scratch retained after unconfirmed teardown: {path}"),
                    );
                }
                ScratchCleanup::CleanupFailed { path, error } => {
                    append_note(
                        &mut note,
                        format!("scratch cleanup failed for '{path}': {error}"),
                    );
                }
            }
        }

        let mut remaining_stages = Vec::new();
        let mut handoff_report = None;
        if job.st.parse_sideband_report
            && let Some(BackendEvent::Finished { job: ev_job, .. }) = ev
            && !killed
            && !job.st.coop_req
            && !job.st.unverified_scope
            && !matches!(job.st.launcher_exit, Some(ReapedExit::MissingEchild))
            && let Some(status) = self.process_exit_status(&job)
        {
            if let Some(prev_err) = job.st.report_protocol_error.take() {
                handoff_report = Some(HandoffReport::protocol_error(
                    prev_err,
                    job.st.emitted_stages.len(),
                ));
                ev = Some(BackendEvent::Finished {
                    job: ev_job,
                    report: FinishReport::Failed(FailureReason::ProtocolError),
                });
            } else if let Some(report_path) = job.st.report_path.as_deref() {
                let (stages, final_report, hr) = report::resolve_final_report(
                    report_path,
                    job.st.role,
                    job.st.require_structured_report,
                    ok,
                    status,
                    job.st.expected_digest,
                    job.st.handoff_root.as_deref(),
                    job.st.max_export_bytes,
                    &job.st.emitted_stages,
                );
                if !ok
                    && let Some(err_msg) = hr.as_ref().and_then(|h| h.protocol_error.as_deref())
                    && err_msg.contains("unconfirmed teardown")
                {
                    append_note(&mut note, err_msg.to_owned());
                }
                if job.st.started_emitted {
                    remaining_stages = stages;
                }
                handoff_report = hr;
                ev = Some(BackendEvent::Finished {
                    job: ev_job,
                    report: final_report,
                });
            }
        }

        let (termination_signal, core_dumped) = if self.uses_cgroup_v2 {
            let done = job.st.saved_done.or_else(|| {
                job.state_file(".done")
                    .and_then(|p| cgroup::read_done_file(&p).ok().flatten())
            });
            (done.and_then(DoneInfo::signal_number), None)
        } else {
            match job.st.launcher_exit {
                Some(ReapedExit::Known(sys::WaitExit::Signaled {
                    signal,
                    core_dumped,
                })) => (Some(signal), Some(core_dumped)),
                _ => (None, None),
            }
        };

        if let Some(rec) = self.records.get_mut(&id) {
            if killed {
                rec.stop_timeline.mark_killed();
            }
            rec.stop_timeline.record_publishing_stopped(now);
            if ok {
                rec.stop_timeline.record_last_worker_stopped(now);
                rec.stop_timeline.record_reusable(now);
            }
            rec.teardown_scope = scope;
            if let Some(n) = note {
                rec.teardown_note = Some(n);
            }
            if job.st.scratch_dir.is_some() {
                rec.scratch_cleanup = scratch_cleanup;
            }
            if handoff_report.is_some() {
                rec.handoff_report = handoff_report;
            }
            rec.termination_signal = termination_signal;
            rec.core_dumped = core_dumped;
            rec.core_dump_caveat = self.core_dump_caveat.map(str::to_owned);
            (rec.stdout_snapshot, rec.stderr_snapshot) = (Some(out_s), Some(err_s));
            rec.output_summary = Some(summary.clone());
        }
        self.channel
            .send_control(ControlMessage::Summary { job: id, summary });
        for (stage, outcome) in remaining_stages {
            self.send_ev(BackendEvent::StageDone {
                job: id,
                stage,
                outcome,
            });
        }
        if let Some(ev) = ev {
            self.send_ev(ev);
        }
        job.cleanup_state_files();
    }

    fn step_jobs(&mut self) {
        let chunk = self.config.drain_chunk_size.max(1);
        let max = self.config.drain_max_chunks_per_call.max(1);
        let uses_cg = self.uses_cgroup_v2;
        for id in self.active.keys().copied().collect::<Vec<_>>() {
            self.try_poll_start(id);
            let ready = !self.finished_jobs.contains(&id)
                && self
                    .active
                    .get(&id)
                    .is_some_and(|j| j.st.started_emitted || j.st.launcher_exit.is_some());
            if ready {
                if let Some(j) = self.active.get_mut(&id) {
                    j.drain_pipes(&mut self.channel, chunk, max, false);
                }
                self.poll_job_stage_reports(id);
                self.monitor_memory(id);
            }
            let Some(j) = self.active.get_mut(&id) else {
                continue;
            };
            j.poll_exit(uses_cg);
            let (unv, kill_req, done) = (
                j.st.unverified_scope,
                j.st.kill_req,
                j.st.launcher_exit.is_some(),
            );
            if unv {
                if let Some(mut job) = self.active.remove(&id) {
                    if let Some(rec) = self.records.get_mut(&id)
                        && (job.budget.memory_hard_bytes.is_some()
                            || rec.memory_enforcement.is_enforced())
                    {
                        let detail = job
                            .st
                            .unverified_reason
                            .as_deref()
                            .unwrap_or("scope path verification failed");
                        rec.memory_enforcement = MemoryEnforcement::UnenforcedNoCgroup {
                            reason: format!("{UNENFORCED_MEMORY_PHRASE}: {detail}"),
                        };
                    }
                    let ov = self.proc_cgroup_override();
                    let (ok, note) = if Self::attach_from_proc(
                        &mut self.records,
                        &self.cgroup_root,
                        &self.self_cgroup,
                        ov.as_deref(),
                        &mut job,
                        false,
                    ) {
                        (
                            self.terminate_and_reap_sync(&mut job),
                            UNVERIFIED_SWEPT_NOTE,
                        )
                    } else {
                        job.kill_and_reap_launcher(SYNC_STOP_TIMEOUT);
                        (false, UNVERIFIED_DIRECT_NOTE)
                    };
                    self.finalize_job(
                        job,
                        Some(internal_err_ev(id)),
                        ok,
                        true,
                        Some(note.to_owned()),
                    );
                }
            } else if kill_req {
                self.step_force_kill(id, chunk, max);
            } else if done {
                self.step_normal_exit(id, chunk, max);
            }
        }
    }

    fn fallback_pipe_eof_wait(&self) -> Duration {
        #[cfg(test)]
        if let Some(d) = self.fallback_pipe_eof_wait_override {
            return d;
        }
        FALLBACK_PIPE_EOF_WAIT
    }

    fn step_force_kill(&mut self, id: JobId, chunk: usize, max: usize) {
        let uses_cg = self.uses_cgroup_v2;
        let pipe_wait = self.fallback_pipe_eof_wait();
        let ov = self.proc_cgroup_override();
        let already_finished = self.finished_jobs.contains(&id);
        let (cg_root, self_cg, records, channel) = (
            &self.cgroup_root,
            &self.self_cgroup,
            &mut self.records,
            &mut self.channel,
        );
        let outcome = self.active.get_mut(&id).and_then(|j| {
            if uses_cg && j.st.scope.is_none() && !j.st.scope_closed {
                let _ = Self::attach_from_proc(records, cg_root, self_cg, ov.as_deref(), j, false);
            }
            j.issue_kill(uses_cg);
            if j.st.kill_fallback_direct {
                if j.st.launcher_exit.is_some() {
                    return Some(false);
                }
                if j.teardown_timed_out(uses_cg) {
                    j.kill_and_reap_launcher(Duration::from_millis(200));
                    return Some(false);
                }
                return None;
            }
            if j.st.launcher_exit.is_some() {
                if uses_cg {
                    if j.st.kill_issued && j.is_scope_empty() {
                        return Some(true);
                    }
                } else if j.confirm_pgrp_empty() {
                    if !already_finished {
                        j.drain_pipes(channel, chunk, max, true);
                    }
                    if j.fallback_pipes_ready_for_finalize(pipe_wait) || j.teardown_timed_out(false)
                    {
                        return Some(true);
                    }
                    return None;
                }
            }
            if j.teardown_timed_out(uses_cg) {
                j.kill_and_reap_launcher(Duration::from_millis(200));
                if uses_cg {
                    j.st.teardown_note
                        .get_or_insert_with(|| TEARDOWN_TIMEOUT_NOTE.to_owned());
                }
                return Some(false);
            }
            None
        });
        if let Some(confirmed) = outcome
            && let Some(job) = self.active.remove(&id)
        {
            let ev = if job.st.saw_oom {
                BackendEvent::KernelOomKilled(id)
            } else {
                BackendEvent::ForcedKill(id)
            };
            self.finalize_job(job, Some(ev), confirmed, true, None);
        }
    }

    fn step_normal_exit(&mut self, id: JobId, chunk: usize, max: usize) {
        let uses_cg = self.uses_cgroup_v2;
        let pipe_wait = self.fallback_pipe_eof_wait();
        let ready = {
            let Some(j) = self.active.get_mut(&id) else {
                return;
            };
            if uses_cg && j.st.saved_done.is_none() {
                j.st.saved_done = j
                    .state_file(".done")
                    .and_then(|p| cgroup::read_done_file(&p).ok().flatten());
            }
            if !self.finished_jobs.contains(&id) {
                j.drain_pipes(&mut self.channel, chunk, max, true);
            }
            if !uses_cg {
                if j.confirm_pgrp_empty() {
                    (j.fallback_pipes_ready_for_finalize(pipe_wait) || j.teardown_timed_out(false))
                        .then_some(true)
                } else {
                    j.teardown_timed_out(false).then_some(false)
                }
            } else if j.is_scope_empty() {
                Some(true)
            } else if j.st.kill_fallback_direct {
                Some(false)
            } else if j.teardown_timed_out(true) {
                j.st.teardown_note
                    .get_or_insert_with(|| TEARDOWN_TIMEOUT_NOTE.to_owned());
                Some(false)
            } else {
                if !j.st.sweep_issued && j.st.scope.is_some() && j.try_kill_scope_with_retry() {
                    j.st.sweep_issued = true;
                }
                None
            }
        };
        if let Some(confirmed) = ready
            && let Some(job) = self.active.remove(&id)
        {
            let (ev, killed) = self.classify_exit(&job);
            self.finalize_job(job, Some(ev), confirmed, killed, None);
        }
    }

    fn classify_exit(&self, job: &ActiveHostJob) -> (BackendEvent, bool) {
        let id = job.id;
        let done = job.st.saved_done.or_else(|| {
            job.state_file(".done")
                .and_then(|p| cgroup::read_done_file(&p).ok().flatten())
        });
        let oom = job.st.saw_oom
            || done.is_some_and(|d| d.oom_kill > 0)
            || job
                .st
                .scope
                .as_ref()
                .is_some_and(|s| s.read_oom_kill_count().is_ok_and(|n| n > 0));
        if oom {
            return (BackendEvent::KernelOomKilled(id), true);
        }
        let report = if matches!(job.st.launcher_exit, Some(ReapedExit::MissingEchild)) {
            FinishReport::Failed(FailureReason::InternalError)
        } else if job.st.coop_req {
            FinishReport::Cancelled
        } else if self.uses_cgroup_v2 {
            match done {
                Some(d) if d.exit_code == 0 => FinishReport::CompletedOk,
                Some(d) if d.killed_by_signal => FinishReport::Failed(FailureReason::WorkerCrash),
                Some(d) => FinishReport::SemanticError(SemanticError::NonZeroExit(d.exit_code)),
                None => FinishReport::Failed(FailureReason::InternalError),
            }
        } else {
            match job.st.launcher_exit {
                Some(ReapedExit::Known(sys::WaitExit::Exited(0))) => FinishReport::CompletedOk,
                Some(ReapedExit::Known(sys::WaitExit::Exited(c))) => {
                    FinishReport::SemanticError(SemanticError::NonZeroExit(c))
                }
                Some(ReapedExit::Known(sys::WaitExit::Signaled { .. })) => {
                    FinishReport::Failed(FailureReason::WorkerCrash)
                }
                _ => FinishReport::Failed(FailureReason::InternalError),
            }
        };
        (BackendEvent::Finished { job: id, report }, false)
    }

    fn attach_scope(&mut self, job: &mut ActiveHostJob, require_mem: bool) -> bool {
        if let Some(p) = job.state_file(".start")
            && let Ok(Some(info)) = cgroup::read_start_file(&p)
            && Self::attach_from_start(
                &mut self.records,
                &self.cgroup_root,
                &self.self_cgroup,
                job,
                &info,
                require_mem,
                false,
            )
        {
            return true;
        }
        let ov = self.proc_cgroup_override();
        Self::attach_from_proc(
            &mut self.records,
            &self.cgroup_root,
            &self.self_cgroup,
            ov.as_deref(),
            job,
            require_mem,
        )
    }

    fn terminate_and_reap_sync(&mut self, job: &mut ActiveHostJob) -> bool {
        let dl = Instant::now() + SYNC_STOP_TIMEOUT;
        let ok = if self.uses_cgroup_v2 {
            let start_dl = Instant::now() + START_WAIT_FOR_STOP;
            while job.st.scope.is_none() && !job.st.scope_closed && Instant::now() < start_dl {
                if self.attach_scope(job, job.require_mem()) {
                    break;
                }
                job.reap_launcher_now();
                if job.st.launcher_exit.is_some() {
                    break;
                }
                std::thread::sleep(SYNC_POLL_STEP);
            }
            if job.st.scope.is_some() {
                let _ = job.try_kill_scope_with_retry();
            } else if !job.st.scope_closed
                && let Some(fd) = &job.st.launcher_pidfd
            {
                let _ = fd.send_signal(sys::SIGNAL_KILL);
            }
            while Instant::now() < dl {
                let attached =
                    job.st.scope.is_none() && !job.st.scope_closed && self.attach_scope(job, false);
                job.reap_launcher_now();
                let live_sc =
                    job.st.scope.is_some() && !job.is_scope_empty() && !job.st.kill_fallback_direct;
                if attached || live_sc {
                    let _ = job.try_kill_scope_with_retry();
                }
                let unattached = job.st.scope.is_none() && !job.st.scope_closed;
                if job.st.launcher_exit.is_some() && (job.is_scope_empty() || unattached) {
                    break;
                }
                std::thread::sleep(SYNC_POLL_STEP);
            }
            !job.st.kill_fallback_direct && job.is_scope_empty() && job.st.launcher_exit.is_some()
        } else {
            job.issue_kill(false);
            while Instant::now() < dl {
                job.poll_exit(false);
                if job.st.launcher_exit.is_some() && job.confirm_pgrp_empty() {
                    break;
                }
                std::thread::sleep(SYNC_POLL_STEP);
            }
            let confirmed = !job.st.kill_fallback_direct
                && job.st.launcher_exit.is_some()
                && job.confirm_pgrp_empty();
            if confirmed && !job.pipes_closed() {
                let started = *job
                    .st
                    .fallback_pipe_eof_wait_started_at
                    .get_or_insert_with(Instant::now);
                let pipe_dl = dl.min(started + self.fallback_pipe_eof_wait());
                while !job.pipes_closed() && Instant::now() < pipe_dl {
                    if !self.finished_jobs.contains(&job.id) {
                        job.drain_pipes(
                            &mut self.channel,
                            FINALIZE_DRAIN_CHUNK,
                            FINALIZE_DRAIN_MAX_CHUNKS,
                            true,
                        );
                    }
                    if job.pipes_closed() {
                        break;
                    }
                    std::thread::sleep(SYNC_POLL_STEP);
                }
            }
            confirmed
        };
        if !ok {
            job.st
                .teardown_note
                .get_or_insert_with(|| TEARDOWN_TIMEOUT_NOTE.to_owned());
        }
        ok
    }

    fn collect_poll_entries(&self) -> Vec<sys::PollEntry<'_>> {
        let mut out = Vec::new();
        let p = sys::PollEntry::new;
        for j in self.active.values() {
            out.extend(j.st.stdout.as_ref().map(|f| p(f.as_fd())));
            out.extend(j.st.stderr.as_ref().map(|f| p(f.as_fd())));
            if j.st.launcher_exit.is_none() {
                out.extend(j.st.launcher_pidfd.as_ref().map(|f| p(f.as_fd())));
                if !j.st.kill_issued {
                    out.extend(j.st.worker_pidfd.as_ref().map(|f| p(f.as_fd())));
                }
            }
        }
        out
    }

    fn pop_next_backend_event(&mut self) -> Option<BackendEvent> {
        while let Some(msg) = self.channel.try_recv_control() {
            match msg {
                ControlMessage::Backend(ev) => return Some(ev),
                ControlMessage::Summary { job, summary } => {
                    if let Some(rec) = self.records.get_mut(&job) {
                        rec.output_summary = Some(summary);
                    }
                }
            }
        }
        None
    }

    fn build_command(
        &self,
        req: &BackendJobRequest,
        spec: &HostCommandSpec,
        env: &WorkerBudgetEnv,
        (seq, scratch_dir, report_path, stdin_file): (u64, &Path, &Path, Option<fs::File>),
    ) -> (Command, Option<String>, Option<PathBuf>) {
        let is_check = req.role.role() == WorkerRole::Check;
        let (mut cmd, unit, prefix) = if self.uses_cgroup_v2 {
            let unit = cgroup::scope_unit_name(std::process::id(), req.id, seq);
            let prefix = self.runtime_dir.join(format!("job-{}-{seq}", req.id.get()));
            let mut c = Command::new("systemd-run");
            let u = format!("--unit={unit}");
            c.args(["--user", "--scope", "--quiet", &u, "-p", "Delegate=yes"]);
            if let Some(hard) = req.budget.memory_hard_bytes {
                c.args(["-p", &format!("MemoryMax={hard}"), "-p", "MemorySwapMax=0"]);
            } else if req.budget.memory_soft_bytes.is_some() {
                c.args(["-p", "MemoryAccounting=yes"]);
            }
            c.env_clear();
            c.env("PATH", "/usr/bin:/bin");
            for bus_var in ["XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS", "HOME"] {
                if let Some(val) = std::env::var_os(bus_var) {
                    c.env(bus_var, val);
                }
            }
            let sh = [
                "--",
                "/bin/sh",
                "-c",
                cgroup::SCOPE_WRAPPER_SCRIPT,
                "krino-scope",
            ];
            c.args(sh).arg(&prefix);
            for (k, v) in &spec.extra_env {
                c.arg(format!("{k}={v}"));
            }
            c.arg("PATH=/usr/bin:/bin");
            let mut tmpdir_arg = OsString::from("TMPDIR=");
            tmpdir_arg.push(scratch_dir.as_os_str());
            c.arg(tmpdir_arg);
            let mut report_arg = OsString::from(report::REPORT_FILE_ENV);
            report_arg.push("=");
            report_arg.push(report_path.as_os_str());
            c.arg(report_arg);
            for (k, v) in env.env_pairs() {
                c.arg(format!("{k}={v}"));
            }
            c.arg(&spec.program).args(&spec.args);
            (c, Some(unit), Some(prefix))
        } else {
            let mut c = Command::new(&spec.program);
            c.args(&spec.args).process_group(0);
            c.env_clear();
            for (k, v) in &spec.extra_env {
                c.env(k, v);
            }
            c.env("PATH", "/usr/bin:/bin");
            c.env("TMPDIR", scratch_dir);
            c.env(report::REPORT_FILE_ENV, report_path);
            c.envs(env.env_pairs());
            (c, None, None)
        };
        if spec.forward_budget_args {
            cmd.args(env.cli_args());
        }
        if let Some(dir) = &spec.working_dir {
            cmd.current_dir(dir);
        } else if is_check {
            cmd.current_dir(scratch_dir);
        }
        let stdin_stdio = match stdin_file {
            Some(file) => Stdio::from(file),
            None => Stdio::null(),
        };
        cmd.stdin(stdin_stdio)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        sys::configure_no_core_dump(&mut cmd, self.core_rlimit_bytes);
        (cmd, unit, prefix)
    }

    fn cleanup_failed_pidfd_open(
        &mut self,
        id: JobId,
        mut child: Child,
        pid: u32,
        scratch_dir: Option<&Path>,
    ) {
        if !self.uses_cgroup_v2 {
            let _ = sys::signal_owned_pgrp(pid, sys::SIGNAL_KILL);
        }
        let _ = child.kill();
        let dl = Instant::now() + SYNC_STOP_TIMEOUT;
        while child.try_wait().ok().flatten().is_none() && Instant::now() < dl {
            std::thread::sleep(SYNC_POLL_STEP);
        }
        if !self.uses_cgroup_v2 {
            let _ = sys::reap_owned_pgrp(pid);
        }
        if let Some(rec) = self.records.get_mut(&id) {
            rec.stop_timeline.mark_killed();
            rec.teardown_scope = TeardownScope::Unconfirmed;
            rec.teardown_note = Some("failed to open launcher pidfd; child killed".to_owned());
            if let Some(dir) = scratch_dir {
                rec.scratch_cleanup = scratch::cleanup_job_scratch(dir, false);
            }
        }
        self.emit_internal_error(id);
    }
}

impl JobBackend for HostBackend {
    fn execution_mode(&self) -> ExecutionMode {
        ExecutionMode::HostSimulated
    }

    fn submit(&mut self, request: BackendJobRequest) {
        let env = match WorkerBudgetEnv::from_budget(&request.budget) {
            Ok(e) if e.assert_env_ready().is_ok() => e,
            _ => return self.emit_internal_error(request.id),
        };
        let Ok(mut pipeline) =
            OutputPipeline::for_budget(self.config.output_limits, &request.budget)
        else {
            return self.emit_internal_error(request.id);
        };
        let enf = self.memory_enforcement_for(&request.budget);
        self.records
            .insert(request.id, HostJobRecord::new(request.id, enf, env));

        let spec = (self.resolver)(&request);
        if request.role.role() == WorkerRole::Check && !spec.parse_sideband_report {
            if let Some(rec) = self.records.get_mut(&request.id) {
                rec.teardown_note = Some(
                    "clean check launch rejected: WorkerRole::Check requires parse_sideband_report=true"
                        .to_owned(),
                );
            }
            self.finished_jobs.insert(request.id);
            self.send_ev(BackendEvent::Finished {
                job: request.id,
                report: FinishReport::Failed(FailureReason::InvalidRoleDeclaration),
            });
            return;
        }
        if request.role.role() == WorkerRole::Check
            && let Err(reason) = validate_clean_check_launch(&spec)
        {
            if let Some(rec) = self.records.get_mut(&request.id) {
                rec.teardown_note = Some(format!("clean check launch rejected: {reason}"));
            }
            self.finished_jobs.insert(request.id);
            self.send_ev(BackendEvent::Finished {
                job: request.id,
                report: FinishReport::Failed(FailureReason::InvalidRoleDeclaration),
            });
            return;
        }
        if let Err(reason) = validate_host_command_spec(&spec) {
            if let Some(rec) = self.records.get_mut(&request.id) {
                rec.teardown_note = Some(format!("host command spec rejected: {reason}"));
            }
            return self.emit_internal_error(request.id);
        }
        if (!spec.stdout_line_prefixes.is_empty()
            && pipeline
                .set_stream_line_prefixes(StreamKind::Stdout, spec.stdout_line_prefixes.clone())
                .is_err())
            || (!spec.stderr_line_prefixes.is_empty()
                && pipeline
                    .set_stream_line_prefixes(StreamKind::Stderr, spec.stderr_line_prefixes.clone())
                    .is_err())
        {
            return self.emit_internal_error(request.id);
        }

        let seq = SCOPE_UNIT_SEQ.fetch_add(1, Ordering::Relaxed);
        let Ok(scratch_dir) =
            scratch::create_private_job_scratch(&self.runtime_dir, request.id, seq)
        else {
            return self.emit_internal_error(request.id);
        };
        if let Some(rec) = self.records.get_mut(&request.id) {
            rec.scratch_path = Some(scratch_dir.to_string_lossy().into_owned());
        }
        let report_path = self
            .runtime_dir
            .join(format!("job-{}-{seq}.report", request.id.get()));
        let (stdin_path, stdin_file) = match &spec.initial_stdin {
            Some(bytes) => {
                match prepare_initial_stdin_file(&self.runtime_dir, request.id, seq, bytes) {
                    Ok((path, file)) => (Some(path), Some(file)),
                    Err(err) => {
                        let cleanup = scratch::cleanup_job_scratch(&scratch_dir, true);
                        if let Some(rec) = self.records.get_mut(&request.id) {
                            rec.scratch_cleanup = cleanup;
                            rec.teardown_note = Some(format!("initial stdin setup failed: {err}"));
                        }
                        return self.emit_internal_error(request.id);
                    }
                }
            }
            None => (None, None),
        };

        let (mut cmd, unit_name, state_prefix) = self.build_command(
            &request,
            &spec,
            &env,
            (seq, &scratch_dir, &report_path, stdin_file),
        );
        let mut child = match cmd.spawn() {
            Ok(child) => child,
            Err(err) => {
                if let Some(p) = &stdin_path {
                    let _ = fs::remove_file(p);
                }
                let cleanup = scratch::cleanup_job_scratch(&scratch_dir, true);
                if let Some(rec) = self.records.get_mut(&request.id) {
                    rec.scratch_cleanup = cleanup;
                    rec.teardown_note = Some(format!("worker spawn failed: {err}"));
                }
                return self.emit_internal_error(request.id);
            }
        };
        let pid = child.id();
        let Ok(launcher_pidfd) = sys::PidFd::open(pid) else {
            if let Some(p) = &stdin_path {
                let _ = fs::remove_file(p);
            }
            self.cleanup_failed_pidfd_open(request.id, child, pid, Some(&scratch_dir));
            return;
        };
        let (stdout, stderr) = (child.stdout.take(), child.stderr.take());
        let nb = stdout
            .as_ref()
            .map_or(Ok(()), |fd| sys::set_nonblocking(fd.as_fd()))
            .and_then(|()| {
                stderr
                    .as_ref()
                    .map_or(Ok(()), |fd| sys::set_nonblocking(fd.as_fd()))
            });
        let mut job = ActiveHostJob::new(
            request.id,
            request.role.role(),
            request.budget,
            pid,
            pipeline,
        );
        (job.st.launcher_pidfd, job.st.unit_name, job.st.state_prefix) =
            (Some(launcher_pidfd), unit_name, state_prefix);
        job.st.scratch_dir = Some(scratch_dir);
        job.st.report_path = Some(report_path);
        job.st.stdin_path = stdin_path;
        job.st.parse_sideband_report = spec.parse_sideband_report;
        job.st.require_structured_report =
            spec.require_structured_report || request.role.role() == WorkerRole::Check;
        job.st.handoff_root = spec.handoff_root;
        job.st.max_export_bytes = spec.max_export_bytes;
        job.st.expected_digest = request.snapshot_digest;
        (job.st.stdout, job.st.stderr) = (stdout, stderr);
        if !self.uses_cgroup_v2 {
            (job.st.start_seen, job.st.started_emitted) = (true, true);
            (job.st.worker_pidfd, job.st.owned_pgid) = (sys::PidFd::open(pid).ok(), Some(pid));
        }
        if let Err(err) = nb {
            let ok = self.terminate_and_reap_sync(&mut job);
            let msg = Some(format!("failed to set pipe O_NONBLOCK: {err}"));
            return self.finalize_job(job, Some(internal_err_ev(request.id)), ok, true, msg);
        }
        if !self.uses_cgroup_v2 {
            self.send_ev(BackendEvent::Started(request.id));
        }
        self.active.insert(request.id, job);
    }

    fn request_cooperative_stop(&mut self, id: JobId) {
        self.record_acked(id, false);
        if let Some(job) = self.active.get_mut(&id) {
            job.st.coop_req = true;
            if !job.st.coop_sent && job.st.launcher_exit.is_none() {
                if let Some(fd) = &job.st.worker_pidfd {
                    let _ = fd.send_signal(sys::SIGNAL_TERM);
                    job.st.coop_sent = true;
                } else if let Some(pgid) = job.st.owned_pgid {
                    let _ = sys::signal_owned_pgrp(pgid, sys::SIGNAL_TERM);
                    job.st.coop_sent = true;
                }
            }
        }
    }

    fn force_kill(&mut self, id: JobId) {
        let uses_cg = self.uses_cgroup_v2;
        let Some(job) = self.active.get_mut(&id) else {
            return;
        };
        job.poll_exit(uses_cg);
        if job.st.launcher_exit.is_some() {
            return;
        }
        job.st.kill_req = true;
        job.st.kill_requested_at.get_or_insert_with(Instant::now);
        job.issue_kill(uses_cg);
        self.record_acked(id, true);
    }

    fn stop_queued(&mut self, id: JobId) {
        self.record_acked(id, true);
        if let Some(mut job) = self.active.remove(&id) {
            let confirmed = self.terminate_and_reap_sync(&mut job);
            self.finalize_job(job, None, confirmed, true, None);
        }
    }

    fn try_next_event(&mut self) -> Option<BackendEvent> {
        self.step_jobs();
        self.pop_next_backend_event()
    }

    fn wait_next_event(&mut self, deadline_ns: Option<u64>) -> Option<BackendEvent> {
        if let Some(ev) = self.try_next_event() {
            return Some(ev);
        }
        let due = |c: &mut dyn JobClock| deadline_ns.is_some_and(|d| c.now_ns() >= d);
        if due(&mut *self.clock) || self.active.is_empty() {
            return None;
        }
        let slice_ms = self.config.poll_slice_ms.max(1);
        let end = Instant::now() + Duration::from_millis(u64::try_from(slice_ms).unwrap_or(1));
        loop {
            let rem = end.saturating_duration_since(Instant::now());
            let mut ms = i32::try_from(rem.as_millis()).unwrap_or(slice_ms).max(1);
            if deadline_ns.is_some() {
                ms = ms.min(DEADLINE_POLL_STEP_MS);
            }
            let mut entries = self.collect_poll_entries();
            if entries.is_empty() {
                std::thread::sleep(Duration::from_millis(1).min(rem));
            } else if sys::poll_fds(&mut entries, ms).is_ok() {
                let _ = entries.iter().any(|e| e.readable || e.hangup || e.error);
            }
            drop(entries);
            if let Some(ev) = self.try_next_event() {
                return Some(ev);
            }
            if due(&mut *self.clock) || self.active.is_empty() || Instant::now() >= end {
                return None;
            }
        }
    }

    fn shutdown(&mut self) {
        let ids: Vec<JobId> = self.active.keys().copied().collect();
        for id in ids {
            self.record_acked(id, true);
        }
        for (id, mut job) in std::mem::take(&mut self.active) {
            let ok = self.terminate_and_reap_sync(&mut job);
            self.finalize_job(job, Some(BackendEvent::ForcedKill(id)), ok, true, None);
        }
        if let Err(e) = fs::remove_dir_all(&self.runtime_dir)
            && e.kind() != io::ErrorKind::NotFound
        {
            self.runtime_dir_cleanup_error = Some(format!(
                "failed to remove runtime_dir '{}': {e}",
                self.runtime_dir.display()
            ));
        } else {
            self.runtime_dir_cleanup_error = None;
        }
    }
}

impl Drop for HostBackend {
    fn drop(&mut self) {
        if !self.active.is_empty() {
            self.shutdown();
        } else {
            let _ = fs::remove_dir_all(&self.runtime_dir);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CancelDetail, CancelReason, CompileRoleConfig, CompletionKind, JobLayer, JobSpec,
        ManualClock, RunRoleConfig, TerminalState, Versions, WorkerRoleConfig,
    };
    use std::sync::{Mutex, MutexGuard, PoisonError};

    // Serialize unit tests that spawn subprocesses in this test binary so
    // concurrent fork()/exec() across threads cannot briefly inherit another
    // child's stdio pipe write end during fallback teardown.
    static SUBPROCESS_TEST_LOCK: Mutex<()> = Mutex::new(());

    fn lock_subprocess_tests() -> MutexGuard<'static, ()> {
        SUBPROCESS_TEST_LOCK
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    fn test_lim() -> OutputLimits {
        OutputLimits::new(StreamLimit::new(4096), 16, 256, 8, 256, 100)
    }

    fn test_backend(clock: &ManualClock) -> HostBackend {
        let cfg = HostBackendConfig::new(CgroupPolicy::ForceFallbackNoCgroup, test_lim());
        HostBackend::new(clock.fork(), cfg, |_| {
            HostCommandSpec::new("/bin/true").with_forward_budget_args(false)
        })
        .expect("backend")
    }

    fn spawn_sleep() -> u32 {
        Command::new("/bin/sleep")
            .arg("30")
            .spawn()
            .expect("sleep")
            .id()
    }

    fn spawn_exit_on_nonempty_file(watch: &Path) -> u32 {
        Command::new("/bin/sh")
            .args([
                "-c",
                r#"while [ ! -s "$1" ]; do sleep 0.01; done"#,
                "krino-watch",
            ])
            .arg(watch)
            .spawn()
            .expect("watcher")
            .id()
    }

    fn reap_bounded(pid: u32) {
        let dl = Instant::now() + Duration::from_secs(5);
        while Instant::now() < dl && sys::try_wait_pid(pid).ok().flatten().is_none() {
            std::thread::sleep(Duration::from_millis(5));
        }
    }

    fn sleep_job(id: JobId, unit: &str, pfx: Option<PathBuf>) -> (u32, ActiveHostJob) {
        let (pid, b) = (spawn_sleep(), JobBudget::new(1, 500));
        let pipe = OutputPipeline::for_budget(test_lim(), &b).expect("pipe");
        let mut job = ActiveHostJob::new(id, WorkerRole::Run, b, pid, pipe);
        (job.st.launcher_pidfd, job.st.unit_name, job.st.state_prefix) =
            (sys::PidFd::open(pid).ok(), Some(unit.to_owned()), pfx);
        (pid, job)
    }

    fn create_mock_scope(root: &Path, unit: &str, mem_max: &str, swap_max: &str) -> PathBuf {
        let dir = root.join("user.slice").join(unit);
        fs::create_dir_all(&dir).expect("mock scope dir");
        fs::write(dir.join("cgroup.procs"), "").expect("cgroup.procs");
        fs::write(dir.join("cgroup.kill"), "").expect("cgroup.kill");
        fs::write(dir.join("cgroup.controllers"), "cpu memory pids\n").expect("controllers");
        fs::write(dir.join("memory.max"), mem_max).expect("memory.max");
        fs::write(dir.join("memory.swap.max"), swap_max).expect("memory.swap.max");
        dir
    }

    #[test]
    fn externally_reaped_launcher_echild_yields_internal_error() {
        let _guard = lock_subprocess_tests();
        let clock = ManualClock::new(0);
        let mut layer = JobLayer::new(test_backend(&clock), clock);
        let s = layer.open_session().expect("session");
        let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());
        let spec = JobSpec::single(s, Versions::new(1, 0, 0));
        let job = layer
            .submit_single(spec, role, JobBudget::new(1, 500), SnapshotDigest::zero())
            .expect("submit");
        reap_bounded(layer.backend().active.get(&job).expect("job").launcher_pid);
        let dl = Instant::now() + Duration::from_secs(5);
        while layer.terminal(job).is_none() && Instant::now() < dl {
            let _ = layer.poll_backend();
            let _ = layer.wait_one_event();
        }
        assert_eq!(
            layer.terminal(job),
            Some(TerminalState::Failed(FailureReason::InternalError))
        );
        assert!(layer.shutdown().is_empty());
    }

    #[test]
    fn unverified_start_file_yields_internal_error_and_reaps_launcher() {
        let _guard = lock_subprocess_tests();
        let clock = ManualClock::new(10);
        let mut b = test_backend(&clock);
        (b.uses_cgroup_v2, b.self_cgroup) = (true, "/user.slice/self.scope".to_owned());
        let (id, pfx) = (
            JobId::new(901).expect("id"),
            b.runtime_dir.join("unverified-test"),
        );
        fs::write(
            format!("{}.start", pfx.display()),
            "pid=999999\ncgroup=/user.slice/x.scope\n",
        )
        .expect("start");
        let env = WorkerBudgetEnv::from_budget(&JobBudget::new(1, 500)).expect("env");
        let enf = MemoryEnforcement::CgroupV2 {
            soft_bytes: None,
            hard_bytes: 1024,
        };
        b.records.insert(id, HostJobRecord::new(id, enf, env));
        let (pid, job) = sleep_job(id, "krino-job-1-901-1.scope", Some(pfx));
        b.active.insert(id, job);
        b.step_jobs();
        assert!(b.active.is_empty());
        assert_eq!(b.pop_next_backend_event(), Some(internal_err_ev(id)));
        let rec = b.record(id).expect("record");
        assert_eq!(rec.stop_timeline.last_worker_stopped_ns, None);
        assert_eq!(rec.teardown_scope, TeardownScope::Unconfirmed);
        assert!(rec.teardown_note.is_some());
        assert!(sys::try_wait_pid(pid).is_err_and(|e| sys::is_echild(&e)));
    }

    #[test]
    fn cgroup_kill_failure_sets_direct_fallback_and_teardown_note() {
        let _guard = lock_subprocess_tests();
        let clock = ManualClock::new(10);
        let b = test_backend(&clock);
        let unit = "expected-unit.scope";
        let dir = b.runtime_dir.join(unit);
        fs::create_dir_all(dir.join("cgroup.kill")).expect("cgroup.kill dir");
        let (pid, mut job) = sleep_job(JobId::new(902).expect("id"), unit, None);
        let wpid = spawn_sleep();
        job.st.worker_pidfd = sys::PidFd::open(wpid).ok();
        job.st.scope = Some(VerifiedScope::for_test(unit.to_owned(), dir));
        for attempt in 1..MAX_KILL_SCOPE_RETRIES {
            assert!(!job.try_kill_scope_with_retry() && !job.st.kill_fallback_direct);
            assert_eq!(job.st.kill_retry_count, attempt);
        }
        assert!(!job.try_kill_scope_with_retry() && job.st.kill_fallback_direct);
        assert!(job.st.teardown_note.is_some());
        for p in [pid, wpid] {
            reap_bounded(p);
            assert!(sys::try_wait_pid(p).is_err_and(|e| sys::is_echild(&e)));
        }
    }

    #[test]
    fn unverified_reaped_launcher_never_reports_cgroup_v2() {
        let _guard = lock_subprocess_tests();
        let clock = ManualClock::new(10);
        let mut b = test_backend(&clock);
        (b.uses_cgroup_v2, b.self_cgroup) = (true, "/user.slice/self.scope".to_owned());
        let id = JobId::new(903).expect("id");
        let pfx = b.runtime_dir.join("reaped-unverified");
        fs::write(
            format!("{}.start", pfx.display()),
            "pid=999999\ncgroup=/user.slice/forged.scope\n",
        )
        .expect("start");
        let budget = JobBudget::new(1, 500).with_memory_limits(None, Some(64 * 1024 * 1024));
        let env = WorkerBudgetEnv::from_budget(&budget).expect("env");
        let enf = b.memory_enforcement_for(&budget);
        assert!(!enf.is_enforced());
        b.records.insert(id, HostJobRecord::new(id, enf, env));

        let pid = Command::new("/bin/true").spawn().expect("true").id();
        reap_bounded(pid);
        let pipe = OutputPipeline::for_budget(test_lim(), &budget).expect("pipe");
        let mut job = ActiveHostJob::new(id, WorkerRole::Run, budget, pid, pipe);
        job.st.unit_name = Some("krino-job-1-903-1.scope".to_owned());
        job.st.state_prefix = Some(pfx);
        b.active.insert(id, job);

        b.step_jobs();
        assert!(b.active.is_empty());
        assert_eq!(b.pop_next_backend_event(), Some(internal_err_ev(id)));
        let rec = b.record(id).expect("record");
        assert_eq!(rec.teardown_scope, TeardownScope::Unconfirmed);
        assert!(!rec.memory_enforcement.is_enforced());
        assert!(
            rec.memory_enforcement
                .to_string()
                .contains("scope path verification failed")
        );
    }

    #[test]
    fn unverified_scope_reason_distinguishes_parse_path_and_ceiling_failures() {
        let _guard = lock_subprocess_tests();
        let clock = ManualClock::new(10);
        let mut b = test_backend(&clock);
        (b.uses_cgroup_v2, b.self_cgroup) = (true, "/user.slice/self.scope".to_owned());
        b.cgroup_root = b.runtime_dir.clone();

        let hard = 64 * 1024 * 1024u64;
        let budget = JobBudget::new(1, 500).with_memory_limits(None, Some(hard));
        let env = WorkerBudgetEnv::from_budget(&budget).expect("env");

        let unit_ceiling = "krino-job-1-906-1.scope";
        let _ = create_mock_scope(&b.runtime_dir, unit_ceiling, "999999999\n", "0\n");

        let cases = [
            (
                904u64,
                "krino-job-1-904-1.scope",
                "malformed-start-content\n".to_owned(),
                "start file malformed or unreadable",
            ),
            (
                905u64,
                "krino-job-1-905-1.scope",
                "pid=999999\ncgroup=/user.slice/wrong.scope\n".to_owned(),
                "scope path verification failed",
            ),
            (
                906u64,
                unit_ceiling,
                format!("pid=999999\ncgroup=/user.slice/{unit_ceiling}\n"),
                "cgroup memory ceiling verification failed",
            ),
        ];

        for (raw_id, unit, start_text, expected_phrase) in cases {
            let id = JobId::new(raw_id).expect("id");
            let pfx = b.runtime_dir.join(format!("reason-{raw_id}"));
            fs::write(format!("{}.start", pfx.display()), start_text).expect("start");
            let enf = b.memory_enforcement_for(&budget);
            b.records.insert(id, HostJobRecord::new(id, enf, env));
            let pid = spawn_sleep();
            let pipe = OutputPipeline::for_budget(test_lim(), &budget).expect("pipe");
            let mut job = ActiveHostJob::new(id, WorkerRole::Run, budget, pid, pipe);
            job.st.launcher_pidfd = sys::PidFd::open(pid).ok();
            job.st.unit_name = Some(unit.to_owned());
            job.st.state_prefix = Some(pfx);
            b.active.insert(id, job);

            b.step_jobs();
            assert_eq!(b.pop_next_backend_event(), Some(internal_err_ev(id)));
            let rec = b.record(id).expect("record");
            assert!(!rec.memory_enforcement.is_enforced());
            let rendered = rec.memory_enforcement.to_string();
            assert!(
                rendered.contains(expected_phrase),
                "expected '{expected_phrase}' in '{rendered}'"
            );
            assert!(sys::try_wait_pid(pid).is_err_and(|e| sys::is_echild(&e)));
        }
    }

    #[test]
    fn unverified_proc_attached_sweeps_and_downgrades() {
        let _guard = lock_subprocess_tests();
        let clock = ManualClock::new(10);
        let mut b = test_backend(&clock);
        (b.uses_cgroup_v2, b.self_cgroup) = (true, "/user.slice/self.scope".to_owned());
        b.cgroup_root = b.runtime_dir.clone();

        let id = JobId::new(907).expect("id");
        let unit = "krino-job-1-907-1.scope";
        let scope_dir = create_mock_scope(&b.runtime_dir, unit, "999999999\n", "0\n");
        b.proc_cgroup_override = Some(format!("/user.slice/{unit}"));

        let pfx = b.runtime_dir.join("proc-sweep");
        fs::write(
            format!("{}.start", pfx.display()),
            format!("pid=999999\ncgroup=/user.slice/{unit}\n"),
        )
        .expect("start");
        let budget = JobBudget::new(1, 500).with_memory_limits(None, Some(64 * 1024 * 1024));
        let env = WorkerBudgetEnv::from_budget(&budget).expect("env");
        let enf = b.memory_enforcement_for(&budget);
        b.records.insert(id, HostJobRecord::new(id, enf, env));

        let pid = spawn_exit_on_nonempty_file(&scope_dir.join("cgroup.kill"));
        let pipe = OutputPipeline::for_budget(test_lim(), &budget).expect("pipe");
        let mut job = ActiveHostJob::new(id, WorkerRole::Run, budget, pid, pipe);
        job.st.launcher_pidfd = sys::PidFd::open(pid).ok();
        job.st.unit_name = Some(unit.to_owned());
        job.st.state_prefix = Some(pfx);
        b.active.insert(id, job);

        b.step_jobs();
        assert!(b.active.is_empty());
        assert_eq!(b.pop_next_backend_event(), Some(internal_err_ev(id)));
        let rec = b.record(id).expect("record");
        assert_eq!(rec.teardown_scope, TeardownScope::ProcessTreeConfirmed);
        assert_eq!(rec.teardown_note.as_deref(), Some(UNVERIFIED_SWEPT_NOTE));
        assert!(!rec.memory_enforcement.is_enforced());
        assert!(
            rec.memory_enforcement
                .to_string()
                .contains("cgroup memory ceiling verification failed")
        );
        assert_eq!(
            fs::read_to_string(scope_dir.join("cgroup.kill")).expect("kill"),
            "1"
        );
        assert!(sys::try_wait_pid(pid).is_err_and(|e| sys::is_echild(&e)));
    }

    #[test]
    fn force_kill_timeout_kills_and_reaps_unattached_launcher() {
        let _guard = lock_subprocess_tests();
        let clock = ManualClock::new(10);
        let mut b = test_backend(&clock);
        (b.uses_cgroup_v2, b.self_cgroup) = (true, "/user.slice/self.scope".to_owned());
        let id = JobId::new(908).expect("id");
        let budget = JobBudget::new(1, 500);
        let env = WorkerBudgetEnv::from_budget(&budget).expect("env");
        b.records.insert(
            id,
            HostJobRecord::new(id, b.memory_enforcement_for(&budget), env),
        );

        let scratch_dir =
            scratch::create_private_job_scratch(&b.runtime_dir, id, 1).expect("scratch");
        let scratch_str = scratch_dir.to_string_lossy().into_owned();
        let (pid, mut job) = sleep_job(id, "krino-job-1-908-1.scope", None);
        job.st.scratch_dir = Some(scratch_dir.clone());
        job.st.kill_req = true;
        job.st.kill_requested_at =
            Some(Instant::now() - SYNC_STOP_TIMEOUT - Duration::from_secs(1));
        b.active.insert(id, job);

        b.step_jobs();
        assert!(b.active.is_empty());
        assert_eq!(
            b.pop_next_backend_event(),
            Some(BackendEvent::ForcedKill(id))
        );
        let rec = b.record(id).expect("record");
        assert_eq!(rec.teardown_scope, TeardownScope::Unconfirmed);
        assert!(
            rec.teardown_note
                .as_deref()
                .is_some_and(|n| n.contains(TEARDOWN_TIMEOUT_NOTE) && n.contains(&scratch_str))
        );
        assert_eq!(
            rec.scratch_cleanup,
            ScratchCleanup::RetainedUnconfirmedTeardown { path: scratch_str }
        );
        assert!(scratch_dir.exists());
        assert!(sys::try_wait_pid(pid).is_err_and(|e| sys::is_echild(&e)));

        b.shutdown();
        assert!(!scratch_dir.exists());
    }

    #[test]
    fn sync_stop_attaches_scope_before_reaping_launcher() {
        let _guard = lock_subprocess_tests();
        let clock = ManualClock::new(10);
        let mut b = test_backend(&clock);
        (b.uses_cgroup_v2, b.self_cgroup) = (true, "/user.slice/self.scope".to_owned());
        b.cgroup_root = b.runtime_dir.clone();

        let id = JobId::new(909).expect("id");
        let unit = "krino-job-1-909-1.scope";
        let hard = 64 * 1024 * 1024u64;
        let scope_dir = create_mock_scope(&b.runtime_dir, unit, &format!("{hard}\n"), "0\n");

        let pfx = b.runtime_dir.join("sync-stop");
        fs::write(
            format!("{}.start", pfx.display()),
            format!("pid=999999\ncgroup=/user.slice/{unit}\n"),
        )
        .expect("start");
        let budget = JobBudget::new(1, 500).with_memory_limits(None, Some(hard));
        let env = WorkerBudgetEnv::from_budget(&budget).expect("env");
        b.records.insert(
            id,
            HostJobRecord::new(id, b.memory_enforcement_for(&budget), env),
        );

        let pid = spawn_exit_on_nonempty_file(&scope_dir.join("cgroup.kill"));
        let pipe = OutputPipeline::for_budget(test_lim(), &budget).expect("pipe");
        let mut job = ActiveHostJob::new(id, WorkerRole::Run, budget, pid, pipe);
        job.st.launcher_pidfd = sys::PidFd::open(pid).ok();
        job.st.unit_name = Some(unit.to_owned());
        job.st.state_prefix = Some(pfx);
        b.active.insert(id, job);

        b.stop_queued(id);
        assert!(b.active.is_empty());
        let rec = b.record(id).expect("record");
        assert_eq!(rec.teardown_scope, TeardownScope::ProcessTreeConfirmed);
        assert_eq!(
            rec.scope_path.as_deref(),
            Some(scope_dir.to_string_lossy().as_ref())
        );
        assert_eq!(
            fs::read_to_string(scope_dir.join("cgroup.kill")).expect("kill"),
            "1"
        );
        assert!(sys::try_wait_pid(pid).is_err_and(|e| sys::is_echild(&e)));
    }

    #[test]
    fn launcher_pidfd_open_failure_cleans_child_and_marks_record() {
        let _guard = lock_subprocess_tests();
        let clock = ManualClock::new(10);
        let mut b = test_backend(&clock);
        let id = JobId::new(910).expect("id");
        let budget = JobBudget::new(1, 500);
        let env = WorkerBudgetEnv::from_budget(&budget).expect("env");
        b.records.insert(
            id,
            HostJobRecord::new(id, b.memory_enforcement_for(&budget), env),
        );

        let scratch_dir =
            scratch::create_private_job_scratch(&b.runtime_dir, id, 1).expect("scratch");
        let scratch_str = scratch_dir.to_string_lossy().into_owned();
        let child = Command::new("/bin/sleep")
            .arg("30")
            .process_group(0)
            .spawn()
            .expect("sleep");
        let pid = child.id();

        b.cleanup_failed_pidfd_open(id, child, pid, Some(&scratch_dir));
        assert!(b.finished_jobs.contains(&id));
        assert_eq!(b.pop_next_backend_event(), Some(internal_err_ev(id)));
        let rec = b.record(id).expect("record");
        assert!(rec.stop_timeline.killed);
        assert_eq!(rec.teardown_scope, TeardownScope::Unconfirmed);
        assert!(
            rec.teardown_note
                .as_deref()
                .is_some_and(|n| n.contains("pidfd"))
        );
        assert_eq!(
            rec.scratch_cleanup,
            ScratchCleanup::RetainedUnconfirmedTeardown { path: scratch_str }
        );
        assert!(scratch_dir.exists());
        assert!(sys::try_wait_pid(pid).is_err_and(|e| sys::is_echild(&e)));

        b.shutdown();
        assert!(!scratch_dir.exists());
    }

    #[test]
    fn finalize_job_rejects_check_accepted_when_teardown_unconfirmed() {
        let _guard = lock_subprocess_tests();
        let clock = ManualClock::new(10);
        let mut b = test_backend(&clock);
        let id = JobId::new(911).expect("id");
        let digest = SnapshotDigest::new([0x44u8; 32]);
        let budget = JobBudget::new(1, 500);
        let env = WorkerBudgetEnv::from_budget(&budget).expect("env");
        b.records.insert(
            id,
            HostJobRecord::new(id, b.memory_enforcement_for(&budget), env),
        );

        let scratch_dir =
            scratch::create_private_job_scratch(&b.runtime_dir, id, 1).expect("scratch");
        let scratch_str = scratch_dir.to_string_lossy().into_owned();
        let report_path = b.runtime_dir.join("check-unconf.report");
        fs::write(
            &report_path,
            format!(
                "final check_accepted digest={}\n",
                report::format_digest_hex(digest)
            ),
        )
        .expect("write report");

        let pipe = OutputPipeline::for_budget(test_lim(), &budget).expect("pipe");
        let mut job = ActiveHostJob::new(id, WorkerRole::Check, budget, 999_999, pipe);
        job.st.launcher_exit = Some(ReapedExit::Known(sys::WaitExit::Exited(0)));
        job.st.scratch_dir = Some(scratch_dir.clone());
        job.st.report_path = Some(report_path);
        job.st.require_structured_report = true;
        job.st.expected_digest = digest;

        b.finalize_job(
            job,
            Some(BackendEvent::Finished {
                job: id,
                report: FinishReport::CompletedOk,
            }),
            false,
            false,
            None,
        );
        assert_eq!(
            b.pop_next_backend_event(),
            Some(BackendEvent::Finished {
                job: id,
                report: FinishReport::Failed(FailureReason::ProtocolError),
            })
        );
        let rec = b.record(id).expect("record");
        assert_eq!(rec.teardown_scope, TeardownScope::Unconfirmed);
        assert!(
            rec.handoff_report
                .as_ref()
                .and_then(|h| h.protocol_error.as_deref())
                .is_some_and(|e| e.contains("unconfirmed teardown"))
        );
        assert_eq!(
            rec.scratch_cleanup,
            ScratchCleanup::RetainedUnconfirmedTeardown { path: scratch_str }
        );
        assert!(scratch_dir.exists());

        b.shutdown();
        assert!(!scratch_dir.exists());
    }

    #[test]
    fn probe_script_rejects_missing_or_nonzero_swap_max() {
        let _guard = lock_subprocess_tests();
        let clock = ManualClock::new(10);
        let b = test_backend(&clock);
        let dir = b.runtime_dir.join("probe-mock");
        fs::create_dir_all(&dir).expect("dir");
        fs::write(dir.join("cgroup.controllers"), "cpu memory pids\n").expect("controllers");
        fs::write(dir.join("cgroup.kill"), "").expect("kill");
        fs::write(dir.join("memory.max"), "67108864\n").expect("max");

        let run_probe = || {
            Command::new("/bin/sh")
                .args(["-c", cgroup::PROBE_CHECK_SCRIPT])
                .env("KRINO_PROBE_CGROUP_DIR", &dir)
                .status()
                .expect("probe sh")
                .success()
        };

        assert!(!run_probe(), "missing memory.swap.max must fail probe");
        fs::write(dir.join("memory.swap.max"), "1\n").expect("swap 1");
        assert!(!run_probe(), "non-zero memory.swap.max=1 must fail probe");
        fs::write(dir.join("memory.swap.max"), "max\n").expect("swap max");
        assert!(!run_probe(), "non-zero memory.swap.max=max must fail probe");
        fs::write(dir.join("memory.swap.max"), "0\n").expect("swap 0");
        assert!(run_probe(), "valid memory.swap.max=0 must pass probe");
    }

    #[test]
    fn shutdown_records_and_clears_runtime_dir_cleanup_error() {
        let _guard = lock_subprocess_tests();
        use std::os::unix::fs::PermissionsExt;

        struct RestoreDirPerms(PathBuf);
        impl Drop for RestoreDirPerms {
            fn drop(&mut self) {
                if self.0.exists() {
                    let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(0o700));
                }
            }
        }

        let clock = ManualClock::new(10);
        let mut b = test_backend(&clock);
        let locked = b.runtime_dir.join("locked-runtime-subdir");
        fs::create_dir_all(&locked).expect("create locked subdir");
        fs::write(locked.join("pinned.txt"), b"x").expect("write pinned");
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o500)).expect("chmod 0500");
        let _guard = RestoreDirPerms(locked.clone());

        assert_eq!(b.runtime_dir_cleanup_error(), None);
        b.shutdown();
        let rt_str = b.runtime_dir.display().to_string();
        assert!(
            b.runtime_dir_cleanup_error()
                .is_some_and(|e| e.contains(&rt_str)),
            "expected runtime_dir cleanup error mentioning '{rt_str}', got {:?}",
            b.runtime_dir_cleanup_error()
        );

        fs::set_permissions(&locked, fs::Permissions::from_mode(0o700)).expect("chmod 0700");
        b.shutdown();
        assert_eq!(b.runtime_dir_cleanup_error(), None);
        assert!(!b.runtime_dir.exists());
    }

    fn spawn_fallback_pipe_holder_unit_case(
        label: &str,
        wait_override: Duration,
        stay_alive: bool,
    ) -> (
        JobLayer<HostBackend, ManualClock>,
        ManualClock,
        JobId,
        u32,
        u32,
        fs::File,
    ) {
        let clock = ManualClock::new(10);
        let mut backend = HostBackend::new(
            clock.fork(),
            HostBackendConfig::new(CgroupPolicy::ForceFallbackNoCgroup, test_lim()),
            |_| HostCommandSpec::new("/bin/true"),
        )
        .expect("fallback backend");
        assert!(!backend.uses_cgroup_v2());

        let dir = backend.runtime_dir.join(format!("unit-{label}"));
        fs::create_dir_all(&dir).expect("create unit dir");
        let w_pid_file = dir.join("worker.pid");
        let h_pid_file = dir.join("holder.pid");
        let gate_fifo = dir.join("gate.fifo");
        assert!(
            Command::new("mkfifo")
                .arg(&gate_fifo)
                .status()
                .expect("mkfifo")
                .success()
        );
        let gate_rw = fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(&gate_fifo)
            .expect("open gate fifo");

        let w_str = w_pid_file.to_string_lossy().into_owned();
        let h_str = h_pid_file.to_string_lossy().into_owned();
        let f_str = gate_fifo.to_string_lossy().into_owned();
        // The detached setsid holder opens the FIFO read end (`exec 3< "$2"`)
        // BEFORE publishing its PID file so that releasing/dropping `gate_rw`
        // can never race ahead of the holder's FIFO open.
        let script = if stay_alive {
            concat!(
                "trap '' TERM\n",
                "printf '%s\\n' \"$$\" > \"$1.tmp\" && mv \"$1.tmp\" \"$1\"\n",
                "setsid /bin/sh -c ",
                "'exec 3< \"$2\"; printf \"%s\\n\" \"$$\" > \"$1.tmp\" && mv \"$1.tmp\" \"$1\"; ",
                "read -r _ <&3' ",
                "krino-unit-holder \"$2\" \"$3\" </dev/null &\n",
                "while [ ! -e \"$2\" ]; do sleep 0.005; done\n",
                "while true; do sleep 1; done\n",
            )
        } else {
            concat!(
                "printf '%s\\n' \"$$\" > \"$1.tmp\" && mv \"$1.tmp\" \"$1\"\n",
                "setsid /bin/sh -c ",
                "'exec 3< \"$2\"; printf \"%s\\n\" \"$$\" > \"$1.tmp\" && mv \"$1.tmp\" \"$1\"; ",
                "read -r _ <&3' ",
                "krino-unit-holder \"$2\" \"$3\" </dev/null &\n",
                "while [ ! -e \"$2\" ]; do sleep 0.005; done\n",
                "exit 0\n",
            )
        };
        backend.resolver = Box::new(move |_| {
            HostCommandSpec::new("/bin/sh")
                .with_args(["-c", script, "krino-unit-worker", &w_str, &h_str, &f_str])
                .with_extra_env([("PATH", "/usr/bin:/bin")])
                .with_forward_budget_args(false)
                .with_parse_sideband_report(false)
        });
        backend.fallback_pipe_eof_wait_override = Some(wait_override);

        let mut layer = JobLayer::new(backend, clock.clone());
        let session = layer.open_session().expect("session");
        let job = layer
            .submit_single(
                JobSpec::single(session, Versions::new(1, 0, 0)),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
                JobBudget::new(1, 50),
                SnapshotDigest::zero(),
            )
            .expect("submit");

        let ready_dl = Instant::now() + Duration::from_secs(10);
        let (worker_pid, holder_pid) = loop {
            layer.poll_backend();
            if w_pid_file.exists() && h_pid_file.exists() {
                let w: u32 = fs::read_to_string(&w_pid_file)
                    .expect("w pid")
                    .trim()
                    .parse()
                    .expect("parse w");
                let h: u32 = fs::read_to_string(&h_pid_file)
                    .expect("h pid")
                    .trim()
                    .parse()
                    .expect("parse h");
                if stay_alive || !Path::new(&format!("/proc/{w}/stat")).exists() {
                    break (w, h);
                }
            }
            assert!(
                Instant::now() < ready_dl,
                "worker/holder did not reach ready state"
            );
            std::thread::sleep(Duration::from_millis(2));
        };
        (layer, clock, job, worker_pid, holder_pid, gate_rw)
    }

    fn reap_holder_assert(holder_pid: u32) {
        let stat = format!("/proc/{holder_pid}/stat");
        let clean_dl = Instant::now() + Duration::from_secs(3);
        while Path::new(&stat).exists() && Instant::now() < clean_dl {
            let _ = crate::host::reap_adopted_child_if_owned(holder_pid);
            std::thread::sleep(Duration::from_millis(5));
        }
        let _ = crate::host::reap_adopted_child_if_owned(holder_pid);
        assert!(
            !Path::new(&stat).exists(),
            "detached pipe holder {holder_pid} must exit and be reaped"
        );
    }

    fn assert_monotonic_confirmed_timeline(rec: &HostJobRecord) {
        let tl = &rec.stop_timeline;
        let pub_stop = tl
            .publishing_stopped_ns
            .expect("confirmed teardown must stamp publishing_stopped_ns");
        let last = tl
            .last_worker_stopped_ns
            .expect("confirmed teardown must stamp last_worker_stopped_ns");
        let reusable = tl
            .reusable_ns
            .expect("confirmed teardown must stamp reusable_ns");
        if let Some(acked) = tl.acked_ns {
            assert!(
                acked <= pub_stop,
                "acked_ns > publishing_stopped_ns: {tl:?}"
            );
        }
        assert!(
            pub_stop <= last,
            "publishing_stopped_ns > last_worker_stopped_ns: {tl:?}"
        );
        assert!(
            last <= reusable,
            "last_worker_stopped_ns > reusable_ns: {tl:?}"
        );
    }

    #[test]
    fn fallback_pipe_eof_wait_override_covers_transient_and_persistent_pipes() {
        let _guard = lock_subprocess_tests();

        let run_case = |label: &str, wait_override: Duration, release_before_timeout: bool| {
            let (mut layer, _clock, job, _worker_pid, holder_pid, mut gate_rw) =
                spawn_fallback_pipe_holder_unit_case(label, wait_override, false);

            if release_before_timeout {
                layer.poll_backend();
                assert!(
                    layer.terminal(job).is_none(),
                    "must remain pending during 5s pipe-EOF grace window"
                );
                gate_rw.write_all(b"go\n").expect("write gate");
                gate_rw.flush().expect("flush gate");
            }

            let term_dl = Instant::now() + Duration::from_secs(5);
            while layer.terminal(job).is_none() && Instant::now() < term_dl {
                layer.poll_backend();
                if layer.terminal(job).is_none() {
                    let _ = layer.wait_one_event();
                }
            }
            assert_eq!(
                layer.terminal(job),
                Some(TerminalState::Completed(CompletedOutcome::Succeeded(
                    CompletionKind::Standard
                )))
            );
            let rec = layer.backend().record(job).expect("record").clone();
            assert!(layer.shutdown().is_empty());

            if !release_before_timeout {
                let _ = gate_rw.write_all(b"go\n");
                let _ = gate_rw.flush();
            }
            drop(gate_rw);
            reap_holder_assert(holder_pid);
            rec
        };

        // Generous 5s override leaves ample headroom on loaded CI.
        let transient = run_case("normal-transient", Duration::from_secs(5), true);
        assert_eq!(transient.teardown_scope, TeardownScope::ProcessGroupOnly);
        assert_monotonic_confirmed_timeline(&transient);

        // Short 40ms override exercises timeout -> Unconfirmed.
        let persistent = run_case("normal-persistent", Duration::from_millis(40), false);
        assert_eq!(persistent.teardown_scope, TeardownScope::Unconfirmed);
        assert_eq!(persistent.stop_timeline.last_worker_stopped_ns, None);
        assert_eq!(persistent.stop_timeline.reusable_ns, None);
        assert!(
            persistent
                .teardown_note
                .as_deref()
                .is_some_and(|n| n.contains("inherited pipes remained open"))
        );
    }

    #[test]
    fn fallback_pipe_eof_wait_override_covers_force_kill_and_sync_shutdown() {
        let _guard = lock_subprocess_tests();

        // 1. Force-kill path (`step_force_kill`) with generous 5s pipe-EOF wait.
        {
            let (mut layer, clock, job, worker_pid, holder_pid, mut gate_rw) =
                spawn_fallback_pipe_holder_unit_case(
                    "force-kill-transient",
                    Duration::from_secs(5),
                    true,
                );
            let _ = layer.cancel(job, CancelReason::UserStop);
            clock.advance_ns(200);
            layer.tick_clock();

            let reap_dl = Instant::now() + Duration::from_secs(10);
            while Path::new(&format!("/proc/{worker_pid}/stat")).exists() {
                layer.poll_backend();
                assert!(
                    Instant::now() < reap_dl,
                    "force-killed worker did not exit and reap"
                );
                std::thread::sleep(Duration::from_millis(2));
            }

            layer.poll_backend();
            assert!(
                layer.terminal(job).is_none(),
                "force-kill path must remain pending during 5s pipe-EOF grace window"
            );

            gate_rw.write_all(b"go\n").expect("write gate");
            gate_rw.flush().expect("flush gate");

            let term_dl = Instant::now() + Duration::from_secs(5);
            while layer.terminal(job).is_none() && Instant::now() < term_dl {
                layer.poll_backend();
                if layer.terminal(job).is_none() {
                    let _ = layer.wait_one_event();
                }
            }
            assert_eq!(
                layer.terminal(job),
                Some(TerminalState::Cancelled(CancelDetail {
                    reason: CancelReason::UserStop,
                    forced: true,
                    budget_note: None,
                }))
            );
            let rec = layer.backend().record(job).expect("record").clone();
            assert_eq!(rec.teardown_scope, TeardownScope::ProcessGroupOnly);
            assert_monotonic_confirmed_timeline(&rec);
            assert!(layer.shutdown().is_empty());

            drop(gate_rw);
            reap_holder_assert(holder_pid);
        }

        // 2. Synchronous shutdown path (`terminate_and_reap_sync`) transient close (5s override).
        {
            let (mut layer, _clock, job, worker_pid, holder_pid, mut gate_rw) =
                spawn_fallback_pipe_holder_unit_case(
                    "sync-shutdown-transient",
                    Duration::from_secs(5),
                    true,
                );

            let release_thread = std::thread::spawn(move || {
                let dl = Instant::now() + Duration::from_secs(10);
                while Path::new(&format!("/proc/{worker_pid}/stat")).exists() && Instant::now() < dl
                {
                    std::thread::sleep(Duration::from_millis(2));
                }
                std::thread::sleep(Duration::from_millis(30));
                let _ = gate_rw.write_all(b"go\n");
                let _ = gate_rw.flush();
                gate_rw
            });

            assert!(layer.shutdown().is_empty());
            let gate_rw = release_thread.join().expect("join release thread");

            let rec = layer.backend().record(job).expect("record").clone();
            assert_eq!(rec.teardown_scope, TeardownScope::ProcessGroupOnly);
            assert_monotonic_confirmed_timeline(&rec);

            drop(gate_rw);
            reap_holder_assert(holder_pid);
        }

        // 3. Synchronous shutdown path (`terminate_and_reap_sync`) persistent open pipe (40ms override).
        {
            let (mut layer, _clock, job, _worker_pid, holder_pid, mut gate_rw) =
                spawn_fallback_pipe_holder_unit_case(
                    "sync-shutdown-persistent",
                    Duration::from_millis(40),
                    true,
                );

            assert!(layer.shutdown().is_empty());
            let rec = layer.backend().record(job).expect("record").clone();
            assert_eq!(rec.teardown_scope, TeardownScope::Unconfirmed);
            assert_eq!(rec.stop_timeline.last_worker_stopped_ns, None);
            assert_eq!(rec.stop_timeline.reusable_ns, None);
            assert!(
                rec.teardown_note
                    .as_deref()
                    .is_some_and(|n| n.contains("inherited pipes remained open"))
            );

            let _ = gate_rw.write_all(b"go\n");
            let _ = gate_rw.flush();
            drop(gate_rw);
            reap_holder_assert(holder_pid);
        }
    }

    #[test]
    fn fallback_pipe_eof_wait_override_handles_cancel_and_shutdown_during_window() {
        let _guard = lock_subprocess_tests();

        // 1. User cancellation + grace-expiry force_kill arriving inside the 5s pipe-EOF window.
        {
            let (mut layer, clock, job, _worker_pid, holder_pid, mut gate_rw) =
                spawn_fallback_pipe_holder_unit_case(
                    "window-cancel",
                    Duration::from_secs(5),
                    false,
                );
            layer.poll_backend();
            assert!(
                layer.terminal(job).is_none(),
                "must remain pending during 5s pipe-EOF grace window"
            );

            let _ = layer.cancel(job, CancelReason::UserStop);
            clock.advance_ns(200);
            layer.tick_clock();
            layer.poll_backend();
            assert!(
                layer.terminal(job).is_none(),
                "cancel + force_kill after leader exit must still await pipe EOF within window"
            );

            gate_rw.write_all(b"go\n").expect("write gate");
            gate_rw.flush().expect("flush gate");

            let term_dl = Instant::now() + Duration::from_secs(5);
            while layer.terminal(job).is_none() && Instant::now() < term_dl {
                layer.poll_backend();
                if layer.terminal(job).is_none() {
                    let _ = layer.wait_one_event();
                }
            }
            assert_eq!(
                layer.terminal(job),
                Some(TerminalState::Cancelled(CancelDetail {
                    reason: CancelReason::UserStop,
                    forced: false,
                    budget_note: None,
                }))
            );
            let rec = layer.backend().record(job).expect("record").clone();
            assert!(!rec.stop_timeline.killed);
            assert_eq!(rec.teardown_scope, TeardownScope::ProcessGroupOnly);
            assert_monotonic_confirmed_timeline(&rec);
            assert!(layer.shutdown().is_empty());

            drop(gate_rw);
            reap_holder_assert(holder_pid);
        }

        // 2. Synchronous shutdown arriving while already inside the 5s pipe-EOF window.
        {
            let (mut layer, _clock, job, _worker_pid, holder_pid, mut gate_rw) =
                spawn_fallback_pipe_holder_unit_case(
                    "window-shutdown",
                    Duration::from_secs(5),
                    false,
                );
            layer.poll_backend();
            assert!(
                layer.terminal(job).is_none(),
                "must remain pending during 5s pipe-EOF grace window"
            );

            let release_thread = std::thread::spawn(move || {
                std::thread::sleep(Duration::from_millis(30));
                let _ = gate_rw.write_all(b"go\n");
                let _ = gate_rw.flush();
                gate_rw
            });

            assert!(layer.shutdown().is_empty());
            let gate_rw = release_thread.join().expect("join release thread");

            assert_eq!(
                layer.take_terminal(job),
                Some(TerminalState::Cancelled(CancelDetail {
                    reason: CancelReason::SessionClosed,
                    forced: true,
                    budget_note: None,
                }))
            );
            assert_eq!(layer.take_terminal(job), None);
            let rec = layer.backend().record(job).expect("record").clone();
            assert_eq!(rec.teardown_scope, TeardownScope::ProcessGroupOnly);
            assert_monotonic_confirmed_timeline(&rec);

            drop(gate_rw);
            reap_holder_assert(holder_pid);
        }
    }
}
