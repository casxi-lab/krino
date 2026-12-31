//! Host process backend, budget derivation, and Linux cgroup v2 enforcement.

#![deny(unsafe_code)]

pub mod budget;
#[cfg(target_os = "linux")]
pub mod cgroup;
#[cfg(target_os = "linux")]
pub(crate) mod sys;

pub use budget::{HostJobRecord, MemoryEnforcement, StopTimeline, WorkerBudgetEnv};
#[cfg(target_os = "linux")]
pub use cgroup::{CgroupPolicy, HostError};
#[cfg(target_os = "linux")]
pub use sys::reap_adopted_child_if_owned;

#[cfg(target_os = "linux")]
use {
    crate::channel::{
        ControlMessage, DrainOptions, DrainPolicy, DrainStopReason, OutputChannel,
        drain_reader_to_channel,
    },
    crate::host::budget::UNENFORCED_MEMORY_PHRASE,
    crate::host::cgroup::{DoneInfo, VerifiedScope},
    crate::output::{OutputLimits, OutputPipeline, StreamKind, StreamLimit},
    crate::port::{BackendEvent, BackendJobRequest, JobBackend, JobBudget, JobClock},
    crate::role::ExecutionMode,
    crate::types::{BudgetKind, FailureReason, FinishReport, JobId, SemanticError},
    std::collections::{BTreeMap, BTreeSet},
    std::fmt,
    std::fs,
    std::io::{self, Read},
    std::os::fd::AsFd,
    std::os::unix::fs::DirBuilderExt,
    std::path::PathBuf,
    std::process::{ChildStderr, ChildStdout, Command, Stdio},
    std::sync::atomic::{AtomicBool, AtomicU64, Ordering},
    std::time::{Duration, Instant},
};

#[cfg(target_os = "linux")]
static RUNTIME_DIR_SEQ: AtomicU64 = AtomicU64::new(1);
#[cfg(target_os = "linux")]
static SCOPE_UNIT_SEQ: AtomicU64 = AtomicU64::new(1);
#[cfg(target_os = "linux")]
const SYNC_STOP_TIMEOUT: Duration = Duration::from_secs(5);
#[cfg(target_os = "linux")]
const START_WAIT_FOR_STOP: Duration = Duration::from_millis(500);
#[cfg(target_os = "linux")]
const SYNC_POLL_STEP: Duration = Duration::from_millis(5);
#[cfg(target_os = "linux")]
const MAX_KILL_SCOPE_RETRIES: u8 = 5;
#[cfg(target_os = "linux")]
const TEARDOWN_TIMEOUT_NOTE: &str = "process cleanup not confirmed empty within teardown timeout";

/// Command specification resolved for a submitted host job.
#[cfg(target_os = "linux")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostCommandSpec {
    pub program: PathBuf,
    pub args: Vec<String>,
    pub extra_env: Vec<(String, String)>,
    pub working_dir: Option<PathBuf>,
    /// Whether [`HostBackend`] automatically appends [`WorkerBudgetEnv::cli_args`].
    pub forward_budget_args: bool,
}

#[cfg(target_os = "linux")]
impl HostCommandSpec {
    pub fn new(program: impl Into<PathBuf>) -> Self {
        Self {
            program: program.into(),
            args: Vec::new(),
            extra_env: Vec::new(),
            working_dir: None,
            forward_budget_args: true,
        }
    }

    pub fn with_args(mut self, args: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.args = args.into_iter().map(Into::into).collect();
        self
    }

    pub const fn with_forward_budget_args(mut self, forward: bool) -> Self {
        self.forward_budget_args = forward;
        self
    }
}

/// Configuration for [`HostBackend`].
#[cfg(target_os = "linux")]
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

#[cfg(target_os = "linux")]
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

#[cfg(target_os = "linux")]
impl Default for HostBackendConfig {
    fn default() -> Self {
        let lim = OutputLimits::new(StreamLimit::new(64 * 1024), 256, 4096, 64, 4096, 50_000_000);
        Self::new(CgroupPolicy::AutoWithFallback, lim)
    }
}

#[cfg(target_os = "linux")]
type CommandResolver = Box<dyn Fn(&BackendJobRequest) -> HostCommandSpec>;

#[cfg(target_os = "linux")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReapedExit {
    Known(sys::WaitExit),
    MissingEchild,
}

#[cfg(target_os = "linux")]
#[derive(Default)]
struct JobFlags {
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
}

#[cfg(target_os = "linux")]
struct ActiveHostJob {
    id: JobId,
    budget: JobBudget,
    launcher_pid: u32,
    launcher_pidfd: Option<sys::PidFd>,
    launcher_exit: Option<ReapedExit>,
    exit_observed_at: Option<Instant>,
    worker_pidfd: Option<sys::PidFd>,
    unit_name: Option<String>,
    state_prefix: Option<PathBuf>,
    scope: Option<VerifiedScope>,
    known_scope_pids: Vec<u32>,
    owned_pgid: Option<u32>,
    stdout: Option<ChildStdout>,
    stderr: Option<ChildStderr>,
    pipeline: OutputPipeline,
    stop_flag: AtomicBool,
    saved_done: Option<DoneInfo>,
    kill_retry_count: u8,
    teardown_note: Option<String>,
    flags: JobFlags,
}

#[cfg(target_os = "linux")]
impl ActiveHostJob {
    fn state_file(&self, suffix: &str) -> Option<PathBuf> {
        self.state_prefix.as_ref().map(|p| {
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
    }

    fn require_mem(&self) -> bool {
        self.budget.memory_hard_bytes.is_some() || self.budget.memory_soft_bytes.is_some()
    }

    fn record_scope_pid(&mut self, pid: u32) {
        if pid > 1 && pid != std::process::id() && !self.known_scope_pids.contains(&pid) {
            self.known_scope_pids.push(pid);
        }
    }

    fn refresh_scope_pids(&mut self) {
        if let Some(scope) = &self.scope
            && let Ok(pids) = scope.read_pids()
        {
            for pid in pids {
                self.record_scope_pid(pid);
            }
        }
    }

    fn is_scope_empty(&self) -> bool {
        self.flags.scope_closed
            || self
                .scope
                .as_ref()
                .is_some_and(|s| s.is_procs_empty().unwrap_or(false))
    }

    fn is_pgrp_empty(&self) -> bool {
        self.owned_pgid
            .is_none_or(|pg| sys::is_pgrp_empty(pg).unwrap_or(false))
    }

    fn teardown_timed_out(&self, uses_cg: bool) -> bool {
        let limit = if uses_cg && self.scope.is_none() {
            START_WAIT_FOR_STOP
        } else {
            SYNC_STOP_TIMEOUT
        };
        self.exit_observed_at.is_some_and(|t| t.elapsed() >= limit)
    }

    fn reap_launcher_now(&mut self) {
        if self.launcher_exit.is_some() {
            return;
        }
        match sys::try_wait_pid(self.launcher_pid) {
            Ok(Some(exit)) => {
                self.launcher_exit = Some(ReapedExit::Known(exit));
                self.exit_observed_at.get_or_insert_with(Instant::now);
            }
            Err(e) if sys::is_echild(&e) => {
                self.launcher_exit = Some(ReapedExit::MissingEchild);
                self.exit_observed_at.get_or_insert_with(Instant::now);
            }
            Ok(None) | Err(_) => {}
        }
    }

    /// Polls exit status; in fallback mode peeks with `WNOWAIT` first so
    /// `owned_pgid` stays pinned while `SIGKILL` sweeps background descendants.
    fn poll_exit(&mut self, uses_cgroup: bool) {
        if self.launcher_exit.is_some() {
            if !uses_cgroup && let Some(pgid) = self.owned_pgid {
                let _ = sys::reap_owned_pgrp(pgid);
            }
            return;
        }
        if uses_cgroup {
            self.reap_launcher_now();
            return;
        }
        match sys::peek_child_exited(self.launcher_pid) {
            Ok(false) => {}
            Ok(true) => {
                if let Some(pgid) = self.owned_pgid {
                    let _ = sys::signal_owned_pgrp(pgid, sys::SIGNAL_KILL);
                }
                self.reap_launcher_now();
                if let Some(pgid) = self.owned_pgid {
                    let _ = sys::reap_owned_pgrp(pgid);
                }
            }
            Err(e) if sys::is_echild(&e) => {
                self.launcher_exit = Some(ReapedExit::MissingEchild);
                self.exit_observed_at.get_or_insert_with(Instant::now);
            }
            Err(_) => {}
        }
    }

    fn try_kill_scope_with_retry(&mut self) -> bool {
        self.refresh_scope_pids();
        let Some(scope) = &self.scope else {
            return self.flags.scope_closed;
        };
        match scope.kill_scope() {
            Ok(()) => true,
            Err(err) => {
                self.kill_retry_count = self.kill_retry_count.saturating_add(1);
                if matches!(err, HostError::UnverifiedScopePath(_))
                    || self.kill_retry_count >= MAX_KILL_SCOPE_RETRIES
                {
                    self.flags.kill_fallback_direct = true;
                    if let Some(fd) = &self.launcher_pidfd {
                        let _ = fd.send_signal(sys::SIGNAL_KILL);
                    }
                    self.teardown_note
                        .get_or_insert_with(|| format!("cgroup.kill failed: {err}"));
                }
                false
            }
        }
    }

    fn issue_kill(&mut self, uses_cgroup: bool) {
        if self.flags.kill_issued || self.flags.kill_fallback_direct {
            return;
        }
        if uses_cgroup {
            if self.try_kill_scope_with_retry() {
                self.flags.kill_issued = true;
            }
        } else {
            if self.launcher_exit.is_none()
                && let Some(pgid) = self.owned_pgid
            {
                let _ = sys::signal_owned_pgrp(pgid, sys::SIGNAL_KILL);
            }
            if let Some(pidfd) = &self.worker_pidfd {
                let _ = pidfd.send_signal(sys::SIGNAL_KILL);
            }
            self.flags.kill_issued = true;
        }
    }

    fn drain_pipes(&mut self, ch: &mut OutputChannel, chunk: usize, max: usize, quiet: bool) {
        let mk = |s| {
            DrainOptions::new(s, DrainPolicy::DiscardAfterBudgetUntilEof, chunk)
                .with_max_chunks_per_call(Some(max))
        };
        let rounds = if quiet {
            65_536usize
                .div_ceil(chunk.saturating_mul(max).max(1))
                .clamp(64, 512)
        } else {
            1
        };
        for _ in 0..rounds {
            let o = drain_slot(
                self.id,
                &mut self.stdout,
                &mut self.pipeline,
                ch,
                &self.stop_flag,
                mk(StreamKind::Stdout),
            );
            let e = drain_slot(
                self.id,
                &mut self.stderr,
                &mut self.pipeline,
                ch,
                &self.stop_flag,
                mk(StreamKind::Stderr),
            );
            if !o && !e {
                break;
            }
        }
    }
}

#[cfg(target_os = "linux")]
fn drain_slot<R: Read>(
    id: JobId,
    slot: &mut Option<R>,
    pipe: &mut OutputPipeline,
    ch: &mut OutputChannel,
    stop: &AtomicBool,
    opts: DrainOptions,
) -> bool {
    let Some(r) = slot.as_mut() else { return false };
    match drain_reader_to_channel(id, r, pipe, ch, stop, opts).reason {
        DrainStopReason::Eof | DrainStopReason::StopRequested | DrainStopReason::IoError(_) => {
            *slot = None;
            false
        }
        DrainStopReason::Yielded => true,
        DrainStopReason::WouldBlock | DrainStopReason::OutputBudgetExceeded => false,
    }
}

#[cfg(target_os = "linux")]
fn reap_known_adopted_pids(pids: &[u32]) {
    let me = std::process::id();
    let dl = Instant::now() + Duration::from_millis(25);
    loop {
        let mut pending = false;
        for &pid in pids {
            let _ = sys::reap_adopted_child_if_owned(pid);
            if let Ok(st) = fs::read_to_string(format!("/proc/{pid}/status"))
                && st
                    .lines()
                    .find_map(|l| l.strip_prefix("PPid:"))
                    .and_then(|v| v.trim().parse::<u32>().ok())
                    == Some(me)
            {
                pending = true;
            }
        }
        if !pending || Instant::now() >= dl {
            break;
        }
        std::thread::sleep(Duration::from_millis(2));
    }
}

#[cfg(target_os = "linux")]
fn create_private_runtime_dir() -> io::Result<PathBuf> {
    let mut bytes = [0u8; 8];
    fs::File::open("/dev/urandom")?.read_exact(&mut bytes)?;
    let mut rand_hex = String::with_capacity(16);
    for b in bytes {
        let _ = fmt::Write::write_fmt(&mut rand_hex, format_args!("{b:02x}"));
    }
    let seq = RUNTIME_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "krino-host-{}-{seq}-{rand_hex}",
        std::process::id()
    ));
    fs::DirBuilder::new().mode(0o700).create(&dir)?;
    Ok(dir)
}

/// Linux host [`JobBackend`] running workers under unprivileged
/// `systemd-run --user --scope` cgroup v2 limits or honest process-group
/// fallback mode. Always reports [`ExecutionMode::HostSimulated`].
#[cfg(target_os = "linux")]
pub struct HostBackend {
    clock: Box<dyn JobClock>,
    config: HostBackendConfig,
    resolver: CommandResolver,
    uses_cgroup_v2: bool,
    fallback_reason: Option<String>,
    self_cgroup: String,
    runtime_dir: PathBuf,
    channel: OutputChannel,
    active: BTreeMap<JobId, ActiveHostJob>,
    records: BTreeMap<JobId, HostJobRecord>,
    finished_jobs: BTreeSet<JobId>,
}

#[cfg(target_os = "linux")]
impl fmt::Debug for HostBackend {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HostBackend")
            .field("uses_cgroup_v2", &self.uses_cgroup_v2)
            .field("active_jobs", &self.active.len())
            .field("finished_jobs", &self.finished_jobs.len())
            .finish()
    }
}

#[cfg(target_os = "linux")]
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
                cgroup::probe_systemd_user_memory_delegation()
                    .map_err(HostError::MemoryDelegationMissing)?;
                (true, None)
            }
            CgroupPolicy::AutoWithFallback => {
                match cgroup::probe_systemd_user_memory_delegation() {
                    Ok(()) => (true, None),
                    Err(d) => (false, Some(format!("{UNENFORCED_MEMORY_PHRASE}: {d}"))),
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
        let self_cgroup = if uses_cgroup_v2 {
            cgroup::read_self_cgroup_path()?
        } else {
            String::new()
        };
        let runtime_dir = create_private_runtime_dir()?;

        Ok(Self {
            clock,
            config,
            resolver: Box::new(resolver),
            uses_cgroup_v2,
            fallback_reason,
            self_cgroup,
            runtime_dir,
            channel: OutputChannel::new(config.channel_max_chunks, config.channel_max_bytes),
            active: BTreeMap::new(),
            records: BTreeMap::new(),
            finished_jobs: BTreeSet::new(),
        })
    }

    pub fn record(&self, id: JobId) -> Option<&HostJobRecord> {
        self.records.get(&id)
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

    fn send_ev(&mut self, ev: BackendEvent) {
        self.channel.send_control(ControlMessage::Backend(ev));
    }

    fn memory_enforcement_for(&self, budget: &JobBudget) -> MemoryEnforcement {
        if self.uses_cgroup_v2 {
            if let Some(hard_bytes) = budget.memory_hard_bytes {
                return MemoryEnforcement::CgroupV2 {
                    soft_bytes: budget.memory_soft_bytes,
                    hard_bytes,
                };
            }
            return MemoryEnforcement::UnenforcedNoCgroup {
                reason: format!("{UNENFORCED_MEMORY_PHRASE}: no hard memory limit configured"),
            };
        }
        let reason = self
            .fallback_reason
            .clone()
            .unwrap_or_else(|| UNENFORCED_MEMORY_PHRASE.to_owned());
        MemoryEnforcement::UnenforcedNoCgroup { reason }
    }

    fn record_acked(&mut self, id: JobId, killed: bool) {
        let now = self.clock.now_ns();
        if let Some(rec) = self.records.get_mut(&id) {
            rec.stop_timeline.record_acked(now);
            if killed {
                rec.stop_timeline.mark_killed();
            }
        }
    }

    fn emit_internal_error(&mut self, id: JobId) {
        self.finished_jobs.insert(id);
        let report = FinishReport::Failed(FailureReason::InternalError);
        self.send_ev(BackendEvent::Finished { job: id, report });
    }

    fn attach_from_start(
        records: &mut BTreeMap<JobId, HostJobRecord>,
        self_cg: &str,
        job: &mut ActiveHostJob,
        info: &cgroup::StartInfo,
        require_mem: bool,
        open_worker_pidfd: bool,
    ) -> bool {
        let Some(unit) = job.unit_name.clone() else {
            return false;
        };
        let cg = &info.cgroup_path;
        if let Ok(sc) = VerifiedScope::verify(unit.clone(), cg, self_cg, require_mem) {
            job.record_scope_pid(info.worker_pid);
            if open_worker_pidfd {
                let fd = sys::PidFd::open(info.worker_pid).ok();
                if fd.is_some() && sc.contains_pid(info.worker_pid).unwrap_or(false) {
                    job.worker_pidfd = fd;
                }
            }
            let scope_str = sc.scope_dir().to_string_lossy().into_owned();
            job.scope = Some(sc);
            job.refresh_scope_pids();
            if let Some(rec) = records.get_mut(&job.id) {
                rec.scope_path = Some(scope_str);
            }
            return true;
        }
        let cg_dir = PathBuf::from("/sys/fs/cgroup").join(cg.trim_start_matches('/'));
        let dir_gone =
            fs::symlink_metadata(&cg_dir).is_err_and(|e| e.kind() == io::ErrorKind::NotFound);
        job.reap_launcher_now();
        let done =
            job.launcher_exit.is_some() || job.state_file(".done").is_some_and(|p| p.exists());
        if done && dir_gone && cgroup::verify_scope_path_lexical(&unit, cg, self_cg).is_ok() {
            job.record_scope_pid(info.worker_pid);
            job.flags.scope_closed = true;
            if let Some(rec) = records.get_mut(&job.id) {
                rec.scope_path = Some(cg_dir.to_string_lossy().into_owned());
            }
            return true;
        }
        false
    }

    fn try_poll_start(&mut self, id: JobId) {
        let Some(job) = self.active.get_mut(&id) else {
            return;
        };
        if !self.uses_cgroup_v2 || job.flags.start_seen || job.flags.unverified_scope {
            return;
        }
        let Some(path) = job.state_file(".start") else {
            return;
        };
        let info = match cgroup::read_start_file(&path) {
            Ok(Some(info)) => info,
            Ok(None) => return,
            Err(_) => {
                job.flags.unverified_scope = true;
                return;
            }
        };
        job.flags.start_seen = true;
        let req_mem = job.require_mem();
        if !Self::attach_from_start(
            &mut self.records,
            &self.self_cgroup,
            job,
            &info,
            req_mem,
            true,
        ) {
            job.flags.unverified_scope = true;
            return;
        }
        if !job.flags.started_emitted {
            job.flags.started_emitted = true;
            self.channel
                .send_control(ControlMessage::Backend(BackendEvent::Started(id)));
        }
        if job.flags.coop_req && !job.flags.coop_sent {
            if let Some(pidfd) = &job.worker_pidfd {
                let _ = pidfd.send_signal(sys::SIGNAL_TERM);
            }
            job.flags.coop_sent = true;
        }
        if job.flags.kill_req {
            job.issue_kill(true);
        }
    }

    fn monitor_memory(&mut self, id: JobId) {
        let Some(job) = self.active.get_mut(&id) else {
            return;
        };
        let Some(scope) = &job.scope else { return };
        if scope.read_oom_kill_count().is_ok_and(|n| n > 0) {
            job.flags.saw_oom = true;
        }
        if !job.flags.soft_mem_sent
            && !job.flags.kill_req
            && !job.flags.saw_oom
            && let Some(soft) = job.budget.memory_soft_bytes
            && scope.read_memory_current().is_ok_and(|cur| cur > soft)
        {
            job.flags.soft_mem_sent = true;
            let ev = BackendEvent::BudgetExceeded {
                job: id,
                kind: BudgetKind::Memory,
            };
            self.channel.send_control(ControlMessage::Backend(ev));
        }
    }

    fn finalize_job(
        &mut self,
        mut job: ActiveHostJob,
        terminal_event: Option<BackendEvent>,
        confirmed_empty: bool,
        killed: bool,
        extra_note: Option<String>,
    ) {
        let id = job.id;
        job.refresh_scope_pids();
        let chunk = self.config.drain_chunk_size.max(1);
        let max = self.config.drain_max_chunks_per_call.max(1);
        if !self.finished_jobs.contains(&id) {
            job.drain_pipes(&mut self.channel, chunk, max, true);
        }
        let pipes_closed = job.stdout.is_none() && job.stderr.is_none();

        job.stop_flag.store(true, Ordering::Release);
        job.drain_pipes(&mut self.channel, 1, 1, false);
        job.stdout = None;
        job.stderr = None;
        if !job.known_scope_pids.is_empty() {
            reap_known_adopted_pids(&job.known_scope_pids);
        }

        let (chunks, bytes) = self.channel.take_job_drop_counts(id);
        let summary = job
            .pipeline
            .finish_summary()
            .with_channel_drops(chunks, bytes);
        self.channel.discard_pending_data_for_job(id);
        self.finished_jobs.insert(id);

        let now = self.clock.now_ns();
        let mut note = job.teardown_note.take().or(extra_note);
        let final_confirmed = if self.uses_cgroup_v2 {
            confirmed_empty
        } else if !confirmed_empty {
            note.get_or_insert_with(|| "process group not confirmed empty".to_owned());
            false
        } else if !pipes_closed {
            note.get_or_insert_with(|| {
                "fallback process group empty, but inherited pipes remained open \
                 (escaped setsid descendant not confirmed stopped)"
                    .to_owned()
            });
            false
        } else {
            note.get_or_insert_with(|| {
                "fallback mode confirmed process group empty and pipes closed; \
                 setsid descendants with closed stdio cannot be observed without cgroup v2"
                    .to_owned()
            });
            true
        };

        if let Some(rec) = self.records.get_mut(&id) {
            if killed {
                rec.stop_timeline.mark_killed();
            }
            rec.stop_timeline.record_publishing_stopped(now);
            if final_confirmed {
                rec.stop_timeline.record_last_worker_stopped(now);
                rec.stop_timeline.record_reusable(now);
            }
            if let Some(n) = note {
                rec.teardown_note.get_or_insert(n);
            }
            rec.output_summary = Some(summary.clone());
        }
        self.channel
            .send_control(ControlMessage::Summary { job: id, summary });
        if let Some(ev) = terminal_event {
            self.send_ev(ev);
        }
        job.cleanup_state_files();
    }

    fn reap_direct_launcher_bounded(job: &mut ActiveHostJob) {
        if let Some(fd) = &job.launcher_pidfd {
            let _ = fd.send_signal(sys::SIGNAL_KILL);
        }
        let deadline = Instant::now() + SYNC_STOP_TIMEOUT;
        while job.launcher_exit.is_none() && Instant::now() < deadline {
            job.reap_launcher_now();
            if job.launcher_exit.is_none() {
                std::thread::sleep(SYNC_POLL_STEP);
            }
        }
    }

    fn step_jobs(&mut self) {
        let chunk = self.config.drain_chunk_size.max(1);
        let max = self.config.drain_max_chunks_per_call.max(1);
        let uses_cg = self.uses_cgroup_v2;
        let ids: Vec<JobId> = self.active.keys().copied().collect();

        for id in ids {
            self.try_poll_start(id);
            let ready = !self.finished_jobs.contains(&id)
                && self
                    .active
                    .get(&id)
                    .is_some_and(|j| j.flags.started_emitted || j.launcher_exit.is_some());
            if ready {
                if let Some(job) = self.active.get_mut(&id) {
                    job.drain_pipes(&mut self.channel, chunk, max, false);
                }
                self.monitor_memory(id);
            }
            if let Some(job) = self.active.get_mut(&id) {
                job.poll_exit(uses_cg);
            }

            let Some((unv, kill_req, done)) = self.active.get(&id).map(|j| {
                (
                    j.flags.unverified_scope,
                    j.flags.kill_req,
                    j.launcher_exit.is_some(),
                )
            }) else {
                continue;
            };

            if unv {
                if let Some(mut job) = self.active.remove(&id) {
                    Self::reap_direct_launcher_bounded(&mut job);
                    let note = "unverified cgroup scope path; direct launcher killed via pidfd, \
                                unverified descendants may remain"
                        .to_owned();
                    let ev = BackendEvent::Finished {
                        job: id,
                        report: FinishReport::Failed(FailureReason::InternalError),
                    };
                    self.finalize_job(job, Some(ev), false, true, Some(note));
                }
            } else if kill_req {
                self.step_force_kill(id);
            } else if done {
                self.step_normal_exit(id, chunk, max);
            }
        }
    }

    fn step_force_kill(&mut self, id: JobId) {
        let uses_cg = self.uses_cgroup_v2;
        let outcome = self.active.get_mut(&id).and_then(|j| {
            j.issue_kill(uses_cg);
            if uses_cg {
                if j.flags.kill_fallback_direct {
                    return j.launcher_exit.is_some().then_some(false);
                }
                if j.flags.kill_issued && j.is_scope_empty() && j.launcher_exit.is_some() {
                    return Some(true);
                }
                if j.teardown_timed_out(true) {
                    j.teardown_note
                        .get_or_insert_with(|| TEARDOWN_TIMEOUT_NOTE.to_owned());
                    return Some(false);
                }
                None
            } else {
                j.launcher_exit?;
                if j.is_pgrp_empty() {
                    return Some(true);
                }
                j.teardown_timed_out(false).then_some(false)
            }
        });
        if let Some(confirmed_empty) = outcome
            && let Some(job) = self.active.remove(&id)
        {
            self.finalize_job(
                job,
                Some(BackendEvent::ForcedKill(id)),
                confirmed_empty,
                true,
                None,
            );
        }
    }

    fn step_normal_exit(&mut self, id: JobId, chunk: usize, max: usize) {
        let uses_cg = self.uses_cgroup_v2;
        let ready_to_finish = {
            let Some(j) = self.active.get_mut(&id) else {
                return;
            };
            if uses_cg && j.saved_done.is_none() {
                j.saved_done = j
                    .state_file(".done")
                    .and_then(|p| cgroup::read_done_file(&p).ok().flatten());
            }
            if !self.finished_jobs.contains(&id) {
                j.drain_pipes(&mut self.channel, chunk, max, true);
            }
            if uses_cg {
                if j.is_scope_empty() {
                    Some(true)
                } else if j.flags.kill_fallback_direct {
                    Some(false)
                } else if j.teardown_timed_out(true) {
                    j.teardown_note
                        .get_or_insert_with(|| TEARDOWN_TIMEOUT_NOTE.to_owned());
                    Some(false)
                } else if !j.flags.sweep_issued && j.scope.is_some() {
                    if j.try_kill_scope_with_retry() {
                        j.flags.sweep_issued = true;
                    }
                    None
                } else {
                    None
                }
            } else if j.is_pgrp_empty() {
                Some(true)
            } else {
                j.teardown_timed_out(false).then_some(false)
            }
        };
        if let Some(confirmed_empty) = ready_to_finish
            && let Some(job) = self.active.remove(&id)
        {
            let (ev, killed) = self.classify_exit(&job);
            self.finalize_job(job, Some(ev), confirmed_empty, killed, None);
        }
    }

    fn classify_exit(&self, job: &ActiveHostJob) -> (BackendEvent, bool) {
        let id = job.id;
        let done = job.saved_done.or_else(|| {
            job.state_file(".done")
                .and_then(|p| cgroup::read_done_file(&p).ok().flatten())
        });
        let sc_oom = job
            .scope
            .as_ref()
            .and_then(|s| s.read_oom_kill_count().ok())
            .unwrap_or(0);
        if job.flags.saw_oom || done.is_some_and(|d| d.oom_kill > 0) || sc_oom > 0 {
            return (BackendEvent::KernelOomKilled(id), true);
        }
        if matches!(job.launcher_exit, Some(ReapedExit::MissingEchild)) {
            return (
                BackendEvent::Finished {
                    job: id,
                    report: FinishReport::Failed(FailureReason::InternalError),
                },
                false,
            );
        }
        if job.flags.coop_req {
            return (
                BackendEvent::Finished {
                    job: id,
                    report: FinishReport::Cancelled,
                },
                false,
            );
        }
        let report = if self.uses_cgroup_v2 {
            match done {
                Some(d) if d.exit_code == 0 => FinishReport::CompletedOk,
                Some(d) if d.killed_by_signal => FinishReport::Failed(FailureReason::WorkerCrash),
                Some(d) => FinishReport::SemanticError(SemanticError::NonZeroExit(d.exit_code)),
                None => FinishReport::Failed(FailureReason::InternalError),
            }
        } else {
            match job.launcher_exit {
                Some(ReapedExit::Known(sys::WaitExit::Exited(0))) => FinishReport::CompletedOk,
                Some(ReapedExit::Known(sys::WaitExit::Exited(c))) => {
                    FinishReport::SemanticError(SemanticError::NonZeroExit(c))
                }
                Some(ReapedExit::Known(sys::WaitExit::Signaled(_))) => {
                    FinishReport::Failed(FailureReason::WorkerCrash)
                }
                _ => FinishReport::Failed(FailureReason::InternalError),
            }
        };
        (BackendEvent::Finished { job: id, report }, false)
    }

    fn attach_scope(&mut self, job: &mut ActiveHostJob, require_mem: bool) -> bool {
        let Some(p) = job.state_file(".start") else {
            return false;
        };
        let Ok(Some(info)) = cgroup::read_start_file(&p) else {
            return false;
        };
        Self::attach_from_start(
            &mut self.records,
            &self.self_cgroup,
            job,
            &info,
            require_mem,
            false,
        )
    }

    fn terminate_and_reap_sync(&mut self, job: &mut ActiveHostJob) -> bool {
        let deadline = Instant::now() + SYNC_STOP_TIMEOUT;
        let confirmed = if self.uses_cgroup_v2 {
            let start_dl = Instant::now() + START_WAIT_FOR_STOP;
            while job.scope.is_none()
                && !job.flags.scope_closed
                && job.launcher_exit.is_none()
                && Instant::now() < start_dl
            {
                if self.attach_scope(job, job.require_mem()) {
                    break;
                }
                job.reap_launcher_now();
                if job.launcher_exit.is_some() {
                    break;
                }
                std::thread::sleep(SYNC_POLL_STEP);
            }
            if job.scope.is_some() {
                let _ = job.try_kill_scope_with_retry();
            } else if !job.flags.scope_closed
                && let Some(fd) = &job.launcher_pidfd
            {
                let _ = fd.send_signal(sys::SIGNAL_KILL);
            }
            while Instant::now() < deadline {
                job.reap_launcher_now();
                let should_kill = (job.scope.is_none()
                    && !job.flags.scope_closed
                    && self.attach_scope(job, false))
                    || (job.scope.is_some()
                        && !job.is_scope_empty()
                        && !job.flags.kill_fallback_direct);
                if should_kill {
                    let _ = job.try_kill_scope_with_retry();
                }
                if job.launcher_exit.is_some()
                    && (job.is_scope_empty() || (job.scope.is_none() && !job.flags.scope_closed))
                {
                    break;
                }
                std::thread::sleep(SYNC_POLL_STEP);
            }
            !job.flags.kill_fallback_direct && job.is_scope_empty() && job.launcher_exit.is_some()
        } else {
            job.issue_kill(false);
            while Instant::now() < deadline {
                job.poll_exit(false);
                if job.launcher_exit.is_some() && job.is_pgrp_empty() {
                    break;
                }
                std::thread::sleep(SYNC_POLL_STEP);
            }
            job.launcher_exit.is_some() && job.is_pgrp_empty()
        };
        if !confirmed {
            job.teardown_note
                .get_or_insert_with(|| TEARDOWN_TIMEOUT_NOTE.to_owned());
        }
        confirmed
    }

    fn collect_poll_entries(&self) -> Vec<sys::PollEntry<'_>> {
        let mut out = Vec::new();
        for job in self.active.values() {
            if let Some(fd) = &job.stdout {
                out.push(sys::PollEntry::new(fd.as_fd()));
            }
            if let Some(fd) = &job.stderr {
                out.push(sys::PollEntry::new(fd.as_fd()));
            }
            if job.launcher_exit.is_none() {
                if let Some(fd) = &job.launcher_pidfd {
                    out.push(sys::PollEntry::new(fd.as_fd()));
                }
                if !job.flags.kill_issued
                    && let Some(fd) = &job.worker_pidfd
                {
                    out.push(sys::PollEntry::new(fd.as_fd()));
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
    ) -> (Command, Option<String>, Option<PathBuf>) {
        let (mut cmd, unit, prefix) = if self.uses_cgroup_v2 {
            let seq = SCOPE_UNIT_SEQ.fetch_add(1, Ordering::Relaxed);
            let unit = cgroup::scope_unit_name(std::process::id(), req.id, seq);
            let prefix = self.runtime_dir.join(format!("job-{}-{seq}", req.id.get()));
            let mut c = Command::new("systemd-run");
            let u_arg = format!("--unit={unit}");
            c.args(["--user", "--scope", "--quiet", &u_arg, "-p", "Delegate=yes"]);
            if let Some(hard) = req.budget.memory_hard_bytes {
                c.args(["-p", &format!("MemoryMax={hard}"), "-p", "MemorySwapMax=0"]);
            } else if req.budget.memory_soft_bytes.is_some() {
                c.args(["-p", "MemoryAccounting=yes"]);
            }
            c.args([
                "--",
                "/bin/sh",
                "-c",
                cgroup::SCOPE_WRAPPER_SCRIPT,
                "krino-scope",
            ]);
            c.arg(&prefix).arg(&spec.program).args(&spec.args);
            if spec.forward_budget_args {
                c.args(env.cli_args());
            }
            (c, Some(unit), Some(prefix))
        } else {
            let mut c = Command::new(&spec.program);
            c.args(&spec.args);
            if spec.forward_budget_args {
                c.args(env.cli_args());
            }
            sys::configure_child_new_pgrp(&mut c);
            (c, None, None)
        };
        if let Some(dir) = &spec.working_dir {
            cmd.current_dir(dir);
        }
        for (k, v) in &spec.extra_env {
            cmd.env(k, v);
        }
        for (k, v) in env.env_pairs() {
            cmd.env(k, v);
        }
        cmd.stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        (cmd, unit, prefix)
    }
}

#[cfg(target_os = "linux")]
impl JobBackend for HostBackend {
    fn execution_mode(&self) -> ExecutionMode {
        ExecutionMode::HostSimulated
    }

    fn submit(&mut self, request: BackendJobRequest) {
        let env = match WorkerBudgetEnv::from_budget(&request.budget) {
            Ok(e) if e.assert_env_ready().is_ok() => e,
            _ => return self.emit_internal_error(request.id),
        };
        let Ok(pipeline) = OutputPipeline::for_budget(self.config.output_limits, &request.budget)
        else {
            return self.emit_internal_error(request.id);
        };
        let enf = self.memory_enforcement_for(&request.budget);
        self.records
            .insert(request.id, HostJobRecord::new(request.id, enf, env));

        let spec = (self.resolver)(&request);
        let (mut cmd, unit_name, state_prefix) = self.build_command(&request, &spec, &env);
        let Ok(mut child) = cmd.spawn() else {
            return self.emit_internal_error(request.id);
        };
        let pid = child.id();
        let (stdout, stderr) = (child.stdout.take(), child.stderr.take());
        let nb_res = stdout
            .as_ref()
            .map_or(Ok(()), |fd| sys::set_nonblocking(fd.as_fd()))
            .and_then(|()| {
                stderr
                    .as_ref()
                    .map_or(Ok(()), |fd| sys::set_nonblocking(fd.as_fd()))
            });

        let mut flags = JobFlags::default();
        let (worker_pidfd, owned_pgid) = if self.uses_cgroup_v2 {
            (None, None)
        } else {
            flags.start_seen = true;
            flags.started_emitted = true;
            (sys::PidFd::open(pid).ok(), Some(pid))
        };
        let mut job = ActiveHostJob {
            id: request.id,
            budget: request.budget,
            launcher_pid: pid,
            launcher_pidfd: sys::PidFd::open(pid).ok(),
            launcher_exit: None,
            exit_observed_at: None,
            worker_pidfd,
            unit_name,
            state_prefix,
            scope: None,
            known_scope_pids: Vec::new(),
            owned_pgid,
            stdout,
            stderr,
            pipeline,
            stop_flag: AtomicBool::new(false),
            saved_done: None,
            kill_retry_count: 0,
            teardown_note: None,
            flags,
        };
        if let Err(err) = nb_res {
            let confirmed = self.terminate_and_reap_sync(&mut job);
            let ev = BackendEvent::Finished {
                job: request.id,
                report: FinishReport::Failed(FailureReason::InternalError),
            };
            self.finalize_job(
                job,
                Some(ev),
                confirmed,
                true,
                Some(format!("failed to set pipe O_NONBLOCK: {err}")),
            );
            return;
        }
        if !self.uses_cgroup_v2 {
            self.send_ev(BackendEvent::Started(request.id));
        }
        self.active.insert(request.id, job);
    }

    fn request_cooperative_stop(&mut self, id: JobId) {
        self.record_acked(id, false);
        if let Some(job) = self.active.get_mut(&id) {
            job.flags.coop_req = true;
            if !job.flags.coop_sent && job.launcher_exit.is_none() {
                if let Some(fd) = &job.worker_pidfd {
                    let _ = fd.send_signal(sys::SIGNAL_TERM);
                    job.flags.coop_sent = true;
                } else if let Some(pgid) = job.owned_pgid {
                    let _ = sys::signal_owned_pgrp(pgid, sys::SIGNAL_TERM);
                    job.flags.coop_sent = true;
                }
            }
        }
    }

    fn force_kill(&mut self, id: JobId) {
        self.record_acked(id, true);
        let uses_cg = self.uses_cgroup_v2;
        if let Some(job) = self.active.get_mut(&id) {
            job.flags.kill_req = true;
            job.issue_kill(uses_cg);
        }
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
        if deadline_ns.is_some_and(|d| self.clock.now_ns() >= d) || self.active.is_empty() {
            return None;
        }
        let slice_ms = self.config.poll_slice_ms.max(1);
        let slice_end =
            Instant::now() + Duration::from_millis(u64::try_from(slice_ms).unwrap_or(1));
        loop {
            let rem = slice_end.saturating_duration_since(Instant::now());
            let timeout = i32::try_from(rem.as_millis()).unwrap_or(slice_ms).max(1);
            let poll_empty = {
                let mut entries = self.collect_poll_entries();
                if entries.is_empty() {
                    true
                } else {
                    if sys::poll_fds(&mut entries, timeout).is_ok() {
                        let _ = entries.iter().any(|e| e.readable || e.hangup || e.error);
                    }
                    false
                }
            };
            if poll_empty {
                std::thread::sleep(Duration::from_millis(1).min(rem));
            }
            if let Some(ev) = self.try_next_event() {
                return Some(ev);
            }
            if deadline_ns.is_some_and(|d| self.clock.now_ns() >= d)
                || self.active.is_empty()
                || Instant::now() >= slice_end
            {
                return None;
            }
        }
    }

    fn shutdown(&mut self) {
        let active = std::mem::take(&mut self.active);
        for (id, mut job) in active {
            self.record_acked(id, true);
            let confirmed = self.terminate_and_reap_sync(&mut job);
            self.finalize_job(
                job,
                Some(BackendEvent::ForcedKill(id)),
                confirmed,
                true,
                None,
            );
        }
        let _ = fs::remove_dir_all(&self.runtime_dir);
    }
}

#[cfg(target_os = "linux")]
impl Drop for HostBackend {
    fn drop(&mut self) {
        if !self.active.is_empty() {
            self.shutdown();
        } else {
            let _ = fs::remove_dir_all(&self.runtime_dir);
        }
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use crate::{
        CompileRoleConfig, JobLayer, JobSpec, ManualClock, SnapshotDigest, TerminalState, Versions,
        WorkerRoleConfig,
    };

    #[test]
    fn externally_reaped_launcher_echild_yields_internal_error() {
        let clock = ManualClock::new(0);
        let lim = OutputLimits::new(StreamLimit::new(4096), 16, 256, 8, 256, 100);
        let cfg = HostBackendConfig::new(CgroupPolicy::ForceFallbackNoCgroup, lim);
        let backend = HostBackend::new(clock.fork(), cfg, |_| {
            HostCommandSpec::new("/bin/true").with_forward_budget_args(false)
        })
        .expect("fallback host backend");
        let mut layer = JobLayer::new(backend, clock);
        let s = layer.open_session().expect("session");
        let role = WorkerRoleConfig::Compile(CompileRoleConfig::document_default());
        let job = layer
            .submit_single(
                JobSpec::single(s, Versions::new(1, 0, 0)),
                role,
                JobBudget::new(1, 500),
                SnapshotDigest::zero(),
            )
            .expect("submit");
        // Externally reap launcher_pid before HostBackend polls it, forcing ECHILD.
        let pid = layer.backend().active.get(&job).expect("job").launcher_pid;
        let dl = Instant::now() + Duration::from_secs(5);
        while Instant::now() < dl && sys::try_wait_pid(pid).ok().flatten().is_none() {
            std::thread::sleep(Duration::from_millis(5));
        }
        let wait_dl = Instant::now() + Duration::from_secs(5);
        while layer.terminal(job).is_none() && Instant::now() < wait_dl {
            let _ = layer.poll_backend();
            let _ = layer.wait_one_event();
        }
        assert_eq!(
            layer.terminal(job),
            Some(TerminalState::Failed(FailureReason::InternalError))
        );
        assert!(layer.shutdown().is_empty());
    }
}
