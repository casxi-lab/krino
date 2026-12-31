//! Host process backend, budget derivation, and Linux cgroup v2 enforcement.

#![forbid(unsafe_code)]

pub mod budget;
#[cfg(target_os = "linux")]
pub mod cgroup;
#[cfg(target_os = "linux")]
pub mod sys;

pub use budget::{HostJobRecord, MemoryEnforcement, StopTimeline, WorkerBudgetEnv};
#[cfg(target_os = "linux")]
pub use cgroup::{CgroupPolicy, HostError};

#[cfg(target_os = "linux")]
use {
    crate::channel::{
        ControlMessage, DrainOptions, DrainPolicy, DrainStopReason, OutputChannel,
        drain_reader_to_channel,
    },
    crate::host::budget::UNENFORCED_MEMORY_PHRASE,
    crate::host::cgroup::VerifiedScope,
    crate::output::{OutputLimits, OutputPipeline, StreamKind, StreamLimit},
    crate::port::{BackendEvent, BackendJobRequest, JobBackend, JobBudget, JobClock},
    crate::role::ExecutionMode,
    crate::types::{BudgetKind, FailureReason, FinishReport, JobId, SemanticError},
    std::collections::{BTreeMap, BTreeSet},
    std::fmt,
    std::fs,
    std::io::{self, Read},
    std::os::fd::AsRawFd,
    std::path::PathBuf,
    std::process::{ChildStderr, ChildStdout, Command, Stdio},
    std::sync::atomic::{AtomicBool, AtomicU64, Ordering},
    std::time::{Duration, Instant},
};

#[cfg(target_os = "linux")]
static RUNTIME_DIR_SEQ: AtomicU64 = AtomicU64::new(1);
#[cfg(target_os = "linux")]
const SYNC_STOP_TIMEOUT: Duration = Duration::from_secs(5);
#[cfg(target_os = "linux")]
const START_WAIT_FOR_STOP: Duration = Duration::from_millis(500);
#[cfg(target_os = "linux")]
const SYNC_POLL_STEP: Duration = Duration::from_millis(5);

/// Command specification resolved for a submitted host job.
#[cfg(target_os = "linux")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostCommandSpec {
    pub program: PathBuf,
    pub args: Vec<String>,
    pub extra_env: Vec<(String, String)>,
    pub working_dir: Option<PathBuf>,
}

#[cfg(target_os = "linux")]
impl HostCommandSpec {
    pub fn new(program: impl Into<PathBuf>) -> Self {
        Self {
            program: program.into(),
            args: Vec::new(),
            extra_env: Vec::new(),
            working_dir: None,
        }
    }

    pub fn with_args(mut self, args: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.args = args.into_iter().map(Into::into).collect();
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
#[derive(Default)]
struct JobFlags {
    start_seen: bool,
    started_emitted: bool,
    scope_closed: bool,
    coop_req: bool,
    coop_sent: bool,
    kill_req: bool,
    kill_issued: bool,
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
    launcher_exit: Option<sys::WaitExit>,
    worker_pidfd: Option<sys::PidFd>,
    unit_name: Option<String>,
    state_prefix: Option<PathBuf>,
    scope: Option<VerifiedScope>,
    owned_pgid: Option<u32>,
    stdout: Option<ChildStdout>,
    stderr: Option<ChildStderr>,
    pipeline: OutputPipeline,
    stop_flag: AtomicBool,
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

    fn is_scope_empty(&self) -> bool {
        self.scope
            .as_ref()
            .is_none_or(|s| s.is_procs_empty().unwrap_or(false))
    }

    fn poll_launcher_exit(&mut self) {
        if self.launcher_exit.is_some() {
            return;
        }
        match sys::try_wait_pid(self.launcher_pid) {
            Ok(Some(exit)) => self.launcher_exit = Some(exit),
            Err(e) if sys::is_echild(&e) => self.launcher_exit = Some(sys::WaitExit::Exited(0)),
            Ok(None) | Err(_) => {}
        }
    }

    fn issue_kill(&mut self, uses_cgroup: bool) {
        if self.flags.kill_issued {
            return;
        }
        if uses_cgroup {
            if let Some(scope) = &self.scope {
                let _ = scope.kill_scope();
                self.flags.kill_issued = true;
            } else if self.flags.scope_closed || self.launcher_exit.is_some() {
                self.flags.kill_issued = true;
            }
        } else {
            if let Some(pgid) = self.owned_pgid {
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
        for _ in 0..(if quiet { 64 } else { 1 }) {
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
    job_seq: u64,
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
    /// Creates a new Linux host backend, enabling `PR_SET_CHILD_SUBREAPER`,
    /// probing `systemd-run --user` per `config.cgroup_policy`, and creating a
    /// private runtime directory.
    pub fn new(
        clock: Box<dyn JobClock>,
        config: HostBackendConfig,
        resolver: impl Fn(&BackendJobRequest) -> HostCommandSpec + 'static,
    ) -> Result<Self, HostError> {
        config.output_limits.validate().map_err(|e| {
            HostError::Io(io::Error::new(io::ErrorKind::InvalidInput, e.to_string()))
        })?;
        sys::enable_child_subreaper()?;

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
        let self_cgroup = if uses_cgroup_v2 {
            cgroup::read_self_cgroup_path()?
        } else {
            String::new()
        };
        let seq = RUNTIME_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let runtime_dir =
            std::env::temp_dir().join(format!("krino-host-{}-{seq}", std::process::id()));
        fs::create_dir_all(&runtime_dir)?;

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
            job_seq: 0,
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

    fn record_stop(&mut self, id: JobId, killed: bool, complete: bool) {
        let now = self.clock.now_ns();
        if let Some(rec) = self.records.get_mut(&id) {
            if killed {
                rec.stop_timeline.mark_killed();
            }
            rec.stop_timeline.record_acked(now);
            rec.stop_timeline.record_publishing_stopped(now);
            if complete {
                rec.stop_timeline.record_last_worker_stopped(now);
                rec.stop_timeline.record_reusable(now);
            }
        }
    }

    fn emit_internal_error(&mut self, id: JobId) {
        self.finished_jobs.insert(id);
        let report = FinishReport::Failed(FailureReason::InternalError);
        self.send_ev(BackendEvent::Finished { job: id, report });
    }

    fn reap_adopted(&mut self) {
        while let Ok(Some((pid, exit))) = sys::try_wait_any_adopted() {
            for job in self.active.values_mut() {
                if job.launcher_pid == pid && job.launcher_exit.is_none() {
                    job.launcher_exit = Some(exit);
                }
            }
        }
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
        let Some(unit) = job.unit_name.clone() else {
            job.flags.unverified_scope = true;
            return;
        };
        let cg = &info.cgroup_path;
        match VerifiedScope::verify(unit.clone(), cg, &self.self_cgroup, job.require_mem()) {
            Ok(scope) => {
                let fd = sys::PidFd::open(info.worker_pid).ok();
                if fd.is_some() && scope.contains_pid(info.worker_pid).unwrap_or(false) {
                    job.worker_pidfd = fd;
                }
                job.scope = Some(scope);
            }
            Err(_) => {
                job.poll_launcher_exit();
                let done = job.launcher_exit.is_some()
                    || job.state_file(".done").is_some_and(|p| p.exists());
                if done && cgroup::verify_scope_path_lexical(&unit, cg, &self.self_cgroup).is_ok() {
                    job.flags.scope_closed = true;
                } else {
                    job.flags.unverified_scope = true;
                    return;
                }
            }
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

    fn finalize_job(&mut self, mut job: ActiveHostJob, terminal_event: Option<BackendEvent>) {
        let id = job.id;
        job.stop_flag.store(true, Ordering::Release);
        job.drain_pipes(&mut self.channel, 1, 1, false);
        job.stdout = None;
        job.stderr = None;
        let (chunks, bytes) = self.channel.take_job_drop_counts(id);
        let summary = job
            .pipeline
            .finish_summary()
            .with_channel_drops(chunks, bytes);
        self.channel.discard_pending_data_for_job(id);
        self.finished_jobs.insert(id);
        if let Some(rec) = self.records.get_mut(&id) {
            rec.output_summary = Some(summary.clone());
        }
        self.channel
            .send_control(ControlMessage::Summary { job: id, summary });
        if let Some(ev) = terminal_event {
            self.send_ev(ev);
        }
        job.cleanup_state_files();
    }

    fn step_jobs(&mut self) {
        self.reap_adopted();
        let chunk = self.config.drain_chunk_size.max(1);
        let max = self.config.drain_max_chunks_per_call.max(1);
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
                job.poll_launcher_exit();
            }
            self.reap_adopted();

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
                if let Some(job) = self.active.remove(&id) {
                    let report = FinishReport::Failed(FailureReason::InternalError);
                    self.finalize_job(job, Some(BackendEvent::Finished { job: id, report }));
                }
            } else if kill_req {
                let uses_cg = self.uses_cgroup_v2;
                let converged = self.active.get_mut(&id).is_some_and(|j| {
                    j.issue_kill(uses_cg);
                    let empty = !uses_cg || j.flags.scope_closed || j.is_scope_empty();
                    j.flags.kill_issued && empty && j.launcher_exit.is_some()
                });
                if converged && let Some(job) = self.active.remove(&id) {
                    self.record_stop(id, true, true);
                    self.finalize_job(job, Some(BackendEvent::ForcedKill(id)));
                }
            } else if done {
                if !self.finished_jobs.contains(&id)
                    && let Some(job) = self.active.get_mut(&id)
                {
                    job.drain_pipes(&mut self.channel, chunk, max, true);
                }
                let pipes_done = self.active.get(&id).is_some_and(|j| {
                    (j.stdout.is_none() && j.stderr.is_none())
                        || (self.uses_cgroup_v2 && j.is_scope_empty())
                        || j.flags.coop_req
                });
                if pipes_done && let Some(job) = self.active.remove(&id) {
                    let ev = self.classify_exit(&job);
                    self.finalize_job(job, Some(ev));
                }
            }
        }
    }

    fn classify_exit(&mut self, job: &ActiveHostJob) -> BackendEvent {
        let id = job.id;
        let done = job
            .state_file(".done")
            .and_then(|p| cgroup::read_done_file(&p).ok().flatten());
        let sc_oom = job
            .scope
            .as_ref()
            .and_then(|s| s.read_oom_kill_count().ok())
            .unwrap_or(0);
        if job.flags.saw_oom || done.is_some_and(|d| d.oom_kill > 0) || sc_oom > 0 {
            self.record_stop(id, true, true);
            return BackendEvent::KernelOomKilled(id);
        }
        if job.flags.coop_req {
            self.record_stop(id, false, true);
            return BackendEvent::Finished {
                job: id,
                report: FinishReport::Cancelled,
            };
        }
        let report = match (self.uses_cgroup_v2, done, job.launcher_exit) {
            (true, Some(d), _) if d.exit_code == 0 => FinishReport::CompletedOk,
            (true, Some(d), _) if d.exit_code > 128 => {
                FinishReport::Failed(FailureReason::WorkerCrash)
            }
            (true, Some(d), _) => {
                FinishReport::SemanticError(SemanticError::NonZeroExit(d.exit_code))
            }
            (_, _, Some(sys::WaitExit::Exited(0))) => FinishReport::CompletedOk,
            (false, _, Some(sys::WaitExit::Exited(c))) => {
                FinishReport::SemanticError(SemanticError::NonZeroExit(c))
            }
            (_, _, Some(sys::WaitExit::Signaled(_))) => {
                FinishReport::Failed(FailureReason::WorkerCrash)
            }
            _ => FinishReport::Failed(FailureReason::InternalError),
        };
        BackendEvent::Finished { job: id, report }
    }

    fn attach_scope(&self, job: &mut ActiveHostJob, require_mem: bool) -> bool {
        let Some(p) = job.state_file(".start") else {
            return false;
        };
        let Ok(Some(info)) = cgroup::read_start_file(&p) else {
            return false;
        };
        let Some(unit) = job.unit_name.clone() else {
            return false;
        };
        if let Ok(sc) =
            VerifiedScope::verify(unit, &info.cgroup_path, &self.self_cgroup, require_mem)
        {
            job.scope = Some(sc);
            true
        } else {
            false
        }
    }

    fn terminate_and_reap_sync(&mut self, job: &mut ActiveHostJob) {
        let deadline = Instant::now() + SYNC_STOP_TIMEOUT;
        if self.uses_cgroup_v2 {
            let start_dl = Instant::now() + START_WAIT_FOR_STOP;
            while job.scope.is_none()
                && !job.flags.scope_closed
                && job.launcher_exit.is_none()
                && Instant::now() < start_dl
            {
                if self.attach_scope(job, job.require_mem()) {
                    break;
                }
                job.poll_launcher_exit();
                if job.launcher_exit.is_some() {
                    break;
                }
                std::thread::sleep(SYNC_POLL_STEP);
            }
            if let Some(sc) = &job.scope {
                let _ = sc.kill_scope();
            } else if let Some(fd) = &job.launcher_pidfd {
                let _ = fd.send_signal(sys::SIGNAL_KILL);
            }
            while Instant::now() < deadline {
                job.poll_launcher_exit();
                if job.scope.is_none()
                    && self.attach_scope(job, false)
                    && let Some(sc) = &job.scope
                {
                    let _ = sc.kill_scope();
                }
                if job.is_scope_empty() && job.launcher_exit.is_some() {
                    break;
                }
                std::thread::sleep(SYNC_POLL_STEP);
            }
        } else {
            job.issue_kill(false);
            while job.launcher_exit.is_none() && Instant::now() < deadline {
                job.poll_launcher_exit();
                if job.launcher_exit.is_none() {
                    std::thread::sleep(SYNC_POLL_STEP);
                }
            }
        }
        self.reap_adopted();
        job.stop_flag.store(true, Ordering::Release);
    }

    fn collect_poll_entries(&self) -> Vec<sys::PollEntry> {
        let mut out = Vec::new();
        for job in self.active.values() {
            if let Some(fd) = &job.stdout {
                out.push(sys::PollEntry::new(fd.as_raw_fd()));
            }
            if let Some(fd) = &job.stderr {
                out.push(sys::PollEntry::new(fd.as_raw_fd()));
            }
            if job.launcher_exit.is_none() {
                if let Some(fd) = &job.launcher_pidfd {
                    out.push(sys::PollEntry::new(fd.as_raw_fd()));
                }
                if !job.flags.kill_issued
                    && let Some(fd) = &job.worker_pidfd
                {
                    out.push(sys::PollEntry::new(fd.as_raw_fd()));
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
        &mut self,
        req: &BackendJobRequest,
        spec: &HostCommandSpec,
        env: &WorkerBudgetEnv,
    ) -> (Command, Option<String>, Option<PathBuf>) {
        let (mut cmd, unit, prefix) = if self.uses_cgroup_v2 {
            self.job_seq = self.job_seq.saturating_add(1);
            let unit = cgroup::scope_unit_name(std::process::id(), req.id, self.job_seq);
            let prefix = self
                .runtime_dir
                .join(format!("job-{}-{}", req.id.get(), self.job_seq));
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
            (c, Some(unit), Some(prefix))
        } else {
            let mut c = Command::new(&spec.program);
            c.args(&spec.args);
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
        if let Some(fd) = &stdout {
            let _ = sys::set_nonblocking(fd.as_raw_fd());
        }
        if let Some(fd) = &stderr {
            let _ = sys::set_nonblocking(fd.as_raw_fd());
        }
        let mut flags = JobFlags::default();
        let (worker_pidfd, owned_pgid) = if self.uses_cgroup_v2 {
            (None, None)
        } else {
            flags.start_seen = true;
            flags.started_emitted = true;
            self.send_ev(BackendEvent::Started(request.id));
            (sys::PidFd::open(pid).ok(), Some(pid))
        };
        self.active.insert(
            request.id,
            ActiveHostJob {
                id: request.id,
                budget: request.budget,
                launcher_pid: pid,
                launcher_pidfd: sys::PidFd::open(pid).ok(),
                launcher_exit: None,
                worker_pidfd,
                unit_name,
                state_prefix,
                scope: None,
                owned_pgid,
                stdout,
                stderr,
                pipeline,
                stop_flag: AtomicBool::new(false),
                flags,
            },
        );
    }

    fn request_cooperative_stop(&mut self, id: JobId) {
        self.record_stop(id, false, false);
        if let Some(job) = self.active.get_mut(&id) {
            job.flags.coop_req = true;
            if !job.flags.coop_sent {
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
        self.record_stop(id, true, false);
        let uses_cg = self.uses_cgroup_v2;
        if let Some(job) = self.active.get_mut(&id) {
            job.flags.kill_req = true;
            job.issue_kill(uses_cg);
        }
    }

    fn stop_queued(&mut self, id: JobId) {
        self.record_stop(id, true, false);
        if let Some(mut job) = self.active.remove(&id) {
            self.terminate_and_reap_sync(&mut job);
            self.record_stop(id, true, true);
            self.finalize_job(job, None);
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
            let mut entries = self.collect_poll_entries();
            if entries.is_empty() {
                std::thread::sleep(Duration::from_millis(1).min(rem));
            } else {
                let _ = sys::poll_fds(&mut entries, timeout);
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
            self.record_stop(id, true, false);
            self.terminate_and_reap_sync(&mut job);
            self.record_stop(id, true, true);
            self.finalize_job(job, Some(BackendEvent::ForcedKill(id)));
        }
        self.reap_adopted();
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
