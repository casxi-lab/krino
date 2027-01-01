//! Portable host budget derivation, memory enforcement reporting, and stop timeline.

#![forbid(unsafe_code)]

use std::fmt;
use std::time::Instant;

use crate::host::report::HandoffReport;
use crate::output::{OutputSummary, StreamSnapshot};
use crate::port::{BudgetError, JobBudget, JobClock};
use crate::role::ExecutionMode;
use crate::types::JobId;

const BYTES_PER_MIB: u64 = 1024 * 1024;

/// Maximum bounded initial standard input size accepted by [`crate::HostCommandSpec`].
pub const MAX_INITIAL_STDIN_BYTES: usize = 1024 * 1024;

/// Exact phrase required whenever the host backend runs without enforced cgroup memory limits.
pub const UNENFORCED_MEMORY_PHRASE: &str = "host has no enforced memory budget";

/// Monotonic host clock backed by [`std::time::Instant`].
///
/// Cloning or [`JobClock::fork`] shares the same origin so deadlines computed
/// by [`crate::JobLayer`] and observed by a host backend stay aligned.
#[derive(Clone, Debug)]
pub struct HostMonotonicClock {
    origin: Instant,
}

impl Default for HostMonotonicClock {
    fn default() -> Self {
        Self::new()
    }
}

impl HostMonotonicClock {
    /// Creates a monotonic host clock whose zero point is now.
    pub fn new() -> Self {
        Self {
            origin: Instant::now(),
        }
    }

    /// Returns elapsed nanoseconds since this clock's origin (saturating at `u64::MAX`).
    pub fn elapsed_ns(&self) -> u64 {
        u64::try_from(self.origin.elapsed().as_nanos()).unwrap_or(u64::MAX)
    }
}

impl JobClock for HostMonotonicClock {
    fn now_ns(&mut self) -> u64 {
        self.elapsed_ns()
    }

    fn fork(&self) -> Box<dyn JobClock> {
        Box::new(self.clone())
    }
}

/// Monotonic four-point stop timeline recorded per host job.
///
/// `publishing_stopped_ns`, `last_worker_stopped_ns`, and `reusable_ns` are
/// stamped at teardown completion from the injected `JobClock` (so they may
/// share a timestamp under a manual clock while preserving monotonicity).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct StopTimeline {
    pub acked_ns: Option<u64>,
    pub publishing_stopped_ns: Option<u64>,
    pub last_worker_stopped_ns: Option<u64>,
    pub reusable_ns: Option<u64>,
    pub killed: bool,
    pub worker_reused: bool,
}

impl StopTimeline {
    pub const fn new() -> Self {
        Self {
            acked_ns: None,
            publishing_stopped_ns: None,
            last_worker_stopped_ns: None,
            reusable_ns: None,
            killed: false,
            worker_reused: false,
        }
    }

    /// Returns `true` when recorded timestamps are non-decreasing and `killed => !worker_reused`.
    pub const fn is_monotonic(&self) -> bool {
        if self.killed && self.worker_reused {
            return false;
        }
        let pts = [
            self.acked_ns,
            self.publishing_stopped_ns,
            self.last_worker_stopped_ns,
            self.reusable_ns,
        ];
        let (mut prev, mut i) = (None, 0usize);
        while i < pts.len() {
            if let Some(ts) = pts[i] {
                if let Some(p) = prev
                    && ts < p
                {
                    return false;
                }
                prev = Some(ts);
            }
            i += 1;
        }
        true
    }

    pub const fn is_complete(&self) -> bool {
        self.acked_ns.is_some()
            && self.publishing_stopped_ns.is_some()
            && self.last_worker_stopped_ns.is_some()
            && self.reusable_ns.is_some()
    }

    pub fn record_acked(&mut self, ts_ns: u64) {
        self.acked_ns.get_or_insert(ts_ns);
    }

    pub fn record_publishing_stopped(&mut self, ts_ns: u64) {
        self.publishing_stopped_ns
            .get_or_insert(ts_ns.max(self.acked_ns.unwrap_or(0)));
    }

    pub fn record_last_worker_stopped(&mut self, ts_ns: u64) {
        let floor = self.publishing_stopped_ns.or(self.acked_ns).unwrap_or(0);
        self.last_worker_stopped_ns.get_or_insert(ts_ns.max(floor));
    }

    pub fn record_reusable(&mut self, ts_ns: u64) {
        let floor = self
            .last_worker_stopped_ns
            .or(self.publishing_stopped_ns)
            .or(self.acked_ns)
            .unwrap_or(0);
        self.reusable_ns.get_or_insert(ts_ns.max(floor));
    }

    pub fn mark_killed(&mut self) {
        self.killed = true;
        self.worker_reused = false;
    }
}

/// Memory enforcement mode recorded on a [`HostJobRecord`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum MemoryEnforcement {
    CgroupV2 {
        soft_bytes: Option<u64>,
        hard_bytes: u64,
    },
    UnenforcedNoCgroup {
        reason: String,
    },
}

impl MemoryEnforcement {
    pub const fn is_enforced(&self) -> bool {
        matches!(self, Self::CgroupV2 { .. })
    }
}

impl fmt::Display for MemoryEnforcement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CgroupV2 {
                soft_bytes: Some(s),
                hard_bytes: h,
            } => {
                write!(f, "cgroup v2 memory limit (soft={s}, hard={h})")
            }
            Self::CgroupV2 {
                soft_bytes: None,
                hard_bytes: h,
            } => {
                write!(f, "cgroup v2 memory limit (hard={h})")
            }
            Self::UnenforcedNoCgroup { reason } => match reason.trim() {
                r if r.contains(UNENFORCED_MEMORY_PHRASE) => f.write_str(r),
                "" => f.write_str(UNENFORCED_MEMORY_PHRASE),
                r => write!(f, "{UNENFORCED_MEMORY_PHRASE}: {r}"),
            },
        }
    }
}

/// Worker environment and CLI parameters derived strictly from [`JobBudget`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WorkerBudgetEnv {
    pub lean_num_threads: u32,
    pub memory_mib: Option<u64>,
    pub max_heartbeats: Option<u64>,
}

impl WorkerBudgetEnv {
    /// Derives worker parameters solely from `budget` without reading host CPUs.
    pub fn from_budget(budget: &JobBudget) -> Result<Self, BudgetError> {
        budget.validate()?;
        let mem = budget.memory_hard_bytes.or(budget.memory_soft_bytes);
        Ok(Self {
            lean_num_threads: budget.parallelism,
            memory_mib: mem.map(|b| (b / BYTES_PER_MIB).max(1)),
            max_heartbeats: budget.max_heartbeats,
        })
    }

    pub fn env_pairs(&self) -> Vec<(&'static str, String)> {
        vec![("LEAN_NUM_THREADS", self.lean_num_threads.to_string())]
    }

    pub fn cli_args(&self) -> Vec<String> {
        let mut args = vec!["-j".to_owned(), self.lean_num_threads.to_string()];
        if let Some(mib) = self.memory_mib {
            args.extend(["--memory".to_owned(), mib.to_string()]);
        }
        if let Some(hb) = self.max_heartbeats {
            args.push(format!("-DmaxHeartbeats={hb}"));
        }
        args
    }

    pub const fn assert_env_ready(&self) -> Result<(), BudgetError> {
        if self.lean_num_threads == 0 {
            Err(BudgetError::ZeroParallelism)
        } else {
            Ok(())
        }
    }
}

/// Level of descendant teardown confirmation achieved for a host job.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum TeardownScope {
    ProcessTreeConfirmed,
    ProcessGroupOnly,
    #[default]
    Unconfirmed,
}

/// Cleanup outcome for a host job's private temporary scratch directory.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub enum ScratchCleanup {
    /// Job teardown has not completed yet.
    #[default]
    Pending,
    /// Private scratch directory was deleted after confirmed teardown.
    Cleaned,
    /// Teardown was unconfirmed, so the scratch directory is retained for
    /// inspection until [`crate::HostBackend::shutdown`] or `Drop` removes the
    /// backend runtime directory.
    RetainedUnconfirmedTeardown { path: String },
    /// Scratch removal failed after confirmed teardown; reported honestly.
    CleanupFailed { path: String, error: String },
}

/// Host-side execution record retained per submitted job.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostJobRecord {
    pub job_id: JobId,
    pub execution_mode: ExecutionMode,
    pub memory_enforcement: MemoryEnforcement,
    pub stop_timeline: StopTimeline,
    pub derived_env: WorkerBudgetEnv,
    pub output_summary: Option<OutputSummary>,
    pub stdout_snapshot: Option<StreamSnapshot>,
    pub stderr_snapshot: Option<StreamSnapshot>,
    pub teardown_scope: TeardownScope,
    pub teardown_note: Option<String>,
    pub scope_path: Option<String>,
    pub scratch_path: Option<String>,
    pub scratch_cleanup: ScratchCleanup,
    pub handoff_report: Option<HandoffReport>,
    /// POSIX signal number when the worker terminated by signal, if observed.
    pub termination_signal: Option<i32>,
    /// Whether `WCOREDUMP` reported a core dump (fallback `waitpid` only; `None` in cgroup wrapper mode).
    pub core_dumped: Option<bool>,
    /// Non-`None` when core-dump suppression cannot be verified or guaranteed
    /// (piped `core_pattern` with parent hard `RLIMIT_CORE == 0`, unreadable
    /// `/proc/sys/kernel/core_pattern`, or an `@` abstract socket target).
    pub core_dump_caveat: Option<String>,
}

impl HostJobRecord {
    pub fn new(
        job_id: JobId,
        memory_enforcement: MemoryEnforcement,
        derived_env: WorkerBudgetEnv,
    ) -> Self {
        Self {
            job_id,
            execution_mode: ExecutionMode::HostSimulated,
            memory_enforcement,
            stop_timeline: StopTimeline::new(),
            derived_env,
            output_summary: None,
            stdout_snapshot: None,
            stderr_snapshot: None,
            teardown_scope: TeardownScope::Unconfirmed,
            teardown_note: None,
            scope_path: None,
            scratch_path: None,
            scratch_cleanup: ScratchCleanup::Pending,
            handoff_report: None,
            termination_signal: None,
            core_dumped: None,
            core_dump_caveat: None,
        }
    }
}
