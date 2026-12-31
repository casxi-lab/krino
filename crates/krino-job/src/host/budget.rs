//! Portable host job budget derivation, memory enforcement reporting, and stop
//! timeline accounting.

#![forbid(unsafe_code)]

use std::fmt;

use crate::output::OutputSummary;
use crate::port::{BudgetError, JobBudget};
use crate::role::ExecutionMode;
use crate::types::JobId;

const BYTES_PER_MIB: u64 = 1024 * 1024;

/// Exact phrase required whenever the host backend runs without enforced cgroup
/// memory limits.
pub const UNENFORCED_MEMORY_PHRASE: &str = "host has no enforced memory budget";

/// Monotonic four-point stop timeline recorded per host job.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct StopTimeline {
    /// Timestamp (ns) when cancellation or budget stop was acknowledged.
    pub acked_ns: Option<u64>,
    /// Timestamp (ns) when output publishing stopped.
    pub publishing_stopped_ns: Option<u64>,
    /// Timestamp (ns) when the last worker process was confirmed stopped.
    pub last_worker_stopped_ns: Option<u64>,
    /// Timestamp (ns) when backend resources became reusable.
    pub reusable_ns: Option<u64>,
    /// Whether stopping required forced termination or a kernel OOM kill.
    pub killed: bool,
    /// Whether the worker process was reused (always `false` when `killed`).
    pub worker_reused: bool,
}

impl StopTimeline {
    /// Creates an empty timeline with `killed = false` and `worker_reused = false`.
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

    /// Returns `true` when recorded timestamps satisfy
    /// `acked <= publishing_stopped <= last_worker_stopped <= reusable`
    /// and a killed worker is never reused (`!killed || !worker_reused`).
    pub const fn is_monotonic(&self) -> bool {
        if self.killed && self.worker_reused {
            return false;
        }
        let points = [
            self.acked_ns,
            self.publishing_stopped_ns,
            self.last_worker_stopped_ns,
            self.reusable_ns,
        ];
        let (mut prev, mut idx) = (None, 0usize);
        while idx < points.len() {
            if let Some(ts) = points[idx] {
                if let Some(earlier) = prev
                    && ts < earlier
                {
                    return false;
                }
                prev = Some(ts);
            }
            idx += 1;
        }
        true
    }

    /// Returns `true` when all four timeline timestamps are present.
    pub const fn is_complete(&self) -> bool {
        self.acked_ns.is_some()
            && self.publishing_stopped_ns.is_some()
            && self.last_worker_stopped_ns.is_some()
            && self.reusable_ns.is_some()
    }

    /// Records the acknowledgement timestamp if not already set.
    pub fn record_acked(&mut self, ts_ns: u64) {
        self.acked_ns.get_or_insert(ts_ns);
    }

    /// Records when output publishing stopped, preserving monotonicity.
    pub fn record_publishing_stopped(&mut self, ts_ns: u64) {
        let floor = self.acked_ns.unwrap_or(0);
        self.publishing_stopped_ns.get_or_insert(ts_ns.max(floor));
    }

    /// Records when the last worker process stopped, preserving monotonicity.
    pub fn record_last_worker_stopped(&mut self, ts_ns: u64) {
        let floor = self.publishing_stopped_ns.or(self.acked_ns).unwrap_or(0);
        self.last_worker_stopped_ns.get_or_insert(ts_ns.max(floor));
    }

    /// Records when backend resources became reusable, preserving monotonicity.
    pub fn record_reusable(&mut self, ts_ns: u64) {
        let floor = self
            .last_worker_stopped_ns
            .or(self.publishing_stopped_ns)
            .or(self.acked_ns)
            .unwrap_or(0);
        self.reusable_ns.get_or_insert(ts_ns.max(floor));
    }

    /// Marks the job as killed and enforces `worker_reused = false`.
    pub fn mark_killed(&mut self) {
        self.killed = true;
        self.worker_reused = false;
    }
}

/// Memory enforcement mode recorded on a [`HostJobRecord`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum MemoryEnforcement {
    /// Linux cgroup v2 scope enforcing `memory.max` with `memory.swap.max = 0`.
    CgroupV2 {
        soft_bytes: Option<u64>,
        hard_bytes: u64,
    },
    /// Host fallback mode without enforced cgroup memory ceilings.
    UnenforcedNoCgroup { reason: String },
}

impl MemoryEnforcement {
    /// Returns `true` when OS-enforced cgroup v2 memory limits are active.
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
            } => write!(f, "cgroup v2 memory limit (soft={s}, hard={h})"),
            Self::CgroupV2 {
                soft_bytes: None,
                hard_bytes: h,
            } => write!(f, "cgroup v2 memory limit (hard={h})"),
            Self::UnenforcedNoCgroup { reason } => {
                let r = reason.trim();
                if r.contains(UNENFORCED_MEMORY_PHRASE) {
                    f.write_str(r)
                } else if r.is_empty() {
                    f.write_str(UNENFORCED_MEMORY_PHRASE)
                } else {
                    write!(f, "{UNENFORCED_MEMORY_PHRASE}: {r}")
                }
            }
        }
    }
}

/// Worker environment and CLI parameters derived strictly from [`JobBudget`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WorkerBudgetEnv {
    /// Value for `LEAN_NUM_THREADS` (strictly `>= 1`).
    pub lean_num_threads: u32,
    /// Optional `--memory <MiB>` hint derived from hard or soft memory limits.
    pub memory_mib: Option<u64>,
    /// Optional `-DmaxHeartbeats=<N>` forwarded verbatim from [`JobBudget`].
    pub max_heartbeats: Option<u64>,
}

impl WorkerBudgetEnv {
    /// Derives worker parameters solely from `budget` without reading host CPUs.
    pub fn from_budget(budget: &JobBudget) -> Result<Self, BudgetError> {
        budget.validate()?;
        let memory_mib = budget
            .memory_hard_bytes
            .or(budget.memory_soft_bytes)
            .map(|b| (b / BYTES_PER_MIB).max(1));
        Ok(Self {
            lean_num_threads: budget.parallelism,
            memory_mib,
            max_heartbeats: budget.max_heartbeats,
        })
    }

    /// Returns environment variable pairs injected into every spawned worker.
    pub fn env_pairs(&self) -> Vec<(&'static str, String)> {
        vec![("LEAN_NUM_THREADS", self.lean_num_threads.to_string())]
    }

    /// Returns optional CLI arguments for memory and heartbeat limits.
    pub fn cli_args(&self) -> Vec<String> {
        let mut args = Vec::new();
        if let Some(mib) = self.memory_mib {
            args.extend(["--memory".to_owned(), mib.to_string()]);
        }
        if let Some(hb) = self.max_heartbeats {
            args.push(format!("-DmaxHeartbeats={hb}"));
        }
        args
    }

    /// Verifies that mandatory environment parameters (`LEAN_NUM_THREADS >= 1`)
    /// are ready before spawning a worker.
    pub const fn assert_env_ready(&self) -> Result<(), BudgetError> {
        if self.lean_num_threads == 0 {
            return Err(BudgetError::ZeroParallelism);
        }
        Ok(())
    }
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
    /// Optional note explaining why teardown could not confirm full process emptiness.
    pub teardown_note: Option<String>,
    /// Verified cgroup v2 scope directory path on Linux, when applicable.
    pub scope_path: Option<String>,
}

impl HostJobRecord {
    /// Creates an initial record tagged as [`ExecutionMode::HostSimulated`].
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
            teardown_note: None,
            scope_path: None,
        }
    }
}
