//! Backend-independent ports for executing jobs, injecting monotonic time, and
//! managing sessions without host operating-system types.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt;

use crate::role::{ExecutionMode, WorkerRoleConfig};
use crate::types::{
    BudgetKind, CancelCount, CompletedOutcome, FinishReport, JobId, SessionId, Versions,
};

/// Content digest identifying an immutable input snapshot bound to a job.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SnapshotDigest([u8; 32]);

impl SnapshotDigest {
    /// Creates a snapshot digest from 32 raw bytes.
    pub const fn new(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Returns the all-zero placeholder digest.
    pub const fn zero() -> Self {
        Self([0u8; 32])
    }

    /// Returns the underlying 32-byte digest.
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Validation error returned when a [`JobBudget`] is malformed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BudgetError {
    /// Declared parallelism was zero.
    ZeroParallelism,
    /// Soft memory ceiling exceeded the hard memory ceiling.
    SoftExceedsHardMemory {
        /// Declared soft memory limit in bytes.
        soft: u64,
        /// Declared hard memory limit in bytes.
        hard: u64,
    },
}

impl fmt::Display for BudgetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroParallelism => f.write_str("job budget parallelism must be at least 1"),
            Self::SoftExceedsHardMemory { soft, hard } => {
                write!(f, "soft memory ({soft}) exceeds hard memory ({hard})")
            }
        }
    }
}

impl Error for BudgetError {}

/// Resource limits and cooperative grace window attached to a job.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct JobBudget {
    /// Optional elapsed execution time limit in nanoseconds measured from job
    /// submission (including queued time).
    pub time_limit_ns: Option<u64>,
    /// Cooperative stop grace period in nanoseconds before forced kill.
    pub grace_period_ns: u64,
    /// Optional soft memory threshold in bytes.
    pub memory_soft_bytes: Option<u64>,
    /// Optional hard memory threshold in bytes.
    pub memory_hard_bytes: Option<u64>,
    /// Optional maximum total output size in bytes.
    pub max_output_bytes: Option<u64>,
    /// Maximum concurrency allowed for the job (must be at least 1).
    pub parallelism: u32,
    /// Optional maximum heartbeat count before stall detection.
    pub max_heartbeats: Option<u64>,
}

impl JobBudget {
    /// Creates a budget with explicit `parallelism` and `grace_period_ns`.
    pub const fn new(parallelism: u32, grace_period_ns: u64) -> Self {
        Self {
            time_limit_ns: None,
            grace_period_ns,
            memory_soft_bytes: None,
            memory_hard_bytes: None,
            max_output_bytes: None,
            parallelism,
            max_heartbeats: None,
        }
    }

    /// Sets the optional elapsed execution time limit in nanoseconds measured
    /// from job submission (including queued time).
    pub const fn with_time_limit_ns(mut self, time_limit_ns: Option<u64>) -> Self {
        self.time_limit_ns = time_limit_ns;
        self
    }

    /// Sets the optional soft and hard memory ceilings in bytes.
    pub const fn with_memory_limits(mut self, soft: Option<u64>, hard: Option<u64>) -> Self {
        self.memory_soft_bytes = soft;
        self.memory_hard_bytes = hard;
        self
    }

    /// Sets the optional output byte ceiling.
    pub const fn with_max_output_bytes(mut self, max_output_bytes: Option<u64>) -> Self {
        self.max_output_bytes = max_output_bytes;
        self
    }

    /// Sets the optional heartbeat ceiling.
    pub const fn with_max_heartbeats(mut self, max_heartbeats: Option<u64>) -> Self {
        self.max_heartbeats = max_heartbeats;
        self
    }

    /// Validates budget invariants without inspecting host hardware.
    pub const fn validate(&self) -> Result<(), BudgetError> {
        if self.parallelism == 0 {
            return Err(BudgetError::ZeroParallelism);
        }
        match (self.memory_soft_bytes, self.memory_hard_bytes) {
            (Some(soft), Some(hard)) if soft > hard => {
                Err(BudgetError::SoftExceedsHardMemory { soft, hard })
            }
            _ => Ok(()),
        }
    }
}

/// Backend-independent job submission request.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BackendJobRequest {
    /// Identifier assigned by the job state machine.
    pub id: JobId,
    /// Owning session.
    pub session: SessionId,
    /// Bound source, environment, and settings versions.
    pub versions: Versions,
    /// Validated per-role worker configuration.
    pub role: WorkerRoleConfig,
    /// Validated resource budget.
    pub budget: JobBudget,
    /// Digest of the immutable input snapshot.
    pub snapshot_digest: SnapshotDigest,
    /// Number of logical stages declared for the single job (at least 1).
    pub stages: u32,
}

impl BackendJobRequest {
    /// Constructs a backend job request.
    pub const fn new(
        id: JobId,
        session: SessionId,
        versions: Versions,
        role: WorkerRoleConfig,
        budget: JobBudget,
        snapshot_digest: SnapshotDigest,
        stages: u32,
    ) -> Self {
        Self {
            id,
            session,
            versions,
            role,
            budget,
            snapshot_digest,
            stages,
        }
    }
}

/// Event produced by a [`JobBackend`] and consumed by [`crate::JobLayer`].
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BackendEvent {
    /// Worker began executing the job.
    Started(JobId),
    /// Worker completed one intermediate stage of a multi-stage job.
    StageDone {
        /// Target job.
        job: JobId,
        /// 1-based stage index.
        stage: u32,
        /// Typed outcome of that stage.
        outcome: CompletedOutcome,
    },
    /// Backend observed a budget ceiling being exceeded.
    BudgetExceeded {
        /// Target job.
        job: JobId,
        /// Exceeded budget dimension.
        kind: BudgetKind,
    },
    /// Backend observed the cooperative grace window expiring.
    GraceExpired(JobId),
    /// Backend completed a forced termination of the worker. Backends emit
    /// `ForcedKill` only in response to [`JobBackend::force_kill`] or
    /// [`JobBackend::shutdown`]; unexpected worker exits while running must be
    /// reported as `BackendEvent::Finished { report: FinishReport::Failed(FailureReason::WorkerCrash), .. }`.
    ForcedKill(JobId),
    /// Kernel directly terminated the worker for exceeding hard memory limits.
    KernelOomKilled(JobId),
    /// Worker delivered its final report.
    Finished {
        /// Target job.
        job: JobId,
        /// Final worker report.
        report: FinishReport,
    },
    /// Extra or stale message arrived outside normal protocol flow.
    LateMessage(JobId),
}

impl BackendEvent {
    /// Returns the job identifier targeted by this backend event.
    pub const fn job_id(&self) -> JobId {
        match *self {
            Self::Started(id)
            | Self::StageDone { job: id, .. }
            | Self::BudgetExceeded { job: id, .. }
            | Self::GraceExpired(id)
            | Self::ForcedKill(id)
            | Self::KernelOomKilled(id)
            | Self::Finished { job: id, .. }
            | Self::LateMessage(id) => id,
        }
    }
}

/// Monotonic injected clock abstraction with zero wall-clock dependency.
pub trait JobClock: Send {
    /// Returns the current logical timestamp in nanoseconds.
    fn now_ns(&mut self) -> u64;

    /// Forks a handle observing the same monotonic clock source.
    fn fork(&self) -> Box<dyn JobClock>;
}

/// Backend-independent execution port driven by [`crate::JobLayer`].
pub trait JobBackend {
    /// Reports the execution mode of this backend.
    fn execution_mode(&self) -> ExecutionMode;
    /// Submits a validated leaf job request for execution.
    fn submit(&mut self, request: BackendJobRequest);
    /// Requests cooperative cancellation of a running job.
    fn request_cooperative_stop(&mut self, id: JobId);
    /// Forcefully terminates a worker whose grace window expired or that
    /// violated protocol during an intermediate stage.
    fn force_kill(&mut self, id: JobId);
    /// Stops a queued job before it starts executing. If the backend already
    /// spawned the worker while `Started` was still buffered or unobserved,
    /// `stop_queued` must still stop that worker.
    fn stop_queued(&mut self, id: JobId);
    /// Polls for the next ready backend event without blocking.
    fn try_next_event(&mut self) -> Option<BackendEvent>;
    /// Waits for and returns the next backend event, or `None` when none
    /// remain. Blocking backends must wake up and return `None` once the
    /// injected clock reaches `deadline_ns` so [`crate::JobLayer::tick_clock`]
    /// can fire due deadlines.
    fn wait_next_event(&mut self, deadline_ns: Option<u64>) -> Option<BackendEvent>;
    /// Shuts down the backend, stopping all remaining non-terminal submitted
    /// jobs and enqueuing a final `ForcedKill` or `Finished` event for each so
    /// [`crate::JobLayer::poll_backend`] drives every job to a terminal state.
    fn shutdown(&mut self);
}

/// Session-level cancellation and version-superseding port.
pub trait SessionPort {
    /// Cancels every non-terminal job in `session`.
    fn cancel_session(&mut self, session: SessionId) -> CancelCount;
    /// Advances `session` to `newer`, superseding older non-terminal jobs.
    fn advance_versions(&mut self, session: SessionId, newer: Versions) -> CancelCount;
}
