//! Pure domain types for the krino job state machine.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt;

/// Identifier for a logical session grouping related jobs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SessionId(u64);

impl SessionId {
    /// Creates a session identifier from a non-zero numeric value.
    pub const fn new(value: u64) -> Option<Self> {
        if value == 0 { None } else { Some(Self(value)) }
    }

    /// Returns the underlying numeric value.
    pub const fn get(self) -> u64 {
        self.0
    }
}

impl fmt::Display for SessionId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "session-{}", self.0)
    }
}

/// Identifier for a single or composite job.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct JobId(u64);

impl JobId {
    /// Creates a job identifier from a non-zero numeric value.
    pub const fn new(value: u64) -> Option<Self> {
        if value == 0 { None } else { Some(Self(value)) }
    }

    /// Returns the underlying numeric value.
    pub const fn get(self) -> u64 {
        self.0
    }
}

impl fmt::Display for JobId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "job-{}", self.0)
    }
}

/// Version triple bound to a job at submission time.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Versions {
    /// Version of the source input.
    pub source: u64,
    /// Version of the logical or dependency environment.
    pub env: u64,
    /// Version of semantic settings.
    pub settings: u64,
}

impl Versions {
    /// Constructs a version triple.
    pub const fn new(source: u64, env: u64, settings: u64) -> Self {
        Self {
            source,
            env,
            settings,
        }
    }

    /// Returns `true` if `newer` advances at least one component without
    /// regressing any component.
    pub const fn is_superseded_by(self, newer: Self) -> bool {
        newer.source >= self.source
            && newer.env >= self.env
            && newer.settings >= self.settings
            && (newer.source > self.source
                || newer.env > self.env
                || newer.settings > self.settings)
    }
}

/// Structural kind of a job in the state machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum JobKind {
    /// A leaf job executed by a worker, optionally reporting intermediate
    /// stages before its final completion report.
    Single {
        /// Number of logical stages expected before final completion (at least 1).
        stages: u32,
    },
    /// A composite parent job coordinating one or more child jobs.
    Composite {
        /// Total number of children expected on the normal path (at least 1).
        expected_children: usize,
        /// Whether a successful composite must pass through the atomic commit
        /// gate to emit a check conclusion.
        has_commit_gate: bool,
    },
}

/// Specification used to submit a new job.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct JobSpec {
    /// Owning session.
    pub session: SessionId,
    /// Source, environment, and settings versions bound to the job.
    pub versions: Versions,
    /// Single-job or composite-job shape.
    pub kind: JobKind,
    /// Optional parent job for hierarchical composition.
    pub parent: Option<JobId>,
}

impl JobSpec {
    /// Specification for a single-stage leaf job.
    pub const fn single(session: SessionId, versions: Versions) -> Self {
        Self {
            session,
            versions,
            kind: JobKind::Single { stages: 1 },
            parent: None,
        }
    }

    /// Specification for a multi-stage leaf job.
    pub const fn multi_stage(session: SessionId, versions: Versions, stages: u32) -> Self {
        Self {
            session,
            versions,
            kind: JobKind::Single { stages },
            parent: None,
        }
    }

    /// Specification for a non-checking composite parent job.
    pub const fn composite(
        session: SessionId,
        versions: Versions,
        expected_children: usize,
    ) -> Self {
        Self {
            session,
            versions,
            kind: JobKind::Composite {
                expected_children,
                has_commit_gate: false,
            },
            parent: None,
        }
    }

    /// Specification for a checking composite parent job guarded by the atomic
    /// commit gate.
    pub const fn check_parent(
        session: SessionId,
        versions: Versions,
        expected_children: usize,
    ) -> Self {
        Self {
            session,
            versions,
            kind: JobKind::Composite {
                expected_children,
                has_commit_gate: true,
            },
            parent: None,
        }
    }

    /// Attaches this job specification to `parent`.
    pub const fn with_parent(mut self, parent: JobId) -> Self {
        self.parent = Some(parent);
        self
    }
}

/// Resource budget dimension enforced on a job.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BudgetKind {
    /// Wall or execution time limit.
    Time,
    /// Memory limit.
    Memory,
    /// Total job output byte budget.
    Output,
}

/// What triggered a cooperative stop grace period.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GraceTrigger {
    /// Cancellation (user stop, superseding, parent cancellation, or session close).
    Cancel,
    /// Exceeding a resource budget dimension.
    Budget(BudgetKind),
}

/// Reason why a job was cancelled.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CancelReason {
    /// Explicit stop requested by the user.
    UserStop,
    /// Superseded by a newer source, environment, or settings version.
    Superseded,
    /// Cancelled because an ancestor job stopped or was cancelled.
    ParentCancelled,
    /// Cancelled because its owning session was closed or cancelled.
    SessionClosed,
    /// Worker reported cancellation without a prior coordinator cancel request.
    WorkerCancelled,
}

/// Details attached to [`TerminalState::Cancelled`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CancelDetail {
    /// Cause of cancellation.
    pub reason: CancelReason,
    /// Whether stopping required a forced termination (for example, grace
    /// expiry followed by forced kill, or a kernel out-of-memory kill).
    pub forced: bool,
    /// Resource budget dimension exceeded before or during cancellation, if any.
    pub budget_note: Option<BudgetKind>,
}

/// Details attached to [`TerminalState::ResourceExhausted`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExhaustionDetail {
    /// Which budget dimension was exhausted.
    pub kind: BudgetKind,
    /// Whether the worker required forced termination rather than stopping
    /// cooperatively.
    pub forced: bool,
}

/// Typed semantic failure reported as a completed outcome rather than an
/// infrastructure failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SemanticError {
    /// Source elaboration failed with diagnostics.
    ElaborationError,
    /// An independent proof checker rejected the exported proof.
    CheckerRejected,
    /// A compiled user program exited with a non-zero status code.
    NonZeroExit(i32),
}

/// Distinguishes a standard successful completion from a checking parent whose
/// conclusion passed the commit gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CompletionKind {
    /// Normal job or non-checking composite completion.
    Standard,
    /// Checking parent completion with an atomically committed check conclusion.
    CheckCommitted,
}

/// Typed result payload of [`TerminalState::Completed`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CompletedOutcome {
    /// Job completed without semantic error.
    Succeeded(CompletionKind),
    /// Job ran cleanly to a typed semantic failure.
    SemanticError(SemanticError),
    /// Job requires workspace execution rights that were not granted.
    NeedsExecRight,
}

/// Infrastructure or contract failure payload of [`TerminalState::Failed`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FailureReason {
    /// Worker process terminated unexpectedly.
    WorkerCrash,
    /// Worker violated the structured reporting protocol.
    ProtocolError,
    /// Job role declaration was rejected as invalid.
    InvalidRoleDeclaration,
    /// Internal coordinator or backend fault.
    InternalError,
}

/// The four mutually exclusive, absorbing terminal states of a job.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TerminalState {
    /// Job reached a typed completion outcome.
    Completed(CompletedOutcome),
    /// Job failed due to worker crash, protocol error, invalid role
    /// declaration, or internal error.
    Failed(FailureReason),
    /// Job was cancelled.
    Cancelled(CancelDetail),
    /// Job exceeded a time, memory, or output budget without prior
    /// cancellation.
    ResourceExhausted(ExhaustionDetail),
}

impl TerminalState {
    /// Returns `true` for [`TerminalState::Completed`].
    pub const fn is_completed(self) -> bool {
        matches!(self, Self::Completed(_))
    }

    /// Returns `true` when the job completed cleanly without semantic error or
    /// missing execution right.
    pub const fn is_succeeded(self) -> bool {
        matches!(self, Self::Completed(CompletedOutcome::Succeeded(_)))
    }

    /// Returns `true` when a checking parent atomically committed its check
    /// conclusion.
    pub const fn is_check_committed(self) -> bool {
        matches!(
            self,
            Self::Completed(CompletedOutcome::Succeeded(CompletionKind::CheckCommitted))
        )
    }

    /// Returns `true` if termination involved a forced kill or kernel OOM kill.
    pub const fn is_forced(self) -> bool {
        match self {
            Self::Cancelled(detail) => detail.forced,
            Self::ResourceExhausted(detail) => detail.forced,
            Self::Completed(_) | Self::Failed(_) => false,
        }
    }
}

/// Why a non-terminal job is currently stopping or draining.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StopCause {
    /// Cancellation was accepted while running or draining.
    Cancel {
        /// Accepted cancellation reason.
        reason: CancelReason,
        /// Optional budget dimension exceeded before or during cancellation.
        budget_note: Option<BudgetKind>,
    },
    /// A resource budget was exceeded while no cancellation was accepted.
    Budget(BudgetKind),
    /// A composite parent halted subsequent stages after a child reached a
    /// halting outcome and is draining remaining active children.
    ChildHalted,
}

/// Current lifecycle phase of a job.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum JobPhase {
    /// Accepted and waiting to start.
    Queued,
    /// Running or coordinating active child jobs.
    Running,
    /// Stop or child drain in progress.
    Stopping {
        /// Reason the job is stopping.
        cause: StopCause,
        /// Whether the cooperative grace period has expired.
        grace_expired: bool,
    },
    /// All children of a checking parent succeeded; waiting for the atomic
    /// commit gate.
    AwaitingCommitGate,
    /// Absorbing terminal state.
    Terminal(TerminalState),
}

impl JobPhase {
    /// Returns `true` when the job is in an absorbing terminal state.
    pub const fn is_terminal(self) -> bool {
        matches!(self, Self::Terminal(_))
    }

    /// Returns the terminal state if the job is terminal.
    pub const fn terminal(self) -> Option<TerminalState> {
        match self {
            Self::Terminal(state) => Some(state),
            Self::Queued | Self::Running | Self::Stopping { .. } | Self::AwaitingCommitGate => None,
        }
    }

    /// Returns `true` if a cancellation has been accepted and the job is
    /// stopping for it.
    pub const fn is_cancel_requested(self) -> bool {
        matches!(
            self,
            Self::Stopping {
                cause: StopCause::Cancel { .. },
                ..
            }
        )
    }
}

/// Completion or stop payload reported by a leaf worker.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FinishReport {
    /// Worker completed successfully.
    CompletedOk,
    /// Worker completed with a typed semantic error.
    SemanticError(SemanticError),
    /// Worker (or pre-start check) determined that workspace execution rights
    /// are required.
    NeedsExecRight,
    /// Worker stopped cooperatively after cancellation.
    Cancelled,
    /// Worker stopped cooperatively after hitting a budget.
    BudgetStop(BudgetKind),
    /// Worker failed due to crash, protocol error, invalid role declaration, or
    /// internal error.
    Failed(FailureReason),
}

/// Pure input event targeting a job.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SingleEvent {
    /// Worker began executing the job.
    Started,
    /// One intermediate stage of a multi-stage job completed.
    StageDone {
        /// 1-based stage index.
        stage: u32,
        /// Typed outcome of that stage.
        outcome: CompletedOutcome,
    },
    /// A resource budget limit was exceeded.
    BudgetExceeded(BudgetKind),
    /// Cooperative stop grace period expired.
    GraceExpired,
    /// Forced termination of the worker completed.
    ForcedKill,
    /// Kernel directly terminated the worker for exceeding its hard memory
    /// limit without a cooperative grace phase.
    KernelOomKilled,
    /// Worker delivered its final report.
    Finished(FinishReport),
    /// An extra or stale message arrived from a worker or transport channel.
    LateMessage,
}

/// Acknowledgement returned for a cancel or supersede request.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CancelAck {
    /// Accepted and the job immediately reached `Terminal(Cancelled)`.
    Cancelled,
    /// Accepted and the job moved into `Stopping(Cancel)`.
    Requested,
    /// Cancellation had already been requested on this job.
    AlreadyRequested,
    /// Job had already reached a terminal state.
    AlreadyTerminal,
    /// No job with this identifier exists.
    Unknown,
}

/// Counts of jobs affected by a session-wide cancellation or version advance.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CancelCount {
    /// Jobs (such as `Queued` or `AwaitingCommitGate`) that transitioned
    /// immediately to `Terminal(Cancelled)`.
    pub queued: usize,
    /// Jobs (such as `Running`, `Stopping(Budget)`, or `Stopping(ChildHalted)`)
    /// that transitioned to `Stopping(Cancel)`.
    pub requested: usize,
}

/// Whether an input event was applied or dropped.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EventOutcome {
    /// Event was accepted by the transition table.
    Applied,
    /// Event was ignored (for example, late or out-of-phase).
    Drop,
}

/// Pure effect emitted by the state machine for an outer runner or harness to
/// execute.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Effect {
    /// Dispatch a leaf job to a worker.
    StartWorker(JobId),
    /// Inform the worker layer that a queued job was stopped before starting.
    StopWorker(JobId),
    /// Request cooperative cancellation of a running worker.
    RequestCooperativeStop(JobId),
    /// Start the cooperative grace timer for a stopping job.
    StartGracePeriod {
        /// Target job.
        job: JobId,
        /// Trigger that started the grace window.
        trigger: GraceTrigger,
    },
    /// Forcefully terminate a worker whose grace period expired.
    ForceKill(JobId),
    /// Propagate cancellation from a parent job to an active child job.
    CancelChild {
        /// Parent requesting teardown.
        parent: JobId,
        /// Active child to cancel.
        child: JobId,
        /// Cancellation reason delivered to the child.
        reason: CancelReason,
    },
    /// Escalate a parent's expired grace window to force-terminate an active
    /// child job.
    ForceKillChild {
        /// Parent whose grace period expired.
        parent: JobId,
        /// Active child to force-terminate.
        child: JobId,
    },
    /// Atomically submit the check conclusion for a checking parent.
    SubmitCheckConclusion(JobId),
}

/// Error returned when submitting an invalid job specification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SubmitError {
    /// A single job declared zero stages.
    ZeroStages,
    /// A composite job declared zero expected children.
    ZeroExpectedChildren,
    /// Referenced parent job does not exist.
    UnknownParent(JobId),
    /// Referenced parent job is a leaf job rather than a composite job.
    NotComposite(JobId),
    /// Referenced parent job is already stopping, awaiting commit, or terminal.
    ParentNotActive(JobId),
    /// Referenced parent job has already spawned all expected children.
    ChildLimitReached(JobId),
    /// Child job session differs from its parent job session.
    SessionMismatch {
        /// Session of the parent job.
        parent_session: SessionId,
        /// Session requested for the child job.
        child_session: SessionId,
    },
    /// Identifier counter reached its maximum value.
    IdExhausted,
}

impl fmt::Display for SubmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroStages => write!(f, "single job must have at least one stage"),
            Self::ZeroExpectedChildren => {
                write!(f, "composite job must expect at least one child")
            }
            Self::UnknownParent(id) => write!(f, "unknown parent job {id}"),
            Self::NotComposite(id) => write!(f, "parent job {id} is not composite"),
            Self::ParentNotActive(id) => write!(f, "parent job {id} is not accepting children"),
            Self::ChildLimitReached(id) => {
                write!(
                    f,
                    "parent job {id} already reached its expected child count"
                )
            }
            Self::SessionMismatch {
                parent_session,
                child_session,
            } => write!(
                f,
                "child session {child_session} does not match parent session {parent_session}"
            ),
            Self::IdExhausted => write!(f, "identifier space exhausted"),
        }
    }
}

impl Error for SubmitError {}
