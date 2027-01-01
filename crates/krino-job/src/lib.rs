//! Job state machine, budgets, bounded output, and host process runner for krino.
//!
//! This crate defines the deterministic core of krino's job lifecycle together
//! with its host process backend:
//!
//! - Exactly four absorbing terminal states ([`TerminalState`]): `Completed`,
//!   `Failed`, `Cancelled`, and `ResourceExhausted`.
//! - A single centralized transition table in [`transition`] covering both
//!   single-job races and parent-child composition.
//! - A pure core (`transition`, `machine`, `composite`, `port`, `role`,
//!   `output`, `channel`, `layer`, `controllable`, `coordinator`, `quota`,
//!   `session`) performing zero operating system calls, threads, clocks,
//!   filesystem access, or I/O: deadlines, grace expirations, forced kills,
//!   kernel out-of-memory kills, cancellations, and worker reports arrive as
//!   pure input events.
//! - Arbitrary-depth parent-child job trees and an atomic check-conclusion
//!   commit gate ([`JobMachine::commit_gate`]).
//! - Backend-independent execution, clock, and session ports ([`JobBackend`],
//!   [`JobClock`], [`SessionPort`]), deterministic testing doubles
//!   ([`ControllableBackend`], [`ManualClock`]), typed worker roles with
//!   two-tier compile execution rights ([`role`]), and the [`JobLayer`]
//!   coordinator.
//! - Bounded streaming output buffers, structured diagnostics, goal snapshots,
//!   logical-clock progress coalescing, job-level output byte budget tracking
//!   ([`output`]), and a split bounded data/control channel with yielding
//!   bounded stream draining ([`channel`]).
//! - Portable host budget/timeline records and the Linux host process runner
//!   with unprivileged cgroup v2 scope enforcement and honest fallback
//!   ([`host`]).
//!
//! ```
//! use krino_job::{
//!     CancelAck, CancelReason, FinishReport, JobMachine, JobSpec, SingleEvent, TerminalState,
//!     Versions,
//! };
//!
//! let mut machine = JobMachine::new();
//! let session = machine.open_session()?;
//! let (job, _) = machine.submit(JobSpec::single(session, Versions::new(1, 0, 0)))?;
//!
//! machine.apply_event(job, SingleEvent::Started);
//! assert_eq!(
//!     machine.cancel(job, CancelReason::UserStop).0,
//!     CancelAck::Requested
//! );
//! machine.apply_event(job, SingleEvent::Finished(FinishReport::CompletedOk));
//!
//! let terminal = machine.take_terminal(job).expect("job is terminal");
//! assert!(matches!(terminal, TerminalState::Cancelled(_)));
//! assert_eq!(machine.take_terminal(job), None);
//! # Ok::<(), krino_job::SubmitError>(())
//! ```

#![deny(unsafe_code)]

pub mod channel;
pub mod composite;
pub mod controllable;
pub mod coordinator;
pub mod host;
pub mod layer;
pub mod machine;
pub mod output;
pub mod port;
pub mod quota;
pub mod role;
pub mod session;
pub mod transition;
pub mod types;

pub use channel::{
    ChannelMessage, ControlMessage, DataChunk, DrainOptions, DrainPolicy, DrainReport,
    DrainStopReason, OutputChannel, drain_reader_bounded, drain_reader_to_channel,
};
pub use composite::{CheckPipeline, CheckStage, depth, is_descendant_of};
pub use controllable::{ControllableBackend, ManualClock};
pub use coordinator::{CheckingCoordinator, CommitReceipt, CoordinatorError, PresentationKind};
pub use host::{
    BoundedReadError, DEFAULT_MAX_EXPORT_BYTES, FinalReportKind, HandoffDir, HandoffReport,
    HostElabTransport, HostJobRecord, HostMonotonicClock, MAX_ELAB_RESPONSE_BYTES,
    MAX_ELAB_RESPONSES_PER_POLL, MAX_ELAB_SCAN_ENTRIES, MAX_INITIAL_STDIN_BYTES, MAX_REPORT_BYTES,
    MemoryEnforcement, REPORT_FILE_ENV, ScratchCleanup, StopTimeline, TeardownScope,
    WorkerBudgetEnv, format_digest_hex, parse_digest_hex, read_regular_file_bounded,
};
#[cfg(target_os = "linux")]
pub use host::{CgroupPolicy, HostBackend, HostBackendConfig, HostCommandSpec, HostError};
pub use layer::{JobLayer, JobMetadata, LayerSubmitError};
pub use machine::JobMachine;
pub use output::{
    BoundedStreamBuffer, CheckerVerdict, Diagnostic, DiagnosticLog, DiagnosticSeverity,
    GoalSnapshot, GoalSnapshotLog, LinePrefixSummary, OutputBudgetCrossing, OutputBudgetStatus,
    OutputLimitError, OutputLimits, OutputPipeline, OutputSummary, ProgressTracker, ProgressUpdate,
    SeverityCounts, SourcePosition, StreamKind, StreamLimit, StreamSnapshot, TruncationRecord,
};
pub use port::{
    BackendEvent, BackendJobRequest, BudgetError, JobBackend, JobBudget, JobClock, SessionPort,
    SnapshotDigest,
};
pub use quota::{QuotaBackend, QuotaConfig, QuotaError};
pub use role::{
    CheckRoleConfig, CompileRoleConfig, ExecRight, ExecutionMode, RawRoleDeclaration,
    RoleDeclarationError, RoleManifest, RunRoleConfig, WorkerRole, WorkerRoleConfig,
    parse_role_declaration, validate_role_declaration,
};
pub use session::{
    ElabRequest, ElabRequestId, ElabRequestOutcome, ElabResponse, ElabResponseKind,
    ElabSessionConfig, ElabSessionError, ElabSessionNotice, ElabTransport, InMemoryElabTransport,
    InteractiveElabSession, MAX_ELAB_IN_FLIGHT_REQUESTS, MAX_ELAB_REQUEST_PAYLOAD_BYTES,
    RestartReason, SessionCloseReason,
};
pub use transition::{
    CancelTransition, CompositeChildInput, CompositeTransition, SingleStageProgress,
    SingleTransition,
};
pub use types::{
    BudgetKind, CancelAck, CancelCount, CancelDetail, CancelReason, CompletedOutcome,
    CompletionKind, Effect, EventOutcome, ExhaustionDetail, FailureReason, FinishReport,
    GraceTrigger, JobId, JobKind, JobPhase, JobSpec, SemanticError, SessionId, SingleEvent,
    StopCause, SubmitError, TerminalState, Versions,
};
