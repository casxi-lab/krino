//! Pure deterministic job state machine for krino.
//!
//! This crate defines the pure core of krino's job lifecycle:
//!
//! - Exactly four absorbing terminal states ([`TerminalState`]): `Completed`,
//!   `Failed`, `Cancelled`, and `ResourceExhausted`.
//! - A single centralized transition table in [`transition`] covering both
//!   single-job races and parent-child composition.
//! - Zero operating system calls, threads, clocks, filesystem access, or I/O:
//!   deadlines, grace expirations, forced kills, kernel out-of-memory kills,
//!   cancellations, and worker reports arrive as pure input events.
//! - Arbitrary-depth parent-child job trees and an atomic check-conclusion
//!   commit gate ([`JobMachine::commit_gate`]).
//!
//! The host process runner, budget enforcement adapter, and bounded output
//! pipeline are planned in subsequent changes.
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

pub mod composite;
pub mod machine;
pub mod transition;
pub mod types;

pub use composite::{CheckPipeline, CheckStage, depth, is_descendant_of};
pub use machine::JobMachine;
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
