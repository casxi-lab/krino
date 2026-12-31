//! Path-free and filesystem-free three-stage checking coordinator built on
//! [`JobLayer`].
//!
//! Enforces the strict `Elaborate -> Export -> Check -> Commit` order without
//! exposing mutable access to the underlying [`crate::JobMachine`], never
//! parses exported proof bytes, and keeps compile, run, and check presentation
//! categories strictly distinct.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fmt;

use crate::composite::CheckStage;
use crate::layer::{JobLayer, JobMetadata, LayerSubmitError};
use crate::port::{JobBackend, JobBudget, JobClock, SessionPort, SnapshotDigest};
use crate::role::{CompileRoleConfig, ExecutionMode, RunRoleConfig, WorkerRole, WorkerRoleConfig};
use crate::types::{
    CancelAck, CancelCount, CancelReason, CompletedOutcome, EventOutcome, JobId, JobPhase, JobSpec,
    SemanticError, SessionId, SubmitError, TerminalState, Versions,
};

/// Presentation category distinguishing compile, run, and check outcomes.
///
/// Compile, run, and check completions never share a status label, and host
/// simulated executions never present accepted proof claims.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PresentationKind {
    CompileCompleted,
    CompileError,
    RunCompleted,
    RunNonZeroExit,
    CheckCompleted,
    CheckRejected,
    NeedsExecRight,
    Failed,
    Cancelled,
    ResourceExhausted,
}

impl PresentationKind {
    /// Returns the human-readable status label for this presentation category.
    pub const fn label(self) -> &'static str {
        match self {
            Self::CompileCompleted => "compile completed (host simulated)",
            Self::CompileError => "compile finished with errors (host simulated)",
            Self::RunCompleted => "run completed (host simulated)",
            Self::RunNonZeroExit => "run exited non-zero (host simulated)",
            Self::CheckCompleted => "check completed (host simulated)",
            Self::CheckRejected => "check rejected (host simulated)",
            Self::NeedsExecRight => "execution right required (host simulated)",
            Self::Failed => "job failed (host simulated)",
            Self::Cancelled => "job cancelled (host simulated)",
            Self::ResourceExhausted => "resource budget exhausted (host simulated)",
        }
    }
}

impl fmt::Display for PresentationKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.label())
    }
}

/// Error returned by [`CheckingCoordinator`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoordinatorError {
    /// Rejection from the underlying [`JobLayer`].
    Layer(LayerSubmitError),
    /// Referenced checking pipeline parent is unknown to this coordinator.
    UnknownPipeline(JobId),
    /// Caller attempted to submit a checking stage out of strict
    /// `Elaborate -> Export -> Check` order.
    StageOutOfOrder {
        expected: Option<CheckStage>,
        requested: CheckStage,
    },
    /// Previous checking stage has not terminated with a succeeded outcome.
    PreviousStageNotSucceeded {
        previous: CheckStage,
        requested: CheckStage,
    },
    /// Worker role did not match the required role for the stage.
    WrongStageRole {
        stage: CheckStage,
        expected: WorkerRole,
        actual: WorkerRole,
    },
    /// Stage versions did not match the checking parent's bound versions.
    VersionMismatch {
        parent: JobId,
        expected: Versions,
        actual: Versions,
    },
    /// Checking parent is no longer accepting child stages.
    PipelineNotActive(JobId),
    /// Not all three checking stages have terminated with succeeded outcomes.
    StagesIncomplete(JobId),
    /// Atomic commit gate on the checking parent did not apply.
    CommitRejected(JobId),
}

impl fmt::Display for CoordinatorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Layer(err) => write!(f, "{err}"),
            Self::UnknownPipeline(id) => write!(f, "unknown checking pipeline {id}"),
            Self::StageOutOfOrder {
                expected,
                requested,
            } => write!(
                f,
                "stage {requested:?} submitted out of order (expected {expected:?})"
            ),
            Self::PreviousStageNotSucceeded {
                previous,
                requested,
            } => write!(
                f,
                "cannot submit stage {requested:?} before {previous:?} succeeds"
            ),
            Self::WrongStageRole {
                stage,
                expected,
                actual,
            } => write!(f, "stage {stage:?} requires role {expected}, got {actual}"),
            Self::VersionMismatch {
                parent,
                expected,
                actual,
            } => write!(
                f,
                "stage versions {actual:?} do not match pipeline {parent} versions {expected:?}"
            ),
            Self::PipelineNotActive(id) => write!(f, "checking pipeline {id} is not active"),
            Self::StagesIncomplete(id) => {
                write!(
                    f,
                    "checking pipeline {id} does not have all stages succeeded"
                )
            }
            Self::CommitRejected(id) => write!(f, "commit gate rejected checking pipeline {id}"),
        }
    }
}

impl Error for CoordinatorError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Layer(err) => Some(err),
            _ => None,
        }
    }
}

impl From<LayerSubmitError> for CoordinatorError {
    fn from(err: LayerSubmitError) -> Self {
        Self::Layer(err)
    }
}

/// Receipt emitted only after all three checking stages succeed with matching
/// digests and the checking parent passes [`JobLayer::commit_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CommitReceipt {
    pub parent: JobId,
    pub session: SessionId,
    pub versions: Versions,
    pub digest: SnapshotDigest,
    pub execution_mode: ExecutionMode,
    pub presentation: PresentationKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct PipelineState {
    session: SessionId,
    versions: Versions,
    stages: [Option<JobId>; 3],
    next_stage: usize,
    committed: bool,
}

const fn expected_role_for_stage(stage: CheckStage) -> WorkerRole {
    match stage {
        CheckStage::Elaborate | CheckStage::Export => WorkerRole::Compile,
        CheckStage::Check => WorkerRole::Check,
    }
}

const fn stage_index(stage: CheckStage) -> usize {
    match stage {
        CheckStage::Elaborate => 0,
        CheckStage::Export => 1,
        CheckStage::Check => 2,
    }
}

/// Coordinator enforcing three-stage checking pipelines and role-separated
/// standalone compile/run submissions on top of [`JobLayer`].
#[derive(Debug)]
pub struct CheckingCoordinator<B: JobBackend, C: JobClock> {
    layer: JobLayer<B, C>,
    pipelines: BTreeMap<JobId, PipelineState>,
}

impl<B: JobBackend, C: JobClock> CheckingCoordinator<B, C> {
    /// Creates a new coordinator wrapping `backend` and `clock`.
    pub fn new(backend: B, clock: C) -> Self {
        Self {
            layer: JobLayer::new(backend, clock),
            pipelines: BTreeMap::new(),
        }
    }

    /// Opens a new logical session.
    pub fn open_session(&mut self) -> Result<SessionId, SubmitError> {
        self.layer.open_session()
    }

    /// Submits a three-stage checking parent (`Elaborate -> Export -> Check`)
    /// guarded by the atomic commit gate.
    pub fn submit_check_pipeline(
        &mut self,
        session: SessionId,
        versions: Versions,
        budget: JobBudget,
        snapshot_digest: SnapshotDigest,
    ) -> Result<JobId, CoordinatorError> {
        let parent = self.layer.submit_composite(
            JobSpec::check_parent(session, versions, CheckStage::ALL.len()),
            WorkerRole::Check,
            budget,
            snapshot_digest,
        )?;
        self.pipelines.insert(
            parent,
            PipelineState {
                session,
                versions,
                stages: [None; 3],
                next_stage: 0,
                committed: false,
            },
        );
        Ok(parent)
    }

    /// Submits the next stage of a checking pipeline. Rejects any out-of-order
    /// stage, mismatched role, mismatched versions, inactive parent, or
    /// uncompleted predecessor without creating a child job or invoking the
    /// backend.
    ///
    /// Because this coordinator is path-free and does not inspect host export
    /// records, the caller is responsible for passing the exported proof's
    /// digest as `snapshot_digest` when submitting [`CheckStage::Check`]; the
    /// backend then enforces equality between the check worker's sideband
    /// report digest and that request digest.
    pub fn submit_stage(
        &mut self,
        parent: JobId,
        stage: CheckStage,
        role: WorkerRoleConfig,
        versions: Versions,
        budget: JobBudget,
        snapshot_digest: SnapshotDigest,
    ) -> Result<JobId, CoordinatorError> {
        let state = self
            .pipelines
            .get(&parent)
            .ok_or(CoordinatorError::UnknownPipeline(parent))?;
        let expected_stage = CheckStage::ALL.get(state.next_stage).copied();
        if expected_stage != Some(stage) {
            return Err(CoordinatorError::StageOutOfOrder {
                expected: expected_stage,
                requested: stage,
            });
        }
        let expected_role = expected_role_for_stage(stage);
        if role.role() != expected_role {
            return Err(CoordinatorError::WrongStageRole {
                stage,
                expected: expected_role,
                actual: role.role(),
            });
        }
        if versions != state.versions {
            return Err(CoordinatorError::VersionMismatch {
                parent,
                expected: state.versions,
                actual: versions,
            });
        }
        if !matches!(
            self.layer.machine().phase(parent),
            Some(JobPhase::Queued | JobPhase::Running)
        ) {
            return Err(CoordinatorError::PipelineNotActive(parent));
        }
        if state.next_stage > 0 {
            let prev_stage = CheckStage::ALL[state.next_stage - 1];
            let prev_ok = state.stages[state.next_stage - 1]
                .and_then(|id| self.layer.terminal(id))
                .is_some_and(TerminalState::is_succeeded);
            if !prev_ok {
                return Err(CoordinatorError::PreviousStageNotSucceeded {
                    previous: prev_stage,
                    requested: stage,
                });
            }
        }
        let session = state.session;
        let child = self.layer.submit_single(
            JobSpec::single(session, versions).with_parent(parent),
            role,
            budget,
            snapshot_digest,
        )?;
        if let Some(state) = self.pipelines.get_mut(&parent) {
            state.stages[state.next_stage] = Some(child);
            state.next_stage += 1;
        }
        Ok(child)
    }

    /// Submits a standalone compile worker job.
    pub fn submit_compile(
        &mut self,
        session: SessionId,
        versions: Versions,
        config: CompileRoleConfig,
        budget: JobBudget,
        snapshot_digest: SnapshotDigest,
    ) -> Result<JobId, CoordinatorError> {
        self.submit_compile_stages(session, versions, 1, config, budget, snapshot_digest)
    }

    /// Submits a standalone single or multi-stage compile worker job.
    pub fn submit_compile_stages(
        &mut self,
        session: SessionId,
        versions: Versions,
        stages: u32,
        config: CompileRoleConfig,
        budget: JobBudget,
        snapshot_digest: SnapshotDigest,
    ) -> Result<JobId, CoordinatorError> {
        let id = self.layer.submit_single(
            JobSpec::multi_stage(session, versions, stages),
            WorkerRoleConfig::Compile(config),
            budget,
            snapshot_digest,
        )?;
        Ok(id)
    }

    /// Submits a standalone run worker job.
    pub fn submit_run(
        &mut self,
        session: SessionId,
        versions: Versions,
        budget: JobBudget,
        snapshot_digest: SnapshotDigest,
    ) -> Result<JobId, CoordinatorError> {
        let id = self.layer.submit_single(
            JobSpec::single(session, versions),
            WorkerRoleConfig::Run(RunRoleConfig::new()),
            budget,
            snapshot_digest,
        )?;
        Ok(id)
    }

    /// Attempts atomic commit of a checking pipeline after all three stages
    /// succeed.
    ///
    /// Because this coordinator is path-free and does not inspect host export
    /// records, the caller binds the exported proof's digest onto
    /// [`CheckStage::Check`] at submission time; the backend verifies that the
    /// check worker's sideband report matches that request digest, and this
    /// method reads the committed digest from the check child's recorded
    /// metadata.
    pub fn try_commit(&mut self, parent: JobId) -> Result<CommitReceipt, CoordinatorError> {
        let state = self
            .pipelines
            .get(&parent)
            .ok_or(CoordinatorError::UnknownPipeline(parent))?;
        if state.committed {
            return Err(CoordinatorError::CommitRejected(parent));
        }
        let all_succeeded = state.stages.iter().all(|slot| {
            slot.and_then(|id| self.layer.terminal(id))
                .is_some_and(TerminalState::is_succeeded)
        });
        if !all_succeeded {
            return Err(CoordinatorError::StagesIncomplete(parent));
        }
        let check_child = state.stages[stage_index(CheckStage::Check)]
            .ok_or(CoordinatorError::StagesIncomplete(parent))?;
        let digest = self
            .layer
            .metadata(check_child)
            .ok_or(CoordinatorError::StagesIncomplete(parent))?
            .snapshot_digest();
        let session = state.session;
        let versions = state.versions;
        let outcome = self.layer.commit_gate(parent);
        if outcome != EventOutcome::Applied
            || !self
                .layer
                .terminal(parent)
                .is_some_and(TerminalState::is_check_committed)
        {
            return Err(CoordinatorError::CommitRejected(parent));
        }
        if let Some(state) = self.pipelines.get_mut(&parent) {
            state.committed = true;
        }
        Ok(CommitReceipt {
            parent,
            session,
            versions,
            digest,
            execution_mode: self.layer.backend().execution_mode(),
            presentation: PresentationKind::CheckCompleted,
        })
    }

    /// Returns the presentation category for a terminal job, keeping compile,
    /// run, and check completion and semantic-error categories strictly
    /// separate from infrastructure failures.
    ///
    /// For a checking pipeline parent that completed with a semantic error,
    /// delegates to the first non-succeeded child stage so compile failures
    /// never present as run or check outcomes.
    pub fn presentation_for(&self, job: JobId) -> Option<PresentationKind> {
        let terminal = self.layer.terminal(job)?;
        if let Some(state) = self.pipelines.get(&job) {
            return Some(match terminal {
                TerminalState::Completed(CompletedOutcome::Succeeded(_)) => {
                    PresentationKind::CheckCompleted
                }
                TerminalState::Completed(CompletedOutcome::SemanticError(_)) => {
                    if let Some(&cid) =
                        state.stages.iter().flatten().find(|&&cid| {
                            self.layer.terminal(cid).is_some_and(|t| !t.is_succeeded())
                        })
                        && let Some(kind) = self.presentation_for(cid)
                    {
                        return Some(kind);
                    }
                    PresentationKind::Failed
                }
                TerminalState::Completed(CompletedOutcome::NeedsExecRight) => {
                    PresentationKind::NeedsExecRight
                }
                TerminalState::Failed(_) => PresentationKind::Failed,
                TerminalState::Cancelled(_) => PresentationKind::Cancelled,
                TerminalState::ResourceExhausted(_) => PresentationKind::ResourceExhausted,
            });
        }
        let role = self.layer.metadata(job)?.manifest().role();
        Some(match terminal {
            TerminalState::Completed(CompletedOutcome::Succeeded(_)) => match role {
                WorkerRole::Compile => PresentationKind::CompileCompleted,
                WorkerRole::Run => PresentationKind::RunCompleted,
                WorkerRole::Check => PresentationKind::CheckCompleted,
            },
            TerminalState::Completed(CompletedOutcome::SemanticError(err)) => match (role, err) {
                (
                    WorkerRole::Compile,
                    SemanticError::ElaborationError | SemanticError::NonZeroExit(_),
                ) => PresentationKind::CompileError,
                (WorkerRole::Run, SemanticError::NonZeroExit(_)) => {
                    PresentationKind::RunNonZeroExit
                }
                (WorkerRole::Check, SemanticError::CheckerRejected) => {
                    PresentationKind::CheckRejected
                }
                _ => PresentationKind::Failed,
            },
            TerminalState::Completed(CompletedOutcome::NeedsExecRight) => {
                PresentationKind::NeedsExecRight
            }
            TerminalState::Failed(_) => PresentationKind::Failed,
            TerminalState::Cancelled(_) => PresentationKind::Cancelled,
            TerminalState::ResourceExhausted(_) => PresentationKind::ResourceExhausted,
        })
    }

    /// Returns the child job identifier for `stage` in checking pipeline `parent`.
    pub fn stage_job(&self, parent: JobId, stage: CheckStage) -> Option<JobId> {
        self.pipelines
            .get(&parent)
            .and_then(|s| s.stages[stage_index(stage)])
    }

    /// Returns `true` if checking pipeline `parent` has committed via [`Self::try_commit`].
    pub fn is_committed(&self, parent: JobId) -> bool {
        self.pipelines.get(&parent).is_some_and(|s| s.committed)
    }

    /// Requests cancellation of `id`.
    pub fn cancel(&mut self, id: JobId, reason: CancelReason) -> CancelAck {
        self.layer.cancel(id, reason)
    }

    /// Evaluates due time and grace deadlines.
    pub fn tick_clock(&mut self) {
        self.layer.tick_clock();
    }

    /// Drains all queued backend events.
    pub fn poll_backend(&mut self) -> usize {
        self.layer.poll_backend()
    }

    /// Waits for one backend event.
    pub fn wait_one_event(&mut self) -> bool {
        self.layer.wait_one_event()
    }

    /// Cancels active jobs, shuts down the backend, and returns any non-terminal jobs.
    pub fn shutdown(&mut self) -> Vec<JobId> {
        self.layer.shutdown()
    }

    /// Returns the terminal state of `id`, if reached.
    pub fn terminal(&self, id: JobId) -> Option<TerminalState> {
        self.layer.terminal(id)
    }

    /// Takes the terminal state of `id` at most once.
    pub fn take_terminal(&mut self, id: JobId) -> Option<TerminalState> {
        self.layer.take_terminal(id)
    }

    /// Returns the ordered list of jobs whose check conclusions were committed.
    pub fn committed_conclusions(&self) -> &[JobId] {
        self.layer.committed_conclusions()
    }

    /// Returns the recorded [`JobMetadata`] for `id`, if present.
    pub fn metadata(&self, id: JobId) -> Option<&JobMetadata> {
        self.layer.metadata(id)
    }

    /// Returns a shared reference to the underlying [`JobLayer`].
    pub fn layer(&self) -> &JobLayer<B, C> {
        &self.layer
    }

    /// Returns a shared reference to the backend.
    pub fn backend(&self) -> &B {
        self.layer.backend()
    }

    /// Returns a mutable reference to the backend.
    pub fn backend_mut(&mut self) -> &mut B {
        self.layer.backend_mut()
    }

    /// Returns a shared reference to the clock.
    pub fn clock(&self) -> &C {
        self.layer.clock()
    }

    /// Returns a mutable reference to the clock.
    pub fn clock_mut(&mut self) -> &mut C {
        self.layer.clock_mut()
    }
}

impl<B: JobBackend, C: JobClock> SessionPort for CheckingCoordinator<B, C> {
    fn cancel_session(&mut self, session: SessionId) -> CancelCount {
        self.layer.cancel_session(session)
    }

    fn advance_versions(&mut self, session: SessionId, newer: Versions) -> CancelCount {
        self.layer.advance_versions(session, newer)
    }
}
