//! Helpers for parent-child composite trees and checking pipelines built on
//! [`JobMachine`].

#![forbid(unsafe_code)]

use crate::machine::JobMachine;
use crate::types::{
    Effect, EventOutcome, JobId, JobPhase, JobSpec, SessionId, SubmitError, TerminalState, Versions,
};

/// Stages of a checking parent job before its atomic commit gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CheckStage {
    /// Elaborate source and produce diagnostics and goals.
    Elaborate,
    /// Export the elaborated proof term.
    Export,
    /// Independently check the sealed export.
    Check,
}

impl CheckStage {
    /// All stages in sequential execution order.
    pub const ALL: [Self; 3] = [Self::Elaborate, Self::Export, Self::Check];

    const fn index(self) -> usize {
        match self {
            Self::Elaborate => 0,
            Self::Export => 1,
            Self::Check => 2,
        }
    }
}

/// Handle coordinating a three-stage checking parent (`Elaborate -> Export ->
/// Check -> CommitGate`) inside a [`JobMachine`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckPipeline {
    parent: JobId,
    session: SessionId,
    versions: Versions,
    stages: [Option<JobId>; 3],
    next_stage: usize,
}

impl CheckPipeline {
    /// Submits a checking parent expecting the three checking stages and
    /// guarded by the atomic commit gate.
    pub fn submit(
        machine: &mut JobMachine,
        session: SessionId,
        versions: Versions,
    ) -> Result<Self, SubmitError> {
        let (parent, _) = machine.submit(JobSpec::check_parent(
            session,
            versions,
            CheckStage::ALL.len(),
        ))?;
        Ok(Self {
            parent,
            session,
            versions,
            stages: [None; 3],
            next_stage: 0,
        })
    }

    /// Returns the checking parent's identifier.
    pub const fn parent(&self) -> JobId {
        self.parent
    }

    /// Returns the child job identifier for `stage`, if it has been spawned.
    pub const fn stage_job(&self, stage: CheckStage) -> Option<JobId> {
        self.stages[stage.index()]
    }

    /// Spawns the next stage child if the parent is still active, the previous
    /// stage (if any) has terminated with a succeeded outcome, and stages
    /// remain.
    ///
    /// Returns `Ok(None)` when all stages have already been spawned, when the
    /// previous stage has not yet succeeded, or when the parent has halted,
    /// entered cancellation, awaited commit, or terminated.
    pub fn spawn_next_stage(
        &mut self,
        machine: &mut JobMachine,
    ) -> Result<Option<(CheckStage, JobId, Vec<Effect>)>, SubmitError> {
        if self.next_stage >= CheckStage::ALL.len() {
            return Ok(None);
        }
        if !matches!(
            machine.phase(self.parent),
            Some(JobPhase::Queued | JobPhase::Running)
        ) {
            return Ok(None);
        }
        if self.next_stage > 0 {
            let prev_succeeded = self.stages[self.next_stage - 1]
                .and_then(|prev_id| machine.terminal(prev_id))
                .is_some_and(TerminalState::is_succeeded);
            if !prev_succeeded {
                return Ok(None);
            }
        }
        let stage = CheckStage::ALL[self.next_stage];
        let spec = JobSpec::single(self.session, self.versions).with_parent(self.parent);
        let (child_id, effects) = machine.submit(spec)?;
        self.stages[self.next_stage] = Some(child_id);
        self.next_stage += 1;
        Ok(Some((stage, child_id, effects)))
    }

    /// Attempts the atomic commit gate on the checking parent.
    pub fn commit_gate(&self, machine: &mut JobMachine) -> (EventOutcome, Vec<Effect>) {
        machine.commit_gate(self.parent)
    }
}

/// Returns the tree depth of `job` (`0` for a root job, `1` for a direct child,
/// and so on), or `None` if `job` does not exist in `machine`.
pub fn depth(machine: &JobMachine, job: JobId) -> Option<usize> {
    machine.phase(job)?;
    let mut current = job;
    let mut level = 0usize;
    while let Some(parent) = machine.parent(current) {
        level += 1;
        current = parent;
    }
    Some(level)
}

/// Returns `true` if `candidate` is a strict descendant of `ancestor` in
/// `machine`.
pub fn is_descendant_of(machine: &JobMachine, ancestor: JobId, candidate: JobId) -> bool {
    let mut current = candidate;
    while let Some(parent) = machine.parent(current) {
        if parent == ancestor {
            return true;
        }
        current = parent;
    }
    false
}
