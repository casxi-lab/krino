//! Pure deterministic job state machine managing sessions, single jobs, and
//! arbitrary-depth parent-child job trees.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};

use crate::transition::{self, CompositeChildInput, SingleStageProgress};
use crate::types::{
    CancelAck, CancelCount, CancelReason, CompletedOutcome, Effect, EventOutcome, JobId, JobKind,
    JobPhase, JobSpec, SessionId, SingleEvent, SubmitError, TerminalState, Versions,
};

#[derive(Clone, Debug, PartialEq, Eq)]
struct JobRecord {
    session: SessionId,
    versions: Versions,
    kind: JobKind,
    parent: Option<JobId>,
    children: Vec<JobId>,
    phase: JobPhase,
    completed_stages: u32,
    first_non_succeeded: Option<CompletedOutcome>,
    first_halt: Option<TerminalState>,
    any_child_forced: bool,
    taken: bool,
    late_dropped: u64,
    submit_effects: u64,
    terminal_seq: Option<u64>,
    cancel_accepted: bool,
}

/// Deterministic, side-effect-free job state machine.
///
/// The machine performs no operating system, thread, clock, filesystem, or I/O
/// operations. Callers feed pure events and execute the returned [`Effect`]
/// values in an outer runner or test harness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JobMachine {
    next_session: Option<u64>,
    next_job: Option<u64>,
    terminal_clock: u64,
    jobs: BTreeMap<JobId, JobRecord>,
}

impl Default for JobMachine {
    fn default() -> Self {
        Self::new()
    }
}

impl JobMachine {
    /// Creates an empty machine with identifiers starting at 1.
    pub const fn new() -> Self {
        Self {
            next_session: Some(1),
            next_job: Some(1),
            terminal_clock: 0,
            jobs: BTreeMap::new(),
        }
    }

    /// Opens a new logical session.
    pub fn open_session(&mut self) -> Result<SessionId, SubmitError> {
        let raw = self.next_session.ok_or(SubmitError::IdExhausted)?;
        let id = SessionId::new(raw).ok_or(SubmitError::IdExhausted)?;
        self.next_session = raw.checked_add(1);
        Ok(id)
    }

    /// Submits a single or composite job, optionally attached to a composite
    /// parent.
    pub fn submit(&mut self, spec: JobSpec) -> Result<(JobId, Vec<Effect>), SubmitError> {
        match spec.kind {
            JobKind::Single { stages: 0 } => return Err(SubmitError::ZeroStages),
            JobKind::Composite {
                expected_children: 0,
                ..
            } => return Err(SubmitError::ZeroExpectedChildren),
            JobKind::Single { .. } | JobKind::Composite { .. } => {}
        }

        if let Some(parent_id) = spec.parent {
            let parent = self
                .jobs
                .get(&parent_id)
                .ok_or(SubmitError::UnknownParent(parent_id))?;
            let JobKind::Composite {
                expected_children, ..
            } = parent.kind
            else {
                return Err(SubmitError::NotComposite(parent_id));
            };
            if parent.session != spec.session {
                return Err(SubmitError::SessionMismatch {
                    parent_session: parent.session,
                    child_session: spec.session,
                });
            }
            if !matches!(parent.phase, JobPhase::Queued | JobPhase::Running) {
                return Err(SubmitError::ParentNotActive(parent_id));
            }
            if parent.children.len() >= expected_children {
                return Err(SubmitError::ChildLimitReached(parent_id));
            }
        }

        let raw = self.next_job.ok_or(SubmitError::IdExhausted)?;
        let id = JobId::new(raw).ok_or(SubmitError::IdExhausted)?;
        self.next_job = raw.checked_add(1);

        if let Some(parent_id) = spec.parent
            && let Some(parent) = self.jobs.get_mut(&parent_id)
        {
            parent.phase = transition::apply_composite_child_spawned(parent.phase);
            parent.children.push(id);
        }

        self.jobs.insert(
            id,
            JobRecord {
                session: spec.session,
                versions: spec.versions,
                kind: spec.kind,
                parent: spec.parent,
                children: Vec::new(),
                phase: JobPhase::Queued,
                completed_stages: 0,
                first_non_succeeded: None,
                first_halt: None,
                any_child_forced: false,
                taken: false,
                late_dropped: 0,
                submit_effects: 0,
                terminal_seq: None,
                cancel_accepted: false,
            },
        );

        let effects = match spec.kind {
            JobKind::Single { .. } => vec![Effect::StartWorker(id)],
            JobKind::Composite { .. } => Vec::new(),
        };
        self.record_submit_effects(&effects);

        Ok((id, effects))
    }

    /// Applies a single-job or composite-level event to `id`.
    pub fn apply_event(&mut self, id: JobId, event: SingleEvent) -> (EventOutcome, Vec<Effect>) {
        let Some(record) = self.jobs.get(&id) else {
            return (EventOutcome::Drop, Vec::new());
        };
        let was_terminal = record.phase.is_terminal();
        let kind = record.kind;
        let phase = record.phase;
        let completed_stages = record.completed_stages;
        let first_non_succeeded = record.first_non_succeeded;
        let any_child_forced = record.any_child_forced;
        let non_terminal_children = match kind {
            JobKind::Composite { .. } => self.non_terminal_children(id),
            JobKind::Single { .. } => Vec::new(),
        };

        let trans = match kind {
            JobKind::Single { stages } => transition::apply_single_event(
                id,
                phase,
                SingleStageProgress {
                    expected_stages: stages,
                    completed_stages,
                    first_non_succeeded,
                },
                event,
            ),
            JobKind::Composite { .. } => transition::apply_composite_event(
                id,
                phase,
                event,
                &non_terminal_children,
                any_child_forced,
            ),
        };

        let mut effects = trans.effects;
        let mut entered_terminal = None;
        let mut parent_to_notify = None;

        if let Some(record) = self.jobs.get_mut(&id) {
            record.phase = trans.next_phase;
            record.completed_stages = trans.next_completed_stages;
            record.first_non_succeeded = trans.next_first_non_succeeded;
            if trans.increment_late_dropped {
                record.late_dropped = record.late_dropped.saturating_add(1);
            }
            if !was_terminal && let Some(terminal) = trans.next_phase.terminal() {
                self.terminal_clock = self.terminal_clock.saturating_add(1);
                record.terminal_seq = Some(self.terminal_clock);
                entered_terminal = Some(terminal);
                parent_to_notify = record.parent;
            }
        }

        if let (Some(parent_id), Some(child_terminal)) = (parent_to_notify, entered_terminal) {
            effects.extend(self.propagate_child_terminal(parent_id, child_terminal));
        }

        self.record_submit_effects(&effects);
        (trans.outcome, effects)
    }

    /// Requests cancellation of `id` with `reason`.
    pub fn cancel(&mut self, id: JobId, reason: CancelReason) -> (CancelAck, Vec<Effect>) {
        let Some(record) = self.jobs.get(&id) else {
            return (CancelAck::Unknown, Vec::new());
        };
        let was_terminal = record.phase.is_terminal();
        let kind = record.kind;
        let phase = record.phase;
        let any_child_forced = record.any_child_forced;
        let non_terminal_children = match kind {
            JobKind::Composite { .. } => self.non_terminal_children(id),
            JobKind::Single { .. } => Vec::new(),
        };

        let trans = match kind {
            JobKind::Single { .. } => transition::apply_single_cancel(id, phase, reason),
            JobKind::Composite { .. } => transition::apply_composite_cancel(
                id,
                phase,
                reason,
                &non_terminal_children,
                any_child_forced,
            ),
        };

        let mut effects = trans.effects;
        let mut entered_terminal = None;
        let mut parent_to_notify = None;

        if let Some(record) = self.jobs.get_mut(&id) {
            record.phase = trans.next_phase;
            if matches!(trans.ack, CancelAck::Cancelled | CancelAck::Requested) {
                record.cancel_accepted = true;
            }
            if !was_terminal && let Some(terminal) = trans.next_phase.terminal() {
                self.terminal_clock = self.terminal_clock.saturating_add(1);
                record.terminal_seq = Some(self.terminal_clock);
                entered_terminal = Some(terminal);
                parent_to_notify = record.parent;
            }
        }

        if let (Some(parent_id), Some(child_terminal)) = (parent_to_notify, entered_terminal) {
            effects.extend(self.propagate_child_terminal(parent_id, child_terminal));
        }

        self.record_submit_effects(&effects);
        (trans.ack, effects)
    }

    /// Supersedes `id` because a newer source, environment, or settings version
    /// replaced it.
    pub fn supersede(&mut self, id: JobId) -> (CancelAck, Vec<Effect>) {
        self.cancel(id, CancelReason::Superseded)
    }

    /// Advances the versions of `session` to `newer`, superseding every
    /// non-terminal job in `session` whose bound versions are older.
    pub fn advance_versions(
        &mut self,
        session: SessionId,
        newer: Versions,
    ) -> (CancelCount, Vec<Effect>) {
        let targets: Vec<JobId> = self
            .jobs
            .iter()
            .filter(|(_, record)| {
                record.session == session && record.versions.is_superseded_by(newer)
            })
            .map(|(&id, _)| id)
            .collect();
        self.cancel_batch(&targets, CancelReason::Superseded)
    }

    /// Cancels every non-terminal job in `session` with
    /// [`CancelReason::SessionClosed`].
    ///
    /// Jobs already in `Stopping(Cancel)` or `Terminal`, as well as jobs
    /// belonging to other sessions, remain unchanged.
    pub fn cancel_session(&mut self, session: SessionId) -> (CancelCount, Vec<Effect>) {
        let targets: Vec<JobId> = self
            .jobs
            .iter()
            .filter(|(_, record)| record.session == session)
            .map(|(&id, _)| id)
            .collect();
        self.cancel_batch(&targets, CancelReason::SessionClosed)
    }

    /// Executes the atomic check-conclusion commit gate on `id`.
    pub fn commit_gate(&mut self, id: JobId) -> (EventOutcome, Vec<Effect>) {
        let Some(record) = self.jobs.get(&id) else {
            return (EventOutcome::Drop, Vec::new());
        };
        let was_terminal = record.phase.is_terminal();
        let has_commit_gate = matches!(
            record.kind,
            JobKind::Composite {
                has_commit_gate: true,
                ..
            }
        );
        let trans = transition::apply_commit_gate(id, record.phase, has_commit_gate);

        let mut effects = trans.effects;
        let mut entered_terminal = None;
        let mut parent_to_notify = None;

        if let Some(record) = self.jobs.get_mut(&id) {
            record.phase = trans.next_phase;
            if trans.increment_late_dropped {
                record.late_dropped = record.late_dropped.saturating_add(1);
            }
            if !was_terminal && let Some(terminal) = trans.next_phase.terminal() {
                self.terminal_clock = self.terminal_clock.saturating_add(1);
                record.terminal_seq = Some(self.terminal_clock);
                entered_terminal = Some(terminal);
                parent_to_notify = record.parent;
            }
        }

        if let (Some(parent_id), Some(child_terminal)) = (parent_to_notify, entered_terminal) {
            effects.extend(self.propagate_child_terminal(parent_id, child_terminal));
        }

        self.record_submit_effects(&effects);
        (trans.outcome, effects)
    }

    /// Delivers tree-propagation effects ([`Effect::CancelChild`] and
    /// [`Effect::ForceKillChild`]) in `effects` through [`Self::cancel`] and
    /// [`Self::apply_event`], continuing down arbitrarily deep composite trees
    /// and returning all resulting non-tree effects.
    pub fn dispatch_tree_effects(&mut self, effects: &[Effect]) -> Vec<Effect> {
        let mut queue: VecDeque<Effect> = effects.iter().copied().collect();
        let mut forwarded = Vec::new();
        while let Some(effect) = queue.pop_front() {
            match effect {
                Effect::CancelChild { child, reason, .. } => {
                    let (_, more) = self.cancel(child, reason);
                    queue.extend(more);
                }
                Effect::ForceKillChild { child, .. } => match self.phase(child) {
                    Some(JobPhase::Queued | JobPhase::AwaitingCommitGate) => {
                        let (_, more) = self.cancel(child, CancelReason::ParentCancelled);
                        queue.extend(more);
                    }
                    Some(JobPhase::Running) => {
                        let (_, more) = self.cancel(child, CancelReason::ParentCancelled);
                        queue.extend(more);
                        if matches!(
                            self.phase(child),
                            Some(JobPhase::Stopping {
                                grace_expired: false,
                                ..
                            })
                        ) {
                            let (_, more2) = self.apply_event(child, SingleEvent::GraceExpired);
                            queue.extend(more2);
                        }
                    }
                    Some(JobPhase::Stopping {
                        grace_expired: false,
                        ..
                    }) => {
                        let (_, more) = self.apply_event(child, SingleEvent::GraceExpired);
                        queue.extend(more);
                    }
                    Some(
                        JobPhase::Stopping {
                            grace_expired: true,
                            ..
                        }
                        | JobPhase::Terminal(_),
                    )
                    | None => {}
                },
                other => forwarded.push(other),
            }
        }
        forwarded
    }

    /// Delivers tree-cancellation and escalation effects in `effects`,
    /// delegating to [`Self::dispatch_tree_effects`].
    pub fn dispatch_cancel_effects(&mut self, effects: &[Effect]) -> Vec<Effect> {
        self.dispatch_tree_effects(effects)
    }

    /// Takes the terminal state of `id` at most once.
    pub fn take_terminal(&mut self, id: JobId) -> Option<TerminalState> {
        let record = self.jobs.get_mut(&id)?;
        if record.taken {
            return None;
        }
        let terminal = record.phase.terminal()?;
        record.taken = true;
        Some(terminal)
    }

    /// Current lifecycle phase of `id`.
    pub fn phase(&self, id: JobId) -> Option<JobPhase> {
        self.jobs.get(&id).map(|r| r.phase)
    }

    /// Terminal state of `id`, if it has reached one.
    pub fn terminal(&self, id: JobId) -> Option<TerminalState> {
        self.jobs.get(&id).and_then(|r| r.phase.terminal())
    }

    /// Returns `true` if `id` exists and is in an absorbing terminal state.
    pub fn is_terminal(&self, id: JobId) -> bool {
        self.jobs.get(&id).is_some_and(|r| r.phase.is_terminal())
    }

    /// Returns `true` if `id` ever accepted a cancel or supersede request.
    pub fn cancel_accepted(&self, id: JobId) -> Option<bool> {
        self.jobs.get(&id).map(|r| r.cancel_accepted)
    }

    /// Number of post-terminal events dropped for `id`.
    pub fn late_dropped(&self, id: JobId) -> Option<u64> {
        self.jobs.get(&id).map(|r| r.late_dropped)
    }

    /// Number of check conclusions submitted by `id` (at most 1).
    pub fn submit_effects(&self, id: JobId) -> Option<u64> {
        self.jobs.get(&id).map(|r| r.submit_effects)
    }

    /// Total number of check conclusions submitted across all jobs.
    pub fn total_submit_effects(&self) -> u64 {
        self.jobs.values().map(|r| r.submit_effects).sum()
    }

    /// Logical monotonic sequence number assigned when `id` entered its
    /// terminal state.
    pub fn terminal_seq(&self, id: JobId) -> Option<u64> {
        self.jobs.get(&id).and_then(|r| r.terminal_seq)
    }

    /// Direct children created under `id`.
    pub fn children(&self, id: JobId) -> Option<&[JobId]> {
        self.jobs.get(&id).map(|r| r.children.as_slice())
    }

    /// Parent of `id`, if any.
    pub fn parent(&self, id: JobId) -> Option<JobId> {
        self.jobs.get(&id).and_then(|r| r.parent)
    }

    /// Version triple bound to `id`.
    pub fn versions(&self, id: JobId) -> Option<Versions> {
        self.jobs.get(&id).map(|r| r.versions)
    }

    /// Session owning `id`.
    pub fn session(&self, id: JobId) -> Option<SessionId> {
        self.jobs.get(&id).map(|r| r.session)
    }

    /// Number of intermediate stages completed on a single job.
    pub fn completed_stages(&self, id: JobId) -> Option<u32> {
        self.jobs.get(&id).map(|r| r.completed_stages)
    }

    /// All job identifiers registered in the machine in ascending order.
    pub fn job_ids(&self) -> Vec<JobId> {
        self.jobs.keys().copied().collect()
    }

    fn record_submit_effects(&mut self, effects: &[Effect]) {
        for effect in effects {
            if let Effect::SubmitCheckConclusion(job_id) = *effect
                && let Some(record) = self.jobs.get_mut(&job_id)
            {
                record.submit_effects = record.submit_effects.saturating_add(1);
            }
        }
    }

    fn cancel_batch(
        &mut self,
        targets: &[JobId],
        reason: CancelReason,
    ) -> (CancelCount, Vec<Effect>) {
        let mut count = CancelCount::default();
        let mut effects = Vec::new();
        for &id in targets {
            let (ack, more) = self.cancel(id, reason);
            match ack {
                CancelAck::Cancelled => count.queued += 1,
                CancelAck::Requested => count.requested += 1,
                CancelAck::AlreadyRequested | CancelAck::AlreadyTerminal | CancelAck::Unknown => {}
            }
            effects.extend(more);
        }
        (count, effects)
    }

    fn non_terminal_children(&self, parent: JobId) -> Vec<JobId> {
        let Some(record) = self.jobs.get(&parent) else {
            return Vec::new();
        };
        record
            .children
            .iter()
            .copied()
            .filter(|&child| {
                self.jobs
                    .get(&child)
                    .is_some_and(|c| !c.phase.is_terminal())
            })
            .collect()
    }

    fn propagate_child_terminal(
        &mut self,
        initial_parent: JobId,
        initial_terminal: TerminalState,
    ) -> Vec<Effect> {
        let mut effects = Vec::new();
        let mut pending = Some((initial_parent, initial_terminal));

        while let Some((parent_id, child_terminal)) = pending.take() {
            let Some(parent) = self.jobs.get(&parent_id) else {
                break;
            };
            let JobKind::Composite {
                expected_children,
                has_commit_gate,
            } = parent.kind
            else {
                break;
            };
            let was_terminal = parent.phase.is_terminal();
            let phase = parent.phase;
            let created_children = parent.children.len();
            let first_halt = parent.first_halt;
            let any_child_forced = parent.any_child_forced;
            let non_terminal_siblings = self.non_terminal_children(parent_id);

            let trans = transition::apply_composite_child_terminal(CompositeChildInput {
                parent: parent_id,
                phase,
                has_commit_gate,
                expected_children,
                created_children,
                remaining_active_children: non_terminal_siblings.len(),
                first_halt,
                any_child_forced,
                non_terminal_siblings: &non_terminal_siblings,
                child_terminal,
            });

            effects.extend(trans.effects);

            if let Some(parent) = self.jobs.get_mut(&parent_id) {
                parent.phase = trans.next_phase;
                parent.first_halt = trans.next_first_halt;
                parent.any_child_forced = trans.next_any_child_forced;
                if trans.increment_late_dropped {
                    parent.late_dropped = parent.late_dropped.saturating_add(1);
                }
                if !was_terminal && let Some(parent_terminal) = trans.next_phase.terminal() {
                    self.terminal_clock = self.terminal_clock.saturating_add(1);
                    parent.terminal_seq = Some(self.terminal_clock);
                    if let Some(grandparent) = parent.parent {
                        pending = Some((grandparent, parent_terminal));
                    }
                }
            }
        }

        effects
    }
}
