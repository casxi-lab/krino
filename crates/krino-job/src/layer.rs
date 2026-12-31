//! Coordinator layer binding [`JobMachine`] to backend-independent [`JobBackend`]
//! and [`JobClock`] ports.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fmt;

use crate::machine::JobMachine;
use crate::port::{
    BackendEvent, BackendJobRequest, BudgetError, JobBackend, JobBudget, JobClock, SessionPort,
    SnapshotDigest,
};
use crate::role::{
    ExecRight, RoleDeclarationError, RoleManifest, WorkerRole, WorkerRoleConfig,
    parse_role_declaration,
};
use crate::types::{
    BudgetKind, CancelAck, CancelCount, CancelReason, CompletedOutcome, Effect, EventOutcome,
    FailureReason, FinishReport, JobId, JobKind, JobPhase, JobSpec, SessionId, SingleEvent,
    SubmitError, TerminalState, Versions,
};

/// Unforgeable recorded role manifest, budget, snapshot digest, and submission
/// timestamp for a job managed by [`JobLayer`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JobMetadata {
    manifest: RoleManifest,
    budget: JobBudget,
    snapshot_digest: SnapshotDigest,
    submitted_at_ns: u64,
}

impl JobMetadata {
    /// Returns the validated role manifest including backend execution mode.
    pub const fn manifest(&self) -> RoleManifest {
        self.manifest
    }

    /// Returns the validated resource budget.
    pub const fn budget(&self) -> JobBudget {
        self.budget
    }

    /// Returns the input snapshot digest bound at submission.
    pub const fn snapshot_digest(&self) -> SnapshotDigest {
        self.snapshot_digest
    }

    /// Returns the logical timestamp in nanoseconds when the job was submitted.
    pub const fn submitted_at_ns(&self) -> u64 {
        self.submitted_at_ns
    }
}

/// Error returned when submitting a job through [`JobLayer`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LayerSubmitError {
    /// Rejection from the underlying [`JobMachine`].
    Machine(SubmitError),
    /// Rejection from [`JobBudget::validate`].
    Budget(BudgetError),
    /// Rejection from external role declaration parsing or validation.
    Role(RoleDeclarationError),
    /// Job specification structural kind did not match the submission method.
    WrongJobKind {
        /// Expected structural kind (`"single"` or `"composite"`).
        expected: &'static str,
    },
    /// Exhausting a checking parent's child slots without any direct leaf
    /// [`WorkerRole::Check`] child.
    MissingCheckChild(JobId),
    /// Direct [`WorkerRole::Check`] child bound different versions than its
    /// checking parent.
    VersionMismatch {
        /// Checking parent job identifier.
        parent: JobId,
        /// Versions bound to the checking parent.
        parent_versions: Versions,
        /// Versions supplied for the child job.
        child_versions: Versions,
    },
    /// Submission attempted after [`JobLayer::shutdown`] was called.
    LayerShutdown,
}

impl fmt::Display for LayerSubmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Machine(err) => write!(f, "{err}"),
            Self::Budget(err) => write!(f, "{err}"),
            Self::Role(err) => write!(f, "{err}"),
            Self::WrongJobKind { expected } => write!(f, "expected a {expected} job specification"),
            Self::MissingCheckChild(parent) => {
                write!(
                    f,
                    "checking parent job {parent} requires at least one leaf check child"
                )
            }
            Self::VersionMismatch {
                parent,
                parent_versions,
                child_versions,
            } => write!(
                f,
                "check child versions {child_versions:?} do not match checking parent {parent} versions {parent_versions:?}"
            ),
            Self::LayerShutdown => f.write_str("job layer has been shut down"),
        }
    }
}

impl Error for LayerSubmitError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Machine(err) => Some(err),
            Self::Budget(err) => Some(err),
            Self::Role(err) => Some(err),
            Self::WrongJobKind { .. }
            | Self::MissingCheckChild(_)
            | Self::VersionMismatch { .. }
            | Self::LayerShutdown => None,
        }
    }
}

impl From<SubmitError> for LayerSubmitError {
    fn from(err: SubmitError) -> Self {
        Self::Machine(err)
    }
}

impl From<BudgetError> for LayerSubmitError {
    fn from(err: BudgetError) -> Self {
        Self::Budget(err)
    }
}

impl From<RoleDeclarationError> for LayerSubmitError {
    fn from(err: RoleDeclarationError) -> Self {
        Self::Role(err)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct CheckingParentState {
    expected_children: usize,
    check_children: Vec<JobId>,
}

/// Coordinator pairing [`JobMachine`] with a [`JobBackend`] and [`JobClock`].
#[derive(Debug)]
pub struct JobLayer<B: JobBackend, C: JobClock> {
    machine: JobMachine,
    backend: B,
    clock: C,
    metadata: BTreeMap<JobId, JobMetadata>,
    time_deadlines: BTreeMap<JobId, u64>,
    grace_deadlines: BTreeMap<JobId, u64>,
    checking_parents: BTreeMap<JobId, CheckingParentState>,
    committed_conclusions: Vec<JobId>,
    shutdown: bool,
}

impl<B: JobBackend, C: JobClock> JobLayer<B, C> {
    /// Creates a new coordinator layer wrapping `backend` and `clock`.
    pub fn new(backend: B, clock: C) -> Self {
        Self {
            machine: JobMachine::new(),
            backend,
            clock,
            metadata: BTreeMap::new(),
            time_deadlines: BTreeMap::new(),
            grace_deadlines: BTreeMap::new(),
            checking_parents: BTreeMap::new(),
            committed_conclusions: Vec::new(),
            shutdown: false,
        }
    }

    /// Opens a new logical session in the underlying [`JobMachine`].
    pub fn open_session(&mut self) -> Result<SessionId, SubmitError> {
        self.machine.open_session()
    }

    /// Submits a single leaf job, short-circuiting static `NeedsExecRight`
    /// requirements without invoking [`JobBackend::submit`].
    pub fn submit_single(
        &mut self,
        spec: JobSpec,
        role: WorkerRoleConfig,
        budget: JobBudget,
        snapshot_digest: SnapshotDigest,
    ) -> Result<JobId, LayerSubmitError> {
        if self.shutdown {
            return Err(LayerSubmitError::LayerShutdown);
        }
        let JobKind::Single { stages } = spec.kind else {
            return Err(LayerSubmitError::WrongJobKind { expected: "single" });
        };
        budget.validate()?;
        self.ensure_checking_parent_allows_child(spec.parent, role.role() == WorkerRole::Check)?;
        if let Some(parent_id) = spec.parent
            && self.checking_parents.contains_key(&parent_id)
            && role.role() == WorkerRole::Check
            && let Some(parent_versions) = self.machine.versions(parent_id)
            && parent_versions != spec.versions
        {
            return Err(LayerSubmitError::VersionMismatch {
                parent: parent_id,
                parent_versions,
                child_versions: spec.versions,
            });
        }
        let (id, _) = self.machine.submit(spec)?;
        if let Some(parent_id) = spec.parent
            && role.role() == WorkerRole::Check
            && let Some(state) = self.checking_parents.get_mut(&parent_id)
        {
            state.check_children.push(id);
        }
        let manifest = RoleManifest::from_config(&role, self.backend.execution_mode());
        let submitted_at_ns = self.record_metadata(id, manifest, budget, snapshot_digest);

        if role.needs_exec_right_before_start() {
            let (_, effects) = self
                .machine
                .apply_event(id, SingleEvent::Finished(FinishReport::NeedsExecRight));
            self.dispatch_effects(&effects);
            return Ok(id);
        }

        self.backend.submit(BackendJobRequest::new(
            id,
            spec.session,
            spec.versions,
            role,
            budget,
            snapshot_digest,
            stages,
        ));
        self.register_time_deadline(id, submitted_at_ns, budget.time_limit_ns);
        Ok(id)
    }

    /// Parses an external role declaration before submitting a leaf job.
    /// Invalid declarations create zero jobs and make zero backend calls.
    pub fn submit_declared(
        &mut self,
        spec: JobSpec,
        declaration: &str,
        budget: JobBudget,
        snapshot_digest: SnapshotDigest,
    ) -> Result<JobId, LayerSubmitError> {
        if self.shutdown {
            return Err(LayerSubmitError::LayerShutdown);
        }
        let role = parse_role_declaration(declaration)?;
        self.submit_single(spec, role, budget, snapshot_digest)
    }

    /// Submits a composite parent job after validating its structural kind,
    /// role authority, and budget.
    ///
    /// Composite parents coordinate child jobs and never execute a worker
    /// directly; per-worker execution rights (`ExecRight`) and pre-start static
    /// `NeedsExecRight` short-circuiting belong strictly to leaf compile jobs
    /// submitted via [`Self::submit_single`] and propagate to parents through
    /// the parent-child composition table.
    pub fn submit_composite(
        &mut self,
        spec: JobSpec,
        role: WorkerRole,
        budget: JobBudget,
        snapshot_digest: SnapshotDigest,
    ) -> Result<JobId, LayerSubmitError> {
        if self.shutdown {
            return Err(LayerSubmitError::LayerShutdown);
        }
        let JobKind::Composite {
            expected_children,
            has_commit_gate,
        } = spec.kind
        else {
            return Err(LayerSubmitError::WrongJobKind {
                expected: "composite",
            });
        };
        if has_commit_gate && role != WorkerRole::Check {
            return Err(LayerSubmitError::Role(
                RoleDeclarationError::ForbiddenConclusionSubmission(role),
            ));
        }
        budget.validate()?;
        self.ensure_checking_parent_allows_child(spec.parent, false)?;
        let (id, effects) = self.machine.submit(spec)?;
        if has_commit_gate {
            self.checking_parents.insert(
                id,
                CheckingParentState {
                    expected_children,
                    check_children: Vec::new(),
                },
            );
        }
        let manifest =
            RoleManifest::for_composite(role, has_commit_gate, self.backend.execution_mode());
        let submitted_at_ns = self.record_metadata(id, manifest, budget, snapshot_digest);
        self.register_time_deadline(id, submitted_at_ns, budget.time_limit_ns);
        self.dispatch_effects(&effects);
        Ok(id)
    }

    /// Requests cancellation of `id` and dispatches resulting effects.
    pub fn cancel(&mut self, id: JobId, reason: CancelReason) -> CancelAck {
        let (ack, effects) = self.machine.cancel(id, reason);
        self.dispatch_effects(&effects);
        ack
    }

    /// Executes the atomic check-conclusion commit gate on `id`.
    pub fn commit_gate(&mut self, id: JobId) -> EventOutcome {
        if self.machine.phase(id) == Some(JobPhase::AwaitingCommitGate)
            && let Some(state) = self.checking_parents.get(&id)
        {
            let has_succeeded_check = state.check_children.iter().any(|&child| {
                self.machine
                    .terminal(child)
                    .is_some_and(TerminalState::is_succeeded)
            });
            if !has_succeeded_check {
                return EventOutcome::Drop;
            }
        }
        let (outcome, effects) = self.machine.commit_gate(id);
        self.dispatch_effects(&effects);
        outcome
    }

    /// Evaluates due time budgets and expired grace windows against [`JobClock`].
    pub fn tick_clock(&mut self) {
        let now = self.clock.now_ns();
        for id in take_due(&mut self.time_deadlines, now) {
            if !self.machine.is_terminal(id) {
                let (_, effects) = self
                    .machine
                    .apply_event(id, SingleEvent::BudgetExceeded(BudgetKind::Time));
                self.dispatch_effects(&effects);
            }
        }
        for id in take_due(&mut self.grace_deadlines, now) {
            if !self.machine.is_terminal(id) {
                let (_, effects) = self.machine.apply_event(id, SingleEvent::GraceExpired);
                self.dispatch_effects(&effects);
            }
        }
    }

    /// Drains all queued backend events and returns how many were processed.
    pub fn poll_backend(&mut self) -> usize {
        let mut processed = 0usize;
        while let Some(event) = self.backend.try_next_event() {
            self.apply_backend_event(event);
            processed += 1;
        }
        processed
    }

    /// Returns the earliest pending time or grace deadline, if any.
    pub fn next_deadline_ns(&self) -> Option<u64> {
        self.time_deadlines
            .values()
            .chain(self.grace_deadlines.values())
            .copied()
            .min()
    }

    /// Returns `true` after [`Self::shutdown`] has been invoked.
    pub const fn is_shutdown(&self) -> bool {
        self.shutdown
    }

    /// Waits for one backend event (passing [`Self::next_deadline_ns`]) and
    /// applies it. Returns `true` if an event was delivered.
    pub fn wait_one_event(&mut self) -> bool {
        let deadline_ns = self.next_deadline_ns();
        match self.backend.wait_next_event(deadline_ns) {
            Some(event) => {
                self.apply_backend_event(event);
                true
            }
            None => false,
        }
    }

    /// Cancels all non-terminal jobs, shuts down the backend, drains events,
    /// and returns the sorted identifiers of any jobs that remain non-terminal
    /// (empty when the backend honors the shutdown convergence contract).
    pub fn shutdown(&mut self) -> Vec<JobId> {
        self.shutdown = true;
        for id in self.machine.job_ids() {
            if !self.machine.is_terminal(id) {
                let (_, effects) = self.machine.cancel(id, CancelReason::SessionClosed);
                self.dispatch_effects(&effects);
            }
        }
        self.backend.shutdown();
        self.poll_backend();
        self.machine
            .job_ids()
            .into_iter()
            .filter(|&id| !self.machine.is_terminal(id))
            .collect()
    }

    /// Returns a shared reference to the underlying [`JobMachine`].
    pub fn machine(&self) -> &JobMachine {
        &self.machine
    }

    /// Returns a shared reference to the backend.
    pub fn backend(&self) -> &B {
        &self.backend
    }

    /// Returns a mutable reference to the backend.
    pub fn backend_mut(&mut self) -> &mut B {
        &mut self.backend
    }

    /// Returns a shared reference to the injected clock.
    pub fn clock(&self) -> &C {
        &self.clock
    }

    /// Returns a mutable reference to the injected clock.
    pub fn clock_mut(&mut self) -> &mut C {
        &mut self.clock
    }

    /// Returns the recorded [`JobMetadata`] for `id`, if present.
    pub fn metadata(&self, id: JobId) -> Option<&JobMetadata> {
        self.metadata.get(&id)
    }

    /// Returns the ordered list of jobs whose check conclusions were committed.
    pub fn committed_conclusions(&self) -> &[JobId] {
        &self.committed_conclusions
    }

    /// Takes the terminal state of `id` at most once.
    pub fn take_terminal(&mut self, id: JobId) -> Option<TerminalState> {
        self.machine.take_terminal(id)
    }

    /// Returns the terminal state of `id`, if it has reached one.
    pub fn terminal(&self, id: JobId) -> Option<TerminalState> {
        self.machine.terminal(id)
    }

    fn record_metadata(
        &mut self,
        id: JobId,
        manifest: RoleManifest,
        budget: JobBudget,
        snapshot_digest: SnapshotDigest,
    ) -> u64 {
        let submitted_at_ns = self.clock.now_ns();
        self.metadata.insert(
            id,
            JobMetadata {
                manifest,
                budget,
                snapshot_digest,
                submitted_at_ns,
            },
        );
        submitted_at_ns
    }

    fn ensure_checking_parent_allows_child(
        &self,
        parent: Option<JobId>,
        is_leaf_check: bool,
    ) -> Result<(), LayerSubmitError> {
        if let Some(parent_id) = parent
            && let Some(state) = self.checking_parents.get(&parent_id)
        {
            let spawned = self.machine.children(parent_id).map_or(0, <[JobId]>::len);
            if spawned + 1 == state.expected_children
                && state.check_children.is_empty()
                && !is_leaf_check
            {
                return Err(LayerSubmitError::MissingCheckChild(parent_id));
            }
        }
        Ok(())
    }

    fn may_report_needs_exec_right(&self, job: JobId) -> bool {
        self.metadata.get(&job).is_some_and(|meta| {
            meta.manifest().role() == WorkerRole::Compile
                && meta.manifest().exec_right() == Some(ExecRight::None)
        })
    }

    fn register_time_deadline(&mut self, id: JobId, start_ns: u64, limit_ns: Option<u64>) {
        if let Some(limit) = limit_ns {
            self.time_deadlines
                .insert(id, start_ns.saturating_add(limit));
        }
    }

    fn apply_backend_event(&mut self, event: BackendEvent) {
        let is_grace_expired = matches!(event, BackendEvent::GraceExpired(_));
        let is_stage_done = matches!(event, BackendEvent::StageDone { .. });
        let (id, single_event) = match event {
            BackendEvent::Started(id) => (id, SingleEvent::Started),
            BackendEvent::StageDone {
                job,
                stage,
                outcome: CompletedOutcome::NeedsExecRight,
            } => {
                if !self.may_report_needs_exec_right(job)
                    && self.machine.phase(job) == Some(JobPhase::Running)
                {
                    (
                        job,
                        SingleEvent::Finished(FinishReport::Failed(FailureReason::ProtocolError)),
                    )
                } else {
                    (
                        job,
                        SingleEvent::StageDone {
                            stage,
                            outcome: CompletedOutcome::NeedsExecRight,
                        },
                    )
                }
            }
            BackendEvent::StageDone {
                job,
                stage,
                outcome,
            } => (job, SingleEvent::StageDone { stage, outcome }),
            BackendEvent::BudgetExceeded { job, kind } => {
                if kind == BudgetKind::Time {
                    self.time_deadlines.remove(&job);
                }
                (job, SingleEvent::BudgetExceeded(kind))
            }
            BackendEvent::GraceExpired(id) => (id, SingleEvent::GraceExpired),
            BackendEvent::ForcedKill(id) => (id, SingleEvent::ForcedKill),
            BackendEvent::KernelOomKilled(id) => (id, SingleEvent::KernelOomKilled),
            BackendEvent::Finished {
                job,
                report: FinishReport::NeedsExecRight,
            } => {
                let report = if self.may_report_needs_exec_right(job) {
                    FinishReport::NeedsExecRight
                } else {
                    FinishReport::Failed(FailureReason::ProtocolError)
                };
                (job, SingleEvent::Finished(report))
            }
            BackendEvent::Finished { job, report } => (job, SingleEvent::Finished(report)),
            BackendEvent::LateMessage(id) => (id, SingleEvent::LateMessage),
        };
        let was_terminal = self.machine.is_terminal(id);
        let (outcome, effects) = self.machine.apply_event(id, single_event);
        if is_grace_expired && outcome == EventOutcome::Applied {
            self.grace_deadlines.remove(&id);
        }
        self.dispatch_effects(&effects);
        if is_stage_done
            && !was_terminal
            && self.machine.is_terminal(id)
            && !effects.contains(&Effect::ForceKill(id))
        {
            self.backend.force_kill(id);
        }
    }

    fn dispatch_effects(&mut self, effects: &[Effect]) {
        for effect in self.machine.dispatch_tree_effects(effects) {
            match effect {
                Effect::StartWorker(_)
                | Effect::CancelChild { .. }
                | Effect::ForceKillChild { .. } => {}
                Effect::StopWorker(id) => {
                    self.backend.stop_queued(id);
                    self.time_deadlines.remove(&id);
                    self.grace_deadlines.remove(&id);
                }
                Effect::RequestCooperativeStop(id) => self.backend.request_cooperative_stop(id),
                Effect::StartGracePeriod { job, .. } => {
                    let grace_ns = self
                        .metadata
                        .get(&job)
                        .map_or(0, |meta| meta.budget.grace_period_ns);
                    let deadline = self.clock.now_ns().saturating_add(grace_ns);
                    self.grace_deadlines.insert(job, deadline);
                }
                Effect::ForceKill(id) => {
                    self.backend.force_kill(id);
                    self.grace_deadlines.remove(&id);
                }
                Effect::SubmitCheckConclusion(id) => self.committed_conclusions.push(id),
            }
        }
        self.time_deadlines
            .retain(|&id, _| !self.machine.is_terminal(id));
        self.grace_deadlines
            .retain(|&id, _| !self.machine.is_terminal(id));
    }
}

impl<B: JobBackend, C: JobClock> SessionPort for JobLayer<B, C> {
    fn cancel_session(&mut self, session: SessionId) -> CancelCount {
        let (count, effects) = self.machine.cancel_session(session);
        self.dispatch_effects(&effects);
        count
    }

    fn advance_versions(&mut self, session: SessionId, newer: Versions) -> CancelCount {
        let (count, effects) = self.machine.advance_versions(session, newer);
        self.dispatch_effects(&effects);
        count
    }
}

fn take_due(deadlines: &mut BTreeMap<JobId, u64>, now: u64) -> Vec<JobId> {
    let due: Vec<JobId> = deadlines
        .iter()
        .filter_map(|(&id, &deadline)| (deadline <= now).then_some(id))
        .collect();
    for &id in &due {
        deadlines.remove(&id);
    }
    due
}
