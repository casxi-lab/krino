//! Bounded exhaustive interleaving verification for single/two-job races and
//! parent-child composite trees.
//!
//! Every test runs through `TrackedMachine`, which independently enforces all
//! five invariants on every transition and leaf, compares exact phases and
//! terminal states against independent test-side oracles, and asserts exact
//! deterministic explored order counts against named constants.
//!
//! The single- and two-job 9-event families explore the full non-sampled
//! interleaving DAG via state-deduplicated memoized dynamic programming,
//! executing and verifying every distinct reachable state and transition edge
//! directly on `JobMachine`.

#![forbid(unsafe_code)]

use std::collections::HashMap;

use krino_job::{
    BudgetKind, CancelAck, CancelDetail, CancelReason, CompletedOutcome, CompletionKind, Effect,
    EventOutcome, ExhaustionDetail, FailureReason, FinishReport, JobId, JobMachine, JobPhase,
    JobSpec, SemanticError, SessionId, SingleEvent, StopCause, TerminalState, Versions, depth,
};

/// Maximum concurrent jobs explored in the single/two-job race family.
const SINGLE_RACE_JOBS: usize = 2;
/// Maximum explicit user cancellations per job in the single/two-job race family.
const SINGLE_MAX_CANCELS_PER_JOB: usize = 1;
/// Maximum session version advances in the single/two-job race family.
const SINGLE_MAX_VERSION_CHANGES: usize = 1;
/// Maximum nesting depth explored in the bounded composite tree family.
const COMPOSITE_MAX_DEPTH: usize = 2;
/// Maximum children per composite parent explored in the composite family.
const COMPOSITE_MAX_CHILDREN: usize = 3;

const EXPECTED_SINGLE_DP_UNIQUE_STATES: usize = 792;
const EXPECTED_SINGLE_DP_LEAF_STATES: usize = 75;
const EXPECTED_SINGLE_DP_CHECKED_EDGES: usize = 2_836;
const EXPECTED_SINGLE_DP_ORDERS: u128 = 22_622;
const EXPECTED_SINGLE_DP_TERMINALS: [u128; 4] = [478, 239, 15_924, 5_981];

const EXPECTED_TWO_JOB_DP_UNIQUE_STATES: usize = 287_744;
const EXPECTED_TWO_JOB_DP_LEAF_STATES: usize = 4_275;
const EXPECTED_TWO_JOB_DP_CHECKED_EDGES: usize = 1_958_336;
const EXPECTED_TWO_JOB_DP_ORDERS: u128 = 112_478_641_092;
const EXPECTED_TWO_JOB_DP_TERMINALS: [u128; 4] = [
    2_604_737_664,
    1_302_368_832,
    164_875_560_867,
    56_174_614_821,
];

const EXPECTED_COMPOSITE_PIPELINE_ORDERS: usize = 125;
const EXPECTED_COMPOSITE_PIPELINE_COMMITS: usize = 3;

const EXPECTED_COMPOSITE_TWO_CHILD_ORDERS: usize = 2_478;
const EXPECTED_COMPOSITE_THREE_CHILD_ORDERS: usize = 4_718;

const EXPECTED_COMPOSITE_BUDGET_ORDERS: usize = 1_470;
const EXPECTED_COMPOSITE_BUDGET_TERMINALS: [usize; 4] = [102, 72, 1_032, 264];

const EXPECTED_COMPOSITE_DEPTH_TWO_ORDERS: usize = 228;
const EXPECTED_COMPOSITE_DEPTH_THREE_ORDERS: usize = 44;

fn terminal_bucket(state: TerminalState) -> usize {
    match state {
        TerminalState::Completed(_) => 0,
        TerminalState::Failed(_) => 1,
        TerminalState::Cancelled(_) => 2,
        TerminalState::ResourceExhausted(_) => 3,
    }
}

/// Independent test wrapper that verifies all five job invariants on every
/// transition and every leaf without relying on internal machine flags alone.
#[derive(Clone)]
struct TrackedMachine {
    machine: JobMachine,
    known_ids: Vec<JobId>,
    observed_submits: Vec<(JobId, u64)>,
    accepted_cancels: Vec<JobId>,
    recorded_terminals: Vec<(JobId, TerminalState, u64)>,
    max_terminal_seq: u64,
}

impl TrackedMachine {
    fn new() -> Self {
        Self {
            machine: JobMachine::new(),
            known_ids: Vec::new(),
            observed_submits: Vec::new(),
            accepted_cancels: Vec::new(),
            recorded_terminals: Vec::new(),
            max_terminal_seq: 0,
        }
    }

    fn open_session(&mut self) -> SessionId {
        self.machine.open_session().expect("open session")
    }

    fn submit(&mut self, spec: JobSpec) -> (JobId, Vec<Effect>) {
        let (id, effects) = self.machine.submit(spec).expect("submit");
        self.known_ids.push(id);
        self.check_post_invariants(&effects, None);
        (id, effects)
    }

    fn apply_event(&mut self, id: JobId, event: SingleEvent) -> (EventOutcome, Vec<Effect>) {
        let pre_phase = self.machine.phase(id).expect("registered job");
        let pre_late = self.machine.late_dropped(id).expect("late_dropped");
        let pre_seq = self.machine.terminal_seq(id);

        let (outcome, effects) = self.machine.apply_event(id, event);

        let post_phase = self.machine.phase(id).expect("registered job");
        let post_late = self.machine.late_dropped(id).expect("late_dropped");
        let post_seq = self.machine.terminal_seq(id);

        if pre_phase.is_terminal() {
            assert_eq!(outcome, EventOutcome::Drop, "terminal must drop {event:?}");
            assert!(effects.is_empty(), "terminal emitted effects: {effects:?}");
            assert_eq!(post_phase, pre_phase);
            assert_eq!(post_seq, pre_seq);
            assert_eq!(post_late, pre_late + 1);
        } else if matches!(event, SingleEvent::LateMessage) {
            assert_eq!(outcome, EventOutcome::Drop);
            assert!(effects.is_empty());
            assert_eq!(post_phase, pre_phase);
            assert_eq!(post_late, pre_late);
        }

        self.check_post_invariants(&effects, None);
        (outcome, effects)
    }

    fn cancel(&mut self, id: JobId, reason: CancelReason) -> (CancelAck, Vec<Effect>) {
        let pre_phase = self.machine.phase(id).expect("registered job");
        let pre_late = self.machine.late_dropped(id).expect("late_dropped");

        let (ack, effects) = self.machine.cancel(id, reason);

        let post_late = self.machine.late_dropped(id).expect("late_dropped");
        if pre_phase.is_terminal() {
            assert_eq!(ack, CancelAck::AlreadyTerminal);
            assert!(effects.is_empty());
            assert_eq!(post_late, pre_late);
        }
        if matches!(ack, CancelAck::Cancelled | CancelAck::Requested) {
            self.record_accepted_cancel(id);
        }

        self.check_post_invariants(&effects, None);
        (ack, effects)
    }

    fn advance_versions(&mut self, session: SessionId, newer: Versions) -> Vec<Effect> {
        let pre_phases: Vec<(JobId, JobPhase)> = self
            .known_ids
            .iter()
            .map(|&id| (id, self.machine.phase(id).expect("phase")))
            .collect();

        let (_, effects) = self.machine.advance_versions(session, newer);

        for (id, pre) in pre_phases {
            let post = self.machine.phase(id).expect("phase");
            if !pre.is_terminal()
                && !pre.is_cancel_requested()
                && (post.is_cancel_requested()
                    || matches!(post, JobPhase::Terminal(TerminalState::Cancelled(_))))
            {
                self.record_accepted_cancel(id);
            }
        }

        self.check_post_invariants(&effects, None);
        effects
    }

    fn commit_gate(&mut self, id: JobId) -> (EventOutcome, Vec<Effect>) {
        let pre_phase = self.machine.phase(id).expect("registered job");
        let pre_late = self.machine.late_dropped(id).expect("late_dropped");
        let pre_seq = self.machine.terminal_seq(id);

        let (outcome, effects) = self.machine.commit_gate(id);

        let post_phase = self.machine.phase(id).expect("registered job");
        let post_late = self.machine.late_dropped(id).expect("late_dropped");
        let post_seq = self.machine.terminal_seq(id);

        if pre_phase.is_terminal() {
            assert_eq!(outcome, EventOutcome::Drop);
            assert!(effects.is_empty());
            assert_eq!(post_phase, pre_phase);
            assert_eq!(post_seq, pre_seq);
            assert_eq!(post_late, pre_late + 1);
        } else if pre_phase == JobPhase::AwaitingCommitGate {
            assert_eq!(outcome, EventOutcome::Applied);
            assert_eq!(effects, vec![Effect::SubmitCheckConclusion(id)]);
            assert!(
                post_phase
                    .terminal()
                    .is_some_and(TerminalState::is_check_committed)
            );
        } else {
            assert_eq!(outcome, EventOutcome::Drop);
            assert!(effects.is_empty());
            assert_eq!(post_phase, pre_phase);
            assert_eq!(post_late, pre_late);
        }

        self.check_post_invariants(&effects, Some(id));
        (outcome, effects)
    }

    fn probe_premature_commit_gate(&self, id: JobId) {
        if !self.is_terminal(id) && self.phase(id) != JobPhase::AwaitingCommitGate {
            let mut probe = self.clone();
            probe.commit_gate(id);
        }
    }

    fn dispatch_tree_effects(&mut self, effects: &[Effect]) -> Vec<Effect> {
        let pre_phases: Vec<(JobId, JobPhase)> = self
            .known_ids
            .iter()
            .map(|&id| (id, self.machine.phase(id).expect("phase")))
            .collect();

        let forwarded = self.machine.dispatch_tree_effects(effects);

        for (id, pre) in pre_phases {
            let post = self.machine.phase(id).expect("phase");
            if !pre.is_terminal()
                && !pre.is_cancel_requested()
                && (post.is_cancel_requested()
                    || matches!(post, JobPhase::Terminal(TerminalState::Cancelled(_))))
            {
                self.record_accepted_cancel(id);
            }
        }

        self.check_post_invariants(&forwarded, None);
        forwarded
    }

    fn verify_leaf_absorption_and_single_take(&mut self) {
        let ids = self.known_ids.clone();
        for id in ids {
            let expected = self.machine.terminal(id).expect("terminal at leaf");
            self.apply_event(id, SingleEvent::LateMessage);
            assert_eq!(self.machine.take_terminal(id), Some(expected));
            assert_eq!(self.machine.take_terminal(id), None);
        }
    }

    fn phase(&self, id: JobId) -> JobPhase {
        self.machine.phase(id).expect("registered job")
    }

    fn terminal(&self, id: JobId) -> TerminalState {
        self.machine.terminal(id).expect("terminal job")
    }

    fn is_terminal(&self, id: JobId) -> bool {
        self.machine.is_terminal(id)
    }

    fn cancel_accepted(&self, id: JobId) -> bool {
        self.machine.cancel_accepted(id).expect("cancel_accepted")
    }

    fn terminal_seq(&self, id: JobId) -> u64 {
        self.machine.terminal_seq(id).expect("terminal_seq")
    }

    fn submit_effects(&self, id: JobId) -> u64 {
        self.machine.submit_effects(id).expect("submit_effects")
    }

    fn inner(&self) -> &JobMachine {
        &self.machine
    }

    fn record_accepted_cancel(&mut self, id: JobId) {
        if !self.accepted_cancels.contains(&id) {
            self.accepted_cancels.push(id);
        }
    }

    fn observed_submit_count(&self, id: JobId) -> u64 {
        self.observed_submits
            .iter()
            .find_map(|&(job, count)| (job == id).then_some(count))
            .unwrap_or(0)
    }

    fn increment_observed_submit(&mut self, id: JobId) -> u64 {
        if let Some((_, count)) = self.observed_submits.iter_mut().find(|(job, _)| *job == id) {
            *count += 1;
            *count
        } else {
            self.observed_submits.push((id, 1));
            1
        }
    }

    fn recorded_terminal(&self, id: JobId) -> Option<(TerminalState, u64)> {
        self.recorded_terminals
            .iter()
            .find_map(|&(job, term, seq)| (job == id).then_some((term, seq)))
    }

    fn check_post_invariants(&mut self, effects: &[Effect], commit_target: Option<JobId>) {
        // Invariant 4: SubmitCheckConclusion only inside commit_gate on target, at most once.
        for effect in effects {
            if let Effect::SubmitCheckConclusion(job_id) = *effect {
                assert_eq!(
                    commit_target,
                    Some(job_id),
                    "SubmitCheckConclusion emitted outside commit_gate for {job_id}"
                );
                let count = self.increment_observed_submit(job_id);
                assert!(count <= 1, "multiple SubmitCheckConclusion for {job_id}");
            }
        }

        // Invariant 1: immutable terminal state & strictly increasing terminal_seq.
        let mut newly_terminal: Vec<(u64, JobId, TerminalState)> = Vec::new();
        for &id in &self.known_ids {
            let cur_term = self.machine.terminal(id);
            let cur_seq = self.machine.terminal_seq(id);
            if let Some((prev_term, prev_seq)) = self.recorded_terminal(id) {
                assert_eq!(cur_term, Some(prev_term), "terminal mutated on {id}");
                assert_eq!(cur_seq, Some(prev_seq), "terminal_seq mutated on {id}");
            } else if let Some(term) = cur_term {
                let seq = cur_seq.expect("newly terminal job must have terminal_seq");
                newly_terminal.push((seq, id, term));
            }
        }
        newly_terminal.sort_by_key(|&(seq, _, _)| seq);
        for (seq, id, term) in newly_terminal {
            assert!(
                seq > self.max_terminal_seq,
                "non-monotonic terminal_seq {seq} <= {}",
                self.max_terminal_seq
            );
            self.max_terminal_seq = seq;
            self.recorded_terminals.push((id, term, seq));
        }

        // Invariant 3: accepted cancel never terminates as Completed.
        for &id in &self.accepted_cancels {
            if let Some(term) = self.machine.terminal(id) {
                assert!(
                    !term.is_completed(),
                    "cancelled job {id} completed: {term:?}"
                );
                assert!(
                    matches!(term, TerminalState::Cancelled(_)),
                    "cancelled job {id} ended {term:?}"
                );
            }
        }

        // Invariants 4 & 5 across every registered job.
        for &id in &self.known_ids {
            let obs = self.observed_submit_count(id);
            assert!(obs <= 1);
            assert_eq!(Some(obs), self.machine.submit_effects(id));
            if obs == 1 {
                assert!(
                    self.machine
                        .terminal(id)
                        .is_some_and(TerminalState::is_check_committed)
                );
            }
            if self.machine.is_terminal(id) {
                let parent_seq = self.machine.terminal_seq(id).expect("parent seq");
                for &child in self.machine.children(id).expect("children") {
                    assert!(
                        self.machine.is_terminal(child),
                        "parent {id} terminated before child {child}"
                    );
                    let child_seq = self.machine.terminal_seq(child).expect("child seq");
                    assert!(
                        child_seq < parent_seq,
                        "child {child} seq {child_seq} not strictly before parent {id} seq {parent_seq}"
                    );
                }
            }
        }
    }
}

/// Independent test-side oracle computing exact single-job lifecycle phases
/// and terminal states directly from the observed event sequence.
#[derive(Clone, Copy, Default)]
struct SingleOracle {
    started: bool,
    terminal: Option<TerminalState>,
    cancel_reason: Option<CancelReason>,
    budget_kind: Option<BudgetKind>,
    grace_expired: bool,
}

impl SingleOracle {
    fn expected_phase(self) -> JobPhase {
        if let Some(terminal) = self.terminal {
            JobPhase::Terminal(terminal)
        } else if let Some(reason) = self.cancel_reason {
            JobPhase::Stopping {
                cause: StopCause::Cancel {
                    reason,
                    budget_note: self.budget_kind,
                },
                grace_expired: self.grace_expired,
            }
        } else if let Some(kind) = self.budget_kind {
            JobPhase::Stopping {
                cause: StopCause::Budget(kind),
                grace_expired: self.grace_expired,
            }
        } else if self.started {
            JobPhase::Running
        } else {
            JobPhase::Queued
        }
    }

    fn on_started(&mut self) {
        if self.terminal.is_some() {
            return;
        }
        if !self.started && self.cancel_reason.is_none() && self.budget_kind.is_none() {
            self.started = true;
        }
    }

    fn on_cancel(&mut self, reason: CancelReason) {
        if self.terminal.is_some() || self.cancel_reason.is_some() {
            return;
        }
        if !self.started && self.budget_kind.is_none() {
            self.terminal = Some(TerminalState::Cancelled(CancelDetail {
                reason,
                forced: false,
                budget_note: None,
            }));
        } else {
            self.cancel_reason = Some(reason);
        }
    }

    fn on_budget(&mut self, kind: BudgetKind) {
        if self.terminal.is_some() {
            return;
        }
        if !self.started && self.cancel_reason.is_none() && self.budget_kind.is_none() {
            self.terminal = Some(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind,
                forced: false,
            }));
            return;
        }
        if self.budget_kind.is_none() {
            self.budget_kind = Some(kind);
        }
    }

    fn on_grace_expired(&mut self) {
        if self.terminal.is_some() {
            return;
        }
        if (self.cancel_reason.is_some() || self.budget_kind.is_some()) && !self.grace_expired {
            self.grace_expired = true;
        }
    }

    fn on_forced_kill(&mut self) {
        if self.terminal.is_some() {
            return;
        }
        if let Some(reason) = self.cancel_reason {
            self.terminal = Some(TerminalState::Cancelled(CancelDetail {
                reason,
                forced: true,
                budget_note: self.budget_kind,
            }));
        } else if let Some(kind) = self.budget_kind {
            self.terminal = Some(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind,
                forced: true,
            }));
        }
    }

    fn on_oom(&mut self) {
        if self.terminal.is_some() {
            return;
        }
        if let Some(reason) = self.cancel_reason {
            self.terminal = Some(TerminalState::Cancelled(CancelDetail {
                reason,
                forced: true,
                budget_note: self.budget_kind.or(Some(BudgetKind::Memory)),
            }));
        } else if let Some(kind) = self.budget_kind {
            self.terminal = Some(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind,
                forced: true,
            }));
        } else {
            self.terminal = Some(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind: BudgetKind::Memory,
                forced: true,
            }));
        }
    }

    fn on_finished(&mut self, report: FinishReport) {
        if self.terminal.is_some() {
            return;
        }
        if let Some(reason) = self.cancel_reason {
            let note = match report {
                FinishReport::BudgetStop(kind) => self.budget_kind.or(Some(kind)),
                _ => self.budget_kind,
            };
            self.terminal = Some(TerminalState::Cancelled(CancelDetail {
                reason,
                forced: false,
                budget_note: note,
            }));
        } else if let Some(kind) = self.budget_kind {
            self.terminal = Some(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind,
                forced: false,
            }));
        } else {
            self.terminal = Some(match report {
                FinishReport::CompletedOk => {
                    TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::Standard))
                }
                FinishReport::SemanticError(err) => {
                    TerminalState::Completed(CompletedOutcome::SemanticError(err))
                }
                FinishReport::NeedsExecRight => {
                    TerminalState::Completed(CompletedOutcome::NeedsExecRight)
                }
                FinishReport::Cancelled => TerminalState::Cancelled(CancelDetail {
                    reason: CancelReason::WorkerCancelled,
                    forced: false,
                    budget_note: None,
                }),
                FinishReport::BudgetStop(kind) => {
                    TerminalState::ResourceExhausted(ExhaustionDetail {
                        kind,
                        forced: false,
                    })
                }
                FinishReport::Failed(reason) => TerminalState::Failed(reason),
            });
        }
    }
}

fn choices(places: usize, most: usize) -> Vec<Vec<usize>> {
    let mut all = vec![Vec::new()];
    for _ in 0..places {
        all = all
            .into_iter()
            .flat_map(|chosen| {
                (0..=most).map(move |n| {
                    let mut next = chosen.clone();
                    next.push(n);
                    next
                })
            })
            .collect();
    }
    all
}

/// Zero-allocation memoization key for one job slot in the 1/2-job 9-event DAG.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct SlotKey {
    phase: Option<JobPhase>,
    ver: u8,
    started: bool,
    cancel_left: u8,
    budget_left: u8,
    late_left: u8,
    end_left: bool,
    grace_sent: bool,
    cancel_accepted: bool,
}

impl SlotKey {
    const EMPTY: Self = Self {
        phase: None,
        ver: 0,
        started: false,
        cancel_left: 0,
        budget_left: 0,
        late_left: 0,
        end_left: false,
        grace_sent: false,
        cancel_accepted: false,
    };
}

/// Zero-allocation memoization key for the full 1/2-job 9-event DAG.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct RaceKey {
    slots: [SlotKey; SINGLE_RACE_JOBS],
    submitted: u8,
    vc_left: u8,
    cur_ver: u8,
}

/// Memoized subtree counts for the 1/2-job 9-event DAG.
#[derive(Clone, Copy, Default)]
struct DpSummary {
    orders: u128,
    terminals: [u128; 4],
}

impl DpSummary {
    fn add_assign(&mut self, other: Self) {
        self.orders += other.orders;
        for (dst, src) in self.terminals.iter_mut().zip(other.terminals) {
            *dst += src;
        }
    }
}

#[derive(Clone)]
struct RaceDpState {
    tracked: TrackedMachine,
    session: SessionId,
    num_jobs: usize,
    submitted: usize,
    ids: [Option<JobId>; SINGLE_RACE_JOBS],
    vers: [u8; SINGLE_RACE_JOBS],
    oracles: [SingleOracle; SINGLE_RACE_JOBS],
    started: [bool; SINGLE_RACE_JOBS],
    cancels: [u8; SINGLE_RACE_JOBS],
    budgets: [u8; SINGLE_RACE_JOBS],
    lates: [u8; SINGLE_RACE_JOBS],
    ends: [bool; SINGLE_RACE_JOBS],
    graces: [bool; SINGLE_RACE_JOBS],
    vc_left: u8,
    cur_ver: u8,
}

impl RaceDpState {
    fn key(&self) -> RaceKey {
        let mut slots = [SlotKey::EMPTY; SINGLE_RACE_JOBS];
        for (j, slot) in slots.iter_mut().enumerate().take(self.num_jobs) {
            let (phase, cancel_accepted) = if let Some(id) = self.ids[j] {
                (
                    Some(self.tracked.phase(id)),
                    self.tracked.cancel_accepted(id),
                )
            } else {
                (None, false)
            };
            *slot = SlotKey {
                phase,
                ver: self.vers[j],
                started: self.started[j],
                cancel_left: self.cancels[j],
                budget_left: self.budgets[j],
                late_left: self.lates[j],
                end_left: self.ends[j],
                grace_sent: self.graces[j],
                cancel_accepted,
            };
        }
        RaceKey {
            slots,
            submitted: self.submitted as u8,
            vc_left: self.vc_left,
            cur_ver: self.cur_ver,
        }
    }
}

struct RaceDpStats {
    memo: HashMap<RaceKey, DpSummary>,
    checked_edges: usize,
    leaf_states: usize,
}

fn explore_race_dp(state: &RaceDpState, stats: &mut RaceDpStats) -> DpSummary {
    let key = state.key();
    if let Some(&cached) = stats.memo.get(&key) {
        return cached;
    }

    let mut summary = DpSummary::default();
    let mut has_move = false;

    // 1. Submit next job.
    if state.submitted < state.num_jobs {
        has_move = true;
        stats.checked_edges += 1;
        let mut next = state.clone();
        let idx = next.submitted;
        let (id, _) = next.tracked.submit(JobSpec::single(
            next.session,
            Versions::new(u64::from(next.cur_ver), 0, 0),
        ));
        next.ids[idx] = Some(id);
        next.vers[idx] = next.cur_ver;
        next.oracles[idx] = SingleOracle::default();
        next.submitted += 1;
        assert_eq!(next.tracked.phase(id), next.oracles[idx].expected_phase());
        summary.add_assign(explore_race_dp(&next, stats));
    }

    // 2. Per-job transitions covering all single-job event kinds.
    for j in 0..state.submitted {
        let id = state.ids[j].expect("submitted job id");
        let phase = state.tracked.phase(id);

        if !state.started[j] {
            has_move = true;
            stats.checked_edges += 1;
            let mut next = state.clone();
            next.tracked.apply_event(id, SingleEvent::Started);
            next.oracles[j].on_started();
            next.started[j] = true;
            assert_eq!(next.tracked.phase(id), next.oracles[j].expected_phase());
            summary.add_assign(explore_race_dp(&next, stats));
        }

        if state.cancels[j] > 0 {
            has_move = true;
            stats.checked_edges += 1;
            let mut next = state.clone();
            next.tracked.cancel(id, CancelReason::UserStop);
            next.oracles[j].on_cancel(CancelReason::UserStop);
            next.cancels[j] -= 1;
            assert_eq!(next.tracked.phase(id), next.oracles[j].expected_phase());
            summary.add_assign(explore_race_dp(&next, stats));
        }

        if state.budgets[j] > 0 {
            has_move = true;
            for kind in [BudgetKind::Time, BudgetKind::Memory, BudgetKind::Output] {
                stats.checked_edges += 1;
                let mut next = state.clone();
                next.tracked
                    .apply_event(id, SingleEvent::BudgetExceeded(kind));
                next.oracles[j].on_budget(kind);
                next.budgets[j] -= 1;
                assert_eq!(next.tracked.phase(id), next.oracles[j].expected_phase());
                summary.add_assign(explore_race_dp(&next, stats));
            }
        }

        if state.lates[j] > 0 {
            has_move = true;
            stats.checked_edges += 1;
            let mut next = state.clone();
            next.tracked.apply_event(id, SingleEvent::LateMessage);
            next.lates[j] -= 1;
            assert_eq!(next.tracked.phase(id), next.oracles[j].expected_phase());
            summary.add_assign(explore_race_dp(&next, stats));
        }

        if state.started[j] && state.ends[j] {
            has_move = true;
            for report in [
                FinishReport::CompletedOk,
                FinishReport::SemanticError(SemanticError::ElaborationError),
                FinishReport::Failed(FailureReason::WorkerCrash),
            ] {
                stats.checked_edges += 1;
                let mut next = state.clone();
                next.tracked.apply_event(id, SingleEvent::Finished(report));
                next.oracles[j].on_finished(report);
                next.ends[j] = false;
                assert_eq!(next.tracked.phase(id), next.oracles[j].expected_phase());
                summary.add_assign(explore_race_dp(&next, stats));
            }

            stats.checked_edges += 1;
            let mut next_oom = state.clone();
            next_oom
                .tracked
                .apply_event(id, SingleEvent::KernelOomKilled);
            next_oom.oracles[j].on_oom();
            next_oom.ends[j] = false;
            assert_eq!(
                next_oom.tracked.phase(id),
                next_oom.oracles[j].expected_phase()
            );
            summary.add_assign(explore_race_dp(&next_oom, stats));

            if state.graces[j] {
                stats.checked_edges += 1;
                let mut next = state.clone();
                next.tracked.apply_event(id, SingleEvent::ForcedKill);
                next.oracles[j].on_forced_kill();
                next.ends[j] = false;
                assert_eq!(next.tracked.phase(id), next.oracles[j].expected_phase());
                summary.add_assign(explore_race_dp(&next, stats));
            } else if matches!(phase, JobPhase::Stopping { .. } | JobPhase::Terminal(_)) {
                stats.checked_edges += 1;
                let mut next_grace = state.clone();
                next_grace
                    .tracked
                    .apply_event(id, SingleEvent::GraceExpired);
                next_grace.oracles[j].on_grace_expired();
                next_grace.graces[j] = true;
                assert_eq!(
                    next_grace.tracked.phase(id),
                    next_grace.oracles[j].expected_phase()
                );
                summary.add_assign(explore_race_dp(&next_grace, stats));
            }
        }
    }

    // 3. Shared session version advance (Supersede).
    if state.vc_left > 0 && state.submitted > 0 {
        has_move = true;
        stats.checked_edges += 1;
        let mut next = state.clone();
        next.cur_ver += 1;
        let newer = Versions::new(u64::from(next.cur_ver), 0, 0);
        for (&ver, oracle) in next
            .vers
            .iter()
            .zip(next.oracles.iter_mut())
            .take(next.submitted)
        {
            if ver < next.cur_ver {
                oracle.on_cancel(CancelReason::Superseded);
            }
        }
        next.tracked.advance_versions(next.session, newer);
        next.vc_left -= 1;
        for j in 0..next.submitted {
            let id = next.ids[j].expect("submitted job id");
            assert_eq!(next.tracked.phase(id), next.oracles[j].expected_phase());
        }
        summary.add_assign(explore_race_dp(&next, stats));
    }

    if !has_move {
        stats.leaf_states += 1;
        let mut leaf_tracked = state.tracked.clone();
        let mut leaf_terms = [0u128; 4];
        for j in 0..state.submitted {
            let id = state.ids[j].expect("submitted job id");
            let actual = leaf_tracked.terminal(id);
            assert_eq!(Some(actual), state.oracles[j].terminal);
            leaf_terms[terminal_bucket(actual)] += 1;
        }
        leaf_tracked.verify_leaf_absorption_and_single_take();
        summary = DpSummary {
            orders: 1,
            terminals: leaf_terms,
        };
    }

    stats.memo.insert(key, summary);
    summary
}

fn run_race_dp(num_jobs: usize, initial_capacity: usize) -> (usize, usize, usize, DpSummary) {
    assert!((1..=SINGLE_RACE_JOBS).contains(&num_jobs));
    let mut stats = RaceDpStats {
        memo: HashMap::with_capacity(initial_capacity),
        checked_edges: 0,
        leaf_states: 0,
    };
    let mut grand = DpSummary::default();

    for cancel_vec in choices(num_jobs, SINGLE_MAX_CANCELS_PER_JOB) {
        for budget_vec in choices(num_jobs, 1) {
            for late_vec in choices(num_jobs, 1) {
                for vc in 0..=SINGLE_MAX_VERSION_CHANGES {
                    let mut tracked = TrackedMachine::new();
                    let session = tracked.open_session();
                    let mut cancels = [0u8; SINGLE_RACE_JOBS];
                    let mut budgets = [0u8; SINGLE_RACE_JOBS];
                    let mut lates = [0u8; SINGLE_RACE_JOBS];
                    let mut ends = [false; SINGLE_RACE_JOBS];
                    for j in 0..num_jobs {
                        cancels[j] = cancel_vec[j] as u8;
                        budgets[j] = budget_vec[j] as u8;
                        lates[j] = late_vec[j] as u8;
                        ends[j] = true;
                    }
                    let state = RaceDpState {
                        tracked,
                        session,
                        num_jobs,
                        submitted: 0,
                        ids: [None; SINGLE_RACE_JOBS],
                        vers: [0; SINGLE_RACE_JOBS],
                        oracles: [SingleOracle::default(); SINGLE_RACE_JOBS],
                        started: [false; SINGLE_RACE_JOBS],
                        cancels,
                        budgets,
                        lates,
                        ends,
                        graces: [false; SINGLE_RACE_JOBS],
                        vc_left: vc as u8,
                        cur_ver: 1,
                    };
                    grand.add_assign(explore_race_dp(&state, &mut stats));
                }
            }
        }
    }

    (
        stats.memo.len(),
        stats.leaf_states,
        stats.checked_edges,
        grand,
    )
}

#[test]
fn single_job_nine_event_exhaustive_dp() {
    let (unique_states, leaf_states, checked_edges, summary) = run_race_dp(1, 1_024);
    assert_eq!(unique_states, EXPECTED_SINGLE_DP_UNIQUE_STATES);
    assert_eq!(leaf_states, EXPECTED_SINGLE_DP_LEAF_STATES);
    assert_eq!(checked_edges, EXPECTED_SINGLE_DP_CHECKED_EDGES);
    assert_eq!(summary.orders, EXPECTED_SINGLE_DP_ORDERS);
    assert_eq!(summary.terminals, EXPECTED_SINGLE_DP_TERMINALS);
    assert!(summary.terminals.iter().all(|&count| count > 0));
}

#[test]
fn two_job_nine_event_exhaustive_dp() {
    let (unique_states, leaf_states, checked_edges, summary) =
        run_race_dp(SINGLE_RACE_JOBS, 320_000);
    assert_eq!(unique_states, EXPECTED_TWO_JOB_DP_UNIQUE_STATES);
    assert_eq!(leaf_states, EXPECTED_TWO_JOB_DP_LEAF_STATES);
    assert_eq!(checked_edges, EXPECTED_TWO_JOB_DP_CHECKED_EDGES);
    assert_eq!(summary.orders, EXPECTED_TWO_JOB_DP_ORDERS);
    assert_eq!(summary.terminals, EXPECTED_TWO_JOB_DP_TERMINALS);
    assert!(summary.terminals.iter().all(|&count| count > 0));
}

#[derive(Clone)]
struct PipelineState {
    tracked: TrackedMachine,
    session: SessionId,
    parent: JobId,
    spawned: usize,
    active_child: Option<JobId>,
    cancel_pending: Option<CancelReason>,
    child_cancel_pending: bool,
    gate_done: bool,
    reached_gate: bool,
    parent_cancel_reason: Option<CancelReason>,
    first_child_halt: Option<TerminalState>,
    committed: bool,
}

fn pipeline_stage_reports(stage_index: usize) -> &'static [FinishReport] {
    match stage_index {
        0 => &[
            FinishReport::CompletedOk,
            FinishReport::SemanticError(SemanticError::ElaborationError),
            FinishReport::NeedsExecRight,
            FinishReport::Failed(FailureReason::WorkerCrash),
            FinishReport::Cancelled,
            FinishReport::BudgetStop(BudgetKind::Time),
        ],
        1 => &[
            FinishReport::CompletedOk,
            FinishReport::Failed(FailureReason::ProtocolError),
            FinishReport::BudgetStop(BudgetKind::Output),
        ],
        _ => &[
            FinishReport::CompletedOk,
            FinishReport::SemanticError(SemanticError::CheckerRejected),
            FinishReport::NeedsExecRight,
            FinishReport::Failed(FailureReason::WorkerCrash),
            FinishReport::Cancelled,
            FinishReport::BudgetStop(BudgetKind::Memory),
        ],
    }
}

fn explore_pipeline(state: PipelineState, explored: &mut usize, commits: &mut usize) {
    state.tracked.probe_premature_commit_gate(state.parent);
    let mut leaf = true;
    let p_phase = state.tracked.phase(state.parent);

    if matches!(p_phase, JobPhase::Queued | JobPhase::Running)
        && state.active_child.is_none()
        && state.spawned < COMPOSITE_MAX_CHILDREN
    {
        leaf = false;
        let mut next = state.clone();
        let (child, _) = next
            .tracked
            .submit(JobSpec::single(next.session, Versions::new(1, 0, 0)).with_parent(next.parent));
        next.spawned += 1;
        next.active_child = Some(child);
        next.child_cancel_pending = false;
        explore_pipeline(next, explored, commits);
    }

    if let Some(child) = state.active_child {
        let c_phase = state.tracked.phase(child);
        match c_phase {
            JobPhase::Queued => {
                leaf = false;
                let mut next = state.clone();
                next.tracked.apply_event(child, SingleEvent::Started);
                explore_pipeline(next, explored, commits);
            }
            JobPhase::Running | JobPhase::Stopping { .. } => {
                leaf = false;
                let reports: &[FinishReport] = if matches!(c_phase, JobPhase::Stopping { .. }) {
                    &[FinishReport::Cancelled]
                } else {
                    pipeline_stage_reports(state.spawned - 1)
                };
                for &report in reports {
                    let mut next = state.clone();
                    next.tracked
                        .apply_event(child, SingleEvent::Finished(report));
                    let ct = next.tracked.terminal(child);
                    if next.first_child_halt.is_none() && !ct.is_succeeded() {
                        next.first_child_halt = Some(ct);
                    }
                    next.active_child = None;
                    next.child_cancel_pending = false;
                    if next.tracked.phase(next.parent) == JobPhase::AwaitingCommitGate {
                        next.reached_gate = true;
                    }
                    explore_pipeline(next, explored, commits);
                }
            }
            JobPhase::AwaitingCommitGate | JobPhase::Terminal(_) => {}
        }

        if state.child_cancel_pending && !c_phase.is_terminal() {
            leaf = false;
            let mut next = state.clone();
            next.tracked.cancel(child, CancelReason::ParentCancelled);
            next.child_cancel_pending = false;
            if next.tracked.is_terminal(child) {
                next.active_child = None;
            }
            explore_pipeline(next, explored, commits);
        }
    }

    if let Some(reason) = state.cancel_pending {
        leaf = false;
        let mut next = state.clone();
        let (ack, effects) = next.tracked.cancel(next.parent, reason);
        next.cancel_pending = None;
        if next.parent_cancel_reason.is_none()
            && matches!(ack, CancelAck::Cancelled | CancelAck::Requested)
        {
            next.parent_cancel_reason = Some(reason);
        }
        if effects
            .iter()
            .any(|e| matches!(e, Effect::CancelChild { .. }))
        {
            next.child_cancel_pending = true;
        }
        explore_pipeline(next, explored, commits);
    }

    if !state.gate_done
        && (p_phase == JobPhase::AwaitingCommitGate
            || (state.reached_gate && p_phase.is_terminal()))
    {
        leaf = false;
        let mut next = state.clone();
        let (outcome, _) = next.tracked.commit_gate(next.parent);
        if outcome == EventOutcome::Applied {
            next.committed = true;
        }
        next.gate_done = true;
        explore_pipeline(next, explored, commits);
    }

    if leaf {
        let mut final_tracked = state.tracked;
        let actual = final_tracked.terminal(state.parent);
        let expected = if let Some(reason) = state.parent_cancel_reason {
            TerminalState::Cancelled(CancelDetail {
                reason,
                forced: false,
                budget_note: None,
            })
        } else if state.committed {
            TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::CheckCommitted))
        } else {
            state.first_child_halt.expect("halting child cause")
        };
        assert_eq!(actual, expected);
        final_tracked.verify_leaf_absorption_and_single_take();
        if final_tracked.submit_effects(state.parent) == 1 {
            *commits += 1;
        }
        *explored += 1;
    }
}

#[test]
fn composite_check_pipeline_commit_gate_races() {
    let mut explored = 0usize;
    let mut commits = 0usize;

    for cancel_pending in [
        None,
        Some(CancelReason::UserStop),
        Some(CancelReason::Superseded),
    ] {
        let mut tracked = TrackedMachine::new();
        let session = tracked.open_session();
        let (parent, _) = tracked.submit(JobSpec::check_parent(
            session,
            Versions::new(1, 0, 0),
            COMPOSITE_MAX_CHILDREN,
        ));
        let state = PipelineState {
            tracked,
            session,
            parent,
            spawned: 0,
            active_child: None,
            cancel_pending,
            child_cancel_pending: false,
            gate_done: false,
            reached_gate: false,
            parent_cancel_reason: None,
            first_child_halt: None,
            committed: false,
        };
        explore_pipeline(state, &mut explored, &mut commits);
    }

    assert_eq!(explored, EXPECTED_COMPOSITE_PIPELINE_ORDERS);
    assert_eq!(commits, EXPECTED_COMPOSITE_PIPELINE_COMMITS);
}

#[derive(Clone, Copy)]
enum LeafPlan {
    Finish(FinishReport),
    Oom,
}

#[derive(Clone)]
struct MultiChildState {
    tracked: TrackedMachine,
    parent: JobId,
    children: Vec<JobId>,
    planned: Vec<LeafPlan>,
    pending_cancel_child: Vec<bool>,
    cancel_pending: Option<CancelReason>,
    parent_cancel_reason: Option<CancelReason>,
    first_halt_seen: Option<TerminalState>,
    any_forced: bool,
}

fn explore_multi_child(state: MultiChildState, explored: &mut usize) {
    state.tracked.probe_premature_commit_gate(state.parent);
    let mut leaf = true;

    for (index, &child) in state.children.iter().enumerate() {
        let phase = state.tracked.phase(child);
        if !phase.is_terminal() {
            leaf = false;
            let mut next = state.clone();
            let (_, effects) = if matches!(phase, JobPhase::Stopping { .. }) {
                next.tracked
                    .apply_event(child, SingleEvent::Finished(FinishReport::Cancelled))
            } else {
                match next.planned[index] {
                    LeafPlan::Oom => next
                        .tracked
                        .apply_event(child, SingleEvent::KernelOomKilled),
                    LeafPlan::Finish(report) => next
                        .tracked
                        .apply_event(child, SingleEvent::Finished(report)),
                }
            };
            let child_terminal = next.tracked.terminal(child);
            next.any_forced |= child_terminal.is_forced();
            if next.first_halt_seen.is_none() && !child_terminal.is_succeeded() {
                next.first_halt_seen = Some(child_terminal);
            }
            next.pending_cancel_child[index] = false;
            for effect in effects {
                if let Effect::CancelChild { child: target, .. } = effect
                    && let Some(pos) = next.children.iter().position(|&c| c == target)
                    && next.tracked.phase(target) == JobPhase::Running
                {
                    next.pending_cancel_child[pos] = true;
                }
            }
            explore_multi_child(next, explored);
        }

        if state.pending_cancel_child[index] && phase == JobPhase::Running {
            leaf = false;
            let mut next = state.clone();
            next.tracked.cancel(child, CancelReason::ParentCancelled);
            next.pending_cancel_child[index] = false;
            explore_multi_child(next, explored);
        }
    }

    if let Some(reason) = state.cancel_pending {
        leaf = false;
        let mut next = state.clone();
        let (ack, effects) = next.tracked.cancel(next.parent, reason);
        next.cancel_pending = None;
        if next.parent_cancel_reason.is_none()
            && matches!(ack, CancelAck::Cancelled | CancelAck::Requested)
        {
            next.parent_cancel_reason = Some(reason);
        }
        for effect in effects {
            if let Effect::CancelChild { child: target, .. } = effect
                && let Some(pos) = next.children.iter().position(|&c| c == target)
                && next.tracked.phase(target) == JobPhase::Running
            {
                next.pending_cancel_child[pos] = true;
            }
        }
        explore_multi_child(next, explored);
    }

    if leaf {
        let mut final_tracked = state.tracked;
        let actual = final_tracked.terminal(state.parent);
        let expected = if let Some(reason) = state.parent_cancel_reason {
            TerminalState::Cancelled(CancelDetail {
                reason,
                forced: state.any_forced,
                budget_note: None,
            })
        } else if let Some(first_halt) = state.first_halt_seen {
            first_halt
        } else {
            TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::Standard))
        };
        assert_eq!(actual, expected);
        final_tracked.verify_leaf_absorption_and_single_take();
        *explored += 1;
    }
}

fn run_multi_child_group<const N: usize>(scenarios: &[[LeafPlan; N]]) -> usize {
    const { assert!(N <= COMPOSITE_MAX_CHILDREN) };
    let mut explored = 0usize;
    for scenario in scenarios {
        for cancel_pending in [
            None,
            Some(CancelReason::UserStop),
            Some(CancelReason::Superseded),
        ] {
            let mut tracked = TrackedMachine::new();
            let session = tracked.open_session();
            let v = Versions::new(1, 0, 0);
            let (parent, _) = tracked.submit(JobSpec::composite(session, v, N));
            let mut children = Vec::with_capacity(N);
            for _ in 0..N {
                let (child, _) = tracked.submit(JobSpec::single(session, v).with_parent(parent));
                tracked.apply_event(child, SingleEvent::Started);
                children.push(child);
            }
            let state = MultiChildState {
                tracked,
                parent,
                children,
                planned: scenario.to_vec(),
                pending_cancel_child: vec![false; N],
                cancel_pending,
                parent_cancel_reason: None,
                first_halt_seen: None,
                any_forced: false,
            };
            explore_multi_child(state, &mut explored);
        }
    }
    explored
}

#[test]
fn composite_multi_child_first_cause_tie_breaking() {
    let outcomes = [
        LeafPlan::Finish(FinishReport::CompletedOk),
        LeafPlan::Finish(FinishReport::SemanticError(SemanticError::ElaborationError)),
        LeafPlan::Finish(FinishReport::NeedsExecRight),
        LeafPlan::Finish(FinishReport::Failed(FailureReason::WorkerCrash)),
        LeafPlan::Finish(FinishReport::Cancelled),
        LeafPlan::Finish(FinishReport::BudgetStop(BudgetKind::Time)),
        LeafPlan::Oom,
    ];

    let mut pairs = Vec::with_capacity(outcomes.len() * outcomes.len());
    for first in outcomes {
        for second in outcomes {
            pairs.push([first, second]);
        }
    }
    let two_child_orders = run_multi_child_group(&pairs);
    assert_eq!(two_child_orders, EXPECTED_COMPOSITE_TWO_CHILD_ORDERS);

    let triples = [
        [
            LeafPlan::Finish(FinishReport::Failed(FailureReason::WorkerCrash)),
            LeafPlan::Oom,
            LeafPlan::Finish(FinishReport::Cancelled),
        ],
        [
            LeafPlan::Finish(FinishReport::BudgetStop(BudgetKind::Time)),
            LeafPlan::Finish(FinishReport::BudgetStop(BudgetKind::Output)),
            LeafPlan::Finish(FinishReport::Failed(FailureReason::ProtocolError)),
        ],
        [
            LeafPlan::Finish(FinishReport::SemanticError(SemanticError::ElaborationError)),
            LeafPlan::Finish(FinishReport::Failed(FailureReason::WorkerCrash)),
            LeafPlan::Oom,
        ],
        [
            LeafPlan::Finish(FinishReport::NeedsExecRight),
            LeafPlan::Finish(FinishReport::Failed(FailureReason::WorkerCrash)),
            LeafPlan::Finish(FinishReport::Cancelled),
        ],
        [
            LeafPlan::Finish(FinishReport::CompletedOk),
            LeafPlan::Finish(FinishReport::Failed(FailureReason::WorkerCrash)),
            LeafPlan::Finish(FinishReport::BudgetStop(BudgetKind::Time)),
        ],
        [
            LeafPlan::Finish(FinishReport::CompletedOk),
            LeafPlan::Finish(FinishReport::CompletedOk),
            LeafPlan::Finish(FinishReport::CompletedOk),
        ],
    ];
    let three_child_orders = run_multi_child_group(&triples);
    assert_eq!(three_child_orders, EXPECTED_COMPOSITE_THREE_CHILD_ORDERS);
}

#[derive(Clone)]
struct CompositeBudgetState {
    tracked: TrackedMachine,
    parent: JobId,
    children: [JobId; 2],
    planned: [FinishReport; 2],
    budget_left: Option<BudgetKind>,
    cancel_left: Option<CancelReason>,
    grace_left: bool,
    gate_done: bool,
    reached_gate: bool,
    parent_cancel: Option<CancelReason>,
    parent_budget: Option<BudgetKind>,
    parent_budget_note: Option<BudgetKind>,
    first_halt: Option<TerminalState>,
    any_forced: bool,
    committed: bool,
}

fn explore_composite_budget(
    state: CompositeBudgetState,
    explored: &mut usize,
    terminals: &mut [usize; 4],
) {
    state.tracked.probe_premature_commit_gate(state.parent);
    let mut leaf = true;
    let p_phase = state.tracked.phase(state.parent);

    for (index, &child) in state.children.iter().enumerate() {
        let cp = state.tracked.phase(child);
        if !cp.is_terminal() {
            leaf = false;
            let mut next = state.clone();
            let (_, effects) = match cp {
                JobPhase::Stopping {
                    grace_expired: true,
                    ..
                } => next.tracked.apply_event(child, SingleEvent::ForcedKill),
                JobPhase::Stopping { .. } => next
                    .tracked
                    .apply_event(child, SingleEvent::Finished(FinishReport::Cancelled)),
                _ => next
                    .tracked
                    .apply_event(child, SingleEvent::Finished(next.planned[index])),
            };
            next.tracked.dispatch_tree_effects(&effects);
            let ct = next.tracked.terminal(child);
            next.any_forced |= ct.is_forced();
            if next.first_halt.is_none()
                && next.parent_cancel.is_none()
                && next.parent_budget.is_none()
                && !ct.is_succeeded()
            {
                next.first_halt = Some(ct);
            }
            if next.tracked.phase(next.parent) == JobPhase::AwaitingCommitGate {
                next.reached_gate = true;
            }
            explore_composite_budget(next, explored, terminals);
        }
    }

    if let Some(kind) = state.budget_left {
        leaf = false;
        let mut next = state.clone();
        let (outcome, effects) = next
            .tracked
            .apply_event(next.parent, SingleEvent::BudgetExceeded(kind));
        next.tracked.dispatch_tree_effects(&effects);
        next.budget_left = None;
        if outcome == EventOutcome::Applied {
            if next.parent_cancel.is_some() {
                next.parent_budget_note = next.parent_budget_note.or(Some(kind));
            } else if next.parent_budget.is_none() && next.first_halt.is_none() {
                next.parent_budget = Some(kind);
                next.parent_budget_note = Some(kind);
            }
        }
        explore_composite_budget(next, explored, terminals);
    }

    if let Some(reason) = state.cancel_left {
        leaf = false;
        let mut next = state.clone();
        let (ack, effects) = next.tracked.cancel(next.parent, reason);
        next.tracked.dispatch_tree_effects(&effects);
        next.cancel_left = None;
        if next.parent_cancel.is_none()
            && matches!(ack, CancelAck::Cancelled | CancelAck::Requested)
        {
            next.parent_cancel = Some(reason);
        }
        explore_composite_budget(next, explored, terminals);
    }

    if state.grace_left
        && matches!(
            p_phase,
            JobPhase::Stopping {
                grace_expired: false,
                ..
            }
        )
    {
        leaf = false;
        let mut next = state.clone();
        let (_, effects) = next
            .tracked
            .apply_event(next.parent, SingleEvent::GraceExpired);
        next.tracked.dispatch_tree_effects(&effects);
        next.grace_left = false;
        explore_composite_budget(next, explored, terminals);
    }

    if !state.gate_done
        && (p_phase == JobPhase::AwaitingCommitGate
            || (state.reached_gate && p_phase.is_terminal()))
    {
        leaf = false;
        let mut next = state.clone();
        let (outcome, _) = next.tracked.commit_gate(next.parent);
        if outcome == EventOutcome::Applied {
            next.committed = true;
        }
        next.gate_done = true;
        explore_composite_budget(next, explored, terminals);
    }

    if leaf {
        let mut final_tracked = state.tracked;
        let actual = final_tracked.terminal(state.parent);
        let expected = if let Some(reason) = state.parent_cancel {
            TerminalState::Cancelled(CancelDetail {
                reason,
                forced: state.any_forced,
                budget_note: state.parent_budget_note,
            })
        } else if let Some(kind) = state.parent_budget {
            TerminalState::ResourceExhausted(ExhaustionDetail {
                kind,
                forced: state.any_forced,
            })
        } else if state.committed {
            TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::CheckCommitted))
        } else {
            state.first_halt.expect("halting child cause")
        };
        assert_eq!(actual, expected);
        final_tracked.verify_leaf_absorption_and_single_take();
        terminals[terminal_bucket(actual)] += 1;
        *explored += 1;
    }
}

#[test]
fn composite_parent_budget_grace_and_cancel_races() {
    let child_plans = [
        [FinishReport::CompletedOk, FinishReport::CompletedOk],
        [
            FinishReport::CompletedOk,
            FinishReport::Failed(FailureReason::WorkerCrash),
        ],
        [
            FinishReport::SemanticError(SemanticError::ElaborationError),
            FinishReport::CompletedOk,
        ],
    ];

    let mut explored = 0usize;
    let mut terminals = [0usize; 4];

    for planned in child_plans {
        for budget_kind in [BudgetKind::Time, BudgetKind::Memory, BudgetKind::Output] {
            for cancel_left in [
                None,
                Some(CancelReason::UserStop),
                Some(CancelReason::Superseded),
            ] {
                let mut tracked = TrackedMachine::new();
                let session = tracked.open_session();
                let v = Versions::new(1, 0, 0);
                let (parent, _) = tracked.submit(JobSpec::check_parent(session, v, 2));
                let (c0, _) = tracked.submit(JobSpec::single(session, v).with_parent(parent));
                let (c1, _) = tracked.submit(JobSpec::single(session, v).with_parent(parent));
                tracked.apply_event(c0, SingleEvent::Started);
                tracked.apply_event(c1, SingleEvent::Started);
                let state = CompositeBudgetState {
                    tracked,
                    parent,
                    children: [c0, c1],
                    planned,
                    budget_left: Some(budget_kind),
                    cancel_left,
                    grace_left: true,
                    gate_done: false,
                    reached_gate: false,
                    parent_cancel: None,
                    parent_budget: None,
                    parent_budget_note: None,
                    first_halt: None,
                    any_forced: false,
                    committed: false,
                };
                explore_composite_budget(state, &mut explored, &mut terminals);
            }
        }
    }

    assert_eq!(explored, EXPECTED_COMPOSITE_BUDGET_ORDERS);
    assert_eq!(terminals, EXPECTED_COMPOSITE_BUDGET_TERMINALS);
    assert!(terminals.iter().all(|&count| count > 0));
}

#[derive(Clone)]
struct DepthTwoState {
    tracked: TrackedMachine,
    root: JobId,
    mids: [JobId; 2],
    leaves: [JobId; COMPOSITE_MAX_CHILDREN],
    planned: [LeafPlan; COMPOSITE_MAX_CHILDREN],
    cancel_pending: Option<CancelReason>,
    gate_done: bool,
    reached_gate: bool,
    root_cancel: Option<CancelReason>,
    root_first_halt: Option<TerminalState>,
    root_forced: bool,
    committed: bool,
}

fn explore_depth_two(state: DepthTwoState, explored: &mut usize) {
    state.tracked.probe_premature_commit_gate(state.root);
    let mut leaf = true;

    for (index, &leaf_id) in state.leaves.iter().enumerate() {
        let lp = state.tracked.phase(leaf_id);
        if !lp.is_terminal() {
            leaf = false;
            let mut next = state.clone();
            let pre_mid_term = [
                next.tracked.is_terminal(next.mids[0]),
                next.tracked.is_terminal(next.mids[1]),
            ];
            let (_, effects) = if matches!(lp, JobPhase::Stopping { .. }) {
                next.tracked
                    .apply_event(leaf_id, SingleEvent::Finished(FinishReport::Cancelled))
            } else {
                match next.planned[index] {
                    LeafPlan::Oom => next
                        .tracked
                        .apply_event(leaf_id, SingleEvent::KernelOomKilled),
                    LeafPlan::Finish(report) => next
                        .tracked
                        .apply_event(leaf_id, SingleEvent::Finished(report)),
                }
            };
            next.tracked.dispatch_tree_effects(&effects);
            for (mi, &mid) in next.mids.iter().enumerate() {
                if !pre_mid_term[mi] && next.tracked.is_terminal(mid) {
                    let mt = next.tracked.terminal(mid);
                    next.root_forced |= mt.is_forced();
                    if next.root_first_halt.is_none()
                        && next.root_cancel.is_none()
                        && !mt.is_succeeded()
                    {
                        next.root_first_halt = Some(mt);
                    }
                }
            }
            if next.tracked.phase(next.root) == JobPhase::AwaitingCommitGate {
                next.reached_gate = true;
            }
            explore_depth_two(next, explored);
        }
    }

    if let Some(reason) = state.cancel_pending {
        leaf = false;
        let mut next = state.clone();
        let (ack, effects) = next.tracked.cancel(next.root, reason);
        next.tracked.dispatch_tree_effects(&effects);
        next.cancel_pending = None;
        if next.root_cancel.is_none() && matches!(ack, CancelAck::Cancelled | CancelAck::Requested)
        {
            next.root_cancel = Some(reason);
        }
        explore_depth_two(next, explored);
    }

    let rp = state.tracked.phase(state.root);
    if !state.gate_done
        && (rp == JobPhase::AwaitingCommitGate || (state.reached_gate && rp.is_terminal()))
    {
        leaf = false;
        let mut next = state.clone();
        let (outcome, _) = next.tracked.commit_gate(next.root);
        if outcome == EventOutcome::Applied {
            next.committed = true;
        }
        next.gate_done = true;
        explore_depth_two(next, explored);
    }

    if leaf {
        let mut final_tracked = state.tracked;
        let actual = final_tracked.terminal(state.root);
        let expected = if let Some(reason) = state.root_cancel {
            TerminalState::Cancelled(CancelDetail {
                reason,
                forced: state.root_forced,
                budget_note: None,
            })
        } else if state.committed {
            TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::CheckCommitted))
        } else {
            state.root_first_halt.expect("halting subtree cause")
        };
        assert_eq!(actual, expected);
        final_tracked.verify_leaf_absorption_and_single_take();
        let root_seq = final_tracked.terminal_seq(state.root);
        let mid1_seq = final_tracked.terminal_seq(state.mids[0]);
        let mid2_seq = final_tracked.terminal_seq(state.mids[1]);
        let l0_seq = final_tracked.terminal_seq(state.leaves[0]);
        let l1_seq = final_tracked.terminal_seq(state.leaves[1]);
        let l2_seq = final_tracked.terminal_seq(state.leaves[2]);
        assert!(l0_seq < mid1_seq && mid1_seq < root_seq);
        assert!(l1_seq < mid1_seq && mid1_seq < root_seq);
        assert!(l2_seq < mid2_seq && mid2_seq < root_seq);
        *explored += 1;
    }
}

#[derive(Clone)]
struct DepthThreeState {
    tracked: TrackedMachine,
    chain: [JobId; 4],
    plan: LeafPlan,
    cancel_pending: Option<CancelReason>,
    gate_done: bool,
    reached_gate: bool,
    root_cancel: Option<CancelReason>,
    leaf_terminal: Option<TerminalState>,
    committed: bool,
}

fn explore_depth_three(state: DepthThreeState, explored: &mut usize) {
    let mut is_leaf = true;
    let [root, mid1, mid2, leaf_id] = state.chain;
    state.tracked.probe_premature_commit_gate(root);
    let lp = state.tracked.phase(leaf_id);

    if lp == JobPhase::Queued {
        is_leaf = false;
        let mut next = state.clone();
        next.tracked.apply_event(leaf_id, SingleEvent::Started);
        explore_depth_three(next, explored);
    } else if !lp.is_terminal() {
        is_leaf = false;
        let mut next = state.clone();
        let (_, effects) = if matches!(lp, JobPhase::Stopping { .. }) {
            next.tracked
                .apply_event(leaf_id, SingleEvent::Finished(FinishReport::Cancelled))
        } else {
            match next.plan {
                LeafPlan::Oom => next
                    .tracked
                    .apply_event(leaf_id, SingleEvent::KernelOomKilled),
                LeafPlan::Finish(report) => next
                    .tracked
                    .apply_event(leaf_id, SingleEvent::Finished(report)),
            }
        };
        next.tracked.dispatch_tree_effects(&effects);
        next.leaf_terminal = Some(next.tracked.terminal(leaf_id));
        if next.tracked.phase(root) == JobPhase::AwaitingCommitGate {
            next.reached_gate = true;
        }
        explore_depth_three(next, explored);
    }

    if let Some(reason) = state.cancel_pending {
        is_leaf = false;
        let mut next = state.clone();
        let (ack, effects) = next.tracked.cancel(root, reason);
        next.tracked.dispatch_tree_effects(&effects);
        next.cancel_pending = None;
        if next.root_cancel.is_none() && matches!(ack, CancelAck::Cancelled | CancelAck::Requested)
        {
            next.root_cancel = Some(reason);
        }
        if next.tracked.is_terminal(leaf_id) {
            next.leaf_terminal = Some(next.tracked.terminal(leaf_id));
        }
        explore_depth_three(next, explored);
    }

    let rp = state.tracked.phase(root);
    if !state.gate_done
        && (rp == JobPhase::AwaitingCommitGate || (state.reached_gate && rp.is_terminal()))
    {
        is_leaf = false;
        let mut next = state.clone();
        let (outcome, _) = next.tracked.commit_gate(root);
        if outcome == EventOutcome::Applied {
            next.committed = true;
        }
        next.gate_done = true;
        explore_depth_three(next, explored);
    }

    if is_leaf {
        let mut final_tracked = state.tracked;
        let actual = final_tracked.terminal(root);
        let expected = if let Some(reason) = state.root_cancel {
            TerminalState::Cancelled(CancelDetail {
                reason,
                forced: state.leaf_terminal.is_some_and(TerminalState::is_forced),
                budget_note: None,
            })
        } else if state.committed {
            TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::CheckCommitted))
        } else {
            state.leaf_terminal.expect("leaf terminal")
        };
        assert_eq!(actual, expected);
        final_tracked.verify_leaf_absorption_and_single_take();
        let s_leaf = final_tracked.terminal_seq(leaf_id);
        let s_mid2 = final_tracked.terminal_seq(mid2);
        let s_mid1 = final_tracked.terminal_seq(mid1);
        let s_root = final_tracked.terminal_seq(root);
        assert!(s_leaf < s_mid2 && s_mid2 < s_mid1 && s_mid1 < s_root);
        *explored += 1;
    }
}

#[test]
fn composite_depth_two_and_depth_three_trees() {
    let depth_two_scenarios: [[LeafPlan; COMPOSITE_MAX_CHILDREN]; 4] = [
        [
            LeafPlan::Finish(FinishReport::CompletedOk),
            LeafPlan::Finish(FinishReport::CompletedOk),
            LeafPlan::Finish(FinishReport::CompletedOk),
        ],
        [
            LeafPlan::Finish(FinishReport::Failed(FailureReason::WorkerCrash)),
            LeafPlan::Oom,
            LeafPlan::Finish(FinishReport::CompletedOk),
        ],
        [
            LeafPlan::Finish(FinishReport::NeedsExecRight),
            LeafPlan::Finish(FinishReport::CompletedOk),
            LeafPlan::Finish(FinishReport::Failed(FailureReason::ProtocolError)),
        ],
        [
            LeafPlan::Finish(FinishReport::CompletedOk),
            LeafPlan::Finish(FinishReport::SemanticError(SemanticError::ElaborationError)),
            LeafPlan::Finish(FinishReport::Cancelled),
        ],
    ];

    let mut depth_two_explored = 0usize;
    for planned in depth_two_scenarios {
        for cancel_pending in [
            None,
            Some(CancelReason::UserStop),
            Some(CancelReason::Superseded),
        ] {
            let mut tracked = TrackedMachine::new();
            let session = tracked.open_session();
            let v = Versions::new(1, 0, 0);
            let (root, _) = tracked.submit(JobSpec::check_parent(session, v, 2));
            let (mid1, _) = tracked.submit(JobSpec::composite(session, v, 2).with_parent(root));
            let (mid2, _) = tracked.submit(JobSpec::composite(session, v, 1).with_parent(root));
            let (l0, _) = tracked.submit(JobSpec::single(session, v).with_parent(mid1));
            let (l1, _) = tracked.submit(JobSpec::single(session, v).with_parent(mid1));
            let (l2, _) = tracked.submit(JobSpec::single(session, v).with_parent(mid2));
            for leaf in [l0, l1, l2] {
                assert_eq!(depth(tracked.inner(), leaf), Some(COMPOSITE_MAX_DEPTH));
                tracked.apply_event(leaf, SingleEvent::Started);
            }
            let state = DepthTwoState {
                tracked,
                root,
                mids: [mid1, mid2],
                leaves: [l0, l1, l2],
                planned,
                cancel_pending,
                gate_done: false,
                reached_gate: false,
                root_cancel: None,
                root_first_halt: None,
                root_forced: false,
                committed: false,
            };
            explore_depth_two(state, &mut depth_two_explored);
        }
    }
    assert_eq!(depth_two_explored, EXPECTED_COMPOSITE_DEPTH_TWO_ORDERS);

    let depth_three_outcomes = [
        LeafPlan::Finish(FinishReport::CompletedOk),
        LeafPlan::Finish(FinishReport::SemanticError(SemanticError::ElaborationError)),
        LeafPlan::Finish(FinishReport::NeedsExecRight),
        LeafPlan::Finish(FinishReport::Failed(FailureReason::WorkerCrash)),
        LeafPlan::Finish(FinishReport::Cancelled),
        LeafPlan::Oom,
    ];
    let mut depth_three_explored = 0usize;
    for plan in depth_three_outcomes {
        for cancel_pending in [
            None,
            Some(CancelReason::UserStop),
            Some(CancelReason::Superseded),
        ] {
            let mut tracked = TrackedMachine::new();
            let session = tracked.open_session();
            let v = Versions::new(1, 0, 0);
            let (root, _) = tracked.submit(JobSpec::check_parent(session, v, 1));
            let (mid1, _) = tracked.submit(JobSpec::composite(session, v, 1).with_parent(root));
            let (mid2, _) = tracked.submit(JobSpec::composite(session, v, 1).with_parent(mid1));
            let (leaf_id, _) = tracked.submit(JobSpec::single(session, v).with_parent(mid2));
            assert_eq!(depth(tracked.inner(), leaf_id), Some(3));

            let state = DepthThreeState {
                tracked,
                chain: [root, mid1, mid2, leaf_id],
                plan,
                cancel_pending,
                gate_done: false,
                reached_gate: false,
                root_cancel: None,
                leaf_terminal: None,
                committed: false,
            };
            explore_depth_three(state, &mut depth_three_explored);
        }
    }
    assert_eq!(depth_three_explored, EXPECTED_COMPOSITE_DEPTH_THREE_ORDERS);
}
