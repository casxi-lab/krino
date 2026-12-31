//! Bounded exhaustive interleaving verification for single/two-job races and
//! parent-child composite trees.
//!
//! Every test asserts all five job invariants at every transition and asserts
//! the exact deterministic number of explored event orders against named
//! constants.

#![forbid(unsafe_code)]

use krino_job::{
    BudgetKind, CancelReason, CompletedOutcome, CompletionKind, Effect, EventOutcome,
    FailureReason, FinishReport, JobId, JobMachine, JobPhase, JobSpec, SemanticError, SessionId,
    SingleEvent, TerminalState, Versions, depth,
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

const EXPECTED_SINGLE_RACE_BY_JOBS: [usize; SINGLE_RACE_JOBS] = [57, 11_235];
const EXPECTED_SINGLE_RACE_TOTAL: usize = 11_292;
const EXPECTED_SINGLE_RACE_TERMINALS: [usize; 4] = [4_591, 800, 17_136, 0];

const EXPECTED_SINGLE_BUDGET_OOM_ORDERS: usize = 305;
const EXPECTED_SINGLE_BUDGET_OOM_TERMINALS: [usize; 4] = [36, 18, 188, 63];

const EXPECTED_COMPOSITE_PIPELINE_ORDERS: usize = 125;
const EXPECTED_COMPOSITE_PIPELINE_COMMITS: usize = 3;

const EXPECTED_COMPOSITE_TWO_CHILD_ORDERS: usize = 2_478;
const EXPECTED_COMPOSITE_THREE_CHILD_ORDERS: usize = 4_718;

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

fn assert_all_invariants(machine: &JobMachine) {
    for id in machine.job_ids() {
        let phase = machine.phase(id).expect("registered job");
        let cancel_accepted = machine.cancel_accepted(id).expect("registered job");
        let submits = machine.submit_effects(id).expect("registered job");

        // Invariant 3: accepted cancel never terminates as Completed.
        if cancel_accepted && let Some(terminal) = phase.terminal() {
            assert!(
                !terminal.is_completed(),
                "cancel accepted on {id}: {terminal:?}"
            );
            assert!(
                matches!(terminal, TerminalState::Cancelled(_)),
                "cancel accepted on {id} yielded {terminal:?}"
            );
        }

        // Invariant 4: check conclusion submitted at most once and only on CheckCommitted.
        assert!(
            submits <= 1,
            "multiple check submissions on {id}: {submits}"
        );
        if submits == 1 {
            assert!(
                phase
                    .terminal()
                    .is_some_and(TerminalState::is_check_committed),
                "check submission without CheckCommitted terminal on {id}: {phase:?}"
            );
        }

        // Invariant 5: parent terminal strictly after every created child terminal.
        if phase.is_terminal() {
            let parent_seq = machine.terminal_seq(id).expect("parent terminal seq");
            let children = machine.children(id).expect("children slice");
            for &child in children {
                assert!(
                    machine.is_terminal(child),
                    "parent {id} reached terminal before child {child}"
                );
                let child_seq = machine.terminal_seq(child).expect("child terminal seq");
                assert!(
                    child_seq < parent_seq,
                    "child {child} seq {child_seq} not strictly before parent {id} seq {parent_seq}"
                );
            }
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

#[derive(Clone)]
struct MultiJobState {
    machine: JobMachine,
    session: SessionId,
    source_version: u64,
    num_jobs: usize,
    planned: Vec<FinishReport>,
    ids: Vec<JobId>,
    started: Vec<bool>,
    finished: Vec<bool>,
    cancels_left: Vec<usize>,
    version_changes_left: usize,
}

fn explore_multi_job(
    state: MultiJobState,
    by_jobs: &mut [usize; SINGLE_RACE_JOBS],
    terminals: &mut [usize; 4],
) {
    let mut leaf = true;
    let submitted = state.ids.len();

    if submitted < state.num_jobs {
        leaf = false;
        let mut next = state.clone();
        let (id, _) = next
            .machine
            .submit(JobSpec::single(
                next.session,
                Versions::new(next.source_version, 0, 0),
            ))
            .expect("submit");
        next.ids.push(id);
        assert_all_invariants(&next.machine);
        explore_multi_job(next, by_jobs, terminals);
    }

    for j in 0..submitted {
        if !state.started[j] {
            leaf = false;
            let mut next = state.clone();
            next.machine.apply_event(next.ids[j], SingleEvent::Started);
            next.started[j] = true;
            assert_all_invariants(&next.machine);
            explore_multi_job(next, by_jobs, terminals);
        } else if !state.finished[j] {
            leaf = false;
            let mut next = state.clone();
            let report = next.planned[j];
            next.machine
                .apply_event(next.ids[j], SingleEvent::Finished(report));
            next.finished[j] = true;
            assert_all_invariants(&next.machine);
            explore_multi_job(next, by_jobs, terminals);
        }

        if state.cancels_left[j] > 0 {
            leaf = false;
            let mut next = state.clone();
            next.machine.cancel(next.ids[j], CancelReason::UserStop);
            next.cancels_left[j] -= 1;
            assert_all_invariants(&next.machine);
            explore_multi_job(next, by_jobs, terminals);
        }
    }

    if state.version_changes_left > 0 && submitted > 0 {
        leaf = false;
        let mut next = state.clone();
        next.source_version += 1;
        next.machine
            .advance_versions(next.session, Versions::new(next.source_version, 0, 0));
        next.version_changes_left -= 1;
        assert_all_invariants(&next.machine);
        explore_multi_job(next, by_jobs, terminals);
    }

    if leaf {
        let mut final_machine = state.machine;
        for &id in &state.ids {
            let terminal = final_machine.terminal(id).expect("terminal job");
            let before_late = final_machine.late_dropped(id).expect("late_dropped");
            let (outcome, effects) = final_machine.apply_event(id, SingleEvent::LateMessage);
            assert_eq!(outcome, EventOutcome::Drop);
            assert!(effects.is_empty());
            assert_eq!(final_machine.late_dropped(id), Some(before_late + 1));
            assert_eq!(final_machine.take_terminal(id), Some(terminal));
            assert_eq!(final_machine.take_terminal(id), None);
            terminals[terminal_bucket(terminal)] += 1;
        }
        assert_all_invariants(&final_machine);
        by_jobs[state.num_jobs - 1] += 1;
    }
}

#[test]
fn single_and_two_job_cancel_supersede_races() {
    let finishes = [
        FinishReport::CompletedOk,
        FinishReport::SemanticError(SemanticError::ElaborationError),
        FinishReport::Failed(FailureReason::WorkerCrash),
    ];
    let mut by_jobs = [0usize; SINGLE_RACE_JOBS];
    let mut terminals = [0usize; 4];

    for num_jobs in 1..=SINGLE_RACE_JOBS {
        for cancels in choices(num_jobs, SINGLE_MAX_CANCELS_PER_JOB) {
            for version_changes in 0..=SINGLE_MAX_VERSION_CHANGES {
                for first_finish in finishes {
                    let planned = if num_jobs == 1 {
                        vec![first_finish]
                    } else {
                        vec![first_finish, FinishReport::CompletedOk]
                    };
                    let mut machine = JobMachine::new();
                    let session = machine.open_session().expect("session");
                    let state = MultiJobState {
                        machine,
                        session,
                        source_version: 1,
                        num_jobs,
                        planned,
                        ids: Vec::new(),
                        started: vec![false; num_jobs],
                        finished: vec![false; num_jobs],
                        cancels_left: cancels.clone(),
                        version_changes_left: version_changes,
                    };
                    explore_multi_job(state, &mut by_jobs, &mut terminals);
                }
            }
        }
    }

    let explored: usize = by_jobs.iter().sum();
    assert_eq!(by_jobs, EXPECTED_SINGLE_RACE_BY_JOBS);
    assert_eq!(explored, EXPECTED_SINGLE_RACE_TOTAL);
    assert_eq!(terminals, EXPECTED_SINGLE_RACE_TERMINALS);
}

#[derive(Clone, Copy)]
enum SingleEndKind {
    Finish(FinishReport),
    Oom,
    GraceKill,
}

#[derive(Clone)]
struct SingleBudgetState {
    machine: JobMachine,
    job: JobId,
    started: bool,
    cancel_pending: Option<CancelReason>,
    budget_pending: Option<BudgetKind>,
    end_kind: SingleEndKind,
    grace_sent: bool,
    ended: bool,
}

fn explore_single_budget(
    state: SingleBudgetState,
    explored: &mut usize,
    terminals: &mut [usize; 4],
) {
    let mut leaf = true;

    if !state.started {
        leaf = false;
        let mut next = state.clone();
        next.machine.apply_event(next.job, SingleEvent::Started);
        next.started = true;
        assert_all_invariants(&next.machine);
        explore_single_budget(next, explored, terminals);
    }

    if let Some(reason) = state.cancel_pending {
        leaf = false;
        let mut next = state.clone();
        next.machine.cancel(next.job, reason);
        next.cancel_pending = None;
        assert_all_invariants(&next.machine);
        explore_single_budget(next, explored, terminals);
    }

    if state.started
        && let Some(kind) = state.budget_pending
    {
        leaf = false;
        let mut next = state.clone();
        next.machine
            .apply_event(next.job, SingleEvent::BudgetExceeded(kind));
        next.budget_pending = None;
        assert_all_invariants(&next.machine);
        explore_single_budget(next, explored, terminals);
    }

    if state.started && !state.ended {
        match state.end_kind {
            SingleEndKind::Finish(report) => {
                leaf = false;
                let mut next = state.clone();
                next.machine
                    .apply_event(next.job, SingleEvent::Finished(report));
                next.ended = true;
                assert_all_invariants(&next.machine);
                explore_single_budget(next, explored, terminals);
            }
            SingleEndKind::Oom => {
                leaf = false;
                let mut next = state.clone();
                next.machine
                    .apply_event(next.job, SingleEvent::KernelOomKilled);
                next.ended = true;
                assert_all_invariants(&next.machine);
                explore_single_budget(next, explored, terminals);
            }
            SingleEndKind::GraceKill => {
                let phase = state.machine.phase(state.job).expect("job phase");
                if state.grace_sent {
                    leaf = false;
                    let mut next = state.clone();
                    next.machine.apply_event(next.job, SingleEvent::ForcedKill);
                    next.ended = true;
                    assert_all_invariants(&next.machine);
                    explore_single_budget(next, explored, terminals);
                } else if matches!(phase, JobPhase::Stopping { .. } | JobPhase::Terminal(_)) {
                    leaf = false;
                    let mut next = state.clone();
                    next.machine
                        .apply_event(next.job, SingleEvent::GraceExpired);
                    next.grace_sent = true;
                    assert_all_invariants(&next.machine);
                    explore_single_budget(next, explored, terminals);
                }
            }
        }
    }

    if leaf {
        let mut final_machine = state.machine;
        let terminal = final_machine.terminal(state.job).expect("terminal");
        let before_late = final_machine.late_dropped(state.job).expect("late_dropped");
        let (outcome, effects) = final_machine.apply_event(state.job, SingleEvent::LateMessage);
        assert_eq!(outcome, EventOutcome::Drop);
        assert!(effects.is_empty());
        assert_eq!(final_machine.late_dropped(state.job), Some(before_late + 1));
        assert_eq!(final_machine.take_terminal(state.job), Some(terminal));
        assert_eq!(final_machine.take_terminal(state.job), None);
        assert_all_invariants(&final_machine);
        terminals[terminal_bucket(terminal)] += 1;
        *explored += 1;
    }
}

#[test]
fn single_job_budget_grace_kill_oom_races() {
    let cancel_kinds = [
        None,
        Some(CancelReason::UserStop),
        Some(CancelReason::Superseded),
    ];
    let budget_kinds = [
        None,
        Some(BudgetKind::Time),
        Some(BudgetKind::Memory),
        Some(BudgetKind::Output),
    ];
    let mut explored = 0usize;
    let mut terminals = [0usize; 4];

    for cancel_pending in cancel_kinds {
        for budget_pending in budget_kinds {
            let mut ends = vec![
                SingleEndKind::Finish(FinishReport::CompletedOk),
                SingleEndKind::Finish(FinishReport::SemanticError(SemanticError::CheckerRejected)),
                SingleEndKind::Finish(FinishReport::Failed(FailureReason::WorkerCrash)),
                SingleEndKind::Oom,
            ];
            if cancel_pending.is_some() || budget_pending.is_some() {
                ends.push(SingleEndKind::GraceKill);
            }
            for end_kind in ends {
                let mut machine = JobMachine::new();
                let session = machine.open_session().expect("session");
                let (job, _) = machine
                    .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
                    .expect("submit");
                let state = SingleBudgetState {
                    machine,
                    job,
                    started: false,
                    cancel_pending,
                    budget_pending,
                    end_kind,
                    grace_sent: false,
                    ended: false,
                };
                explore_single_budget(state, &mut explored, &mut terminals);
            }
        }
    }

    assert_eq!(explored, EXPECTED_SINGLE_BUDGET_OOM_ORDERS);
    assert_eq!(terminals, EXPECTED_SINGLE_BUDGET_OOM_TERMINALS);
    assert!(terminals.iter().all(|&count| count > 0));
}

#[derive(Clone)]
struct PipelineState {
    machine: JobMachine,
    session: SessionId,
    parent: JobId,
    spawned: usize,
    active_child: Option<JobId>,
    cancel_pending: Option<CancelReason>,
    child_cancel_pending: bool,
    gate_done: bool,
    reached_gate: bool,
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
    let mut leaf = true;
    let p_phase = state.machine.phase(state.parent).expect("parent phase");

    if matches!(p_phase, JobPhase::Queued | JobPhase::Running)
        && state.active_child.is_none()
        && state.spawned < COMPOSITE_MAX_CHILDREN
    {
        leaf = false;
        let mut next = state.clone();
        let (child, _) = next
            .machine
            .submit(JobSpec::single(next.session, Versions::new(1, 0, 0)).with_parent(next.parent))
            .expect("spawn child");
        next.spawned += 1;
        next.active_child = Some(child);
        next.child_cancel_pending = false;
        assert_all_invariants(&next.machine);
        explore_pipeline(next, explored, commits);
    }

    if let Some(child) = state.active_child {
        let c_phase = state.machine.phase(child).expect("child phase");
        match c_phase {
            JobPhase::Queued => {
                leaf = false;
                let mut next = state.clone();
                next.machine.apply_event(child, SingleEvent::Started);
                assert_all_invariants(&next.machine);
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
                    next.machine
                        .apply_event(child, SingleEvent::Finished(report));
                    next.active_child = None;
                    next.child_cancel_pending = false;
                    if next.machine.phase(next.parent) == Some(JobPhase::AwaitingCommitGate) {
                        next.reached_gate = true;
                    }
                    assert_all_invariants(&next.machine);
                    explore_pipeline(next, explored, commits);
                }
            }
            JobPhase::AwaitingCommitGate | JobPhase::Terminal(_) => {}
        }

        if state.child_cancel_pending && !c_phase.is_terminal() {
            leaf = false;
            let mut next = state.clone();
            next.machine.cancel(child, CancelReason::ParentCancelled);
            next.child_cancel_pending = false;
            if next.machine.is_terminal(child) {
                next.active_child = None;
            }
            assert_all_invariants(&next.machine);
            explore_pipeline(next, explored, commits);
        }
    }

    if let Some(reason) = state.cancel_pending {
        leaf = false;
        let mut next = state.clone();
        let (_, effects) = next.machine.cancel(next.parent, reason);
        next.cancel_pending = None;
        if effects
            .iter()
            .any(|e| matches!(e, Effect::CancelChild { .. }))
        {
            next.child_cancel_pending = true;
        }
        assert_all_invariants(&next.machine);
        explore_pipeline(next, explored, commits);
    }

    if !state.gate_done
        && (p_phase == JobPhase::AwaitingCommitGate
            || (state.reached_gate && p_phase.is_terminal()))
    {
        leaf = false;
        let mut next = state.clone();
        next.machine.commit_gate(next.parent);
        next.gate_done = true;
        assert_all_invariants(&next.machine);
        explore_pipeline(next, explored, commits);
    }

    if leaf {
        assert!(state.machine.is_terminal(state.parent));
        assert_all_invariants(&state.machine);
        if state.machine.submit_effects(state.parent) == Some(1) {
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
        let mut machine = JobMachine::new();
        let session = machine.open_session().expect("session");
        let (parent, _) = machine
            .submit(JobSpec::check_parent(
                session,
                Versions::new(1, 0, 0),
                COMPOSITE_MAX_CHILDREN,
            ))
            .expect("parent");
        let state = PipelineState {
            machine,
            session,
            parent,
            spawned: 0,
            active_child: None,
            cancel_pending,
            child_cancel_pending: false,
            gate_done: false,
            reached_gate: false,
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
    machine: JobMachine,
    parent: JobId,
    children: Vec<JobId>,
    planned: Vec<LeafPlan>,
    pending_cancel_child: Vec<bool>,
    cancel_pending: Option<CancelReason>,
    first_halt_seen: Option<TerminalState>,
}

fn explore_multi_child(state: MultiChildState, explored: &mut usize) {
    let mut leaf = true;

    for (index, &child) in state.children.iter().enumerate() {
        let phase = state.machine.phase(child).expect("child phase");
        if !phase.is_terminal() {
            leaf = false;
            let mut next = state.clone();
            let (_, effects) = if matches!(phase, JobPhase::Stopping { .. }) {
                next.machine
                    .apply_event(child, SingleEvent::Finished(FinishReport::Cancelled))
            } else {
                match next.planned[index] {
                    LeafPlan::Oom => next
                        .machine
                        .apply_event(child, SingleEvent::KernelOomKilled),
                    LeafPlan::Finish(report) => next
                        .machine
                        .apply_event(child, SingleEvent::Finished(report)),
                }
            };
            assert_all_invariants(&next.machine);
            let child_terminal = next.machine.terminal(child).expect("child terminal");
            if next.first_halt_seen.is_none() && !child_terminal.is_succeeded() {
                next.first_halt_seen = Some(child_terminal);
            }
            next.pending_cancel_child[index] = false;
            for effect in effects {
                if let Effect::CancelChild { child: target, .. } = effect
                    && let Some(pos) = next.children.iter().position(|&c| c == target)
                    && next.machine.phase(target) == Some(JobPhase::Running)
                {
                    next.pending_cancel_child[pos] = true;
                }
            }
            explore_multi_child(next, explored);
        }

        if state.pending_cancel_child[index] && phase == JobPhase::Running {
            leaf = false;
            let mut next = state.clone();
            next.machine.cancel(child, CancelReason::ParentCancelled);
            next.pending_cancel_child[index] = false;
            assert_all_invariants(&next.machine);
            explore_multi_child(next, explored);
        }
    }

    if let Some(reason) = state.cancel_pending {
        leaf = false;
        let mut next = state.clone();
        let (_, effects) = next.machine.cancel(next.parent, reason);
        next.cancel_pending = None;
        for effect in effects {
            if let Effect::CancelChild { child: target, .. } = effect
                && let Some(pos) = next.children.iter().position(|&c| c == target)
                && next.machine.phase(target) == Some(JobPhase::Running)
            {
                next.pending_cancel_child[pos] = true;
            }
        }
        assert_all_invariants(&next.machine);
        explore_multi_child(next, explored);
    }

    if leaf {
        let parent_terminal = state
            .machine
            .terminal(state.parent)
            .expect("parent terminal");
        if state.machine.cancel_accepted(state.parent) == Some(true) {
            assert!(matches!(parent_terminal, TerminalState::Cancelled(_)));
        } else if let Some(first_halt) = state.first_halt_seen {
            assert_eq!(
                parent_terminal, first_halt,
                "parent must preserve first-accepted halting child terminal"
            );
        } else {
            assert_eq!(
                parent_terminal,
                TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::Standard))
            );
        }
        assert_all_invariants(&state.machine);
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
            let mut machine = JobMachine::new();
            let session = machine.open_session().expect("session");
            let v = Versions::new(1, 0, 0);
            let (parent, _) = machine
                .submit(JobSpec::composite(session, v, N))
                .expect("parent");
            let mut children = Vec::with_capacity(N);
            for _ in 0..N {
                let (child, _) = machine
                    .submit(JobSpec::single(session, v).with_parent(parent))
                    .expect("child");
                machine.apply_event(child, SingleEvent::Started);
                children.push(child);
            }
            let state = MultiChildState {
                machine,
                parent,
                children,
                planned: scenario.to_vec(),
                pending_cancel_child: vec![false; N],
                cancel_pending,
                first_halt_seen: None,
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
struct DepthTwoState {
    machine: JobMachine,
    root: JobId,
    mids: [JobId; 2],
    leaves: [JobId; COMPOSITE_MAX_CHILDREN],
    planned: [LeafPlan; COMPOSITE_MAX_CHILDREN],
    cancel_pending: Option<CancelReason>,
    gate_done: bool,
    reached_gate: bool,
}

fn explore_depth_two(state: DepthTwoState, explored: &mut usize) {
    let mut leaf = true;

    for (index, &leaf_id) in state.leaves.iter().enumerate() {
        let lp = state.machine.phase(leaf_id).expect("leaf phase");
        if !lp.is_terminal() {
            leaf = false;
            let mut next = state.clone();
            let (_, effects) = if matches!(lp, JobPhase::Stopping { .. }) {
                next.machine
                    .apply_event(leaf_id, SingleEvent::Finished(FinishReport::Cancelled))
            } else {
                match next.planned[index] {
                    LeafPlan::Oom => next
                        .machine
                        .apply_event(leaf_id, SingleEvent::KernelOomKilled),
                    LeafPlan::Finish(report) => next
                        .machine
                        .apply_event(leaf_id, SingleEvent::Finished(report)),
                }
            };
            next.machine.dispatch_cancel_effects(&effects);
            if next.machine.phase(next.root) == Some(JobPhase::AwaitingCommitGate) {
                next.reached_gate = true;
            }
            assert_all_invariants(&next.machine);
            explore_depth_two(next, explored);
        }
    }

    if let Some(reason) = state.cancel_pending {
        leaf = false;
        let mut next = state.clone();
        let (_, effects) = next.machine.cancel(next.root, reason);
        next.machine.dispatch_cancel_effects(&effects);
        next.cancel_pending = None;
        assert_all_invariants(&next.machine);
        explore_depth_two(next, explored);
    }

    let rp = state.machine.phase(state.root).expect("root phase");
    if !state.gate_done
        && (rp == JobPhase::AwaitingCommitGate || (state.reached_gate && rp.is_terminal()))
    {
        leaf = false;
        let mut next = state.clone();
        next.machine.commit_gate(next.root);
        next.gate_done = true;
        assert_all_invariants(&next.machine);
        explore_depth_two(next, explored);
    }

    if leaf {
        assert!(state.machine.is_terminal(state.root));
        assert_all_invariants(&state.machine);
        let root_seq = state.machine.terminal_seq(state.root).expect("root seq");
        let mid1_seq = state.machine.terminal_seq(state.mids[0]).expect("mid1 seq");
        let mid2_seq = state.machine.terminal_seq(state.mids[1]).expect("mid2 seq");
        let l0_seq = state.machine.terminal_seq(state.leaves[0]).expect("l0 seq");
        let l1_seq = state.machine.terminal_seq(state.leaves[1]).expect("l1 seq");
        let l2_seq = state.machine.terminal_seq(state.leaves[2]).expect("l2 seq");
        assert!(l0_seq < mid1_seq && mid1_seq < root_seq);
        assert!(l1_seq < mid1_seq && mid1_seq < root_seq);
        assert!(l2_seq < mid2_seq && mid2_seq < root_seq);
        *explored += 1;
    }
}

#[derive(Clone)]
struct DepthThreeState {
    machine: JobMachine,
    chain: [JobId; 4],
    plan: LeafPlan,
    cancel_pending: Option<CancelReason>,
    gate_done: bool,
    reached_gate: bool,
}

fn explore_depth_three(state: DepthThreeState, explored: &mut usize) {
    let mut is_leaf = true;
    let [root, mid1, mid2, leaf_id] = state.chain;
    let lp = state.machine.phase(leaf_id).expect("leaf phase");

    if lp == JobPhase::Queued {
        is_leaf = false;
        let mut next = state.clone();
        next.machine.apply_event(leaf_id, SingleEvent::Started);
        assert_all_invariants(&next.machine);
        explore_depth_three(next, explored);
    } else if !lp.is_terminal() {
        is_leaf = false;
        let mut next = state.clone();
        let (_, effects) = if matches!(lp, JobPhase::Stopping { .. }) {
            next.machine
                .apply_event(leaf_id, SingleEvent::Finished(FinishReport::Cancelled))
        } else {
            match next.plan {
                LeafPlan::Oom => next
                    .machine
                    .apply_event(leaf_id, SingleEvent::KernelOomKilled),
                LeafPlan::Finish(report) => next
                    .machine
                    .apply_event(leaf_id, SingleEvent::Finished(report)),
            }
        };
        next.machine.dispatch_cancel_effects(&effects);
        if next.machine.phase(root) == Some(JobPhase::AwaitingCommitGate) {
            next.reached_gate = true;
        }
        assert_all_invariants(&next.machine);
        explore_depth_three(next, explored);
    }

    if let Some(reason) = state.cancel_pending {
        is_leaf = false;
        let mut next = state.clone();
        let (_, effects) = next.machine.cancel(root, reason);
        next.machine.dispatch_cancel_effects(&effects);
        next.cancel_pending = None;
        assert_all_invariants(&next.machine);
        explore_depth_three(next, explored);
    }

    let rp = state.machine.phase(root).expect("root phase");
    if !state.gate_done
        && (rp == JobPhase::AwaitingCommitGate || (state.reached_gate && rp.is_terminal()))
    {
        is_leaf = false;
        let mut next = state.clone();
        next.machine.commit_gate(root);
        next.gate_done = true;
        assert_all_invariants(&next.machine);
        explore_depth_three(next, explored);
    }

    if is_leaf {
        assert!(state.machine.is_terminal(root));
        assert_all_invariants(&state.machine);
        let s_leaf = state.machine.terminal_seq(leaf_id).expect("leaf seq");
        let s_mid2 = state.machine.terminal_seq(mid2).expect("mid2 seq");
        let s_mid1 = state.machine.terminal_seq(mid1).expect("mid1 seq");
        let s_root = state.machine.terminal_seq(root).expect("root seq");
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
            let mut machine = JobMachine::new();
            let session = machine.open_session().expect("session");
            let v = Versions::new(1, 0, 0);
            let (root, _) = machine
                .submit(JobSpec::check_parent(session, v, 2))
                .expect("root");
            let (mid1, _) = machine
                .submit(JobSpec::composite(session, v, 2).with_parent(root))
                .expect("mid1");
            let (mid2, _) = machine
                .submit(JobSpec::composite(session, v, 1).with_parent(root))
                .expect("mid2");
            let (l0, _) = machine
                .submit(JobSpec::single(session, v).with_parent(mid1))
                .expect("l0");
            let (l1, _) = machine
                .submit(JobSpec::single(session, v).with_parent(mid1))
                .expect("l1");
            let (l2, _) = machine
                .submit(JobSpec::single(session, v).with_parent(mid2))
                .expect("l2");
            for leaf in [l0, l1, l2] {
                assert_eq!(depth(&machine, leaf), Some(COMPOSITE_MAX_DEPTH));
                machine.apply_event(leaf, SingleEvent::Started);
            }
            let state = DepthTwoState {
                machine,
                root,
                mids: [mid1, mid2],
                leaves: [l0, l1, l2],
                planned,
                cancel_pending,
                gate_done: false,
                reached_gate: false,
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
            let mut machine = JobMachine::new();
            let session = machine.open_session().expect("session");
            let v = Versions::new(1, 0, 0);
            let (root, _) = machine
                .submit(JobSpec::check_parent(session, v, 1))
                .expect("root");
            let (mid1, _) = machine
                .submit(JobSpec::composite(session, v, 1).with_parent(root))
                .expect("mid1");
            let (mid2, _) = machine
                .submit(JobSpec::composite(session, v, 1).with_parent(mid1))
                .expect("mid2");
            let (leaf_id, _) = machine
                .submit(JobSpec::single(session, v).with_parent(mid2))
                .expect("leaf");
            assert_eq!(depth(&machine, leaf_id), Some(3));

            let state = DepthThreeState {
                machine,
                chain: [root, mid1, mid2, leaf_id],
                plan,
                cancel_pending,
                gate_done: false,
                reached_gate: false,
            };
            explore_depth_three(state, &mut depth_three_explored);
        }
    }
    assert_eq!(depth_three_explored, EXPECTED_COMPOSITE_DEPTH_THREE_ORDERS);
}
