//! Dedicated tests for the five job state machine invariants, budget and
//! cancellation races, execution-right short-circuiting, multi-child
//! first-cause tie-breaking, and depth-3 transitive parent-child composition.

#![forbid(unsafe_code)]

use krino_job::{
    BudgetKind, CancelAck, CancelCount, CancelDetail, CancelReason, CheckPipeline, CheckStage,
    CompletedOutcome, CompletionKind, Effect, EventOutcome, ExhaustionDetail, FailureReason,
    FinishReport, JobMachine, JobPhase, JobSpec, SemanticError, SingleEvent, SubmitError,
    TerminalState, Versions, depth, is_descendant_of,
};

#[test]
fn invariant_one_exactly_one_terminal_state_and_single_take() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    assert_eq!(machine.take_terminal(job), None);
    assert_eq!(machine.terminal_seq(job), None);

    machine.apply_event(job, SingleEvent::Started);
    assert_eq!(machine.take_terminal(job), None);

    let (outcome, _) = machine.apply_event(job, SingleEvent::Finished(FinishReport::CompletedOk));
    assert_eq!(outcome, EventOutcome::Applied);
    assert_eq!(machine.terminal_seq(job), Some(1));

    let expected = TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::Standard));
    assert_eq!(machine.take_terminal(job), Some(expected));
    assert_eq!(machine.take_terminal(job), None);
    assert_eq!(machine.terminal(job), Some(expected));
    assert_eq!(machine.terminal_seq(job), Some(1));
}

#[test]
fn invariant_two_terminal_is_absorbing_and_counts_late_dropped() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    let (ack, _) = machine.cancel(job, CancelReason::UserStop);
    assert_eq!(ack, CancelAck::Cancelled);
    let expected = TerminalState::Cancelled(CancelDetail {
        reason: CancelReason::UserStop,
        forced: false,
        budget_note: None,
    });
    assert_eq!(machine.terminal(job), Some(expected));
    assert_eq!(machine.late_dropped(job), Some(0));

    let late_events = [
        SingleEvent::Started,
        SingleEvent::StageDone {
            stage: 1,
            outcome: CompletedOutcome::Succeeded(CompletionKind::Standard),
        },
        SingleEvent::BudgetExceeded(BudgetKind::Time),
        SingleEvent::GraceExpired,
        SingleEvent::ForcedKill,
        SingleEvent::KernelOomKilled,
        SingleEvent::Finished(FinishReport::CompletedOk),
        SingleEvent::Finished(FinishReport::Failed(FailureReason::WorkerCrash)),
        SingleEvent::LateMessage,
    ];

    for (index, event) in late_events.into_iter().enumerate() {
        let (outcome, effects) = machine.apply_event(job, event);
        assert_eq!(outcome, EventOutcome::Drop);
        assert!(effects.is_empty());
        assert_eq!(machine.terminal(job), Some(expected));
        assert_eq!(machine.late_dropped(job), Some((index + 1) as u64));
    }

    let (cancel_ack, cancel_effects) = machine.cancel(job, CancelReason::Superseded);
    assert_eq!(cancel_ack, CancelAck::AlreadyTerminal);
    assert!(cancel_effects.is_empty());
    assert_eq!(machine.terminal(job), Some(expected));
}

#[test]
fn invariant_three_cancel_requested_never_becomes_completed() {
    let reports = [
        FinishReport::CompletedOk,
        FinishReport::SemanticError(SemanticError::ElaborationError),
        FinishReport::SemanticError(SemanticError::CheckerRejected),
        FinishReport::SemanticError(SemanticError::NonZeroExit(2)),
        FinishReport::NeedsExecRight,
        FinishReport::Cancelled,
        FinishReport::BudgetStop(BudgetKind::Time),
        FinishReport::Failed(FailureReason::WorkerCrash),
    ];

    for reason in [
        CancelReason::UserStop,
        CancelReason::Superseded,
        CancelReason::ParentCancelled,
        CancelReason::SessionClosed,
    ] {
        for report in reports {
            let mut machine = JobMachine::new();
            let session = machine.open_session().expect("session");
            let (job, _) = machine
                .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
                .expect("submit");
            machine.apply_event(job, SingleEvent::Started);
            let (ack, _) = machine.cancel(job, reason);
            assert_eq!(ack, CancelAck::Requested);
            assert!(
                machine
                    .phase(job)
                    .is_some_and(JobPhase::is_cancel_requested)
            );

            machine.apply_event(job, SingleEvent::Finished(report));
            let terminal = machine.terminal(job).expect("terminal");
            assert!(!terminal.is_completed());
            let expected_note = match report {
                FinishReport::BudgetStop(kind) => Some(kind),
                _ => None,
            };
            assert_eq!(
                terminal,
                TerminalState::Cancelled(CancelDetail {
                    reason,
                    forced: false,
                    budget_note: expected_note,
                })
            );
        }
    }
}

#[test]
fn invariant_four_check_conclusion_committed_at_most_once_on_completed_only() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let mut pipeline = CheckPipeline::submit(&mut machine, session, Versions::new(1, 0, 0))
        .expect("check pipeline");

    // Premature commit gate before stages finish must drop with zero effects.
    let (early_outcome, early_effects) = pipeline.commit_gate(&mut machine);
    assert_eq!(early_outcome, EventOutcome::Drop);
    assert!(early_effects.is_empty());
    assert_eq!(machine.submit_effects(pipeline.parent()), Some(0));

    for expected_stage in CheckStage::ALL {
        let (stage, child, _) = pipeline
            .spawn_next_stage(&mut machine)
            .expect("spawn")
            .expect("stage");
        assert_eq!(stage, expected_stage);
        machine.apply_event(child, SingleEvent::Started);
        machine.apply_event(child, SingleEvent::Finished(FinishReport::CompletedOk));
    }
    assert_eq!(
        machine.phase(pipeline.parent()),
        Some(JobPhase::AwaitingCommitGate)
    );
    assert_eq!(machine.submit_effects(pipeline.parent()), Some(0));

    let (commit_outcome, commit_effects) = pipeline.commit_gate(&mut machine);
    assert_eq!(commit_outcome, EventOutcome::Applied);
    assert_eq!(
        commit_effects,
        vec![Effect::SubmitCheckConclusion(pipeline.parent())]
    );
    assert_eq!(machine.submit_effects(pipeline.parent()), Some(1));
    assert_eq!(
        machine.terminal(pipeline.parent()),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::CheckCommitted
        )))
    );

    // Repeating commit gate after terminal drops and never emits a second submission.
    let (repeat_outcome, repeat_effects) = pipeline.commit_gate(&mut machine);
    assert_eq!(repeat_outcome, EventOutcome::Drop);
    assert!(repeat_effects.is_empty());
    assert_eq!(machine.submit_effects(pipeline.parent()), Some(1));
    assert_eq!(machine.late_dropped(pipeline.parent()), Some(1));
}

#[test]
fn invariant_five_parent_terminal_strictly_after_all_created_children() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (parent, _) = machine
        .submit(JobSpec::composite(session, Versions::new(1, 0, 0), 2))
        .expect("parent");
    let (c1, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)).with_parent(parent))
        .expect("c1");
    let (c2, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)).with_parent(parent))
        .expect("c2");

    machine.apply_event(c1, SingleEvent::Started);
    machine.apply_event(c2, SingleEvent::Started);

    // Cancel parent while both children are running: parent must wait until both finish.
    let (ack, effects) = machine.cancel(parent, CancelReason::UserStop);
    assert_eq!(ack, CancelAck::Requested);
    assert!(!machine.is_terminal(parent));
    machine.dispatch_cancel_effects(&effects);

    machine.apply_event(c1, SingleEvent::Finished(FinishReport::Cancelled));
    assert!(machine.is_terminal(c1));
    assert!(!machine.is_terminal(parent));

    machine.apply_event(c2, SingleEvent::Finished(FinishReport::CompletedOk));
    assert!(machine.is_terminal(c2));
    assert!(machine.is_terminal(parent));

    let p_seq = machine.terminal_seq(parent).expect("parent seq");
    let c1_seq = machine.terminal_seq(c1).expect("c1 seq");
    let c2_seq = machine.terminal_seq(c2).expect("c2 seq");
    assert!(c1_seq < p_seq);
    assert!(c2_seq < p_seq);
}

#[test]
fn budget_exceeded_then_cancel_then_forced_kill_yields_cancelled_with_budget_note() {
    for kind in [BudgetKind::Time, BudgetKind::Memory, BudgetKind::Output] {
        for reason in [CancelReason::UserStop, CancelReason::Superseded] {
            let mut machine = JobMachine::new();
            let session = machine.open_session().expect("session");
            let (job, _) = machine
                .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
                .expect("submit");

            machine.apply_event(job, SingleEvent::Started);
            let (budget_outcome, budget_effects) =
                machine.apply_event(job, SingleEvent::BudgetExceeded(kind));
            assert_eq!(budget_outcome, EventOutcome::Applied);
            assert!(budget_effects.contains(&Effect::RequestCooperativeStop(job)));
            assert!(budget_effects.contains(&Effect::StartGracePeriod { job, kind }));
            assert!(!machine.is_terminal(job));

            let (cancel_ack, _) = machine.cancel(job, reason);
            assert_eq!(cancel_ack, CancelAck::Requested);
            assert_eq!(machine.cancel(job, reason).0, CancelAck::AlreadyRequested);

            let (grace_outcome, grace_effects) =
                machine.apply_event(job, SingleEvent::GraceExpired);
            assert_eq!(grace_outcome, EventOutcome::Applied);
            assert_eq!(grace_effects, vec![Effect::ForceKill(job)]);

            let (kill_outcome, _) = machine.apply_event(job, SingleEvent::ForcedKill);
            assert_eq!(kill_outcome, EventOutcome::Applied);
            assert_eq!(
                machine.terminal(job),
                Some(TerminalState::Cancelled(CancelDetail {
                    reason,
                    forced: true,
                    budget_note: Some(kind),
                }))
            );
        }
    }
}

#[test]
fn budget_exceeded_then_finished_ok_discards_output_and_yields_resource_exhausted() {
    for kind in [BudgetKind::Time, BudgetKind::Memory, BudgetKind::Output] {
        let mut machine = JobMachine::new();
        let session = machine.open_session().expect("session");
        let (job, _) = machine
            .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
            .expect("submit");

        machine.apply_event(job, SingleEvent::Started);
        machine.apply_event(job, SingleEvent::BudgetExceeded(kind));
        let (outcome, _) =
            machine.apply_event(job, SingleEvent::Finished(FinishReport::CompletedOk));
        assert_eq!(outcome, EventOutcome::Applied);
        assert_eq!(
            machine.terminal(job),
            Some(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind,
                forced: false,
            }))
        );
    }
}

#[test]
fn needs_exec_right_static_dynamic_cancel_race_and_parent_short_circuit() {
    // 1. Static pre-start check (short-circuits directly from Queued without Started).
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (static_job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");
    machine.apply_event(
        static_job,
        SingleEvent::Finished(FinishReport::NeedsExecRight),
    );
    assert_eq!(
        machine.terminal(static_job),
        Some(TerminalState::Completed(CompletedOutcome::NeedsExecRight))
    );

    // 2. Dynamic discovery while running.
    let (dynamic_job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");
    machine.apply_event(dynamic_job, SingleEvent::Started);
    machine.apply_event(
        dynamic_job,
        SingleEvent::Finished(FinishReport::NeedsExecRight),
    );
    assert_eq!(
        machine.terminal(dynamic_job),
        Some(TerminalState::Completed(CompletedOutcome::NeedsExecRight))
    );

    // 3. Prior user cancel still wins over NeedsExecRight.
    let (cancelled_job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");
    machine.apply_event(cancelled_job, SingleEvent::Started);
    assert_eq!(
        machine.cancel(cancelled_job, CancelReason::UserStop).0,
        CancelAck::Requested
    );
    machine.apply_event(
        cancelled_job,
        SingleEvent::Finished(FinishReport::NeedsExecRight),
    );
    assert_eq!(
        machine.terminal(cancelled_job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );

    // 4. Checking parent short-circuits subsequent stages with zero check submissions.
    let mut pipeline =
        CheckPipeline::submit(&mut machine, session, Versions::new(1, 0, 0)).expect("pipeline");
    let (stage, elab, _) = pipeline
        .spawn_next_stage(&mut machine)
        .expect("spawn")
        .expect("elab");
    assert_eq!(stage, CheckStage::Elaborate);
    machine.apply_event(elab, SingleEvent::Finished(FinishReport::NeedsExecRight));

    assert_eq!(
        machine.terminal(pipeline.parent()),
        Some(TerminalState::Completed(CompletedOutcome::NeedsExecRight))
    );
    assert_eq!(machine.submit_effects(pipeline.parent()), Some(0));
    assert_eq!(
        pipeline.spawn_next_stage(&mut machine).expect("no next"),
        None
    );
    assert_eq!(pipeline.stage_job(CheckStage::Export), None);
    assert_eq!(pipeline.stage_job(CheckStage::Check), None);
}

#[test]
fn multi_child_first_cause_tie_breaking_preserves_first_non_completed_cause() {
    // Case A: Child 1 fails first, child 2 hits OOM while draining, child 3 terminates
    // Cancelled from teardown -> parent must preserve child 1's Failed(WorkerCrash).
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (parent_a, _) = machine
        .submit(JobSpec::composite(session, Versions::new(1, 0, 0), 3))
        .expect("parent_a");
    let (a1, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)).with_parent(parent_a))
        .expect("a1");
    let (a2, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)).with_parent(parent_a))
        .expect("a2");
    let (a3, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)).with_parent(parent_a))
        .expect("a3");
    for child in [a1, a2, a3] {
        machine.apply_event(child, SingleEvent::Started);
    }

    let (_, effects) = machine.apply_event(
        a1,
        SingleEvent::Finished(FinishReport::Failed(FailureReason::WorkerCrash)),
    );
    assert!(!machine.is_terminal(parent_a));
    assert_eq!(effects.len(), 2);

    // Child 2 hits OOM before cancel reaches it; child 3 receives teardown cancel.
    machine.apply_event(a2, SingleEvent::KernelOomKilled);
    assert!(!machine.is_terminal(parent_a));
    machine.cancel(a3, CancelReason::ParentCancelled);
    machine.apply_event(a3, SingleEvent::Finished(FinishReport::Cancelled));

    assert_eq!(
        machine.terminal(parent_a),
        Some(TerminalState::Failed(FailureReason::WorkerCrash))
    );

    // Case B: Child 1 hits ResourceExhausted(Time) first, child 2 hits ResourceExhausted(Memory)
    // while draining -> parent preserves Time budget kind.
    let (parent_b, _) = machine
        .submit(JobSpec::composite(session, Versions::new(1, 0, 0), 2))
        .expect("parent_b");
    let (b1, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)).with_parent(parent_b))
        .expect("b1");
    let (b2, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)).with_parent(parent_b))
        .expect("b2");
    machine.apply_event(b1, SingleEvent::Started);
    machine.apply_event(b2, SingleEvent::Started);

    machine.apply_event(
        b1,
        SingleEvent::Finished(FinishReport::BudgetStop(BudgetKind::Time)),
    );
    assert!(!machine.is_terminal(parent_b));
    machine.apply_event(b2, SingleEvent::KernelOomKilled);

    assert_eq!(
        machine.terminal(parent_b),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Time,
            forced: false,
        }))
    );

    // Case C: Child 1 finishes Completed(SemanticError), child 2 is torn down as Cancelled ->
    // parent preserves Completed(SemanticError) and never turns into Cancelled or Failed.
    let (parent_c, _) = machine
        .submit(JobSpec::composite(session, Versions::new(1, 0, 0), 2))
        .expect("parent_c");
    let (c1, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)).with_parent(parent_c))
        .expect("c1");
    let (c2, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)).with_parent(parent_c))
        .expect("c2");
    machine.apply_event(c1, SingleEvent::Started);
    machine.apply_event(c2, SingleEvent::Started);

    let (_, teardown) = machine.apply_event(
        c1,
        SingleEvent::Finished(FinishReport::SemanticError(SemanticError::CheckerRejected)),
    );
    machine.dispatch_cancel_effects(&teardown);
    machine.apply_event(c2, SingleEvent::Finished(FinishReport::Cancelled));

    assert_eq!(
        machine.terminal(parent_c),
        Some(TerminalState::Completed(CompletedOutcome::SemanticError(
            SemanticError::CheckerRejected
        )))
    );
}

#[test]
fn depth_three_transitive_parent_child_chain() {
    // 1. Depth-3 success path with commit gate at root.
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let v = Versions::new(1, 0, 0);

    let (root, _) = machine
        .submit(JobSpec::check_parent(session, v, 1))
        .expect("root");
    let (level1, _) = machine
        .submit(JobSpec::composite(session, v, 1).with_parent(root))
        .expect("level1");
    let (level2, _) = machine
        .submit(JobSpec::composite(session, v, 1).with_parent(level1))
        .expect("level2");
    let (leaf, _) = machine
        .submit(JobSpec::single(session, v).with_parent(level2))
        .expect("leaf");

    assert_eq!(depth(&machine, root), Some(0));
    assert_eq!(depth(&machine, level1), Some(1));
    assert_eq!(depth(&machine, level2), Some(2));
    assert_eq!(depth(&machine, leaf), Some(3));
    assert!(is_descendant_of(&machine, root, leaf));
    assert!(is_descendant_of(&machine, level1, leaf));
    assert!(!is_descendant_of(&machine, leaf, root));

    machine.apply_event(leaf, SingleEvent::Started);
    machine.apply_event(leaf, SingleEvent::Finished(FinishReport::CompletedOk));
    assert_eq!(machine.phase(root), Some(JobPhase::AwaitingCommitGate));

    let (gate_outcome, gate_effects) = machine.commit_gate(root);
    assert_eq!(gate_outcome, EventOutcome::Applied);
    assert_eq!(gate_effects, vec![Effect::SubmitCheckConclusion(root)]);
    assert_eq!(machine.submit_effects(root), Some(1));

    let s_leaf = machine.terminal_seq(leaf).expect("leaf seq");
    let s_l2 = machine.terminal_seq(level2).expect("l2 seq");
    let s_l1 = machine.terminal_seq(level1).expect("l1 seq");
    let s_root = machine.terminal_seq(root).expect("root seq");
    assert!(s_leaf < s_l2 && s_l2 < s_l1 && s_l1 < s_root);

    // 2. Depth-3 root cancel cascading transitively to a running leaf.
    let (root2, _) = machine
        .submit(JobSpec::check_parent(session, v, 1))
        .expect("root2");
    let (l1_2, _) = machine
        .submit(JobSpec::composite(session, v, 1).with_parent(root2))
        .expect("l1_2");
    let (l2_2, _) = machine
        .submit(JobSpec::composite(session, v, 1).with_parent(l1_2))
        .expect("l2_2");
    let (leaf2, _) = machine
        .submit(JobSpec::single(session, v).with_parent(l2_2))
        .expect("leaf2");

    machine.apply_event(leaf2, SingleEvent::Started);
    let (ack, effects) = machine.cancel(root2, CancelReason::UserStop);
    assert_eq!(ack, CancelAck::Requested);
    let forwarded = machine.dispatch_cancel_effects(&effects);
    assert_eq!(forwarded, vec![Effect::RequestCooperativeStop(leaf2)]);
    assert!(!machine.is_terminal(root2));
    assert!(!machine.is_terminal(l1_2));
    assert!(!machine.is_terminal(l2_2));

    machine.apply_event(leaf2, SingleEvent::Finished(FinishReport::Cancelled));
    assert_eq!(
        machine.terminal(root2),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(machine.submit_effects(root2), Some(0));
    assert!(
        machine.terminal_seq(leaf2).unwrap() < machine.terminal_seq(l2_2).unwrap()
            && machine.terminal_seq(l2_2).unwrap() < machine.terminal_seq(l1_2).unwrap()
            && machine.terminal_seq(l1_2).unwrap() < machine.terminal_seq(root2).unwrap()
    );
}

#[test]
fn stopping_a_session_by_id_upgrades_budget_stopping_and_isolates_others() {
    let mut machine = JobMachine::new();
    let s1 = machine.open_session().expect("s1");
    let s2 = machine.open_session().expect("s2");
    let v = Versions::new(1, 0, 0);

    let (j_queued, _) = machine.submit(JobSpec::single(s1, v)).expect("queued");
    let (j_running, _) = machine.submit(JobSpec::single(s1, v)).expect("running");
    let (j_budget, _) = machine.submit(JobSpec::single(s1, v)).expect("budget");
    let (j_cancel_req, _) = machine.submit(JobSpec::single(s1, v)).expect("cancel_req");
    let (j_terminal, _) = machine.submit(JobSpec::single(s1, v)).expect("terminal");
    let (j_other, _) = machine.submit(JobSpec::single(s2, v)).expect("other");

    machine.apply_event(j_running, SingleEvent::Started);
    machine.apply_event(j_budget, SingleEvent::Started);
    machine.apply_event(j_budget, SingleEvent::BudgetExceeded(BudgetKind::Time));
    machine.apply_event(j_cancel_req, SingleEvent::Started);
    machine.cancel(j_cancel_req, CancelReason::UserStop);
    machine.apply_event(j_terminal, SingleEvent::Started);
    machine.apply_event(j_terminal, SingleEvent::Finished(FinishReport::CompletedOk));
    machine.apply_event(j_other, SingleEvent::Started);

    let (count, _) = machine.cancel_session(s1);
    assert_eq!(
        count,
        CancelCount {
            queued: 1,
            requested: 2,
        }
    );

    assert_eq!(
        machine.terminal(j_queued),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::SessionClosed,
            forced: false,
            budget_note: None,
        }))
    );
    assert!(
        machine
            .phase(j_running)
            .is_some_and(JobPhase::is_cancel_requested)
    );
    assert!(
        machine
            .phase(j_budget)
            .is_some_and(JobPhase::is_cancel_requested)
    );

    // j_budget now yields Cancelled(SessionClosed, forced=true, budget_note=Some(Time)) on ForcedKill.
    machine.apply_event(j_budget, SingleEvent::GraceExpired);
    machine.apply_event(j_budget, SingleEvent::ForcedKill);
    assert_eq!(
        machine.terminal(j_budget),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::SessionClosed,
            forced: true,
            budget_note: Some(BudgetKind::Time),
        }))
    );

    // j_cancel_req keeps its original UserStop reason.
    machine.apply_event(j_cancel_req, SingleEvent::Finished(FinishReport::Cancelled));
    assert_eq!(
        machine.terminal(j_cancel_req),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );

    // j_terminal and j_other are completely untouched.
    assert_eq!(
        machine.terminal(j_terminal),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard
        )))
    );
    assert_eq!(machine.phase(j_other), Some(JobPhase::Running));
}

#[test]
fn submit_validation_rejects_invalid_specs() {
    let mut machine = JobMachine::new();
    let s1 = machine.open_session().expect("s1");
    let s2 = machine.open_session().expect("s2");
    let v = Versions::new(1, 0, 0);

    assert_eq!(
        machine.submit(JobSpec::multi_stage(s1, v, 0)),
        Err(SubmitError::ZeroStages)
    );
    assert_eq!(
        machine.submit(JobSpec::composite(s1, v, 0)),
        Err(SubmitError::ZeroExpectedChildren)
    );

    let (leaf, _) = machine.submit(JobSpec::single(s1, v)).expect("leaf");
    assert_eq!(
        machine.submit(JobSpec::single(s1, v).with_parent(leaf)),
        Err(SubmitError::NotComposite(leaf))
    );

    let (parent, _) = machine
        .submit(JobSpec::composite(s1, v, 1))
        .expect("parent");
    assert_eq!(
        machine.submit(JobSpec::single(s2, v).with_parent(parent)),
        Err(SubmitError::SessionMismatch {
            parent_session: s1,
            child_session: s2,
        })
    );

    let (c1, _) = machine
        .submit(JobSpec::single(s1, v).with_parent(parent))
        .expect("c1");
    assert_eq!(
        machine.submit(JobSpec::single(s1, v).with_parent(parent)),
        Err(SubmitError::ChildLimitReached(parent))
    );

    machine.apply_event(c1, SingleEvent::Finished(FinishReport::CompletedOk));
    assert_eq!(
        machine.submit(JobSpec::single(s1, v).with_parent(parent)),
        Err(SubmitError::ParentNotActive(parent))
    );
}
