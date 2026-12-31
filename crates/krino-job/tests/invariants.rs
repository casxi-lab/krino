//! Dedicated tests for the five job state machine invariants, multi-stage
//! adjudication, budget and grace escalation races, execution-right
//! short-circuiting, multi-child first-cause tie-breaking, version superseding,
//! and depth-3 transitive parent-child composition.

#![forbid(unsafe_code)]

use krino_job::{
    BudgetKind, CancelAck, CancelCount, CancelDetail, CancelReason, CheckPipeline, CheckStage,
    CompletedOutcome, CompletionKind, Effect, EventOutcome, ExhaustionDetail, FailureReason,
    FinishReport, GraceTrigger, JobMachine, JobPhase, JobSpec, SemanticError, SingleEvent,
    StopCause, SubmitError, TerminalState, Versions, depth, is_descendant_of,
};

fn assert_no_check_submission(effects: &[Effect]) {
    assert!(
        !effects
            .iter()
            .any(|effect| matches!(effect, Effect::SubmitCheckConclusion(_))),
        "unexpected SubmitCheckConclusion in {effects:?}"
    );
}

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

    // Premature commit gate while Queued must drop with zero effects and unchanged late_dropped.
    let (early_outcome, early_effects) = pipeline.commit_gate(&mut machine);
    assert_eq!(early_outcome, EventOutcome::Drop);
    assert!(early_effects.is_empty());
    assert_eq!(machine.submit_effects(pipeline.parent()), Some(0));
    assert_eq!(machine.late_dropped(pipeline.parent()), Some(0));

    for expected_stage in CheckStage::ALL {
        let (stage, child, spawn_effects) = pipeline
            .spawn_next_stage(&mut machine)
            .expect("spawn")
            .expect("stage");
        assert_eq!(stage, expected_stage);
        assert_no_check_submission(&spawn_effects);

        // Premature commit gate after spawning stage (parent Running, child Queued).
        let (out_after_spawn, eff_after_spawn) = pipeline.commit_gate(&mut machine);
        assert_eq!(out_after_spawn, EventOutcome::Drop);
        assert!(eff_after_spawn.is_empty());
        assert_eq!(machine.submit_effects(pipeline.parent()), Some(0));
        assert_eq!(machine.late_dropped(pipeline.parent()), Some(0));

        let (_, start_effects) = machine.apply_event(child, SingleEvent::Started);
        assert_no_check_submission(&start_effects);

        // Premature commit gate while stage child is Running.
        let (out_while_running, eff_while_running) = pipeline.commit_gate(&mut machine);
        assert_eq!(out_while_running, EventOutcome::Drop);
        assert!(eff_while_running.is_empty());
        assert_eq!(machine.submit_effects(pipeline.parent()), Some(0));
        assert_eq!(machine.late_dropped(pipeline.parent()), Some(0));

        let (_, finish_effects) =
            machine.apply_event(child, SingleEvent::Finished(FinishReport::CompletedOk));
        assert_no_check_submission(&finish_effects);

        // Premature commit gate between stages (after stages 1 and 2, still Running).
        if expected_stage != CheckStage::Check {
            let (out_between, eff_between) = pipeline.commit_gate(&mut machine);
            assert_eq!(out_between, EventOutcome::Drop);
            assert!(eff_between.is_empty());
            assert_eq!(machine.submit_effects(pipeline.parent()), Some(0));
            assert_eq!(machine.late_dropped(pipeline.parent()), Some(0));
        }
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
    assert_no_check_submission(&repeat_effects);
    assert_eq!(machine.submit_effects(pipeline.parent()), Some(1));
    assert_eq!(machine.late_dropped(pipeline.parent()), Some(1));

    // Premature commit gate on checking parents in Stopping(Cancel) and Stopping(Budget).
    let (p_cancel, _) = machine
        .submit(JobSpec::check_parent(session, Versions::new(1, 0, 0), 1))
        .expect("p_cancel");
    let (c_cancel, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)).with_parent(p_cancel))
        .expect("c_cancel");
    machine.apply_event(c_cancel, SingleEvent::Started);
    assert_eq!(
        machine.cancel(p_cancel, CancelReason::UserStop).0,
        CancelAck::Requested
    );
    let (out_sc, eff_sc) = machine.commit_gate(p_cancel);
    assert_eq!(out_sc, EventOutcome::Drop);
    assert!(eff_sc.is_empty());
    assert_eq!(machine.submit_effects(p_cancel), Some(0));
    assert_eq!(machine.late_dropped(p_cancel), Some(0));

    let (p_budget, _) = machine
        .submit(JobSpec::check_parent(session, Versions::new(1, 0, 0), 1))
        .expect("p_budget");
    let (c_budget, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)).with_parent(p_budget))
        .expect("c_budget");
    machine.apply_event(c_budget, SingleEvent::Started);
    machine.apply_event(p_budget, SingleEvent::BudgetExceeded(BudgetKind::Time));
    let (out_sb, eff_sb) = machine.commit_gate(p_budget);
    assert_eq!(out_sb, EventOutcome::Drop);
    assert!(eff_sb.is_empty());
    assert_eq!(machine.submit_effects(p_budget), Some(0));
    assert_eq!(machine.late_dropped(p_budget), Some(0));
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
    machine.dispatch_tree_effects(&effects);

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
fn single_job_cancel_starts_grace_period_and_escalates_to_forced_kill() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    let (ack, cancel_effects) = machine.cancel(job, CancelReason::UserStop);
    assert_eq!(ack, CancelAck::Requested);
    assert_eq!(
        cancel_effects,
        vec![
            Effect::RequestCooperativeStop(job),
            Effect::StartGracePeriod {
                job,
                trigger: GraceTrigger::Cancel,
            },
        ]
    );

    let (grace_outcome, grace_effects) = machine.apply_event(job, SingleEvent::GraceExpired);
    assert_eq!(grace_outcome, EventOutcome::Applied);
    assert_eq!(grace_effects, vec![Effect::ForceKill(job)]);

    let (kill_outcome, _) = machine.apply_event(job, SingleEvent::ForcedKill);
    assert_eq!(kill_outcome, EventOutcome::Applied);
    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: None,
        }))
    );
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
            assert_eq!(
                budget_effects,
                vec![
                    Effect::RequestCooperativeStop(job),
                    Effect::StartGracePeriod {
                        job,
                        trigger: GraceTrigger::Budget(kind),
                    },
                ]
            );
            assert!(!machine.is_terminal(job));

            let (cancel_ack, cancel_effects) = machine.cancel(job, reason);
            assert_eq!(cancel_ack, CancelAck::Requested);
            assert_eq!(cancel_effects, vec![Effect::RequestCooperativeStop(job)]);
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
fn kernel_oom_and_budget_note_preserve_first_accepted_budget_dimension() {
    // 1. Stopping(Budget(Time)) + KernelOomKilled retains Time with forced=true.
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let v = Versions::new(1, 0, 0);

    let (j1, _) = machine.submit(JobSpec::single(session, v)).expect("j1");
    machine.apply_event(j1, SingleEvent::Started);
    machine.apply_event(j1, SingleEvent::BudgetExceeded(BudgetKind::Time));
    machine.apply_event(j1, SingleEvent::KernelOomKilled);
    assert_eq!(
        machine.terminal(j1),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Time,
            forced: true,
        }))
    );

    // 2. Stopping(Cancel { UserStop, budget_note: Some(Time) }) + KernelOomKilled preserves Time.
    let (j2, _) = machine.submit(JobSpec::single(session, v)).expect("j2");
    machine.apply_event(j2, SingleEvent::Started);
    machine.cancel(j2, CancelReason::UserStop);
    let (_, budget_effects) =
        machine.apply_event(j2, SingleEvent::BudgetExceeded(BudgetKind::Time));
    assert!(budget_effects.is_empty());
    machine.apply_event(j2, SingleEvent::KernelOomKilled);
    assert_eq!(
        machine.terminal(j2),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: Some(BudgetKind::Time),
        }))
    );

    // 3. Stopping(Cancel { UserStop, None }) + BudgetExceeded(Time) + BudgetExceeded(Output)
    // retains the first budget note (Some(Time)).
    let (j3, _) = machine.submit(JobSpec::single(session, v)).expect("j3");
    machine.apply_event(j3, SingleEvent::Started);
    machine.cancel(j3, CancelReason::UserStop);
    machine.apply_event(j3, SingleEvent::BudgetExceeded(BudgetKind::Time));
    machine.apply_event(j3, SingleEvent::BudgetExceeded(BudgetKind::Output));
    machine.apply_event(j3, SingleEvent::GraceExpired);
    machine.apply_event(j3, SingleEvent::ForcedKill);
    assert_eq!(
        machine.terminal(j3),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: Some(BudgetKind::Time),
        }))
    );
}

#[test]
fn unrequested_worker_cancel_uses_worker_cancelled_reason() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    machine.apply_event(job, SingleEvent::Finished(FinishReport::Cancelled));
    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::WorkerCancelled,
            forced: false,
            budget_note: None,
        }))
    );
}

#[test]
fn multi_stage_protocol_and_non_succeeded_stage_adjudication() {
    let v = Versions::new(1, 0, 0);
    let ok = CompletedOutcome::Succeeded(CompletionKind::Standard);

    // 1. Missing all stages before Finished(CompletedOk) -> Failed(ProtocolError).
    let mut m = JobMachine::new();
    let s = m.open_session().expect("s");
    let (j1, _) = m.submit(JobSpec::multi_stage(s, v, 2)).expect("j1");
    m.apply_event(j1, SingleEvent::Started);
    m.apply_event(j1, SingleEvent::Finished(FinishReport::CompletedOk));
    assert_eq!(
        m.terminal(j1),
        Some(TerminalState::Failed(FailureReason::ProtocolError))
    );

    // 2. Missing final stage before Finished(CompletedOk) -> Failed(ProtocolError).
    let (j2, _) = m.submit(JobSpec::multi_stage(s, v, 2)).expect("j2");
    m.apply_event(j2, SingleEvent::Started);
    m.apply_event(
        j2,
        SingleEvent::StageDone {
            stage: 1,
            outcome: ok,
        },
    );
    m.apply_event(j2, SingleEvent::Finished(FinishReport::CompletedOk));
    assert_eq!(
        m.terminal(j2),
        Some(TerminalState::Failed(FailureReason::ProtocolError))
    );

    // 3. Out-of-order stage 2 before stage 1 -> Failed(ProtocolError) + ForceKill.
    let (j3, _) = m.submit(JobSpec::multi_stage(s, v, 2)).expect("j3");
    m.apply_event(j3, SingleEvent::Started);
    let (j3_outcome, j3_effects) = m.apply_event(
        j3,
        SingleEvent::StageDone {
            stage: 2,
            outcome: ok,
        },
    );
    assert_eq!(j3_outcome, EventOutcome::Applied);
    assert_eq!(j3_effects, vec![Effect::ForceKill(j3)]);
    assert_eq!(
        m.terminal(j3),
        Some(TerminalState::Failed(FailureReason::ProtocolError))
    );

    // 4. Duplicate stage 1 -> Failed(ProtocolError) + ForceKill.
    let (j4, _) = m.submit(JobSpec::multi_stage(s, v, 2)).expect("j4");
    m.apply_event(j4, SingleEvent::Started);
    m.apply_event(
        j4,
        SingleEvent::StageDone {
            stage: 1,
            outcome: ok,
        },
    );
    let (j4_outcome, j4_effects) = m.apply_event(
        j4,
        SingleEvent::StageDone {
            stage: 1,
            outcome: ok,
        },
    );
    assert_eq!(j4_outcome, EventOutcome::Applied);
    assert_eq!(j4_effects, vec![Effect::ForceKill(j4)]);
    assert_eq!(
        m.terminal(j4),
        Some(TerminalState::Failed(FailureReason::ProtocolError))
    );

    // 5. Overflow stage 3 on 2-stage job -> Failed(ProtocolError) + ForceKill.
    let (j5, _) = m.submit(JobSpec::multi_stage(s, v, 2)).expect("j5");
    m.apply_event(j5, SingleEvent::Started);
    m.apply_event(
        j5,
        SingleEvent::StageDone {
            stage: 1,
            outcome: ok,
        },
    );
    m.apply_event(
        j5,
        SingleEvent::StageDone {
            stage: 2,
            outcome: ok,
        },
    );
    let (j5_outcome, j5_effects) = m.apply_event(
        j5,
        SingleEvent::StageDone {
            stage: 3,
            outcome: ok,
        },
    );
    assert_eq!(j5_outcome, EventOutcome::Applied);
    assert_eq!(j5_effects, vec![Effect::ForceKill(j5)]);
    assert_eq!(
        m.terminal(j5),
        Some(TerminalState::Failed(FailureReason::ProtocolError))
    );

    // 6. Stage 1 SemanticError prevents Finished(CompletedOk) from succeeding.
    let (j6, _) = m.submit(JobSpec::multi_stage(s, v, 2)).expect("j6");
    m.apply_event(j6, SingleEvent::Started);
    m.apply_event(
        j6,
        SingleEvent::StageDone {
            stage: 1,
            outcome: CompletedOutcome::SemanticError(SemanticError::ElaborationError),
        },
    );
    m.apply_event(
        j6,
        SingleEvent::StageDone {
            stage: 2,
            outcome: ok,
        },
    );
    m.apply_event(j6, SingleEvent::Finished(FinishReport::CompletedOk));
    assert_eq!(
        m.terminal(j6),
        Some(TerminalState::Completed(CompletedOutcome::SemanticError(
            SemanticError::ElaborationError
        )))
    );

    // 7. Stage 1 NeedsExecRight prevents Finished(CompletedOk) from succeeding.
    let (j7, _) = m.submit(JobSpec::multi_stage(s, v, 2)).expect("j7");
    m.apply_event(j7, SingleEvent::Started);
    m.apply_event(
        j7,
        SingleEvent::StageDone {
            stage: 1,
            outcome: CompletedOutcome::NeedsExecRight,
        },
    );
    m.apply_event(
        j7,
        SingleEvent::StageDone {
            stage: 2,
            outcome: ok,
        },
    );
    m.apply_event(j7, SingleEvent::Finished(FinishReport::CompletedOk));
    assert_eq!(
        m.terminal(j7),
        Some(TerminalState::Completed(CompletedOutcome::NeedsExecRight))
    );

    // 8. Cancel after stage 1 yields Cancelled(UserStop) even with incomplete stages.
    let (j8, _) = m.submit(JobSpec::multi_stage(s, v, 2)).expect("j8");
    m.apply_event(j8, SingleEvent::Started);
    m.apply_event(
        j8,
        SingleEvent::StageDone {
            stage: 1,
            outcome: ok,
        },
    );
    assert_eq!(m.cancel(j8, CancelReason::UserStop).0, CancelAck::Requested);
    m.apply_event(j8, SingleEvent::Finished(FinishReport::CompletedOk));
    assert_eq!(
        m.terminal(j8),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );

    // 9. Missing stage 2 on Finished(CompletedOk) yields Failed(ProtocolError) even when
    // stage 1 reported SemanticError.
    let (j9, _) = m.submit(JobSpec::multi_stage(s, v, 2)).expect("j9");
    m.apply_event(j9, SingleEvent::Started);
    m.apply_event(
        j9,
        SingleEvent::StageDone {
            stage: 1,
            outcome: CompletedOutcome::SemanticError(SemanticError::ElaborationError),
        },
    );
    m.apply_event(j9, SingleEvent::Finished(FinishReport::CompletedOk));
    assert_eq!(
        m.terminal(j9),
        Some(TerminalState::Failed(FailureReason::ProtocolError))
    );

    // 10. Early Finished(SemanticError) preserves the first non-succeeded stage outcome
    // without requiring remaining stages.
    let (j10, _) = m.submit(JobSpec::multi_stage(s, v, 2)).expect("j10");
    m.apply_event(j10, SingleEvent::Started);
    m.apply_event(
        j10,
        SingleEvent::StageDone {
            stage: 1,
            outcome: CompletedOutcome::SemanticError(SemanticError::ElaborationError),
        },
    );
    m.apply_event(
        j10,
        SingleEvent::Finished(FinishReport::SemanticError(SemanticError::CheckerRejected)),
    );
    assert_eq!(
        m.terminal(j10),
        Some(TerminalState::Completed(CompletedOutcome::SemanticError(
            SemanticError::ElaborationError
        )))
    );
}

#[test]
fn phase_event_table_covers_dropped_and_direct_kill_cells() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let v = Versions::new(1, 0, 0);

    // 1. Queued + StageDone / GraceExpired / ForcedKill / LateMessage -> Drop, unchanged phase.
    let (j_q, _) = machine.submit(JobSpec::single(session, v)).expect("j_q");
    for event in [
        SingleEvent::StageDone {
            stage: 1,
            outcome: CompletedOutcome::Succeeded(CompletionKind::Standard),
        },
        SingleEvent::GraceExpired,
        SingleEvent::ForcedKill,
        SingleEvent::LateMessage,
    ] {
        let (outcome, effects) = machine.apply_event(j_q, event);
        assert_eq!(outcome, EventOutcome::Drop);
        assert!(effects.is_empty());
        assert_eq!(machine.late_dropped(j_q), Some(0));
        assert_eq!(machine.phase(j_q), Some(JobPhase::Queued));
    }

    // 2. Queued + KernelOomKilled -> Applied, ResourceExhausted(Memory, forced=true).
    let (j_q_oom, _) = machine
        .submit(JobSpec::single(session, v))
        .expect("j_q_oom");
    let (oom_out, oom_effects) = machine.apply_event(j_q_oom, SingleEvent::KernelOomKilled);
    assert_eq!(oom_out, EventOutcome::Applied);
    assert!(oom_effects.is_empty());
    assert_eq!(
        machine.terminal(j_q_oom),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Memory,
            forced: true,
        }))
    );

    // 3. Running + Started / GraceExpired / ForcedKill / LateMessage -> Drop, unchanged phase.
    let (j_r, _) = machine.submit(JobSpec::single(session, v)).expect("j_r");
    machine.apply_event(j_r, SingleEvent::Started);
    for event in [
        SingleEvent::Started,
        SingleEvent::GraceExpired,
        SingleEvent::ForcedKill,
        SingleEvent::LateMessage,
    ] {
        let (outcome, effects) = machine.apply_event(j_r, event);
        assert_eq!(outcome, EventOutcome::Drop);
        assert!(effects.is_empty());
        assert_eq!(machine.late_dropped(j_r), Some(0));
        assert_eq!(machine.phase(j_r), Some(JobPhase::Running));
    }

    // 4. Stopping(Cancel, grace_expired=false) + ForcedKill -> Applied, Cancelled(forced=true).
    let (j_sc, _) = machine.submit(JobSpec::single(session, v)).expect("j_sc");
    machine.apply_event(j_sc, SingleEvent::Started);
    machine.cancel(j_sc, CancelReason::UserStop);
    let (kill_sc_out, kill_sc_eff) = machine.apply_event(j_sc, SingleEvent::ForcedKill);
    assert_eq!(kill_sc_out, EventOutcome::Applied);
    assert!(kill_sc_eff.is_empty());
    assert_eq!(
        machine.terminal(j_sc),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: None,
        }))
    );

    // 5. Stopping(Budget(Time), grace_expired=false) + ForcedKill -> Applied, ResourceExhausted(Time, forced=true).
    let (j_sb, _) = machine.submit(JobSpec::single(session, v)).expect("j_sb");
    machine.apply_event(j_sb, SingleEvent::Started);
    machine.apply_event(j_sb, SingleEvent::BudgetExceeded(BudgetKind::Time));
    let (kill_sb_out, kill_sb_eff) = machine.apply_event(j_sb, SingleEvent::ForcedKill);
    assert_eq!(kill_sb_out, EventOutcome::Applied);
    assert!(kill_sb_eff.is_empty());
    assert_eq!(
        machine.terminal(j_sb),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Time,
            forced: true,
        }))
    );

    // 6. Stopping(Cancel | Budget, grace_expired=true) + duplicate GraceExpired -> Drop, grace_expired stays true.
    let (j_dup_c, _) = machine
        .submit(JobSpec::single(session, v))
        .expect("j_dup_c");
    machine.apply_event(j_dup_c, SingleEvent::Started);
    machine.cancel(j_dup_c, CancelReason::UserStop);
    assert_eq!(
        machine.apply_event(j_dup_c, SingleEvent::GraceExpired).0,
        EventOutcome::Applied
    );
    let (dup_c_out, dup_c_eff) = machine.apply_event(j_dup_c, SingleEvent::GraceExpired);
    assert_eq!(dup_c_out, EventOutcome::Drop);
    assert!(dup_c_eff.is_empty());
    assert_eq!(machine.late_dropped(j_dup_c), Some(0));
    assert_eq!(
        machine.phase(j_dup_c),
        Some(JobPhase::Stopping {
            cause: StopCause::Cancel {
                reason: CancelReason::UserStop,
                budget_note: None,
            },
            grace_expired: true,
        })
    );

    let (j_dup_b, _) = machine
        .submit(JobSpec::single(session, v))
        .expect("j_dup_b");
    machine.apply_event(j_dup_b, SingleEvent::Started);
    machine.apply_event(j_dup_b, SingleEvent::BudgetExceeded(BudgetKind::Output));
    assert_eq!(
        machine.apply_event(j_dup_b, SingleEvent::GraceExpired).0,
        EventOutcome::Applied
    );
    let (dup_b_out, dup_b_eff) = machine.apply_event(j_dup_b, SingleEvent::GraceExpired);
    assert_eq!(dup_b_out, EventOutcome::Drop);
    assert!(dup_b_eff.is_empty());
    assert_eq!(machine.late_dropped(j_dup_b), Some(0));
    assert_eq!(
        machine.phase(j_dup_b),
        Some(JobPhase::Stopping {
            cause: StopCause::Budget(BudgetKind::Output),
            grace_expired: true,
        })
    );
}

#[test]
fn worker_and_tree_effects_cover_start_stop_force_kill_and_child_halted_grace() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let v = Versions::new(1, 0, 0);

    // 1. submit(Single) emits StartWorker; Queued + Cancel / BudgetExceeded emit StopWorker.
    let (j_cancel, start_eff1) = machine
        .submit(JobSpec::single(session, v))
        .expect("j_cancel");
    assert_eq!(start_eff1, vec![Effect::StartWorker(j_cancel)]);
    let (ack_q, stop_eff1) = machine.cancel(j_cancel, CancelReason::UserStop);
    assert_eq!(ack_q, CancelAck::Cancelled);
    assert_eq!(stop_eff1, vec![Effect::StopWorker(j_cancel)]);

    let (j_budget, start_eff2) = machine
        .submit(JobSpec::single(session, v))
        .expect("j_budget");
    assert_eq!(start_eff2, vec![Effect::StartWorker(j_budget)]);
    let (out_q, stop_eff2) =
        machine.apply_event(j_budget, SingleEvent::BudgetExceeded(BudgetKind::Time));
    assert_eq!(out_q, EventOutcome::Applied);
    assert_eq!(stop_eff2, vec![Effect::StopWorker(j_budget)]);

    // 2. Stopping(ChildHalted, grace_expired=true) + Cancel(UserStop) preserves grace_expired=true
    // and emits zero StartGracePeriod effects.
    let (p_halt, _) = machine
        .submit(JobSpec::composite(session, v, 2))
        .expect("p_halt");
    let (h1, _) = machine
        .submit(JobSpec::single(session, v).with_parent(p_halt))
        .expect("h1");
    let (h2, _) = machine
        .submit(JobSpec::single(session, v).with_parent(p_halt))
        .expect("h2");
    machine.apply_event(h1, SingleEvent::Started);
    machine.apply_event(h2, SingleEvent::Started);
    let (_, halt_eff) = machine.apply_event(
        h1,
        SingleEvent::Finished(FinishReport::Failed(FailureReason::WorkerCrash)),
    );
    machine.dispatch_tree_effects(&halt_eff);

    let (grace_out, grace_eff) = machine.apply_event(p_halt, SingleEvent::GraceExpired);
    assert_eq!(grace_out, EventOutcome::Applied);
    assert_eq!(
        grace_eff,
        vec![Effect::ForceKillChild {
            parent: p_halt,
            child: h2,
        }]
    );
    assert_eq!(
        machine.phase(p_halt),
        Some(JobPhase::Stopping {
            cause: StopCause::ChildHalted,
            grace_expired: true,
        })
    );

    let (cancel_ack, cancel_eff) = machine.cancel(p_halt, CancelReason::UserStop);
    assert_eq!(cancel_ack, CancelAck::Requested);
    assert_eq!(
        machine.phase(p_halt),
        Some(JobPhase::Stopping {
            cause: StopCause::Cancel {
                reason: CancelReason::UserStop,
                budget_note: None,
            },
            grace_expired: true,
        })
    );
    assert!(
        !cancel_eff
            .iter()
            .any(|e| matches!(e, Effect::StartGracePeriod { .. }))
    );

    // 3. Direct dispatch_tree_effects / dispatch_cancel_effects with ForceKillChild on Queued,
    // Running, and AwaitingCommitGate children (each under its own 1-child composite parent).

    // 3a. Queued child via dispatch_tree_effects.
    let (p_q, _) = machine
        .submit(JobSpec::composite(session, v, 1))
        .expect("p_q");
    let (c_queued, _) = machine
        .submit(JobSpec::single(session, v).with_parent(p_q))
        .expect("c_queued");
    let fwd_queued = machine.dispatch_tree_effects(&[Effect::ForceKillChild {
        parent: p_q,
        child: c_queued,
    }]);
    assert_eq!(fwd_queued, vec![Effect::StopWorker(c_queued)]);
    assert_eq!(
        machine.terminal(c_queued),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::ParentCancelled,
            forced: false,
            budget_note: None,
        }))
    );

    // 3b. Running child via dispatch_cancel_effects alias.
    let (p_r, _) = machine
        .submit(JobSpec::composite(session, v, 1))
        .expect("p_r");
    let (c_running, _) = machine
        .submit(JobSpec::single(session, v).with_parent(p_r))
        .expect("c_running");
    machine.apply_event(c_running, SingleEvent::Started);
    assert_eq!(machine.phase(c_running), Some(JobPhase::Running));
    let fwd_running = machine.dispatch_cancel_effects(&[Effect::ForceKillChild {
        parent: p_r,
        child: c_running,
    }]);
    assert_eq!(
        fwd_running,
        vec![
            Effect::RequestCooperativeStop(c_running),
            Effect::StartGracePeriod {
                job: c_running,
                trigger: GraceTrigger::Cancel,
            },
            Effect::ForceKill(c_running),
        ]
    );
    assert_eq!(
        machine.phase(c_running),
        Some(JobPhase::Stopping {
            cause: StopCause::Cancel {
                reason: CancelReason::ParentCancelled,
                budget_note: None,
            },
            grace_expired: true,
        })
    );

    // 3c. AwaitingCommitGate child composite via dispatch_tree_effects.
    let (p_g, _) = machine
        .submit(JobSpec::composite(session, v, 1))
        .expect("p_g");
    let (c_gate_parent, _) = machine
        .submit(JobSpec::check_parent(session, v, 1).with_parent(p_g))
        .expect("c_gate_parent");
    let (c_gate_leaf, _) = machine
        .submit(JobSpec::single(session, v).with_parent(c_gate_parent))
        .expect("c_gate_leaf");
    machine.apply_event(c_gate_leaf, SingleEvent::Started);
    machine.apply_event(
        c_gate_leaf,
        SingleEvent::Finished(FinishReport::CompletedOk),
    );
    assert_eq!(
        machine.phase(c_gate_parent),
        Some(JobPhase::AwaitingCommitGate)
    );
    let fwd_gate = machine.dispatch_tree_effects(&[Effect::ForceKillChild {
        parent: p_g,
        child: c_gate_parent,
    }]);
    assert!(fwd_gate.is_empty());
    assert_eq!(
        machine.terminal(c_gate_parent),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::ParentCancelled,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(machine.submit_effects(c_gate_parent), Some(0));
}

#[test]
fn check_pipeline_enforces_sequential_stage_completion() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let mut pipeline =
        CheckPipeline::submit(&mut machine, session, Versions::new(1, 0, 0)).expect("pipeline");

    let (stage, elab, _) = pipeline
        .spawn_next_stage(&mut machine)
        .expect("spawn")
        .expect("elab");
    assert_eq!(stage, CheckStage::Elaborate);

    // While Elaborate is still Queued, Export must not spawn.
    assert_eq!(
        pipeline.spawn_next_stage(&mut machine).expect("queued"),
        None
    );
    assert_eq!(pipeline.stage_job(CheckStage::Export), None);

    // While Elaborate is Running, Export must still not spawn.
    machine.apply_event(elab, SingleEvent::Started);
    assert_eq!(
        pipeline.spawn_next_stage(&mut machine).expect("running"),
        None
    );
    assert_eq!(pipeline.stage_job(CheckStage::Export), None);

    // Once Elaborate completes Ok, Export spawns cleanly.
    machine.apply_event(elab, SingleEvent::Finished(FinishReport::CompletedOk));
    let (next_stage, export, _) = pipeline
        .spawn_next_stage(&mut machine)
        .expect("spawn export")
        .expect("export");
    assert_eq!(next_stage, CheckStage::Export);
    assert_eq!(pipeline.stage_job(CheckStage::Export), Some(export));
}

#[test]
fn composite_parent_budget_grace_and_commit_gate_races() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let v = Versions::new(1, 0, 0);

    // 1. Parent BudgetExceeded with zero active children -> immediate ResourceExhausted.
    let (p_empty, _) = machine
        .submit(JobSpec::check_parent(session, v, 1))
        .expect("p_empty");
    let (outcome, effects) =
        machine.apply_event(p_empty, SingleEvent::BudgetExceeded(BudgetKind::Time));
    assert_eq!(outcome, EventOutcome::Applied);
    assert!(effects.is_empty());
    assert_eq!(
        machine.terminal(p_empty),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Time,
            forced: false,
        }))
    );

    // 2. Depth-2 parent BudgetExceeded -> GraceExpired -> ForceKillChild -> ForceKill(leaf) ->
    // ForcedKill(leaf) -> root terminates ResourceExhausted { kind, forced: true }.
    let (root, _) = machine
        .submit(JobSpec::check_parent(session, v, 1))
        .expect("root");
    let (mid, _) = machine
        .submit(JobSpec::composite(session, v, 1).with_parent(root))
        .expect("mid");
    let (leaf, _) = machine
        .submit(JobSpec::single(session, v).with_parent(mid))
        .expect("leaf");
    machine.apply_event(leaf, SingleEvent::Started);

    let (budget_out, budget_effects) =
        machine.apply_event(root, SingleEvent::BudgetExceeded(BudgetKind::Memory));
    assert_eq!(budget_out, EventOutcome::Applied);
    assert_eq!(
        budget_effects,
        vec![
            Effect::CancelChild {
                parent: root,
                child: mid,
                reason: CancelReason::ParentCancelled,
            },
            Effect::StartGracePeriod {
                job: root,
                trigger: GraceTrigger::Budget(BudgetKind::Memory),
            },
        ]
    );
    let forwarded_cancel = machine.dispatch_tree_effects(&budget_effects);
    assert!(forwarded_cancel.contains(&Effect::RequestCooperativeStop(leaf)));
    assert!(!machine.is_terminal(root));

    let (grace_out, grace_effects) = machine.apply_event(root, SingleEvent::GraceExpired);
    assert_eq!(grace_out, EventOutcome::Applied);
    assert_eq!(
        grace_effects,
        vec![Effect::ForceKillChild {
            parent: root,
            child: mid,
        }]
    );
    let forwarded_kill = machine.dispatch_tree_effects(&grace_effects);
    assert_eq!(forwarded_kill, vec![Effect::ForceKill(leaf)]);

    machine.apply_event(leaf, SingleEvent::ForcedKill);
    assert_eq!(
        machine.terminal(root),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Memory,
            forced: true,
        }))
    );
    assert_eq!(machine.submit_effects(root), Some(0));

    // 3. Parent BudgetExceeded -> Cancel(UserStop) -> GraceExpired -> dispatch_tree_effects ->
    // ForcedKill(leaf) -> Cancelled { UserStop, forced: true, budget_note: Some(Output) }.
    let (p3, _) = machine
        .submit(JobSpec::check_parent(session, v, 1))
        .expect("p3");
    let (c3, _) = machine
        .submit(JobSpec::single(session, v).with_parent(p3))
        .expect("c3");
    machine.apply_event(c3, SingleEvent::Started);

    let (_, b3_effects) = machine.apply_event(p3, SingleEvent::BudgetExceeded(BudgetKind::Output));
    machine.dispatch_tree_effects(&b3_effects);
    let (ack3, c3_effects) = machine.cancel(p3, CancelReason::UserStop);
    assert_eq!(ack3, CancelAck::Requested);
    assert!(
        !c3_effects
            .iter()
            .any(|e| matches!(e, Effect::StartGracePeriod { .. }))
    );
    let (_, g3_effects) = machine.apply_event(p3, SingleEvent::GraceExpired);
    let kill3 = machine.dispatch_tree_effects(&g3_effects);
    assert_eq!(kill3, vec![Effect::ForceKill(c3)]);
    machine.apply_event(c3, SingleEvent::ForcedKill);
    assert_eq!(
        machine.terminal(p3),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: Some(BudgetKind::Output),
        }))
    );
    assert_eq!(machine.submit_effects(p3), Some(0));

    // 4. AwaitingCommitGate + BudgetExceeded(Time) -> immediate ResourceExhausted(Time, forced=false),
    // 0 check submissions, subsequent commit_gate drops and increments late_dropped.
    let (p4, _) = machine
        .submit(JobSpec::check_parent(session, v, 1))
        .expect("p4");
    let (c4, _) = machine
        .submit(JobSpec::single(session, v).with_parent(p4))
        .expect("c4");
    machine.apply_event(c4, SingleEvent::Started);
    machine.apply_event(c4, SingleEvent::Finished(FinishReport::CompletedOk));
    assert_eq!(machine.phase(p4), Some(JobPhase::AwaitingCommitGate));

    let (gate_budget_out, gate_budget_effects) =
        machine.apply_event(p4, SingleEvent::BudgetExceeded(BudgetKind::Time));
    assert_eq!(gate_budget_out, EventOutcome::Applied);
    assert!(gate_budget_effects.is_empty());
    assert_eq!(
        machine.terminal(p4),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Time,
            forced: false,
        }))
    );
    let (late_gate_out, late_gate_effects) = machine.commit_gate(p4);
    assert_eq!(late_gate_out, EventOutcome::Drop);
    assert!(late_gate_effects.is_empty());
    assert_eq!(machine.submit_effects(p4), Some(0));
    assert_eq!(machine.late_dropped(p4), Some(1));

    // 5. Stopping(ChildHalted) + BudgetExceeded(Time) drops BudgetExceeded and preserves first_halt.
    let (p5, _) = machine
        .submit(JobSpec::composite(session, v, 2))
        .expect("p5");
    let (c5a, _) = machine
        .submit(JobSpec::single(session, v).with_parent(p5))
        .expect("c5a");
    let (c5b, _) = machine
        .submit(JobSpec::single(session, v).with_parent(p5))
        .expect("c5b");
    machine.apply_event(c5a, SingleEvent::Started);
    machine.apply_event(c5b, SingleEvent::Started);

    let (_, halt_effects) = machine.apply_event(
        c5a,
        SingleEvent::Finished(FinishReport::Failed(FailureReason::WorkerCrash)),
    );
    machine.dispatch_tree_effects(&halt_effects);
    let (drop_budget_out, drop_budget_effects) =
        machine.apply_event(p5, SingleEvent::BudgetExceeded(BudgetKind::Time));
    assert_eq!(drop_budget_out, EventOutcome::Drop);
    assert!(drop_budget_effects.is_empty());
    assert_eq!(machine.late_dropped(p5), Some(0));

    machine.apply_event(c5b, SingleEvent::Finished(FinishReport::Cancelled));
    assert_eq!(
        machine.terminal(p5),
        Some(TerminalState::Failed(FailureReason::WorkerCrash))
    );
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
    machine.dispatch_tree_effects(&teardown);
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
    let forwarded = machine.dispatch_tree_effects(&effects);
    assert!(forwarded.contains(&Effect::RequestCooperativeStop(leaf2)));
    assert!(forwarded.contains(&Effect::StartGracePeriod {
        job: root2,
        trigger: GraceTrigger::Cancel,
    }));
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
fn version_superseding_checks_all_three_components_and_session_scope() {
    let base = Versions::new(2, 2, 2);

    // Advancing any single component supersedes the older version.
    assert!(base.is_superseded_by(Versions::new(3, 2, 2)));
    assert!(base.is_superseded_by(Versions::new(2, 3, 2)));
    assert!(base.is_superseded_by(Versions::new(2, 2, 3)));

    // Equal versions or regressing any component does not supersede.
    assert!(!base.is_superseded_by(base));
    assert!(!base.is_superseded_by(Versions::new(3, 1, 2)));
    assert!(!base.is_superseded_by(Versions::new(1, 3, 2)));
    assert!(!base.is_superseded_by(Versions::new(2, 3, 1)));

    // Advancing versions in s1 supersedes older jobs in s1 across all three
    // components without affecting jobs in s2.
    for newer in [
        Versions::new(3, 2, 2),
        Versions::new(2, 3, 2),
        Versions::new(2, 2, 3),
    ] {
        let mut machine = JobMachine::new();
        let s1 = machine.open_session().expect("s1");
        let s2 = machine.open_session().expect("s2");
        let (j1, _) = machine.submit(JobSpec::single(s1, base)).expect("j1");
        let (j2, _) = machine.submit(JobSpec::single(s2, base)).expect("j2");
        machine.apply_event(j2, SingleEvent::Started);

        let (count, _) = machine.advance_versions(s1, newer);
        assert_eq!(
            count,
            CancelCount {
                queued: 1,
                requested: 0,
            }
        );
        assert_eq!(
            machine.terminal(j1),
            Some(TerminalState::Cancelled(CancelDetail {
                reason: CancelReason::Superseded,
                forced: false,
                budget_note: None,
            }))
        );
        assert_eq!(machine.phase(j2), Some(JobPhase::Running));
    }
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
