//! Replays all 22 canonical reference event sequences as standalone tests and
//! verifies the exact terminal state, check-conclusion submission count, and
//! post-terminal absorption semantics for each sequence.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use krino_job::{
    BudgetKind, CancelAck, CancelCount, CancelDetail, CancelReason, CheckPipeline,
    CompletedOutcome, CompletionKind, Effect, EventOutcome, ExhaustionDetail, FailureReason,
    FinishReport, JobMachine, JobPhase, JobSpec, SemanticError, SingleEvent, TerminalState,
    Versions,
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
fn single_request_completes_and_late_cancel_is_already_terminal() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    assert_eq!(
        machine.apply_event(job, SingleEvent::Started).0,
        EventOutcome::Applied
    );
    assert_eq!(
        machine
            .apply_event(job, SingleEvent::Finished(FinishReport::CompletedOk))
            .0,
        EventOutcome::Applied
    );

    let expected = TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::Standard));
    assert_eq!(machine.take_terminal(job), Some(expected));
    assert_eq!(
        machine.cancel(job, CancelReason::UserStop).0,
        CancelAck::AlreadyTerminal
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn multi_stage_job_finishes_only_after_all_stages_and_final_report() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::multi_stage(session, Versions::new(1, 0, 0), 2))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    machine.apply_event(
        job,
        SingleEvent::StageDone {
            stage: 1,
            outcome: CompletedOutcome::Succeeded(CompletionKind::Standard),
        },
    );
    assert!(!machine.is_terminal(job));
    assert_eq!(machine.completed_stages(job), Some(1));

    machine.apply_event(
        job,
        SingleEvent::StageDone {
            stage: 2,
            outcome: CompletedOutcome::Succeeded(CompletionKind::Standard),
        },
    );
    assert!(!machine.is_terminal(job));
    assert_eq!(machine.completed_stages(job), Some(2));

    machine.apply_event(job, SingleEvent::Finished(FinishReport::CompletedOk));
    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard
        )))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn cancel_while_queued_terminates_immediately_and_drops_later_reports() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    assert_eq!(
        machine.cancel(job, CancelReason::UserStop).0,
        CancelAck::Cancelled
    );
    assert_eq!(
        machine.apply_event(job, SingleEvent::Started).0,
        EventOutcome::Drop
    );
    assert_eq!(
        machine
            .apply_event(job, SingleEvent::Finished(FinishReport::CompletedOk))
            .0,
        EventOutcome::Drop
    );
    assert_eq!(machine.late_dropped(job), Some(2));
    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn cancel_while_running_wins_over_subsequent_completed_report() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    assert_eq!(
        machine.cancel(job, CancelReason::UserStop).0,
        CancelAck::Requested
    );
    machine.apply_event(job, SingleEvent::Finished(FinishReport::CompletedOk));

    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn cancel_while_running_with_cooperative_cancelled_report() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    assert_eq!(
        machine.cancel(job, CancelReason::UserStop).0,
        CancelAck::Requested
    );
    machine.apply_event(job, SingleEvent::Finished(FinishReport::Cancelled));

    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn completion_accepted_first_makes_later_cancel_already_terminal() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    machine.apply_event(job, SingleEvent::Finished(FinishReport::CompletedOk));
    assert_eq!(
        machine.cancel(job, CancelReason::UserStop).0,
        CancelAck::AlreadyTerminal
    );

    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard
        )))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn duplicate_cancel_while_stopping_is_idempotent() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    assert_eq!(
        machine.cancel(job, CancelReason::UserStop).0,
        CancelAck::Requested
    );
    assert_eq!(
        machine.cancel(job, CancelReason::UserStop).0,
        CancelAck::AlreadyRequested
    );
    machine.apply_event(job, SingleEvent::Finished(FinishReport::Cancelled));

    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn time_budget_exceeded_with_cooperative_stop_yields_resource_exhausted() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    machine.apply_event(job, SingleEvent::BudgetExceeded(BudgetKind::Time));
    machine.apply_event(
        job,
        SingleEvent::Finished(FinishReport::BudgetStop(BudgetKind::Time)),
    );

    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Time,
            forced: false,
        }))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn memory_budget_exceeded_then_grace_expired_then_forced_kill() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    machine.apply_event(job, SingleEvent::BudgetExceeded(BudgetKind::Memory));
    let (_, grace_effects) = machine.apply_event(job, SingleEvent::GraceExpired);
    assert_eq!(grace_effects, vec![Effect::ForceKill(job)]);
    machine.apply_event(job, SingleEvent::ForcedKill);

    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Memory,
            forced: true,
        }))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn output_budget_exceeded_then_grace_expired_then_forced_kill() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    machine.apply_event(job, SingleEvent::BudgetExceeded(BudgetKind::Output));
    let (_, grace_effects) = machine.apply_event(job, SingleEvent::GraceExpired);
    assert_eq!(grace_effects, vec![Effect::ForceKill(job)]);
    machine.apply_event(job, SingleEvent::ForcedKill);

    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Output,
            forced: true,
        }))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn user_cancel_then_time_budget_then_forced_kill_stays_cancelled_with_forced() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    assert_eq!(
        machine.cancel(job, CancelReason::UserStop).0,
        CancelAck::Requested
    );
    machine.apply_event(job, SingleEvent::BudgetExceeded(BudgetKind::Time));
    let (_, grace_effects) = machine.apply_event(job, SingleEvent::GraceExpired);
    assert_eq!(grace_effects, vec![Effect::ForceKill(job)]);
    machine.apply_event(job, SingleEvent::ForcedKill);

    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: Some(BudgetKind::Time),
        }))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn user_cancel_then_worker_crash_stays_cancelled() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    assert_eq!(
        machine.cancel(job, CancelReason::UserStop).0,
        CancelAck::Requested
    );
    machine.apply_event(
        job,
        SingleEvent::Finished(FinishReport::Failed(FailureReason::WorkerCrash)),
    );

    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn worker_crash_without_cancel_yields_failed() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    machine.apply_event(
        job,
        SingleEvent::Finished(FinishReport::Failed(FailureReason::WorkerCrash)),
    );

    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::Failed(FailureReason::WorkerCrash))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn semantic_error_is_typed_completed_outcome_never_failed() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    machine.apply_event(
        job,
        SingleEvent::Finished(FinishReport::SemanticError(SemanticError::ElaborationError)),
    );

    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::Completed(CompletedOutcome::SemanticError(
            SemanticError::ElaborationError
        )))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn supersede_while_queued_terminates_immediately_as_cancelled_superseded() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    let (count, _) = machine.advance_versions(session, Versions::new(2, 0, 0));
    assert_eq!(
        count,
        CancelCount {
            queued: 1,
            requested: 0,
        }
    );
    assert_eq!(
        machine.apply_event(job, SingleEvent::Started).0,
        EventOutcome::Drop
    );
    assert_eq!(
        machine
            .apply_event(job, SingleEvent::Finished(FinishReport::CompletedOk))
            .0,
        EventOutcome::Drop
    );
    assert_eq!(machine.late_dropped(job), Some(2));
    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::Superseded,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn supersede_while_running_discards_late_completion_as_cancelled_superseded() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    let (count, _) = machine.advance_versions(session, Versions::new(2, 0, 0));
    assert_eq!(
        count,
        CancelCount {
            queued: 0,
            requested: 1,
        }
    );
    machine.apply_event(job, SingleEvent::Finished(FinishReport::CompletedOk));

    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::Superseded,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn terminal_absorbs_late_messages_and_yields_payload_at_most_once() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    machine.apply_event(job, SingleEvent::Finished(FinishReport::CompletedOk));
    assert_eq!(
        machine.apply_event(job, SingleEvent::LateMessage).0,
        EventOutcome::Drop
    );
    assert_eq!(
        machine
            .apply_event(job, SingleEvent::Finished(FinishReport::CompletedOk))
            .0,
        EventOutcome::Drop
    );
    assert_eq!(machine.late_dropped(job), Some(2));

    let expected = TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::Standard));
    assert_eq!(machine.take_terminal(job), Some(expected));
    assert_eq!(machine.take_terminal(job), None);
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn check_parent_commit_gate_before_cancel_submits_once_and_completes() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let mut pipeline =
        CheckPipeline::submit(&mut machine, session, Versions::new(1, 0, 0)).expect("pipeline");

    for _ in 0..3 {
        let (_, child, spawn_effects) = pipeline
            .spawn_next_stage(&mut machine)
            .expect("spawn")
            .expect("stage");
        assert_no_check_submission(&spawn_effects);
        let (_, start_effects) = machine.apply_event(child, SingleEvent::Started);
        assert_no_check_submission(&start_effects);
        let (_, finish_effects) =
            machine.apply_event(child, SingleEvent::Finished(FinishReport::CompletedOk));
        assert_no_check_submission(&finish_effects);
    }

    let (gate_outcome, gate_effects) = pipeline.commit_gate(&mut machine);
    assert_eq!(gate_outcome, EventOutcome::Applied);
    assert_eq!(
        gate_effects,
        vec![Effect::SubmitCheckConclusion(pipeline.parent())]
    );
    let (cancel_ack, cancel_effects) = machine.cancel(pipeline.parent(), CancelReason::UserStop);
    assert_eq!(cancel_ack, CancelAck::AlreadyTerminal);
    assert_no_check_submission(&cancel_effects);
    assert_eq!(
        machine.terminal(pipeline.parent()),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::CheckCommitted
        )))
    );
    assert_eq!(machine.submit_effects(pipeline.parent()), Some(1));
    assert_eq!(machine.total_submit_effects(), 1);
}

#[test]
fn check_parent_cancel_before_commit_gate_submits_zero_and_drops_gate() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let mut pipeline =
        CheckPipeline::submit(&mut machine, session, Versions::new(1, 0, 0)).expect("pipeline");

    for _ in 0..3 {
        let (_, child, spawn_effects) = pipeline
            .spawn_next_stage(&mut machine)
            .expect("spawn")
            .expect("stage");
        assert_no_check_submission(&spawn_effects);
        let (_, start_effects) = machine.apply_event(child, SingleEvent::Started);
        assert_no_check_submission(&start_effects);
        let (_, finish_effects) =
            machine.apply_event(child, SingleEvent::Finished(FinishReport::CompletedOk));
        assert_no_check_submission(&finish_effects);
    }
    assert_eq!(
        machine.phase(pipeline.parent()),
        Some(JobPhase::AwaitingCommitGate)
    );

    let (cancel_ack, cancel_effects) = machine.cancel(pipeline.parent(), CancelReason::UserStop);
    assert_eq!(cancel_ack, CancelAck::Cancelled);
    assert_no_check_submission(&cancel_effects);

    let (gate_outcome, gate_effects) = pipeline.commit_gate(&mut machine);
    assert_eq!(gate_outcome, EventOutcome::Drop);
    assert!(gate_effects.is_empty());
    assert_eq!(machine.late_dropped(pipeline.parent()), Some(1));
    assert_eq!(
        machine.terminal(pipeline.parent()),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: false,
            budget_note: None,
        }))
    );
    assert_eq!(machine.submit_effects(pipeline.parent()), Some(0));
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn stopping_a_session_by_id_only_touches_non_terminal_jobs() {
    let mut machine = JobMachine::new();
    let s1 = machine.open_session().expect("s1");
    let s2 = machine.open_session().expect("s2");
    let v = Versions::new(1, 0, 0);

    let (s1_queued, _) = machine.submit(JobSpec::single(s1, v)).expect("s1_queued");
    let (s1_running, _) = machine.submit(JobSpec::single(s1, v)).expect("s1_running");
    let (s1_stopping, _) = machine.submit(JobSpec::single(s1, v)).expect("s1_stopping");
    let (s1_terminal, _) = machine.submit(JobSpec::single(s1, v)).expect("s1_terminal");
    let (s2_running, _) = machine.submit(JobSpec::single(s2, v)).expect("s2_running");

    machine.apply_event(s1_running, SingleEvent::Started);
    machine.apply_event(s1_stopping, SingleEvent::Started);
    machine.cancel(s1_stopping, CancelReason::UserStop);
    machine.apply_event(s1_terminal, SingleEvent::Started);
    machine.apply_event(
        s1_terminal,
        SingleEvent::Finished(FinishReport::CompletedOk),
    );
    machine.apply_event(s2_running, SingleEvent::Started);

    let (count, _) = machine.cancel_session(s1);
    assert_eq!(
        count,
        CancelCount {
            queued: 1,
            requested: 1,
        }
    );
    assert_eq!(
        machine.terminal(s1_queued),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::SessionClosed,
            forced: false,
            budget_note: None,
        }))
    );
    assert!(
        machine
            .phase(s1_running)
            .is_some_and(JobPhase::is_cancel_requested)
    );
    assert!(
        machine
            .phase(s1_stopping)
            .is_some_and(JobPhase::is_cancel_requested)
    );
    assert_eq!(
        machine.terminal(s1_terminal),
        Some(TerminalState::Completed(CompletedOutcome::Succeeded(
            CompletionKind::Standard
        )))
    );
    assert_eq!(machine.phase(s2_running), Some(JobPhase::Running));
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn kernel_oom_killed_without_cancel_yields_memory_resource_exhausted() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    machine.apply_event(job, SingleEvent::KernelOomKilled);

    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::ResourceExhausted(ExhaustionDetail {
            kind: BudgetKind::Memory,
            forced: true,
        }))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

#[test]
fn user_cancel_then_kernel_oom_killed_stays_cancelled_with_forced_memory_note() {
    let mut machine = JobMachine::new();
    let session = machine.open_session().expect("session");
    let (job, _) = machine
        .submit(JobSpec::single(session, Versions::new(1, 0, 0)))
        .expect("submit");

    machine.apply_event(job, SingleEvent::Started);
    assert_eq!(
        machine.cancel(job, CancelReason::UserStop).0,
        CancelAck::Requested
    );
    machine.apply_event(job, SingleEvent::KernelOomKilled);

    assert_eq!(
        machine.terminal(job),
        Some(TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
            forced: true,
            budget_note: Some(BudgetKind::Memory),
        }))
    );
    assert_eq!(machine.total_submit_effects(), 0);
}

const CANONICAL_SEQUENCES: [(&str, fn()); 22] = [
    (
        "single_request_completes_and_late_cancel_is_already_terminal",
        single_request_completes_and_late_cancel_is_already_terminal,
    ),
    (
        "multi_stage_job_finishes_only_after_all_stages_and_final_report",
        multi_stage_job_finishes_only_after_all_stages_and_final_report,
    ),
    (
        "cancel_while_queued_terminates_immediately_and_drops_later_reports",
        cancel_while_queued_terminates_immediately_and_drops_later_reports,
    ),
    (
        "cancel_while_running_wins_over_subsequent_completed_report",
        cancel_while_running_wins_over_subsequent_completed_report,
    ),
    (
        "cancel_while_running_with_cooperative_cancelled_report",
        cancel_while_running_with_cooperative_cancelled_report,
    ),
    (
        "completion_accepted_first_makes_later_cancel_already_terminal",
        completion_accepted_first_makes_later_cancel_already_terminal,
    ),
    (
        "duplicate_cancel_while_stopping_is_idempotent",
        duplicate_cancel_while_stopping_is_idempotent,
    ),
    (
        "time_budget_exceeded_with_cooperative_stop_yields_resource_exhausted",
        time_budget_exceeded_with_cooperative_stop_yields_resource_exhausted,
    ),
    (
        "memory_budget_exceeded_then_grace_expired_then_forced_kill",
        memory_budget_exceeded_then_grace_expired_then_forced_kill,
    ),
    (
        "output_budget_exceeded_then_grace_expired_then_forced_kill",
        output_budget_exceeded_then_grace_expired_then_forced_kill,
    ),
    (
        "user_cancel_then_time_budget_then_forced_kill_stays_cancelled_with_forced",
        user_cancel_then_time_budget_then_forced_kill_stays_cancelled_with_forced,
    ),
    (
        "user_cancel_then_worker_crash_stays_cancelled",
        user_cancel_then_worker_crash_stays_cancelled,
    ),
    (
        "worker_crash_without_cancel_yields_failed",
        worker_crash_without_cancel_yields_failed,
    ),
    (
        "semantic_error_is_typed_completed_outcome_never_failed",
        semantic_error_is_typed_completed_outcome_never_failed,
    ),
    (
        "supersede_while_queued_terminates_immediately_as_cancelled_superseded",
        supersede_while_queued_terminates_immediately_as_cancelled_superseded,
    ),
    (
        "supersede_while_running_discards_late_completion_as_cancelled_superseded",
        supersede_while_running_discards_late_completion_as_cancelled_superseded,
    ),
    (
        "terminal_absorbs_late_messages_and_yields_payload_at_most_once",
        terminal_absorbs_late_messages_and_yields_payload_at_most_once,
    ),
    (
        "check_parent_commit_gate_before_cancel_submits_once_and_completes",
        check_parent_commit_gate_before_cancel_submits_once_and_completes,
    ),
    (
        "check_parent_cancel_before_commit_gate_submits_zero_and_drops_gate",
        check_parent_cancel_before_commit_gate_submits_zero_and_drops_gate,
    ),
    (
        "stopping_a_session_by_id_only_touches_non_terminal_jobs",
        stopping_a_session_by_id_only_touches_non_terminal_jobs,
    ),
    (
        "kernel_oom_killed_without_cancel_yields_memory_resource_exhausted",
        kernel_oom_killed_without_cancel_yields_memory_resource_exhausted,
    ),
    (
        "user_cancel_then_kernel_oom_killed_stays_cancelled_with_forced_memory_note",
        user_cancel_then_kernel_oom_killed_stays_cancelled_with_forced_memory_note,
    ),
];

#[test]
fn canonical_reference_sequence_count_is_twenty_two() {
    let unique: BTreeSet<&str> = CANONICAL_SEQUENCES.iter().map(|&(name, _)| name).collect();
    assert_eq!(unique.len(), 22);
    assert_eq!(unique.len(), CANONICAL_SEQUENCES.len());
}
