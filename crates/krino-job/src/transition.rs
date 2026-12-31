//! Centralized pure transition table for single jobs and parent-child
//! composition.
//!
//! Every state transition rule in `krino-job` lives in this module so that
//! future contract alignment only needs to inspect or replace one table.

#![forbid(unsafe_code)]

use crate::types::{
    BudgetKind, CancelAck, CancelDetail, CancelReason, CompletedOutcome, CompletionKind, Effect,
    EventOutcome, ExhaustionDetail, FailureReason, FinishReport, GraceTrigger, JobId, JobPhase,
    SingleEvent, StopCause, TerminalState,
};

/// Multi-stage progress tracked for a single job.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SingleStageProgress {
    /// Total number of logical stages declared at submission time.
    pub expected_stages: u32,
    /// Number of sequential stages completed so far.
    pub completed_stages: u32,
    /// First non-succeeded stage outcome reported so far, if any.
    pub first_non_succeeded: Option<CompletedOutcome>,
}

impl SingleStageProgress {
    /// Zeroed progress used for composite jobs that have no single-job stages.
    pub const COMPOSITE: Self = Self {
        expected_stages: 0,
        completed_stages: 0,
        first_non_succeeded: None,
    };

    /// Initial progress for a single job expecting `expected_stages`.
    pub const fn new(expected_stages: u32) -> Self {
        Self {
            expected_stages,
            completed_stages: 0,
            first_non_succeeded: None,
        }
    }
}

/// Result of applying a non-cancel event to a job.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SingleTransition {
    /// Next lifecycle phase of the job.
    pub next_phase: JobPhase,
    /// Updated count of sequential stages completed on a single job.
    pub next_completed_stages: u32,
    /// Updated first non-succeeded stage outcome on a single job.
    pub next_first_non_succeeded: Option<CompletedOutcome>,
    /// Whether the event was applied or dropped.
    pub outcome: EventOutcome,
    /// Whether `late_dropped` should be incremented (always `true` when dropped
    /// in an absorbing terminal state).
    pub increment_late_dropped: bool,
    /// Pure effects emitted by this transition.
    pub effects: Vec<Effect>,
}

/// Result of applying a cancel or supersede request to a job.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CancelTransition {
    /// Next lifecycle phase of the job.
    pub next_phase: JobPhase,
    /// Acknowledgement returned to the caller.
    pub ack: CancelAck,
    /// Pure effects emitted by this transition.
    pub effects: Vec<Effect>,
}

/// Inputs required to evaluate a child-terminal notification on a composite
/// parent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompositeChildInput<'a> {
    /// Identifier of the parent job.
    pub parent: JobId,
    /// Current lifecycle phase of the parent.
    pub phase: JobPhase,
    /// Whether the parent uses an atomic commit gate.
    pub has_commit_gate: bool,
    /// Total number of children expected on the normal path.
    pub expected_children: usize,
    /// Number of children created so far.
    pub created_children: usize,
    /// Number of created children that remain non-terminal after this child
    /// reached its terminal state.
    pub remaining_active_children: usize,
    /// First halting child terminal state previously recorded on this parent.
    pub first_halt: Option<TerminalState>,
    /// Whether any child of this parent previously terminated with `forced`.
    pub any_child_forced: bool,
    /// Identifiers of created sibling children that are still non-terminal.
    pub non_terminal_siblings: &'a [JobId],
    /// Terminal state just reached by the reporting child.
    pub child_terminal: TerminalState,
}

/// Result of applying a child-terminal notification to a composite parent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompositeTransition {
    /// Next lifecycle phase of the parent.
    pub next_phase: JobPhase,
    /// Updated first halting child outcome recorded on the parent.
    pub next_first_halt: Option<TerminalState>,
    /// Updated flag recording whether any child required forced termination.
    pub next_any_child_forced: bool,
    /// Whether the notification was applied or dropped.
    pub outcome: EventOutcome,
    /// Whether `late_dropped` should be incremented on the parent.
    pub increment_late_dropped: bool,
    /// Pure effects emitted by the parent (such as sibling cancellation).
    pub effects: Vec<Effect>,
}

const fn drop_unchanged(phase: JobPhase, progress: SingleStageProgress) -> SingleTransition {
    SingleTransition {
        next_phase: phase,
        next_completed_stages: progress.completed_stages,
        next_first_non_succeeded: progress.first_non_succeeded,
        outcome: EventOutcome::Drop,
        increment_late_dropped: phase.is_terminal(),
        effects: Vec::new(),
    }
}

const fn applied_single(
    next_phase: JobPhase,
    progress: SingleStageProgress,
    effects: Vec<Effect>,
) -> SingleTransition {
    SingleTransition {
        next_phase,
        next_completed_stages: progress.completed_stages,
        next_first_non_succeeded: progress.first_non_succeeded,
        outcome: EventOutcome::Applied,
        increment_late_dropped: false,
        effects,
    }
}

/// Maps a worker's [`FinishReport`] to a [`TerminalState`] when no cancellation
/// or budget stop was previously accepted, enforcing multi-stage completion
/// protocol rules.
const fn finish_report_to_terminal(
    report: FinishReport,
    progress: SingleStageProgress,
) -> TerminalState {
    match report {
        FinishReport::CompletedOk => {
            if progress.expected_stages > 1 && progress.completed_stages < progress.expected_stages
            {
                TerminalState::Failed(FailureReason::ProtocolError)
            } else if let Some(non_ok) = progress.first_non_succeeded {
                TerminalState::Completed(non_ok)
            } else {
                TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::Standard))
            }
        }
        FinishReport::SemanticError(err) => {
            TerminalState::Completed(match progress.first_non_succeeded {
                Some(non_ok) => non_ok,
                None => CompletedOutcome::SemanticError(err),
            })
        }
        FinishReport::NeedsExecRight => {
            TerminalState::Completed(match progress.first_non_succeeded {
                Some(non_ok) => non_ok,
                None => CompletedOutcome::NeedsExecRight,
            })
        }
        FinishReport::Cancelled => TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::WorkerCancelled,
            forced: false,
            budget_note: None,
        }),
        FinishReport::BudgetStop(kind) => TerminalState::ResourceExhausted(ExhaustionDetail {
            kind,
            forced: false,
        }),
        FinishReport::Failed(reason) => TerminalState::Failed(reason),
    }
}

/// Pure single-job transition table for worker, multi-stage, budget, grace,
/// kill, OOM, and late-message events.
pub fn apply_single_event(
    job: JobId,
    phase: JobPhase,
    progress: SingleStageProgress,
    event: SingleEvent,
) -> SingleTransition {
    if phase.is_terminal() {
        return drop_unchanged(phase, progress);
    }

    match (phase, event) {
        (JobPhase::Queued, SingleEvent::Started) => {
            applied_single(JobPhase::Running, progress, Vec::new())
        }
        (JobPhase::Running, SingleEvent::StageDone { stage, outcome }) => {
            let expected_next = progress.completed_stages.saturating_add(1);
            if stage != expected_next || stage > progress.expected_stages {
                applied_single(
                    JobPhase::Terminal(TerminalState::Failed(FailureReason::ProtocolError)),
                    progress,
                    vec![Effect::ForceKill(job)],
                )
            } else {
                let next_first_non_succeeded = if matches!(outcome, CompletedOutcome::Succeeded(_))
                {
                    progress.first_non_succeeded
                } else {
                    progress.first_non_succeeded.or(Some(outcome))
                };
                SingleTransition {
                    next_phase: JobPhase::Running,
                    next_completed_stages: stage,
                    next_first_non_succeeded,
                    outcome: EventOutcome::Applied,
                    increment_late_dropped: false,
                    effects: Vec::new(),
                }
            }
        }
        (JobPhase::Queued, SingleEvent::BudgetExceeded(kind)) => applied_single(
            JobPhase::Terminal(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind,
                forced: false,
            })),
            progress,
            vec![Effect::StopWorker(job)],
        ),
        (JobPhase::Running, SingleEvent::BudgetExceeded(kind)) => applied_single(
            JobPhase::Stopping {
                cause: StopCause::Budget(kind),
                grace_expired: false,
            },
            progress,
            vec![
                Effect::RequestCooperativeStop(job),
                Effect::StartGracePeriod {
                    job,
                    trigger: GraceTrigger::Budget(kind),
                },
            ],
        ),
        (
            JobPhase::Stopping {
                cause:
                    StopCause::Cancel {
                        reason,
                        budget_note,
                    },
                grace_expired,
            },
            SingleEvent::BudgetExceeded(kind),
        ) => applied_single(
            JobPhase::Stopping {
                cause: StopCause::Cancel {
                    reason,
                    budget_note: budget_note.or(Some(kind)),
                },
                grace_expired,
            },
            progress,
            Vec::new(),
        ),
        (
            JobPhase::Stopping {
                cause,
                grace_expired: false,
            },
            SingleEvent::GraceExpired,
        ) => applied_single(
            JobPhase::Stopping {
                cause,
                grace_expired: true,
            },
            progress,
            vec![Effect::ForceKill(job)],
        ),
        (
            JobPhase::Stopping {
                cause:
                    StopCause::Cancel {
                        reason,
                        budget_note,
                    },
                ..
            },
            SingleEvent::ForcedKill,
        ) => applied_single(
            JobPhase::Terminal(TerminalState::Cancelled(CancelDetail {
                reason,
                forced: true,
                budget_note,
            })),
            progress,
            Vec::new(),
        ),
        (
            JobPhase::Stopping {
                cause: StopCause::Budget(kind),
                ..
            },
            SingleEvent::ForcedKill,
        ) => applied_single(
            JobPhase::Terminal(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind,
                forced: true,
            })),
            progress,
            Vec::new(),
        ),
        (JobPhase::Queued | JobPhase::Running, SingleEvent::KernelOomKilled) => applied_single(
            JobPhase::Terminal(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind: BudgetKind::Memory,
                forced: true,
            })),
            progress,
            Vec::new(),
        ),
        (
            JobPhase::Stopping {
                cause:
                    StopCause::Cancel {
                        reason,
                        budget_note,
                    },
                ..
            },
            SingleEvent::KernelOomKilled,
        ) => applied_single(
            JobPhase::Terminal(TerminalState::Cancelled(CancelDetail {
                reason,
                forced: true,
                budget_note: budget_note.or(Some(BudgetKind::Memory)),
            })),
            progress,
            Vec::new(),
        ),
        (
            JobPhase::Stopping {
                cause: StopCause::Budget(kind),
                ..
            },
            SingleEvent::KernelOomKilled,
        ) => applied_single(
            JobPhase::Terminal(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind,
                forced: true,
            })),
            progress,
            Vec::new(),
        ),
        (JobPhase::Queued | JobPhase::Running, SingleEvent::Finished(report)) => applied_single(
            JobPhase::Terminal(finish_report_to_terminal(report, progress)),
            progress,
            Vec::new(),
        ),
        (
            JobPhase::Stopping {
                cause:
                    StopCause::Cancel {
                        reason,
                        budget_note,
                    },
                ..
            },
            SingleEvent::Finished(report),
        ) => {
            let final_note = match report {
                FinishReport::BudgetStop(kind) => budget_note.or(Some(kind)),
                _ => budget_note,
            };
            applied_single(
                JobPhase::Terminal(TerminalState::Cancelled(CancelDetail {
                    reason,
                    forced: false,
                    budget_note: final_note,
                })),
                progress,
                Vec::new(),
            )
        }
        (
            JobPhase::Stopping {
                cause: StopCause::Budget(kind),
                ..
            },
            SingleEvent::Finished(_),
        ) => applied_single(
            JobPhase::Terminal(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind,
                forced: false,
            })),
            progress,
            Vec::new(),
        ),
        _ => drop_unchanged(phase, progress),
    }
}

/// Pure single-job transition table for cancellation and superseding requests.
pub fn apply_single_cancel(job: JobId, phase: JobPhase, reason: CancelReason) -> CancelTransition {
    match phase {
        JobPhase::Queued => CancelTransition {
            next_phase: JobPhase::Terminal(TerminalState::Cancelled(CancelDetail {
                reason,
                forced: false,
                budget_note: None,
            })),
            ack: CancelAck::Cancelled,
            effects: vec![Effect::StopWorker(job)],
        },
        JobPhase::Running => CancelTransition {
            next_phase: JobPhase::Stopping {
                cause: StopCause::Cancel {
                    reason,
                    budget_note: None,
                },
                grace_expired: false,
            },
            ack: CancelAck::Requested,
            effects: vec![
                Effect::RequestCooperativeStop(job),
                Effect::StartGracePeriod {
                    job,
                    trigger: GraceTrigger::Cancel,
                },
            ],
        },
        JobPhase::Stopping {
            cause: StopCause::Budget(kind),
            grace_expired,
        } => CancelTransition {
            next_phase: JobPhase::Stopping {
                cause: StopCause::Cancel {
                    reason,
                    budget_note: Some(kind),
                },
                grace_expired,
            },
            ack: CancelAck::Requested,
            effects: vec![Effect::RequestCooperativeStop(job)],
        },
        JobPhase::Stopping {
            cause: StopCause::Cancel { .. },
            ..
        } => CancelTransition {
            next_phase: phase,
            ack: CancelAck::AlreadyRequested,
            effects: Vec::new(),
        },
        JobPhase::Stopping {
            cause: StopCause::ChildHalted,
            ..
        }
        | JobPhase::AwaitingCommitGate => CancelTransition {
            next_phase: JobPhase::Terminal(TerminalState::Cancelled(CancelDetail {
                reason,
                forced: false,
                budget_note: None,
            })),
            ack: CancelAck::Cancelled,
            effects: Vec::new(),
        },
        JobPhase::Terminal(_) => CancelTransition {
            next_phase: phase,
            ack: CancelAck::AlreadyTerminal,
            effects: Vec::new(),
        },
    }
}

/// Pure transition applied to a composite parent when a child is spawned under
/// it.
pub const fn apply_composite_child_spawned(phase: JobPhase) -> JobPhase {
    match phase {
        JobPhase::Queued => JobPhase::Running,
        other => other,
    }
}

/// Pure transition table for direct events delivered to a composite parent.
pub fn apply_composite_event(
    parent: JobId,
    phase: JobPhase,
    event: SingleEvent,
    non_terminal_children: &[JobId],
    any_child_forced: bool,
) -> SingleTransition {
    if phase.is_terminal() {
        return drop_unchanged(phase, SingleStageProgress::COMPOSITE);
    }

    match (phase, event) {
        (JobPhase::Queued, SingleEvent::Started) => applied_single(
            JobPhase::Running,
            SingleStageProgress::COMPOSITE,
            Vec::new(),
        ),
        (JobPhase::Queued | JobPhase::Running, SingleEvent::BudgetExceeded(kind)) => {
            if non_terminal_children.is_empty() {
                applied_single(
                    JobPhase::Terminal(TerminalState::ResourceExhausted(ExhaustionDetail {
                        kind,
                        forced: any_child_forced,
                    })),
                    SingleStageProgress::COMPOSITE,
                    Vec::new(),
                )
            } else {
                let mut effects = Vec::with_capacity(non_terminal_children.len() + 1);
                for &child in non_terminal_children {
                    effects.push(Effect::CancelChild {
                        parent,
                        child,
                        reason: CancelReason::ParentCancelled,
                    });
                }
                effects.push(Effect::StartGracePeriod {
                    job: parent,
                    trigger: GraceTrigger::Budget(kind),
                });
                applied_single(
                    JobPhase::Stopping {
                        cause: StopCause::Budget(kind),
                        grace_expired: false,
                    },
                    SingleStageProgress::COMPOSITE,
                    effects,
                )
            }
        }
        (JobPhase::AwaitingCommitGate, SingleEvent::BudgetExceeded(kind)) => applied_single(
            JobPhase::Terminal(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind,
                forced: any_child_forced,
            })),
            SingleStageProgress::COMPOSITE,
            Vec::new(),
        ),
        (
            JobPhase::Stopping {
                cause: StopCause::ChildHalted,
                ..
            },
            SingleEvent::BudgetExceeded(_),
        ) => drop_unchanged(phase, SingleStageProgress::COMPOSITE),
        (
            JobPhase::Stopping {
                cause:
                    StopCause::Cancel {
                        reason,
                        budget_note,
                    },
                grace_expired,
            },
            SingleEvent::BudgetExceeded(kind),
        ) => applied_single(
            JobPhase::Stopping {
                cause: StopCause::Cancel {
                    reason,
                    budget_note: budget_note.or(Some(kind)),
                },
                grace_expired,
            },
            SingleStageProgress::COMPOSITE,
            Vec::new(),
        ),
        (
            JobPhase::Stopping {
                cause,
                grace_expired: false,
            },
            SingleEvent::GraceExpired,
        ) => {
            let effects = non_terminal_children
                .iter()
                .map(|&child| Effect::ForceKillChild { parent, child })
                .collect();
            applied_single(
                JobPhase::Stopping {
                    cause,
                    grace_expired: true,
                },
                SingleStageProgress::COMPOSITE,
                effects,
            )
        }
        _ => drop_unchanged(phase, SingleStageProgress::COMPOSITE),
    }
}

/// Pure transition table for cancelling or superseding a composite parent.
pub fn apply_composite_cancel(
    parent: JobId,
    phase: JobPhase,
    reason: CancelReason,
    non_terminal_children: &[JobId],
    any_child_forced: bool,
) -> CancelTransition {
    let child_cancels = |children: &[JobId]| -> Vec<Effect> {
        children
            .iter()
            .map(|&child| Effect::CancelChild {
                parent,
                child,
                reason: CancelReason::ParentCancelled,
            })
            .collect()
    };

    match phase {
        JobPhase::Terminal(_) => CancelTransition {
            next_phase: phase,
            ack: CancelAck::AlreadyTerminal,
            effects: Vec::new(),
        },
        JobPhase::Stopping {
            cause: StopCause::Cancel { .. },
            ..
        } => CancelTransition {
            next_phase: phase,
            ack: CancelAck::AlreadyRequested,
            effects: Vec::new(),
        },
        JobPhase::AwaitingCommitGate => CancelTransition {
            next_phase: JobPhase::Terminal(TerminalState::Cancelled(CancelDetail {
                reason,
                forced: any_child_forced,
                budget_note: None,
            })),
            ack: CancelAck::Cancelled,
            effects: Vec::new(),
        },
        JobPhase::Queued
        | JobPhase::Running
        | JobPhase::Stopping {
            cause: StopCause::ChildHalted,
            ..
        } => {
            if non_terminal_children.is_empty() {
                CancelTransition {
                    next_phase: JobPhase::Terminal(TerminalState::Cancelled(CancelDetail {
                        reason,
                        forced: any_child_forced,
                        budget_note: None,
                    })),
                    ack: CancelAck::Cancelled,
                    effects: Vec::new(),
                }
            } else {
                let grace_expired = matches!(
                    phase,
                    JobPhase::Stopping {
                        grace_expired: true,
                        ..
                    }
                );
                let mut effects = child_cancels(non_terminal_children);
                if !grace_expired {
                    effects.push(Effect::StartGracePeriod {
                        job: parent,
                        trigger: GraceTrigger::Cancel,
                    });
                }
                CancelTransition {
                    next_phase: JobPhase::Stopping {
                        cause: StopCause::Cancel {
                            reason,
                            budget_note: None,
                        },
                        grace_expired,
                    },
                    ack: CancelAck::Requested,
                    effects,
                }
            }
        }
        JobPhase::Stopping {
            cause: StopCause::Budget(kind),
            grace_expired,
        } => {
            if non_terminal_children.is_empty() {
                CancelTransition {
                    next_phase: JobPhase::Terminal(TerminalState::Cancelled(CancelDetail {
                        reason,
                        forced: any_child_forced,
                        budget_note: Some(kind),
                    })),
                    ack: CancelAck::Cancelled,
                    effects: Vec::new(),
                }
            } else {
                CancelTransition {
                    next_phase: JobPhase::Stopping {
                        cause: StopCause::Cancel {
                            reason,
                            budget_note: Some(kind),
                        },
                        grace_expired,
                    },
                    ack: CancelAck::Requested,
                    effects: child_cancels(non_terminal_children),
                }
            }
        }
    }
}

/// Pure parent-child composition table evaluated whenever a created child
/// reaches a terminal state.
///
/// Rules:
/// - A parent publishes its single terminal state strictly after every created
///   child has reached a terminal state.
/// - If the parent already accepted cancellation, its terminal state is always
///   `Cancelled` (with `forced` set if any child required forced termination).
/// - Otherwise, if the parent accepted its own `BudgetExceeded(kind)`, its
///   terminal state is `ResourceExhausted { kind, forced }`.
/// - Otherwise, the first halting child outcome (`Failed`, `ResourceExhausted`,
///   `Cancelled`, `Completed(SemanticError)`, or `Completed(NeedsExecRight)`)
///   fixes the parent's terminal state, halts subsequent stages, and requests
///   cancellation of remaining active siblings. Later child terminals arriving
///   during drain (including sibling teardown `Cancelled` or later failures)
///   never overwrite that first-accepted cause.
/// - When every expected child completes cleanly (`Completed(Succeeded)`), a
///   checking parent moves to `AwaitingCommitGate` and a non-checking parent
///   terminates as `Completed(Succeeded(Standard))`.
pub fn apply_composite_child_terminal(input: CompositeChildInput<'_>) -> CompositeTransition {
    if input.phase.is_terminal() {
        return CompositeTransition {
            next_phase: input.phase,
            next_first_halt: input.first_halt,
            next_any_child_forced: input.any_child_forced,
            outcome: EventOutcome::Drop,
            increment_late_dropped: true,
            effects: Vec::new(),
        };
    }

    let any_forced = input.any_child_forced || input.child_terminal.is_forced();

    match input.phase {
        JobPhase::Stopping {
            cause:
                StopCause::Cancel {
                    reason,
                    budget_note,
                },
            grace_expired,
        } => {
            let next_phase = if input.remaining_active_children == 0 {
                JobPhase::Terminal(TerminalState::Cancelled(CancelDetail {
                    reason,
                    forced: any_forced,
                    budget_note,
                }))
            } else {
                JobPhase::Stopping {
                    cause: StopCause::Cancel {
                        reason,
                        budget_note,
                    },
                    grace_expired,
                }
            };
            CompositeTransition {
                next_phase,
                next_first_halt: input.first_halt,
                next_any_child_forced: any_forced,
                outcome: EventOutcome::Applied,
                increment_late_dropped: false,
                effects: Vec::new(),
            }
        }
        JobPhase::Stopping {
            cause: StopCause::Budget(kind),
            grace_expired,
        } => {
            let next_phase = if input.remaining_active_children == 0 {
                JobPhase::Terminal(TerminalState::ResourceExhausted(ExhaustionDetail {
                    kind,
                    forced: any_forced,
                }))
            } else {
                JobPhase::Stopping {
                    cause: StopCause::Budget(kind),
                    grace_expired,
                }
            };
            CompositeTransition {
                next_phase,
                next_first_halt: input.first_halt,
                next_any_child_forced: any_forced,
                outcome: EventOutcome::Applied,
                increment_late_dropped: false,
                effects: Vec::new(),
            }
        }
        JobPhase::Stopping {
            cause: StopCause::ChildHalted,
            grace_expired,
        } => {
            let preserved = input.first_halt.unwrap_or(input.child_terminal);
            let next_phase = if input.remaining_active_children == 0 {
                JobPhase::Terminal(preserved)
            } else {
                JobPhase::Stopping {
                    cause: StopCause::ChildHalted,
                    grace_expired,
                }
            };
            CompositeTransition {
                next_phase,
                next_first_halt: Some(preserved),
                next_any_child_forced: any_forced,
                outcome: EventOutcome::Applied,
                increment_late_dropped: false,
                effects: Vec::new(),
            }
        }
        JobPhase::Queued | JobPhase::Running => {
            if input.child_terminal.is_succeeded() {
                let next_phase = if input.remaining_active_children == 0
                    && input.created_children == input.expected_children
                {
                    if input.has_commit_gate {
                        JobPhase::AwaitingCommitGate
                    } else {
                        JobPhase::Terminal(TerminalState::Completed(CompletedOutcome::Succeeded(
                            CompletionKind::Standard,
                        )))
                    }
                } else {
                    JobPhase::Running
                };
                CompositeTransition {
                    next_phase,
                    next_first_halt: input.first_halt,
                    next_any_child_forced: any_forced,
                    outcome: EventOutcome::Applied,
                    increment_late_dropped: false,
                    effects: Vec::new(),
                }
            } else {
                let fixed_cause = input.first_halt.unwrap_or(input.child_terminal);
                if input.remaining_active_children == 0 {
                    CompositeTransition {
                        next_phase: JobPhase::Terminal(fixed_cause),
                        next_first_halt: Some(fixed_cause),
                        next_any_child_forced: any_forced,
                        outcome: EventOutcome::Applied,
                        increment_late_dropped: false,
                        effects: Vec::new(),
                    }
                } else {
                    let effects = input
                        .non_terminal_siblings
                        .iter()
                        .map(|&sibling| Effect::CancelChild {
                            parent: input.parent,
                            child: sibling,
                            reason: CancelReason::ParentCancelled,
                        })
                        .collect();
                    CompositeTransition {
                        next_phase: JobPhase::Stopping {
                            cause: StopCause::ChildHalted,
                            grace_expired: false,
                        },
                        next_first_halt: Some(fixed_cause),
                        next_any_child_forced: any_forced,
                        outcome: EventOutcome::Applied,
                        increment_late_dropped: false,
                        effects,
                    }
                }
            }
        }
        JobPhase::AwaitingCommitGate | JobPhase::Terminal(_) => CompositeTransition {
            next_phase: input.phase,
            next_first_halt: input.first_halt,
            next_any_child_forced: input.any_child_forced,
            outcome: EventOutcome::Drop,
            increment_late_dropped: input.phase.is_terminal(),
            effects: Vec::new(),
        },
    }
}

/// Pure transition for the atomic check-conclusion commit gate.
///
/// This is the sole transition in the crate that emits
/// [`Effect::SubmitCheckConclusion`].
pub fn apply_commit_gate(job: JobId, phase: JobPhase, has_commit_gate: bool) -> SingleTransition {
    if phase == JobPhase::AwaitingCommitGate && has_commit_gate {
        applied_single(
            JobPhase::Terminal(TerminalState::Completed(CompletedOutcome::Succeeded(
                CompletionKind::CheckCommitted,
            ))),
            SingleStageProgress::COMPOSITE,
            vec![Effect::SubmitCheckConclusion(job)],
        )
    } else {
        drop_unchanged(phase, SingleStageProgress::COMPOSITE)
    }
}
