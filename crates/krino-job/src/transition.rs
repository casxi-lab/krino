//! Centralized pure transition table for single jobs and parent-child
//! composition.
//!
//! Every state transition rule in `krino-job` lives in this module so that
//! future contract alignment only needs to inspect or replace one table.

#![forbid(unsafe_code)]

use crate::types::{
    BudgetKind, CancelAck, CancelDetail, CancelReason, CompletedOutcome, CompletionKind, Effect,
    EventOutcome, ExhaustionDetail, FinishReport, JobId, JobPhase, SingleEvent, StopCause,
    TerminalState,
};

/// Result of applying a non-cancel event to a job.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SingleTransition {
    /// Next lifecycle phase of the job.
    pub next_phase: JobPhase,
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

const fn drop_unchanged(phase: JobPhase) -> SingleTransition {
    SingleTransition {
        next_phase: phase,
        outcome: EventOutcome::Drop,
        increment_late_dropped: phase.is_terminal(),
        effects: Vec::new(),
    }
}

/// Maps a worker's [`FinishReport`] to a [`TerminalState`] when no cancellation
/// or budget stop was previously accepted.
const fn finish_report_to_terminal(report: FinishReport) -> TerminalState {
    match report {
        FinishReport::CompletedOk => {
            TerminalState::Completed(CompletedOutcome::Succeeded(CompletionKind::Standard))
        }
        FinishReport::SemanticError(err) => {
            TerminalState::Completed(CompletedOutcome::SemanticError(err))
        }
        FinishReport::NeedsExecRight => TerminalState::Completed(CompletedOutcome::NeedsExecRight),
        FinishReport::Cancelled => TerminalState::Cancelled(CancelDetail {
            reason: CancelReason::UserStop,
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

/// Pure single-job transition table for worker, budget, grace, kill, OOM, and
/// late-message events.
pub fn apply_single_event(job: JobId, phase: JobPhase, event: SingleEvent) -> SingleTransition {
    if phase.is_terminal() {
        return drop_unchanged(phase);
    }

    match (phase, event) {
        (JobPhase::Queued, SingleEvent::Started) => SingleTransition {
            next_phase: JobPhase::Running,
            outcome: EventOutcome::Applied,
            increment_late_dropped: false,
            effects: Vec::new(),
        },
        (JobPhase::Running, SingleEvent::StageDone { .. }) => SingleTransition {
            next_phase: JobPhase::Running,
            outcome: EventOutcome::Applied,
            increment_late_dropped: false,
            effects: Vec::new(),
        },
        (JobPhase::Queued, SingleEvent::BudgetExceeded(kind)) => SingleTransition {
            next_phase: JobPhase::Terminal(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind,
                forced: false,
            })),
            outcome: EventOutcome::Applied,
            increment_late_dropped: false,
            effects: vec![Effect::StopWorker(job)],
        },
        (JobPhase::Running, SingleEvent::BudgetExceeded(kind)) => SingleTransition {
            next_phase: JobPhase::Stopping {
                cause: StopCause::Budget(kind),
                grace_expired: false,
            },
            outcome: EventOutcome::Applied,
            increment_late_dropped: false,
            effects: vec![
                Effect::RequestCooperativeStop(job),
                Effect::StartGracePeriod { job, kind },
            ],
        },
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
        ) => {
            let effects = if grace_expired {
                Vec::new()
            } else {
                vec![Effect::StartGracePeriod { job, kind }]
            };
            SingleTransition {
                next_phase: JobPhase::Stopping {
                    cause: StopCause::Cancel {
                        reason,
                        budget_note: budget_note.or(Some(kind)),
                    },
                    grace_expired,
                },
                outcome: EventOutcome::Applied,
                increment_late_dropped: false,
                effects,
            }
        }
        (
            JobPhase::Stopping {
                cause,
                grace_expired: false,
            },
            SingleEvent::GraceExpired,
        ) => SingleTransition {
            next_phase: JobPhase::Stopping {
                cause,
                grace_expired: true,
            },
            outcome: EventOutcome::Applied,
            increment_late_dropped: false,
            effects: vec![Effect::ForceKill(job)],
        },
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
        ) => SingleTransition {
            next_phase: JobPhase::Terminal(TerminalState::Cancelled(CancelDetail {
                reason,
                forced: true,
                budget_note,
            })),
            outcome: EventOutcome::Applied,
            increment_late_dropped: false,
            effects: Vec::new(),
        },
        (
            JobPhase::Stopping {
                cause: StopCause::Budget(kind),
                ..
            },
            SingleEvent::ForcedKill,
        ) => SingleTransition {
            next_phase: JobPhase::Terminal(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind,
                forced: true,
            })),
            outcome: EventOutcome::Applied,
            increment_late_dropped: false,
            effects: Vec::new(),
        },
        (JobPhase::Queued | JobPhase::Running, SingleEvent::KernelOomKilled) => SingleTransition {
            next_phase: JobPhase::Terminal(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind: BudgetKind::Memory,
                forced: true,
            })),
            outcome: EventOutcome::Applied,
            increment_late_dropped: false,
            effects: Vec::new(),
        },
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
        ) => SingleTransition {
            next_phase: JobPhase::Terminal(TerminalState::Cancelled(CancelDetail {
                reason,
                forced: true,
                budget_note: budget_note.or(Some(BudgetKind::Memory)),
            })),
            outcome: EventOutcome::Applied,
            increment_late_dropped: false,
            effects: Vec::new(),
        },
        (
            JobPhase::Stopping {
                cause: StopCause::Budget(kind),
                ..
            },
            SingleEvent::KernelOomKilled,
        ) => SingleTransition {
            next_phase: JobPhase::Terminal(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind,
                forced: true,
            })),
            outcome: EventOutcome::Applied,
            increment_late_dropped: false,
            effects: Vec::new(),
        },
        (JobPhase::Queued | JobPhase::Running, SingleEvent::Finished(report)) => SingleTransition {
            next_phase: JobPhase::Terminal(finish_report_to_terminal(report)),
            outcome: EventOutcome::Applied,
            increment_late_dropped: false,
            effects: Vec::new(),
        },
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
            SingleTransition {
                next_phase: JobPhase::Terminal(TerminalState::Cancelled(CancelDetail {
                    reason,
                    forced: false,
                    budget_note: final_note,
                })),
                outcome: EventOutcome::Applied,
                increment_late_dropped: false,
                effects: Vec::new(),
            }
        }
        (
            JobPhase::Stopping {
                cause: StopCause::Budget(kind),
                ..
            },
            SingleEvent::Finished(_),
        ) => SingleTransition {
            next_phase: JobPhase::Terminal(TerminalState::ResourceExhausted(ExhaustionDetail {
                kind,
                forced: false,
            })),
            outcome: EventOutcome::Applied,
            increment_late_dropped: false,
            effects: Vec::new(),
        },
        _ => drop_unchanged(phase),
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
            effects: vec![Effect::RequestCooperativeStop(job)],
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
        return drop_unchanged(phase);
    }

    match (phase, event) {
        (JobPhase::Queued, SingleEvent::Started) => SingleTransition {
            next_phase: JobPhase::Running,
            outcome: EventOutcome::Applied,
            increment_late_dropped: false,
            effects: Vec::new(),
        },
        (JobPhase::Queued | JobPhase::Running, SingleEvent::BudgetExceeded(kind)) => {
            if non_terminal_children.is_empty() {
                SingleTransition {
                    next_phase: JobPhase::Terminal(TerminalState::ResourceExhausted(
                        ExhaustionDetail {
                            kind,
                            forced: any_child_forced,
                        },
                    )),
                    outcome: EventOutcome::Applied,
                    increment_late_dropped: false,
                    effects: Vec::new(),
                }
            } else {
                let mut effects = Vec::with_capacity(non_terminal_children.len() + 1);
                for &child in non_terminal_children {
                    effects.push(Effect::CancelChild {
                        parent,
                        child,
                        reason: CancelReason::ParentCancelled,
                    });
                }
                effects.push(Effect::StartGracePeriod { job: parent, kind });
                SingleTransition {
                    next_phase: JobPhase::Stopping {
                        cause: StopCause::Budget(kind),
                        grace_expired: false,
                    },
                    outcome: EventOutcome::Applied,
                    increment_late_dropped: false,
                    effects,
                }
            }
        }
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
        ) => SingleTransition {
            next_phase: JobPhase::Stopping {
                cause: StopCause::Cancel {
                    reason,
                    budget_note: budget_note.or(Some(kind)),
                },
                grace_expired,
            },
            outcome: EventOutcome::Applied,
            increment_late_dropped: false,
            effects: Vec::new(),
        },
        _ => drop_unchanged(phase),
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
                CancelTransition {
                    next_phase: JobPhase::Stopping {
                        cause: StopCause::Cancel {
                            reason,
                            budget_note: None,
                        },
                        grace_expired: false,
                    },
                    ack: CancelAck::Requested,
                    effects: child_cancels(non_terminal_children),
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
        SingleTransition {
            next_phase: JobPhase::Terminal(TerminalState::Completed(CompletedOutcome::Succeeded(
                CompletionKind::CheckCommitted,
            ))),
            outcome: EventOutcome::Applied,
            increment_late_dropped: false,
            effects: vec![Effect::SubmitCheckConclusion(job)],
        }
    } else {
        drop_unchanged(phase)
    }
}
