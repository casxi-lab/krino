//! Temporary single-point mutation probe for `krino-check-runner` (do not merge).
//!
//! Runs the unmodified `krino-check-runner` baseline suite first, then applies
//! each mutation one at a time, compiles with `--no-run` so build failures are
//! never counted as killed, runs the targeted test in its own process group
//! with a bounded wall-clock timeout (killing the whole process group on
//! timeout so pipes close promptly), records the failing assertion excerpt,
//! restores the file byte-for-byte, and checks the restored digest against
//! baseline.

use std::collections::{BTreeMap, btree_map::Entry};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use crate::check::{self, Facts};

const PER_MUTANT_TIMEOUT: Duration = Duration::from_secs(45);

#[derive(Clone, Copy)]
enum TestTarget {
    Lib,
    WorkerAndProtocol,
    HostRunner,
}

impl TestTarget {
    fn cargo_args(self) -> &'static [&'static str] {
        match self {
            Self::Lib => &["--lib"],
            Self::WorkerAndProtocol => &["--test", "worker_and_protocol"],
            Self::HostRunner => &["--test", "host_runner"],
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MutantKind {
    SinglePoint,
    SinglePointEquivalent,
    TwoPointDiagnostic,
}

struct Mutant {
    id: &'static str,
    kind: MutantKind,
    rel_path: &'static str,
    edits: &'static [(&'static str, &'static str)],
    test_target: TestTarget,
    test_name: &'static str,
}

const MUTANTS: &[Mutant] = &[
    Mutant {
        id: "probe_01_worker_skip_pre_exec_verify",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/bin/krino-check-worker.rs",
        edits: &[(
            "            verify_binary_digest(\n                &staged_binary,\n                cfg.expected_sha256,\n                MAX_CHECKER_BINARY_BYTES,\n            )\n            .map(|_| ())",
            "            let _ = (&staged_binary, cfg.expected_sha256, MAX_CHECKER_BINARY_BYTES);\n            Ok::<(), &'static str>(())",
        )],
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "worker_pre_exec_digest_mismatch_aborts_with_zero_launches",
    },
    Mutant {
        id: "probe_02_dual_skip_reverify",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "    let reverify = request.handoff.reverify_after_check();",
            "    let reverify: Result<(), krino_check::seal::SealError> = Ok(());",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "reverify_tamper_after_check_returns_invalidated_and_never_commits_parent",
    },
    Mutant {
        id: "probe_03_single_skip_reverify",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "    if let Err(error) = request.handoff.reverify_after_check() {",
            "    if let Err(error) = Ok::<(), krino_check::seal::SealError>(()) {",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "single_checker_api_requires_handoff_reverifies_and_omits_synthesis",
    },
    Mutant {
        id: "probe_04_commit_gate_skip_check",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "    if gate == EventOutcome::Applied && committed_ok && count == 1 {",
            "    if { let _ = (gate, committed_ok, count); true } {",
        )],
        test_target: TestTarget::Lib,
        test_name: "runner::tests::commit_gate_failure_degrades_accepted_synthesis_to_error",
    },
    Mutant {
        id: "probe_05_reclassify_accept_contradictory_succeeded",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        edits: &[(
            "    if expect_acc && out != accepted {",
            "    if false && expect_acc && out != accepted {",
        )],
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "reclassification_cross_check_matrix",
    },
    Mutant {
        id: "probe_06_reclassify_accept_missing_result_on_succeeded",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        edits: &[(
            "    let rf = match verify_completed_result(handoff_report, kind, exp, result, label) {\n        Ok(rf) => rf,\n        Err(msg) => return err_out(msg, false),\n    };",
            "    let rf = match verify_completed_result(handoff_report, kind, exp, result, label) {\n        Ok(rf) => rf,\n        Err(_) if expect_acc => {\n            return ReclassifiedOutcome {\n                outcome: accepted,\n                zero_declarations: false,\n                discrepancy: None,\n            };\n        }\n        Err(msg) => return err_out(msg, false),\n    };",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "first_child_succeeded_with_bad_result_cancels_parent_and_runs_paranoid_standalone",
    },
    Mutant {
        id: "probe_07_result_read_drop_size_cap",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        edits: &[(
            "    let bytes = match read_regular_file_bounded(path, MAX_WORKER_RESULT_BYTES) {",
            "    let bytes = match read_regular_file_bounded(path, MAX_WORKER_RESULT_BYTES * 16) {",
        )],
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "read_and_validate_worker_result_rejects_oversize_symlink_and_mismatches",
    },
    Mutant {
        id: "probe_08_dual_skip_cancel_parent_on_bad_first",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "        if term.is_none_or(TerminalState::is_succeeded) {\n            runner_cancelled_parent |= cancel_parent_if_active(layer, parent_id);\n        }",
            "        if false && term.is_none_or(TerminalState::is_succeeded) {\n            runner_cancelled_parent |= cancel_parent_if_active(layer, parent_id);\n        }",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "first_child_succeeded_with_bad_result_cancels_parent_and_runs_paranoid_standalone",
    },
    Mutant {
        id: "probe_09a_worker_skip_zero_decl_guard",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/bin/krino-check-worker.rs",
        edits: &[(
            "    let accepted = !pre_trim_zero_decl\n        && match cfg.checker {\n            CheckerKind::ConRon => {\n                !result.stdout_truncated\n                    && classify_con_ron(result.process_status(), &result.stdout)\n                        == ConRonOutcome::Accepted\n            }",
            "    let _ = pre_trim_zero_decl;\n    let accepted = match cfg.checker {\n            CheckerKind::ConRon => {\n                !result.stdout_truncated\n                    && classify_con_ron(result.process_status(), \"\")\n                        == ConRonOutcome::Accepted\n            }",
        )],
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "worker_enforces_zero_decl_paranoid_exit1_overflow_drain_and_clean_env",
    },
    Mutant {
        id: "probe_09b_protocol_skip_zero_decl_forward",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        edits: &[(
            "    let out = classify(rf.process_status(), &rf.stdout);",
            "    let out = classify(rf.process_status(), \"\");",
        )],
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "reclassification_cross_check_matrix",
    },
    Mutant {
        id: "probe_10_dual_skip_second_checker_on_non_accept",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "    // 2. Run `leanchecker-paranoid` serially as child 2 of `P` or standalone leaf.",
            "    if par_parent.is_none() {\n        let parent_terminal = layer.terminal(parent_id).unwrap_or(TerminalState::Cancelled(user_cancel()));\n        let par_rec = base_record(CheckerKind::LeanCheckerParanoid, None, Vec::new(), 1, 0);\n        return Ok(CheckRunOutcome::Synthesized(Box::new(DualCheckReport {\n            proof_sha256,\n            seal_digest,\n            parent_job_id: parent_id,\n            parent_terminal,\n            conclusion_committed: false,\n            synthesis: synthesize(cr_out, ParanoidOutcome::Error),\n            con_ron: *cr_rec,\n            leanchecker_paranoid: par_rec,\n        })));\n    }",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "serial_non_overlap_across_accept_reject_decline_error_oom_and_bad_result",
    },
    Mutant {
        id: "probe_11_dual_launch_second_after_first_cancelled",
        kind: MutantKind::SinglePointEquivalent,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "            Err((d, ce)) => return Ok(dual_cancelled(d, ce)),",
            "            Err((_, ce)) => {\n                cancel.store(false, Ordering::Release);\n                let mut rec = base_record(CheckerKind::ConRon, None, Vec::new(), 1, 0);\n                rec.cleanup_errors = ce;\n                (SingleCheckerVerdict::ConRon(ConRonOutcome::Error), None, Box::new(rec))\n            }",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "mid_run_cancel_kills_live_checker_and_never_launches_second_checker",
    },
    Mutant {
        id: "probe_11b_dual_launch_second_after_first_cancelled_two_point",
        kind: MutantKind::TwoPointDiagnostic,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[
            (
                "            Err((d, ce)) => return Ok(dual_cancelled(d, ce)),",
                "            Err((_, ce)) => {\n                cancel.store(false, Ordering::Release);\n                let mut rec = base_record(CheckerKind::ConRon, None, Vec::new(), 1, 0);\n                rec.cleanup_errors = ce;\n                (SingleCheckerVerdict::ConRon(ConRonOutcome::Error), None, Box::new(rec))\n            }",
            ),
            (
                "    if !runner_cancelled_parent\n        && let Some(TerminalState::Cancelled(detail)) = layer.terminal(parent_id)\n    {\n        return Ok(dual_cancelled(detail, cr_rec.cleanup_errors));\n    }",
                "    if false\n        && !runner_cancelled_parent\n        && let Some(TerminalState::Cancelled(detail)) = layer.terminal(parent_id)\n    {\n        return Ok(dual_cancelled(detail, cr_rec.cleanup_errors));\n    }",
            ),
        ],
        test_target: TestTarget::HostRunner,
        test_name: "mid_run_cancel_kills_live_checker_and_never_launches_second_checker",
    },
    Mutant {
        id: "probe_12_feed_cancelled_terminal_to_synthesize",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "    if let TerminalState::Cancelled(detail) = terminal {\n        return Ok(OneCheckerOutcome::Cancelled {\n            detail,\n            cleanup_errors,\n        });\n    }",
            "    if false {\n        if let TerminalState::Cancelled(detail) = terminal {\n            return Ok(OneCheckerOutcome::Cancelled {\n                detail,\n                cleanup_errors,\n            });\n        }\n    }",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "single_checker_external_cancel_returns_cancelled",
    },
    Mutant {
        id: "probe_13_require_result_file_on_resource_exhausted",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        edits: &[(
            "            let note = match result {\n                Ok(_) | Err(ResultFileReadError::Missing) => None,\n                Err(e) => Some(format!(\"result file note during resource exhaustion: {e}\")),\n            };",
            "            if matches!(result, Err(ResultFileReadError::Missing)) {\n                return err_out(\"missing result file on resource exhausted\".into(), false);\n            }\n            let note = match result {\n                Ok(_) | Err(ResultFileReadError::Missing) => None,\n                Err(e) => Some(format!(\"result file note during resource exhaustion: {e}\")),\n            };",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "resource_exhausted_without_and_with_result_file_maps_to_resource_exhausted",
    },
    Mutant {
        id: "probe_14_stop_draining_stream_at_cap",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        edits: &[(
            "        } else {\n            truncated = true;\n        }",
            "        } else {\n            truncated = true;\n            break;\n        }",
        )],
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "drain_stream_bounded_to_eof_drains_all_bytes_and_flags_truncation",
    },
    Mutant {
        id: "probe_15_result_temp_file_drop_create_new",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        edits: &[(
            "    opts.write(true).create_new(true);",
            "    opts.write(true).create(true).truncate(true);",
        )],
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "write_result_file_atomic_uses_create_new_and_rejects_preexisting_tmp",
    },
    Mutant {
        id: "probe_16a_result_read_drop_checker_mismatch",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        edits: &[(
            "    if parsed.checker != expected_checker {",
            "    if false && parsed.checker != expected_checker {",
        )],
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "read_and_validate_worker_result_rejects_oversize_symlink_and_mismatches",
    },
    Mutant {
        id: "probe_16b_result_read_drop_digest_mismatch",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        edits: &[(
            "    if parsed.proof_sha256 != expected_proof_sha256 {",
            "    if false && parsed.proof_sha256 != expected_proof_sha256 {",
        )],
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "read_and_validate_worker_result_rejects_oversize_symlink_and_mismatches",
    },
    Mutant {
        id: "probe_16c_reclassify_drop_argv_mismatch",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        edits: &[(
            "    if rf.pre_exec_error.is_none() && rf.argv != exp.argv {",
            "    if false && rf.pre_exec_error.is_none() && rf.argv != exp.argv {",
        )],
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "reclassification_cross_check_matrix",
    },
    Mutant {
        id: "probe_17a_unconditional_pinned_revision",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "    (binary.expected_sha256 == checker.expected_digest()).then_some(checker.pinned_revision())",
            "    let _ = binary;\n    Some(checker.pinned_revision())",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "dual_accept_commits_parent_once_and_checks_commit_gate",
    },
    Mutant {
        id: "probe_17b_set_verified_digest_on_pre_exec_error",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "            if !is_exhausted && !has_discrepancy && rf.pre_exec_error.is_none() {",
            "            if !is_exhausted && !has_discrepancy {",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "post_stage_pre_exec_swap_aborts_with_zero_launches_and_classifies_error",
    },
    Mutant {
        id: "probe_18a_dual_drop_post_reverify_cancel",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "    if reverify.is_err() || cancel.load(Ordering::Acquire) {",
            "    if reverify.is_err() {",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "cancel_after_second_checker_and_single_checker_terminal_skips_commit_and_completion",
    },
    Mutant {
        id: "probe_18b_single_drop_post_reverify_cancel",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "    if cancel.load(Ordering::Acquire) {\n        return Ok(single_cancelled(user_cancel(), record.cleanup_errors));\n    }",
            "    if false && cancel.load(Ordering::Acquire) {\n        return Ok(single_cancelled(user_cancel(), record.cleanup_errors));\n    }",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "cancel_after_second_checker_and_single_checker_terminal_skips_commit_and_completion",
    },
    Mutant {
        id: "probe_19a_worker_drop_con_ron_truncated_guard",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/bin/krino-check-worker.rs",
        edits: &[(
            "                !result.stdout_truncated\n                    && classify_con_ron(result.process_status(), &result.stdout)",
            "                classify_con_ron(result.process_status(), &result.stdout)",
        )],
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "worker_con_ron_exit_zero_with_truncated_stdout_fails_closed",
    },
    Mutant {
        id: "probe_19b_protocol_drop_con_ron_truncated_guard",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        edits: &[("    if trunc_exit0 {", "    if false && trunc_exit0 {")],
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "reclassification_cross_check_matrix",
    },
    Mutant {
        id: "probe_20_drop_unconfirmed_teardown_report",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "    if started && rec.teardown_scope == TeardownScope::Unconfirmed {",
            "    if false && started && rec.teardown_scope == TeardownScope::Unconfirmed {",
        )],
        test_target: TestTarget::Lib,
        test_name: "runner::tests::collect_job_cleanup_errors_matrix",
    },
    Mutant {
        id: "probe_21_drop_started_guard_on_unconfirmed",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "    if started && rec.teardown_scope == TeardownScope::Unconfirmed {",
            "    if { let _ = started; rec.teardown_scope == TeardownScope::Unconfirmed } {",
        )],
        test_target: TestTarget::Lib,
        test_name: "runner::tests::collect_job_cleanup_errors_matrix",
    },
    Mutant {
        id: "probe_22_skip_retry_verify_in_etxtbsy_loop",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        edits: &[(
            "        if let Err(error) = verify(attempt) {\n            return Err(VerifiedSpawnError::VerifyFailed { attempt, error });\n        }",
            "        if attempt == 0\n            && let Err(error) = verify(attempt)\n        {\n            return Err(VerifiedSpawnError::VerifyFailed { attempt, error });\n        }",
        )],
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "retry_verified_spawn_re_verifies_before_every_etxtbsy_retry",
    },
    Mutant {
        id: "probe_23_populate_exit_code_on_exhausted",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "            if !is_exhausted {\n                (rec.exit_code, rec.signal) = (rf.exit_code, rf.signal);\n            }",
            "            {\n                (rec.exit_code, rec.signal) = (rf.exit_code, rf.signal);\n            }",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "resource_exhausted_without_and_with_result_file_maps_to_resource_exhausted",
    },
    Mutant {
        id: "probe_24a_skip_external_parent_cancel_before_child2",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "    if !runner_cancelled_parent\n        && let Some(TerminalState::Cancelled(detail)) = layer.terminal(parent_id)\n    {\n        return Ok(dual_cancelled(detail, cr_rec.cleanup_errors));\n    }",
            "    if false\n        && !runner_cancelled_parent\n        && let Some(TerminalState::Cancelled(detail)) = layer.terminal(parent_id)\n    {\n        return Ok(dual_cancelled(detail, cr_rec.cleanup_errors));\n    }",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "external_parent_cancel_returns_cancelled",
    },
    Mutant {
        id: "probe_24b_skip_external_parent_cancel_before_commit",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "    if !runner_cancelled_parent\n        && let Some(TerminalState::Cancelled(detail)) = layer.terminal(parent_id)\n    {\n        let cleanup_errors = merge_cleanup(cr_rec.cleanup_errors, par_rec.cleanup_errors);\n        return Ok(dual_cancelled(detail, cleanup_errors));\n    }",
            "    if false\n        && !runner_cancelled_parent\n        && let Some(TerminalState::Cancelled(detail)) = layer.terminal(parent_id)\n    {\n        let cleanup_errors = merge_cleanup(cr_rec.cleanup_errors, par_rec.cleanup_errors);\n        return Ok(dual_cancelled(detail, cleanup_errors));\n    }",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "external_parent_cancel_returns_cancelled",
    },
    Mutant {
        id: "probe_25_memory_peak_always_none",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/bin/krino-check-worker.rs",
        edits: &[(
            "fn read_self_cgroup_memory_peak() -> Option<u64> {\n    let text = std::fs::read_to_string(\"/proc/self/cgroup\").ok()?;",
            "fn read_self_cgroup_memory_peak() -> Option<u64> {\n    if true {\n        return None;\n    }\n    let text = std::fs::read_to_string(\"/proc/self/cgroup\").ok()?;",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "cgroup_v2_dual_accept_records_peak_memory_and_commits",
    },
    Mutant {
        id: "probe_26_started_only_checks_killed",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "    let started = rec.stdout_snapshot.is_some()\n        || rec.stderr_snapshot.is_some()\n        || rec.output_summary.is_some()\n        || rec.stop_timeline.killed;",
            "    let started = rec.stop_timeline.killed;",
        )],
        test_target: TestTarget::Lib,
        test_name: "runner::tests::collect_job_cleanup_errors_matrix",
    },
    Mutant {
        id: "probe_27_drop_job_cleanup_merge",
        kind: MutantKind::SinglePoint,
        rel_path: "crates/krino-check-runner/src/runner.rs",
        edits: &[(
            "    cleanup_errors.extend(collect_job_cleanup_errors(host_record.as_ref()));",
            "    let _ = &host_record;",
        )],
        test_target: TestTarget::HostRunner,
        test_name: "job_scratch_cleanup_failure_propagates_across_synthesized_and_cancelled",
    },
];

struct RestoreGuard {
    path: PathBuf,
    original: Vec<u8>,
}

impl Drop for RestoreGuard {
    fn drop(&mut self) {
        let _ = fs::write(&self.path, &self.original);
    }
}

fn sha256_file(path: &Path) -> Result<String, String> {
    let out = Command::new("sha256sum")
        .arg(path)
        .output()
        .map_err(|e| format!("sha256sum failed: {e}"))?;
    if !out.status.success() {
        return Err(format!("sha256sum exited with {}", out.status));
    }
    let text = String::from_utf8_lossy(&out.stdout);
    text.split_whitespace()
        .next()
        .map(str::to_owned)
        .ok_or_else(|| format!("unexpected sha256sum output: {text:?}"))
}

#[cfg(unix)]
fn put_in_own_process_group(cmd: &mut Command) {
    use std::os::unix::process::CommandExt;
    cmd.process_group(0);
}

#[cfg(not(unix))]
fn put_in_own_process_group(_cmd: &mut Command) {}

#[cfg(unix)]
fn kill_process_group(pgid: u32) {
    let _ = Command::new("/bin/kill")
        .args(["-KILL", "--", &format!("-{pgid}")])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status();
}

#[cfg(not(unix))]
fn kill_process_group(_pgid: u32) {}

fn run_with_timeout(cmd: &mut Command, timeout: Duration) -> Result<(Option<i32>, String), String> {
    put_in_own_process_group(cmd);
    let mut child = cmd
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawn failed: {e}"))?;
    let pgid = child.id();
    let mut out_pipe = child.stdout.take().expect("piped stdout");
    let mut err_pipe = child.stderr.take().expect("piped stderr");
    let t_out = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = out_pipe.read_to_end(&mut buf);
        buf
    });
    let t_err = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = err_pipe.read_to_end(&mut buf);
        buf
    });
    let start = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                if start.elapsed() >= timeout {
                    kill_process_group(pgid);
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                thread::sleep(Duration::from_millis(50));
            }
            Err(e) => return Err(format!("try_wait failed: {e}")),
        }
    };
    let mut combined = String::new();
    if let Ok(b) = t_out.join() {
        combined.push_str(&String::from_utf8_lossy(&b));
    }
    if let Ok(b) = t_err.join() {
        combined.push_str(&String::from_utf8_lossy(&b));
    }
    Ok((status.map(|s| s.code().unwrap_or(-1)), combined))
}

fn extract_assertion_excerpt(output: &str) -> String {
    let lines: Vec<&str> = output.lines().collect();
    for (i, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if trimmed.contains("panicked at") {
            let next = lines.get(i + 1).map_or("", |l| l.trim());
            let joined = if next.is_empty() {
                trimmed.to_owned()
            } else {
                format!("{trimmed} | {next}")
            };
            return joined.replace(['\t', '\r', '\n'], " ");
        }
    }
    for line in &lines {
        let trimmed = line.trim();
        if trimmed.contains("assertion") || trimmed.starts_with("error") {
            return trimmed.replace(['\t', '\r', '\n'], " ");
        }
    }
    lines
        .iter()
        .rev()
        .find(|l| !l.trim().is_empty())
        .map(|l| l.trim().replace(['\t', '\r', '\n'], " "))
        .unwrap_or_else(|| "<no output>".to_owned())
}

fn apply_edits(original: &str, edits: &[(&str, &str)]) -> Result<(Vec<usize>, String), String> {
    let mut line_nos = Vec::with_capacity(edits.len());
    for (target, _) in edits {
        let matches: Vec<(usize, &str)> = original.match_indices(target).collect();
        if matches.len() != 1 {
            return Err(format!(
                "expected exactly 1 match for snippet in original, found {}",
                matches.len()
            ));
        }
        line_nos.push(
            original[..matches[0].0]
                .bytes()
                .filter(|&b| b == b'\n')
                .count()
                + 1,
        );
    }
    let mut text = original.to_owned();
    for (target, replacement) in edits {
        let matches: Vec<(usize, &str)> = text.match_indices(target).collect();
        if matches.len() != 1 {
            return Err(format!(
                "expected exactly 1 match while applying edit, found {}",
                matches.len()
            ));
        }
        let pos = matches[0].0;
        let mut next = String::with_capacity(text.len() + replacement.len());
        next.push_str(&text[..pos]);
        next.push_str(replacement);
        next.push_str(&text[pos + target.len()..]);
        text = next;
    }
    Ok((line_nos, text))
}

pub fn run(root: &Path, facts: &mut Facts) -> Result<(), String> {
    let single_total = MUTANTS
        .iter()
        .filter(|m| m.kind != MutantKind::TwoPointDiagnostic)
        .count();
    let diag_total = MUTANTS.len() - single_total;
    println!(
        "==> mutation-probe (baseline + {single_total} single-point + {diag_total} two-point diagnostic)"
    );

    // 1. Record baseline bytes and SHA-256 digests of every mutated source file.
    let mut originals: BTreeMap<&'static str, (Vec<u8>, String)> = BTreeMap::new();
    for m in MUTANTS {
        if let Entry::Vacant(slot) = originals.entry(m.rel_path) {
            let full = root.join(m.rel_path);
            let bytes = fs::read(&full).map_err(|e| format!("read {}: {e}", m.rel_path))?;
            let digest = sha256_file(&full)?;
            println!("PROBE_BASELINE_FILE\t{}\t{digest}", m.rel_path);
            slot.insert((bytes, digest));
        }
    }

    // 2. Run unmodified baseline suite for `krino-check-runner`.
    let base_start = Instant::now();
    let base_status = Command::new(check::cargo())
        .current_dir(root)
        .args([
            "test",
            "--manifest-path",
            "crates/Cargo.toml",
            "-p",
            "krino-check-runner",
            "--locked",
        ])
        .status()
        .map_err(|e| format!("baseline cargo test failed to spawn: {e}"))?;
    if !base_status.success() {
        return Err(format!(
            "baseline krino-check-runner suite failed: {base_status}"
        ));
    }
    println!(
        "PROBE_BASELINE_SUITE\tPASS\t{}ms",
        base_start.elapsed().as_millis()
    );

    // 3. Apply and test each mutant in order; always restore and verify digest.
    let (mut sp_killed, mut sp_equiv, mut sp_timeout, mut sp_unbuilt, mut sp_survived) =
        (0usize, 0usize, 0usize, 0usize, 0usize);
    let (mut diag_killed, mut diag_failed) = (0usize, 0usize);

    for m in MUTANTS {
        let full = root.join(m.rel_path);
        let (orig_bytes, orig_digest) = originals
            .get(m.rel_path)
            .expect("baseline recorded for every mutant path");
        let orig_text = std::str::from_utf8(orig_bytes)
            .map_err(|e| format!("non-UTF-8 {}: {e}", m.rel_path))?;
        let (line_nos, mutated_text) =
            apply_edits(orig_text, m.edits).map_err(|e| format!("{}: {e}", m.id))?;
        let line_spec = line_nos
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join("+");

        let t0 = Instant::now();
        let (status_label, excerpt) = {
            let _guard = RestoreGuard {
                path: full.clone(),
                original: orig_bytes.clone(),
            };
            fs::write(&full, mutated_text.as_bytes())
                .map_err(|e| format!("write mutant {}: {e}", m.id))?;

            // Compile gate: build failure is UNBUILT, never counted as killed.
            let mut build_cmd = Command::new(check::cargo());
            build_cmd
                .current_dir(root)
                .args([
                    "test",
                    "--manifest-path",
                    "crates/Cargo.toml",
                    "-p",
                    "krino-check-runner",
                    "--locked",
                ])
                .args(m.test_target.cargo_args())
                .arg("--no-run");
            let (build_code, build_out) = run_with_timeout(&mut build_cmd, PER_MUTANT_TIMEOUT)?;
            if build_code != Some(0) {
                if m.kind == MutantKind::TwoPointDiagnostic {
                    diag_failed += 1;
                } else {
                    sp_unbuilt += 1;
                }
                ("UNBUILT", extract_assertion_excerpt(&build_out))
            } else {
                let mut test_cmd = Command::new(check::cargo());
                test_cmd
                    .current_dir(root)
                    .args([
                        "test",
                        "--manifest-path",
                        "crates/Cargo.toml",
                        "-p",
                        "krino-check-runner",
                        "--locked",
                    ])
                    .args(m.test_target.cargo_args())
                    .args([m.test_name, "--", "--exact", "--nocapture"]);
                let (run_code, run_out) = run_with_timeout(&mut test_cmd, PER_MUTANT_TIMEOUT)?;
                match (m.kind, run_code) {
                    (MutantKind::TwoPointDiagnostic, Some(c)) if c != 0 => {
                        diag_killed += 1;
                        (
                            "DIAG_2PT_KILLED_ASSERT",
                            extract_assertion_excerpt(&run_out),
                        )
                    }
                    (MutantKind::TwoPointDiagnostic, None) => {
                        diag_failed += 1;
                        (
                            "DIAG_2PT_TIMEOUT",
                            format!("timed out after {}s", PER_MUTANT_TIMEOUT.as_secs()),
                        )
                    }
                    (MutantKind::TwoPointDiagnostic, Some(0)) => {
                        diag_failed += 1;
                        ("DIAG_2PT_SURVIVED", "target test exited 0".to_owned())
                    }
                    (MutantKind::SinglePointEquivalent, Some(0)) => {
                        sp_equiv += 1;
                        (
                            "EQUIVALENT_SURVIVED",
                            "target test exited 0 (equivalent: parent already terminal Cancelled)"
                                .to_owned(),
                        )
                    }
                    (_, None) => {
                        sp_timeout += 1;
                        (
                            "TIMEOUT",
                            format!("timed out after {}s", PER_MUTANT_TIMEOUT.as_secs()),
                        )
                    }
                    (_, Some(0)) => {
                        sp_survived += 1;
                        ("SURVIVED", "target test exited 0".to_owned())
                    }
                    (_, Some(_)) => {
                        sp_killed += 1;
                        ("KILLED_ASSERT", extract_assertion_excerpt(&run_out))
                    }
                }
            }
        };

        // Verify byte-for-byte and SHA-256 restore after guard drops.
        let restored_bytes =
            fs::read(&full).map_err(|e| format!("re-read {} after restore: {e}", m.rel_path))?;
        let restored_digest = sha256_file(&full)?;
        if restored_bytes != *orig_bytes || restored_digest != *orig_digest {
            return Err(format!(
                "restore mismatch for {} after {}",
                m.rel_path, m.id
            ));
        }

        println!(
            "PROBE_MUTATION\t{}\t{}:{}\t{}\t{}\t{}ms\trestored=ok\t{}",
            m.id,
            m.rel_path,
            line_spec,
            status_label,
            m.test_name,
            t0.elapsed().as_millis(),
            excerpt
        );
    }

    // 4. Confirm working tree under `crates/` is clean and matches baseline.
    let status_out = Command::new("git")
        .current_dir(root)
        .args(["status", "--porcelain", "crates/"])
        .output()
        .map_err(|e| format!("git status failed: {e}"))?;
    if !status_out.status.success() || !status_out.stdout.is_empty() {
        return Err(format!(
            "crates/ not clean after mutation probe: {}",
            String::from_utf8_lossy(&status_out.stdout)
        ));
    }

    println!(
        "PROBE_SUMMARY\tsingle_total={single_total}\tkilled_assert={sp_killed}\tequivalent={sp_equiv}\ttimeout={sp_timeout}\tunbuilt={sp_unbuilt}\tsurvived={sp_survived}\tdiag_2pt_killed={diag_killed}\tdiag_2pt_failed={diag_failed}"
    );
    facts.push(("probe_single_total".into(), single_total.to_string()));
    facts.push(("probe_killed_assert".into(), sp_killed.to_string()));
    facts.push(("probe_equivalent".into(), sp_equiv.to_string()));
    facts.push(("probe_timeout".into(), sp_timeout.to_string()));
    facts.push(("probe_unbuilt".into(), sp_unbuilt.to_string()));
    facts.push(("probe_survived".into(), sp_survived.to_string()));
    facts.push(("probe_diag_2pt_killed".into(), diag_killed.to_string()));

    if sp_unbuilt > 0 || sp_survived > 0 || sp_timeout > 0 || diag_failed > 0 {
        return Err(format!(
            "mutation probe incomplete: unbuilt={sp_unbuilt}, survived={sp_survived}, timeout={sp_timeout}, diag_failed={diag_failed}"
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_mutation_targets_match_uniquely_and_change_text() {
        let root = crate::repo::root();
        let (mut sp, mut eq, mut two) = (0usize, 0usize, 0usize);
        for m in MUTANTS {
            match m.kind {
                MutantKind::SinglePoint => {
                    assert_eq!(m.edits.len(), 1, "{} must be single-point", m.id);
                    sp += 1;
                }
                MutantKind::SinglePointEquivalent => {
                    assert_eq!(m.edits.len(), 1, "{} must be single-point", m.id);
                    eq += 1;
                }
                MutantKind::TwoPointDiagnostic => {
                    assert_eq!(m.edits.len(), 2, "{} must be two-point", m.id);
                    two += 1;
                }
            }
            for (target, replacement) in m.edits {
                assert_ne!(target, replacement, "{} must change text", m.id);
            }
            let text = fs::read_to_string(root.join(m.rel_path))
                .unwrap_or_else(|e| panic!("{}: failed reading {}: {e}", m.id, m.rel_path));
            let (line_nos, _) =
                apply_edits(&text, m.edits).unwrap_or_else(|e| panic!("{}: {e}", m.id));
            assert!(
                line_nos.iter().all(|&n| n > 0),
                "{}: line_no must be positive",
                m.id
            );
        }
        assert_eq!(sp + eq, 34);
        assert_eq!(eq, 1);
        assert_eq!(two, 1);
    }
}
