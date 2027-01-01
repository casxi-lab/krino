//! Temporary single-point mutation probe for `krino-check-runner` (do not merge).
//!
//! Runs the unmodified `krino-check-runner` baseline suite first, then applies
//! each single-point mutation one at a time, compiles with `--no-run` so build
//! failures are never counted as killed, runs the targeted test with a bounded
//! wall-clock timeout, extracts the failing assertion excerpt, restores the
//! file byte-for-byte, and checks the restored digest against baseline.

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

struct Mutant {
    id: &'static str,
    rel_path: &'static str,
    target: &'static str,
    replacement: &'static str,
    test_target: TestTarget,
    test_name: &'static str,
}

const MUTANTS: &[Mutant] = &[
    Mutant {
        id: "probe_01_worker_skip_pre_exec_verify",
        rel_path: "crates/krino-check-runner/src/bin/krino-check-worker.rs",
        target: "            verify_binary_digest(\n                &staged_binary,\n                cfg.expected_sha256,\n                MAX_CHECKER_BINARY_BYTES,\n            )\n            .map(|_| ())",
        replacement: "            let _ = (&staged_binary, cfg.expected_sha256, MAX_CHECKER_BINARY_BYTES);\n            Ok::<(), krino_check::checker::CheckerError>(())",
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "worker_pre_exec_digest_mismatch_aborts_with_zero_launches",
    },
    Mutant {
        id: "probe_02_dual_skip_reverify",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "    let reverify = request.handoff.reverify_after_check();",
        replacement: "    let reverify: Result<(), krino_check::seal::SealError> = Ok(());",
        test_target: TestTarget::HostRunner,
        test_name: "reverify_tamper_after_check_returns_invalidated_and_never_commits_parent",
    },
    Mutant {
        id: "probe_03_single_skip_reverify",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "    if let Err(error) = request.handoff.reverify_after_check() {",
        replacement: "    if let Err(error) = Ok::<(), krino_check::seal::SealError>(()) {",
        test_target: TestTarget::HostRunner,
        test_name: "single_checker_api_requires_handoff_reverifies_and_omits_synthesis",
    },
    Mutant {
        id: "probe_04_commit_gate_skip_check",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "    if gate == EventOutcome::Applied && committed_ok && count == 1 {",
        replacement: "    if { let _ = (gate, committed_ok, count); true } {",
        test_target: TestTarget::Lib,
        test_name: "runner::tests::commit_gate_failure_degrades_accepted_synthesis_to_error",
    },
    Mutant {
        id: "probe_05_reclassify_accept_contradictory_succeeded",
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        target: "    if expect_acc && out != accepted {",
        replacement: "    if false && expect_acc && out != accepted {",
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "reclassification_cross_check_matrix",
    },
    Mutant {
        id: "probe_06_reclassify_accept_missing_result_on_succeeded",
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        target: "    let rf = match verify_completed_result(handoff_report, kind, exp, result, label) {\n        Ok(rf) => rf,\n        Err(msg) => return err_out(msg, false),\n    };",
        replacement: "    let rf = match verify_completed_result(handoff_report, kind, exp, result, label) {\n        Ok(rf) => rf,\n        Err(_) if expect_acc => {\n            return ReclassifiedOutcome {\n                outcome: accepted,\n                zero_declarations: false,\n                discrepancy: None,\n            };\n        }\n        Err(msg) => return err_out(msg, false),\n    };",
        test_target: TestTarget::HostRunner,
        test_name: "first_child_succeeded_with_bad_result_cancels_parent_and_runs_paranoid_standalone",
    },
    Mutant {
        id: "probe_07_result_read_drop_size_cap",
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        target: "    let bytes = match read_regular_file_bounded(path, MAX_WORKER_RESULT_BYTES) {",
        replacement: "    let bytes = match read_regular_file_bounded(path, MAX_WORKER_RESULT_BYTES * 16) {",
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "read_and_validate_worker_result_rejects_oversize_symlink_and_mismatches",
    },
    Mutant {
        id: "probe_08_dual_skip_cancel_parent_on_bad_first",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "        if term.is_none_or(TerminalState::is_succeeded) {\n            runner_cancelled_parent |= cancel_parent_if_active(layer, parent_id);\n        }",
        replacement: "        if false && term.is_none_or(TerminalState::is_succeeded) {\n            runner_cancelled_parent |= cancel_parent_if_active(layer, parent_id);\n        }",
        test_target: TestTarget::HostRunner,
        test_name: "first_child_succeeded_with_bad_result_cancels_parent_and_runs_paranoid_standalone",
    },
    Mutant {
        id: "probe_09a_worker_skip_zero_decl_guard",
        rel_path: "crates/krino-check-runner/src/bin/krino-check-worker.rs",
        target: "    let accepted = !pre_trim_zero_decl\n        && match cfg.checker {\n            CheckerKind::ConRon => {\n                !result.stdout_truncated\n                    && classify_con_ron(result.process_status(), &result.stdout)\n                        == ConRonOutcome::Accepted\n            }",
        replacement: "    let _ = pre_trim_zero_decl;\n    let accepted = match cfg.checker {\n            CheckerKind::ConRon => {\n                !result.stdout_truncated\n                    && classify_con_ron(result.process_status(), \"\")\n                        == ConRonOutcome::Accepted\n            }",
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "worker_enforces_zero_decl_paranoid_exit1_overflow_drain_and_clean_env",
    },
    Mutant {
        id: "probe_09b_protocol_skip_zero_decl_forward",
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        target: "    let out = classify(rf.process_status(), &rf.stdout);",
        replacement: "    let out = classify(rf.process_status(), \"\");",
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "reclassification_cross_check_matrix",
    },
    Mutant {
        id: "probe_10_dual_skip_second_checker_on_non_accept",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "    // 2. Run `leanchecker-paranoid` serially as child 2 of `P` or standalone leaf.",
        replacement: "    if par_parent.is_none() {\n        let parent_terminal = layer.terminal(parent_id).unwrap_or(TerminalState::Cancelled(user_cancel()));\n        let par_rec = base_record(CheckerKind::LeanCheckerParanoid, None, Vec::new(), 1, 0);\n        return Ok(CheckRunOutcome::Synthesized(Box::new(DualCheckReport {\n            proof_sha256,\n            seal_digest,\n            parent_job_id: parent_id,\n            parent_terminal,\n            conclusion_committed: false,\n            synthesis: synthesize(cr_out, ParanoidOutcome::Error),\n            con_ron: *cr_rec,\n            leanchecker_paranoid: par_rec,\n        })));\n    }",
        test_target: TestTarget::HostRunner,
        test_name: "serial_non_overlap_across_accept_reject_decline_error_oom_and_bad_result",
    },
    Mutant {
        id: "probe_11_dual_launch_second_after_first_cancelled",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "            Err((d, ce)) => return Ok(dual_cancelled(d, ce)),",
        replacement: "            Err((_, ce)) => {\n                cancel.store(false, Ordering::Release);\n                let mut rec = base_record(CheckerKind::ConRon, None, Vec::new(), 1, 0);\n                rec.cleanup_errors = ce;\n                (SingleCheckerVerdict::ConRon(ConRonOutcome::Error), None, Box::new(rec))\n            }",
        test_target: TestTarget::HostRunner,
        test_name: "mid_run_cancel_kills_live_checker_and_never_launches_second_checker",
    },
    Mutant {
        id: "probe_12_feed_cancelled_terminal_to_synthesize",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "    if let TerminalState::Cancelled(detail) = terminal {\n        return Ok(OneCheckerOutcome::Cancelled {\n            detail,\n            cleanup_errors,\n        });\n    }",
        replacement: "    if false {\n        if let TerminalState::Cancelled(detail) = terminal {\n            return Ok(OneCheckerOutcome::Cancelled {\n                detail,\n                cleanup_errors,\n            });\n        }\n    }",
        test_target: TestTarget::HostRunner,
        test_name: "mid_run_cancel_kills_live_checker_and_never_launches_second_checker",
    },
    Mutant {
        id: "probe_13_require_result_file_on_resource_exhausted",
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        target: "            let note = match result {\n                Ok(_) | Err(ResultFileReadError::Missing) => None,\n                Err(e) => Some(format!(\"result file note during resource exhaustion: {e}\")),\n            };",
        replacement: "            if matches!(result, Err(ResultFileReadError::Missing)) {\n                return err_out(\"missing result file on resource exhausted\".into(), false);\n            }\n            let note = match result {\n                Ok(_) | Err(ResultFileReadError::Missing) => None,\n                Err(e) => Some(format!(\"result file note during resource exhaustion: {e}\")),\n            };",
        test_target: TestTarget::HostRunner,
        test_name: "resource_exhausted_without_and_with_result_file_maps_to_resource_exhausted",
    },
    Mutant {
        id: "probe_14_stop_draining_stream_at_cap",
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        target: "        } else {\n            truncated = true;\n        }",
        replacement: "        } else {\n            truncated = true;\n            break;\n        }",
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "drain_stream_bounded_to_eof_drains_all_bytes_and_flags_truncation",
    },
    Mutant {
        id: "probe_15_result_temp_file_drop_create_new",
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        target: "    opts.write(true).create_new(true);",
        replacement: "    opts.write(true).create(true).truncate(true);",
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "write_result_file_atomic_uses_create_new_and_rejects_preexisting_tmp",
    },
    Mutant {
        id: "probe_16a_result_read_drop_checker_mismatch",
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        target: "    if parsed.checker != expected_checker {",
        replacement: "    if false && parsed.checker != expected_checker {",
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "read_and_validate_worker_result_rejects_oversize_symlink_and_mismatches",
    },
    Mutant {
        id: "probe_16b_result_read_drop_digest_mismatch",
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        target: "    if parsed.proof_sha256 != expected_proof_sha256 {",
        replacement: "    if false && parsed.proof_sha256 != expected_proof_sha256 {",
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "read_and_validate_worker_result_rejects_oversize_symlink_and_mismatches",
    },
    Mutant {
        id: "probe_16c_reclassify_drop_argv_mismatch",
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        target: "    if rf.pre_exec_error.is_none() && rf.argv != exp.argv {",
        replacement: "    if false && rf.pre_exec_error.is_none() && rf.argv != exp.argv {",
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "reclassification_cross_check_matrix",
    },
    Mutant {
        id: "probe_17a_unconditional_pinned_revision",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "    (binary.expected_sha256 == checker.expected_digest()).then_some(checker.pinned_revision())",
        replacement: "    let _ = binary;\n    Some(checker.pinned_revision())",
        test_target: TestTarget::HostRunner,
        test_name: "dual_accept_commits_parent_once_and_checks_commit_gate",
    },
    Mutant {
        id: "probe_17b_set_verified_digest_on_pre_exec_error",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "            if !is_exhausted && !has_discrepancy && rf.pre_exec_error.is_none() {",
        replacement: "            if !is_exhausted && !has_discrepancy {",
        test_target: TestTarget::HostRunner,
        test_name: "post_stage_pre_exec_swap_aborts_with_zero_launches_and_classifies_error",
    },
    Mutant {
        id: "probe_18a_dual_drop_post_reverify_cancel",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "    if reverify.is_err() || cancel.load(Ordering::Acquire) {",
        replacement: "    if reverify.is_err() {",
        test_target: TestTarget::HostRunner,
        test_name: "cancel_after_second_checker_and_single_checker_terminal_skips_commit_and_completion",
    },
    Mutant {
        id: "probe_18b_single_drop_post_reverify_cancel",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "    if cancel.load(Ordering::Acquire) {\n        return Ok(single_cancelled(user_cancel(), record.cleanup_errors));\n    }",
        replacement: "    if false && cancel.load(Ordering::Acquire) {\n        return Ok(single_cancelled(user_cancel(), record.cleanup_errors));\n    }",
        test_target: TestTarget::HostRunner,
        test_name: "cancel_after_second_checker_and_single_checker_terminal_skips_commit_and_completion",
    },
    Mutant {
        id: "probe_19a_worker_drop_con_ron_truncated_guard",
        rel_path: "crates/krino-check-runner/src/bin/krino-check-worker.rs",
        target: "                !result.stdout_truncated\n                    && classify_con_ron(result.process_status(), &result.stdout)",
        replacement: "                classify_con_ron(result.process_status(), &result.stdout)",
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "worker_con_ron_exit_zero_with_truncated_stdout_fails_closed",
    },
    Mutant {
        id: "probe_19b_protocol_drop_con_ron_truncated_guard",
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        target: "    if trunc_exit0 {",
        replacement: "    if false && trunc_exit0 {",
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "reclassification_cross_check_matrix",
    },
    Mutant {
        id: "probe_20_drop_unconfirmed_teardown_report",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "    if started && rec.teardown_scope == TeardownScope::Unconfirmed {",
        replacement: "    if false && started && rec.teardown_scope == TeardownScope::Unconfirmed {",
        test_target: TestTarget::Lib,
        test_name: "runner::tests::collect_job_cleanup_errors_matrix",
    },
    Mutant {
        id: "probe_21_drop_started_guard_on_unconfirmed",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "    if started && rec.teardown_scope == TeardownScope::Unconfirmed {",
        replacement: "    if { let _ = started; rec.teardown_scope == TeardownScope::Unconfirmed } {",
        test_target: TestTarget::Lib,
        test_name: "runner::tests::collect_job_cleanup_errors_matrix",
    },
    Mutant {
        id: "probe_22_skip_retry_verify_in_etxtbsy_loop",
        rel_path: "crates/krino-check-runner/src/protocol.rs",
        target: "        if let Err(error) = verify(attempt) {\n            return Err(VerifiedSpawnError::VerifyFailed { attempt, error });\n        }",
        replacement: "        if attempt == 0\n            && let Err(error) = verify(attempt)\n        {\n            return Err(VerifiedSpawnError::VerifyFailed { attempt, error });\n        }",
        test_target: TestTarget::WorkerAndProtocol,
        test_name: "retry_verified_spawn_re_verifies_before_every_etxtbsy_retry",
    },
    Mutant {
        id: "probe_23_populate_exit_code_on_exhausted",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "            if !is_exhausted {\n                (rec.exit_code, rec.signal) = (rf.exit_code, rf.signal);\n            }",
        replacement: "            {\n                (rec.exit_code, rec.signal) = (rf.exit_code, rf.signal);\n            }",
        test_target: TestTarget::HostRunner,
        test_name: "resource_exhausted_without_and_with_result_file_maps_to_resource_exhausted",
    },
    Mutant {
        id: "probe_24a_skip_external_parent_cancel_before_child2",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "    if !runner_cancelled_parent\n        && let Some(TerminalState::Cancelled(detail)) = layer.terminal(parent_id)\n    {\n        return Ok(dual_cancelled(detail, cr_rec.cleanup_errors));\n    }",
        replacement: "    if false\n        && !runner_cancelled_parent\n        && let Some(TerminalState::Cancelled(detail)) = layer.terminal(parent_id)\n    {\n        return Ok(dual_cancelled(detail, cr_rec.cleanup_errors));\n    }",
        test_target: TestTarget::HostRunner,
        test_name: "external_parent_cancel_returns_cancelled",
    },
    Mutant {
        id: "probe_24b_skip_external_parent_cancel_before_commit",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "    if !runner_cancelled_parent\n        && let Some(TerminalState::Cancelled(detail)) = layer.terminal(parent_id)\n    {\n        let cleanup_errors = merge_cleanup(cr_rec.cleanup_errors, par_rec.cleanup_errors);\n        return Ok(dual_cancelled(detail, cleanup_errors));\n    }",
        replacement: "    if false\n        && !runner_cancelled_parent\n        && let Some(TerminalState::Cancelled(detail)) = layer.terminal(parent_id)\n    {\n        let cleanup_errors = merge_cleanup(cr_rec.cleanup_errors, par_rec.cleanup_errors);\n        return Ok(dual_cancelled(detail, cleanup_errors));\n    }",
        test_target: TestTarget::HostRunner,
        test_name: "external_parent_cancel_returns_cancelled",
    },
    Mutant {
        id: "probe_25_memory_peak_always_none",
        rel_path: "crates/krino-check-runner/src/bin/krino-check-worker.rs",
        target: "fn read_self_cgroup_memory_peak() -> Option<u64> {\n    let text = std::fs::read_to_string(\"/proc/self/cgroup\").ok()?;",
        replacement: "fn read_self_cgroup_memory_peak() -> Option<u64> {\n    if true {\n        return None;\n    }\n    let text = std::fs::read_to_string(\"/proc/self/cgroup\").ok()?;",
        test_target: TestTarget::HostRunner,
        test_name: "cgroup_v2_dual_accept_records_peak_memory_and_commits",
    },
    Mutant {
        id: "probe_26_started_only_checks_killed",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "    let started = rec.stdout_snapshot.is_some()\n        || rec.stderr_snapshot.is_some()\n        || rec.output_summary.is_some()\n        || rec.stop_timeline.killed;",
        replacement: "    let started = rec.stop_timeline.killed;",
        test_target: TestTarget::Lib,
        test_name: "runner::tests::collect_job_cleanup_errors_matrix",
    },
    Mutant {
        id: "probe_27_drop_job_cleanup_merge",
        rel_path: "crates/krino-check-runner/src/runner.rs",
        target: "    cleanup_errors.extend(collect_job_cleanup_errors(host_record.as_ref()));",
        replacement: "    let _ = &host_record;",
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

fn run_with_timeout(cmd: &mut Command, timeout: Duration) -> Result<(Option<i32>, String), String> {
    let mut child = cmd
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawn failed: {e}"))?;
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

fn apply_unique(text: &str, target: &str, replacement: &str) -> Result<(usize, String), String> {
    let matches: Vec<(usize, &str)> = text.match_indices(target).collect();
    if matches.len() != 1 {
        return Err(format!(
            "expected exactly 1 match for snippet, found {}",
            matches.len()
        ));
    }
    let pos = matches[0].0;
    let line_no = text[..pos].bytes().filter(|&b| b == b'\n').count() + 1;
    let mut mutated = String::with_capacity(text.len() + replacement.len());
    mutated.push_str(&text[..pos]);
    mutated.push_str(replacement);
    mutated.push_str(&text[pos + target.len()..]);
    Ok((line_no, mutated))
}

pub fn run(root: &Path, facts: &mut Facts) -> Result<(), String> {
    println!("==> mutation-probe (baseline + {} mutants)", MUTANTS.len());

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

    // 3. Apply and test each single-point mutant in order; always restore and verify digest.
    let (mut killed_assert, mut timeout_cnt, mut unbuilt_cnt, mut survived_cnt) =
        (0usize, 0usize, 0usize, 0usize);

    for m in MUTANTS {
        let full = root.join(m.rel_path);
        let (orig_bytes, orig_digest) = originals
            .get(m.rel_path)
            .expect("baseline recorded for every mutant path");
        let orig_text = std::str::from_utf8(orig_bytes)
            .map_err(|e| format!("non-UTF-8 {}: {e}", m.rel_path))?;
        let (line_no, mutated_text) = apply_unique(orig_text, m.target, m.replacement)
            .map_err(|e| format!("{}: {e}", m.id))?;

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
                unbuilt_cnt += 1;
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
                match run_code {
                    None => {
                        timeout_cnt += 1;
                        (
                            "TIMEOUT",
                            format!("timed out after {}s", PER_MUTANT_TIMEOUT.as_secs()),
                        )
                    }
                    Some(0) => {
                        survived_cnt += 1;
                        ("SURVIVED", "target test exited 0".to_owned())
                    }
                    Some(_) => {
                        killed_assert += 1;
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
            line_no,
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
        "PROBE_SUMMARY\ttotal={}\tkilled_assert={}\ttimeout={}\tunbuilt={}\tsurvived={}",
        MUTANTS.len(),
        killed_assert,
        timeout_cnt,
        unbuilt_cnt,
        survived_cnt
    );
    facts.push(("probe_total".into(), MUTANTS.len().to_string()));
    facts.push(("probe_killed_assert".into(), killed_assert.to_string()));
    facts.push(("probe_timeout".into(), timeout_cnt.to_string()));
    facts.push(("probe_unbuilt".into(), unbuilt_cnt.to_string()));
    facts.push(("probe_survived".into(), survived_cnt.to_string()));

    if unbuilt_cnt > 0 || survived_cnt > 0 {
        return Err(format!(
            "mutation probe incomplete: unbuilt={unbuilt_cnt}, survived={survived_cnt}"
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
        for m in MUTANTS {
            assert_ne!(m.target, m.replacement, "{} must change text", m.id);
            let text = fs::read_to_string(root.join(m.rel_path))
                .unwrap_or_else(|e| panic!("{}: failed reading {}: {e}", m.id, m.rel_path));
            let (line_no, _) = apply_unique(&text, m.target, m.replacement)
                .unwrap_or_else(|e| panic!("{}: {e}", m.id));
            assert!(line_no > 0, "{}: line_no must be positive", m.id);
        }
    }
}
