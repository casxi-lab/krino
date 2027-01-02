#![forbid(unsafe_code)]

//! Temporary hosted single-point mutation probe (do not merge) exercising
//! acceptance policy v0, cross-process fact validation and codec, exhaustive
//! verdict combination table, anchored `con-ron` stderr parsing, and
//! supporting `analyze` / `render` helpers.

#[cfg(target_os = "linux")]
mod linux_probe {
    use std::fs;
    use std::io::Write;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::time::Instant;

    #[derive(Clone, Copy)]
    pub(super) enum Suite {
        PolicyVerdict,
        AxiomAnalysis,
    }

    pub(super) struct Mutant {
        pub(super) id: &'static str,
        pub(super) file: &'static str,
        pub(super) suite: Suite,
        pub(super) old: &'static str,
        pub(super) new: &'static str,
        pub(super) why: &'static str,
    }

    pub(super) const MUTANTS: &[Mutant] = &[
        Mutant {
            id: "m01",
            file: "crates/krino-check/src/policy.rs",
            suite: Suite::PolicyVerdict,
            old: "a.allowed_axioms.is_subset(&b.allowed_axioms)",
            new: "true",
            why: "drop allowed_axioms subset check in stricter_or_equal",
        },
        Mutant {
            id: "m02",
            file: "crates/krino-check/src/policy.rs",
            suite: Suite::PolicyVerdict,
            old: "&& a.admit_relative <= b.admit_relative",
            new: "&& true",
            why: "drop admit_relative ordering check in stricter_or_equal",
        },
        Mutant {
            id: "m03",
            file: "crates/krino-check/src/policy.rs",
            suite: Suite::PolicyVerdict,
            old: ".intersection(&b.allowed_axioms)",
            new: ".union(&b.allowed_axioms)",
            why: "relax meet_policies allowed_axioms from intersection to union",
        },
        Mutant {
            id: "m04",
            file: "crates/krino-check/src/policy.rs",
            suite: Suite::PolicyVerdict,
            old: "admit_relative: a.admit_relative && b.admit_relative,",
            new: "admit_relative: a.admit_relative || b.admit_relative,",
            why: "relax meet_policies admit_relative from AND to OR",
        },
        Mutant {
            id: "m05",
            file: "crates/krino-check/src/policy.rs",
            suite: Suite::PolicyVerdict,
            old: "    if name.starts_with(RESERVED_POLICY_PREFIX) {\n        return Err(PolicyError::ReservedNamePrefix { name });",
            new: "    if false && name.starts_with(RESERVED_POLICY_PREFIX) {\n        return Err(PolicyError::ReservedNamePrefix { name });",
            why: "disable reserved prefix rejection for inline policies",
        },
        Mutant {
            id: "m06",
            file: "crates/krino-check/src/policy.rs",
            suite: Suite::PolicyVerdict,
            old: "if !is_valid_inline_policy_name(&name) {",
            new: "if name.is_empty() {",
            why: "relax inline policy name syntax check to non-empty only",
        },
        Mutant {
            id: "m07",
            file: "crates/krino-check/src/policy.rs",
            suite: Suite::PolicyVerdict,
            old: "if !loosened_fields.is_empty() {",
            new: "if false && !loosened_fields.is_empty() {",
            why: "disable LoosensDefault rejection in validate_spec",
        },
        Mutant {
            id: "m08",
            file: "crates/krino-check/src/policy.rs",
            suite: Suite::PolicyVerdict,
            old: "if actual != expected {",
            new: "if false && actual != expected {",
            why: "skip expected_digest check on Named policy lookup",
        },
        Mutant {
            id: "m09",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "self.pinned_revision.as_deref() == Some(self.checker.pinned_revision())",
            new: "true",
            why: "drop pinned_revision check in CheckerRunFacts::is_pinned_verified",
        },
        Mutant {
            id: "m10",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "&& self.verified_binary_sha256 == Some(self.checker.expected_digest())",
            new: "&& true",
            why: "drop verified_binary_sha256 check in CheckerRunFacts::is_pinned_verified",
        },
        Mutant {
            id: "m11",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "if !(con_ron.is_pinned_verified() && leanchecker_paranoid.is_pinned_verified()) {",
            new: "if false && !(con_ron.is_pinned_verified() && leanchecker_paranoid.is_pinned_verified()) {",
            why: "bypass Level 6 UnpinnedChecker gate in evaluate_acceptance",
        },
        Mutant {
            id: "m12",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "req(seal_digest == computed_seal_digest, F::SealMismatch)?;",
            new: "let _ = computed_seal_digest;",
            why: "drop seal_digest verification in from_in_process_inputs",
        },
        Mutant {
            id: "m13",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "summary.sha256 == manifest.proof.sha256",
            new: "true",
            why: "drop proof_export sha256 verification in from_in_process_inputs",
        },
        Mutant {
            id: "m14",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "if dual.seal_binding() != analysis.seal_binding() {",
            new: "if false && dual.seal_binding() != analysis.seal_binding() {",
            why: "bypass cross-seal SealMismatch check in evaluate_acceptance",
        },
        Mutant {
            id: "m15",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "ConRonOutcome::Declined => con_ron.exit_code == Some(2) && con_ron.signal.is_none(),",
            new: "ConRonOutcome::Declined => true,",
            why: "drop exit code 2 check for con-ron Declined in DualCheckFacts::from_synthesized",
        },
        Mutant {
            id: "m16",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "&& !con_ron.zero_declarations",
            new: "&& true",
            why: "drop zero_declarations check for con-ron Accepted in DualCheckFacts::from_synthesized",
        },
        Mutant {
            id: "m17",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "req(target_facts.target() == expected_name, F::TargetMismatch)?;",
            new: "let _ = (target_facts, expected_name);",
            why: "skip per-index target name validation in parse_proof_analysis",
        },
        Mutant {
            id: "m18",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "TargetComparisonFact::Match { .. } | TargetComparisonFact::Unavailable { .. } => {\n                return Err(ferr(F::InconsistentFlags, \"mixed comparison_targets shape\"));\n            }",
            new: "TargetComparisonFact::Match { .. } | TargetComparisonFact::Unavailable { .. } => {}",
            why: "allow mixed Match/Unavailable with Mismatch in validate_comparison_targets_shape",
        },
        Mutant {
            id: "m19",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "req(targets.len() <= MAX_RECORD_TARGETS, F::TooManyTargets)?;",
            new: "let _ = MAX_RECORD_TARGETS;",
            why: "drop 64-target hard cap in SealBinding::new",
        },
        Mutant {
            id: "m20",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "req(raw.len() <= MAX_ANALYSIS_RESULT_BYTES, F::ResultTooLarge)?;",
            new: "let _ = MAX_ANALYSIS_RESULT_BYTES;",
            why: "drop 3 MiB hard cap in from_worker_json_bytes",
        },
        Mutant {
            id: "m21",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "has_sorry_ax = true;",
            new: "has_sorry_ax = all_axioms.len() < MAX_AXIOMS_PER_TARGET;",
            why: "compute has_sorry_ax only within cap-32 prefix instead of pre-truncation closure",
        },
        Mutant {
            id: "m22",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "any_name_truncated |= display_name.is_truncated() || con_ron_name.is_truncated();",
            new: "let _ = (&display_name, &con_ron_name, &mut any_name_truncated);",
            why: "ignore truncated names in export_non_standard_axioms truncation flag",
        },
        Mutant {
            id: "m23",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "res { WorkerResourceExhausted, IndexOverflow };\n        rest {",
            new: "res { WorkerResourceExhausted };\n        rest {\n            IndexOverflow,",
            why: "mis-map CompareUnavailableKind::IndexOverflow to ComparisonUnavailable",
        },
        Mutant {
            id: "m24",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "AnalysisRunState::Cancelled,\n            ) => return Ok(EvaluationOutcome::Cancelled),",
            new: "AnalysisRunState::Cancelled,\n            ) => return uniform_evaluation(false, false, not_evaluated(NotEvaluatedReason::SealInvalidated)),",
            why: "turn Level 1 Cancelled into Level 2 SealInvalidated",
        },
        Mutant {
            id: "m25",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "        CombinedVerdict::Error => {\n            return uniform_evaluation(\n                checker_disagreement,\n                retryable_with_larger_budget,\n                not_evaluated(NotEvaluatedReason::CheckerExecutionError),\n            );\n        }",
            new: "        CombinedVerdict::Error => {\n            return uniform_evaluation(\n                checker_disagreement,\n                retryable_with_larger_budget,\n                single_not_met(NotMetReason::CheckerRejected),\n            );\n        }",
            why: "misclassify Level 3b CombinedVerdict::Error as NotMet(CheckerRejected)",
        },
        Mutant {
            id: "m26",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "push_reason_if(&mut reasons, has_sorry, NotMetReason::SorryAxPresent);",
            new: "let _ = has_sorry;",
            why: "drop SorryAxPresent pre-truncation reason in evaluate_level9_target",
        },
        Mutant {
            id: "m27",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "!effective.require_platform.satisfied_by(platform),",
            new: "false,",
            why: "drop PlatformNotSatisfied check in evaluate_level9_target",
        },
        Mutant {
            id: "m28",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "        (true, _, _) => OverallAcceptance::NotMet,\n        (false, true, _) => OverallAcceptance::NotEvaluated {",
            new: "        (true, false, _) => OverallAcceptance::NotMet,\n        (_, true, _) => OverallAcceptance::NotEvaluated {",
            why: "invert multi-target overall priority between NotMet and NotEvaluated",
        },
        Mutant {
            id: "m29",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "if reasons.is_empty() && !assumptions_incomplete && effective.admit_relative {",
            new: "if reasons.is_empty() && !assumptions_incomplete {",
            why: "drop policy.admit_relative gate before minting HoldsRelativeTo",
        },
        Mutant {
            id: "m30",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "let assumptions_incomplete = assumptions.is_truncated() || assumptions.any_name_truncated();",
            new: "let assumptions_incomplete = false;",
            why: "ignore truncated assumptions list before minting HoldsRelativeTo / AssumptionsIncomplete",
        },
        Mutant {
            id: "m31",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "let (body, secs) = before_dot.rsplit_once(\" (--verified) t=\")?;",
            new: "let (body, secs) = before_dot.rsplit_once(\" (--verified) t=\").or_else(|| before_dot.rsplit_once(\" (verified) t=\"))?;",
            why: "accept single-hyphen (verified) tag in con-ron stderr parser",
        },
        Mutant {
            id: "m32",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "if name.is_empty() || loc_name.is_some_and(|loc| loc != name) {",
            new: "if name.is_empty() {",
            why: "skip axiom-name equality check between parenthesized name and [at axiom ...] location",
        },
        Mutant {
            id: "m33",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "    if truncated {\n        return ConRonDeclineParsed::Truncated;\n    }",
            new: "    if false && truncated {\n        return ConRonDeclineParsed::Truncated;\n    }",
            why: "ignore stderr_truncated flag in parse_con_ron_decline_stderr",
        },
        Mutant {
            id: "m34",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "|| target_facts.has_custom_other();",
            new: "|| target_facts.has_custom_other() || target_facts.has_legacy_native();",
            why: "falsely flag legacy_native as checker_analyzer_discrepancy under Accepted",
        },
        Mutant {
            id: "m35",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "!export_contains_axiom(export_non_standard, con_ron_name)",
            new: "false",
            why: "suppress Declined phantom-axiom discrepancy check in compute_target_discrepancy",
        },
        Mutant {
            id: "m36",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "checker_analyzer_discrepancy: discrepancy,",
            new: "checker_analyzer_discrepancy: matches!(&comparison_targets[index], TargetComparisonFact::Match { .. }) && discrepancy,",
            why: "suppress checker_analyzer_discrepancy on Levels 7 and 8",
        },
        Mutant {
            id: "m37",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::AxiomAnalysis,
            old: "non_standard.push(ax_id);",
            new: "let _ = ax_id;",
            why: "drop entries from export_declared_non_standard_axioms",
        },
        Mutant {
            id: "m38",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::PolicyVerdict,
            old: "write_name_components_mode(&mut w, comps, false);",
            new: "write_name_components_mode(&mut w, comps, true);",
            why: "use display disambiguation mode inside render_name_con_ron_components_bounded",
        },
        Mutant {
            id: "m39",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "        has_legacy_native,\n        NotMetReason::LegacyNativeAxiom,",
            new: "        false,\n        NotMetReason::LegacyNativeAxiom,",
            why: "drop LegacyNativeAxiom block under dual Accepted",
        },
        Mutant {
            id: "m40",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "        has_impersonated,\n        NotMetReason::ImpersonatedStandardAxiom,",
            new: "        false,\n        NotMetReason::ImpersonatedStandardAxiom,",
            why: "drop ImpersonatedStandardAxiom block in evaluate_level9_target",
        },
        Mutant {
            id: "m41",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "&& !effective.allowed_axioms.contains(&std_kind),",
            new: "&& false,",
            why: "drop DisallowedStandardAxiom check in evaluate_level9_target",
        },
        Mutant {
            id: "m42",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "    if verdict_is_accepted {\n        push_reason_if(&mut reasons, has_native, NotMetReason::NativeAxiomPresent);",
            new: "    if verdict_is_accepted {\n        push_reason_if(&mut reasons, false, NotMetReason::NativeAxiomPresent);",
            why: "drop NativeAxiomPresent under dual Accepted",
        },
        Mutant {
            id: "m43",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "        push_reason_if(&mut reasons, has_custom, NotMetReason::CustomAxiomPresent);\n        return if reasons.is_empty() {",
            new: "        push_reason_if(&mut reasons, false, NotMetReason::CustomAxiomPresent);\n        return if reasons.is_empty() {",
            why: "drop CustomAxiomPresent under dual Accepted",
        },
        Mutant {
            id: "m44",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "=> single_not_met(NotMetReason::StatementMismatch(*kind)),",
            new: "=> { let _ = kind; not_evaluated(NotEvaluatedReason::ComparisonUnavailable) }",
            why: "demote Level 7 StatementMismatch to ComparisonUnavailable",
        },
        Mutant {
            id: "m45",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "has_legacy_native = true;",
            new: "has_legacy_native = false;",
            why: "drop has_legacy_native pre-truncation flag in build_target_facts",
        },
        Mutant {
            id: "m46",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "failing_target == expected_target && *failing_kind == expected_kind,",
            new: "true,",
            why: "drop failing_target and failing_kind validation on AbortedBySiblingFailure",
        },
    ];

    #[derive(Clone, Copy)]
    enum Verdict {
        Killed,
        Survived,
        Timeout,
        NotBuilt,
        Error,
    }

    impl Verdict {
        fn as_str(self) -> &'static str {
            match self {
                Self::Killed => "KILLED",
                Self::Survived => "SURVIVED",
                Self::Timeout => "TIMEOUT",
                Self::NotBuilt => "NOT_BUILT",
                Self::Error => "ERROR",
            }
        }
    }

    fn repo_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("crates dir")
            .parent()
            .expect("repo root")
            .to_path_buf()
    }

    fn run_suite(
        work: &Path,
        target_dir: &Path,
        suite: Suite,
        timeout_secs: u64,
    ) -> (Verdict, String) {
        let cargo_bin = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
        let test_name = match suite {
            Suite::PolicyVerdict => "policy_verdict",
            Suite::AxiomAnalysis => "axiom_analysis",
        };
        let cargo_args = [
            "test",
            "--manifest-path",
            "crates/Cargo.toml",
            "-p",
            "krino-check",
            "--locked",
            "--offline",
            "--no-fail-fast",
            "--test",
            test_name,
        ];

        let mut cmd = Command::new("timeout");
        cmd.args(["-k", "2", &timeout_secs.to_string()]);
        cmd.arg(&cargo_bin);
        cmd.args(cargo_args);

        let output = cmd
            .current_dir(work)
            .env("CARGO_TARGET_DIR", target_dir)
            .output()
            .expect("spawn cargo test");

        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);

        if output.status.code() == Some(124) {
            return (Verdict::Timeout, "timeout-124".to_owned());
        }
        if stderr.contains("could not compile") || stderr.contains("error[E") {
            let detail = stderr
                .lines()
                .find(|line| line.starts_with("error"))
                .unwrap_or("compile error")
                .to_owned();
            return (Verdict::NotBuilt, detail);
        }
        if output.status.success() {
            return (Verdict::Survived, String::new());
        }
        let failed_tests: Vec<&str> = stdout
            .lines()
            .filter_map(|line| {
                let rest = line.strip_prefix("test ")?;
                rest.strip_suffix(" ... FAILED")
            })
            .collect();
        if !failed_tests.is_empty() {
            let panic_excerpt: String = stdout
                .lines()
                .skip_while(|line| !line.contains("panicked at"))
                .take(5)
                .map(str::trim)
                .collect::<Vec<_>>()
                .join(" | ");
            let detail = if panic_excerpt.is_empty() {
                failed_tests.join(",")
            } else {
                format!("{} :: {}", failed_tests.join(","), panic_excerpt)
            };
            return (Verdict::Killed, detail);
        }
        let tail = |s: &str| -> String {
            let mut chars: Vec<char> = s.chars().rev().take(200).collect();
            chars.reverse();
            chars.into_iter().collect()
        };
        (
            Verdict::Error,
            format!(
                "status={} stderr={:?} stdout_tail={:?}",
                output.status,
                tail(&stderr),
                tail(&stdout),
            ),
        )
    }

    pub(super) fn run_all() {
        let root = repo_root();
        let work = std::env::temp_dir().join(format!(
            "krino-policy-verdict-mut-probe-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&work);
        let clone = Command::new("git")
            .args(["clone", "--quiet", "--shared"])
            .arg(&root)
            .arg(&work)
            .status()
            .expect("git clone");
        assert!(clone.success(), "git clone failed");
        let target_dir = work.join("mut-target-crates");

        for (label, suite) in [
            ("policy_verdict", Suite::PolicyVerdict),
            ("axiom_analysis", Suite::AxiomAnalysis),
        ] {
            let t0 = Instant::now();
            let (base, detail) = run_suite(&work, &target_dir, suite, 120);
            let _ = writeln!(
                std::io::stderr(),
                "BASELINE\t{label}\t{}\t{:.1}s\t{detail}",
                base.as_str(),
                t0.elapsed().as_secs_f32()
            );
            assert!(
                matches!(base, Verdict::Survived),
                "baseline {label} failed: {} ({detail})",
                base.as_str()
            );
        }

        let mut killed = 0usize;
        let mut survived = 0usize;
        let mut timed_out = 0usize;
        let mut not_built = 0usize;
        let mut errored = 0usize;
        let mut lines = Vec::new();
        let started_all = Instant::now();

        for mutant in MUTANTS {
            let path = work.join(mutant.file);
            let original = fs::read_to_string(&path)
                .unwrap_or_else(|err| panic!("{}: read {}: {err}", mutant.id, mutant.file));
            let occurrences = original.matches(mutant.old).count();
            assert_eq!(
                occurrences, 1,
                "{}: expected 1 occurrence in {}, found {occurrences}",
                mutant.id, mutant.file
            );
            let mutated = original.replacen(mutant.old, mutant.new, 1);
            fs::write(&path, &mutated).expect("write mutated file");
            let started = Instant::now();
            let (verdict, detail) = run_suite(&work, &target_dir, mutant.suite, 60);
            fs::write(&path, &original).expect("restore original file");
            let elapsed = started.elapsed().as_secs_f32();
            match verdict {
                Verdict::Killed => killed += 1,
                Verdict::Survived => survived += 1,
                Verdict::Timeout => timed_out += 1,
                Verdict::NotBuilt => not_built += 1,
                Verdict::Error => errored += 1,
            }
            let line = format!(
                "{}\t{}\t{:.1}s\t{}\t{}\t{}",
                mutant.id,
                verdict.as_str(),
                elapsed,
                mutant.file,
                mutant.why,
                detail
            );
            let _ = writeln!(std::io::stderr(), "{line}");
            lines.push(line);
        }

        let _ = fs::remove_dir_all(&work);
        let summary = format!(
            "TOTAL={} KILLED={} SURVIVED={} TIMEOUT={} NOT_BUILT={} ERROR={} ELAPSED={:.1}s",
            MUTANTS.len(),
            killed,
            survived,
            timed_out,
            not_built,
            errored,
            started_all.elapsed().as_secs_f32()
        );
        let _ = writeln!(std::io::stderr(), "{summary}");
        panic!(
            "\nPOLICY_VERDICT_MUTATION_PROBE_REPORT_START\n{summary}\n{}\nPOLICY_VERDICT_MUTATION_PROBE_REPORT_END\n",
            lines.join("\n")
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn run_policy_verdict_single_point_mutations() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    linux_probe::run_all();
}
