#![forbid(unsafe_code)]

//! Temporary hosted single-point mutation probe (do not merge) verifying
//! kill coverage on relative-assumption completeness, multi-target assumption
//! union, native relative acceptance, analysis resource-exhaustion mapping,
//! cross-target/allowlist/export/truncation codec guards, dual-target shape
//! mismatch attribution, and Block A reason ordering.

#[cfg(target_os = "linux")]
mod linux_probe {
    use std::fs;
    use std::io::Write;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::time::Instant;

    pub(super) struct Mutant {
        pub(super) id: &'static str,
        pub(super) file: &'static str,
        pub(super) old: &'static str,
        pub(super) new: &'static str,
        pub(super) why: &'static str,
    }

    pub(super) const MUTANTS: &[Mutant] = &[
        // 1. HoldsRelativeTo completeness, multi-target union, and native positive path.
        Mutant {
            id: "q01",
            file: "crates/krino-check/src/verdict.rs",
            old: "            let mut relative: Vec<RelativeAssumption> = assumptions\n                .entries()\n                .iter()\n                .map(RelativeAssumption::from_fact)\n                .collect();",
            new: "            let mut relative: Vec<RelativeAssumption> = assumptions\n                .entries()\n                .iter()\n                .filter(|entry| entry.con_ron_name().as_str() == con_ron_name.as_str())\n                .map(RelativeAssumption::from_fact)\n                .collect();",
            why: "list only the con-ron-cited assumption instead of all target assumptions",
        },
        Mutant {
            id: "q02",
            file: "crates/krino-check/src/verdict.rs",
            old: "            TargetAcceptance::HoldsRelativeTo(token) => {\n                any_relative = true;\n                merged_assumptions.extend(token.assumptions().iter().cloned());\n            }",
            new: "            TargetAcceptance::HoldsRelativeTo(token) => {\n                any_relative = true;\n                merged_assumptions = token.assumptions().iter().cloned().collect();\n            }",
            why: "overwrite overall merged_assumptions with only the last relative target",
        },
        Mutant {
            id: "q03",
            file: "crates/krino-check/src/verdict.rs",
            old: "        if reasons.is_empty() && !assumptions_incomplete && effective.admit_relative {",
            new: "        if reasons.is_empty() && !assumptions_incomplete && effective.admit_relative && !has_native {",
            why: "block native-axiom targets from ever minting HoldsRelativeTo",
        },
        // 2. Analysis-side WorkerResourceExhausted mapping.
        Mutant {
            id: "q04",
            file: "crates/krino-check/src/verdict.rs",
            old: "const fn map_analysis_unavailable(kind: AnalysisUnavailableKind) -> NotEvaluatedReason {\n    map_unavail!(",
            new: "const fn map_analysis_unavailable(kind: AnalysisUnavailableKind) -> NotEvaluatedReason {\n    if matches!(kind, AnalysisUnavailableKind::WorkerResourceExhausted) {\n        return NotEvaluatedReason::AnalysisUnavailable;\n    }\n    map_unavail!(",
            why: "mis-map AnalysisUnavailableKind::WorkerResourceExhausted to AnalysisUnavailable",
        },
        // 3. Five isolated strict worker JSON codec guards.
        Mutant {
            id: "q05",
            file: "crates/krino-check/src/facts.rs",
            old: "    let leg_set =\n        validate_strict_allowlist(&legacy_native_con_ron_names, has_legacy_native, |s| {\n            parse_rendered_display_name(s)\n                .is_some_and(|c| is_legacy_native_axiom_name(&borrow_components(&c)))\n        })?;",
            new: "    let leg_set =\n        validate_strict_allowlist(&legacy_native_con_ron_names, has_legacy_native, |_| true)?;",
            why: "disable legacy_native_con_ron_names allowlist check",
        },
        Mutant {
            id: "q06",
            file: "crates/krino-check/src/facts.rs",
            old: "            && names.windows(2).all(|w| w[0].as_str() < w[1].as_str()),",
            new: "            && true,",
            why: "disable strict ascending order check on impersonated/legacy allowlists",
        },
        Mutant {
            id: "q07",
            file: "crates/krino-check/src/facts.rs",
            old: "            for &std_kind in &all_std {\n                req(!all_imp.contains(std_kind.as_str()), F::InconsistentFlags)?;\n            }",
            new: "            for &std_kind in &all_std {\n                let _ = all_imp.contains(std_kind.as_str());\n            }",
            why: "disable cross-target standard-vs-impersonated disjointness check",
        },
        Mutant {
            id: "q08",
            file: "crates/krino-check/src/facts.rs",
            old: "                for target_facts in &targets {\n                    if target_facts.has_sorry_ax() {\n                        req(export_names.contains(\"sorryAx\"), F::InconsistentFlags)?;\n                    }\n                    for entry in target_facts.assumptions().entries() {\n                        if !entry.con_ron_name().is_truncated() {\n                            req(\n                                export_names.contains(entry.con_ron_name().as_str()),\n                                F::InconsistentFlags,\n                            )?;\n                        }\n                    }\n                    for name in target_facts\n                        .impersonated_standard_con_ron_names()\n                        .iter()\n                        .chain(target_facts.legacy_native_con_ron_names().iter())\n                    {\n                        if !name.is_truncated() {\n                            req(export_names.contains(name.as_str()), F::InconsistentFlags)?;\n                        }\n                    }\n                }",
            new: "                let _ = &targets;",
            why: "disable complete export_non_standard_axioms inclusion check for targets",
        },
        Mutant {
            id: "q09",
            file: "crates/krino-check/src/facts.rs",
            old: "    let pair_ok = if con_ron.is_truncated() {\n        display == con_ron || anon_num_match\n    } else {\n        anon_num_match\n    };\n    req(pair_ok, F::InconsistentFlags)?;",
            new: "    let _ = (con_ron.is_truncated(), anon_num_match);",
            why: "disable truncated (display_name, con_ron_name) consistency check",
        },
        // 4. Dual-target shape mismatch case (c) attribution.
        Mutant {
            id: "q10",
            file: "crates/krino-check/src/verdict.rs",
            old: "        ConRonDeclineParsed::StandardAxiomShapeMismatch { con_ron_name } => (\n            has_untruncated_name(impersonated_names, con_ron_name),\n            export_contains_axiom(export_non_standard, con_ron_name),\n        ),",
            new: "        ConRonDeclineParsed::StandardAxiomShapeMismatch { con_ron_name } => (\n            has_untruncated_name(impersonated_names, con_ron_name),\n            false,\n        ),",
            why: "disable other-declaration attribution for StandardAxiomShapeMismatch",
        },
        // 5. Block A NotMetReason total-order adjacent swaps.
        Mutant {
            id: "q11",
            file: "crates/krino-check/src/verdict.rs",
            old: "    push_reason_if(\n        &mut reasons,\n        !effective.require_platform.satisfied_by(platform),\n        NotMetReason::PlatformNotSatisfied,\n    );\n    push_reason_if(&mut reasons, has_sorry, NotMetReason::SorryAxPresent);",
            new: "    push_reason_if(&mut reasons, has_sorry, NotMetReason::SorryAxPresent);\n    push_reason_if(\n        &mut reasons,\n        !effective.require_platform.satisfied_by(platform),\n        NotMetReason::PlatformNotSatisfied,\n    );",
            why: "swap PlatformNotSatisfied and SorryAxPresent push order",
        },
        Mutant {
            id: "q12",
            file: "crates/krino-check/src/verdict.rs",
            old: "    push_reason_if(&mut reasons, has_sorry, NotMetReason::SorryAxPresent);\n    push_reason_if(\n        &mut reasons,\n        has_impersonated,\n        NotMetReason::ImpersonatedStandardAxiom,\n    );",
            new: "    push_reason_if(\n        &mut reasons,\n        has_impersonated,\n        NotMetReason::ImpersonatedStandardAxiom,\n    );\n    push_reason_if(&mut reasons, has_sorry, NotMetReason::SorryAxPresent);",
            why: "swap SorryAxPresent and ImpersonatedStandardAxiom push order",
        },
        Mutant {
            id: "q13",
            file: "crates/krino-check/src/verdict.rs",
            old: "    push_reason_if(\n        &mut reasons,\n        has_impersonated,\n        NotMetReason::ImpersonatedStandardAxiom,\n    );\n    push_reason_if(\n        &mut reasons,\n        has_legacy_native,\n        NotMetReason::LegacyNativeAxiom,\n    );",
            new: "    push_reason_if(\n        &mut reasons,\n        has_legacy_native,\n        NotMetReason::LegacyNativeAxiom,\n    );\n    push_reason_if(\n        &mut reasons,\n        has_impersonated,\n        NotMetReason::ImpersonatedStandardAxiom,\n    );",
            why: "swap ImpersonatedStandardAxiom and LegacyNativeAxiom push order",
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

    fn run_suite(work: &Path, target_dir: &Path, timeout_secs: u64) -> (Verdict, String) {
        let cargo_bin = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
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
            "policy_verdict",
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
            "krino-policy-verdict-mut-probe-r3-{}",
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

        let t0 = Instant::now();
        let (base, detail) = run_suite(&work, &target_dir, 120);
        let _ = writeln!(
            std::io::stderr(),
            "BASELINE\tpolicy_verdict\t{}\t{:.1}s\t{detail}",
            base.as_str(),
            t0.elapsed().as_secs_f32()
        );
        assert!(
            matches!(base, Verdict::Survived),
            "baseline policy_verdict failed: {} ({detail})",
            base.as_str()
        );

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
            let (verdict, detail) = run_suite(&work, &target_dir, 60);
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
