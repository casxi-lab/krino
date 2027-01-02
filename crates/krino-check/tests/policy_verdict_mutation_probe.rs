#![forbid(unsafe_code)]

//! Temporary hosted single-point mutation probe (do not merge) verifying
//! post-hardening test kill coverage across previously surviving mutants,
//! single-blocker `HoldsRelativeTo` gates, standard-axiom checks, strict
//! cross-process fact decoding, seal/digest binding, checker status checks,
//! and host-path redaction.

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
        // 1. Previously surviving mutants from initial probe.
        Mutant {
            id: "p01",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "summary.sha256 == manifest.proof.sha256",
            new: "true",
            why: "drop proof_export sha256 verification in ProofAnalysisSnapshot::from_in_process",
        },
        Mutant {
            id: "p02",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "if reasons.is_empty() && !assumptions_incomplete && effective.admit_relative {",
            new: "if reasons.is_empty() && !assumptions_incomplete {",
            why: "drop effective.admit_relative gate before minting HoldsRelativeTo",
        },
        Mutant {
            id: "p03",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "has_legacy_native = true;",
            new: "has_legacy_native = false;",
            why: "drop has_legacy_native pre-truncation flag in build_target_facts",
        },
        // 2. Single-blocker HoldsRelativeTo gates, Declined impersonation, standard axioms, stderr parser.
        Mutant {
            id: "p04",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "if reasons.is_empty() && !assumptions_incomplete && effective.admit_relative {",
            new: "if reasons.is_empty() && effective.admit_relative {",
            why: "drop !assumptions_incomplete gate before minting HoldsRelativeTo",
        },
        Mutant {
            id: "p05",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "let assumptions_incomplete = assumptions.is_truncated() || assumptions.any_name_truncated();",
            new: "let assumptions_incomplete = assumptions.is_truncated();",
            why: "drop any_name_truncated() from assumptions_incomplete",
        },
        Mutant {
            id: "p06",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: ".then(|| parse_con_ron_decline_stderr(&con_ron.stderr, con_ron.stderr_truncated));",
            new: ".then(|| parse_con_ron_decline_stderr(&con_ron.stderr, false));",
            why: "ignore con_ron.stderr_truncated in evaluate_acceptance",
        },
        Mutant {
            id: "p07",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "        ConRonDeclineParsed::StandardAxiomShapeMismatch { con_ron_name } => (\n            has_untruncated_name(impersonated_names, con_ron_name),\n            export_contains_axiom(export_non_standard, con_ron_name),\n        ),",
            new: "        ConRonDeclineParsed::StandardAxiomShapeMismatch { con_ron_name } => (\n            false,\n            export_contains_axiom(export_non_standard, con_ron_name),\n        ),",
            why: "disable Declined case (b) impersonated-standard match in StandardAxiomShapeMismatch",
        },
        Mutant {
            id: "p08",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "    for std_kind in [\n        StandardAxiomKind::Propext,\n        StandardAxiomKind::ClassicalChoice,\n        StandardAxiomKind::QuotSound,\n    ] {",
            new: "    for std_kind in [\n        StandardAxiomKind::ClassicalChoice,\n        StandardAxiomKind::QuotSound,\n    ] {",
            why: "drop Propext from DisallowedStandardAxiom check loop",
        },
        Mutant {
            id: "p09",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "    for std_kind in [\n        StandardAxiomKind::Propext,\n        StandardAxiomKind::ClassicalChoice,\n        StandardAxiomKind::QuotSound,\n    ] {",
            new: "    for std_kind in [\n        StandardAxiomKind::Propext,\n        StandardAxiomKind::ClassicalChoice,\n    ] {",
            why: "drop QuotSound from DisallowedStandardAxiom check loop",
        },
        Mutant {
            id: "p10",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "            target_facts.standard_axioms_used().contains(&std_kind)\n                && !effective.allowed_axioms.contains(&std_kind),",
            new: "            target_facts.standard_axioms_used().contains(&std_kind),",
            why: "reject every used standard axiom even when allowed by policy",
        },
        Mutant {
            id: "p11",
            file: "crates/krino-check/src/verdict.rs",
            suite: Suite::PolicyVerdict,
            old: "        (!name.is_empty()).then_some(Some(name))?",
            new: "        Some(name).filter(|n| !n.is_empty())",
            why: "collapse empty `[at axiom , fold position N]` name into None",
        },
        // 3. Cross-list invariants in strict worker JSON decoder.
        Mutant {
            id: "p12",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "    let flags_consistent = expected_axiom_total == Some(axioms.total_count)",
            new: "    let flags_consistent = true",
            why: "drop partition count identity expected_axiom_total == axioms.total_count",
        },
        Mutant {
            id: "p13",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "            ax.name == asmp.name\n                && ax.con_ron_name == asmp.con_ron_name\n                && *expected_kind == asmp.kind\n                && ax.canonical_digest == Some(asmp.canonical_digest),",
            new: "            true,",
            why: "drop axioms-to-assumptions element projection check",
        },
        Mutant {
            id: "p14",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "                    target_ns <= export_non_standard_axioms.total_count(),",
            new: "                    true,",
            why: "drop target closure non-standard count <= export total_count check",
        },
        Mutant {
            id: "p15",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "                        !export_names.contains(std_kind.as_str()),",
            new: "                        true,",
            why: "allow standard axiom name to appear in untruncated export_non_standard_axioms",
        },
        Mutant {
            id: "p16",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "fn req_unique_untruncated<'a>(items: impl IntoIterator<Item = &'a BoundedText>) -> Res<()> {\n    let mut seen = HashSet::new();\n    for item in items {\n        if !item.is_truncated() {\n            req(seen.insert(item.as_str()), F::InconsistentFlags)?;\n        }\n    }\n    Ok(())\n}",
            new: "fn req_unique_untruncated<'a>(_items: impl IntoIterator<Item = &'a BoundedText>) -> Res<()> {\n    Ok(())\n}",
            why: "disable duplicate untruncated name rejection across decoded lists",
        },
        // 4. Axiom class / assumption kind / display-vs-con-ron name / allowlist re-derivation.
        Mutant {
            id: "p17",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "    req(\n        axiom_class_matches_name(class, comps.as_deref()),\n        F::InconsistentFlags,\n    )?;",
            new: "    let _ = comps;",
            why: "drop axiom_class_matches_name validation in parse_axiom_fact",
        },
        Mutant {
            id: "p18",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "        req(\n            assumption_kind_matches_name(kind, comps.as_deref()),\n            F::InconsistentFlags,\n        )?;",
            new: "        let _ = comps;",
            why: "drop assumption_kind_matches_name validation in parse_target_facts",
        },
        Mutant {
            id: "p19",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "        req(&expected_con_ron == con_ron, F::InconsistentFlags)?;",
            new: "        let _ = expected_con_ron;",
            why: "drop display_name vs con_ron_name correspondence check",
        },
        Mutant {
            id: "p20",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "        |s| StandardAxiomKind::from_str_name(s).is_some(),",
            new: "        |_| true,",
            why: "disable standard-name allowlist check on impersonated_standard_con_ron_names",
        },
        // 5. Missing statement_sha256 rejection (in-process & JSON).
        Mutant {
            id: "p21",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "            let Some(stmt_sha) = seal_binding.statement_sha256() else {\n                return Err(ferr(\n                    F::InconsistentFlags,\n                    \"computed comparison requires sealed statement_sha256\",\n                ));\n            };\n            req(\n                comparison.proof_sha256() == seal_binding.proof_sha256()\n                    && comparison.statement_sha256() == stmt_sha,\n                F::SealMismatch,\n            )?;",
            new: "            if let Some(stmt_sha) = seal_binding.statement_sha256() {\n                req(\n                    comparison.proof_sha256() == seal_binding.proof_sha256()\n                        && comparison.statement_sha256() == stmt_sha,\n                    F::SealMismatch,\n                )?;\n            }",
            why: "allow computed comparison when statement_sha256 is None in-process",
        },
        Mutant {
            id: "p22",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "    req(has_statement, F::InconsistentFlags)?;",
            new: "    let _ = has_statement;",
            why: "allow Match/Mismatch comparison_targets in worker JSON when statement_sha256 is null",
        },
        // 6. Cryptographic source-digest checks for ExportAnalysis, ExportComparison, CompareError.
        Mutant {
            id: "p23",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "            req(\n                export_analysis.proof_sha256() == manifest.proof.sha256,\n                F::SealMismatch,\n            )?;",
            new: "            let _ = export_analysis;",
            why: "drop ExportAnalysis::proof_sha256 check in ProofAnalysisSnapshot::from_in_process",
        },
        Mutant {
            id: "p24",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "                comparison.proof_sha256() == seal_binding.proof_sha256()\n                    && comparison.statement_sha256() == stmt_sha,",
            new: "                comparison.statement_sha256() == stmt_sha,",
            why: "drop ExportComparison::proof_sha256 check in build_cmp_targets",
        },
        Mutant {
            id: "p25",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "                comparison.proof_sha256() == seal_binding.proof_sha256()\n                    && comparison.statement_sha256() == stmt_sha,",
            new: "                comparison.proof_sha256() == seal_binding.proof_sha256(),",
            why: "drop ExportComparison::statement_sha256 check in build_cmp_targets",
        },
        Mutant {
            id: "p26",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "            if let Some(s) = err.statement_sha256() {\n                req(Some(s) == seal_binding.statement_sha256(), F::SealMismatch)?;\n            }",
            new: "            let _ = err.statement_sha256();",
            why: "drop early CompareError::statement_sha256 check in build_cmp_targets",
        },
        // 7. DualCheckFacts::from_synthesized tightening.
        Mutant {
            id: "p27",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "                    && !con_ron.zero_declarations\n                    && !con_ron.stdout_truncated",
            new: "                    && !con_ron.zero_declarations",
            why: "allow con-ron Accepted with stdout_truncated=true",
        },
        Mutant {
            id: "p28",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "            ConRonOutcome::Rejected => con_ron.exit_code == Some(1) && con_ron.signal.is_none(),",
            new: "            ConRonOutcome::Rejected => true,",
            why: "disable exit-status validation for con-ron Rejected",
        },
        Mutant {
            id: "p29",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "            ParanoidOutcome::NotAccepted => {\n                leanchecker_paranoid.exit_code == Some(1) && leanchecker_paranoid.signal.is_none()\n            }",
            new: "            ParanoidOutcome::NotAccepted => true,",
            why: "disable exit-status validation for leanchecker-paranoid NotAccepted",
        },
        Mutant {
            id: "p30",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "            ConRonOutcome::ResourceExhausted => {\n                con_ron.exit_code.is_none() && con_ron.signal.is_none()\n            }",
            new: "            ConRonOutcome::ResourceExhausted => true,",
            why: "disable exit_code/signal None validation for con-ron ResourceExhausted",
        },
        Mutant {
            id: "p31",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "        req(con_ron_ok && paranoid_ok && stderr_ok, F::InconsistentFlags)?;",
            new: "        let _ = stderr_ok;\n        req(con_ron_ok && paranoid_ok, F::InconsistentFlags)?;",
            why: "drop untruncated stderr SHA-256 verification in from_synthesized",
        },
        // 8. ExportLoad host-path redaction, SealBinding::from_manifest, target_name_sha256, canonical round-trip, genuine standard exclusion.
        Mutant {
            id: "p32",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "            let note = if matches!(err.kind(), AnalysisErrorKind::ExportLoad(_)) {\n                trunc_note(&err.kind().to_string())\n            } else {\n                trunc_note(err.message())\n            };",
            new: "            let note = trunc_note(err.message());",
            why: "revert proof ExportLoad host-path redaction back to err.message()",
        },
        Mutant {
            id: "p33",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "                    let msg = if matches!(err.kind(), CompareErrorKind::ExportLoad(_)) {\n                        err.kind().to_string()\n                    } else {\n                        err.message().to_string()\n                    };",
            new: "                    let msg = err.message().to_string();",
            why: "revert comparison ExportLoad host-path redaction back to err.message()",
        },
        Mutant {
            id: "p34",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "        req(seal_digest == computed, F::SealMismatch)?;",
            new: "        let _ = computed;",
            why: "drop canonical seal_digest verification in SealBinding::from_manifest",
        },
        Mutant {
            id: "p35",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "                    target_facts.target() == expected_name\n                        && target_facts.target_name_sha256() == sha256(raw_name.as_bytes()),",
            new: "                    target_facts.target() == expected_name,",
            why: "drop target_name_sha256 verification for >512-char targets",
        },
        Mutant {
            id: "p36",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "        req(result.to_worker_json()?.as_bytes() == raw, F::NotCanonical)?;",
            new: "        let _ = raw;",
            why: "drop byte-for-byte canonical round-trip check in from_worker_json_bytes",
        },
        Mutant {
            id: "p37",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::AxiomAnalysis,
            old: "                if digest == expected_standard_axiom_digest(std_kind) {\n                    continue;\n                }",
            new: "                let _ = (digest, std_kind);",
            why: "include genuine standard axioms in export_declared_non_standard_axioms",
        },
        Mutant {
            id: "p38",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "            if let Some(p) = err.proof_sha256() {\n                req(p == seal_binding.proof_sha256(), F::SealMismatch)?;\n            }",
            new: "            let _ = err.proof_sha256();",
            why: "drop early CompareError::proof_sha256 check in build_cmp_targets",
        },
        Mutant {
            id: "p39",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "            ParanoidOutcome::ResourceExhausted => {\n                leanchecker_paranoid.exit_code.is_none() && leanchecker_paranoid.signal.is_none()\n            }",
            new: "            ParanoidOutcome::ResourceExhausted => true,",
            why: "disable exit_code/signal None validation for leanchecker-paranoid ResourceExhausted",
        },
        Mutant {
            id: "p40",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "                req(\n                    expected_id == Some(target_analysis.target()),\n                    F::TargetMismatch,\n                )?;",
            new: "                let _ = expected_id;",
            why: "drop in-process per-target order check on ExportAnalysis in build_proof_outcome",
        },
        Mutant {
            id: "p41",
            file: "crates/krino-check/src/facts.rs",
            suite: Suite::PolicyVerdict,
            old: "                req(target_cmp.target() == &expected[index], F::TargetMismatch)?;",
            new: "                let _ = expected[index].as_str();",
            why: "drop in-process per-target order check on ExportComparison in build_cmp_targets",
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
            "krino-policy-verdict-mut-probe-r2-{}",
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
