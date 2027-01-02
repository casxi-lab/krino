#![forbid(unsafe_code)]

//! Temporary hosted incremental telemetry and 6-point mutation probe (do not merge).
//!
//! Phase 1 runs `cross_check_all_29_samples_against_con_ron_and_measure_dual_memory`
//! with `--exact --test-threads=1 --nocapture` to capture every `XCHECK_ROW`
//! (including bounded `con-ron` reason lines) and `XCHECK_DUAL` summary.
//!
//! Phase 2 verifies 6 incremental single-point mutations against the new
//! property/complexity tests (`analysis_compare_fuzz_prop`) and `compare::tests`.

#[cfg(target_os = "linux")]
mod linux_probe {
    use std::fs;
    use std::io::Write;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::time::Instant;

    const MARKERS: &[&str] = &["XCHECK_ROW ", "XCHECK_DUAL ", "XCHECK_MEM "];

    #[derive(Clone, Copy)]
    enum Suite {
        PropOnly,
        ComplexityOnly,
        CompareLib,
    }

    struct Mutant {
        id: &'static str,
        file: &'static str,
        suite: Suite,
        old: &'static str,
        new: &'static str,
        why: &'static str,
    }

    const MUTANTS: &[Mutant] = &[
        Mutant {
            id: "inc01_nat_val_ignore",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::PropOnly,
            old: "                (ExprNode::NatVal(a), ExprNode::NatVal(b))\n                    if self.proof.nat_val(a) == self.stmt.nat_val(b) => {}",
            new: "                (ExprNode::NatVal(_), ExprNode::NatVal(_)) => {}",
            why: "ignore NatVal content in exprs_equal (killed solely by new property suite)",
        },
        Mutant {
            id: "inc02_str_val_ignore",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::PropOnly,
            old: "                (ExprNode::StrVal(a), ExprNode::StrVal(b))\n                    if self.proof.str_val(a) == self.stmt.str_val(b) => {}",
            new: "                (ExprNode::StrVal(_), ExprNode::StrVal(_)) => {}",
            why: "ignore StrVal content in exprs_equal (killed solely by new property suite)",
        },
        Mutant {
            id: "inc03_verified_shared_drop",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::ComplexityOnly,
            old: "            if !self.verified_shared[jid.0 as usize] {\n                self.compare_shared_decl(p, s)?;\n                self.verified_shared[jid.0 as usize] = true;\n            }",
            new: "            if !self.verified_shared[jid.0 as usize] {\n                self.compare_shared_decl(p, s)?;\n            }",
            why: "skip storing verified_shared (killed solely by new complexity boundary 4)",
        },
        Mutant {
            id: "inc04_closure_implicit_side_drop",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::CompareLib,
            old: "    let miss = |l| {\n        CompareError::bare(\n            E::UndeclaredConstant,\n            format!(\"{side}: missing implicit {l}\"),\n        )\n    };",
            new: "    let miss = |l| {\n        CompareError::bare(\n            E::UndeclaredConstant,\n            format!(\"missing implicit {l}\"),\n        )\n    };",
            why: "drop side prefix on missing implicit literal error in collect_statement_closure",
        },
        Mutant {
            id: "inc05_closure_undeclared_side_drop",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::CompareLib,
            old: "                format!(\"{side}: undeclared constant\"),",
            new: "                \"undeclared constant\",",
            why: "drop side prefix on undeclared constant error in collect_statement_closure",
        },
        Mutant {
            id: "inc06_canon_bundle_skip_last_dep",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::ComplexityOnly,
            old: "    for dep_id in deps {",
            new: "    let take_n = deps.len().saturating_sub(1);\n    for dep_id in deps.into_iter().take(take_n) {",
            why: "skip hashing last sorted member in canonical_axiom_bundle_digest (killed solely by new complexity boundary 2)",
        },
    ];

    enum Verdict {
        Killed,
        Survived,
        Timeout,
        NotBuilt,
        Error,
    }

    impl Verdict {
        fn as_str(&self) -> &'static str {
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
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("crates/krino-export -> repo root")
            .to_path_buf()
    }

    fn run_telemetry_cmd(
        work: &Path,
        crates_target: &Path,
        label: &str,
        args: &[&str],
    ) -> Vec<String> {
        let cargo_bin = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
        let t0 = Instant::now();
        let output = match Command::new(&cargo_bin)
            .args(args)
            .current_dir(work)
            .env("CARGO_TARGET_DIR", crates_target)
            .env_remove("RUSTFLAGS")
            .output()
        {
            Ok(out) => out,
            Err(e) => {
                let line = format!("TELEMETRY_HEADER\t{label}\tSPAWN_ERR\t{e}");
                let _ = writeln!(std::io::stderr(), "{line}");
                return vec![line];
            }
        };
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let status_tag = if output.status.success() {
            "ok".to_owned()
        } else {
            format!("FAILED({})", output.status)
        };
        let mut collected = vec![format!(
            "TELEMETRY_HEADER\t{label}\t{status_tag}\t{:.2}s",
            t0.elapsed().as_secs_f32()
        )];
        for line in stdout.lines() {
            if let Some(pos) = MARKERS.iter().filter_map(|m| line.find(m)).min() {
                collected.push(line[pos..].to_owned());
            }
        }
        if !output.status.success() {
            let excerpt: Vec<&str> = stdout
                .lines()
                .filter(|l| {
                    l.contains("panicked") || l.contains("FAILED") || l.contains("mismatch")
                })
                .take(8)
                .collect();
            collected.push(format!(
                "TELEMETRY_ERR\t{label}\tstdout={:?}\tstderr_tail={:?}",
                excerpt.join(" | "),
                stderr.lines().rev().take(5).collect::<Vec<_>>().join(" | ")
            ));
        }
        for line in &collected {
            let _ = writeln!(std::io::stderr(), "{line}");
        }
        collected
    }

    fn run_cargo(
        work: &Path,
        crates_target: &Path,
        cargo_args: &[&str],
        timeout_secs: u64,
    ) -> (Verdict, String) {
        let cargo_bin = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
        let mut cmd = Command::new("timeout");
        cmd.args(["-k", "2", &timeout_secs.to_string()]);
        cmd.arg(&cargo_bin);
        cmd.args(cargo_args);

        let output = cmd
            .current_dir(work)
            .env("CARGO_TARGET_DIR", crates_target)
            .env_remove("RUSTFLAGS")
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
                .skip_while(|l| !l.contains("panicked at"))
                .take(4)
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
        (Verdict::Error, format!("status={}", output.status))
    }

    const PROP_ONLY_ARGS: &[&str] = &[
        "test",
        "--manifest-path",
        "crates/Cargo.toml",
        "-p",
        "krino-check",
        "--locked",
        "--offline",
        "--no-fail-fast",
        "--test",
        "analysis_compare_fuzz_prop",
        "--",
        "--exact",
        "property_alpha_invariance_and_single_point_semantic_sensitivity",
    ];
    const COMPLEXITY_ONLY_ARGS: &[&str] = &[
        "test",
        "--manifest-path",
        "crates/Cargo.toml",
        "-p",
        "krino-check",
        "--locked",
        "--offline",
        "--no-fail-fast",
        "--test",
        "analysis_compare_fuzz_prop",
        "--",
        "--exact",
        "exponential_dag_and_four_worst_case_complexity_boundaries",
    ];
    const COMPARE_LIB_ARGS: &[&str] = &[
        "test",
        "--manifest-path",
        "crates/Cargo.toml",
        "-p",
        "krino-check",
        "--locked",
        "--offline",
        "--no-fail-fast",
        "--lib",
        "compare::tests",
    ];

    fn run_suite(work: &Path, crates_target: &Path, suite: Suite) -> (Verdict, String) {
        match suite {
            Suite::PropOnly => run_cargo(work, crates_target, PROP_ONLY_ARGS, 45),
            Suite::ComplexityOnly => run_cargo(work, crates_target, COMPLEXITY_ONLY_ARGS, 45),
            Suite::CompareLib => run_cargo(work, crates_target, COMPARE_LIB_ARGS, 30),
        }
    }

    pub(super) fn run_all() {
        let root = repo_root();
        let work =
            std::env::temp_dir().join(format!("krino-conron-inc-probe-{}", std::process::id()));
        let _ = fs::remove_dir_all(&work);
        let clone = Command::new("git")
            .args(["clone", "--quiet", "--shared"])
            .arg(&root)
            .arg(&work)
            .status()
            .expect("git clone");
        assert!(clone.success(), "git clone failed");
        let crates_target = work.join("probe-target-crates");

        // Phase 1: 29-row cross-check with bounded con-ron reason lines.
        let telemetry_lines = run_telemetry_cmd(
            &work,
            &crates_target,
            "xcheck_all_29_rows_with_reasons",
            &[
                "test",
                "--manifest-path",
                "crates/Cargo.toml",
                "-p",
                "krino-check",
                "--locked",
                "--offline",
                "--test",
                "leanexport_conron_crosscheck",
                "--",
                "--ignored",
                "--exact",
                "cross_check_all_29_samples_against_con_ron_and_measure_dual_memory",
                "--test-threads=1",
                "--nocapture",
            ],
        );

        // Phase 2: 6 targeted incremental mutations.
        for (label, args) in [
            ("prop_only", PROP_ONLY_ARGS),
            ("complexity_only", COMPLEXITY_ONLY_ARGS),
            ("compare_lib", COMPARE_LIB_ARGS),
        ] {
            let t0 = Instant::now();
            let (base, detail) = run_cargo(&work, &crates_target, args, 120);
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
        let mut mut_lines = Vec::new();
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
            let (verdict, detail) = run_suite(&work, &crates_target, mutant.suite);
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
            mut_lines.push(line);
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
            "\nCONRON_INC_PROBE_REPORT_START\n{}\n--- MUTATIONS ---\n{summary}\n{}\nCONRON_INC_PROBE_REPORT_END\n",
            telemetry_lines.join("\n"),
            mut_lines.join("\n")
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn run_conron_fuzz_memory_probe() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    linux_probe::run_all();
}
