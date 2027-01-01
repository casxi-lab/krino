#![forbid(unsafe_code)]

//! Temporary hosted incremental single-point mutation probe (do not merge)
//! exercising newly tightened guards in export retention, handoff loading,
//! runner cleanup notes, and the attribute ignore scanner.

#[cfg(target_os = "linux")]
mod linux_probe {
    use std::fs;
    use std::io::Write;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::time::Instant;

    #[derive(Clone, Copy)]
    pub(super) enum Suite {
        CheckExportLib,
        CheckExportRetention,
        ExportRunnerLib,
        XtaskCorpus,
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
            id: "r2_m01",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                        NameSeg::Str(s) => NameNode::Str {\n                            parent: NameId(cpre),\n                            seg: s.clone(),\n                        },",
            new: "                        NameSeg::Str(s) => NameNode::Str {\n                            parent: NameId(pre as u32),\n                            seg: s.clone(),\n                        },",
            why: "store raw pre index instead of canonicalized cpre on NameNode::Str",
        },
        Mutant {
            id: "r2_m02",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportLib,
            old: "        max_total_bytes: limits.max_total_bytes.min(expected_entry.bytes),",
            new: "        max_total_bytes: limits.max_total_bytes,",
            why: "drop manifest byte-length stream cap in load_export_file_single_pass",
        },
        Mutant {
            id: "r2_m03",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportLib,
            old: "        Err(err) if manifest_capped && err.kind() == ExportErrorKind::TotalSizeExceeded => {",
            new: "        Err(err) if false && manifest_capped && err.kind() == ExportErrorKind::TotalSizeExceeded => {",
            why: "drop manifest-cap TotalSizeExceeded -> DigestMismatch remap",
        },
        Mutant {
            id: "r2_m04",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportLib,
            old: "    let manifest_capped = expected_entry.bytes <= limits.max_total_bytes;",
            new: "    let manifest_capped = true;",
            why: "always remap TotalSizeExceeded to DigestMismatch even when caller cap is tighter",
        },
        Mutant {
            id: "r2_m05",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "    fs_util::ensure_dir(handoff.private_dir(), false)?;\n    let manifest = handoff.manifest();\n    let targets:",
            new: "    let manifest = handoff.manifest();\n    let targets:",
            why: "skip private_dir ensure_dir check in load_proof_from_handoff",
        },
        Mutant {
            id: "r2_m06",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "    fs_util::ensure_dir(handoff.private_dir(), false)?;\n    let manifest = handoff.manifest();\n    match (",
            new: "    let manifest = handoff.manifest();\n    match (",
            why: "skip private_dir ensure_dir check in load_statement_from_handoff",
        },
        Mutant {
            id: "r2_m07",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportLib,
            old: "    if is_forbidden_olean_path(path) {\n        return Err(ExportLoadError::new(\n            ExportLoadErrorKind::OleanPathRejected,\n            path.display().to_string(),\n        ));\n    }\n    let file = fs_util::open_no_follow(path)?;",
            new: "    let file = fs_util::open_no_follow(path)?;\n    if is_forbidden_olean_path(path) {\n        return Err(ExportLoadError::new(\n            ExportLoadErrorKind::OleanPathRejected,\n            path.display().to_string(),\n        ));\n    }",
            why: "move .olean path check after open_no_follow",
        },
        Mutant {
            id: "r2_m08",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportLib,
            old: "            FsErrorKind::NotDirectory | FsErrorKind::IoError => ExportLoadErrorKind::IoError,",
            new: "            FsErrorKind::NotDirectory => ExportLoadErrorKind::NotRegularFile,\n            FsErrorKind::IoError => ExportLoadErrorKind::IoError,",
            why: "mis-map FsErrorKind::NotDirectory to NotRegularFile instead of IoError",
        },
        Mutant {
            id: "r2_m09",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "                if j < bytes.len() && bytes[j] == b'[' {\n                    self.attr_bracket_depth = 1;\n                    attr_code.push(' ');\n                    i = j + 1;",
            new: "                if j < bytes.len() && bytes[j] == b'[' {\n                    self.attr_bracket_depth = 1;\n                    i = j + 1;",
            why: "drop separator space on attribute start in AttrIgnoreScanner",
        },
        Mutant {
            id: "r2_m10",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "                if b == b'[' {\n                    self.attr_bracket_depth += 1;\n                    attr_code.push(' ');\n                } else if b == b']' {",
            new: "                if b == b'[' {\n                    self.attr_bracket_depth += 1;\n                } else if b == b']' {",
            why: "drop separator space on nested '[' inside attribute in AttrIgnoreScanner",
        },
        Mutant {
            id: "r2_m11",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "                } else if b == b']' {\n                    self.attr_bracket_depth -= 1;\n                    if self.attr_bracket_depth > 0 {\n                        attr_code.push(' ');\n                    }\n                }",
            new: "                } else if b == b']' {\n                    self.attr_bracket_depth -= 1;\n                }",
            why: "drop separator space on nested ']' inside attribute in AttrIgnoreScanner",
        },
        Mutant {
            id: "r2_m12",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "            // Nested block comment `/*`.\n            if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {\n                self.block_comment_depth += 1;\n                if self.attr_bracket_depth > 0 {\n                    attr_code.push(' ');\n                }",
            new: "            // Nested block comment `/*`.\n            if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {\n                self.block_comment_depth += 1;",
            why: "drop separator space on block comment inside attribute in AttrIgnoreScanner",
        },
        Mutant {
            id: "r2_m13",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "                    if ch != '\\'' && end < bytes.len() && bytes[end] == b'\\'' {\n                        if self.attr_bracket_depth > 0 {\n                            attr_code.push(' ');\n                        }\n                        i = end + 1;",
            new: "                    if ch != '\\'' && end < bytes.len() && bytes[end] == b'\\'' {\n                        i = end + 1;",
            why: "drop separator space on char literal inside attribute in AttrIgnoreScanner",
        },
        Mutant {
            id: "r2_m14",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "            if self.attr_bracket_depth == 0 && b == b'#' {\n                let mut j = i + 1;\n                while j < bytes.len() && matches!(bytes[j], b' ' | b'\\t') {\n                    j += 1;\n                }",
            new: "            if self.attr_bracket_depth == 0 && b == b'#' {\n                let mut j = i + 1;\n                while false && j < bytes.len() && matches!(bytes[j], b' ' | b'\\t') {\n                    j += 1;\n                }",
            why: "stop skipping whitespace between '#' and '[' in AttrIgnoreScanner",
        },
        Mutant {
            id: "r2_m15",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "        if self.block_comment_depth > 0 {\n            return Err(\"unclosed block comment at EOF\");\n        }",
            new: "        if false && self.block_comment_depth > 0 {\n            return Err(\"unclosed block comment at EOF\");\n        }",
            why: "allow unclosed block comment at EOF in AttrIgnoreScanner::finish",
        },
        Mutant {
            id: "r2_m16",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "        if self.in_string {\n            return Err(\"unclosed string literal at EOF\");\n        }",
            new: "        if false && self.in_string {\n            return Err(\"unclosed string literal at EOF\");\n        }",
            why: "allow unclosed string literal at EOF in AttrIgnoreScanner::finish",
        },
        Mutant {
            id: "r2_m17",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "        if self.raw_string_hashes.is_some() {\n            return Err(\"unclosed raw string literal at EOF\");\n        }",
            new: "        if false && self.raw_string_hashes.is_some() {\n            return Err(\"unclosed raw string literal at EOF\");\n        }",
            why: "allow unclosed raw string literal at EOF in AttrIgnoreScanner::finish",
        },
        Mutant {
            id: "r2_m18",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "        if self.attr_bracket_depth > 0 {\n            return Err(\"unclosed attribute bracket at EOF\");\n        }",
            new: "        if false && self.attr_bracket_depth > 0 {\n            return Err(\"unclosed attribute bracket at EOF\");\n        }",
            why: "allow unclosed attribute bracket at EOF in AttrIgnoreScanner::finish",
        },
        Mutant {
            id: "r2_m19",
            file: "crates/krino-export/src/runner.rs",
            suite: Suite::ExportRunnerLib,
            old: "        if let ScratchCleanup::CleanupFailed { path, error } = &rec.scratch_cleanup\n            && !rec\n                .teardown_note\n                .as_deref()\n                .is_some_and(|n| n.contains(\"scratch cleanup failed\"))\n        {",
            new: "        if false\n            && let ScratchCleanup::CleanupFailed { path, error } = &rec.scratch_cleanup\n        {",
            why: "omit appended ScratchCleanup::CleanupFailed line when teardown_note lacks it",
        },
        Mutant {
            id: "r2_m20",
            file: "crates/krino-export/src/runner.rs",
            suite: Suite::ExportRunnerLib,
            old: "            && !rec\n                .teardown_note\n                .as_deref()\n                .is_some_and(|n| n.contains(\"scratch cleanup failed\"))",
            new: "            && true",
            why: "drop duplicate-note guard so cleanup failure is emitted twice when already in teardown_note",
        },
        Mutant {
            id: "r2_m21",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "        self.name_components(a).cmp(&self.name_components(b))",
            new: "        self.name_components(a).cmp(&self.name_components(b)).reverse()",
            why: "invert ordering returned by ParsedExport::cmp_names",
        },
        Mutant {
            id: "r2_m22",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportLib,
            old: "        cap.saturating_mul(8).div_ceil(7).max(4).next_power_of_two()",
            new: "        cap.max(4).next_power_of_two()",
            why: "drop 8/7 hashbrown load-factor expansion in hashmap_bucket_count",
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
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("crates dir")
            .parent()
            .expect("repo root")
            .to_path_buf()
    }

    fn run_suite(
        work: &Path,
        crates_target: &Path,
        xtask_target: &Path,
        suite: Suite,
        timeout_secs: u64,
    ) -> (Verdict, String) {
        let cargo_bin = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
        let (target_dir, cargo_args): (&Path, &[&str]) = match suite {
            Suite::CheckExportLib => (
                crates_target,
                &[
                    "test",
                    "--manifest-path",
                    "crates/Cargo.toml",
                    "-p",
                    "krino-check",
                    "--locked",
                    "--offline",
                    "--no-fail-fast",
                    "--lib",
                    "export::tests",
                ],
            ),
            Suite::CheckExportRetention => (
                crates_target,
                &[
                    "test",
                    "--manifest-path",
                    "crates/Cargo.toml",
                    "-p",
                    "krino-check",
                    "--locked",
                    "--offline",
                    "--no-fail-fast",
                    "--test",
                    "export_retention",
                ],
            ),
            Suite::ExportRunnerLib => (
                crates_target,
                &[
                    "test",
                    "--manifest-path",
                    "crates/Cargo.toml",
                    "-p",
                    "krino-export",
                    "--locked",
                    "--offline",
                    "--no-fail-fast",
                    "--lib",
                ],
            ),
            Suite::XtaskCorpus => (
                xtask_target,
                &[
                    "test",
                    "--manifest-path",
                    "xtask/Cargo.toml",
                    "--locked",
                    "--offline",
                    "--no-fail-fast",
                    "--",
                    "corpus::tests",
                ],
            ),
        };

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
        let work =
            std::env::temp_dir().join(format!("krino-retention-mut-r2-{}", std::process::id()));
        let _ = fs::remove_dir_all(&work);
        let clone = Command::new("git")
            .args(["clone", "--quiet", "--shared"])
            .arg(&root)
            .arg(&work)
            .status()
            .expect("git clone");
        assert!(clone.success(), "git clone failed");
        let crates_target = work.join("mut-target-crates");
        let xtask_target = work.join("mut-target-xtask");

        for (label, suite) in [
            ("check_export_lib", Suite::CheckExportLib),
            ("check_export_retention", Suite::CheckExportRetention),
            ("export_runner_lib", Suite::ExportRunnerLib),
            ("xtask_corpus", Suite::XtaskCorpus),
        ] {
            let t0 = Instant::now();
            let (base, detail) = run_suite(&work, &crates_target, &xtask_target, suite, 120);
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
            let (verdict, detail) =
                run_suite(&work, &crates_target, &xtask_target, mutant.suite, 60);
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
            "\nRETENTION_MUTATION_R2_REPORT_START\n{summary}\n{}\nRETENTION_MUTATION_R2_REPORT_END\n",
            lines.join("\n")
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn run_export_retention_incremental_mutations() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    linux_probe::run_all();
}
