#![forbid(unsafe_code)]

//! Temporary hosted single-point mutation probe (do not merge) exercising
//! export content retention, single-pass handoff loading, worker diagnostics,
//! fuzz key coverage, and attribute ignore scanning.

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
        CheckBodyFuzzProfile,
        ExportRunnerLib,
        ExportWorkerBin,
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
            id: "m01",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportLib,
            old: "    if &s.header != expected_header",
            new: "    if false && &s.header != expected_header",
            why: "drop manifest header equality check in single-pass handoff loader",
        },
        Mutant {
            id: "m02",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportLib,
            old: "        || s.bytes != expected_entry.bytes",
            new: "        || (false && s.bytes != expected_entry.bytes)",
            why: "drop manifest byte-length check in single-pass handoff loader",
        },
        Mutant {
            id: "m03",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportLib,
            old: "        || s.lines != expected_entry.lines",
            new: "        || (false && s.lines != expected_entry.lines)",
            why: "drop manifest line-count check in single-pass handoff loader",
        },
        Mutant {
            id: "m04",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportLib,
            old: "        || s.sha256 != expected_entry.sha256",
            new: "        || (false && s.sha256 != expected_entry.sha256)",
            why: "drop manifest sha256 check in single-pass handoff loader",
        },
        Mutant {
            id: "m05",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportLib,
            old: "            self.seen += take;",
            new: "            let _ = take;",
            why: "break split-chunk .olean magic accumulation in MagicGuardReader",
        },
        Mutant {
            id: "m06",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportLib,
            old: "    if is_forbidden_olean_path(path) {",
            new: "    if false && is_forbidden_olean_path(path) {",
            why: "skip forbidden .olean path check in single-pass handoff loader",
        },
        Mutant {
            id: "m07",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "    let file = fs_util::open_no_follow(path)?;",
            new: "    let file = std::fs::File::open(path).map_err(|e| ExportLoadError::new(if e.kind() == io::ErrorKind::NotFound { ExportLoadErrorKind::NotFound } else { ExportLoadErrorKind::IoError }, e.to_string()))?;",
            why: "remove O_NOFOLLOW while preserving NotFound mapping so symlink rejection is exercised directly",
        },
        Mutant {
            id: "m08",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "        let cid = if let Some(&existing) = self.intern.get(&(cpre, seg.clone())) {\n            existing\n        } else {",
            new: "        let cid = if false && self.intern.contains_key(&(cpre, seg.clone())) {\n            0\n        } else {",
            why: "revert canonical name deduplication to raw sequential name ids",
        },
        Mutant {
            id: "m09",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                        rhs: ExprId(rhs),",
            new: "                        rhs: ExprId(ty),",
            why: "corrupt retained RecursorRule.rhs to recursor type expr",
        },
        Mutant {
            id: "m10",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                        nondep,",
            new: "                        nondep: !nondep,",
            why: "invert retained ExprNode::LetE.nondep flag",
        },
        Mutant {
            id: "m11",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                        \"implicit\" => BinderInfo::Implicit,",
            new: "                        \"implicit\" => BinderInfo::Default,",
            why: "corrupt retained implicit BinderInfo to Default",
        },
        Mutant {
            id: "m12",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                        JsonValue::String(s) if s == \"abbrev\" => ReducibilityHints::Abbrev,",
            new: "                        JsonValue::String(s) if s == \"abbrev\" => ReducibilityHints::Opaque,",
            why: "corrupt retained abbrev ReducibilityHints to Opaque",
        },
        Mutant {
            id: "m13",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportLib,
            old: "    u32::try_from(idx).map_err(|_| {\n        lmsg(\n            line,\n            E::InvalidSchema,\n            format!(\"table index {idx} exceeds u32::MAX\"),\n        )\n    })",
            new: "    let _ = line;\n    Ok(idx as u32)",
            why: "replace checked_u32_index with truncating cast",
        },
        Mutant {
            id: "m14",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "        implicit_char_of_nat: st.lit_ids[3].map(NameId),",
            new: "        implicit_char_of_nat: None,",
            why: "drop retained implicit Char.ofNat NameId",
        },
        Mutant {
            id: "m15",
            file: "crates/krino-export/src/runner.rs",
            suite: Suite::ExportRunnerLib,
            old: "    let cleanup_failed = matches!(rec.scratch_cleanup, ScratchCleanup::CleanupFailed { .. });",
            new: "    let cleanup_failed = false;",
            why: "omit ScratchCleanup::CleanupFailed diagnostics on non-JobFailed errors",
        },
        Mutant {
            id: "m16",
            file: "crates/krino-export/src/bin/krino-export-worker.rs",
            suite: Suite::ExportWorkerBin,
            old: "        if text.len() <= cap {\n            return text.into_owned().into_bytes();\n        }\n        return slice_head_tail(&text, &text);",
            new: "        let _ = cap;\n        return text.into_owned().into_bytes();",
            why: "drop lossy-UTF-8 cap enforcement and head/tail slicing in drain_bounded",
        },
        Mutant {
            id: "m17",
            file: "crates/krino-check/tests/body_seal_fuzz.rs",
            suite: Suite::CheckBodyFuzzProfile,
            old: "    for b1 in 33u8..=126u8 {\n        if matches!(b1, b'\"' | b'\\\\') {\n            continue;\n        }\n        if emitted > 0 {\n            short_key_obj.push(',');\n        }\n        short_key_obj.push('\"');\n        short_key_obj.push(b1 as char);\n        short_key_obj.push_str(\"\\\":0\");\n        emitted += 1;\n    }",
            new: "    if false {\n        emitted += 1;\n    }",
            why: "drop 92 single-char keys from body_seal_fuzz memory profiling object",
        },
        Mutant {
            id: "m18",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "        let mut attr_code = String::new();",
            new: "        self.attr_bracket_depth = 0;\n        let mut attr_code = String::new();",
            why: "reset AttrIgnoreScanner multi-line attribute bracket depth every line",
        },
        Mutant {
            id: "m19",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "            if self.in_string {\n                if bytes[i] == b'\\\\' {\n                    i += 2;\n                    continue;\n                }",
            new: "            if self.in_string {\n                if false && bytes[i] == b'\\\\' {\n                    i += 2;\n                    continue;\n                }",
            why: "disable backslash escape skipping inside strings in AttrIgnoreScanner",
        },
        Mutant {
            id: "m20",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                self.retain.as_ref().map(|_| ExprNode::App {\n                    func: ExprId(n.children[0]),\n                    arg: ExprId(n.children[1]),\n                })",
            new: "                self.retain.as_ref().map(|_| ExprNode::App {\n                    func: ExprId(n.children[1]),\n                    arg: ExprId(n.children[0]),\n                })",
            why: "swap func and arg in retained ExprNode::App",
        },
        Mutant {
            id: "m21",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                            ExprNode::Lam {\n                                name: bname,\n                                ty: ExprId(n.children[0]),\n                                body: ExprId(n.children[1]),\n                                info: bi,\n                            }",
            new: "                            ExprNode::Lam {\n                                name: bname,\n                                ty: ExprId(n.children[1]),\n                                body: ExprId(n.children[0]),\n                                info: bi,\n                            }",
            why: "swap ty and body in retained ExprNode::Lam",
        },
        Mutant {
            id: "m22",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                            ExprNode::ForallE {\n                                name: bname,\n                                ty: ExprId(n.children[0]),\n                                body: ExprId(n.children[1]),\n                                info: bi,\n                            }",
            new: "                            ExprNode::ForallE {\n                                name: bname,\n                                ty: ExprId(n.children[1]),\n                                body: ExprId(n.children[0]),\n                                info: bi,\n                            }",
            why: "swap ty and body in retained ExprNode::ForallE",
        },
        Mutant {
            id: "m23",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                let bname = NameId(self.o_name(&mut o, \"name\", true)?);",
            new: "                let _ = self.o_name(&mut o, \"name\", true)?;\n                let bname = NameId::ANONYMOUS;",
            why: "drop binder name to NameId::ANONYMOUS on lam/forallE/letE",
        },
        Mutant {
            id: "m24",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                        value: ExprId(n.children[1]),\n                        body: ExprId(n.children[2]),",
            new: "                        value: ExprId(n.children[2]),\n                        body: ExprId(n.children[1]),",
            why: "swap value and body in retained ExprNode::LetE",
        },
        Mutant {
            id: "m25",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                self.retain.as_ref().map(|_| ExprNode::BVar(i))",
            new: "                let _ = i;\n                self.retain.as_ref().map(|_| ExprNode::BVar(0))",
            why: "hardcode retained ExprNode::BVar index to 0",
        },
        Mutant {
            id: "m26",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                        num_params,\n                        num_indices,\n                        num_motives,\n                        num_minors,",
            new: "                        num_params: num_indices,\n                        num_indices: num_params,\n                        num_motives,\n                        num_minors,",
            why: "swap num_params and num_indices in retained InductiveRec",
        },
        Mutant {
            id: "m27",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                        num_motives,\n                        num_minors,\n                        rules: retained_rules,",
            new: "                        num_motives: num_minors,\n                        num_minors: num_motives,\n                        rules: retained_rules,",
            why: "swap num_motives and num_minors in retained InductiveRec",
        },
        Mutant {
            id: "m28",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                        nfields,\n                        rhs: ExprId(rhs),",
            new: "                        nfields: { let _ = nfields; 0 },\n                        rhs: ExprId(rhs),",
            why: "hardcode retained RecursorRule.nfields to 0",
        },
        Mutant {
            id: "m29",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                        cidx,\n                        num_params,\n                        num_fields,",
            new: "                        cidx: { let _ = cidx; 0 },\n                        num_params,\n                        num_fields,",
            why: "hardcode retained InductiveCtor.cidx to 0",
        },
        Mutant {
            id: "m30",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                        is_rec,\n                        is_reflexive,",
            new: "                        is_rec: is_reflexive,\n                        is_reflexive: is_rec,",
            why: "swap is_rec and is_reflexive in retained InductiveType",
        },
        Mutant {
            id: "m31",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "        if let (Some(rb), Some(dk)) = (self.retain.as_mut(), decl_kind) {\n            rb.push_decl(\n                DeclRecord {\n                    name: NameId(cid),\n                    level_params,",
            new: "        if let (Some(rb), Some(dk)) = (self.retain.as_mut(), decl_kind) {\n            let _ = level_params;\n            rb.push_decl(\n                DeclRecord {\n                    name: NameId(cid),\n                    level_params: Vec::new(),",
            why: "drop level_params on retained simple declarations (thm/def/quot/axiom/opaque)",
        },
        Mutant {
            id: "m32",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "            if retain {\n                block_ctors.push(NameId(cid));\n                staged_decls.push(DeclRecord {\n                    name: NameId(cid),\n                    level_params,",
            new: "            if retain {\n                let _ = level_params;\n                block_ctors.push(NameId(cid));\n                staged_decls.push(DeclRecord {\n                    name: NameId(cid),\n                    level_params: Vec::new(),",
            why: "drop level_params on retained InductiveCtor declarations",
        },
        Mutant {
            id: "m33",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                let all = if self.retain.is_some() {\n                    raw_all.into_iter().map(NameId).collect()\n                } else {\n                    Vec::new()\n                };",
            new: "                let _ = raw_all;\n                let all = Vec::new();",
            why: "drop all list on retained def/opaque/thm declarations",
        },
        Mutant {
            id: "m34",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                recs: block_recs,",
            new: "                recs: { let _ = block_recs; Vec::new() },",
            why: "drop recs list on retained InductiveBlock",
        },
        Mutant {
            id: "m35",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                    if kind == \"max\" {\n                        LevelNode::Max(a, b)\n                    } else {\n                        LevelNode::Imax(a, b)\n                    }",
            new: "                    if kind == \"max\" {\n                        LevelNode::Imax(a, b)\n                    } else {\n                        LevelNode::Max(a, b)\n                    }",
            why: "swap LevelNode::Max and LevelNode::Imax",
        },
        Mutant {
            id: "m36",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                        LevelNode::Max(a, b)",
            new: "                        LevelNode::Max(b, a)",
            why: "swap the two arguments of retained LevelNode::Max",
        },
        Mutant {
            id: "m37",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                    \"lift\" => QuotKind::Lift,\n                    \"ind\" => QuotKind::Ind,",
            new: "                    \"lift\" => QuotKind::Ind,\n                    \"ind\" => QuotKind::Lift,",
            why: "swap QuotKind::Lift and QuotKind::Ind",
        },
        Mutant {
            id: "m38",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                        \"strictImplicit\" => BinderInfo::StrictImplicit,",
            new: "                        \"strictImplicit\" => BinderInfo::Default,",
            why: "corrupt retained strictImplicit BinderInfo to Default",
        },
        Mutant {
            id: "m39",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                        \"instImplicit\" => BinderInfo::InstImplicit,",
            new: "                        \"instImplicit\" => BinderInfo::Default,",
            why: "corrupt retained instImplicit BinderInfo to Default",
        },
        Mutant {
            id: "m40",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "                            ReducibilityHints::Regular(self.bad(u32::try_from(n).ok())?)",
            new: "                            let _ = self.bad(u32::try_from(n).ok())?;\n                            ReducibilityHints::Regular(0)",
            why: "hardcode retained ReducibilityHints::Regular depth to 0",
        },
        Mutant {
            id: "m41",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "            FsErrorKind::SymlinkRejected => ExportLoadErrorKind::SymlinkRejected,",
            new: "            FsErrorKind::SymlinkRejected => ExportLoadErrorKind::IoError,",
            why: "mis-map FsErrorKind::SymlinkRejected to ExportLoadErrorKind::IoError",
        },
        Mutant {
            id: "m42",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "        (None, None) => Ok(None),",
            new: "        (None, None) => Err(ExportLoadError::new(ExportLoadErrorKind::ManifestInconsistent, \"forced\")),",
            why: "fail instead of returning Ok(None) when statement export is absent",
        },
        Mutant {
            id: "m43",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "            if retain {\n                block_recs.push(NameId(cid));\n                staged_decls.push(DeclRecord {\n                    name: NameId(cid),\n                    level_params,",
            new: "            if retain {\n                let _ = level_params;\n                block_recs.push(NameId(cid));\n                staged_decls.push(DeclRecord {\n                    name: NameId(cid),\n                    level_params: Vec::new(),",
            why: "drop level_params on retained InductiveRec declarations",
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
            Suite::CheckBodyFuzzProfile => (
                crates_target,
                &[
                    "test",
                    "--manifest-path",
                    "crates/Cargo.toml",
                    "-p",
                    "krino-check",
                    "--locked",
                    "--offline",
                    "--test",
                    "body_seal_fuzz",
                    "profile_single_line_json_memory_bound",
                    "--",
                    "--exact",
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
            Suite::ExportWorkerBin => (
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
                    "--bin",
                    "krino-export-worker",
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
            std::env::temp_dir().join(format!("krino-retention-mut-probe-{}", std::process::id()));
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
            ("check_body_fuzz_profile", Suite::CheckBodyFuzzProfile),
            ("export_runner_lib", Suite::ExportRunnerLib),
            ("export_worker_bin", Suite::ExportWorkerBin),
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
            "\nRETENTION_MUTATION_PROBE_REPORT_START\n{summary}\n{}\nRETENTION_MUTATION_PROBE_REPORT_END\n",
            lines.join("\n")
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn run_export_retention_single_point_mutations() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    linux_probe::run_all();
}
