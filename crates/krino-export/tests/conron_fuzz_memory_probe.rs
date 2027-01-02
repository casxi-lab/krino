#![forbid(unsafe_code)]

//! Temporary hosted telemetry and single-point mutation probe (do not merge).
//!
//! Phase 1 runs each memory-telemetry and 29-sample cross-check test in an
//! isolated single-test child process (`--exact --test-threads=1 --nocapture`)
//! to capture exact per-process Linux `VmHWM` peaks and `con-ron` timings.
//!
//! Phase 2 verifies 32 single-point mutations across `krino-check`
//! (`analyze.rs`, `compare.rs`, `render.rs`) against the fuzz, property,
//! Unicode, complexity, and unit regression suites.

#[cfg(target_os = "linux")]
mod linux_probe {
    use std::fs;
    use std::io::Write;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::time::Instant;

    #[derive(Clone, Copy)]
    pub(super) enum Suite {
        UnicodeOnly,
        FuzzPropOnly,
        CompareAll,
        AnalyzeAll,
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
        // =====================================================================
        // Group A: Recent core fixes and exhaustive Unicode outer boundaries
        // =====================================================================
        Mutant {
            id: "m01_epoch_wrap_no_clear",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::CompareAll,
            old: "        if self.cur_epoch == 0 {\n            self.epoch.fill(0);\n            self.cur_epoch = 1;\n        }",
            new: "        if self.cur_epoch == 0 {\n            self.cur_epoch = 1;\n        }",
            why: "skip clearing epoch array on u32 wraparound in EpochUnionFind::reset",
        },
        Mutant {
            id: "m02_exact_count_zero_suffix",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::CompareAll,
            old: "        } else if exact_count {\n            let _ = write!(self.buf, \"\\u{2026}[{} more characters]\", self.omitted);",
            new: "        } else if exact_count && self.omitted > 0 {\n            let _ = write!(self.buf, \"\\u{2026}[{} more characters]\", self.omitted);",
            why: "drop exact [0 more characters] suffix when only closing guillemet overflows cap",
        },
        Mutant {
            id: "m03_compare_load_error_raw",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::CompareAll,
            old: "fn format_load_error(side: Option<&str>, err: ExportLoadError) -> CompareError {\n    let bounded = render::truncate_diagnostic_text(err.message(), render::MAX_RENDERED_NAME_CHARS);\n    let msg = match side {\n        Some(s) => format!(\"{s}: {}\", bounded.as_str()),\n        None => bounded.as_str().to_owned(),\n    };\n    CompareError::bare(CompareErrorKind::ExportLoad(err.kind()), msg)\n}",
            new: "fn format_load_error(side: Option<&str>, err: ExportLoadError) -> CompareError {\n    let msg = match side {\n        Some(s) => format!(\"{s}: {}\", err.message()),\n        None => err.message().to_owned(),\n    };\n    CompareError::bare(CompareErrorKind::ExportLoad(err.kind()), msg)\n}",
            why: "bypass truncate_diagnostic_text in compare format_load_error",
        },
        Mutant {
            id: "m04_compare_load_side_drop",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::CompareAll,
            old: "fn compare_load_error(side: &str, err: ExportLoadError) -> CompareError {\n    format_load_error(Some(side), err)\n}",
            new: "fn compare_load_error(_side: &str, err: ExportLoadError) -> CompareError {\n    format_load_error(None, err)\n}",
            why: "drop side label in compare_load_error",
        },
        Mutant {
            id: "m05_closure_side_label_drop",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::CompareAll,
            old: "    let miss = |l| {\n        CompareError::bare(\n            E::UndeclaredConstant,\n            format!(\"{side}: missing implicit {l}\"),\n        )\n    };",
            new: "    let _ = side;\n    let miss = |l| {\n        CompareError::bare(\n            E::UndeclaredConstant,\n            format!(\"missing implicit {l}\"),\n        )\n    };",
            why: "drop side prefix on missing implicit literal error in collect_statement_closure",
        },
        Mutant {
            id: "m06_analyze_load_error_raw",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::AnalyzeAll,
            old: "impl From<ExportLoadError> for AnalysisError {\n    fn from(err: ExportLoadError) -> Self {\n        let bounded = crate::render::truncate_diagnostic_text(\n            err.message(),\n            crate::render::MAX_RENDERED_NAME_CHARS,\n        );\n        Self::new(AnalysisErrorKind::ExportLoad(err.kind()), bounded.as_str())\n    }\n}",
            new: "impl From<ExportLoadError> for AnalysisError {\n    fn from(err: ExportLoadError) -> Self {\n        Self::new(AnalysisErrorKind::ExportLoad(err.kind()), err.message())\n    }\n}",
            why: "bypass truncate_diagnostic_text in AnalysisError::from(ExportLoadError)",
        },
        Mutant {
            id: "m07_unicode_greek_lower_lo",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::UnicodeOnly,
            old: "    matches!(v, 0x03B1..=0x03C9 if v != 0x03BB)",
            new: "    matches!(v, 0x03B0..=0x03C9 if v != 0x03BB)",
            why: "widen Greek lower range to U+03B0",
        },
        Mutant {
            id: "m08_unicode_greek_upper_hi",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::UnicodeOnly,
            old: "        || matches!(v, 0x0391..=0x03A9 if v != 0x03A0 && v != 0x03A3)",
            new: "        || matches!(v, 0x0391..=0x03AA if v != 0x03A0 && v != 0x03A3)",
            why: "widen Greek upper range to U+03AA",
        },
        Mutant {
            id: "m09_unicode_greek_ext_hi",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::UnicodeOnly,
            old: "            0x03CA..=0x03FB",
            new: "            0x03CA..=0x03FC",
            why: "widen Greek extended range to U+03FC",
        },
        Mutant {
            id: "m10_unicode_polytonic_hi",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::UnicodeOnly,
            old: "                | 0x1F00..=0x1FFE",
            new: "                | 0x1F00..=0x1FFF",
            why: "widen Greek polytonic range to U+1FFF",
        },
        Mutant {
            id: "m11_unicode_letterlike_hi",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::UnicodeOnly,
            old: "                | 0x2100..=0x214F",
            new: "                | 0x2100..=0x2150",
            why: "widen letter-like symbols range to U+2150",
        },
        Mutant {
            id: "m12_unicode_math_lo",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::UnicodeOnly,
            old: "                | 0x1D49C..=0x1D59F",
            new: "                | 0x1D49B..=0x1D59F",
            why: "widen math script/fraktur range to U+1D49B",
        },
        Mutant {
            id: "m13_unicode_latin_ext_hi",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::UnicodeOnly,
            old: "                | 0x0100..=0x017F",
            new: "                | 0x0100..=0x0180",
            why: "widen Latin Extended-A range to U+0180",
        },
        Mutant {
            id: "m14_unicode_latin1_lo",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::UnicodeOnly,
            old: "        || matches!(v, 0x00C0..=0x00FF if v != 0x00D7 && v != 0x00F7)",
            new: "        || matches!(v, 0x00BF..=0x00FF if v != 0x00D7 && v != 0x00F7)",
            why: "widen Latin-1 letter range to U+00BF",
        },
        Mutant {
            id: "m15_unicode_sub_2090_hi",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::UnicodeOnly,
            old: "    matches!(v, 0x2080..=0x2089 | 0x2090..=0x209C | 0x1D62..=0x1D6A | 0x2C7C)",
            new: "    matches!(v, 0x2080..=0x2089 | 0x2090..=0x209D | 0x1D62..=0x1D6A | 0x2C7C)",
            why: "widen subscript Latin range to U+209D",
        },
        Mutant {
            id: "m16_unicode_sub_1d62_hi",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::UnicodeOnly,
            old: "    matches!(v, 0x2080..=0x2089 | 0x2090..=0x209C | 0x1D62..=0x1D6A | 0x2C7C)",
            new: "    matches!(v, 0x2080..=0x2089 | 0x2090..=0x209C | 0x1D62..=0x1D6B | 0x2C7C)",
            why: "widen phonetic subscript range to U+1D6B",
        },
        // =====================================================================
        // Group B: Display-unsafe character set drops
        // =====================================================================
        Mutant {
            id: "m17_unsafe_drop_bidi_2028",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::UnicodeOnly,
            old: "            | 0x2028..=0x202F | 0x205F..=0x2064 | 0x2066..=0x206F | 0x3000 | 0xFEFF",
            new: "            | 0x205F..=0x2064 | 0x2066..=0x206F | 0x3000 | 0xFEFF",
            why: "drop U+2028..=U+202F Bidi override range from is_display_unsafe_char",
        },
        Mutant {
            id: "m18_unsafe_drop_bidi_2066",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::UnicodeOnly,
            old: "            | 0x2028..=0x202F | 0x205F..=0x2064 | 0x2066..=0x206F | 0x3000 | 0xFEFF",
            new: "            | 0x2028..=0x202F | 0x205F..=0x2064 | 0x3000 | 0xFEFF",
            why: "drop U+2066..=U+206F Bidi isolate range from is_display_unsafe_char",
        },
        Mutant {
            id: "m19_unsafe_drop_tags_e0020",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::UnicodeOnly,
            old: "            | 0x1D173..=0x1D17A | 0xE0001 | 0xE0020..=0xE007F",
            new: "            | 0x1D173..=0x1D17A | 0xE0001",
            why: "drop U+E0020..=U+E007F tag characters from is_display_unsafe_char",
        },
        // =====================================================================
        // Group C: Wrong-error-kind mutations (verify exact kind assertions)
        // =====================================================================
        Mutant {
            id: "m20_wrong_kind_def_val_as_hints",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::FuzzPropOnly,
            old: "                if !self.exprs_equal(ProofExprId(*pv), StmtExprId(*sv), &p_lp, &s_lp) {\n                    return err(E::DefValueMismatch, \"shared def value differs\");\n                }",
            new: "                if !self.exprs_equal(ProofExprId(*pv), StmtExprId(*sv), &p_lp, &s_lp) {\n                    return err(E::DefHintsMismatch, \"shared def value differs\");\n                }",
            why: "return DefHintsMismatch instead of DefValueMismatch on differing def value",
        },
        Mutant {
            id: "m21_wrong_kind_target_lp_as_ty",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::FuzzPropOnly,
            old: "        if p_decl.level_params().len() != s_decl.level_params().len() {\n            return err(\n                E::TargetLevelParamsMismatch,\n                \"target level parameter count differs\",\n            );\n        }",
            new: "        if p_decl.level_params().len() != s_decl.level_params().len() {\n            return err(\n                E::TargetTypeMismatch,\n                \"target level parameter count differs\",\n            );\n        }",
            why: "return TargetTypeMismatch instead of TargetLevelParamsMismatch",
        },
        // =====================================================================
        // Group D: Fuzz, property, complexity, and analysis semantic mutations
        // =====================================================================
        Mutant {
            id: "m22_fuzz_stmt_not_hole_bypass",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::FuzzPropOnly,
            old: "        if !self.stmt_has_sorry[stmt_val.raw() as usize] {\n            return err(\n                E::StatementNotAHole,\n                \"statement theorem lacks direct Const(sorryAx)\",\n            );\n        }",
            new: "        let _ = stmt_val;",
            why: "skip StatementNotAHole check on statement theorem body",
        },
        Mutant {
            id: "m23_fuzz_def_val_drop",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::FuzzPropOnly,
            old: "                if !self.exprs_equal(ProofExprId(*pv), StmtExprId(*sv), &p_lp, &s_lp) {\n                    return err(E::DefValueMismatch, \"shared def value differs\");\n                }",
            new: "                let _ = (pv, sv);",
            why: "skip shared def value equality check",
        },
        Mutant {
            id: "m24_fuzz_def_hints_drop",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::FuzzPropOnly,
            old: "                if ph != sh {\n                    return err(E::DefHintsMismatch, \"shared def hints differ\");\n                }",
            new: "                let _ = (ph, sh);",
            why: "skip shared def reducibility hints equality check",
        },
        Mutant {
            id: "m25_fuzz_opaque_val_drop",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::FuzzPropOnly,
            old: "            (DeclKind::Opaque { value: pv, .. }, DeclKind::Opaque { value: sv, .. })\n                if !self.exprs_equal(ProofExprId(*pv), StmtExprId(*sv), &p_lp, &s_lp) =>\n            {\n                return err(E::OpaqueValueMismatch, \"shared opaque value differs\");\n            }",
            new: "            (DeclKind::Opaque { .. }, DeclKind::Opaque { .. }) => {}",
            why: "skip shared opaque value equality check",
        },
        Mutant {
            id: "m26_fuzz_quot_kind_drop",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::FuzzPropOnly,
            old: "            (DeclKind::Quot { kind: pk }, DeclKind::Quot { kind: sk }) if pk != sk => {\n                return err(E::QuotKindMismatch, \"shared quot kind differs\");\n            }",
            new: "            (DeclKind::Quot { .. }, DeclKind::Quot { .. }) => {}",
            why: "skip shared quot kind equality check",
        },
        Mutant {
            id: "m27_prop_const_name_ignore",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::FuzzPropOnly,
            old: "                    if self.joint.proof(ProofNameId(na)) != self.joint.stmt(StmtNameId(nb))\n                        || lsa.len() != lsb.len()",
            new: "                    let _ = (na, nb);\n                    if lsa.len() != lsb.len()",
            why: "ignore constant name equality in exprs_equal",
        },
        Mutant {
            id: "m28_prop_level_param_pos_ignore",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::FuzzPropOnly,
            old: "                (LevelNode::Param(pa), LevelNode::Param(pb)) if matches!((p_lp.get(&pa), s_lp.get(&pb)), (Some(a), Some(b)) if a == b) =>",
            new: "                (LevelNode::Param(pa), LevelNode::Param(pb)) if p_lp.contains_key(&pa) && s_lp.contains_key(&pb) =>",
            why: "ignore positional order of universe level parameters in levels_equal",
        },
        Mutant {
            id: "m29_prop_ind_rec_rhs_drop",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::FuzzPropOnly,
            old: "                            && x.nfields() == y.nfields()\n                            && self.exprs_equal(\n                                ProofExprId(x.rhs()),\n                                StmtExprId(y.rhs()),\n                                p_lp,\n                                s_lp,\n                            )",
            new: "                            && x.nfields() == y.nfields()",
            why: "skip recursor rule rhs equality in inductive_equal",
        },
        Mutant {
            id: "m30_complexity_verified_shared_drop",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::CompareAll,
            old: "            if !self.verified_shared[jid.0 as usize] {\n                self.compare_shared_decl(p, s)?;\n                self.verified_shared[jid.0 as usize] = true;\n            }",
            new: "            if !self.verified_shared[jid.0 as usize] {\n                self.compare_shared_decl(p, s)?;\n            }",
            why: "never cache verified shared constants across parametric targets",
        },
        Mutant {
            id: "m31_analyze_skip_lp_validation",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::FuzzPropOnly,
            old: "            if !self.validated_decls[decl_idx] {\n                canon::validate_decl_level_params(export, decl, &self.lp_mask)\n                    .map_err(|e| from_canon_error(export, e))?;\n                self.validated_decls[decl_idx] = true;\n            }",
            new: "            self.validated_decls[decl_idx] = true;",
            why: "skip level-parameter validation in analyze_single_target",
        },
        Mutant {
            id: "m32_analyze_wrong_kind_dup_lp",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::FuzzPropOnly,
            old: "        CanonError::DuplicateLevelParam { decl, param } => AnalysisError::new(\n            AnalysisErrorKind::DuplicateLevelParam,",
            new: "        CanonError::DuplicateLevelParam { decl, param } => AnalysisError::new(\n            AnalysisErrorKind::UndeclaredLevelParam,",
            why: "return UndeclaredLevelParam instead of DuplicateLevelParam in analyze",
        },
    ];

    enum Verdict {
        Killed,
        Survived,
        Timeout,
        NotBuilt,
        Error,
        NotRun,
    }

    impl Verdict {
        fn as_str(&self) -> &'static str {
            match self {
                Self::Killed => "KILLED",
                Self::Survived => "SURVIVED",
                Self::Timeout => "TIMEOUT",
                Self::NotBuilt => "NOT_BUILT",
                Self::Error => "ERROR",
                Self::NotRun => "NOT_RUN",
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
            if line.starts_with("ISOLATED_MEM ")
                || line.starts_with("SYNTH_MEM ")
                || line.starts_with("XCHECK_MEM ")
                || line.starts_with("XCHECK_ROW ")
            {
                collected.push(line.to_owned());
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

    const UNICODE_ONLY_ARGS: &[&str] = &[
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
        "exhaustive_unicode_render_tables_and_randomized_adversarial_safety",
    ];
    const FUZZ_ONLY_ARGS: &[&str] = &[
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
        "fixed_seed_fuzz_hits_every_reachable_analysis_compare_and_render_error",
    ];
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
    const COMPARE_INT_ARGS: &[&str] = &[
        "test",
        "--manifest-path",
        "crates/Cargo.toml",
        "-p",
        "krino-check",
        "--locked",
        "--offline",
        "--no-fail-fast",
        "--test",
        "statement_compare",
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
    const ANALYZE_LIB_ARGS: &[&str] = &[
        "test",
        "--manifest-path",
        "crates/Cargo.toml",
        "-p",
        "krino-check",
        "--locked",
        "--offline",
        "--no-fail-fast",
        "--lib",
        "analyze::tests",
    ];

    fn run_suite(work: &Path, crates_target: &Path, suite: Suite) -> (Verdict, String) {
        match suite {
            Suite::UnicodeOnly => run_cargo(work, crates_target, UNICODE_ONLY_ARGS, 30),
            Suite::FuzzPropOnly => {
                let (v, d) = run_cargo(work, crates_target, FUZZ_ONLY_ARGS, 45);
                if matches!(v, Verdict::Survived) {
                    run_cargo(work, crates_target, PROP_ONLY_ARGS, 45)
                } else {
                    (v, d)
                }
            }
            Suite::CompareAll => {
                let (v, d) = run_cargo(work, crates_target, COMPARE_LIB_ARGS, 30);
                if matches!(v, Verdict::Survived) {
                    run_cargo(work, crates_target, COMPARE_INT_ARGS, 30)
                } else {
                    (v, d)
                }
            }
            Suite::AnalyzeAll => run_cargo(work, crates_target, ANALYZE_LIB_ARGS, 30),
        }
    }

    pub(super) fn run_all() {
        let root = repo_root();
        let work = std::env::temp_dir().join(format!(
            "krino-conron-fuzz-mem-probe-{}",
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
        let crates_target = work.join("probe-target-crates");

        // =====================================================================
        // Phase 1: Isolated 1-case-per-process memory telemetry + 29-row dump
        // =====================================================================
        let mut telemetry_lines = Vec::new();
        let telemetry_jobs: &[(&str, &[&str])] = &[
            (
                "isolated_quotient_dual_mem",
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
                    "measure_quotient_dual_memory",
                    "--test-threads=1",
                    "--nocapture",
                ],
            ),
            (
                "isolated_sig_with_proof_mem",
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
                    "measure_sig_with_proof_memory",
                    "--test-threads=1",
                    "--nocapture",
                ],
            ),
            (
                "isolated_synthetic_dual_mem",
                &[
                    "test",
                    "--manifest-path",
                    "crates/Cargo.toml",
                    "-p",
                    "krino-check",
                    "--locked",
                    "--offline",
                    "--test",
                    "analysis_compare_fuzz_prop",
                    "--",
                    "--exact",
                    "synthetic_large_dual_export_memory_matches_analytical_model",
                    "--test-threads=1",
                    "--nocapture",
                ],
            ),
            (
                "xcheck_all_29_rows",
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
            ),
        ];
        for &(label, args) in telemetry_jobs {
            telemetry_lines.extend(run_telemetry_cmd(&work, &crates_target, label, args));
        }

        // =====================================================================
        // Phase 2: 32 single-point mutations (capped at 6 minutes total)
        // =====================================================================
        for (label, args) in [
            ("unicode_only", UNICODE_ONLY_ARGS),
            ("fuzz_only", FUZZ_ONLY_ARGS),
            ("prop_only", PROP_ONLY_ARGS),
            ("compare_int", COMPARE_INT_ARGS),
            ("compare_lib", COMPARE_LIB_ARGS),
            ("analyze_lib", ANALYZE_LIB_ARGS),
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

        const PHASE2_BUDGET_SECS: u64 = 360;
        let mut killed = 0usize;
        let mut survived = 0usize;
        let mut timed_out = 0usize;
        let mut not_built = 0usize;
        let mut errored = 0usize;
        let mut not_run = 0usize;
        let mut mut_lines = Vec::new();
        let started_all = Instant::now();

        for mutant in MUTANTS {
            if started_all.elapsed().as_secs() >= PHASE2_BUDGET_SECS {
                not_run += 1;
                let line = format!(
                    "{}\t{}\t0.0s\t{}\t{}\tbudget-360s-reached",
                    mutant.id,
                    Verdict::NotRun.as_str(),
                    mutant.file,
                    mutant.why,
                );
                let _ = writeln!(std::io::stderr(), "{line}");
                mut_lines.push(line);
                continue;
            }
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
                Verdict::NotRun => not_run += 1,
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
            "TOTAL={} KILLED={} SURVIVED={} TIMEOUT={} NOT_BUILT={} ERROR={} NOT_RUN={} ELAPSED={:.1}s",
            MUTANTS.len(),
            killed,
            survived,
            timed_out,
            not_built,
            errored,
            not_run,
            started_all.elapsed().as_secs_f32()
        );
        let _ = writeln!(std::io::stderr(), "{summary}");
        panic!(
            "\nCONRON_FUZZ_MEMORY_PROBE_REPORT_START\n{}\n--- MUTATIONS ---\n{summary}\n{}\nCONRON_FUZZ_MEMORY_PROBE_REPORT_END\n",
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
