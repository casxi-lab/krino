#![forbid(unsafe_code)]

//! Temporary hosted Round 2 incremental single-point mutation probe (do not
//! merge) verifying all 10 non-equivalent Round 1 survivors plus 29 new/modified
//! Round 2 code paths in `krino-check` (`compare.rs` and `render.rs`).

#[cfg(target_os = "linux")]
mod linux_probe {
    use std::fs;
    use std::io::Write;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::time::Instant;

    #[derive(Clone, Copy)]
    pub(super) enum Suite {
        Compare,
        CompareLib,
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
        // 10 Round 1 non-equivalent survivors (re-verified for 100% kill)
        // =====================================================================
        Mutant {
            id: "r1_c10_levels_succ_drop",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "                (LevelNode::Succ(a), LevelNode::Succ(b)) => {\n                    stack.push((ProofLevelId(a), StmtLevelId(b)))\n                }",
            new: "                (LevelNode::Succ(_), LevelNode::Succ(_)) => {}",
            why: "stop recursing inside LevelNode::Succ",
        },
        Mutant {
            id: "r1_c11_levels_max_drop_second",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "                    stack.extend([\n                        (ProofLevelId(a2), StmtLevelId(b2)),\n                        (ProofLevelId(a1), StmtLevelId(b1)),\n                    ]);",
            new: "                    let _ = (a2, b2);\n                    stack.push((ProofLevelId(a1), StmtLevelId(b1)));",
            why: "drop second operand in LevelNode::Max/Imax comparison",
        },
        Mutant {
            id: "r1_c15_exprs_bvar_ignore_idx",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "                (ExprNode::BVar(a), ExprNode::BVar(b)) if a == b => {}",
            new: "                (ExprNode::BVar(_), ExprNode::BVar(_)) => {}",
            why: "ignore de Bruijn index in ExprNode::BVar",
        },
        Mutant {
            id: "r1_c20_exprs_proj_ignore_idx",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "                ) if ia == ib\n                    && self.joint.proof(ProofNameId(na)) == self.joint.stmt(StmtNameId(nb)) =>",
            new: "                ) if self.joint.proof(ProofNameId(na)) == self.joint.stmt(StmtNameId(nb)) =>",
            why: "ignore field index ia == ib in ExprNode::Proj",
        },
        Mutant {
            id: "r1_d15_closure_def_val",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "            DeclKind::Def { value, .. } | DeclKind::Opaque { value, .. } => stack.push(*value),",
            new: "            DeclKind::Def { .. } => {}\n            DeclKind::Opaque { value, .. } => stack.push(*value),",
            why: "drop Def.value traversal in collect_statement_closure",
        },
        Mutant {
            id: "r1_d18_closure_push_block",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "            DeclKind::InductiveType {\n                block, all, ctors, ..\n            } => {\n                walk.push_block(export, *block);",
            new: "            DeclKind::InductiveType {\n                block: _, all, ctors, ..\n            } => {",
            why: "drop walk.push_block on InductiveType in collect_statement_closure",
        },
        Mutant {
            id: "r1_e02_drop_only_proof_val",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "        for &(_, p) in &only_proof {\n            self.val_p(p)?;\n        }",
            new: "        for &(_, _p) in &only_proof {}",
            why: "skip level-param validation of only_proof closure declarations",
        },
        Mutant {
            id: "r1_e03_drop_only_stmt_val",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "        for &(_, s) in &only_stmt {\n            self.val_s(s)?;\n        }",
            new: "        for &(_, _s) in &only_stmt {}",
            why: "skip level-param validation of only_stmt closure declarations",
        },
        Mutant {
            id: "r1_f02_early_push_binder_scope",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            old: "                    stack.extend([\n                        Step::Str(\")\".into()),\n                        Step::Pop,\n                        Step::Expr(body),\n                        Step::Push(tag),\n                        Step::Str(sep.into()),\n                        Step::Expr(ty),\n                    ]);",
            new: "                    stack.extend([\n                        Step::Str(\")\".into()),\n                        Step::Pop,\n                        Step::Expr(body),\n                        Step::Str(sep.into()),\n                        Step::Expr(ty),\n                        Step::Push(tag),\n                    ]);",
            why: "push binder tag before rendering binder type",
        },
        Mutant {
            id: "r1_g05a_verified_shared_no_store",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "            if !self.verified_shared[jid.0 as usize] {\n                self.compare_shared_decl(p, s)?;\n                self.verified_shared[jid.0 as usize] = true;\n            }",
            new: "            if !self.verified_shared[jid.0 as usize] {\n                self.compare_shared_decl(p, s)?;\n            }",
            why: "never mark verified_shared after checking shared constant",
        },
        // =====================================================================
        // 29 Round 2 new/modified code paths
        // =====================================================================
        Mutant {
            id: "r2_target_reset_param_memo",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "        self.reset_param_memo();\n        if !self.exprs_equal(\n            ProofExprId(p_decl.ty()),\n            StmtExprId(s_decl.ty()),\n            &p_lp,\n            &s_lp,\n        ) {\n            return err(E::TargetTypeMismatch, \"target theorem type differs\");\n        }",
            new: "        if !self.exprs_equal(\n            ProofExprId(p_decl.ty()),\n            StmtExprId(s_decl.ty()),\n            &p_lp,\n            &s_lp,\n        ) {\n            return err(E::TargetTypeMismatch, \"target theorem type differs\");\n        }",
            why: "drop reset_param_memo between targets in compare_target",
        },
        Mutant {
            id: "r2_inductive_names_eq",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "    fn names_eq(&self, a: &[NameId], b: &[NameId]) -> bool {\n        a.len() == b.len()\n            && a.iter()\n                .zip(b)\n                .all(|(&p, &s)| self.joint.proof(ProofNameId(p)) == self.joint.stmt(StmtNameId(s)))\n    }",
            new: "    fn names_eq(&self, _a: &[NameId], _b: &[NameId]) -> bool {\n        true\n    }",
            why: "always return true from inductive names_eq",
        },
        Mutant {
            id: "r2_inductive_blocks_eq",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::CompareLib,
            old: "    fn blocks_eq(&self, pb: BlockId, sb: BlockId) -> bool {\n        let (p, s) = (\n            self.proof.inductive_block(pb),\n            self.stmt.inductive_block(sb),\n        );\n        self.names_eq(p.types(), s.types())\n            && self.names_eq(p.ctors(), s.ctors())\n            && self.names_eq(p.recs(), s.recs())\n    }",
            new: "    fn blocks_eq(&self, _pb: BlockId, _sb: BlockId) -> bool {\n        true\n    }",
            why: "always return true from inductive blocks_eq",
        },
        Mutant {
            id: "r2_render_dotted_num",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "            if crate::json::is_nat_decimal(seg)\n                && let Ok(n) = seg.parse::<u64>()\n            {\n                NameComponent::Num(n)\n            } else {\n                NameComponent::Str(seg)\n            }",
            new: "            NameComponent::Str(seg)",
            why: "render decimal segments in dotted targets as Str instead of Num",
        },
        Mutant {
            id: "r2_id_letter_like_lambda",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            old: "    matches!(v, 0x03B1..=0x03C9 if v != 0x03BB)",
            new: "    matches!(v, 0x03B1..=0x03C9)",
            why: "allow U+03BB lambda as bare identifier character",
        },
        Mutant {
            id: "r2_id_letter_like_pi_sigma",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            old: "        || matches!(v, 0x0391..=0x03A9 if v != 0x03A0 && v != 0x03A3)",
            new: "        || matches!(v, 0x0391..=0x03A9)",
            why: "allow U+03A0/U+03A3 Pi/Sigma as bare identifier characters",
        },
        Mutant {
            id: "r2_id_letter_like_mul_div",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            old: "        || matches!(v, 0x00C0..=0x00FF if v != 0x00D7 && v != 0x00F7)",
            new: "        || matches!(v, 0x00C0..=0x00FF)",
            why: "allow U+00D7/U+00F7 multiply/divide as bare identifier characters",
        },
        Mutant {
            id: "r2_id_letter_like_drop_math",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            old: "                | 0x2100..=0x214F\n                | 0x1D49C..=0x1D59F",
            new: "                | 0x1D49C..=0x1D59F",
            why: "drop 0x2100..=0x214F letter-like range",
        },
        Mutant {
            id: "r2_id_subscript_drop",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            old: "    matches!(v, 0x2080..=0x2089 | 0x2090..=0x209C | 0x1D62..=0x1D6A | 0x2C7C)",
            new: "    matches!(v, 0x2090..=0x209C | 0x1D62..=0x1D6A | 0x2C7C)",
            why: "drop 0x2080..=0x2089 subscript digits from is_display_subscript_alnum",
        },
        Mutant {
            id: "r2_id_first_allow_sub",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            old: "fn is_display_id_first(ch: char) -> bool {\n    ch.is_ascii_alphabetic() || ch == '_' || is_display_letter_like(ch as u32)\n}",
            new: "fn is_display_id_first(ch: char) -> bool {\n    ch.is_ascii_alphabetic()\n        || ch == '_'\n        || is_display_letter_like(ch as u32)\n        || is_display_subscript_alnum(ch as u32)\n}",
            why: "wrongly allow subscript digits as first char in is_display_id_first",
        },
        Mutant {
            id: "r2_id_rest_drop_qmark_bang",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            old: "        || matches!(ch, '_' | '\\'' | '!' | '?')",
            new: "        || matches!(ch, '_' | '\\'')",
            why: "drop '!' and '?' from is_display_id_rest",
        },
        Mutant {
            id: "r2_escape_lowercase_hex",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            old: "        } else if ch == close || is_display_unsafe_char(ch) {\n            w.push_piece(&format!(\"\\\\u{{{:04X}}}\", ch as u32), 1);",
            new: "        } else if ch == close || is_display_unsafe_char(ch) {\n            w.push_piece(&format!(\"\\\\u{{{:04x}}}\", ch as u32), 1);",
            why: "emit lowercase hex instead of uppercase \\u{XXXX}",
        },
        Mutant {
            id: "r2_atomic_trunc_drop_full",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            old: "        if self.full || self.written.saturating_add(n) > self.cap {\n            self.full = true;\n            self.omitted = self.omitted.saturating_add(raw);",
            new: "        if self.written.saturating_add(n) > self.cap {\n            self.full = true;\n            self.omitted = self.omitted.saturating_add(raw);",
            why: "allow shorter trailing chars to write after cap was already exceeded",
        },
        Mutant {
            id: "r2_check_combined_u32_name",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::CompareLib,
            old: "    let _ = check(p_names, s_names, \"name\")?;",
            new: "    let _ = (p_names, s_names);",
            why: "skip name count u32 overflow check in check_combined_u32_tables",
        },
        Mutant {
            id: "r2_check_combined_u32_expr",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::CompareLib,
            old: "    let te = check(p_exprs, s_exprs, \"expr\")?;",
            new: "    let te = p_exprs.wrapping_add(s_exprs);",
            why: "skip expr count u32 overflow check in check_combined_u32_tables",
        },
        Mutant {
            id: "r2_check_combined_u32_level",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::CompareLib,
            old: "    let tl = check(p_levels, s_levels, \"level\")?;",
            new: "    let tl = p_levels.wrapping_add(s_levels);",
            why: "skip level count u32 overflow check in check_combined_u32_tables",
        },
        Mutant {
            id: "r2_from_load_err_unbounded",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::CompareLib,
            old: "impl From<ExportLoadError> for CompareError {\n    fn from(err: ExportLoadError) -> Self {\n        let bounded =\n            render::truncate_diagnostic_text(err.message(), render::MAX_RENDERED_NAME_CHARS);\n        Self::bare(CompareErrorKind::ExportLoad(err.kind()), bounded.as_str())\n    }\n}",
            new: "impl From<ExportLoadError> for CompareError {\n    fn from(err: ExportLoadError) -> Self {\n        Self::bare(CompareErrorKind::ExportLoad(err.kind()), err.message())\n    }\n}",
            why: "skip bounded truncation in From<ExportLoadError>",
        },
        Mutant {
            id: "r2_compare_load_err_side",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "    CompareError::bare(\n        CompareErrorKind::ExportLoad(err.kind()),\n        format!(\"{side}: {}\", bounded.as_str()),\n    )",
            new: "    let _ = side;\n    CompareError::bare(\n        CompareErrorKind::ExportLoad(err.kind()),\n        bounded.as_str(),\n    )",
            why: "omit proof/statement side attribution in compare_load_error",
        },
        Mutant {
            id: "r2_canon_err_side",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "                format!(\"{side}: undeclared level param {}\", p.as_str()),",
            new: "                format!(\"undeclared level param {}\", p.as_str()),",
            why: "omit proof/statement side attribution in from_canon_error",
        },
        Mutant {
            id: "r2_epoch_uf_wrap",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::CompareLib,
            old: "        if self.cur_epoch == 0 {\n            self.epoch.fill(0);\n            self.cur_epoch = 1;\n        }",
            new: "        if false && self.cur_epoch == 0 {\n            self.epoch.fill(0);\n            self.cur_epoch = 1;\n        }",
            why: "drop EpochUnionFind::reset wraparound handling at u32::MAX",
        },
        Mutant {
            id: "r2_exprs_strval_ignore",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "                (ExprNode::StrVal(a), ExprNode::StrVal(b))\n                    if self.proof.str_val(a) == self.stmt.str_val(b) => {}",
            new: "                (ExprNode::StrVal(_), ExprNode::StrVal(_)) => {}",
            why: "ignore StrVal content equality in exprs_equal",
        },
        Mutant {
            id: "r2_exprs_const_level_arity",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "                        || lsa.len() != lsb.len()",
            new: "                        || false",
            why: "ignore Const universe level list length in exprs_equal",
        },
        Mutant {
            id: "r2_exprs_const_level_elem",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "                        || lsa.iter().zip(lsb).any(|(&a, &b)| {\n                            !self.levels_equal(ProofLevelId(a), StmtLevelId(b), p_lp, s_lp)\n                        })",
            new: "                        || false",
            why: "ignore Const universe level elements in exprs_equal",
        },
        Mutant {
            id: "r2_exprs_lete_ty",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "                    stack.push((ProofExprId(ba), StmtExprId(bb)));\n                    stack.push((ProofExprId(va), StmtExprId(vb)));\n                    stack.push((ProofExprId(ta), StmtExprId(tb)));",
            new: "                    let _ = (ta, tb);\n                    stack.push((ProofExprId(ba), StmtExprId(bb)));\n                    stack.push((ProofExprId(va), StmtExprId(vb)));",
            why: "drop LetE.ty comparison in exprs_equal",
        },
        Mutant {
            id: "r2_exprs_lete_val",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "                    stack.push((ProofExprId(ba), StmtExprId(bb)));\n                    stack.push((ProofExprId(va), StmtExprId(vb)));\n                    stack.push((ProofExprId(ta), StmtExprId(tb)));",
            new: "                    let _ = (va, vb);\n                    stack.push((ProofExprId(ba), StmtExprId(bb)));\n                    stack.push((ProofExprId(ta), StmtExprId(tb)));",
            why: "drop LetE.value comparison in exprs_equal",
        },
        Mutant {
            id: "r2_exprs_lete_body",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "                    stack.push((ProofExprId(ba), StmtExprId(bb)));\n                    stack.push((ProofExprId(va), StmtExprId(vb)));\n                    stack.push((ProofExprId(ta), StmtExprId(tb)));",
            new: "                    let _ = (ba, bb);\n                    stack.push((ProofExprId(va), StmtExprId(vb)));\n                    stack.push((ProofExprId(ta), StmtExprId(tb)));",
            why: "drop LetE.body comparison in exprs_equal",
        },
        Mutant {
            id: "r2_exprs_proj_type_name",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "                ) if ia == ib\n                    && self.joint.proof(ProofNameId(na)) == self.joint.stmt(StmtNameId(nb)) =>",
            new: "                ) if ia == ib =>",
            why: "ignore Proj.type_name in exprs_equal",
        },
        Mutant {
            id: "r2_exprs_proj_struct",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "                    stack.push((ProofExprId(sa), StmtExprId(sb)));",
            new: "                    let _ = (sa, sb);",
            why: "drop Proj.struct_expr comparison in exprs_equal",
        },
        Mutant {
            id: "r2_levels_max_drop_first",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            old: "                    stack.extend([\n                        (ProofLevelId(a2), StmtLevelId(b2)),\n                        (ProofLevelId(a1), StmtLevelId(b1)),\n                    ]);",
            new: "                    let _ = (a1, b1);\n                    stack.push((ProofLevelId(a2), StmtLevelId(b2)));",
            why: "drop first operand in LevelNode::Max/Imax comparison",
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

    fn run_suite(work: &Path, crates_target: &Path, suite: Suite) -> (Verdict, String) {
        match suite {
            Suite::CompareLib => run_cargo(work, crates_target, COMPARE_LIB_ARGS, 30),
            Suite::Compare => {
                let (v, d) = run_cargo(work, crates_target, COMPARE_INT_ARGS, 30);
                if matches!(v, Verdict::Survived) {
                    run_cargo(work, crates_target, COMPARE_LIB_ARGS, 30)
                } else {
                    (v, d)
                }
            }
        }
    }

    pub(super) fn run_all() {
        let root = repo_root();
        let work =
            std::env::temp_dir().join(format!("krino-stmt-compare-mut-r2-{}", std::process::id()));
        let _ = fs::remove_dir_all(&work);
        let clone = Command::new("git")
            .args(["clone", "--quiet", "--shared"])
            .arg(&root)
            .arg(&work)
            .status()
            .expect("git clone");
        assert!(clone.success(), "git clone failed");
        let crates_target = work.join("mut-target-crates");

        for (label, args) in [
            ("check_compare_integration", COMPARE_INT_ARGS),
            ("check_compare_lib", COMPARE_LIB_ARGS),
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
            "\nSTMT_COMPARE_MUTATION_R2_REPORT_START\n{summary}\n{}\nSTMT_COMPARE_MUTATION_R2_REPORT_END\n",
            lines.join("\n")
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn run_statement_compare_r2_mutations() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    linux_probe::run_all();
}
