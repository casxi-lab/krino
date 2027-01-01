#![forbid(unsafe_code)]

//! Temporary hosted incremental single-point mutation probe (do not merge)
//! verifying Round 1 review fixes and survivor kills for `krino-check`
//! (`canon.rs` and `analyze.rs`).

#[cfg(target_os = "linux")]
mod linux_probe {
    use std::fs;
    use std::io::Write;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::time::Instant;

    #[derive(Clone, Copy)]
    pub(super) enum Suite {
        CheckCanonLib,
        CheckAxiomIntegration,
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
        // --- 4 non-equivalent Round 1 survivors (m03, m34, m38, m50) ---
        Mutant {
            id: "r2_m03",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            NameComponent::Num(n) => {\n                h.update(b\"N\");",
            new: "            NameComponent::Num(n) => {\n                h.update(b\"S\");",
            why: "collide Num tag with Str tag on same-length Str(\"\") vs Num(0)",
        },
        Mutant {
            id: "r2_m34",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "    deps.sort_unstable_by_key(|&id| ranks.rank(id));",
            new: "    let _ = ranks;",
            why: "skip NameRanks sorting of transitive bundle deps",
        },
        Mutant {
            id: "r2_m38",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "            ExprNode::App { func, arg } => uses[func.raw() as usize] || uses[arg.raw() as usize],",
            new: "            ExprNode::App { func, .. } => uses[func.raw() as usize],",
            why: "drop App.arg propagation in compute_expr_uses_sorry",
        },
        Mutant {
            id: "r2_m50",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "        self.sorry_ax.is_none() && self.native.is_empty() && self.other.is_empty()",
            new: "        self.sorry_ax.is_none() && self.other.is_empty()",
            why: "ignore _native axioms in has_only_standard_axioms",
        },
        // --- V2-B1: Proj.type_name & all compute_expr_uses_sorry / self-sorry branches ---
        Mutant {
            id: "r2_proj_type",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "            ExprNode::Proj {\n                type_name,\n                struct_expr,\n                ..\n            } => type_name == sid || uses[struct_expr.raw() as usize],",
            new: "            ExprNode::Proj { struct_expr, .. } => uses[struct_expr.raw() as usize],",
            why: "drop Proj.type_name check in compute_expr_uses_sorry",
        },
        Mutant {
            id: "r2_proj_struct",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "            ExprNode::Proj {\n                type_name,\n                struct_expr,\n                ..\n            } => type_name == sid || uses[struct_expr.raw() as usize],",
            new: "            ExprNode::Proj { type_name, .. } => type_name == sid,",
            why: "drop Proj.struct_expr propagation in compute_expr_uses_sorry",
        },
        Mutant {
            id: "r2_lam_ty",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "            ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                uses[ty.raw() as usize] || uses[body.raw() as usize]\n            }",
            new: "            ExprNode::Lam { body, .. } | ExprNode::ForallE { body, .. } => {\n                uses[body.raw() as usize]\n            }",
            why: "drop Lam/ForallE ty propagation in compute_expr_uses_sorry",
        },
        Mutant {
            id: "r2_lete_val",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "            ExprNode::LetE {\n                ty, value, body, ..\n            } => uses[ty.raw() as usize] || uses[value.raw() as usize] || uses[body.raw() as usize],",
            new: "            ExprNode::LetE { ty, body, .. } => uses[ty.raw() as usize] || uses[body.raw() as usize],",
            why: "drop LetE.value propagation in compute_expr_uses_sorry",
        },
        Mutant {
            id: "r2_sorry_self",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "    if decl.name() == sorry_id {\n        return false;\n    }",
            new: "    if false && decl.name() == sorry_id {\n        return false;\n    }",
            why: "count sorryAx itself as a direct user in decl_directly_uses_sorry",
        },
        // --- V2-S2: visited_blocks shared / premature flag ---
        Mutant {
            id: "r2_vblock_shared",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "        let bidx = block.raw() as usize;",
            new: "        let bidx = 0;",
            why: "share one visited_blocks slot across all inductive blocks",
        },
        Mutant {
            id: "r2_vblock_premature_canon",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            visited_blocks: vec![false; export.inductive_block_count()],",
            new: "            visited_blocks: vec![true; export.inductive_block_count()],",
            why: "pre-mark all inductive blocks visited before canon bundle walk",
        },
        Mutant {
            id: "r2_vblock_premature_analyze",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "            visited_blocks: vec![false; export.inductive_block_count()],",
            new: "            visited_blocks: vec![true; export.inductive_block_count()],",
            why: "pre-mark all inductive blocks visited before analyze walk",
        },
        // --- V1-S1: all 7 bundle traversal branches in canonical_axiom_bundle_digest ---
        Mutant {
            id: "r2_bundle_def_val",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "            DeclKind::Def { value, .. } | DeclKind::Opaque { value, .. } => {\n                expr_stack.push(*value);\n            }",
            new: "            DeclKind::Def { .. } => {}\n            DeclKind::Opaque { value, .. } => {\n                expr_stack.push(*value);\n            }",
            why: "skip Def.value in canonical_axiom_bundle_digest",
        },
        Mutant {
            id: "r2_bundle_opaque_val",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "            DeclKind::Def { value, .. } | DeclKind::Opaque { value, .. } => {\n                expr_stack.push(*value);\n            }",
            new: "            DeclKind::Def { value, .. } => {\n                expr_stack.push(*value);\n            }\n            DeclKind::Opaque { .. } => {}",
            why: "skip Opaque.value in canonical_axiom_bundle_digest",
        },
        Mutant {
            id: "r2_bundle_proj_type",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "                ExprNode::Proj {\n                    type_name,\n                    struct_expr,\n                    ..\n                } => {\n                    walk.push(type_name);\n                    expr_stack.push(struct_expr);\n                }",
            new: "                ExprNode::Proj { struct_expr, .. } => {\n                    expr_stack.push(struct_expr);\n                }",
            why: "skip Proj.type_name in canonical_axiom_bundle_digest",
        },
        Mutant {
            id: "r2_bundle_natval",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "                    let Some(nat) = export.implicit_nat() else {\n                        return Err(CanonError::MissingImplicitLiteralDep { label: \"Nat\" });\n                    };\n                    walk.push(nat);",
            new: "                    let Some(_nat) = export.implicit_nat() else {\n                        return Err(CanonError::MissingImplicitLiteralDep { label: \"Nat\" });\n                    };",
            why: "skip implicit Nat dep in canonical_axiom_bundle_digest",
        },
        Mutant {
            id: "r2_bundle_strval_char",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "                    walk.push(char_of_nat);\n                    walk.push(str_of_list);",
            new: "                    let _ = char_of_nat;\n                    walk.push(str_of_list);",
            why: "skip implicit Char.ofNat dep in canonical_axiom_bundle_digest",
        },
        Mutant {
            id: "r2_bundle_strval_string",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "                    walk.push(char_of_nat);\n                    walk.push(str_of_list);",
            new: "                    walk.push(char_of_nat);\n                    let _ = str_of_list;",
            why: "skip implicit String.ofList dep in canonical_axiom_bundle_digest",
        },
        Mutant {
            id: "r2_bundle_rec_rhs",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "                for rule in rules {\n                    walk.push(rule.ctor());\n                    expr_stack.push(rule.rhs());\n                }",
            new: "                for rule in rules {\n                    walk.push(rule.ctor());\n                }",
            why: "skip rec.rules[i].rhs in canonical_axiom_bundle_digest",
        },
        // --- V1-S2: all 3 block member tables across InductiveType / Ctor / Rec ---
        Mutant {
            id: "r2_blk_type_types",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            feed_name_list(&mut h, export, ctors);\n            feed_name_list(&mut h, export, blk.types());\n            feed_name_list(&mut h, export, blk.ctors());\n            feed_name_list(&mut h, export, blk.recs());",
            new: "            feed_name_list(&mut h, export, ctors);\n            feed_name_list(&mut h, export, blk.ctors());\n            feed_name_list(&mut h, export, blk.recs());",
            why: "drop blk.types() in InductiveType canonical digest",
        },
        Mutant {
            id: "r2_blk_type_ctors",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            feed_name_list(&mut h, export, ctors);\n            feed_name_list(&mut h, export, blk.types());\n            feed_name_list(&mut h, export, blk.ctors());\n            feed_name_list(&mut h, export, blk.recs());",
            new: "            feed_name_list(&mut h, export, ctors);\n            feed_name_list(&mut h, export, blk.types());\n            feed_name_list(&mut h, export, blk.recs());",
            why: "drop blk.ctors() in InductiveType canonical digest",
        },
        Mutant {
            id: "r2_blk_type_recs",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            feed_name_list(&mut h, export, ctors);\n            feed_name_list(&mut h, export, blk.types());\n            feed_name_list(&mut h, export, blk.ctors());\n            feed_name_list(&mut h, export, blk.recs());",
            new: "            feed_name_list(&mut h, export, ctors);\n            feed_name_list(&mut h, export, blk.types());\n            feed_name_list(&mut h, export, blk.ctors());",
            why: "drop blk.recs() in InductiveType canonical digest",
        },
        Mutant {
            id: "r2_blk_ctor_types",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            h.update(&num_fields.to_le_bytes());\n            feed_name_list(&mut h, export, blk.types());\n            feed_name_list(&mut h, export, blk.ctors());\n            feed_name_list(&mut h, export, blk.recs());",
            new: "            h.update(&num_fields.to_le_bytes());\n            feed_name_list(&mut h, export, blk.ctors());\n            feed_name_list(&mut h, export, blk.recs());",
            why: "drop blk.types() in InductiveCtor canonical digest",
        },
        Mutant {
            id: "r2_blk_ctor_ctors",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            h.update(&num_fields.to_le_bytes());\n            feed_name_list(&mut h, export, blk.types());\n            feed_name_list(&mut h, export, blk.ctors());\n            feed_name_list(&mut h, export, blk.recs());",
            new: "            h.update(&num_fields.to_le_bytes());\n            feed_name_list(&mut h, export, blk.types());\n            feed_name_list(&mut h, export, blk.recs());",
            why: "drop blk.ctors() in InductiveCtor canonical digest",
        },
        Mutant {
            id: "r2_blk_ctor_recs",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            h.update(&num_fields.to_le_bytes());\n            feed_name_list(&mut h, export, blk.types());\n            feed_name_list(&mut h, export, blk.ctors());\n            feed_name_list(&mut h, export, blk.recs());",
            new: "            h.update(&num_fields.to_le_bytes());\n            feed_name_list(&mut h, export, blk.types());\n            feed_name_list(&mut h, export, blk.ctors());",
            why: "drop blk.recs() in InductiveCtor canonical digest",
        },
        Mutant {
            id: "r2_blk_rec_types",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "                h.update(rhs_d.as_bytes());\n            }\n            feed_name_list(&mut h, export, blk.types());\n            feed_name_list(&mut h, export, blk.ctors());\n            feed_name_list(&mut h, export, blk.recs());",
            new: "                h.update(rhs_d.as_bytes());\n            }\n            feed_name_list(&mut h, export, blk.ctors());\n            feed_name_list(&mut h, export, blk.recs());",
            why: "drop blk.types() in InductiveRec canonical digest",
        },
        Mutant {
            id: "r2_blk_rec_ctors",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "                h.update(rhs_d.as_bytes());\n            }\n            feed_name_list(&mut h, export, blk.types());\n            feed_name_list(&mut h, export, blk.ctors());\n            feed_name_list(&mut h, export, blk.recs());",
            new: "                h.update(rhs_d.as_bytes());\n            }\n            feed_name_list(&mut h, export, blk.types());\n            feed_name_list(&mut h, export, blk.recs());",
            why: "drop blk.ctors() in InductiveRec canonical digest",
        },
        Mutant {
            id: "r2_blk_rec_recs",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "                h.update(rhs_d.as_bytes());\n            }\n            feed_name_list(&mut h, export, blk.types());\n            feed_name_list(&mut h, export, blk.ctors());\n            feed_name_list(&mut h, export, blk.recs());",
            new: "                h.update(rhs_d.as_bytes());\n            }\n            feed_name_list(&mut h, export, blk.types());\n            feed_name_list(&mut h, export, blk.ctors());",
            why: "drop blk.recs() in InductiveRec canonical digest",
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

    fn run_suite(
        work: &Path,
        crates_target: &Path,
        suite: Suite,
        timeout_secs: u64,
    ) -> (Verdict, String) {
        let cargo_bin = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
        let cargo_args: &[&str] = match suite {
            Suite::CheckCanonLib => &[
                "test",
                "--manifest-path",
                "crates/Cargo.toml",
                "-p",
                "krino-check",
                "--locked",
                "--offline",
                "--no-fail-fast",
                "--lib",
                "canon::tests",
            ],
            Suite::CheckAxiomIntegration => &[
                "test",
                "--manifest-path",
                "crates/Cargo.toml",
                "-p",
                "krino-check",
                "--locked",
                "--offline",
                "--no-fail-fast",
                "--test",
                "axiom_analysis",
            ],
        };

        let mut cmd = Command::new("timeout");
        cmd.args(["-k", "2", &timeout_secs.to_string()]);
        cmd.arg(&cargo_bin);
        cmd.args(cargo_args);

        let output = cmd
            .current_dir(work)
            .env("CARGO_TARGET_DIR", crates_target)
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
        let work = std::env::temp_dir().join(format!("krino-axiom-mut-r2-{}", std::process::id()));
        let _ = fs::remove_dir_all(&work);
        let clone = Command::new("git")
            .args(["clone", "--quiet", "--shared"])
            .arg(&root)
            .arg(&work)
            .status()
            .expect("git clone");
        assert!(clone.success(), "git clone failed");
        let crates_target = work.join("mut-target-crates");

        for (label, suite) in [
            ("check_canon_lib", Suite::CheckCanonLib),
            ("check_axiom_integration", Suite::CheckAxiomIntegration),
        ] {
            let t0 = Instant::now();
            let (base, detail) = run_suite(&work, &crates_target, suite, 120);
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
            let (verdict, detail) = run_suite(&work, &crates_target, mutant.suite, 60);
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
            "\nAXIOM_MUTATION_R2_REPORT_START\n{summary}\n{}\nAXIOM_MUTATION_R2_REPORT_END\n",
            lines.join("\n")
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn run_axiom_analyzer_r2_incremental_mutations() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    linux_probe::run_all();
}
