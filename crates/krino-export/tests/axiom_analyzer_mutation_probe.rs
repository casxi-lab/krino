#![forbid(unsafe_code)]

//! Temporary hosted single-point mutation probe (do not merge) exercising
//! `krino-check` canonical hashing (`canon.rs`), proof-side axiom analysis
//! (`analyze.rs`), exact-equality manifest cap / heap estimation (`export.rs`),
//! cross-line `AttrIgnoreScanner` (`xtask/src/corpus.rs`), and `drain_bounded`
//! (`krino-export-worker.rs`).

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
        CheckAnalyzeLib,
        CheckAxiomIntegration,
        CheckExportLib,
        CheckExportRetention,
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
        // --- canon.rs (NameRanks, feed_canonical_name, level params, levels, exprs, decls, bundles) ---
        Mutant {
            id: "m01",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "        for kids in &mut children {\n            if kids.len() > 1 {\n                kids.sort_unstable_by(|&a, &b| cmp_leaf_component(export, a, b));\n            }\n        }",
            new: "        let _ = &mut children;",
            why: "skip sorting trie children in NameRanks::build",
        },
        Mutant {
            id: "m02",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "        (NameNode::Str { .. }, NameNode::Num { .. }) => Ordering::Less,",
            new: "        (NameNode::Str { .. }, NameNode::Num { .. }) => Ordering::Greater,",
            why: "invert Str vs Num ordering in cmp_leaf_component",
        },
        Mutant {
            id: "m03",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            NameComponent::Num(n) => {\n                h.update(b\"N\");",
            new: "            NameComponent::Num(n) => {\n                h.update(b\"S\");",
            why: "collide Num tag with Str tag in feed_canonical_name",
        },
        Mutant {
            id: "m04",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "        if map.insert(param, idx as u32).is_some() {\n            return Err(CanonError::DuplicateLevelParam {",
            new: "        if false && map.insert(param, idx as u32).is_some() {\n            return Err(CanonError::DuplicateLevelParam {",
            why: "allow duplicate levelParams in build_level_param_map",
        },
        Mutant {
            id: "m05",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "                LevelNode::Succ(a) => {\n                    debug_assert!(a.raw() < raw as u32);\n                    level_has_param[a.raw() as usize]\n                }",
            new: "                LevelNode::Succ(_) => false,",
            why: "drop Succ propagation in LevelParamMask::build",
        },
        Mutant {
            id: "m06",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "                ExprNode::Const { levels, .. } => export\n                    .const_levels(levels)\n                    .iter()\n                    .any(|&lid| level_has_param[lid.raw() as usize]),",
            new: "                ExprNode::Const { .. } => false,",
            why: "drop Const.levels propagation in LevelParamMask::build",
        },
        Mutant {
            id: "m07",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "        DeclKind::InductiveRec { rules, .. } => {\n            for r in rules {\n                push_expr(r.rhs(), &mut expr_stack);\n            }\n        }",
            new: "        DeclKind::InductiveRec { .. } => {}",
            why: "skip rec.rules[i].rhs in validate_decl_level_params",
        },
        Mutant {
            id: "m08",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "                LevelNode::Param(p) => {\n                    if !lp_map.contains_key(&p) {\n                        return Err(CanonError::UndeclaredLevelParam {",
            new: "                LevelNode::Param(p) => {\n                    if false && !lp_map.contains_key(&p) {\n                        return Err(CanonError::UndeclaredLevelParam {",
            why: "ignore undeclared LevelNode::Param in validate_decl_level_params",
        },
        Mutant {
            id: "m09",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            LevelNode::Succ(a) => {\n                h.update(&[0x01]);\n                h.update(memo[&a].as_bytes());\n            }",
            new: "            LevelNode::Succ(_) => {\n                h.update(&[0x01]);\n            }",
            why: "drop child level digest on LevelNode::Succ",
        },
        Mutant {
            id: "m10",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            LevelNode::Imax(a, b) => {\n                h.update(&[0x03]);",
            new: "            LevelNode::Imax(a, b) => {\n                h.update(&[0x02]);",
            why: "collide LevelNode::Imax tag with Max",
        },
        Mutant {
            id: "m11",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "                h.update(&[0x04]);\n                h.update(&pos.to_le_bytes());",
            new: "                h.update(&[0x04]);",
            why: "drop positional index on LevelNode::Param",
        },
        Mutant {
            id: "m12",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            ExprNode::BVar(idx) => {\n                h.update(&[0x00]);\n                h.update(&idx.to_le_bytes());\n            }",
            new: "            ExprNode::BVar(_) => {\n                h.update(&[0x00]);\n            }",
            why: "drop BVar index in canonical_expr_digest",
        },
        Mutant {
            id: "m13",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            ExprNode::Const { name, levels } => {\n                h.update(&[0x02]);\n                feed_canonical_name(&mut h, export, name);\n                let ls = export.const_levels(levels);\n                h.update(&(ls.len() as u64).to_le_bytes());\n                for &lid in ls {\n                    let ld = canonical_level_digest(export, decl_name, lp_map, lid, level_memo)?;\n                    h.update(ld.as_bytes());\n                }\n            }",
            new: "            ExprNode::Const { name, .. } => {\n                h.update(&[0x02]);\n                feed_canonical_name(&mut h, export, name);\n            }",
            why: "drop Const universe level args in canonical_expr_digest",
        },
        Mutant {
            id: "m14",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            ExprNode::App { func, arg } => {\n                h.update(&[0x03]);\n                h.update(expr_memo[&func].as_bytes());\n                h.update(expr_memo[&arg].as_bytes());\n            }",
            new: "            ExprNode::App { func, .. } => {\n                h.update(&[0x03]);\n                h.update(expr_memo[&func].as_bytes());\n            }",
            why: "drop App arg in canonical_expr_digest",
        },
        Mutant {
            id: "m15",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            ExprNode::Lam { ty, body, .. } => {\n                h.update(&[0x04]);\n                h.update(expr_memo[&ty].as_bytes());\n                h.update(expr_memo[&body].as_bytes());\n            }",
            new: "            ExprNode::Lam { body, .. } => {\n                h.update(&[0x04]);\n                h.update(expr_memo[&body].as_bytes());\n            }",
            why: "drop Lam.ty in canonical_expr_digest",
        },
        Mutant {
            id: "m16",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            ExprNode::ForallE { ty, body, .. } => {\n                h.update(&[0x05]);\n                h.update(expr_memo[&ty].as_bytes());\n                h.update(expr_memo[&body].as_bytes());\n            }",
            new: "            ExprNode::ForallE { body, .. } => {\n                h.update(&[0x05]);\n                h.update(expr_memo[&body].as_bytes());\n            }",
            why: "drop ForallE.ty in canonical_expr_digest",
        },
        Mutant {
            id: "m17",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            ExprNode::ForallE { ty, body, .. } => {\n                h.update(&[0x05]);\n                h.update(expr_memo[&ty].as_bytes());\n                h.update(expr_memo[&body].as_bytes());\n            }",
            new: "            ExprNode::ForallE { ty, .. } => {\n                h.update(&[0x05]);\n                h.update(expr_memo[&ty].as_bytes());\n            }",
            why: "drop ForallE.body in canonical_expr_digest",
        },
        Mutant {
            id: "m18",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            ExprNode::LetE {\n                ty, value, body, ..\n            } => {\n                h.update(&[0x06]);\n                h.update(expr_memo[&ty].as_bytes());\n                h.update(expr_memo[&value].as_bytes());\n                h.update(expr_memo[&body].as_bytes());\n            }",
            new: "            ExprNode::LetE {\n                ty, body, ..\n            } => {\n                h.update(&[0x06]);\n                h.update(expr_memo[&ty].as_bytes());\n                h.update(expr_memo[&body].as_bytes());\n            }",
            why: "drop LetE.value in canonical_expr_digest",
        },
        Mutant {
            id: "m19",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            ExprNode::Proj {\n                type_name,\n                idx,\n                struct_expr,\n            } => {\n                h.update(&[0x07]);\n                feed_canonical_name(&mut h, export, type_name);\n                h.update(&idx.to_le_bytes());\n                h.update(expr_memo[&struct_expr].as_bytes());\n            }",
            new: "            ExprNode::Proj {\n                type_name,\n                struct_expr,\n                ..\n            } => {\n                h.update(&[0x07]);\n                feed_canonical_name(&mut h, export, type_name);\n                h.update(expr_memo[&struct_expr].as_bytes());\n            }",
            why: "drop Proj.idx in canonical_expr_digest",
        },
        Mutant {
            id: "m20",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            ExprNode::NatVal(lit) => {\n                let s = export.nat_val(lit);\n                h.update(&[0x08]);\n                h.update(&(s.len() as u64).to_le_bytes());\n                h.update(s.as_bytes());\n            }",
            new: "            ExprNode::NatVal(_) => {\n                h.update(&[0x08]);\n            }",
            why: "drop NatVal content in canonical_expr_digest",
        },
        Mutant {
            id: "m21",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            ExprNode::StrVal(lit) => {\n                let s = export.str_val(lit);\n                h.update(&[0x09]);\n                h.update(&(s.len() as u64).to_le_bytes());\n                h.update(s.as_bytes());\n            }",
            new: "            ExprNode::StrVal(_) => {\n                h.update(&[0x09]);\n            }",
            why: "drop StrVal content in canonical_expr_digest",
        },
        Mutant {
            id: "m22",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "    h.update(&[KIND_DECL]);\n    feed_canonical_name(&mut h, export, decl.name());",
            new: "    h.update(&[KIND_DECL]);",
            why: "drop decl.name() in canonical_decl_digest",
        },
        Mutant {
            id: "m23",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "    h.update(&(decl.level_params().len() as u64).to_le_bytes());",
            new: "    let _ = decl.level_params().len();",
            why: "drop level_params arity in canonical_decl_digest",
        },
        Mutant {
            id: "m24",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "                QuotKind::Type => 0u8,\n                QuotKind::Ctor => 1,\n                QuotKind::Lift => 2,\n                QuotKind::Ind => 3,",
            new: "                QuotKind::Type | QuotKind::Ctor => 0u8,\n                QuotKind::Lift => 2,\n                QuotKind::Ind => 3,",
            why: "collide QuotKind::Type and Ctor in canonical_decl_digest",
        },
        Mutant {
            id: "m25",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            h.update(&[0x03]);\n            h.update(val_d.as_bytes());",
            new: "            let _ = val_d;\n            h.update(&[0x03]);",
            why: "drop Def.value in canonical_decl_digest",
        },
        Mutant {
            id: "m26",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "                ReducibilityHints::Regular(n) => {\n                    h.update(&[0x02]);\n                    h.update(&n.to_le_bytes());\n                }",
            new: "                ReducibilityHints::Regular(_) => {\n                    h.update(&[0x02]);\n                }",
            why: "drop Def Regular hint height in canonical_decl_digest",
        },
        Mutant {
            id: "m27",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            h.update(&[0x04]);\n            h.update(val_d.as_bytes());",
            new: "            let _ = val_d;\n            h.update(&[0x04]);",
            why: "drop Opaque.value in canonical_decl_digest",
        },
        Mutant {
            id: "m28",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            h.update(&[u8::from(*is_rec), u8::from(*is_reflexive)]);",
            new: "            h.update(&[u8::from(*is_rec), 0]);",
            why: "drop InductiveType.is_reflexive in canonical_decl_digest",
        },
        Mutant {
            id: "m29",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            feed_name_list(&mut h, export, all);\n            feed_name_list(&mut h, export, ctors);",
            new: "            feed_name_list(&mut h, export, all);",
            why: "drop InductiveType.ctors in canonical_decl_digest",
        },
        Mutant {
            id: "m30",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            h.update(&[0x07]);\n            feed_canonical_name(&mut h, export, *induct);",
            new: "            h.update(&[0x07]);",
            why: "drop InductiveCtor.induct in canonical_decl_digest",
        },
        Mutant {
            id: "m31",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            h.update(&cidx.to_le_bytes());\n            h.update(&num_params.to_le_bytes());\n            h.update(&num_fields.to_le_bytes());",
            new: "            h.update(&cidx.to_le_bytes());\n            h.update(&num_params.to_le_bytes());",
            why: "drop InductiveCtor.num_fields in canonical_decl_digest",
        },
        Mutant {
            id: "m32",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "            h.update(&num_motives.to_le_bytes());\n            h.update(&num_minors.to_le_bytes());\n            h.update(&[u8::from(*k)]);",
            new: "            h.update(&num_motives.to_le_bytes());\n            h.update(&num_minors.to_le_bytes());",
            why: "drop InductiveRec.k flag in canonical_decl_digest",
        },
        Mutant {
            id: "m33",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "                feed_canonical_name(&mut h, export, rule.ctor());\n                h.update(&rule.nfields().to_le_bytes());",
            new: "                feed_canonical_name(&mut h, export, rule.ctor());",
            why: "drop RecursorRule.nfields in canonical_decl_digest",
        },
        Mutant {
            id: "m34",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::CheckCanonLib,
            old: "    deps.sort_unstable_by_key(|&id| ranks.rank(id));",
            new: "    let _ = ranks;",
            why: "drop deterministic dep sorting in canonical_axiom_bundle_digest",
        },
        // --- analyze.rs (closure reachability, sorryAx shared DAG, classification, fail-closed) ---
        Mutant {
            id: "m35",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "        if !is_valid_target_name(t) {",
            new: "        if false && !is_valid_target_name(t) {",
            why: "skip is_valid_target_name validation in analyze_export_targets",
        },
        Mutant {
            id: "m36",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "        if !seen.insert(t) {",
            new: "        if false && !seen.insert(t) {",
            why: "skip DuplicateTarget rejection in analyze_export_targets",
        },
        Mutant {
            id: "m37",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "        if export.decl(id).is_none() {\n            return Err(AnalysisError::new(\n                AnalysisErrorKind::MissingTarget,",
            new: "        if false && export.decl(id).is_none() {\n            return Err(AnalysisError::new(\n                AnalysisErrorKind::MissingTarget,",
            why: "skip declared-constant check for resolved target name",
        },
        Mutant {
            id: "m38",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "            ExprNode::App { func, arg } => uses[func.raw() as usize] || uses[arg.raw() as usize],",
            new: "            ExprNode::App { func, .. } => uses[func.raw() as usize],",
            why: "drop App.arg propagation in compute_expr_uses_sorry",
        },
        Mutant {
            id: "m39",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "    if expr_uses_sorry[decl.ty().raw() as usize] {\n        return true;\n    }",
            new: "    if false && expr_uses_sorry[decl.ty().raw() as usize] {\n        return true;\n    }",
            why: "skip decl.ty() in decl_directly_uses_sorry",
        },
        Mutant {
            id: "m40",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "        DeclKind::InductiveRec { rules, .. } => rules\n            .iter()\n            .any(|r| expr_uses_sorry[r.rhs().raw() as usize]),",
            new: "        DeclKind::InductiveRec { .. } => false,",
            why: "skip InductiveRec.rules in decl_directly_uses_sorry",
        },
        Mutant {
            id: "m41",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "            if !self.validated_decls[decl_idx] {\n                canon::validate_decl_level_params(export, decl, &self.lp_mask)\n                    .map_err(|e| from_canon_error(export, e))?;\n                self.validated_decls[decl_idx] = true;\n            }",
            new: "            self.validated_decls[decl_idx] = true;",
            why: "skip validate_decl_level_params in analyze_single_target",
        },
        Mutant {
            id: "m42",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "                DeclKind::Def { value, .. }\n                | DeclKind::Opaque { value, .. }\n                | DeclKind::Thm { value, .. } => {\n                    expr_stack.push(*value);\n                }",
            new: "                DeclKind::Def { value, .. } | DeclKind::Thm { value, .. } => {\n                    expr_stack.push(*value);\n                }\n                DeclKind::Opaque { .. } => {}",
            why: "skip Opaque.value in proof-side axiom closure walk",
        },
        Mutant {
            id: "m43",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "                    for rule in rules {\n                        enqueue_decl(rule.ctor(), &mut visited_decls, &mut decl_stack);\n                        expr_stack.push(rule.rhs());\n                    }",
            new: "                    for rule in rules {\n                        enqueue_decl(rule.ctor(), &mut visited_decls, &mut decl_stack);\n                    }",
            why: "skip InductiveRec rule.rhs in proof-side axiom closure walk",
        },
        Mutant {
            id: "m44",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "                    ExprNode::Proj {\n                        type_name,\n                        struct_expr,\n                        ..\n                    } => {\n                        enqueue_decl(type_name, &mut visited_decls, &mut decl_stack);\n                        expr_stack.push(struct_expr);\n                    }",
            new: "                    ExprNode::Proj { struct_expr, .. } => {\n                        expr_stack.push(struct_expr);\n                    }",
            why: "skip Proj.type_name in proof-side axiom closure walk",
        },
        Mutant {
            id: "m45",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "                        enqueue_decl(nat, &mut visited_decls, &mut decl_stack);",
            new: "                        let _ = nat;",
            why: "skip implicit Nat dependency on NatVal in proof-side walk",
        },
        Mutant {
            id: "m46",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "                        enqueue_decl(char_of_nat, &mut visited_decls, &mut decl_stack);\n                        enqueue_decl(str_of_list, &mut visited_decls, &mut decl_stack);",
            new: "                        enqueue_decl(char_of_nat, &mut visited_decls, &mut decl_stack);\n                        let _ = str_of_list;",
            why: "skip implicit String.ofList dependency on StrVal in proof-side walk",
        },
        Mutant {
            id: "m47",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "                if digest == expected_standard_axiom_digest(std_kind) {",
            new: "                if true || digest == expected_standard_axiom_digest(std_kind) {",
            why: "accept standard axiom by name alone without verifying canonical digest",
        },
        Mutant {
            id: "m48",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "                .any(|c| matches!(c, NameComponent::Str(\"_native\")))",
            new: "                .any(|c| matches!(c, NameComponent::Str(s) if s.contains(\"_native\")))",
            why: "misclassify substring _native names as AxiomClass::Native",
        },
        Mutant {
            id: "m49",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "        ] | [\n            NameComponent::Str(\"Lean\"),\n            NameComponent::Str(\"ofReduceBool\")\n        ]",
            new: "        ] | [\n            NameComponent::Str(\"Lean\"),\n            NameComponent::Str(\"ofReduceBool_never\")\n        ]",
            why: "drop legacy_native flag on Lean.ofReduceBool",
        },
        Mutant {
            id: "m50",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAxiomIntegration,
            old: "        self.sorry_ax.is_none() && self.native.is_empty() && self.other.is_empty()",
            new: "        self.sorry_ax.is_none() && self.other.is_empty()",
            why: "treat _native axioms as standard in has_only_standard_axioms",
        },
        Mutant {
            id: "m51",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAnalyzeLib,
            old: "            Self::Propext => \"propext\",",
            new: "            Self::Propext => \"Propext\",",
            why: "corrupt StandardAxiomKind::Propext::as_str",
        },
        Mutant {
            id: "m52",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::CheckAnalyzeLib,
            old: "        CanonError::MissingImplicitLiteralDep { label } => AnalysisError::new(\n            AnalysisErrorKind::UndeclaredConstant,",
            new: "        CanonError::MissingImplicitLiteralDep { label } => AnalysisError::new(\n            AnalysisErrorKind::MissingTarget,",
            why: "mis-map defensive MissingImplicitLiteralDep in from_canon_error",
        },
        // --- PR 1 Round 2 follow-up fixes (export.rs, xtask/src/corpus.rs, krino-export-worker.rs) ---
        Mutant {
            id: "m53",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportLib,
            old: "    let manifest_capped = expected_entry.bytes <= limits.max_total_bytes;",
            new: "    let manifest_capped = expected_entry.bytes < limits.max_total_bytes;",
            why: "change exact-equality manifest cap <= to < in load_export_file_single_pass",
        },
        Mutant {
            id: "m54",
            file: "crates/krino-check/src/export.rs",
            suite: Suite::CheckExportRetention,
            old: "            + hashmap_bucket_count(self.intern.capacity())\n                * (size_of::<((u32, NameSeg), u32)>() + 1)",
            new: "            + self.intern.capacity() * size_of::<((u32, NameSeg), u32)>()",
            why: "drop hashbrown bucket expansion on intern in estimated_heap_bytes",
        },
        Mutant {
            id: "m55",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "                if i + 2 < bytes.len() && bytes[i + 1] == b'\\\\' {",
            new: "                if false && i + 2 < bytes.len() && bytes[i + 1] == b'\\\\' {",
            why: "drop char-literal escape handling in AttrIgnoreScanner",
        },
        Mutant {
            id: "m56",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "                    let mut j = i + 3;",
            new: "                    let mut j = i + 2;",
            why: "start escaped char literal scan at i + 2 instead of i + 3",
        },
        Mutant {
            id: "m57",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "                let starts_raw_prefix = i == 0\n                    || !is_ident_byte(bytes[i - 1])\n                    || ((bytes[i - 1] == b'b' || bytes[i - 1] == b'c')\n                        && (i == 1 || !is_ident_byte(bytes[i - 2])));",
            new: "                let starts_raw_prefix = true;",
            why: "treat any identifier ending in r before quote as raw string literal",
        },
        Mutant {
            id: "m58",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "                    b'#' => self.attr_hash = AttrHashState::AfterHash,",
            new: "                    b'#' => self.attr_hash = AttrHashState::None,",
            why: "drop AttrHashState::AfterHash transition on '#'",
        },
        Mutant {
            id: "m59",
            file: "xtask/src/corpus.rs",
            suite: Suite::XtaskCorpus,
            old: "                    _ => self.attr_hash = AttrHashState::None,",
            new: "                    _ => {},",
            why: "fail to clear pending AttrHashState on non-attribute token (macro #name [ignore])",
        },
        Mutant {
            id: "m60",
            file: "crates/krino-export/src/bin/krino-export-worker.rs",
            suite: Suite::ExportWorkerBin,
            old: "        if cap < MARKER.len() {\n            let mut end = cap.min(head_s.len());\n            while end > 0 && !head_s.is_char_boundary(end) {\n                end -= 1;\n            }\n            return head_s.as_bytes()[..end].to_vec();\n        }",
            new: "        if cap < MARKER.len() {\n            return Vec::new();\n        }",
            why: "return empty output on cap < 14 in drain_bounded",
        },
        Mutant {
            id: "m61",
            file: "crates/krino-export/src/bin/krino-export-worker.rs",
            suite: Suite::ExportWorkerBin,
            old: "                        if overflow > 0 {\n                            truncated = true;\n                            tail.drain(..overflow);\n                        }",
            new: "                        if overflow > 0 {\n                            tail.drain(..overflow);\n                        }",
            why: "drop truncated = true on multi-chunk tail overflow in drain_bounded",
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
            Suite::CheckCanonLib => (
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
                    "canon::tests",
                ],
            ),
            Suite::CheckAnalyzeLib => (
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
                    "analyze::tests",
                ],
            ),
            Suite::CheckAxiomIntegration => (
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
                    "axiom_analysis",
                ],
            ),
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
        let work = std::env::temp_dir().join(format!("krino-axiom-mut-{}", std::process::id()));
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
            ("check_canon_lib", Suite::CheckCanonLib),
            ("check_analyze_lib", Suite::CheckAnalyzeLib),
            ("check_axiom_integration", Suite::CheckAxiomIntegration),
            ("check_export_lib", Suite::CheckExportLib),
            ("check_export_retention", Suite::CheckExportRetention),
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
            "\nAXIOM_MUTATION_REPORT_START\n{summary}\n{}\nAXIOM_MUTATION_REPORT_END\n",
            lines.join("\n")
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn run_axiom_analyzer_single_point_mutations() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    linux_probe::run_all();
}
