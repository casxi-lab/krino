#![forbid(unsafe_code)]

//! Temporary hosted single-point mutation probe (do not merge) exercising
//! `krino-check` statement comparison (`compare.rs`), safe proposition
//! rendering (`render.rs`), target-type canonical digest (`canon.rs`), and
//! legacy expression sub-edge traversal (`analyze.rs`, `canon.rs`).

#[cfg(target_os = "linux")]
mod linux_probe {
    use std::fs;
    use std::io::Write;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::time::Instant;

    #[derive(Clone, Copy)]
    pub(super) enum Suite {
        AxiomIntegration,
        Compare,
        CompareLib,
    }

    pub(super) struct Mutant {
        pub(super) id: &'static str,
        pub(super) file: &'static str,
        pub(super) suite: Suite,
        pub(super) timeout_secs: u64,
        pub(super) old: &'static str,
        pub(super) new: &'static str,
        pub(super) why: &'static str,
    }

    pub(super) const MUTANTS: &[Mutant] = &[
        // =====================================================================
        // Group A (20): expr sub-edges in analyze.rs and canon.rs bundle walk
        // =====================================================================
        Mutant {
            id: "a01_analyze_app_func",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                    ExprNode::App { func, arg } => {\n                        expr_stack.push(arg);\n                        expr_stack.push(func);\n                    }",
            new: "                    ExprNode::App { func: _, arg } => {\n                        expr_stack.push(arg);\n                    }",
            why: "drop App.func in analyze_single_target expr walk",
        },
        Mutant {
            id: "a02_analyze_app_arg",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                    ExprNode::App { func, arg } => {\n                        expr_stack.push(arg);\n                        expr_stack.push(func);\n                    }",
            new: "                    ExprNode::App { func, arg: _ } => {\n                        expr_stack.push(func);\n                    }",
            why: "drop App.arg in analyze_single_target expr walk",
        },
        Mutant {
            id: "a03_analyze_lam_ty",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                    ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                        expr_stack.push(body);\n                        expr_stack.push(ty);\n                    }",
            new: "                    ExprNode::Lam { body, .. } => {\n                        expr_stack.push(body);\n                    }\n                    ExprNode::ForallE { ty, body, .. } => {\n                        expr_stack.push(body);\n                        expr_stack.push(ty);\n                    }",
            why: "drop Lam.ty in analyze_single_target expr walk",
        },
        Mutant {
            id: "a04_analyze_lam_body",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                    ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                        expr_stack.push(body);\n                        expr_stack.push(ty);\n                    }",
            new: "                    ExprNode::Lam { ty, .. } => {\n                        expr_stack.push(ty);\n                    }\n                    ExprNode::ForallE { ty, body, .. } => {\n                        expr_stack.push(body);\n                        expr_stack.push(ty);\n                    }",
            why: "drop Lam.body in analyze_single_target expr walk",
        },
        Mutant {
            id: "a05_analyze_forall_ty",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                    ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                        expr_stack.push(body);\n                        expr_stack.push(ty);\n                    }",
            new: "                    ExprNode::Lam { ty, body, .. } => {\n                        expr_stack.push(body);\n                        expr_stack.push(ty);\n                    }\n                    ExprNode::ForallE { body, .. } => {\n                        expr_stack.push(body);\n                    }",
            why: "drop ForallE.ty in analyze_single_target expr walk",
        },
        Mutant {
            id: "a06_analyze_forall_body",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                    ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                        expr_stack.push(body);\n                        expr_stack.push(ty);\n                    }",
            new: "                    ExprNode::Lam { ty, body, .. } => {\n                        expr_stack.push(body);\n                        expr_stack.push(ty);\n                    }\n                    ExprNode::ForallE { ty, .. } => {\n                        expr_stack.push(ty);\n                    }",
            why: "drop ForallE.body in analyze_single_target expr walk",
        },
        Mutant {
            id: "a07_analyze_lete_ty",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                    ExprNode::LetE {\n                        ty, value, body, ..\n                    } => {\n                        expr_stack.push(body);\n                        expr_stack.push(value);\n                        expr_stack.push(ty);\n                    }",
            new: "                    ExprNode::LetE {\n                        ty: _, value, body, ..\n                    } => {\n                        expr_stack.push(body);\n                        expr_stack.push(value);\n                    }",
            why: "drop LetE.ty in analyze_single_target expr walk",
        },
        Mutant {
            id: "a08_analyze_lete_val",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                    ExprNode::LetE {\n                        ty, value, body, ..\n                    } => {\n                        expr_stack.push(body);\n                        expr_stack.push(value);\n                        expr_stack.push(ty);\n                    }",
            new: "                    ExprNode::LetE {\n                        ty, value: _, body, ..\n                    } => {\n                        expr_stack.push(body);\n                        expr_stack.push(ty);\n                    }",
            why: "drop LetE.value in analyze_single_target expr walk",
        },
        Mutant {
            id: "a09_analyze_lete_body",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                    ExprNode::LetE {\n                        ty, value, body, ..\n                    } => {\n                        expr_stack.push(body);\n                        expr_stack.push(value);\n                        expr_stack.push(ty);\n                    }",
            new: "                    ExprNode::LetE {\n                        ty, value, body: _, ..\n                    } => {\n                        expr_stack.push(value);\n                        expr_stack.push(ty);\n                    }",
            why: "drop LetE.body in analyze_single_target expr walk",
        },
        Mutant {
            id: "a10_analyze_proj_struct",
            file: "crates/krino-check/src/analyze.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                    ExprNode::Proj {\n                        type_name,\n                        struct_expr,\n                        ..\n                    } => {\n                        walk.push(type_name);\n                        expr_stack.push(struct_expr);\n                    }",
            new: "                    ExprNode::Proj {\n                        type_name,\n                        struct_expr: _,\n                        ..\n                    } => {\n                        walk.push(type_name);\n                    }",
            why: "drop Proj.struct_expr in analyze_single_target expr walk",
        },
        Mutant {
            id: "a11_bundle_app_func",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                ExprNode::App { func, arg } => {\n                    expr_stack.push(arg);\n                    expr_stack.push(func);\n                }",
            new: "                ExprNode::App { func: _, arg } => {\n                    expr_stack.push(arg);\n                }",
            why: "drop App.func in canonical_axiom_bundle_digest",
        },
        Mutant {
            id: "a12_bundle_app_arg",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                ExprNode::App { func, arg } => {\n                    expr_stack.push(arg);\n                    expr_stack.push(func);\n                }",
            new: "                ExprNode::App { func, arg: _ } => {\n                    expr_stack.push(func);\n                }",
            why: "drop App.arg in canonical_axiom_bundle_digest",
        },
        Mutant {
            id: "a13_bundle_lam_ty",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                    expr_stack.push(body);\n                    expr_stack.push(ty);\n                }",
            new: "                ExprNode::Lam { body, .. } => {\n                    expr_stack.push(body);\n                }\n                ExprNode::ForallE { ty, body, .. } => {\n                    expr_stack.push(body);\n                    expr_stack.push(ty);\n                }",
            why: "drop Lam.ty in canonical_axiom_bundle_digest",
        },
        Mutant {
            id: "a14_bundle_lam_body",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                    expr_stack.push(body);\n                    expr_stack.push(ty);\n                }",
            new: "                ExprNode::Lam { ty, .. } => {\n                    expr_stack.push(ty);\n                }\n                ExprNode::ForallE { ty, body, .. } => {\n                    expr_stack.push(body);\n                    expr_stack.push(ty);\n                }",
            why: "drop Lam.body in canonical_axiom_bundle_digest",
        },
        Mutant {
            id: "a15_bundle_forall_ty",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                    expr_stack.push(body);\n                    expr_stack.push(ty);\n                }",
            new: "                ExprNode::Lam { ty, body, .. } => {\n                    expr_stack.push(body);\n                    expr_stack.push(ty);\n                }\n                ExprNode::ForallE { body, .. } => {\n                    expr_stack.push(body);\n                }",
            why: "drop ForallE.ty in canonical_axiom_bundle_digest",
        },
        Mutant {
            id: "a16_bundle_forall_body",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                    expr_stack.push(body);\n                    expr_stack.push(ty);\n                }",
            new: "                ExprNode::Lam { ty, body, .. } => {\n                    expr_stack.push(body);\n                    expr_stack.push(ty);\n                }\n                ExprNode::ForallE { ty, .. } => {\n                    expr_stack.push(ty);\n                }",
            why: "drop ForallE.body in canonical_axiom_bundle_digest",
        },
        Mutant {
            id: "a17_bundle_lete_ty",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                ExprNode::LetE {\n                    ty, value, body, ..\n                } => {\n                    expr_stack.push(body);\n                    expr_stack.push(value);\n                    expr_stack.push(ty);\n                }",
            new: "                ExprNode::LetE {\n                    ty: _, value, body, ..\n                } => {\n                    expr_stack.push(body);\n                    expr_stack.push(value);\n                }",
            why: "drop LetE.ty in canonical_axiom_bundle_digest",
        },
        Mutant {
            id: "a18_bundle_lete_val",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                ExprNode::LetE {\n                    ty, value, body, ..\n                } => {\n                    expr_stack.push(body);\n                    expr_stack.push(value);\n                    expr_stack.push(ty);\n                }",
            new: "                ExprNode::LetE {\n                    ty, value: _, body, ..\n                } => {\n                    expr_stack.push(body);\n                    expr_stack.push(ty);\n                }",
            why: "drop LetE.value in canonical_axiom_bundle_digest",
        },
        Mutant {
            id: "a19_bundle_lete_body",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                ExprNode::LetE {\n                    ty, value, body, ..\n                } => {\n                    expr_stack.push(body);\n                    expr_stack.push(value);\n                    expr_stack.push(ty);\n                }",
            new: "                ExprNode::LetE {\n                    ty, value, body: _, ..\n                } => {\n                    expr_stack.push(value);\n                    expr_stack.push(ty);\n                }",
            why: "drop LetE.body in canonical_axiom_bundle_digest",
        },
        Mutant {
            id: "a20_bundle_proj_struct",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::AxiomIntegration,
            timeout_secs: 30,
            old: "                ExprNode::Proj {\n                    type_name,\n                    struct_expr,\n                    ..\n                } => {\n                    walk.push(type_name);\n                    expr_stack.push(struct_expr);\n                }",
            new: "                ExprNode::Proj {\n                    type_name,\n                    struct_expr: _,\n                    ..\n                } => {\n                    walk.push(type_name);\n                }",
            why: "drop Proj.struct_expr in canonical_axiom_bundle_digest",
        },
        // =====================================================================
        // Group B (20): Target list, scope, kind, and hole pre-guards
        // =====================================================================
        Mutant {
            id: "b01_empty_targets_subset",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "    if targets.is_empty() {\n        return Err(CompareError::bare(\n            E::EmptyTargets,\n            \"requires at least one target\",\n        ));\n    }",
            new: "    if false && targets.is_empty() {\n        return Err(CompareError::bare(\n            E::EmptyTargets,\n            \"requires at least one target\",\n        ));\n    }",
            why: "allow empty target list in compare_export_targets",
        },
        Mutant {
            id: "b02_invalid_target",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "        if !is_valid_target_name(t) {",
            new: "        if false && !is_valid_target_name(t) {",
            why: "skip is_valid_target_name guard in compare_export_targets",
        },
        Mutant {
            id: "b03_duplicate_target",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "        if !seen.insert(t) {",
            new: "        if false && !seen.insert(t) {",
            why: "skip duplicate target guard in compare_export_targets",
        },
        Mutant {
            id: "b04_target_list_len",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "    if proof.targets().len() != statement.targets().len()\n        || proof",
            new: "    if false\n        || proof",
            why: "drop target list length check in compare_exports",
        },
        Mutant {
            id: "b05_target_list_elem",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            .any(|(&p, &s)| ctx.joint.proof(ProofNameId(p)) != ctx.joint.stmt(StmtNameId(s)))",
            new: "            .any(|(&p, &s)| {\n                let _ = (p, s);\n                false\n            })",
            why: "drop target list element/order equality in compare_exports",
        },
        Mutant {
            id: "b06_missing_stmt_export",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "    if handoff.statement_path().is_none() {\n        return Err(CompareError::bare(\n            E::MissingStatementExport,\n            \"no statement export\",\n        ));\n    }",
            new: "    if handoff.statement_path().is_none() {\n        return Err(CompareError::bare(\n            E::EmptyTargets,\n            \"no statement export\",\n        ));\n    }",
            why: "wrong error kind when handoff lacks statement export",
        },
        Mutant {
            id: "b07_scope_all_manifest",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "    cmp.scope = ComparisonScope::AllManifestTargets;",
            new: "    let _ = ComparisonScope::AllManifestTargets;",
            why: "leave scope as AllExportTargets instead of AllManifestTargets",
        },
        Mutant {
            id: "b08_target_kind_stmt",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            return err(E::TargetKindMismatch, \"statement target is not a theorem\");",
            new: "            return err(E::TargetTypeMismatch, \"statement target is not a theorem\");",
            why: "wrong error kind when statement target is not a theorem",
        },
        Mutant {
            id: "b09_target_kind_proof",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "        if !matches!(p_decl.kind(), DeclKind::Thm { .. }) {",
            new: "        if false && !matches!(p_decl.kind(), DeclKind::Thm { .. }) {",
            why: "skip proof-side target theorem kind check",
        },
        Mutant {
            id: "b10_stmt_not_a_hole",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "        if !self.stmt_has_sorry[stmt_val.raw() as usize] {",
            new: "        if false && !self.stmt_has_sorry[stmt_val.raw() as usize] {",
            why: "skip StatementNotAHole check on statement theorem body",
        },
        Mutant {
            id: "b11_sorry_app_func",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            ExprNode::App { func, arg } => has[func.raw() as usize] || has[arg.raw() as usize],",
            new: "            ExprNode::App { func: _, arg } => has[arg.raw() as usize],",
            why: "drop App.func in compute_stmt_has_sorry_const",
        },
        Mutant {
            id: "b12_sorry_app_arg",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            ExprNode::App { func, arg } => has[func.raw() as usize] || has[arg.raw() as usize],",
            new: "            ExprNode::App { func, arg: _ } => has[func.raw() as usize],",
            why: "drop App.arg in compute_stmt_has_sorry_const",
        },
        Mutant {
            id: "b13_sorry_lam_ty",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                has[ty.raw() as usize] || has[body.raw() as usize]\n            }",
            new: "            ExprNode::Lam { body, .. } => has[body.raw() as usize],\n            ExprNode::ForallE { ty, body, .. } => {\n                has[ty.raw() as usize] || has[body.raw() as usize]\n            }",
            why: "drop Lam.ty in compute_stmt_has_sorry_const",
        },
        Mutant {
            id: "b14_sorry_lam_body",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                has[ty.raw() as usize] || has[body.raw() as usize]\n            }",
            new: "            ExprNode::Lam { ty, .. } => has[ty.raw() as usize],\n            ExprNode::ForallE { ty, body, .. } => {\n                has[ty.raw() as usize] || has[body.raw() as usize]\n            }",
            why: "drop Lam.body in compute_stmt_has_sorry_const",
        },
        Mutant {
            id: "b15_sorry_forall_ty",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                has[ty.raw() as usize] || has[body.raw() as usize]\n            }",
            new: "            ExprNode::Lam { ty, body, .. } => {\n                has[ty.raw() as usize] || has[body.raw() as usize]\n            }\n            ExprNode::ForallE { body, .. } => has[body.raw() as usize],",
            why: "drop ForallE.ty in compute_stmt_has_sorry_const",
        },
        Mutant {
            id: "b16_sorry_forall_body",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                has[ty.raw() as usize] || has[body.raw() as usize]\n            }",
            new: "            ExprNode::Lam { ty, body, .. } => {\n                has[ty.raw() as usize] || has[body.raw() as usize]\n            }\n            ExprNode::ForallE { ty, .. } => has[ty.raw() as usize],",
            why: "drop ForallE.body in compute_stmt_has_sorry_const",
        },
        Mutant {
            id: "b17_sorry_lete_ty",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            ExprNode::LetE {\n                ty, value, body, ..\n            } => has[ty.raw() as usize] || has[value.raw() as usize] || has[body.raw() as usize],",
            new: "            ExprNode::LetE {\n                ty: _, value, body, ..\n            } => has[value.raw() as usize] || has[body.raw() as usize],",
            why: "drop LetE.ty in compute_stmt_has_sorry_const",
        },
        Mutant {
            id: "b18_sorry_lete_val",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            ExprNode::LetE {\n                ty, value, body, ..\n            } => has[ty.raw() as usize] || has[value.raw() as usize] || has[body.raw() as usize],",
            new: "            ExprNode::LetE {\n                ty, value: _, body, ..\n            } => has[ty.raw() as usize] || has[body.raw() as usize],",
            why: "drop LetE.value in compute_stmt_has_sorry_const",
        },
        Mutant {
            id: "b19_sorry_lete_body",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            ExprNode::LetE {\n                ty, value, body, ..\n            } => has[ty.raw() as usize] || has[value.raw() as usize] || has[body.raw() as usize],",
            new: "            ExprNode::LetE {\n                ty, value, body: _, ..\n            } => has[ty.raw() as usize] || has[value.raw() as usize],",
            why: "drop LetE.body in compute_stmt_has_sorry_const",
        },
        Mutant {
            id: "b20_sorry_proj_struct",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            ExprNode::Proj { struct_expr, .. } => has[struct_expr.raw() as usize],",
            new: "            ExprNode::Proj { struct_expr: _, .. } => false,",
            why: "drop Proj.struct_expr in compute_stmt_has_sorry_const",
        },
        // =====================================================================
        // Group C (20): Union-find, parametric memo, expr & level equality
        // =====================================================================
        Mutant {
            id: "c01_drop_reset_param_shared",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "        self.reset_param_memo();\n        if !self.exprs_equal(\n            ProofExprId(p_decl.ty()),\n            StmtExprId(s_decl.ty()),\n            &p_lp,\n            &s_lp,\n        ) {\n            return err(E::DepTypeMismatch, \"shared dependency type differs\");\n        }",
            new: "        if !self.exprs_equal(\n            ProofExprId(p_decl.ty()),\n            StmtExprId(s_decl.ty()),\n            &p_lp,\n            &s_lp,\n        ) {\n            return err(E::DepTypeMismatch, \"shared dependency type differs\");\n        }",
            why: "drop reset_param_memo before compare_shared_decl",
        },
        Mutant {
            id: "c02_drop_param_expr_reset",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "    fn reset_param_memo(&mut self) {\n        self.param_expr_uf.reset();\n        self.param_level_uf.reset();\n    }",
            new: "    fn reset_param_memo(&mut self) {\n        self.param_level_uf.reset();\n    }",
            why: "skip param_expr_uf.reset in reset_param_memo",
        },
        Mutant {
            id: "c03_drop_param_level_reset",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "    fn reset_param_memo(&mut self) {\n        self.param_expr_uf.reset();\n        self.param_level_uf.reset();\n    }",
            new: "    fn reset_param_memo(&mut self) {\n        self.param_expr_uf.reset();\n    }",
            why: "skip param_level_uf.reset in reset_param_memo",
        },
        Mutant {
            id: "c04_route_param_expr_ground",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            let uf = if !p_has {\n                &mut self.ground_expr_uf\n            } else {\n                &mut self.param_expr_uf\n            };",
            new: "            let uf = &mut self.ground_expr_uf;",
            why: "route parametric exprs into cross-decl ground_expr_uf",
        },
        Mutant {
            id: "c05_route_param_level_ground",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            let uf = if !p_has {\n                &mut self.ground_level_uf\n            } else {\n                &mut self.param_level_uf\n            };",
            new: "            let uf = &mut self.ground_level_uf;",
            why: "route parametric levels into cross-decl ground_level_uf",
        },
        Mutant {
            id: "c06_skip_ground_expr_uf",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 15,
            old: "            let uf = if !p_has {\n                &mut self.ground_expr_uf\n            } else {\n                &mut self.param_expr_uf\n            };\n            if !uf.union_if_distinct(p_id.0.raw(), p_n + s_id.0.raw()) {\n                continue;\n            }",
            new: "            if p_has && !self.param_expr_uf.union_if_distinct(p_id.0.raw(), p_n + s_id.0.raw()) {\n                continue;\n            }",
            why: "disable ground_expr_uf dedup on duplicate-copy ground DAG",
        },
        Mutant {
            id: "c07_skip_ground_level_uf",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 15,
            old: "            let uf = if !p_has {\n                &mut self.ground_level_uf\n            } else {\n                &mut self.param_level_uf\n            };\n            if !uf.union_if_distinct(p_id.0.raw(), p_n + s_id.0.raw()) {\n                continue;\n            }",
            new: "            if p_has && !self.param_level_uf.union_if_distinct(p_id.0.raw(), p_n + s_id.0.raw()) {\n                continue;\n            }",
            why: "disable ground_level_uf dedup on duplicate-copy level DAG",
        },
        Mutant {
            id: "c08_target_lp_mismatch",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "        if p_decl.level_params().len() != s_decl.level_params().len() {\n            return err(\n                E::TargetLevelParamsMismatch,",
            new: "        if false && p_decl.level_params().len() != s_decl.level_params().len() {\n            return err(\n                E::TargetLevelParamsMismatch,",
            why: "skip TargetLevelParamsMismatch check",
        },
        Mutant {
            id: "c09_target_type_mismatch",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "        if !self.exprs_equal(\n            ProofExprId(p_decl.ty()),\n            StmtExprId(s_decl.ty()),\n            &p_lp,\n            &s_lp,\n        ) {\n            return err(E::TargetTypeMismatch, \"target theorem type differs\");\n        }",
            new: "        if false {\n            return err(E::TargetTypeMismatch, \"target theorem type differs\");\n        }",
            why: "skip TargetTypeMismatch check",
        },
        Mutant {
            id: "c10_levels_succ_drop",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                (LevelNode::Succ(a), LevelNode::Succ(b)) => {\n                    stack.push((ProofLevelId(a), StmtLevelId(b)))\n                }",
            new: "                (LevelNode::Succ(_), LevelNode::Succ(_)) => {}",
            why: "stop recursing inside LevelNode::Succ",
        },
        Mutant {
            id: "c11_levels_max_drop_second",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                    stack.extend([\n                        (ProofLevelId(a2), StmtLevelId(b2)),\n                        (ProofLevelId(a1), StmtLevelId(b1)),\n                    ]);",
            new: "                    let _ = (a2, b2);\n                    stack.push((ProofLevelId(a1), StmtLevelId(b1)));",
            why: "drop second operand in LevelNode::Max/Imax comparison",
        },
        Mutant {
            id: "c12_levels_param_ignore_pos",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                (LevelNode::Param(pa), LevelNode::Param(pb)) if matches!((p_lp.get(&pa), s_lp.get(&pb)), (Some(a), Some(b)) if a == b) =>",
            new: "                (LevelNode::Param(_), LevelNode::Param(_)) =>",
            why: "ignore positional equality of LevelNode::Param",
        },
        Mutant {
            id: "c13_levels_has_param_early_ret",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            if p_has != self.stmt_lp_mask.level_has_param[s_id.0.raw() as usize] {\n                return false;\n            }",
            new: "            let _ = self.stmt_lp_mask.level_has_param[s_id.0.raw() as usize];",
            why: "drop level_has_param mismatch fast-reject (candidate equivalent check)",
        },
        Mutant {
            id: "c14_exprs_has_param_early_ret",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            if p_has != self.stmt_lp_mask.expr_has_param[s_id.0.raw() as usize] {\n                return false;\n            }",
            new: "            let _ = self.stmt_lp_mask.expr_has_param[s_id.0.raw() as usize];",
            why: "drop expr_has_param mismatch fast-reject (candidate equivalent check)",
        },
        Mutant {
            id: "c15_exprs_bvar_ignore_idx",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                (ExprNode::BVar(a), ExprNode::BVar(b)) if a == b => {}",
            new: "                (ExprNode::BVar(_), ExprNode::BVar(_)) => {}",
            why: "ignore de Bruijn index in ExprNode::BVar",
        },
        Mutant {
            id: "c16_exprs_sort_ignore_level",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                (ExprNode::Sort(a), ExprNode::Sort(b))\n                    if self.levels_equal(ProofLevelId(a), StmtLevelId(b), p_lp, s_lp) => {}",
            new: "                (ExprNode::Sort(_), ExprNode::Sort(_)) => {}",
            why: "ignore universe level in ExprNode::Sort",
        },
        Mutant {
            id: "c17_exprs_const_ignore_name",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                    if self.joint.proof(ProofNameId(na)) != self.joint.stmt(StmtNameId(nb))\n                        || lsa.len() != lsb.len()",
            new: "                    let _ = (na, nb);\n                    if lsa.len() != lsb.len()",
            why: "ignore structural constant name in ExprNode::Const",
        },
        Mutant {
            id: "c18_exprs_natval_by_litid",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                (ExprNode::NatVal(a), ExprNode::NatVal(b))\n                    if self.proof.nat_val(a) == self.stmt.nat_val(b) => {}",
            new: "                (ExprNode::NatVal(a), ExprNode::NatVal(b)) if a == b => {}",
            why: "compare NatVal by LitId instead of literal content",
        },
        Mutant {
            id: "c19_exprs_strval_by_litid",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                (ExprNode::StrVal(a), ExprNode::StrVal(b))\n                    if self.proof.str_val(a) == self.stmt.str_val(b) => {}",
            new: "                (ExprNode::StrVal(a), ExprNode::StrVal(b)) if a == b => {}",
            why: "compare StrVal by LitId instead of literal content",
        },
        Mutant {
            id: "c20_exprs_proj_ignore_idx",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                ) if ia == ib\n                    && self.joint.proof(ProofNameId(na)) == self.joint.stmt(StmtNameId(nb)) =>",
            new: "                ) if self.joint.proof(ProofNameId(na)) == self.joint.stmt(StmtNameId(nb)) =>",
            why: "ignore field index ia == ib in ExprNode::Proj",
        },
        // =====================================================================
        // Group D (18): collect_statement_closure traversal edges
        // =====================================================================
        Mutant {
            id: "d01_closure_app_func",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                ExprNode::App { func, arg } => stack.extend([arg, func]),",
            new: "                ExprNode::App { func: _, arg } => stack.push(arg),",
            why: "drop App.func in collect_statement_closure",
        },
        Mutant {
            id: "d02_closure_app_arg",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                ExprNode::App { func, arg } => stack.extend([arg, func]),",
            new: "                ExprNode::App { func, arg: _ } => stack.push(func),",
            why: "drop App.arg in collect_statement_closure",
        },
        Mutant {
            id: "d03_closure_lam_ty",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                    stack.extend([body, ty]);\n                }",
            new: "                ExprNode::Lam { body, .. } => stack.push(body),\n                ExprNode::ForallE { ty, body, .. } => {\n                    stack.extend([body, ty]);\n                }",
            why: "drop Lam.ty in collect_statement_closure",
        },
        Mutant {
            id: "d04_closure_lam_body",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                    stack.extend([body, ty]);\n                }",
            new: "                ExprNode::Lam { ty, .. } => stack.push(ty),\n                ExprNode::ForallE { ty, body, .. } => {\n                    stack.extend([body, ty]);\n                }",
            why: "drop Lam.body in collect_statement_closure",
        },
        Mutant {
            id: "d05_closure_forall_ty",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                    stack.extend([body, ty]);\n                }",
            new: "                ExprNode::Lam { ty, body, .. } => {\n                    stack.extend([body, ty]);\n                }\n                ExprNode::ForallE { body, .. } => stack.push(body),",
            why: "drop ForallE.ty in collect_statement_closure",
        },
        Mutant {
            id: "d06_closure_forall_body",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {\n                    stack.extend([body, ty]);\n                }",
            new: "                ExprNode::Lam { ty, body, .. } => {\n                    stack.extend([body, ty]);\n                }\n                ExprNode::ForallE { ty, .. } => stack.push(ty),",
            why: "drop ForallE.body in collect_statement_closure",
        },
        Mutant {
            id: "d07_closure_lete_ty",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                ExprNode::LetE {\n                    ty, value, body, ..\n                } => stack.extend([body, value, ty]),",
            new: "                ExprNode::LetE {\n                    ty: _, value, body, ..\n                } => stack.extend([body, value]),",
            why: "drop LetE.ty in collect_statement_closure",
        },
        Mutant {
            id: "d08_closure_lete_val",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                ExprNode::LetE {\n                    ty, value, body, ..\n                } => stack.extend([body, value, ty]),",
            new: "                ExprNode::LetE {\n                    ty, value: _, body, ..\n                } => stack.extend([body, ty]),",
            why: "drop LetE.value in collect_statement_closure",
        },
        Mutant {
            id: "d09_closure_lete_body",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                ExprNode::LetE {\n                    ty, value, body, ..\n                } => stack.extend([body, value, ty]),",
            new: "                ExprNode::LetE {\n                    ty, value, body: _, ..\n                } => stack.extend([value, ty]),",
            why: "drop LetE.body in collect_statement_closure",
        },
        Mutant {
            id: "d10_closure_proj_struct",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                ExprNode::Proj {\n                    type_name,\n                    struct_expr,\n                    ..\n                } => {\n                    walk.push(type_name);\n                    stack.push(struct_expr);\n                }",
            new: "                ExprNode::Proj {\n                    type_name,\n                    struct_expr: _,\n                    ..\n                } => {\n                    walk.push(type_name);\n                }",
            why: "drop Proj.struct_expr in collect_statement_closure",
        },
        Mutant {
            id: "d11_closure_proj_type_name",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                ExprNode::Proj {\n                    type_name,\n                    struct_expr,\n                    ..\n                } => {\n                    walk.push(type_name);\n                    stack.push(struct_expr);\n                }",
            new: "                ExprNode::Proj {\n                    type_name: _,\n                    struct_expr,\n                    ..\n                } => {\n                    stack.push(struct_expr);\n                }",
            why: "drop Proj.type_name in collect_statement_closure",
        },
        Mutant {
            id: "d12_closure_natval",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                ExprNode::NatVal(_) => walk.push(export.implicit_nat().ok_or_else(|| miss(\"Nat\"))?),",
            new: "                ExprNode::NatVal(_) => {}",
            why: "drop implicit Nat dep in collect_statement_closure",
        },
        Mutant {
            id: "d13_closure_strval_char",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                    walk.push(\n                        export\n                            .implicit_char_of_nat()\n                            .ok_or_else(|| miss(\"Char.ofNat\"))?,\n                    );",
            new: "                    let _ = export.implicit_char_of_nat();",
            why: "drop implicit Char.ofNat dep in collect_statement_closure",
        },
        Mutant {
            id: "d14_closure_strval_string",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                    walk.push(\n                        export\n                            .implicit_string_of_list()\n                            .ok_or_else(|| miss(\"String.ofList\"))?,\n                    );",
            new: "                    let _ = export.implicit_string_of_list();",
            why: "drop implicit String.ofList dep in collect_statement_closure",
        },
        Mutant {
            id: "d15_closure_def_val",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            DeclKind::Def { value, .. } | DeclKind::Opaque { value, .. } => stack.push(*value),",
            new: "            DeclKind::Def { .. } => {}\n            DeclKind::Opaque { value, .. } => stack.push(*value),",
            why: "drop Def.value traversal in collect_statement_closure",
        },
        Mutant {
            id: "d16_closure_opaque_val",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            DeclKind::Def { value, .. } | DeclKind::Opaque { value, .. } => stack.push(*value),",
            new: "            DeclKind::Def { value, .. } => stack.push(*value),\n            DeclKind::Opaque { .. } => {}",
            why: "drop Opaque.value traversal in collect_statement_closure",
        },
        Mutant {
            id: "d17_closure_rec_rhs",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                for r in rules {\n                    walk.push(r.ctor());\n                    stack.push(r.rhs());\n                }",
            new: "                for r in rules {\n                    walk.push(r.ctor());\n                }",
            why: "drop InductiveRec.rules[i].rhs traversal in collect_statement_closure",
        },
        Mutant {
            id: "d18_closure_push_block",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            DeclKind::InductiveType {\n                block, all, ctors, ..\n            } => {\n                walk.push_block(export, *block);",
            new: "            DeclKind::InductiveType {\n                block: _, all, ctors, ..\n            } => {",
            why: "drop walk.push_block on InductiveType in collect_statement_closure",
        },
        // =====================================================================
        // Group E (14): Shared-constant comparison rules, validation & ordering
        // =====================================================================
        Mutant {
            id: "e01_drop_validate_decl_once",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "    if !validated[idx]\n        && let Some(decl) = export.decl(id)\n    {",
            new: "    if false\n        && !validated[idx]\n        && let Some(decl) = export.decl(id)\n    {",
            why: "skip validate_decl_once level-param validation",
        },
        Mutant {
            id: "e02_drop_only_proof_val",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "        for &(_, p) in &only_proof {\n            self.val_p(p)?;\n        }",
            new: "        for &(_, _p) in &only_proof {}",
            why: "skip level-param validation of only_proof closure declarations",
        },
        Mutant {
            id: "e03_drop_only_stmt_val",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "        for &(_, s) in &only_stmt {\n            self.val_s(s)?;\n        }",
            new: "        for &(_, _s) in &only_stmt {}",
            why: "skip level-param validation of only_stmt closure declarations",
        },
        Mutant {
            id: "e04_dep_kind_mismatch",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "        if std::mem::discriminant(p_decl.kind()) != std::mem::discriminant(s_decl.kind()) {",
            new: "        if false && std::mem::discriminant(p_decl.kind()) != std::mem::discriminant(s_decl.kind()) {",
            why: "skip DepKindMismatch check in compare_shared_decl",
        },
        Mutant {
            id: "e05_dep_lp_mismatch",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "        if p_decl.level_params().len() != s_decl.level_params().len() {\n            return err(E::DepLevelParamsMismatch,",
            new: "        if false && p_decl.level_params().len() != s_decl.level_params().len() {\n            return err(E::DepLevelParamsMismatch,",
            why: "skip DepLevelParamsMismatch check in compare_shared_decl",
        },
        Mutant {
            id: "e06_dep_type_mismatch",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            return err(E::DepTypeMismatch, \"shared dependency type differs\");",
            new: "            let _ = err;\n            return Ok(());",
            why: "ignore DepTypeMismatch in compare_shared_decl",
        },
        Mutant {
            id: "e07_def_hints_before_value",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                if !self.exprs_equal(ProofExprId(*pv), StmtExprId(*sv), &p_lp, &s_lp) {\n                    return err(E::DefValueMismatch, \"shared def value differs\");\n                }\n                if ph != sh {\n                    return err(E::DefHintsMismatch, \"shared def hints differ\");\n                }",
            new: "                if ph != sh {\n                    return err(E::DefHintsMismatch, \"shared def hints differ\");\n                }\n                if !self.exprs_equal(ProofExprId(*pv), StmtExprId(*sv), &p_lp, &s_lp) {\n                    return err(E::DefValueMismatch, \"shared def value differs\");\n                }",
            why: "check DefHintsMismatch before DefValueMismatch",
        },
        Mutant {
            id: "e08_def_value_mismatch",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                if !self.exprs_equal(ProofExprId(*pv), StmtExprId(*sv), &p_lp, &s_lp) {\n                    return err(E::DefValueMismatch, \"shared def value differs\");\n                }",
            new: "                let _ = (pv, sv);\n                if false {\n                    return err(E::DefValueMismatch, \"shared def value differs\");\n                }",
            why: "skip DefValueMismatch check",
        },
        Mutant {
            id: "e09_def_hints_mismatch",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                if ph != sh {\n                    return err(E::DefHintsMismatch, \"shared def hints differ\");\n                }",
            new: "                let _ = (ph, sh);\n                if false {\n                    return err(E::DefHintsMismatch, \"shared def hints differ\");\n                }",
            why: "skip DefHintsMismatch check",
        },
        Mutant {
            id: "e10_opaque_value_mismatch",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            (DeclKind::Opaque { value: pv, .. }, DeclKind::Opaque { value: sv, .. })\n                if !self.exprs_equal(ProofExprId(*pv), StmtExprId(*sv), &p_lp, &s_lp) =>",
            new: "            (DeclKind::Opaque { .. }, DeclKind::Opaque { .. }) if false =>",
            why: "skip OpaqueValueMismatch check",
        },
        Mutant {
            id: "e11_inductive_mismatch",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                sk,\n            ) if !self.inductive_equal(pk, sk, &p_lp, &s_lp) => {",
            new: "                _sk,\n            ) if false => {",
            why: "skip InductiveMismatch check",
        },
        Mutant {
            id: "e12_quot_kind_mismatch",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            (DeclKind::Quot { kind: pk }, DeclKind::Quot { kind: sk }) if pk != sk => {",
            new: "            (DeclKind::Quot { .. }, DeclKind::Quot { .. }) if false => {",
            why: "skip QuotKindMismatch check",
        },
        Mutant {
            id: "e13_check_dep_set_diff_proof",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::CompareLib,
            timeout_secs: 30,
            old: "    if let Some(&(_, p)) = only_proof.first() {",
            new: "    if false && let Some(&(_, p)) = only_proof.first() {",
            why: "skip DepOnlyInProof defensive check",
        },
        Mutant {
            id: "e14_check_dep_set_diff_stmt",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::CompareLib,
            timeout_secs: 30,
            old: "    if let Some(&(_, s)) = only_stmt.first() {",
            new: "    if false && let Some(&(_, s)) = only_stmt.first() {",
            why: "skip DepOnlyInStatement defensive check",
        },
        // =====================================================================
        // Group F (7): Safe proposition rendering and KIND_TARGET_TYPE digest
        // =====================================================================
        Mutant {
            id: "f01_drop_binder_depth",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "    format!(\"{}#{depth}\", safe.as_str())",
            new: "    let _ = depth;\n    safe.as_str().to_owned()",
            why: "drop #{depth} suffix from rendered binder tags",
        },
        Mutant {
            id: "f02_early_push_binder_scope",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "                    stack.extend([\n                        Step::Str(\")\".into()),\n                        Step::Pop,\n                        Step::Expr(body),\n                        Step::Push(tag),\n                        Step::Str(sep.into()),\n                        Step::Expr(ty),\n                    ]);",
            new: "                    stack.extend([\n                        Step::Str(\")\".into()),\n                        Step::Pop,\n                        Step::Expr(body),\n                        Step::Str(sep.into()),\n                        Step::Expr(ty),\n                        Step::Push(tag),\n                    ]);",
            why: "push binder tag before rendering binder type",
        },
        Mutant {
            id: "f03_drop_bidi_unsafe_chars",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            | 0x2028..=0x202F | 0x205F..=0x2064 | 0x2066..=0x206F | 0x3000 | 0xFEFF",
            new: "            | 0x3000 | 0xFEFF",
            why: "drop Bidi/invisible range from is_display_unsafe_char",
        },
        Mutant {
            id: "f04_relax_id_shaped_hash",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "        && chars\n            .all(|c| !is_display_unsafe_char(c) && (c == '_' || c == '\\'' || c.is_alphanumeric()))",
            new: "        && chars\n            .all(|c| !is_display_unsafe_char(c) && (c == '_' || c == '\\'' || c == '#' || c.is_alphanumeric()))",
            why: "allow '#' in unquoted display id segments",
        },
        Mutant {
            id: "f05_drop_quoted_escape",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "        if ch == '\\\\' || ch == close {\n            w.push_char('\\\\');\n            w.push_char(ch);\n        } else if is_display_unsafe_char(ch) {",
            new: "        if is_display_unsafe_char(ch) {",
            why: "drop backslash and closing-delimiter escaping in write_escaped_quoted",
        },
        Mutant {
            id: "f06_kind_target_type_tag",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "const KIND_TARGET_TYPE: u8 = 0x06;",
            new: "const KIND_TARGET_TYPE: u8 = 0x04;",
            why: "collide KIND_TARGET_TYPE domain tag with KIND_DECL",
        },
        Mutant {
            id: "f07_target_type_drop_lp_len",
            file: "crates/krino-check/src/canon.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "    h.update(&[KIND_TARGET_TYPE]);\n    h.update(&(decl.level_params().len() as u64).to_le_bytes());\n    h.update(ty_d.as_bytes());",
            new: "    h.update(&[KIND_TARGET_TYPE]);\n    h.update(ty_d.as_bytes());",
            why: "drop levelParams arity from canonical_target_type_digest",
        },
        // =====================================================================
        // Group G (6): Pre-push hardening mutations (ground UF preservation,
        // reserved keywords, root Num prefix, error target, verified_shared)
        // =====================================================================
        Mutant {
            id: "g01_reset_ground_uf_per_decl",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "    fn reset_param_memo(&mut self) {\n        self.param_expr_uf.reset();\n        self.param_level_uf.reset();\n    }",
            new: "    fn reset_param_memo(&mut self) {\n        self.ground_expr_uf.reset();\n        self.param_expr_uf.reset();\n        self.param_level_uf.reset();\n    }",
            why: "reset ground_expr_uf on every declaration pair",
        },
        Mutant {
            id: "g02_drop_reserved_kw_guillemets",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            NameComponent::Str(s)\n                if is_display_id_shaped(s) && !(single && is_reserved_render_keyword(s)) =>",
            new: "            NameComponent::Str(s) if is_display_id_shaped(s) =>",
            why: "skip guillemets on single-segment reserved render keywords",
        },
        Mutant {
            id: "g03_drop_root_num_anon_prefix",
            file: "crates/krino-check/src/render.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            NameComponent::Num(n) => {\n                if i == 0 {\n                    w.push_str(\"[anonymous].\");\n                }\n                w.push_str(&n.to_string());\n            }",
            new: "            NameComponent::Num(n) => {\n                w.push_str(&n.to_string());\n            }",
            why: "drop [anonymous]. prefix on root numeric name components",
        },
        Mutant {
            id: "g04_drop_compare_error_target",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "    fn with_target(mut self, target: BoundedText) -> Self {\n        self.target = Some(target);\n        self\n    }",
            new: "    fn with_target(self, _target: BoundedText) -> Self {\n        self\n    }",
            why: "omit CompareError::target attribution",
        },
        Mutant {
            id: "g05a_verified_shared_no_store",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            if !self.verified_shared[jid.0 as usize] {\n                self.compare_shared_decl(p, s)?;\n                self.verified_shared[jid.0 as usize] = true;\n            }",
            new: "            if !self.verified_shared[jid.0 as usize] {\n                self.compare_shared_decl(p, s)?;\n            }",
            why: "never mark verified_shared after checking shared constant",
        },
        Mutant {
            id: "g05b_verified_shared_wrong_id",
            file: "crates/krino-check/src/compare.rs",
            suite: Suite::Compare,
            timeout_secs: 30,
            old: "            if !self.verified_shared[jid.0 as usize] {\n                self.compare_shared_decl(p, s)?;\n                self.verified_shared[jid.0 as usize] = true;\n            }",
            new: "            if !self.verified_shared[p.0.raw() as usize] {\n                self.compare_shared_decl(p, s)?;\n                self.verified_shared[s.0.raw() as usize] = true;\n            }",
            why: "index verified_shared by side-local NameId instead of JointNameId",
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

    const AXIOM_ARGS: &[&str] = &[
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

    fn run_suite(
        work: &Path,
        crates_target: &Path,
        suite: Suite,
        timeout_secs: u64,
    ) -> (Verdict, String) {
        match suite {
            Suite::AxiomIntegration => run_cargo(work, crates_target, AXIOM_ARGS, timeout_secs),
            Suite::CompareLib => run_cargo(work, crates_target, COMPARE_LIB_ARGS, timeout_secs),
            Suite::Compare => {
                let (v, d) = run_cargo(work, crates_target, COMPARE_INT_ARGS, timeout_secs);
                if matches!(v, Verdict::Survived) {
                    run_cargo(work, crates_target, COMPARE_LIB_ARGS, timeout_secs)
                } else {
                    (v, d)
                }
            }
        }
    }

    pub(super) fn run_all() {
        let root = repo_root();
        let work =
            std::env::temp_dir().join(format!("krino-stmt-compare-mut-{}", std::process::id()));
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
            ("check_axiom_integration", AXIOM_ARGS),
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
            let (verdict, detail) =
                run_suite(&work, &crates_target, mutant.suite, mutant.timeout_secs);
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
            "\nSTMT_COMPARE_MUTATION_REPORT_START\n{summary}\n{}\nSTMT_COMPARE_MUTATION_REPORT_END\n",
            lines.join("\n")
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn run_statement_compare_mutations() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    linux_probe::run_all();
}
