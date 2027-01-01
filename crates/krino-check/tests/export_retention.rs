#![forbid(unsafe_code)]

//! Tests for single-pass export content retention (`parse_export_stream`) and
//! digest-verified `CheckedHandoff` loading.

use std::cmp::Ordering;
use std::fs;
use std::io::{BufReader, Cursor};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use krino_check::export::{
    BinderInfo, DeclKind, ExportErrorKind, ExportLimits, ExportLoadErrorKind, ExprNode, LevelId,
    LevelNode, NameComponent, NameId, NameNode, QuotKind, ReducibilityHints, load_handoff_exports,
    load_proof_from_handoff, load_statement_from_handoff, parse_export_stream,
    validate_export_stream,
};
use krino_check::seal::{SealBundleRequest, SealErrorKind, open_for_check, seal_export_bundle};
use krino_check::sha256::sha256;
use krino_check::whitelist::{
    EXPORTER_NAME, EXPORTER_VERSION, ExportHeader, FORMAT_VERSION, LEAN_GITHASH, LEAN_VERSION,
};

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let pid = std::process::id();
        for _ in 0..1024 {
            let n = SEQ.fetch_add(1, AtomicOrdering::Relaxed);
            let p = std::env::temp_dir().join(format!("{prefix}-{pid}-{n}"));
            match fs::create_dir(&p) {
                Ok(()) => return Self(p),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("create temp dir {}: {e}", p.display()),
            }
        }
        panic!("temp dir exhausted");
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn header_line() -> String {
    format!(
        "{{\"meta\":{{\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}},\
         \"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\
         \"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}}}}}\n"
    )
}

fn export_with(lines: &[&str]) -> String {
    let mut out = header_line();
    for line in lines {
        out.push_str(line);
        out.push('\n');
    }
    out
}

#[test]
fn parse_export_stream_retains_all_format_3_1_0_tables_and_matches_validator() {
    let data = export_with(&[
        // Include a duplicate raw name index (`in: 24` repeating `Nat`) to verify
        // canonical deduplication preserves raw `name_count` while keeping dense NameIds.
        r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"Nat"}}"#,
        r#"{"in":3,"str":{"pre":2,"str":"zero"}}"#,
        r#"{"in":4,"str":{"pre":2,"str":"rec"}}"#,
        r#"{"in":5,"str":{"pre":0,"str":"Char"}}"#,
        r#"{"in":6,"str":{"pre":5,"str":"ofNat"}}"#,
        r#"{"in":7,"str":{"pre":0,"str":"String"}}"#,
        r#"{"in":8,"str":{"pre":7,"str":"ofList"}}"#,
        r#"{"in":9,"str":{"pre":0,"str":"Quot"}}"#,
        r#"{"in":10,"str":{"pre":9,"str":"mk"}}"#,
        r#"{"in":11,"str":{"pre":9,"str":"lift"}}"#,
        r#"{"in":12,"str":{"pre":9,"str":"ind"}}"#,
        r#"{"in":13,"str":{"pre":0,"str":"Ax"}}"#,
        r#"{"in":14,"str":{"pre":0,"str":"Def1"}}"#,
        r#"{"in":15,"str":{"pre":0,"str":"Def2"}}"#,
        r#"{"in":16,"str":{"pre":0,"str":"Def3"}}"#,
        r#"{"in":17,"str":{"pre":0,"str":"Opq"}}"#,
        r#"{"in":18,"str":{"pre":0,"str":"_private"}}"#,
        r#"{"in":19,"str":{"pre":18,"str":"M"}}"#,
        r#"{"in":20,"num":{"pre":19,"i":0}}"#,
        r#"{"in":21,"str":{"pre":20,"str":"Thm"}}"#,
        r#"{"in":22,"str":{"pre":0,"str":"Box"}}"#,
        r#"{"in":23,"str":{"pre":22,"str":"mk"}}"#,
        r#"{"in":24,"str":{"pre":0,"str":"Nat"}}"#,
        r#"{"in":25,"str":{"pre":0,"str":"LamDef"}}"#,
        r#"{"in":26,"str":{"pre":0,"str":"LamInst"}}"#,
        r#"{"in":27,"str":{"pre":0,"str":"LetNondep"}}"#,
        r#"{"in":28,"str":{"pre":0,"str":"v"}}"#,
        // Child names built on duplicate parent `in: 24` ("Nat") must canonicalize their parent.
        r#"{"in":29,"str":{"pre":24,"str":"zero"}}"#,
        r#"{"in":30,"str":{"pre":24,"str":"fresh"}}"#,
        r#"{"il":1,"succ":0}"#,
        r#"{"il":2,"param":1}"#,
        r#"{"il":3,"max":[1,2]}"#,
        r#"{"il":4,"imax":[0,2]}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"sort":1}"#,
        r#"{"ie":2,"bvar":0}"#,
        r#"{"ie":3,"const":{"name":24,"us":[]}}"#,
        r#"{"ie":4,"const":{"name":3,"us":[]}}"#,
        r#"{"ie":5,"app":{"fn":3,"arg":4}}"#,
        r#"{"ie":6,"bvar":5}"#,
        r#"{"ie":7,"lam":{"name":1,"type":0,"body":6,"binderInfo":"default"}}"#,
        r#"{"ie":8,"forallE":{"name":1,"type":1,"body":0,"binderInfo":"implicit"}}"#,
        r#"{"ie":9,"forallE":{"name":2,"type":1,"body":6,"binderInfo":"strictImplicit"}}"#,
        r#"{"ie":10,"lam":{"name":3,"type":0,"body":6,"binderInfo":"instImplicit"}}"#,
        r#"{"ie":11,"letE":{"name":2,"type":0,"value":2,"body":6,"nondep":false}}"#,
        r#"{"ie":12,"letE":{"name":3,"type":1,"value":6,"body":2,"nondep":true}}"#,
        r#"{"ie":13,"natVal":"0"}"#,
        r#"{"ie":14,"natVal":"147573952589676412927"}"#,
        r#"{"ie":15,"strVal":"hello"}"#,
        r#"{"ie":16,"const":{"name":22,"us":[2,3,4]}}"#,
        r#"{"ie":17,"proj":{"typeName":22,"idx":7,"struct":6}}"#,
        r#"{"inductive":{"types":[{"name":2,"levelParams":[],"type":1,"numParams":0,"numIndices":0,"all":[2],"ctors":[3],"numNested":0,"isRec":true,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":3,"levelParams":[1],"type":3,"induct":2,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":4,"levelParams":[1,28],"type":5,"all":[2],"numParams":1,"numIndices":2,"numMotives":3,"numMinors":4,"rules":[{"ctor":3,"nfields":5,"rhs":4}],"k":true,"isUnsafe":false}]}}"#,
        r#"{"inductive":{"types":[{"name":22,"levelParams":[1,28],"type":1,"numParams":1,"numIndices":2,"all":[22],"ctors":[23],"numNested":3,"isRec":false,"isReflexive":true,"isUnsafe":false}],"ctors":[{"name":23,"levelParams":[1,28],"type":16,"induct":22,"cidx":1,"numParams":2,"numFields":3,"isUnsafe":false}],"recs":[]}}"#,
        r#"{"axiom":{"name":6,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"axiom":{"name":8,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"quot":{"name":9,"levelParams":[1,28],"type":0,"kind":"type"}}"#,
        r#"{"quot":{"name":10,"levelParams":[1,28],"type":0,"kind":"ctor"}}"#,
        r#"{"quot":{"name":11,"levelParams":[1,28],"type":0,"kind":"lift"}}"#,
        r#"{"quot":{"name":12,"levelParams":[1,28],"type":0,"kind":"ind"}}"#,
        r#"{"axiom":{"name":13,"levelParams":[28,1],"type":8,"isUnsafe":false}}"#,
        r#"{"def":{"name":14,"levelParams":[1],"type":0,"value":13,"hints":"opaque","safety":"safe","all":[14,15]}}"#,
        r#"{"def":{"name":15,"levelParams":[1,28],"type":1,"value":14,"hints":"abbrev","safety":"safe","all":[14,15]}}"#,
        r#"{"def":{"name":16,"levelParams":[28],"type":0,"value":15,"hints":{"regular":42},"safety":"safe","all":[16]}}"#,
        r#"{"opaque":{"name":17,"levelParams":[28,1],"type":0,"value":17,"all":[17],"isUnsafe":false}}"#,
        r#"{"thm":{"name":21,"levelParams":[1,28],"type":9,"value":11,"all":[21]}}"#,
        r#"{"thm":{"name":25,"levelParams":[1],"type":0,"value":7,"all":[25]}}"#,
        r#"{"thm":{"name":26,"levelParams":[28],"type":0,"value":10,"all":[26]}}"#,
        r#"{"thm":{"name":27,"levelParams":[1,28],"type":0,"value":12,"all":[27]}}"#,
    ]);

    let targets = ["_private.M.0.Thm", "Def3", "Opq"];
    let mut r1 = BufReader::new(Cursor::new(data.as_bytes()));
    let validated = validate_export_stream(&mut r1, &targets, ExportLimits::default()).unwrap();
    let mut r2 = BufReader::new(Cursor::new(data.as_bytes()));
    let parsed = parse_export_stream(&mut r2, &targets, ExportLimits::default()).unwrap();

    // Summary is bit-for-bit identical.
    assert_eq!(parsed.summary(), &validated);
    assert_eq!(parsed.summary().header, ExportHeader::expected());
    assert_eq!(parsed.summary().name_count, 30);
    // 28 unique non-anonymous names (`in: 24` duplicates `Nat`, `in: 29` duplicates `Nat.zero`)
    // plus NameId::ANONYMOUS = 29 unique entries.
    assert_eq!(parsed.unique_name_count(), 29);
    assert_eq!(parsed.name(NameId::ANONYMOUS), &NameNode::Anonymous);
    assert_eq!(parsed.targets().len(), 3);

    // Child under duplicate parent `in: 24` ("Nat") must carry canonical parent `nat_id`.
    let nat_fresh_id = parsed
        .lookup_name(&[NameComponent::Str("Nat"), NameComponent::Str("fresh")])
        .unwrap();
    assert_eq!(
        parsed.name_components(nat_fresh_id),
        vec![NameComponent::Str("Nat"), NameComponent::Str("fresh")]
    );
    assert_eq!(
        parsed.name(nat_fresh_id),
        &NameNode::Str {
            parent: parsed.lookup_name(&[NameComponent::Str("Nat")]).unwrap(),
            seg: "fresh".to_owned(),
        }
    );

    // Duplicate `in: 24` ("Nat") resolves to the exact same canonical NameId as `in: 2`.
    let u_id = parsed.lookup_name(&[NameComponent::Str("u")]).unwrap();
    let v_id = parsed.lookup_name(&[NameComponent::Str("v")]).unwrap();
    let nat_id = parsed.lookup_name(&[NameComponent::Str("Nat")]).unwrap();
    let nat_zero_id = parsed
        .lookup_name(&[NameComponent::Str("Nat"), NameComponent::Str("zero")])
        .unwrap();
    let nat_rec_id = parsed
        .lookup_name(&[NameComponent::Str("Nat"), NameComponent::Str("rec")])
        .unwrap();
    assert_eq!(parsed.implicit_nat(), Some(nat_id));
    assert_eq!(
        parsed.implicit_char_of_nat(),
        parsed.lookup_name(&[NameComponent::Str("Char"), NameComponent::Str("ofNat")])
    );
    assert_eq!(
        parsed.implicit_string_of_list(),
        parsed.lookup_name(&[NameComponent::Str("String"), NameComponent::Str("ofList")])
    );

    // Expression 3 used raw index 24; retained Const must carry canonical `nat_id`.
    let nat_zero_decl = parsed.decl(nat_zero_id).unwrap();
    assert_eq!(nat_zero_decl.level_params(), &[u_id]);
    assert_eq!(nat_zero_decl.ty().raw(), 3);
    let ExprNode::Const {
        name: e3_name,
        levels: e3_levels,
    } = parsed.expr(nat_zero_decl.ty())
    else {
        panic!("expected Const at ie:3");
    };
    assert_eq!(e3_name, nat_id);
    assert!(e3_levels.is_empty());

    // Verify target NameIds and numeric segment expansion.
    let thm_id = parsed.targets()[0];
    let def3_id = parsed.targets()[1];
    let opq_id = parsed.targets()[2];
    assert_eq!(
        parsed.name_components(thm_id),
        vec![
            NameComponent::Str("_private"),
            NameComponent::Str("M"),
            NameComponent::Num(0),
            NameComponent::Str("Thm"),
        ]
    );
    assert_eq!(parsed.resolve_target("_private.M.0.Thm"), Some(thm_id));

    // Verify level table (Zero, Succ, Param, Max, Imax).
    assert_eq!(parsed.level_count(), 5);
    assert_eq!(parsed.level(LevelId::ZERO), LevelNode::Zero);
    let nat_decl = parsed.decl(nat_id).unwrap();
    assert!(nat_decl.level_params().is_empty());
    let l1 = match parsed.expr(nat_decl.ty()) {
        ExprNode::Sort(lid) => lid,
        other => panic!("expected Sort, got {other:?}"),
    };
    assert_eq!(l1.raw(), 1);
    assert_eq!(parsed.level(l1), LevelNode::Succ(LevelId::ZERO));

    // Verify Nat inductive block (including types, ctors, AND recs) and non-symmetric flags.
    let nat_block_id = nat_decl.inductive_block().unwrap();
    let nat_block = parsed.inductive_block(nat_block_id);
    assert_eq!(nat_block.types(), &[nat_id]);
    assert_eq!(nat_block.ctors(), &[nat_zero_id]);
    assert_eq!(nat_block.recs(), &[nat_rec_id]);
    match nat_decl.kind() {
        DeclKind::InductiveType {
            block,
            num_params,
            num_indices,
            all,
            ctors,
            num_nested,
            is_rec,
            is_reflexive,
        } => {
            assert_eq!(*block, nat_block_id);
            assert_eq!((*num_params, *num_indices, *num_nested), (0, 0, 0));
            assert_eq!(all, &[nat_id]);
            assert_eq!(ctors, &[nat_zero_id]);
            assert!(*is_rec && !*is_reflexive);
        }
        other => panic!("expected InductiveType for Nat, got {other:?}"),
    }

    // Verify Box inductive metadata, non-zero ctor fields, and const levels (Param, Max, Imax).
    let box_id = parsed.lookup_name(&[NameComponent::Str("Box")]).unwrap();
    let box_mk_id = parsed
        .lookup_name(&[NameComponent::Str("Box"), NameComponent::Str("mk")])
        .unwrap();
    let box_decl = parsed.decl(box_id).unwrap();
    assert_eq!(box_decl.level_params(), &[u_id, v_id]);
    let box_block_id = box_decl.inductive_block().unwrap();
    assert_ne!(box_block_id, nat_block_id);
    let box_block = parsed.inductive_block(box_block_id);
    assert_eq!(box_block.types(), &[box_id]);
    assert_eq!(box_block.ctors(), &[box_mk_id]);
    assert!(box_block.recs().is_empty());
    match box_decl.kind() {
        DeclKind::InductiveType {
            block,
            num_params,
            num_indices,
            num_nested,
            is_rec,
            is_reflexive,
            ctors,
            all,
        } => {
            assert_eq!(*block, box_block_id);
            assert_eq!((*num_params, *num_indices, *num_nested), (1, 2, 3));
            assert!(!*is_rec && *is_reflexive);
            assert_eq!(ctors, &[box_mk_id]);
            assert_eq!(all, &[box_id]);
        }
        other => panic!("expected InductiveType, got {other:?}"),
    }
    let box_mk_decl = parsed.decl(box_mk_id).unwrap();
    assert_eq!(box_mk_decl.level_params(), &[u_id, v_id]);
    assert_eq!(box_mk_decl.inductive_block(), Some(box_block_id));
    match box_mk_decl.kind() {
        DeclKind::InductiveCtor {
            block,
            induct,
            cidx,
            num_params,
            num_fields,
        } => {
            assert_eq!(*block, box_block_id);
            assert_eq!(*induct, box_id);
            assert_eq!((*cidx, *num_params, *num_fields), (1, 2, 3));
        }
        other => panic!("expected InductiveCtor, got {other:?}"),
    }
    let ExprNode::Const {
        name: ie16_name,
        levels: ie16_levels,
    } = parsed.expr(box_mk_decl.ty())
    else {
        panic!("expected Const at ie:16");
    };
    assert_eq!(ie16_name, box_id);
    assert_eq!(ie16_levels.len(), 3);
    let ls = parsed.const_levels(ie16_levels);
    assert_eq!(parsed.level(ls[0]), LevelNode::Param(u_id));
    assert_eq!(parsed.level(ls[1]), LevelNode::Max(l1, ls[0]));
    assert_eq!(parsed.level(ls[2]), LevelNode::Imax(LevelId::ZERO, ls[0]));

    // Verify Nat.rec exact App { func, arg }, distinct metadata counts, rule retention, and level_params.
    let nat_rec_decl = parsed.decl(nat_rec_id).unwrap();
    assert_eq!(nat_rec_decl.level_params(), &[u_id, v_id]);
    assert_eq!(nat_rec_decl.inductive_block(), Some(nat_block_id));
    match parsed.expr(nat_rec_decl.ty()) {
        ExprNode::App { func, arg } => {
            assert_eq!(func.raw(), 3);
            assert_eq!(arg.raw(), 4);
        }
        other => panic!("expected App at ie:5, got {other:?}"),
    }
    match nat_rec_decl.kind() {
        DeclKind::InductiveRec {
            block,
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
        } => {
            assert_eq!(*block, nat_block_id);
            assert_eq!(all, &[nat_id]);
            assert_eq!(
                (*num_params, *num_indices, *num_motives, *num_minors),
                (1, 2, 3, 4)
            );
            assert!(*k);
            assert_eq!(rules.len(), 1);
            assert_eq!(rules[0].ctor(), nat_zero_id);
            assert_eq!(rules[0].nfields(), 5);
            assert_eq!(rules[0].rhs().raw(), 4);
        }
        other => panic!("expected InductiveRec, got {other:?}"),
    }

    // Verify all 4 Quot kinds and their level_params.
    for (comps, expected) in [
        (vec![NameComponent::Str("Quot")], QuotKind::Type),
        (
            vec![NameComponent::Str("Quot"), NameComponent::Str("mk")],
            QuotKind::Ctor,
        ),
        (
            vec![NameComponent::Str("Quot"), NameComponent::Str("lift")],
            QuotKind::Lift,
        ),
        (
            vec![NameComponent::Str("Quot"), NameComponent::Str("ind")],
            QuotKind::Ind,
        ),
    ] {
        let id = parsed.lookup_name(&comps).unwrap();
        let decl = parsed.decl(id).unwrap();
        assert_eq!(decl.level_params(), &[u_id, v_id]);
        assert_eq!(decl.kind(), &DeclKind::Quot { kind: expected });
    }

    // Verify Def hints + literal pools + exact level_params/all + Opaque proj + Thm letE + Axiom forallE.
    let def1_id = parsed.lookup_name(&[NameComponent::Str("Def1")]).unwrap();
    let def2_id = parsed.lookup_name(&[NameComponent::Str("Def2")]).unwrap();
    let def1 = parsed.decl(def1_id).unwrap();
    let def2 = parsed.decl(def2_id).unwrap();
    let def3 = parsed.decl(def3_id).unwrap();
    let opq = parsed.decl(opq_id).unwrap();
    let ax = parsed
        .decl(parsed.lookup_name(&[NameComponent::Str("Ax")]).unwrap())
        .unwrap();
    let thm = parsed.decl(thm_id).unwrap();

    assert_eq!(def1.level_params(), &[u_id]);
    assert_eq!(def1.ty().raw(), 0);
    match def1.kind() {
        DeclKind::Def { value, hints, all } => {
            assert_eq!(*hints, ReducibilityHints::Opaque);
            assert_eq!(all, &[def1_id, def2_id]);
            let ExprNode::NatVal(lit) = parsed.expr(*value) else {
                panic!("expected NatVal");
            };
            assert_eq!(parsed.nat_val(lit), "0");
        }
        other => panic!("expected Def, got {other:?}"),
    }
    assert_eq!(def2.level_params(), &[u_id, v_id]);
    assert_eq!(def2.ty().raw(), 1);
    match def2.kind() {
        DeclKind::Def { value, hints, all } => {
            assert_eq!(*hints, ReducibilityHints::Abbrev);
            assert_eq!(all, &[def1_id, def2_id]);
            let ExprNode::NatVal(lit) = parsed.expr(*value) else {
                panic!("expected NatVal");
            };
            assert_eq!(parsed.nat_val(lit), "147573952589676412927");
        }
        other => panic!("expected Def, got {other:?}"),
    }
    assert_eq!(def3.level_params(), &[v_id]);
    assert_eq!(def3.ty().raw(), 0);
    match def3.kind() {
        DeclKind::Def { value, hints, all } => {
            assert_eq!(*hints, ReducibilityHints::Regular(42));
            assert_eq!(all, &[def3_id]);
            let ExprNode::StrVal(lit) = parsed.expr(*value) else {
                panic!("expected StrVal");
            };
            assert_eq!(parsed.str_val(lit), "hello");
        }
        other => panic!("expected Def, got {other:?}"),
    }
    assert_eq!(opq.level_params(), &[v_id, u_id]);
    assert_eq!(opq.ty().raw(), 0);
    match opq.kind() {
        DeclKind::Opaque { value, all } => {
            assert_eq!(all, &[opq_id]);
            let ExprNode::Proj {
                type_name,
                idx,
                struct_expr,
            } = parsed.expr(*value)
            else {
                panic!("expected Proj");
            };
            assert_eq!(type_name, box_id);
            assert_eq!(idx, 7);
            assert_eq!(struct_expr.raw(), 6);
            assert_eq!(parsed.expr(struct_expr), ExprNode::BVar(5));
        }
        other => panic!("expected Opaque, got {other:?}"),
    }
    assert_eq!(ax.level_params(), &[v_id, u_id]);
    assert_eq!(ax.kind(), &DeclKind::Axiom);
    match parsed.expr(ax.ty()) {
        ExprNode::ForallE {
            name,
            ty,
            body,
            info,
        } => {
            assert_eq!(name, u_id);
            assert_eq!(ty.raw(), 1);
            assert_eq!(body.raw(), 0);
            assert_eq!(info, BinderInfo::Implicit);
        }
        other => panic!("expected ForallE at ie:8, got {other:?}"),
    }
    assert_eq!(thm.level_params(), &[u_id, v_id]);
    match thm.kind() {
        DeclKind::Thm { value, all } => {
            assert_eq!(all, &[thm_id]);
            match parsed.expr(thm.ty()) {
                ExprNode::ForallE {
                    name,
                    ty,
                    body,
                    info,
                } => {
                    assert_eq!(name, nat_id);
                    assert_eq!(ty.raw(), 1);
                    assert_eq!(body.raw(), 6);
                    assert_eq!(info, BinderInfo::StrictImplicit);
                }
                other => panic!("expected ForallE at ie:9, got {other:?}"),
            }
            match parsed.expr(*value) {
                ExprNode::LetE {
                    name,
                    ty,
                    value: let_val,
                    body,
                    nondep,
                } => {
                    assert_eq!(name, nat_id);
                    assert_eq!(ty.raw(), 0);
                    assert_eq!(let_val.raw(), 2);
                    assert_eq!(parsed.expr(let_val), ExprNode::BVar(0));
                    assert_eq!(body.raw(), 6);
                    assert_eq!(parsed.expr(body), ExprNode::BVar(5));
                    assert!(!nondep);
                }
                other => panic!("expected LetE at ie:11, got {other:?}"),
            }
        }
        other => panic!("expected Thm, got {other:?}"),
    }

    // Verify Lam (Default & InstImplicit) and LetE (nondep = true) with exact field assertions.
    let lam_def_id = parsed.lookup_name(&[NameComponent::Str("LamDef")]).unwrap();
    let lam_inst_id = parsed
        .lookup_name(&[NameComponent::Str("LamInst")])
        .unwrap();
    let let_nd_id = parsed
        .lookup_name(&[NameComponent::Str("LetNondep")])
        .unwrap();
    let lam_def = parsed.decl(lam_def_id).unwrap();
    let lam_inst = parsed.decl(lam_inst_id).unwrap();
    let let_nd = parsed.decl(let_nd_id).unwrap();

    assert_eq!(lam_def.level_params(), &[u_id]);
    match lam_def.kind() {
        DeclKind::Thm { value, all } => {
            assert_eq!(all, &[lam_def_id]);
            match parsed.expr(*value) {
                ExprNode::Lam {
                    name,
                    ty,
                    body,
                    info,
                } => {
                    assert_eq!(name, u_id);
                    assert_eq!(ty.raw(), 0);
                    assert_eq!(body.raw(), 6);
                    assert_eq!(info, BinderInfo::Default);
                }
                other => panic!("expected Lam at ie:7, got {other:?}"),
            }
        }
        other => panic!("expected Thm, got {other:?}"),
    }

    assert_eq!(lam_inst.level_params(), &[v_id]);
    match lam_inst.kind() {
        DeclKind::Thm { value, all } => {
            assert_eq!(all, &[lam_inst_id]);
            match parsed.expr(*value) {
                ExprNode::Lam {
                    name,
                    ty,
                    body,
                    info,
                } => {
                    assert_eq!(name, nat_zero_id);
                    assert_eq!(ty.raw(), 0);
                    assert_eq!(body.raw(), 6);
                    assert_eq!(info, BinderInfo::InstImplicit);
                }
                other => panic!("expected Lam at ie:10, got {other:?}"),
            }
        }
        other => panic!("expected Thm, got {other:?}"),
    }

    assert_eq!(let_nd.level_params(), &[u_id, v_id]);
    match let_nd.kind() {
        DeclKind::Thm { value, all } => {
            assert_eq!(all, &[let_nd_id]);
            match parsed.expr(*value) {
                ExprNode::LetE {
                    name,
                    ty,
                    value: let_val,
                    body,
                    nondep,
                } => {
                    assert_eq!(name, nat_zero_id);
                    assert_eq!(ty.raw(), 1);
                    assert_eq!(let_val.raw(), 6);
                    assert_eq!(body.raw(), 2);
                    assert!(nondep);
                }
                other => panic!("expected LetE at ie:12, got {other:?}"),
            }
        }
        other => panic!("expected Thm, got {other:?}"),
    }

    // 17 declaration records in stream -> 20 individual constant decls (2 blocks expand to 3 + 2 = 5).
    assert_eq!(parsed.summary().declaration_count, 17);
    assert_eq!(parsed.decls().len(), 20);
    let min_heap = parsed.expr_count() * std::mem::size_of::<ExprNode>()
        + parsed.level_count() * std::mem::size_of::<LevelNode>()
        + parsed.unique_name_count() * std::mem::size_of::<NameNode>()
        + "147573952589676412927".len()
        + "hello".len();
    assert!(
        parsed.estimated_heap_bytes() >= min_heap,
        "estimated_heap_bytes {} < lower bound {min_heap}",
        parsed.estimated_heap_bytes()
    );

    // Name-dominated export (1,000 distinct names, 1 expr, 1 axiom) distinguishes the
    // hashbrown load-factor bucket calculation from an unexpanded capacity estimate.
    let mut name_lines = Vec::with_capacity(1003);
    let mut total_str_bytes = 0usize;
    for i in 1..=1000usize {
        let seg = format!("n{i:04}");
        total_str_bytes += seg.len();
        name_lines.push(format!(r#"{{"in":{i},"str":{{"pre":0,"str":"{seg}"}}}}"#));
    }
    name_lines.push(r#"{"ie":0,"sort":0}"#.to_string());
    name_lines
        .push(r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.to_string());
    let name_refs: Vec<&str> = name_lines.iter().map(String::as_str).collect();
    let name_heavy = export_with(&name_refs);
    let mut r_nh = BufReader::new(Cursor::new(name_heavy.as_bytes()));
    let parsed_nh = parse_export_stream(&mut r_nh, &["n0001"], ExportLimits::default()).unwrap();
    // 1,000 intern entries -> 2,048 hashbrown buckets (41 B/bucket with ctrl byte);
    // 1,001 NameNodes (32 B each) + string bytes.
    let min_name_dominated = 2048 * 41 + 1001 * std::mem::size_of::<NameNode>() + total_str_bytes;
    assert!(
        parsed_nh.estimated_heap_bytes() >= min_name_dominated,
        "name-dominated estimated_heap_bytes {} < {min_name_dominated}",
        parsed_nh.estimated_heap_bytes()
    );
}

#[test]
fn parse_export_stream_retains_mutual_inductive_block() {
    let data = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"Even"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"Odd"}}"#,
        r#"{"in":3,"str":{"pre":1,"str":"zero"}}"#,
        r#"{"in":4,"str":{"pre":1,"str":"succ"}}"#,
        r#"{"in":5,"str":{"pre":2,"str":"succ"}}"#,
        r#"{"in":6,"str":{"pre":1,"str":"rec"}}"#,
        r#"{"in":7,"str":{"pre":2,"str":"rec"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
        r#"{"ie":2,"const":{"name":2,"us":[]}}"#,
        r#"{"ie":3,"app":{"fn":1,"arg":2}}"#,
        r#"{"ie":4,"app":{"fn":2,"arg":1}}"#,
        r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1,2],"ctors":[3,4],"numNested":0,"isRec":true,"isReflexive":false,"isUnsafe":false},{"name":2,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1,2],"ctors":[5],"numNested":0,"isRec":true,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":3,"levelParams":[],"type":1,"induct":1,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false},{"name":4,"levelParams":[],"type":3,"induct":1,"cidx":1,"numParams":0,"numFields":1,"isUnsafe":false},{"name":5,"levelParams":[],"type":4,"induct":2,"cidx":0,"numParams":0,"numFields":1,"isUnsafe":false}],"recs":[{"name":6,"levelParams":[],"type":3,"all":[1,2],"numParams":0,"numIndices":0,"numMotives":2,"numMinors":3,"rules":[{"ctor":3,"nfields":0,"rhs":1},{"ctor":4,"nfields":1,"rhs":2}],"k":false,"isUnsafe":false},{"name":7,"levelParams":[],"type":4,"all":[1,2],"numParams":0,"numIndices":0,"numMotives":2,"numMinors":3,"rules":[{"ctor":5,"nfields":1,"rhs":3}],"k":false,"isUnsafe":false}]}}"#,
    ]);
    let mut r = BufReader::new(Cursor::new(data.as_bytes()));
    let parsed = parse_export_stream(&mut r, &["Even", "Odd"], ExportLimits::default()).unwrap();

    let even = parsed.lookup_name(&[NameComponent::Str("Even")]).unwrap();
    let odd = parsed.lookup_name(&[NameComponent::Str("Odd")]).unwrap();
    let even_zero = parsed
        .lookup_name(&[NameComponent::Str("Even"), NameComponent::Str("zero")])
        .unwrap();
    let even_succ = parsed
        .lookup_name(&[NameComponent::Str("Even"), NameComponent::Str("succ")])
        .unwrap();
    let odd_succ = parsed
        .lookup_name(&[NameComponent::Str("Odd"), NameComponent::Str("succ")])
        .unwrap();
    let even_rec = parsed
        .lookup_name(&[NameComponent::Str("Even"), NameComponent::Str("rec")])
        .unwrap();
    let odd_rec = parsed
        .lookup_name(&[NameComponent::Str("Odd"), NameComponent::Str("rec")])
        .unwrap();

    let block_id = parsed.decl(even).unwrap().inductive_block().unwrap();
    for nid in [even, odd, even_zero, even_succ, odd_succ, even_rec, odd_rec] {
        assert_eq!(parsed.decl(nid).unwrap().inductive_block(), Some(block_id));
    }
    let block = parsed.inductive_block(block_id);
    assert_eq!(block.types(), &[even, odd]);
    assert_eq!(block.ctors(), &[even_zero, even_succ, odd_succ]);
    assert_eq!(block.recs(), &[even_rec, odd_rec]);

    match parsed.decl(even_succ).unwrap().kind() {
        DeclKind::InductiveCtor {
            induct,
            cidx,
            num_fields,
            ..
        } => {
            assert_eq!(*induct, even);
            assert_eq!((*cidx, *num_fields), (1, 1));
        }
        other => panic!("expected InductiveCtor, got {other:?}"),
    }
    match parsed.decl(odd_succ).unwrap().kind() {
        DeclKind::InductiveCtor {
            induct,
            cidx,
            num_fields,
            ..
        } => {
            assert_eq!(*induct, odd);
            assert_eq!((*cidx, *num_fields), (0, 1));
        }
        other => panic!("expected InductiveCtor, got {other:?}"),
    }
    match parsed.decl(even).unwrap().kind() {
        DeclKind::InductiveType { all, ctors, .. } => {
            assert_eq!(all, &[even, odd]);
            assert_eq!(ctors, &[even_zero, even_succ]);
        }
        other => panic!("expected InductiveType for Even, got {other:?}"),
    }
    match parsed.decl(odd).unwrap().kind() {
        DeclKind::InductiveType { all, ctors, .. } => {
            assert_eq!(all, &[even, odd]);
            assert_eq!(ctors, &[odd_succ]);
        }
        other => panic!("expected InductiveType for Odd, got {other:?}"),
    }
    match parsed.decl(even_rec).unwrap().kind() {
        DeclKind::InductiveRec { all, rules, .. } => {
            assert_eq!(all, &[even, odd]);
            assert_eq!(rules.len(), 2);
            assert_eq!(rules[0].ctor(), even_zero);
            assert_eq!(rules[0].rhs().raw(), 1);
            assert_eq!(rules[1].ctor(), even_succ);
            assert_eq!(rules[1].nfields(), 1);
            assert_eq!(rules[1].rhs().raw(), 2);
        }
        other => panic!("expected InductiveRec, got {other:?}"),
    }
    match parsed.decl(odd_rec).unwrap().kind() {
        DeclKind::InductiveRec { all, rules, .. } => {
            assert_eq!(all, &[even, odd]);
            assert_eq!(rules.len(), 1);
            assert_eq!(rules[0].ctor(), odd_succ);
            assert_eq!(rules[0].nfields(), 1);
            assert_eq!(rules[0].rhs().raw(), 3);
        }
        other => panic!("expected InductiveRec for odd_rec, got {other:?}"),
    }
    let decl_names: Vec<NameId> = parsed.decls().iter().map(|d| d.name()).collect();
    assert_eq!(
        decl_names,
        vec![even, odd, even_zero, even_succ, odd_succ, even_rec, odd_rec]
    );
}

#[test]
fn canonical_names_distinguish_dotted_string_segments_and_numeric_vs_string_segments() {
    let data = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"a"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"b"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"a.b"}}"#,
        r#"{"in":4,"num":{"pre":0,"i":1}}"#,
        r#"{"in":5,"str":{"pre":0,"str":"1"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"axiom":{"name":3,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"axiom":{"name":5,"levelParams":[],"type":0,"isUnsafe":false}}"#,
    ]);
    let mut r = BufReader::new(Cursor::new(data.as_bytes()));
    let parsed = parse_export_stream(&mut r, &["a.b", "1"], ExportLimits::default()).unwrap();

    let a_only = parsed.lookup_name(&[NameComponent::Str("a")]).unwrap();
    let ab_two = parsed
        .lookup_name(&[NameComponent::Str("a"), NameComponent::Str("b")])
        .unwrap();
    let ab_one = parsed.lookup_name(&[NameComponent::Str("a.b")]).unwrap();
    let num_one = parsed.lookup_name(&[NameComponent::Num(1)]).unwrap();
    let str_one = parsed.lookup_name(&[NameComponent::Str("1")]).unwrap();

    assert_ne!(ab_two, ab_one);
    assert_ne!(num_one, str_one);
    assert_eq!(parsed.resolve_target("a.b"), Some(ab_two));
    assert_eq!(parsed.resolve_target("1"), Some(num_one));

    // Explicit direction assertions matching component-wise lexicographic order
    // (NameComponent::Str < NameComponent::Num, shorter prefix < longer name).
    assert_eq!(parsed.cmp_names(a_only, ab_two), Ordering::Less);
    assert_eq!(parsed.cmp_names(str_one, num_one), Ordering::Less);
    assert_eq!(parsed.cmp_names(ab_two, ab_one), Ordering::Less);
    assert_eq!(parsed.cmp_names(ab_two, ab_two), Ordering::Equal);

    // Total order axioms (reflexivity, antisymmetry, transitivity) across all names.
    let all_ids = [NameId::ANONYMOUS, a_only, ab_two, ab_one, num_one, str_one];
    for &x in &all_ids {
        assert_eq!(parsed.cmp_names(x, x), Ordering::Equal);
        for &y in &all_ids {
            let xy = parsed.cmp_names(x, y);
            let yx = parsed.cmp_names(y, x);
            assert_eq!(xy, yx.reverse(), "antisymmetry failed for {x:?}, {y:?}");
            for &z in &all_ids {
                if xy != Ordering::Greater && parsed.cmp_names(y, z) != Ordering::Greater {
                    assert_ne!(
                        parsed.cmp_names(x, z),
                        Ordering::Greater,
                        "transitivity failed for {x:?}, {y:?}, {z:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn parse_export_stream_matches_validator_rejections() {
    let cases: &[(&str, &[&str], ExportErrorKind)] = &[
        (
            "",
            &["T"],
            ExportErrorKind::InvalidHeader(krino_check::header::HeaderErrorKind::EmptyInput),
        ),
        (
            &export_with(&[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
            ]),
            &["T"],
            ExportErrorKind::EmptyExport,
        ),
        (
            &export_with(&[
                r#"{"in":1,"str":{"pre":0,"str":"A"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            ]),
            &["Missing"],
            ExportErrorKind::MissingTarget,
        ),
        (
            &export_with(&[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"ie":1,"mdata":{"data":[],"expr":0}}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            ]),
            &["T"],
            ExportErrorKind::UnsupportedMData,
        ),
        (
            &export_with(&[
                r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
                r#"{"ie":0,"sort":0}"#,
                r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":true}}"#,
            ]),
            &["T"],
            ExportErrorKind::UnsafeDeclaration,
        ),
    ];
    for (src, targets, expected) in cases {
        let mut r1 = BufReader::new(Cursor::new(src.as_bytes()));
        let e1 = validate_export_stream(&mut r1, targets, ExportLimits::default()).unwrap_err();
        let mut r2 = BufReader::new(Cursor::new(src.as_bytes()));
        let e2 = parse_export_stream(&mut r2, targets, ExportLimits::default()).unwrap_err();
        assert_eq!(e1.kind(), *expected);
        assert_eq!(e1, e2);
    }
}

#[test]
fn load_from_checked_handoff_single_pass_and_post_load_swap_behavior() {
    let tmp = TempDir::new("krino-handoff-load");
    let bundle_dir = tmp.path().join("bundle");
    let priv_parent = tmp.path().join("priv");
    fs::create_dir(&priv_parent).unwrap();

    let proof_src = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"Demo"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"sort":0}"#,
        r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":1,"all":[1]}}"#,
    ]);
    let stmt_src = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"Demo"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
    ]);

    // 1. Proof-only bundle: load_statement_from_handoff returns Ok(None).
    let bundle_dir_only = tmp.path().join("bundle-only");
    let sealed_only = seal_export_bundle(&SealBundleRequest {
        output_dir: &bundle_dir_only,
        proof_filename: "proof.ndjson",
        proof_bytes: proof_src.as_bytes(),
        statement: None,
        targets: &["Demo"],
        rewrite_spans: None,
        source_sha256: sha256(b"theorem Demo : True := trivial\n"),
        exporter_sha256: sha256(b"exporter"),
        compile_job_id: 1,
        limits: ExportLimits::default(),
    })
    .unwrap();
    let handoff_only = open_for_check(
        &sealed_only.manifest_path,
        &bundle_dir_only,
        &priv_parent,
        sealed_only.seal_digest,
        ExportLimits::default(),
    )
    .unwrap();
    let (p_only, s_only) = load_handoff_exports(&handoff_only, ExportLimits::default()).unwrap();
    assert!(s_only.is_none());
    assert_eq!(p_only.summary().sha256, sha256(proof_src.as_bytes()));
    handoff_only.reverify_after_check().unwrap();
    handoff_only.close().unwrap();

    // 2. Dual proof+statement bundle + post-load file swap test.
    let sealed = seal_export_bundle(&SealBundleRequest {
        output_dir: &bundle_dir,
        proof_filename: "proof.ndjson",
        proof_bytes: proof_src.as_bytes(),
        statement: Some(("statement.ndjson", stmt_src.as_bytes())),
        targets: &["Demo"],
        rewrite_spans: None,
        source_sha256: sha256(b"theorem Demo : True := trivial\n"),
        exporter_sha256: sha256(b"exporter"),
        compile_job_id: 2,
        limits: ExportLimits::default(),
    })
    .unwrap();
    let handoff = open_for_check(
        &sealed.manifest_path,
        &bundle_dir,
        &priv_parent,
        sealed.seal_digest,
        ExportLimits::default(),
    )
    .unwrap();
    let (loaded_proof, loaded_stmt) =
        load_handoff_exports(&handoff, ExportLimits::default()).unwrap();
    let loaded_stmt = loaded_stmt.expect("statement export present");
    assert_eq!(loaded_proof.summary().sha256, sha256(proof_src.as_bytes()));
    assert_eq!(loaded_stmt.summary().sha256, sha256(stmt_src.as_bytes()));
    assert_eq!(loaded_proof.decls().len(), 1);
    assert_eq!(loaded_stmt.decls().len(), 2);

    // Direct load_statement_from_handoff happy path.
    let stmt_direct = load_statement_from_handoff(&handoff, ExportLimits::default())
        .unwrap()
        .expect("statement export present");
    assert_eq!(stmt_direct.summary().sha256, sha256(stmt_src.as_bytes()));

    // Respect tight limits during handoff load (fail closed).
    let tight = ExportLimits {
        max_line_bytes: 4096,
        max_total_bytes: 10,
    };
    let tight_err = load_proof_from_handoff(&handoff, tight).unwrap_err();
    assert_eq!(
        tight_err.kind(),
        ExportLoadErrorKind::ExportValidation(ExportErrorKind::TotalSizeExceeded)
    );

    // Swap the private proof file on disk AFTER loading with another valid export
    // (same target name, different content/digest).
    let swapped_proof = export_with(&[
        r#"{"in":1,"str":{"pre":0,"str":"Demo"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
    ]);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(handoff.proof_path(), fs::Permissions::from_mode(0o600)).unwrap();
    }
    fs::write(handoff.proof_path(), swapped_proof.as_bytes()).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(handoff.proof_path(), fs::Permissions::from_mode(0o400)).unwrap();
    }

    // Already-parsed structure in memory is unaffected (single-pass read),
    // while post-check reverification AND any fresh load fail closed!
    assert_eq!(loaded_proof.summary().sha256, sha256(proof_src.as_bytes()));
    assert!(matches!(
        loaded_proof.decl(loaded_proof.targets()[0]).unwrap().kind(),
        DeclKind::Thm { .. }
    ));
    assert_eq!(
        handoff.reverify_after_check().unwrap_err().kind(),
        SealErrorKind::ExportMismatch
    );
    assert_eq!(
        load_proof_from_handoff(&handoff, ExportLimits::default())
            .unwrap_err()
            .kind(),
        ExportLoadErrorKind::DigestMismatch
    );

    // Tampered statement export (different valid export) -> DigestMismatch.
    let stmt_path = handoff.statement_path().unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(stmt_path, fs::Permissions::from_mode(0o600)).unwrap();
    }
    fs::write(stmt_path, swapped_proof.as_bytes()).unwrap();
    assert_eq!(
        load_statement_from_handoff(&handoff, ExportLimits::default())
            .unwrap_err()
            .kind(),
        ExportLoadErrorKind::DigestMismatch
    );

    // Replace statement copy with .olean magic bytes -> OleanMagicRejected.
    fs::write(stmt_path, b"olean\x00fake-cache").unwrap();
    assert_eq!(
        load_statement_from_handoff(&handoff, ExportLimits::default())
            .unwrap_err()
            .kind(),
        ExportLoadErrorKind::OleanMagicRejected
    );

    // Unix symlink, FIFO, directory, and missing-file negatives on handoff load.
    #[cfg(unix)]
    {
        use std::os::unix::fs::{PermissionsExt, symlink};
        use std::process::Command;

        fs::remove_file(stmt_path).unwrap();
        assert_eq!(
            load_statement_from_handoff(&handoff, ExportLimits::default())
                .unwrap_err()
                .kind(),
            ExportLoadErrorKind::NotFound
        );

        let external = tmp.path().join("external-stmt.ndjson");
        fs::write(&external, stmt_src.as_bytes()).unwrap();
        symlink(&external, stmt_path).unwrap();
        assert_eq!(
            load_statement_from_handoff(&handoff, ExportLimits::default())
                .unwrap_err()
                .kind(),
            ExportLoadErrorKind::SymlinkRejected
        );

        fs::remove_file(stmt_path).unwrap();
        fs::create_dir(stmt_path).unwrap();
        assert_eq!(
            load_statement_from_handoff(&handoff, ExportLimits::default())
                .unwrap_err()
                .kind(),
            ExportLoadErrorKind::DirectoryRejected
        );

        fs::remove_dir(stmt_path).unwrap();
        let st = Command::new("mkfifo")
            .arg(stmt_path)
            .status()
            .expect("mkfifo");
        assert!(st.success(), "mkfifo failed");
        assert_eq!(
            load_statement_from_handoff(&handoff, ExportLimits::default())
                .unwrap_err()
                .kind(),
            ExportLoadErrorKind::NotRegularFile
        );
        fs::remove_file(stmt_path).unwrap();

        // Restore valid files so oversized-replacement cap and private_dir symlink checks are clean.
        fs::set_permissions(handoff.proof_path(), fs::Permissions::from_mode(0o600)).unwrap();
        let mut longer_proof = proof_src.clone();
        longer_proof.push_str("NOT_VALID_JSON\n");
        assert!(longer_proof.len() > proof_src.len());
        fs::write(handoff.proof_path(), longer_proof.as_bytes()).unwrap();
        fs::set_permissions(handoff.proof_path(), fs::Permissions::from_mode(0o400)).unwrap();
        let cap_err = load_proof_from_handoff(&handoff, ExportLimits::default()).unwrap_err();
        assert_eq!(cap_err.kind(), ExportLoadErrorKind::DigestMismatch);
        assert!(
            cap_err.message().contains("exceeded manifest byte length"),
            "expected manifest-cap detail, got {:?}",
            cap_err.message()
        );

        // Restore valid proof & statement, then swap private_dir itself for a symlink to a copy.
        fs::set_permissions(handoff.proof_path(), fs::Permissions::from_mode(0o600)).unwrap();
        fs::write(handoff.proof_path(), proof_src.as_bytes()).unwrap();
        fs::set_permissions(handoff.proof_path(), fs::Permissions::from_mode(0o400)).unwrap();
        fs::write(stmt_path, stmt_src.as_bytes()).unwrap();
        fs::set_permissions(stmt_path, fs::Permissions::from_mode(0o400)).unwrap();

        let relocated_dir = tmp.path().join("relocated-priv-dir");
        fs::rename(handoff.private_dir(), &relocated_dir).unwrap();
        symlink(&relocated_dir, handoff.private_dir()).unwrap();
        assert_eq!(
            load_proof_from_handoff(&handoff, ExportLimits::default())
                .unwrap_err()
                .kind(),
            ExportLoadErrorKind::SymlinkRejected
        );
        assert_eq!(
            load_statement_from_handoff(&handoff, ExportLimits::default())
                .unwrap_err()
                .kind(),
            ExportLoadErrorKind::SymlinkRejected
        );
        fs::remove_file(handoff.private_dir()).unwrap();
        fs::rename(&relocated_dir, handoff.private_dir()).unwrap();
    }

    handoff.close().unwrap();
}
