#![forbid(unsafe_code)]

//! Synthetic unit and integration tests for proof-side axiom analysis
//! (`krino_check::analyze`), covering closure reachability across all format
//! 3.1.0 declaration kinds, `sorryAx` direct-user attribution on shared DAGs,
//! `_native` / legacy-native / standard-impersonator classification, fail-closed
//! error variants, and single-pass `CheckedHandoff` proof loading.

use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use krino_check::analyze::{
    AnalysisErrorKind, AnalysisState, AxiomClass, StandardAxiomKind, analyze_export,
    analyze_export_targets, analyze_handoff_proof, expected_standard_axiom_digest,
};
use krino_check::export::{
    ExportLimits, ExportLoadErrorKind, NameComponent, NameId, ParsedExport, parse_export_stream,
};
use krino_check::seal::{SealBundleRequest, open_for_check, seal_export_bundle};
use krino_check::sha256::sha256;

const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4.37.1","githash":"6be762c4573d467cf3159beda61a8e74cc269a36"}}}"#;

fn build_export_bytes(lines: &[&str]) -> Vec<u8> {
    let mut out = String::from(META);
    out.push('\n');
    for line in lines {
        out.push_str(line);
        out.push('\n');
    }
    out.into_bytes()
}

fn parse(lines: &[&str], targets: &[&str]) -> ParsedExport {
    parse_export_stream(
        &mut Cursor::new(build_export_bytes(lines)),
        targets,
        ExportLimits::default(),
    )
    .expect("synthetic export should parse")
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let pid = std::process::id();
        for _ in 0..1024 {
            let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
            let p = std::env::temp_dir().join(format!("{prefix}-{pid}-{seq}"));
            match fs::create_dir(&p) {
                Ok(()) => return Self(p),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("failed to create temp dir {}: {e}", p.display()),
            }
        }
        panic!("failed to allocate unique temp dir");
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

#[test]
fn analysis_state_distinguishes_uncomputed_from_axiom_free_and_errors_fail_closed() {
    let export = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"OkThm"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"UndeclaredBinder"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"bvar":0}"#,
            r#"{"ie":2,"lam":{"name":2,"type":0,"body":1,"binderInfo":"default"}}"#,
            r#"{"thm":{"name":1,"levelParams":[],"type":0,"value":2,"all":[1]}}"#,
        ],
        &["OkThm"],
    );

    let analysis = analyze_export(&export).expect("axiom-free theorem should analyze");
    assert_eq!(analysis.targets().len(), 1);
    let ok_id = export.resolve_target("OkThm").unwrap();
    let t = analysis.target(ok_id).expect("target record present");
    assert_eq!(t.target(), ok_id);
    assert!(t.is_axiom_free());
    assert!(t.has_only_standard_axioms());
    assert!(t.axioms().is_empty());
    assert!(t.standard().is_empty());
    assert!(t.sorry_ax().is_none());
    assert!(t.native().is_empty());
    assert!(t.other().is_empty());

    // Empty axiom set inside Computed must remain type-distinct from Uncomputed.
    let uncomputed = AnalysisState::Uncomputed;
    let computed = AnalysisState::Computed(analysis);
    assert_ne!(uncomputed, computed);

    // Target list validation errors fail closed.
    assert_eq!(
        analyze_export_targets(&export, &[]).unwrap_err().kind(),
        AnalysisErrorKind::EmptyTargets
    );
    assert_eq!(
        analyze_export_targets(&export, &[""]).unwrap_err().kind(),
        AnalysisErrorKind::InvalidTarget
    );
    assert_eq!(
        analyze_export_targets(&export, &["a..b"])
            .unwrap_err()
            .kind(),
        AnalysisErrorKind::InvalidTarget
    );
    assert_eq!(
        analyze_export_targets(&export, &["OkThm", "OkThm"])
            .unwrap_err()
            .kind(),
        AnalysisErrorKind::DuplicateTarget
    );
    assert_eq!(
        analyze_export_targets(&export, &["NoSuchConstant"])
            .unwrap_err()
            .kind(),
        AnalysisErrorKind::MissingTarget
    );
    // Present in the name table (as a binder name) but NOT declared must still fail as MissingTarget.
    assert!(export.resolve_target("UndeclaredBinder").is_some());
    assert_eq!(
        analyze_export_targets(&export, &["UndeclaredBinder"])
            .unwrap_err()
            .kind(),
        AnalysisErrorKind::MissingTarget
    );

    // Duplicate level parameter in a reachable declaration fails closed.
    let dup_lp = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"DupThm"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"thm":{"name":2,"levelParams":[1,1],"type":0,"value":0,"all":[2]}}"#,
        ],
        &["DupThm"],
    );
    assert_eq!(
        analyze_export(&dup_lp).unwrap_err().kind(),
        AnalysisErrorKind::DuplicateLevelParam
    );

    // Undeclared level parameter in target value fails closed.
    let bad_val_lp = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"v"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"BadThm"}}"#,
            r#"{"il":1,"param":2}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"sort":1}"#,
            r#"{"thm":{"name":3,"levelParams":[1],"type":0,"value":1,"all":[3]}}"#,
        ],
        &["BadThm"],
    );
    assert_eq!(
        analyze_export(&bad_val_lp).unwrap_err().kind(),
        AnalysisErrorKind::UndeclaredLevelParam
    );

    // Undeclared level parameter inside a transitive def value fails closed.
    let bad_dep_lp = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Helper"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"Top"}}"#,
            r#"{"il":1,"param":1}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"sort":1}"#,
            r#"{"ie":2,"const":{"name":2,"us":[]}}"#,
            r#"{"def":{"name":2,"levelParams":[],"type":0,"value":1,"hints":"abbrev","safety":"safe","all":[2]}}"#,
            r#"{"thm":{"name":3,"levelParams":[],"type":0,"value":2,"all":[3]}}"#,
        ],
        &["Top"],
    );
    assert_eq!(
        analyze_export(&bad_dep_lp).unwrap_err().kind(),
        AnalysisErrorKind::UndeclaredLevelParam
    );

    // Undeclared level parameter inside an inductive recursor rule rhs fails closed.
    let bad_rec_lp = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"I"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"c"}}"#,
            r#"{"in":4,"str":{"pre":2,"str":"rec"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"Top"}}"#,
            r#"{"il":1,"param":1}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"sort":1}"#,
            r#"{"ie":2,"const":{"name":3,"us":[]}}"#,
            r#"{"inductive":{"types":[{"name":2,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[2],"ctors":[3],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":3,"levelParams":[],"type":0,"induct":2,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":4,"levelParams":[],"type":0,"all":[2],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":3,"nfields":0,"rhs":1}],"k":false,"isUnsafe":false}]}}"#,
            r#"{"thm":{"name":5,"levelParams":[],"type":0,"value":2,"all":[5]}}"#,
        ],
        &["Top"],
    );
    assert_eq!(
        analyze_export(&bad_rec_lp).unwrap_err().kind(),
        AnalysisErrorKind::UndeclaredLevelParam
    );
}

#[test]
fn proof_closure_reaches_axioms_in_rec_rules_ctors_proj_and_implicit_literals() {
    let export = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"hidden_rec_ax"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"hidden_ctor_ax"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"hidden_proj_ax"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"hidden_nat_ax"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"hidden_char_ax"}}"#,
            r#"{"in":6,"str":{"pre":0,"str":"hidden_str_ax"}}"#,
            r#"{"in":7,"str":{"pre":0,"str":"hidden_opaque_ax"}}"#,
            r#"{"in":8,"str":{"pre":0,"str":"unused_ax"}}"#,
            r#"{"in":9,"str":{"pre":0,"str":"Box"}}"#,
            r#"{"in":10,"str":{"pre":9,"str":"mk"}}"#,
            r#"{"in":11,"str":{"pre":9,"str":"rec"}}"#,
            r#"{"in":12,"str":{"pre":0,"str":"ProjType"}}"#,
            r#"{"in":13,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":14,"str":{"pre":0,"str":"Char"}}"#,
            r#"{"in":15,"str":{"pre":14,"str":"ofNat"}}"#,
            r#"{"in":16,"str":{"pre":0,"str":"String"}}"#,
            r#"{"in":17,"str":{"pre":16,"str":"ofList"}}"#,
            r#"{"in":18,"str":{"pre":0,"str":"OpHelper"}}"#,
            r#"{"in":19,"str":{"pre":0,"str":"DefHelper"}}"#,
            r#"{"in":20,"str":{"pre":0,"str":"UsesRecRule"}}"#,
            r#"{"in":21,"str":{"pre":0,"str":"UsesCtorOnly"}}"#,
            r#"{"in":22,"str":{"pre":0,"str":"UsesProj"}}"#,
            r#"{"in":23,"str":{"pre":0,"str":"UsesNatLit"}}"#,
            r#"{"in":24,"str":{"pre":0,"str":"UsesStrLit"}}"#,
            r#"{"in":25,"str":{"pre":0,"str":"UsesDefOpaque"}}"#,
            r#"{"in":26,"str":{"pre":0,"str":"CleanThm"}}"#,
            r#"{"in":27,"str":{"pre":0,"str":"RecOnly"}}"#,
            r#"{"in":28,"str":{"pre":27,"str":"mk"}}"#,
            r#"{"in":29,"str":{"pre":27,"str":"rec"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"ie":2,"const":{"name":2,"us":[]}}"#,
            r#"{"ie":3,"const":{"name":3,"us":[]}}"#,
            r#"{"ie":4,"const":{"name":4,"us":[]}}"#,
            r#"{"ie":5,"const":{"name":5,"us":[]}}"#,
            r#"{"ie":6,"const":{"name":6,"us":[]}}"#,
            r#"{"ie":7,"const":{"name":7,"us":[]}}"#,
            r#"{"ie":8,"const":{"name":10,"us":[]}}"#,
            r#"{"ie":9,"const":{"name":28,"us":[]}}"#,
            r#"{"ie":10,"proj":{"typeName":12,"idx":0,"struct":0}}"#,
            r#"{"ie":11,"natVal":"7"}"#,
            r#"{"ie":12,"strVal":"ok"}"#,
            r#"{"ie":13,"const":{"name":18,"us":[]}}"#,
            r#"{"ie":14,"const":{"name":19,"us":[]}}"#,
            // Axioms
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":3,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":4,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":5,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":6,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":7,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":8,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            // Inductive Box: hidden_ctor_ax only in ctor type.
            r#"{"inductive":{"types":[{"name":9,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[9],"ctors":[10],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":10,"levelParams":[],"type":2,"induct":9,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":11,"levelParams":[],"type":0,"all":[9],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":10,"nfields":0,"rhs":0}],"k":false,"isUnsafe":false}]}}"#,
            // Inductive RecOnly: hidden_rec_ax ONLY in rec.rules[0].rhs.
            r#"{"inductive":{"types":[{"name":27,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[27],"ctors":[28],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":28,"levelParams":[],"type":0,"induct":27,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":29,"levelParams":[],"type":0,"all":[27],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":28,"nfields":0,"rhs":1}],"k":false,"isUnsafe":false}]}}"#,
            // ProjType references hidden_proj_ax in its type.
            r#"{"def":{"name":12,"levelParams":[],"type":3,"value":0,"hints":"abbrev","safety":"safe","all":[12]}}"#,
            // Implicit literal targets reference axioms.
            r#"{"def":{"name":13,"levelParams":[],"type":0,"value":4,"hints":"abbrev","safety":"safe","all":[13]}}"#,
            r#"{"def":{"name":15,"levelParams":[],"type":0,"value":5,"hints":"abbrev","safety":"safe","all":[15]}}"#,
            r#"{"def":{"name":17,"levelParams":[],"type":0,"value":6,"hints":"abbrev","safety":"safe","all":[17]}}"#,
            // Def -> Opaque -> hidden_opaque_ax.
            r#"{"opaque":{"name":18,"levelParams":[],"type":0,"value":7,"all":[18],"isUnsafe":false}}"#,
            r#"{"def":{"name":19,"levelParams":[],"type":0,"value":13,"hints":{"regular":1},"safety":"safe","all":[19]}}"#,
            // Target theorems
            r#"{"thm":{"name":20,"levelParams":[],"type":0,"value":9,"all":[20]}}"#,
            r#"{"thm":{"name":21,"levelParams":[],"type":0,"value":8,"all":[21]}}"#,
            r#"{"thm":{"name":22,"levelParams":[],"type":0,"value":10,"all":[22]}}"#,
            r#"{"thm":{"name":23,"levelParams":[],"type":0,"value":11,"all":[23]}}"#,
            r#"{"thm":{"name":24,"levelParams":[],"type":0,"value":12,"all":[24]}}"#,
            r#"{"thm":{"name":25,"levelParams":[],"type":0,"value":14,"all":[25]}}"#,
            r#"{"thm":{"name":26,"levelParams":[],"type":0,"value":0,"all":[26]}}"#,
        ],
        &[
            "UsesRecRule",
            "UsesCtorOnly",
            "UsesProj",
            "UsesNatLit",
            "UsesStrLit",
            "UsesDefOpaque",
            "CleanThm",
            "unused_ax",
        ],
    );

    let analysis = analyze_export(&export).expect("multi-target analysis should succeed");
    let other_names = |target: &str| -> Vec<String> {
        let tid = export.resolve_target(target).unwrap();
        let rec = analysis.target(tid).unwrap();
        assert!(rec.standard().is_empty());
        assert!(rec.sorry_ax().is_none());
        assert!(rec.native().is_empty());
        rec.other()
            .iter()
            .map(|o| {
                assert!(!o.impersonated_standard());
                assert!(!o.legacy_native());
                assert!(o.canonical_digest().is_some());
                export
                    .name_components(o.name())
                    .into_iter()
                    .map(|c| match c {
                        NameComponent::Str(s) => s.to_string(),
                        NameComponent::Num(n) => n.to_string(),
                    })
                    .collect::<Vec<_>>()
                    .join(".")
            })
            .collect()
    };

    assert_eq!(other_names("UsesRecRule"), vec!["hidden_rec_ax"]);
    assert_eq!(other_names("UsesCtorOnly"), vec!["hidden_ctor_ax"]);
    assert_eq!(other_names("UsesProj"), vec!["hidden_proj_ax"]);
    assert_eq!(other_names("UsesNatLit"), vec!["hidden_nat_ax"]);
    assert_eq!(
        other_names("UsesStrLit"),
        vec!["hidden_char_ax", "hidden_str_ax"]
    );
    assert_eq!(other_names("UsesDefOpaque"), vec!["hidden_opaque_ax"]);
    assert!(other_names("CleanThm").is_empty());
    assert!(
        analysis
            .target(export.resolve_target("CleanThm").unwrap())
            .unwrap()
            .is_axiom_free()
    );
    assert_eq!(other_names("unused_ax"), vec!["unused_ax"]);

    // Verify custom axiom bundle digests are deterministic and distinct across
    // different axiom names, and that export_declared_non_standard_axioms lists
    // every declared non-standard axiom in canonical order.
    let re_analysis = analyze_export(&export).expect("deterministic re-analysis");
    let rec_a = analysis
        .target(export.resolve_target("UsesRecRule").unwrap())
        .unwrap()
        .other()[0];
    let rec_a2 = re_analysis
        .target(export.resolve_target("UsesRecRule").unwrap())
        .unwrap()
        .other()[0];
    let rec_b = analysis
        .target(export.resolve_target("UsesCtorOnly").unwrap())
        .unwrap()
        .other()[0];
    assert_eq!(rec_a.canonical_digest(), rec_a2.canonical_digest());
    assert_ne!(rec_a.canonical_digest(), rec_b.canonical_digest());
    assert_eq!(analysis.proof_sha256(), export.summary().sha256);
    let export_ns_names: Vec<String> = analysis
        .export_declared_non_standard_axioms()
        .iter()
        .map(|&id| {
            export
                .name_components(id)
                .into_iter()
                .map(|c| match c {
                    NameComponent::Str(s) => s.to_string(),
                    NameComponent::Num(n) => n.to_string(),
                })
                .collect::<Vec<_>>()
                .join(".")
        })
        .collect();
    assert_eq!(
        export_ns_names,
        vec![
            "hidden_char_ax",
            "hidden_ctor_ax",
            "hidden_nat_ax",
            "hidden_opaque_ax",
            "hidden_proj_ax",
            "hidden_rec_ax",
            "hidden_str_ax",
            "unused_ax",
        ]
    );
}

#[test]
fn classifies_sorry_shared_dag_native_legacy_native_and_standard_impersonators() {
    let export = parse(
        &[
            // sorryAx & shared DAG users
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"leaf_a"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"leaf_b"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"leaf_ty"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"mid"}}"#,
            r#"{"in":6,"str":{"pre":0,"str":"RecSorry"}}"#,
            r#"{"in":7,"str":{"pre":6,"str":"mk"}}"#,
            r#"{"in":8,"str":{"pre":6,"str":"rec"}}"#,
            r#"{"in":9,"str":{"pre":0,"str":"top_sorry"}}"#,
            // _native vs near-miss names
            r#"{"in":10,"str":{"pre":0,"str":"_native"}}"#,
            r#"{"in":11,"str":{"pre":10,"str":"bv_decide"}}"#,
            r#"{"in":12,"str":{"pre":0,"str":"foo"}}"#,
            r#"{"in":13,"str":{"pre":12,"str":"_native"}}"#,
            r#"{"in":14,"num":{"pre":13,"i":0}}"#,
            r#"{"in":15,"str":{"pre":0,"str":"my_native"}}"#,
            r#"{"in":16,"str":{"pre":12,"str":"_native_like"}}"#,
            // Legacy native axioms & near-miss
            r#"{"in":17,"str":{"pre":0,"str":"Lean"}}"#,
            r#"{"in":18,"str":{"pre":17,"str":"trustCompiler"}}"#,
            r#"{"in":19,"str":{"pre":17,"str":"ofReduceNat"}}"#,
            r#"{"in":20,"str":{"pre":17,"str":"ofReduceBool"}}"#,
            r#"{"in":21,"str":{"pre":12,"str":"trustCompiler"}}"#,
            // Spoofed standard axioms (wrong types)
            r#"{"in":22,"str":{"pre":0,"str":"propext"}}"#,
            r#"{"in":23,"str":{"pre":0,"str":"Classical"}}"#,
            r#"{"in":24,"str":{"pre":23,"str":"choice"}}"#,
            r#"{"in":25,"str":{"pre":0,"str":"Quot"}}"#,
            r#"{"in":26,"str":{"pre":25,"str":"sound"}}"#,
            // Collector targets
            r#"{"in":27,"str":{"pre":0,"str":"native_mix"}}"#,
            r#"{"in":28,"str":{"pre":0,"str":"legacy_mix"}}"#,
            r#"{"in":29,"str":{"pre":0,"str":"spoof_mix"}}"#,
            r#"{"in":30,"str":{"pre":0,"str":"native_only"}}"#,
            // Expressions
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"ie":2,"app":{"fn":1,"arg":0}}"#, // shared sorryAx expression!
            r#"{"ie":3,"const":{"name":2,"us":[]}}"#,
            r#"{"ie":4,"const":{"name":3,"us":[]}}"#,
            r#"{"ie":5,"const":{"name":4,"us":[]}}"#,
            r#"{"ie":6,"const":{"name":7,"us":[]}}"#,
            r#"{"ie":7,"app":{"fn":3,"arg":4}}"#,
            r#"{"ie":8,"app":{"fn":7,"arg":5}}"#,
            r#"{"ie":9,"app":{"fn":8,"arg":6}}"#,
            r#"{"ie":10,"const":{"name":5,"us":[]}}"#,
            r#"{"ie":11,"const":{"name":11,"us":[]}}"#,
            r#"{"ie":12,"const":{"name":14,"us":[]}}"#,
            r#"{"ie":13,"const":{"name":15,"us":[]}}"#,
            r#"{"ie":14,"const":{"name":16,"us":[]}}"#,
            r#"{"ie":15,"app":{"fn":11,"arg":12}}"#,
            r#"{"ie":16,"app":{"fn":15,"arg":13}}"#,
            r#"{"ie":17,"app":{"fn":16,"arg":14}}"#,
            r#"{"ie":18,"const":{"name":18,"us":[]}}"#,
            r#"{"ie":19,"const":{"name":19,"us":[]}}"#,
            r#"{"ie":20,"const":{"name":20,"us":[]}}"#,
            r#"{"ie":21,"const":{"name":21,"us":[]}}"#,
            r#"{"ie":22,"app":{"fn":18,"arg":19}}"#,
            r#"{"ie":23,"app":{"fn":22,"arg":20}}"#,
            r#"{"ie":24,"app":{"fn":23,"arg":21}}"#,
            r#"{"ie":25,"const":{"name":22,"us":[]}}"#,
            r#"{"ie":26,"const":{"name":24,"us":[]}}"#,
            r#"{"ie":27,"const":{"name":26,"us":[]}}"#,
            r#"{"ie":28,"app":{"fn":25,"arg":26}}"#,
            r#"{"ie":29,"app":{"fn":28,"arg":27}}"#,
            // Declarations
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            // Both leaf_a and leaf_b share the exact same ExprId 2 containing sorryAx!
            r#"{"def":{"name":2,"levelParams":[],"type":0,"value":2,"hints":"abbrev","safety":"safe","all":[2]}}"#,
            r#"{"def":{"name":3,"levelParams":[],"type":0,"value":2,"hints":"abbrev","safety":"safe","all":[3]}}"#,
            // leaf_ty references sorryAx in its type.
            r#"{"def":{"name":4,"levelParams":[],"type":2,"value":0,"hints":"abbrev","safety":"safe","all":[4]}}"#,
            // RecSorry.rec references sorryAx in rules[0].rhs.
            r#"{"inductive":{"types":[{"name":6,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[6],"ctors":[7],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":7,"levelParams":[],"type":0,"induct":6,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":8,"levelParams":[],"type":0,"all":[6],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":7,"nfields":0,"rhs":2}],"k":false,"isUnsafe":false}]}}"#,
            // mid and top_sorry only reference sorryAx indirectly.
            r#"{"def":{"name":5,"levelParams":[],"type":0,"value":9,"hints":"abbrev","safety":"safe","all":[5]}}"#,
            r#"{"thm":{"name":9,"levelParams":[],"type":0,"value":10,"all":[9]}}"#,
            // Native & near-miss axioms
            r#"{"axiom":{"name":11,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":14,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":15,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":16,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":27,"levelParams":[],"type":0,"value":17,"all":[27]}}"#,
            // Legacy native & near-miss axioms
            r#"{"axiom":{"name":18,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":19,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":20,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":21,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":28,"levelParams":[],"type":0,"value":24,"all":[28]}}"#,
            // Standard-name impersonators
            r#"{"axiom":{"name":22,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":24,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":26,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":29,"levelParams":[],"type":0,"value":29,"all":[29]}}"#,
            r#"{"thm":{"name":30,"levelParams":[],"type":0,"value":11,"all":[30]}}"#,
        ],
        &[
            "top_sorry",
            "native_mix",
            "native_only",
            "legacy_mix",
            "spoof_mix",
        ],
    );

    let analysis = analyze_export(&export).expect("classification export should analyze");

    // 1. sorryAx shared-DAG direct users (RecSorry.rec, leaf_a, leaf_b, leaf_ty) -- NOT mid / top_sorry!
    let t_sorry = analysis
        .target(export.resolve_target("top_sorry").unwrap())
        .unwrap();
    assert!(!t_sorry.has_only_standard_axioms());
    assert_eq!(t_sorry.axioms().len(), 1);
    assert_eq!(t_sorry.axioms()[0].class(), AxiomClass::SorryAx);
    let sr = t_sorry.sorry_ax().expect("sorryAx report present");
    assert_eq!(
        sr.axiom(),
        export
            .lookup_name(&[NameComponent::Str("sorryAx")])
            .unwrap()
    );
    let direct: Vec<NameId> = sr.direct_users().to_vec();
    assert_eq!(
        direct,
        vec![
            export.resolve_target("RecSorry.rec").unwrap(),
            export.resolve_target("leaf_a").unwrap(),
            export.resolve_target("leaf_b").unwrap(),
            export.resolve_target("leaf_ty").unwrap(),
        ]
    );

    // 2. _native report-only vs non-matching substring names.
    let t_native = analysis
        .target(export.resolve_target("native_mix").unwrap())
        .unwrap();
    assert!(!t_native.has_only_standard_axioms());
    assert_eq!(
        t_native.native(),
        &[
            export.resolve_target("_native.bv_decide").unwrap(),
            export
                .lookup_name(&[
                    NameComponent::Str("foo"),
                    NameComponent::Str("_native"),
                    NameComponent::Num(0),
                ])
                .unwrap(),
        ]
    );
    assert_eq!(t_native.native_records().len(), 2);
    for (rec, &expected_id) in t_native.native_records().iter().zip(t_native.native()) {
        assert_eq!(rec.name(), expected_id);
        let matching_axiom = t_native
            .axioms()
            .iter()
            .find(|a| a.name() == expected_id)
            .expect("native axiom present in axioms()");
        assert_eq!(matching_axiom.class(), AxiomClass::Native);
        assert_eq!(
            matching_axiom.canonical_digest(),
            Some(rec.canonical_digest())
        );
    }
    assert_ne!(
        t_native.native_records()[0].canonical_digest(),
        t_native.native_records()[1].canonical_digest()
    );
    assert_eq!(t_native.other().len(), 2);
    assert_eq!(
        t_native.other()[0].name(),
        export.resolve_target("foo._native_like").unwrap()
    );
    assert_eq!(
        t_native.other()[1].name(),
        export.resolve_target("my_native").unwrap()
    );

    // 2b. Native-only target (empty `other`, no `sorryAx`) must still fail `has_only_standard_axioms`.
    let t_native_only = analysis
        .target(export.resolve_target("native_only").unwrap())
        .unwrap();
    assert_eq!(
        t_native_only.native(),
        &[export.resolve_target("_native.bv_decide").unwrap()]
    );
    assert_eq!(t_native_only.native_records().len(), 1);
    assert_eq!(
        t_native_only.native_records()[0].name(),
        export.resolve_target("_native.bv_decide").unwrap()
    );
    assert!(t_native_only.other().is_empty());
    assert!(t_native_only.sorry_ax().is_none());
    assert!(!t_native_only.has_only_standard_axioms());

    // 3. Legacy native axioms flagged inside Other; near-miss not flagged.
    let t_legacy = analysis
        .target(export.resolve_target("legacy_mix").unwrap())
        .unwrap();
    assert!(!t_legacy.has_only_standard_axioms());
    assert!(t_legacy.native().is_empty());
    assert_eq!(t_legacy.other().len(), 4);
    for rec in t_legacy.other() {
        let is_lean = export.name_components(rec.name())[0] == NameComponent::Str("Lean");
        assert_eq!(rec.legacy_native(), is_lean);
        assert!(!rec.impersonated_standard());
    }

    // 4. Standard-axiom impersonators never classified as Standard.
    let t_spoof = analysis
        .target(export.resolve_target("spoof_mix").unwrap())
        .unwrap();
    assert!(!t_spoof.has_only_standard_axioms());
    assert!(t_spoof.standard().is_empty());
    assert_eq!(t_spoof.other().len(), 3);
    for (rec, kind) in t_spoof.other().iter().zip([
        StandardAxiomKind::ClassicalChoice,
        StandardAxiomKind::QuotSound,
        StandardAxiomKind::Propext,
    ]) {
        assert!(rec.impersonated_standard());
        assert!(!rec.legacy_native());
        let observed = rec
            .canonical_digest()
            .expect("impersonator carries observed canonical digest");
        assert_ne!(observed, expected_standard_axiom_digest(kind));
    }

    // 5. export_declared_non_standard_axioms contains every non-standard axiom
    //    (sorryAx, _native, legacy-native, impersonated standard, custom) in exact canonical order.
    let all_ns: Vec<String> = analysis
        .export_declared_non_standard_axioms()
        .iter()
        .map(|&id| {
            export
                .name_components(id)
                .into_iter()
                .map(|c| match c {
                    NameComponent::Str(s) => s.to_string(),
                    NameComponent::Num(n) => n.to_string(),
                })
                .collect::<Vec<_>>()
                .join(".")
        })
        .collect();
    assert_eq!(
        all_ns,
        vec![
            "Classical.choice",
            "Lean.ofReduceBool",
            "Lean.ofReduceNat",
            "Lean.trustCompiler",
            "Quot.sound",
            "_native.bv_decide",
            "foo._native.0",
            "foo._native_like",
            "foo.trustCompiler",
            "my_native",
            "propext",
            "sorryAx",
        ]
    );
}

#[test]
fn export_non_standard_excludes_genuine_standard_and_validates_unused_standard_level_params() {
    // 1. Genuine `Classical.choice` (matching canonical pinned digest) is
    //    excluded from `export_declared_non_standard_axioms`, while custom
    //    axioms declared in the same export remain included.
    //    `Classical.choice.{u} : forall (α : Sort u), Nonempty.{u} α -> α`
    let genuine = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"α"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"val"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"motive"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"h"}}"#,
            r#"{"in":6,"str":{"pre":0,"str":"t"}}"#,
            r#"{"in":7,"str":{"pre":0,"str":"Nonempty"}}"#,
            r#"{"in":8,"str":{"pre":7,"str":"intro"}}"#,
            r#"{"in":9,"str":{"pre":7,"str":"rec"}}"#,
            r#"{"in":10,"str":{"pre":0,"str":"Classical"}}"#,
            r#"{"in":11,"str":{"pre":10,"str":"choice"}}"#,
            r#"{"in":12,"str":{"pre":0,"str":"custom_ax"}}"#,
            r#"{"in":13,"str":{"pre":0,"str":"UsesChoice"}}"#,
            r#"{"il":1,"param":1}"#,
            // Exprs:
            r#"{"ie":0,"sort":0}"#, // Prop
            r#"{"ie":1,"sort":1}"#, // Sort u
            r#"{"ie":2,"bvar":0}"#,
            r#"{"ie":3,"bvar":1}"#,
            r#"{"ie":4,"bvar":2}"#,
            // Nonempty : Sort u -> Prop
            r#"{"ie":5,"forallE":{"name":2,"type":1,"body":0,"binderInfo":"default"}}"#,
            // Nonempty.{u}
            r#"{"ie":6,"const":{"name":7,"us":[1]}}"#,
            // Nonempty.{u} #0
            r#"{"ie":7,"app":{"fn":6,"arg":2}}"#,
            // Nonempty.{u} #1
            r#"{"ie":8,"app":{"fn":6,"arg":3}}"#,
            // Nonempty.{u} #2
            r#"{"ie":9,"app":{"fn":6,"arg":4}}"#,
            // Nonempty.intro : forall (α : Sort u) (val : α), Nonempty.{u} α
            r#"{"ie":10,"forallE":{"name":3,"type":2,"body":8,"binderInfo":"default"}}"#,
            r#"{"ie":11,"forallE":{"name":2,"type":1,"body":10,"binderInfo":"implicit"}}"#,
            // Nonempty.intro.{u}
            r#"{"ie":12,"const":{"name":8,"us":[1]}}"#,
            // Nonempty.intro.{u} #2 #0
            r#"{"ie":13,"app":{"fn":12,"arg":4}}"#,
            r#"{"ie":14,"app":{"fn":13,"arg":2}}"#,
            // #1 (Nonempty.intro.{u} #2 #0)
            r#"{"ie":15,"app":{"fn":3,"arg":14}}"#,
            // minor: forall (val : #1), #1 (Nonempty.intro.{u} #2 #0)
            r#"{"ie":16,"forallE":{"name":3,"type":3,"body":15,"binderInfo":"default"}}"#,
            // motive type: Nonempty.{u} #0 -> Prop
            r#"{"ie":17,"forallE":{"name":6,"type":7,"body":0,"binderInfo":"default"}}"#,
            // #2 #0 (motive t)
            r#"{"ie":18,"app":{"fn":4,"arg":2}}"#,
            // Nonempty.rec type: forall α motive h (t : Nonempty.{u} α), motive t
            r#"{"ie":19,"forallE":{"name":6,"type":9,"body":18,"binderInfo":"default"}}"#,
            r#"{"ie":20,"forallE":{"name":5,"type":16,"body":19,"binderInfo":"default"}}"#,
            r#"{"ie":21,"forallE":{"name":4,"type":17,"body":20,"binderInfo":"implicit"}}"#,
            r#"{"ie":22,"forallE":{"name":2,"type":1,"body":21,"binderInfo":"implicit"}}"#,
            // Nonempty.rec rule rhs: fun α motive h (val : α) => h val
            r#"{"ie":23,"app":{"fn":3,"arg":2}}"#, // h val (#1 #0)
            r#"{"ie":24,"lam":{"name":3,"type":4,"body":23,"binderInfo":"default"}}"#,
            r#"{"ie":25,"lam":{"name":5,"type":16,"body":24,"binderInfo":"default"}}"#,
            r#"{"ie":26,"lam":{"name":4,"type":17,"body":25,"binderInfo":"implicit"}}"#,
            r#"{"ie":27,"lam":{"name":2,"type":1,"body":26,"binderInfo":"implicit"}}"#,
            // Classical.choice : forall {α : Sort u}, Nonempty.{u} α -> α
            r#"{"ie":28,"forallE":{"name":5,"type":7,"body":3,"binderInfo":"default"}}"#,
            r#"{"ie":29,"forallE":{"name":2,"type":1,"body":28,"binderInfo":"implicit"}}"#,
            // Target uses Classical.choice.{0}
            r#"{"ie":30,"const":{"name":11,"us":[0]}}"#,
            // Declarations
            r#"{"inductive":{"types":[{"name":7,"levelParams":[1],"type":5,"numParams":1,"numIndices":0,"all":[7],"ctors":[8],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":8,"levelParams":[1],"type":11,"induct":7,"cidx":0,"numParams":1,"numFields":1,"isUnsafe":false}],"recs":[{"name":9,"levelParams":[1],"type":22,"all":[7],"numParams":1,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":8,"nfields":1,"rhs":27}],"k":false,"isUnsafe":false}]}}"#,
            r#"{"axiom":{"name":11,"levelParams":[1],"type":29,"isUnsafe":false}}"#,
            r#"{"axiom":{"name":12,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":13,"levelParams":[],"type":0,"value":30,"all":[13]}}"#,
        ],
        &["UsesChoice"],
    );
    let analysis = analyze_export(&genuine).expect("genuine Classical.choice analyzes");
    let t = &analysis.targets()[0];
    assert_eq!(t.standard(), &[StandardAxiomKind::ClassicalChoice]);
    assert!(t.has_only_standard_axioms());
    assert_eq!(
        analysis.export_declared_non_standard_axioms(),
        &[genuine.resolve_target("custom_ax").unwrap()]
    );

    // 2. Unused declaration named `propext` repeating a level param must fail closed
    //    during `export_declared_non_standard_axioms` collection even though `CleanThm`
    //    does not reference `propext`.
    let dup_unused = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"propext"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"CleanThm"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"axiom":{"name":2,"levelParams":[1,1],"type":0,"isUnsafe":false}}"#,
            r#"{"thm":{"name":3,"levelParams":[],"type":0,"value":0,"all":[3]}}"#,
        ],
        &["CleanThm"],
    );
    let err = analyze_export(&dup_unused).unwrap_err();
    assert_eq!(err.kind(), AnalysisErrorKind::DuplicateLevelParam);

    // 3. Unused declaration named `propext` (or a declaration in its type-dependency
    //    closure) referencing an undeclared level parameter must also fail closed with
    //    `UndeclaredLevelParam`.
    let undecl_unused = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"propext"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"CleanThm"}}"#,
            r#"{"il":1,"param":1}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"sort":1}"#,
            r#"{"axiom":{"name":2,"levelParams":[],"type":1,"isUnsafe":false}}"#,
            r#"{"thm":{"name":3,"levelParams":[],"type":0,"value":0,"all":[3]}}"#,
        ],
        &["CleanThm"],
    );
    let err_undecl = analyze_export(&undecl_unused).unwrap_err();
    assert_eq!(err_undecl.kind(), AnalysisErrorKind::UndeclaredLevelParam);
}

#[test]
fn analyze_handoff_proof_verifies_sealed_bundle_and_rejects_tampering() {
    let dir = TempDir::new("krino-analyze-handoff");
    let bundle_dir = dir.path().join("bundle");
    let private_dir = dir.path().join("private");
    fs::create_dir(&bundle_dir).expect("create bundle dir");
    fs::create_dir(&private_dir).expect("create private dir");

    let bytes = build_export_bytes(&[
        r#"{"in":1,"str":{"pre":0,"str":"my_ax"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"Target"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
        r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
        r#"{"thm":{"name":2,"levelParams":[],"type":0,"value":1,"all":[2]}}"#,
    ]);

    let sealed = seal_export_bundle(&SealBundleRequest {
        output_dir: &bundle_dir,
        proof_filename: "proof.ndjson",
        proof_bytes: &bytes,
        statement: None,
        targets: &["Target"],
        rewrite_spans: None,
        source_sha256: sha256(b"theorem Target : True := my_ax\n"),
        exporter_sha256: sha256(b"exporter"),
        compile_job_id: 1,
        limits: ExportLimits::default(),
    })
    .expect("seal bundle");

    let handoff = open_for_check(
        &sealed.manifest_path,
        &bundle_dir,
        &private_dir,
        sealed.seal_digest,
        ExportLimits::default(),
    )
    .expect("open handoff");
    let (parsed, analysis) =
        analyze_handoff_proof(&handoff, ExportLimits::default()).expect("analyze handoff proof");
    assert_eq!(parsed.summary().bytes, bytes.len() as u64);
    assert_eq!(analysis.targets().len(), 1);
    let rec = &analysis.targets()[0];
    assert_eq!(rec.other().len(), 1);
    assert_eq!(
        rec.other()[0].name(),
        parsed.resolve_target("my_ax").unwrap()
    );

    // Tampering the private proof copy causes fail-closed ExportLoad(DigestMismatch).
    let mut tampered = bytes.clone();
    tampered.push(b'\n');
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(handoff.proof_path(), fs::Permissions::from_mode(0o600)).unwrap();
    }
    fs::write(handoff.proof_path(), &tampered).expect("tamper private copy");
    let err = analyze_handoff_proof(&handoff, ExportLimits::default()).unwrap_err();
    assert_eq!(
        err.kind(),
        AnalysisErrorKind::ExportLoad(ExportLoadErrorKind::DigestMismatch)
    );
}

#[test]
fn deep_shared_dag_analyzes_linearly_without_stack_overflow() {
    // 100,000 chained `App(prev, prev)` nodes exceed typical 8 MiB thread stacks
    // under recursive traversals while remaining O(E) under our explicit-stack
    // walk and bottom-up DP (completing in well under a second locally and in CI).
    let depth = 100_000usize;
    let mut lines = Vec::with_capacity(depth + 10);
    lines.push(r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#.to_string());
    lines.push(r#"{"in":2,"str":{"pre":0,"str":"deep_ax"}}"#.to_string());
    lines.push(r#"{"in":3,"str":{"pre":0,"str":"DeepTarget"}}"#.to_string());
    lines.push(r#"{"ie":0,"sort":0}"#.to_string());
    lines.push(r#"{"ie":1,"const":{"name":1,"us":[]}}"#.to_string());
    lines.push(r#"{"ie":2,"const":{"name":2,"us":[]}}"#.to_string());
    lines.push(r#"{"ie":3,"app":{"fn":1,"arg":2}}"#.to_string());
    for i in 4..(depth + 4) {
        let prev = i - 1;
        lines.push(format!(
            r#"{{"ie":{i},"app":{{"fn":{prev},"arg":{prev}}}}}"#
        ));
    }
    let top_expr = depth + 3;
    lines.push(r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#.to_string());
    lines.push(r#"{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}"#.to_string());
    lines.push(format!(
        r#"{{"thm":{{"name":3,"levelParams":[],"type":0,"value":{top_expr},"all":[3]}}}}"#
    ));
    let refs: Vec<&str> = lines.iter().map(String::as_str).collect();
    let export = parse(&refs, &["DeepTarget"]);
    let analysis = analyze_export(&export).expect("deep DAG should analyze linearly");
    let t = &analysis.targets()[0];
    assert!(t.sorry_ax().is_some());
    assert_eq!(
        t.sorry_ax().unwrap().direct_users(),
        &[export.resolve_target("DeepTarget").unwrap()]
    );
    assert_eq!(t.other().len(), 1);
    assert_eq!(
        t.other()[0].name(),
        export.resolve_target("deep_ax").unwrap()
    );
}

#[test]
fn sorry_direct_users_covers_every_expr_position_and_excludes_indirect() {
    let d_names = [
        "d_app_arg",
        "d_app_fn",
        "d_forall_body",
        "d_forall_ty",
        "d_lam_body",
        "d_lam_ty",
        "d_let_body",
        "d_let_ty",
        "d_let_val",
        "d_proj_struct",
        "d_proj_type",
    ];
    let mut targets = vec!["Top", "sorryAx"];
    targets.extend_from_slice(&d_names);
    let export = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"d_app_arg"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"d_lam_ty"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"d_lam_body"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"d_forall_ty"}}"#,
            r#"{"in":6,"str":{"pre":0,"str":"d_forall_body"}}"#,
            r#"{"in":7,"str":{"pre":0,"str":"d_let_ty"}}"#,
            r#"{"in":8,"str":{"pre":0,"str":"d_let_val"}}"#,
            r#"{"in":9,"str":{"pre":0,"str":"d_let_body"}}"#,
            r#"{"in":10,"str":{"pre":0,"str":"d_proj_struct"}}"#,
            r#"{"in":11,"str":{"pre":0,"str":"d_proj_type"}}"#,
            r#"{"in":12,"str":{"pre":0,"str":"indirect_mid"}}"#,
            r#"{"in":13,"str":{"pre":0,"str":"Top"}}"#,
            r#"{"in":14,"str":{"pre":0,"str":"Struct"}}"#,
            r#"{"in":15,"str":{"pre":0,"str":"d_app_fn"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"ie":2,"app":{"fn":0,"arg":1}}"#,
            r#"{"ie":3,"lam":{"name":14,"type":1,"body":0,"binderInfo":"default"}}"#,
            r#"{"ie":4,"lam":{"name":14,"type":0,"body":1,"binderInfo":"default"}}"#,
            r#"{"ie":5,"forallE":{"name":14,"type":1,"body":0,"binderInfo":"default"}}"#,
            r#"{"ie":6,"forallE":{"name":14,"type":0,"body":1,"binderInfo":"default"}}"#,
            r#"{"ie":7,"letE":{"name":14,"type":1,"value":0,"body":0,"nondep":false}}"#,
            r#"{"ie":8,"letE":{"name":14,"type":0,"value":1,"body":0,"nondep":false}}"#,
            r#"{"ie":9,"letE":{"name":14,"type":0,"value":0,"body":1,"nondep":false}}"#,
            r#"{"ie":10,"proj":{"typeName":14,"idx":0,"struct":1}}"#,
            r#"{"ie":11,"proj":{"typeName":1,"idx":0,"struct":0}}"#,
            r#"{"ie":12,"const":{"name":2,"us":[]}}"#,
            r#"{"ie":13,"const":{"name":3,"us":[]}}"#,
            r#"{"ie":14,"const":{"name":4,"us":[]}}"#,
            r#"{"ie":15,"const":{"name":5,"us":[]}}"#,
            r#"{"ie":16,"const":{"name":6,"us":[]}}"#,
            r#"{"ie":17,"const":{"name":7,"us":[]}}"#,
            r#"{"ie":18,"const":{"name":8,"us":[]}}"#,
            r#"{"ie":19,"const":{"name":9,"us":[]}}"#,
            r#"{"ie":20,"const":{"name":10,"us":[]}}"#,
            r#"{"ie":21,"const":{"name":11,"us":[]}}"#,
            r#"{"ie":22,"app":{"fn":12,"arg":13}}"#,
            r#"{"ie":23,"app":{"fn":22,"arg":14}}"#,
            r#"{"ie":24,"app":{"fn":23,"arg":15}}"#,
            r#"{"ie":25,"app":{"fn":24,"arg":16}}"#,
            r#"{"ie":26,"app":{"fn":25,"arg":17}}"#,
            r#"{"ie":27,"app":{"fn":26,"arg":18}}"#,
            r#"{"ie":28,"app":{"fn":27,"arg":19}}"#,
            r#"{"ie":29,"app":{"fn":28,"arg":20}}"#,
            r#"{"ie":30,"app":{"fn":29,"arg":21}}"#,
            r#"{"ie":31,"const":{"name":12,"us":[]}}"#,
            r#"{"ie":32,"app":{"fn":1,"arg":0}}"#,
            r#"{"ie":33,"const":{"name":15,"us":[]}}"#,
            r#"{"ie":34,"app":{"fn":30,"arg":33}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"def":{"name":14,"levelParams":[],"type":0,"value":0,"hints":"abbrev","safety":"safe","all":[14]}}"#,
            r#"{"def":{"name":2,"levelParams":[],"type":0,"value":2,"hints":"abbrev","safety":"safe","all":[2]}}"#,
            r#"{"def":{"name":3,"levelParams":[],"type":0,"value":3,"hints":"abbrev","safety":"safe","all":[3]}}"#,
            r#"{"def":{"name":4,"levelParams":[],"type":0,"value":4,"hints":"abbrev","safety":"safe","all":[4]}}"#,
            r#"{"def":{"name":5,"levelParams":[],"type":0,"value":5,"hints":"abbrev","safety":"safe","all":[5]}}"#,
            r#"{"def":{"name":6,"levelParams":[],"type":0,"value":6,"hints":"abbrev","safety":"safe","all":[6]}}"#,
            r#"{"def":{"name":7,"levelParams":[],"type":0,"value":7,"hints":"abbrev","safety":"safe","all":[7]}}"#,
            r#"{"def":{"name":8,"levelParams":[],"type":0,"value":8,"hints":"abbrev","safety":"safe","all":[8]}}"#,
            r#"{"def":{"name":9,"levelParams":[],"type":0,"value":9,"hints":"abbrev","safety":"safe","all":[9]}}"#,
            r#"{"def":{"name":10,"levelParams":[],"type":0,"value":10,"hints":"abbrev","safety":"safe","all":[10]}}"#,
            r#"{"def":{"name":11,"levelParams":[],"type":0,"value":11,"hints":"abbrev","safety":"safe","all":[11]}}"#,
            r#"{"def":{"name":15,"levelParams":[],"type":0,"value":32,"hints":"abbrev","safety":"safe","all":[15]}}"#,
            r#"{"def":{"name":12,"levelParams":[],"type":0,"value":34,"hints":"abbrev","safety":"safe","all":[12]}}"#,
            r#"{"thm":{"name":13,"levelParams":[],"type":0,"value":31,"all":[13]}}"#,
        ],
        &targets,
    );
    let analysis = analyze_export(&export).expect("analyze sorry positions");
    let top = analysis
        .target(export.resolve_target("Top").unwrap())
        .unwrap();
    let expected: Vec<NameId> = d_names
        .into_iter()
        .map(|n| export.resolve_target(n).unwrap())
        .collect();
    assert_eq!(top.sorry_ax().unwrap().direct_users(), expected.as_slice());

    // Every single-path `d_*` target must independently reach `sorryAx` through
    // its specific expression sub-edge (guarding against dropped closure edges).
    for name in d_names {
        let did = export.resolve_target(name).unwrap();
        let rec = analysis.target(did).unwrap();
        let report = rec
            .sorry_ax()
            .unwrap_or_else(|| panic!("target {name} must reach sorryAx via its expr edge"));
        assert_eq!(report.direct_users(), &[did], "direct user for {name}");
    }

    // Target equal to sorryAx itself reports SorryAx with empty direct_users.
    let self_sorry = analysis
        .target(export.resolve_target("sorryAx").unwrap())
        .unwrap();
    assert!(self_sorry.sorry_ax().unwrap().direct_users().is_empty());
}

#[test]
fn multi_inductive_block_closure_reaches_second_block_axiom() {
    let export = parse(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"ax_in_b2"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"B1"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"c"}}"#,
            r#"{"in":4,"str":{"pre":2,"str":"rec"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"B2"}}"#,
            r#"{"in":6,"str":{"pre":5,"str":"c"}}"#,
            r#"{"in":7,"str":{"pre":5,"str":"rec"}}"#,
            r#"{"in":8,"str":{"pre":0,"str":"Top"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#,
            r#"{"ie":2,"const":{"name":6,"us":[]}}"#,
            r#"{"ie":3,"const":{"name":3,"us":[]}}"#,
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#,
            r#"{"inductive":{"types":[{"name":5,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[5],"ctors":[6],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":6,"levelParams":[],"type":0,"induct":5,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":7,"levelParams":[],"type":0,"all":[5],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":6,"nfields":0,"rhs":1}],"k":false,"isUnsafe":false}]}}"#,
            r#"{"inductive":{"types":[{"name":2,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[2],"ctors":[3],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[{"name":3,"levelParams":[],"type":2,"induct":2,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":4,"levelParams":[],"type":0,"all":[2],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":3,"nfields":0,"rhs":0}],"k":false,"isUnsafe":false}]}}"#,
            r#"{"thm":{"name":8,"levelParams":[],"type":0,"value":3,"all":[8]}}"#,
        ],
        &["Top"],
    );
    let analysis = analyze_export(&export).expect("two-block closure");
    let rec = &analysis.targets()[0];
    assert_eq!(rec.other().len(), 1);
    assert_eq!(
        rec.other()[0].name(),
        export.resolve_target("ax_in_b2").unwrap()
    );
}

#[test]
fn canonical_axiom_bundle_digest_sensitive_to_every_traversal_edge() {
    // Mutating ONLY Leaf's type (sort 0 -> sort 1) across all 7 declaration /
    // implicit edges, a second inductive block, and all 10 expression child
    // edges (App fn/arg, Lam ty/body, ForallE ty/body, LetE ty/value/body,
    // Proj struct) must change the canonical bundle digest reported for
    // `propext` (since `canonical_decl_digest(propext)` hashes `Leaf` by name
    // alone, any change proves the bundle walk traversed that exact edge).
    let ind = |t: u32, c: u32, r: u32, cty: u32, rhs: u32| -> String {
        format!(
            r#"{{"inductive":{{"types":[{{"name":{t},"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[{t}],"ctors":[{c}],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}}],"ctors":[{{"name":{c},"levelParams":[],"type":{cty},"induct":{t},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{r},"levelParams":[],"type":0,"all":[{t}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{c},"nfields":0,"rhs":{rhs}}}],"k":false,"isUnsafe":false}}]}}}}"#
        )
    };
    let mk = |extra: &[String], ax_ty: u32, leaf_ty: u32| {
        let mut lines: Vec<String> = [
            r#"{"in":1,"str":{"pre":0,"str":"Leaf"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"propext"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"Char"}}"#,
            r#"{"in":5,"str":{"pre":4,"str":"ofNat"}}"#,
            r#"{"in":6,"str":{"pre":0,"str":"String"}}"#,
            r#"{"in":7,"str":{"pre":6,"str":"ofList"}}"#,
            r#"{"in":8,"str":{"pre":0,"str":"Mid"}}"#,
            r#"{"in":9,"str":{"pre":8,"str":"c"}}"#,
            r#"{"in":10,"str":{"pre":8,"str":"rec"}}"#,
            r#"{"in":11,"str":{"pre":0,"str":"B2"}}"#,
            r#"{"in":12,"str":{"pre":11,"str":"c"}}"#,
            r#"{"in":13,"str":{"pre":11,"str":"rec"}}"#,
            r#"{"il":1,"succ":0}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"sort":1}"#,
            r#"{"ie":2,"const":{"name":1,"us":[]}}"#,
            r#"{"ie":3,"const":{"name":8,"us":[]}}"#,
            r#"{"ie":4,"proj":{"typeName":8,"idx":0,"struct":0}}"#,
            r#"{"ie":5,"natVal":"1"}"#,
            r#"{"ie":6,"strVal":"x"}"#,
            r#"{"ie":7,"const":{"name":9,"us":[]}}"#,
            r#"{"ie":8,"const":{"name":12,"us":[]}}"#,
            r#"{"ie":9,"app":{"fn":2,"arg":0}}"#,
            r#"{"ie":10,"app":{"fn":0,"arg":2}}"#,
            r#"{"ie":11,"lam":{"name":8,"type":2,"body":0,"binderInfo":"default"}}"#,
            r#"{"ie":12,"lam":{"name":8,"type":0,"body":2,"binderInfo":"default"}}"#,
            r#"{"ie":13,"forallE":{"name":8,"type":2,"body":0,"binderInfo":"default"}}"#,
            r#"{"ie":14,"forallE":{"name":8,"type":0,"body":2,"binderInfo":"default"}}"#,
            r#"{"ie":15,"letE":{"name":8,"type":2,"value":0,"body":0,"nondep":false}}"#,
            r#"{"ie":16,"letE":{"name":8,"type":0,"value":2,"body":0,"nondep":false}}"#,
            r#"{"ie":17,"letE":{"name":8,"type":0,"value":0,"body":2,"nondep":false}}"#,
            r#"{"ie":18,"proj":{"typeName":8,"idx":0,"struct":2}}"#,
        ]
        .into_iter()
        .map(String::from)
        .collect();
        lines.push(format!(
            r#"{{"axiom":{{"name":1,"levelParams":[],"type":{leaf_ty},"isUnsafe":false}}}}"#
        ));
        lines.extend(extra.iter().cloned());
        lines.push(format!(
            r#"{{"axiom":{{"name":2,"levelParams":[],"type":{ax_ty},"isUnsafe":false}}}}"#
        ));
        let refs: Vec<&str> = lines.iter().map(String::as_str).collect();
        let e = parse(&refs, &["propext"]);
        let analysis = analyze_export(&e).expect("propext bundle analysis");
        let propext_id = e.resolve_target("propext").unwrap();
        let rec = analysis.targets()[0]
            .other()
            .iter()
            .find(|o| o.name() == propext_id)
            .expect("impersonated propext record");
        assert!(rec.impersonated_standard());
        rec.canonical_digest().expect("observed bundle digest")
    };
    let neutral_mid = r#"{"axiom":{"name":8,"levelParams":[],"type":0,"isUnsafe":false}}"#;
    let cases: [(&str, u32, Vec<String>); 18] = [
        (
            "def_val",
            3,
            vec![
                r#"{"def":{"name":8,"levelParams":[],"type":0,"value":2,"hints":"abbrev","safety":"safe","all":[8]}}"#.into(),
            ],
        ),
        (
            "opaque_val",
            3,
            vec![
                r#"{"opaque":{"name":8,"levelParams":[],"type":0,"value":2,"all":[8],"isUnsafe":false}}"#.into(),
            ],
        ),
        (
            "proj_typeName",
            4,
            vec![
                r#"{"def":{"name":8,"levelParams":[],"type":2,"value":0,"hints":"abbrev","safety":"safe","all":[8]}}"#.into(),
            ],
        ),
        (
            "natVal",
            5,
            vec![
                r#"{"def":{"name":3,"levelParams":[],"type":0,"value":2,"hints":"abbrev","safety":"safe","all":[3]}}"#.into(),
            ],
        ),
        (
            "strVal_char",
            6,
            vec![
                r#"{"def":{"name":5,"levelParams":[],"type":0,"value":2,"hints":"abbrev","safety":"safe","all":[5]}}"#.into(),
                r#"{"axiom":{"name":7,"levelParams":[],"type":0,"isUnsafe":false}}"#.into(),
            ],
        ),
        (
            "strVal_string",
            6,
            vec![
                r#"{"axiom":{"name":5,"levelParams":[],"type":0,"isUnsafe":false}}"#.into(),
                r#"{"def":{"name":7,"levelParams":[],"type":0,"value":2,"hints":"abbrev","safety":"safe","all":[7]}}"#.into(),
            ],
        ),
        ("rec_rhs", 7, vec![ind(8, 9, 10, 0, 2)]),
        (
            "second_ind_block",
            7,
            vec![ind(11, 12, 13, 0, 2), ind(8, 9, 10, 8, 0)],
        ),
        ("expr_app_fn", 9, vec![]),
        ("expr_app_arg", 10, vec![]),
        ("expr_lam_ty", 11, vec![]),
        ("expr_lam_body", 12, vec![]),
        ("expr_forall_ty", 13, vec![]),
        ("expr_forall_body", 14, vec![]),
        ("expr_let_ty", 15, vec![]),
        ("expr_let_val", 16, vec![]),
        ("expr_let_body", 17, vec![]),
        ("expr_proj_struct", 18, vec![neutral_mid.into()]),
    ];
    for (label, ax_ty, extra) in &cases {
        assert_ne!(
            mk(extra, *ax_ty, 0),
            mk(extra, *ax_ty, 1),
            "bundle edge {label}"
        );
    }
}
