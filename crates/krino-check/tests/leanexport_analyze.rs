#![forbid(unsafe_code)]

//! Pinned-toolchain integration test verifying proof-side axiom analysis
//! against Lean 4.37.1 exports, `Lean.collectAxioms`, empirical invariance of
//! the three canonical standard-axiom bundle digests (`krino.canon/0`),
//! `sorryAx`, `_native`, legacy-native axioms, and standard-axiom
//! impersonators (recursor-rule-only axioms are covered by generated exports in
//! `axiom_analysis.rs`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use krino_check::analyze::{
    AxiomClass, StandardAxiomKind, analyze_export, analyze_handoff_proof,
    expected_standard_axiom_digest,
};
use krino_check::export::{
    DeclKind, ExportLimits, ExprId, ExprNode, NameComponent, NameId, ParsedExport,
    parse_export_stream,
};
use krino_check::seal::{SealBundleRequest, open_for_check, seal_export_bundle};
use krino_check::sha256::{Digest, sha256};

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

struct Toolchain {
    root: PathBuf,
    lean: PathBuf,
    leanexport: PathBuf,
    paranoid: PathBuf,
}

impl Toolchain {
    fn from_env() -> Self {
        let root = match std::env::var_os("KRINO_LEAN_TOOLCHAIN_DIR") {
            Some(v) if !v.is_empty() => PathBuf::from(v),
            _ => panic!(
                "KRINO_LEAN_TOOLCHAIN_DIR must be set to the unpacked pinned Lean toolchain directory"
            ),
        };
        let bin = root.join("bin");
        let lean = bin.join("lean");
        let leanexport = bin.join("leanexport");
        let paranoid = bin.join("leanchecker-paranoid");
        for (name, p) in [
            ("lean", &lean),
            ("leanexport", &leanexport),
            ("leanchecker-paranoid", &paranoid),
        ] {
            assert!(
                p.is_file(),
                "pinned {name} binary not found at {}",
                p.display()
            );
        }
        Self {
            root,
            lean,
            leanexport,
            paranoid,
        }
    }

    fn compile_module(&self, work_dir: &Path, module: &str, source: &str) {
        let lean_file = format!("{module}.lean");
        let olean_file = format!("{module}.olean");
        fs::write(work_dir.join(&lean_file), source).expect("write lean source");
        let compile = Command::new(&self.lean)
            .args(["-o", &olean_file, &lean_file])
            .current_dir(work_dir)
            .env_clear()
            .stdin(Stdio::null())
            .output()
            .unwrap_or_else(|e| panic!("failed to run {}: {e}", self.lean.display()));
        assert!(
            compile.status.success(),
            "lean failed on {module} ({}): stdout={:?} stderr={:?}",
            compile.status,
            String::from_utf8_lossy(&compile.stdout),
            String::from_utf8_lossy(&compile.stderr),
        );
    }

    fn export_module(&self, work_dir: &Path, module: &str, targets: &[&str]) -> Vec<u8> {
        let mut args: Vec<&str> = vec![module, "--"];
        args.extend_from_slice(targets);
        let export = Command::new(&self.leanexport)
            .args(args)
            .current_dir(work_dir)
            .env_clear()
            .env("LEAN_SYSROOT", &self.root)
            .env("LEAN_PATH", work_dir)
            .env("LEAN_ABORT_ON_PANIC", "1")
            .stdin(Stdio::null())
            .output()
            .unwrap_or_else(|e| panic!("failed to run {}: {e}", self.leanexport.display()));
        assert!(
            export.status.success(),
            "leanexport failed on {module} ({}): stdout={:?} stderr={:?}",
            export.status,
            String::from_utf8_lossy(&export.stdout),
            String::from_utf8_lossy(&export.stderr),
        );
        export.stdout
    }

    fn compile_and_export(
        &self,
        work_dir: &Path,
        module: &str,
        source: &str,
        targets: &[&str],
    ) -> Vec<u8> {
        self.compile_module(work_dir, module, source);
        self.export_module(work_dir, module, targets)
    }

    fn collect_axioms(
        &self,
        work_dir: &Path,
        script_path: &Path,
        module: &str,
        target: &str,
    ) -> BTreeSet<String> {
        let out = Command::new(&self.lean)
            .args(["--run", script_path.to_str().unwrap(), module, target])
            .current_dir(work_dir)
            .env_clear()
            .env("LEAN_SYSROOT", &self.root)
            .env("LEAN_PATH", work_dir)
            .env("LEAN_ABORT_ON_PANIC", "1")
            .env("TMPDIR", work_dir)
            .stdin(Stdio::null())
            .output()
            .unwrap_or_else(|e| panic!("failed to run collectAxioms: {e}"));
        assert!(
            out.status.success(),
            "collectAxioms failed on {module}/{target} ({}): stdout={:?} stderr={:?}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        let text = String::from_utf8(out.stdout).expect("utf-8 collectAxioms output");
        text.trim()
            .split(", ")
            .filter(|s| !s.is_empty())
            .map(ToString::to_string)
            .collect()
    }

    fn verify_paranoid_accepts(&self, export_path: &Path) {
        let out = Command::new(&self.paranoid)
            .arg("--from-export")
            .arg(export_path)
            .env_clear()
            .env("LEAN_ABORT_ON_PANIC", "1")
            .stdin(Stdio::null())
            .output()
            .unwrap_or_else(|e| panic!("failed to run {}: {e}", self.paranoid.display()));
        assert!(
            out.status.success(),
            "leanchecker-paranoid rejected {} ({}): stdout={:?} stderr={:?}",
            export_path.display(),
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
}

fn dotted_name(export: &ParsedExport, id: krino_check::export::NameId) -> String {
    export
        .name_components(id)
        .into_iter()
        .map(|c| match c {
            NameComponent::Str(s) => s.to_string(),
            NameComponent::Num(n) => n.to_string(),
        })
        .collect::<Vec<_>>()
        .join(".")
}

fn collect_axiom_type_deps(export: &ParsedExport, axiom: NameId) -> Vec<String> {
    let Some(ax_decl) = export.decl(axiom) else {
        return Vec::new();
    };
    let mut visited_decls = vec![false; export.unique_name_count()];
    let mut visited_exprs = vec![false; export.expr_count()];
    let mut decl_stack: Vec<NameId> = Vec::new();
    let mut expr_stack: Vec<ExprId> = vec![ax_decl.ty()];
    let mut deps: BTreeSet<String> = BTreeSet::new();
    visited_decls[axiom.raw() as usize] = true;
    let enqueue = |id: NameId, vis: &mut [bool], st: &mut Vec<NameId>| {
        let idx = id.raw() as usize;
        if !vis[idx] {
            vis[idx] = true;
            st.push(id);
        }
    };
    loop {
        while let Some(eid) = expr_stack.pop() {
            let idx = eid.raw() as usize;
            if visited_exprs[idx] {
                continue;
            }
            visited_exprs[idx] = true;
            match export.expr(eid) {
                ExprNode::BVar(_) | ExprNode::Sort(_) => {}
                ExprNode::Const { name, .. } => enqueue(name, &mut visited_decls, &mut decl_stack),
                ExprNode::App { func, arg } => {
                    expr_stack.push(arg);
                    expr_stack.push(func);
                }
                ExprNode::Lam { ty, body, .. } | ExprNode::ForallE { ty, body, .. } => {
                    expr_stack.push(body);
                    expr_stack.push(ty);
                }
                ExprNode::LetE {
                    ty, value, body, ..
                } => {
                    expr_stack.push(body);
                    expr_stack.push(value);
                    expr_stack.push(ty);
                }
                ExprNode::Proj {
                    type_name,
                    struct_expr,
                    ..
                } => {
                    enqueue(type_name, &mut visited_decls, &mut decl_stack);
                    expr_stack.push(struct_expr);
                }
                ExprNode::NatVal(_) => {
                    if let Some(n) = export.implicit_nat() {
                        enqueue(n, &mut visited_decls, &mut decl_stack);
                    }
                }
                ExprNode::StrVal(_) => {
                    if let Some(c) = export.implicit_char_of_nat() {
                        enqueue(c, &mut visited_decls, &mut decl_stack);
                    }
                    if let Some(s) = export.implicit_string_of_list() {
                        enqueue(s, &mut visited_decls, &mut decl_stack);
                    }
                }
            }
        }
        let Some(dep_id) = decl_stack.pop() else {
            break;
        };
        deps.insert(dotted_name(export, dep_id));
        if let Some(dep_decl) = export.decl(dep_id) {
            expr_stack.push(dep_decl.ty());
            match dep_decl.kind() {
                DeclKind::Def { value, .. } | DeclKind::Opaque { value, .. } => {
                    expr_stack.push(*value);
                }
                DeclKind::InductiveType {
                    block, all, ctors, ..
                } => {
                    let blk = export.inductive_block(*block);
                    for &m in blk
                        .types()
                        .iter()
                        .chain(blk.ctors().iter())
                        .chain(blk.recs().iter())
                        .chain(all.iter())
                        .chain(ctors.iter())
                    {
                        enqueue(m, &mut visited_decls, &mut decl_stack);
                    }
                }
                DeclKind::InductiveCtor { block, induct, .. } => {
                    let blk = export.inductive_block(*block);
                    for &m in blk
                        .types()
                        .iter()
                        .chain(blk.ctors().iter())
                        .chain(blk.recs().iter())
                    {
                        enqueue(m, &mut visited_decls, &mut decl_stack);
                    }
                    enqueue(*induct, &mut visited_decls, &mut decl_stack);
                }
                DeclKind::InductiveRec {
                    block, all, rules, ..
                } => {
                    let blk = export.inductive_block(*block);
                    for &m in blk
                        .types()
                        .iter()
                        .chain(blk.ctors().iter())
                        .chain(blk.recs().iter())
                        .chain(all.iter())
                    {
                        enqueue(m, &mut visited_decls, &mut decl_stack);
                    }
                    for r in rules {
                        enqueue(r.ctor(), &mut visited_decls, &mut decl_stack);
                        expr_stack.push(r.rhs());
                    }
                }
                DeclKind::Axiom | DeclKind::Quot { .. } | DeclKind::Thm { .. } => {}
            }
        }
    }
    deps.into_iter().collect()
}

struct ObservedStdStats {
    digests: BTreeMap<StandardAxiomKind, BTreeSet<Digest>>,
    samples: BTreeMap<StandardAxiomKind, BTreeSet<String>>,
    deps: BTreeMap<StandardAxiomKind, Vec<String>>,
}

fn record_std_digests(
    stats: &mut ObservedStdStats,
    sample_label: &str,
    export: &ParsedExport,
    analysis: &krino_check::analyze::ExportAnalysis,
) {
    for target in analysis.targets() {
        let tname = dotted_name(export, target.target());
        for rec in target.axioms() {
            let Some(d) = rec.canonical_digest() else {
                continue;
            };
            let kind = match rec.class() {
                AxiomClass::Standard(k) => k,
                AxiomClass::Other {
                    impersonated_standard: true,
                    ..
                } => match dotted_name(export, rec.name()).as_str() {
                    "propext" => StandardAxiomKind::Propext,
                    "Classical.choice" => StandardAxiomKind::ClassicalChoice,
                    "Quot.sound" => StandardAxiomKind::QuotSound,
                    other => panic!("unexpected standard-name impersonator {other}"),
                },
                _ => continue,
            };
            stats.digests.entry(kind).or_default().insert(d);
            stats
                .samples
                .entry(kind)
                .or_default()
                .insert(format!("{sample_label}/{tname}"));
            stats
                .deps
                .entry(kind)
                .or_insert_with(|| collect_axiom_type_deps(export, rec.name()));
        }
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_toolchain_axiom_analysis_matches_collect_axioms_and_verifies_all_classes() {
    let tc = Toolchain::from_env();
    let tmp = TempDir::new("krino-leanexport-analyze");
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("repo root");
    let corpus_dir = repo_root.join("corpus").join("core");

    let collect_script = concat!(
        "import Lean\n",
        "open Lean\n",
        "def main (args : List String) : IO Unit := do\n",
        "  let [modStr, constStr] := args | throw (IO.userError \"args\")\n",
        "  let sysroot <- Lean.findSysroot\n",
        "  Lean.initSearchPath sysroot\n",
        "  let env <- importModules #[{ module := modStr.toName }] {}\n",
        "  if !env.contains constStr.toName then throw (IO.userError s!\"missing constant {constStr}\")\n",
        "  let (axs, _) <- ((Lean.collectAxioms constStr.toName : CoreM (Array Name)).toIO { fileName := \"<check>\", fileMap := default } { env })\n",
        "  let sorted := axs.qsort Name.lt\n",
        "  IO.println (String.intercalate \", \" (sorted.toList.map toString))\n",
    );
    let script_path = tmp.path().join("collect_axioms.lean");
    fs::write(&script_path, collect_script).expect("write collect_axioms.lean");

    let mut std_stats = ObservedStdStats {
        digests: BTreeMap::new(),
        samples: BTreeMap::new(),
        deps: BTreeMap::new(),
    };

    // 1. Export, seal, open, and analyze all 7 core corpus theorems + unfinished/later,
    //    deferring standard-axiom classification assertions until after all positive
    //    digests are collected and checked for single-value invariance + pinned match.
    let core_cases: &[(&str, &str, &str, &[StandardAxiomKind], bool)] = &[
        (
            "induction",
            "AnalyzeInd",
            "total_append",
            &[
                StandardAxiomKind::ClassicalChoice,
                StandardAxiomKind::QuotSound,
                StandardAxiomKind::Propext,
            ],
            false,
        ),
        ("indexed", "AnalyzeIdx", "Vec.length_toList", &[], false),
        (
            "quotient",
            "AnalyzeQuot",
            "Same.equivalence",
            &[
                StandardAxiomKind::ClassicalChoice,
                StandardAxiomKind::QuotSound,
                StandardAxiomKind::Propext,
            ],
            false,
        ),
        (
            "quotient",
            "AnalyzeQuot",
            "Difference.shift",
            &[
                StandardAxiomKind::ClassicalChoice,
                StandardAxiomKind::QuotSound,
                StandardAxiomKind::Propext,
            ],
            false,
        ),
        (
            "numbers",
            "AnalyzeNum",
            "factors_of_mersenne_67",
            &[],
            false,
        ),
        ("numbers", "AnalyzeNum", "remainder", &[], false),
        (
            "recursion",
            "AnalyzeRec",
            "euclid_zero",
            &[StandardAxiomKind::QuotSound, StandardAxiomKind::Propext],
            false,
        ),
        ("unfinished", "AnalyzeUnf", "later", &[], true),
    ];

    let core_work = tmp.path().join("core");
    fs::create_dir(&core_work).unwrap();
    let mut compiled: BTreeSet<&str> = BTreeSet::new();
    let mut core_results = Vec::with_capacity(core_cases.len());

    for (idx, &(stem, module, target, expected_std, expect_sorry)) in core_cases.iter().enumerate()
    {
        let src = fs::read_to_string(corpus_dir.join(format!("{stem}.lean"))).unwrap();
        if compiled.insert(module) {
            tc.compile_module(&core_work, module, &src);
        }
        let bytes = tc.export_module(&core_work, module, &[target]);

        let bundle_dir = tmp.path().join(format!("bundle-{idx}"));
        let priv_dir = tmp.path().join(format!("priv-{idx}"));
        fs::create_dir(&bundle_dir).unwrap();
        fs::create_dir(&priv_dir).unwrap();
        let sealed = seal_export_bundle(&SealBundleRequest {
            output_dir: &bundle_dir,
            proof_filename: "proof.ndjson",
            proof_bytes: &bytes,
            statement: None,
            targets: &[target],
            rewrite_spans: None,
            source_sha256: sha256(src.as_bytes()),
            exporter_sha256: sha256(b"leanexport"),
            compile_job_id: (idx + 1) as u64,
            limits: ExportLimits::default(),
        })
        .expect("seal core corpus export");
        let handoff = open_for_check(
            &sealed.manifest_path,
            &bundle_dir,
            &priv_dir,
            sealed.seal_digest,
            ExportLimits::default(),
        )
        .expect("open core handoff");
        let (parsed, analysis) =
            analyze_handoff_proof(&handoff, ExportLimits::default()).expect("analyze core handoff");
        record_std_digests(&mut std_stats, stem, &parsed, &analysis);
        let lean_set = tc.collect_axioms(&core_work, &script_path, module, target);
        core_results.push((
            stem,
            target,
            expected_std,
            expect_sorry,
            parsed,
            analysis,
            lean_set,
        ));
    }

    // 2. Direct standard-all-three module to increase sample diversity for canonical
    //    standard-axiom digest invariance (collected before classification checks).
    let (std_parsed, std_analysis) = {
        let std_dir = tmp.path().join("std-all");
        fs::create_dir(&std_dir).unwrap();
        let std_src = concat!(
            "theorem use_propext : Iff True True -> True = True := propext\n",
            "theorem use_choice : True := let _ := Classical.choice (Nonempty.intro (0 : Nat)); trivial\n",
            "theorem use_em (p : Prop) : Or p (Not p) := Classical.em p\n",
        );
        let bytes = tc.compile_and_export(
            &std_dir,
            "StdAllMod",
            std_src,
            &["use_propext", "use_choice", "use_em"],
        );
        let parsed = parse_export_stream(
            &mut Cursor::new(bytes),
            &["use_propext", "use_choice", "use_em"],
            ExportLimits::default(),
        )
        .unwrap();
        let analysis = analyze_export(&parsed).unwrap();
        record_std_digests(&mut std_stats, "std_all_three", &parsed, &analysis);
        (parsed, analysis)
    };

    // 2b. Verify empirical single-value invariance across ALL positive exports
    //     and compare all three observed digests together against compiled pins
    //     (reusable whenever the pinned Lean release changes).
    let mut mismatches = Vec::new();
    let mut summary_lines = Vec::new();
    for kind in [
        StandardAxiomKind::Propext,
        StandardAxiomKind::ClassicalChoice,
        StandardAxiomKind::QuotSound,
    ] {
        let digests = std_stats
            .digests
            .get(&kind)
            .unwrap_or_else(|| panic!("standard axiom {kind} was never observed"));
        assert_eq!(
            digests.len(),
            1,
            "canonical digest for {kind} varied across exports: {digests:?}"
        );
        let only = *digests.iter().next().unwrap();
        let sample_list: Vec<&str> = std_stats.samples[&kind]
            .iter()
            .map(String::as_str)
            .collect();
        let dep_list: &[String] = &std_stats.deps[&kind];
        summary_lines.push(format!(
            "{kind}={only} samples={sample_list:?} deps={dep_list:?}"
        ));
        if only != expected_standard_axiom_digest(kind) {
            mismatches.push(format!("{kind}={only}"));
        }
    }
    assert!(
        mismatches.is_empty(),
        "compiled standard axiom digest mismatch ({}):\n{}",
        mismatches.join(", "),
        summary_lines.join("\n")
    );

    // 2c. Now run exact per-case classification and Lean.collectAxioms assertions.
    for (stem, target, expected_std, expect_sorry, parsed, analysis, lean_set) in core_results {
        let rec = &analysis.targets()[0];
        let krino_set: BTreeSet<String> = rec
            .axioms()
            .iter()
            .map(|a| dotted_name(&parsed, a.name()))
            .collect();
        assert_eq!(
            krino_set, lean_set,
            "axiom set mismatch against Lean.collectAxioms for {stem}/{target}"
        );
        assert_eq!(
            rec.standard(),
            expected_std,
            "standard axioms for {stem}/{target}"
        );
        assert!(rec.native().is_empty());
        assert!(rec.other().is_empty());
        if expect_sorry {
            let sr = rec.sorry_ax().expect("sorryAx expected");
            assert_eq!(sr.direct_users(), &[parsed.resolve_target(target).unwrap()]);
            assert!(!rec.has_only_standard_axioms());
        } else {
            assert!(rec.sorry_ax().is_none());
            assert!(rec.has_only_standard_axioms());
        }
    }
    assert_eq!(
        std_analysis
            .target(std_parsed.resolve_target("use_propext").unwrap())
            .unwrap()
            .standard(),
        &[StandardAxiomKind::Propext]
    );
    assert_eq!(
        std_analysis
            .target(std_parsed.resolve_target("use_choice").unwrap())
            .unwrap()
            .standard(),
        &[StandardAxiomKind::ClassicalChoice]
    );
    assert_eq!(
        std_analysis
            .target(std_parsed.resolve_target("use_em").unwrap())
            .unwrap()
            .standard(),
        &[
            StandardAxiomKind::ClassicalChoice,
            StandardAxiomKind::QuotSound,
            StandardAxiomKind::Propext,
        ]
    );
    let std_export_ns: Vec<String> = std_analysis
        .export_declared_non_standard_axioms()
        .iter()
        .map(|&id| dotted_name(&std_parsed, id))
        .collect();
    for std_name in ["propext", "Classical.choice", "Quot.sound"] {
        assert!(
            !std_export_ns.iter().any(|n| n == std_name),
            "genuine standard axiom {std_name} must be excluded from export_declared_non_standard_axioms"
        );
    }

    // 3. Native, fake native, custom, unused custom, and three legacy native axioms.
    let inline_cases: &[(&str, &str, &str, &[&str])] = &[
        (
            "native_decide",
            "AxNativeDecide",
            "theorem uses_native : 2 + 2 = 4 := by native_decide\n",
            &["uses_native"],
        ),
        (
            "decide_plus_native",
            "AxDecideNative",
            "theorem uses_decide_native : 2 + 2 = 4 := by decide +native\n",
            &["uses_decide_native"],
        ),
        (
            "fake_native",
            "AxFakeNative",
            "axiom fake_decl._native.native_decide.ax_1_1 : False\ntheorem uses_fake : False := fake_decl._native.native_decide.ax_1_1\n",
            &["uses_fake"],
        ),
        (
            "custom_axiom",
            "AxCustom",
            "axiom my_custom_ax : False\ntheorem uses_custom : False := my_custom_ax\n",
            &["uses_custom"],
        ),
        (
            "unused_custom",
            "AxUnused",
            "axiom unused_ax : False\ntheorem ok_thm : True := trivial\n",
            &["ok_thm", "unused_ax"],
        ),
        (
            "legacy_trust_compiler",
            "AxLegacyTrust",
            "axiom Lean.trustCompiler : True\ntheorem uses_trust : True := Lean.trustCompiler\n",
            &["uses_trust"],
        ),
        (
            "legacy_of_reduce_nat",
            "AxLegacyRedNat",
            concat!(
                "opaque Lean.reduceNat : Nat -> Nat := fun x => x\n",
                "axiom Lean.ofReduceNat : forall a b : Nat, Lean.reduceNat a = b -> a = b\n",
                "theorem uses_red_nat (a b : Nat) (h : Lean.reduceNat a = b) : a = b := Lean.ofReduceNat a b h\n",
            ),
            &["uses_red_nat"],
        ),
        (
            "legacy_of_reduce_bool",
            "AxLegacyRedBool",
            concat!(
                "opaque Lean.reduceBool : Bool -> Bool := fun x => x\n",
                "axiom Lean.ofReduceBool : forall a b : Bool, Lean.reduceBool a = b -> a = b\n",
                "theorem uses_red_bool (a b : Bool) (h : Lean.reduceBool a = b) : a = b := Lean.ofReduceBool a b h\n",
            ),
            &["uses_red_bool"],
        ),
    ];

    for &(label, module, src, targets) in inline_cases {
        let d = tmp.path().join(format!("inline-{label}"));
        fs::create_dir(&d).unwrap();
        let bytes = tc.compile_and_export(&d, module, src, targets);
        let parsed =
            parse_export_stream(&mut Cursor::new(bytes), targets, ExportLimits::default()).unwrap();
        let analysis = analyze_export(&parsed).unwrap();
        let export_ns: Vec<String> = analysis
            .export_declared_non_standard_axioms()
            .iter()
            .map(|&id| dotted_name(&parsed, id))
            .collect();
        match label {
            "native_decide" => {
                let t = &analysis.targets()[0];
                assert!(!t.has_only_standard_axioms());
                let names: Vec<String> = t
                    .native()
                    .iter()
                    .map(|&n| dotted_name(&parsed, n))
                    .collect();
                assert_eq!(names, vec!["uses_native._native.native_decide.ax_1_1"]);
                assert!(
                    export_ns
                        .iter()
                        .any(|n| n == "uses_native._native.native_decide.ax_1_1")
                );
            }
            "decide_plus_native" => {
                let t = &analysis.targets()[0];
                assert!(!t.has_only_standard_axioms());
                let names: Vec<String> = t
                    .native()
                    .iter()
                    .map(|&n| dotted_name(&parsed, n))
                    .collect();
                assert_eq!(names, vec!["uses_decide_native._native.decide.ax_1_1"]);
                assert!(
                    export_ns
                        .iter()
                        .any(|n| n == "uses_decide_native._native.decide.ax_1_1")
                );
            }
            "fake_native" => {
                let t = &analysis.targets()[0];
                assert!(!t.has_only_standard_axioms());
                let names: Vec<String> = t
                    .native()
                    .iter()
                    .map(|&n| dotted_name(&parsed, n))
                    .collect();
                assert_eq!(names, vec!["fake_decl._native.native_decide.ax_1_1"]);
                assert!(
                    export_ns
                        .iter()
                        .any(|n| n == "fake_decl._native.native_decide.ax_1_1")
                );
            }
            "custom_axiom" => {
                let t = &analysis.targets()[0];
                assert!(!t.has_only_standard_axioms());
                assert_eq!(t.other().len(), 1);
                assert_eq!(dotted_name(&parsed, t.other()[0].name()), "my_custom_ax");
                assert!(!t.other()[0].impersonated_standard());
                assert!(!t.other()[0].legacy_native());
                assert!(export_ns.iter().any(|n| n == "my_custom_ax"));
            }
            "unused_custom" => {
                let ok_t = analysis
                    .target(parsed.resolve_target("ok_thm").unwrap())
                    .unwrap();
                assert!(ok_t.is_axiom_free());
                let unused_t = analysis
                    .target(parsed.resolve_target("unused_ax").unwrap())
                    .unwrap();
                assert_eq!(unused_t.other().len(), 1);
                assert_eq!(
                    dotted_name(&parsed, unused_t.other()[0].name()),
                    "unused_ax"
                );
                assert!(export_ns.iter().any(|n| n == "unused_ax"));
            }
            "legacy_trust_compiler" | "legacy_of_reduce_nat" | "legacy_of_reduce_bool" => {
                let t = &analysis.targets()[0];
                assert!(!t.has_only_standard_axioms());
                assert!(t.native().is_empty());
                assert_eq!(t.other().len(), 1);
                assert!(t.other()[0].legacy_native());
                assert!(!t.other()[0].impersonated_standard());
                let expected_name = match label {
                    "legacy_trust_compiler" => "Lean.trustCompiler",
                    "legacy_of_reduce_nat" => "Lean.ofReduceNat",
                    "legacy_of_reduce_bool" => "Lean.ofReduceBool",
                    _ => unreachable!(),
                };
                assert!(export_ns.iter().any(|n| n == expected_name));
            }
            _ => unreachable!(),
        }
    }

    // 4. Impersonated propext (1): wrong type (`axiom propext : False`),
    //    accepted by leanchecker-paranoid yet caught as impersonated_standard.
    {
        let d = tmp.path().join("spoof-propext-false");
        fs::create_dir(&d).unwrap();
        let spoof1 = concat!(
            r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4.37.1","githash":"6be762c4573d467cf3159beda61a8e74cc269a36"}}}"#,
            "\n",
            r#"{"in":1,"str":{"pre":0,"str":"False"}}"#,
            "\n",
            r#"{"in":2,"str":{"pre":1,"str":"rec"}}"#,
            "\n",
            r#"{"in":3,"str":{"pre":0,"str":"u"}}"#,
            "\n",
            r#"{"in":4,"str":{"pre":0,"str":"motive"}}"#,
            "\n",
            r#"{"in":5,"str":{"pre":0,"str":"t"}}"#,
            "\n",
            r#"{"in":6,"str":{"pre":0,"str":"propext"}}"#,
            "\n",
            r#"{"in":7,"str":{"pre":0,"str":"bad"}}"#,
            "\n",
            r#"{"il":1,"param":3}"#,
            "\n",
            r#"{"ie":0,"sort":0}"#,
            "\n",
            r#"{"ie":1,"sort":1}"#,
            "\n",
            r#"{"ie":2,"const":{"name":1,"us":[]}}"#,
            "\n",
            r#"{"ie":3,"bvar":0}"#,
            "\n",
            r#"{"ie":4,"bvar":1}"#,
            "\n",
            r#"{"ie":5,"app":{"fn":4,"arg":3}}"#,
            "\n",
            r#"{"ie":6,"forallE":{"name":5,"type":2,"body":5,"binderInfo":"default"}}"#,
            "\n",
            r#"{"ie":7,"forallE":{"name":5,"type":2,"body":1,"binderInfo":"default"}}"#,
            "\n",
            r#"{"ie":8,"forallE":{"name":4,"type":7,"body":6,"binderInfo":"default"}}"#,
            "\n",
            r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[],"recs":[{"name":2,"levelParams":[3],"type":8,"all":[1],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":0,"rules":[],"k":false,"isUnsafe":false}]}}"#,
            "\n",
            r#"{"axiom":{"name":6,"levelParams":[],"type":2,"isUnsafe":false}}"#,
            "\n",
            r#"{"ie":9,"const":{"name":6,"us":[]}}"#,
            "\n",
            r#"{"thm":{"name":7,"levelParams":[],"type":2,"value":9,"all":[7]}}"#,
            "\n",
        );
        let p = d.join("spoof1.ndjson");
        fs::write(&p, spoof1).unwrap();
        tc.verify_paranoid_accepts(&p);
        let parsed = parse_export_stream(
            &mut Cursor::new(spoof1.as_bytes()),
            &["bad"],
            ExportLimits::default(),
        )
        .unwrap();
        let analysis = analyze_export(&parsed).unwrap();
        let t = &analysis.targets()[0];
        assert!(t.standard().is_empty());
        assert_eq!(t.other().len(), 1);
        assert!(t.other()[0].impersonated_standard());
        assert_eq!(dotted_name(&parsed, t.other()[0].name()), "propext");
    }

    // 5. Impersonated propext (2): keep propext type expression shape intact,
    //    replace Iff inductive definition with a zero-field BogusIff renamed to Iff.
    {
        let d = tmp.path().join("spoof-propext-iff");
        fs::create_dir(&d).unwrap();
        let bogus_src = concat!(
            "inductive BogusIff (a b : Prop) : Prop where\n",
            "  | intro : BogusIff a b\n",
            "axiom fake_propext {a b : Prop} : BogusIff a b -> a = b\n",
            "theorem uses_bogus_propext : True = False := fake_propext BogusIff.intro\n",
        );
        let raw = tc.compile_and_export(&d, "BogusIffMod", bogus_src, &["uses_bogus_propext"]);
        let text = String::from_utf8(raw).unwrap();
        let mutated = text
            .replace("\"BogusIff\"", "\"Iff\"")
            .replace("\"fake_propext\"", "\"propext\"");
        let p = d.join("spoof2.ndjson");
        fs::write(&p, mutated.as_bytes()).unwrap();
        tc.verify_paranoid_accepts(&p);
        let parsed = parse_export_stream(
            &mut Cursor::new(mutated.as_bytes()),
            &["uses_bogus_propext"],
            ExportLimits::default(),
        )
        .unwrap();
        let analysis = analyze_export(&parsed).unwrap();
        let t = &analysis.targets()[0];
        assert!(t.standard().is_empty());
        assert_eq!(t.other().len(), 1);
        assert!(t.other()[0].impersonated_standard());
        assert_eq!(dotted_name(&parsed, t.other()[0].name()), "propext");
        assert_ne!(
            t.other()[0].canonical_digest().unwrap(),
            expected_standard_axiom_digest(StandardAxiomKind::Propext)
        );
    }

    // 6. Synthetic _native.bv_decide axiom (recursor-rule-only axioms are tested
    //    via generated format 3.1.0 exports in `axiom_analysis.rs`).
    {
        let d = tmp.path().join("synthetic-bv-rec");
        fs::create_dir(&d).unwrap();
        let bv_src = concat!(
            "axiom bv_demo._native.bv_decide.ax_1 : False\n",
            "theorem uses_bv : False := bv_demo._native.bv_decide.ax_1\n",
        );
        let bytes = tc.compile_and_export(&d, "AxBvSynth", bv_src, &["uses_bv"]);
        let parsed = parse_export_stream(
            &mut Cursor::new(bytes),
            &["uses_bv"],
            ExportLimits::default(),
        )
        .unwrap();
        let analysis = analyze_export(&parsed).unwrap();
        let t = &analysis.targets()[0];
        assert!(!t.has_only_standard_axioms());
        let names: Vec<String> = t
            .native()
            .iter()
            .map(|&n| dotted_name(&parsed, n))
            .collect();
        assert_eq!(names, vec!["bv_demo._native.bv_decide.ax_1"]);
    }
}
