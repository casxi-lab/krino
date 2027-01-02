#![forbid(unsafe_code)]

//! Pinned-toolchain integration tests for statement-side comparison
//! (`krino_check::compare`) and safe proposition rendering
//! (`krino_check::render`) on Lean 4.37.1 exports.
//!
//! Exercises the real proof-body span extraction (`extract_proof_spans.lean`),
//! pure-byte rewriting (`krino_check::rewrite::rewrite_proof_spans_to_sorry`),
//! canonical bundle sealing (`krino_check::seal`), single-pass handoff loading,
//! and statement comparison across core corpus modules (including dual-target
//! bundles), high-risk proof-in-signature / multi-target / shared-`match`
//! positives, statement/dependency mismatch negatives, and both-sides-`sorry` /
//! line-shifted `sorry` & `panic!` boundaries.

use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use krino_check::analyze::{AxiomClass, analyze_handoff_proof};
use krino_check::compare::{
    CompareErrorKind, CompareOutcome, ComparisonScope, compare_exports, compare_handoff,
};
use krino_check::export::{
    DeclKind, ExportLimits, ParsedExport, ReducibilityHints, parse_export_stream,
};
use krino_check::json::{JsonValue, parse_json};
use krino_check::render::{is_display_unsafe_char, render_name_bounded};
use krino_check::rewrite::rewrite_proof_spans_to_sorry;
use krino_check::seal::{RewriteSpan, SealBundleRequest, open_for_check, seal_export_bundle};
use krino_check::sha256::sha256;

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
    span_script: PathBuf,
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
        let span_script = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../krino-export/lean/extract_proof_spans.lean");
        for (name, p) in [
            ("lean", &lean),
            ("leanexport", &leanexport),
            ("extract_proof_spans.lean", &span_script),
        ] {
            assert!(p.is_file(), "pinned {name} not found at {}", p.display());
        }
        Self {
            root,
            lean,
            leanexport,
            span_script,
        }
    }

    fn compile_and_export(
        &self,
        work_dir: &Path,
        module: &str,
        source: &str,
        targets: &[&str],
    ) -> Vec<u8> {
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

    fn rewrite_to_statement_source(
        &self,
        work_dir: &Path,
        module: &str,
        source: &str,
        targets: &[&str],
    ) -> (String, Vec<RewriteSpan>) {
        let src_path = work_dir.join(format!("{module}_src.lean"));
        let out_json = work_dir.join(format!("{module}_spans.json"));
        fs::write(&src_path, source).expect("write span src");
        let mut args: Vec<String> = vec![
            "--run".into(),
            self.span_script.to_str().unwrap().into(),
            module.into(),
            src_path.to_str().unwrap().into(),
            out_json.to_str().unwrap().into(),
            "default".into(),
            "--".into(),
        ];
        args.extend(targets.iter().map(|t| (*t).to_string()));
        let run = Command::new(&self.lean)
            .args(&args)
            .current_dir(work_dir)
            .env_clear()
            .env("LEAN_SYSROOT", &self.root)
            .env("LEAN_ABORT_ON_PANIC", "1")
            .stdin(Stdio::null())
            .output()
            .unwrap_or_else(|e| panic!("failed to run span extractor: {e}"));
        assert!(
            run.status.success(),
            "span extraction failed on {module} ({}): stdout={:?} stderr={:?}",
            run.status,
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr),
        );
        let report_str = fs::read_to_string(&out_json).expect("read span json");
        let JsonValue::Object(root) = parse_json(&report_str, 8).expect("parse span json") else {
            panic!("span report is not an object");
        };
        let Some(JsonValue::Array(items)) = root.get("theorems") else {
            panic!("span report missing theorems array");
        };
        let mut spans = Vec::with_capacity(items.len());
        for item in items {
            let JsonValue::Object(obj) = item else {
                panic!("theorem entry is not an object");
            };
            let Some(JsonValue::Number(s)) = obj.get("start") else {
                panic!("missing start");
            };
            let Some(JsonValue::Number(e)) = obj.get("end") else {
                panic!("missing end");
            };
            spans.push(RewriteSpan {
                start: s.parse::<u64>().expect("u64 start"),
                end: e.parse::<u64>().expect("u64 end"),
            });
        }
        let rewritten = rewrite_proof_spans_to_sorry(source.as_bytes(), &spans)
            .expect("rewrite_proof_spans_to_sorry");
        (
            String::from_utf8(rewritten).expect("rewritten utf-8"),
            spans,
        )
    }

    fn seal_and_open_rewritten(
        &self,
        label: &str,
        module: &str,
        source: &str,
        targets: &[&str],
    ) -> (TempDir, krino_check::seal::CheckedHandoff) {
        let dir = TempDir::new(label);
        let proof_dir = dir.path().join("proof_work");
        let stmt_dir = dir.path().join("stmt_work");
        let span_dir = dir.path().join("span_work");
        let bundle_dir = dir.path().join("bundle");
        let private_dir = dir.path().join("private");
        for d in [&proof_dir, &stmt_dir, &span_dir, &bundle_dir, &private_dir] {
            fs::create_dir(d).expect("mkdir");
        }
        let proof_bytes = self.compile_and_export(&proof_dir, module, source, targets);
        let (stmt_source, spans) =
            self.rewrite_to_statement_source(&span_dir, module, source, targets);
        let stmt_bytes = self.compile_and_export(&stmt_dir, module, &stmt_source, targets);
        let sealed = seal_export_bundle(&SealBundleRequest {
            output_dir: &bundle_dir,
            proof_filename: "proof.ndjson",
            proof_bytes: &proof_bytes,
            statement: Some(("statement.ndjson", &stmt_bytes)),
            targets,
            rewrite_spans: Some(spans),
            source_sha256: sha256(source.as_bytes()),
            exporter_sha256: sha256(b"leanexport"),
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
        (dir, handoff)
    }

    fn export_pair_parsed(
        &self,
        label: &str,
        module: &str,
        proof_src: &str,
        stmt_src: &str,
        targets: &[&str],
    ) -> (ParsedExport, ParsedExport) {
        let dir = TempDir::new(label);
        let p_dir = dir.path().join("p");
        let s_dir = dir.path().join("s");
        fs::create_dir(&p_dir).expect("mkdir p");
        fs::create_dir(&s_dir).expect("mkdir s");
        let p_bytes = self.compile_and_export(&p_dir, module, proof_src, targets);
        let s_bytes = self.compile_and_export(&s_dir, module, stmt_src, targets);
        let proof =
            parse_export_stream(&mut Cursor::new(&p_bytes), targets, ExportLimits::default())
                .expect("parse proof");
        let stmt =
            parse_export_stream(&mut Cursor::new(&s_bytes), targets, ExportLimits::default())
                .expect("parse stmt");
        (proof, stmt)
    }
}

fn corpus_source(name: &str) -> String {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../corpus/core")
        .join(name);
    fs::read_to_string(&p).unwrap_or_else(|e| panic!("failed to read {}: {e}", p.display()))
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn core_corpus_and_unfinished_statement_compare() {
    let tc = Toolchain::from_env();
    let cases: &[(&str, &str, &[&str])] = &[
        ("induction.lean", "CoreInduction", &["total_append"]),
        ("indexed.lean", "CoreIndexed", &["Vec.length_toList"]),
        ("quotient.lean", "CoreQuotient1", &["Same.equivalence"]),
        ("quotient.lean", "CoreQuotient2", &["Difference.shift"]),
        (
            "quotient.lean",
            "CoreQuotientBoth",
            &["Same.equivalence", "Difference.shift"],
        ),
        ("numbers.lean", "CoreNumbers1", &["factors_of_mersenne_67"]),
        ("numbers.lean", "CoreNumbers2", &["remainder"]),
        (
            "numbers.lean",
            "CoreNumbersBoth",
            &["factors_of_mersenne_67", "remainder"],
        ),
        ("recursion.lean", "CoreRecursion", &["euclid_zero"]),
    ];
    for &(file, module, targets) in cases {
        let src = corpus_source(file);
        let (_dir, handoff) = tc.seal_and_open_rewritten("krino-cmp-core", module, &src, targets);
        let cmp = compare_handoff(&handoff, ExportLimits::default())
            .unwrap_or_else(|e| panic!("{file} ({targets:?}) failed compare: {e}"));
        assert_eq!(cmp.scope(), ComparisonScope::AllManifestTargets);
        assert_eq!(cmp.targets().len(), targets.len());
        for (t_res, &want) in cmp.targets().iter().zip(targets) {
            assert_eq!(t_res.target().as_str(), want);
            assert_eq!(t_res.outcome(), CompareOutcome::Match);
            assert!(!t_res.proposition().text().as_str().is_empty());
            assert!(
                t_res
                    .proposition()
                    .text()
                    .as_str()
                    .chars()
                    .all(|c| !is_display_unsafe_char(c))
            );
            assert!(t_res.compared_dep_count() > 0);
            if want == "Same.equivalence" {
                assert_eq!(
                    t_res.proposition().text().as_str(),
                    "((Equivalence.{1} ((Prod.{0, 0} Nat) Nat)) Same)"
                );
            }
        }
    }

    // Both-sides-sorry boundary (`unfinished.lean` / `later`): statement
    // comparison succeeds (the proof and statement exports state the exact same
    // theorem with `sorry`), while proof-side axiom analysis catches `sorryAx`.
    let unfinished = corpus_source("unfinished.lean");
    let (_dir, handoff) =
        tc.seal_and_open_rewritten("krino-cmp-unfin", "CoreUnfinished", &unfinished, &["later"]);
    let cmp = compare_handoff(&handoff, ExportLimits::default())
        .expect("unfinished/later statement comparison must match");
    assert_eq!(cmp.targets()[0].outcome(), CompareOutcome::Match);
    let (proof_exp, analysis) =
        analyze_handoff_proof(&handoff, ExportLimits::default()).expect("analyze unfinished");
    let t_ax = &analysis.targets()[0];
    let sorry_rep = t_ax.sorry_ax().expect("sorryAx report");
    assert_eq!(
        sorry_rep
            .direct_users()
            .iter()
            .map(|&id| render_name_bounded(&proof_exp, id).as_str().to_string())
            .collect::<Vec<_>>(),
        vec!["later"]
    );
    assert!(
        t_ax.axioms()
            .iter()
            .any(|a| a.class() == AxiomClass::SorryAx)
    );
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn high_risk_positive_sig_proof_multi_target_and_shared_match() {
    let tc = Toolchain::from_env();

    // Proof terms inside signature + heavy tactic proofs in body.
    let sig_with_proof = r#"def boundedVal (n : Nat) (h : n < 10) : Nat := n + 1

theorem sig_with_proof (a : Nat) (h : a < 5) :
    boundedVal a (by omega) = a + 1 ∧ (⟨a, by omega⟩ : Fin 10).val = a := by
  have p1 : a + 0 = a := by omega
  have p2 : a + 1 < 10 := by omega
  have p3 : (⟨a + 1, by omega⟩ : Fin 10).val = a + 1 := rfl
  exact ⟨by unfold boundedVal; omega, rfl⟩
"#;
    let (_d1, h1) = tc.seal_and_open_rewritten(
        "krino-cmp-sig1",
        "SigWithProof",
        sig_with_proof,
        &["sig_with_proof"],
    );
    let c1 = compare_handoff(&h1, ExportLimits::default()).expect("sig_with_proof must match");
    assert_eq!(c1.targets()[0].outcome(), CompareOutcome::Match);

    let sig_proof_heavy = r#"theorem sig_proof_heavy (xs : List Nat) (h : xs.length > 0) :
    xs[0]'(by omega) = xs.head (by intro he; subst he; simp at h) := by
  cases xs with
  | nil => cases h
  | cons x rest =>
    have q1 : (x :: rest)[0]'(by simp) = x := rfl
    have q2 : (x :: rest).length > 0 := by simp
    exact q1
"#;
    let (_d2, h2) = tc.seal_and_open_rewritten(
        "krino-cmp-sig2",
        "SigProofHeavy",
        sig_proof_heavy,
        &["sig_proof_heavy"],
    );
    let c2 = compare_handoff(&h2, ExportLimits::default()).expect("sig_proof_heavy must match");
    assert_eq!(c2.targets()[0].outcome(), CompareOutcome::Match);

    // Multi-target cross-target dependency (`dep_thm` signature uses `base_thm`, both rewritten).
    let multi_dep = r#"theorem base_thm (n : Nat) : n + 0 = n := Nat.add_zero n

theorem dep_thm (n : Nat) : (fun (_ : n + 0 = n) => n + 0) (base_thm n) = n := by
  exact base_thm n
"#;
    let (_d3, h3) = tc.seal_and_open_rewritten(
        "krino-cmp-mdep",
        "MultiDep",
        multi_dep,
        &["base_thm", "dep_thm"],
    );
    let c3 = compare_handoff(&h3, ExportLimits::default()).expect("multi_dep must match");
    assert_eq!(c3.targets().len(), 2);

    // Single-file dual-target shared `match` auxiliary names (`aaa`, `pick`, `bbb`).
    let shared_match = r#"theorem aaa (o : Option Nat) : o = o := by
  have h : (match o with | none => 0 | some n => n) = (match o with | none => 0 | some n => n) := rfl
  cases o with
  | none => rfl
  | some _ => rfl

def pick (o : Option Nat) : Nat :=
  match o with
  | none => 0
  | some n => n

theorem bbb (o : Option Nat) : (match o with | none => 0 | some n => n) = pick o := by
  cases o with
  | none => rfl
  | some _ => rfl
"#;
    let (_d4, h4) = tc.seal_and_open_rewritten(
        "krino-cmp-match",
        "SharedMatch",
        shared_match,
        &["aaa", "bbb"],
    );
    let c4 = compare_handoff(&h4, ExportLimits::default()).expect("shared match must match");
    assert_eq!(c4.targets().len(), 2);
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn statement_compare_negatives_and_line_shift_boundaries() {
    let tc = Toolchain::from_env();

    // 1. Swapped theorem statement -> `TargetTypeMismatch`.
    let (p, s) = tc.export_pair_parsed(
        "krino-cmp-swap",
        "SwappedStmt",
        "theorem target_thm : True := trivial\n",
        "theorem target_thm : False := sorry\n",
        &["target_thm"],
    );
    let e = compare_exports(&p, &s).unwrap_err();
    assert_eq!(e.kind(), CompareErrorKind::TargetTypeMismatch);
    assert_eq!(e.subject().unwrap().as_str(), "target_thm");

    // 2. Depended-on `def` hollowed out to `sorry` -> `DefValueMismatch(helper_val)`.
    let (p, s) = tc.export_pair_parsed(
        "krino-cmp-defsorry",
        "DefSorry",
        "def helper_val (n : Nat) : Nat := n + 1\ntheorem uses_helper (n : Nat) : helper_val n = n + 1 := rfl\n",
        "def helper_val (n : Nat) : Nat := sorry\ntheorem uses_helper (n : Nat) : helper_val n = n + 1 := sorry\n",
        &["uses_helper"],
    );
    let e = compare_exports(&p, &s).unwrap_err();
    assert_eq!(e.kind(), CompareErrorKind::DefValueMismatch);
    assert_eq!(e.subject().unwrap().as_str(), "helper_val");

    // 3. Same-hints (`regular(2)`) `def` value difference -> `DefValueMismatch(k)`.
    let (p, s) = tc.export_pair_parsed(
        "krino-cmp-defdiff",
        "DefValDiff",
        "def k : Nat := 1\ntheorem tk : k = k := rfl\n",
        "def k : Nat := 2\ntheorem tk : k = k := sorry\n",
        &["tk"],
    );
    let kp = p.decl(p.resolve_target("k").unwrap()).unwrap();
    let ks = s.decl(s.resolve_target("k").unwrap()).unwrap();
    match (kp.kind(), ks.kind()) {
        (DeclKind::Def { hints: hp, .. }, DeclKind::Def { hints: hs, .. }) => {
            assert_eq!(hp, hs, "both sides must have identical reducibility hints");
            assert!(matches!(hp, ReducibilityHints::Regular(_)));
        }
        other => panic!("expected Def on both sides, got {other:?}"),
    }
    let e = compare_exports(&p, &s).unwrap_err();
    assert_eq!(e.kind(), CompareErrorKind::DefValueMismatch);
    assert_eq!(e.subject().unwrap().as_str(), "k");

    // 4. `opaque` value difference -> `OpaqueValueMismatch(secret_num)`.
    let (p, s) = tc.export_pair_parsed(
        "krino-cmp-opaque",
        "OpaqueDiff",
        "opaque secret_num : Nat := 42\ntheorem about_secret : secret_num = secret_num := rfl\n",
        "opaque secret_num : Nat := 99\ntheorem about_secret : secret_num = secret_num := sorry\n",
        &["about_secret"],
    );
    let e = compare_exports(&p, &s).unwrap_err();
    assert_eq!(e.kind(), CompareErrorKind::OpaqueValueMismatch);
    assert_eq!(e.subject().unwrap().as_str(), "secret_num");

    // 5. Both-sides `def broken := sorry` placed BEFORE theorem (no line shift):
    // compare passes, proof-side analyzer rejects with `direct_sorry_users = [broken]`.
    let both_broken = "def broken : Nat := sorry\ntheorem uses_broken : broken = broken := rfl\n";
    let (_db, hb) = tc.seal_and_open_rewritten(
        "krino-cmp-bothdef",
        "BothDefSorry",
        both_broken,
        &["uses_broken"],
    );
    let cb = compare_handoff(&hb, ExportLimits::default()).expect("same sorry def must match");
    assert_eq!(cb.targets()[0].outcome(), CompareOutcome::Match);
    let (proof_b, ab) =
        analyze_handoff_proof(&hb, ExportLimits::default()).expect("analyze both_broken");
    let sorry_b = ab.targets()[0].sorry_ax().expect("sorryAx report");
    assert_eq!(
        sorry_b
            .direct_users()
            .iter()
            .map(|&id| render_name_bounded(&proof_b, id).as_str().to_string())
            .collect::<Vec<_>>(),
        vec!["broken"]
    );

    // 6. Statement side is NOT a hole -> `StatementNotAHole(exact_thm)`.
    let (p, s) = tc.export_pair_parsed(
        "krino-cmp-nohole",
        "NotAHole",
        "theorem exact_thm : 1 = 1 := rfl\n",
        "theorem exact_thm : 1 = 1 := rfl\n",
        &["exact_thm"],
    );
    let e = compare_exports(&p, &s).unwrap_err();
    assert_eq!(e.kind(), CompareErrorKind::StatementNotAHole);
    assert_eq!(e.subject().unwrap().as_str(), "exact_thm");

    // 7. Line-shifted `sorry` def placed AFTER a multi-line rewritten theorem:
    // rewriting collapses the multi-line proof, changing the embedded source-line
    // tag in `shifted_sorry`, so statement comparison fails closed.
    let line_shifted_sorry = r#"theorem multi_line_t : 1 + 1 = 2 := by
  have h1 : 1 = 1 := rfl
  have h2 : 2 = 2 := rfl
  rfl

def shifted_sorry : Nat := sorry

theorem uses_shifted : shifted_sorry = shifted_sorry := rfl
"#;
    let (_ds, hs) = tc.seal_and_open_rewritten(
        "krino-cmp-shift-sorry",
        "LineShiftSorry",
        line_shifted_sorry,
        &["multi_line_t", "uses_shifted"],
    );
    let es = compare_handoff(&hs, ExportLimits::default()).unwrap_err();
    assert_eq!(es.kind(), CompareErrorKind::DefValueMismatch);
    assert_eq!(es.subject().unwrap().as_str(), "shifted_sorry");

    // 8. Line-shifted `panic!` def placed AFTER a multi-line rewritten theorem:
    // `panic!` embeds line numbers via `mkPanicMessageWithDecl`, so statement
    // comparison fails closed on `shifted_panic`.
    let line_shifted_panic = r#"theorem multi_line_p : 1 + 1 = 2 := by
  have h1 : 1 = 1 := rfl
  have h2 : 2 = 2 := rfl
  rfl

def shifted_panic : Nat := panic! "boom"

theorem uses_shifted_panic : shifted_panic = shifted_panic := rfl
"#;
    let (_dp, hp) = tc.seal_and_open_rewritten(
        "krino-cmp-shift-panic",
        "LineShiftPanic",
        line_shifted_panic,
        &["multi_line_p", "uses_shifted_panic"],
    );
    let ep = compare_handoff(&hp, ExportLimits::default()).unwrap_err();
    assert_eq!(ep.kind(), CompareErrorKind::DefValueMismatch);
    assert_eq!(ep.subject().unwrap().as_str(), "shifted_panic");
}
