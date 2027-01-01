#![forbid(unsafe_code)]

//! Pinned-toolchain integration tests for `krino-export`:
//! - Export determinism across repeated runs on the same `.olean` and across
//!   fresh rebuilds in clean directories with different path lengths.
//! - End-to-end proof + span-extraction + trusted rewrite + independent
//!   statement-side export + dual `krino.seal/0` sealing across all 5 corpus
//!   files (7 theorems) and syntax coverage fixtures (including `private`,
//!   `where`, `termination_by`/`decreasing_by`, `whereStructInst`, `declValEqns`,
//!   and multibyte UTF-8 boundaries).
//! - Empirical behavior of `leanexport` on numeric name segments and invalid /
//!   missing constant names.

#[cfg(target_os = "linux")]
use std::fs;
#[cfg(target_os = "linux")]
use std::path::{Path, PathBuf};
#[cfg(target_os = "linux")]
use std::process::{Command, Stdio};
#[cfg(target_os = "linux")]
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
#[cfg(target_os = "linux")]
use std::time::Instant;

#[cfg(target_os = "linux")]
use krino_check::export::ExportLimits;
#[cfg(target_os = "linux")]
use krino_check::seal::open_for_check;
#[cfg(target_os = "linux")]
use krino_check::sha256::Digest;
#[cfg(target_os = "linux")]
use krino_export::{
    ExportDispatch, ExportOptions, ExportRequest, ExportRunError, ExportSide, StatementSideMode,
    ToolchainPaths, export_and_seal, make_export_resolver,
};
#[cfg(target_os = "linux")]
use krino_job::{
    CgroupPolicy, HostBackend, HostBackendConfig, JobBudget, JobClock, JobLayer, Versions,
};

#[cfg(target_os = "linux")]
struct TempDir(PathBuf);

#[cfg(target_os = "linux")]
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
                Err(e) => panic!("create temp dir {}: {e}", p.display()),
            }
        }
        panic!("unique temp dir exhausted");
    }
    fn path(&self) -> &Path {
        &self.0
    }
}

#[cfg(target_os = "linux")]
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(target_os = "linux")]
#[derive(Clone)]
struct MonotonicClock(Instant);

#[cfg(target_os = "linux")]
impl MonotonicClock {
    fn new() -> Self {
        Self(Instant::now())
    }
}

#[cfg(target_os = "linux")]
impl JobClock for MonotonicClock {
    fn now_ns(&mut self) -> u64 {
        u64::try_from(self.0.elapsed().as_nanos()).unwrap_or(u64::MAX)
    }
    fn fork(&self) -> Box<dyn JobClock> {
        Box::new(self.clone())
    }
}

#[cfg(target_os = "linux")]
fn parse_pinned_program_digest(toml_text: &str, program: &str) -> Digest {
    let mut in_programs = false;
    for raw in toml_text.lines() {
        let line = raw.trim();
        if line.starts_with('[') {
            in_programs = line == "[programs]";
            continue;
        }
        if !in_programs || line.is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some((k, v)) = line.split_once('=')
            && k.trim() == program
        {
            let hex = v.trim().trim_matches('"');
            return Digest::from_hex(hex).unwrap_or_else(|e| {
                panic!("invalid digest for {program} in toolchain/lean.toml: {e}")
            });
        }
    }
    panic!("program {program:?} not found under [programs] in toolchain/lean.toml");
}

#[cfg(target_os = "linux")]
fn load_pinned_toolchain() -> (ToolchainPaths, PathBuf) {
    let root = match std::env::var_os("KRINO_LEAN_TOOLCHAIN_DIR") {
        Some(v) if !v.is_empty() => PathBuf::from(v),
        _ => panic!(
            "KRINO_LEAN_TOOLCHAIN_DIR must be set to the unpacked pinned Lean toolchain directory"
        ),
    };
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let lean_toml = fs::read_to_string(repo_root.join("toolchain/lean.toml"))
        .expect("read toolchain/lean.toml");
    let expected_lean_sha256 = parse_pinned_program_digest(&lean_toml, "lean");
    let expected_leanexport_sha256 = parse_pinned_program_digest(&lean_toml, "leanexport");
    let bin = root.join("bin");
    let tc = ToolchainPaths {
        root: root.clone(),
        lean: bin.join("lean"),
        leanexport: bin.join("leanexport"),
        expected_lean_sha256,
        expected_leanexport_sha256,
    };
    tc.verify_digests()
        .expect("pinned toolchain digests match toolchain/lean.toml");
    (tc, bin.join("leanchecker-paranoid"))
}

#[cfg(target_os = "linux")]
fn make_layer() -> (JobLayer<HostBackend, MonotonicClock>, ExportDispatch) {
    let dispatch = ExportDispatch::new();
    let clock = MonotonicClock::new();
    let cfg = HostBackendConfig {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        ..HostBackendConfig::default()
    };
    let backend = HostBackend::new(clock.fork(), cfg, make_export_resolver(&dispatch))
        .expect("HostBackend::new");
    (JobLayer::new(backend, clock), dispatch)
}

#[cfg(target_os = "linux")]
fn run_paranoid_oracle(paranoid: &Path, export_path: &Path) {
    let out = Command::new(paranoid)
        .arg("--from-export")
        .arg(export_path)
        .env_clear()
        .env("LEAN_ABORT_ON_PANIC", "1")
        .stdin(Stdio::null())
        .output()
        .expect("spawn leanchecker-paranoid");
    assert!(
        out.status.success(),
        "leanchecker-paranoid rejected {} ({}): stdout={:?} stderr={:?}",
        export_path.display(),
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_export_determinism_same_olean_and_clean_rebuilds() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let (tc, _) = load_pinned_toolchain();
        let corpus_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../corpus/core");
        let tmp = TempDir::new("krino-determinism");

        let cases: &[(&str, &str, &[&str])] = &[
            ("induction", "InductionDet", &["total_append"]),
            ("indexed", "IndexedDet", &["Vec.length_toList"]),
            (
                "quotient",
                "QuotientDet",
                &["Same.equivalence", "Difference.shift"],
            ),
            (
                "numbers",
                "NumbersDet",
                &["factors_of_mersenne_67", "remainder"],
            ),
            ("recursion", "RecursionDet", &["euclid_zero"]),
        ];

        for &(stem, module, targets) in cases {
            let source =
                fs::read(corpus_dir.join(format!("{stem}.lean"))).expect("read corpus file");

            // Use intentionally different path lengths for the two clean rebuild directories.
            let dir_short = tmp.path().join(format!("a-{stem}"));
            let dir_long = tmp
                .path()
                .join(format!("rebuild-longer-directory-path-check-for-{stem}"));
            fs::create_dir(&dir_short).unwrap();
            fs::create_dir(&dir_long).unwrap();

            let compile_in = |dir: &Path| {
                let lean_file = format!("{module}.lean");
                let olean_file = format!("{module}.olean");
                fs::write(dir.join(&lean_file), &source).unwrap();
                let out = Command::new(&tc.lean)
                    .args(["-j", "1", "-o", &olean_file, &lean_file])
                    .current_dir(dir)
                    .env_clear()
                    .env("LEAN_SYSROOT", &tc.root)
                    .env("LEAN_PATH", dir)
                    .env("LEAN_ABORT_ON_PANIC", "1")
                    .env("TMPDIR", dir)
                    .stdin(Stdio::null())
                    .output()
                    .expect("run lean");
                assert!(
                    out.status.success(),
                    "lean compile failed for {stem}: {}",
                    String::from_utf8_lossy(&out.stderr)
                );
            };
            let export_in = |dir: &Path| -> Vec<u8> {
                let mut args = vec![module, "--"];
                args.extend_from_slice(targets);
                let out = Command::new(&tc.leanexport)
                    .args(args)
                    .current_dir(dir)
                    .env_clear()
                    .env("LEAN_SYSROOT", &tc.root)
                    .env("LEAN_PATH", dir)
                    .env("LEAN_ABORT_ON_PANIC", "1")
                    .env("LEAN_NUM_THREADS", "1")
                    .env("TMPDIR", dir)
                    .stdin(Stdio::null())
                    .output()
                    .expect("run leanexport");
                assert!(
                    out.status.success(),
                    "leanexport failed for {stem}: {}",
                    String::from_utf8_lossy(&out.stderr)
                );
                out.stdout
            };

            compile_in(&dir_short);
            let same_1 = export_in(&dir_short);
            let same_2 = export_in(&dir_short);
            assert_eq!(
                same_1, same_2,
                "{stem}: repeated leanexport on identical .olean differed"
            );

            compile_in(&dir_long);
            let rebuild = export_in(&dir_long);
            assert_eq!(
                same_1, rebuild,
                "{stem}: leanexport differed between clean rebuilds in different-length paths"
            );
        }
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_corpus_and_syntax_fixtures_end_to_end_dual_seal_and_name_edges() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let (tc, paranoid) = load_pinned_toolchain();
        let corpus_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../corpus/core");
        let tmp = TempDir::new("krino-export-e2e");
        let priv_parent = tmp.path().join("private");
        fs::create_dir(&priv_parent).unwrap();

        let (mut layer, dispatch) = make_layer();
        let session = layer.open_session().unwrap();
        let options = ExportOptions {
            budget: JobBudget::new(2, 5_000_000_000),
            limits: ExportLimits::default(),
            worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
        };
        let cancel = AtomicBool::new(false);

        // 1. All 5 frozen corpus files (7 theorems) through full proof + statement sealing.
        let corpus_cases: &[(&str, &str, &[&str])] = &[
            ("induction", "InductionE2e", &["total_append"]),
            ("indexed", "IndexedE2e", &["Vec.length_toList"]),
            (
                "quotient",
                "QuotientE2e",
                &["Same.equivalence", "Difference.shift"],
            ),
            (
                "numbers",
                "NumbersE2e",
                &["factors_of_mersenne_67", "remainder"],
            ),
            ("recursion", "RecursionE2e", &["euclid_zero"]),
        ];
        for (idx, &(stem, module, targets)) in corpus_cases.iter().enumerate() {
            let source =
                fs::read(corpus_dir.join(format!("{stem}.lean"))).expect("read corpus file");
            let out_dir = tmp.path().join(format!("bundle-{stem}"));
            let outcome = export_and_seal(
                &mut layer,
                &dispatch,
                session,
                Versions::new(1, 1, (idx as u64) + 1),
                &tc,
                &options,
                &ExportRequest {
                    module_name: module,
                    source: &source,
                    targets,
                    output_dir: &out_dir,
                    statement_mode: StatementSideMode::RewriteToSorry,
                },
                &cancel,
            )
            .unwrap_or_else(|e| panic!("export_and_seal failed for {stem}: {e}"));

            let stmt_out = outcome
                .statement
                .as_ref()
                .expect("statement side must be present");
            assert_ne!(outcome.proof.compile_job_id, stmt_out.compile_job_id);
            assert_ne!(
                outcome.proof.host_record.scratch_path,
                stmt_out.host_record.scratch_path
            );
            assert_ne!(
                outcome.proof.sha256, stmt_out.sha256,
                "{stem}: statement-side sorry export must differ from proof-side export"
            );
            assert_eq!(
                outcome.rewrite_spans.as_ref().map(Vec::len),
                Some(targets.len())
            );
            assert_eq!(
                outcome.bundle.manifest.compile_job_id,
                outcome.proof.compile_job_id.get()
            );

            let handoff = open_for_check(
                &outcome.bundle.manifest_path,
                &out_dir,
                &priv_parent,
                outcome.bundle.seal_digest,
                ExportLimits::default(),
            )
            .unwrap_or_else(|e| panic!("open_for_check failed for {stem}: {e}"));
            run_paranoid_oracle(&paranoid, handoff.proof_path());
            run_paranoid_oracle(
                &paranoid,
                handoff
                    .statement_path()
                    .expect("statement path present in handoff"),
            );
            handoff.reverify_after_check().unwrap();
            handoff.close().unwrap();
        }

        // 2. Syntax-coverage fixtures (outside the 7 corpus theorems):
        //    private theorem, where local defs, termination_by + decreasing_by,
        //    whereStructInst, declValEqns, mutual block theorems, `open ... in theorem`,
        //    `set_option ... in theorem`, and multibyte UTF-8 characters.
        let syntax_src = concat!(
            "-- αβγ UTF-8 boundary check\n",
            "private theorem hidden_add (n : Nat) : n + 0 = n := by\n",
            "  induction n with\n",
            "  | zero => rfl\n",
            "  | succ k _ => exact Nat.add_zero (k + 1)\n",
            "\n",
            "theorem with_where (n : Nat) : n + 0 = n := helper n\n",
            "where\n",
            "  helper (k : Nat) : k + 0 = k := Nat.add_zero k\n",
            "\n",
            "theorem with_termination (n : Nat) : n = n :=\n",
            "  match n with\n",
            "  | 0 => rfl\n",
            "  | k + 1 => congrArg Nat.succ (with_termination k)\n",
            "termination_by n\n",
            "decreasing_by decreasing_tactic\n",
            "\n",
            "structure PairEq (a b : Nat) : Prop where\n",
            "  left : a = a\n",
            "  right : b = b\n",
            "\n",
            "theorem with_where_struct (a b : Nat) : PairEq a b where\n",
            "  left := rfl\n",
            "  right := rfl\n",
            "\n",
            "theorem with_eqns : ∀ n : Nat, n = n\n",
            "  | 0 => rfl\n",
            "  | k + 1 => congrArg Nat.succ (with_eqns k)\n",
            "\n",
            "mutual\n",
            "  theorem mut_left : 0 = 0 := rfl\n",
            "  theorem mut_right : 1 = 1 := rfl\n",
            "end\n",
            "\n",
            "namespace OpenHelper\n",
            "  def idNat (n : Nat) : Nat := n\n",
            "end OpenHelper\n",
            "\n",
            "open OpenHelper in\n",
            "theorem with_open_in (n : Nat) : idNat n = n := rfl\n",
            "\n",
            "set_option autoImplicit false in\n",
            "theorem with_set_option_in (n : Nat) : n = n := rfl\n",
        );
        let syntax_targets = [
            "_private.SyntaxCov.0.hidden_add",
            "with_where",
            "with_termination",
            "with_where_struct",
            "with_eqns",
            "mut_left",
            "mut_right",
            "with_open_in",
            "with_set_option_in",
        ];
        let syntax_out_dir = tmp.path().join("bundle-syntax");
        let syntax_outcome = export_and_seal(
            &mut layer,
            &dispatch,
            session,
            Versions::new(1, 1, 99),
            &tc,
            &options,
            &ExportRequest {
                module_name: "SyntaxCov",
                source: syntax_src.as_bytes(),
                targets: &syntax_targets,
                output_dir: &syntax_out_dir,
                statement_mode: StatementSideMode::RewriteToSorry,
            },
            &cancel,
        )
        .expect("export_and_seal succeeds on full syntax coverage fixtures");

        assert_eq!(
            syntax_outcome.rewrite_spans.as_ref().map(Vec::len),
            Some(syntax_targets.len())
        );
        let syntax_handoff = open_for_check(
            &syntax_outcome.bundle.manifest_path,
            &syntax_out_dir,
            &priv_parent,
            syntax_outcome.bundle.seal_digest,
            ExportLimits::default(),
        )
        .expect("open_for_check accepts syntax coverage bundle");
        run_paranoid_oracle(&paranoid, syntax_handoff.proof_path());
        run_paranoid_oracle(&paranoid, syntax_handoff.statement_path().unwrap());
        syntax_handoff.reverify_after_check().unwrap();
        syntax_handoff.close().unwrap();

        // 2b. Verify non-default `maxHeartbeats` budget reaches user source elaboration in all
        //     three Compile jobs (proof compile, span extraction, statement compile).
        let hb_src = concat!(
            "import Lean\n",
            "open Lean Elab Command in\n",
            "run_cmd do\n",
            "  let hb := (← getOptions).get `maxHeartbeats (200000 : Nat)\n",
            "  if hb != 345678 then\n",
            "    throwError s!\"expected maxHeartbeats=345678, got {hb}\"\n",
            "theorem hb_checked : True := trivial\n",
        );
        let hb_options = ExportOptions {
            budget: JobBudget::new(2, 30_000_000_000).with_max_heartbeats(Some(345_678)),
            limits: ExportLimits::default(),
            worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
        };
        let hb_out_dir = tmp.path().join("bundle-heartbeats");
        let hb_outcome = export_and_seal(
            &mut layer,
            &dispatch,
            session,
            Versions::new(1, 1, 98),
            &tc,
            &hb_options,
            &ExportRequest {
                module_name: "HeartbeatCheck",
                source: hb_src.as_bytes(),
                targets: &["hb_checked"],
                output_dir: &hb_out_dir,
                statement_mode: StatementSideMode::RewriteToSorry,
            },
            &cancel,
        )
        .expect("non-default maxHeartbeats must propagate to proof, span-extraction, and statement jobs");
        let hb_handoff = open_for_check(
            &hb_outcome.bundle.manifest_path,
            &hb_out_dir,
            &priv_parent,
            hb_outcome.bundle.seal_digest,
            ExportLimits::default(),
        )
        .expect("open_for_check accepts heartbeat-checked dual bundle");
        run_paranoid_oracle(&paranoid, hb_handoff.proof_path());
        run_paranoid_oracle(&paranoid, hb_handoff.statement_path().unwrap());
        hb_handoff.reverify_after_check().unwrap();
        hb_handoff.close().unwrap();

        // 3. Empirical leanexport behavior on numeric name segments & invalid/missing names:
        //    - `_private.SyntaxCov.0.hidden_add` contains real numeric segment `0` and exports cleanly
        //      (already verified above).
        //    - Passing a missing or malformed constant name causes leanexport to exit non-zero and
        //      leaves no sealed output behind.
        let edge_dir = tmp.path().join("edge-names");
        fs::create_dir(&edge_dir).unwrap();
        fs::write(
            edge_dir.join("EdgeNames.lean"),
            "theorem ok : True := trivial\n",
        )
        .unwrap();
        let comp = Command::new(&tc.lean)
            .args(["-j", "1", "-o", "EdgeNames.olean", "EdgeNames.lean"])
            .current_dir(&edge_dir)
            .env_clear()
            .env("LEAN_SYSROOT", &tc.root)
            .env("LEAN_PATH", &edge_dir)
            .env("LEAN_ABORT_ON_PANIC", "1")
            .env("TMPDIR", &edge_dir)
            .stdin(Stdio::null())
            .output()
            .expect("compile EdgeNames");
        assert!(comp.status.success());

        for bad_name in ["EdgeNames.123", "NoSuchConstant", "Edge..Bad"] {
            let out = Command::new(&tc.leanexport)
                .args(["EdgeNames", "--", bad_name])
                .current_dir(&edge_dir)
                .env_clear()
                .env("LEAN_SYSROOT", &tc.root)
                .env("LEAN_PATH", &edge_dir)
                .env("LEAN_ABORT_ON_PANIC", "1")
                .env("LEAN_NUM_THREADS", "1")
                .env("TMPDIR", &edge_dir)
                .stdin(Stdio::null())
                .output()
                .expect("run leanexport on edge name");
            assert!(
                !out.status.success(),
                "expected leanexport to reject {bad_name:?}, got status {:?} stdout={:?} stderr={:?}",
                out.status,
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }

        // Verify toolchain digest mismatch blocks before launching any job.
        let mut bad_tc = tc.clone();
        bad_tc.expected_leanexport_sha256 = Digest::new([0xFF; 32]);
        let bad_dir = tmp.path().join("bad-digest");
        let err = export_and_seal(
            &mut layer,
            &dispatch,
            session,
            Versions::new(1, 1, 100),
            &bad_tc,
            &options,
            &ExportRequest {
                module_name: "EdgeNames",
                source: b"theorem ok : True := trivial\n",
                targets: &["ok"],
                output_dir: &bad_dir,
                statement_mode: StatementSideMode::ProofOnly,
            },
            &cancel,
        )
        .unwrap_err();
        assert!(matches!(
            err,
            ExportRunError::ToolchainDigestMismatch {
                binary: "leanexport",
                ..
            }
        ));
        assert!(!bad_dir.exists());

        // Proof-side elaboration failure reports ElaborationFailed with real Lean diagnostic text.
        let bad_src_dir = tmp.path().join("bad-elab");
        let elab_err = export_and_seal(
            &mut layer,
            &dispatch,
            session,
            Versions::new(1, 1, 101),
            &tc,
            &options,
            &ExportRequest {
                module_name: "BadElab",
                source: b"theorem broken : False := trivial\n",
                targets: &["broken"],
                output_dir: &bad_src_dir,
                statement_mode: StatementSideMode::RewriteToSorry,
            },
            &cancel,
        )
        .unwrap_err();
        match elab_err {
            ExportRunError::ElaborationFailed { side, diagnostics } => {
                assert_eq!(side, ExportSide::Proof);
                assert!(
                    diagnostics.contains("type mismatch") || diagnostics.contains("False"),
                    "expected real Lean elaboration error in diagnostics, got {diagnostics:?}"
                );
            }
            other => panic!("expected ElaborationFailed, got {other:?}"),
        }
        assert!(!bad_src_dir.exists());
    }
}
