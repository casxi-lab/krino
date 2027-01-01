#![forbid(unsafe_code)]

//! Unit and Linux host mock integration tests for `krino-export`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use krino_check::rewrite::RewriteErrorKind;
use krino_check::seal::{OLEAN_MAGIC, RewriteSpan};
use krino_check::sha256::{Digest, sha256};
use krino_export::{
    ExportRunError, MAX_SPAN_REPORT_BYTES, ToolchainPaths, WORKER_EXIT_USAGE, bound_diagnostics,
    budget_memory_mb, build_lean_compile_args, build_lean_extract_args, build_leanexport_args,
    parse_and_verify_extracted_spans, read_handoff_file_checked, validate_export_targets,
    validate_module_name,
};
use krino_job::JobBudget;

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
                Err(e) => panic!("create temp dir {}: {e}", p.display()),
            }
        }
        panic!("unique temp dir exhausted");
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
fn fixed_argv_builders_never_include_forbidden_flags_and_forward_budget() {
    let budget = JobBudget::new(3, 1_000_000_000)
        .with_memory_limits(None, Some(512 * 1024 * 1024))
        .with_max_heartbeats(Some(250_000));
    assert_eq!(budget_memory_mb(&budget), Some(512));

    let compile_args = build_lean_compile_args("Demo.olean", "Demo.lean", &budget);
    assert_eq!(
        compile_args,
        vec![
            "-j",
            "3",
            "--memory",
            "512",
            "-DmaxHeartbeats=250000",
            "-o",
            "Demo.olean",
            "Demo.lean",
        ]
    );
    for bad in ["--plugin", "--load-dynlib"] {
        assert!(!compile_args.iter().any(|a| a.starts_with(bad)));
    }

    let extract_args = build_lean_extract_args(
        "extract.lean",
        "Demo",
        "Demo.lean",
        "spans.json",
        &["Demo.t1"],
        &budget,
    );
    assert_eq!(
        extract_args,
        vec![
            "-j",
            "3",
            "--memory",
            "512",
            "-DmaxHeartbeats=250000",
            "--run",
            "extract.lean",
            "Demo",
            "Demo.lean",
            "spans.json",
            "250000",
            "--",
            "Demo.t1",
        ]
    );
    let default_hb_args = build_lean_extract_args(
        "extract.lean",
        "Demo",
        "Demo.lean",
        "spans.json",
        &["Demo.t1"],
        &JobBudget::new(1, 1_000_000_000),
    );
    assert_eq!(
        default_hb_args,
        vec![
            "-j",
            "1",
            "--run",
            "extract.lean",
            "Demo",
            "Demo.lean",
            "spans.json",
            "default",
            "--",
            "Demo.t1",
        ]
    );

    let export_args = build_leanexport_args("Demo", &["Demo.t1", "Demo.t2"]);
    assert_eq!(export_args, vec!["Demo", "--", "Demo.t1", "Demo.t2"]);
    for bad in ["--export-unsafe", "--export-mdata", "--ignore-missing"] {
        assert!(!export_args.iter().any(|a| a.starts_with(bad)));
    }

    // Small hard memory limit clamps up to 1 MiB.
    let tiny = JobBudget::new(1, 1_000_000_000).with_memory_limits(None, Some(64 * 1024));
    assert_eq!(budget_memory_mb(&tiny), Some(1));
}

#[test]
fn validates_module_and_target_names_rejecting_dash_prefixes_and_malformed_inputs() {
    validate_module_name("Demo_1").unwrap();
    for bad_mod in [
        "", "-Demo", "--plugin", "Demo.Sub", "Demo/Sub", "1Demo", "Demo bad",
    ] {
        assert!(
            matches!(
                validate_module_name(bad_mod),
                Err(ExportRunError::InvalidRequest(_))
            ),
            "module name {bad_mod:?} must be rejected"
        );
    }

    validate_export_targets(&["Demo.t1", "_private.Demo.0.secret"]).unwrap();
    for bad_targets in [
        &[][..],
        &["-bad"][..],
        &["--export-unsafe"][..],
        &["Demo.t1", "Demo.t1"][..],
        &["Demo..t1"][..],
        &["Demo t1"][..],
        &["Demo\x07t1"][..],
    ] {
        assert!(
            matches!(
                validate_export_targets(bad_targets),
                Err(ExportRunError::InvalidRequest(_))
            ),
            "targets {bad_targets:?} must be rejected"
        );
    }
}

#[test]
fn verifies_toolchain_binary_digests_and_rejects_mismatches_or_missing_files() {
    let tmp = TempDir::new("krino-tc-digest");
    let root = tmp.path().join("tc");
    fs::create_dir(&root).unwrap();
    let lean = root.join("lean");
    let leanexport = root.join("leanexport");
    fs::write(&lean, b"fake-lean-bytes").unwrap();
    fs::write(&leanexport, b"fake-leanexport-bytes").unwrap();

    let tc = ToolchainPaths {
        root: root.clone(),
        lean: lean.clone(),
        leanexport: leanexport.clone(),
        expected_lean_sha256: sha256(b"fake-lean-bytes"),
        expected_leanexport_sha256: sha256(b"fake-leanexport-bytes"),
    };
    tc.verify_digests().unwrap();

    let mut bad_lean = tc.clone();
    bad_lean.expected_lean_sha256 = Digest::new([0x11; 32]);
    assert!(matches!(
        bad_lean.verify_digests(),
        Err(ExportRunError::ToolchainDigestMismatch { binary: "lean", .. })
    ));

    let mut bad_exp = tc.clone();
    bad_exp.expected_leanexport_sha256 = Digest::new([0x22; 32]);
    assert!(matches!(
        bad_exp.verify_digests(),
        Err(ExportRunError::ToolchainDigestMismatch {
            binary: "leanexport",
            ..
        })
    ));

    let mut missing_root = tc.clone();
    missing_root.root = tmp.path().join("does-not-exist");
    assert!(matches!(
        missing_root.verify_digests(),
        Err(ExportRunError::ToolchainMissing(_))
    ));
}

#[test]
fn parses_untrusted_span_json_strictly_and_enforces_exact_target_bijection() {
    let src = b"theorem a : True := trivial\ntheorem b : True := trivial\n";
    let a_start = 17usize;
    let a_end = 27usize;
    let b_start = 45usize;
    let b_end = 55usize;

    let valid = format!(
        "{{\"theorems\":[{{\"name\":\"b\",\"start\":{b_start},\"end\":{b_end}}},{{\"name\":\"a\",\"start\":{a_start},\"end\":{a_end}}}]}}\n"
    );
    let spans = parse_and_verify_extracted_spans(valid.as_bytes(), &["a", "b"], src).unwrap();
    assert_eq!(
        spans,
        vec![
            RewriteSpan {
                start: a_start as u64,
                end: a_end as u64
            },
            RewriteSpan {
                start: b_start as u64,
                end: b_end as u64
            },
        ]
    );

    // Extra unexpected theorem rejected.
    let extra = format!(
        "{{\"theorems\":[{{\"name\":\"a\",\"start\":{a_start},\"end\":{a_end}}},{{\"name\":\"b\",\"start\":{b_start},\"end\":{b_end}}}]}}"
    );
    assert!(matches!(
        parse_and_verify_extracted_spans(extra.as_bytes(), &["a"], src),
        Err(ExportRunError::SpanExtractionFailed(_))
    ));

    // Missing target rejected.
    let missing =
        format!("{{\"theorems\":[{{\"name\":\"a\",\"start\":{a_start},\"end\":{a_end}}}]}}");
    assert!(matches!(
        parse_and_verify_extracted_spans(missing.as_bytes(), &["a", "b"], src),
        Err(ExportRunError::SpanExtractionFailed(_))
    ));

    // Duplicate theorem rejected.
    let dup = format!(
        "{{\"theorems\":[{{\"name\":\"a\",\"start\":{a_start},\"end\":{a_end}}},{{\"name\":\"a\",\"start\":{a_start},\"end\":{a_end}}}]}}"
    );
    assert!(matches!(
        parse_and_verify_extracted_spans(dup.as_bytes(), &["a"], src),
        Err(ExportRunError::SpanExtractionFailed(_))
    ));

    // Unknown key, wrong field type, duplicate JSON key, CR, oversized, and invalid span rejected.
    for bad in [
        "{\"theorems\":[],\"extra\":1}".to_owned(),
        format!(
            "{{\"theorems\":[{{\"name\":\"a\",\"start\":{a_start},\"end\":{a_end},\"x\":1}}]}}"
        ),
        format!("{{\"theorems\":[{{\"name\":\"a\",\"start\":\"{a_start}\",\"end\":{a_end}}}]}}"),
        format!(
            "{{\"theorems\":[{{\"name\":\"a\",\"name\":\"a\",\"start\":{a_start},\"end\":{a_end}}}]}}"
        ),
        format!("{{\"theorems\":[{{\"name\":\"a\",\"start\":{a_start},\"end\":{a_end}}}]}}\r\n"),
        " ".repeat(MAX_SPAN_REPORT_BYTES + 1),
    ] {
        assert!(
            matches!(
                parse_and_verify_extracted_spans(bad.as_bytes(), &["a"], src),
                Err(ExportRunError::SpanExtractionFailed(_))
            ),
            "malformed span JSON must be rejected: {:?}",
            &bad[..bad.len().min(80)]
        );
    }

    // Invalid span bounds delegate to RewriteFailed.
    let oob = "{\"theorems\":[{\"name\":\"a\",\"start\":17,\"end\":9999}]}";
    assert!(matches!(
        parse_and_verify_extracted_spans(oob.as_bytes(), &["a"], src),
        Err(ExportRunError::RewriteFailed(e)) if e.kind() == RewriteErrorKind::InvalidSpan
    ));
}

#[test]
fn read_handoff_file_checked_enforces_size_non_olean_and_no_follow() {
    let tmp = TempDir::new("krino-handoff-read");
    let ok = tmp.path().join("proof.ndjson");
    fs::write(&ok, b"hello\n").unwrap();
    assert_eq!(
        read_handoff_file_checked(&ok, Some(6), 64).unwrap(),
        b"hello\n"
    );
    assert!(matches!(
        read_handoff_file_checked(&ok, Some(7), 64),
        Err(ExportRunError::IoError(_))
    ));
    assert!(matches!(
        read_handoff_file_checked(&ok, None, 5),
        Err(ExportRunError::IoError(_))
    ));

    let olean_path = tmp.path().join("bad.olean");
    fs::write(&olean_path, b"not-magic").unwrap();
    assert!(matches!(
        read_handoff_file_checked(&olean_path, None, 64),
        Err(ExportRunError::IoError(_))
    ));

    let magic_path = tmp.path().join("renamed.ndjson");
    let mut magic = OLEAN_MAGIC.to_vec();
    magic.extend_from_slice(b"rest");
    fs::write(&magic_path, &magic).unwrap();
    assert!(matches!(
        read_handoff_file_checked(&magic_path, None, 64),
        Err(ExportRunError::IoError(_))
    ));

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let link = tmp.path().join("link.ndjson");
        symlink(&ok, &link).unwrap();
        assert!(matches!(
            read_handoff_file_checked(&link, Some(6), 64),
            Err(ExportRunError::IoError(_))
        ));
    }

    let huge = vec![b'a'; 32 * 1024];
    let bounded = bound_diagnostics(&huge);
    assert!(bounded.len() <= krino_export::MAX_ELAB_DIAGNOSTICS_BYTES);
    assert!(bounded.ends_with("...[truncated]"));
}

#[test]
fn worker_binary_rejects_unknown_or_malformed_cli_flags() {
    let worker = PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker"));
    for args in [
        &[][..],
        &["unknown-mode"][..],
        &["compile-and-export", "--plugin", "evil.so", "--", "T"][..],
        &["compile-and-export", "--export-unsafe", "1", "--", "T"][..],
        &["extract-spans", "--unknown-flag", "x", "--", "T"][..],
    ] {
        let out = Command::new(&worker)
            .args(args)
            .output()
            .expect("spawn worker");
        assert_eq!(
            out.status.code(),
            Some(WORKER_EXIT_USAGE),
            "expected usage exit 64 for {args:?}, got {:?}",
            out.status
        );
    }
}

#[cfg(target_os = "linux")]
mod linux_host_mock_tests {
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::path::{Path, PathBuf};
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::{Arc, Mutex};
    use std::time::{Duration, Instant};

    use krino_check::export::ExportLimits;
    use krino_check::seal::open_for_check;
    use krino_check::sha256::sha256;
    use krino_check::whitelist::{
        EXPORTER_NAME, EXPORTER_VERSION, FORMAT_VERSION, LEAN_GITHASH, LEAN_VERSION,
    };
    use krino_export::{
        ExportDispatch, ExportOptions, ExportRequest, ExportRunError, ExportSide,
        MAX_ELAB_DIAGNOSTICS_BYTES, StatementSideMode, ToolchainPaths, export_and_seal,
        make_export_resolver,
    };
    use krino_job::{
        CgroupPolicy, CompletedOutcome, HostBackend, HostBackendConfig, JobBudget, JobClock,
        JobLayer, SemanticError, TerminalState, Versions,
    };

    use super::TempDir;

    #[derive(Clone)]
    struct MonotonicClock(Instant);

    impl MonotonicClock {
        fn new() -> Self {
            Self(Instant::now())
        }
    }

    impl JobClock for MonotonicClock {
        fn now_ns(&mut self) -> u64 {
            u64::try_from(self.0.elapsed().as_nanos()).unwrap_or(u64::MAX)
        }
        fn fork(&self) -> Box<dyn JobClock> {
            Box::new(self.clone())
        }
    }

    fn write_exec_script(path: &Path, body: &str) {
        fs::write(path, body).expect("write script");
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("chmod +x");
    }

    fn minimal_valid_export_sh(tag: &str) -> String {
        format!(
            "printf '%s\\n' '{{\"meta\":{{\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}},\"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}}}}}'\n\
             printf '%s\\n' '{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{tag}\"}}}}'\n\
             printf '%s\\n' '{{\"ie\":0,\"sort\":0}}'\n\
             printf '%s\\n' '{{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}'\n"
        )
    }

    fn make_layer_with_handoff_recorder() -> (
        JobLayer<HostBackend, MonotonicClock>,
        ExportDispatch,
        Arc<Mutex<Vec<PathBuf>>>,
    ) {
        let dispatch = ExportDispatch::new();
        let recorded = Arc::new(Mutex::new(Vec::new()));
        let rec_clone = recorded.clone();
        let base_resolver = make_export_resolver(&dispatch);
        let clock = MonotonicClock::new();
        let cfg = HostBackendConfig {
            cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
            ..HostBackendConfig::default()
        };
        let backend = HostBackend::new(clock.fork(), cfg, move |req| {
            let spec = base_resolver(req);
            if let Some(root) = &spec.handoff_root {
                rec_clone
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .push(root.clone());
            }
            spec
        })
        .expect("HostBackend::new");
        (JobLayer::new(backend, clock), dispatch, recorded)
    }

    fn assert_all_handoffs_removed(recorded: &Arc<Mutex<Vec<PathBuf>>>) {
        let paths = recorded.lock().unwrap_or_else(|e| e.into_inner());
        assert!(
            !paths.is_empty(),
            "expected at least one recorded handoff_root"
        );
        for p in paths.iter() {
            assert!(
                !p.exists(),
                "handoff_root '{}' must be removed after job failure/kill/cancel",
                p.display()
            );
        }
    }

    #[test]
    fn mock_host_pipeline_forwards_budget_cleans_env_blocks_fake_path_lean_and_isolates_sides() {
        let tmp = TempDir::new("krino-export-mock-ok");
        let tc_root = tmp.path().join("tc");
        fs::create_dir(&tc_root).unwrap();
        let log_dir = tmp.path().join("logs");
        fs::create_dir(&log_dir).unwrap();

        // Malicious fake `lean` in a directory that would poison PATH if leaked.
        let fake_path_dir = tmp.path().join("fake-bin");
        fs::create_dir(&fake_path_dir).unwrap();
        let fake_hit_file = log_dir.join("fake-lean-called");
        write_exec_script(
            &fake_path_dir.join("lean"),
            &format!(
                "#!/bin/sh\necho POISON > \"{}\"\nexit 99\n",
                fake_hit_file.display()
            ),
        );

        let lean_log = log_dir.join("lean.log");
        let export_log = log_dir.join("export.log");
        let lean_bin = tc_root.join("lean");
        let export_bin = tc_root.join("leanexport");

        // Mock `lean`: logs argv + selected env, handles both `-o <olean> <src>` and `--run <script> <mod> <src> <out> -- <targets>`.
        write_exec_script(
            &lean_bin,
            &format!(
                "#!/bin/sh\n\
                 set -eu\n\
                 {{\n\
                   echo \"ARGV=$*\"\n\
                   echo \"LEAN_SYSROOT=${{LEAN_SYSROOT-UNSET}}\"\n\
                   echo \"LEAN_PATH=${{LEAN_PATH-UNSET}}\"\n\
                   echo \"LEAN_ABORT_ON_PANIC=${{LEAN_ABORT_ON_PANIC-UNSET}}\"\n\
                   echo \"TMPDIR=${{TMPDIR-UNSET}}\"\n\
                   echo \"ENV_PATH=$(/usr/bin/env | grep '^PATH=' || echo UNSET)\"\n\
                   echo \"KRINO_HOST_MARKER=${{KRINO_HOST_MARKER-UNSET}}\"\n\
                   echo \"HAS_PROOF_OLEAN=$(ls *.olean 2>/dev/null | wc -l)\"\n\
                   echo \"---\"\n\
                 }} >> \"{}\"\n\
                 is_run=0\n\
                 out_json=\"\"\n\
                 prev=\"\"\n\
                 idx=0\n\
                 for a in \"$@\"; do\n\
                   if [ \"$a\" = \"--run\" ]; then is_run=1; fi\n\
                   if [ \"$prev\" = \"-o\" ]; then olean=\"$a\"; fi\n\
                   prev=\"$a\"\n\
                 done\n\
                 if [ \"$is_run\" = \"1\" ]; then\n\
                   # args end with: --run <script> <mod> <src> <out_json> -- <targets...>\n\
                   while [ \"$#\" -gt 0 ]; do\n\
                     if [ \"$1\" = \"--run\" ]; then shift 4; out_json=\"$1\"; break; fi\n\
                     shift\n\
                   done\n\
                   printf '{{\"theorems\":[{{\"name\":\"Demo\",\"start\":20,\"end\":30}}]}}\\n' > \"$out_json\"\n\
                   exit 0\n\
                 fi\n\
                 printf 'mock-olean' > \"$olean\"\n",
                lean_log.display()
            ),
        );

        write_exec_script(
            &export_bin,
            &format!(
                "#!/bin/sh\n\
                 set -eu\n\
                 {{\n\
                   echo \"ARGV=$*\"\n\
                   echo \"LEAN_SYSROOT=${{LEAN_SYSROOT-UNSET}}\"\n\
                   echo \"LEAN_PATH=${{LEAN_PATH-UNSET}}\"\n\
                   echo \"LEAN_NUM_THREADS=${{LEAN_NUM_THREADS-UNSET}}\"\n\
                   echo \"LEAN_ABORT_ON_PANIC=${{LEAN_ABORT_ON_PANIC-UNSET}}\"\n\
                   echo \"TMPDIR=${{TMPDIR-UNSET}}\"\n\
                   echo \"ENV_PATH=$(/usr/bin/env | grep '^PATH=' || echo UNSET)\"\n\
                   echo \"KRINO_HOST_MARKER=${{KRINO_HOST_MARKER-UNSET}}\"\n\
                   echo \"---\"\n\
                 }} >> \"{}\"\n\
                 {}",
                export_log.display(),
                minimal_valid_export_sh("Demo")
            ),
        );

        let tc = ToolchainPaths {
            root: tc_root.clone(),
            lean: lean_bin.clone(),
            leanexport: export_bin.clone(),
            expected_lean_sha256: sha256(&fs::read(&lean_bin).unwrap()),
            expected_leanexport_sha256: sha256(&fs::read(&export_bin).unwrap()),
        };

        // Inject poisoned PATH (leading with fake `lean`), poisoned LEAN_PATH, and host marker
        // directly into every compile worker's environment to prove the worker strips them via
        // `env_clear()` before spawning `lean` or `leanexport`.
        let dispatch = ExportDispatch::new();
        let clock = MonotonicClock::new();
        let base_resolver = make_export_resolver(&dispatch);
        let poisoned_path = format!("{}:/usr/bin:/bin", fake_path_dir.display());
        let cfg = HostBackendConfig {
            cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
            ..HostBackendConfig::default()
        };
        let backend = HostBackend::new(clock.fork(), cfg, move |req| {
            let mut spec = base_resolver(req);
            spec.extra_env
                .push(("PATH".to_owned(), poisoned_path.clone()));
            spec.extra_env.push((
                "KRINO_HOST_MARKER".to_owned(),
                "secret-host-value".to_owned(),
            ));
            spec.extra_env.push((
                "LEAN_PATH".to_owned(),
                "/poisoned/proof-olean-dir".to_owned(),
            ));
            spec
        })
        .expect("HostBackend::new");
        let mut layer = JobLayer::new(backend, clock);
        let session = layer.open_session().unwrap();
        let options = ExportOptions {
            budget: JobBudget::new(2, 1_000_000_000)
                .with_memory_limits(None, Some(512 * 1024 * 1024))
                .with_max_heartbeats(Some(200_000)),
            limits: ExportLimits::default(),
            worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
        };
        let src = b"theorem Demo : True := trivial\n";
        let out_dir = tmp.path().join("sealed-out");
        let cancel = AtomicBool::new(false);

        let outcome = export_and_seal(
            &mut layer,
            &dispatch,
            session,
            Versions::new(1, 1, 1),
            &tc,
            &options,
            &ExportRequest {
                module_name: "DemoMod",
                source: src,
                targets: &["Demo"],
                output_dir: &out_dir,
                statement_mode: StatementSideMode::RewriteToSorry,
            },
            &cancel,
        )
        .expect("mock export_and_seal succeeds");

        assert!(!fake_hit_file.exists(), "fake PATH lean must never run");
        assert!(outcome.statement.is_some());
        assert_eq!(
            outcome.statement_source.as_deref(),
            Some(&b"theorem Demo : True := sorry\n"[..])
        );
        assert_eq!(
            outcome.bundle.manifest.compile_job_id,
            outcome.proof.compile_job_id.get()
        );
        assert_ne!(
            outcome.proof.compile_job_id,
            outcome.statement.as_ref().unwrap().compile_job_id
        );

        let priv_parent = tmp.path().join("priv");
        fs::create_dir(&priv_parent).unwrap();
        let handoff = open_for_check(
            &outcome.bundle.manifest_path,
            &out_dir,
            &priv_parent,
            outcome.bundle.seal_digest,
            ExportLimits::default(),
        )
        .expect("open_for_check accepts sealed dual bundle");
        assert!(handoff.statement_path().is_some());
        handoff.reverify_after_check().unwrap();
        handoff.close().unwrap();

        let fake_path_str = fake_path_dir.to_string_lossy();
        let lean_logged = fs::read_to_string(&lean_log).unwrap();
        assert!(lean_logged.contains("-j 2 --memory 512 -DmaxHeartbeats=200000"));
        assert!(lean_logged.contains("200000 -- Demo"));
        assert!(lean_logged.contains("LEAN_ABORT_ON_PANIC=1"));
        assert!(lean_logged.contains("ENV_PATH=UNSET"), "{lean_logged}");
        assert!(
            !lean_logged.contains(fake_path_str.as_ref()),
            "{lean_logged}"
        );
        assert!(lean_logged.contains("KRINO_HOST_MARKER=UNSET"));
        assert!(!lean_logged.contains("TMPDIR=/tmp\n"));
        // Every lean invocation starts in a clean dir with 0 pre-existing .olean files.
        assert_eq!(lean_logged.matches("HAS_PROOF_OLEAN=0").count(), 3);
        assert!(
            dispatch.is_empty(),
            "single-slot dispatch must be empty after run"
        );

        let exp_logged = fs::read_to_string(&export_log).unwrap();
        assert!(exp_logged.contains("LEAN_NUM_THREADS=2"));
        assert!(exp_logged.contains("LEAN_ABORT_ON_PANIC=1"));
        assert!(exp_logged.contains("ENV_PATH=UNSET"), "{exp_logged}");
        assert!(!exp_logged.contains(fake_path_str.as_ref()), "{exp_logged}");
        assert!(exp_logged.contains("KRINO_HOST_MARKER=UNSET"));
        assert_eq!(exp_logged.matches("ARGV=DemoMod -- Demo").count(), 2);
    }

    #[test]
    fn mock_host_enforces_oversized_truncated_elaboration_and_force_kill_cleanup() {
        let tmp = TempDir::new("krino-export-mock-neg");
        let tc_root = tmp.path().join("tc");
        fs::create_dir(&tc_root).unwrap();
        let ok_lean = tc_root.join("lean-ok");
        write_exec_script(
            &ok_lean,
            "#!/bin/sh\nwhile [ \"$1\" != \"-o\" ]; do shift; done\nprintf 'o' > \"$2\"\n",
        );
        let fail_lean = tc_root.join("lean-elab-err");
        write_exec_script(
            &fail_lean,
            "#!/bin/sh\n\
             echo 'stderr noise line' >&2\n\
             echo 'DemoMod.lean:1:0: error: type mismatch on stdout'\n\
             head -c 262144 /dev/zero | tr '\\0' 'z'\n\
             exit 1\n",
        );
        let span_exit3_lean = tc_root.join("lean-span-exit3");
        write_exec_script(
            &span_exit3_lean,
            "#!/bin/sh\n\
             for a in \"$@\"; do\n\
               if [ \"$a\" = \"--run\" ]; then echo 'no canonical span' >&2; exit 3; fi\n\
             done\n\
             while [ \"$1\" != \"-o\" ]; do shift; done\n\
             printf 'o' > \"$2\"\n",
        );
        let ok_exp = tc_root.join("exp-ok");
        write_exec_script(
            &ok_exp,
            &format!("#!/bin/sh\n{}", minimal_valid_export_sh("Demo")),
        );
        let exp_exit3 = tc_root.join("exp-exit3");
        write_exec_script(
            &exp_exit3,
            "#!/bin/sh\necho 'exporter code 3' >&2\nexit 3\n",
        );
        let exp_exit4 = tc_root.join("exp-exit4");
        write_exec_script(
            &exp_exit4,
            "#!/bin/sh\necho 'exporter code 4' >&2\nexit 4\n",
        );
        let big_exp = tc_root.join("exp-big");
        write_exec_script(
            &big_exp,
            "#!/bin/sh\nhead -c 2048 /dev/zero | tr '\\0' 'a'\nprintf '\\n'\n",
        );
        let trunc_exp = tc_root.join("exp-trunc");
        write_exec_script(&trunc_exp, "#!/bin/sh\nprintf '{\"meta\":{}}'\n");
        let slow_exp = tc_root.join("exp-slow");
        write_exec_script(
            &slow_exp,
            "#!/bin/sh\nprintf '{\"partial\":1}\\n'\nsleep 30\n",
        );

        let src = b"theorem Demo : True := trivial\n";
        let cancel = AtomicBool::new(false);

        // 1. Oversized export -> ExportOversized, output_dir not created, handoff_root deleted.
        {
            let (mut layer, dispatch, handoffs) = make_layer_with_handoff_recorder();
            let session = layer.open_session().unwrap();
            let tc = ToolchainPaths {
                root: tc_root.clone(),
                lean: ok_lean.clone(),
                leanexport: big_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&ok_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(&big_exp).unwrap()),
            };
            let out_dir = tmp.path().join("out-oversized");
            let err = export_and_seal(
                &mut layer,
                &dispatch,
                session,
                Versions::new(1, 1, 1),
                &tc,
                &ExportOptions {
                    budget: JobBudget::new(1, 500_000_000),
                    limits: ExportLimits {
                        max_line_bytes: 512,
                        max_total_bytes: 512,
                    },
                    worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
                },
                &ExportRequest {
                    module_name: "DemoMod",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &out_dir,
                    statement_mode: StatementSideMode::ProofOnly,
                },
                &cancel,
            )
            .unwrap_err();
            assert!(matches!(
                err,
                ExportRunError::ExportOversized {
                    side: ExportSide::Proof,
                    max_bytes: 512
                }
            ));
            assert!(!out_dir.exists());
            assert!(dispatch.is_empty());
            assert_all_handoffs_removed(&handoffs);
        }

        // 2. Truncated (no trailing LF) -> ExportTruncated, handoff_root deleted.
        {
            let (mut layer, dispatch, handoffs) = make_layer_with_handoff_recorder();
            let session = layer.open_session().unwrap();
            let tc = ToolchainPaths {
                root: tc_root.clone(),
                lean: ok_lean.clone(),
                leanexport: trunc_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&ok_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(&trunc_exp).unwrap()),
            };
            let out_dir = tmp.path().join("out-trunc");
            let err = export_and_seal(
                &mut layer,
                &dispatch,
                session,
                Versions::new(1, 1, 1),
                &tc,
                &ExportOptions {
                    budget: JobBudget::new(1, 500_000_000),
                    limits: ExportLimits::default(),
                    worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
                },
                &ExportRequest {
                    module_name: "DemoMod",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &out_dir,
                    statement_mode: StatementSideMode::ProofOnly,
                },
                &cancel,
            )
            .unwrap_err();
            assert!(matches!(
                err,
                ExportRunError::ExportTruncated {
                    side: ExportSide::Proof,
                    ..
                }
            ));
            assert!(!out_dir.exists());
            assert_all_handoffs_removed(&handoffs);
        }

        // 3. Elaboration error with noisy stderr + stdout error + 256 KiB flood -> bounded combined diagnostics.
        {
            let (mut layer, dispatch, handoffs) = make_layer_with_handoff_recorder();
            let session = layer.open_session().unwrap();
            let tc = ToolchainPaths {
                root: tc_root.clone(),
                lean: fail_lean.clone(),
                leanexport: trunc_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&fail_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(&trunc_exp).unwrap()),
            };
            let out_dir = tmp.path().join("out-elab");
            let err = export_and_seal(
                &mut layer,
                &dispatch,
                session,
                Versions::new(1, 1, 1),
                &tc,
                &ExportOptions {
                    budget: JobBudget::new(1, 500_000_000),
                    limits: ExportLimits::default(),
                    worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
                },
                &ExportRequest {
                    module_name: "DemoMod",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &out_dir,
                    statement_mode: StatementSideMode::RewriteToSorry,
                },
                &cancel,
            )
            .unwrap_err();
            match err {
                ExportRunError::ElaborationFailed { side, diagnostics } => {
                    assert_eq!(side, ExportSide::Proof);
                    assert!(diagnostics.len() <= MAX_ELAB_DIAGNOSTICS_BYTES);
                    assert!(
                        diagnostics.contains("type mismatch on stdout"),
                        "stdout error must not be dropped when stderr is non-empty: {diagnostics:?}"
                    );
                }
                other => panic!("expected ElaborationFailed, got {other:?}"),
            }
            assert!(!out_dir.exists());
            assert_all_handoffs_removed(&handoffs);
        }

        // 4. Child exit codes 3 & 4 from leanexport map to JobFailed (exit 1), NEVER ExportOversized/Truncated;
        //    span extractor exit code 3 maps to SpanExtractionFailed, NEVER ExportOversized.
        for (bin, label) in [(&exp_exit3, "exit-3"), (&exp_exit4, "exit-4")] {
            let (mut layer, dispatch, handoffs) = make_layer_with_handoff_recorder();
            let session = layer.open_session().unwrap();
            let tc = ToolchainPaths {
                root: tc_root.clone(),
                lean: ok_lean.clone(),
                leanexport: bin.clone(),
                expected_lean_sha256: sha256(&fs::read(&ok_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(bin).unwrap()),
            };
            let out_dir = tmp.path().join(format!("out-child-{label}"));
            let err = export_and_seal(
                &mut layer,
                &dispatch,
                session,
                Versions::new(1, 1, 1),
                &tc,
                &ExportOptions {
                    budget: JobBudget::new(1, 500_000_000),
                    limits: ExportLimits::default(),
                    worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
                },
                &ExportRequest {
                    module_name: "DemoMod",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &out_dir,
                    statement_mode: StatementSideMode::ProofOnly,
                },
                &cancel,
            )
            .unwrap_err();
            assert!(
                matches!(
                    err,
                    ExportRunError::JobFailed {
                        side: ExportSide::Proof,
                        terminal: TerminalState::Completed(CompletedOutcome::SemanticError(
                            SemanticError::NonZeroExit(1)
                        )),
                        ..
                    }
                ),
                "leanexport {label} must map to JobFailed(NonZeroExit(1)), got {err:?}"
            );
            assert_all_handoffs_removed(&handoffs);
        }
        {
            let (mut layer, dispatch, handoffs) = make_layer_with_handoff_recorder();
            let session = layer.open_session().unwrap();
            let tc = ToolchainPaths {
                root: tc_root.clone(),
                lean: span_exit3_lean.clone(),
                leanexport: ok_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&span_exit3_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(&ok_exp).unwrap()),
            };
            let out_dir = tmp.path().join("out-span-exit3");
            let err = export_and_seal(
                &mut layer,
                &dispatch,
                session,
                Versions::new(1, 1, 1),
                &tc,
                &ExportOptions {
                    budget: JobBudget::new(1, 500_000_000),
                    limits: ExportLimits::default(),
                    worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
                },
                &ExportRequest {
                    module_name: "DemoMod",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &out_dir,
                    statement_mode: StatementSideMode::RewriteToSorry,
                },
                &cancel,
            )
            .unwrap_err();
            assert!(
                matches!(err, ExportRunError::SpanExtractionFailed(ref m) if m.contains("no canonical span")),
                "span extractor exit 3 must map to SpanExtractionFailed, got {err:?}"
            );
            assert!(!out_dir.exists());
            assert_all_handoffs_removed(&handoffs);
        }

        // 5. Real forced kill via short time budget + short grace -> JobFailed preserving ResourceExhausted,
        //    and HandoffDir is confirmed deleted by parent.
        {
            let (mut layer, dispatch, handoffs) = make_layer_with_handoff_recorder();
            let session = layer.open_session().unwrap();
            let tc = ToolchainPaths {
                root: tc_root.clone(),
                lean: ok_lean.clone(),
                leanexport: slow_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&ok_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(&slow_exp).unwrap()),
            };
            let out_dir = tmp.path().join("out-kill");
            let err = export_and_seal(
                &mut layer,
                &dispatch,
                session,
                Versions::new(1, 1, 1),
                &tc,
                &ExportOptions {
                    budget: JobBudget::new(1, 50_000_000).with_time_limit_ns(Some(150_000_000)),
                    limits: ExportLimits::default(),
                    worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
                },
                &ExportRequest {
                    module_name: "DemoMod",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &out_dir,
                    statement_mode: StatementSideMode::ProofOnly,
                },
                &cancel,
            )
            .unwrap_err();
            assert!(
                matches!(
                    err,
                    ExportRunError::JobFailed {
                        side: ExportSide::Proof,
                        terminal: TerminalState::ResourceExhausted(_),
                        ..
                    }
                ),
                "expected JobFailed(ResourceExhausted), got {err:?}"
            );
            assert!(!out_dir.exists());
            assert_all_handoffs_removed(&handoffs);
        }

        // 6. Caller cancellation via AtomicBool -> JobFailed preserving Cancelled, HandoffDir deleted.
        {
            let (mut layer, dispatch, handoffs) = make_layer_with_handoff_recorder();
            let session = layer.open_session().unwrap();
            let tc = ToolchainPaths {
                root: tc_root.clone(),
                lean: ok_lean.clone(),
                leanexport: slow_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&ok_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(&slow_exp).unwrap()),
            };
            let out_dir = tmp.path().join("out-cancel");
            let cancel_flag = Arc::new(AtomicBool::new(false));
            let trigger = cancel_flag.clone();
            let handle = std::thread::spawn(move || {
                std::thread::sleep(Duration::from_millis(120));
                trigger.store(true, Ordering::Release);
            });
            let err = export_and_seal(
                &mut layer,
                &dispatch,
                session,
                Versions::new(1, 1, 1),
                &tc,
                &ExportOptions {
                    budget: JobBudget::new(1, 50_000_000),
                    limits: ExportLimits::default(),
                    worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
                },
                &ExportRequest {
                    module_name: "DemoMod",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &out_dir,
                    statement_mode: StatementSideMode::ProofOnly,
                },
                &cancel_flag,
            )
            .unwrap_err();
            handle.join().unwrap();
            assert!(
                matches!(
                    err,
                    ExportRunError::JobFailed {
                        side: ExportSide::Proof,
                        terminal: TerminalState::Cancelled(_),
                        ..
                    }
                ),
                "expected JobFailed(Cancelled), got {err:?}"
            );
            assert!(!out_dir.exists());
            assert_all_handoffs_removed(&handoffs);
        }

        // 7. Single-slot dispatch leaves no stale entry after a shutdown/failed submit.
        {
            let (mut layer, dispatch, _handoffs) = make_layer_with_handoff_recorder();
            let session = layer.open_session().unwrap();
            let _ = layer.shutdown();
            let tc = ToolchainPaths {
                root: tc_root.clone(),
                lean: ok_lean.clone(),
                leanexport: ok_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&ok_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(&ok_exp).unwrap()),
            };
            let err = export_and_seal(
                &mut layer,
                &dispatch,
                session,
                Versions::new(1, 1, 1),
                &tc,
                &ExportOptions {
                    budget: JobBudget::new(1, 500_000_000),
                    limits: ExportLimits::default(),
                    worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
                },
                &ExportRequest {
                    module_name: "DemoMod",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &tmp.path().join("out-shutdown"),
                    statement_mode: StatementSideMode::ProofOnly,
                },
                &cancel,
            )
            .unwrap_err();
            assert!(matches!(err, ExportRunError::IoError(_)));
            assert!(
                dispatch.is_empty(),
                "dispatch slot must be cleared even when submit_single fails before resolver"
            );
        }
    }
}
