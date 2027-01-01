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
    assert!(
        !extract_args
            .iter()
            .any(|a| a.starts_with("-DmaxHeartbeats")),
        "extract helper should not cap its own lean --run with user maxHeartbeats"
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

    // Small memory limit clamps up to 1 MiB; soft-only budget falls back to soft limit (aligned with krino-job).
    let tiny = JobBudget::new(1, 1_000_000_000).with_memory_limits(None, Some(64 * 1024));
    assert_eq!(budget_memory_mb(&tiny), Some(1));
    let soft_only =
        JobBudget::new(1, 1_000_000_000).with_memory_limits(Some(256 * 1024 * 1024), None);
    assert_eq!(budget_memory_mb(&soft_only), Some(256));
}

#[test]
fn validates_module_and_target_names_rejecting_dash_prefixes_and_malformed_inputs() {
    validate_module_name("Demo_1").unwrap();
    let dash_err = validate_module_name("-Demo").unwrap_err();
    assert!(
        dash_err.to_string().contains("must not start with '-'"),
        "{dash_err}"
    );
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

    // Non-directory root (regular file) rejected.
    let file_root = tmp.path().join("not-a-dir");
    fs::write(&file_root, b"x").unwrap();
    let mut file_tc = tc.clone();
    file_tc.root = file_root;
    assert!(matches!(
        file_tc.verify_digests(),
        Err(ExportRunError::ToolchainMissing(_))
    ));

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let link_root = tmp.path().join("link-tc");
        symlink(&root, &link_root).unwrap();
        let mut sym_root_tc = tc.clone();
        sym_root_tc.root = link_root;
        assert!(matches!(
            sym_root_tc.verify_digests(),
            Err(ExportRunError::ToolchainMissing(_))
        ));

        let link_lean = tmp.path().join("link-lean");
        symlink(&lean, &link_lean).unwrap();
        let mut sym_lean_tc = tc.clone();
        sym_lean_tc.lean = link_lean;
        assert!(matches!(
            sym_lean_tc.verify_digests(),
            Err(ExportRunError::ToolchainMissing(_))
        ));
    }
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

    // Extra unexpected theorem rejected (both surplus count AND same-count wrong name).
    let extra = format!(
        "{{\"theorems\":[{{\"name\":\"a\",\"start\":{a_start},\"end\":{a_end}}},{{\"name\":\"b\",\"start\":{b_start},\"end\":{b_end}}}]}}"
    );
    assert!(matches!(
        parse_and_verify_extracted_spans(extra.as_bytes(), &["a"], src),
        Err(ExportRunError::SpanExtractionFailed(_))
    ));
    let same_len_wrong = format!(
        "{{\"theorems\":[{{\"name\":\"a\",\"start\":{a_start},\"end\":{a_end}}},{{\"name\":\"c\",\"start\":{b_start},\"end\":{b_end}}}]}}"
    );
    assert!(matches!(
        parse_and_verify_extracted_spans(same_len_wrong.as_bytes(), &["a", "b"], src),
        Err(ExportRunError::SpanExtractionFailed(ref m)) if m.contains("unexpected theorem")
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

    // Unknown key (with valid theorems), wrong field/number types, duplicate JSON key, CR, oversized valid JSON, and invalid UTF-8 rejected.
    let valid_one =
        format!("{{\"theorems\":[{{\"name\":\"a\",\"start\":{a_start},\"end\":{a_end}}}]}}");
    let oversized_valid = format!("{valid_one}{}", " ".repeat(MAX_SPAN_REPORT_BYTES));
    for bad in [
        format!(
            "{{\"theorems\":[{{\"name\":\"a\",\"start\":{a_start},\"end\":{a_end}}}],\"extra\":1}}"
        ),
        format!(
            "{{\"theorems\":[{{\"name\":\"a\",\"start\":{a_start},\"end\":{a_end},\"x\":1}}]}}"
        ),
        format!("{{\"theorems\":[{{\"name\":\"a\",\"start\":\"{a_start}\",\"end\":{a_end}}}]}}"),
        format!("{{\"theorems\":[{{\"name\":\"a\",\"start\":01,\"end\":{a_end}}}]}}"),
        format!("{{\"theorems\":[{{\"name\":\"a\",\"start\":-1,\"end\":{a_end}}}]}}"),
        format!("{{\"theorems\":[{{\"name\":\"a\",\"start\":1.0,\"end\":{a_end}}}]}}"),
        format!("{{\"theorems\":[{{\"name\":\"a\",\"start\":1e1,\"end\":{a_end}}}]}}"),
        format!(
            "{{\"theorems\":[{{\"name\":\"a\",\"start\":18446744073709551616,\"end\":{a_end}}}]}}"
        ),
        format!(
            "{{\"theorems\":[{{\"name\":\"a\",\"name\":\"a\",\"start\":{a_start},\"end\":{a_end}}}]}}"
        ),
        format!("{valid_one}\r\n"),
        oversized_valid,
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
    assert!(matches!(
        parse_and_verify_extracted_spans(&[0xFF, b'\n'], &["a"], src),
        Err(ExportRunError::SpanExtractionFailed(_))
    ));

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

    // Directory rejected.
    let sub_dir = tmp.path().join("a-dir");
    fs::create_dir(&sub_dir).unwrap();
    assert!(matches!(
        read_handoff_file_checked(&sub_dir, None, 64),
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

        // Real OS FIFO must fail immediately via O_NONBLOCK without blocking.
        let fifo = tmp.path().join("pipe.ndjson");
        let mk = Command::new("mkfifo")
            .arg(&fifo)
            .status()
            .expect("spawn mkfifo");
        assert!(mk.success(), "mkfifo failed");
        assert!(matches!(
            read_handoff_file_checked(&fifo, None, 64),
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
    let base_valid = |extra: &[&str]| -> Vec<String> {
        let mut v: Vec<String> = vec![
            "compile-and-export",
            "--toolchain-root",
            "tc",
            "--lean",
            "tc-lean",
            "--leanexport",
            "tc-leanexport",
            "--module",
            "DemoMod",
            "--source",
            "s.lean",
            "--handoff-dir",
            "handoff",
            "--output-file",
            "proof.ndjson",
            "--max-export-bytes",
            "1024",
            "--parallelism",
            "1",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        v.extend(extra.iter().map(|s| (*s).to_owned()));
        v.push("--".to_owned());
        v.push("Demo".to_owned());
        v
    };
    let replace_flag = |flag: &str, val: &str| -> Vec<String> {
        let mut v = base_valid(&[]);
        let idx = v.iter().position(|x| x == flag).unwrap();
        v[idx + 1] = val.to_owned();
        v
    };

    let cases: Vec<Vec<String>> = vec![
        vec![],
        vec!["unknown-mode".to_owned()],
        vec![
            "compile-and-export".to_owned(),
            "--plugin".to_owned(),
            "evil.so".to_owned(),
            "--".to_owned(),
            "T".to_owned(),
        ],
        base_valid(&["--extra-flag", "1"]),
        base_valid(&["--export-unsafe", "1"]),
        base_valid(&["--module", "DemoMod"]),
        base_valid(&["--memory-mb", "0"]),
        vec!["compile-and-export".to_owned(), "--module".to_owned()],
        vec![
            "compile-and-export".to_owned(),
            "--toolchain-root".to_owned(),
            "tc".to_owned(),
            "--lean".to_owned(),
            "tc-lean".to_owned(),
            "--leanexport".to_owned(),
            "tc-leanexport".to_owned(),
            "--module".to_owned(),
            "DemoMod".to_owned(),
            "--source".to_owned(),
            "s.lean".to_owned(),
            "--handoff-dir".to_owned(),
            "handoff".to_owned(),
            "--output-file".to_owned(),
            "proof.ndjson".to_owned(),
            "--max-export-bytes".to_owned(),
            "1024".to_owned(),
            "--parallelism".to_owned(),
            "1".to_owned(),
        ],
        replace_flag("--module", "-bad"),
        replace_flag("--output-file", ".hidden"),
        replace_flag("--output-file", "bad name"),
        replace_flag("--output-file", "a\nb"),
        replace_flag("--output-file", "a/b"),
        replace_flag("--max-export-bytes", "0"),
        replace_flag("--parallelism", "0"),
        {
            let mut v = base_valid(&[]);
            v.pop();
            v.push("-bad".to_owned());
            v
        },
        {
            let mut v = base_valid(&[]);
            v.pop();
            v
        },
        vec![
            "extract-spans".to_owned(),
            "--toolchain-root".to_owned(),
            "tc".to_owned(),
            "--lean".to_owned(),
            "tc-lean".to_owned(),
            "--module".to_owned(),
            "DemoMod".to_owned(),
            "--source".to_owned(),
            "s.lean".to_owned(),
            "--handoff-dir".to_owned(),
            "handoff".to_owned(),
            "--output-file".to_owned(),
            "spans.json".to_owned(),
            "--max-report-bytes".to_owned(),
            "0".to_owned(),
            "--parallelism".to_owned(),
            "1".to_owned(),
            "--".to_owned(),
            "Demo".to_owned(),
        ],
        vec![
            "extract-spans".to_owned(),
            "--unknown-flag".to_owned(),
            "x".to_owned(),
            "--".to_owned(),
            "T".to_owned(),
        ],
    ];
    for args in &cases {
        let out = Command::new(&worker)
            .args(args)
            .output()
            .expect("spawn worker");
        assert_eq!(
            out.status.code(),
            Some(WORKER_EXIT_USAGE),
            "expected usage exit 64 for {args:?}, got {:?} stderr={:?}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
    }

    #[cfg(unix)]
    {
        use std::ffi::OsString;
        use std::os::unix::ffi::OsStringExt;
        let bad_utf8 = OsString::from_vec(vec![b'x', 0xFF]);
        let out = Command::new(&worker)
            .arg("compile-and-export")
            .arg(bad_utf8)
            .output()
            .expect("spawn worker with non-UTF-8 arg");
        assert_eq!(
            out.status.code(),
            Some(WORKER_EXIT_USAGE),
            "non-UTF-8 CLI arg must exit 64 (not panic 101), got {:?}",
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

        // Wrap `krino-export-worker` in a thin script that injects a poisoned PATH (leading with
        // fake `lean`), poisoned LEAN_PATH, and host marker directly into the worker's own process
        // environment (since `HostBackend` itself strips inherited env and pins PATH=/usr/bin:/bin)
        // and records what the worker received, proving the worker's own `env_clear()` strips all
        // three before spawning `lean` or `leanexport`.
        let dispatch = ExportDispatch::new();
        let clock = MonotonicClock::new();
        let base_resolver = make_export_resolver(&dispatch);
        let poisoned_path = format!("{}:/usr/bin:/bin", fake_path_dir.display());
        let wrapper_env_log = log_dir.join("wrapper-env.log");
        let poisoned_worker = tc_root.join("poisoned-worker-wrapper");
        let real_worker = PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker"));
        write_exec_script(
            &poisoned_worker,
            &format!(
                "#!/bin/sh\n\
                 set -eu\n\
                 export PATH=\"{}\"\n\
                 export KRINO_HOST_MARKER=\"secret-host-value\"\n\
                 export LEAN_PATH=\"/poisoned/proof-olean-dir\"\n\
                 {{\n\
                   echo \"PATH=$PATH\"\n\
                   echo \"KRINO_HOST_MARKER=$KRINO_HOST_MARKER\"\n\
                   echo \"LEAN_PATH=$LEAN_PATH\"\n\
                   echo \"---\"\n\
                 }} >> \"{}\"\n\
                 exec \"{}\" \"$@\"\n",
                poisoned_path,
                wrapper_env_log.display(),
                real_worker.display()
            ),
        );
        let cfg = HostBackendConfig {
            cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
            ..HostBackendConfig::default()
        };
        let backend = HostBackend::new(clock.fork(), cfg, base_resolver).expect("HostBackend::new");
        let mut layer = JobLayer::new(backend, clock);
        let session = layer.open_session().unwrap();
        let options = ExportOptions {
            budget: JobBudget::new(2, 1_000_000_000)
                .with_memory_limits(None, Some(512 * 1024 * 1024))
                .with_max_heartbeats(Some(200_000)),
            limits: ExportLimits::default(),
            worker_bin: poisoned_worker,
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
        let parse_records = |log: &str| -> Vec<std::collections::BTreeMap<String, String>> {
            log.split("---\n")
                .filter(|chunk| !chunk.trim().is_empty())
                .map(|chunk| {
                    chunk
                        .lines()
                        .filter_map(|l| l.split_once('='))
                        .map(|(k, v)| (k.to_owned(), v.to_owned()))
                        .collect()
                })
                .collect()
        };
        let tc_root_str = tc_root.to_string_lossy().into_owned();

        let wrapper_logged = fs::read_to_string(&wrapper_env_log).unwrap();
        let wrapper_recs = parse_records(&wrapper_logged);
        assert_eq!(
            wrapper_recs.len(),
            3,
            "expected 3 poisoned-worker invocations: {wrapper_logged}"
        );
        for (i, rec) in wrapper_recs.iter().enumerate() {
            assert_eq!(
                rec.get("PATH").map(String::as_str),
                Some(poisoned_path.as_str()),
                "worker invocation #{i} did not observe poisoned PATH: {rec:?}"
            );
            assert_eq!(
                rec.get("KRINO_HOST_MARKER").map(String::as_str),
                Some("secret-host-value"),
                "worker invocation #{i} did not observe host marker: {rec:?}"
            );
            assert_eq!(
                rec.get("LEAN_PATH").map(String::as_str),
                Some("/poisoned/proof-olean-dir"),
                "worker invocation #{i} did not observe poisoned LEAN_PATH: {rec:?}"
            );
        }

        let lean_logged = fs::read_to_string(&lean_log).unwrap();
        assert!(!lean_logged.contains("/poisoned/"), "{lean_logged}");
        assert!(!lean_logged.contains("secret-host-value"), "{lean_logged}");
        assert!(
            !lean_logged.contains(fake_path_str.as_ref()),
            "{lean_logged}"
        );
        let lean_recs = parse_records(&lean_logged);
        assert_eq!(lean_recs.len(), 3, "expected 3 lean records: {lean_logged}");
        let mut lean_tmpdirs = std::collections::BTreeSet::new();
        for (i, rec) in lean_recs.iter().enumerate() {
            assert_eq!(
                rec.get("LEAN_SYSROOT").map(String::as_str),
                Some(tc_root_str.as_str()),
                "rec {i}: {rec:?}"
            );
            let tmpdir = rec.get("TMPDIR").expect("TMPDIR present");
            assert!(!tmpdir.is_empty() && tmpdir != "/tmp", "rec {i}: {rec:?}");
            assert_eq!(
                rec.get("LEAN_PATH"),
                Some(tmpdir),
                "rec {i}: LEAN_PATH must equal TMPDIR: {rec:?}"
            );
            assert_eq!(
                rec.get("ENV_PATH").map(String::as_str),
                Some("UNSET"),
                "rec {i}: {rec:?}"
            );
            assert_eq!(
                rec.get("KRINO_HOST_MARKER").map(String::as_str),
                Some("UNSET"),
                "rec {i}: {rec:?}"
            );
            assert_eq!(
                rec.get("LEAN_ABORT_ON_PANIC").map(String::as_str),
                Some("1"),
                "rec {i}: {rec:?}"
            );
            assert_eq!(
                rec.get("HAS_PROOF_OLEAN").map(String::as_str),
                Some("0"),
                "rec {i}: {rec:?}"
            );
            lean_tmpdirs.insert(tmpdir.clone());
        }
        assert_eq!(
            lean_tmpdirs.len(),
            3,
            "all 3 lean jobs must use distinct TMPDIRs: {lean_recs:?}"
        );
        assert!(lean_recs[0]["ARGV"].contains("-j 2 --memory 512 -DmaxHeartbeats=200000"));
        assert!(lean_recs[1]["ARGV"].contains("--run krino-extract-proof-spans.lean"));
        assert!(lean_recs[1]["ARGV"].contains("200000 -- Demo"));
        assert!(!lean_recs[1]["ARGV"].contains("-DmaxHeartbeats=200000"));
        assert!(lean_recs[2]["ARGV"].contains("-j 2 --memory 512 -DmaxHeartbeats=200000"));
        assert!(
            dispatch.is_empty(),
            "single-slot dispatch must be empty after run"
        );

        let exp_logged = fs::read_to_string(&export_log).unwrap();
        assert!(!exp_logged.contains("/poisoned/"), "{exp_logged}");
        assert!(!exp_logged.contains("secret-host-value"), "{exp_logged}");
        assert!(!exp_logged.contains(fake_path_str.as_ref()), "{exp_logged}");
        let exp_recs = parse_records(&exp_logged);
        assert_eq!(
            exp_recs.len(),
            2,
            "expected 2 leanexport records: {exp_logged}"
        );
        for (i, rec) in exp_recs.iter().enumerate() {
            assert_eq!(
                rec.get("LEAN_SYSROOT").map(String::as_str),
                Some(tc_root_str.as_str()),
                "exp {i}: {rec:?}"
            );
            let tmpdir = rec.get("TMPDIR").expect("TMPDIR present");
            assert_eq!(
                rec.get("LEAN_PATH"),
                Some(tmpdir),
                "exp {i}: LEAN_PATH must equal TMPDIR: {rec:?}"
            );
            assert_eq!(
                rec.get("ENV_PATH").map(String::as_str),
                Some("UNSET"),
                "exp {i}: {rec:?}"
            );
            assert_eq!(
                rec.get("KRINO_HOST_MARKER").map(String::as_str),
                Some("UNSET"),
                "exp {i}: {rec:?}"
            );
            assert_eq!(
                rec.get("LEAN_ABORT_ON_PANIC").map(String::as_str),
                Some("1"),
                "exp {i}: {rec:?}"
            );
            assert_eq!(
                rec.get("LEAN_NUM_THREADS").map(String::as_str),
                Some("2"),
                "exp {i}: {rec:?}"
            );
            assert_eq!(
                rec.get("ARGV").map(String::as_str),
                Some("DemoMod -- Demo"),
                "exp {i}: {rec:?}"
            );
        }
        assert_eq!(exp_recs[0]["TMPDIR"], lean_recs[0]["TMPDIR"]);
        assert_eq!(exp_recs[1]["TMPDIR"], lean_recs[2]["TMPDIR"]);
        assert_ne!(exp_recs[0]["TMPDIR"], exp_recs[1]["TMPDIR"]);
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
             i=0\n\
             while [ \"$i\" -lt 800 ]; do\n\
               printf 'warning-%04d: αβγδεζηθικλμνξοπρστυφχψω\\n' \"$i\"\n\
               i=$((i + 1))\n\
             done\n\
             echo 'DemoMod.lean:99:0: error: trailing error after flood'\n\
             echo 'stderr marker after flood' >&2\n\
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
                        diagnostics.contains("trailing error after flood"),
                        "trailing stdout error must survive >24 KiB UTF-8 warning flood: {diagnostics:?}"
                    );
                    assert!(
                        diagnostics.contains("stderr marker after flood"),
                        "stderr line must survive stdout flood: {diagnostics:?}"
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
                    budget: JobBudget::new(1, 50_000_000).with_time_limit_ns(Some(3_000_000_000)),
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

        // 8. Module named `krino_extract_proof_spans` must NEVER overwrite the embedded helper script.
        {
            let (mut layer, dispatch, _handoffs) = make_layer_with_handoff_recorder();
            let session = layer.open_session().unwrap();
            let check_script_lean = tc_root.join("lean-check-script-name");
            write_exec_script(
                &check_script_lean,
                "#!/bin/sh\n\
                 set -eu\n\
                 is_run=0\n\
                 prev=\"\"\n\
                 for a in \"$@\"; do\n\
                   if [ \"$a\" = \"--run\" ]; then is_run=1; fi\n\
                   if [ \"$prev\" = \"-o\" ]; then olean=\"$a\"; fi\n\
                   prev=\"$a\"\n\
                 done\n\
                 if [ \"$is_run\" = \"1\" ]; then\n\
                   while [ \"$#\" -gt 0 ]; do\n\
                     if [ \"$1\" = \"--run\" ]; then shift; script=\"$1\"; shift 3; out_json=\"$1\"; break; fi\n\
                     shift\n\
                   done\n\
                   test \"$script\" = \"krino-extract-proof-spans.lean\"\n\
                   first=$(head -n 1 \"$script\")\n\
                   test \"$first\" = \"import Lean\"\n\
                   printf '{\"theorems\":[{\"name\":\"Demo\",\"start\":20,\"end\":30}]}\\n' > \"$out_json\"\n\
                   exit 0\n\
                 fi\n\
                 printf 'o' > \"$olean\"\n",
            );
            let tc = ToolchainPaths {
                root: tc_root.clone(),
                lean: check_script_lean.clone(),
                leanexport: ok_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&check_script_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(&ok_exp).unwrap()),
            };
            let out_dir = tmp.path().join("out-collision-mod");
            let outcome = export_and_seal(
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
                    module_name: "krino_extract_proof_spans",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &out_dir,
                    statement_mode: StatementSideMode::RewriteToSorry,
                },
                &cancel,
            )
            .expect("module named krino_extract_proof_spans must not clobber helper script");
            assert!(outcome.statement.is_some());
        }

        // 9. `export_and_seal` rejects CRLF source and toolchain digest mismatch before launching jobs.
        {
            let (mut layer, dispatch, handoffs) = make_layer_with_handoff_recorder();
            let session = layer.open_session().unwrap();
            let tc = ToolchainPaths {
                root: tc_root.clone(),
                lean: ok_lean.clone(),
                leanexport: ok_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&ok_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(&ok_exp).unwrap()),
            };
            let opts = ExportOptions {
                budget: JobBudget::new(1, 500_000_000),
                limits: ExportLimits::default(),
                worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
            };
            let cr_err = export_and_seal(
                &mut layer,
                &dispatch,
                session,
                Versions::new(1, 1, 1),
                &tc,
                &opts,
                &ExportRequest {
                    module_name: "DemoMod",
                    source: b"theorem Demo : True := trivial\r\n",
                    targets: &["Demo"],
                    output_dir: &tmp.path().join("out-cr"),
                    statement_mode: StatementSideMode::ProofOnly,
                },
                &cancel,
            )
            .unwrap_err();
            assert!(matches!(cr_err, ExportRunError::InvalidRequest(_)));

            let mut bad_tc = tc.clone();
            bad_tc.expected_leanexport_sha256 = krino_check::sha256::Digest::new([0xAA; 32]);
            let dig_err = export_and_seal(
                &mut layer,
                &dispatch,
                session,
                Versions::new(1, 1, 1),
                &bad_tc,
                &opts,
                &ExportRequest {
                    module_name: "DemoMod",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &tmp.path().join("out-bad-dig"),
                    statement_mode: StatementSideMode::ProofOnly,
                },
                &cancel,
            )
            .unwrap_err();
            assert!(matches!(
                dig_err,
                ExportRunError::ToolchainDigestMismatch {
                    binary: "leanexport",
                    ..
                }
            ));
            assert!(handoffs.lock().unwrap().is_empty());
        }

        // 10. Non-success worker leaving final artifact behind is explicitly flagged and cleaned up.
        {
            let (mut layer, dispatch, handoffs) = make_layer_with_handoff_recorder();
            let session = layer.open_session().unwrap();
            let leaky_worker = tc_root.join("worker-leaky");
            write_exec_script(
                &leaky_worker,
                "#!/bin/sh\n\
                 hdir=\"\"\n\
                 ofile=\"\"\n\
                 while [ \"$#\" -gt 0 ]; do\n\
                   case \"$1\" in\n\
                     --handoff-dir) hdir=\"$2\"; shift 2 ;;\n\
                     --output-file) ofile=\"$2\"; shift 2 ;;\n\
                     *) shift ;;\n\
                   esac\n\
                 done\n\
                 printf 'leaked\\n' > \"$hdir/$ofile\"\n\
                 exit 1\n",
            );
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
                    worker_bin: leaky_worker,
                },
                &ExportRequest {
                    module_name: "DemoMod",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &tmp.path().join("out-leaked"),
                    statement_mode: StatementSideMode::ProofOnly,
                },
                &cancel,
            )
            .unwrap_err();
            assert!(
                matches!(err, ExportRunError::JobFailed { ref detail, .. } if detail.contains("unexpected final artifact")),
                "expected leaked final artifact error, got {err:?}"
            );
            assert_all_handoffs_removed(&handoffs);
        }

        // 11. Empty span report written by extractor is rejected by worker size check.
        {
            let (mut layer, dispatch, handoffs) = make_layer_with_handoff_recorder();
            let session = layer.open_session().unwrap();
            let empty_span_lean = tc_root.join("lean-empty-span");
            write_exec_script(
                &empty_span_lean,
                "#!/bin/sh\n\
                 is_run=0\n\
                 prev=\"\"\n\
                 for a in \"$@\"; do\n\
                   if [ \"$a\" = \"--run\" ]; then is_run=1; fi\n\
                   if [ \"$prev\" = \"-o\" ]; then olean=\"$a\"; fi\n\
                   prev=\"$a\"\n\
                 done\n\
                 if [ \"$is_run\" = \"1\" ]; then\n\
                   while [ \"$#\" -gt 0 ]; do\n\
                     if [ \"$1\" = \"--run\" ]; then shift 4; out_json=\"$1\"; break; fi\n\
                     shift\n\
                   done\n\
                   : > \"$out_json\"\n\
                   exit 0\n\
                 fi\n\
                 printf 'o' > \"$olean\"\n",
            );
            let tc = ToolchainPaths {
                root: tc_root.clone(),
                lean: empty_span_lean.clone(),
                leanexport: ok_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&empty_span_lean).unwrap()),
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
                    output_dir: &tmp.path().join("out-empty-span"),
                    statement_mode: StatementSideMode::RewriteToSorry,
                },
                &cancel,
            )
            .unwrap_err();
            assert!(
                matches!(err, ExportRunError::SpanExtractionFailed(ref m) if m.contains("out of bounds")),
                "expected worker size bound rejection for empty span report, got {err:?}"
            );
            assert_all_handoffs_removed(&handoffs);
        }

        // 12. Pre-cancelled run launches zero jobs; statement-side cancel aborts statement job cleanly.
        {
            let (mut layer, dispatch, handoffs) = make_layer_with_handoff_recorder();
            let session = layer.open_session().unwrap();
            let tc = ToolchainPaths {
                root: tc_root.clone(),
                lean: ok_lean.clone(),
                leanexport: ok_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&ok_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(&ok_exp).unwrap()),
            };
            let already_cancelled = AtomicBool::new(true);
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
                    output_dir: &tmp.path().join("out-precancel"),
                    statement_mode: StatementSideMode::RewriteToSorry,
                },
                &already_cancelled,
            )
            .unwrap_err();
            assert!(matches!(
                err,
                ExportRunError::JobFailed {
                    side: ExportSide::Proof,
                    terminal: TerminalState::Cancelled(_),
                    ..
                }
            ));
            assert!(handoffs.lock().unwrap().is_empty());

            // Statement-side cancel: touch a marker file on statement compile (source contains `sorry`)
            // right before sleeping so cancellation triggers deterministically without fixed sleeps.
            let stmt_marker = tmp.path().join("stmt-cancel-started");
            let slow_stmt_lean = tc_root.join("lean-slow-stmt");
            write_exec_script(
                &slow_stmt_lean,
                &format!(
                    "#!/bin/sh\n\
                     is_run=0\n\
                     prev=\"\"\n\
                     for a in \"$@\"; do\n\
                       if [ \"$a\" = \"--run\" ]; then is_run=1; fi\n\
                       if [ \"$prev\" = \"-o\" ]; then olean=\"$a\"; fi\n\
                       prev=\"$a\"\n\
                     done\n\
                     if [ \"$is_run\" = \"1\" ]; then\n\
                       while [ \"$#\" -gt 0 ]; do\n\
                         if [ \"$1\" = \"--run\" ]; then shift 4; out_json=\"$1\"; break; fi\n\
                         shift\n\
                       done\n\
                       printf '{{\"theorems\":[{{\"name\":\"Demo\",\"start\":20,\"end\":30}}]}}\\n' > \"$out_json\"\n\
                       exit 0\n\
                     fi\n\
                     if grep -q 'sorry' DemoMod.lean; then\n\
                       : > \"{}\"\n\
                       sleep 30\n\
                     fi\n\
                     printf 'o' > \"$olean\"\n",
                    stmt_marker.display()
                ),
            );
            let tc_stmt = ToolchainPaths {
                root: tc_root.clone(),
                lean: slow_stmt_lean.clone(),
                leanexport: ok_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&slow_stmt_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(&ok_exp).unwrap()),
            };
            let stmt_cancel = Arc::new(AtomicBool::new(false));
            let trig = stmt_cancel.clone();
            let marker_wait = stmt_marker.clone();
            let h = std::thread::spawn(move || {
                let deadline = Instant::now() + Duration::from_secs(10);
                while !marker_wait.exists() {
                    assert!(
                        Instant::now() < deadline,
                        "timed out waiting for statement-side compile marker"
                    );
                    std::thread::sleep(Duration::from_millis(10));
                }
                trig.store(true, Ordering::Release);
            });
            let stmt_err = export_and_seal(
                &mut layer,
                &dispatch,
                session,
                Versions::new(1, 1, 2),
                &tc_stmt,
                &ExportOptions {
                    budget: JobBudget::new(1, 50_000_000).with_time_limit_ns(Some(3_000_000_000)),
                    limits: ExportLimits::default(),
                    worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
                },
                &ExportRequest {
                    module_name: "DemoMod",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &tmp.path().join("out-stmt-cancel"),
                    statement_mode: StatementSideMode::RewriteToSorry,
                },
                &stmt_cancel,
            )
            .unwrap_err();
            h.join().unwrap();
            assert!(
                matches!(
                    stmt_err,
                    ExportRunError::JobFailed {
                        side: ExportSide::Statement,
                        terminal: TerminalState::Cancelled(_),
                        ..
                    }
                ),
                "expected statement-side Cancelled, got {stmt_err:?}"
            );
            assert_all_handoffs_removed(&handoffs);
        }

        // 13. Passing an ExportDispatch not wired to HostBackend fails explicitly with InvalidRequest.
        {
            let (mut layer, _wired_dispatch, _handoffs) = make_layer_with_handoff_recorder();
            let unwired_dispatch = ExportDispatch::new();
            let session = layer.open_session().unwrap();
            let tc = ToolchainPaths {
                root: tc_root.clone(),
                lean: ok_lean.clone(),
                leanexport: ok_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&ok_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(&ok_exp).unwrap()),
            };
            let err = export_and_seal(
                &mut layer,
                &unwired_dispatch,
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
                    output_dir: &tmp.path().join("out-unwired"),
                    statement_mode: StatementSideMode::ProofOnly,
                },
                &cancel,
            )
            .unwrap_err();
            assert!(
                matches!(err, ExportRunError::InvalidRequest(ref m) if m.contains("ExportDispatch")),
                "expected InvalidRequest for unwired ExportDispatch, got {err:?}"
            );
            assert!(unwired_dispatch.is_empty());
        }

        // 14. Dual-stream multibyte UTF-8 floods preserve the trailing stderr line on both
        //     compilation and span-extraction failures, and routine fallback teardown notes do
        //     not pollute ElaborationFailed diagnostics.
        {
            let dual_flood_lean = tc_root.join("lean-dual-flood");
            write_exec_script(
                &dual_flood_lean,
                "#!/bin/sh\n\
                 is_run=0\n\
                 prev=\"\"\n\
                 for a in \"$@\"; do\n\
                   if [ \"$a\" = \"--run\" ]; then is_run=1; fi\n\
                   if [ \"$prev\" = \"-o\" ]; then olean=\"$a\"; fi\n\
                   prev=\"$a\"\n\
                 done\n\
                 if [ \"$is_run\" = \"1\" ]; then\n\
                   i=0\n\
                   while [ \"$i\" -lt 260 ]; do\n\
                     printf 'αβγδεζηθικλμνξοπρστυφχψω-stdout-flood-%04d-0123456789abcdef\\n' \"$i\"\n\
                     printf 'αβγδεζηθικλμνξοπρστυφχψω-stderr-flood-%04d-0123456789abcdef\\n' \"$i\" >&2\n\
                     i=$((i + 1))\n\
                   done\n\
                   printf 'DUAL_FLOOD_EXTRACT_STDERR_FINAL_LINE\\n' >&2\n\
                   exit 2\n\
                 fi\n\
                 printf 'o' > \"$olean\"\n",
            );
            let dual_compile_lean = tc_root.join("lean-dual-compile-flood");
            write_exec_script(
                &dual_compile_lean,
                "#!/bin/sh\n\
                 i=0\n\
                 while [ \"$i\" -lt 260 ]; do\n\
                   printf 'αβγδεζηθικλμνξοπρστυφχψω-stdout-flood-%04d-0123456789abcdef\\n' \"$i\"\n\
                   printf 'αβγδεζηθικλμνξοπρστυφχψω-stderr-flood-%04d-0123456789abcdef\\n' \"$i\" >&2\n\
                   i=$((i + 1))\n\
                 done\n\
                 printf 'DUAL_FLOOD_COMPILE_STDERR_FINAL_LINE\\n' >&2\n\
                 exit 1\n",
            );
            let (mut layer, dispatch, handoffs) = make_layer_with_handoff_recorder();
            let session = layer.open_session().unwrap();
            let tc_compile = ToolchainPaths {
                root: tc_root.clone(),
                lean: dual_compile_lean.clone(),
                leanexport: ok_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&dual_compile_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(&ok_exp).unwrap()),
            };
            let err_c = export_and_seal(
                &mut layer,
                &dispatch,
                session,
                Versions::new(1, 1, 1),
                &tc_compile,
                &ExportOptions {
                    budget: JobBudget::new(1, 500_000_000),
                    limits: ExportLimits::default(),
                    worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
                },
                &ExportRequest {
                    module_name: "DemoMod",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &tmp.path().join("out-dual-compile"),
                    statement_mode: StatementSideMode::ProofOnly,
                },
                &cancel,
            )
            .unwrap_err();
            match err_c {
                ExportRunError::ElaborationFailed { side, diagnostics } => {
                    assert_eq!(side, ExportSide::Proof);
                    assert!(diagnostics.len() <= MAX_ELAB_DIAGNOSTICS_BYTES);
                    assert!(
                        diagnostics.contains("DUAL_FLOOD_COMPILE_STDERR_FINAL_LINE"),
                        "trailing stderr line lost in compile dual-stream flood: {diagnostics:?}"
                    );
                    assert!(
                        !diagnostics.contains("teardown:"),
                        "routine fallback teardown banner should not pollute ElaborationFailed: {diagnostics:?}"
                    );
                }
                other => panic!("expected ElaborationFailed, got {other:?}"),
            }

            let tc_extract = ToolchainPaths {
                root: tc_root.clone(),
                lean: dual_flood_lean.clone(),
                leanexport: ok_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&dual_flood_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(&ok_exp).unwrap()),
            };
            let err_e = export_and_seal(
                &mut layer,
                &dispatch,
                session,
                Versions::new(1, 1, 2),
                &tc_extract,
                &ExportOptions {
                    budget: JobBudget::new(1, 500_000_000),
                    limits: ExportLimits::default(),
                    worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
                },
                &ExportRequest {
                    module_name: "DemoMod",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &tmp.path().join("out-dual-extract"),
                    statement_mode: StatementSideMode::RewriteToSorry,
                },
                &cancel,
            )
            .unwrap_err();
            match err_e {
                ExportRunError::ElaborationFailed { side, diagnostics } => {
                    assert_eq!(side, ExportSide::SpanExtraction);
                    assert!(diagnostics.len() <= MAX_ELAB_DIAGNOSTICS_BYTES);
                    assert!(
                        diagnostics.contains("DUAL_FLOOD_EXTRACT_STDERR_FINAL_LINE"),
                        "trailing stderr line lost in extract-spans dual-stream flood: {diagnostics:?}"
                    );
                }
                other => panic!("expected ElaborationFailed, got {other:?}"),
            }
            assert_all_handoffs_removed(&handoffs);
        }

        // 15. Malformed worker sideband report surfaces `protocol_error:` in JobFailed detail.
        {
            let (mut layer, dispatch, handoffs) = make_layer_with_handoff_recorder();
            let session = layer.open_session().unwrap();
            let bad_report_worker = tc_root.join("worker-bad-report");
            write_exec_script(
                &bad_report_worker,
                "#!/bin/sh\n\
                 printf 'final bogus_protocol_line\\n' > \"$KRINO_REPORT_FILE\"\n\
                 exit 0\n",
            );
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
                    worker_bin: bad_report_worker,
                },
                &ExportRequest {
                    module_name: "DemoMod",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &tmp.path().join("out-bad-report"),
                    statement_mode: StatementSideMode::ProofOnly,
                },
                &cancel,
            )
            .unwrap_err();
            assert!(
                matches!(err, ExportRunError::JobFailed { ref detail, .. } if detail.contains("protocol_error:")),
                "expected JobFailed containing protocol_error:, got {err:?}"
            );
            assert_all_handoffs_removed(&handoffs);
        }

        // 16. Deterministic pre-seal cancellation: worker exits 0 cleanly and becomes a zombie
        //     before `layer.poll_backend()` reaps it; the test clock flips `cancel` right before
        //     that poll so `run_worker_job` succeeds and `export_and_seal` aborts before sealing.
        {
            #[derive(Clone)]
            struct CancelBeforeSealClock {
                inner: MonotonicClock,
                pid_file: PathBuf,
                cancel: Arc<AtomicBool>,
                arm_on_poll_tick: Arc<std::sync::atomic::AtomicUsize>,
            }
            impl JobClock for CancelBeforeSealClock {
                fn now_ns(&mut self) -> u64 {
                    let n = self
                        .arm_on_poll_tick
                        .fetch_add(1, Ordering::AcqRel)
                        .saturating_add(1);
                    // Call 1 is `submit_single` (before worker spawns); call 2 is the first
                    // `layer.tick_clock()` inside `run_worker_job`'s loop, right before `poll_backend()`.
                    if n == 2 {
                        let deadline = Instant::now() + Duration::from_secs(5);
                        let pid: u32 = loop {
                            if let Ok(text) = fs::read_to_string(&self.pid_file)
                                && let Ok(p) = text.trim().parse::<u32>()
                            {
                                break p;
                            }
                            assert!(
                                Instant::now() < deadline,
                                "timed out waiting for fake worker pid file '{}'",
                                self.pid_file.display()
                            );
                            std::thread::sleep(Duration::from_millis(1));
                        };
                        let stat_path = PathBuf::from(format!("/proc/{pid}/stat"));
                        loop {
                            if let Ok(stat) = fs::read_to_string(&stat_path)
                                && let Some(after) = stat.rsplit_once(')').map(|(_, r)| r)
                                && after.trim_start().starts_with('Z')
                            {
                                break;
                            }
                            assert!(
                                Instant::now() < deadline,
                                "timed out waiting for fake worker pid {pid} to become zombie"
                            );
                            std::thread::sleep(Duration::from_millis(1));
                        }
                        self.cancel.store(true, Ordering::Release);
                    }
                    self.inner.now_ns()
                }
                fn fork(&self) -> Box<dyn JobClock> {
                    Box::new(self.inner.clone())
                }
            }

            let pid_file = tmp.path().join("pre-seal-worker.pid");
            let pre_seal_cancel = Arc::new(AtomicBool::new(false));
            let clock = CancelBeforeSealClock {
                inner: MonotonicClock::new(),
                pid_file: pid_file.clone(),
                cancel: pre_seal_cancel.clone(),
                arm_on_poll_tick: Arc::new(std::sync::atomic::AtomicUsize::new(0)),
            };
            let dispatch = ExportDispatch::new();
            let base_resolver = make_export_resolver(&dispatch);
            let cfg = HostBackendConfig {
                cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
                ..HostBackendConfig::default()
            };
            let backend = HostBackend::new(clock.fork(), cfg, base_resolver).unwrap();
            let mut layer = JobLayer::new(backend, clock);
            let session = layer.open_session().unwrap();

            let pre_seal_worker = tc_root.join("worker-pre-seal");
            let payload_sh = minimal_valid_export_sh("Demo");
            write_exec_script(
                &pre_seal_worker,
                &format!(
                    "#!/bin/sh\n\
                     set -eu\n\
                     hdir=\"\"\n\
                     ofile=\"\"\n\
                     while [ \"$#\" -gt 0 ]; do\n\
                       case \"$1\" in\n\
                         --handoff-dir) hdir=\"$2\"; shift 2 ;;\n\
                         --output-file) ofile=\"$2\"; shift 2 ;;\n\
                         *) shift ;;\n\
                       esac\n\
                     done\n\
                     (\n\
                       {payload_sh}\n\
                     ) > \"$hdir/$ofile\"\n\
                     sz=$(wc -c < \"$hdir/$ofile\" | tr -d ' ')\n\
                     printf 'final ok export=%s size=%s\\n' \"$ofile\" \"$sz\" > \"$KRINO_REPORT_FILE\"\n\
                     printf '%s\\n' \"$$\" > \"{}.tmp\"\n\
                     mv \"{}.tmp\" \"{}\"\n\
                     exit 0\n",
                    pid_file.display(),
                    pid_file.display(),
                    pid_file.display()
                ),
            );
            let tc = ToolchainPaths {
                root: tc_root.clone(),
                lean: ok_lean.clone(),
                leanexport: ok_exp.clone(),
                expected_lean_sha256: sha256(&fs::read(&ok_lean).unwrap()),
                expected_leanexport_sha256: sha256(&fs::read(&ok_exp).unwrap()),
            };
            let out_dir = tmp.path().join("out-pre-seal-cancel");
            let err = export_and_seal(
                &mut layer,
                &dispatch,
                session,
                Versions::new(1, 1, 1),
                &tc,
                &ExportOptions {
                    budget: JobBudget::new(1, 500_000_000),
                    limits: ExportLimits::default(),
                    worker_bin: pre_seal_worker,
                },
                &ExportRequest {
                    module_name: "DemoMod",
                    source: src,
                    targets: &["Demo"],
                    output_dir: &out_dir,
                    statement_mode: StatementSideMode::ProofOnly,
                },
                &pre_seal_cancel,
            )
            .unwrap_err();
            assert!(
                matches!(
                    err,
                    ExportRunError::JobFailed {
                        side: ExportSide::Proof,
                        terminal: TerminalState::Cancelled(_),
                        ..
                    }
                ),
                "expected pre-seal Cancelled, got {err:?}"
            );
            assert!(
                !out_dir.exists(),
                "pre-seal cancellation must not create output_dir"
            );
        }
    }
}
