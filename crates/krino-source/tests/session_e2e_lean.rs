//! Pinned-toolchain Linux end-to-end tests for `HostSourceElabSession`,
//! `SourceElabSession`, `krino-source-worker`, `lakefile.lean` blocking (with
//! positive control), 6 cross-unit boundary cases, dual-evidence incremental
//! reuse, 3-tier cancellation and teardown, and `QuotaBackend` live slots.

#![forbid(unsafe_code)]

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn e2e_lakefile_positive_control_and_blocked_session() {
    #[cfg(not(target_os = "linux"))]
    panic!("linux only");
    #[cfg(target_os = "linux")]
    linux_e2e::test_lakefile_positive_control_and_blocked();
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn e2e_header_sentinel_imports_and_synthetic_diagnostic_attribution() {
    #[cfg(not(target_os = "linux"))]
    panic!("linux only");
    #[cfg(target_os = "linux")]
    linux_e2e::test_header_sentinel_imports_and_synthetic_attribution();
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn e2e_six_cross_unit_boundary_cases() {
    #[cfg(not(target_os = "linux"))]
    panic!("linux only");
    #[cfg(target_os = "linux")]
    linux_e2e::test_six_cross_unit_boundary_cases();
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn e2e_incremental_reuse_dual_evidence() {
    #[cfg(not(target_os = "linux"))]
    panic!("linux only");
    #[cfg(target_os = "linux")]
    linux_e2e::test_incremental_reuse_dual_evidence();
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn e2e_three_tier_cancellation_and_blob_cleanup() {
    #[cfg(not(target_os = "linux"))]
    panic!("linux only");
    #[cfg(target_os = "linux")]
    linux_e2e::test_three_tier_cancellation_and_blob_cleanup();
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn e2e_quota_backend_enforces_live_slot() {
    #[cfg(not(target_os = "linux"))]
    panic!("linux only");
    #[cfg(target_os = "linux")]
    linux_e2e::test_quota_backend_enforces_live_slot();
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn e2e_dense_notifications_coalesce_without_overflow() {
    #[cfg(not(target_os = "linux"))]
    panic!("linux only");
    #[cfg(target_os = "linux")]
    linux_e2e::test_dense_notifications_coalesce_without_overflow();
}

#[cfg(target_os = "linux")]
mod linux_e2e {
    use std::fmt::Write as _;
    use std::fs;
    use std::os::unix::fs::DirBuilderExt;
    use std::path::{Path, PathBuf};
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::thread;
    use std::time::{Duration, Instant};

    use krino_job::{
        CgroupPolicy, CompletedOutcome, CompletionKind, ElabRequestId, ElabRequestOutcome,
        ElabSessionConfig, ElabSessionNotice, HostBackend, HostBackendConfig, HostCommandSpec,
        HostMonotonicClock, JobBudget, JobClock, JobLayer, JobSpec, OutputLimits, QuotaBackend,
        QuotaConfig, RestartReason, RunRoleConfig, SnapshotDigest, StreamLimit, TeardownScope,
        TerminalState, Versions, WorkerRole, WorkerRoleConfig,
    };
    use krino_source::{
        AssembledModule, DiagnosticOwner, HostSourceElabSession, HostSourceSessionConfig,
        JsonValue, NormalizedSource, ProblemHeader, ProblemSnapshot, ProblemUnit,
        PublishDiagnosticsNotification, ServerNotification, SettledSourceResponse,
        SourceElabSession, SourceElabTransport, SyntheticAttribution, attribute_diagnostics,
        build_source_worker_command,
    };

    static SUBPROCESS_TEST_LOCK: Mutex<()> = Mutex::new(());
    static DIR_SEQ: AtomicU64 = AtomicU64::new(1);
    const STEP_TIMEOUT: Duration = Duration::from_secs(30);

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(label: &str) -> Self {
            let n = DIR_SEQ.fetch_add(1, Ordering::Relaxed);
            let p = std::env::temp_dir()
                .join(format!("krino-src-e2e-{label}-{}-{n}", std::process::id()));
            let mut b = fs::DirBuilder::new();
            b.mode(0o700);
            b.create(&p).expect("create temp dir");
            Self(p)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn file_uri(path: &Path) -> String {
        let mut out = String::from("file://");
        for b in path.as_os_str().as_encoded_bytes() {
            if b.is_ascii_alphanumeric() || matches!(b, b'/' | b'-' | b'_' | b'.' | b'~') {
                out.push(*b as char);
            } else {
                let _ = write!(out, "%{b:02X}");
            }
        }
        out
    }

    fn toolchain_lean_bin() -> PathBuf {
        let tc = PathBuf::from(
            std::env::var_os("KRINO_LEAN_TOOLCHAIN_DIR")
                .expect("KRINO_LEAN_TOOLCHAIN_DIR must be set"),
        );
        let lean = tc.join("bin").join("lean");
        assert!(lean.is_file(), "missing {}", lean.display());
        lean
    }

    fn worker_bin() -> PathBuf {
        PathBuf::from(env!("CARGO_BIN_EXE_krino-source-worker"))
    }

    fn make_problem_with_preamble(
        imports: &[&str],
        preamble: Option<&str>,
        units: &[(&str, &str)],
    ) -> ProblemSnapshot {
        let header = ProblemHeader::new(
            imports.iter().map(|s| (*s).to_owned()).collect(),
            vec![],
            preamble.map(str::as_bytes),
        )
        .expect("header");
        let units = units
            .iter()
            .map(|(id, src)| {
                ProblemUnit::new(
                    id,
                    None,
                    NormalizedSource::ingest_unit_bytes(src.as_bytes()).expect("unit src"),
                )
                .expect("unit")
            })
            .collect();
        ProblemSnapshot::from_parts(header, units).expect("problem snapshot")
    }

    fn make_problem(imports: &[&str], units: &[(&str, &str)]) -> ProblemSnapshot {
        make_problem_with_preamble(imports, None, units)
    }

    fn find_child_pids(parent_pid: u32) -> Vec<u32> {
        let mut children = Vec::new();
        let Ok(rd) = fs::read_dir("/proc") else {
            return children;
        };
        for entry in rd.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            if let Ok(pid) = name.parse::<u32>()
                && let Ok(stat) = fs::read_to_string(format!("/proc/{pid}/status"))
            {
                for line in stat.lines() {
                    if let Some(rest) = line.strip_prefix("PPid:")
                        && rest.trim().parse::<u32>().ok() == Some(parent_pid)
                    {
                        children.push(pid);
                    }
                }
            }
        }
        children
    }

    fn pid_exists(pid: u32) -> bool {
        Path::new(&format!("/proc/{pid}")).exists()
    }

    fn read_counter_lines(path: &Path) -> usize {
        fs::read_to_string(path)
            .map(|s| s.lines().count())
            .unwrap_or(0)
    }

    fn wait_for_settled(
        session: &mut HostSourceElabSession<HostMonotonicClock>,
        req_id: ElabRequestId,
        timeout: Duration,
    ) -> (SettledSourceResponse, Vec<ServerNotification>) {
        let deadline = Instant::now() + timeout;
        let mut notifs = Vec::new();
        while Instant::now() < deadline {
            session.poll().expect("poll");
            notifs.extend(session.drain_notifications());
            let mut matched = None;
            for settled in session.drain_settled() {
                if settled.request_id == req_id && matched.is_none() {
                    matched = Some(settled);
                } else {
                    panic!(
                        "unexpected settled response {} while waiting for single request {req_id}",
                        settled.request_id
                    );
                }
            }
            if let Some(settled) = matched {
                return (settled, notifs);
            }
            thread::sleep(Duration::from_millis(10));
        }
        panic!("timed out waiting for request {req_id} to settle");
    }

    fn wait_for_two_settled(
        session: &mut HostSourceElabSession<HostMonotonicClock>,
        req_a: ElabRequestId,
        req_b: ElabRequestId,
        timeout: Duration,
    ) -> (SettledSourceResponse, SettledSourceResponse, Instant) {
        let deadline = Instant::now() + timeout;
        let (mut got_a, mut got_b, mut b_settled_at) = (None, None, None);
        while Instant::now() < deadline {
            session.poll().expect("poll");
            let _ = session.drain_notifications();
            for settled in session.drain_settled() {
                if settled.request_id == req_a && got_a.is_none() {
                    got_a = Some(settled);
                } else if settled.request_id == req_b && got_b.is_none() {
                    b_settled_at = Some(Instant::now());
                    got_b = Some(settled);
                } else {
                    panic!(
                        "unexpected settled response {} while waiting for ({req_a}, {req_b})",
                        settled.request_id
                    );
                }
            }
            match (got_a, got_b, b_settled_at) {
                (Some(a), Some(b), Some(t_b)) => return (a, b, t_b),
                (a, b, t) => {
                    got_a = a;
                    got_b = b;
                    b_settled_at = t;
                }
            }
            thread::sleep(Duration::from_millis(10));
        }
        panic!(
            "timed out waiting for ({req_a}, {req_b}) to settle (got_a={}, got_b={})",
            got_a.is_some(),
            got_b.is_some()
        );
    }

    fn wait_for_non_empty_progress(
        session: &mut HostSourceElabSession<HostMonotonicClock>,
        version: i64,
        timeout: Duration,
    ) -> Vec<ServerNotification> {
        let deadline = Instant::now() + timeout;
        let mut notifs = Vec::new();
        while Instant::now() < deadline {
            session.poll().expect("poll");
            let batch = session.drain_notifications();
            let saw = batch.iter().any(|n| match n {
                ServerNotification::Progress(p) => {
                    p.version == Some(version) && !p.processing.is_empty()
                }
                _ => false,
            });
            notifs.extend(batch);
            if saw {
                return notifs;
            }
            thread::sleep(Duration::from_millis(5));
        }
        panic!("timed out waiting for non-empty fileProgress on version {version}");
    }

    fn latest_diags_for_version(
        notifs: &[ServerNotification],
        version: i64,
    ) -> Option<PublishDiagnosticsNotification> {
        notifs.iter().rev().find_map(|n| match n {
            ServerNotification::Diagnostics(d) if d.version == Some(version) => Some(d.clone()),
            _ => None,
        })
    }

    fn assert_clean_diagnostics(notifs: &[ServerNotification], version: i64, label: &str) {
        let d = latest_diags_for_version(notifs, version).unwrap_or_else(|| {
            panic!("{label}: expected publishDiagnostics notification for v{version}, got none")
        });
        assert!(
            d.diagnostics
                .iter()
                .all(|diag| diag.is_silent == Some(true) && diag.severity == Some(3)),
            "{label}: expected only silent info diagnostics for v{version}, got: {:?}",
            d.diagnostics
        );
    }

    fn assert_completed_no_error(resp: &SettledSourceResponse, label: &str) -> u32 {
        let pid = match resp.outcome {
            ElabRequestOutcome::Completed {
                worker_pid: Some(p),
                ..
            } => p,
            ref other => panic!("{label}: expected Completed with worker_pid, got: {other:?}"),
        };
        let body = resp
            .body
            .as_ref()
            .unwrap_or_else(|| panic!("{label}: missing response body"));
        assert_eq!(
            body.get("error"),
            Some(&JsonValue::Null),
            "{label}: expected null JSON-RPC error in response body, got: {body:?}"
        );
        assert!(
            resp.is_completed_ok(),
            "{label}: expected is_completed_ok() == true"
        );
        pid
    }

    fn wait_for_marker_file(
        session: &mut HostSourceElabSession<HostMonotonicClock>,
        path: &Path,
        timeout: Duration,
    ) {
        let deadline = Instant::now() + timeout;
        while Instant::now() < deadline {
            session.poll().expect("poll");
            let _ = session.drain_notifications();
            if path.exists() {
                return;
            }
            thread::sleep(Duration::from_millis(10));
        }
        panic!("timed out waiting for marker file {}", path.display());
    }

    fn earliest_progress_byte(
        assembled: &AssembledModule,
        notifs: &[ServerNotification],
        version: i64,
    ) -> Option<usize> {
        let mut earliest: Option<usize> = None;
        for n in notifs {
            if let ServerNotification::Progress(p) = n
                && p.version == Some(version)
            {
                for item in &p.processing {
                    let r = assembled
                        .index()
                        .source()
                        .lsp_range_to_utf8_lenient(item.range);
                    earliest = Some(match earliest {
                        Some(cur) => cur.min(r.value.start()),
                        None => r.value.start(),
                    });
                }
            }
        }
        earliest
    }

    fn default_cfg(work: &Path, doc_path: &Path, block_lake: bool) -> HostSourceSessionConfig {
        let mut cfg = HostSourceSessionConfig::new(
            toolchain_lean_bin(),
            worker_bin(),
            work.to_path_buf(),
            file_uri(doc_path),
            JobBudget::new(2, 1_000_000_000),
        );
        cfg.root_uri = file_uri(work);
        cfg.request_cancel_grace_ns = 15_000_000_000;
        cfg.block_lake = block_lake;
        cfg
    }

    pub fn test_lakefile_positive_control_and_blocked() {
        let _guard = SUBPROCESS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let work = TempDir::new("lake");
        let sentinel = work.0.join("lake_ran.sentinel");
        let sent_esc = sentinel
            .to_string_lossy()
            .replace('\\', "\\\\")
            .replace('"', "\\\"");
        let lakefile = format!(
            "import Lake\nopen Lake DSL\nopen Lean Elab Command in\nrun_cmd do\n  IO.FS.writeFile (System.FilePath.mk \"{sent_esc}\") \"ran\\n\"\npackage krino_test_pkg\n"
        );
        fs::write(work.0.join("lakefile.lean"), lakefile).unwrap();
        let doc_path = work.0.join("Problem.lean");
        let prob = make_problem(&["Init"], &[("u1", "theorem ok : True := trivial\n")]);

        // 1. Positive control: block_lake = false (dependencyBuildMode = "never" is STILL sent).
        {
            let mut sess = HostSourceElabSession::start(
                default_cfg(&work.0, &doc_path, false),
                HostMonotonicClock::new(),
            )
            .expect("start positive control");
            let sub = sess.apply_source_edit(&prob).expect("edit");
            let (resp, _) = wait_for_settled(&mut sess, sub.request_id, STEP_TIMEOUT);
            let _ = assert_completed_no_error(&resp, "lake positive control");
            let report = sess.close();
            assert!(
                report.cleanup_errors.is_empty(),
                "positive control cleanup errors: {:?}",
                report.cleanup_errors
            );
            assert!(
                sentinel.exists(),
                "positive control failed: same-dir lakefile.lean did NOT run when block_lake=false"
            );
        }

        // 2. Production mode: block_lake = true -> sentinel MUST NOT exist, cgroup teardown confirmed.
        let _ = fs::remove_file(&sentinel);
        let mut sess = HostSourceElabSession::start(
            default_cfg(&work.0, &doc_path, true),
            HostMonotonicClock::new(),
        )
        .expect("start blocked session");
        let sub = sess.apply_source_edit(&prob).expect("edit");
        let (resp, _) = wait_for_settled(&mut sess, sub.request_id, STEP_TIMEOUT);
        let worker_pid = assert_completed_no_error(&resp, "lake blocked session");
        let lean_pid = resp
            .body
            .as_ref()
            .and_then(|b| b.get("lean_pid"))
            .and_then(JsonValue::as_u64)
            .expect("lean_pid") as u32;
        let child_pids = find_child_pids(lean_pid);
        assert!(
            !child_pids.is_empty(),
            "expected lean --worker child PID under lean --server"
        );
        assert!(
            !sentinel.exists(),
            "lakefile.lean executed despite block_lake=true"
        );
        let report = sess.close();
        assert!(
            report.cleanup_errors.is_empty(),
            "blocked session cleanup errors: {:?}",
            report.cleanup_errors
        );
        assert_eq!(report.job_records.len(), 1);
        assert_eq!(
            report.job_records[0].teardown_scope,
            TeardownScope::ProcessTreeConfirmed
        );
        assert!(!pid_exists(worker_pid), "worker_pid still alive");
        assert!(!pid_exists(lean_pid), "lean_pid still alive");
        for cp in child_pids {
            assert!(!pid_exists(cp), "lean --worker child {cp} still alive");
        }
    }

    pub fn test_header_sentinel_imports_and_synthetic_attribution() {
        let _guard = SUBPROCESS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let work = TempDir::new("hdr-attr");
        let doc_path = work.0.join("Problem.lean");
        let mut sess = HostSourceElabSession::start(
            default_cfg(&work.0, &doc_path, true),
            HostMonotonicClock::new(),
        )
        .expect("start");

        let p1 = make_problem(
            &["Init"],
            &[("u1", "  theorem indented_u1 : True := trivial\n")],
        );
        let sub1 = sess.apply_source_edit(&p1).unwrap();
        let (r1, n1) = wait_for_settled(&mut sess, sub1.request_id, STEP_TIMEOUT);
        let _ = assert_completed_no_error(&r1, "indented u1");
        assert_clean_diagnostics(&n1, 1, "indented u1");

        let p2 = make_problem(
            &["Init"],
            &[("u1", "import Init\ntheorem x : True := trivial\n")],
        );
        let sub2 = sess.apply_source_edit(&p2).unwrap();
        let (r2, n2) = wait_for_settled(&mut sess, sub2.request_id, STEP_TIMEOUT);
        let _ = assert_completed_no_error(&r2, "u1 import");
        let d2 = latest_diags_for_version(&n2, 2).expect("v2 diags");
        let batch2 = attribute_diagnostics(&sub2.assembled, &d2).expect("attribute v2");
        assert!(
            batch2.diagnostics.iter().any(|ad| {
                ad.raw.severity == Some(1)
                    && ad.raw.message.contains("invalid 'import'")
                    && matches!(
                        &ad.owner,
                        DiagnosticOwner::Unit { range, .. } if range.unit.as_str() == "u1"
                    )
            }),
            "expected invalid 'import' error attributed to u1, got: {:?}",
            batch2.diagnostics
        );

        let p3 = make_problem(
            &["Init"],
            &[
                ("u1", "theorem a : True := trivial\n"),
                ("u2", "import Init\ntheorem b : True := trivial\n"),
            ],
        );
        let sub3 = sess.apply_source_edit(&p3).unwrap();
        let (r3, n3) = wait_for_settled(&mut sess, sub3.request_id, STEP_TIMEOUT);
        let _ = assert_completed_no_error(&r3, "u2 import");
        let d3 = latest_diags_for_version(&n3, 3).expect("v3 diags");
        let batch3 = attribute_diagnostics(&sub3.assembled, &d3).expect("attribute v3");
        assert!(
            batch3.diagnostics.iter().any(|ad| {
                ad.raw.severity == Some(1)
                    && ad.raw.message.contains("invalid 'import'")
                    && matches!(
                        &ad.owner,
                        DiagnosticOwner::Unit { range, .. } if range.unit.as_str() == "u2"
                    )
            }),
            "expected invalid 'import' error attributed to u2, got: {:?}",
            batch3.diagnostics
        );

        // 4a. Incomplete declaration `:=` WITHOUT trailing newline -> Lean reports `unexpected
        //     token 'section'` spanning only synthetic separator bytes -> AttachedToPrecedingUnitEnd
        //     at u1's exact EOF byte offset.
        let u1_incomplete_no_nl = "theorem foo : True :=";
        let p4a = make_problem(
            &["Init"],
            &[
                ("u1", u1_incomplete_no_nl),
                ("u2", "theorem bar : True := trivial\n"),
            ],
        );
        let sub4a = sess.apply_source_edit(&p4a).unwrap();
        let (r4a, n4a) = wait_for_settled(&mut sess, sub4a.request_id, STEP_TIMEOUT);
        let _ = assert_completed_no_error(&r4a, "incomplete no nl");
        let d4a = latest_diags_for_version(&n4a, 4).expect("v4a diags");
        let batch4a = attribute_diagnostics(&sub4a.assembled, &d4a).expect("attribute v4a");
        assert!(
            batch4a.diagnostics.iter().any(|ad| matches!(
                &ad.owner,
                DiagnosticOwner::Unit {
                    range,
                    attribution: SyntheticAttribution::AttachedToPrecedingUnitEnd
                } if range.unit.as_str() == "u1"
                    && range.range.start() == u1_incomplete_no_nl.len()
                    && range.range.end() == u1_incomplete_no_nl.len()
            )),
            "expected incomplete `:=` (no trailing newline) attached to u1 EOF, got: {:?}",
            batch4a.diagnostics
        );

        // 4b. Incomplete declaration `:=` WITH trailing newline -> Lean's error range starts at
        //     u1's trailing newline and extends into `section _krino_sep` -> ExtendsIntoSeparator
        //     attributed to u1 (NOT CrossBoundary).
        let p4b = make_problem(
            &["Init"],
            &[
                ("u1", "theorem foo : True :=\n"),
                ("u2", "theorem bar : True := trivial\n"),
            ],
        );
        let sub4b = sess.apply_source_edit(&p4b).unwrap();
        let (r4b, n4b) = wait_for_settled(&mut sess, sub4b.request_id, STEP_TIMEOUT);
        let _ = assert_completed_no_error(&r4b, "incomplete with nl");
        let d4b = latest_diags_for_version(&n4b, 5).expect("v4b diags");
        let batch4b = attribute_diagnostics(&sub4b.assembled, &d4b).expect("attribute v4b");
        assert!(
            batch4b.diagnostics.iter().any(|ad| matches!(
                &ad.owner,
                DiagnosticOwner::Unit {
                    range,
                    attribution: SyntheticAttribution::ExtendsIntoSeparator
                } if range.unit.as_str() == "u1"
            )),
            "expected incomplete `:=\\n` attributed to u1 with ExtendsIntoSeparator, got: {:?}",
            batch4b.diagnostics
        );

        // 4c. Incomplete tactic block `:= by\n` -> Lean produces an elaboration error
        //     (`unsolved goals`) strictly inside u1 -> SyntheticAttribution::Exact.
        let p4c = make_problem(
            &["Init"],
            &[
                ("u1", "theorem foo : True := by\n"),
                ("u2", "theorem bar : True := trivial\n"),
            ],
        );
        let sub4c = sess.apply_source_edit(&p4c).unwrap();
        let (r4c, n4c) = wait_for_settled(&mut sess, sub4c.request_id, STEP_TIMEOUT);
        let _ = assert_completed_no_error(&r4c, "incomplete by");
        let d4c = latest_diags_for_version(&n4c, 6).expect("v4c diags");
        let batch4c = attribute_diagnostics(&sub4c.assembled, &d4c).expect("attribute v4c");
        assert!(
            batch4c.diagnostics.iter().any(|ad| matches!(
                &ad.owner,
                DiagnosticOwner::Unit {
                    range,
                    attribution: SyntheticAttribution::Exact
                } if range.unit.as_str() == "u1"
            )),
            "expected `:= by\\n` unsolved-goals error strictly inside u1 (Exact), got: {:?}",
            batch4c.diagnostics
        );

        // 5. `preamble` attempting to smuggle `import Lean` when `[header].options` is empty
        //    MUST be rejected by Lean because `HEADER_PREAMBLE_SENTINEL` closes the module header,
        //    and the error attributes to `DiagnosticOwner::Header`.
        let p5 = make_problem_with_preamble(
            &["Init"],
            Some("import Lean\n"),
            &[("u1", "theorem ok : True := trivial\n")],
        );
        let sub5 = sess.apply_source_edit(&p5).unwrap();
        let (r5, n5) = wait_for_settled(&mut sess, sub5.request_id, STEP_TIMEOUT);
        let _ = assert_completed_no_error(&r5, "preamble import");
        let d5 = latest_diags_for_version(&n5, 7).expect("v5 diags");
        let batch5 = attribute_diagnostics(&sub5.assembled, &d5).expect("attribute v5");
        assert!(
            batch5.diagnostics.iter().any(|ad| {
                ad.raw.severity == Some(1)
                    && ad.raw.message.contains("invalid 'import'")
                    && matches!(ad.owner, DiagnosticOwner::Header { .. })
            }),
            "expected preamble import smuggling error attributed to Header, got: {:?}",
            batch5.diagnostics
        );

        let report = sess.close();
        assert!(
            report.cleanup_errors.is_empty(),
            "{:?}",
            report.cleanup_errors
        );
    }

    pub fn test_six_cross_unit_boundary_cases() {
        let _guard = SUBPROCESS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let work = TempDir::new("cross-unit");
        let doc_path = work.0.join("Problem.lean");
        let mut sess = HostSourceElabSession::start(
            default_cfg(&work.0, &doc_path, true),
            HostMonotonicClock::new(),
        )
        .expect("start");

        let p1 = make_problem(
            &["Init"],
            &[
                ("u1", "theorem c1a : True := trivial"),
                ("u2", "theorem c1b : True := trivial\n"),
            ],
        );
        let s1 = sess.apply_source_edit(&p1).unwrap();
        let (r1, n1) = wait_for_settled(&mut sess, s1.request_id, STEP_TIMEOUT);
        let _ = assert_completed_no_error(&r1, "cross-unit 1");
        assert_clean_diagnostics(&n1, 1, "cross-unit 1");

        let p2 = make_problem(
            &["Init"],
            &[
                ("u1", "theorem c2a : True := trivial -- trailing"),
                ("u2", "theorem c2b : True := trivial\n"),
            ],
        );
        let s2 = sess.apply_source_edit(&p2).unwrap();
        let (r2, n2) = wait_for_settled(&mut sess, s2.request_id, STEP_TIMEOUT);
        let _ = assert_completed_no_error(&r2, "cross-unit 2");
        assert_clean_diagnostics(&n2, 2, "cross-unit 2");

        // 3. Unclosed block comment `/-` swallows separator and u2; Lean reports `unterminated
        //    comment` at EOF, which attributes to final unit `u2` while `u2`'s deliberate error
        //    is never elaborated.
        let p3 = make_problem(
            &["Init"],
            &[
                ("u1", "theorem c3a : True := trivial\n/- unclosed block"),
                ("u2", "theorem unreachable_comment : False := trivial\n"),
            ],
        );
        let s3 = sess.apply_source_edit(&p3).unwrap();
        let (r3, n3) = wait_for_settled(&mut sess, s3.request_id, STEP_TIMEOUT);
        let _ = assert_completed_no_error(&r3, "cross-unit 3");
        let d3 = latest_diags_for_version(&n3, 3).expect("case unclosed_comment expected diags");
        let b3 = attribute_diagnostics(&s3.assembled, &d3).expect("attr unclosed_comment");
        let b3_errors: Vec<_> = b3
            .diagnostics
            .iter()
            .filter(|ad| ad.raw.severity == Some(1))
            .collect();
        assert_eq!(
            b3_errors.len(),
            1,
            "expected exactly one error diagnostic (unterminated comment, with swallowed u2 unelaborated), got: {:?}",
            b3.diagnostics
        );
        assert!(
            b3_errors[0].raw.message.contains("unterminated comment")
                && matches!(
                    &b3_errors[0].owner,
                    DiagnosticOwner::Unit { range, .. } if range.unit.as_str() == "u2"
                ),
            "expected sole error to be unclosed /- attributed to final unit u2, got: {:?}",
            b3.diagnostics
        );

        // 4a. Unclosed string literal with NO later `"` in subsequent units: Lean reports
        //     `unterminated string literal` at the opening quote in `u1` without consuming past
        //     the command, so column-0 recovery lands on `section _krino_sep` and `u2` elaborates
        //     and reports its own `Type mismatch`.
        let p4 = make_problem(
            &["Init"],
            &[
                ("u1", "def c4a : String := \"unclosed"),
                ("u2", "theorem unreachable_string : False := trivial\n"),
            ],
        );
        let s4 = sess.apply_source_edit(&p4).unwrap();
        let (r4, n4) = wait_for_settled(&mut sess, s4.request_id, STEP_TIMEOUT);
        let _ = assert_completed_no_error(&r4, "cross-unit 4a");
        let d4 = latest_diags_for_version(&n4, s4.source_version as i64)
            .expect("case unclosed_string expected diags");
        let b4 = attribute_diagnostics(&s4.assembled, &d4).expect("attr unclosed_string");
        assert!(
            b4.diagnostics.iter().any(|ad| {
                ad.raw.severity == Some(1)
                    && ad.raw.message.contains("unterminated string")
                    && matches!(
                        &ad.owner,
                        DiagnosticOwner::Unit {
                            range,
                            attribution: SyntheticAttribution::Exact
                        } if range.unit.as_str() == "u1"
                    )
            }),
            "expected unclosed string diagnostic attributed to u1, got: {:?}",
            b4.diagnostics
        );
        assert!(
            b4.diagnostics.iter().any(|ad| {
                ad.raw.severity == Some(1)
                    && ad.raw.message.contains("Type mismatch")
                    && matches!(
                        &ad.owner,
                        DiagnosticOwner::Unit {
                            range,
                            attribution: SyntheticAttribution::Exact
                        } if range.unit.as_str() == "u2"
                    )
            }),
            "expected u2 to recover at separator and report its own Type mismatch, got: {:?}",
            b4.diagnostics
        );

        // 4b. Unclosed string literal WITH a later `"` in `u2`: the string closes inside `u2`,
        //     swallowing `section _krino_sep` and `u2`'s deliberate error with zero non-silent
        //     diagnostics (showing that absence of errors does not prove a unit elaborated).
        //     Rename `c4a` -> `c4b` so Lean re-parses `u1` instead of reusing v4's broken
        //     snapshot under its two-command incremental reuse rule.
        let p4b = make_problem(
            &["Init"],
            &[
                ("u1", "def c4b : String := \"unclosed"),
                ("u2", "theorem hidden : False := trivial -- \"\n"),
            ],
        );
        let s4b = sess.apply_source_edit(&p4b).unwrap();
        let (r4b, n4b) = wait_for_settled(&mut sess, s4b.request_id, STEP_TIMEOUT);
        let _ = assert_completed_no_error(&r4b, "cross-unit 4b");
        assert_clean_diagnostics(&n4b, s4b.source_version as i64, "cross-unit 4b");
        let d4b = latest_diags_for_version(&n4b, s4b.source_version as i64)
            .expect("case unclosed_string_closed expected diags");
        assert!(
            !d4b.diagnostics
                .iter()
                .any(|d| d.message.contains("Type mismatch")),
            "swallowed u2 must not report Type mismatch, got: {:?}",
            d4b.diagnostics
        );

        // 5. Unclosed `section` and `namespace`: Lean 4 allows open scopes at EOI (`elabEoi`),
        //    and `section _krino_sep / end _krino_sep` closes only itself, so both signature-used
        //    section `variable` and `namespace` propagate into `u2` with zero non-silent
        //    diagnostics.
        let p5 = make_problem(
            &["Init"],
            &[
                (
                    "u1",
                    "section UnclosedSec\nvariable (n_leak : Nat)\nnamespace UnclosedNs\ndef c5a := 1\n",
                ),
                (
                    "u2",
                    "theorem after_u1 : n_leak = n_leak := rfl\nexample : (1 : Nat) = 1 := _root_.UnclosedNs.after_u1 1\n",
                ),
            ],
        );
        let s5 = sess.apply_source_edit(&p5).unwrap();
        let (r5, n5) = wait_for_settled(&mut sess, s5.request_id, STEP_TIMEOUT);
        let _ = assert_completed_no_error(&r5, "cross-unit 5");
        assert_clean_diagnostics(&n5, s5.source_version as i64, "cross-unit 5");

        // 6. `#exit` in `u1` emits a severity-2 warning attributed to `u1` and halts elaboration
        //    as a terminal command so `u2`'s deliberate error is never elaborated.
        let p6 = make_problem(
            &["Init"],
            &[
                ("u1", "theorem c6a : True := trivial\n#exit\n"),
                ("u2", "theorem unreachable_exit : False := trivial\n"),
            ],
        );
        let s6 = sess.apply_source_edit(&p6).unwrap();
        let (r6, n6) = wait_for_settled(&mut sess, s6.request_id, STEP_TIMEOUT);
        let _ = assert_completed_no_error(&r6, "cross-unit 6");
        let d6 = latest_diags_for_version(&n6, s6.source_version as i64)
            .expect("case hash_exit expected diags");
        let b6 = attribute_diagnostics(&s6.assembled, &d6).expect("attr hash_exit");
        assert!(
            b6.diagnostics.iter().any(|ad| {
                ad.raw.severity == Some(2)
                    && ad.raw.message.contains("exit")
                    && matches!(
                        &ad.owner,
                        DiagnosticOwner::Unit { range, .. } if range.unit.as_str() == "u1"
                    )
            }),
            "expected #exit warning attributed to u1, got: {:?}",
            b6.diagnostics
        );
        assert!(
            !b6.diagnostics.iter().any(|ad| matches!(
                &ad.owner,
                DiagnosticOwner::Unit { range, .. } if range.unit.as_str() == "u2"
            )),
            "truncated u2 should have no diagnostics, got: {:?}",
            b6.diagnostics
        );

        let p_rec = make_problem(&["Init"], &[("u1", "theorem rec : True := trivial\n")]);
        let s_rec = sess.apply_source_edit(&p_rec).unwrap();
        let (r_rec, n_rec) = wait_for_settled(&mut sess, s_rec.request_id, STEP_TIMEOUT);
        let _ = assert_completed_no_error(&r_rec, "cross-unit recovery");
        assert_clean_diagnostics(&n_rec, s_rec.source_version as i64, "cross-unit recovery");

        let report = sess.close();
        assert!(
            report.cleanup_errors.is_empty(),
            "{:?}",
            report.cleanup_errors
        );
    }

    pub fn test_incremental_reuse_dual_evidence() {
        let _guard = SUBPROCESS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let work = TempDir::new("incremental-reuse");
        let doc_path = work.0.join("Problem.lean");
        let counter_path = work.0.join("u1_counter.txt");
        let counter_esc = counter_path
            .to_string_lossy()
            .replace('\\', "\\\\")
            .replace('"', "\\\"");
        let u1_counted = format!(
            "open Lean Elab Command in\nrun_cmd do\n  let p := System.FilePath.mk \"{counter_esc}\"\n  let prev ← if ← p.pathExists then IO.FS.readFile p else pure \"\"\n  IO.FS.writeFile p (prev ++ \"1\\n\")\ntheorem u1_ok : True := trivial\n"
        );

        let mut sess = HostSourceElabSession::start(
            default_cfg(&work.0, &doc_path, true),
            HostMonotonicClock::new(),
        )
        .expect("start");

        let p1 = make_problem(
            &["Lean"],
            &[
                ("u1", &u1_counted),
                ("u2", "theorem u2_ok : 1 + 1 = 2 := rfl\n"),
            ],
        );
        let s1 = sess.apply_source_edit(&p1).unwrap();
        let (r1, _) = wait_for_settled(&mut sess, s1.request_id, STEP_TIMEOUT);
        let pid1 = assert_completed_no_error(&r1, "inc v1");
        assert_eq!(read_counter_lines(&counter_path), 1);

        // v2: u2 body edit
        let p2 = make_problem(
            &["Lean"],
            &[
                ("u1", &u1_counted),
                ("u2", "theorem u2_ok : 2 + 2 = 4 := rfl\n"),
            ],
        );
        let s2 = sess.apply_source_edit(&p2).unwrap();
        let (r2, n2) = wait_for_settled(&mut sess, s2.request_id, STEP_TIMEOUT);
        assert_eq!(assert_completed_no_error(&r2, "inc v2"), pid1);
        assert_eq!(read_counter_lines(&counter_path), 1);
        let ep2 = earliest_progress_byte(&s2.assembled, &n2, 2).expect("progress v2");
        assert!(ep2 >= s2.assembled.unit_bounds()[1].unit_virtual_range.start());

        // v3: u2 first-token edit
        let p3 = make_problem(
            &["Lean"],
            &[("u1", &u1_counted), ("u2", "def u2_val : Nat := 42\n")],
        );
        let s3 = sess.apply_source_edit(&p3).unwrap();
        let (r3, n3) = wait_for_settled(&mut sess, s3.request_id, STEP_TIMEOUT);
        assert_eq!(assert_completed_no_error(&r3, "inc v3"), pid1);
        assert_eq!(read_counter_lines(&counter_path), 1);
        let ep3 = earliest_progress_byte(&s3.assembled, &n3, 3).expect("progress v3");
        assert!(ep3 >= s3.assembled.unit_bounds()[1].unit_virtual_range.start());

        // v4: u2 leading-whitespace edit
        let p4 = make_problem(
            &["Lean"],
            &[
                ("u1", &u1_counted),
                ("u2", "   \n  def u2_val : Nat := 42\n"),
            ],
        );
        let s4 = sess.apply_source_edit(&p4).unwrap();
        let (r4, n4) = wait_for_settled(&mut sess, s4.request_id, STEP_TIMEOUT);
        assert_eq!(assert_completed_no_error(&r4, "inc v4"), pid1);
        assert_eq!(read_counter_lines(&counter_path), 1);
        let ep4 = earliest_progress_byte(&s4.assembled, &n4, 4).expect("progress v4");
        assert!(ep4 >= s4.assembled.unit_bounds()[1].leading_ws_boundary_byte);
        assert!(ep4 > s4.assembled.unit_bounds()[0].unit_virtual_range.end());

        // v5/v6: 3-unit middle edit (u1 untouched, u3 re-elaborated)
        let p5a = make_problem(
            &["Lean"],
            &[
                ("u1", &u1_counted),
                ("u2", "def mid : Nat := 1\n"),
                ("u3", "theorem tail : mid = 1 := rfl\n"),
            ],
        );
        let s5a = sess.apply_source_edit(&p5a).unwrap();
        let (r5a, _) = wait_for_settled(&mut sess, s5a.request_id, STEP_TIMEOUT);
        assert_eq!(assert_completed_no_error(&r5a, "inc v5a"), pid1);
        assert_eq!(read_counter_lines(&counter_path), 1);

        let p5b = make_problem(
            &["Lean"],
            &[
                ("u1", &u1_counted),
                ("u2", "def mid : Nat := 2\n"),
                ("u3", "theorem tail : mid = 2 := rfl\n"),
            ],
        );
        let s5b = sess.apply_source_edit(&p5b).unwrap();
        let (r5b, n5b) = wait_for_settled(&mut sess, s5b.request_id, STEP_TIMEOUT);
        assert_eq!(assert_completed_no_error(&r5b, "inc v5b"), pid1);
        assert_eq!(read_counter_lines(&counter_path), 1);
        let ep5b = earliest_progress_byte(&s5b.assembled, &n5b, 6).expect("progress v6");
        assert!(ep5b >= s5b.assembled.unit_bounds()[1].unit_virtual_range.start());
        assert_clean_diagnostics(&n5b, 6, "inc v6");

        // v7: u1 leading-whitespace & first-token edit (header untouched, same worker_pid)
        let p7 = make_problem(
            &["Lean"],
            &[
                ("u1", "  theorem u1_renamed : True := trivial\n"),
                ("u2", "def mid : Nat := 2\n"),
            ],
        );
        let s7 = sess.apply_source_edit(&p7).unwrap();
        let (r7, n7) = wait_for_settled(&mut sess, s7.request_id, STEP_TIMEOUT);
        assert_eq!(assert_completed_no_error(&r7, "inc v7"), pid1);
        let ep7 = earliest_progress_byte(&s7.assembled, &n7, 7).expect("progress v7");
        assert!(ep7 >= s7.assembled.header_sentinel_end_line_start());

        let report = sess.close();
        assert!(
            report.cleanup_errors.is_empty(),
            "{:?}",
            report.cleanup_errors
        );
    }

    pub fn test_three_tier_cancellation_and_blob_cleanup() {
        let _guard = SUBPROCESS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let work = TempDir::new("cancel-tiers");
        let doc_path = work.0.join("Problem.lean");

        {
            let counter_path = work.0.join("slow_u1_counter.txt");
            let b1_started = work.0.join("b1_started.flag");
            let b1_gate = work.0.join("b1_gate.flag");
            let esc = |p: &Path| {
                p.to_string_lossy()
                    .replace('\\', "\\\\")
                    .replace('"', "\\\"")
            };
            let slow_u1 = format!(
                "open Lean Elab Command in\nrun_cmd do\n  IO.FS.writeFile (System.FilePath.mk \"{}\") \"1\\n\"\n  let gate := System.FilePath.mk \"{}\"\n  let mut i : Nat := 0\n  while i < 1200 do\n    if ← gate.pathExists then break\n    IO.sleep 50\n    i := i + 1\n  let p := System.FilePath.mk \"{}\"\n  let prev ← if ← p.pathExists then IO.FS.readFile p else pure \"\"\n  IO.FS.writeFile p (prev ++ \"1\\n\")\ntheorem s_u1 : True := trivial\n",
                esc(&b1_started),
                esc(&b1_gate),
                esc(&counter_path),
            );

            let mut sess = HostSourceElabSession::start(
                default_cfg(&work.0, &doc_path, true),
                HostMonotonicClock::new(),
            )
            .expect("start");

            let warm = make_problem(&["Lean"], &[("u1", "theorem w : True := trivial\n")]);
            let sw = sess.apply_source_edit(&warm).unwrap();
            let (rw, _) = wait_for_settled(&mut sess, sw.request_id, STEP_TIMEOUT);
            let pid1 = assert_completed_no_error(&rw, "cancel warm");

            // Tier A: user cancel of queued/responsive request -> Cancelled, same PID, no IncrementalStateLost.
            let p_a = make_problem(&["Lean"], &[("u1", "theorem ca : True := trivial\n")]);
            let sa = sess.apply_source_edit(&p_a).unwrap();
            sess.cancel_request(sa.request_id).unwrap();
            let (ra, _) = wait_for_settled(&mut sess, sa.request_id, STEP_TIMEOUT);
            assert_eq!(ra.outcome, ElabRequestOutcome::Cancelled);
            assert!(
                !sess
                    .drain_notices()
                    .iter()
                    .any(|n| matches!(n, ElabSessionNotice::IncrementalStateLost { .. })),
                "tier-A cancel triggered IncrementalStateLost"
            );

            // Tier B1 (causal gate, no wall-clock dependence): u1 blocks on b1_gate; once
            // b1_started exists we edit u2 -> sb1 settles Superseded BEFORE b1_gate is released,
            // then releasing b1_gate lets sb2 reuse u1's snapshot (counter == 1) on same PID.
            let pb1 = make_problem(
                &["Lean"],
                &[("u1", &slow_u1), ("u2", "theorem b1 : True := trivial\n")],
            );
            let sb1 = sess.apply_source_edit(&pb1).unwrap();
            wait_for_marker_file(&mut sess, &b1_started, STEP_TIMEOUT);
            let pb2 = make_problem(
                &["Lean"],
                &[("u1", &slow_u1), ("u2", "theorem b2 : 1 + 1 = 2 := rfl\n")],
            );
            let sb2 = sess.apply_source_edit(&pb2).unwrap();
            let (rb1, _) = wait_for_settled(&mut sess, sb1.request_id, STEP_TIMEOUT);
            assert_eq!(rb1.outcome, ElabRequestOutcome::Superseded);
            fs::write(&b1_gate, "go\n").unwrap();
            let (rb2, _) = wait_for_settled(&mut sess, sb2.request_id, STEP_TIMEOUT);
            assert_eq!(assert_completed_no_error(&rb2, "tier B1 v2"), pid1);
            assert!(
                !sess
                    .drain_notices()
                    .iter()
                    .any(|n| matches!(n, ElabSessionNotice::IncrementalStateLost { .. })),
                "superseded edit triggered IncrementalStateLost"
            );
            assert_eq!(read_counter_lines(&counter_path), 1);

            // Tier B2 (causal gate, no wall-clock dependence): v1 unit 2 blocks on b2_gate until
            // released; once b2_started exists we replace u2 with fast2 and verify BOTH ss1
            // (Superseded) and ss2 (Completed on pid1) settle strictly BEFORE b2_gate is created
            // (and before b2_done exists), then release b2_gate so the background task exits.
            let b2_started = work.0.join("b2_started.flag");
            let b2_gate = work.0.join("b2_gate.flag");
            let b2_done = work.0.join("b2_done.flag");
            let sleep_u2 = format!(
                "open Lean Elab Command in\nrun_cmd do\n  IO.FS.writeFile (System.FilePath.mk \"{}\") \"1\\n\"\n  let gate := System.FilePath.mk \"{}\"\n  let mut i : Nat := 0\n  while i < 1200 do\n    if ← gate.pathExists then break\n    IO.sleep 50\n    i := i + 1\n  IO.FS.writeFile (System.FilePath.mk \"{}\") \"1\\n\"\ntheorem slow2 : True := trivial\n",
                esc(&b2_started),
                esc(&b2_gate),
                esc(&b2_done),
            );
            let ps1 = make_problem(
                &["Lean"],
                &[
                    ("u1", "theorem base : True := trivial\n"),
                    ("u2", &sleep_u2),
                ],
            );
            let ss1 = sess.apply_source_edit(&ps1).unwrap();
            wait_for_marker_file(&mut sess, &b2_started, STEP_TIMEOUT);
            let ps2 = make_problem(
                &["Lean"],
                &[
                    ("u1", "theorem base : True := trivial\n"),
                    ("u2", "theorem fast2 : True := trivial\n"),
                ],
            );
            let ss2 = sess.apply_source_edit(&ps2).unwrap();
            let (rs1, rs2, _) =
                wait_for_two_settled(&mut sess, ss1.request_id, ss2.request_id, STEP_TIMEOUT);
            assert_eq!(rs1.outcome, ElabRequestOutcome::Superseded);
            assert_eq!(assert_completed_no_error(&rs2, "tier B2 v2"), pid1);
            assert!(
                !b2_done.exists(),
                "v2 must complete strictly before superseded v1's gated u2 is released"
            );
            fs::write(&b2_gate, "go\n").unwrap();

            // 8 consecutive edits verify immediate per-request blob cleanup.
            for i in 0..8u32 {
                let p = make_problem(
                    &["Lean"],
                    &[("u1", &format!("theorem seq_{i} : {i} = {i} := rfl\n"))],
                );
                let s = sess.apply_source_edit(&p).unwrap();
                let (r, _) = wait_for_settled(&mut sess, s.request_id, STEP_TIMEOUT);
                assert_eq!(assert_completed_no_error(&r, "seq edit"), pid1);
            }
            let (blob_files, blob_bytes) = sess.blob_usage().expect("blob_usage");
            assert!(blob_files <= 2 && blob_bytes < 4096);

            let report = sess.close();
            assert!(
                report.cleanup_errors.is_empty(),
                "{:?}",
                report.cleanup_errors
            );
        }

        // Tier C: Hung user cancel (IO.sleep 60000, grace = 300 ms) -> HungRequest + cgroup.kill + fresh incarnation.
        {
            let mut cfg = default_cfg(&work.0, &doc_path, true);
            cfg.request_cancel_grace_ns = 300_000_000;
            let mut sess =
                HostSourceElabSession::start(cfg, HostMonotonicClock::new()).expect("start hung");

            let p1 = make_problem(&["Lean"], &[("u1", "theorem pre_hang : True := trivial\n")]);
            let s1 = sess.apply_source_edit(&p1).unwrap();
            let (r1, _) = wait_for_settled(&mut sess, s1.request_id, STEP_TIMEOUT);
            let old_worker_pid = assert_completed_no_error(&r1, "tier C pre_hang");
            let old_lean_pid = r1
                .body
                .as_ref()
                .and_then(|b| b.get("lean_pid"))
                .and_then(JsonValue::as_u64)
                .unwrap() as u32;
            let old_children = find_child_pids(old_lean_pid);
            assert!(!old_children.is_empty(), "expected lean --worker child PID");

            let p2 = make_problem(
                &["Lean"],
                &[(
                    "u1",
                    "open Lean Elab Command in\nrun_cmd do\n  IO.sleep 60000\ntheorem never : True := trivial\n",
                )],
            );
            let s2 = sess.apply_source_edit(&p2).unwrap();
            let _ = wait_for_non_empty_progress(&mut sess, 2, STEP_TIMEOUT);
            sess.cancel_request(s2.request_id).unwrap();

            let mut saw_lost = false;
            let mut s2_outcome = None;
            let dl = Instant::now() + STEP_TIMEOUT;
            while Instant::now() < dl && !(saw_lost && sess.active_worker_job().is_some()) {
                sess.poll().expect("poll");
                for settled in sess.drain_settled() {
                    if settled.request_id == s2.request_id {
                        s2_outcome = Some(settled.outcome);
                    }
                }
                for n in sess.drain_notices() {
                    if matches!(
                        n,
                        ElabSessionNotice::IncrementalStateLost {
                            reason: RestartReason::HungRequest,
                            new_job: Some(_),
                            restart_count: 1,
                            ..
                        }
                    ) {
                        saw_lost = true;
                    }
                }
                thread::sleep(Duration::from_millis(10));
            }
            assert!(saw_lost, "expected IncrementalStateLost(HungRequest)");
            for settled in sess.drain_settled() {
                if settled.request_id == s2.request_id {
                    s2_outcome = Some(settled.outcome);
                }
            }
            assert_eq!(
                s2_outcome,
                Some(ElabRequestOutcome::Cancelled),
                "HungRequest restart must settle the user-cancelled hung request as Cancelled"
            );
            assert_eq!(sess.terminated_workers().len(), 1);
            let old_job = sess.terminated_workers()[0].0;
            let old_rec = sess.host_record(old_job).expect("old host record");
            assert_eq!(old_rec.teardown_scope, TeardownScope::ProcessTreeConfirmed);
            assert!(!pid_exists(old_worker_pid));
            assert!(!pid_exists(old_lean_pid));
            for cp in old_children {
                assert!(!pid_exists(cp));
            }

            let p3 = make_problem(
                &["Lean"],
                &[("u1", "theorem post_hang : True := trivial\n")],
            );
            let s3 = sess.apply_source_edit(&p3).unwrap();
            let (r3, _) = wait_for_settled(&mut sess, s3.request_id, STEP_TIMEOUT);
            let new_wp = assert_completed_no_error(&r3, "tier C post_hang");
            assert_ne!(new_wp, old_worker_pid);

            let report = sess.close();
            assert!(
                report.cleanup_errors.is_empty(),
                "{:?}",
                report.cleanup_errors
            );
        }
    }

    pub fn test_quota_backend_enforces_live_slot() {
        let _guard = SUBPROCESS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let work = TempDir::new("quota");
        let doc_path = work.0.join("Problem.lean");
        let cfg = default_cfg(&work.0, &doc_path, true);
        let clock = HostMonotonicClock::new();
        let transport = SourceElabTransport::new("krino-source-quota").expect("transport");
        let root = transport.root().to_path_buf();
        let cfg_clone = cfg.clone();

        let limits =
            OutputLimits::new(StreamLimit::new(64 * 1024), 256, 4096, 64, 4096, 50_000_000);
        let host_cfg = HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, limits);
        let backend = HostBackend::new(clock.fork(), host_cfg, move |req| match req.role.role() {
            WorkerRole::Compile => build_source_worker_command(&root, &cfg_clone, req),
            WorkerRole::Run => HostCommandSpec::new("/bin/true")
                .with_forward_budget_args(false)
                .with_parse_sideband_report(false),
            WorkerRole::Check => unreachable!(),
        })
        .expect("host backend");
        let mut layer = JobLayer::new(
            QuotaBackend::new(backend, QuotaConfig::new(1).expect("quota 1")),
            clock,
        );
        let user_sess = layer.open_session().expect("session");
        let elab_cfg = ElabSessionConfig::new(
            cfg.worker_budget,
            cfg.request_cancel_grace_ns,
            cfg.max_restarts,
            SnapshotDigest::zero(),
        );
        let mut sess = SourceElabSession::open(
            &mut layer,
            user_sess,
            cfg.document_uri.clone(),
            elab_cfg,
            transport,
        )
        .expect("open source session");

        // Warm up interactive Lean worker so it occupies the single live quota slot.
        let p1 = make_problem(&["Init"], &[("u1", "theorem q1 : True := trivial\n")]);
        let s1 = sess.apply_source_edit(&mut layer, &p1).unwrap();
        let dl = Instant::now() + STEP_TIMEOUT;
        let mut done1 = false;
        while Instant::now() < dl && !done1 {
            sess.poll(&mut layer).unwrap();
            if let Some(r) = sess
                .drain_settled()
                .into_iter()
                .find(|r| r.request_id == s1.request_id)
            {
                let _ = assert_completed_no_error(&r, "quota warm-up");
                done1 = true;
            } else {
                thread::sleep(Duration::from_millis(10));
            }
        }
        assert!(done1, "warm-up request timed out");
        assert_eq!(layer.backend().live_count(), 1);

        // Submit a normal Run job -> must stay queued with zero OS spawns while session is live.
        let aux_job = layer
            .submit_single(
                JobSpec::single(user_sess, Versions::new(1, 1, 1)),
                WorkerRoleConfig::Run(RunRoleConfig::new()),
                JobBudget::new(1, 500_000_000),
                SnapshotDigest::zero(),
            )
            .expect("submit aux job");
        sess.poll(&mut layer).unwrap();
        assert!(layer.backend().is_queued(aux_job));
        assert_eq!(layer.backend().inner().record(aux_job), None);

        // Closing the interactive session frees the single slot and aux_job runs to Succeeded.
        sess.close(&mut layer);
        let dl2 = Instant::now() + STEP_TIMEOUT;
        while Instant::now() < dl2 && !(sess.is_closed() && layer.terminal(aux_job).is_some()) {
            sess.poll(&mut layer).unwrap();
            if !(sess.is_closed() && layer.terminal(aux_job).is_some()) {
                let _ = layer.wait_one_event();
            }
        }
        assert!(sess.is_closed());
        assert_eq!(
            layer.terminal(aux_job),
            Some(TerminalState::Completed(CompletedOutcome::Succeeded(
                CompletionKind::Standard
            )))
        );
        assert_eq!(layer.backend().max_observed_live(), 1);
        assert!(layer.shutdown().is_empty());
        assert!(sess.cleanup_transport().is_empty());
    }

    pub fn test_dense_notifications_coalesce_without_overflow() {
        let _guard = SUBPROCESS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let work = TempDir::new("dense-notifs");
        let doc_path = work.0.join("Problem.lean");
        let mut sess = HostSourceElabSession::start(
            default_cfg(&work.0, &doc_path, true),
            HostMonotonicClock::new(),
        )
        .expect("start");

        // Build ~300 small declarations in a single unit with a deliberate type
        // error on the final theorem and poll slowly (every 200 ms) to exercise
        // sustained notification traffic against real `lean --server` without
        // emitting `Overflowed` (deterministic 64-file cap coalescing and flush
        // ordering are verified in `session_blobs.rs`).
        let mut src = String::with_capacity(16 * 1024);
        for i in 0..299u32 {
            let _ = writeln!(src, "theorem dense_{i} : {i} = {i} := rfl");
        }
        src.push_str("theorem dense_final_err : False := trivial\n");
        let prob = make_problem(&["Init"], &[("u1", &src)]);
        let sub = sess.apply_source_edit(&prob).expect("submit dense problem");

        let deadline = Instant::now() + Duration::from_secs(60);
        let mut notifs = Vec::new();
        let mut settled_resp = None;
        while Instant::now() < deadline {
            thread::sleep(Duration::from_millis(200));
            sess.poll().expect("poll");
            notifs.extend(sess.drain_notifications());
            if let Some(r) = sess
                .drain_settled()
                .into_iter()
                .find(|r| r.request_id == sub.request_id)
            {
                settled_resp = Some(r);
                break;
            }
        }
        let resp = settled_resp.expect("dense notifications request timed out");
        let _ = assert_completed_no_error(&resp, "dense notifications");

        assert!(
            !notifs
                .iter()
                .any(|n| matches!(n, ServerNotification::Overflowed { .. })),
            "unexpected ServerNotification::Overflowed under dense notifications: {notifs:?}"
        );

        let d1 = latest_diags_for_version(&notifs, 1).expect("expected v1 diagnostics");
        let batch = attribute_diagnostics(&sub.assembled, &d1).expect("attribute dense diags");
        assert!(
            batch.diagnostics.iter().any(|ad| {
                ad.raw.severity == Some(1)
                    && ad.raw.message.contains("Type mismatch")
                    && matches!(
                        &ad.owner,
                        DiagnosticOwner::Unit { range, .. } if range.unit.as_str() == "u1"
                    )
            }),
            "expected final theorem error in u1 diagnostics, got: {:?}",
            batch.diagnostics
        );

        let report = sess.close();
        assert!(
            report.cleanup_errors.is_empty(),
            "{:?}",
            report.cleanup_errors
        );
    }
}
