//! Pinned-toolchain Linux end-to-end tests for Layer-2 version filtering under
//! rapid consecutive edits and per-unit elaboration progress across normal
//! completion, missing imports, `#exit` / unclosed-string / unclosed-comment
//! cross-unit boundaries, hung-request teardown, and live `lean --worker` crash
//! and edit recovery.

#![forbid(unsafe_code)]

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn e2e_live_layer2_version_filter_and_rapid_edits() {
    #[cfg(not(target_os = "linux"))]
    panic!("linux only");
    #[cfg(target_os = "linux")]
    linux_e2e::test_live_layer2_version_filter_and_rapid_edits();
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn e2e_live_progress_truncation_header_fatal_and_crash() {
    #[cfg(not(target_os = "linux"))]
    panic!("linux only");
    #[cfg(target_os = "linux")]
    linux_e2e::test_live_progress_truncation_header_fatal_and_crash();
}

#[cfg(target_os = "linux")]
mod linux_e2e {
    use std::collections::BTreeMap;
    use std::fmt::Write as _;
    use std::fs;
    use std::os::unix::fs::DirBuilderExt;
    use std::path::{Path, PathBuf};
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::thread;
    use std::time::{Duration, Instant};

    use krino_job::{
        ElabRequestId, ElabRequestOutcome, ElabSessionNotice, HostMonotonicClock, JobBudget,
        RestartReason,
    };
    use krino_source::{
        ContextVersion, DepDigest, FilterDecision, HostSourceElabSession, HostSourceSessionConfig,
        JsonValue, NormalizedSource, ProblemHeader, ProblemProgressTracker, ProblemSnapshot,
        ProblemUnit, ServerNotification, SettledSourceResponse, SourceVersion, UnitElabState,
        UnitFailureReason, UnitId,
    };

    static SUBPROCESS_TEST_LOCK: Mutex<()> = Mutex::new(());
    static DIR_SEQ: AtomicU64 = AtomicU64::new(1);
    const STEP_TIMEOUT: Duration = Duration::from_secs(30);

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(label: &str) -> Self {
            let n = DIR_SEQ.fetch_add(1, Ordering::Relaxed);
            let p = std::env::temp_dir()
                .join(format!("krino-src-vp-{label}-{}-{n}", std::process::id()));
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

    fn unit_id(s: &str) -> UnitId {
        UnitId::new(s).expect("valid unit id")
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

    fn make_problem(imports: &[&str], units: &[(&str, &str)]) -> ProblemSnapshot {
        let header = ProblemHeader::new(
            imports.iter().map(|s| (*s).to_owned()).collect(),
            vec![],
            None,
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

    fn unit_sources(units: &[&str], ver: u64) -> BTreeMap<UnitId, SourceVersion> {
        units
            .iter()
            .map(|id| (unit_id(id), SourceVersion::new(ver)))
            .collect()
    }

    fn find_direct_children(parent_pid: u32) -> Vec<u32> {
        let mut children = Vec::new();
        let Ok(entries) = fs::read_dir("/proc") else {
            return children;
        };
        for entry in entries.flatten() {
            let name = entry.file_name();
            let Ok(pid) = name.to_string_lossy().parse::<u32>() else {
                continue;
            };
            let Ok(stat) = fs::read_to_string(entry.path().join("stat")) else {
                continue;
            };
            let Some(rparen) = stat.rfind(')') else {
                continue;
            };
            // After ") ", fields are: state (0), ppid (1), ...
            let mut rest = stat[rparen + 1..].split_whitespace();
            let _state = rest.next();
            if let Some(ppid_str) = rest.next()
                && ppid_str.parse::<u32>().ok() == Some(parent_pid)
            {
                children.push(pid);
            }
        }
        children
    }

    fn default_cfg(work: &Path, doc_path: &Path) -> HostSourceSessionConfig {
        let mut cfg = HostSourceSessionConfig::new(
            toolchain_lean_bin(),
            worker_bin(),
            work.to_path_buf(),
            file_uri(doc_path),
            JobBudget::new(2, 1_000_000_000),
        );
        cfg.root_uri = file_uri(work);
        cfg.request_cancel_grace_ns = 15_000_000_000;
        cfg.block_lake = true;
        cfg
    }

    fn wait_for_settled_with_log(
        session: &mut HostSourceElabSession<HostMonotonicClock>,
        req_id: ElabRequestId,
        tracker: &mut ProblemProgressTracker,
        received_log: &mut Vec<String>,
        timeout: Duration,
    ) -> SettledSourceResponse {
        let deadline = Instant::now() + timeout;
        let generation = tracker.filter().generation();
        while Instant::now() < deadline {
            session.poll().expect("poll");
            for notice in session.drain_notices() {
                received_log.push(format!("notice: {notice:?}"));
                if matches!(notice, ElabSessionNotice::StaleResponseDropped { .. }) {
                    tracker.filter_mut().record_transport_stale_drop();
                }
            }
            for notif in session.drain_notifications() {
                received_log.push(format!("notif: {notif:?}"));
                match &notif {
                    ServerNotification::Diagnostics(d) => {
                        let _ = tracker.on_diagnostics(d).expect("on_diagnostics");
                    }
                    ServerNotification::Progress(p) => {
                        let _ = tracker.on_file_progress(p).expect("on_file_progress");
                    }
                    ServerNotification::Overflowed {
                        method, version, ..
                    } => {
                        let _ = tracker
                            .on_output_overflow(method.clone(), *version)
                            .expect("on_output_overflow");
                    }
                }
            }
            for settled in session.drain_settled() {
                received_log.push(format!("settled: {settled:?}"));
                if let Some(lsp_ver) = settled
                    .body
                    .as_ref()
                    .and_then(|b| b.get("lsp_version"))
                    .and_then(JsonValue::as_i64)
                {
                    let _ = tracker
                        .on_wait_for_diagnostics_settled(&settled, lsp_ver, generation)
                        .expect("on_wait_for_diagnostics_settled");
                }
                if settled.request_id == req_id {
                    return settled;
                }
            }
            thread::sleep(Duration::from_millis(5));
        }
        panic!(
            "timed out waiting for request {req_id}; received messages:\n{}",
            received_log.join("\n")
        );
    }

    fn wait_for_two_settled_with_log(
        session: &mut HostSourceElabSession<HostMonotonicClock>,
        req_a: ElabRequestId,
        req_b: ElabRequestId,
        tracker: &mut ProblemProgressTracker,
        received_log: &mut Vec<String>,
        timeout: Duration,
    ) -> (SettledSourceResponse, SettledSourceResponse) {
        let deadline = Instant::now() + timeout;
        let generation = tracker.filter().generation();
        let mut resp_a = None;
        let mut resp_b = None;
        while Instant::now() < deadline && (resp_a.is_none() || resp_b.is_none()) {
            session.poll().expect("poll");
            for notice in session.drain_notices() {
                received_log.push(format!("notice: {notice:?}"));
                if matches!(notice, ElabSessionNotice::StaleResponseDropped { .. }) {
                    tracker.filter_mut().record_transport_stale_drop();
                }
            }
            for notif in session.drain_notifications() {
                received_log.push(format!("notif: {notif:?}"));
                match &notif {
                    ServerNotification::Diagnostics(d) => {
                        let _ = tracker.on_diagnostics(d).expect("on_diagnostics");
                    }
                    ServerNotification::Progress(p) => {
                        let _ = tracker.on_file_progress(p).expect("on_file_progress");
                    }
                    ServerNotification::Overflowed {
                        method, version, ..
                    } => {
                        let _ = tracker
                            .on_output_overflow(method.clone(), *version)
                            .expect("on_output_overflow");
                    }
                }
            }
            for settled in session.drain_settled() {
                received_log.push(format!("settled: {settled:?}"));
                if let Some(lsp_ver) = settled
                    .body
                    .as_ref()
                    .and_then(|b| b.get("lsp_version"))
                    .and_then(JsonValue::as_i64)
                {
                    let _ = tracker
                        .on_wait_for_diagnostics_settled(&settled, lsp_ver, generation)
                        .expect("on_wait_for_diagnostics_settled");
                }
                if settled.request_id == req_a {
                    resp_a = Some(settled);
                } else if settled.request_id == req_b {
                    resp_b = Some(settled);
                }
            }
            if resp_a.is_none() || resp_b.is_none() {
                thread::sleep(Duration::from_millis(5));
            }
        }
        match (resp_a, resp_b) {
            (Some(a), Some(b)) => (a, b),
            _ => panic!(
                "timed out waiting for requests {req_a} and {req_b}; received messages:\n{}",
                received_log.join("\n")
            ),
        }
    }

    fn wait_for_document_symbols_with_log(
        session: &mut HostSourceElabSession<HostMonotonicClock>,
        req_id: ElabRequestId,
        expected_lsp_ver: i64,
        tracker: &mut ProblemProgressTracker,
        received_log: &mut Vec<String>,
        timeout: Duration,
    ) -> SettledSourceResponse {
        let deadline = Instant::now() + timeout;
        let generation = tracker.filter().generation();
        while Instant::now() < deadline {
            session.poll().expect("poll");
            for notice in session.drain_notices() {
                received_log.push(format!("notice: {notice:?}"));
                if matches!(notice, ElabSessionNotice::StaleResponseDropped { .. }) {
                    tracker.filter_mut().record_transport_stale_drop();
                }
            }
            for notif in session.drain_notifications() {
                received_log.push(format!("notif: {notif:?}"));
                match &notif {
                    ServerNotification::Diagnostics(d) => {
                        let _ = tracker.on_diagnostics(d).expect("on_diagnostics");
                    }
                    ServerNotification::Progress(p) => {
                        let _ = tracker.on_file_progress(p).expect("on_file_progress");
                    }
                    ServerNotification::Overflowed {
                        method, version, ..
                    } => {
                        let _ = tracker
                            .on_output_overflow(method.clone(), *version)
                            .expect("on_output_overflow");
                    }
                }
            }
            for settled in session.drain_settled() {
                received_log.push(format!("settled: {settled:?}"));
                if settled.request_id == req_id {
                    let _ = tracker
                        .on_document_symbols_settled(&settled, expected_lsp_ver, generation)
                        .expect("on_document_symbols_settled");
                    return settled;
                }
            }
            thread::sleep(Duration::from_millis(5));
        }
        panic!(
            "timed out waiting for documentSymbol request {req_id}; received messages:\n{}",
            received_log.join("\n")
        );
    }

    fn wait_until_progress_clears(
        session: &mut HostSourceElabSession<HostMonotonicClock>,
        tracker: &mut ProblemProgressTracker,
        target_unit: &UnitId,
        received_log: &mut Vec<String>,
        timeout: Duration,
    ) {
        let deadline = Instant::now() + timeout;
        while Instant::now() < deadline {
            if tracker.is_progress_cleared()
                || matches!(
                    tracker.unit_progress(target_unit).unwrap().value().state(),
                    UnitElabState::Failed(_)
                )
            {
                return;
            }
            session.poll().expect("poll");
            for notif in session.drain_notifications() {
                received_log.push(format!("notif: {notif:?}"));
                match &notif {
                    ServerNotification::Diagnostics(d) => {
                        let _ = tracker.on_diagnostics(d).expect("on_diagnostics");
                    }
                    ServerNotification::Progress(p) => {
                        let _ = tracker.on_file_progress(p).expect("on_file_progress");
                    }
                    ServerNotification::Overflowed {
                        method, version, ..
                    } => {
                        let _ = tracker
                            .on_output_overflow(method.clone(), *version)
                            .expect("on_output_overflow");
                    }
                }
            }
            thread::sleep(Duration::from_millis(5));
        }
        panic!(
            "timed out waiting for progress to clear on {target_unit}; state={:?}\nreceived messages:\n{}",
            tracker.unit_progress(target_unit),
            received_log.join("\n")
        );
    }

    fn verify_document_symbols(
        session: &mut HostSourceElabSession<HostMonotonicClock>,
        lsp_ver: i64,
        tracker: &mut ProblemProgressTracker,
        received_log: &mut Vec<String>,
        timeout: Duration,
    ) -> SettledSourceResponse {
        let req = session
            .request_document_symbols(lsp_ver)
            .expect("request document symbols");
        let resp = wait_for_document_symbols_with_log(
            session,
            req,
            lsp_ver,
            tracker,
            received_log,
            timeout,
        );
        assert!(
            resp.is_completed_ok(),
            "expected clean documentSymbol reply for v{lsp_ver}: {resp:?}"
        );
        resp
    }

    pub fn test_live_layer2_version_filter_and_rapid_edits() {
        let _guard = SUBPROCESS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let work = TempDir::new("layer2");
        let doc_path = work.0.join("Problem.lean");
        let mut sess = HostSourceElabSession::start(
            default_cfg(&work.0, &doc_path),
            HostMonotonicClock::new(),
        )
        .expect("start");
        let mut tracker = ProblemProgressTracker::new();
        let deps = DepDigest::sha256_of(b"live-layer2");
        let mut log = Vec::new();

        // v1: initial valid edit settles.
        let p1 = make_problem(&["Init"], &[("u1", "theorem v1_ok : True := trivial\n")]);
        let s1 = sess.apply_source_edit(&p1).unwrap();
        tracker
            .begin_version(
                1,
                ContextVersion::new(1),
                deps,
                s1.assembled.clone(),
                unit_sources(&["u1"], 1),
            )
            .unwrap();
        let r1 = wait_for_settled_with_log(
            &mut sess,
            s1.request_id,
            &mut tracker,
            &mut log,
            STEP_TIMEOUT,
        );
        assert!(matches!(r1.outcome, ElabRequestOutcome::Completed { .. }));
        wait_until_progress_clears(
            &mut sess,
            &mut tracker,
            &unit_id("u1"),
            &mut log,
            STEP_TIMEOUT,
        );
        assert!(
            matches!(
                tracker
                    .unit_progress(&unit_id("u1"))
                    .unwrap()
                    .value()
                    .state(),
                UnitElabState::Pending | UnitElabState::Processing
            ),
            "u1 must not reach Elaborated before positive documentSymbol verification, got {:?}",
            tracker.unit_progress(&unit_id("u1"))
        );
        assert!(
            !tracker
                .unit_progress(&unit_id("u1"))
                .unwrap()
                .value()
                .diagnostics_complete()
        );
        verify_document_symbols(&mut sess, 1, &mut tracker, &mut log, STEP_TIMEOUT);
        assert_eq!(
            tracker
                .unit_progress(&unit_id("u1"))
                .unwrap()
                .value()
                .state(),
            &UnitElabState::Elaborated
        );

        // v2: advance document version to 2, then send an explicit waitForDiagnostics for OLD v1.
        // Lean's Layer 1 filters notifications only and STILL answers the v1 request;
        // Layer 2 (`VersionFilter`) MUST drop that real stale response and count it.
        let p2 = make_problem(&["Init"], &[("u1", "theorem v2_ok : True := trivial\n")]);
        let s2 = sess.apply_source_edit(&p2).unwrap();
        tracker
            .begin_version(
                2,
                ContextVersion::new(1),
                deps,
                s2.assembled.clone(),
                unit_sources(&["u1"], 2),
            )
            .unwrap();
        let generation = tracker.filter().generation();
        let stale_req = sess.request_wait_diagnostics(1).expect("send old v1 wait");
        let (stale_resp, r2) = wait_for_two_settled_with_log(
            &mut sess,
            stale_req,
            s2.request_id,
            &mut tracker,
            &mut log,
            STEP_TIMEOUT,
        );
        assert!(
            matches!(stale_resp.outcome, ElabRequestOutcome::Completed { .. }),
            "expected Lean server to reply to old-version request (not filtered by Layer 1): {stale_resp:?}"
        );
        assert_eq!(
            stale_resp
                .body
                .as_ref()
                .and_then(|b| b.get("lsp_version"))
                .and_then(JsonValue::as_i64),
            Some(1)
        );
        assert!(
            tracker.filter().stats().dropped_stale_responses() >= 1,
            "Layer 2 must count the dropped stale v1 response; stats={:?}",
            tracker.filter().stats()
        );
        // Re-verifying directly that v1 is dropped while v2 is active:
        assert_eq!(
            tracker
                .filter_mut()
                .check_response_version(1, generation)
                .unwrap(),
            FilterDecision::DroppedStale {
                found: 1,
                current: 2
            }
        );

        assert!(matches!(r2.outcome, ElabRequestOutcome::Completed { .. }));
        wait_until_progress_clears(
            &mut sess,
            &mut tracker,
            &unit_id("u1"),
            &mut log,
            STEP_TIMEOUT,
        );
        verify_document_symbols(&mut sess, 2, &mut tracker, &mut log, STEP_TIMEOUT);
        assert_eq!(
            tracker
                .unit_progress(&unit_id("u1"))
                .unwrap()
                .value()
                .state(),
            &UnitElabState::Elaborated
        );

        // Rapid consecutive edits v3 (error) -> v4 (error) -> v5 (clean) without waiting in between.
        let p3 = make_problem(&["Init"], &[("u1", "theorem err3 : False := trivial\n")]);
        let p4 = make_problem(&["Init"], &[("u1", "theorem err4 : False := trivial\n")]);
        let p5 = make_problem(&["Init"], &[("u1", "theorem v5_clean : True := trivial\n")]);

        let s3 = sess.apply_source_edit(&p3).unwrap();
        tracker
            .begin_version(
                3,
                ContextVersion::new(1),
                deps,
                s3.assembled.clone(),
                unit_sources(&["u1"], 3),
            )
            .unwrap();
        let s4 = sess.apply_source_edit(&p4).unwrap();
        tracker
            .begin_version(
                4,
                ContextVersion::new(1),
                deps,
                s4.assembled.clone(),
                unit_sources(&["u1"], 4),
            )
            .unwrap();
        let s5 = sess.apply_source_edit(&p5).unwrap();
        tracker
            .begin_version(
                5,
                ContextVersion::new(1),
                deps,
                s5.assembled.clone(),
                unit_sources(&["u1"], 5),
            )
            .unwrap();

        let r5 = wait_for_settled_with_log(
            &mut sess,
            s5.request_id,
            &mut tracker,
            &mut log,
            STEP_TIMEOUT,
        );
        assert!(matches!(r5.outcome, ElabRequestOutcome::Completed { .. }));
        wait_until_progress_clears(
            &mut sess,
            &mut tracker,
            &unit_id("u1"),
            &mut log,
            STEP_TIMEOUT,
        );
        verify_document_symbols(&mut sess, 5, &mut tracker, &mut log, STEP_TIMEOUT);

        let u1_prog = tracker.unit_progress(&unit_id("u1")).unwrap();
        assert_eq!(u1_prog.stamp().source(), SourceVersion::new(5));
        assert_eq!(u1_prog.value().state(), &UnitElabState::Elaborated);
        assert!(u1_prog.value().diagnostics_complete());
        let u1_diags = tracker.unit_diagnostics(&unit_id("u1")).unwrap();
        assert_eq!(u1_diags.stamp().source(), SourceVersion::new(5));
        assert!(
            u1_diags
                .value()
                .iter()
                .all(|d| d.raw.is_silent == Some(true) && d.raw.severity == Some(3)),
            "stale v3/v4 diagnostics leaked into v5: {:?}",
            u1_diags.value()
        );
        assert!(tracker.filter().stats().dropped_stale_responses() >= 1);

        let close_report = sess.close();
        assert!(
            close_report.cleanup_errors.is_empty(),
            "unexpected cleanup errors: {:?}",
            close_report.cleanup_errors
        );
    }

    pub fn test_live_progress_truncation_header_fatal_and_crash() {
        let _guard = SUBPROCESS_TEST_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let work = TempDir::new("prog-live");
        let doc_path = work.0.join("Problem.lean");
        let deps = DepDigest::sha256_of(b"live-prog");

        {
            let mut sess = HostSourceElabSession::start(
                default_cfg(&work.0, &doc_path),
                HostMonotonicClock::new(),
            )
            .expect("start");
            let mut tracker = ProblemProgressTracker::new();
            let mut log = Vec::new();

            // 1. Missing import in header -> all units Failed(ImportOrHeaderFatal).
            let p1 = make_problem(
                &["KrinoMissingImportModuleXYZ"],
                &[
                    ("u0", "theorem z0 : True := trivial\n"),
                    ("u1", "theorem z1 : True := trivial\n"),
                ],
            );
            let s1 = sess.apply_source_edit(&p1).unwrap();
            tracker
                .begin_version(
                    1,
                    ContextVersion::new(1),
                    deps,
                    s1.assembled.clone(),
                    unit_sources(&["u0", "u1"], 1),
                )
                .unwrap();
            let r1 = wait_for_settled_with_log(
                &mut sess,
                s1.request_id,
                &mut tracker,
                &mut log,
                STEP_TIMEOUT,
            );
            assert!(matches!(r1.outcome, ElabRequestOutcome::Completed { .. }));
            wait_until_progress_clears(
                &mut sess,
                &mut tracker,
                &unit_id("u0"),
                &mut log,
                STEP_TIMEOUT,
            );
            for id in ["u0", "u1"] {
                assert!(
                    matches!(
                        tracker.unit_progress(&unit_id(id)).unwrap().value().state(),
                        UnitElabState::Failed(UnitFailureReason::ImportOrHeaderFatal { .. })
                    ),
                    "expected ImportOrHeaderFatal for {id}, got {:?}",
                    tracker.unit_progress(&unit_id(id))
                );
            }

            // 2. `#exit` in u1 -> u0 Elaborated, u1 & u2 Failed(TruncatedByTerminalCommand).
            let p2 = make_problem(
                &["Init"],
                &[
                    ("u0", "theorem z0 : True := trivial\n"),
                    ("u1", "theorem z1 : True := trivial\n#exit\n"),
                    ("u2", "theorem unreachable : False := trivial\n"),
                ],
            );
            let s2 = sess.apply_source_edit(&p2).unwrap();
            tracker
                .begin_version(
                    2,
                    ContextVersion::new(2),
                    deps,
                    s2.assembled.clone(),
                    unit_sources(&["u0", "u1", "u2"], 2),
                )
                .unwrap();
            let r2 = wait_for_settled_with_log(
                &mut sess,
                s2.request_id,
                &mut tracker,
                &mut log,
                STEP_TIMEOUT,
            );
            assert!(matches!(r2.outcome, ElabRequestOutcome::Completed { .. }));
            wait_until_progress_clears(
                &mut sess,
                &mut tracker,
                &unit_id("u0"),
                &mut log,
                STEP_TIMEOUT,
            );
            verify_document_symbols(&mut sess, 2, &mut tracker, &mut log, STEP_TIMEOUT);
            assert_eq!(
                tracker
                    .unit_progress(&unit_id("u0"))
                    .unwrap()
                    .value()
                    .state(),
                &UnitElabState::Elaborated
            );
            for id in ["u1", "u2"] {
                assert_eq!(
                    tracker.unit_progress(&unit_id(id)).unwrap().value().state(),
                    &UnitElabState::Failed(UnitFailureReason::TruncatedByTerminalCommand {
                        source_unit: unit_id("u1"),
                        command: "#exit",
                    })
                );
            }

            // 3. Unclosed string in u1 -> u0 Elaborated, u1 & u2 Failed(SwallowedByPriorUnit).
            let p3 = make_problem(
                &["Init"],
                &[
                    ("u0", "theorem z0 : True := trivial\n"),
                    ("u1", "def bad_s : String := \"unclosed"),
                    ("u2", "theorem unreachable : False := trivial\n"),
                ],
            );
            let s3 = sess.apply_source_edit(&p3).unwrap();
            tracker
                .begin_version(
                    3,
                    ContextVersion::new(2),
                    deps,
                    s3.assembled.clone(),
                    unit_sources(&["u0", "u1", "u2"], 3),
                )
                .unwrap();
            let r3 = wait_for_settled_with_log(
                &mut sess,
                s3.request_id,
                &mut tracker,
                &mut log,
                STEP_TIMEOUT,
            );
            assert!(matches!(r3.outcome, ElabRequestOutcome::Completed { .. }));
            wait_until_progress_clears(
                &mut sess,
                &mut tracker,
                &unit_id("u0"),
                &mut log,
                STEP_TIMEOUT,
            );
            verify_document_symbols(&mut sess, 3, &mut tracker, &mut log, STEP_TIMEOUT);
            assert_eq!(
                tracker
                    .unit_progress(&unit_id("u0"))
                    .unwrap()
                    .value()
                    .state(),
                &UnitElabState::Elaborated
            );
            for id in ["u1", "u2"] {
                assert_eq!(
                    tracker.unit_progress(&unit_id(id)).unwrap().value().state(),
                    &UnitElabState::Failed(UnitFailureReason::SwallowedByPriorUnit {
                        source_unit: unit_id("u1"),
                        reason: "unterminated string literal",
                    })
                );
            }

            // 4. Unclosed `/-` in u1: before documentSymbol fails conservatively across all units;
            // once documentSymbol verifies `_krino_hdr` and sep1 while sep2 is absent, u0 becomes
            // Elaborated and u1 & u2 remain Failed(UnterminatedBlockComment).
            let p4 = make_problem(
                &["Init"],
                &[
                    ("u0", "theorem z0 : True := trivial\n"),
                    ("u1", "theorem z1 : True := trivial\n/- unclosed"),
                    ("u2", "theorem unreachable : False := trivial\n"),
                ],
            );
            let s4 = sess.apply_source_edit(&p4).unwrap();
            tracker
                .begin_version(
                    4,
                    ContextVersion::new(2),
                    deps,
                    s4.assembled.clone(),
                    unit_sources(&["u0", "u1", "u2"], 4),
                )
                .unwrap();
            let r4 = wait_for_settled_with_log(
                &mut sess,
                s4.request_id,
                &mut tracker,
                &mut log,
                STEP_TIMEOUT,
            );
            assert!(matches!(r4.outcome, ElabRequestOutcome::Completed { .. }));
            wait_until_progress_clears(
                &mut sess,
                &mut tracker,
                &unit_id("u0"),
                &mut log,
                STEP_TIMEOUT,
            );
            for id in ["u0", "u1", "u2"] {
                assert_eq!(
                    tracker.unit_progress(&unit_id(id)).unwrap().value().state(),
                    &UnitElabState::Failed(UnitFailureReason::UnterminatedBlockComment)
                );
            }
            verify_document_symbols(&mut sess, 4, &mut tracker, &mut log, STEP_TIMEOUT);
            assert_eq!(
                tracker
                    .unit_progress(&unit_id("u0"))
                    .unwrap()
                    .value()
                    .state(),
                &UnitElabState::Elaborated
            );
            for id in ["u1", "u2"] {
                assert_eq!(
                    tracker.unit_progress(&unit_id(id)).unwrap().value().state(),
                    &UnitElabState::Failed(UnitFailureReason::UnterminatedBlockComment)
                );
            }

            // 4b. Silently swallowed u2 (unclosed string in u1 closed inside u2 -> zero
            // diagnostics) MUST fail closed via recursive `textDocument/documentSymbol`.
            let p4b = make_problem(
                &["Init"],
                &[
                    ("u0", "theorem z0 : True := trivial\n"),
                    ("u1", "def swallowed : String := \"open"),
                    ("u2", "close\"\ntheorem hidden : True := trivial\n"),
                ],
            );
            let s4b = sess.apply_source_edit(&p4b).unwrap();
            tracker
                .begin_version(
                    5,
                    ContextVersion::new(2),
                    deps,
                    s4b.assembled.clone(),
                    unit_sources(&["u0", "u1", "u2"], 5),
                )
                .unwrap();
            let r4b = wait_for_settled_with_log(
                &mut sess,
                s4b.request_id,
                &mut tracker,
                &mut log,
                STEP_TIMEOUT,
            );
            assert!(r4b.is_completed_ok());
            wait_until_progress_clears(
                &mut sess,
                &mut tracker,
                &unit_id("u0"),
                &mut log,
                STEP_TIMEOUT,
            );
            let sym_req_4b = sess
                .request_document_symbols(5)
                .expect("request symbols 4b");
            let sym_resp_4b = wait_for_document_symbols_with_log(
                &mut sess,
                sym_req_4b,
                5,
                &mut tracker,
                &mut log,
                STEP_TIMEOUT,
            );
            assert!(sym_resp_4b.is_completed_ok());
            assert_eq!(
                tracker
                    .unit_progress(&unit_id("u0"))
                    .unwrap()
                    .value()
                    .state(),
                &UnitElabState::Elaborated
            );
            for id in ["u1", "u2"] {
                assert_eq!(
                    tracker.unit_progress(&unit_id(id)).unwrap().value().state(),
                    &UnitElabState::Failed(UnitFailureReason::SwallowedByPriorUnit {
                        source_unit: unit_id("u1"),
                        reason: "unit separator symbol missing from document symbols",
                    })
                );
            }

            // 4c. Open `section OpenSec` in u1 nests `_krino_sep` inside `children`;
            // recursive `on_document_symbols_settled` MUST find it and keep all units Elaborated.
            let p4c = make_problem(
                &["Init"],
                &[
                    ("u0", "theorem z0 : True := trivial\n"),
                    ("u1", "section OpenSec\ntheorem z1 : True := trivial\n"),
                    ("u2", "theorem z2 : True := trivial\nend OpenSec\n"),
                ],
            );
            let s4c = sess.apply_source_edit(&p4c).unwrap();
            tracker
                .begin_version(
                    6,
                    ContextVersion::new(2),
                    deps,
                    s4c.assembled.clone(),
                    unit_sources(&["u0", "u1", "u2"], 6),
                )
                .unwrap();
            let r4c = wait_for_settled_with_log(
                &mut sess,
                s4c.request_id,
                &mut tracker,
                &mut log,
                STEP_TIMEOUT,
            );
            assert!(r4c.is_completed_ok());
            wait_until_progress_clears(
                &mut sess,
                &mut tracker,
                &unit_id("u2"),
                &mut log,
                STEP_TIMEOUT,
            );
            let sym_req_4c = sess
                .request_document_symbols(6)
                .expect("request symbols 4c");
            let sym_resp_4c = wait_for_document_symbols_with_log(
                &mut sess,
                sym_req_4c,
                6,
                &mut tracker,
                &mut log,
                STEP_TIMEOUT,
            );
            assert!(sym_resp_4c.is_completed_ok());
            for id in ["u0", "u1", "u2"] {
                assert_eq!(
                    tracker.unit_progress(&unit_id(id)).unwrap().value().state(),
                    &UnitElabState::Elaborated
                );
            }

            // 4d. Incremental snapshot reuse after an unclosed string in u1:
            // v7 has unclosed string in u1 at EOF; v8 keeps u1 byte-identical and adds a
            // closing `"` inside u2 so Lean's two-command lookback reuses u1's snapshot while
            // swallowing u2. `documentSymbol` MUST still report `_krino_sep` between u1 and u2
            // absent so u1 and u2 fail closed while u0 stays Elaborated.
            let p4d_v7 = make_problem(
                &["Init"],
                &[
                    ("u0", "theorem z0 : True := trivial\n"),
                    ("u1", "def reused_str : String := \"unclosed"),
                    ("u2", "theorem hidden_v7 : False := trivial\n"),
                ],
            );
            let s4d_v7 = sess.apply_source_edit(&p4d_v7).unwrap();
            tracker
                .begin_version(
                    7,
                    ContextVersion::new(2),
                    deps,
                    s4d_v7.assembled.clone(),
                    unit_sources(&["u0", "u1", "u2"], 7),
                )
                .unwrap();
            let r4d_v7 = wait_for_settled_with_log(
                &mut sess,
                s4d_v7.request_id,
                &mut tracker,
                &mut log,
                STEP_TIMEOUT,
            );
            assert!(r4d_v7.is_completed_ok());
            wait_until_progress_clears(
                &mut sess,
                &mut tracker,
                &unit_id("u0"),
                &mut log,
                STEP_TIMEOUT,
            );
            verify_document_symbols(&mut sess, 7, &mut tracker, &mut log, STEP_TIMEOUT);

            let p4d_v8 = make_problem(
                &["Init"],
                &[
                    ("u0", "theorem z0 : True := trivial\n"),
                    ("u1", "def reused_str : String := \"unclosed"),
                    ("u2", "theorem hidden_v8 : False := trivial -- \"\n"),
                ],
            );
            let s4d_v8 = sess.apply_source_edit(&p4d_v8).unwrap();
            tracker
                .begin_version(
                    8,
                    ContextVersion::new(2),
                    deps,
                    s4d_v8.assembled.clone(),
                    unit_sources(&["u0", "u1", "u2"], 8),
                )
                .unwrap();
            let r4d_v8 = wait_for_settled_with_log(
                &mut sess,
                s4d_v8.request_id,
                &mut tracker,
                &mut log,
                STEP_TIMEOUT,
            );
            assert!(r4d_v8.is_completed_ok());
            wait_until_progress_clears(
                &mut sess,
                &mut tracker,
                &unit_id("u0"),
                &mut log,
                STEP_TIMEOUT,
            );
            let sym_resp_4d_v8 =
                verify_document_symbols(&mut sess, 8, &mut tracker, &mut log, STEP_TIMEOUT);
            // Explicitly confirm `_krino_sep` between u1 and u2 is absent in the raw symbol tree
            // even under incremental snapshot reuse.
            let raw_result = sym_resp_4d_v8
                .body
                .as_ref()
                .and_then(|b| b.get("result"))
                .expect("documentSymbol result");
            let spans =
                krino_source::parse_document_symbol_spans(raw_result, krino_source::MAX_JSON_DEPTH)
                    .expect("parse documentSymbol spans");
            let sep2_vr = krino_source::ByteRange::new(
                s4d_v8.assembled.unit_bounds()[1].unit_virtual_range.end(),
                s4d_v8.assembled.unit_bounds()[2].unit_virtual_range.start(),
            )
            .unwrap();
            let has_sep2 = spans.iter().any(|(name, r)| {
                let vr = s4d_v8
                    .assembled
                    .index()
                    .source()
                    .lsp_range_to_utf8_lenient(*r)
                    .value;
                name == "_krino_sep" && vr.start() >= sep2_vr.start() && vr.end() <= sep2_vr.end()
            });
            assert!(
                !has_sep2,
                "expected _krino_sep between u1 and u2 to be absent under snapshot-reuse swallowing; spans={spans:?}"
            );
            assert_eq!(
                tracker
                    .unit_progress(&unit_id("u0"))
                    .unwrap()
                    .value()
                    .state(),
                &UnitElabState::Elaborated
            );
            for id in ["u1", "u2"] {
                assert!(
                    matches!(
                        tracker.unit_progress(&unit_id(id)).unwrap().value().state(),
                        UnitElabState::Failed(UnitFailureReason::SwallowedByPriorUnit {
                            source_unit,
                            ..
                        }) if *source_unit == unit_id("u1")
                    ),
                    "expected SwallowedByPriorUnit(u1) for {id}, got {:?}",
                    tracker.unit_progress(&unit_id(id))
                );
            }

            let close_report = sess.close();
            assert!(
                close_report.cleanup_errors.is_empty(),
                "unexpected cleanup errors: {:?}",
                close_report.cleanup_errors
            );
        }

        // 5. Worker forced teardown mid-elaboration -> Failed(WorkerCrashed), never Elaborated.
        {
            let mut cfg = default_cfg(&work.0, &doc_path);
            cfg.request_cancel_grace_ns = 300_000_000;
            let mut sess =
                HostSourceElabSession::start(cfg, HostMonotonicClock::new()).expect("start crash");
            let mut tracker = ProblemProgressTracker::new();
            let mut log = Vec::new();

            let p_hung = make_problem(
                &["Lean"],
                &[
                    (
                        "u1",
                        "open Lean Elab Command in\nrun_cmd do\n  IO.sleep 60000\ntheorem slow : True := trivial\n",
                    ),
                    ("u2", "theorem tail : True := trivial\n"),
                ],
            );
            let s_hung = sess.apply_source_edit(&p_hung).unwrap();
            tracker
                .begin_version(
                    1,
                    ContextVersion::new(1),
                    deps,
                    s_hung.assembled.clone(),
                    unit_sources(&["u1", "u2"], 1),
                )
                .unwrap();

            // Wait until non-empty progress confirms elaboration is in flight, then cancel to trigger HungRequest teardown.
            let dl = Instant::now() + STEP_TIMEOUT;
            let mut saw_progress = false;
            while Instant::now() < dl && !saw_progress {
                sess.poll().expect("poll");
                for notif in sess.drain_notifications() {
                    log.push(format!("notif: {notif:?}"));
                    if let ServerNotification::Progress(p) = &notif {
                        let _ = tracker.on_file_progress(p).expect("on_file_progress");
                        if p.version == Some(1) && !p.processing.is_empty() {
                            saw_progress = true;
                        }
                    }
                }
                thread::sleep(Duration::from_millis(5));
            }
            assert!(
                saw_progress,
                "expected in-flight progress; log:\n{}",
                log.join("\n")
            );

            sess.cancel_request(s_hung.request_id).unwrap();
            let dl2 = Instant::now() + STEP_TIMEOUT;
            let mut saw_lost = false;
            while Instant::now() < dl2 && !saw_lost {
                sess.poll().expect("poll");
                for notice in sess.drain_notices() {
                    log.push(format!("notice: {notice:?}"));
                    if matches!(
                        notice,
                        ElabSessionNotice::IncrementalStateLost {
                            reason: RestartReason::HungRequest,
                            ..
                        }
                    ) {
                        tracker.on_worker_crashed("worker restarted after hung request");
                        saw_lost = true;
                    }
                }
                thread::sleep(Duration::from_millis(10));
            }
            assert!(
                saw_lost,
                "expected IncrementalStateLost; log:\n{}",
                log.join("\n")
            );
            assert!(tracker.filter().map().is_empty());
            for id in ["u1", "u2"] {
                assert!(matches!(
                    tracker.unit_progress(&unit_id(id)).unwrap().value().state(),
                    UnitElabState::Failed(UnitFailureReason::WorkerCrashed { .. })
                ));
                assert!(
                    !tracker
                        .unit_progress(&unit_id(id))
                        .unwrap()
                        .value()
                        .diagnostics_complete()
                );
            }

            let close_report = sess.close();
            assert!(
                close_report.cleanup_errors.is_empty(),
                "unexpected cleanup errors: {:?}",
                close_report.cleanup_errors
            );
        }

        // 6. Live `lean --worker` crash (SIGKILL of the watchdog's child worker) ->
        // Watchdog replies with `-32902`/`-32901` AND sends a v2 FatalError progress
        // notification; tracker transitions incomplete units to WorkerCrashed with ZERO
        // FutureLspVersion errors, and a subsequent v3 edit on the SAME session recovers
        // cleanly back to Elaborated.
        {
            let cfg = default_cfg(&work.0, &doc_path);
            let mut sess = HostSourceElabSession::start(cfg, HostMonotonicClock::new())
                .expect("start worker crash recovery");
            let mut tracker = ProblemProgressTracker::new();
            let mut log = Vec::new();

            let p1 = make_problem(&["Lean"], &[("u1", "theorem ok_v1 : True := trivial\n")]);
            let s1 = sess.apply_source_edit(&p1).unwrap();
            tracker
                .begin_version(
                    1,
                    ContextVersion::new(1),
                    deps,
                    s1.assembled.clone(),
                    unit_sources(&["u1"], 1),
                )
                .unwrap();
            let r1 = wait_for_settled_with_log(
                &mut sess,
                s1.request_id,
                &mut tracker,
                &mut log,
                STEP_TIMEOUT,
            );
            assert!(r1.is_completed_ok());
            wait_until_progress_clears(
                &mut sess,
                &mut tracker,
                &unit_id("u1"),
                &mut log,
                STEP_TIMEOUT,
            );
            verify_document_symbols(&mut sess, 1, &mut tracker, &mut log, STEP_TIMEOUT);
            assert_eq!(
                tracker
                    .unit_progress(&unit_id("u1"))
                    .unwrap()
                    .value()
                    .state(),
                &UnitElabState::Elaborated
            );
            let lean_watchdog_pid = r1
                .body
                .as_ref()
                .and_then(|b| b.get("lean_pid"))
                .and_then(JsonValue::as_u64)
                .expect("lean_pid in response") as u32;

            // Submit a slow v2 edit so `lean --worker` is actively elaborating when killed.
            let p2 = make_problem(
                &["Lean"],
                &[(
                    "u1",
                    "open Lean Elab Command in\nrun_cmd do\n  IO.sleep 60000\ntheorem slow_v2 : True := trivial\n",
                )],
            );
            let s2 = sess.apply_source_edit(&p2).unwrap();
            tracker
                .begin_version(
                    2,
                    ContextVersion::new(2),
                    deps,
                    s2.assembled.clone(),
                    unit_sources(&["u1"], 2),
                )
                .unwrap();
            let gen_v2 = tracker.filter().generation();

            let dl = Instant::now() + STEP_TIMEOUT;
            let mut worker_children = Vec::new();
            while Instant::now() < dl {
                sess.poll().expect("poll");
                for notif in session_drain_notifications_with_log(&mut sess, &mut log) {
                    if let ServerNotification::Progress(p) = &notif {
                        let _ = tracker.on_file_progress(p).expect("on_file_progress");
                    }
                }
                let kids = find_direct_children(lean_watchdog_pid);
                if !kids.is_empty()
                    && matches!(
                        tracker
                            .unit_progress(&unit_id("u1"))
                            .unwrap()
                            .value()
                            .state(),
                        UnitElabState::Processing
                    )
                {
                    worker_children = kids;
                    break;
                }
                thread::sleep(Duration::from_millis(10));
            }
            assert!(
                !worker_children.is_empty(),
                "expected active lean --worker child under watchdog {lean_watchdog_pid}; log:\n{}",
                log.join("\n")
            );
            for child_pid in &worker_children {
                let st = std::process::Command::new("kill")
                    .args(["-KILL", &child_pid.to_string()])
                    .status()
                    .expect("run kill -KILL");
                assert!(st.success(), "kill -KILL {child_pid} failed: {st}");
            }

            // Wait for s2 to settle with Watchdog's workerCrashed/workerExited JSON-RPC error
            // AND for Watchdog's v2 FatalError progress notification (regardless of arrival order),
            // feeding EVERY notification without raising FutureLspVersion.
            let dl_crash = Instant::now() + STEP_TIMEOUT;
            let mut settled_v2 = None;
            let mut saw_v2_fatal = false;
            while Instant::now() < dl_crash && (settled_v2.is_none() || !saw_v2_fatal) {
                sess.poll().expect("poll");
                for notif in session_drain_notifications_with_log(&mut sess, &mut log) {
                    match &notif {
                        ServerNotification::Diagnostics(d) => {
                            let _ = tracker
                                .on_diagnostics(d)
                                .expect("post-crash diagnostics must not error");
                        }
                        ServerNotification::Progress(p) => {
                            if p.version == Some(2)
                                && p.processing
                                    .iter()
                                    .any(|r| r.kind == krino_source::FileProgressKind::FatalError)
                            {
                                saw_v2_fatal = true;
                            }
                            let _ = tracker
                                .on_file_progress(p)
                                .expect("post-crash fileProgress must not raise FutureLspVersion");
                        }
                        ServerNotification::Overflowed {
                            method, version, ..
                        } => {
                            let _ = tracker
                                .on_output_overflow(method.clone(), *version)
                                .expect("post-crash overflow");
                        }
                    }
                }
                for settled in sess.drain_settled() {
                    log.push(format!("settled: {settled:?}"));
                    if settled.request_id == s2.request_id {
                        let _ = tracker
                            .on_wait_for_diagnostics_settled(&settled, 2, gen_v2)
                            .expect("on_wait_for_diagnostics_settled");
                        settled_v2 = Some(settled);
                    }
                }
                if settled_v2.is_none() || !saw_v2_fatal {
                    thread::sleep(Duration::from_millis(10));
                }
            }
            let r2 = settled_v2.unwrap_or_else(|| {
                panic!(
                    "timed out waiting for crashed v2 reply; log:\n{}",
                    log.join("\n")
                )
            });
            assert!(
                saw_v2_fatal,
                "expected Watchdog v2 FatalError progress notification; log:\n{}",
                log.join("\n")
            );
            assert!(
                r2.server_rpc_error().is_some(),
                "expected Watchdog JSON-RPC worker crash error on s2, got {r2:?}"
            );
            assert!(
                matches!(
                    tracker
                        .unit_progress(&unit_id("u1"))
                        .unwrap()
                        .value()
                        .state(),
                    UnitElabState::Failed(UnitFailureReason::WorkerCrashed { .. })
                ),
                "expected WorkerCrashed after lean --worker SIGKILL, got {:?}",
                tracker.unit_progress(&unit_id("u1"))
            );
            assert_eq!(tracker.filter().stats().rejected_future_notifications(), 0);
            assert_eq!(tracker.filter().map().restart_floor_lsp_version(), Some(2));

            // Recovery: submit v3 on the SAME session; Watchdog spawns a fresh lean --worker
            // and u1 recovers cleanly to Elaborated.
            let p3 = make_problem(
                &["Init"],
                &[("u1", "theorem recovered_v3 : True := trivial\n")],
            );
            let s3 = sess.apply_source_edit(&p3).unwrap();
            assert_eq!(s3.source_version, 3);
            tracker
                .begin_version(
                    3,
                    ContextVersion::new(3),
                    deps,
                    s3.assembled.clone(),
                    unit_sources(&["u1"], 3),
                )
                .unwrap();
            let r3 = wait_for_settled_with_log(
                &mut sess,
                s3.request_id,
                &mut tracker,
                &mut log,
                STEP_TIMEOUT,
            );
            assert!(r3.is_completed_ok(), "expected clean v3 recovery: {r3:?}");
            wait_until_progress_clears(
                &mut sess,
                &mut tracker,
                &unit_id("u1"),
                &mut log,
                STEP_TIMEOUT,
            );
            verify_document_symbols(&mut sess, 3, &mut tracker, &mut log, STEP_TIMEOUT);
            let u1_rec = tracker.unit_progress(&unit_id("u1")).unwrap();
            assert_eq!(u1_rec.value().state(), &UnitElabState::Elaborated);
            assert!(u1_rec.value().diagnostics_complete());
            assert_eq!(tracker.filter().stats().rejected_future_notifications(), 0);

            let close_report = sess.close();
            assert!(
                close_report.cleanup_errors.is_empty(),
                "unexpected cleanup errors: {:?}",
                close_report.cleanup_errors
            );
        }
    }

    fn session_drain_notifications_with_log(
        session: &mut HostSourceElabSession<HostMonotonicClock>,
        received_log: &mut Vec<String>,
    ) -> Vec<ServerNotification> {
        let notifs = session.drain_notifications();
        for n in &notifs {
            received_log.push(format!("notif: {n:?}"));
        }
        notifs
    }
}
