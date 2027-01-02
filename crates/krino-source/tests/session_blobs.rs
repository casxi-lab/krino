//! Portable tests for `BlobIncarnationDir`, `BlobDescriptor`, raw UTF-8 source
//! blobs (`> 1 MiB` up to near `4 MiB`), concurrent `measure_usage`,
//! `SourceElabSession` rollback and sticky notification error latching,
//! response blob hardening, and deterministic bidirectional worker LSP tests.

#![forbid(unsafe_code)]

use std::collections::VecDeque;
use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::thread;

use krino_job::{
    BackendEvent, ControllableBackend, ElabRequestId, ElabRequestOutcome, ElabResponseKind,
    ElabSessionConfig, ElabTransport, FailureReason, FinishReport, JobBudget, JobId, JobLayer,
    ManualClock, SnapshotDigest,
};
use krino_source::{
    BlobDescriptor, BlobIncarnationDir, JsonValue, LATEST_SOURCE_VERSION_FILE,
    MAX_ASSEMBLED_TEXT_BYTES, MAX_BLOB_FILES, MAX_NOTIFICATION_FILE_BYTES, NormalizedSource,
    ProblemHeader, ProblemSnapshot, ProblemUnit, ServerNotification, SourceElabSession,
    SourceElabTransport, SourceSessionError, assemble_problem,
    lsp::{build_did_open_notification, build_initialize_request, json_obj},
    read_verified_blob, read_verified_raw_bytes, write_file_atomic, write_response_blob,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("krino-source-{label}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn make_test_problem(units: &[(&str, &str)]) -> ProblemSnapshot {
    let header = ProblemHeader::new(vec!["Init".to_owned()], vec![], None).expect("header");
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
    ProblemSnapshot::from_parts(header, units).expect("problem")
}

fn open_controllable_session(
    label: &str,
) -> (
    JobLayer<ControllableBackend, ManualClock>,
    SourceElabSession,
    JobId,
) {
    let clock = ManualClock::new(10);
    let mut layer = JobLayer::new(ControllableBackend::new(), clock);
    let user_session = layer.open_session().expect("open session");
    let transport = SourceElabTransport::new(label).expect("transport");
    let cfg = ElabSessionConfig::new(
        JobBudget::new(1, 1_000_000_000),
        2_000_000_000,
        3,
        SnapshotDigest::zero(),
    );
    let mut sess = SourceElabSession::open(
        &mut layer,
        user_session,
        "file:///Problem.lean".to_owned(),
        cfg,
        transport,
    )
    .expect("open source session");
    let job = sess.active_worker_job().expect("active job");
    layer.backend_mut().push_event(BackendEvent::Started(job));
    sess.poll(&mut layer).expect("poll started");
    (layer, sess, job)
}

#[test]
fn blob_incarnation_dir_cleanup_verification_and_overflow() {
    let root = TempDir::new("blobs");
    let mut blobs = BlobIncarnationDir::new(root.0.clone());
    let job = JobId::new(1).unwrap();
    let dir = blobs.prepare(job).unwrap();

    let body = json_obj(vec![("ok", JsonValue::Bool(true))]);
    let desc = write_response_blob(&dir, 7, &body).unwrap();
    assert_eq!(BlobDescriptor::decode(&desc.encode()).unwrap(), desc);
    assert_eq!(read_verified_blob(&dir, &desc, 4096).unwrap(), body);
    let mut bad_desc = desc.clone();
    bad_desc.sha256_hex = "0".repeat(64);
    assert!(matches!(
        read_verified_blob(&dir, &bad_desc, 4096),
        Err(SourceSessionError::Protocol(_))
    ));
    blobs.remove_blob_file(&desc.filename);

    // Raw UTF-8 source blob verification round-trip.
    let src_desc = blobs
        .write_source_blob_named(1, "theorem t : True := trivial\n")
        .unwrap();
    assert_eq!(src_desc.kind, "src");
    let raw = read_verified_raw_bytes(&dir, &src_desc, MAX_ASSEMBLED_TEXT_BYTES).unwrap();
    assert_eq!(raw, b"theorem t : True := trivial\n");
    blobs.remove_blob_file(&src_desc.filename);

    // 8 consecutive write + immediate cleanup cycles keep usage at zero.
    for seq in 1..=8u64 {
        let req_desc = blobs
            .write_request_blob_named(seq, &json_obj(vec![("s", JsonValue::uint(seq))]))
            .unwrap();
        assert_eq!(blobs.measure_usage().unwrap().0, 1);
        blobs.remove_blob_file(&req_desc.filename);
        assert_eq!(blobs.measure_usage().unwrap(), (0, 0));
    }

    // Notification drain + > 256 KiB overflow sentinel.
    let diag_notif = json_obj(vec![
        (
            "method",
            JsonValue::String("textDocument/publishDiagnostics".into()),
        ),
        (
            "params",
            json_obj(vec![
                ("uri", JsonValue::String("file:///p.lean".into())),
                ("version", JsonValue::int(2)),
                ("diagnostics", JsonValue::Array(vec![])),
            ]),
        ),
    ]);
    write_file_atomic(
        &dir,
        "notif-00000001.json",
        diag_notif.to_json_string().as_bytes(),
    )
    .unwrap();
    write_file_atomic(
        &dir,
        "notif-00000002.json",
        &vec![b' '; MAX_NOTIFICATION_FILE_BYTES + 1],
    )
    .unwrap();
    let drained = blobs.poll_notifications().unwrap();
    assert_eq!(drained.len(), 2);
    assert!(matches!(drained[0], ServerNotification::Diagnostics(_)));
    assert!(matches!(drained[1], ServerNotification::Overflowed { .. }));
    assert_eq!(blobs.measure_usage().unwrap().0, 0);

    for i in 0..MAX_BLOB_FILES {
        write_file_atomic(&dir, &format!("pad-{i:03}.txt"), b"x").unwrap();
    }
    assert!(matches!(
        blobs.write_request_blob_named(99, &body),
        Err(SourceSessionError::BlobLimitExceeded(_))
    ));

    blobs.finish(job);
    assert!(!dir.exists());
    assert!(blobs.cleanup_errors().is_empty());

    // Outbound worker handshake builders carry silentDiagnosticSupport and dependencyBuildMode.
    let init = build_initialize_request(1, "file:///work");
    assert_eq!(
        init.get("params")
            .and_then(|p| p.get("capabilities"))
            .and_then(|c| c.get("lean"))
            .and_then(|l| l.get("silentDiagnosticSupport"))
            .and_then(JsonValue::as_bool),
        Some(true)
    );
    let open = build_did_open_notification("file:///work/p.lean", 1, "def x := 1\n");
    assert_eq!(
        open.get("params")
            .and_then(|p| p.get("dependencyBuildMode"))
            .and_then(JsonValue::as_str),
        Some("never")
    );
}

#[test]
fn measure_usage_tolerates_concurrent_rename_and_delete() {
    let root = TempDir::new("usage-race");
    let mut blobs = BlobIncarnationDir::new(root.0.clone());
    let job = JobId::new(1).unwrap();
    let dir = blobs.prepare(job).unwrap();

    let done = Arc::new(AtomicBool::new(false));
    let done_writer = Arc::clone(&done);
    let writer_dir = dir.clone();
    let writer = thread::spawn(move || {
        for i in 0..800u64 {
            let name = format!("notif-{:08}.json", i % 8);
            let _ = write_file_atomic(&writer_dir, &name, b"{}");
            let _ = fs::remove_file(writer_dir.join(&name));
        }
        done_writer.store(true, Ordering::Release);
    });

    let mut samples = 0usize;
    while !done.load(Ordering::Acquire) || samples < 50 {
        let usage = blobs.measure_usage();
        assert!(
            usage.is_ok(),
            "measure_usage failed under concurrent rename/delete: {usage:?}"
        );
        samples += 1;
    }
    writer.join().expect("writer thread");
    blobs.finish(job);
}

#[test]
fn apply_source_edit_rolls_back_blobs_and_version_on_failure() {
    let (mut layer, mut sess, _job) = open_controllable_session("krino-source-rollback");
    let blobs_dir = sess.transport().blobs().active_dir().unwrap().to_path_buf();

    // Fill blobs_dir to MAX_BLOB_FILES - 1 (accounting for latest-source-version.txt):
    // write_source_blob_named takes the final slot, then write_request_blob_named fails.
    let (existing, _) = sess.blob_usage().unwrap();
    let pad_count = MAX_BLOB_FILES - existing - 1;
    for i in 0..pad_count {
        write_file_atomic(&blobs_dir, &format!("pad-{i:03}.txt"), b"x").unwrap();
    }
    let prob = make_test_problem(&[("u1", "theorem t : True := trivial\n")]);
    let err = sess.apply_source_edit(&mut layer, &prob).unwrap_err();
    assert!(matches!(err, SourceSessionError::BlobLimitExceeded(_)));

    // Rollback must remove src-blob-1.txt and keep latest-source-version.txt at 0.
    assert!(!blobs_dir.join("src-blob-1.txt").exists());
    assert!(!blobs_dir.join("req-blob-1.json").exists());
    let ver = fs::read_to_string(blobs_dir.join(LATEST_SOURCE_VERSION_FILE)).unwrap();
    assert_eq!(ver.trim(), "0");

    // Clean padding, submit a valid edit (v1), then enter Closing so advance_versions fails
    // on v2 and verify latest-source-version.txt rolls back to 1 with no orphan blobs.
    for i in 0..pad_count {
        let _ = fs::remove_file(blobs_dir.join(format!("pad-{i:03}.txt")));
    }
    let sub1 = sess.apply_source_edit(&mut layer, &prob).unwrap();
    assert_eq!(sub1.source_version, 1);
    assert_eq!(
        fs::read_to_string(blobs_dir.join(LATEST_SOURCE_VERSION_FILE))
            .unwrap()
            .trim(),
        "1"
    );

    sess.close(&mut layer);
    let err2 = sess.apply_source_edit(&mut layer, &prob).unwrap_err();
    assert!(matches!(err2, SourceSessionError::Session(_)));
    assert!(!blobs_dir.join("src-blob-2.txt").exists());
    assert!(!blobs_dir.join("req-blob-2.json").exists());
    assert_eq!(
        fs::read_to_string(blobs_dir.join(LATEST_SOURCE_VERSION_FILE))
            .unwrap()
            .trim(),
        "1"
    );
    sess.cleanup_transport();
}

#[test]
fn apply_source_edit_rejects_control_char_escaped_frame_over_16mib() {
    let (mut layer, mut sess, _job) = open_controllable_session("krino-source-ctrl-escape");
    let blobs_dir = sess.transport().blobs().active_dir().unwrap().to_path_buf();

    // Build 3 units of ~950 KiB filled with 0x01 control chars (with newlines every 4 KiB
    // to satisfy MAX_LINE_BYTES). Raw size is ~2.85 MiB (< 4 MiB MAX_PROBLEM_BYTES), while
    // JSON \u0001 escaping expands to ~17.1 MiB (> 16 MiB MAX_LSP_FRAME_BYTES).
    let mut unit_ctrl = String::with_capacity(950 * 1024);
    for _ in 0..238 {
        for _ in 0..4095 {
            unit_ctrl.push('\x01');
        }
        unit_ctrl.push('\n');
    }
    let big_ctrl = make_test_problem(&[("u1", &unit_ctrl), ("u2", &unit_ctrl), ("u3", &unit_ctrl)]);
    let err = sess.apply_source_edit(&mut layer, &big_ctrl).unwrap_err();
    assert!(
        matches!(err, SourceSessionError::BlobLimitExceeded(_)),
        "expected BlobLimitExceeded for > 16 MiB JSON-escaped frame, got: {err:?}"
    );
    assert!(!sess.is_closed());
    assert!(!blobs_dir.join("src-blob-1.txt").exists());
    assert!(!blobs_dir.join("req-blob-1.json").exists());
    assert_eq!(
        fs::read_to_string(blobs_dir.join(LATEST_SOURCE_VERSION_FILE))
            .unwrap()
            .trim(),
        "0"
    );

    // Session stays completely healthy for a subsequent normal edit.
    let ok_prob = make_test_problem(&[("u1", "theorem ok : True := trivial\n")]);
    let sub = sess.apply_source_edit(&mut layer, &ok_prob).unwrap();
    assert_eq!(sub.source_version, 1);
    sess.cleanup_transport();
}

#[test]
fn transport_rejects_unexpected_resp_id_mismatched_filename_and_preserves_completed_body_on_crash()
{
    let mut transport = SourceElabTransport::new("krino-source-resp-guard").unwrap();
    let job = JobId::new(1).unwrap();
    transport.begin_incarnation(job).unwrap();
    let inc_dir = transport.root().join(format!("inc-{}", job.get()));
    let blobs_dir = transport.blobs().active_dir().unwrap().to_path_buf();

    // 1. Unsolicited response for request ID 999 not in flight -> ProtocolError, nothing retained.
    let bogus_desc =
        write_response_blob(&blobs_dir, 999, &json_obj(vec![("x", JsonValue::uint(1))])).unwrap();
    write_file_atomic(
        &inc_dir,
        "resp-999.txt",
        format!(
            "id=999\nsource=1\npid=42\nseq=1\nstatus=ok\npayload={}\n",
            bogus_desc.encode()
        )
        .as_bytes(),
    )
    .unwrap();
    let resps = transport.poll_responses().unwrap();
    assert_eq!(resps.len(), 1);
    assert!(matches!(resps[0].kind, ElabResponseKind::ProtocolError(_)));
    assert_eq!(transport.verified_resp_body_count(), 0);
    assert!(
        blobs_dir.join(&bogus_desc.filename).exists(),
        "unexpected response id must not touch or delete arbitrary blob files"
    );

    // 2. Active request ID 1 with mismatched filename pointing at latest-source-version.txt ->
    //    ProtocolError, target file NOT deleted, nothing retained.
    let req = krino_job::ElabRequest {
        id: ElabRequestId::new(1).unwrap(),
        source_version: 1,
        payload: "req".to_owned(),
    };
    transport.send_request(&req).unwrap();
    let marker_bytes = fs::read(blobs_dir.join(LATEST_SOURCE_VERSION_FILE)).unwrap();
    let fake_desc = BlobDescriptor {
        kind: "resp".to_owned(),
        filename: LATEST_SOURCE_VERSION_FILE.to_owned(),
        byte_len: marker_bytes.len(),
        sha256_hex: "0".repeat(64),
    };
    write_file_atomic(
        &inc_dir,
        "resp-1.txt",
        format!(
            "id=1\nsource=1\npid=42\nseq=1\nstatus=ok\npayload={}\n",
            fake_desc.encode()
        )
        .as_bytes(),
    )
    .unwrap();
    let resps2 = transport.poll_responses().unwrap();
    assert_eq!(resps2.len(), 1);
    assert!(matches!(resps2[0].kind, ElabResponseKind::ProtocolError(_)));
    assert_eq!(transport.verified_resp_body_count(), 0);
    assert!(
        blobs_dir.join(LATEST_SOURCE_VERSION_FILE).exists(),
        "mismatched filename must not delete latest-source-version.txt"
    );
    transport.finish_incarnation(job);
    transport.cleanup_all();

    // 3. ControllableBackend: worker writes Ok response blob + resp-1.txt and immediately crashes
    //    within the same poll() call -> Completed outcome MUST still carry its verified body and
    //    the session closes without leaking retained bodies.
    let (mut layer, mut sess, sjob) = open_controllable_session("krino-source-crash-after-ok");
    let prob = make_test_problem(&[("u1", "theorem ok : True := trivial\n")]);
    let sub = sess.apply_source_edit(&mut layer, &prob).unwrap();
    let s_inc_dir = sess.transport().root().join(format!("inc-{}", sjob.get()));
    let s_blobs_dir = sess.transport().blobs().active_dir().unwrap().to_path_buf();
    let resp_body = json_obj(vec![
        ("lsp_version", JsonValue::int(1)),
        ("lean_pid", JsonValue::uint(4242)),
        ("result", json_obj(vec![])),
        ("error", JsonValue::Null),
    ]);
    let ok_desc = write_response_blob(&s_blobs_dir, sub.request_id.get(), &resp_body).unwrap();
    write_file_atomic(
        &s_inc_dir,
        &format!("resp-{}.txt", sub.request_id.get()),
        format!(
            "id={}\nsource=1\npid=42\nseq=1\nstatus=ok\npayload={}\n",
            sub.request_id.get(),
            ok_desc.encode()
        )
        .as_bytes(),
    )
    .unwrap();
    layer.backend_mut().push_event(BackendEvent::Finished {
        job: sjob,
        report: FinishReport::Failed(FailureReason::WorkerCrash),
    });

    sess.poll(&mut layer).unwrap();
    assert!(
        sess.is_closed(),
        "session must close on FatalWorkerExit after worker crash"
    );
    let settled = sess.drain_settled();
    assert_eq!(settled.len(), 1);
    assert_eq!(settled[0].request_id, sub.request_id);
    assert!(matches!(
        settled[0].outcome,
        ElabRequestOutcome::Completed { .. }
    ));
    assert_eq!(
        settled[0].body,
        Some(resp_body),
        "Completed response must retain verified body across finish_incarnation"
    );
    assert_eq!(sess.transport().verified_resp_body_count(), 0);
    sess.cleanup_transport();
}

#[test]
fn notification_mid_batch_error_preserves_prior_and_latches_until_close() {
    let (mut layer, mut sess, job) = open_controllable_session("krino-source-latch");
    let blobs_dir = sess.transport().blobs().active_dir().unwrap().to_path_buf();

    let good = json_obj(vec![
        (
            "method",
            JsonValue::String("textDocument/publishDiagnostics".into()),
        ),
        (
            "params",
            json_obj(vec![
                ("uri", JsonValue::String("file:///Problem.lean".into())),
                ("version", JsonValue::int(1)),
                ("diagnostics", JsonValue::Array(vec![])),
            ]),
        ),
    ]);
    write_file_atomic(
        &blobs_dir,
        "notif-00000001.json",
        good.to_json_string().as_bytes(),
    )
    .unwrap();
    write_file_atomic(&blobs_dir, "notif-00000002.json", b"{corrupt").unwrap();

    // Direct poll_notifications_into preserves already-decoded notifications even when #2 fails.
    let mut sink = VecDeque::new();
    let direct_err = sess
        .transport()
        .blobs()
        .poll_notifications_into(&mut sink)
        .unwrap_err();
    assert!(matches!(direct_err, SourceSessionError::Protocol(_)));
    assert_eq!(sink.len(), 1);
    assert!(matches!(sink[0], ServerNotification::Diagnostics(_)));

    // Now test session-level preservation + sticky error latching across subsequent polls.
    write_file_atomic(
        &blobs_dir,
        "notif-00000003.json",
        good.to_json_string().as_bytes(),
    )
    .unwrap();
    write_file_atomic(&blobs_dir, "notif-00000004.json", b"{corrupt").unwrap();

    let err1 = sess.poll(&mut layer).unwrap_err();
    assert!(matches!(err1, SourceSessionError::Protocol(_)));
    let drained = sess.drain_notifications();
    assert_eq!(drained.len(), 1);
    assert!(matches!(drained[0], ServerNotification::Diagnostics(_)));

    // Even after both files are gone, subsequent poll, apply_source_edit, and cancel_request
    // keep returning the exact same latched error until close().
    let err2 = sess.poll(&mut layer).unwrap_err();
    assert_eq!(err2, err1);
    let prob = make_test_problem(&[("u1", "theorem blocked : True := trivial\n")]);
    assert_eq!(sess.apply_source_edit(&mut layer, &prob).unwrap_err(), err1);
    assert_eq!(
        sess.cancel_request(&mut layer, ElabRequestId::new(1).unwrap())
            .unwrap_err(),
        err1
    );

    // Calling close clears the latch gate so shutdown polling succeeds cleanly.
    sess.close(&mut layer);
    layer.backend_mut().push_event(BackendEvent::Finished {
        job,
        report: FinishReport::CompletedOk,
    });
    assert!(sess.poll(&mut layer).is_ok());
    assert!(sess.is_closed());
    sess.cleanup_transport();
}

#[test]
fn finish_incarnation_preserves_prior_notifications_and_latches_error() {
    let (mut layer, mut sess, job) = open_controllable_session("krino-source-finish-latch");
    let blobs_dir = sess.transport().blobs().active_dir().unwrap().to_path_buf();

    // Inject worker termination together with valid + corrupt notifications so the error
    // occurs during finish_incarnation inside InteractiveElabSession::poll.
    // To avoid pre-poll consuming them before finish_incarnation, drive finish_incarnation
    // directly on SourceElabTransport as well as through SourceElabSession.
    let good = json_obj(vec![
        (
            "method",
            JsonValue::String("textDocument/publishDiagnostics".into()),
        ),
        (
            "params",
            json_obj(vec![
                ("uri", JsonValue::String("file:///Problem.lean".into())),
                ("version", JsonValue::int(1)),
                ("diagnostics", JsonValue::Array(vec![])),
            ]),
        ),
    ]);
    let mut direct_transport = SourceElabTransport::new("krino-source-finish-direct").unwrap();
    let djob = JobId::new(9).unwrap();
    direct_transport.begin_incarnation(djob).unwrap();
    let ddir = direct_transport.blobs().active_dir().unwrap().to_path_buf();
    write_file_atomic(
        &ddir,
        "notif-00000001.json",
        good.to_json_string().as_bytes(),
    )
    .unwrap();
    write_file_atomic(&ddir, "notif-00000002.json", b"{corrupt").unwrap();
    direct_transport.finish_incarnation(djob);
    assert!(matches!(
        direct_transport.sticky_notification_error(),
        Some(SourceSessionError::Protocol(_))
    ));
    let preserved = direct_transport.drain_buffered_notifications();
    assert_eq!(preserved.len(), 1);
    assert!(matches!(preserved[0], ServerNotification::Diagnostics(_)));
    let sticky_err = direct_transport.poll_notifications_latched().unwrap_err();
    assert!(matches!(sticky_err, SourceSessionError::Protocol(_)));
    direct_transport.cleanup_all();

    // Also verify SourceElabSession keeps returning a latched error even if the worker exits
    // (closing the underlying elab session via FatalWorkerExit) until close() is called.
    write_file_atomic(
        &blobs_dir,
        "notif-00000001.json",
        good.to_json_string().as_bytes(),
    )
    .unwrap();
    write_file_atomic(&blobs_dir, "notif-00000002.json", b"{corrupt").unwrap();
    layer.backend_mut().push_event(BackendEvent::Finished {
        job,
        report: FinishReport::Failed(FailureReason::WorkerCrash),
    });
    let err1 = sess.poll(&mut layer).unwrap_err();
    assert!(matches!(err1, SourceSessionError::Protocol(_)));
    assert_eq!(sess.drain_notifications().len(), 1);
    let err2 = sess.poll(&mut layer).unwrap_err();
    assert_eq!(err2, err1);
    sess.close(&mut layer);
    assert!(sess.poll(&mut layer).is_ok());
    sess.cleanup_transport();
}

#[cfg(unix)]
mod unix_worker_tests {
    use super::*;
    use std::fs::{File, OpenOptions};
    use std::io::{self, BufRead, BufReader, BufWriter, Write};
    use std::os::unix::fs::PermissionsExt;
    use std::path::Path;
    use std::process::{Child, Command, Stdio};
    use std::time::{Duration, Instant};

    use krino_source::parse_json_bytes;

    struct FifoMockServer {
        script_path: PathBuf,
        to_mock: PathBuf,
        from_mock: PathBuf,
    }

    impl FifoMockServer {
        fn new(root: &Path, stderr_banner: Option<&str>) -> Self {
            let to_mock = root.join("to_mock.fifo");
            let from_mock = root.join("from_mock.fifo");
            let status = Command::new("mkfifo")
                .args([&to_mock, &from_mock])
                .status()
                .expect("run mkfifo");
            assert!(status.success(), "mkfifo failed: {status}");

            let script_path = root.join("mock-lean.sh");
            let mut script = String::from("#!/bin/sh\n");
            if let Some(banner) = stderr_banner {
                script.push_str(&format!("printf '%s\\n' '{banner}' >&2\n"));
            }
            script.push_str(&format!(
                "cat < \"{}\" &\nexec cat > \"{}\"\n",
                from_mock.display(),
                to_mock.display()
            ));
            fs::write(&script_path, script).unwrap();
            fs::set_permissions(&script_path, fs::Permissions::from_mode(0o700)).unwrap();
            Self {
                script_path,
                to_mock,
                from_mock,
            }
        }

        fn spawn_handler<F>(&self, handler: F) -> thread::JoinHandle<()>
        where
            F: FnOnce(&mut BufReader<File>, &mut BufWriter<File>) + Send + 'static,
        {
            let from_mock = self.from_mock.clone();
            let to_mock = self.to_mock.clone();
            thread::spawn(move || {
                let writer_file = OpenOptions::new()
                    .write(true)
                    .open(&from_mock)
                    .expect("open from_mock for write");
                let reader_file = File::open(&to_mock).expect("open to_mock for read");
                let mut reader = BufReader::new(reader_file);
                let mut writer = BufWriter::new(writer_file);
                handler(&mut reader, &mut writer);
            })
        }
    }

    fn read_raw_lsp_frame<R: BufRead>(reader: &mut R) -> io::Result<Option<Vec<u8>>> {
        let mut content_length: Option<usize> = None;
        let mut line = String::new();
        loop {
            line.clear();
            let n = reader.read_line(&mut line)?;
            if n == 0 {
                return Ok(None);
            }
            let trimmed = line.trim_end_matches(['\r', '\n']);
            if trimmed.is_empty() {
                break;
            }
            if let Some((k, v)) = trimmed.split_once(':')
                && k.trim().eq_ignore_ascii_case("content-length")
            {
                content_length = Some(v.trim().parse::<usize>().expect("valid content-length"));
            }
        }
        let len = content_length.expect("missing Content-Length");
        let mut body = vec![0u8; len];
        reader.read_exact(&mut body)?;
        Ok(Some(body))
    }

    fn send_raw_lsp_frame<W: Write>(writer: &mut W, body: &[u8]) -> io::Result<()> {
        write!(writer, "Content-Length: {}\r\n\r\n", body.len())?;
        writer.write_all(body)?;
        writer.flush()
    }

    fn extract_json_string_field(raw: &[u8], key: &str) -> String {
        let s = std::str::from_utf8(raw).expect("valid utf-8 json");
        let needle = format!("\"{key}\":\"");
        let start = s
            .find(&needle)
            .unwrap_or_else(|| panic!("missing field {needle}"))
            + needle.len();
        let bytes = s.as_bytes();
        let mut i = start;
        let mut out = String::new();
        while i < bytes.len() {
            let b = bytes[i];
            if b == b'"' {
                return out;
            }
            if b == b'\\' {
                i += 1;
                match bytes[i] {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'u' => {
                        let hex = std::str::from_utf8(&bytes[i + 1..i + 5]).unwrap();
                        let code = u32::from_str_radix(hex, 16).unwrap();
                        out.push(char::from_u32(code).unwrap());
                        i += 4;
                    }
                    other => panic!("unexpected escape \\{}", other as char),
                }
                i += 1;
            } else {
                let ch = s[i..].chars().next().unwrap();
                out.push(ch);
                i += ch.len_utf8();
            }
        }
        panic!("unterminated json string for key '{key}'");
    }

    fn write_sync_request(
        inc_dir: &Path,
        blobs: &BlobIncarnationDir,
        req_id: u64,
        version: u64,
        uri: &str,
        text: &str,
    ) {
        let src_desc = blobs.write_source_blob_named(req_id, text).unwrap();
        let req_desc = blobs
            .write_request_blob_named(
                req_id,
                &json_obj(vec![
                    ("op", JsonValue::String("sync".into())),
                    ("lsp_version", JsonValue::uint(version)),
                    ("uri", JsonValue::String(uri.into())),
                    ("text_blob", JsonValue::String(src_desc.encode())),
                ]),
            )
            .unwrap();
        write_file_atomic(
            inc_dir,
            &format!("req-{req_id}.txt"),
            format!(
                "id={req_id}\nsource={version}\npayload={}\n",
                req_desc.encode()
            )
            .as_bytes(),
        )
        .unwrap();
    }

    fn spawn_worker(inc_dir: &Path, blobs_dir: &Path, mock_lean: &Path) -> Child {
        Command::new(env!("CARGO_BIN_EXE_krino-source-worker"))
            .args([
                "--session-dir",
                &inc_dir.to_string_lossy(),
                "--blobs-dir",
                &blobs_dir.to_string_lossy(),
                "--lean-bin",
                &mock_lean.to_string_lossy(),
            ])
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn krino-source-worker")
    }

    fn wait_for_file(child: &mut Child, path: &Path, timeout: Duration) -> String {
        let deadline = Instant::now() + timeout;
        while Instant::now() < deadline && !path.exists() {
            assert!(
                child.try_wait().unwrap().is_none(),
                "worker exited unexpectedly while waiting for {}",
                path.display()
            );
            thread::sleep(Duration::from_millis(10));
        }
        fs::read_to_string(path).unwrap_or_else(|e| panic!("missing {}: {e}", path.display()))
    }

    fn parse_pid(resp: &str) -> String {
        resp.lines()
            .find_map(|l| l.strip_prefix("pid="))
            .expect("pid line")
            .to_owned()
    }

    fn make_padded_unit(prefix: &str, approx_bytes: usize) -> String {
        let line = format!("-- {prefix}_0123456789abcdef0123456789abcdef0123456789abcdef\n");
        let reps = approx_bytes / line.len();
        let mut s = String::with_capacity(reps * line.len() + 64);
        for _ in 0..reps {
            s.push_str(&line);
        }
        s.push_str(&format!("theorem {prefix}_ok : True := trivial\n"));
        s
    }

    #[test]
    fn worker_transfers_large_raw_source_blobs_over_1mib_and_near_4mib() {
        // Case 1: Two ~900 KiB units (~1.8 MiB assembled > 1 MiB JSON string limit),
        // followed by a v2 edit proving the worker stays alive on the same PID.
        {
            let u1 = make_padded_unit("big1", 900 * 1024);
            let u2 = make_padded_unit("big2", 900 * 1024);
            let p1 = make_test_problem(&[("u1", &u1), ("u2", &u2)]);
            let assembled1 = assemble_problem(&p1).unwrap();
            assert!(
                assembled1.text().len() > 1_800_000,
                "expected > 1.8 MiB assembled text, got {}",
                assembled1.text().len()
            );
            let p2 = make_test_problem(&[("u1", "theorem small : True := trivial\n")]);
            let assembled2 = assemble_problem(&p2).unwrap();

            let root = TempDir::new("worker-large-1800k");
            let inc_dir = root.0.join("inc-1");
            fs::create_dir_all(&inc_dir).unwrap();
            let mut blobs = BlobIncarnationDir::new(root.0.clone());
            let job = JobId::new(1).unwrap();
            let blobs_dir = blobs.prepare(job).unwrap();

            let mock = FifoMockServer::new(&root.0, None);
            let expected1 = assembled1.text().to_owned();
            let expected2 = assembled2.text().to_owned();
            let server_handle = mock.spawn_handler(move |r, w| {
                let init = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                assert_eq!(
                    init.get("method").and_then(JsonValue::as_str),
                    Some("initialize")
                );
                let init_id = init.get("id").and_then(JsonValue::as_u64).unwrap();
                send_raw_lsp_frame(
                    w,
                    format!(
                        r#"{{"jsonrpc":"2.0","id":{init_id},"result":{{"capabilities":{{}}}}}}"#
                    )
                    .as_bytes(),
                )
                .unwrap();

                let initialized =
                    parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                assert_eq!(
                    initialized.get("method").and_then(JsonValue::as_str),
                    Some("initialized")
                );

                // Receive > 1.8 MiB didOpen and verify byte-for-byte text equality.
                let open_raw = read_raw_lsp_frame(r).unwrap().unwrap();
                assert_eq!(
                    extract_json_string_field(&open_raw, "method"),
                    "textDocument/didOpen"
                );
                let got_text1 = extract_json_string_field(&open_raw, "text");
                assert_eq!(got_text1, expected1, "1.8 MiB didOpen text mismatch");

                let wait1 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                assert_eq!(
                    wait1.get("method").and_then(JsonValue::as_str),
                    Some("textDocument/waitForDiagnostics")
                );
                let w1_id = wait1.get("id").and_then(JsonValue::as_u64).unwrap();
                send_raw_lsp_frame(
                    w,
                    format!(r#"{{"jsonrpc":"2.0","id":{w1_id},"result":{{}}}}"#).as_bytes(),
                )
                .unwrap();

                // Receive v2 didChange and verify worker stayed alive.
                let change_raw = read_raw_lsp_frame(r).unwrap().unwrap();
                assert_eq!(
                    extract_json_string_field(&change_raw, "method"),
                    "textDocument/didChange"
                );
                assert_eq!(extract_json_string_field(&change_raw, "text"), expected2);

                let wait2 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                let w2_id = wait2.get("id").and_then(JsonValue::as_u64).unwrap();
                send_raw_lsp_frame(
                    w,
                    format!(r#"{{"jsonrpc":"2.0","id":{w2_id},"result":{{}}}}"#).as_bytes(),
                )
                .unwrap();
                while let Ok(Some(_)) = read_raw_lsp_frame(r) {}
            });

            write_sync_request(
                &inc_dir,
                &blobs,
                1,
                1,
                "file:///big.lean",
                assembled1.text(),
            );
            let mut child = spawn_worker(&inc_dir, &blobs_dir, &mock.script_path);
            let resp1 = wait_for_file(
                &mut child,
                &inc_dir.join("resp-1.txt"),
                Duration::from_secs(10),
            );
            assert!(resp1.contains("status=ok"), "resp1={resp1}");

            write_sync_request(
                &inc_dir,
                &blobs,
                2,
                2,
                "file:///big.lean",
                assembled2.text(),
            );
            let resp2 = wait_for_file(
                &mut child,
                &inc_dir.join("resp-2.txt"),
                Duration::from_secs(10),
            );
            assert!(resp2.contains("status=ok"), "resp2={resp2}");
            assert_eq!(parse_pid(&resp1), parse_pid(&resp2));

            write_file_atomic(&inc_dir, "shutdown.txt", b"shutdown\n").unwrap();
            let status = child.wait().expect("wait worker");
            assert!(status.success(), "expected clean shutdown, got {status}");
            server_handle.join().expect("mock server thread");
            blobs.finish(job);
        }

        // Case 2: Four ~990 KiB units (~3.96 MiB, near 4 MiB MAX_PROBLEM_BYTES).
        {
            let u1 = make_padded_unit("m1", 990 * 1024);
            let u2 = make_padded_unit("m2", 990 * 1024);
            let u3 = make_padded_unit("m3", 990 * 1024);
            let u4 = make_padded_unit("m4", 990 * 1024);
            let prob = make_test_problem(&[("u1", &u1), ("u2", &u2), ("u3", &u3), ("u4", &u4)]);
            let assembled = assemble_problem(&prob).unwrap();
            assert!(
                assembled.text().len() > 3_900_000
                    && assembled.text().len() <= MAX_ASSEMBLED_TEXT_BYTES,
                "expected ~3.96 MiB assembled text, got {}",
                assembled.text().len()
            );

            let root = TempDir::new("worker-large-4mib");
            let inc_dir = root.0.join("inc-1");
            fs::create_dir_all(&inc_dir).unwrap();
            let mut blobs = BlobIncarnationDir::new(root.0.clone());
            let job = JobId::new(1).unwrap();
            let blobs_dir = blobs.prepare(job).unwrap();

            let mock = FifoMockServer::new(&root.0, None);
            let expected = assembled.text().to_owned();
            let server_handle = mock.spawn_handler(move |r, w| {
                let init = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                let init_id = init.get("id").and_then(JsonValue::as_u64).unwrap();
                send_raw_lsp_frame(
                    w,
                    format!(
                        r#"{{"jsonrpc":"2.0","id":{init_id},"result":{{"capabilities":{{}}}}}}"#
                    )
                    .as_bytes(),
                )
                .unwrap();
                let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // initialized

                let open_raw = read_raw_lsp_frame(r).unwrap().unwrap();
                assert_eq!(
                    extract_json_string_field(&open_raw, "method"),
                    "textDocument/didOpen"
                );
                let got_text = extract_json_string_field(&open_raw, "text");
                assert_eq!(got_text, expected, "near-4 MiB didOpen text mismatch");

                let wait1 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                let w1_id = wait1.get("id").and_then(JsonValue::as_u64).unwrap();
                send_raw_lsp_frame(
                    w,
                    format!(r#"{{"jsonrpc":"2.0","id":{w1_id},"result":{{}}}}"#).as_bytes(),
                )
                .unwrap();
                while let Ok(Some(_)) = read_raw_lsp_frame(r) {}
            });

            write_sync_request(
                &inc_dir,
                &blobs,
                1,
                1,
                "file:///near4m.lean",
                assembled.text(),
            );
            let mut child = spawn_worker(&inc_dir, &blobs_dir, &mock.script_path);
            let resp1 = wait_for_file(
                &mut child,
                &inc_dir.join("resp-1.txt"),
                Duration::from_secs(15),
            );
            assert!(resp1.contains("status=ok"), "resp1={resp1}");

            write_file_atomic(&inc_dir, "shutdown.txt", b"shutdown\n").unwrap();
            let status = child.wait().expect("wait worker");
            assert!(status.success(), "expected clean shutdown, got {status}");
            server_handle.join().expect("mock server thread");
            blobs.finish(job);
        }
    }

    #[test]
    fn worker_skips_content_limit_frame_and_recovers_on_same_pid() {
        let root = TempDir::new("worker-limit-recover");
        let inc_dir = root.0.join("inc-1");
        fs::create_dir_all(&inc_dir).unwrap();
        let mut blobs = BlobIncarnationDir::new(root.0.clone());
        let job = JobId::new(1).unwrap();
        let blobs_dir = blobs.prepare(job).unwrap();

        let mock = FifoMockServer::new(&root.0, None);
        let server_handle = mock.spawn_handler(move |r, w| {
            // 1. Wait for initialize -> reply.
            let init = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
            let init_id = init.get("id").and_then(JsonValue::as_u64).unwrap();
            send_raw_lsp_frame(
                w,
                format!(r#"{{"jsonrpc":"2.0","id":{init_id},"result":{{"capabilities":{{}}}}}}"#)
                    .as_bytes(),
            )
            .unwrap();
            let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // initialized

            // 2. Wait for didOpen + waitForDiagnostics (v1), THEN emit > MAX_JSON_NODES frame + reply.
            let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // didOpen
            let wait1 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
            assert_eq!(
                wait1.get("method").and_then(JsonValue::as_str),
                Some("textDocument/waitForDiagnostics")
            );
            let w1_id = wait1.get("id").and_then(JsonValue::as_u64).unwrap();

            let mut over_body = String::from(
                r#"{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{"uri":"file:///w.lean","version":1,"diagnostics":["#,
            );
            for i in 0..262_150usize {
                if i > 0 {
                    over_body.push(',');
                }
                over_body.push('0');
            }
            over_body.push_str("]}}");
            send_raw_lsp_frame(w, over_body.as_bytes()).unwrap();
            send_raw_lsp_frame(
                w,
                format!(r#"{{"jsonrpc":"2.0","id":{w1_id},"result":{{}}}}"#).as_bytes(),
            )
            .unwrap();

            // 3. Wait for didChange + waitForDiagnostics (v2), THEN emit clean v2 diagnostics + reply.
            let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // didChange
            let wait2 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
            assert_eq!(
                wait2.get("method").and_then(JsonValue::as_str),
                Some("textDocument/waitForDiagnostics")
            );
            let w2_id = wait2.get("id").and_then(JsonValue::as_u64).unwrap();
            send_raw_lsp_frame(
                w,
                br#"{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{"uri":"file:///w.lean","version":2,"diagnostics":[]}}"#,
            )
            .unwrap();
            send_raw_lsp_frame(
                w,
                format!(r#"{{"jsonrpc":"2.0","id":{w2_id},"result":{{}}}}"#).as_bytes(),
            )
            .unwrap();
            while let Ok(Some(_)) = read_raw_lsp_frame(r) {}
        });

        write_sync_request(&inc_dir, &blobs, 1, 1, "file:///w.lean", "def huge := 1\n");
        let mut child = spawn_worker(&inc_dir, &blobs_dir, &mock.script_path);
        let resp1 = wait_for_file(
            &mut child,
            &inc_dir.join("resp-1.txt"),
            Duration::from_secs(10),
        );
        assert!(resp1.contains("status=ok"), "resp1={resp1}");

        write_sync_request(&inc_dir, &blobs, 2, 2, "file:///w.lean", "def short := 1\n");
        let resp2 = wait_for_file(
            &mut child,
            &inc_dir.join("resp-2.txt"),
            Duration::from_secs(10),
        );
        assert!(resp2.contains("status=ok"), "resp2={resp2}");
        assert_eq!(
            parse_pid(&resp1),
            parse_pid(&resp2),
            "v2 must elaborate on the same worker_pid without reopening the session"
        );

        let notifs = blobs.poll_notifications().unwrap();
        assert!(
            notifs.iter().any(|n| matches!(
                n,
                ServerNotification::Overflowed { method, .. } if method == "lsp_frame_limit"
            )),
            "expected ServerNotification::Overflowed(lsp_frame_limit), got: {notifs:?}"
        );
        assert!(
            notifs.iter().any(|n| matches!(
                n,
                ServerNotification::Diagnostics(d) if d.version == Some(2) && d.diagnostics.is_empty()
            )),
            "expected clean v2 diagnostics on same worker after skipping overflowed frame, got: {notifs:?}"
        );

        write_file_atomic(&inc_dir, "shutdown.txt", b"shutdown\n").unwrap();
        let status = child.wait().expect("wait worker");
        assert!(status.success(), "expected clean shutdown, got {status}");
        server_handle.join().expect("mock server thread");
        blobs.finish(job);
    }

    #[test]
    fn worker_coalesces_notifications_at_queue_cap_and_caps_frame_limit_sentinels() {
        let root = TempDir::new("worker-overflow-caps");
        let inc_dir = root.0.join("inc-1");
        fs::create_dir_all(&inc_dir).unwrap();
        let mut blobs = BlobIncarnationDir::new(root.0.clone());
        let job = JobId::new(1).unwrap();
        let blobs_dir = blobs.prepare(job).unwrap();

        let mock = FifoMockServer::new(&root.0, None);
        let server_handle = mock.spawn_handler(move |r, w| {
            let init = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
            let init_id = init.get("id").and_then(JsonValue::as_u64).unwrap();
            send_raw_lsp_frame(
                w,
                format!(r#"{{"jsonrpc":"2.0","id":{init_id},"result":{{"capabilities":{{}}}}}}"#)
                    .as_bytes(),
            )
            .unwrap();
            let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // initialized

            // Round 1: emit 300 consecutive depth-exceeded frames -> must coalesce into 1 fixed
            // sentinel file (never hitting the 256 notification scan ceiling).
            let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // didOpen
            let wait1 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
            let w1_id = wait1.get("id").and_then(JsonValue::as_u64).unwrap();
            let deep = format!("{}{}", "[".repeat(70), "]".repeat(70));
            for _ in 0..300 {
                send_raw_lsp_frame(w, deep.as_bytes()).unwrap();
            }
            send_raw_lsp_frame(
                w,
                format!(r#"{{"jsonrpc":"2.0","id":{w1_id},"result":{{}}}}"#).as_bytes(),
            )
            .unwrap();

            // Round 2: emit 200 progress notifications interleaved with 20 diagnostics while host
            // does NOT poll at all -> worker coalesces at 64 files and flushes final diagnostics
            // and progress before writing resp-2.txt (<= 66 files, zero Overflowed).
            let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // didChange
            let wait2 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
            let w2_id = wait2.get("id").and_then(JsonValue::as_u64).unwrap();
            let mut diag_idx = 0u32;
            for i in 0..200u32 {
                let prog = format!(
                    r#"{{"jsonrpc":"2.0","method":"$/lean/fileProgress","params":{{"textDocument":{{"uri":"file:///w.lean","version":2}},"processing":[{{"range":{{"start":{{"line":{i},"character":0}},"end":{{"line":{i},"character":1}}}},"kind":1}}]}}}}"#
                );
                send_raw_lsp_frame(w, prog.as_bytes()).unwrap();
                if (i + 1) % 10 == 0 {
                    diag_idx += 1;
                    let diag = format!(
                        r#"{{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{{"uri":"file:///w.lean","version":2,"diagnostics":[{{"range":{{"start":{{"line":0,"character":0}},"end":{{"line":0,"character":1}}}},"severity":1,"message":"diag-{diag_idx}"}}]}}}}"#
                    );
                    send_raw_lsp_frame(w, diag.as_bytes()).unwrap();
                }
            }
            send_raw_lsp_frame(
                w,
                format!(r#"{{"jsonrpc":"2.0","id":{w2_id},"result":{{}}}}"#).as_bytes(),
            )
            .unwrap();
            while let Ok(Some(_)) = read_raw_lsp_frame(r) {}
        });

        write_sync_request(&inc_dir, &blobs, 1, 1, "file:///w.lean", "def a := 1\n");
        let mut child = spawn_worker(&inc_dir, &blobs_dir, &mock.script_path);
        let resp1 = wait_for_file(
            &mut child,
            &inc_dir.join("resp-1.txt"),
            Duration::from_secs(10),
        );
        assert!(resp1.contains("status=ok"), "resp1={resp1}");

        // Poll after 300 consecutive content-limit frames must succeed cleanly with 1 sentinel.
        let notifs1 = blobs.poll_notifications().unwrap();
        assert_eq!(
            notifs1,
            vec![ServerNotification::Overflowed {
                method: "lsp_frame_limit".to_owned(),
                bytes: 0,
            }]
        );

        write_sync_request(&inc_dir, &blobs, 2, 2, "file:///w.lean", "def b := 2\n");
        let resp2 = wait_for_file(
            &mut child,
            &inc_dir.join("resp-2.txt"),
            Duration::from_secs(10),
        );
        assert!(resp2.contains("status=ok"), "resp2={resp2}");

        let notif_file_count = fs::read_dir(&blobs_dir)
            .unwrap()
            .flatten()
            .filter(|e| {
                let s = e.file_name();
                let s = s.to_string_lossy();
                s.starts_with("notif-") && s.ends_with(".json")
            })
            .count();
        assert!(
            notif_file_count <= 66,
            "expected at most 66 notification files on disk, got {notif_file_count}"
        );

        let notifs2 = blobs.poll_notifications().unwrap();
        assert!(
            !notifs2
                .iter()
                .any(|n| matches!(n, ServerNotification::Overflowed { .. })),
            "coalesced notifications must not emit Overflowed, got: {notifs2:?}"
        );
        let last_diag = notifs2.iter().rev().find_map(|n| match n {
            ServerNotification::Diagnostics(d) => Some(d),
            _ => None,
        });
        assert_eq!(
            last_diag
                .and_then(|d| d.diagnostics.first())
                .map(|d| d.message.as_str()),
            Some("diag-20"),
            "expected final coalesced diagnostics 'diag-20', got: {last_diag:?}"
        );
        let last_prog = notifs2.iter().rev().find_map(|n| match n {
            ServerNotification::Progress(p) => Some(p),
            _ => None,
        });
        assert_eq!(
            last_prog
                .and_then(|p| p.processing.first())
                .map(|r| r.range.start.line),
            Some(199),
            "expected final coalesced progress line 199, got: {last_prog:?}"
        );

        write_file_atomic(&inc_dir, "shutdown.txt", b"shutdown\n").unwrap();
        let status = child.wait().expect("wait worker");
        assert!(status.success(), "expected clean shutdown, got {status}");
        server_handle.join().expect("mock server thread");
        blobs.finish(job);
    }

    #[test]
    fn worker_exits_promptly_when_grandchild_holds_stderr_open() {
        let root = TempDir::new("worker-stderr-grandchild");
        let inc_dir = root.0.join("inc-1");
        fs::create_dir_all(&inc_dir).unwrap();
        let mut blobs = BlobIncarnationDir::new(root.0.clone());
        let job = JobId::new(1).unwrap();
        let blobs_dir = blobs.prepare(job).unwrap();

        let sleep_pid_path = root.0.join("sleep.pid");
        let mock_lean = root.0.join("mock-lean-grandchild.sh");
        let script = format!(
            "#!/bin/sh\nsleep 30 &\necho $! > \"{}\"\nprintf 'child-dying-stderr\\n' >&2\nexit 1\n",
            sleep_pid_path.display()
        );
        fs::write(&mock_lean, script).unwrap();
        fs::set_permissions(&mock_lean, fs::Permissions::from_mode(0o700)).unwrap();

        let start = Instant::now();
        let out = Command::new(env!("CARGO_BIN_EXE_krino-source-worker"))
            .args([
                "--session-dir",
                &inc_dir.to_string_lossy(),
                "--blobs-dir",
                &blobs_dir.to_string_lossy(),
                "--lean-bin",
                &mock_lean.to_string_lossy(),
            ])
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output()
            .expect("run krino-source-worker");
        let elapsed = start.elapsed();

        if let Ok(pid_str) = fs::read_to_string(&sleep_pid_path)
            && !pid_str.trim().is_empty()
        {
            let _ = Command::new("kill").arg(pid_str.trim()).status();
        }

        assert!(
            !out.status.success(),
            "worker must exit non-zero when child dies before initialize"
        );
        assert!(
            elapsed < Duration::from_secs(5),
            "worker stalled waiting on grandchild stderr for {} ms",
            elapsed.as_millis()
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("child-dying-stderr"),
            "expected captured child stderr snippet before timeout, got: {stderr}"
        );
        blobs.finish(job);
    }

    #[test]
    fn worker_distinguishes_jsonrpc_requests_and_rejects_initialize_error() {
        // Sub-case A: server-to-client requests colliding with client IDs 1 and 2 must be
        // replied with -32601 and never treated as initialize or waitForDiagnostics responses.
        {
            let root = TempDir::new("worker-rpc-disambig");
            let inc_dir = root.0.join("inc-1");
            fs::create_dir_all(&inc_dir).unwrap();
            let mut blobs = BlobIncarnationDir::new(root.0.clone());
            let job = JobId::new(1).unwrap();
            let blobs_dir = blobs.prepare(job).unwrap();

            let mock = FifoMockServer::new(&root.0, None);
            let server_handle = mock.spawn_handler(move |r, w| {
                let init = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                let init_id = init.get("id").and_then(JsonValue::as_u64).unwrap();
                assert_eq!(init_id, 1);

                // Send colliding server->client request with id=1 before initialize response.
                send_raw_lsp_frame(
                    w,
                    br#"{"jsonrpc":"2.0","id":1,"method":"client/registerCapability","params":{}}"#,
                )
                .unwrap();
                let reply1 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                assert_eq!(reply1.get("id").and_then(JsonValue::as_u64), Some(1));
                assert_eq!(
                    reply1
                        .get("error")
                        .and_then(|e| e.get("code"))
                        .and_then(JsonValue::as_i64),
                    Some(-32601)
                );

                // Now send real initialize response.
                send_raw_lsp_frame(
                    w,
                    br#"{"jsonrpc":"2.0","id":1,"result":{"capabilities":{}}}"#,
                )
                .unwrap();
                let initialized =
                    parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                assert_eq!(
                    initialized.get("method").and_then(JsonValue::as_str),
                    Some("initialized")
                );

                let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // didOpen
                let wait1 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                let w1_id = wait1.get("id").and_then(JsonValue::as_u64).unwrap();
                assert_eq!(w1_id, 2);

                // Send colliding server->client request with id=2 while waitForDiagnostics is active.
                send_raw_lsp_frame(
                    w,
                    br#"{"jsonrpc":"2.0","id":2,"method":"window/workDoneProgress/create","params":{"token":"t"}}"#,
                )
                .unwrap();
                let reply2 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                assert_eq!(reply2.get("id").and_then(JsonValue::as_u64), Some(2));
                assert_eq!(
                    reply2
                        .get("error")
                        .and_then(|e| e.get("code"))
                        .and_then(JsonValue::as_i64),
                    Some(-32601)
                );

                // Finally send the real waitForDiagnostics response carrying a marker result.
                send_raw_lsp_frame(
                    w,
                    br#"{"jsonrpc":"2.0","id":2,"result":{"marker":"real_wait"}}"#,
                )
                .unwrap();
                while let Ok(Some(_)) = read_raw_lsp_frame(r) {}
            });

            write_sync_request(&inc_dir, &blobs, 1, 1, "file:///w.lean", "def a := 1\n");
            let mut child = spawn_worker(&inc_dir, &blobs_dir, &mock.script_path);
            let resp1 = wait_for_file(
                &mut child,
                &inc_dir.join("resp-1.txt"),
                Duration::from_secs(10),
            );
            assert!(resp1.contains("status=ok"), "resp1={resp1}");
            let payload_line = resp1
                .lines()
                .find_map(|l| l.strip_prefix("payload="))
                .expect("payload line");
            let desc = BlobDescriptor::decode(payload_line).unwrap();
            let body = read_verified_blob(&blobs_dir, &desc, 4096).unwrap();
            assert_eq!(
                body.get("result")
                    .and_then(|r| r.get("marker"))
                    .and_then(JsonValue::as_str),
                Some("real_wait"),
                "worker must complete only on real JSON-RPC response, got: {body:?}"
            );

            write_file_atomic(&inc_dir, "shutdown.txt", b"shutdown\n").unwrap();
            let status = child.wait().expect("wait worker");
            assert!(status.success(), "expected clean shutdown, got {status}");
            server_handle.join().expect("mock server thread");
            blobs.finish(job);
        }

        // Sub-case B: initialize response containing a non-null error exits worker non-zero and
        // attaches escaped stderr from the child server.
        {
            let root = TempDir::new("worker-init-err");
            let inc_dir = root.0.join("inc-1");
            fs::create_dir_all(&inc_dir).unwrap();
            let mut blobs = BlobIncarnationDir::new(root.0.clone());
            let job = JobId::new(1).unwrap();
            let blobs_dir = blobs.prepare(job).unwrap();

            let mock = FifoMockServer::new(&root.0, Some("mock-lean-init-stderr"));
            let server_handle = mock.spawn_handler(move |r, w| {
                let init = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                let init_id = init.get("id").and_then(JsonValue::as_u64).unwrap();
                send_raw_lsp_frame(
                    w,
                    format!(
                        r#"{{"jsonrpc":"2.0","id":{init_id},"error":{{"code":-32600,"message":"init rejected"}}}}"#
                    )
                    .as_bytes(),
                )
                .unwrap();
                // Drain until worker kills/closes pipe.
                let _ = read_raw_lsp_frame(r);
            });

            let out = Command::new(env!("CARGO_BIN_EXE_krino-source-worker"))
                .args([
                    "--session-dir",
                    &inc_dir.to_string_lossy(),
                    "--blobs-dir",
                    &blobs_dir.to_string_lossy(),
                    "--lean-bin",
                    &mock.script_path.to_string_lossy(),
                ])
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .output()
                .expect("run krino-source-worker");

            assert!(
                !out.status.success(),
                "initialize error must exit worker non-zero"
            );
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains("initialize returned error"),
                "expected initialize error stderr, got: {stderr}"
            );
            assert!(
                stderr.contains("lean stderr: mock-lean-init-stderr"),
                "expected escaped child stderr snippet, got: {stderr}"
            );
            server_handle.join().expect("mock server thread");
            blobs.finish(job);
        }
    }

    #[test]
    fn worker_exits_nonzero_on_notification_write_failure() {
        let root = TempDir::new("worker-write-fail");
        let inc_dir = root.0.join("inc-1");
        fs::create_dir_all(&inc_dir).unwrap();
        let mut blobs = BlobIncarnationDir::new(root.0.clone());
        let job = JobId::new(1).unwrap();
        let blobs_dir = blobs.prepare(job).unwrap();

        // Block write_file_atomic("notif-00000001.json") reliably even when running as root by
        // placing a directory at the temporary path notif-00000001.json.tmp.
        fs::create_dir(blobs_dir.join("notif-00000001.json.tmp")).unwrap();

        let mock = FifoMockServer::new(&root.0, None);
        let server_handle = mock.spawn_handler(move |r, w| {
            let init = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
            let init_id = init.get("id").and_then(JsonValue::as_u64).unwrap();
            send_raw_lsp_frame(
                w,
                format!(r#"{{"jsonrpc":"2.0","id":{init_id},"result":{{"capabilities":{{}}}}}}"#)
                    .as_bytes(),
            )
            .unwrap();
            let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // initialized
            let _ = send_raw_lsp_frame(
                w,
                br#"{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{"uri":"file:///w.lean","version":1,"diagnostics":[]}}"#,
            );
            let _ = read_raw_lsp_frame(r);
        });

        let out = Command::new(env!("CARGO_BIN_EXE_krino-source-worker"))
            .args([
                "--session-dir",
                &inc_dir.to_string_lossy(),
                "--blobs-dir",
                &blobs_dir.to_string_lossy(),
                "--lean-bin",
                &mock.script_path.to_string_lossy(),
            ])
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output()
            .expect("run krino-source-worker");

        assert!(
            !out.status.success(),
            "notification write failure must exit worker non-zero instead of silently dropping"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("write notification"),
            "expected write notification error on stderr, got: {stderr}"
        );
        server_handle.join().expect("mock server thread");
        blobs.finish(job);
    }

    #[test]
    fn worker_exits_nonzero_on_bad_frame_header() {
        let root = TempDir::new("worker-bad-hdr");
        let inc_dir = root.0.join("inc-1");
        fs::create_dir_all(&inc_dir).unwrap();
        let mut blobs = BlobIncarnationDir::new(root.0.clone());
        let job = JobId::new(1).unwrap();
        let blobs_dir = blobs.prepare(job).unwrap();

        let init_body = r#"{"jsonrpc":"2.0","id":1,"result":{"capabilities":{}}}"#;
        let frames_path = root.0.join("frames.bin");
        fs::write(
            &frames_path,
            format!(
                "Content-Length: {}\r\n\r\n{}MalformedHeaderWithoutColon\r\n\r\n",
                init_body.len(),
                init_body
            ),
        )
        .unwrap();

        let mock_lean = root.0.join("mock-lean.sh");
        let script = format!(
            "#!/bin/sh\ncat \"{}\"\ncat >/dev/null\n",
            frames_path.display()
        );
        fs::write(&mock_lean, script).unwrap();
        fs::set_permissions(&mock_lean, fs::Permissions::from_mode(0o700)).unwrap();

        let out = Command::new(env!("CARGO_BIN_EXE_krino-source-worker"))
            .args([
                "--session-dir",
                &inc_dir.to_string_lossy(),
                "--blobs-dir",
                &blobs_dir.to_string_lossy(),
                "--lean-bin",
                &mock_lean.to_string_lossy(),
            ])
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output()
            .expect("run krino-source-worker");

        assert!(
            !out.status.success(),
            "bad LSP frame header must terminate worker non-zero so the session closes via FatalWorkerExit and the caller opens a new one"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("LSP stream framing error"),
            "expected framing error stderr, got: {stderr}"
        );
        blobs.finish(job);
    }
}
