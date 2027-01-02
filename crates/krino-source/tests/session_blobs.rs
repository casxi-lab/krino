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
    ElabSessionConfig, ElabSessionError, ElabTransport, FailureReason, FinishReport, JobBudget,
    JobId, JobLayer, ManualClock, SessionCloseReason, SnapshotDigest,
};
use krino_source::{
    BlobDescriptor, BlobIncarnationDir, JsonValue, LATEST_SOURCE_VERSION_FILE,
    MAX_ASSEMBLED_TEXT_BYTES, MAX_BLOB_FILES, MAX_LSP_FRAME_BYTES, MAX_NOTIFICATION_FILE_BYTES,
    NormalizedSource, ProblemHeader, ProblemSnapshot, ProblemUnit, ServerNotification,
    SettledSourceResponse, SourceElabSession, SourceElabTransport, SourceSessionError,
    assemble_problem, estimated_sync_lsp_frame_len,
    lsp::{
        build_did_change_full_notification, build_did_open_notification, build_initialize_request,
        json_obj,
    },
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
fn readonly_requests_validate_lsp_version_bounds() {
    let (mut layer, mut sess, _job) = open_controllable_session("krino-source-ro-ver");

    // Before any edit (current == 0), both read-only requests reject all versions.
    assert_eq!(
        sess.request_document_symbols(&mut layer, 0),
        Err(SourceSessionError::InvalidRequestVersion {
            op: "document_symbols",
            requested: 0,
            current: 0,
        })
    );
    assert_eq!(
        sess.request_document_symbols(&mut layer, 1),
        Err(SourceSessionError::InvalidRequestVersion {
            op: "document_symbols",
            requested: 1,
            current: 0,
        })
    );
    assert_eq!(
        sess.request_wait_diagnostics(&mut layer, 0),
        Err(SourceSessionError::InvalidRequestVersion {
            op: "wait_diagnostics",
            requested: 0,
            current: 0,
        })
    );
    assert_eq!(
        sess.request_wait_diagnostics(&mut layer, 1),
        Err(SourceSessionError::InvalidRequestVersion {
            op: "wait_diagnostics",
            requested: 1,
            current: 0,
        })
    );

    let p1 = make_test_problem(&[("u1", "theorem v1 : True := trivial\n")]);
    let p2 = make_test_problem(&[("u1", "theorem v2 : True := trivial\n")]);
    let s1 = sess.apply_source_edit(&mut layer, &p1).unwrap();
    assert_eq!(s1.source_version, 1);
    let s2 = sess.apply_source_edit(&mut layer, &p2).unwrap();
    assert_eq!(s2.source_version, 2);

    // `document_symbols` MUST match current == 2 strictly.
    for bad in [-1, 0, 1, 3] {
        assert_eq!(
            sess.request_document_symbols(&mut layer, bad),
            Err(SourceSessionError::InvalidRequestVersion {
                op: "document_symbols",
                requested: bad,
                current: 2,
            })
        );
    }
    assert!(sess.request_document_symbols(&mut layer, 2).is_ok());

    // `wait_diagnostics` MUST lie within 1..=2.
    for bad in [-1, 0, 3] {
        assert_eq!(
            sess.request_wait_diagnostics(&mut layer, bad),
            Err(SourceSessionError::InvalidRequestVersion {
                op: "wait_diagnostics",
                requested: bad,
                current: 2,
            })
        );
    }
    assert!(sess.request_wait_diagnostics(&mut layer, 1).is_ok());
    assert!(sess.request_wait_diagnostics(&mut layer, 2).is_ok());

    sess.close(&mut layer);
    let _ = sess.cleanup_transport();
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
    assert!(sess.cleanup_transport().is_empty());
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
    assert!(sess.cleanup_transport().is_empty());
}

#[test]
fn estimated_sync_lsp_frame_len_matches_serializer_and_exact_16mib_boundary() {
    let uri = "file:///Problem.lean";
    let mut samples = vec![
        String::new(),
        "theorem ok : True := trivial\n".to_owned(),
        "quote\"backslash\\bs\u{0008}ff\u{000C}nl\ncr\rtab\t".to_owned(),
        "utf8: café → ∀ α, α = α 🦀\n".to_owned(),
    ];
    let mut all_c0 = String::new();
    for b in 0u8..0x20 {
        all_c0.push(b as char);
    }
    samples.push(all_c0);

    for (idx, text) in samples.iter().enumerate() {
        let ver = (idx + 1) as u64;
        let open_len = build_did_open_notification(uri, ver as i64, text)
            .to_json_string()
            .len();
        let change_len = build_did_change_full_notification(uri, ver as i64, text)
            .to_json_string()
            .len();
        assert_eq!(
            estimated_sync_lsp_frame_len(uri, ver, text),
            open_len.max(change_len),
            "estimated_sync_lsp_frame_len mismatch on sample {idx}"
        );
    }

    // Construct a problem whose estimated LSP frame length equals MAX_LSP_FRAME_BYTES to the
    // exact byte, then add a single ASCII byte to cross MAX_LSP_FRAME_BYTES + 1.
    let mut ctrl_unit = String::with_capacity(925_700);
    for _ in 0..226 {
        for _ in 0..4095 {
            ctrl_unit.push('\x01');
        }
        ctrl_unit.push('\n');
    }
    let mut u3_base = String::with_capacity(900_000);
    for _ in 0..200 {
        for _ in 0..4095 {
            u3_base.push('\x01');
        }
        u3_base.push('\n');
    }
    loop {
        let probe = make_test_problem(&[("u1", &ctrl_unit), ("u2", &ctrl_unit), ("u3", &u3_base)]);
        let asm = assemble_problem(&probe).unwrap();
        let est = estimated_sync_lsp_frame_len(uri, 1, asm.text());
        if MAX_LSP_FRAME_BYTES - est < 25_000 {
            break;
        }
        for _ in 0..4095 {
            u3_base.push('\x01');
        }
        u3_base.push('\n');
    }
    loop {
        let probe = make_test_problem(&[("u1", &ctrl_unit), ("u2", &ctrl_unit), ("u3", &u3_base)]);
        let asm = assemble_problem(&probe).unwrap();
        let est = estimated_sync_lsp_frame_len(uri, 1, asm.text());
        if MAX_LSP_FRAME_BYTES - est < 3_000 {
            break;
        }
        for _ in 0..400 {
            u3_base.push('\x01');
        }
        u3_base.push('\n');
    }
    let probe = make_test_problem(&[("u1", &ctrl_unit), ("u2", &ctrl_unit), ("u3", &u3_base)]);
    let deficit = MAX_LSP_FRAME_BYTES
        - estimated_sync_lsp_frame_len(uri, 1, assemble_problem(&probe).unwrap().text());
    // End u3 with `\n` (2 JSON-escaped bytes) so assemble_problem does not append a synthetic `\n`.
    let mut u3_exact = u3_base.clone();
    for _ in 0..(deficit - 2) {
        u3_exact.push('a');
    }
    u3_exact.push('\n');
    let mut u3_over = u3_base;
    for _ in 0..(deficit - 1) {
        u3_over.push('a');
    }
    u3_over.push('\n');

    let exact_prob =
        make_test_problem(&[("u1", &ctrl_unit), ("u2", &ctrl_unit), ("u3", &u3_exact)]);
    let over_prob = make_test_problem(&[("u1", &ctrl_unit), ("u2", &ctrl_unit), ("u3", &u3_over)]);
    assert_eq!(
        estimated_sync_lsp_frame_len(uri, 1, assemble_problem(&exact_prob).unwrap().text()),
        MAX_LSP_FRAME_BYTES
    );
    assert_eq!(
        estimated_sync_lsp_frame_len(uri, 1, assemble_problem(&over_prob).unwrap().text()),
        MAX_LSP_FRAME_BYTES + 1
    );

    let (mut layer, mut sess, _job) = open_controllable_session("krino-source-exact-16mib");
    let over_err = sess.apply_source_edit(&mut layer, &over_prob).unwrap_err();
    assert!(
        matches!(over_err, SourceSessionError::BlobLimitExceeded(_)),
        "expected MAX_LSP_FRAME_BYTES + 1 rejection, got: {over_err:?}"
    );
    let exact_sub = sess
        .apply_source_edit(&mut layer, &exact_prob)
        .expect("exact MAX_LSP_FRAME_BYTES must be accepted");
    assert_eq!(exact_sub.source_version, 1);
    assert!(sess.cleanup_transport().is_empty());
}

#[test]
fn untrusted_error_strings_and_overflow_method_are_escaped_and_truncated() {
    let payload = format!("\x1b[31m{}", "X".repeat(200));

    // 1. BlobDescriptor::decode escapes and bounds untrusted descriptor text.
    let desc_err = BlobDescriptor::decode(&payload).unwrap_err().to_string();
    assert!(!desc_err.contains('\x1b'), "raw ESC leaked: {desc_err:?}");
    assert!(
        desc_err.contains("\\u{1b}"),
        "expected escaped ESC: {desc_err}"
    );
    assert!(desc_err.contains("..."), "expected truncation: {desc_err}");
    assert!(
        desc_err.len() < 160,
        "unbounded error length: {}",
        desc_err.len()
    );

    // 2. Unknown notification method and Overflowed.method are escaped and bounded.
    let root = TempDir::new("escape-notifs");
    let mut blobs = BlobIncarnationDir::new(root.0.clone());
    let job = JobId::new(1).unwrap();
    let dir = blobs.prepare(job).unwrap();

    let overflow_json = json_obj(vec![
        ("overflow", JsonValue::Bool(true)),
        ("method", JsonValue::String(payload.clone())),
        ("bytes", JsonValue::uint(999)),
    ]);
    write_file_atomic(
        &dir,
        "notif-00000001.json",
        overflow_json.to_json_string().as_bytes(),
    )
    .unwrap();
    let drained = blobs.poll_notifications().unwrap();
    assert_eq!(drained.len(), 1);
    match &drained[0] {
        ServerNotification::Overflowed {
            method,
            version,
            bytes,
        } => {
            assert_eq!(*version, None);
            assert_eq!(*bytes, 999);
            assert!(!method.contains('\x1b'), "raw ESC in Overflowed.method");
            assert!(method.contains("\\u{1b}"), "expected escaped ESC: {method}");
            assert!(method.contains("..."), "expected truncation: {method}");
            assert!(method.len() <= 67);
        }
        other => panic!("expected Overflowed, got {other:?}"),
    }

    let unknown_notif = json_obj(vec![
        ("method", JsonValue::String(payload.clone())),
        ("params", json_obj(vec![])),
    ]);
    write_file_atomic(
        &dir,
        "notif-00000002.json",
        unknown_notif.to_json_string().as_bytes(),
    )
    .unwrap();
    let unk_err = blobs.poll_notifications().unwrap_err().to_string();
    assert!(!unk_err.contains('\x1b'), "raw ESC leaked: {unk_err:?}");
    assert!(
        unk_err.contains("\\u{1b}"),
        "expected escaped ESC: {unk_err}"
    );
    assert!(unk_err.contains("..."), "expected truncation: {unk_err}");
    assert!(unk_err.len() < 160);

    blobs.finish(job);

    // 3. Malformed resp-1.txt line from inner HostElabTransport is debug-escaped and bounded
    //    to 256 bytes while preserving both the filename and error kind in Failed(msg).
    let (mut layer, mut sess, sjob) = open_controllable_session("krino-source-escape-resp");
    let prob = make_test_problem(&[("u1", "theorem ok : True := trivial\n")]);
    let sub = sess.apply_source_edit(&mut layer, &prob).unwrap();
    let inc_dir = sess.transport().root().join(format!("inc-{}", sjob.get()));
    let evil_resp_line = format!("\x1b[31m{}\n", "Z".repeat(400));
    write_file_atomic(
        &inc_dir,
        &format!("resp-{}.txt", sub.request_id.get()),
        evil_resp_line.as_bytes(),
    )
    .unwrap();
    sess.poll(&mut layer).unwrap();
    let settled = sess.drain_settled();
    assert_eq!(settled.len(), 1);
    match &settled[0].outcome {
        ElabRequestOutcome::Failed(msg) => {
            assert!(!msg.contains('\x1b'), "raw ESC leaked in Failed: {msg:?}");
            assert!(msg.contains("\\u{1b}"), "expected escaped ESC: {msg}");
            assert!(msg.contains("..."), "expected truncation: {msg}");
            assert!(
                msg.len() <= 265,
                "unbounded Failed length ({}): {msg}",
                msg.len()
            );
            assert!(
                msg.contains(&format!("resp-{}.txt", sub.request_id.get())),
                "filename truncated away: {msg}"
            );
            assert!(
                msg.contains("malformed response line"),
                "error kind truncated away: {msg}"
            );
        }
        other => panic!("expected Failed outcome for malformed resp file, got: {other:?}"),
    }
    sess.close(&mut layer);
    assert!(sess.cleanup_transport().is_empty());
}

#[test]
fn read_side_security_rejects_bad_names_lengths_symlinks_and_preexisting_dir() {
    // 1. Table-driven BlobDescriptor::decode rejections (path traversal, separators,
    //    leading dots, colons, overlong names, malformed version/sha256).
    let good_sha = "a".repeat(64);
    let long_name = "a".repeat(129);
    let bad_names = [
        "../escape",
        "a/b.json",
        "a\\b.json",
        ".hidden",
        "bad:name.json",
        "",
        long_name.as_str(),
    ];
    for name in bad_names {
        let raw = format!("v1:req:{name}:10:{good_sha}");
        assert!(
            matches!(
                BlobDescriptor::decode(&raw),
                Err(SourceSessionError::Protocol(_))
            ),
            "expected Protocol error for unsafe blob filename {name:?}"
        );
    }
    assert!(matches!(
        BlobDescriptor::decode(&format!("v2:req:ok.json:10:{good_sha}")),
        Err(SourceSessionError::Protocol(_))
    ));
    assert!(matches!(
        BlobDescriptor::decode("v1:req:ok.json:10:not-a-sha"),
        Err(SourceSessionError::Protocol(_))
    ));
    for bad_kind in ["", "evil", "\x1b", "other"] {
        assert!(
            matches!(
                BlobDescriptor::decode(&format!("v1:{bad_kind}:ok.json:10:{good_sha}")),
                Err(SourceSessionError::Protocol(_))
            ),
            "expected Protocol error for invalid descriptor kind {bad_kind:?}"
        );
    }

    // 2. read_verified_raw_bytes rejects byte_len > max_bytes and wrong byte_len even with
    //    matching SHA-256 on disk.
    let root = TempDir::new("read-sec");
    let mut blobs = BlobIncarnationDir::new(root.0.clone());
    let job1 = JobId::new(1).unwrap();
    let dir = blobs.prepare(job1).unwrap();
    let src_desc = blobs.write_source_blob_named(1, "hello world").unwrap();
    assert!(matches!(
        read_verified_raw_bytes(&dir, &src_desc, src_desc.byte_len - 1),
        Err(SourceSessionError::BlobLimitExceeded(_))
    ));
    let mut wrong_len_desc = src_desc.clone();
    wrong_len_desc.byte_len += 1;
    assert!(matches!(
        read_verified_raw_bytes(&dir, &wrong_len_desc, 4096),
        Err(SourceSessionError::Protocol(_))
    ));

    // 3. BlobIncarnationDir::prepare rejects pre-existing directory or regular file.
    let pre_dir_job = JobId::new(2).unwrap();
    fs::create_dir(root.0.join("blobs-inc-2")).unwrap();
    let mut blobs2 = BlobIncarnationDir::new(root.0.clone());
    assert!(matches!(
        blobs2.prepare(pre_dir_job),
        Err(SourceSessionError::Protocol(_))
    ));
    let pre_file_job = JobId::new(3).unwrap();
    fs::write(root.0.join("blobs-inc-3"), b"not a dir").unwrap();
    assert!(matches!(
        blobs2.prepare(pre_file_job),
        Err(SourceSessionError::Protocol(_))
    ));

    // 4. Unix symlink rejections: blob symlink (with real target SHA-256 so a symlink-following
    //    read would return Ok), pre-existing dir symlink, and notification symlink (pointing to
    //    valid publishDiagnostics JSON so a symlink-following read would emit a notification).
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let outside = TempDir::new("read-sec-outside");
        let valid_notif_json = json_obj(vec![
            (
                "method",
                JsonValue::String("textDocument/publishDiagnostics".into()),
            ),
            (
                "params",
                json_obj(vec![
                    ("uri", JsonValue::String("file:///secret.lean".into())),
                    ("version", JsonValue::int(1)),
                    ("diagnostics", JsonValue::Array(vec![])),
                ]),
            ),
        ])
        .to_json_string();
        // Compute exact SHA-256 of valid_notif_json via BlobIncarnationDir in outside temp dir.
        let mut outside_blobs = BlobIncarnationDir::new(outside.0.clone());
        let out_job = JobId::new(99).unwrap();
        let out_dir = outside_blobs.prepare(out_job).unwrap();
        let real_desc = outside_blobs
            .write_source_blob_named(1, &valid_notif_json)
            .unwrap();
        let secret_path = outside.0.join("secret.json");
        fs::copy(out_dir.join(&real_desc.filename), &secret_path).unwrap();
        outside_blobs.finish(out_job);

        let link_blob = dir.join("sym-blob.txt");
        symlink(&secret_path, &link_blob).unwrap();
        let sym_desc = BlobDescriptor {
            kind: "src".to_owned(),
            filename: "sym-blob.txt".to_owned(),
            byte_len: real_desc.byte_len,
            sha256_hex: real_desc.sha256_hex,
        };
        let blob_sym_err = read_verified_raw_bytes(&dir, &sym_desc, 4096).unwrap_err();
        assert!(
            matches!(
                &blob_sym_err,
                SourceSessionError::Protocol(msg) if msg.contains("not a regular file")
            ),
            "expected Protocol('not a regular file') on blob symlink, got: {blob_sym_err:?}"
        );
        assert_eq!(fs::read_to_string(&secret_path).unwrap(), valid_notif_json);

        let pre_sym_job = JobId::new(4).unwrap();
        symlink(&outside.0, root.0.join("blobs-inc-4")).unwrap();
        assert!(matches!(
            blobs2.prepare(pre_sym_job),
            Err(SourceSessionError::Protocol(_))
        ));

        let (mut layer, mut sess, _sjob) = open_controllable_session("krino-source-sym-notif");
        let sblobs = sess.transport().blobs().active_dir().unwrap().to_path_buf();
        symlink(&secret_path, sblobs.join("notif-00000001.json")).unwrap();
        let err1 = sess.poll(&mut layer).unwrap_err();
        assert!(
            matches!(
                &err1,
                SourceSessionError::Protocol(msg) if msg.contains("not a regular file")
            ),
            "expected Protocol('not a regular file') on notification symlink, got: {err1:?}"
        );
        assert!(
            sess.drain_notifications().is_empty(),
            "symlink notification target must not be parsed or delivered"
        );
        let err2 = sess.poll(&mut layer).unwrap_err();
        assert_eq!(err2, err1, "symlink notification error must latch");
        assert!(
            secret_path.exists() && fs::read_to_string(&secret_path).unwrap() == valid_notif_json,
            "symlink notification target must neither be read nor deleted"
        );
        sess.close(&mut layer);
        assert!(sess.cleanup_transport().is_empty());
    }

    blobs.finish(job1);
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

    // 2b. Active request ID 2 with valid resp-blob-2.json on disk, but descriptor kind == "req"
    //     (!= "resp") -> ProtocolError("unexpected kind"), blob not accepted or deleted.
    let req2 = krino_job::ElabRequest {
        id: ElabRequestId::new(2).unwrap(),
        source_version: 2,
        payload: "req".to_owned(),
    };
    transport.send_request(&req2).unwrap();
    let mut wrong_kind_desc = write_response_blob(
        &blobs_dir,
        2,
        &json_obj(vec![("ok", JsonValue::Bool(true))]),
    )
    .unwrap();
    wrong_kind_desc.kind = "req".to_owned();
    write_file_atomic(
        &inc_dir,
        "resp-2.txt",
        format!(
            "id=2\nsource=2\npid=42\nseq=2\nstatus=ok\npayload={}\n",
            wrong_kind_desc.encode()
        )
        .as_bytes(),
    )
    .unwrap();
    let resps2b = transport.poll_responses().unwrap();
    assert_eq!(resps2b.len(), 1);
    assert!(
        matches!(
            &resps2b[0].kind,
            ElabResponseKind::ProtocolError(msg) if msg.contains("unexpected kind")
        ),
        "expected ProtocolError('unexpected kind') for kind != resp, got: {:?}",
        resps2b[0].kind
    );
    assert_eq!(transport.verified_resp_body_count(), 0);
    assert!(
        blobs_dir.join(&wrong_kind_desc.filename).exists(),
        "rejected non-resp descriptor must not delete blob file"
    );
    transport.finish_incarnation(job);
    assert!(transport.cleanup_all().is_empty());

    // 3. ControllableBackend: worker writes Ok response blob + resp-1.txt and immediately crashes
    //    within the same poll() call -> Completed outcome MUST still carry its verified body,
    //    close_reason() exposes FatalWorkerExit, and subsequent apply_source_edit returns
    //    Session(Closed(FatalWorkerExit(_))) without touching blobs.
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
    assert!(matches!(
        sess.close_reason(),
        Some(SessionCloseReason::FatalWorkerExit(_))
    ));
    let settled = sess.drain_settled();
    assert_eq!(settled.len(), 1);
    assert_eq!(settled[0].request_id, sub.request_id);
    assert!(settled[0].is_completed_ok());
    assert!(settled[0].server_rpc_error().is_none());
    assert_eq!(
        settled[0].body,
        Some(resp_body),
        "Completed response must retain verified body across finish_incarnation"
    );
    assert_eq!(sess.transport().verified_resp_body_count(), 0);
    let closed_edit_err = sess.apply_source_edit(&mut layer, &prob).unwrap_err();
    assert!(
        matches!(
            closed_edit_err,
            SourceSessionError::Session(ElabSessionError::Closed(
                SessionCloseReason::FatalWorkerExit(_)
            ))
        ),
        "expected Session(Closed(FatalWorkerExit)), got: {closed_edit_err:?}"
    );
    assert!(sess.cleanup_transport().is_empty());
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

    // Submit a live request before latching so we also verify that poll() continues driving
    // JobLayer (settling requests and terminal worker transitions) even while latched.
    let prob = make_test_problem(&[("u1", "theorem blocked : True := trivial\n")]);
    let sub_live = sess.apply_source_edit(&mut layer, &prob).unwrap();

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
    assert_eq!(sess.apply_source_edit(&mut layer, &prob).unwrap_err(), err1);
    assert_eq!(
        sess.cancel_request(&mut layer, sub_live.request_id)
            .unwrap_err(),
        err1
    );

    // Push a backend terminal event while still latched: poll() must still drive JobLayer to
    // close on FatalWorkerExit and settle sub_live as Failed while returning err1.
    layer.backend_mut().push_event(BackendEvent::Finished {
        job,
        report: FinishReport::Failed(FailureReason::WorkerCrash),
    });
    assert_eq!(sess.poll(&mut layer).unwrap_err(), err1);
    assert!(sess.is_closed());
    assert!(matches!(
        sess.close_reason(),
        Some(SessionCloseReason::FatalWorkerExit(_))
    ));
    let settled = sess.drain_settled();
    assert_eq!(settled.len(), 1);
    assert_eq!(settled[0].request_id, sub_live.request_id);
    assert!(
        matches!(settled[0].outcome, ElabRequestOutcome::Failed(_)),
        "expected Failed outcome on FatalWorkerExit, got: {:?}",
        settled[0].outcome
    );

    // Calling close clears the latch gate so shutdown polling succeeds cleanly.
    sess.close(&mut layer);
    assert!(sess.poll(&mut layer).is_ok());
    assert!(sess.is_closed());
    assert!(sess.cleanup_transport().is_empty());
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
    assert!(direct_transport.cleanup_all().is_empty());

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
    assert!(sess.cleanup_transport().is_empty());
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

    fn blocked_lake_sentinel(inc_dir: &Path) -> PathBuf {
        inc_dir
            .parent()
            .unwrap_or(inc_dir)
            .join("no-lake-sentinel-missing")
    }

    fn spawn_worker(inc_dir: &Path, blobs_dir: &Path, mock_lean: &Path) -> Child {
        let blocked = blocked_lake_sentinel(inc_dir);
        Command::new(env!("CARGO_BIN_EXE_krino-source-worker"))
            .args([
                "--session-dir",
                &inc_dir.to_string_lossy(),
                "--blobs-dir",
                &blobs_dir.to_string_lossy(),
                "--lean-bin",
                &mock_lean.to_string_lossy(),
                "--lake-blocked-path",
                &blocked.to_string_lossy(),
            ])
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn krino-source-worker")
    }

    struct PausedChildGuard {
        pid: u32,
        active: bool,
    }

    impl PausedChildGuard {
        fn pause(child: &Child) -> Self {
            let pid = child.id();
            let status = Command::new("kill")
                .args(["-STOP", &pid.to_string()])
                .status()
                .expect("send SIGSTOP");
            assert!(status.success(), "kill -STOP {pid} failed");
            let guard = Self { pid, active: true };
            let deadline = Instant::now() + Duration::from_secs(5);
            while Instant::now() < deadline {
                if let Ok(out) = Command::new("ps")
                    .args(["-o", "stat=", "-p", &pid.to_string()])
                    .output()
                {
                    let stat = String::from_utf8_lossy(&out.stdout);
                    if stat.trim().starts_with('T') {
                        return guard;
                    }
                }
                thread::sleep(Duration::from_millis(5));
            }
            panic!("timed out waiting for worker pid {pid} to enter stopped (T) state");
        }

        fn resume(mut self) {
            self.send_cont();
        }

        fn send_cont(&mut self) {
            if self.active {
                let _ = Command::new("kill")
                    .args(["-CONT", &self.pid.to_string()])
                    .status();
                self.active = false;
            }
        }
    }

    impl Drop for PausedChildGuard {
        fn drop(&mut self) {
            self.send_cont();
        }
    }

    fn run_worker_output(
        inc_dir: &Path,
        blobs_dir: &Path,
        mock_lean: &Path,
    ) -> std::process::Output {
        let mut child = spawn_worker(inc_dir, blobs_dir, mock_lean);
        let deadline = Instant::now() + Duration::from_secs(10);
        loop {
            if child.try_wait().expect("try_wait worker").is_some() {
                return child.wait_with_output().expect("collect worker output");
            }
            if Instant::now() >= deadline {
                let _ = child.kill();
                let out = child.wait_with_output().expect("collect timed-out worker");
                panic!(
                    "worker did not exit within 10s; stderr={}",
                    String::from_utf8_lossy(&out.stderr)
                );
            }
            thread::sleep(Duration::from_millis(10));
        }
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
                version: None,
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
        assert_eq!(
            notif_file_count, 66,
            "expected exactly 66 notification files (64 cap + 2 deferred flushed before resp), got {notif_file_count}"
        );

        let notifs2 = blobs.poll_notifications().unwrap();
        assert_eq!(notifs2.len(), 66);
        assert!(
            !notifs2
                .iter()
                .any(|n| matches!(n, ServerNotification::Overflowed { .. })),
            "coalesced notifications must not emit Overflowed, got: {notifs2:?}"
        );
        match &notifs2[64] {
            ServerNotification::Progress(p) => {
                assert_eq!(
                    p.processing.first().map(|r| r.range.start.line),
                    Some(199),
                    "expected second-to-last deferred notification to be progress line 199, got: {p:?}"
                );
            }
            other => panic!("expected Progress(199) at index 64, got: {other:?}"),
        }
        match &notifs2[65] {
            ServerNotification::Diagnostics(d) => {
                assert_eq!(
                    d.diagnostics.first().map(|diag| diag.message.as_str()),
                    Some("diag-20"),
                    "expected final deferred notification to be diag-20 in arrival order, got: {d:?}"
                );
            }
            other => panic!("expected Diagnostics(diag-20) at index 65, got: {other:?}"),
        }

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
        let out = run_worker_output(&inc_dir, &blobs_dir, &mock_lean);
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

            let out = run_worker_output(&inc_dir, &blobs_dir, &mock.script_path);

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

        let out = run_worker_output(&inc_dir, &blobs_dir, &mock.script_path);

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

        let out = run_worker_output(&inc_dir, &blobs_dir, &mock_lean);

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

    #[test]
    fn worker_cli_requires_lake_blocked_path_and_rejects_existing_sentinel() {
        let root = TempDir::new("worker-lake-cli");
        let inc_dir = root.0.join("inc-1");
        let blobs_dir = root.0.join("blobs-inc-1");
        fs::create_dir_all(&inc_dir).unwrap();
        fs::create_dir_all(&blobs_dir).unwrap();
        let fake_lean = root.0.join("fake-lean.sh");
        fs::write(&fake_lean, "#!/bin/sh\nexit 0\n").unwrap();
        fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o700)).unwrap();

        // 1. Missing both --lake-blocked-path and --allow-lake-for-tests -> exit code 2.
        let out_missing = Command::new(env!("CARGO_BIN_EXE_krino-source-worker"))
            .args([
                "--session-dir",
                &inc_dir.to_string_lossy(),
                "--blobs-dir",
                &blobs_dir.to_string_lossy(),
                "--lean-bin",
                &fake_lean.to_string_lossy(),
            ])
            .output()
            .expect("run worker missing flag");
        assert_eq!(out_missing.status.code(), Some(2));
        assert!(
            String::from_utf8_lossy(&out_missing.stderr).contains("--lake-blocked-path"),
            "stderr={}",
            String::from_utf8_lossy(&out_missing.stderr)
        );

        // 2. Both flags together -> exit code 2.
        let missing_sentinel = root.0.join("absent-lake");
        let out_both = Command::new(env!("CARGO_BIN_EXE_krino-source-worker"))
            .args([
                "--session-dir",
                &inc_dir.to_string_lossy(),
                "--blobs-dir",
                &blobs_dir.to_string_lossy(),
                "--lean-bin",
                &fake_lean.to_string_lossy(),
                "--lake-blocked-path",
                &missing_sentinel.to_string_lossy(),
                "--allow-lake-for-tests",
            ])
            .output()
            .expect("run worker both flags");
        assert_eq!(out_both.status.code(), Some(2));
        assert!(
            String::from_utf8_lossy(&out_both.stderr).contains("mutually exclusive"),
            "stderr={}",
            String::from_utf8_lossy(&out_both.stderr)
        );

        // 3. Existing sentinel path -> exits non-zero before launching lean.
        let existing_sentinel = root.0.join("existing-lake");
        fs::write(&existing_sentinel, b"poison").unwrap();
        let out_exists = Command::new(env!("CARGO_BIN_EXE_krino-source-worker"))
            .args([
                "--session-dir",
                &inc_dir.to_string_lossy(),
                "--blobs-dir",
                &blobs_dir.to_string_lossy(),
                "--lean-bin",
                &fake_lean.to_string_lossy(),
                "--lake-blocked-path",
                &existing_sentinel.to_string_lossy(),
            ])
            .output()
            .expect("run worker existing sentinel");
        assert!(!out_exists.status.success());
        assert!(
            String::from_utf8_lossy(&out_exists.stderr).contains("must not exist"),
            "stderr={}",
            String::from_utf8_lossy(&out_exists.stderr)
        );
    }

    #[test]
    fn worker_settles_orphan_superseded_and_user_cancelled_then_edited_without_hang() {
        // Sub-case A: verifies that an in-flight superseded request (A) whose superseding edit
        // (B, v2) is immediately cancelled, and a newly submitted request (req-4, v3) that is
        // immediately user-cancelled, both settle without hanging while preserving the same worker
        // PID for a subsequent edit (C, v4). Even with SIGSTOP synchronization, the worker may
        // legitimately pause between listing cancel-* and req-*, so the mock accepts both valid
        // interleavings (cancel-first vs. forward-first) and asserts strict per-path invariants
        // while never replying to A's waitForDiagnostics request.
        {
            let root = TempDir::new("worker-edit-cancel-orphan");
            let inc_dir = root.0.join("inc-1");
            fs::create_dir_all(&inc_dir).unwrap();
            let mut blobs = BlobIncarnationDir::new(root.0.clone());
            let job = JobId::new(1).unwrap();
            let blobs_dir = blobs.prepare(job).unwrap();

            let (tx_wait1_seen, rx_wait1_seen) = std::sync::mpsc::channel();
            let (tx_cancel1_seen, rx_cancel1_seen) = std::sync::mpsc::channel();
            let (tx_summary, rx_summary) = std::sync::mpsc::channel();
            let mock = FifoMockServer::new(&root.0, None);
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
                let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // didOpen(v1)
                let wait1 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                let w1_id = wait1.get("id").and_then(JsonValue::as_u64).unwrap();
                tx_wait1_seen.send(w1_id).unwrap();

                let mut did_change_versions: Vec<i64> = Vec::new();
                let mut wait_by_ver: std::collections::BTreeMap<i64, u64> =
                    std::collections::BTreeMap::new();
                let mut ver_by_wait_id: std::collections::BTreeMap<u64, i64> =
                    std::collections::BTreeMap::new();
                let mut cancelled_ids: Vec<u64> = Vec::new();
                let mut replied_ids: Vec<u64> = Vec::new();

                while let Ok(Some(raw)) = read_raw_lsp_frame(r) {
                    let msg = parse_json_bytes(&raw).unwrap();
                    match msg.get("method").and_then(JsonValue::as_str) {
                        Some("textDocument/didChange") => {
                            let ver = msg
                                .get("params")
                                .and_then(|p| p.get("textDocument"))
                                .and_then(|td| td.get("version"))
                                .and_then(JsonValue::as_i64)
                                .expect("didChange version");
                            assert!(
                                matches!(ver, 2..=4),
                                "unexpected didChange version {ver}"
                            );
                            assert!(
                                did_change_versions.last().is_none_or(|&prev| ver > prev),
                                "didChange versions must strictly increase: {did_change_versions:?} then {ver}"
                            );
                            did_change_versions.push(ver);
                        }
                        Some("textDocument/waitForDiagnostics") => {
                            let wid = msg.get("id").and_then(JsonValue::as_u64).expect("wait id");
                            let ver = msg
                                .get("params")
                                .and_then(|p| p.get("version"))
                                .and_then(JsonValue::as_i64)
                                .expect("wait version");
                            assert_eq!(
                                did_change_versions.last(),
                                Some(&ver),
                                "waitForDiagnostics v{ver} must follow didChange v{ver}"
                            );
                            assert!(
                                wait_by_ver.insert(ver, wid).is_none(),
                                "duplicate waitForDiagnostics for v{ver}"
                            );
                            ver_by_wait_id.insert(wid, ver);
                            if ver == 4 {
                                send_raw_lsp_frame(
                                    w,
                                    format!(r#"{{"jsonrpc":"2.0","id":{wid},"result":{{}}}}"#)
                                        .as_bytes(),
                                )
                                .unwrap();
                                replied_ids.push(wid);
                            }
                        }
                        Some("$/cancelRequest") => {
                            let cid = msg
                                .get("params")
                                .and_then(|p| p.get("id"))
                                .and_then(JsonValue::as_u64)
                                .expect("cancel id");
                            cancelled_ids.push(cid);
                            if cid == w1_id {
                                // Never reply to w1_id: verifies orphan superseded settlement.
                                tx_cancel1_seen.send(()).unwrap();
                            } else if let Some(&ver) = ver_by_wait_id.get(&cid) {
                                assert!(
                                    matches!(ver, 2 | 3),
                                    "unexpected $/cancelRequest for v{ver}"
                                );
                                send_raw_lsp_frame(
                                    w,
                                    format!(
                                        r#"{{"jsonrpc":"2.0","id":{cid},"error":{{"code":-32800,"message":"Request cancelled"}}}}"#
                                    )
                                    .as_bytes(),
                                )
                                .unwrap();
                                replied_ids.push(cid);
                            } else {
                                panic!("unexpected $/cancelRequest for unknown lsp id {cid}");
                            }
                        }
                        Some("shutdown") => {
                            if let Some(sid) = msg.get("id").and_then(JsonValue::as_u64) {
                                let _ = send_raw_lsp_frame(
                                    w,
                                    format!(r#"{{"jsonrpc":"2.0","id":{sid},"result":null}}"#)
                                        .as_bytes(),
                                );
                            }
                        }
                        Some("exit") => break,
                        other => panic!("unexpected LSP method in Sub-case A: {other:?}"),
                    }
                }
                tx_summary
                    .send((
                        w1_id,
                        did_change_versions,
                        wait_by_ver,
                        cancelled_ids,
                        replied_ids,
                    ))
                    .unwrap();
            });

            write_file_atomic(&blobs_dir, LATEST_SOURCE_VERSION_FILE, b"1\n").unwrap();
            write_sync_request(&inc_dir, &blobs, 1, 1, "file:///w.lean", "def v1 := 1\n");
            let mut child = spawn_worker(&inc_dir, &blobs_dir, &mock.script_path);
            let _w1_id = rx_wait1_seen
                .recv_timeout(Duration::from_secs(10))
                .expect("mock did not receive wait1");

            // Pause worker (confirmed T state) and write host files in real host write order:
            // version marker -> cancel-1 -> req-2 -> cancel-2.
            {
                let pause = PausedChildGuard::pause(&child);
                write_file_atomic(&blobs_dir, LATEST_SOURCE_VERSION_FILE, b"2\n").unwrap();
                write_file_atomic(&inc_dir, "cancel-1.txt", b"id=1\n").unwrap();
                write_sync_request(&inc_dir, &blobs, 2, 2, "file:///w.lean", "def v2 := 2\n");
                write_file_atomic(&inc_dir, "cancel-2.txt", b"id=2\n").unwrap();
                pause.resume();
            }

            let resp1 = wait_for_file(
                &mut child,
                &inc_dir.join("resp-1.txt"),
                Duration::from_secs(10),
            );
            let resp2 = wait_for_file(
                &mut child,
                &inc_dir.join("resp-2.txt"),
                Duration::from_secs(10),
            );
            assert!(resp1.contains("status=cancelled"), "resp1={resp1}");
            assert!(resp2.contains("status=cancelled"), "resp2={resp2}");
            rx_cancel1_seen
                .recv_timeout(Duration::from_secs(5))
                .expect("expected $/cancelRequest for orphaned superseded A");

            // Verify user cancel of a newly written request (req-4, v3) also settles cleanly.
            {
                let pause = PausedChildGuard::pause(&child);
                write_file_atomic(&blobs_dir, LATEST_SOURCE_VERSION_FILE, b"3\n").unwrap();
                write_sync_request(&inc_dir, &blobs, 4, 3, "file:///w.lean", "def v4 := 4\n");
                write_file_atomic(&inc_dir, "cancel-4.txt", b"id=4\n").unwrap();
                pause.resume();
            }
            let resp4 = wait_for_file(
                &mut child,
                &inc_dir.join("resp-4.txt"),
                Duration::from_secs(10),
            );
            assert!(resp4.contains("status=cancelled"), "resp4={resp4}");

            write_file_atomic(&blobs_dir, LATEST_SOURCE_VERSION_FILE, b"4\n").unwrap();
            write_sync_request(&inc_dir, &blobs, 3, 4, "file:///w.lean", "def v3 := 3\n");
            let resp3 = wait_for_file(
                &mut child,
                &inc_dir.join("resp-3.txt"),
                Duration::from_secs(10),
            );
            assert!(resp3.contains("status=ok"), "resp3={resp3}");
            let pid = parse_pid(&resp1);
            assert_eq!(parse_pid(&resp2), pid);
            assert_eq!(parse_pid(&resp4), pid);
            assert_eq!(parse_pid(&resp3), pid);

            write_file_atomic(&inc_dir, "shutdown.txt", b"shutdown\n").unwrap();
            assert!(child.wait().unwrap().success());
            server_handle.join().unwrap();

            let (w1_id, did_change_versions, wait_by_ver, cancelled_ids, replied_ids) = rx_summary
                .recv_timeout(Duration::from_secs(5))
                .expect("missing mock summary");
            assert!(
                !replied_ids.contains(&w1_id),
                "w1 must never receive a reply yet still settle cancelled"
            );
            assert_eq!(
                cancelled_ids.iter().filter(|&&id| id == w1_id).count(),
                1,
                "w1 must receive exactly one $/cancelRequest"
            );
            assert_eq!(
                did_change_versions.last(),
                Some(&4),
                "final edit v4 must be forwarded last: {did_change_versions:?}"
            );
            assert!(
                wait_by_ver.contains_key(&4),
                "final edit v4 must forward waitForDiagnostics"
            );
            for ver in [2i64, 3i64] {
                if did_change_versions.contains(&ver) {
                    let wid = *wait_by_ver
                        .get(&ver)
                        .unwrap_or_else(|| panic!("forwarded didChange v{ver} missing wait"));
                    assert_eq!(
                        cancelled_ids.iter().filter(|&&id| id == wid).count(),
                        1,
                        "forward-first v{ver} must receive its own $/cancelRequest"
                    );
                    assert!(
                        replied_ids.contains(&wid),
                        "forward-first v{ver} must be answered only after $/cancelRequest"
                    );
                } else {
                    assert!(
                        !wait_by_ver.contains_key(&ver),
                        "cancel-first v{ver} must not forward waitForDiagnostics"
                    );
                }
            }
            blobs.finish(job);
        }

        // Sub-case B: A is user-cancelled while in-flight, THEN B (v2) arrives before Lean
        // replies to A -> A settles cancelled on didChange(v2) (no duplicate $/cancelRequest),
        // and B completes on the same worker PID.
        {
            let root = TempDir::new("worker-cancel-then-edit");
            let inc_dir = root.0.join("inc-1");
            fs::create_dir_all(&inc_dir).unwrap();
            let mut blobs = BlobIncarnationDir::new(root.0.clone());
            let job = JobId::new(1).unwrap();
            let blobs_dir = blobs.prepare(job).unwrap();

            let (tx_wait1_seen, rx_wait1_seen) = std::sync::mpsc::channel();
            let (tx_cancel1_seen, rx_cancel1_seen) = std::sync::mpsc::channel();
            let mock = FifoMockServer::new(&root.0, None);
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
                let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // didOpen(v1)
                let wait1 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                let w1_id = wait1.get("id").and_then(JsonValue::as_u64).unwrap();
                tx_wait1_seen.send(()).unwrap();

                // User cancel sends $/cancelRequest once; hold reply to w1_id.
                let cancel1 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                assert_eq!(
                    cancel1.get("method").and_then(JsonValue::as_str),
                    Some("$/cancelRequest")
                );
                assert_eq!(
                    cancel1
                        .get("params")
                        .and_then(|p| p.get("id"))
                        .and_then(JsonValue::as_u64),
                    Some(w1_id)
                );
                tx_cancel1_seen.send(()).unwrap();

                // Next frames must be didChange(v2) followed directly by waitForDiagnostics(v2)
                // (no duplicate $/cancelRequest for w1_id).
                let change2 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                assert_eq!(
                    change2.get("method").and_then(JsonValue::as_str),
                    Some("textDocument/didChange")
                );
                let wait2 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                assert_eq!(
                    wait2.get("method").and_then(JsonValue::as_str),
                    Some("textDocument/waitForDiagnostics")
                );
                let w2_id = wait2.get("id").and_then(JsonValue::as_u64).unwrap();
                send_raw_lsp_frame(
                    w,
                    format!(r#"{{"jsonrpc":"2.0","id":{w2_id},"result":{{}}}}"#).as_bytes(),
                )
                .unwrap();
                while let Ok(Some(_)) = read_raw_lsp_frame(r) {}
            });

            write_file_atomic(&blobs_dir, LATEST_SOURCE_VERSION_FILE, b"1\n").unwrap();
            write_sync_request(&inc_dir, &blobs, 1, 1, "file:///w.lean", "def v1 := 1\n");
            let mut child = spawn_worker(&inc_dir, &blobs_dir, &mock.script_path);
            rx_wait1_seen.recv_timeout(Duration::from_secs(10)).unwrap();

            // User cancels req-1 (version stays 1).
            write_file_atomic(&inc_dir, "cancel-1.txt", b"id=1\n").unwrap();
            rx_cancel1_seen
                .recv_timeout(Duration::from_secs(5))
                .unwrap();
            assert!(
                !inc_dir.join("resp-1.txt").exists(),
                "tier-1 user cancel must not fabricate cancelled before Lean replies"
            );

            // Now submit v2 (host writes no second cancel-1.txt).
            write_file_atomic(&blobs_dir, LATEST_SOURCE_VERSION_FILE, b"2\n").unwrap();
            write_sync_request(&inc_dir, &blobs, 2, 2, "file:///w.lean", "def v2 := 2\n");
            let resp1 = wait_for_file(
                &mut child,
                &inc_dir.join("resp-1.txt"),
                Duration::from_secs(10),
            );
            let resp2 = wait_for_file(
                &mut child,
                &inc_dir.join("resp-2.txt"),
                Duration::from_secs(10),
            );
            assert!(resp1.contains("status=cancelled"), "resp1={resp1}");
            assert!(resp2.contains("status=ok"), "resp2={resp2}");
            assert_eq!(parse_pid(&resp1), parse_pid(&resp2));

            write_file_atomic(&inc_dir, "shutdown.txt", b"shutdown\n").unwrap();
            assert!(child.wait().unwrap().success());
            server_handle.join().unwrap();
            blobs.finish(job);
        }
    }

    #[test]
    fn worker_cancels_queued_request_during_initialize_handshake() {
        let root = TempDir::new("worker-handshake-cancel");
        let inc_dir = root.0.join("inc-1");
        fs::create_dir_all(&inc_dir).unwrap();
        let mut blobs = BlobIncarnationDir::new(root.0.clone());
        let job = JobId::new(1).unwrap();
        let blobs_dir = blobs.prepare(job).unwrap();

        let (tx_init_seen, rx_init_seen) = std::sync::mpsc::channel();
        let (tx_release_init, rx_release_init) = std::sync::mpsc::channel();
        let mock = FifoMockServer::new(&root.0, None);
        let server_handle = mock.spawn_handler(move |r, w| {
            let init = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
            let init_id = init.get("id").and_then(JsonValue::as_u64).unwrap();
            tx_init_seen.send(()).unwrap();

            // Hold initialize response until the host confirms resp-1.txt settled cancelled.
            rx_release_init
                .recv_timeout(Duration::from_secs(10))
                .expect("release initialize");
            send_raw_lsp_frame(
                w,
                format!(r#"{{"jsonrpc":"2.0","id":{init_id},"result":{{"capabilities":{{}}}}}}"#)
                    .as_bytes(),
            )
            .unwrap();
            let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // initialized
            let open = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
            assert_eq!(
                open.get("method").and_then(JsonValue::as_str),
                Some("textDocument/didOpen")
            );
            let wait2 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
            let w2_id = wait2.get("id").and_then(JsonValue::as_u64).unwrap();
            send_raw_lsp_frame(
                w,
                format!(r#"{{"jsonrpc":"2.0","id":{w2_id},"result":{{}}}}"#).as_bytes(),
            )
            .unwrap();
            while let Ok(Some(_)) = read_raw_lsp_frame(r) {}
        });

        let mut child = spawn_worker(&inc_dir, &blobs_dir, &mock.script_path);
        rx_init_seen.recv_timeout(Duration::from_secs(10)).unwrap();

        // Submit req-1 and immediately cancel it while initialize is still blocked.
        write_file_atomic(&blobs_dir, LATEST_SOURCE_VERSION_FILE, b"1\n").unwrap();
        write_sync_request(&inc_dir, &blobs, 1, 1, "file:///w.lean", "def v1 := 1\n");
        write_file_atomic(&inc_dir, "cancel-1.txt", b"id=1\n").unwrap();
        let resp1 = wait_for_file(
            &mut child,
            &inc_dir.join("resp-1.txt"),
            Duration::from_secs(10),
        );
        assert!(resp1.contains("status=cancelled"), "resp1={resp1}");

        // Release initialize and submit req-2; verify req-2 completes on the same worker PID.
        tx_release_init.send(()).unwrap();
        write_file_atomic(&blobs_dir, LATEST_SOURCE_VERSION_FILE, b"2\n").unwrap();
        write_sync_request(&inc_dir, &blobs, 2, 2, "file:///w.lean", "def v2 := 2\n");
        let resp2 = wait_for_file(
            &mut child,
            &inc_dir.join("resp-2.txt"),
            Duration::from_secs(10),
        );
        assert!(resp2.contains("status=ok"), "resp2={resp2}");
        assert_eq!(parse_pid(&resp1), parse_pid(&resp2));

        write_file_atomic(&inc_dir, "shutdown.txt", b"shutdown\n").unwrap();
        assert!(child.wait().unwrap().success());
        server_handle.join().unwrap();
        blobs.finish(job);
    }

    #[test]
    fn worker_flushes_deferred_in_arrival_order_when_slots_open_and_enforces_256kib_cap() {
        let root = TempDir::new("worker-mid-drain-256k");
        let inc_dir = root.0.join("inc-1");
        fs::create_dir_all(&inc_dir).unwrap();
        let mut blobs = BlobIncarnationDir::new(root.0.clone());
        let job = JobId::new(1).unwrap();
        let blobs_dir = blobs.prepare(job).unwrap();

        let (tx_queued_64, rx_queued_64) = std::sync::mpsc::channel();
        let (tx_drained_64, rx_drained_64) = std::sync::mpsc::channel();

        // Build two publishDiagnostics notifications: one whose emitted JSON file is EXACTLY
        // MAX_NOTIFICATION_FILE_BYTES (256 KiB) and one that is MAX_NOTIFICATION_FILE_BYTES + 1.
        let make_diag_params = |msg: &str| {
            json_obj(vec![
                ("uri", JsonValue::String("file:///w.lean".into())),
                ("version", JsonValue::int(2)),
                (
                    "diagnostics",
                    JsonValue::Array(vec![json_obj(vec![
                        (
                            "range",
                            json_obj(vec![
                                (
                                    "start",
                                    json_obj(vec![
                                        ("line", JsonValue::uint(0)),
                                        ("character", JsonValue::uint(0)),
                                    ]),
                                ),
                                (
                                    "end",
                                    json_obj(vec![
                                        ("line", JsonValue::uint(0)),
                                        ("character", JsonValue::uint(1)),
                                    ]),
                                ),
                            ]),
                        ),
                        ("severity", JsonValue::uint(1)),
                        ("message", JsonValue::String(msg.to_owned())),
                    ])]),
                ),
            ])
        };
        let empty_emitted_len = json_obj(vec![
            (
                "method",
                JsonValue::String("textDocument/publishDiagnostics".into()),
            ),
            ("params", make_diag_params("")),
        ])
        .to_json_string()
        .len();
        let exact_msg = "a".repeat(MAX_NOTIFICATION_FILE_BYTES - empty_emitted_len);
        let exact_params = make_diag_params(&exact_msg);
        assert_eq!(
            json_obj(vec![
                (
                    "method",
                    JsonValue::String("textDocument/publishDiagnostics".into()),
                ),
                ("params", exact_params.clone()),
            ])
            .to_json_string()
            .len(),
            MAX_NOTIFICATION_FILE_BYTES
        );
        let exact_frame = json_obj(vec![
            ("jsonrpc", JsonValue::String("2.0".into())),
            (
                "method",
                JsonValue::String("textDocument/publishDiagnostics".into()),
            ),
            ("params", exact_params),
        ])
        .to_json_string();
        let over_params = make_diag_params(&format!("{exact_msg}a"));
        assert_eq!(
            json_obj(vec![
                (
                    "method",
                    JsonValue::String("textDocument/publishDiagnostics".into()),
                ),
                ("params", over_params.clone()),
            ])
            .to_json_string()
            .len(),
            MAX_NOTIFICATION_FILE_BYTES + 1
        );
        let over_frame = json_obj(vec![
            ("jsonrpc", JsonValue::String("2.0".into())),
            (
                "method",
                JsonValue::String("textDocument/publishDiagnostics".into()),
            ),
            ("params", over_params),
        ])
        .to_json_string();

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

            // Round 1: fill all 64 queue slots, then send deferred Progress(777) followed by
            // deferred Diagnostics("deferred-diag"), then use a server->client barrier request so
            // we know the worker has parked both in deferred before the host drains the 64 files.
            let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // didOpen
            let wait1 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
            let w1_id = wait1.get("id").and_then(JsonValue::as_u64).unwrap();
            for i in 0..64u32 {
                let prog = format!(
                    r#"{{"jsonrpc":"2.0","method":"$/lean/fileProgress","params":{{"textDocument":{{"uri":"file:///w.lean","version":1}},"processing":[{{"range":{{"start":{{"line":{i},"character":0}},"end":{{"line":{i},"character":1}}}},"kind":1}}]}}}}"#
                );
                send_raw_lsp_frame(w, prog.as_bytes()).unwrap();
            }
            send_raw_lsp_frame(
                w,
                br#"{"jsonrpc":"2.0","method":"$/lean/fileProgress","params":{"textDocument":{"uri":"file:///w.lean","version":1},"processing":[{"range":{"start":{"line":777,"character":0},"end":{"line":777,"character":1}},"kind":1}]}}"#,
            )
            .unwrap();
            send_raw_lsp_frame(
                w,
                br#"{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{"uri":"file:///w.lean","version":1,"diagnostics":[{"range":{"start":{"line":0,"character":0},"end":{"line":0,"character":1}},"severity":1,"message":"deferred-diag"}]}}"#,
            )
            .unwrap();
            send_raw_lsp_frame(
                w,
                br#"{"jsonrpc":"2.0","id":999,"method":"test/barrier","params":{}}"#,
            )
            .unwrap();
            let barrier = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
            assert_eq!(barrier.get("id").and_then(JsonValue::as_u64), Some(999));
            tx_queued_64.send(()).unwrap();

            // Wait for host to drain the 64 files, then send newer Progress(888) and reply to w1.
            rx_drained_64
                .recv_timeout(Duration::from_secs(10))
                .expect("wait for drain");
            send_raw_lsp_frame(
                w,
                br#"{"jsonrpc":"2.0","method":"$/lean/fileProgress","params":{"textDocument":{"uri":"file:///w.lean","version":1},"processing":[{"range":{"start":{"line":888,"character":0},"end":{"line":888,"character":1}},"kind":1}]}}"#,
            )
            .unwrap();
            send_raw_lsp_frame(
                w,
                format!(r#"{{"jsonrpc":"2.0","id":{w1_id},"result":{{}}}}"#).as_bytes(),
            )
            .unwrap();

            // Round 2: send exact 256 KiB notification (delivered intact) and 256 KiB + 1 byte
            // notification (rewritten by worker as Overflowed).
            let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // didChange
            let wait2 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
            let w2_id = wait2.get("id").and_then(JsonValue::as_u64).unwrap();
            send_raw_lsp_frame(w, exact_frame.as_bytes()).unwrap();
            send_raw_lsp_frame(w, over_frame.as_bytes()).unwrap();
            send_raw_lsp_frame(
                w,
                format!(r#"{{"jsonrpc":"2.0","id":{w2_id},"result":{{}}}}"#).as_bytes(),
            )
            .unwrap();
            while let Ok(Some(_)) = read_raw_lsp_frame(r) {}
        });

        write_sync_request(&inc_dir, &blobs, 1, 1, "file:///w.lean", "def a := 1\n");
        let mut child = spawn_worker(&inc_dir, &blobs_dir, &mock.script_path);
        rx_queued_64.recv_timeout(Duration::from_secs(10)).unwrap();

        let first_batch = blobs.poll_notifications().unwrap();
        assert_eq!(first_batch.len(), 64);

        // Wait until flush_available flushes both deferred notifications onto disk BEFORE
        // signaling the mock server to emit Progress(888), proving flush_available independently.
        let _ = wait_for_file(
            &mut child,
            &blobs_dir.join("notif-00000065.json"),
            Duration::from_secs(10),
        );
        let _ = wait_for_file(
            &mut child,
            &blobs_dir.join("notif-00000066.json"),
            Duration::from_secs(10),
        );
        tx_drained_64.send(()).unwrap();

        let resp1 = wait_for_file(
            &mut child,
            &inc_dir.join("resp-1.txt"),
            Duration::from_secs(10),
        );
        assert!(resp1.contains("status=ok"), "resp1={resp1}");
        let post_drain = blobs.poll_notifications().unwrap();
        assert_eq!(
            post_drain.len(),
            3,
            "expected [Progress(777), Diagnostics(deferred-diag), Progress(888)], got {post_drain:?}"
        );
        assert!(matches!(
            &post_drain[0],
            ServerNotification::Progress(p)
                if p.processing.first().map(|r| r.range.start.line) == Some(777)
        ));
        assert!(matches!(
            &post_drain[1],
            ServerNotification::Diagnostics(d)
                if d.diagnostics.first().map(|x| x.message.as_str()) == Some("deferred-diag")
        ));
        assert!(matches!(
            &post_drain[2],
            ServerNotification::Progress(p)
                if p.processing.first().map(|r| r.range.start.line) == Some(888)
        ));

        // Round 2: exact 256 KiB vs 256 KiB + 1 byte.
        write_sync_request(&inc_dir, &blobs, 2, 2, "file:///w.lean", "def b := 2\n");
        let resp2 = wait_for_file(
            &mut child,
            &inc_dir.join("resp-2.txt"),
            Duration::from_secs(10),
        );
        assert!(resp2.contains("status=ok"), "resp2={resp2}");
        assert_eq!(parse_pid(&resp1), parse_pid(&resp2));
        let notifs2 = blobs.poll_notifications().unwrap();
        assert_eq!(notifs2.len(), 2, "notifs2={notifs2:?}");
        assert!(matches!(
            &notifs2[0],
            ServerNotification::Diagnostics(d)
                if d.diagnostics.first().map(|x| x.message.len())
                    == Some(MAX_NOTIFICATION_FILE_BYTES - empty_emitted_len)
        ));
        assert_eq!(
            notifs2[1],
            ServerNotification::Overflowed {
                method: "textDocument/publishDiagnostics".to_owned(),
                version: Some(2),
                bytes: MAX_NOTIFICATION_FILE_BYTES + 1,
            }
        );

        write_file_atomic(&inc_dir, "shutdown.txt", b"shutdown\n").unwrap();
        assert!(child.wait().unwrap().success());
        server_handle.join().unwrap();
        blobs.finish(job);
    }

    #[test]
    fn worker_delivers_jsonrpc_error_and_rejects_malformed_jsonrpc_frames() {
        // Sub-case A: server returns JSON-RPC error (e.g. workerCrashed) -> Completed carries
        // server_rpc_error() == Some(_) and !is_completed_ok(); next edit succeeds on same PID.
        {
            let root = TempDir::new("worker-rpc-err");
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
                let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // didOpen
                let wait1 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                let w1_id = wait1.get("id").and_then(JsonValue::as_u64).unwrap();
                send_raw_lsp_frame(
                    w,
                    format!(
                        r#"{{"jsonrpc":"2.0","id":{w1_id},"error":{{"code":-32001,"message":"workerCrashed"}}}}"#
                    )
                    .as_bytes(),
                )
                .unwrap();
                let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // didChange
                let wait2 = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                let w2_id = wait2.get("id").and_then(JsonValue::as_u64).unwrap();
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
            let payload1 = resp1
                .lines()
                .find_map(|l| l.strip_prefix("payload="))
                .expect("payload1");
            let body1 =
                read_verified_blob(&blobs_dir, &BlobDescriptor::decode(payload1).unwrap(), 4096)
                    .unwrap();
            let settled1 = SettledSourceResponse {
                request_id: ElabRequestId::new(1).unwrap(),
                outcome: ElabRequestOutcome::Completed {
                    source_version: 1,
                    payload: payload1.to_owned(),
                    worker_pid: Some(1),
                    incremental_seq: 1,
                },
                body: Some(body1),
            };
            assert!(!settled1.is_completed_ok());
            assert_eq!(
                settled1
                    .server_rpc_error()
                    .and_then(|e| e.get("message"))
                    .and_then(JsonValue::as_str),
                Some("workerCrashed")
            );

            write_sync_request(&inc_dir, &blobs, 2, 2, "file:///w.lean", "def b := 2\n");
            let resp2 = wait_for_file(
                &mut child,
                &inc_dir.join("resp-2.txt"),
                Duration::from_secs(10),
            );
            assert_eq!(parse_pid(&resp1), parse_pid(&resp2));
            let payload2 = resp2
                .lines()
                .find_map(|l| l.strip_prefix("payload="))
                .expect("payload2");
            let body2 =
                read_verified_blob(&blobs_dir, &BlobDescriptor::decode(payload2).unwrap(), 4096)
                    .unwrap();
            let settled2 = SettledSourceResponse {
                request_id: ElabRequestId::new(2).unwrap(),
                outcome: ElabRequestOutcome::Completed {
                    source_version: 2,
                    payload: payload2.to_owned(),
                    worker_pid: Some(1),
                    incremental_seq: 2,
                },
                body: Some(body2),
            };
            assert!(settled2.is_completed_ok());
            assert!(settled2.server_rpc_error().is_none());

            write_file_atomic(&inc_dir, "shutdown.txt", b"shutdown\n").unwrap();
            assert!(child.wait().unwrap().success());
            server_handle.join().unwrap();
            blobs.finish(job);
        }

        // Sub-cases B..G: malformed responses (both main loop and initialize handshake),
        // null-id error, and known notification missing params must each exit worker non-zero.
        let bad_frames = [
            (
                "missing-result-and-error",
                r#"{"jsonrpc":"2.0","id":2}"#,
                "malformed JSON-RPC response",
                true,
                false,
            ),
            (
                "both-result-and-error",
                r#"{"jsonrpc":"2.0","id":2,"result":{},"error":{"code":-1,"message":"both"}}"#,
                "malformed JSON-RPC response",
                true,
                false,
            ),
            (
                "null-error-without-result",
                r#"{"jsonrpc":"2.0","id":2,"error":null}"#,
                "malformed JSON-RPC response",
                true,
                false,
            ),
            (
                "handshake-missing-result-and-error",
                r#"{"jsonrpc":"2.0","id":1}"#,
                "malformed JSON-RPC response",
                false,
                true,
            ),
            (
                "null-id-error",
                r#"{"jsonrpc":"2.0","id":null,"error":{"code":-32700,"message":"Parse error"}}"#,
                "null id",
                false,
                false,
            ),
            (
                "notif-missing-params",
                r#"{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics"}"#,
                "missing params",
                false,
                false,
            ),
        ];
        for (label, bad_frame, expect_stderr, needs_req, during_handshake) in bad_frames {
            let root = TempDir::new(&format!("worker-bad-{label}"));
            let inc_dir = root.0.join("inc-1");
            fs::create_dir_all(&inc_dir).unwrap();
            let mut blobs = BlobIncarnationDir::new(root.0.clone());
            let job = JobId::new(1).unwrap();
            let blobs_dir = blobs.prepare(job).unwrap();

            let mock = FifoMockServer::new(&root.0, None);
            let bad_owned = bad_frame.to_owned();
            let server_handle = mock.spawn_handler(move |r, w| {
                let init = parse_json_bytes(&read_raw_lsp_frame(r).unwrap().unwrap()).unwrap();
                let init_id = init.get("id").and_then(JsonValue::as_u64).unwrap();
                if during_handshake {
                    let _ = send_raw_lsp_frame(w, bad_owned.as_bytes());
                    let _ = read_raw_lsp_frame(r);
                    return;
                }
                send_raw_lsp_frame(
                    w,
                    format!(
                        r#"{{"jsonrpc":"2.0","id":{init_id},"result":{{"capabilities":{{}}}}}}"#
                    )
                    .as_bytes(),
                )
                .unwrap();
                let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // initialized
                if needs_req {
                    let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // didOpen
                    let _ = read_raw_lsp_frame(r).unwrap().unwrap(); // waitForDiagnostics (id=2)
                }
                let _ = send_raw_lsp_frame(w, bad_owned.as_bytes());
                let _ = read_raw_lsp_frame(r);
            });
            if needs_req {
                write_sync_request(&inc_dir, &blobs, 1, 1, "file:///w.lean", "def a := 1\n");
            }
            let out = run_worker_output(&inc_dir, &blobs_dir, &mock.script_path);
            assert!(
                !out.status.success(),
                "{label}: malformed JSON-RPC frame must exit worker non-zero"
            );
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains(expect_stderr),
                "{label}: expected '{expect_stderr}' in stderr, got: {stderr}"
            );
            server_handle.join().unwrap();
            blobs.finish(job);
        }
    }

    #[test]
    fn cleanup_transport_reports_errors_instead_of_silencing() {
        // Verify whether 0o500 actually blocks deletion under the current UID (non-root).
        let probe = TempDir::new("cleanup-perm-probe");
        let probe_sub = probe.0.join("ro");
        fs::create_dir(&probe_sub).unwrap();
        let probe_file = probe_sub.join("f.txt");
        fs::write(&probe_file, b"x").unwrap();
        fs::set_permissions(&probe_sub, fs::Permissions::from_mode(0o500)).unwrap();
        let perm_blocks_delete = fs::remove_file(&probe_file).is_err();
        fs::set_permissions(&probe_sub, fs::Permissions::from_mode(0o700)).unwrap();
        if !perm_blocks_delete {
            return;
        }

        let mut transport = SourceElabTransport::new("krino-source-cleanup-err").unwrap();
        let job = JobId::new(1).unwrap();
        transport.begin_incarnation(job).unwrap();
        let inc_dir = transport.root().join("inc-1");
        let blobs_dir = transport.blobs().active_dir().unwrap().to_path_buf();
        let locked_inc = inc_dir.join("locked-inc");
        let locked_blobs = blobs_dir.join("locked-blobs");
        fs::create_dir(&locked_inc).unwrap();
        fs::write(locked_inc.join("stuck.txt"), b"x").unwrap();
        fs::set_permissions(&locked_inc, fs::Permissions::from_mode(0o500)).unwrap();
        fs::create_dir(&locked_blobs).unwrap();
        fs::write(locked_blobs.join("stuck.txt"), b"x").unwrap();
        fs::set_permissions(&locked_blobs, fs::Permissions::from_mode(0o500)).unwrap();

        transport.finish_incarnation(job);
        assert!(
            !transport.blobs().cleanup_errors().is_empty(),
            "finish_incarnation must record blob dir cleanup error"
        );
        let errs = transport.cleanup_all();
        // Restore write bits before assertions so panics never leave 0o500 temp directories behind.
        fs::set_permissions(&locked_inc, fs::Permissions::from_mode(0o700)).unwrap();
        fs::set_permissions(&locked_blobs, fs::Permissions::from_mode(0o700)).unwrap();
        let _ = fs::remove_dir_all(transport.root());

        assert!(
            errs.iter().any(|e| e.starts_with("incarnation job-1: ")),
            "expected blob incarnation cleanup error, got: {errs:?}"
        );
        assert!(
            errs.iter()
                .any(|e| e.starts_with("incarnation job-1 session dir: ")),
            "expected session dir incarnation cleanup error, got: {errs:?}"
        );
        assert!(
            errs.iter()
                .any(|e| e.starts_with("transport root cleanup: ")),
            "expected root cleanup error, got: {errs:?}"
        );
    }
}
