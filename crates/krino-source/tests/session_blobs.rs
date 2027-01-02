//! Portable tests for `BlobIncarnationDir`, `BlobDescriptor`, bounded async
//! notification draining, and worker LSP request builders.

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use krino_job::JobId;
use krino_source::{
    BlobDescriptor, BlobIncarnationDir, JsonValue, MAX_BLOB_FILES, MAX_NOTIFICATION_FILE_BYTES,
    ServerNotification, SourceSessionError,
    lsp::{build_did_open_notification, build_initialize_request, json_obj},
    read_verified_blob, write_file_atomic, write_response_blob,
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

    // Outbound worker handshake builders carry silentDiagnosticSupport, rpcWireFormat, dependencyBuildMode.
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

#[cfg(unix)]
#[test]
fn worker_skips_content_limit_frame_and_recovers_on_same_pid() {
    use std::os::unix::fs::PermissionsExt;
    use std::process::{Command, Stdio};
    use std::thread;
    use std::time::{Duration, Instant};

    let root = TempDir::new("worker-limit-recover");
    let inc_dir = root.0.join("inc-1");
    fs::create_dir_all(&inc_dir).unwrap();
    let mut blobs = BlobIncarnationDir::new(root.0.clone());
    let job = JobId::new(1).unwrap();
    let blobs_dir = blobs.prepare(job).unwrap();

    // Pre-build LSP frames emitted by the mock server:
    // 1. initialize response (id=1)
    // 2. publishDiagnostics exceeding MAX_JSON_NODES (262_144) — stream remains aligned
    // 3. waitForDiagnostics response (id=2)
    // 4. normal publishDiagnostics for shorter v2 (version=2, diagnostics=[])
    // 5. waitForDiagnostics response (id=3)
    let init_body = r#"{"jsonrpc":"2.0","id":1,"result":{"capabilities":{}}}"#;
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
    let wait1_body = r#"{"jsonrpc":"2.0","id":2,"result":{}}"#;
    let diag2_body = r#"{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{"uri":"file:///w.lean","version":2,"diagnostics":[]}}"#;
    let wait2_body = r#"{"jsonrpc":"2.0","id":3,"result":{}}"#;

    let frame = |b: &str| format!("Content-Length: {}\r\n\r\n{b}", b.len());
    let frames_path = root.0.join("frames.bin");
    fs::write(
        &frames_path,
        format!(
            "{}{}{}{}{}",
            frame(init_body),
            frame(&over_body),
            frame(wait1_body),
            frame(diag2_body),
            frame(wait2_body),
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

    // Write req-1 (v1) and req-2 (v2 shorter source) before starting worker.
    let req1_desc = blobs
        .write_request_blob_named(
            1,
            &json_obj(vec![
                ("op", JsonValue::String("sync".into())),
                ("lsp_version", JsonValue::int(1)),
                ("uri", JsonValue::String("file:///w.lean".into())),
                ("text", JsonValue::String("def huge := 1\n".into())),
            ]),
        )
        .unwrap();
    let req2_desc = blobs
        .write_request_blob_named(
            2,
            &json_obj(vec![
                ("op", JsonValue::String("sync".into())),
                ("lsp_version", JsonValue::int(2)),
                ("uri", JsonValue::String("file:///w.lean".into())),
                ("text", JsonValue::String("def short := 1\n".into())),
            ]),
        )
        .unwrap();
    write_file_atomic(
        &inc_dir,
        "req-1.txt",
        format!("id=1\nsource=1\npayload={}\n", req1_desc.encode()).as_bytes(),
    )
    .unwrap();
    write_file_atomic(
        &inc_dir,
        "req-2.txt",
        format!("id=2\nsource=2\npayload={}\n", req2_desc.encode()).as_bytes(),
    )
    .unwrap();

    let mut child = Command::new(env!("CARGO_BIN_EXE_krino-source-worker"))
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
        .expect("spawn krino-source-worker");

    let deadline = Instant::now() + Duration::from_secs(10);
    while Instant::now() < deadline
        && !(inc_dir.join("resp-1.txt").exists() && inc_dir.join("resp-2.txt").exists())
    {
        assert!(
            child.try_wait().unwrap().is_none(),
            "worker exited unexpectedly before recovering v2"
        );
        thread::sleep(Duration::from_millis(10));
    }
    let resp1 = fs::read_to_string(inc_dir.join("resp-1.txt")).expect("resp-1");
    let resp2 = fs::read_to_string(inc_dir.join("resp-2.txt")).expect("resp-2");
    assert!(resp1.contains("status=ok"), "resp1={resp1}");
    assert!(resp2.contains("status=ok"), "resp2={resp2}");

    let parse_pid = |s: &str| {
        s.lines()
            .find_map(|l| l.strip_prefix("pid="))
            .expect("pid line")
            .to_owned()
    };
    assert_eq!(
        parse_pid(&resp1),
        parse_pid(&resp2),
        "v2 must elaborate on the same worker_pid without restarting"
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
    blobs.finish(job);
}

#[cfg(unix)]
#[test]
fn worker_exits_nonzero_on_bad_frame_header() {
    use std::os::unix::fs::PermissionsExt;
    use std::process::{Command, Stdio};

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
        "bad LSP frame header must terminate worker non-zero to trigger restart"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("LSP stream framing error"),
        "expected framing error stderr, got: {stderr}"
    );
    blobs.finish(job);
}
