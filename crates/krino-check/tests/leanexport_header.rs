#![forbid(unsafe_code)]

//! Integration test verifying the real first-line export header produced by
//! the pinned `lean` and `leanexport` binaries.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use krino_check::header::{HeaderErrorKind, read_and_verify_header};
use krino_check::whitelist::{
    EXPORTER_NAME, EXPORTER_VERSION, FORMAT_VERSION, HeaderField, LEAN_GITHASH, LEAN_VERSION,
};

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let pid = std::process::id();
        for _ in 0..1024 {
            let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!("{prefix}-{pid}-{seq}"));
            match fs::create_dir(&path) {
                Ok(()) => return Self { path },
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(err) => panic!("failed to create temp dir {}: {err}", path.display()),
            }
        }
        panic!(
            "failed to allocate unique temp dir under {}",
            std::env::temp_dir().display()
        );
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_leanexport_first_line_matches_whitelist_and_detects_tampering() {
    let toolchain_dir = match std::env::var_os("KRINO_LEAN_TOOLCHAIN_DIR") {
        Some(value) if !value.is_empty() => PathBuf::from(value),
        _ => panic!(
            "KRINO_LEAN_TOOLCHAIN_DIR must be set to the unpacked pinned Lean toolchain directory"
        ),
    };

    let lean = toolchain_dir.join("bin").join("lean");
    let leanexport = toolchain_dir.join("bin").join("leanexport");
    assert!(
        lean.is_file(),
        "pinned lean binary not found at {}",
        lean.display()
    );
    assert!(
        leanexport.is_file(),
        "pinned leanexport binary not found at {}",
        leanexport.display()
    );

    let tmp = TempDir::new("krino-leanexport-header");
    let source_path = tmp.path().join("HeaderSmoke.lean");
    let olean_path = tmp.path().join("HeaderSmoke.olean");
    fs::write(&source_path, "theorem header_smoke : True := trivial\n")
        .expect("write HeaderSmoke.lean");

    let compile = Command::new(&lean)
        .args(["-o", "HeaderSmoke.olean", "HeaderSmoke.lean"])
        .current_dir(tmp.path())
        .env_clear()
        .stdin(Stdio::null())
        .output()
        .unwrap_or_else(|err| panic!("failed to run {}: {err}", lean.display()));
    assert!(
        compile.status.success(),
        "lean failed ({}): stdout={:?} stderr={:?}",
        compile.status,
        String::from_utf8_lossy(&compile.stdout),
        String::from_utf8_lossy(&compile.stderr),
    );
    assert!(
        olean_path.is_file(),
        "lean did not produce {}",
        olean_path.display()
    );

    let export = Command::new(&leanexport)
        .args(["HeaderSmoke", "--", "header_smoke"])
        .current_dir(tmp.path())
        .env_clear()
        .env("LEAN_SYSROOT", &toolchain_dir)
        .env("LEAN_PATH", tmp.path())
        .env("LEAN_ABORT_ON_PANIC", "1")
        .stdin(Stdio::null())
        .output()
        .unwrap_or_else(|err| panic!("failed to run {}: {err}", leanexport.display()));
    assert!(
        export.status.success(),
        "leanexport failed ({}): stdout={:?} stderr={:?}",
        export.status,
        String::from_utf8_lossy(&export.stdout),
        String::from_utf8_lossy(&export.stderr),
    );

    let mut cursor: &[u8] = &export.stdout;
    let header = read_and_verify_header(&mut cursor).unwrap_or_else(|err| {
        let first_line = export
            .stdout
            .split(|&b| b == b'\n')
            .next()
            .unwrap_or_default();
        panic!(
            "pinned leanexport header failed verification: {err}; first line = {:?}",
            String::from_utf8_lossy(first_line)
        );
    });
    assert_eq!(header.exporter_name, EXPORTER_NAME);
    assert_eq!(header.exporter_version, EXPORTER_VERSION);
    assert_eq!(header.format_version, FORMAT_VERSION);
    assert_eq!(header.lean_version, LEAN_VERSION);
    assert_eq!(header.lean_githash, LEAN_GITHASH);
    assert!(
        cursor.starts_with(b"{"),
        "expected line 2 of export stream to start with '{{', got {:?}",
        String::from_utf8_lossy(&cursor[..cursor.len().min(64)])
    );

    // Flip one character in the captured real githash and version to confirm
    // tampered real headers are rejected.
    let first_nl = export
        .stdout
        .iter()
        .position(|&b| b == b'\n')
        .expect("export output has a newline");
    let raw_first_line = std::str::from_utf8(&export.stdout[..=first_nl])
        .expect("verified header line is valid UTF-8");

    let replacement_char = if LEAN_GITHASH.starts_with('0') {
        '1'
    } else {
        '0'
    };
    let tampered_hash = format!("{replacement_char}{}", &LEAN_GITHASH[1..]);
    let bad_hash_line = raw_first_line.replace(LEAN_GITHASH, &tampered_hash);
    assert_ne!(bad_hash_line, raw_first_line);
    let mut bad_hash_cursor = bad_hash_line.as_bytes();
    let hash_err = read_and_verify_header(&mut bad_hash_cursor).unwrap_err();
    assert_eq!(
        hash_err.kind(),
        HeaderErrorKind::WhitelistMismatch(HeaderField::LeanGithash)
    );

    let bad_version_line = raw_first_line.replace(LEAN_VERSION, "4.37.0");
    assert_ne!(bad_version_line, raw_first_line);
    let mut bad_version_cursor = bad_version_line.as_bytes();
    let version_err = read_and_verify_header(&mut bad_version_cursor).unwrap_err();
    assert_eq!(
        version_err.kind(),
        HeaderErrorKind::WhitelistMismatch(HeaderField::LeanVersion)
    );
}
