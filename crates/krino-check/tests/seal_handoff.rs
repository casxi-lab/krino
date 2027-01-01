#![forbid(unsafe_code)]

//! Sealing (`krino.seal/0`), `.olean` dual-defense, `open_for_check`, and
//! `reverify_after_check` integration and negative tests.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use krino_check::export::{ExportErrorKind, ExportLimits};
use krino_check::jcs::JcsErrorKind;
use krino_check::seal::{
    ExportFileEntry, MAX_MANIFEST_BYTES, OLEAN_MAGIC, RewriteSpan, SEAL_SCHEMA, SealBundleRequest,
    SealErrorKind, SealManifest, is_forbidden_olean_path, open_for_check, seal_export_bundle,
};
use krino_check::sha256::sha256;
use krino_check::whitelist::{
    EXPORTER_NAME, EXPORTER_VERSION, ExportHeader, FORMAT_VERSION, LEAN_GITHASH, LEAN_VERSION,
};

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
        panic!("could not allocate temp dir");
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

fn minimal_export(target: &str) -> Vec<u8> {
    format!(
        "{{\"meta\":{{\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}},\
         \"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\
         \"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}}}}}\n\
         {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{target}\"}}}}\n\
         {{\"ie\":0,\"sort\":0}}\n\
         {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n"
    )
    .into_bytes()
}

fn second_export(target: &str) -> Vec<u8> {
    format!(
        "{{\"meta\":{{\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}},\
         \"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\
         \"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}}}}}\n\
         {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{target}\"}}}}\n\
         {{\"il\":1,\"succ\":0}}\n\
         {{\"ie\":0,\"sort\":1}}\n\
         {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n"
    )
    .into_bytes()
}

fn tagged_export(target: &str, tag: char) -> Vec<u8> {
    format!(
        "{{\"meta\":{{\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}},\
         \"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\
         \"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}}}}}\n\
         {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{target}\"}}}}\n\
         {{\"in\":2,\"str\":{{\"pre\":0,\"str\":\"{tag}\"}}}}\n\
         {{\"ie\":0,\"sort\":0}}\n\
         {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n"
    )
    .into_bytes()
}

fn unsafe_export(target: &str) -> Vec<u8> {
    format!(
        "{{\"meta\":{{\"exporter\":{{\"name\":\"{EXPORTER_NAME}\",\"version\":\"{EXPORTER_VERSION}\"}},\
         \"format\":{{\"version\":\"{FORMAT_VERSION}\"}},\
         \"lean\":{{\"version\":\"{LEAN_VERSION}\",\"githash\":\"{LEAN_GITHASH}\"}}}}}}\n\
         {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{target}\"}}}}\n\
         {{\"ie\":0,\"sort\":0}}\n\
         {{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":true}}}}\n"
    )
    .into_bytes()
}

fn seal_sample(
    dir: &Path,
    proof: &[u8],
    statement: Option<(&str, &[u8])>,
) -> krino_check::seal::SealedBundle {
    seal_export_bundle(&SealBundleRequest {
        output_dir: dir,
        proof_filename: "proof.ndjson",
        proof_bytes: proof,
        statement,
        targets: &["Demo"],
        rewrite_spans: statement.map(|_| vec![RewriteSpan { start: 10, end: 24 }]),
        source_sha256: sha256(b"theorem Demo : True := trivial\n"),
        exporter_sha256: sha256(b"exporter-binary"),
        compile_job_id: 7,
        limits: ExportLimits::default(),
    })
    .unwrap()
}

#[test]
fn proof_only_and_proof_plus_statement_round_trip_with_permissions_and_reverify() {
    let tmp = TempDir::new("krino-seal-rt");
    let proof = minimal_export("Demo");
    let stmt = second_export("Demo");

    // 1. Proof-only bundle writes explicit null optional fields in canonical JCS.
    let handoff_a = tmp.path().join("handoff-a");
    let priv_parent = tmp.path().join("private");
    fs::create_dir(&priv_parent).unwrap();

    let bundle_a = seal_sample(&handoff_a, &proof, None);
    let raw_manifest_a = std::str::from_utf8(&bundle_a.manifest_bytes).unwrap();
    assert!(raw_manifest_a.contains("\"schema\":\"krino.seal/0\""));
    assert!(raw_manifest_a.contains("\"statement\":null"));
    assert!(raw_manifest_a.contains("\"rewrite_spans\":null"));
    assert!(raw_manifest_a.contains("\"compression\":null"));
    assert_eq!(bundle_a.manifest.schema, SEAL_SCHEMA);

    let checked_a = open_for_check(
        &bundle_a.manifest_path,
        &handoff_a,
        &priv_parent,
        bundle_a.seal_digest,
        ExportLimits::default(),
    )
    .unwrap();
    assert_eq!(checked_a.manifest(), &bundle_a.manifest);
    assert_eq!(checked_a.seal_digest(), bundle_a.seal_digest);
    assert!(checked_a.statement_path().is_none());

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(
            fs::metadata(checked_a.private_dir())
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o700
        );
        for p in [checked_a.manifest_path(), checked_a.proof_path()] {
            assert_eq!(fs::metadata(p).unwrap().permissions().mode() & 0o777, 0o400);
        }
    }

    checked_a.reverify_after_check().unwrap();
    let priv_dir_a = checked_a.private_dir().to_path_buf();
    drop(checked_a);
    assert!(!priv_dir_a.exists(), "Drop must clean up private directory");

    // 2. Proof + statement bundle round-trip.
    let handoff_b = tmp.path().join("handoff-b");
    let bundle_b = seal_sample(&handoff_b, &proof, Some(("statement.ndjson", &stmt)));
    let checked_b = open_for_check(
        &bundle_b.manifest_path,
        &handoff_b,
        &priv_parent,
        bundle_b.seal_digest,
        ExportLimits::default(),
    )
    .unwrap();
    let stmt_path = checked_b.statement_path().expect("statement copy present");
    assert!(stmt_path.is_file());
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(
            fs::metadata(stmt_path).unwrap().permissions().mode() & 0o777,
            0o400
        );
    }
    checked_b.reverify_after_check().unwrap();
}

#[test]
fn rejects_export_tampering_truncation_append_swap_and_mid_check_replacement() {
    let tmp = TempDir::new("krino-seal-tamper");
    let proof = minimal_export("Demo");
    let other_valid = second_export("Demo");
    let priv_parent = tmp.path().join("private");
    fs::create_dir(&priv_parent).unwrap();

    // (a) Single-byte flip in export file.
    let dir_flip = tmp.path().join("flip");
    let b = seal_sample(&dir_flip, &proof, None);
    let mut flipped = proof.clone();
    let last = flipped.len() - 2;
    flipped[last] ^= 0x01;
    fs::write(&b.proof_path, &flipped).unwrap();
    assert_eq!(
        open_for_check(
            &b.manifest_path,
            &dir_flip,
            &priv_parent,
            b.seal_digest,
            ExportLimits::default()
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ExportMismatch
    );

    // (b) Truncated export file.
    let dir_trunc = tmp.path().join("trunc");
    let b = seal_sample(&dir_trunc, &proof, None);
    fs::write(&b.proof_path, &proof[..proof.len() - 5]).unwrap();
    assert_eq!(
        open_for_check(
            &b.manifest_path,
            &dir_trunc,
            &priv_parent,
            b.seal_digest,
            ExportLimits::default()
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ExportMismatch
    );

    // (c) Appended line to export file.
    let dir_append = tmp.path().join("append");
    let b = seal_sample(&dir_append, &proof, None);
    let mut appended = proof.clone();
    appended.extend_from_slice(b"{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Extra\"}}\n");
    fs::write(&b.proof_path, &appended).unwrap();
    assert_eq!(
        open_for_check(
            &b.manifest_path,
            &dir_append,
            &priv_parent,
            b.seal_digest,
            ExportLimits::default()
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ExportMismatch
    );

    // (d) Swapped with another valid export.
    let dir_swap = tmp.path().join("swap");
    let b = seal_sample(&dir_swap, &proof, None);
    fs::write(&b.proof_path, &other_valid).unwrap();
    assert_eq!(
        open_for_check(
            &b.manifest_path,
            &dir_swap,
            &priv_parent,
            b.seal_digest,
            ExportLimits::default()
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ExportMismatch
    );

    // (e) Seal digest mismatch.
    let dir_digest = tmp.path().join("digest");
    let b = seal_sample(&dir_digest, &proof, None);
    assert_eq!(
        open_for_check(
            &b.manifest_path,
            &dir_digest,
            &priv_parent,
            sha256(b"wrong"),
            ExportLimits::default()
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::SealDigestMismatch
    );

    // (f) Mid-check replacement of copied proof file AND copied manifest file caught by reverify_after_check.
    let dir_mid = tmp.path().join("mid");
    let b = seal_sample(&dir_mid, &proof, None);
    let checked = open_for_check(
        &b.manifest_path,
        &dir_mid,
        &priv_parent,
        b.seal_digest,
        ExportLimits::default(),
    )
    .unwrap();
    fs::remove_file(checked.proof_path()).unwrap();
    fs::write(checked.proof_path(), &other_valid).unwrap();
    assert_eq!(
        checked.reverify_after_check().unwrap_err().kind(),
        SealErrorKind::ExportMismatch
    );

    let checked2 = open_for_check(
        &b.manifest_path,
        &dir_mid,
        &priv_parent,
        b.seal_digest,
        ExportLimits::default(),
    )
    .unwrap();
    fs::remove_file(checked2.manifest_path()).unwrap();
    let mut bad_manifest = b.manifest_bytes.clone();
    bad_manifest.push(b'\n');
    fs::write(checked2.manifest_path(), &bad_manifest).unwrap();
    assert_eq!(
        checked2.reverify_after_check().unwrap_err().kind(),
        SealErrorKind::InvalidCanonicalJson(JcsErrorKind::NotCanonical)
    );

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let checked3 = open_for_check(
            &b.manifest_path,
            &dir_mid,
            &priv_parent,
            b.seal_digest,
            ExportLimits::default(),
        )
        .unwrap();
        let outside = tmp.path().join("mid-symlink-target.ndjson");
        fs::write(&outside, &proof).unwrap();
        fs::remove_file(checked3.proof_path()).unwrap();
        symlink(&outside, checked3.proof_path()).unwrap();
        assert_eq!(
            checked3.reverify_after_check().unwrap_err().kind(),
            SealErrorKind::SymlinkRejected
        );
    }
}

#[test]
fn rejects_manifest_raw_byte_non_canonical_and_missing_optional_fields() {
    let tmp = TempDir::new("krino-seal-manifest");
    let proof = minimal_export("Demo");
    let bundle = seal_sample(&tmp.path().join("h"), &proof, None);
    let valid = std::str::from_utf8(&bundle.manifest_bytes).unwrap();

    // Duplicate key in raw manifest bytes.
    let dup = valid.replacen(
        "\"compile_job_id\":7",
        "\"compile_job_id\":7,\"compile_job_id\":7",
        1,
    );
    assert_eq!(
        SealManifest::from_canonical_json_bytes(dup.as_bytes())
            .unwrap_err()
            .kind(),
        SealErrorKind::InvalidCanonicalJson(JcsErrorKind::InvalidJson)
    );

    // Unsorted keys: swap first two keys ("compile_job_id" and "compression").
    let unsorted = valid.replacen(
        "{\"compile_job_id\":7,\"compression\":null,",
        "{\"compression\":null,\"compile_job_id\":7,",
        1,
    );
    assert_ne!(unsorted, valid);
    assert_eq!(
        SealManifest::from_canonical_json_bytes(unsorted.as_bytes())
            .unwrap_err()
            .kind(),
        SealErrorKind::InvalidCanonicalJson(JcsErrorKind::NotCanonical)
    );

    // Extra whitespace.
    let spaced = valid.replacen(':', ": ", 1);
    assert_eq!(
        SealManifest::from_canonical_json_bytes(spaced.as_bytes())
            .unwrap_err()
            .kind(),
        SealErrorKind::InvalidCanonicalJson(JcsErrorKind::NotCanonical)
    );

    // 1.0 and -0 in raw manifest bytes.
    let float_num = valid.replacen("\"compile_job_id\":7", "\"compile_job_id\":7.0", 1);
    assert_eq!(
        SealManifest::from_canonical_json_bytes(float_num.as_bytes())
            .unwrap_err()
            .kind(),
        SealErrorKind::InvalidCanonicalJson(JcsErrorKind::NonIntegerNumber)
    );
    let neg_zero = valid.replacen("\"compile_job_id\":7", "\"compile_job_id\":-0", 1);
    assert_eq!(
        SealManifest::from_canonical_json_bytes(neg_zero.as_bytes())
            .unwrap_err()
            .kind(),
        SealErrorKind::InvalidCanonicalJson(JcsErrorKind::NegativeZero)
    );

    // Omitting optional field "statement":null instead of writing null.
    let omitted = valid.replacen(",\"statement\":null", "", 1);
    assert_ne!(omitted, valid);
    assert_eq!(
        SealManifest::from_canonical_json_bytes(omitted.as_bytes())
            .unwrap_err()
            .kind(),
        SealErrorKind::InvalidManifest
    );

    // Unsupported compression value.
    let compressed = valid.replacen("\"compression\":null", "\"compression\":\"zstd\"", 1);
    assert_eq!(
        SealManifest::from_canonical_json_bytes(compressed.as_bytes())
            .unwrap_err()
            .kind(),
        SealErrorKind::UnsupportedCompression
    );

    // Manifest bytes/lines mismatch when manifest itself claims wrong lines count.
    let bad_lines = valid.replacen("\"lines\":4", "\"lines\":5", 1);
    let bad_digest = sha256(bad_lines.as_bytes());
    let dir_bad = tmp.path().join("bad-lines");
    fs::create_dir(&dir_bad).unwrap();
    fs::write(dir_bad.join("proof.ndjson"), &proof).unwrap();
    let bad_manifest_path = dir_bad.join("manifest.json");
    fs::write(&bad_manifest_path, bad_lines.as_bytes()).unwrap();
    let priv_parent = tmp.path().join("priv");
    fs::create_dir(&priv_parent).unwrap();
    assert_eq!(
        open_for_check(
            &bad_manifest_path,
            &dir_bad,
            &priv_parent,
            bad_digest,
            ExportLimits::default()
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ExportMismatch
    );
}

#[test]
fn rejects_symlinks_fifos_and_directories_without_blocking() {
    let tmp = TempDir::new("krino-seal-special");
    let proof = minimal_export("Demo");
    let priv_parent = tmp.path().join("priv");
    fs::create_dir(&priv_parent).unwrap();

    // Directory as manifest or export file.
    let dir_case = tmp.path().join("dir-case");
    let b = seal_sample(&dir_case, &proof, None);
    fs::remove_file(&b.proof_path).unwrap();
    fs::create_dir(&b.proof_path).unwrap();
    assert_eq!(
        open_for_check(
            &b.manifest_path,
            &dir_case,
            &priv_parent,
            b.seal_digest,
            ExportLimits::default()
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::DirectoryRejected
    );
    let fake_manifest_dir = tmp.path().join("manifest-is-dir");
    fs::create_dir(&fake_manifest_dir).unwrap();
    assert_eq!(
        open_for_check(
            &fake_manifest_dir,
            &dir_case,
            &priv_parent,
            b.seal_digest,
            ExportLimits::default()
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::DirectoryRejected
    );

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        use std::process::Command;

        // Symlink as export file.
        let sym_export_dir = tmp.path().join("sym-export");
        let b = seal_sample(&sym_export_dir, &proof, None);
        let real_target = tmp.path().join("elsewhere.ndjson");
        fs::write(&real_target, &proof).unwrap();
        fs::remove_file(&b.proof_path).unwrap();
        symlink(&real_target, &b.proof_path).unwrap();
        assert_eq!(
            open_for_check(
                &b.manifest_path,
                &sym_export_dir,
                &priv_parent,
                b.seal_digest,
                ExportLimits::default()
            )
            .unwrap_err()
            .kind(),
            SealErrorKind::SymlinkRejected
        );

        // Symlink as manifest file.
        let sym_manifest = tmp.path().join("manifest-link.json");
        symlink(&b.manifest_path, &sym_manifest).unwrap();
        assert_eq!(
            open_for_check(
                &sym_manifest,
                &sym_export_dir,
                &priv_parent,
                b.seal_digest,
                ExportLimits::default()
            )
            .unwrap_err()
            .kind(),
            SealErrorKind::SymlinkRejected
        );

        // Real OS FIFO as export file and as manifest file (must fail immediately without blocking).
        let fifo_dir = tmp.path().join("fifo-case");
        let b = seal_sample(&fifo_dir, &proof, None);
        fs::remove_file(&b.proof_path).unwrap();
        let status = Command::new("mkfifo")
            .arg(&b.proof_path)
            .status()
            .expect("mkfifo");
        assert!(status.success(), "mkfifo failed");
        assert_eq!(
            open_for_check(
                &b.manifest_path,
                &fifo_dir,
                &priv_parent,
                b.seal_digest,
                ExportLimits::default()
            )
            .unwrap_err()
            .kind(),
            SealErrorKind::NotRegularFile
        );

        let manifest_fifo = tmp.path().join("manifest.fifo");
        let status = Command::new("mkfifo")
            .arg(&manifest_fifo)
            .status()
            .expect("mkfifo");
        assert!(status.success(), "mkfifo failed");
        assert_eq!(
            open_for_check(
                &manifest_fifo,
                &fifo_dir,
                &priv_parent,
                b.seal_digest,
                ExportLimits::default()
            )
            .unwrap_err()
            .kind(),
            SealErrorKind::NotRegularFile
        );
    }
}

#[test]
fn enforces_olean_dual_defense_by_path_and_magic_bytes() {
    for forbidden in [
        ".olean",
        "Foo.olean",
        "Foo.olean.server",
        "Foo.olean.private",
        "FOO.OLEAN.extra",
        "dir.olean/proof.ndjson",
    ] {
        assert!(
            is_forbidden_olean_path(Path::new(forbidden)),
            "{forbidden} must be rejected"
        );
    }
    for allowed in ["proof.ndjson", "boolean.ndjson", "not_olean.ndjson"] {
        assert!(
            !is_forbidden_olean_path(Path::new(allowed)),
            "{allowed} should not match .olean path rule"
        );
    }

    let tmp = TempDir::new("krino-seal-olean");
    let proof = minimal_export("Demo");
    let priv_parent = tmp.path().join("priv");
    fs::create_dir(&priv_parent).unwrap();

    // Sealing rejects forbidden .olean* filenames.
    for bad_name in [
        "Foo.olean",
        "Foo.olean.server",
        "Foo.olean.private",
        "FOO.OLEAN.extra",
    ] {
        let err = seal_export_bundle(&SealBundleRequest {
            output_dir: &tmp.path().join(format!("out-{bad_name}")),
            proof_filename: bad_name,
            proof_bytes: &proof,
            statement: None,
            targets: &["Demo"],
            rewrite_spans: None,
            source_sha256: sha256(b"src"),
            exporter_sha256: sha256(b"exp"),
            compile_job_id: 1,
            limits: ExportLimits::default(),
        })
        .unwrap_err();
        assert_eq!(
            err.kind(),
            SealErrorKind::OleanPathRejected,
            "for {bad_name}"
        );
    }

    // Renamed file carrying `b"olean"` magic bytes rejected in both seal_export_bundle and open_for_check.
    let mut olean_payload = OLEAN_MAGIC.to_vec();
    olean_payload.extend_from_slice(b"\x04\x00\x00\x00runtime-dump-bytes");

    let err = seal_export_bundle(&SealBundleRequest {
        output_dir: &tmp.path().join("out-magic"),
        proof_filename: "not_olean.ndjson",
        proof_bytes: &olean_payload,
        statement: None,
        targets: &["Demo"],
        rewrite_spans: None,
        source_sha256: sha256(b"src"),
        exporter_sha256: sha256(b"exp"),
        compile_job_id: 1,
        limits: ExportLimits::default(),
    })
    .unwrap_err();
    assert_eq!(err.kind(), SealErrorKind::OleanMagicRejected);

    // open_for_check rejects renamed .olean file even when manifest path is innocent.
    let handoff = tmp.path().join("magic-handoff");
    let bundle = seal_sample(&handoff, &proof, None);
    fs::write(&bundle.proof_path, &olean_payload).unwrap();
    assert_eq!(
        open_for_check(
            &bundle.manifest_path,
            &handoff,
            &priv_parent,
            bundle.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::OleanMagicRejected
    );

    // open_for_check also rejects a manifest file carrying `b"olean"` magic.
    let bad_manifest = tmp.path().join("renamed_manifest.json");
    fs::write(&bad_manifest, &olean_payload).unwrap();
    assert_eq!(
        open_for_check(
            &bad_manifest,
            &handoff,
            &priv_parent,
            sha256(&olean_payload),
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::OleanMagicRejected
    );
}

fn seal_kind_tag(k: SealErrorKind) -> &'static str {
    match k {
        SealErrorKind::IoError => "IoError",
        SealErrorKind::OleanPathRejected => "OleanPathRejected",
        SealErrorKind::OleanMagicRejected => "OleanMagicRejected",
        SealErrorKind::SymlinkRejected => "SymlinkRejected",
        SealErrorKind::DirectoryRejected => "DirectoryRejected",
        SealErrorKind::NotRegularFile => "NotRegularFile",
        SealErrorKind::ManifestTooLarge => "ManifestTooLarge",
        SealErrorKind::InvalidCanonicalJson(_) => "InvalidCanonicalJson",
        SealErrorKind::InvalidManifest => "InvalidManifest",
        SealErrorKind::UnsupportedCompression => "UnsupportedCompression",
        SealErrorKind::SealDigestMismatch => "SealDigestMismatch",
        SealErrorKind::ExportMismatch => "ExportMismatch",
        SealErrorKind::ExportValidation(_) => "ExportValidation",
    }
}

#[test]
fn rejects_same_length_valid_tamper_and_swapped_manifest() {
    let record = |k: SealErrorKind, expected: SealErrorKind, ctx: &str| {
        assert_eq!(k, expected, "{ctx}");
    };

    let tmp = TempDir::new("krino-seal-same-len");
    let priv_parent = tmp.path().join("priv");
    fs::create_dir(&priv_parent).unwrap();

    // 1. Same-length syntactically valid single-byte tamper on proof AND statement
    //    for both open_for_check and reverify_after_check (only SHA-256 can catch it).
    let proof_a = tagged_export("Demo", 'A');
    let proof_b = tagged_export("Demo", 'B');
    let stmt_x = tagged_export("Demo", 'X');
    let stmt_y = tagged_export("Demo", 'Y');
    assert_eq!(proof_a.len(), proof_b.len());
    assert_eq!(stmt_x.len(), stmt_y.len());

    let dir_proof_tamper = tmp.path().join("same-len-proof");
    let b = seal_sample(
        &dir_proof_tamper,
        &proof_a,
        Some(("statement.ndjson", &stmt_x)),
    );
    fs::write(&b.proof_path, &proof_b).unwrap();
    record(
        open_for_check(
            &b.manifest_path,
            &dir_proof_tamper,
            &priv_parent,
            b.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ExportMismatch,
        "open_for_check same-length valid proof tamper",
    );

    let dir_stmt_tamper = tmp.path().join("same-len-stmt");
    let b = seal_sample(
        &dir_stmt_tamper,
        &proof_a,
        Some(("statement.ndjson", &stmt_x)),
    );
    fs::write(b.statement_path.as_ref().unwrap(), &stmt_y).unwrap();
    record(
        open_for_check(
            &b.manifest_path,
            &dir_stmt_tamper,
            &priv_parent,
            b.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ExportMismatch,
        "open_for_check same-length valid statement tamper",
    );

    let dir_reverify = tmp.path().join("same-len-reverify");
    let b = seal_sample(&dir_reverify, &proof_a, Some(("statement.ndjson", &stmt_x)));
    let checked_p = open_for_check(
        &b.manifest_path,
        &dir_reverify,
        &priv_parent,
        b.seal_digest,
        ExportLimits::default(),
    )
    .unwrap();
    fs::remove_file(checked_p.proof_path()).unwrap();
    fs::write(checked_p.proof_path(), &proof_b).unwrap();
    record(
        checked_p.reverify_after_check().unwrap_err().kind(),
        SealErrorKind::ExportMismatch,
        "reverify same-length valid proof tamper",
    );

    let checked_s = open_for_check(
        &b.manifest_path,
        &dir_reverify,
        &priv_parent,
        b.seal_digest,
        ExportLimits::default(),
    )
    .unwrap();
    let stmt_copy = checked_s.statement_path().unwrap().to_path_buf();
    fs::remove_file(&stmt_copy).unwrap();
    fs::write(&stmt_copy, &stmt_y).unwrap();
    record(
        checked_s.reverify_after_check().unwrap_err().kind(),
        SealErrorKind::ExportMismatch,
        "reverify same-length valid statement tamper",
    );

    // 2. reverify_after_check catches replacement of manifest.json with another valid canonical manifest.
    let checked_m = open_for_check(
        &b.manifest_path,
        &dir_reverify,
        &priv_parent,
        b.seal_digest,
        ExportLimits::default(),
    )
    .unwrap();
    let mut alt_manifest = b.manifest.clone();
    alt_manifest.compile_job_id += 1;
    let (alt_json, _) = alt_manifest.to_canonical_json().unwrap();
    fs::remove_file(checked_m.manifest_path()).unwrap();
    fs::write(checked_m.manifest_path(), alt_json.as_bytes()).unwrap();
    record(
        checked_m.reverify_after_check().unwrap_err().kind(),
        SealErrorKind::SealDigestMismatch,
        "reverify swapped valid canonical manifest",
    );
}

#[test]
fn rejects_invalid_stream_revalidation_limits_and_partial_writes() {
    let record = |k: SealErrorKind, expected: SealErrorKind, ctx: &str| {
        assert_eq!(k, expected, "{ctx}");
    };
    let tmp = TempDir::new("krino-seal-reval-limits");
    let priv_parent = tmp.path().join("priv");
    fs::create_dir(&priv_parent).unwrap();
    let proof_a = tagged_export("Demo", 'A');
    let stmt_x = tagged_export("Demo", 'X');
    let dir_reverify = tmp.path().join("same-len-reverify");
    let b = seal_sample(&dir_reverify, &proof_a, Some(("statement.ndjson", &stmt_x)));

    // 3. open_for_check rejects export that matches manifest bytes/lines/sha256
    //    but fails validate_export_stream (unsafe declaration and missing target).
    let bad_unsafe = unsafe_export("Demo");
    let dir_bad_export = tmp.path().join("manifest-matches-unsafe-export");
    fs::create_dir(&dir_bad_export).unwrap();
    fs::write(dir_bad_export.join("proof.ndjson"), &bad_unsafe).unwrap();
    let bad_manifest = SealManifest {
        schema: SEAL_SCHEMA.to_string(),
        header: ExportHeader::expected(),
        proof: ExportFileEntry {
            file: "proof.ndjson".to_string(),
            bytes: bad_unsafe.len() as u64,
            lines: 4,
            sha256: sha256(&bad_unsafe),
        },
        statement: None,
        targets: vec!["Demo".to_string()],
        rewrite_spans: None,
        source_sha256: sha256(b"src"),
        toolchain_version: LEAN_VERSION.to_string(),
        toolchain_githash: LEAN_GITHASH.to_string(),
        exporter_sha256: sha256(b"exp"),
        compile_job_id: 9,
        compression: None,
    };
    let (m_str, m_digest) = bad_manifest.to_canonical_json().unwrap();
    let m_path = dir_bad_export.join("manifest.json");
    fs::write(&m_path, m_str.as_bytes()).unwrap();
    record(
        open_for_check(
            &m_path,
            &dir_bad_export,
            &priv_parent,
            m_digest,
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ExportValidation(ExportErrorKind::UnsafeDeclaration),
        "open_for_check re-validates unsafe export",
    );

    let wrong_target_export = minimal_export("Other");
    let dir_missing_t = tmp.path().join("manifest-matches-missing-target");
    fs::create_dir(&dir_missing_t).unwrap();
    fs::write(dir_missing_t.join("proof.ndjson"), &wrong_target_export).unwrap();
    let mut missing_t_manifest = bad_manifest.clone();
    missing_t_manifest.proof = ExportFileEntry {
        file: "proof.ndjson".to_string(),
        bytes: wrong_target_export.len() as u64,
        lines: 4,
        sha256: sha256(&wrong_target_export),
    };
    let (mt_str, mt_digest) = missing_t_manifest.to_canonical_json().unwrap();
    let mt_path = dir_missing_t.join("manifest.json");
    fs::write(&mt_path, mt_str.as_bytes()).unwrap();
    record(
        open_for_check(
            &mt_path,
            &dir_missing_t,
            &priv_parent,
            mt_digest,
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ExportValidation(ExportErrorKind::MissingTarget),
        "open_for_check re-validates target presence",
    );

    // 4. open_for_check enforces limits.max_total_bytes against manifest.proof.bytes.
    record(
        open_for_check(
            &b.manifest_path,
            &dir_reverify,
            &priv_parent,
            b.seal_digest,
            ExportLimits {
                max_line_bytes: 4096,
                max_total_bytes: b.manifest.proof.bytes - 1,
            },
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ExportValidation(ExportErrorKind::TotalSizeExceeded),
        "open_for_check total size limit",
    );

    // 5. ManifestTooLarge, IoError (missing manifest), ExportValidation via seal_export_bundle,
    //    partial-write cleanup on seal_export_bundle failure.
    let huge_manifest = tmp.path().join("huge-manifest.json");
    let mut huge = vec![b' '; MAX_MANIFEST_BYTES + 1];
    huge[0] = b'{';
    fs::write(&huge_manifest, &huge).unwrap();
    record(
        open_for_check(
            &huge_manifest,
            &dir_reverify,
            &priv_parent,
            sha256(&huge),
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ManifestTooLarge,
        "manifest exceeds MAX_MANIFEST_BYTES",
    );

    record(
        open_for_check(
            &tmp.path().join("does-not-exist.json"),
            &dir_reverify,
            &priv_parent,
            b.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::IoError,
        "missing manifest path",
    );

    record(
        seal_export_bundle(&SealBundleRequest {
            output_dir: &tmp.path().join("seal-unsafe"),
            proof_filename: "proof.ndjson",
            proof_bytes: &bad_unsafe,
            statement: None,
            targets: &["Demo"],
            rewrite_spans: None,
            source_sha256: sha256(b"src"),
            exporter_sha256: sha256(b"exp"),
            compile_job_id: 1,
            limits: ExportLimits::default(),
        })
        .unwrap_err()
        .kind(),
        SealErrorKind::ExportValidation(ExportErrorKind::UnsafeDeclaration),
        "seal_export_bundle rejects unsafe export",
    );

    // Partial-write cleanup: pre-existing manifest.json causes manifest write failure;
    // earlier written proof.ndjson and statement.ndjson must be removed.
    let dir_partial = tmp.path().join("partial-cleanup");
    fs::create_dir(&dir_partial).unwrap();
    fs::write(dir_partial.join("manifest.json"), b"existing").unwrap();
    record(
        seal_export_bundle(&SealBundleRequest {
            output_dir: &dir_partial,
            proof_filename: "proof.ndjson",
            proof_bytes: &proof_a,
            statement: Some(("statement.ndjson", &stmt_x)),
            targets: &["Demo"],
            rewrite_spans: None,
            source_sha256: sha256(b"src"),
            exporter_sha256: sha256(b"exp"),
            compile_job_id: 1,
            limits: ExportLimits::default(),
        })
        .unwrap_err()
        .kind(),
        SealErrorKind::IoError,
        "seal_export_bundle fails when manifest.json already exists",
    );
    assert!(!dir_partial.join("proof.ndjson").exists());
    assert!(!dir_partial.join("statement.ndjson").exists());
    assert_eq!(
        fs::read(dir_partial.join("manifest.json")).unwrap(),
        b"existing"
    );
}

#[test]
fn rejects_schema_mutations_symlinks_and_covers_all_seal_error_kinds() {
    let mut hit = BTreeSet::new();
    let mut record = |k: SealErrorKind, expected: SealErrorKind, ctx: &str| {
        assert_eq!(k, expected, "{ctx}");
        hit.insert(seal_kind_tag(k));
    };
    let tmp = TempDir::new("krino-seal-schema-all-kinds");
    let priv_parent = tmp.path().join("priv");
    fs::create_dir(&priv_parent).unwrap();
    let proof_a = tagged_export("Demo", 'A');
    let stmt_x = tagged_export("Demo", 'X');
    let dir_reverify = tmp.path().join("base-bundle");
    let b = seal_sample(&dir_reverify, &proof_a, Some(("statement.ndjson", &stmt_x)));

    // Hit the variants covered in the earlier split tests so this test still asserts full coverage.
    record(
        open_for_check(
            &tmp.path().join("missing-manifest.json"),
            &dir_reverify,
            &priv_parent,
            b.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::IoError,
        "missing manifest io error",
    );
    let huge_manifest = tmp.path().join("huge-manifest.json");
    let mut huge = vec![b' '; MAX_MANIFEST_BYTES + 1];
    huge[0] = b'{';
    fs::write(&huge_manifest, &huge).unwrap();
    record(
        open_for_check(
            &huge_manifest,
            &dir_reverify,
            &priv_parent,
            sha256(&huge),
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ManifestTooLarge,
        "oversized manifest",
    );
    record(
        open_for_check(
            &b.manifest_path,
            &dir_reverify,
            &priv_parent,
            krino_check::sha256::Digest::new([0xEE; 32]),
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::SealDigestMismatch,
        "seal digest mismatch",
    );
    let dir_tamper = tmp.path().join("tampered-proof");
    let b_tamper = seal_sample(&dir_tamper, &proof_a, None);
    fs::write(&b_tamper.proof_path, tagged_export("Demo", 'B')).unwrap();
    record(
        open_for_check(
            &b_tamper.manifest_path,
            &dir_tamper,
            &priv_parent,
            b_tamper.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ExportMismatch,
        "tampered proof mismatch",
    );
    record(
        open_for_check(
            &b.manifest_path,
            &dir_reverify,
            &priv_parent,
            b.seal_digest,
            ExportLimits {
                max_line_bytes: 4096,
                max_total_bytes: b.manifest.proof.bytes - 1,
            },
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ExportValidation(ExportErrorKind::TotalSizeExceeded),
        "export validation error via size limit",
    );

    // 6. InvalidManifest via bad filenames & statement == proof.
    for (p_name, stmt) in [
        ("manifest.json", None),
        ("../proof.ndjson", None),
        ("proof.ndjson", Some(("proof.ndjson", stmt_x.as_slice()))),
    ] {
        record(
            seal_export_bundle(&SealBundleRequest {
                output_dir: &tmp.path().join("bad-filenames"),
                proof_filename: p_name,
                proof_bytes: &proof_a,
                statement: stmt,
                targets: &["Demo"],
                rewrite_spans: None,
                source_sha256: sha256(b"src"),
                exporter_sha256: sha256(b"exp"),
                compile_job_id: 1,
                limits: ExportLimits::default(),
            })
            .unwrap_err()
            .kind(),
            SealErrorKind::InvalidManifest,
            "invalid manifest filename",
        );
    }

    // 7. InvalidManifest via SealManifest::from_canonical_json_bytes schema mutations.
    let valid_json = std::str::from_utf8(&b.manifest_bytes).unwrap();
    let bad_schema = valid_json.replacen(
        "\"schema\":\"krino.seal/0\"",
        "\"schema\":\"krino.seal/1\"",
        1,
    );
    let bad_tc = valid_json.replacen(
        &format!("\"toolchain\":{{\"githash\":\"{LEAN_GITHASH}\",\"version\":\"{LEAN_VERSION}\"}}"),
        &format!("\"toolchain\":{{\"githash\":\"{LEAN_GITHASH}\",\"version\":\"0.0.0\"}}"),
        1,
    );
    let bad_hdr = valid_json.replacen(
        &format!("\"format\":{{\"version\":\"{FORMAT_VERSION}\"}}"),
        "\"format\":{\"version\":\"9.9.9\"}",
        1,
    );
    let span_empty = valid_json.replacen(
        "\"rewrite_spans\":[{\"end\":24,\"start\":10}]",
        "\"rewrite_spans\":[]",
        1,
    );
    let span_eq = valid_json.replacen(
        "\"rewrite_spans\":[{\"end\":24,\"start\":10}]",
        "\"rewrite_spans\":[{\"end\":5,\"start\":5}]",
        1,
    );
    let span_overlap = valid_json.replacen(
        "\"rewrite_spans\":[{\"end\":24,\"start\":10}]",
        "\"rewrite_spans\":[{\"end\":10,\"start\":2},{\"end\":15,\"start\":9}]",
        1,
    );
    for (label, mutated) in [
        ("wrong schema", bad_schema),
        ("mismatched toolchain", bad_tc),
        ("mismatched header", bad_hdr),
        ("empty rewrite_spans", span_empty),
        ("start >= end rewrite_span", span_eq),
        ("overlapping rewrite_spans", span_overlap),
    ] {
        assert_ne!(mutated, valid_json, "mutation had no effect for {label}");
        record(
            SealManifest::from_canonical_json_bytes(mutated.as_bytes())
                .unwrap_err()
                .kind(),
            SealErrorKind::InvalidManifest,
            label,
        );
    }

    // 8. Hit remaining SealErrorKind variants through public APIs for exhaustive coverage.
    record(
        SealManifest::from_canonical_json_bytes(
            valid_json
                .replacen("\"compression\":null", "\"compression\":\"zstd\"", 1)
                .as_bytes(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::UnsupportedCompression,
        "unsupported compression",
    );
    record(
        SealManifest::from_canonical_json_bytes(b"{\"a\": 1}")
            .unwrap_err()
            .kind(),
        SealErrorKind::InvalidCanonicalJson(JcsErrorKind::NotCanonical),
        "non-canonical manifest JSON",
    );
    record(
        open_for_check(
            &tmp.path().join("bad.olean"),
            &dir_reverify,
            &priv_parent,
            b.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::OleanPathRejected,
        "olean path",
    );
    let magic_file = tmp.path().join("magic.json");
    fs::write(&magic_file, OLEAN_MAGIC).unwrap();
    record(
        open_for_check(
            &magic_file,
            &dir_reverify,
            &priv_parent,
            sha256(OLEAN_MAGIC),
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::OleanMagicRejected,
        "olean magic",
    );
    record(
        open_for_check(
            &dir_reverify,
            &dir_reverify,
            &priv_parent,
            b.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::DirectoryRejected,
        "directory as manifest",
    );

    // 9. Unix symlinked handoff_dir, private_parent, private_dir mid-check, and FIFO.
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        use std::process::Command;

        let sym_handoff = tmp.path().join("sym-handoff");
        symlink(&dir_reverify, &sym_handoff).unwrap();
        record(
            open_for_check(
                &b.manifest_path,
                &sym_handoff,
                &priv_parent,
                b.seal_digest,
                ExportLimits::default(),
            )
            .unwrap_err()
            .kind(),
            SealErrorKind::SymlinkRejected,
            "symlinked handoff_dir",
        );

        let sym_priv_parent = tmp.path().join("sym-priv-parent");
        symlink(&priv_parent, &sym_priv_parent).unwrap();
        record(
            open_for_check(
                &b.manifest_path,
                &dir_reverify,
                &sym_priv_parent,
                b.seal_digest,
                ExportLimits::default(),
            )
            .unwrap_err()
            .kind(),
            SealErrorKind::SymlinkRejected,
            "symlinked private_parent",
        );

        let checked_dir_swap = open_for_check(
            &b.manifest_path,
            &dir_reverify,
            &priv_parent,
            b.seal_digest,
            ExportLimits::default(),
        )
        .unwrap();
        let orig_priv = checked_dir_swap.private_dir().to_path_buf();
        let relocated = tmp.path().join("relocated-priv-dir");
        fs::rename(&orig_priv, &relocated).unwrap();
        symlink(&relocated, &orig_priv).unwrap();
        record(
            checked_dir_swap.reverify_after_check().unwrap_err().kind(),
            SealErrorKind::SymlinkRejected,
            "symlinked private_dir mid-check",
        );

        let fifo_path = tmp.path().join("cov.fifo");
        assert!(
            Command::new("mkfifo")
                .arg(&fifo_path)
                .status()
                .unwrap()
                .success()
        );
        record(
            open_for_check(
                &fifo_path,
                &dir_reverify,
                &priv_parent,
                b.seal_digest,
                ExportLimits::default(),
            )
            .unwrap_err()
            .kind(),
            SealErrorKind::NotRegularFile,
            "fifo non-regular file",
        );
    }

    let mut expected = BTreeSet::from([
        "IoError",
        "OleanPathRejected",
        "OleanMagicRejected",
        "DirectoryRejected",
        "ManifestTooLarge",
        "InvalidCanonicalJson",
        "InvalidManifest",
        "UnsupportedCompression",
        "SealDigestMismatch",
        "ExportMismatch",
        "ExportValidation",
    ]);
    #[cfg(unix)]
    {
        expected.insert("SymlinkRejected");
        expected.insert("NotRegularFile");
    }
    assert_eq!(hit, expected, "every SealErrorKind variant must be covered");
}

#[test]
fn enforces_rewrite_spans_invariant_explicit_close_and_target_controls() {
    let tmp = TempDir::new("krino-seal-invariants");
    let proof = minimal_export("Demo");
    let priv_parent = tmp.path().join("priv");
    fs::create_dir(&priv_parent).unwrap();

    // 1. rewrite_spans: Some(_) with statement: None rejected by seal_export_bundle.
    let err = seal_export_bundle(&SealBundleRequest {
        output_dir: &tmp.path().join("spans-no-stmt"),
        proof_filename: "proof.ndjson",
        proof_bytes: &proof,
        statement: None,
        targets: &["Demo"],
        rewrite_spans: Some(vec![RewriteSpan { start: 0, end: 5 }]),
        source_sha256: sha256(b"src"),
        exporter_sha256: sha256(b"exp"),
        compile_job_id: 1,
        limits: ExportLimits::default(),
    })
    .unwrap_err();
    assert_eq!(err.kind(), SealErrorKind::InvalidManifest);
    assert!(err.message().contains("requires statement export"));

    // 2. SealManifest::from_canonical_json_bytes rejects statement:null + non-null rewrite_spans.
    let dir_valid = tmp.path().join("valid-proof-only");
    let bundle = seal_sample(&dir_valid, &proof, None);
    let valid_str = std::str::from_utf8(&bundle.manifest_bytes).unwrap();
    let bad_spans = valid_str.replacen(
        "\"rewrite_spans\":null",
        "\"rewrite_spans\":[{\"end\":5,\"start\":0}]",
        1,
    );
    assert_ne!(bad_spans, valid_str);
    let err = SealManifest::from_canonical_json_bytes(bad_spans.as_bytes()).unwrap_err();
    assert_eq!(err.kind(), SealErrorKind::InvalidManifest);
    assert!(err.message().contains("requires statement export"));

    // 3. CheckedHandoff::close removes private_dir on success and reports IoError when removal fails.
    let checked_ok = open_for_check(
        &bundle.manifest_path,
        &dir_valid,
        &priv_parent,
        bundle.seal_digest,
        ExportLimits::default(),
    )
    .unwrap();
    let priv_dir_ok = checked_ok.private_dir().to_path_buf();
    assert!(priv_dir_ok.is_dir());
    checked_ok.close().unwrap();
    assert!(!priv_dir_ok.exists());

    let checked_gone = open_for_check(
        &bundle.manifest_path,
        &dir_valid,
        &priv_parent,
        bundle.seal_digest,
        ExportLimits::default(),
    )
    .unwrap();
    let priv_dir_gone = checked_gone.private_dir().to_path_buf();
    fs::remove_dir_all(&priv_dir_gone).unwrap();
    let err_close = checked_gone.close().unwrap_err();
    assert_eq!(err_close.kind(), SealErrorKind::IoError);
    assert!(
        err_close
            .message()
            .contains(&priv_dir_gone.display().to_string())
    );

    // Assumes a non-root user (such as the CI runner) so mode 0o500 blocks unlinking.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let checked_ro = open_for_check(
            &bundle.manifest_path,
            &dir_valid,
            &priv_parent,
            bundle.seal_digest,
            ExportLimits::default(),
        )
        .unwrap();
        let priv_dir_ro = checked_ro.private_dir().to_path_buf();
        fs::set_permissions(&priv_dir_ro, fs::Permissions::from_mode(0o500)).unwrap();
        let close_res = checked_ro.close();
        fs::set_permissions(&priv_dir_ro, fs::Permissions::from_mode(0o700)).unwrap();
        fs::remove_dir_all(&priv_dir_ro).unwrap();
        assert_eq!(close_res.unwrap_err().kind(), SealErrorKind::IoError);
    }

    // 4. Control characters in manifest targets rejected via seal_export_bundle & from_canonical_json_bytes.
    for (bad_target, json_escaped) in [
        ("A\0B", "A\\u0000B"),
        ("A\nB", "A\\nB"),
        ("A\tB", "A\\tB"),
        ("A\x7fB", "A\x7fB"),
    ] {
        let err_bundle = seal_export_bundle(&SealBundleRequest {
            output_dir: &tmp.path().join("ctrl-target"),
            proof_filename: "proof.ndjson",
            proof_bytes: &proof,
            statement: None,
            targets: &[bad_target],
            rewrite_spans: None,
            source_sha256: sha256(b"src"),
            exporter_sha256: sha256(b"exp"),
            compile_job_id: 1,
            limits: ExportLimits::default(),
        })
        .unwrap_err();
        assert_eq!(
            err_bundle.kind(),
            SealErrorKind::ExportValidation(ExportErrorKind::InvalidTarget)
        );

        let bad_target_manifest = valid_str.replacen(
            "\"targets\":[\"Demo\"]",
            &format!("\"targets\":[\"{json_escaped}\"]"),
            1,
        );
        assert_ne!(bad_target_manifest, valid_str);
        let err_manifest =
            SealManifest::from_canonical_json_bytes(bad_target_manifest.as_bytes()).unwrap_err();
        assert_eq!(err_manifest.kind(), SealErrorKind::InvalidManifest);
        assert!(err_manifest.message().contains("targets"));
    }

    // 5. Contextual error messages include path/field context.
    let olean_path = tmp.path().join("forbidden.olean");
    let err_olean = open_for_check(
        &olean_path,
        &dir_valid,
        &priv_parent,
        bundle.seal_digest,
        ExportLimits::default(),
    )
    .unwrap_err();
    assert_eq!(err_olean.kind(), SealErrorKind::OleanPathRejected);
    assert!(err_olean.message().contains("forbidden.olean"));
}

#[test]
fn rejects_manifest_field_mutations_leaving_private_dir_empty() {
    let tmp = TempDir::new("krino-seal-field-mutations");
    let proof = minimal_export("Demo");
    let dir_valid = tmp.path().join("valid-proof-only");
    let bundle = seal_sample(&dir_valid, &proof, None);
    let valid_str = std::str::from_utf8(&bundle.manifest_bytes).unwrap();

    // 6. Manifest field-level validation via BOTH from_canonical_json_bytes and open_for_check,
    //    verifying private_parent stays empty on every failure.
    let priv_empty = tmp.path().join("priv-empty");
    fs::create_dir(&priv_empty).unwrap();
    let check_mutated = |mutated: &str, expected: SealErrorKind, label: &str| {
        assert_ne!(mutated, valid_str, "mutation had no effect for {label}");
        assert_eq!(
            SealManifest::from_canonical_json_bytes(mutated.as_bytes())
                .unwrap_err()
                .kind(),
            expected,
            "from_canonical_json_bytes: {label}"
        );
        let m_path = tmp.path().join("mutated-manifest.json");
        fs::write(&m_path, mutated.as_bytes()).unwrap();
        assert_eq!(
            open_for_check(
                &m_path,
                &dir_valid,
                &priv_empty,
                sha256(mutated.as_bytes()),
                ExportLimits::default(),
            )
            .unwrap_err()
            .kind(),
            expected,
            "open_for_check: {label}"
        );
        assert_eq!(
            fs::read_dir(&priv_empty).unwrap().count(),
            0,
            "priv_empty must stay empty after {label}"
        );
    };

    for bad_olean in [
        ".olean",
        "Foo.olean",
        "Foo.olean.server",
        "Foo.olean.private",
        "FOO.OLEAN.extra",
    ] {
        let mutated = valid_str.replacen(
            "\"file\":\"proof.ndjson\"",
            &format!("\"file\":\"{bad_olean}\""),
            1,
        );
        check_mutated(&mutated, SealErrorKind::OleanPathRejected, bad_olean);
    }
    let abs_escape = tmp.path().join("abs-escape.ndjson");
    let abs_escape_str = abs_escape.to_str().expect("temp dir UTF-8").to_string();
    for bad_file in [
        "../proof.ndjson",
        "/abs.ndjson",
        abs_escape_str.as_str(),
        "sub/proof.ndjson",
        "manifest.json",
        "bad\u{0085}.ndjson",
    ] {
        let mutated = valid_str.replacen(
            "\"file\":\"proof.ndjson\"",
            &format!("\"file\":\"{bad_file}\""),
            1,
        );
        check_mutated(&mutated, SealErrorKind::InvalidManifest, bad_file);
    }
    assert!(
        !priv_empty.join("proof.ndjson").exists(),
        "../proof.ndjson must not create a file in priv_empty"
    );
    assert!(
        !tmp.path().join("proof.ndjson").exists(),
        "../proof.ndjson must not create a file outside priv_empty"
    );
    assert!(
        !abs_escape.exists(),
        "absolute file path must not create a file outside priv_empty"
    );
    let bytes_zero = valid_str.replacen(
        &format!("\"bytes\":{}", bundle.manifest.proof.bytes),
        "\"bytes\":0",
        1,
    );
    check_mutated(&bytes_zero, SealErrorKind::InvalidManifest, "bytes: 0");
    let lines_one = valid_str.replacen("\"lines\":4", "\"lines\":1", 1);
    check_mutated(&lines_one, SealErrorKind::InvalidManifest, "lines: 1");
    let empty_targets = valid_str.replacen("\"targets\":[\"Demo\"]", "\"targets\":[]", 1);
    check_mutated(
        &empty_targets,
        SealErrorKind::InvalidManifest,
        "targets: []",
    );
    let dup_targets = valid_str.replacen(
        "\"targets\":[\"Demo\"]",
        "\"targets\":[\"Demo\",\"Demo\"]",
        1,
    );
    check_mutated(&dup_targets, SealErrorKind::InvalidManifest, "dup targets");

    // Unknown/extra keys in root and proof sub-object (canonical key order preserved).
    let root_extra = format!("{},\"z_extra\":1}}", &valid_str[..valid_str.len() - 1]);
    check_mutated(&root_extra, SealErrorKind::InvalidManifest, "root z_extra");
    let proof_sha = bundle.manifest.proof.sha256.to_hex();
    let proof_extra = valid_str.replacen(
        &format!("\"sha256\":\"{proof_sha}\"}}"),
        &format!("\"sha256\":\"{proof_sha}\",\"z_extra\":1}}"),
        1,
    );
    check_mutated(
        &proof_extra,
        SealErrorKind::InvalidManifest,
        "proof z_extra",
    );

    // statement.file == proof.file on a proof+statement canonical manifest.
    let stmt = second_export("Demo");
    let dir_ps = tmp.path().join("ps-same-file");
    let ps_bundle = seal_sample(&dir_ps, &proof, Some(("statement.ndjson", &stmt)));
    let ps_str = std::str::from_utf8(&ps_bundle.manifest_bytes).unwrap();
    let ps_dup_file = ps_str.replacen(
        "\"file\":\"statement.ndjson\"",
        "\"file\":\"proof.ndjson\"",
        1,
    );
    assert_ne!(ps_dup_file, ps_str);
    assert_eq!(
        SealManifest::from_canonical_json_bytes(ps_dup_file.as_bytes())
            .unwrap_err()
            .kind(),
        SealErrorKind::InvalidManifest
    );
    let ps_dup_path = tmp.path().join("ps-dup-manifest.json");
    fs::write(&ps_dup_path, ps_dup_file.as_bytes()).unwrap();
    assert_eq!(
        open_for_check(
            &ps_dup_path,
            &dir_ps,
            &priv_empty,
            sha256(ps_dup_file.as_bytes()),
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::InvalidManifest
    );
    assert_eq!(fs::read_dir(&priv_empty).unwrap().count(), 0);

    // 7. Oversized manifest (> MAX_MANIFEST_BYTES) rejected by to_canonical_json and seal_export_bundle.
    let many_spans: Vec<RewriteSpan> = (0..40_000u64)
        .map(|i| RewriteSpan {
            start: i * 2,
            end: i * 2 + 1,
        })
        .collect();
    let mut big_manifest = ps_bundle.manifest.clone();
    big_manifest.rewrite_spans = Some(many_spans.clone());
    assert_eq!(
        big_manifest.to_canonical_json().unwrap_err().kind(),
        SealErrorKind::ManifestTooLarge
    );
    let oversized_dir = tmp.path().join("oversized-seal");
    assert_eq!(
        seal_export_bundle(&SealBundleRequest {
            output_dir: &oversized_dir,
            proof_filename: "proof.ndjson",
            proof_bytes: &proof,
            statement: Some(("statement.ndjson", &stmt)),
            targets: &["Demo"],
            rewrite_spans: Some(many_spans),
            source_sha256: sha256(b"src"),
            exporter_sha256: sha256(b"exp"),
            compile_job_id: 1,
            limits: ExportLimits::default(),
        })
        .unwrap_err()
        .kind(),
        SealErrorKind::ManifestTooLarge
    );
    assert!(
        !oversized_dir.exists(),
        "oversized manifest must fail before creating output files or directory"
    );

    // 8. Pre-copy size cap rejects BEFORE opening proof.ndjson on disk, leaving priv_empty clean.
    let dir_cap = tmp.path().join("pre-copy-cap");
    let cap_bundle = seal_sample(&dir_cap, &proof, None);
    fs::remove_file(&cap_bundle.proof_path).unwrap();
    assert_eq!(
        open_for_check(
            &cap_bundle.manifest_path,
            &dir_cap,
            &priv_empty,
            cap_bundle.seal_digest,
            ExportLimits {
                max_line_bytes: 4096,
                max_total_bytes: cap_bundle.manifest.proof.bytes - 1,
            },
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ExportValidation(ExportErrorKind::TotalSizeExceeded)
    );
    assert_eq!(fs::read_dir(&priv_empty).unwrap().count(), 0);

    // Failed open_for_check after copy tamper also leaves priv_empty clean.
    let dir_tamper = tmp.path().join("cleanup-on-tamper");
    let t_bundle = seal_sample(&dir_tamper, &tagged_export("Demo", 'A'), None);
    fs::write(&t_bundle.proof_path, tagged_export("Demo", 'B')).unwrap();
    assert_eq!(
        open_for_check(
            &t_bundle.manifest_path,
            &dir_tamper,
            &priv_empty,
            t_bundle.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::ExportMismatch
    );
    assert_eq!(fs::read_dir(&priv_empty).unwrap().count(), 0);
}

#[test]
fn verifies_multi_span_round_trip_olean_dirs_and_symlink_dir_checks() {
    let tmp = TempDir::new("krino-seal-multi-span-dirs");
    let proof = minimal_export("Demo");
    let stmt = second_export("Demo");
    let dir_valid = tmp.path().join("valid-proof-only");
    let bundle = seal_sample(&dir_valid, &proof, None);
    let priv_empty = tmp.path().join("priv-empty");
    fs::create_dir(&priv_empty).unwrap();

    // 9. Positive round-trip with TWO sorted non-overlapping rewrite_spans + statement + close.
    let dir_two_spans = tmp.path().join("two-spans-rt");
    let two_spans = vec![
        RewriteSpan { start: 10, end: 24 },
        RewriteSpan { start: 30, end: 45 },
    ];
    let b_two = seal_export_bundle(&SealBundleRequest {
        output_dir: &dir_two_spans,
        proof_filename: "proof.ndjson",
        proof_bytes: &proof,
        statement: Some(("statement.ndjson", &stmt)),
        targets: &["Demo"],
        rewrite_spans: Some(two_spans.clone()),
        source_sha256: sha256(b"src"),
        exporter_sha256: sha256(b"exp"),
        compile_job_id: 42,
        limits: ExportLimits::default(),
    })
    .unwrap();
    let checked_two = open_for_check(
        &b_two.manifest_path,
        &dir_two_spans,
        &priv_empty,
        b_two.seal_digest,
        ExportLimits::default(),
    )
    .unwrap();
    assert_eq!(checked_two.manifest().rewrite_spans, Some(two_spans));
    checked_two.reverify_after_check().unwrap();
    checked_two.close().unwrap();
    assert_eq!(fs::read_dir(&priv_empty).unwrap().count(), 0);

    // 10. .olean component in handoff_dir / private_parent and b"olean" magic in reverify_after_check.
    let olean_handoff = tmp.path().join("handoff.olean");
    assert_eq!(
        open_for_check(
            &bundle.manifest_path,
            &olean_handoff,
            &priv_empty,
            bundle.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::OleanPathRejected
    );
    let olean_priv = tmp.path().join("priv.olean");
    assert_eq!(
        open_for_check(
            &bundle.manifest_path,
            &dir_valid,
            &olean_priv,
            bundle.seal_digest,
            ExportLimits::default(),
        )
        .unwrap_err()
        .kind(),
        SealErrorKind::OleanPathRejected
    );
    let checked_magic = open_for_check(
        &bundle.manifest_path,
        &dir_valid,
        &priv_empty,
        bundle.seal_digest,
        ExportLimits::default(),
    )
    .unwrap();
    fs::remove_file(checked_magic.proof_path()).unwrap();
    fs::write(checked_magic.proof_path(), b"olean-replaced-mid-check").unwrap();
    assert_eq!(
        checked_magic.reverify_after_check().unwrap_err().kind(),
        SealErrorKind::OleanMagicRejected
    );
    checked_magic.close().unwrap();
    assert_eq!(fs::read_dir(&priv_empty).unwrap().count(), 0);

    // 11. Unix trailing-slash / dot symlink dir rejection and symlinked private_dir on close().
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let sym_dir = tmp.path().join("sym-trail");
        symlink(&dir_valid, &sym_dir).unwrap();
        let sym_slash = PathBuf::from(format!("{}/", sym_dir.display()));
        let sym_dot = sym_dir.join(".");
        for p in [&sym_slash, &sym_dot] {
            assert_eq!(
                open_for_check(
                    &bundle.manifest_path,
                    p,
                    &priv_empty,
                    bundle.seal_digest,
                    ExportLimits::default(),
                )
                .unwrap_err()
                .kind(),
                SealErrorKind::SymlinkRejected,
                "open_for_check handoff_dir {}",
                p.display()
            );
            assert_eq!(
                open_for_check(
                    &bundle.manifest_path,
                    &dir_valid,
                    p,
                    bundle.seal_digest,
                    ExportLimits::default(),
                )
                .unwrap_err()
                .kind(),
                SealErrorKind::SymlinkRejected,
                "open_for_check private_parent {}",
                p.display()
            );
            assert_eq!(
                seal_export_bundle(&SealBundleRequest {
                    output_dir: p,
                    proof_filename: "proof.ndjson",
                    proof_bytes: &proof,
                    statement: None,
                    targets: &["Demo"],
                    rewrite_spans: None,
                    source_sha256: sha256(b"src"),
                    exporter_sha256: sha256(b"exp"),
                    compile_job_id: 1,
                    limits: ExportLimits::default(),
                })
                .unwrap_err()
                .kind(),
                SealErrorKind::SymlinkRejected,
                "seal_export_bundle output_dir {}",
                p.display()
            );
        }

        let checked_sym_close = open_for_check(
            &bundle.manifest_path,
            &dir_valid,
            &priv_empty,
            bundle.seal_digest,
            ExportLimits::default(),
        )
        .unwrap();
        let orig_priv = checked_sym_close.private_dir().to_path_buf();
        let moved_priv = tmp.path().join("moved-priv-for-close");
        fs::rename(&orig_priv, &moved_priv).unwrap();
        symlink(&moved_priv, &orig_priv).unwrap();
        assert_eq!(
            checked_sym_close.close().unwrap_err().kind(),
            SealErrorKind::SymlinkRejected
        );
        assert!(
            fs::symlink_metadata(&orig_priv)
                .unwrap()
                .file_type()
                .is_symlink()
        );
        fs::remove_file(&orig_priv).unwrap();
        fs::remove_dir_all(&moved_priv).unwrap();
        assert_eq!(fs::read_dir(&priv_empty).unwrap().count(), 0);
    }
}
