#![forbid(unsafe_code)]

//! Exhaustive tests for trusted proof-checker pin synchronization, exit-code
//! classification, 5x4 six-state synthesis, frozen CLI argument builders, and
//! no-follow binary verification and private staging.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use krino_check::checker::{
    BinaryVerifyErrorKind, CON_RON_COMMIT, CON_RON_END_OF_OPTIONS, CON_RON_SHA256,
    CON_RON_VERIFIED_FLAG, CheckerArgErrorKind, CheckerKind, CheckerProcessStatus, CombinedVerdict,
    ConRonOutcome, LEANCHECKER_PARANOID_SHA256, MAX_CHECKER_BINARY_BYTES,
    PARANOID_FROM_EXPORT_FLAG, ParanoidOutcome, classify_con_ron, classify_leanchecker_paranoid,
    con_ron_args, con_ron_reports_zero_declarations, leanchecker_paranoid_args,
    stage_verified_binary_with_digest, stage_verified_checker_binary, synthesize,
    verify_binary_digest, verify_checker_binary,
};
use krino_check::sha256::sha256;

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!(
            "krino-checker-test-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("create temp test dir");
        Self(p)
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
fn synthesis_table_matches_all_twenty_hardcoded_cells() {
    use CombinedVerdict as V;
    use ConRonOutcome as C;
    use ParanoidOutcome as P;

    // Hardcoded expected table matching docs/features/checking/dual-checkers.md
    // cell-for-cell: (con-ron, leanchecker-paranoid, verdict, disagreement, retryable).
    const EXPECTED: [(C, P, V, bool, bool); 20] = [
        // Row 1: con-ron Accepted
        (C::Accepted, P::Accepted, V::Accepted, false, false),
        (C::Accepted, P::NotAccepted, V::NotAccepted, true, false),
        (
            C::Accepted,
            P::ResourceExhausted,
            V::ResourceExhausted,
            false,
            true,
        ),
        (C::Accepted, P::Error, V::Error, false, false),
        // Row 2: con-ron Rejected (dominates entire row)
        (C::Rejected, P::Accepted, V::Rejected, true, false),
        (C::Rejected, P::NotAccepted, V::Rejected, false, false),
        (C::Rejected, P::ResourceExhausted, V::Rejected, false, false),
        (C::Rejected, P::Error, V::Rejected, false, false),
        // Row 3: con-ron Declined
        (C::Declined, P::Accepted, V::Declined, false, false),
        (C::Declined, P::NotAccepted, V::NotAccepted, false, false),
        (
            C::Declined,
            P::ResourceExhausted,
            V::ResourceExhausted,
            false,
            true,
        ),
        (C::Declined, P::Error, V::Error, false, false),
        // Row 4: con-ron ResourceExhausted
        (
            C::ResourceExhausted,
            P::Accepted,
            V::ResourceExhausted,
            false,
            true,
        ),
        (
            C::ResourceExhausted,
            P::NotAccepted,
            V::NotAccepted,
            false,
            false,
        ),
        (
            C::ResourceExhausted,
            P::ResourceExhausted,
            V::ResourceExhausted,
            false,
            true,
        ),
        (C::ResourceExhausted, P::Error, V::Error, false, false),
        // Row 5: con-ron Error
        (C::Error, P::Accepted, V::Error, false, false),
        (C::Error, P::NotAccepted, V::NotAccepted, false, false),
        (C::Error, P::ResourceExhausted, V::Error, false, false),
        (C::Error, P::Error, V::Error, false, false),
    ];

    let mut seen = BTreeSet::new();
    let mut verdict_counts: BTreeMap<V, usize> = BTreeMap::new();
    let mut accepted_cells = 0usize;
    let mut disagreement_cells = 0usize;
    let mut retryable_cells = 0usize;

    for (con_ron, paranoid, exp_verdict, exp_disagree, exp_retry) in EXPECTED {
        assert!(
            seen.insert((con_ron, paranoid)),
            "duplicate cell ({con_ron:?}, {paranoid:?})"
        );
        let got = synthesize(con_ron, paranoid);
        assert_eq!(got.con_ron(), con_ron, "cell ({con_ron:?}, {paranoid:?})");
        assert_eq!(
            got.leanchecker_paranoid(),
            paranoid,
            "cell ({con_ron:?}, {paranoid:?})"
        );
        assert_eq!(
            got.verdict(),
            exp_verdict,
            "cell ({con_ron:?}, {paranoid:?})"
        );
        assert_eq!(
            got.checker_disagreement(),
            exp_disagree,
            "cell ({con_ron:?}, {paranoid:?})"
        );
        assert_eq!(
            got.retryable_with_larger_budget(),
            exp_retry,
            "cell ({con_ron:?}, {paranoid:?})"
        );
        assert_eq!(got.is_accepted(), exp_verdict == V::Accepted);
        *verdict_counts.entry(got.verdict()).or_insert(0) += 1;
        if got.is_accepted() {
            accepted_cells += 1;
        }
        if got.checker_disagreement() {
            disagreement_cells += 1;
        }
        if got.retryable_with_larger_budget() {
            retryable_cells += 1;
        }
    }

    // Every Cartesian pair in ConRonOutcome::ALL x ParanoidOutcome::ALL is covered once.
    assert_eq!(
        seen.len(),
        ConRonOutcome::ALL.len() * ParanoidOutcome::ALL.len()
    );
    for c in ConRonOutcome::ALL {
        for p in ParanoidOutcome::ALL {
            assert!(seen.contains(&(c, p)), "missing cell ({c:?}, {p:?})");
        }
    }

    assert_eq!(accepted_cells, 1);
    assert_eq!(disagreement_cells, 2);
    assert_eq!(retryable_cells, 4);
    assert_eq!(verdict_counts[&V::Accepted], 1);
    assert_eq!(verdict_counts[&V::Rejected], 4);
    assert_eq!(verdict_counts[&V::NotAccepted], 4);
    assert_eq!(verdict_counts[&V::Error], 6);
    assert_eq!(verdict_counts[&V::ResourceExhausted], 4);
    assert_eq!(verdict_counts[&V::Declined], 1);
    assert_eq!(CombinedVerdict::ALL.len(), 6);
}

#[test]
fn enum_display_labels_and_verdict_priority_order() {
    // Hardcoded Display labels for trusted outcome and verdict enums.
    assert_eq!(
        ConRonOutcome::ALL
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        [
            "accepted",
            "rejected",
            "declined",
            "resource_exhausted",
            "error"
        ]
    );
    assert_eq!(
        ParanoidOutcome::ALL
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        ["accepted", "not_accepted", "resource_exhausted", "error"]
    );
    assert_eq!(
        CombinedVerdict::ALL
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        [
            "rejected",
            "not_accepted",
            "error",
            "resource_exhausted",
            "declined",
            "accepted"
        ]
    );
    // Derived Ord on CombinedVerdict matches priority order in CombinedVerdict::ALL.
    for pair in CombinedVerdict::ALL.windows(2) {
        assert!(
            pair[0] < pair[1],
            "expected {:?} < {:?} in priority order",
            pair[0],
            pair[1]
        );
    }
    assert_eq!(CheckerKind::ConRon.to_string(), "con-ron");
    assert_eq!(
        CheckerKind::LeanCheckerParanoid.to_string(),
        "leanchecker-paranoid"
    );
    assert_eq!(
        [
            CheckerArgErrorKind::ZeroJobs,
            CheckerArgErrorKind::EmptyPath,
            CheckerArgErrorKind::NullByteInPath,
            CheckerArgErrorKind::NotAbsolutePath,
        ]
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>(),
        [
            "zero_jobs",
            "empty_path",
            "null_byte_in_path",
            "not_absolute_path"
        ]
    );
    assert_eq!(
        [
            BinaryVerifyErrorKind::NotFound,
            BinaryVerifyErrorKind::SymlinkRejected,
            BinaryVerifyErrorKind::DirectoryRejected,
            BinaryVerifyErrorKind::NotRegularFile,
            BinaryVerifyErrorKind::EmptyBinary,
            BinaryVerifyErrorKind::BinaryTooLarge,
            BinaryVerifyErrorKind::DigestMismatch,
            BinaryVerifyErrorKind::InvalidProgramName,
            BinaryVerifyErrorKind::LibDirPresent,
            BinaryVerifyErrorKind::IoError,
        ]
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>(),
        [
            "not_found",
            "symlink_rejected",
            "directory_rejected",
            "not_regular_file",
            "empty_binary",
            "binary_too_large",
            "digest_mismatch",
            "invalid_program_name",
            "lib_dir_present",
            "io_error",
        ]
    );
}

#[test]
fn con_ron_exit_code_classification() {
    use CheckerProcessStatus as S;
    use ConRonOutcome as C;

    // Exit 0 follows exit code even when stdout says "rejects" or is empty.
    assert_eq!(
        classify_con_ron(
            S::Exited(0),
            "con-ron: accepted 1269 declarations (--verified)\n"
        ),
        C::Accepted
    );
    assert_eq!(classify_con_ron(S::Exited(0), ""), C::Accepted);
    assert_eq!(
        classify_con_ron(S::Exited(0), "con-ron: rejected: fake output\n"),
        C::Accepted
    );

    // Non-zero exit codes never accept even when stdout says "accepted N declarations".
    let fake_accept = "con-ron: accepted 42 declarations (--verified)\n";
    assert_eq!(classify_con_ron(S::Exited(1), fake_accept), C::Rejected);
    assert_eq!(
        classify_con_ron(
            S::Exited(1),
            "con-ron: accepted 0 declarations (--verified)\n"
        ),
        C::Rejected
    );
    assert_eq!(classify_con_ron(S::Exited(2), fake_accept), C::Declined);
    assert_eq!(classify_con_ron(S::Exited(3), fake_accept), C::Error);
    assert_eq!(classify_con_ron(S::Exited(4), fake_accept), C::Error);
    assert_eq!(classify_con_ron(S::Exited(137), fake_accept), C::Error);
    assert_eq!(classify_con_ron(S::Exited(-1), fake_accept), C::Error);

    assert_eq!(classify_con_ron(S::Signaled(9), fake_accept), C::Error);
    assert_eq!(classify_con_ron(S::Signaled(15), fake_accept), C::Error);
    assert_eq!(
        classify_con_ron(S::ResourceExhausted, fake_accept),
        C::ResourceExhausted
    );
    assert_eq!(classify_con_ron(S::ExecutionError, fake_accept), C::Error);
}

#[test]
fn con_ron_zero_declarations_rejected_on_exit_zero() {
    use CheckerProcessStatus as S;
    use ConRonOutcome as C;

    for zero_out in [
        "con-ron: accepted 0 declarations (--verified)\n",
        "con-ron: accepted 0 declarations (--trusted)\n",
        "con-ron: accepted 0 declarations\n",
        "  con-ron: accepted 0 declarations (--verified)  \r\n",
        "some diagnostic line\ncon-ron: accepted 0 declarations (--verified)\n",
    ] {
        assert!(
            con_ron_reports_zero_declarations(zero_out),
            "expected zero-decl detection for {zero_out:?}"
        );
        assert_eq!(
            classify_con_ron(S::Exited(0), zero_out),
            C::Error,
            "exit 0 with zero decls must reject as Error for {zero_out:?}"
        );
    }
}

#[test]
fn con_ron_zero_declarations_boundary_cases() {
    for non_zero_out in [
        "",
        "con-ron: accepted 1 declarations (--verified)\n",
        "con-ron: accepted 10 declarations (--verified)\n",
        "con-ron: accepted 01 declarations (--verified)\n",
        "con-ron: accepted 0 declarationsX (--verified)\n",
        "prefix con-ron: accepted 0 declarations (--verified)\n",
    ] {
        assert!(
            !con_ron_reports_zero_declarations(non_zero_out),
            "unexpected zero-decl match for {non_zero_out:?}"
        );
        assert_eq!(
            classify_con_ron(CheckerProcessStatus::Exited(0), non_zero_out),
            ConRonOutcome::Accepted
        );
    }
}

#[test]
fn paranoid_exit_code_classification() {
    use CheckerProcessStatus as S;
    use ParanoidOutcome as P;

    // Classification takes no stdout/stderr; exit code and job state govern solely.
    assert_eq!(classify_leanchecker_paranoid(S::Exited(0)), P::Accepted);
    assert_eq!(classify_leanchecker_paranoid(S::Exited(1)), P::NotAccepted);
    assert_eq!(classify_leanchecker_paranoid(S::Exited(2)), P::Error);
    assert_eq!(classify_leanchecker_paranoid(S::Exited(137)), P::Error);
    assert_eq!(classify_leanchecker_paranoid(S::Exited(-1)), P::Error);
    assert_eq!(classify_leanchecker_paranoid(S::Signaled(9)), P::Error);
    assert_eq!(classify_leanchecker_paranoid(S::Signaled(15)), P::Error);
    assert_eq!(
        classify_leanchecker_paranoid(S::ResourceExhausted),
        P::ResourceExhausted
    );
    assert_eq!(classify_leanchecker_paranoid(S::ExecutionError), P::Error);
}

#[test]
fn frozen_cli_argv_builders_and_guards() {
    assert_eq!(
        con_ron_args(1, "/work/handoff/proof.ndjson").unwrap(),
        vec![
            CON_RON_VERIFIED_FLAG,
            "--jobs=1",
            CON_RON_END_OF_OPTIONS,
            "/work/handoff/proof.ndjson",
        ]
    );
    assert_eq!(
        con_ron_args(4, "/work/-handoff/proof.ndjson").unwrap(),
        vec![
            "--verified",
            "--jobs=4",
            "--",
            "/work/-handoff/proof.ndjson",
        ]
    );
    assert_eq!(
        con_ron_args(0, "/work/proof.ndjson").unwrap_err().kind(),
        CheckerArgErrorKind::ZeroJobs
    );
    assert_eq!(
        con_ron_args(1, "").unwrap_err().kind(),
        CheckerArgErrorKind::EmptyPath
    );
    assert_eq!(
        con_ron_args(1, "/work/a\0b.ndjson").unwrap_err().kind(),
        CheckerArgErrorKind::NullByteInPath
    );
    for rel in [
        "proof.ndjson",
        "./proof.ndjson",
        "../proof.ndjson",
        "-dash.ndjson",
    ] {
        assert_eq!(
            con_ron_args(1, rel).unwrap_err().kind(),
            CheckerArgErrorKind::NotAbsolutePath,
            "con_ron_args must reject relative path {rel:?}"
        );
    }

    assert_eq!(
        leanchecker_paranoid_args("/work/handoff/proof.ndjson").unwrap(),
        vec!["--from-export", "/work/handoff/proof.ndjson"]
    );
    assert_eq!(PARANOID_FROM_EXPORT_FLAG, "--from-export");
    assert_eq!(
        leanchecker_paranoid_args("").unwrap_err().kind(),
        CheckerArgErrorKind::EmptyPath
    );
    assert_eq!(
        leanchecker_paranoid_args("/work/a\0b.ndjson")
            .unwrap_err()
            .kind(),
        CheckerArgErrorKind::NullByteInPath
    );
    for rel in [
        "proof.ndjson",
        "./proof.ndjson",
        "../proof.ndjson",
        "-evil.ndjson",
    ] {
        assert_eq!(
            leanchecker_paranoid_args(rel).unwrap_err().kind(),
            CheckerArgErrorKind::NotAbsolutePath,
            "leanchecker_paranoid_args must reject relative path {rel:?}"
        );
    }
}

#[test]
fn compiled_checker_pins_match_toolchain_lean_toml() {
    let toml_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../toolchain/lean.toml");
    let text = fs::read_to_string(&toml_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", toml_path.display()));

    let mut section = String::new();
    let mut values: BTreeMap<(String, String), String> = BTreeMap::new();
    for raw in text.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some(hdr) = line.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            section = hdr.trim().to_string();
            continue;
        }
        if let Some((k, v)) = line.split_once('=')
            && let Some(unquoted) = v.trim().strip_prefix('"').and_then(|s| s.strip_suffix('"'))
        {
            let key = k.trim().trim_matches('"').to_string();
            assert!(
                values
                    .insert((section.clone(), key.clone()), unquoted.to_string())
                    .is_none(),
                "duplicate key [{section}].{key}"
            );
        }
    }

    assert_eq!(
        values
            .get(&(String::new(), "con-ron".to_string()))
            .map(String::as_str),
        Some(CON_RON_COMMIT)
    );
    assert_eq!(
        values
            .get(&("programs".to_string(), "con-ron".to_string()))
            .map(String::as_str),
        Some(CON_RON_SHA256)
    );
    assert_eq!(
        values
            .get(&("programs".to_string(), "leanchecker-paranoid".to_string()))
            .map(String::as_str),
        Some(LEANCHECKER_PARANOID_SHA256)
    );

    assert_eq!(CheckerKind::ALL.len(), 2);
    assert_eq!(CheckerKind::ConRon.binary_name(), "con-ron");
    assert_eq!(CheckerKind::ConRon.pinned_revision(), CON_RON_COMMIT);
    assert_eq!(
        CheckerKind::ConRon.expected_digest().to_hex(),
        CON_RON_SHA256
    );
    assert_eq!(
        CheckerKind::LeanCheckerParanoid.binary_name(),
        "leanchecker-paranoid"
    );
    assert_eq!(
        CheckerKind::LeanCheckerParanoid.pinned_revision(),
        krino_check::whitelist::LEAN_GITHASH
    );
    assert_eq!(
        CheckerKind::LeanCheckerParanoid.expected_digest().to_hex(),
        LEANCHECKER_PARANOID_SHA256
    );
    assert_ne!(CON_RON_SHA256, LEANCHECKER_PARANOID_SHA256);
}

#[test]
fn binary_verify_rejects_symlink_dir_fifo_missing_empty_oversized_and_mismatch() {
    let tmp = TempDir::new("verify");
    let valid_bytes = b"#!/bin/sh\nexit 0\n";
    let valid_digest = sha256(valid_bytes);
    let valid_path = tmp.path().join("fake-checker");
    fs::write(&valid_path, valid_bytes).unwrap();

    // Positive verification succeeds.
    let verified = verify_binary_digest(&valid_path, valid_digest, 1024).unwrap();
    assert_eq!(verified.digest(), valid_digest);
    assert_eq!(verified.bytes(), valid_bytes.len() as u64);

    // Mismatched digest (and swapped pinned binary check).
    let wrong_digest = sha256(b"different bytes");
    assert_eq!(
        verify_binary_digest(&valid_path, wrong_digest, 1024)
            .unwrap_err()
            .kind(),
        BinaryVerifyErrorKind::DigestMismatch
    );
    assert_eq!(
        verify_checker_binary(CheckerKind::ConRon, &valid_path)
            .unwrap_err()
            .kind(),
        BinaryVerifyErrorKind::DigestMismatch
    );

    // Missing file.
    assert_eq!(
        verify_binary_digest(&tmp.path().join("no-such-bin"), valid_digest, 1024)
            .unwrap_err()
            .kind(),
        BinaryVerifyErrorKind::NotFound
    );

    // Directory.
    let dir_path = tmp.path().join("a-dir");
    fs::create_dir(&dir_path).unwrap();
    assert_eq!(
        verify_binary_digest(&dir_path, valid_digest, 1024)
            .unwrap_err()
            .kind(),
        BinaryVerifyErrorKind::DirectoryRejected
    );

    // Empty file.
    let empty_path = tmp.path().join("empty-bin");
    fs::write(&empty_path, b"").unwrap();
    assert_eq!(
        verify_binary_digest(&empty_path, sha256(b""), 1024)
            .unwrap_err()
            .kind(),
        BinaryVerifyErrorKind::EmptyBinary
    );

    // Exact boundary (bytes == max_bytes) succeeds; one byte over fails.
    let exact = verify_binary_digest(&valid_path, valid_digest, valid_bytes.len() as u64).unwrap();
    assert_eq!(exact.digest(), valid_digest);
    assert_eq!(exact.bytes(), valid_bytes.len() as u64);
    assert_eq!(
        verify_binary_digest(&valid_path, valid_digest, (valid_bytes.len() - 1) as u64)
            .unwrap_err()
            .kind(),
        BinaryVerifyErrorKind::BinaryTooLarge
    );
    const { assert!(MAX_CHECKER_BINARY_BYTES >= 64 * 1024 * 1024) };

    // Symlink to a valid file must be rejected.
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let sym_path = tmp.path().join("sym-checker");
        symlink(&valid_path, &sym_path).unwrap();
        assert_eq!(
            verify_binary_digest(&sym_path, valid_digest, 1024)
                .unwrap_err()
                .kind(),
            BinaryVerifyErrorKind::SymlinkRejected
        );
    }

    // Named FIFO must be rejected immediately without blocking.
    #[cfg(unix)]
    {
        let fifo_path = tmp.path().join("fifo-checker");
        let status = std::process::Command::new("mkfifo")
            .arg(&fifo_path)
            .status()
            .expect("spawn mkfifo");
        assert!(status.success(), "mkfifo failed");
        assert_eq!(
            verify_binary_digest(&fifo_path, valid_digest, 1024)
                .unwrap_err()
                .kind(),
            BinaryVerifyErrorKind::NotRegularFile
        );
    }
}

#[test]
fn binary_staging_writes_private_bin_copy_and_cleans_up_on_mismatch() {
    let tmp = TempDir::new("stage");
    let stage_root = tmp.path().join("stage-root");
    fs::create_dir(&stage_root).unwrap();

    let payload = b"\x7fELF-fake-checker-payload";
    let digest = sha256(payload);
    let src_bin = tmp.path().join("con-ron");
    fs::write(&src_bin, payload).unwrap();

    // Positive staging: places executable at <D>/bin/con-ron with 0o500 and no <D>/lib.
    let staged = stage_verified_binary_with_digest("con-ron", &src_bin, &stage_root, digest, 4096)
        .expect("stage valid binary");
    assert_eq!(staged.digest(), digest);
    assert_eq!(staged.bytes(), payload.len() as u64);
    assert_eq!(staged.exec_path(), staged.private_dir().join("bin/con-ron"));
    assert_eq!(fs::read(staged.exec_path()).unwrap(), payload);
    assert!(!staged.private_dir().join("lib").exists());
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let dir_mode = fs::metadata(staged.private_dir())
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        let bin_dir_mode = fs::metadata(staged.private_dir().join("bin"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        let file_mode = fs::metadata(staged.exec_path())
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(dir_mode, 0o700);
        assert_eq!(bin_dir_mode, 0o700);
        assert_eq!(file_mode, 0o500);
    }
    let staged_dir = staged.private_dir().to_path_buf();
    staged.close().unwrap();
    assert!(!staged_dir.exists());

    // Digest mismatch leaves zero staged directories behind.
    let wrong = sha256(b"other");
    assert_eq!(
        stage_verified_binary_with_digest("con-ron", &src_bin, &stage_root, wrong, 4096)
            .unwrap_err()
            .kind(),
        BinaryVerifyErrorKind::DigestMismatch
    );
    assert_eq!(
        fs::read_dir(&stage_root).unwrap().count(),
        0,
        "failed staging must clean up private dir"
    );

    // Invalid program names rejected before creating any dir.
    for bad_name in ["", ".", "..", "a/b", "a\\b", "bad\0name", "bad\nname"] {
        assert_eq!(
            stage_verified_binary_with_digest(bad_name, &src_bin, &stage_root, digest, 4096)
                .unwrap_err()
                .kind(),
            BinaryVerifyErrorKind::InvalidProgramName
        );
    }
    assert_eq!(fs::read_dir(&stage_root).unwrap().count(), 0);

    // Symlink staging root rejected.
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let sym_root = tmp.path().join("sym-root");
        symlink(&stage_root, &sym_root).unwrap();
        assert_eq!(
            stage_verified_binary_with_digest("con-ron", &src_bin, &sym_root, digest, 4096)
                .unwrap_err()
                .kind(),
            BinaryVerifyErrorKind::SymlinkRejected
        );
    }

    // Source negative cases on staging (symlink, FIFO, empty, oversized) leave stage_root empty.
    let empty_src = tmp.path().join("empty-src");
    fs::write(&empty_src, b"").unwrap();
    assert_eq!(
        stage_verified_binary_with_digest("con-ron", &empty_src, &stage_root, sha256(b""), 4096)
            .unwrap_err()
            .kind(),
        BinaryVerifyErrorKind::EmptyBinary
    );
    assert_eq!(
        stage_verified_binary_with_digest(
            "con-ron",
            &src_bin,
            &stage_root,
            digest,
            (payload.len() - 1) as u64,
        )
        .unwrap_err()
        .kind(),
        BinaryVerifyErrorKind::BinaryTooLarge
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let sym_src = tmp.path().join("sym-src");
        symlink(&src_bin, &sym_src).unwrap();
        assert_eq!(
            stage_verified_binary_with_digest("con-ron", &sym_src, &stage_root, digest, 4096)
                .unwrap_err()
                .kind(),
            BinaryVerifyErrorKind::SymlinkRejected
        );

        let fifo_src = tmp.path().join("fifo-src");
        let status = std::process::Command::new("mkfifo")
            .arg(&fifo_src)
            .status()
            .expect("spawn mkfifo");
        assert!(status.success(), "mkfifo failed");
        assert_eq!(
            stage_verified_binary_with_digest("con-ron", &fifo_src, &stage_root, digest, 4096)
                .unwrap_err()
                .kind(),
            BinaryVerifyErrorKind::NotRegularFile
        );
    }
    assert_eq!(
        fs::read_dir(&stage_root).unwrap().count(),
        0,
        "failed staging must leave stage_root empty"
    );

    // Drop removes staged private directory automatically.
    let dropped_dir = {
        let staged_drop =
            stage_verified_binary_with_digest("con-ron", &src_bin, &stage_root, digest, 4096)
                .expect("stage for drop");
        let p = staged_drop.private_dir().to_path_buf();
        assert!(p.exists());
        p
    };
    assert!(!dropped_dir.exists(), "Drop must remove private dir");

    // StagedBinary::close reports errors when the directory was removed externally or replaced with a symlink.
    let staged_missing =
        stage_verified_binary_with_digest("con-ron", &src_bin, &stage_root, digest, 4096)
            .expect("stage for missing close");
    fs::remove_dir_all(staged_missing.private_dir()).unwrap();
    assert_eq!(
        staged_missing.close().unwrap_err().kind(),
        BinaryVerifyErrorKind::NotFound
    );

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let victim = tmp.path().join("victim-dir");
        fs::create_dir(&victim).unwrap();
        let staged_sym =
            stage_verified_binary_with_digest("con-ron", &src_bin, &stage_root, digest, 4096)
                .expect("stage for symlink close");
        let d = staged_sym.private_dir().to_path_buf();
        fs::remove_dir_all(&d).unwrap();
        symlink(&victim, &d).unwrap();
        assert_eq!(
            staged_sym.close().unwrap_err().kind(),
            BinaryVerifyErrorKind::SymlinkRejected
        );
        assert!(victim.exists(), "close must not follow symlink");
        fs::remove_file(&d).unwrap();

        // Assumes a non-root user (such as the CI runner) so mode 0o500 blocks unlinking.
        use std::os::unix::fs::PermissionsExt;
        let staged_ro =
            stage_verified_binary_with_digest("con-ron", &src_bin, &stage_root, digest, 4096)
                .expect("stage for read-only close");
        let ro_dir = staged_ro.private_dir().to_path_buf();
        fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o500)).unwrap();
        let close_res = staged_ro.close();
        fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o700)).unwrap();
        fs::remove_dir_all(&ro_dir).unwrap();
        assert_eq!(
            close_res.unwrap_err().kind(),
            BinaryVerifyErrorKind::IoError
        );
    }
    assert_eq!(fs::read_dir(&stage_root).unwrap().count(), 0);
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_toolchain_checker_binaries_verify_and_stage_and_reject_swap() {
    let root = match std::env::var_os("KRINO_LEAN_TOOLCHAIN_DIR") {
        Some(v) if !v.is_empty() => PathBuf::from(v),
        _ => panic!(
            "KRINO_LEAN_TOOLCHAIN_DIR must be set to the unpacked pinned Lean toolchain directory"
        ),
    };
    let con_ron_path = root.join("bin/con-ron");
    let paranoid_path = root.join("bin/leanchecker-paranoid");
    let tmp = TempDir::new("pinned-stage");

    for (checker, own_path, other_path) in [
        (CheckerKind::ConRon, &con_ron_path, &paranoid_path),
        (
            CheckerKind::LeanCheckerParanoid,
            &paranoid_path,
            &con_ron_path,
        ),
    ] {
        let verified = verify_checker_binary(checker, own_path)
            .unwrap_or_else(|e| panic!("failed to verify {checker}: {e}"));
        assert_eq!(verified.digest(), checker.expected_digest());
        assert!(verified.bytes() > 0);

        // Swapped binary must fail digest check.
        assert_eq!(
            verify_checker_binary(checker, other_path)
                .unwrap_err()
                .kind(),
            BinaryVerifyErrorKind::DigestMismatch
        );

        // Private staging copies into <D>/bin/<program> with no <D>/lib.
        let staged = stage_verified_checker_binary(checker, own_path, tmp.path())
            .unwrap_or_else(|e| panic!("failed to stage {checker}: {e}"));
        assert_eq!(staged.digest(), checker.expected_digest());
        assert_eq!(staged.bytes(), verified.bytes());
        assert_eq!(
            staged.exec_path(),
            staged.private_dir().join("bin").join(checker.binary_name())
        );
        assert!(!staged.private_dir().join("lib").exists());
        staged.close().unwrap();

        // Symlink to the genuine binary must still be refused.
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let link = tmp.path().join(format!("sym-{}", checker.binary_name()));
            symlink(own_path, &link).unwrap();
            assert_eq!(
                verify_checker_binary(checker, &link).unwrap_err().kind(),
                BinaryVerifyErrorKind::SymlinkRejected
            );
            let _ = fs::remove_file(&link);
        }
    }
}
