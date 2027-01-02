//! Pinned proof-checker identities, exit-code classification, exhaustive
//! dual-checker synthesis, frozen CLI argument builders, and no-follow
//! streaming binary verification and private staging.
//!
//! All three pinned checker constants below are compared against
//! `toolchain/lean.toml` by the `pins` step of `cargo xtask check`.
//! This module forbids unsafe code, spawns no processes, and does not depend
//! on `krino-job`.

use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

use crate::fs_util::{self, FsError, FsErrorKind};
use crate::sha256::{Digest, Sha256};
use crate::whitelist::LEAN_GITHASH;

/// Upstream commit of the pinned `con-ron` checker, matching `toolchain/lean.toml`.
pub const CON_RON_COMMIT: &str = "45af676e734c2abdf6d3178f86bdf945b701b963";
/// SHA-256 digest of the pinned `con-ron` binary, matching `toolchain/lean.toml`.
pub const CON_RON_SHA256: &str = "69e114ab61e2085b65f09e7704d06bdcaf6c1ca05cde6d22923887c58ce323f4";
/// SHA-256 digest of the pinned `leanchecker-paranoid` binary, matching `toolchain/lean.toml`.
pub const LEANCHECKER_PARANOID_SHA256: &str =
    "267684d6121f86c178b2382e59c935c7c0f8112c930e2be68929ca9487b34fac";

/// Frozen mode flag always passed to `con-ron`.
pub const CON_RON_VERIFIED_FLAG: &str = "--verified";
/// Frozen end-of-options separator placed before the export path for `con-ron`.
pub const CON_RON_END_OF_OPTIONS: &str = "--";
/// Prefix printed on `con-ron` stdout when it accepted zero declarations.
/// Used solely to reject an exit-0 run, never to accept.
pub const CON_RON_ZERO_DECLS_PREFIX: &str = "con-ron: accepted 0 declarations";
/// Frozen mode flag always passed to `leanchecker-paranoid`.
pub const PARANOID_FROM_EXPORT_FLAG: &str = "--from-export";

/// Upper bound on verified checker binary size (128 MiB).
pub const MAX_CHECKER_BINARY_BYTES: u64 = 128 * 1024 * 1024;

define_unit_enum!(
    "One of the two pinned proof checkers.",
    CheckerKind {
        ConRon => "con-ron",
        LeanCheckerParanoid => "leanchecker-paranoid",
    }
);

impl CheckerKind {
    /// Both pinned checkers in default serial execution order.
    pub const ALL: [CheckerKind; 2] = [CheckerKind::ConRon, CheckerKind::LeanCheckerParanoid];

    /// Program file name inside the pinned release package `bin/` directory.
    pub const fn binary_name(self) -> &'static str {
        match self {
            Self::ConRon => "con-ron",
            Self::LeanCheckerParanoid => "leanchecker-paranoid",
        }
    }

    /// Lowercase hexadecimal SHA-256 digest pinned in `toolchain/lean.toml`.
    pub const fn expected_sha256_hex(self) -> &'static str {
        match self {
            Self::ConRon => CON_RON_SHA256,
            Self::LeanCheckerParanoid => LEANCHECKER_PARANOID_SHA256,
        }
    }

    /// Pinned upstream commit hash for this checker.
    pub const fn pinned_revision(self) -> &'static str {
        match self {
            Self::ConRon => CON_RON_COMMIT,
            Self::LeanCheckerParanoid => LEAN_GITHASH,
        }
    }

    /// Parsed pinned SHA-256 digest for this checker.
    pub fn expected_digest(self) -> Digest {
        Digest::from_hex(self.expected_sha256_hex())
            .expect("compiled checker SHA-256 constant is 64 lowercase hex digits")
    }
}

define_unit_enum!(
    "Structured rejection kind for frozen checker CLI argument construction.",
    CheckerArgErrorKind {
        ZeroJobs => "zero_jobs",
        EmptyPath => "empty_path",
        NullByteInPath => "null_byte_in_path",
        NotAbsolutePath => "not_absolute_path",
    }
);

define_error!(
    "Error returned when constructing frozen CLI arguments for a checker.",
    CheckerArgError,
    CheckerArgErrorKind
);

fn validate_absolute_export_path(export_path: &str) -> Result<(), CheckerArgError> {
    if export_path.is_empty() {
        return Err(CheckerArgError::new(
            CheckerArgErrorKind::EmptyPath,
            "export path must not be empty",
        ));
    }
    if export_path.as_bytes().contains(&0) {
        return Err(CheckerArgError::new(
            CheckerArgErrorKind::NullByteInPath,
            "export path must not contain a NUL byte",
        ));
    }
    // An absolute path cannot start with `'-'` on Unix or Windows.
    if !Path::new(export_path).is_absolute() {
        return Err(CheckerArgError::new(
            CheckerArgErrorKind::NotAbsolutePath,
            "export path must be an absolute path",
        ));
    }
    Ok(())
}

/// Builds the frozen argument vector for `con-ron`:
/// `["--verified", "--jobs=<jobs>", "--", <abs_export_path>]`.
///
/// Rejects `jobs == 0`, empty paths, NUL bytes, and non-absolute paths.
pub fn con_ron_args(jobs: u32, export_path: &str) -> Result<Vec<String>, CheckerArgError> {
    if jobs == 0 {
        return Err(CheckerArgError::new(
            CheckerArgErrorKind::ZeroJobs,
            "con-ron --jobs must be at least 1",
        ));
    }
    validate_absolute_export_path(export_path)?;
    Ok(vec![
        CON_RON_VERIFIED_FLAG.to_string(),
        format!("--jobs={jobs}"),
        CON_RON_END_OF_OPTIONS.to_string(),
        export_path.to_string(),
    ])
}

/// Builds the frozen argument vector for `leanchecker-paranoid`:
/// `["--from-export", <abs_export_path>]`.
///
/// Rejects empty paths, NUL bytes, and non-absolute paths (which also ensures
/// the argument never starts with `-`, since upstream `leanchecker` partitions
/// arguments by leading `-` without supporting `--`).
pub fn leanchecker_paranoid_args(export_path: &str) -> Result<Vec<String>, CheckerArgError> {
    validate_absolute_export_path(export_path)?;
    Ok(vec![
        PARANOID_FROM_EXPORT_FLAG.to_string(),
        export_path.to_string(),
    ])
}

/// Pure process and job termination status consumed by trusted exit-code
/// classification. Cancellation does not enter this type or synthesis.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CheckerProcessStatus {
    /// Checker process exited normally with the given exit code.
    Exited(i32),
    /// Checker process terminated due to a signal without a resource-exhausted
    /// job terminal state.
    Signaled(i32),
    /// Enclosing check job terminated due to time or memory budget exhaustion.
    ResourceExhausted,
    /// Pre-launch refusal, worker failure, protocol/result-file error, or
    /// unexpected job failure before a valid exit status was obtained.
    ExecutionError,
}

define_unit_enum!(
    "Trusted classification of one pinned `con-ron` run. Derived `Ord` follows synthesis-table row order (`ALL`), not priority.",
    ConRonOutcome {
        Accepted => "accepted",
        Rejected => "rejected",
        Declined => "declined",
        ResourceExhausted => "resource_exhausted",
        Error => "error",
    }
);

impl ConRonOutcome {
    /// All five `con-ron` outcomes in synthesis-table row order.
    pub const ALL: [ConRonOutcome; 5] = [
        Self::Accepted,
        Self::Rejected,
        Self::Declined,
        Self::ResourceExhausted,
        Self::Error,
    ];
}

define_unit_enum!(
    "Trusted classification of one pinned `leanchecker-paranoid --from-export` run. Derived `Ord` follows synthesis-table column order (`ALL`), not priority.",
    ParanoidOutcome {
        Accepted => "accepted",
        NotAccepted => "not_accepted",
        ResourceExhausted => "resource_exhausted",
        Error => "error",
    }
);

impl ParanoidOutcome {
    /// All four `leanchecker-paranoid` outcomes in synthesis-table column order.
    pub const ALL: [ParanoidOutcome; 4] = [
        Self::Accepted,
        Self::NotAccepted,
        Self::ResourceExhausted,
        Self::Error,
    ];
}

define_unit_enum!(
    "Six-state combined verdict of the 5x4 dual-checker synthesis table. Derived `Ord` ranks higher priority first (`Rejected < NotAccepted < Error < ResourceExhausted < Declined < Accepted`): combine verdicts with `min`, never `max`.",
    CombinedVerdict {
        Rejected => "rejected",
        NotAccepted => "not_accepted",
        Error => "error",
        ResourceExhausted => "resource_exhausted",
        Declined => "declined",
        Accepted => "accepted",
    }
);

impl CombinedVerdict {
    /// All six combined verdicts in priority order (accepted last).
    pub const ALL: [CombinedVerdict; 6] = [
        Self::Rejected,
        Self::NotAccepted,
        Self::Error,
        Self::ResourceExhausted,
        Self::Declined,
        Self::Accepted,
    ];
}

/// Complete output of the trusted dual-checker synthesis table.
///
/// All fields are private so that a [`SynthesisResult`] whose verdict is
/// [`CombinedVerdict::Accepted`] can only be constructed by [`synthesize`].
/// Callers remain responsible for obtaining the two input outcomes from
/// [`classify_con_ron`] and [`classify_leanchecker_paranoid`].
///
/// ```compile_fail,E0451
/// use krino_check::checker::{CombinedVerdict, ConRonOutcome, ParanoidOutcome, SynthesisResult};
///
/// let _forged = SynthesisResult {
///     con_ron: ConRonOutcome::Error,
///     leanchecker_paranoid: ParanoidOutcome::Error,
///     verdict: CombinedVerdict::Accepted,
///     checker_disagreement: false,
///     retryable_with_larger_budget: false,
/// };
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SynthesisResult {
    con_ron: ConRonOutcome,
    leanchecker_paranoid: ParanoidOutcome,
    verdict: CombinedVerdict,
    checker_disagreement: bool,
    retryable_with_larger_budget: bool,
}

impl SynthesisResult {
    /// Returns the `con-ron` outcome passed into [`synthesize`].
    pub const fn con_ron(self) -> ConRonOutcome {
        self.con_ron
    }

    /// Returns the `leanchecker-paranoid` outcome passed into [`synthesize`].
    pub const fn leanchecker_paranoid(self) -> ParanoidOutcome {
        self.leanchecker_paranoid
    }

    /// Returns the unique six-state combined verdict.
    pub const fn verdict(self) -> CombinedVerdict {
        self.verdict
    }

    /// Returns `true` when one checker accepted and the other rejected or did
    /// not accept: `(Accepted, NotAccepted)` or `(Rejected, Accepted)`.
    pub const fn checker_disagreement(self) -> bool {
        self.checker_disagreement
    }

    /// Returns `true` if and only if the combined verdict is
    /// [`CombinedVerdict::ResourceExhausted`] (the four cells where budget
    /// exhaustion is not masked by a higher-priority verdict; callers can
    /// inspect [`Self::con_ron`] and [`Self::leanchecker_paranoid`] for
    /// per-checker exhaustion).
    pub const fn retryable_with_larger_budget(self) -> bool {
        self.retryable_with_larger_budget
    }

    /// Returns `true` if and only if both checkers accepted.
    pub const fn is_accepted(self) -> bool {
        match self.verdict {
            CombinedVerdict::Accepted => true,
            CombinedVerdict::Rejected
            | CombinedVerdict::NotAccepted
            | CombinedVerdict::Error
            | CombinedVerdict::ResourceExhausted
            | CombinedVerdict::Declined => false,
        }
    }
}

/// Returns `true` if `bounded_stdout` contains a line reporting that `con-ron`
/// accepted zero declarations (`con-ron: accepted 0 declarations ...`).
///
/// This check is a rejection-only defense against empty exports and is never
/// used to accept a run.
pub fn con_ron_reports_zero_declarations(bounded_stdout: &str) -> bool {
    bounded_stdout.lines().any(|line| {
        let trimmed = line.trim();
        match trimmed.strip_prefix(CON_RON_ZERO_DECLS_PREFIX) {
            Some("") => true,
            Some(rest) => rest.starts_with([' ', '\t', '(']),
            None => false,
        }
    })
}

/// Classifies one `con-ron` run strictly from process/job termination status,
/// using `bounded_stdout` solely to reject an exit-0 zero-declaration run.
///
/// When `status` is [`CheckerProcessStatus::Exited`]`(0)` and this function
/// returns [`ConRonOutcome::Error`], callers that need to record a structured
/// `ZeroDeclarations` diagnostic should also call
/// [`con_ron_reports_zero_declarations`] to confirm that cause.
///
/// Exit codes on pinned `con-ron` (`45af676e`):
/// - `0`: accepted (rejected as `Error` if stdout reports 0 declarations)
/// - `1`: rejected (invalid declaration or invalid UTF-8 / lone surrogate)
/// - `2`: declined (`NotImplemented` or `Native`; not subdivided from text)
/// - `3` or any other code: error (may still stem from resource limits such as
///   thread creation failure under `RLIMIT_AS`)
pub fn classify_con_ron(status: CheckerProcessStatus, bounded_stdout: &str) -> ConRonOutcome {
    match status {
        CheckerProcessStatus::Exited(0) => {
            if con_ron_reports_zero_declarations(bounded_stdout) {
                ConRonOutcome::Error
            } else {
                ConRonOutcome::Accepted
            }
        }
        CheckerProcessStatus::Exited(1) => ConRonOutcome::Rejected,
        CheckerProcessStatus::Exited(2) => ConRonOutcome::Declined,
        CheckerProcessStatus::Exited(3) => ConRonOutcome::Error,
        CheckerProcessStatus::Exited(_) => ConRonOutcome::Error,
        CheckerProcessStatus::Signaled(_) => ConRonOutcome::Error,
        CheckerProcessStatus::ResourceExhausted => ConRonOutcome::ResourceExhausted,
        CheckerProcessStatus::ExecutionError => ConRonOutcome::Error,
    }
}

/// Classifies one `leanchecker-paranoid --from-export` run strictly from its
/// process/job termination status without inspecting stdout or stderr.
///
/// Exit code `1` maps to `NotAccepted` rather than `Rejected` because upstream
/// `leanchecker-paranoid` uses exit code `1` for kernel rejection, quotient
/// post-check failure, parse errors, and uncaught exceptions alike.
pub const fn classify_leanchecker_paranoid(status: CheckerProcessStatus) -> ParanoidOutcome {
    match status {
        CheckerProcessStatus::Exited(0) => ParanoidOutcome::Accepted,
        CheckerProcessStatus::Exited(1) => ParanoidOutcome::NotAccepted,
        CheckerProcessStatus::Exited(_) => ParanoidOutcome::Error,
        CheckerProcessStatus::Signaled(_) => ParanoidOutcome::Error,
        CheckerProcessStatus::ResourceExhausted => ParanoidOutcome::ResourceExhausted,
        CheckerProcessStatus::ExecutionError => ParanoidOutcome::Error,
    }
}

/// Exhaustive 5x4 synthesis function combining `con-ron` and
/// `leanchecker-paranoid` outcomes into a unique six-state verdict.
///
/// Priority order:
/// `Rejected > NotAccepted > Error > ResourceExhausted > Declined > Accepted`.
///
/// - `Accepted` holds if and only if both checkers accepted.
/// - `checker_disagreement` is `true` only on `(Accepted, NotAccepted)` and
///   `(Rejected, Accepted)`.
/// - `retryable_with_larger_budget` is `true` only on the four
///   `ResourceExhausted` cells (positive budget exhaustion; callers may still
///   retry full runs on `Error`).
pub const fn synthesize(con_ron: ConRonOutcome, paranoid: ParanoidOutcome) -> SynthesisResult {
    let (verdict, checker_disagreement, retryable_with_larger_budget) = match (con_ron, paranoid) {
        (ConRonOutcome::Accepted, ParanoidOutcome::Accepted) => {
            (CombinedVerdict::Accepted, false, false)
        }
        (ConRonOutcome::Accepted, ParanoidOutcome::NotAccepted) => {
            (CombinedVerdict::NotAccepted, true, false)
        }
        (ConRonOutcome::Accepted, ParanoidOutcome::ResourceExhausted) => {
            (CombinedVerdict::ResourceExhausted, false, true)
        }
        (ConRonOutcome::Accepted, ParanoidOutcome::Error) => (CombinedVerdict::Error, false, false),

        (ConRonOutcome::Rejected, ParanoidOutcome::Accepted) => {
            (CombinedVerdict::Rejected, true, false)
        }
        (ConRonOutcome::Rejected, ParanoidOutcome::NotAccepted) => {
            (CombinedVerdict::Rejected, false, false)
        }
        (ConRonOutcome::Rejected, ParanoidOutcome::ResourceExhausted) => {
            (CombinedVerdict::Rejected, false, false)
        }
        (ConRonOutcome::Rejected, ParanoidOutcome::Error) => {
            (CombinedVerdict::Rejected, false, false)
        }

        (ConRonOutcome::Declined, ParanoidOutcome::Accepted) => {
            (CombinedVerdict::Declined, false, false)
        }
        (ConRonOutcome::Declined, ParanoidOutcome::NotAccepted) => {
            (CombinedVerdict::NotAccepted, false, false)
        }
        (ConRonOutcome::Declined, ParanoidOutcome::ResourceExhausted) => {
            (CombinedVerdict::ResourceExhausted, false, true)
        }
        (ConRonOutcome::Declined, ParanoidOutcome::Error) => (CombinedVerdict::Error, false, false),

        (ConRonOutcome::ResourceExhausted, ParanoidOutcome::Accepted) => {
            (CombinedVerdict::ResourceExhausted, false, true)
        }
        (ConRonOutcome::ResourceExhausted, ParanoidOutcome::NotAccepted) => {
            (CombinedVerdict::NotAccepted, false, false)
        }
        (ConRonOutcome::ResourceExhausted, ParanoidOutcome::ResourceExhausted) => {
            (CombinedVerdict::ResourceExhausted, false, true)
        }
        (ConRonOutcome::ResourceExhausted, ParanoidOutcome::Error) => {
            (CombinedVerdict::Error, false, false)
        }

        (ConRonOutcome::Error, ParanoidOutcome::Accepted) => (CombinedVerdict::Error, false, false),
        (ConRonOutcome::Error, ParanoidOutcome::NotAccepted) => {
            (CombinedVerdict::NotAccepted, false, false)
        }
        (ConRonOutcome::Error, ParanoidOutcome::ResourceExhausted) => {
            (CombinedVerdict::Error, false, false)
        }
        (ConRonOutcome::Error, ParanoidOutcome::Error) => (CombinedVerdict::Error, false, false),
    };
    SynthesisResult {
        con_ron,
        leanchecker_paranoid: paranoid,
        verdict,
        checker_disagreement,
        retryable_with_larger_budget,
    }
}

define_unit_enum!(
    "Structured rejection kind for checker binary verification and private staging.",
    BinaryVerifyErrorKind {
        NotFound => "not_found",
        SymlinkRejected => "symlink_rejected",
        DirectoryRejected => "directory_rejected",
        NotRegularFile => "not_regular_file",
        EmptyBinary => "empty_binary",
        BinaryTooLarge => "binary_too_large",
        DigestMismatch => "digest_mismatch",
        InvalidProgramName => "invalid_program_name",
        LibDirPresent => "lib_dir_present",
        IoError => "io_error",
    }
);

define_error!(
    "Error returned when verifying or staging a checker binary.",
    BinaryVerifyError,
    BinaryVerifyErrorKind
);

use BinaryVerifyErrorKind as B;

fn berr(kind: B, msg: impl Into<String>) -> BinaryVerifyError {
    BinaryVerifyError::new(kind, msg)
}
fn bpath(kind: B, path: &Path) -> BinaryVerifyError {
    berr(kind, path.display().to_string())
}
fn bio(path: &Path, err: io::Error) -> BinaryVerifyError {
    let kind = if err.kind() == io::ErrorKind::NotFound {
        B::NotFound
    } else {
        B::IoError
    };
    berr(kind, format!("{}: {err}", path.display()))
}
fn map_fs(err: FsError) -> BinaryVerifyError {
    let kind = match err.kind {
        FsErrorKind::NotFound => B::NotFound,
        FsErrorKind::SymlinkRejected => B::SymlinkRejected,
        FsErrorKind::DirectoryRejected => B::DirectoryRejected,
        FsErrorKind::NotRegularFile => B::NotRegularFile,
        FsErrorKind::NotDirectory | FsErrorKind::IoError => B::IoError,
    };
    berr(kind, err.message())
}

/// Verified metadata of a regular binary whose SHA-256 matches the expected
/// digest.
///
/// Production callers should obtain this via [`verify_checker_binary`], which
/// uses the compiled digest pinned for [`CheckerKind`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedBinary {
    digest: Digest,
    bytes: u64,
}

impl VerifiedBinary {
    pub const fn digest(self) -> Digest {
        self.digest
    }
    pub const fn bytes(self) -> u64 {
        self.bytes
    }
}

/// Private executable copy of a verified checker binary stored at
/// `<private_dir>/bin/<program>` with mode `0o500` inside a `0o700` directory
/// whose `<private_dir>/lib` sibling is confirmed absent.
///
/// Call [`StagedBinary::close`] for error-checked removal; dropping performs
/// best-effort cleanup.
#[derive(Debug)]
pub struct StagedBinary {
    private_dir: PathBuf,
    exec_path: PathBuf,
    digest: Digest,
    bytes: u64,
    closed: bool,
}

impl StagedBinary {
    pub fn private_dir(&self) -> &Path {
        &self.private_dir
    }
    pub fn exec_path(&self) -> &Path {
        &self.exec_path
    }
    pub const fn digest(&self) -> Digest {
        self.digest
    }
    pub const fn bytes(&self) -> u64 {
        self.bytes
    }
    /// Removes the private staging directory and reports any cleanup I/O error.
    pub fn close(mut self) -> Result<(), BinaryVerifyError> {
        self.closed = true;
        let dir = fs_util::ensure_dir(&self.private_dir, false).map_err(map_fs)?;
        fs_util::remove_private_dir(&dir).map_err(|e| bio(&dir, e))
    }
}

impl Drop for StagedBinary {
    fn drop(&mut self) {
        if !self.closed {
            let _ = fs_util::remove_private_dir(&self.private_dir);
        }
    }
}

/// Verifies `path` against the pinned SHA-256 digest of `checker` without
/// following a symlink on the final path component or blocking on FIFOs.
pub fn verify_checker_binary(
    checker: CheckerKind,
    path: &Path,
) -> Result<VerifiedBinary, BinaryVerifyError> {
    verify_binary_digest(path, checker.expected_digest(), MAX_CHECKER_BINARY_BYTES)
}

/// Verifies `path` against `expected` SHA-256 digest and `max_bytes` without
/// following a symlink on the final path component or blocking on FIFOs.
pub fn verify_binary_digest(
    path: &Path,
    expected: Digest,
    max_bytes: u64,
) -> Result<VerifiedBinary, BinaryVerifyError> {
    let src = fs_util::open_no_follow(path).map_err(map_fs)?;
    let (bytes, digest) = stream_hash_binary(path, src, None, max_bytes)?;
    if digest != expected {
        return Err(berr(
            B::DigestMismatch,
            format!(
                "{}: digest {digest} does not match expected {expected}",
                path.display()
            ),
        ));
    }
    Ok(VerifiedBinary { digest, bytes })
}

/// Verifies `source_path` against `checker`'s pinned SHA-256 while streaming it
/// into a fresh private `0o700` directory at `<dir>/bin/<binary_name>` (`0o500`)
/// and confirming `<dir>/lib` does not exist.
///
/// Callers that pass [`StagedBinary::exec_path`] to a subprocess runner whose
/// working directory may change should supply an absolute `private_parent`.
pub fn stage_verified_checker_binary(
    checker: CheckerKind,
    source_path: &Path,
    private_parent: &Path,
) -> Result<StagedBinary, BinaryVerifyError> {
    stage_verified_binary_with_digest(
        checker.binary_name(),
        source_path,
        private_parent,
        checker.expected_digest(),
        MAX_CHECKER_BINARY_BYTES,
    )
}

/// Verifies `source_path` against `expected` SHA-256 while streaming it into a
/// fresh private `0o700` directory at `<dir>/bin/<program_name>` (`0o500`) and
/// confirming `<dir>/lib` does not exist.
pub fn stage_verified_binary_with_digest(
    program_name: &str,
    source_path: &Path,
    private_parent: &Path,
    expected: Digest,
    max_bytes: u64,
) -> Result<StagedBinary, BinaryVerifyError> {
    if !fs_util::is_single_normal_filename(program_name) {
        return Err(berr(
            B::InvalidProgramName,
            format!("invalid checker program name {program_name:?}"),
        ));
    }
    let parent = fs_util::ensure_dir(private_parent, false).map_err(map_fs)?;
    let src = fs_util::open_no_follow(source_path).map_err(map_fs)?;

    let priv_dir = fs_util::create_private_dir(&parent, "krino-checker-bin").map_err(map_fs)?;
    let res = (|| -> Result<StagedBinary, BinaryVerifyError> {
        let bin_dir = priv_dir.join("bin");
        fs_util::create_dir_0700(&bin_dir).map_err(map_fs)?;
        ensure_lib_dir_absent(&priv_dir.join("lib"))?;

        let exec_path = bin_dir.join(program_name);
        let mut dest = fs_util::create_priv_file(&exec_path).map_err(map_fs)?;
        let (bytes, digest) =
            stream_hash_binary(source_path, src, Some((&exec_path, &mut dest)), max_bytes)?;
        dest.flush().map_err(|e| bio(&exec_path, e))?;
        if digest != expected {
            return Err(berr(
                B::DigestMismatch,
                format!(
                    "{}: digest {digest} does not match expected {expected}",
                    source_path.display()
                ),
            ));
        }
        fs_util::set_file_mode(&dest, &exec_path, 0o500).map_err(map_fs)?;
        drop(dest);
        Ok(StagedBinary {
            private_dir: priv_dir.clone(),
            exec_path,
            digest,
            bytes,
            closed: false,
        })
    })();
    match res {
        Ok(staged) => Ok(staged),
        Err(err) => Err(cleanup_after_staging_error(err, &priv_dir)),
    }
}

fn ensure_lib_dir_absent(lib_dir: &Path) -> Result<(), BinaryVerifyError> {
    match fs::symlink_metadata(lib_dir) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        Ok(_) => Err(bpath(B::LibDirPresent, lib_dir)),
        Err(e) => Err(bio(lib_dir, e)),
    }
}

fn cleanup_after_staging_error(err: BinaryVerifyError, priv_dir: &Path) -> BinaryVerifyError {
    match fs_util::remove_private_dir(priv_dir) {
        Ok(()) => err,
        Err(cleanup_err) => berr(
            err.kind(),
            format!(
                "{}; cleanup of private staging directory '{}' also failed: {cleanup_err}",
                err.message(),
                priv_dir.display()
            ),
        ),
    }
}

fn stream_hash_binary(
    src_path: &Path,
    mut src: File,
    mut sink: Option<(&Path, &mut dyn Write)>,
    max_bytes: u64,
) -> Result<(u64, Digest), BinaryVerifyError> {
    let mut hasher = Sha256::new();
    let mut total = 0u64;
    let mut buf = [0u8; 16 * 1024];
    loop {
        let n = match src.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(bio(src_path, e)),
        };
        let chunk = &buf[..n];
        total = total.saturating_add(n as u64);
        if total > max_bytes {
            return Err(berr(
                B::BinaryTooLarge,
                format!(
                    "{}: exceeds maximum binary size {max_bytes}",
                    src_path.display()
                ),
            ));
        }
        if let Some((dp, d)) = sink.as_mut() {
            d.write_all(chunk).map_err(|e| bio(dp, e))?;
        }
        hasher.update(chunk);
    }
    if total == 0 {
        return Err(bpath(B::EmptyBinary, src_path));
    }
    Ok((total, hasher.finalize()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cleanup_after_staging_error_reports_failed_removal() {
        let missing = std::env::temp_dir().join(format!(
            "krino-checker-cleanup-absent-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&missing);
        let original = berr(B::DigestMismatch, "digest mismatch");
        let reported = cleanup_after_staging_error(original, &missing);
        assert_eq!(reported.kind(), B::DigestMismatch);
        assert!(
            reported
                .message()
                .contains("cleanup of private staging directory"),
            "expected cleanup failure detail in {:?}",
            reported.message()
        );
        assert!(reported.message().contains(&missing.display().to_string()));
    }

    #[test]
    fn ensure_lib_dir_absent_distinguishes_absent_present_and_io_error() {
        let dir = fs_util::create_private_dir(&std::env::temp_dir(), "krino-lib-absent-test")
            .expect("create private dir");

        // Absent path succeeds.
        let lib_dir = dir.join("lib");
        assert!(ensure_lib_dir_absent(&lib_dir).is_ok());

        // Existing directory is rejected as LibDirPresent.
        fs::create_dir(&lib_dir).unwrap();
        assert_eq!(
            ensure_lib_dir_absent(&lib_dir).unwrap_err().kind(),
            B::LibDirPresent
        );

        // Non-NotFound error (parent is a regular file -> ENOTDIR on Unix) is rejected as IoError.
        #[cfg(unix)]
        {
            let regular = dir.join("not-a-dir");
            fs::write(&regular, b"x").unwrap();
            let err = ensure_lib_dir_absent(&regular.join("lib")).unwrap_err();
            assert_eq!(err.kind(), B::IoError);
        }

        fs_util::remove_private_dir(&dir).expect("remove private dir");
    }
}
