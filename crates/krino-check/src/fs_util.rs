//! Shared safe file-system helpers for `seal` and `checker`.
//!
//! All helpers forbid unsafe code, use `O_NOFOLLOW | O_NONBLOCK` on Unix to
//! avoid following symlinks on the final path component or blocking on FIFOs,
//! and map I/O errors through a small crate-internal [`FsError`] enum so
//! callers preserve their own public error types.

use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FsErrorKind {
    NotFound,
    SymlinkRejected,
    DirectoryRejected,
    NotRegularFile,
    NotDirectory,
    IoError,
}

#[derive(Debug)]
pub(crate) struct FsError {
    pub(crate) kind: FsErrorKind,
    pub(crate) path: PathBuf,
    pub(crate) detail: Option<String>,
}

impl FsError {
    fn at(kind: FsErrorKind, path: &Path) -> Self {
        Self {
            kind,
            path: path.to_path_buf(),
            detail: None,
        }
    }

    fn with_detail(kind: FsErrorKind, path: &Path, detail: impl Into<String>) -> Self {
        Self {
            kind,
            path: path.to_path_buf(),
            detail: Some(detail.into()),
        }
    }

    fn from_io(path: &Path, err: io::Error) -> Self {
        let kind = if err.kind() == io::ErrorKind::NotFound {
            FsErrorKind::NotFound
        } else {
            FsErrorKind::IoError
        };
        Self::with_detail(kind, path, err.to_string())
    }

    pub(crate) fn message(&self) -> String {
        match &self.detail {
            Some(detail) => format!("{}: {detail}", self.path.display()),
            None => self.path.display().to_string(),
        }
    }
}

/// Returns `true` when `name` is a single normal file-name component without
/// separators, NUL bytes, control characters, `.`, or `..`.
pub(crate) fn is_single_normal_filename(name: &str) -> bool {
    let path = Path::new(name);
    let mut comps = path.components();
    let bad_ch = name.is_empty()
        || matches!(name, "." | "..")
        || name.contains(['/', '\\', '\0'])
        || name.chars().any(char::is_control);
    !bad_ch
        && matches!(
            (comps.next(), comps.next()),
            (Some(Component::Normal(_)), None)
        )
}

/// Opens a regular file for reading without following a symlink on the final
/// path component or blocking on a writerless FIFO.
pub(crate) fn open_no_follow(path: &Path) -> Result<File, FsError> {
    let check_ft = |m: io::Result<fs::Metadata>| -> Result<(), FsError> {
        let ft = m.map_err(|e| FsError::from_io(path, e))?.file_type();
        if ft.is_symlink() {
            return Err(FsError::at(FsErrorKind::SymlinkRejected, path));
        }
        if ft.is_dir() {
            return Err(FsError::at(FsErrorKind::DirectoryRejected, path));
        }
        if !ft.is_file() {
            return Err(FsError::at(FsErrorKind::NotRegularFile, path));
        }
        Ok(())
    };
    #[cfg(not(unix))]
    check_ft(fs::symlink_metadata(path))?;
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    }
    let file = opts.open(path).map_err(|e| {
        #[cfg(unix)]
        if e.raw_os_error() == Some(libc::ELOOP) {
            return FsError::at(FsErrorKind::SymlinkRejected, path);
        }
        FsError::from_io(path, e)
    })?;
    check_ft(file.metadata())?;
    Ok(file)
}

/// Verifies that `path` is a non-symlink directory (creating it when `create`
/// is `true` and it does not exist).
pub(crate) fn ensure_dir(path: &Path, create: bool) -> Result<PathBuf, FsError> {
    let norm: PathBuf = path.components().collect();
    match fs::symlink_metadata(&norm) {
        Ok(m) if m.file_type().is_symlink() => {
            Err(FsError::at(FsErrorKind::SymlinkRejected, &norm))
        }
        Ok(m) if !m.is_dir() => Err(FsError::with_detail(
            FsErrorKind::NotDirectory,
            &norm,
            "not a directory",
        )),
        Ok(_) => Ok(norm),
        Err(e) if create && e.kind() == io::ErrorKind::NotFound => {
            fs::create_dir_all(&norm).map_err(|err| FsError::from_io(&norm, err))?;
            Ok(norm)
        }
        Err(e) => Err(FsError::from_io(&norm, e)),
    }
}

/// Creates a single new directory with mode `0o700`.
pub(crate) fn create_dir_0700(dir: &Path) -> Result<(), FsError> {
    let mut b = DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        b.mode(0o700);
    }
    b.create(dir).map_err(|e| FsError::from_io(dir, e))?;
    set_path_mode(dir, 0o700)
}

/// Allocates a fresh private `0o700` directory under `parent` using `prefix`.
pub(crate) fn create_private_dir(parent: &Path, prefix: &str) -> Result<PathBuf, FsError> {
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let pid = std::process::id();
    let ns = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    for _ in 0..1024 {
        let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = parent.join(format!("{prefix}-{pid}-{ns:x}-{seq}"));
        let mut b = DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            b.mode(0o700);
        }
        match b.create(&dir) {
            Ok(()) => {
                if let Err(e) = set_path_mode(&dir, 0o700) {
                    return Err(cleanup_dir_after_mode_error(e, &dir));
                }
                return Ok(dir);
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(FsError::from_io(&dir, e)),
        }
    }
    Err(FsError::at(FsErrorKind::IoError, parent))
}

fn cleanup_dir_after_mode_error(err: FsError, dir: &Path) -> FsError {
    match fs::remove_dir(dir) {
        Ok(()) => err,
        Err(cleanup_err) => FsError::with_detail(
            err.kind,
            &err.path,
            format!(
                "{}; cleanup of private directory '{}' also failed: {cleanup_err}",
                err.detail.as_deref().unwrap_or("set permissions failed"),
                dir.display()
            ),
        ),
    }
}

/// Creates a new exclusive file (`create_new(true)`) with mode `0o600`.
pub(crate) fn create_priv_file(path: &Path) -> Result<File, FsError> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    opts.open(path).map_err(|e| FsError::from_io(path, e))
}

/// Sets Unix permission bits on an open file handle (or read-only flag on
/// non-Unix when `mode` removes write bits).
pub(crate) fn set_file_mode(file: &File, path: &Path, mode: u32) -> Result<(), FsError> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        file.set_permissions(fs::Permissions::from_mode(mode))
            .map_err(|e| FsError::from_io(path, e))
    }
    #[cfg(not(unix))]
    if mode == 0o400 || mode == 0o500 {
        let mut perms = file
            .metadata()
            .map_err(|e| FsError::from_io(path, e))?
            .permissions();
        perms.set_readonly(true);
        file.set_permissions(perms)
            .map_err(|e| FsError::from_io(path, e))
    } else {
        Ok(())
    }
}

/// Sets Unix permission bits on a directory path.
pub(crate) fn set_path_mode(path: &Path, mode: u32) -> Result<(), FsError> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(mode))
            .map_err(|e| FsError::from_io(path, e))
    }
    #[cfg(not(unix))]
    {
        let _ = (path, mode);
        Ok(())
    }
}

// Invoked in production only on `#[cfg(not(unix))]` (where `set_readonly(false)`
// is the standard portable API); compiled under `#[cfg(test)]` on Unix solely to
// test the symlink-skipping traversal in CI.
#[cfg(any(not(unix), test))]
#[allow(clippy::permissions_set_readonly_false)]
fn clear_readonly_tree(dir: &Path) {
    let Ok(meta) = fs::symlink_metadata(dir) else {
        return;
    };
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return;
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let Ok(ft) = entry.file_type() else {
            continue;
        };
        if ft.is_symlink() {
            continue;
        }
        let p = entry.path();
        if ft.is_dir() {
            clear_readonly_tree(&p);
        } else if let Ok(mut perms) = fs::symlink_metadata(&p).map(|m| m.permissions())
            && perms.readonly()
        {
            perms.set_readonly(false);
            let _ = fs::set_permissions(&p, perms);
        }
    }
}

/// Removes a private directory recursively, clearing read-only flags on
/// non-Unix platforms first without following symlinks.
pub(crate) fn remove_private_dir(dir: &Path) -> io::Result<()> {
    #[cfg(not(unix))]
    clear_readonly_tree(dir);
    fs::remove_dir_all(dir)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn create_priv_file_sets_initial_mode_0600() {
        use std::os::unix::fs::PermissionsExt;

        let dir = create_private_dir(&std::env::temp_dir(), "krino-fs-util-test")
            .expect("create private dir");
        let file_path = dir.join("secret");
        let file = create_priv_file(&file_path).expect("create priv file");
        let mode = file.metadata().unwrap().permissions().mode() & 0o777;
        drop(file);
        remove_private_dir(&dir).expect("remove private dir");
        assert_eq!(mode, 0o600);
    }

    #[cfg(unix)]
    #[test]
    fn clear_readonly_tree_clears_real_subdirs_and_skips_dir_symlinks() {
        use std::os::unix::fs::{PermissionsExt, symlink};

        let root = create_private_dir(&std::env::temp_dir(), "krino-readonly-tree-test")
            .expect("create test root");
        let outside = root.join("outside");
        let priv_dir = root.join("priv");
        let inner_sub = priv_dir.join("bin");
        fs::create_dir(&outside).unwrap();
        fs::create_dir(&priv_dir).unwrap();
        fs::create_dir(&inner_sub).unwrap();

        let outside_file = outside.join("victim");
        fs::write(&outside_file, b"keep-readonly").unwrap();
        fs::set_permissions(&outside_file, fs::Permissions::from_mode(0o400)).unwrap();

        let outside_direct = root.join("victim-direct");
        fs::write(&outside_direct, b"keep-direct-readonly").unwrap();
        fs::set_permissions(&outside_direct, fs::Permissions::from_mode(0o400)).unwrap();

        let inner_file = inner_sub.join("staged");
        fs::write(&inner_file, b"clear-readonly").unwrap();
        fs::set_permissions(&inner_file, fs::Permissions::from_mode(0o400)).unwrap();

        let dir_link = priv_dir.join("escape-dir-link");
        symlink(&outside, &dir_link).unwrap();
        let file_link = priv_dir.join("escape-file-link");
        symlink(&outside_direct, &file_link).unwrap();

        clear_readonly_tree(&priv_dir);
        // Calling clear_readonly_tree directly on a symlink root must also be a no-op.
        clear_readonly_tree(&dir_link);

        // Real nested file inside priv_dir had its read-only bit cleared.
        assert!(
            !fs::symlink_metadata(&inner_file)
                .unwrap()
                .permissions()
                .readonly(),
            "expected inner read-only file to become writable"
        );
        // Outside targets behind directory and file symlinks were untouched.
        assert_eq!(fs::read(&outside_file).unwrap(), b"keep-readonly");
        assert!(
            fs::symlink_metadata(&outside_file)
                .unwrap()
                .permissions()
                .readonly(),
            "clear_readonly_tree must not follow directory symlinks"
        );
        assert_eq!(fs::read(&outside_direct).unwrap(), b"keep-direct-readonly");
        assert!(
            fs::symlink_metadata(&outside_direct)
                .unwrap()
                .permissions()
                .readonly(),
            "clear_readonly_tree must not follow file symlinks"
        );
        assert!(
            fs::symlink_metadata(&dir_link)
                .unwrap()
                .file_type()
                .is_symlink()
        );
        assert!(
            fs::symlink_metadata(&file_link)
                .unwrap()
                .file_type()
                .is_symlink()
        );

        // Restore write bits on outside files so cleanup succeeds cleanly.
        fs::set_permissions(&outside_file, fs::Permissions::from_mode(0o600)).unwrap();
        fs::set_permissions(&outside_direct, fs::Permissions::from_mode(0o600)).unwrap();
        remove_private_dir(&root).expect("remove test root");
    }

    #[test]
    fn cleanup_dir_after_mode_error_reports_failed_removal() {
        let missing = std::env::temp_dir().join(format!(
            "krino-fs-util-cleanup-absent-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&missing);
        let original = FsError::with_detail(FsErrorKind::IoError, &missing, "chmod failed");
        let reported = cleanup_dir_after_mode_error(original, &missing);
        assert_eq!(reported.kind, FsErrorKind::IoError);
        let msg = reported.message();
        assert!(msg.contains("chmod failed"), "got {msg:?}");
        assert!(
            msg.contains("cleanup of private directory"),
            "expected cleanup failure detail in {msg:?}"
        );
        assert!(msg.contains(&missing.display().to_string()));
    }
}
