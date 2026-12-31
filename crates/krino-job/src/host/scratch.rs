//! Safe bounded regular-file reads, per-job private `0o700` scratch directories,
//! and coordinator-owned handoff directories.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt;
use std::fs;
use std::io::{self, Read};
#[cfg(unix)]
use std::os::unix::fs::DirBuilderExt;
#[cfg(target_os = "linux")]
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::host::budget::ScratchCleanup;
#[cfg(target_os = "linux")]
use crate::host::sys;
use crate::types::JobId;

static HANDOFF_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

/// Error returned by [`read_regular_file_bounded`].
#[derive(Debug)]
pub enum BoundedReadError {
    /// Target path is a symlink, FIFO, directory, socket, or other non-regular file.
    NotRegularFile,
    /// Target regular file exceeded `max_bytes`.
    TooLarge {
        /// Configured byte ceiling.
        max_bytes: usize,
    },
    /// Underlying filesystem I/O error.
    Io(io::Error),
}

impl fmt::Display for BoundedReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotRegularFile => f.write_str("path is not a regular file"),
            Self::TooLarge { max_bytes } => {
                write!(f, "file exceeds maximum allowed size of {max_bytes} bytes")
            }
            Self::Io(err) => write!(f, "bounded file read I/O error: {err}"),
        }
    }
}

impl Error for BoundedReadError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Io(err) => Some(err),
            Self::NotRegularFile | Self::TooLarge { .. } => None,
        }
    }
}

impl From<io::Error> for BoundedReadError {
    fn from(err: io::Error) -> Self {
        Self::Io(err)
    }
}

/// Safely reads a regular file up to `max_bytes`, returning `Ok(None)` when
/// absent and rejecting symlinks, FIFOs, directories, or oversized files
/// without blocking on `open`.
pub fn read_regular_file_bounded(
    path: &Path,
    max_bytes: usize,
) -> Result<Option<Vec<u8>>, BoundedReadError> {
    let meta = match fs::symlink_metadata(path) {
        Ok(m) => m,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(BoundedReadError::Io(e)),
    };
    if !meta.is_file() {
        return Err(BoundedReadError::NotRegularFile);
    }

    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(target_os = "linux")]
    opts.custom_flags(sys::O_NOFOLLOW_FLAG | sys::O_NONBLOCK_FLAG);
    let file = match opts.open(path) {
        Ok(f) => f,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        #[cfg(target_os = "linux")]
        Err(e) if e.raw_os_error() == Some(sys::ELOOP_ERRNO) => {
            return Err(BoundedReadError::NotRegularFile);
        }
        Err(e) => return Err(BoundedReadError::Io(e)),
    };
    if !file.metadata()?.is_file() {
        return Err(BoundedReadError::NotRegularFile);
    }

    let limit = max_bytes.saturating_add(1);
    let mut buf = Vec::with_capacity(max_bytes.min(4096));
    file.take(limit as u64).read_to_end(&mut buf)?;
    if buf.len() > max_bytes {
        return Err(BoundedReadError::TooLarge { max_bytes });
    }
    Ok(Some(buf))
}

fn create_private_dir(path: &Path) -> io::Result<()> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    builder.mode(0o700);
    builder.create(path)
}

/// Creates a private `0o700` per-job scratch directory inside `runtime_dir`.
/// Fails if the directory already exists.
pub fn create_private_job_scratch(
    runtime_dir: &Path,
    job_id: JobId,
    seq: u64,
) -> io::Result<PathBuf> {
    let dir = runtime_dir.join(format!("scratch-{}-{seq}", job_id.get()));
    create_private_dir(&dir)?;
    Ok(dir)
}

/// Cleans a job's private scratch directory strictly after confirmed teardown.
/// Never silences deletion errors or deletes scratch on unconfirmed teardown.
pub fn cleanup_job_scratch(path: &Path, teardown_confirmed: bool) -> ScratchCleanup {
    let rendered = path.to_string_lossy().into_owned();
    if !teardown_confirmed {
        return ScratchCleanup::RetainedUnconfirmedTeardown { path: rendered };
    }
    match fs::remove_dir_all(path) {
        Err(e) if e.kind() != io::ErrorKind::NotFound => ScratchCleanup::CleanupFailed {
            path: rendered,
            error: e.to_string(),
        },
        _ => ScratchCleanup::Cleaned,
    }
}

/// Coordinator-owned private `0o700` handoff directory independent of per-job
/// scratch so exported artifacts outlive compile scratch cleanup for read-only
/// inspection by a check worker.
#[derive(Debug)]
pub struct HandoffDir {
    path: PathBuf,
    cleaned: bool,
}

impl HandoffDir {
    /// Creates a new `0o700` handoff directory under the system temp directory.
    pub fn new(label: &str) -> io::Result<Self> {
        Self::new_in(&std::env::temp_dir(), label)
    }

    /// Creates a new `0o700` handoff directory directly under `parent`.
    pub fn new_in(parent: &Path, label: &str) -> io::Result<Self> {
        let safe_label: String = label
            .chars()
            .filter(|c| c.is_ascii_alphanumeric() || *c == '-' || *c == '_')
            .take(32)
            .collect();
        let tag = if safe_label.is_empty() {
            "handoff"
        } else {
            &safe_label
        };
        let seq = HANDOFF_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let mut suffix = format!("{}-{seq}", std::process::id());
        #[cfg(unix)]
        if let Ok(mut f) = fs::File::open("/dev/urandom") {
            let mut b = [0u8; 6];
            if f.read_exact(&mut b).is_ok() {
                suffix.push('-');
                for byte in b {
                    suffix.push_str(&format!("{byte:02x}"));
                }
            }
        }
        let path = parent.join(format!("krino-handoff-{tag}-{suffix}"));
        create_private_dir(&path)?;
        Ok(Self {
            path,
            cleaned: false,
        })
    }

    /// Returns the filesystem path of this handoff directory.
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Explicitly removes the handoff directory and marks it cleaned.
    pub fn cleanup(&mut self) -> io::Result<()> {
        if self.cleaned {
            return Ok(());
        }
        if let Err(e) = fs::remove_dir_all(&self.path)
            && e.kind() != io::ErrorKind::NotFound
        {
            return Err(e);
        }
        self.cleaned = true;
        Ok(())
    }
}

impl Drop for HandoffDir {
    fn drop(&mut self) {
        if !self.cleaned {
            let _ = fs::remove_dir_all(&self.path);
            self.cleaned = true;
        }
    }
}
