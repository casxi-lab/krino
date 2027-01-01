//! The Lean release package of `toolchain/lean.toml`: downloaded, compared
//! with its digest and unpacked.
//!
//! The downloaded archive stays in `target/lean/`, where a later run and the
//! cache of a CI job find it. It is compared with the digest every time, and
//! so are the programs that come out of it. When a digest differs, the run
//! fails; no other package is tried.

use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::pins::Lock;

/// The directory of the archive and of the unpacked package.
const DIR: &str = "target/lean";

/// Downloads an address to a file.
pub type Download<'a> = &'a dyn Fn(&str, &Path) -> Result<(), String>;

/// The unpacked package.
#[derive(Debug)]
pub struct Package {
    pub dir: PathBuf,
    /// Whether the archive was there already.
    pub cached: bool,
}

impl Package {
    /// The path of a program of the package.
    pub fn program(&self, name: &str) -> PathBuf {
        self.dir.join("bin").join(name)
    }
}

/// Runs `program` and returns its standard output, or why it failed.
pub fn output<I, S>(program: impl AsRef<OsStr>, args: I) -> Result<String, String>
where
    I: IntoIterator<Item = S>,
    S: AsRef<OsStr>,
{
    let name = program.as_ref().to_string_lossy().into_owned();
    let output = Command::new(&program)
        .args(args)
        .output()
        .map_err(|error| format!("cannot run {name}: {error}"))?;
    if output.status.success() {
        Ok(String::from_utf8_lossy(&output.stdout).into_owned())
    } else {
        let detail = String::from_utf8_lossy(&output.stderr);
        Err(format!("{name}: {}: {}", output.status, detail.trim()))
    }
}

/// Fails on a computer that cannot run the package.
pub fn supported() -> Result<(), String> {
    if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        Ok(())
    } else {
        Err("the Lean package of toolchain/lean.toml runs on 64-bit Arm Linux only".to_string())
    }
}

/// Downloads `url` with curl.
pub fn curl(url: &str, to: &Path) -> Result<(), String> {
    let options = [
        "--fail",
        "--silent",
        "--show-error",
        "--location",
        "--proto",
        "=https",
        "--retry",
        "3",
        "--connect-timeout",
        "30",
        "--max-time",
        "600",
        "--output",
    ];
    let args = options.map(OsStr::new).into_iter();
    output("curl", args.chain([to.as_os_str(), OsStr::new(url)])).map(drop)
}

/// Fails unless the file at `path` has the SHA-256 digest `expected`.
fn compare(path: &Path, expected: &str) -> Result<(), String> {
    let printed = output("sha256sum", [path])?;
    let found = printed.split_whitespace().next().unwrap_or_default();
    if found == expected {
        Ok(())
    } else {
        Err(format!(
            "{} has the SHA-256 digest {found}, and toolchain/lean.toml says {expected}",
            path.display()
        ))
    }
}

/// Takes the package from `target/lean/`, or downloads it, and unpacks it.
pub fn install(root: &Path, lock: &Lock, download: Download) -> Result<Package, String> {
    let dir = root.join(DIR);
    let io = |error: std::io::Error| format!("cannot write to {}: {error}", dir.display());
    fs::create_dir_all(&dir).map_err(io)?;
    let url = lock.package.url.get_ref();
    let digest = lock.package.sha256.get_ref();
    let archive = dir.join(url.rsplit('/').next().unwrap_or_default());
    let cached = archive.exists();
    if cached {
        compare(&archive, digest)
            .map_err(|error| format!("{error}; delete the file to download it again"))?;
    } else {
        // Under its own name, the archive is always a complete one.
        let part = dir.join("download.part");
        download(url, &part)?;
        compare(&part, digest)?;
        fs::rename(&part, &archive).map_err(io)?;
    }
    let unpacked = dir.join("package");
    if unpacked.exists() {
        fs::remove_dir_all(&unpacked).map_err(io)?;
    }
    fs::create_dir(&unpacked).map_err(io)?;
    let options = ["--zstd", "--strip-components=1", "-xf"].map(OsStr::new);
    let paths = [archive.as_os_str(), OsStr::new("-C"), unpacked.as_os_str()];
    output("tar", options.into_iter().chain(paths))?;
    let package = Package {
        dir: unpacked,
        cached,
    };
    for (name, digest) in lock.programs.list() {
        compare(&package.program(name), digest.get_ref())?;
    }
    for (rel, digest) in lock.files.list() {
        compare(&package.dir.join(rel), digest.get_ref())?;
    }
    Ok(package)
}

/// The commit that `lean --githash` prints. Fails when it is not `commit`.
pub fn check_commit(lean: &Path, commit: &str) -> Result<String, String> {
    let printed = output(lean, ["--githash"])?;
    if printed.trim() == commit {
        Ok(printed.trim().to_string())
    } else {
        Err(format!(
            "`{} --githash` prints {}, not {commit}",
            lean.display(),
            printed.trim()
        ))
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use super::*;
    use crate::scratch::Scratch;

    fn digest(path: &Path) -> String {
        let printed = output("sha256sum", [path]).unwrap();
        printed.split_whitespace().next().unwrap().to_string()
    }

    /// Makes a package whose programs are small scripts, and the lock that
    /// names it.
    fn made_up_package(scratch: &Scratch) -> (PathBuf, Lock) {
        let mut text = fs::read_to_string(crate::repo::root().join(crate::pins::LOCK)).unwrap();
        let locked: Lock = toml::from_str(&text).unwrap();
        for (name, old) in locked.programs.list() {
            let path = format!("lean-9.9.9-linux_aarch64/bin/{name}");
            let program = scratch.write(&path, format!("#!/bin/sh\necho {name}\n"));
            text = text.replace(old.get_ref(), &digest(&program));
        }
        for (rel, old) in locked.files.list() {
            let path = format!("lean-9.9.9-linux_aarch64/{rel}");
            let file = scratch.write(&path, format!("#define LEAN_IS_STAGE0 0\n/* {rel} */\n"));
            text = text.replace(old.get_ref(), &digest(&file));
        }
        let archive = scratch.path().join("made-up.tar.zst");
        let args = [
            OsStr::new("--zstd"),
            OsStr::new("-cf"),
            archive.as_os_str(),
            OsStr::new("-C"),
            scratch.path().as_os_str(),
            OsStr::new("lean-9.9.9-linux_aarch64"),
        ];
        output("tar", args).unwrap();
        let text = text.replace(locked.package.sha256.get_ref(), &digest(&archive));
        (archive, toml::from_str(&text).unwrap())
    }

    #[test]
    fn a_package_is_downloaded_once() {
        let scratch = Scratch::new();
        let (archive, lock) = made_up_package(&scratch);
        let downloads = Cell::new(0);
        let download = |url: &str, to: &Path| {
            assert_eq!(url, lock.package.url.get_ref());
            downloads.set(downloads.get() + 1);
            fs::copy(&archive, to)
                .map(drop)
                .map_err(|error| error.to_string())
        };
        for cached in [false, true] {
            let package = install(scratch.path(), &lock, &download).unwrap();
            assert_eq!(package.cached, cached);
            let text = fs::read_to_string(package.program("con-ron")).unwrap();
            assert_eq!(text, "#!/bin/sh\necho con-ron\n");
            // What an earlier run left in the package does not stay.
            assert!(!package.dir.join("more").exists());
            fs::write(package.dir.join("more"), "").unwrap();
        }
        assert_eq!(downloads.get(), 1);
    }

    #[test]
    fn a_failed_download_fails_the_run() {
        let scratch = Scratch::new();
        let (_, lock) = made_up_package(&scratch);
        let download = |_: &str, _: &Path| Err("no network".to_string());
        let error = install(scratch.path(), &lock, &download).unwrap_err();
        assert_eq!(error, "no network");
    }

    #[test]
    fn another_archive_is_refused_and_not_kept() {
        let scratch = Scratch::new();
        let (_, lock) = made_up_package(&scratch);
        let download =
            |_: &str, to: &Path| fs::write(to, "another file").map_err(|error| error.to_string());
        for _ in 0..2 {
            let error = install(scratch.path(), &lock, &download).unwrap_err();
            assert!(
                error.contains("download.part has the SHA-256 digest"),
                "{error}"
            );
        }
    }

    #[test]
    fn a_changed_archive_in_the_cache_is_refused() {
        let scratch = Scratch::new();
        let (archive, lock) = made_up_package(&scratch);
        let download = |_: &str, to: &Path| {
            fs::copy(&archive, to)
                .map(drop)
                .map_err(|error| error.to_string())
        };
        install(scratch.path(), &lock, &download).unwrap();
        let name = lock.package.url.get_ref().rsplit('/').next().unwrap();
        fs::write(scratch.path().join(DIR).join(name), "another file").unwrap();
        let error = install(scratch.path(), &lock, &download).unwrap_err();
        assert!(
            error.ends_with("; delete the file to download it again"),
            "{error}"
        );
    }

    #[test]
    fn a_program_with_another_digest_is_refused() {
        let scratch = Scratch::new();
        let (archive, mut lock) = made_up_package(&scratch);
        let programs = lock.programs.list();
        let programs = programs.map(|(name, digest)| (name, digest.get_ref().clone()));
        let download = |_: &str, to: &Path| {
            fs::copy(&archive, to)
                .map(drop)
                .map_err(|error| error.to_string())
        };
        let other = "0".repeat(64);
        for (changed, found) in &programs {
            let entry = |(name, digest): &(&str, String)| {
                let digest = if name == changed { &other } else { digest };
                format!("{name:?} = {digest:?}\n")
            };
            let text: String = programs.iter().map(entry).collect();
            lock.programs = toml::from_str(&text).unwrap();
            let error = install(scratch.path(), &lock, &download).unwrap_err();
            let expected = format!("bin/{changed} has the SHA-256 digest {found}, ");
            assert!(error.contains(&expected), "{error}");
        }
    }

    #[test]
    fn a_file_with_another_digest_is_refused() {
        let scratch = Scratch::new();
        let (archive, mut lock) = made_up_package(&scratch);
        let files = lock.files.list();
        let files = files.map(|(rel, digest)| (rel, digest.get_ref().clone()));
        let download = |_: &str, to: &Path| {
            fs::copy(&archive, to)
                .map(drop)
                .map_err(|error| error.to_string())
        };
        let other = "0".repeat(64);
        for (changed, found) in &files {
            let entry = |(rel, digest): &(&str, String)| {
                let digest = if rel == changed { &other } else { digest };
                format!("{rel:?} = {digest:?}\n")
            };
            let text: String = files.iter().map(entry).collect();
            lock.files = toml::from_str(&text).unwrap();
            let error = install(scratch.path(), &lock, &download).unwrap_err();
            let expected = format!("{changed} has the SHA-256 digest {found}, ");
            assert!(error.contains(&expected), "{error}");
        }
    }

    #[test]
    fn a_program_of_another_commit_is_refused() {
        // `echo` prints its argument, `--githash`.
        assert_eq!(
            check_commit(Path::new("echo"), "--githash"),
            Ok("--githash".to_string())
        );
        assert_eq!(
            check_commit(Path::new("echo"), "0123"),
            Err("`echo --githash` prints --githash, not 0123".to_string())
        );
    }

    #[test]
    fn a_failing_program_says_why() {
        let error = output("sh", ["-c", "echo no >&2; exit 3"]).unwrap_err();
        assert_eq!(error, "sh: exit status: 3: no");
        assert!(output("no-such-program", ["x"]).is_err());
    }
}
