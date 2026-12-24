//! The Lean source of `engine/upstream.toml`, as a clone in `target/engine/`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus};

use crate::pins::Upstream;
use crate::repo;

/// The directory of the clone.
const DIR: &str = "target/engine/lean4";

/// Runs a command with its output in that of this process.
pub fn run(command: &mut Command) -> Result<(), String> {
    let shown = format!("{command:?}");
    println!("$ {shown}");
    let status: ExitStatus = command
        .status()
        .map_err(|error| format!("cannot run {shown}: {error}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("{shown}: {status}"))
    }
}

/// Clones the source anew. It is a clone of its own and not a worktree: the
/// build of Lean reads the commit from the files in `.git`, and in a worktree
/// it would find that of another checkout.
pub fn clone(root: &Path, upstream: &Upstream) -> Result<PathBuf, String> {
    let dir = root.join(DIR);
    if dir.exists() {
        fs::remove_dir_all(&dir)
            .map_err(|error| format!("cannot remove {}: {error}", dir.display()))?;
    }
    let tag = upstream.tag.get_ref();
    let mut git = repo::git(root);
    git.args(["-c", "advice.detachedHead=false", "clone", "--depth", "1"]);
    git.args(["--branch", tag, upstream.repository.get_ref(), DIR]);
    run(&mut git)?;
    let commit = upstream.commit.get_ref();
    let head = head(&dir)?;
    if head != *commit {
        return Err(format!("{tag} is the commit {head}, not {commit}"));
    }
    Ok(dir)
}

/// The commit that is checked out in `dir`.
pub fn head(dir: &Path) -> Result<String, String> {
    let printed = repo::git_output(dir, &["rev-parse", "HEAD"])?;
    Ok(String::from_utf8_lossy(&printed).trim().to_string())
}

/// The tracked files in `dir` that differ from the index or, with the argument
/// `HEAD`, from the commit, in path order.
pub fn changed(dir: &Path, from: &[&str]) -> Result<Vec<String>, String> {
    let args = [&["diff", "--name-only", "--no-renames", "-z"], from].concat();
    let printed = repo::git_output(dir, &args)?;
    let mut files: Vec<String> = String::from_utf8_lossy(&printed)
        .split_terminator('\0')
        .map(str::to_string)
        .collect();
    files.sort();
    Ok(files)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scratch::Scratch;

    /// A repository with one commit, which has the tag `v9.9.9`.
    fn upstream(scratch: &Scratch) -> Upstream {
        let origin = scratch.write("origin/src/a.txt", "a\n");
        let dir = origin.parent().unwrap().parent().unwrap();
        for args in [
            &["init", "--quiet"][..],
            &["add", "."],
            &[
                "-c",
                "user.name=A",
                "-c",
                "user.email=a@example.org",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "--quiet",
                "--no-verify",
                "-m",
                "One",
            ],
            &["tag", "v9.9.9"],
        ] {
            repo::git_output(dir, args).unwrap();
        }
        let commit = head(dir).unwrap();
        let text = format!(
            "repository = {:?}\ntag = \"v9.9.9\"\ncommit = \"{commit}\"\n",
            format!("file://{}", dir.display())
        );
        toml::from_str(&text).unwrap()
    }

    #[test]
    fn a_clone_is_at_the_commit_and_shows_its_changes() {
        let scratch = Scratch::new();
        let upstream = upstream(&scratch);
        let dir = clone(scratch.path(), &upstream).unwrap();
        assert!(dir.join(".git").is_dir());
        let a = || Ok(vec!["src/a.txt".to_string()]);
        assert_eq!(changed(&dir, &["HEAD"]), Ok(Vec::new()));
        fs::write(dir.join("src/a.txt"), "b\n").unwrap();
        assert_eq!(changed(&dir, &["HEAD"]), a());
        assert_eq!(changed(&dir, &[]), a());
        repo::git_output(&dir, &["add", "."]).unwrap();
        assert_eq!(changed(&dir, &["HEAD"]), a());
        assert_eq!(changed(&dir, &[]), Ok(Vec::new()));
        // A file with a new name is two changes.
        repo::git_output(&dir, &["reset", "--quiet", "--hard"]).unwrap();
        repo::git_output(&dir, &["mv", "src/a.txt", "src/b.txt"]).unwrap();
        let both = ["src/a.txt", "src/b.txt"].map(str::to_string).to_vec();
        assert_eq!(changed(&dir, &["HEAD"]), Ok(both));
        // A second clone does not keep the change.
        let dir = clone(scratch.path(), &upstream).unwrap();
        assert_eq!(changed(&dir, &["HEAD"]), Ok(Vec::new()));
    }

    #[test]
    fn a_tag_that_moved_is_refused() {
        let scratch = Scratch::new();
        let upstream = upstream(&scratch);
        let head = upstream.commit.get_ref().clone();
        let other = "0".repeat(40);
        let text = format!(
            "repository = {:?}\ntag = \"v9.9.9\"\ncommit = \"{other}\"\n",
            upstream.repository.get_ref()
        );
        let error = clone(scratch.path(), &toml::from_str(&text).unwrap()).unwrap_err();
        assert_eq!(error, format!("v9.9.9 is the commit {head}, not {other}"));
    }

    #[test]
    fn a_command_that_fails_is_reported() {
        assert_eq!(run(Command::new("sh").args(["-c", "true"])), Ok(()));
        let error = run(Command::new("sh").args(["-c", "exit 3"])).unwrap_err();
        assert!(error.ends_with("exit status: 3"), "{error}");
    }
}
