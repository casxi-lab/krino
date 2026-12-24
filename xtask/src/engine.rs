//! `cargo xtask engine-build <report>`: builds Lean from the source of
//! `engine/upstream.toml` with the patches of the port, on this computer, and
//! compares the core library with the one in the release package.
//!
//! This is the check that a patch keeps the format of the compiled files:
//! every file must be the same to the byte, and the built Lean must refuse a
//! file of another commit. `docs/engine.md` describes it.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use serde_json::{Value, json};

use crate::pins::{self, PATCH_FILES};
use crate::repo::{self, Tree};
use crate::source;
use crate::toolchain;

/// The options of the job in which upstream builds the release package, without
/// those that `docs/engine.md` lists with the reason. That job does not name
/// `USE_GMP`, which is on by default, nor `LEAN_PLATFORM_TARGET`, for which the
/// build asks the compiler. `build` adds `LEANTAR`.
const OPTIONS: [&str; 7] = [
    "-DWFAIL=ON",
    "-DCHECK_OLEAN_VERSION=ON",
    "-DUSE_GMP=ON",
    "-DLEAN_VERSION_IS_RELEASE=1",
    "-DLEAN_SPECIAL_VERSION_DESC=",
    "-DLEAN_PLATFORM_TARGET=aarch64-unknown-linux-gnu",
    // The module Leanc holds this path as text.
    "-DLEANC_CC=ROOT/bin/clang",
];

/// The build directory of the CMake preset `release`.
const BUILD: &str = "build/release";

/// The endings of the files that Lean compiles a module to, and whether such a
/// file starts with the header.
const COMPILED: [(&str, bool); 6] = [
    (".olean", true),
    (".olean.server", true),
    (".olean.private", true),
    (".ir", true),
    (".ir.sig", true),
    (".ilean", false),
];

/// The length of the header: the version of the format, the flags, the version
/// and the commit of Lean, and the address.
const HEADER: usize = 88;

/// The first byte of the commit in the header.
const COMMIT: usize = 40;

/// The ending of a compiled file, and whether it starts with the header.
fn compiled(path: &str) -> Option<(&'static str, bool)> {
    COMPILED
        .into_iter()
        .find(|(ending, _)| path.ends_with(ending))
}

/// The compiled files below `dir`, by their path in it.
fn compiled_files(dir: &Path) -> Result<BTreeMap<String, PathBuf>, String> {
    let mut found = BTreeMap::new();
    let mut open = vec![dir.to_path_buf()];
    while let Some(next) = open.pop() {
        let error = |error| format!("cannot read {}: {error}", next.display());
        for entry in fs::read_dir(&next).map_err(error)? {
            let entry = entry.map_err(error)?;
            let path = entry.path();
            if entry.file_type().map_err(error)?.is_dir() {
                open.push(path);
                continue;
            }
            let name = path
                .strip_prefix(dir)
                .expect("the path is below the directory");
            let name = name.to_string_lossy().into_owned();
            if compiled(&name).is_some() {
                found.insert(name, path);
            }
        }
    }
    Ok(found)
}

/// What differs between a build and the release package.
#[derive(Debug, Default, PartialEq, Eq)]
struct Comparison {
    /// The number of files that both have, by their ending.
    files: BTreeMap<&'static str, usize>,
    only_in_build: Vec<String>,
    only_in_package: Vec<String>,
    /// Files with another header.
    header: Vec<String>,
    /// Files with the same header and another content.
    content: Vec<String>,
}

impl Comparison {
    /// Fails when there is any difference, or when nothing was compared.
    fn result(&self) -> Result<(), String> {
        let equal = !self.files.is_empty()
            && [
                &self.only_in_build,
                &self.only_in_package,
                &self.header,
                &self.content,
            ]
            .iter()
            .all(|files| files.is_empty());
        if equal {
            Ok(())
        } else {
            Err("the core library is not that of the release package".to_string())
        }
    }

    fn json(&self) -> Value {
        json!({
            "files": self.files,
            "only_in_build": self.only_in_build,
            "only_in_package": self.only_in_package,
            "other_header": self.header,
            "same_header_other_content": self.content,
        })
    }
}

fn compare(build: &Path, package: &Path) -> Result<Comparison, String> {
    let read = |path: &PathBuf| {
        fs::read(path).map_err(|error| format!("cannot read {}: {error}", path.display()))
    };
    let built = compiled_files(build)?;
    let mut official = compiled_files(package)?;
    let mut result = Comparison::default();
    for (name, path) in &built {
        let Some(other) = official.remove(name) else {
            result.only_in_build.push(name.clone());
            continue;
        };
        let (ending, has_header) = compiled(name).expect("only compiled files are listed");
        *result.files.entry(ending).or_default() += 1;
        let (ours, theirs) = (read(path)?, read(&other)?);
        if has_header && ours.get(..HEADER) != theirs.get(..HEADER) {
            result.header.push(name.clone());
        } else if ours != theirs {
            result.content.push(name.clone());
        }
    }
    result.only_in_package = official.into_keys().collect();
    Ok(result)
}

/// Applies the patches to the working tree of the clone at `lean4`, without a
/// commit. Returns the files that they change.
fn apply(root: &Path, lean4: &Path, patches: &[String]) -> Result<BTreeSet<String>, String> {
    let mut files = BTreeSet::new();
    for name in patches {
        let path = root.join(PATCH_FILES).join(name);
        let text = fs::read_to_string(&path)
            .map_err(|error| format!("cannot read {}: {error}", path.display()))?;
        // Git names only the files below the directory in which it runs.
        files.extend(pins::changed_files(lean4, &text, &[])?);
        let options = ["apply", "--index", "--whitespace=nowarn"];
        source::run(repo::git(lean4).args(options).arg(&path))?;
    }
    Ok(files)
}

/// Fails unless the clone is at `commit` and differs from it by the patches
/// only: in `files`, and with the content that `apply` put in the index.
fn check_source(lean4: &Path, commit: &str, files: &BTreeSet<String>) -> Result<(), String> {
    let head = source::head(lean4)?;
    if head != commit {
        return Err(format!("the source is at {head}, not at {commit}"));
    }
    let edited = source::changed(lean4, &[])?;
    if !edited.is_empty() {
        return Err(format!(
            "{edited:?} differ from the source with the patches"
        ));
    }
    let changed = source::changed(lean4, &["HEAD"])?;
    if changed.iter().ne(files) {
        return Err(format!(
            "the source differs from the commit in {changed:?}, and the patches change {files:?}"
        ));
    }
    Ok(())
}

/// Configures the build and builds stage 2, which the release packages hold.
/// The compiler comes from the environment, because upstream's build does not
/// pass an option for it to every stage. Without a path to `leantar`, the build
/// downloads that program and compares no digest.
fn build(lean4: &Path, leantar: &Path) -> Result<(), String> {
    let workers = std::thread::available_parallelism().map_or(1, usize::from);
    let clang = [("CC", "clang"), ("CXX", "clang++")];
    let mut cmake = Command::new("cmake");
    cmake.args(["--preset", "release"]).args(OPTIONS);
    cmake.arg(format!("-DLEANTAR={}", leantar.display()));
    source::run(cmake.envs(clang).current_dir(lean4))?;
    let mut make = Command::new("make");
    make.args(["-C", BUILD, "stage2", &format!("-j{workers}")]);
    source::run(make.envs(clang).current_dir(lean4))
}

/// What `lean` prints when it refuses a file whose header has another commit.
/// Fails when it does not refuse that file, or does not load the file as it
/// compiled it. Only this shows that Lean was built with `CHECK_OLEAN_VERSION`:
/// in stage 2 the option does not change what Lean writes, and CMake ignores an
/// option that it does not know. The files are written to `dir`.
fn check_loading(lean: &Path, dir: &Path) -> Result<String, String> {
    let io = |error: std::io::Error| format!("cannot use {}: {error}", dir.display());
    if dir.exists() {
        fs::remove_dir_all(dir).map_err(io)?;
    }
    fs::create_dir_all(dir).map_err(io)?;
    fs::write(dir.join("Imported.lean"), "def one := 1\n").map_err(io)?;
    fs::write(dir.join("Main.lean"), "import Imported\n#eval one\n").map_err(io)?;
    let run = |args: &[&str]| -> Result<(bool, String), String> {
        let output = Command::new(lean)
            .args(args)
            .current_dir(dir)
            .env_clear()
            .env("LEAN_PATH", dir)
            .output()
            .map_err(|error| format!("cannot run {}: {error}", lean.display()))?;
        let mut text = String::from_utf8_lossy(&output.stdout).into_owned();
        text += &String::from_utf8_lossy(&output.stderr);
        Ok((output.status.success(), text))
    };
    let shown = lean.display();
    for args in [
        &["-o", "Imported.olean", "Imported.lean"][..],
        &["Main.lean"],
    ] {
        let (passed, text) = run(args)?;
        if !passed {
            return Err(format!("{shown} fails on a small file: {text}"));
        }
    }
    let file = dir.join("Imported.olean");
    let mut bytes = fs::read(&file).map_err(io)?;
    let byte = bytes
        .get_mut(COMMIT)
        .ok_or_else(|| format!("{} is too short", file.display()))?;
    *byte = if *byte == b'0' { b'1' } else { b'0' };
    fs::write(&file, bytes).map_err(io)?;
    let (passed, text) = run(&["Main.lean"])?;
    if passed || !text.contains("incompatible header") {
        return Err(format!(
            "{shown} does not refuse a compiled file of another commit: {text}"
        ));
    }
    Ok(text)
}

fn check(root: &Path, report: &mut Value) -> Result<(), String> {
    toolchain::supported()?;
    let tree = Tree::load(root)?;
    let (lock, upstream) = pins::release(&tree)?;
    let patches = pins::patches(&tree)?;
    let commit = lock.commit.get_ref();
    report["lean"] = json!(lock.version.get_ref());
    report["commit"] = json!(commit);
    report["patches"] = json!(patches);
    report["options"] = json!(OPTIONS);

    // Before the build, so that a failed download does not cost an hour.
    let package = toolchain::install(root, &lock, &toolchain::curl)?;
    toolchain::check_commit(&package.program("lean"), commit)?;
    let loading = root.join("target/engine/loading");
    check_loading(&package.program("lean"), &loading)?;
    let lean4 = source::clone(root, &upstream)?;
    let files = apply(root, &lean4, &patches)?;
    if let Some(file) = files.iter().find(|file| file.ends_with(".lean")) {
        return Err(format!(
            "a patch changes {file}, and this command cannot tell yet which compiled files may differ then"
        ));
    }
    check_source(&lean4, commit, &files)?;
    let started = Instant::now();
    build(&lean4, &package.program("leantar"))?;
    report["build_seconds"] = json!(started.elapsed().as_secs());
    // The build must not have changed what it was built from.
    check_source(&lean4, commit, &files)?;

    let stage2 = lean4.join(BUILD).join("stage2");
    report["githash"] = json!(toolchain::check_commit(&stage2.join("bin/lean"), commit)?);
    report["refusal"] = json!(check_loading(&stage2.join("bin/lean"), &loading)?);
    let comparison = compare(&stage2.join("lib/lean"), &package.dir.join("lib/lean"))?;
    report["comparison"] = comparison.json();
    println!("{:#}", comparison.json());
    comparison.result()
}

/// Entry point of `cargo xtask engine-build <report>`.
pub fn run(root: &Path, path: &Path) -> ExitCode {
    crate::check::report(path, &|report| check(root, report))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scratch::Scratch;

    /// A compiled file with `header` in the first part and `content` after it.
    fn file(header: u8, content: &str) -> Vec<u8> {
        let mut bytes = vec![header; HEADER];
        bytes.extend(content.as_bytes());
        bytes
    }

    #[test]
    fn a_compiled_file_is_known_by_its_ending() {
        for (path, expected) in [
            ("Init.olean", Some((".olean", true))),
            ("Init/Core.olean.server", Some((".olean.server", true))),
            ("Init/Core.olean.private", Some((".olean.private", true))),
            ("Init/Core.ir", Some((".ir", true))),
            ("Init/Core.ir.sig", Some((".ir.sig", true))),
            ("Init/Core.ilean", Some((".ilean", false))),
            ("libInit.a", None),
            ("Init/Core.olean.hash", None),
        ] {
            assert_eq!(compiled(path), expected, "{path}");
        }
    }

    #[test]
    fn a_library_is_equal_to_its_copy_only() {
        let scratch = Scratch::new();
        for side in ["a", "b"] {
            scratch.write(&format!("{side}/Init.olean"), file(1, "init"));
            scratch.write(&format!("{side}/Init/Core.olean"), file(1, "core"));
            scratch.write(&format!("{side}/Init/Core.ilean"), "{}");
            scratch.write(&format!("{side}/libInit.a"), side);
        }
        let (a, b) = (scratch.path().join("a"), scratch.path().join("b"));
        let equal = compare(&a, &b).unwrap();
        assert_eq!(equal.result(), Ok(()), "{equal:?}");
        assert_eq!(equal.files, BTreeMap::from([(".ilean", 1), (".olean", 2)]));

        scratch.write("a/Init.olean", file(2, "init"));
        scratch.write("a/Init/Core.olean", file(1, "cord"));
        scratch.write("a/Init/Core.ilean", "[]");
        scratch.write("a/New.olean", file(1, ""));
        scratch.write("b/Old.ir", file(1, ""));
        let other = compare(&a, &b).unwrap();
        assert!(other.result().is_err());
        assert_eq!(other.header, ["Init.olean"]);
        assert_eq!(other.content, ["Init/Core.ilean", "Init/Core.olean"]);
        assert_eq!(other.only_in_build, ["New.olean"]);
        assert_eq!(other.only_in_package, ["Old.ir"]);
    }

    #[test]
    fn each_difference_alone_is_one() {
        let base = || Comparison {
            files: BTreeMap::from([(".olean", 1)]),
            ..Comparison::default()
        };
        assert_eq!(base().result(), Ok(()));
        let nothing = Comparison::default().result();
        assert!(nothing.is_err(), "nothing was compared");
        let name = || vec!["x".to_string()];
        for other in [
            Comparison {
                only_in_build: name(),
                ..base()
            },
            Comparison {
                only_in_package: name(),
                ..base()
            },
            Comparison {
                header: name(),
                ..base()
            },
            Comparison {
                content: name(),
                ..base()
            },
        ] {
            assert!(other.result().is_err(), "{other:?}");
        }
    }

    #[test]
    fn a_file_shorter_than_the_header_is_compared() {
        let scratch = Scratch::new();
        scratch.write("a/Init.olean", "short");
        scratch.write("b/Init.olean", "other");
        let (a, b) = (scratch.path().join("a"), scratch.path().join("b"));
        assert_eq!(compare(&a, &b).unwrap().content, ["Init.olean"]);
    }

    #[test]
    fn a_file_without_a_header_differs_in_its_content() {
        let scratch = Scratch::new();
        scratch.write("a/Init.ilean", file(1, ""));
        scratch.write("b/Init.ilean", file(2, ""));
        let (a, b) = (scratch.path().join("a"), scratch.path().join("b"));
        let result = compare(&a, &b).unwrap();
        assert_eq!(result.content, ["Init.ilean"]);
        assert_eq!(result.header, [""; 0]);
    }

    #[test]
    fn lean_must_refuse_a_file_of_another_commit() {
        // A script stands for lean. With `-o` it writes a file of zeros, and
        // without it does what `import` says about that file.
        let checked = |import: &str| {
            let scratch = Scratch::new();
            let script = format!(
                "PATH=/usr/bin:/bin\nif [ \"$1\" = -o ]; then\n  \
                 printf '%088d' 0 > \"$2\"\nelse\n  {import}\nfi\n"
            );
            scratch.write("lean.sh", format!("#!/bin/sh\n{script}"));
            let lean = scratch.path().join("lean.sh");
            source::run(Command::new("chmod").arg("+x").arg(&lean)).unwrap();
            let dir = scratch.path().join("loading");
            // What an earlier run left there does not stay.
            scratch.write("loading/more", "");
            let result = check_loading(&lean, &dir);
            assert!(!dir.join("more").exists());
            result
        };
        let zeros = "[ \"$(cut -c 41 \"$LEAN_PATH/Imported.olean\")\" = 0 ]";
        let refuses = format!("{zeros} || {{ echo incompatible header; exit 1; }}");
        assert_eq!(checked(&refuses), Ok("incompatible header\n".to_string()));
        for (import, message) in [
            ("true", "does not refuse a compiled file of another commit"),
            (
                &format!("{zeros} || {{ echo another reason >&2; exit 1; }}"),
                "of another commit: another reason",
            ),
            (
                &format!("{zeros} || echo incompatible header"),
                "does not refuse a compiled file of another commit",
            ),
            (
                "echo incompatible header; exit 1",
                "fails on a small file: incompatible header",
            ),
        ] {
            let error = checked(import).unwrap_err();
            assert!(error.contains(message), "{error}");
        }
    }

    #[test]
    fn patches_change_the_working_tree_and_not_the_commit() {
        let scratch = Scratch::new();
        scratch.write("lean4/src/a.txt", "one\n");
        let lean4 = scratch.path().join("lean4");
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
        ] {
            repo::git_output(&lean4, args).unwrap();
        }
        let commit = source::head(&lean4).unwrap();
        let patch = |from: &str, to: &str| {
            format!(
                "diff --git a/src/a.txt b/src/a.txt\n--- a/src/a.txt\n+++ b/src/a.txt\n\
                 @@ -1 +1 @@\n-{from}\n+{to}\n"
            )
        };
        let new = "diff --git a/src/new.txt b/src/new.txt\nnew file mode 100644\n\
                   --- /dev/null\n+++ b/src/new.txt\n@@ -0,0 +1 @@\n+new\n";
        scratch.write("engine/patches/1.patch", patch("one", "two") + new);
        scratch.write("engine/patches/2.patch", patch("two", "three"));
        let names = ["1.patch", "2.patch"].map(str::to_string);
        let none = BTreeSet::new();
        assert_eq!(check_source(&lean4, &commit, &none), Ok(()));
        let files = apply(scratch.path(), &lean4, &names).unwrap();
        let both = ["src/a.txt", "src/new.txt"].map(str::to_string);
        assert_eq!(files, BTreeSet::from(both));
        assert_eq!(
            fs::read_to_string(lean4.join("src/a.txt")).unwrap(),
            "three\n"
        );
        assert_eq!(check_source(&lean4, &commit, &files), Ok(()));
        assert!(check_source(&lean4, &commit, &none).is_err());
        assert!(check_source(&lean4, &"0".repeat(40), &files).is_err());
        let mut more = files.clone();
        more.insert("src/z.txt".to_string());
        assert!(check_source(&lean4, &commit, &more).is_err());
        // A change after the patches, in a file that a patch changes.
        scratch.write("lean4/src/a.txt", "four\n");
        assert!(check_source(&lean4, &commit, &files).is_err());
        scratch.write("lean4/src/a.txt", "three\n");
        // The second patch does not apply twice.
        assert!(apply(scratch.path(), &lean4, &names[1..]).is_err());
    }
}
