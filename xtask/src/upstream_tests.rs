//! `cargo xtask upstream-tests <report>`: the elaboration tests of Lean itself,
//! run with the release package of `toolchain/lean.toml`.
//!
//! The tests are the files of [`SUITES`] at the commit of
//! `engine/upstream.toml`, and upstream's own scripts run them and compare the
//! output. A test may fail for a reason that has nothing to do with the package;
//! `corpus/upstream-failures.toml` lists such a test with the reason. The
//! command fails when another test fails, and says when a listed one passes.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::{Command, ExitCode, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use serde::Deserialize;
use serde_json::{Value, json};
use toml::Spanned;

use crate::deps::read;
use crate::pins;
use crate::problems::Problems;
use crate::repo::Tree;
use crate::source;
use crate::toolchain::{self, Package};

/// The directories of the tests: files that Lean accepts, and files in which
/// it reports an error.
const SUITES: [&str; 2] = ["tests/elab", "tests/elab_fail"];

const KNOWN: &str = "corpus/upstream-failures.toml";

/// How long one test may take, for `timeout`.
const LIMIT: &str = "600";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Known {
    #[serde(default)]
    failure: Vec<Failure>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Failure {
    test: Spanned<String>,
    reason: Spanned<String>,
}

/// The tests of `suite` in the source at `lean4`, in order. As in upstream's
/// own list, a file with a `.no_test` file beside it is none. A suite without a
/// test is an error, because upstream may have moved the files.
fn tests_of(lean4: &Path, suite: &str) -> Result<Vec<String>, String> {
    let dir = lean4.join(suite);
    let error = |error| format!("cannot read {}: {error}", dir.display());
    let mut found = Vec::new();
    for entry in fs::read_dir(&dir).map_err(error)? {
        let name = entry.map_err(error)?.file_name();
        let name = name.to_string_lossy();
        if name.ends_with(".lean") && !dir.join(format!("{name}.no_test")).exists() {
            found.push(format!("{suite}/{name}"));
        }
    }
    if found.is_empty() {
        return Err(format!("{suite} has no tests"));
    }
    found.sort();
    Ok(found)
}

/// Runs one test the way upstream's `tests/with_env.sh.in` does. The error is
/// what a test that failed printed, or why it did not run.
fn run_test(lean4: &Path, package: &Package, test: &str) -> Result<(), String> {
    let (suite, name) = test
        .rsplit_once('/')
        .ok_or_else(|| format!("{test} is in no directory"))?;
    let path = std::env::var("PATH").unwrap_or_default();
    let bin = package.dir.join("bin");
    let output = Command::new("timeout")
        .args(["--kill-after=10", LIMIT, "bash", "-c"])
        .arg("source \"$TEST_DIR/util.sh\" && source ./run_test.sh")
        .args(["run_test.sh", name])
        .current_dir(lean4.join(suite))
        .env("PATH", format!("{}:{path}", bin.display()))
        .env("STAGE", "2")
        .env("BUILD_DIR", &package.dir)
        .env("SRC_DIR", lean4.join("src"))
        .env("TEST_DIR", lean4.join("tests"))
        .env("SCRIPT_DIR", lean4.join("script"))
        .env("CXX", "c++")
        .stdin(Stdio::null())
        .output()
        .map_err(|error| format!("cannot run timeout: {error}"))?;
    if output.status.success() {
        return Ok(());
    }
    let mut text = String::from_utf8_lossy(&output.stdout).into_owned();
    text += &String::from_utf8_lossy(&output.stderr);
    text += &format!("{}\n", output.status);
    Err(text)
}

/// Runs `run` on every test with `workers` threads. Returns the output of the
/// tests that failed.
fn run_all(
    tests: &[String],
    workers: usize,
    run: &(dyn Fn(&str) -> Result<(), String> + Sync),
) -> BTreeMap<String, String> {
    let next = AtomicUsize::new(0);
    let failed = Mutex::new(BTreeMap::new());
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                while let Some(test) = tests.get(next.fetch_add(1, Ordering::Relaxed)) {
                    if let Err(output) = run(test) {
                        let mut failed = failed.lock().expect("no thread panics with the lock");
                        failed.insert(test.clone(), output);
                    }
                }
            });
        }
    });
    failed.into_inner().expect("no thread panics with the lock")
}

/// The failures that are not listed, and the listed tests that passed.
fn compare<'a>(
    tests: &[String],
    failed: &'a BTreeMap<String, String>,
    known: &'a [Failure],
    problems: &mut Problems,
) -> (Vec<&'a str>, Vec<&'a str>) {
    let mut listed = BTreeSet::new();
    let mut passed = Vec::new();
    for failure in known {
        let test = failure.test.get_ref().as_str();
        if failure.reason.get_ref().trim().is_empty() {
            problems.add(KNOWN, 0, format!("{test}: has no reason"));
        }
        if !tests.iter().any(|name| name == test) {
            problems.add(KNOWN, 0, format!("{test}: is not a test"));
        } else if !failed.contains_key(test) {
            passed.push(test);
        }
        listed.insert(test);
    }
    let new = failed
        .keys()
        .map(String::as_str)
        .filter(|test| !listed.contains(test))
        .collect();
    (new, passed)
}

fn check(root: &Path, report: &mut Value) -> Result<(), String> {
    toolchain::supported()?;
    let tree = Tree::load(root)?;
    let mut problems = Problems::default();
    let known = read::<Known>(&tree, KNOWN, &mut problems);
    problems.result()?;
    let known = known.map(|(_, known)| known.failure).unwrap_or_default();
    let lock = pins::lock(&tree)?;
    let upstream = pins::upstream(&tree)?;
    let package = toolchain::install(root, &lock, &toolchain::curl)?;
    toolchain::check_commit(&package.program("lean"), lock.commit.get_ref())?;
    let lean4 = source::clone(root, &upstream)?;
    report["lean"] = json!(lock.version.get_ref());
    report["commit"] = json!(lock.commit.get_ref());
    report["package_sha256"] = json!(lock.package.sha256.get_ref());

    let mut tests = Vec::new();
    for suite in SUITES {
        let found = tests_of(&lean4, suite)?;
        report["tests"][suite] = json!(found.len());
        tests.extend(found);
    }
    let workers = std::thread::available_parallelism().map_or(1, usize::from);
    println!("{} tests, {workers} at a time", tests.len());
    let started = Instant::now();
    let failed = run_all(&tests, workers, &|test| run_test(&lean4, &package, test));
    report["seconds"] = json!(started.elapsed().as_secs());
    report["passed"] = json!(tests.len() - failed.len());
    report["failed"] = json!(failed);

    let (new, passed) = compare(&tests, &failed, &known, &mut problems);
    report["failed_and_not_listed"] = json!(new);
    report["passed_but_listed"] = json!(passed);
    println!(
        "{} passed, {} failed",
        tests.len() - failed.len(),
        failed.len()
    );
    for test in &passed {
        println!("{test} passes and is in {KNOWN}");
    }
    for test in new {
        println!("==> {test}\n{}", failed[test]);
        problems.add(test, 0, "fails");
    }
    problems.result()
}

/// Entry point of `cargo xtask upstream-tests <report>`.
pub fn run(root: &Path, path: &Path) -> ExitCode {
    crate::check::report(path, &|report| check(root, report))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scratch::Scratch;

    fn names(names: &[&str]) -> Vec<String> {
        names.iter().map(|name| name.to_string()).collect()
    }

    fn known(entries: &[(&str, &str)]) -> Vec<Failure> {
        let text: String = entries
            .iter()
            .map(|(test, reason)| format!("[[failure]]\ntest = {test:?}\nreason = {reason:?}\n"))
            .collect();
        toml::from_str::<Known>(&text).unwrap().failure
    }

    #[test]
    fn the_tests_of_a_suite_are_its_lean_files() {
        let scratch = Scratch::new();
        for name in [
            "b.lean",
            "a.lean",
            "a.lean.out.expected",
            "c.lean",
            "c.lean.no_test",
        ] {
            scratch.write(&format!("tests/elab/{name}"), "");
        }
        assert_eq!(
            tests_of(scratch.path(), "tests/elab").unwrap(),
            ["tests/elab/a.lean", "tests/elab/b.lean"]
        );
        assert!(tests_of(scratch.path(), "tests/other").is_err());
        scratch.write("tests/empty/README.md", "");
        assert_eq!(
            tests_of(scratch.path(), "tests/empty"),
            Err("tests/empty has no tests".to_string())
        );
    }

    #[test]
    fn every_test_runs_once() {
        let tests: Vec<String> = (0..50).map(|number| number.to_string()).collect();
        let ran = Mutex::new(Vec::new());
        let failed = run_all(&tests, 4, &|test| {
            ran.lock().unwrap().push(test.to_string());
            match test {
                "7" => Err("seven".to_string()),
                "9" => Err("nine".to_string()),
                _ => Ok(()),
            }
        });
        let mut ran = ran.into_inner().unwrap();
        ran.sort_by_key(|test| test.parse::<u32>().unwrap());
        assert_eq!(ran, tests);
        let failed: Vec<(&str, &str)> = failed
            .iter()
            .map(|(test, output)| (test.as_str(), output.as_str()))
            .collect();
        assert_eq!(failed, [("7", "seven"), ("9", "nine")]);
    }

    #[test]
    fn a_failure_is_new_unless_it_is_listed() {
        let tests = names(&["a", "b", "c"]);
        let failed = BTreeMap::from([("a".into(), String::new()), ("b".into(), String::new())]);
        let known = known(&[("b", "The runner."), ("c", "The runner.")]);
        let mut problems = Problems::default();
        let (new, passed) = compare(&tests, &failed, &known, &mut problems);
        assert_eq!((new, passed), (vec!["a"], vec!["c"]));
        assert_eq!(problems.result(), Ok(()));
    }

    #[test]
    fn a_listed_failure_is_a_test_and_has_a_reason() {
        let known = known(&[("a", " "), ("x", "The runner.")]);
        let mut problems = Problems::default();
        let _ = compare(&names(&["a"]), &BTreeMap::new(), &known, &mut problems);
        assert_eq!(
            problems.list(),
            [
                "corpus/upstream-failures.toml: a: has no reason",
                "corpus/upstream-failures.toml: x: is not a test",
            ]
        );
    }
}
