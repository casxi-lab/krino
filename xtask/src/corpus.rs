//! The lean step: the Lean release of `toolchain/lean.toml` on the files of
//! `corpus/core/`.
//!
//! Each file has an expected exit status, in `corpus/core/corpus.toml`, and an
//! expected output, in the `.out` file beside it. Both must be the same to the
//! byte. This is elaboration only: the step exports nothing and runs neither of
//! the two proof checkers.

use std::collections::BTreeSet;
use std::path::Path;
use std::process::{Command, Stdio};

use serde::Deserialize;
use toml::Spanned;

use crate::check::Facts;
use crate::deps::read;
use crate::pins::{self, Lock};
use crate::problems::{Problems, line_of};
use crate::repo::Tree;
use crate::toolchain;

const LIST: &str = "corpus/core/corpus.toml";
const DIR: &str = "corpus/core/";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Corpus {
    #[serde(default)]
    case: Vec<Case>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    name: Spanned<String>,
    exit: i32,
    #[serde(rename = "for")]
    purpose: Spanned<String>,
}

/// A case with its expected output.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Expected {
    name: String,
    exit: i32,
    output: String,
}

/// What Lean did with a file.
struct Produced {
    exit: Option<i32>,
    output: Vec<u8>,
    errors: String,
}

/// The cases, when their list and the files of the directory are the same.
fn cases(tree: &Tree, problems: &mut Problems) -> Vec<Expected> {
    let mut found = Vec::new();
    let Some((text, corpus)) = read::<Corpus>(tree, LIST, problems) else {
        return found;
    };
    if corpus.case.is_empty() {
        problems.add(LIST, 0, "has no [[case]]");
    }
    let mut files = BTreeSet::from([LIST.to_string()]);
    for case in &corpus.case {
        let name = case.name.get_ref();
        let line = line_of(text, case.name.span().start);
        if case.purpose.get_ref().trim().is_empty() {
            problems.add(LIST, line, format!("{name}: says nothing in `for`"));
        }
        let source = format!("{DIR}{name}.lean");
        let output = format!("{DIR}{name}.out");
        if tree.text(&source).is_none() {
            problems.add(LIST, line, format!("{source} is missing"));
        }
        match tree.text(&output) {
            Some(output) => found.push(Expected {
                name: name.clone(),
                exit: case.exit,
                output: output.to_string(),
            }),
            None => problems.add(LIST, line, format!("{output} is missing")),
        }
        if !files.insert(source) {
            problems.add(LIST, line, format!("{name} is here twice"));
        }
        files.insert(output);
    }
    for (path, _) in tree.entries() {
        if path.starts_with(DIR) && !files.contains(path) {
            problems.add(path, 0, format!("belongs to no [[case]] of {LIST}"));
        }
    }
    found
}

/// Runs `lean` on `<name>.lean` in `dir`. It gets no environment variables, so
/// that none of them changes the output.
fn run_lean(lean: &Path, dir: &Path, name: &str) -> Result<Produced, String> {
    let output = Command::new(lean)
        .arg(format!("{name}.lean"))
        .current_dir(dir)
        .env_clear()
        .stdin(Stdio::null())
        .output()
        .map_err(|error| format!("cannot run {}: {error}", lean.display()))?;
    Ok(Produced {
        exit: output.status.code(),
        output: output.stdout,
        errors: String::from_utf8_lossy(&output.stderr).into_owned(),
    })
}

/// Why `produced` is not what the case expects, if it is not.
fn difference(expected: &Expected, produced: &Produced) -> Option<String> {
    let mut found = Vec::new();
    if produced.exit != Some(expected.exit) {
        let exit = produced
            .exit
            .map_or("a signal".to_string(), |exit| exit.to_string());
        found.push(format!("the exit status is {exit}, not {}", expected.exit));
    }
    if produced.output != expected.output.as_bytes() {
        found.push(format!(
            "the output is not that of {}.out. It is:\n{}",
            expected.name,
            String::from_utf8_lossy(&produced.output)
        ));
    }
    if !produced.errors.is_empty() {
        found.push(format!("the standard error is:\n{}", produced.errors));
    }
    (!found.is_empty()).then(|| found.join("\n"))
}

/// Compares every case with what `run` produces, and reports all that differ.
fn compare(
    cases: &[Expected],
    run: &dyn Fn(&str) -> Result<Produced, String>,
    problems: &mut Problems,
) {
    for case in cases {
        let path = format!("{DIR}{}.lean", case.name);
        match run(&case.name) {
            Ok(produced) => {
                if let Some(difference) = difference(case, &produced) {
                    problems.add(&path, 0, difference);
                }
            }
            Err(error) => problems.add(&path, 0, error),
        }
    }
}

/// The lean step.
pub fn run(root: &Path, facts: &mut Facts) -> Result<(), String> {
    let tree = Tree::load(root)?;
    let mut problems = Problems::default();
    let cases = cases(&tree, &mut problems);
    problems.result()?;
    let lock: Lock = pins::lock(&tree)?;
    toolchain::supported()?;
    let package = toolchain::install(root, &lock, &toolchain::curl)?;
    let from = if package.cached { "cache" } else { "download" };
    facts.push(("lean".to_string(), lock.version.get_ref().clone()));
    facts.push((
        "package_sha256".to_string(),
        lock.package.sha256.get_ref().clone(),
    ));
    facts.push(("package_from".to_string(), from.to_string()));
    let lean = package.program("lean");
    toolchain::check_commit(&lean, lock.commit.get_ref())?;
    let dir = root.join(DIR);
    println!(
        "lean: {} files of {DIR}, package from the {from}",
        cases.len()
    );
    facts.push(("files".to_string(), cases.len().to_string()));
    compare(&cases, &|name| run_lean(&lean, &dir, name), &mut problems);
    problems.result()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scratch::Scratch;

    const CASES: &str = "[[case]]\nname = \"good\"\nexit = 0\nfor = \"A proof.\"\n\n\
                         [[case]]\nname = \"bad\"\nexit = 1\nfor = \"An error.\"\n";

    fn files() -> Vec<(&'static str, &'static str)> {
        vec![
            (LIST, CASES),
            ("corpus/core/good.lean", "theorem good : True := trivial\n"),
            ("corpus/core/good.out", ""),
            ("corpus/core/bad.lean", "theorem bad : False := trivial\n"),
            ("corpus/core/bad.out", "bad.lean:1:23: error: no\n"),
        ]
    }

    fn listed(files: &[(&str, &str)]) -> (Vec<Expected>, Vec<String>) {
        let mut problems = Problems::default();
        let found = cases(&Tree::from_files(files), &mut problems);
        (found, problems.list())
    }

    fn produced(exit: i32, output: &str) -> Produced {
        Produced {
            exit: Some(exit),
            output: output.into(),
            errors: String::new(),
        }
    }

    #[test]
    fn cases_have_their_status_and_output() {
        let (found, problems) = listed(&files());
        assert_eq!(problems, [""; 0]);
        let expected = [("good", 0, ""), ("bad", 1, "bad.lean:1:23: error: no\n")];
        let expected = expected.map(|(name, exit, output)| Expected {
            name: name.to_string(),
            exit,
            output: output.to_string(),
        });
        assert_eq!(found, expected);
    }

    #[test]
    fn the_cases_of_this_repository_are_complete() {
        let tree = Tree::load(&crate::repo::root()).unwrap();
        let mut problems = Problems::default();
        let found = cases(&tree, &mut problems);
        assert_eq!(problems.result(), Ok(()));
        assert!(!found.is_empty());
    }

    #[test]
    fn a_file_without_a_case_and_a_case_without_a_file_are_refused() {
        for (index, message) in [
            (
                1,
                "corpus/core/corpus.toml:2: corpus/core/good.lean is missing",
            ),
            (
                2,
                "corpus/core/corpus.toml:2: corpus/core/good.out is missing",
            ),
        ] {
            let mut files = files();
            files.remove(index);
            assert_eq!(listed(&files).1, [message]);
        }
        for path in ["corpus/core/more.lean", "corpus/core/more.out"] {
            let mut files = files();
            files.push((path, ""));
            let message = format!("{path}: belongs to no [[case]] of corpus/core/corpus.toml");
            assert_eq!(listed(&files).1, [message]);
        }
    }

    #[test]
    fn a_list_without_a_case_is_refused() {
        let problems = listed(&[(LIST, "# Nothing.\n")]).1;
        assert_eq!(problems, ["corpus/core/corpus.toml: has no [[case]]"]);
    }

    #[test]
    fn a_case_that_is_listed_twice_or_has_no_purpose_is_refused() {
        let twice = CASES.replace("\"bad\"", "\"good\"");
        let empty = CASES.replace("An error.", " ");
        for (text, message) in [
            (&twice, "corpus/core/corpus.toml:7: good is here twice"),
            (
                &empty,
                "corpus/core/corpus.toml:7: bad: says nothing in `for`",
            ),
        ] {
            let mut files = files();
            files[0].1 = text.as_str().to_string().leak();
            assert!(listed(&files).1.contains(&message.to_string()));
        }
    }

    #[test]
    fn a_case_must_match_in_every_part() {
        let case = Expected {
            name: "bad".to_string(),
            exit: 1,
            output: "bad.lean:1:23: error: no\n".to_string(),
        };
        let good = produced(1, "bad.lean:1:23: error: no\n");
        assert_eq!(difference(&case, &good), None);
        // A byte that is not UTF-8 is not the character that stands for it.
        let replaced = Expected {
            output: "\u{fffd}".to_string(),
            ..case.clone()
        };
        let other = Produced {
            output: vec![0xff],
            ..produced(1, "")
        };
        assert!(difference(&replaced, &other).is_some());
        for (other, message) in [
            (produced(0, &case.output), "the exit status is 0, not 1"),
            (
                produced(1, "bad.lean:1:23: error: no"),
                "the output is not that of bad.out. It is:\nbad.lean:1:23: error: no",
            ),
            (
                Produced {
                    exit: None,
                    ..produced(1, &case.output)
                },
                "the exit status is a signal, not 1",
            ),
            (
                Produced {
                    errors: "stack overflow".to_string(),
                    ..produced(1, &case.output)
                },
                "the standard error is:\nstack overflow",
            ),
        ] {
            assert_eq!(difference(&case, &other).as_deref(), Some(message));
        }
    }

    #[test]
    fn every_case_that_differs_is_reported() {
        let (found, _) = listed(&files());
        let mut problems = Problems::default();
        let run = |name: &str| match name {
            "good" => Err("cannot run lean".to_string()),
            _ => Ok(produced(0, "bad.lean:1:23: error: no\n")),
        };
        compare(&found, &run, &mut problems);
        assert_eq!(
            problems.list(),
            [
                "corpus/core/bad.lean: the exit status is 0, not 1",
                "corpus/core/good.lean: cannot run lean",
            ]
        );
    }

    #[test]
    fn a_file_runs_in_its_directory_without_environment_variables() {
        // `sh` stands for lean, and the file is a script.
        let scratch = Scratch::new();
        scratch.write(
            "case.lean",
            "cat beside; echo \"${HOME-no home}\"; echo why >&2; exit 4\n",
        );
        scratch.write("beside", "in the directory\n");
        let produced = run_lean(Path::new("/bin/sh"), scratch.path(), "case").unwrap();
        assert_eq!(produced.exit, Some(4));
        assert_eq!(produced.output, b"in the directory\nno home\n");
        assert_eq!(produced.errors, "why\n");
        assert!(run_lean(Path::new("no-such-lean"), scratch.path(), "case").is_err());
    }
}
