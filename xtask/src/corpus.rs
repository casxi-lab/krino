//! The lean step: the Lean release of `toolchain/lean.toml` on the files of
//! `corpus/core/` and the ignored Lean integration tests in `crates/`.
//!
//! Each file in `corpus/core/` has an expected exit status, in
//! `corpus/core/corpus.toml`, and an expected output, in the `.out` file beside
//! it. Both must be the same to the byte. After `corpus/core/` passes, the step
//! discovers every package in `crates/` that declares
//! `#[ignore = "requires pinned Lean toolchain"]`, runs that package's ignored
//! tests against the verified unpacked toolchain, and requires each package's
//! passing ignored test count to be at least its declared count.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::{Command, Stdio};

use serde::Deserialize;
use toml::Spanned;

use crate::check::{self, Facts};
use crate::deps::read;
use crate::pins::{self, Lock};
use crate::problems::{Problems, line_of};
use crate::repo::{Tree, parent};
use crate::toolchain;

const LIST: &str = "corpus/core/corpus.toml";
const DIR: &str = "corpus/core/";
const LEAN_TOOLCHAIN_IGNORE_ATTR: &str = "#[ignore = \"requires pinned Lean toolchain\"]";

#[derive(Debug, Deserialize)]
struct CrateManifest {
    package: Option<CratePackage>,
}

#[derive(Debug, Deserialize)]
struct CratePackage {
    name: String,
}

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

/// Parses `cargo test` standard output and returns the total number of passed
/// tests across all `test result:` summary lines.
///
/// Fails if no summary line is present, if any test binary reports a non-`ok`
/// status or any failure, or if the summed pass count is zero.
fn parse_ignored_test_summary(stdout: &str) -> Result<usize, String> {
    let mut summaries = 0usize;
    let mut total_passed = 0usize;
    for line in stdout.lines() {
        let Some(rest) = line.trim().strip_prefix("test result: ") else {
            continue;
        };
        summaries += 1;
        let Some((status, stats)) = rest.split_once('.') else {
            return Err(format!("malformed test summary line: {line:?}"));
        };
        if status != "ok" {
            return Err(format!("workspace Lean tests did not pass: {line}"));
        }
        let mut passed: Option<usize> = None;
        let mut failed: Option<usize> = None;
        for field in stats.split(';') {
            let field = field.trim();
            if let Some(count) = field.strip_suffix(" passed") {
                passed = Some(
                    count
                        .trim()
                        .parse::<usize>()
                        .map_err(|_| format!("malformed passed count in: {line:?}"))?,
                );
            } else if let Some(count) = field.strip_suffix(" failed") {
                failed = Some(
                    count
                        .trim()
                        .parse::<usize>()
                        .map_err(|_| format!("malformed failed count in: {line:?}"))?,
                );
            }
        }
        let passed =
            passed.ok_or_else(|| format!("missing passed count in test summary: {line:?}"))?;
        let failed =
            failed.ok_or_else(|| format!("missing failed count in test summary: {line:?}"))?;
        if failed > 0 {
            return Err(format!(
                "workspace Lean tests reported {failed} failure(s): {line}"
            ));
        }
        total_passed = total_passed
            .checked_add(passed)
            .ok_or_else(|| "workspace Lean test count overflowed".to_string())?;
    }
    if summaries == 0 {
        return Err("no `test result:` summary found in workspace Lean test output".to_string());
    }
    if total_passed == 0 {
        return Err("workspace Lean tests ran 0 passed tests; expected at least 1".to_string());
    }
    Ok(total_passed)
}

fn has_ignore_ident(text: &str) -> bool {
    text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|tok| tok == "ignore")
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum AttrHashState {
    #[default]
    None,
    AfterHash,
    AfterBang,
}

/// Stateful line-by-line Rust attribute lexer tracking multi-line `#[...]` /
/// `#![...]` bracket depth while skipping comments, strings, raw strings, and
/// character literals.
#[derive(Default)]
struct AttrIgnoreScanner {
    block_comment_depth: usize,
    in_string: bool,
    raw_string_hashes: Option<usize>,
    attr_bracket_depth: usize,
    attr_hash: AttrHashState,
}

impl AttrIgnoreScanner {
    /// Scans `line` and returns `true` when an `ignore` identifier appears
    /// inside an active Rust attribute (`#[...]` or `#![...]`) on this line.
    fn line_has_attr_ignore(&mut self, line: &str) -> bool {
        let bytes = line.as_bytes();
        let mut attr_code = String::new();
        let mut i = 0;
        while i < bytes.len() {
            if let Some(hashes) = self.raw_string_hashes {
                if bytes[i] == b'"'
                    && i + hashes < bytes.len()
                    && bytes[i + 1..=i + hashes].iter().all(|&b| b == b'#')
                {
                    self.raw_string_hashes = None;
                    i += 1 + hashes;
                } else {
                    i += 1;
                }
                continue;
            }
            if self.in_string {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    self.in_string = false;
                }
                i += 1;
                continue;
            }
            if self.block_comment_depth > 0 {
                if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                    self.block_comment_depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                    self.block_comment_depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
                continue;
            }

            let b = bytes[i];
            // Line comment `//` ends scanning of the current line.
            if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                break;
            }
            // Nested block comment `/*`.
            if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                self.block_comment_depth += 1;
                if self.attr_bracket_depth > 0 {
                    attr_code.push(' ');
                }
                i += 2;
                continue;
            }
            // Raw string literal `r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`.
            if b == b'r' {
                let starts_raw_prefix = i == 0
                    || !is_ident_byte(bytes[i - 1])
                    || ((bytes[i - 1] == b'b' || bytes[i - 1] == b'c')
                        && (i == 1 || !is_ident_byte(bytes[i - 2])));
                if starts_raw_prefix {
                    let mut j = i + 1;
                    while j < bytes.len() && bytes[j] == b'#' {
                        j += 1;
                    }
                    if j < bytes.len() && bytes[j] == b'"' {
                        self.attr_hash = AttrHashState::None;
                        self.raw_string_hashes = Some(j - (i + 1));
                        i = j + 1;
                        if self.attr_bracket_depth > 0 {
                            attr_code.push(' ');
                        }
                        continue;
                    }
                }
            }
            // Standard string literal `"..."`.
            if b == b'"' {
                self.attr_hash = AttrHashState::None;
                self.in_string = true;
                i += 1;
                if self.attr_bracket_depth > 0 {
                    attr_code.push(' ');
                }
                continue;
            }
            // Character literal `'c'` or `'\...'` (must not confuse lifetimes `'a`).
            if b == b'\'' {
                if i + 2 < bytes.len() && bytes[i + 1] == b'\\' {
                    let mut j = i + 3;
                    while j < bytes.len() && bytes[j] != b'\'' {
                        j += 1;
                    }
                    if j < bytes.len() {
                        self.attr_hash = AttrHashState::None;
                        if self.attr_bracket_depth > 0 {
                            attr_code.push(' ');
                        }
                        i = j + 1;
                        continue;
                    }
                } else if let Some(ch) = line[i + 1..].chars().next() {
                    let end = i + 1 + ch.len_utf8();
                    if ch != '\'' && end < bytes.len() && bytes[end] == b'\'' {
                        self.attr_hash = AttrHashState::None;
                        if self.attr_bracket_depth > 0 {
                            attr_code.push(' ');
                        }
                        i = end + 1;
                        continue;
                    }
                }
            }
            // Cross-line attribute prefix state machine (`#[`, `#![`, `#\n[`, `#/*c*/[`, etc.).
            if self.attr_bracket_depth == 0 {
                match b {
                    b'#' => self.attr_hash = AttrHashState::AfterHash,
                    b' ' | b'\t' | b'\r' => {}
                    b'!' if self.attr_hash == AttrHashState::AfterHash => {
                        self.attr_hash = AttrHashState::AfterBang;
                    }
                    b'[' if self.attr_hash != AttrHashState::None => {
                        self.attr_hash = AttrHashState::None;
                        self.attr_bracket_depth = 1;
                        attr_code.push(' ');
                    }
                    _ => self.attr_hash = AttrHashState::None,
                }
                i += 1;
                continue;
            }
            if b == b'[' {
                self.attr_bracket_depth += 1;
                attr_code.push(' ');
            } else if b == b']' {
                self.attr_bracket_depth -= 1;
                if self.attr_bracket_depth > 0 {
                    attr_code.push(' ');
                }
            } else {
                attr_code.push(b as char);
            }
            i += 1;
        }
        has_ignore_ident(&attr_code)
    }

    /// Fails closed when the scanner reaches EOF inside an unclosed comment,
    /// string, raw string, or attribute bracket.
    fn finish(&self) -> Result<(), &'static str> {
        if self.block_comment_depth > 0 {
            return Err("unclosed block comment at EOF");
        }
        if self.in_string {
            return Err("unclosed string literal at EOF");
        }
        if self.raw_string_hashes.is_some() {
            return Err("unclosed raw string literal at EOF");
        }
        if self.attr_bracket_depth > 0 {
            return Err("unclosed attribute bracket at EOF");
        }
        Ok(())
    }
}

/// Discovers every package in `crates/` whose tracked `.rs` files declare
/// `#[ignore = "requires pinned Lean toolchain"]`, returning
/// `(package_name, declared_count)` sorted by package name.
///
/// Fails if zero packages declare that attribute, if any non-comment line in
/// `crates/**/*.rs` carries an unrecognized `#[ignore]`, `#![ignore]`, or
/// `cfg_attr(..., ignore)` attribute, if any tracked `crates/**/*.rs` file ends
/// at EOF with an unclosed comment, string, raw string, or attribute bracket,
/// or if a file declaring the attribute matches no package manifest in `crates/`.
fn discover_lean_test_packages(tree: &Tree) -> Result<Vec<(String, usize)>, String> {
    let mut manifests: Vec<(String, String)> = Vec::new();
    for (path, text) in tree.texts() {
        if !path.starts_with("crates/") || !path.ends_with("/Cargo.toml") {
            continue;
        }
        let Ok(parsed) = toml::from_str::<CrateManifest>(text) else {
            continue;
        };
        if let Some(package) = parsed.package {
            let prefix = format!("{}/", parent(path));
            manifests.push((prefix, package.name));
        }
    }
    // Prefer the longest matching manifest directory prefix if manifests are nested.
    manifests.sort_by(|(a, _), (b, _)| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));

    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for (path, text) in tree.texts() {
        if !path.starts_with("crates/") || !path.ends_with(".rs") {
            continue;
        }
        let mut declared = 0usize;
        let mut scanner = AttrIgnoreScanner::default();
        for (index, line) in text.lines().enumerate() {
            let trimmed = line.trim();
            if !scanner.line_has_attr_ignore(line) {
                continue;
            }
            if trimmed != LEAN_TOOLCHAIN_IGNORE_ATTR {
                let line_no = index + 1;
                return Err(format!(
                    "{path}:{line_no}: unrecognized ignore attribute {trimmed:?}; only `{LEAN_TOOLCHAIN_IGNORE_ATTR}` on its own line is permitted in crates/"
                ));
            }
            declared += 1;
        }
        if let Err(reason) = scanner.finish() {
            return Err(format!("{path}: ignore scanner ended with {reason}"));
        }
        if declared == 0 {
            continue;
        }
        let Some((_, pkg_name)) = manifests
            .iter()
            .find(|(prefix, _)| path.starts_with(prefix.as_str()))
        else {
            return Err(format!(
                "{path}: declares `{LEAN_TOOLCHAIN_IGNORE_ATTR}` but matches no package manifest in crates/"
            ));
        };
        *counts.entry(pkg_name.clone()).or_insert(0) += declared;
    }
    if counts.is_empty() {
        return Err(format!(
            "no package in crates/ declares `{LEAN_TOOLCHAIN_IGNORE_ATTR}`"
        ));
    }
    Ok(counts.into_iter().collect())
}

/// Verifies that a package passed at least as many ignored tests as it declared
/// with `#[ignore = "requires pinned Lean toolchain"]`.
fn check_package_lean_test_count(pkg: &str, passed: usize, declared: usize) -> Result<(), String> {
    if declared == 0 {
        return Err(format!(
            "package {pkg}: expected at least 1 declared Lean toolchain test"
        ));
    }
    if passed < declared {
        return Err(format!(
            "package {pkg}: only {passed} ignored Lean test(s) passed, fewer than the {declared} declared"
        ));
    }
    Ok(())
}

/// Runs the ignored Lean integration tests for each discovered package in
/// `crates/` against the verified unpacked toolchain at `toolchain_dir`.
fn run_crates_lean_tests(
    root: &Path,
    tree: &Tree,
    toolchain_dir: &Path,
    facts: &mut Facts,
) -> Result<(), String> {
    let packages = discover_lean_test_packages(tree)?;
    let cargo = check::cargo();
    let mut total_passed = 0usize;

    for (pkg, declared) in &packages {
        let args = [
            "test",
            "--manifest-path",
            "crates/Cargo.toml",
            "-p",
            pkg.as_str(),
            "--locked",
            "--lib",
            "--bins",
            "--tests",
            "--",
            "--ignored",
        ];
        let shown = format!("{} {}", cargo.to_string_lossy(), args.join(" "));
        println!("$ {shown}");
        let output = Command::new(&cargo)
            .args(args)
            .current_dir(root)
            .env("KRINO_LEAN_TOOLCHAIN_DIR", toolchain_dir)
            .output()
            .map_err(|error| format!("cannot run `{shown}`: {error}"))?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        if !stdout.is_empty() {
            print!("{stdout}");
        }
        if !stderr.is_empty() {
            eprint!("{stderr}");
        }
        if !output.status.success() {
            return Err(format!("`{shown}` exited with {}", output.status));
        }
        let passed = parse_ignored_test_summary(&stdout)
            .map_err(|error| format!("package {pkg}: {error}"))?;
        check_package_lean_test_count(pkg, passed, *declared)?;
        let fact_key = format!("crates_lean_tests_{}", pkg.replace('-', "_"));
        facts.push((fact_key, passed.to_string()));
        println!("lean: {pkg}: {passed}/{declared} Lean tests passed");
        total_passed = total_passed
            .checked_add(passed)
            .ok_or_else(|| "workspace Lean test count overflowed".to_string())?;
    }

    facts.push(("crates_lean_tests".to_string(), total_passed.to_string()));
    println!(
        "lean: {total_passed} workspace Lean tests passed across {} package(s)",
        packages.len()
    );
    Ok(())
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
    problems.result()?;
    run_crates_lean_tests(root, &tree, &package.dir, facts)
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

    #[test]
    fn ignored_test_summary_sums_passes_and_rejects_empty_or_failed_runs() {
        let single = "running 1 test\ntest foo ... ok\n\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.12s\n";
        assert_eq!(parse_ignored_test_summary(single), Ok(1));

        let multi = "\
running 0 tests\n\
test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n\
running 2 tests\n\
test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.10s\n\
running 3 tests\n\
test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.20s\n";
        assert_eq!(parse_ignored_test_summary(multi), Ok(5));

        let zero = "\
running 0 tests\n\
test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n";
        assert!(
            parse_ignored_test_summary(zero)
                .unwrap_err()
                .contains("0 passed")
        );

        let failed_status = "test result: FAILED. 1 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.05s\n";
        assert!(
            parse_ignored_test_summary(failed_status)
                .unwrap_err()
                .contains("did not pass")
        );

        let ok_with_failed_count = "test result: ok. 1 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.05s\n";
        assert!(
            parse_ignored_test_summary(ok_with_failed_count)
                .unwrap_err()
                .contains("2 failure(s)")
        );

        assert!(
            parse_ignored_test_summary("")
                .unwrap_err()
                .contains("no `test result:` summary")
        );
        assert!(
            parse_ignored_test_summary("running 0 tests\n")
                .unwrap_err()
                .contains("no `test result:` summary")
        );
        assert!(
            parse_ignored_test_summary("test result: ok without dot\n")
                .unwrap_err()
                .contains("malformed")
        );
    }

    #[test]
    fn discovers_crates_declaring_pinned_lean_toolchain_tests() {
        let tree = Tree::from_files(&[
            (
                "crates/krino-z/Cargo.toml",
                "[package]\nname = \"krino-z\"\nversion = \"0.1.0\"\n",
            ),
            (
                "crates/krino-z/tests/smoke.rs",
                "#[test]\n#[ignore = \"requires pinned Lean toolchain\"]\nfn smoke_one() {}\n\
                 #[test]\n#[ignore = \"requires pinned Lean toolchain\"]\nfn smoke_two() {}\n",
            ),
            (
                "crates/krino-z/tests/more.rs",
                "#[test]\n#[ignore = \"requires pinned Lean toolchain\"]\nfn smoke_three() {}\n",
            ),
            (
                "crates/krino-a/Cargo.toml",
                "[package]\nname = \"krino-a\"\nversion = \"0.1.0\"\n",
            ),
            (
                "crates/krino-a/src/lib.rs",
                "#[test]\n#[ignore = \"requires pinned Lean toolchain\"]\nfn lib_smoke() {}\n",
            ),
            (
                "crates/krino-job/Cargo.toml",
                "[package]\nname = \"krino-job\"\nversion = \"0.1.0\"\n",
            ),
            (
                "crates/krino-job/src/lib.rs",
                "//! Mentions #[ignore = \"requires pinned Lean toolchain\"] only in a comment.\n\
                 #[allow(clippy::ignored_unit_patterns)]\n\
                 pub fn check_var() { let ignore = 1; let _ = ignore; }\n\
                 #[test]\nfn normal() {}\n",
            ),
            (
                "xtask/src/example.rs",
                "#[ignore = \"requires pinned Lean toolchain\"]\n",
            ),
        ]);
        assert_eq!(
            discover_lean_test_packages(&tree),
            Ok(vec![("krino-a".to_string(), 1), ("krino-z".to_string(), 3)])
        );

        // Misspelled reason, bare #[ignore], and cfg_attr ignore forms are rejected with path and line.
        for (source, expected_line) in [
            (
                "#[test]\n#[ignore = \"requires the pinned Lean toolchain\"]\nfn typo() {}\n",
                2,
            ),
            ("#[test]\n#[ignore]\nfn bare() {}\n", 2),
            (
                "#[test]\n#[cfg_attr(target_os = \"linux\", ignore = \"other\")]\nfn gated() {}\n",
                2,
            ),
            (
                "#[test]\n#[cfg_attr(not(target_arch = \"aarch64\"), ignore)]\nfn gated_bare() {}\n",
                2,
            ),
            (
                "#[test]\n#[cfg_attr(\n    target_os = \"linux\",\n    ignore,\n)]\nfn gated_multiline() {}\n",
                4,
            ),
            (
                "#[test]\n#[cfg_attr(\n    target_os = \"linux\",\n    ignore, // trailing comment\n)]\nfn gated_multiline_comment() {}\n",
                4,
            ),
            ("#![ignore]\n", 1),
            (
                "#![cfg_attr(target_os = \"linux\", ignore = \"other\")]\n",
                1,
            ),
            (
                "#[test]\n#[ignore = \"requires pinned Lean toolchain\"] // trailing comment\nfn trailing_comment() {}\n",
                2,
            ),
            (
                "#[test]\n#[cfg_attr(\n    target_os = \"linux\",\n    cfg_attr(target_arch = \"aarch64\", ignore)\n)]\nfn nested_cfg_attr() {}\n",
                4,
            ),
            (
                "#[test]\n#[cfg_attr(\n    target_os = \"linux\",\n    ignore = \"other\",\n)]\nfn standalone_ignore_reason() {}\n",
                4,
            ),
            (
                "#[test]\n#[cfg_attr(\n    target_os = \"linux\",\n    ignore = r\"other\",\n)]\nfn standalone_raw_ignore_reason() {}\n",
                4,
            ),
            (
                "#[test]\n#[cfg_attr(\n    target_os = \"linux\", ignore = \"other\",\n)]\nfn inline_multiline_ignore_reason() {}\n",
                3,
            ),
            (
                "#[test]\n#[cfg_attr(\n    target_os = \"linux\", ignore = r\"other\",\n)]\nfn inline_multiline_raw_ignore_reason() {}\n",
                3,
            ),
            (
                "#[test]\n#[cfg_attr(foo = \"a//b\", ignore)]\nfn slash_in_string() {}\n",
                2,
            ),
            (
                "#[test]\n#[cfg_attr(feature = r#\"a\"//b\"#, ignore)]\nfn raw_string_attr() {}\n",
                2,
            ),
            (
                "#[test]\n#[cfg_attr(\n    target_os = \"linux\",\n    foo, ignore,\n)]\nfn inline_bare_ignore_in_multiline_attr() {}\n",
                4,
            ),
            (
                "#[test]\n#[cfg_attr(\n    target_os = \"linux\",\n    ignore = r#\"other\"#,\n)]\nfn multiline_raw_hash_ignore_reason() {}\n",
                4,
            ),
            (
                "#[test]\n#[cfg_attr(feature = r#\"a]\"#, ignore)]\nfn bracket_in_raw_string_before_ignore() {}\n",
                2,
            ),
            (
                "#[test]\n#[cfg_attr(foo, /* comment */ ignore)]\nfn block_comment_before_ignore() {}\n",
                2,
            ),
            ("#[test] #[ignore]\nfn same_line_two_attrs() {}\n", 1),
            ("#[test]#[ignore]\nfn adjacent_two_attrs() {}\n", 1),
            (
                "#[test] #[ignore = \"requires pinned Lean toolchain\"]\nfn same_line_valid_reason() {}\n",
                1,
            ),
            ("#[foo[ignore]]\nfn nested_bracket_ignore() {}\n", 1),
            (
                "#[foo[bar]ignore]\nfn after_nested_bracket_ignore() {}\n",
                1,
            ),
            (
                "#[foo/*c*/ignore]\nfn block_comment_separating_ignore() {}\n",
                1,
            ),
            (
                "#[foo'x'ignore]\nfn char_literal_separating_ignore() {}\n",
                1,
            ),
            (
                "#[foo'\\n'ignore]\nfn escaped_char_separating_ignore() {}\n",
                1,
            ),
            ("# [ignore = \"x\"]\nfn spaced_outer_attr() {}\n", 1),
            ("# ! [ignore]\nfn spaced_inner_attr() {}\n", 1),
            ("#! [ignore]\nfn half_spaced_inner_attr() {}\n", 1),
            ("# ![ignore]\nfn space_before_bang_inner_attr() {}\n", 1),
            (
                "#\n[ignore = \"x\"]\nfn newline_between_hash_and_bracket() {}\n",
                2,
            ),
            ("#!\n[ignore]\nfn bang_newline_attr() {}\n", 2),
            (
                "#/*c*/[ignore = \"x\"]\nfn comment_between_hash_and_bracket_eq() {}\n",
                1,
            ),
            (
                "#/*c*/[ignore]\nfn comment_between_hash_and_bracket() {}\n",
                1,
            ),
            // Lexical branches: char literals, nested/multiline comments, multiline raw strings,
            // byte raw strings, and nested attribute brackets must never swallow a following #[ignore].
            (
                "const C: char = '\"';\n#[ignore]\nfn after_quote_char() {}\n",
                2,
            ),
            (
                "const C: char = '\\\"';\n#[ignore]\nfn after_escaped_dquote_char() {}\n",
                2,
            ),
            (
                "const C: [char; 2] = ['\\'','\"'];\n#[ignore]\nfn after_escaped_squote_then_dquote_char() {}\n",
                2,
            ),
            (
                "const C: char = '\\\\';\n#[ignore]\nfn after_backslash_char() {}\n",
                2,
            ),
            (
                "const C: char = '\\'';\n#[ignore]\nfn after_escaped_quote_char() {}\n",
                2,
            ),
            (
                "const B: u8 = b'\"';\n#[ignore]\nfn after_byte_quote_char() {}\n",
                2,
            ),
            (
                "/* /* nested */ #[ignore] */\n#[ignore]\nfn after_nested_block_comment() {}\n",
                2,
            ),
            (
                "/* multi\nline #[ignore] comment\n*/\n#[ignore]\nfn after_multiline_block_comment() {}\n",
                4,
            ),
            (
                "const S: &str = r#\"line1\n#[ignore]\n\"#;\n#[ignore]\nfn after_multiline_raw_str() {}\n",
                4,
            ),
            (
                "const B: &[u8] = br##\"a\"# #[ignore]\"##;\n#[ignore]\nfn after_byte_raw_str() {}\n",
                2,
            ),
            (
                "m!(foo_r\"\\\"\");\n#[ignore]\nfn after_ident_ending_in_r_before_quote() {}\n",
                2,
            ),
            (
                "const X: () = foo_r(\"\");\n#[ignore]\nfn after_ident_ending_in_r() {}\n",
                2,
            ),
            (
                "#[cfg_attr(\n    all(a[0], b),\n    ignore,\n)]\nfn nested_bracket_in_multiline_attr() {}\n",
                3,
            ),
        ] {
            let bad = Tree::from_files(&[
                (
                    "crates/krino-check/Cargo.toml",
                    "[package]\nname = \"krino-check\"\nversion = \"0.1.0\"\n",
                ),
                ("crates/krino-check/tests/bad.rs", source),
            ]);
            let err = discover_lean_test_packages(&bad).unwrap_err();
            assert!(
                err.starts_with(&format!("crates/krino-check/tests/bad.rs:{expected_line}:")),
                "{err}"
            );
        }

        // Ordinary Rust code using `ignore` identifiers, comparisons, doc strings,
        // block comments, or string literals containing `#[ignore]` must NOT trigger false positives.
        let ordinary_rust = Tree::from_files(&[
            (
                "crates/krino-check/Cargo.toml",
                "[package]\nname = \"krino-check\"\nversion = \"0.1.0\"\n",
            ),
            (
                "crates/krino-check/tests/ok.rs",
                concat!(
                    "/* #[ignore] */\n",
                    "#[doc = \"ignore this doc string\"]\n",
                    "#[allow(dead_code)] // ignore trailing comment\n",
                    "fn helper(other: bool) -> bool {\n",
                    "    let ignore = read_mode();\n",
                    "    let s = \"#[ignore]\";\n",
                    "    let _ = (\n",
                    "        s,\n",
                    "        ignore,\n",
                    "        other,\n",
                    "    );\n",
                    "    ignore == other\n",
                    "}\n",
                    "fn macro_hash_reset() { m!(#name [ignore]); m!(# \"s\" [ignore]); m!(# 'a' [ignore]); m!(# r\"s\" [ignore]); m!(# '\\n' [ignore]); m!(#!![ignore]); }\n",
                    "fn read_mode() -> bool { false }\n",
                    "#[test]\n",
                    "#[ignore = \"requires pinned Lean toolchain\"]\n",
                    "fn pinned_ok() {}\n",
                ),
            ),
        ]);
        assert_eq!(
            discover_lean_test_packages(&ordinary_rust).unwrap(),
            vec![("krino-check".to_string(), 1)]
        );

        // Orphan .rs file under crates/ declaring the attribute with no owning manifest fails.
        let orphan = Tree::from_files(&[(
            "crates/tests/orphan.rs",
            "#[test]\n#[ignore = \"requires pinned Lean toolchain\"]\nfn orphan() {}\n",
        )]);
        let orphan_err = discover_lean_test_packages(&orphan).unwrap_err();
        assert!(
            orphan_err.contains("crates/tests/orphan.rs"),
            "{orphan_err}"
        );

        let none = Tree::from_files(&[
            (
                "crates/krino-job/Cargo.toml",
                "[package]\nname = \"krino-job\"\nversion = \"0.1.0\"\n",
            ),
            ("crates/krino-job/src/lib.rs", "pub fn noop() {}\n"),
        ]);
        assert!(
            discover_lean_test_packages(&none)
                .unwrap_err()
                .contains("no package in crates/")
        );

        assert_eq!(check_package_lean_test_count("krino-z", 3, 3), Ok(()));
        assert_eq!(check_package_lean_test_count("krino-z", 4, 3), Ok(()));
        let under = check_package_lean_test_count("krino-z", 2, 3).unwrap_err();
        assert!(
            under.contains("krino-z") && under.contains("2") && under.contains("3"),
            "{under}"
        );
        assert!(check_package_lean_test_count("krino-z", 1, 0).is_err());

        // Scanner must fail closed at EOF for each of its four unclosed states.
        for (unclosed_src, expected_reason) in [
            ("/* unclosed block comment\n", "unclosed block comment"),
            (
                "const S: &str = \"unclosed string\n",
                "unclosed string literal",
            ),
            (
                "const R: &str = r#\"unclosed raw string\n",
                "unclosed raw string literal",
            ),
            ("#[cfg_attr(foo\n", "unclosed attribute bracket"),
        ] {
            let unclosed = Tree::from_files(&[
                (
                    "crates/krino-check/Cargo.toml",
                    "[package]\nname = \"krino-check\"\nversion = \"0.1.0\"\n",
                ),
                ("crates/krino-check/tests/unclosed.rs", unclosed_src),
            ]);
            let err = discover_lean_test_packages(&unclosed).unwrap_err();
            assert!(
                err.contains("crates/krino-check/tests/unclosed.rs")
                    && err.contains(expected_reason),
                "unexpected EOF error for {expected_reason}: {err}"
            );
        }

        // Direct unit tests for AttrIgnoreScanner string, escape, and line-comment handling.
        let mut sc = AttrIgnoreScanner::default();
        assert!(sc.line_has_attr_ignore("#[cfg_attr(foo, ignore, // trailing"));
        assert!(!sc.line_has_attr_ignore(")]"));

        let mut sc = AttrIgnoreScanner::default();
        assert!(sc.line_has_attr_ignore("#[cfg_attr(foo = \"a//b\", ignore)] // tail"));

        let mut sc = AttrIgnoreScanner::default();
        assert!(sc.line_has_attr_ignore("#[cfg_attr(foo = \"a\\\"//b\", ignore)] // tail"));

        let mut sc = AttrIgnoreScanner::default();
        assert!(!sc.line_has_attr_ignore("#[cfg_attr(foo = \"a\\\"//ignore\", allow(dead_code))]"));

        let mut sc = AttrIgnoreScanner::default();
        assert!(sc.line_has_attr_ignore("#[cfg_attr(foo = \"a\\\\\", ignore)] // tail"));

        let mut sc = AttrIgnoreScanner::default();
        assert!(!sc.line_has_attr_ignore("#[cfg_attr(foo = \"a\\\\\", // ignore"));
        assert!(!sc.line_has_attr_ignore("    allow(dead_code))]"));

        // A trailing backslash at EOL inside a string literal must not panic and keeps the string open.
        let mut sc = AttrIgnoreScanner::default();
        assert!(!sc.line_has_attr_ignore("#[doc = \"\\"));
        assert!(!sc.line_has_attr_ignore("ignore\")]"));
        assert!(sc.line_has_attr_ignore("#[ignore]"));
    }

    #[test]
    fn this_repository_has_at_least_one_pinned_lean_test_package() {
        let tree = Tree::load(&crate::repo::root()).unwrap();
        let packages = discover_lean_test_packages(&tree).unwrap();
        assert!(
            packages
                .iter()
                .any(|(pkg, declared)| pkg == "krino-check" && *declared >= 1),
            "expected krino-check with at least one declared Lean test in {packages:?}"
        );
    }
}
