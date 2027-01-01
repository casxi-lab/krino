//! The pins step: the Lean release that krino uses, the source that its port
//! starts from, and the patches of the port.
//!
//! `toolchain/lean.toml` names the Lean release, the export header whitelist
//! values, and the pinned proof checkers; `engine/upstream.toml` names the
//! upstream Lean source for that release; `crates/krino-check/src/whitelist.rs`
//! holds the compiled export header constants and
//! `crates/krino-check/src/checker.rs` holds the compiled checker commit and
//! binary digest constants from `toolchain/lean.toml`; and
//! `engine/patches.toml` lists the patches in `engine/patches/`. The step
//! checks that `engine/upstream.toml` matches the Lean release of
//! `toolchain/lean.toml`, that `crates/krino-check/src/whitelist.rs` matches
//! all five export header constants and `crates/krino-check/src/checker.rs`
//! matches all three checker pin constants of `toolchain/lean.toml`, that the
//! last day of use is six months after the release, and that the entries and
//! the files of the patches are the same. It asks `git apply` which files each
//! patch changes, and refuses a patch to a file that the port may not change.
//!
//! It downloads nothing and does not look at the date, so its result depends
//! on the tracked files only.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::Path;
use std::process::Stdio;

use serde::Deserialize;
use serde::de::DeserializeOwned;
use toml::Spanned;
use toml::value::{Date, Datetime};

use crate::check::Facts;
use crate::deps::read;
use crate::problems::{Problems, line_of};
use crate::repo::{self, Tree};

/// The Lean release.
pub const LOCK: &str = "toolchain/lean.toml";
/// The source of the port.
const UPSTREAM: &str = "engine/upstream.toml";
/// The compiled export header whitelist in `krino-check`.
const WHITELIST: &str = "crates/krino-check/src/whitelist.rs";
/// The compiled proof-checker pins in `krino-check`.
const CHECKER_PINS: &str = "crates/krino-check/src/checker.rs";
/// The list of the patches.
const PATCHES: &str = "engine/patches.toml";
/// The directory of the patches.
pub const PATCH_FILES: &str = "engine/patches/";
/// The end of a message about the form of a patch.
const HOW: &str = "docs/engine.md says how to make a patch";
/// The repository of Lean.
const REPOSITORY: &str = "https://github.com/leanprover/lean4";

/// What a patch may not change, as a file or a directory of the Lean source,
/// and why.
const PROTECTED: [(&str, &str); 5] = [
    ("src/Init", CORE),
    ("src/Init.lean", CORE),
    ("src/Std", CORE),
    ("src/Std.lean", CORE),
    (
        "stage0",
        "which upstream generates from the rest of the source",
    ),
];
const CORE: &str = "a part of the core library, which needs a decision of the maintainers first";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Lock {
    pub version: Spanned<String>,
    pub commit: Spanned<String>,
    released: Spanned<Datetime>,
    use_until: Spanned<Datetime>,
    pub exporter: Spanned<String>,
    pub exporter_version: Spanned<String>,
    export_format: Spanned<String>,
    con_ron: Spanned<String>,
    pub package: Archive,
    pub programs: Programs,
    pub files: Files,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    pub url: Spanned<String>,
    pub sha256: Spanned<String>,
}

impl Lock {
    /// The last day on which krino uses the release, as `2027-06-17`.
    pub fn last_day(&self) -> String {
        self.use_until.get_ref().to_string()
    }
}

/// The digests of the programs that krino starts.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Programs {
    lean: Spanned<String>,
    lake: Spanned<String>,
    leanexport: Spanned<String>,
    con_ron: Spanned<String>,
    leanchecker_paranoid: Spanned<String>,
    leanc: Spanned<String>,
    clang: Spanned<String>,
    #[serde(rename = "ld.lld")]
    ld_lld: Spanned<String>,
}

impl Programs {
    /// The name and the digest of each program.
    pub fn list(&self) -> [(&'static str, &Spanned<String>); 8] {
        [
            ("lean", &self.lean),
            ("lake", &self.lake),
            ("leanexport", &self.leanexport),
            ("con-ron", &self.con_ron),
            ("leanchecker-paranoid", &self.leanchecker_paranoid),
            ("leanc", &self.leanc),
            ("clang", &self.clang),
            ("ld.lld", &self.ld_lld),
        ]
    }
}

/// The digests of non-executable files in the unpacked package that krino
/// checks directly.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Files {
    #[serde(rename = "include/lean/config.h")]
    config_h: Spanned<String>,
}

impl Files {
    /// The relative path and the digest of each checked file.
    pub fn list(&self) -> [(&'static str, &Spanned<String>); 1] {
        [("include/lean/config.h", &self.config_h)]
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Upstream {
    pub repository: Spanned<String>,
    pub tag: Spanned<String>,
    pub commit: Spanned<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Patches {
    #[serde(default)]
    patch: Vec<Patch>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Patch {
    file: Spanned<String>,
    #[serde(rename = "class")]
    _class: Class,
    reason: Spanned<String>,
    upstream: Spanned<String>,
}

/// What a patch is for. There is no class for a change of the format of the
/// compiled files: the port does not make one.
#[derive(Debug, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Class {
    Platform,
    Build,
    Frontend,
}

/// Whether `text` is a non-empty ASCII graphic name (no whitespace or control
/// characters).
fn is_exporter_name(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_graphic())
}

/// Whether `text` is three numbers with dots between them.
fn is_version(text: &str) -> bool {
    let numbers: Vec<&str> = text.split('.').collect();
    numbers.len() == 3
        && numbers
            .iter()
            .all(|number| !number.is_empty() && number.bytes().all(|byte| byte.is_ascii_digit()))
}

/// Whether `text` is `length` hexadecimal digits in lower case.
fn is_hex(text: &str, length: usize) -> bool {
    text.len() == length
        && text
            .bytes()
            .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
}

/// The same day six months later, or the last day of that month when it is
/// shorter.
fn six_months_after(date: Date) -> Date {
    let (year, month) = match date.month {
        ..=6 => (date.year, date.month + 6),
        _ => (date.year + 1, date.month - 6),
    };
    let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    let last = match month {
        2 if leap => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    };
    let day = date.day.min(last);
    Date { year, month, day }
}

/// A file and its text, for the lines of its problems.
struct Source<'t> {
    path: &'static str,
    text: &'t str,
}

impl Source<'_> {
    fn report<T>(&self, at: &Spanned<T>, message: impl Into<String>, problems: &mut Problems) {
        problems.add(self.path, line_of(self.text, at.span().start), message);
    }

    /// Reports `value` unless it is `expected`.
    fn equals(&self, value: &Spanned<String>, expected: &str, problems: &mut Problems) {
        if value.get_ref() != expected {
            self.report(value, format!("must be {expected:?}"), problems);
        }
    }

    fn hex(&self, value: &Spanned<String>, length: usize, problems: &mut Problems) {
        if !is_hex(value.get_ref(), length) {
            let message = format!("must be {length} hexadecimal digits in lower case");
            self.report(value, message, problems);
        }
    }

    fn version(&self, value: &Spanned<String>, problems: &mut Problems) {
        if !is_version(value.get_ref()) {
            self.report(value, "must be a version x.y.z", problems);
        }
    }

    /// The date of `value`, which has neither a time nor an offset.
    fn date(&self, value: &Spanned<Datetime>, problems: &mut Problems) -> Option<Date> {
        match value.get_ref() {
            Datetime {
                date: Some(date),
                time: None,
                offset: None,
            } => Some(*date),
            _ => {
                self.report(value, "must be a date without a time", problems);
                None
            }
        }
    }
}

fn check_lock(source: &Source, lock: &Lock, problems: &mut Problems) {
    source.version(&lock.version, problems);
    if !is_exporter_name(lock.exporter.get_ref()) {
        source.report(
            &lock.exporter,
            "must be a non-empty ASCII name without whitespace",
            problems,
        );
    }
    source.version(&lock.exporter_version, problems);
    source.version(&lock.export_format, problems);
    source.hex(&lock.commit, 40, problems);
    source.hex(&lock.con_ron, 40, problems);
    let released = source.date(&lock.released, problems);
    let until = source.date(&lock.use_until, problems);
    if let (Some(released), Some(until)) = (released, until) {
        let last = six_months_after(released);
        if until != last {
            let message = format!("must be {last}, six months after the release");
            source.report(&lock.use_until, message, problems);
        }
    }
    let version = lock.version.get_ref();
    let url =
        format!("{REPOSITORY}/releases/download/v{version}/lean-{version}-linux_aarch64.tar.zst");
    source.equals(&lock.package.url, &url, problems);
    source.hex(&lock.package.sha256, 64, problems);
    for (_, digest) in lock.programs.list() {
        source.hex(digest, 64, problems);
    }
    for (_, digest) in lock.files.list() {
        source.hex(digest, 64, problems);
    }
}

fn check_upstream(source: &Source, upstream: &Upstream, lock: &Lock, problems: &mut Problems) {
    source.equals(&upstream.repository, REPOSITORY, problems);
    let tag = format!("v{}", lock.version.get_ref());
    source.equals(&upstream.tag, &tag, problems);
    source.equals(&upstream.commit, lock.commit.get_ref(), problems);
}

/// Parses a `pub const NAME: &str = "VALUE";` item at `lines[index]` (either
/// on one line, or wrapped immediately after `=` onto `lines[index + 1]` as
/// `rustfmt` formats long digests).
///
/// Returns `None` for lines that are not `pub const <NAME>: &str` items,
/// `Some((name, Ok(value)))` for a plain string literal, or
/// `Some((name, Err(reason)))` when the declaration is malformed.
fn parse_pub_str_const_at<'a>(
    lines: &[&'a str],
    index: usize,
) -> Option<(&'a str, Result<&'a str, &'static str>)> {
    let rest = lines[index].trim().strip_prefix("pub const ")?;
    let (name, rhs) = rest.split_once(':')?;
    let name = name.trim();
    if name.is_empty()
        || !name
            .bytes()
            .all(|byte| byte.is_ascii_uppercase() || byte.is_ascii_digit() || byte == b'_')
    {
        return None;
    }
    let rhs = rhs.trim();
    let after_ty = rhs.strip_prefix("&str")?;
    if !after_ty.is_empty() && !after_ty.starts_with([' ', '\t', '=']) {
        return None;
    }
    let Some(after_eq) = after_ty.trim().strip_prefix('=') else {
        return Some((name, Err("must be `pub const NAME: &str = \"...\";`")));
    };
    let expr = match after_eq.trim() {
        "" => match lines.get(index + 1) {
            Some(next) => next.trim(),
            None => return Some((name, Err("must end with `;`"))),
        },
        same_line => same_line,
    };
    let Some(quoted) = expr.strip_suffix(';') else {
        return Some((name, Err("must end with `;`")));
    };
    let quoted = quoted.trim();
    let Some(inner) = quoted
        .strip_prefix('"')
        .and_then(|value| value.strip_suffix('"'))
    else {
        return Some((name, Err("must be a plain string literal")));
    };
    if inner.contains('"') || inner.contains('\\') {
        return Some((name, Err("must be an unescaped plain string literal")));
    }
    Some((name, Ok(inner)))
}

/// Returns `true` when `line` contains adjacent whole-word identifier tokens
/// `const <name>` or `static <name>`.
fn line_declares_const_or_static(line: &str, name: &str) -> bool {
    let mut prev: Option<&str> = None;
    for word in line.split(|ch: char| !(ch.is_ascii_alphanumeric() || ch == '_')) {
        if word.is_empty() {
            continue;
        }
        if word == name && matches!(prev, Some("const" | "static")) {
            return true;
        }
        prev = Some(word);
    }
    false
}

/// Compares a list of compiled `pub const NAME: &str` values in `path` against
/// `toolchain/lean.toml`.
///
/// Only names listed in `expected` are validated so unrelated string constants
/// in the same module do not fail this step. In addition to matching single-
/// and two-line `pub const NAME: &str = "VALUE";` items, every expected name
/// may appear as `const NAME` or `static NAME` on at most one non-`//` line in
/// the file (and it must be that parsed declaration), rejecting shadow
/// declarations inside block comments, multiline strings, nested modules, or
/// non-`pub const ...: &str` forms. Macro-generated items remain outside
/// source-line scanning and are verified by the compiled-constant tests in
/// `crates/krino-check/tests/checker_synthesis.rs` and
/// `crates/krino-check/tests/leanexport_header.rs`.
fn check_pinned_consts(
    tree: &Tree,
    path: &'static str,
    expected: &[(&str, &str)],
    problems: &mut Problems,
) {
    let Some(text) = tree.text(path) else {
        problems.add(path, 0, "is missing or is not a UTF-8 file");
        return;
    };
    let expected_names: BTreeSet<&str> = expected.iter().map(|&(name, _)| name).collect();
    let lines: Vec<&str> = text.lines().collect();
    let mut found: BTreeMap<&str, (usize, &str)> = BTreeMap::new();
    let mut malformed: BTreeSet<&str> = BTreeSet::new();
    let mut reported_lines: BTreeSet<(usize, &str)> = BTreeSet::new();
    for index in 0..lines.len() {
        let line_no = index + 1;
        let Some((name, parsed)) = parse_pub_str_const_at(&lines, index) else {
            continue;
        };
        if !expected_names.contains(name) {
            continue;
        }
        match parsed {
            Ok(value) => match found.entry(name) {
                std::collections::btree_map::Entry::Vacant(slot) => {
                    slot.insert((line_no, value));
                }
                std::collections::btree_map::Entry::Occupied(_) => {
                    reported_lines.insert((line_no, name));
                    problems.add(path, line_no, format!("{name}: defined more than once"));
                }
            },
            Err(reason) => {
                malformed.insert(name);
                reported_lines.insert((line_no, name));
                problems.add(path, line_no, format!("{name}: {reason}"));
            }
        }
    }
    for (index, line) in lines.iter().enumerate() {
        if line.trim_start().starts_with("//") {
            continue;
        }
        let line_no = index + 1;
        for &(name, _) in expected {
            if !line_declares_const_or_static(line, name) {
                continue;
            }
            let is_unique_parsed = found
                .get(name)
                .is_some_and(|&(parsed_line, _)| parsed_line == line_no);
            if is_unique_parsed || reported_lines.contains(&(line_no, name)) {
                continue;
            }
            malformed.insert(name);
            problems.add(
                path,
                line_no,
                format!("{name}: must appear only as a single `pub const {name}: &str = \"...\";`"),
            );
        }
    }
    for &(name, want) in expected {
        match found.get(name) {
            Some(&(line_no, value)) if value != want => {
                problems.add(
                    path,
                    line_no,
                    format!("{name}: must be {want:?}, matching {LOCK}"),
                );
            }
            Some(_) => {}
            None if malformed.contains(name) => {}
            None => {
                problems.add(path, 0, format!("is missing `pub const {name}: &str`"));
            }
        }
    }
}

/// Compares the compiled export whitelist constants in `krino-check` against
/// `toolchain/lean.toml`.
fn check_whitelist(tree: &Tree, lock: &Lock, problems: &mut Problems) {
    let expected = [
        ("EXPORTER_NAME", lock.exporter.get_ref().as_str()),
        ("EXPORTER_VERSION", lock.exporter_version.get_ref().as_str()),
        ("FORMAT_VERSION", lock.export_format.get_ref().as_str()),
        ("LEAN_VERSION", lock.version.get_ref().as_str()),
        ("LEAN_GITHASH", lock.commit.get_ref().as_str()),
    ];
    check_pinned_consts(tree, WHITELIST, &expected, problems);
}

/// Compares the compiled proof-checker pin constants in `krino-check` against
/// `toolchain/lean.toml`.
fn check_checker_pins(tree: &Tree, lock: &Lock, problems: &mut Problems) {
    let expected = [
        ("CON_RON_COMMIT", lock.con_ron.get_ref().as_str()),
        ("CON_RON_SHA256", lock.programs.con_ron.get_ref().as_str()),
        (
            "LEANCHECKER_PARANOID_SHA256",
            lock.programs.leanchecker_paranoid.get_ref().as_str(),
        ),
    ];
    check_pinned_consts(tree, CHECKER_PINS, &expected, problems);
}

/// Whether `path` begins with `start`, in capital or small letters: some file
/// systems do not tell them apart.
fn begins_with(path: &str, start: &str) -> bool {
    path.get(..start.len())
        .is_some_and(|text| text.eq_ignore_ascii_case(start))
}

/// One name for each change of a file in `patch`, as `git apply` reads it: the
/// new name, or with `--reverse` in `options` the old one, the last change first.
pub fn changed_files(root: &Path, patch: &str, options: &[&str]) -> Result<Vec<String>, String> {
    // Without the option, a setting of the user could refuse the patch.
    let mut git = repo::git(root)
        .args(["apply", "--numstat", "-z", "--whitespace=nowarn"])
        .args(options)
        .arg("-")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|error| format!("cannot run git: {error}"))?;
    let mut input = git.stdin.take().expect("the standard input is a pipe");
    // Git reads all of the patch before it writes. When it stops early, its
    // status and its message say why.
    let _ = input.write_all(patch.as_bytes());
    drop(input);
    let output = git
        .wait_with_output()
        .map_err(|error| format!("cannot run git: {error}"))?;
    if !output.status.success() {
        let detail = String::from_utf8_lossy(&output.stderr);
        return Err(format!("git apply cannot read it: {}", detail.trim()));
    }
    // Each record is the added lines, the deleted lines and the path, with
    // tabs between them.
    String::from_utf8_lossy(&output.stdout)
        .split_terminator('\0')
        .map(|record| {
            let path = record.splitn(3, '\t').nth(2);
            path.map(str::to_string)
                .ok_or_else(|| format!("unexpected git apply record {record:?}"))
        })
        .collect()
}

/// A patch by itself.
fn check_patch(root: &Path, path: &str, text: &str, problems: &mut Problems) {
    let mut changes = 0;
    for (index, line) in text.lines().enumerate() {
        if let Some(names) = line.strip_prefix("diff --git ") {
            changes += 1;
            // `git apply` drops the first directory of a name.
            if !names.starts_with("a/") && !names.starts_with("\"a/") {
                let message = format!("has no `a/` before the file; {HOW}");
                problems.add(path, index + 1, message);
            }
        } else if line.starts_with("Binary files ") {
            let message = format!("lacks the content of a binary file; {HOW}");
            problems.add(path, index + 1, message);
        }
    }
    let names = |options: &[&str]| changed_files(root, text, options);
    let (files, mut old) = match (names(&[]), names(&["--reverse"])) {
        (Ok(files), Ok(old)) => (files, old),
        (Err(error), _) | (_, Err(error)) => return problems.add(path, 0, error),
    };
    if files.len() != changes {
        let message = format!(
            "has {changes} `diff --git` lines and {} changed files; {HOW}",
            files.len()
        );
        problems.add(path, 0, message);
    }
    old.reverse();
    if files != old {
        return problems.add(path, 0, format!("renames or copies a file; {HOW}"));
    }
    for file in files {
        if file.split('/').any(|part| matches!(part, "" | "." | "..")) {
            let message = format!("changes {file}, which is not a plain path");
            problems.add(path, 0, message);
        }
        let inside = |place: &str| {
            begins_with(&file, place)
                && matches!(file.as_bytes().get(place.len()), None | Some(b'/'))
        };
        if let Some((_, why)) = PROTECTED.iter().find(|(place, _)| inside(place)) {
            problems.add(path, 0, format!("changes {file}, {why}"));
        }
    }
}

/// The entries of the patches against the files, in both directions.
fn check_patches(
    root: &Path,
    tree: &Tree,
    source: &Source,
    patches: &Patches,
    problems: &mut Problems,
) {
    let mut listed: BTreeSet<String> = BTreeSet::new();
    for patch in &patches.patch {
        let name = patch.file.get_ref();
        for text in [&patch.reason, &patch.upstream] {
            if text.get_ref().trim().is_empty() {
                source.report(text, format!("{name}: must not be empty"), problems);
            }
        }
        if name.contains('/') || name.starts_with('.') || !name.ends_with(".patch") {
            let message = format!("{name}: must be the name of a .patch file in {PATCH_FILES}");
            source.report(&patch.file, message, problems);
            continue;
        }
        let path = format!("{PATCH_FILES}{name}");
        match tree.text(&path) {
            Some(text) => check_patch(root, &path, text, problems),
            None => {
                let message = format!("{path} is missing or is not a UTF-8 file");
                source.report(&patch.file, message, problems);
            }
        }
        if listed.last().is_some_and(|last| *last >= path) {
            let message = format!("{name}: the entries must be in the order of their names");
            source.report(&patch.file, message, problems);
        }
        listed.insert(path);
    }
    let files = tree
        .entries()
        .filter(|(path, _)| begins_with(path, PATCH_FILES) && !listed.contains(*path));
    for (path, _) in files {
        problems.add(path, 0, format!("has no [[patch]] entry in {PATCHES}"));
    }
}

/// Reads one of the files of this step, for another command.
fn read_one<T: DeserializeOwned>(tree: &Tree, path: &str) -> Result<T, String> {
    let mut problems = Problems::default();
    match read(tree, path, &mut problems) {
        Some((_, value)) => Ok(value),
        None => Err(problems.list().join("\n")),
    }
}

/// The Lean release that `tree` names.
pub fn lock(tree: &Tree) -> Result<Lock, String> {
    read_one(tree, LOCK)
}

/// The Lean release that `tree` names, and its source.
pub fn release(tree: &Tree) -> Result<(Lock, Upstream), String> {
    let lock = lock(tree)?;
    let upstream: Upstream = read_one(tree, UPSTREAM)?;
    if lock.commit.get_ref() != upstream.commit.get_ref() {
        return Err(format!("{LOCK} and {UPSTREAM} name different commits"));
    }
    Ok((lock, upstream))
}

/// The names of the patches in `tree`, in the order in which they are applied.
pub fn patches(tree: &Tree) -> Result<Vec<String>, String> {
    let patches: Patches = read_one(tree, PATCHES)?;
    let names = patches.patch.into_iter();
    Ok(names.map(|patch| patch.file.into_inner()).collect())
}

/// The pins step.
pub fn run(root: &Path, facts: &mut Facts) -> Result<(), String> {
    check(root, &Tree::load(root)?, facts)
}

/// Checks the tracked files. `git apply` runs in `root`, and reads the patches
/// from its standard input.
fn check(root: &Path, tree: &Tree, facts: &mut Facts) -> Result<(), String> {
    let mut problems = Problems::default();
    if let Some((text, lock)) = read::<Lock>(tree, LOCK, &mut problems) {
        println!("pins: Lean {}", lock.version.get_ref());
        facts.push(("lean".to_string(), lock.version.get_ref().clone()));
        check_lock(&Source { path: LOCK, text }, &lock, &mut problems);
        if let Some((text, upstream)) = read::<Upstream>(tree, UPSTREAM, &mut problems) {
            let path = UPSTREAM;
            check_upstream(&Source { path, text }, &upstream, &lock, &mut problems);
        }
        check_whitelist(tree, &lock, &mut problems);
        check_checker_pins(tree, &lock, &mut problems);
    }
    if let Some((text, patches)) = read::<Patches>(tree, PATCHES, &mut problems) {
        facts.push(("patches".to_string(), patches.patch.len().to_string()));
        let path = PATCHES;
        check_patches(root, tree, &Source { path, text }, &patches, &mut problems);
    }
    problems.result()
}

#[cfg(test)]
mod tests;
