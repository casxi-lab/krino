//! The deps step: what this repository takes from others, against the register
//! `third-party.toml`, and intra-workspace path dependencies inside `crates/`,
//! against `docs/layout.md`.
//!
//! The step first reads tracked files only. Every Cargo manifest and lock file
//! belongs to a workspace of the check, and local package names are unique
//! across and within workspaces. External dependencies come from crates.io at
//! an exact version; intra-workspace `path` dependencies are allowed only
//! inside `crates/`, at the exact uniform workspace version, along the acyclic
//! dependency directions listed in `docs/layout.md`. The packages of the lock
//! files from outside this repository are the `[[crate]]` entries of the
//! register, in both directions, and the directories of `data/` are the
//! `[[data]]` entries. When all of that holds, the step asks `cargo metadata`
//! for the packages themselves. Every manifest is that of a member, and every
//! external package of the lock file is there, comes from crates.io, and has
//! the license, the build script and the procedural macro that its entry says.
//!
//! It reports every problem as `<path>[:<line>]: <message>`.

use std::borrow::Cow;
use std::collections::btree_map::Entry as MapEntry;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

use serde::Deserialize;
use serde::de::DeserializeOwned;
use toml::Spanned;
use toml::de::{DeTable, DeValue};

use crate::check::{self, Facts, WORKSPACES};
use crate::problems::{Problems, line_of};
use crate::repo::{self, Entry, Tree, parent};

/// The register of third-party code and data.
const REGISTER: &str = "third-party.toml";
/// The repository layout document holding the allowed intra-workspace
/// dependency table.
const LAYOUT: &str = "docs/layout.md";
/// The heading in `docs/layout.md` whose table lists allowed intra-workspace
/// `path` dependencies inside `crates/`.
const ALLOWED_DEPS_HEADING: &str = "Allowed intra-workspace dependencies";
/// The only workspace where intra-workspace `path` dependencies are permitted.
const CRATES_WORKSPACE: &str = "crates";
/// The directory whose directories hold third-party data.
const DATA: &str = "data";
/// The source that a lock file names for a package from crates.io.
const CRATES_IO: &str = "registry+https://github.com/rust-lang/crates.io-index";

/// The license expressions that a package or a data file may have. Each of
/// them can be met with MIT, Apache-2.0, Unicode-3.0 or Zlib. Another
/// expression that these licenses meet may be added with the package that
/// needs it; a license that they do not meet needs a decision first.
const LICENSES: [&str; 8] = [
    "(MIT OR Apache-2.0) AND Unicode-3.0",
    "Apache-2.0",
    "Apache-2.0 OR MIT",
    "MIT",
    "MIT OR Apache-2.0",
    // An older way to write OR.
    "MIT/Apache-2.0",
    "Unlicense OR MIT",
    "Zlib",
];

/// The tables of a manifest that declare dependencies, with the spellings
/// that Cargo also reads.
const DEPENDENCY_TABLES: [&str; 5] = [
    "dependencies",
    "dev-dependencies",
    "dev_dependencies",
    "build-dependencies",
    "build_dependencies",
];

/// What a declaration may have besides its version.
const DECLARATION: [&str; 5] = [
    "version",
    "workspace",
    "default-features",
    "features",
    "optional",
];

/// The command that lists the packages of a workspace, before the path of its
/// manifest. With `--locked`, Cargo fails instead of changing the lock file.
/// The lock file holds the optional packages too, and `--all-features` lists
/// them.
const METADATA: [&str; 8] = [
    "metadata",
    "--all-features",
    "--color",
    "never",
    "--format-version",
    "1",
    "--locked",
    "--manifest-path",
];

/// The register.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Register {
    #[serde(default, rename = "crate")]
    crates: Vec<Package>,
    #[serde(default, rename = "library")]
    libraries: Vec<Library>,
    #[serde(default)]
    data: Vec<Data>,
}

/// A package from crates.io that a lock file may hold.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
struct Package {
    name: Spanned<String>,
    version: String,
    license: Spanned<String>,
    purpose: Spanned<String>,
    /// The packages of this repository that may declare it. Without any, it
    /// only comes in through other packages.
    #[serde(default)]
    used_by: Vec<Spanned<String>>,
    /// What its build script does.
    build_script: Option<Spanned<String>>,
    /// What it generates, for a procedural macro.
    proc_macro: Option<Spanned<String>>,
}

/// A library that is not a Rust package and not in this repository, but part
/// of a program that krino hands out.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
struct Library {
    name: Spanned<String>,
    version: Spanned<String>,
    license: Spanned<String>,
    source: Spanned<String>,
    linked_into: Spanned<String>,
    obligations: Spanned<String>,
}

/// A directory of third-party data files.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
struct Data {
    path: Spanned<String>,
    source: Spanned<String>,
    revision: Spanned<String>,
    license: Spanned<String>,
    license_file: Spanned<String>,
    purpose: Spanned<String>,
}

#[derive(Debug, Deserialize)]
struct Lock {
    #[serde(default)]
    package: Vec<Locked>,
}

#[derive(Debug, Deserialize)]
struct Locked {
    name: Spanned<String>,
    version: String,
    /// Absent for a package of this repository.
    source: Option<String>,
}

/// The part of the output of `cargo metadata` that the step reads.
#[derive(Debug, Deserialize)]
struct Metadata {
    packages: Vec<Found>,
    /// The identifiers of the packages of the workspace.
    workspace_members: Vec<String>,
    workspace_root: String,
}

#[derive(Debug, Deserialize)]
struct Found {
    id: String,
    manifest_path: String,
    name: String,
    version: String,
    source: Option<String>,
    license: Option<String>,
    links: Option<String>,
    targets: Vec<Target>,
}

#[derive(Debug, Deserialize)]
struct Target {
    kind: Vec<String>,
}

impl Found {
    fn has(&self, kind: &str) -> bool {
        self.targets
            .iter()
            .any(|target| target.kind.iter().any(|found| found == kind))
    }
}

/// Reads a tracked TOML file into `T`, or reports why that fails.
pub fn read<'t, T: DeserializeOwned>(
    tree: &'t Tree,
    path: &str,
    problems: &mut Problems,
) -> Option<(&'t str, T)> {
    let Some(text) = tree.text(path) else {
        problems.add(path, 0, "is missing or is not a UTF-8 file");
        return None;
    };
    match toml::from_str(text) {
        Ok(value) => Some((text, value)),
        Err(error) => {
            let line = error.span().map_or(0, |span| line_of(text, span.start));
            problems.add(path, line, error.message());
            None
        }
    }
}

/// Whether `version` is `=` and three numbers, with an optional pre-release
/// and build suffix.
fn is_exact(version: &str) -> bool {
    let Some(version) = version.strip_prefix('=') else {
        return false;
    };
    let core = version.split(['-', '+']).next().unwrap_or_default();
    let numbers: Vec<&str> = core.split('.').collect();
    numbers.len() == 3
        && numbers
            .iter()
            .all(|number| !number.is_empty() && number.bytes().all(|byte| byte.is_ascii_digit()))
}

/// The workspace of the check that holds the tracked file `path`.
fn workspace_of(path: &str) -> Option<&'static str> {
    WORKSPACES.into_iter().find(|dir| {
        path.strip_prefix(dir)
            .is_some_and(|rest| rest.starts_with('/'))
    })
}

/// The last part of a path.
fn file_name(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

/// The register with its text, for the lines of its problems.
struct Listed<'t> {
    text: &'t str,
    register: Register,
}

impl Listed<'_> {
    fn report<T>(&self, at: &Spanned<T>, message: impl Into<String>, problems: &mut Problems) {
        problems.add(REGISTER, line_of(self.text, at.span().start), message);
    }

    /// Reports every one of `fields` of the entry `name` that is blank.
    fn filled<'s>(
        &self,
        name: &str,
        fields: impl IntoIterator<Item = &'s Spanned<String>>,
        problems: &mut Problems,
    ) {
        for field in fields {
            if field.get_ref().trim().is_empty() {
                self.report(field, format!("{name}: must not be empty"), problems);
            }
        }
    }

    fn license(&self, name: &str, license: &Spanned<String>, problems: &mut Problems) {
        let text = license.get_ref();
        if !LICENSES.contains(&text.as_str()) {
            let message =
                format!("{name}: the license {text:?} is not one of those in xtask/src/deps.rs");
            self.report(license, message, problems);
        }
    }

    fn package(&self, name: &str, version: &str) -> Option<&Package> {
        self.register
            .crates
            .iter()
            .find(|entry| entry.name.get_ref() == name && entry.version == version)
    }

    /// The entries by themselves.
    fn check(&self, problems: &mut Problems) {
        let mut seen = BTreeSet::new();
        for entry in &self.register.crates {
            let name = entry.name.get_ref();
            if !seen.insert((name, &entry.version)) {
                let message = format!("{name} {} is here twice", entry.version);
                self.report(&entry.name, message, problems);
            }
            self.license(name, &entry.license, problems);
            let texts = [Some(&entry.purpose)]
                .into_iter()
                .chain([entry.build_script.as_ref(), entry.proc_macro.as_ref()])
                .flatten();
            self.filled(name, texts, problems);
        }
        for entry in &self.register.libraries {
            let name = entry.name.get_ref();
            let texts = [
                &entry.name,
                &entry.version,
                &entry.license,
                &entry.source,
                &entry.linked_into,
                &entry.obligations,
            ];
            self.filled(name, texts, problems);
        }
    }

    /// The `[[data]]` entries against the directories of `data/`.
    fn check_data(&self, tree: &Tree, problems: &mut Problems) {
        let mut listed = BTreeSet::new();
        for entry in &self.register.data {
            let path = entry.path.get_ref().as_str();
            let name = path.strip_prefix("data/").unwrap_or_default();
            if name.is_empty() || name.contains('/') {
                let message = format!("{path}: must be a directory directly in {DATA}/");
                self.report(&entry.path, message, problems);
                continue;
            }
            if !listed.insert(path) {
                self.report(&entry.path, format!("{path} is here twice"), problems);
            }
            if !tree.exists(path) {
                self.report(&entry.path, format!("{path} has no tracked file"), problems);
            }
            self.license(path, &entry.license, problems);
            let texts = [&entry.revision, &entry.purpose];
            self.filled(path, texts, problems);
            if !entry.source.get_ref().starts_with("https://") {
                let message = format!("{path}: the source must be an https address");
                self.report(&entry.source, message, problems);
            }
            let file = entry.license_file.get_ref();
            let inside = file
                .strip_prefix(path)
                .is_some_and(|rest| rest.starts_with('/'));
            if !inside || !tree.text(file).is_some_and(|text| !text.trim().is_empty()) {
                let message =
                    format!("{path}: the license text {file} is not a tracked file inside it");
                self.report(&entry.license_file, message, problems);
            }
        }
        for (path, _) in tree.entries() {
            let Some(rest) = path.strip_prefix("data/") else {
                continue;
            };
            match rest.split_once('/') {
                None => problems.add(path, 0, format!("must be in a directory of {DATA}/")),
                Some((name, _)) => {
                    let directory = format!("{DATA}/{name}");
                    if !listed.contains(directory.as_str()) {
                        let message = format!("{directory} has no [[data]] entry in {REGISTER}");
                        problems.add(path, 0, message);
                    }
                }
            }
        }
    }
}

/// A dependency that a manifest declares.
struct Declared {
    name: String,
    line: usize,
    /// The version, when it is exact (without the leading `=`).
    version: Option<String>,
    has_path: bool,
    /// The declared `path` value, when present and a string.
    path: Option<String>,
    /// Whether the root of the workspace gives the declaration.
    inherited: bool,
}

/// A Cargo manifest and the problems of what it declares.
struct Manifest<'t> {
    path: &'t str,
    text: &'t str,
    in_crates: bool,
    has_package: bool,
    package_table_line: usize,
    /// The name of its package and its line, if it has one.
    package: Option<(String, usize)>,
    /// The `[package].version` string and its line, if it has one.
    package_version: Option<(String, usize)>,
    has_package_version_key: bool,
    package_version_key_line: usize,
    /// What the package itself uses.
    declared: Vec<Declared>,
    /// What it offers to the members of its workspace.
    offered: Vec<Declared>,
}

impl<'t> Manifest<'t> {
    fn package_name(&self) -> Option<&str> {
        self.package.as_ref().map(|(name, _)| name.as_str())
    }

    fn read(path: &'t str, text: &'t str, problems: &mut Problems) -> Option<Manifest<'t>> {
        let table = match DeTable::parse(text) {
            Ok(table) => table.into_inner(),
            Err(error) => {
                let line = error.span().map_or(0, |span| line_of(text, span.start));
                problems.add(path, line, error.message());
                return None;
            }
        };
        let in_crates = workspace_of(path) == Some(CRATES_WORKSPACE);
        let package_entry = table.get_key_value("package");
        let package_table = package_entry.and_then(|(_, val)| val.get_ref().as_table());
        let has_package = package_table.is_some();
        let package_table_line =
            package_entry.map_or(0, |(key, _)| line_of(text, key.span().start));
        let package = package_table
            .and_then(|pkg| pkg.get("name"))
            .and_then(|name| {
                name.get_ref()
                    .as_str()
                    .map(|s| (s.to_string(), line_of(text, name.span().start)))
            });
        let version_entry = package_table.and_then(|pkg| pkg.get_key_value("version"));
        let has_package_version_key = version_entry.is_some();
        let package_version_key_line =
            version_entry.map_or(0, |(key, _)| line_of(text, key.span().start));
        let package_version = version_entry.and_then(|(_, val)| {
            val.get_ref()
                .as_str()
                .map(|s| (s.to_string(), line_of(text, val.span().start)))
        });
        let mut manifest = Manifest {
            path,
            text,
            in_crates,
            has_package,
            package_table_line,
            package,
            package_version,
            has_package_version_key,
            package_version_key_line,
            declared: Vec::new(),
            offered: Vec::new(),
        };
        for key in ["patch", "replace"] {
            if let Some((key, _)) = table.get_key_value(key) {
                let message = format!(
                    "[{}] would take a package from another place than crates.io",
                    key.get_ref()
                );
                manifest.report(key, message, problems);
            }
        }
        manifest.dependencies(&table, true, problems);
        if let Some(workspace) = table_in(&table, "workspace") {
            manifest.dependencies(workspace, false, problems);
        }
        for (_, target) in table_in(&table, "target").into_iter().flatten() {
            if let Some(target) = target.get_ref().as_table() {
                manifest.dependencies(target, true, problems);
            }
        }
        Some(manifest)
    }

    fn line(&self, key: &Spanned<Cow<str>>) -> usize {
        line_of(self.text, key.span().start)
    }

    fn report(&self, key: &Spanned<Cow<str>>, message: impl Into<String>, problems: &mut Problems) {
        problems.add(self.path, self.line(key), message);
    }

    /// The dependency tables of `table`. The package itself uses what they
    /// declare if `own`; the root of a workspace only offers it to its
    /// members.
    fn dependencies(&mut self, table: &DeTable, own: bool, problems: &mut Problems) {
        for kind in DEPENDENCY_TABLES {
            for (key, value) in table_in(table, kind).into_iter().flatten() {
                let value = value.get_ref();
                self.declaration(key, value, problems);
                let exact = version_of(value).filter(|version| is_exact(version));
                let entry = value.as_table();
                let path = entry
                    .and_then(|entry| entry.get("path"))
                    .and_then(|path| path.get_ref().as_str())
                    .map(str::to_string);
                let declared = Declared {
                    name: key.get_ref().to_string(),
                    line: self.line(key),
                    version: exact.map(|version| version[1..].to_string()),
                    has_path: entry.is_some_and(|entry| entry.contains_key("path")),
                    path,
                    inherited: inherits(value),
                };
                if own {
                    self.declared.push(declared);
                } else {
                    self.offered.push(declared);
                }
            }
        }
    }

    /// One declaration: an exact version from crates.io, an intra-workspace
    /// `path` dependency inside `crates/` with an exact version, or a
    /// declaration inherited from the root of the workspace.
    fn declaration(&self, key: &Spanned<Cow<str>>, value: &DeValue, problems: &mut Problems) {
        let name = key.get_ref();
        let field = |field: &str| value.as_table().and_then(|entry| entry.get(field));
        let has_path = field("path").is_some();
        for (entry, entry_val) in value.as_table().into_iter().flatten() {
            let message = match entry.get_ref().as_ref() {
                "workspace" if self.in_crates && has_path => {
                    format!("{name}: may not combine `path` and `workspace`")
                }
                known if DECLARATION.contains(&known) => continue,
                "path" if self.in_crates => {
                    if entry_val.get_ref().as_str().is_none() {
                        format!("{name}: `path` must be a string")
                    } else {
                        continue;
                    }
                }
                "path" => {
                    format!("{name}: is a path dependency; a dependency comes from crates.io only")
                }
                "git" => {
                    format!("{name}: is a Git dependency; a dependency comes from crates.io only")
                }
                other => format!("{name}: may not have `{other}`"),
            };
            self.report(entry, message, problems);
        }
        if inherits(value) || (!self.in_crates && has_path) {
            return;
        }
        let version = version_of(value);
        if !version.is_some_and(is_exact) {
            let message = format!(
                "{name}: the version must be exact, \"=x.y.z\", not {}",
                version.map_or("missing".to_string(), |version| format!("{version:?}"))
            );
            self.report(key, message, problems);
        }
    }
}

/// Whether a declaration takes that of the root of the workspace.
fn inherits(value: &DeValue) -> bool {
    let field = || value.as_table()?.get("workspace")?.get_ref().as_bool();
    field() == Some(true)
}

/// The version that a declaration asks for.
fn version_of<'t>(value: &'t DeValue) -> Option<&'t str> {
    let field = || value.as_table()?.get("version")?.get_ref().as_str();
    value.as_str().or_else(field)
}

fn table_in<'t, 'i>(table: &'t DeTable<'i>, key: &str) -> Option<&'t DeTable<'i>> {
    table.get(key)?.get_ref().as_table()
}

/// A Cargo configuration: with any table but `[alias]`, it could replace the
/// source of a package.
fn check_configuration(path: &str, text: &str, problems: &mut Problems) {
    match DeTable::parse(text) {
        Ok(table) => {
            for key in table.get_ref().keys() {
                if key.get_ref() != "alias" {
                    let line = line_of(text, key.span().start);
                    let message = format!("may have only [alias], not `{}`", key.get_ref());
                    problems.add(path, line, message);
                }
            }
        }
        Err(error) => {
            let line = error.span().map_or(0, |span| line_of(text, span.start));
            problems.add(path, line, error.message());
        }
    }
}

/// The lock file of the workspace `dir` against the register. Returns the
/// packages from outside this repository that it holds.
fn check_lock(
    tree: &Tree,
    dir: &str,
    names: &BTreeSet<&str>,
    listed: &Listed,
    problems: &mut Problems,
) -> BTreeSet<(String, String)> {
    let path = format!("{dir}/Cargo.lock");
    let mut held = BTreeSet::new();
    let Some((text, lock)) = read::<Lock>(tree, &path, problems) else {
        return held;
    };
    for package in lock.package {
        let line = line_of(text, package.name.span().start);
        let (name, version) = (package.name.into_inner(), package.version);
        match package.source.as_deref() {
            None if names.contains(name.as_str()) => continue,
            None => problems.add(&path, line, format!("{name} comes from a path")),
            Some(CRATES_IO) => {}
            Some(source) => {
                let message = format!("{name} comes from {source}, not from crates.io");
                problems.add(&path, line, message);
            }
        }
        if listed.package(&name, &version).is_none() {
            let message = format!("{name} {version} is not in {REGISTER}");
            problems.add(&path, line, message);
        }
        held.insert((name, version));
    }
    held
}

/// Reports a part of `path` that has the name of something this step looks
/// for, in other letters. A file system that does not tell the two apart gives
/// Cargo the file under both names.
fn check_spelling(path: &str, problems: &mut Problems) {
    let first = path.split('/').next().map(|part| (part, DATA));
    let named = path
        .split('/')
        .flat_map(|part| ["Cargo.toml", "Cargo.lock", ".cargo"].map(|name| (part, name)));
    for (part, name) in named.chain(first) {
        if part != name && part.eq_ignore_ascii_case(name) {
            problems.add(path, 0, format!("{part} must be written {name}"));
        }
    }
}

/// What the tracked files of a workspace hold.
struct Workspace {
    dir: &'static str,
    /// The paths of its manifests.
    manifests: Vec<String>,
    /// The packages in its lock file that come from outside this repository.
    held: BTreeSet<(String, String)>,
}

/// Parses an ATX Markdown heading line into `(level, title)`.
fn markdown_heading(line: &str) -> Option<(usize, &str)> {
    let indent = line.len() - line.trim_start_matches(' ').len();
    if indent > 3 {
        return None;
    }
    let body = &line[indent..];
    let level = body.chars().take_while(|c| *c == '#').count();
    if !(1..=6).contains(&level) {
        return None;
    }
    let rest = &body[level..];
    if !rest.is_empty() && !rest.starts_with([' ', '\t']) {
        return None;
    }
    let rest = rest.trim();
    let without_closing = rest.trim_end_matches('#');
    let title = if without_closing.is_empty() || without_closing.ends_with([' ', '\t']) {
        without_closing.trim_end()
    } else {
        rest
    };
    Some((level, title))
}

fn split_table_row(line: &str) -> Option<Vec<&str>> {
    let trimmed = line.trim();
    let inner = trimmed.strip_prefix('|')?.strip_suffix('|')?;
    Some(inner.split('|').map(str::trim).collect())
}

fn is_separator_cell(cell: &str) -> bool {
    let core = cell.strip_prefix(':').unwrap_or(cell);
    let core = core.strip_suffix(':').unwrap_or(core);
    !core.is_empty() && core.bytes().all(|byte| byte == b'-')
}

fn parse_backtick_package(cell: &str) -> Option<&str> {
    let name = cell.strip_prefix('`')?.strip_suffix('`')?;
    let valid = !name.is_empty()
        && name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'_');
    valid.then_some(name)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum VisitMark {
    Visiting,
    Visited,
}

fn detect_cycles<'a>(
    node: &'a str,
    rows: &'a BTreeMap<String, (usize, BTreeSet<String>)>,
    marks: &mut BTreeMap<&'a str, VisitMark>,
    stack: &mut Vec<&'a str>,
    problems: &mut Problems,
) {
    marks.insert(node, VisitMark::Visiting);
    stack.push(node);
    if let Some((line_no, deps)) = rows.get(node) {
        for next in deps {
            let next = next.as_str();
            match marks.get(next).copied() {
                Some(VisitMark::Visiting) => {
                    if let Some(start) = stack.iter().position(|&item| item == next) {
                        let mut cycle: Vec<&str> = stack[start..].to_vec();
                        cycle.push(next);
                        problems.add(
                            LAYOUT,
                            *line_no,
                            format!(
                                "allowed intra-workspace dependencies contain a cycle: {}",
                                cycle.join(" -> ")
                            ),
                        );
                    }
                }
                Some(VisitMark::Visited) => {}
                None => detect_cycles(next, rows, marks, stack, problems),
            }
        }
    }
    stack.pop();
    marks.insert(node, VisitMark::Visited);
}

/// Advances HTML comment state across a non-code Markdown line.
/// Returns `(had_comment, outside_comment)`.
fn strip_html_comments(line: &str, in_comment: &mut bool) -> (bool, String) {
    let (mut had, mut out, mut rest) = (*in_comment, String::new(), line);
    while !rest.is_empty() {
        if *in_comment {
            had = true;
            if let Some(end) = rest.find("-->") {
                *in_comment = false;
                rest = &rest[end + 3..];
            } else {
                break;
            }
        } else if let Some(start) = rest.find("<!--") {
            had = true;
            out.push_str(&rest[..start]);
            *in_comment = true;
            rest = &rest[start + 4..];
        } else {
            out.push_str(rest);
            break;
        }
    }
    (had, out)
}

/// Parses and validates the `## Allowed intra-workspace dependencies` table
/// from `docs/layout.md`.
fn parse_allowed_intra_deps(
    tree: &Tree,
    problems: &mut Problems,
) -> Option<BTreeMap<String, BTreeSet<String>>> {
    let Some(text) = tree.text(LAYOUT) else {
        problems.add(LAYOUT, 0, "is missing or is not a UTF-8 file");
        return None;
    };

    let mut add = |line, msg: String| problems.add(LAYOUT, line, msg);
    let mut in_html_comment = false;
    let mut section_line: Option<usize> = None;
    let mut in_section = false;
    let mut table_started = false;
    let mut table_finished = false;
    let mut table_lines: Vec<(usize, String)> = Vec::new();
    let comment_err =
        "HTML comments are not permitted in the allowed intra-workspace dependencies section";

    for (index, md_line) in crate::docs::lines(text).into_iter().enumerate() {
        let line_no = index + 1;
        if md_line.code {
            if in_section && table_started {
                table_finished = true;
            }
            continue;
        }
        let line = md_line.text;
        let was_in_comment = in_html_comment;
        let (had_comment, outside) = strip_html_comments(line, &mut in_html_comment);
        if had_comment
            && !in_section
            && line.contains(ALLOWED_DEPS_HEADING)
            && !outside.contains(ALLOWED_DEPS_HEADING)
        {
            add(
                line_no,
                format!("HTML comment may not hide `## {ALLOWED_DEPS_HEADING}`"),
            );
            continue;
        }
        if let Some((level, title)) = markdown_heading(&outside) {
            if level == 2 && title == ALLOWED_DEPS_HEADING {
                if section_line.is_some() {
                    add(
                        line_no,
                        format!("duplicate `## {ALLOWED_DEPS_HEADING}` section"),
                    );
                    in_section = false;
                } else {
                    section_line = Some(line_no);
                    in_section = true;
                    if had_comment {
                        add(line_no, comment_err.to_string());
                    }
                }
                continue;
            }
            if in_section && level <= 2 {
                in_section = false;
            }
        }
        if !in_section {
            continue;
        }
        if had_comment {
            if !was_in_comment || line.contains("<!--") {
                add(line_no, comment_err.to_string());
            }
            if table_started {
                table_finished = true;
            }
            continue;
        }
        let out_indent = outside.len() - outside.trim_start_matches(' ').len();
        let trimmed = outside.trim();
        if trimmed.starts_with('|') {
            if outside.starts_with('\t') || out_indent >= 4 {
                add(
                    line_no,
                    "indented table row in allowed intra-workspace dependencies section"
                        .to_string(),
                );
                if table_started {
                    table_finished = true;
                }
            } else if table_finished {
                add(
                    line_no,
                    "unexpected extra table in allowed intra-workspace dependencies section"
                        .to_string(),
                );
            } else {
                table_started = true;
                table_lines.push((line_no, trimmed.to_string()));
            }
        } else if table_started {
            table_finished = true;
        }
    }

    let Some(section_line) = section_line else {
        add(
            0,
            format!("is missing the `## {ALLOWED_DEPS_HEADING}` section"),
        );
        return None;
    };
    if table_lines.len() < 3 {
        add(
            section_line,
            "the allowed intra-workspace dependencies table is missing or empty".to_string(),
        );
        return None;
    }
    let (header_line, ref header_text) = table_lines[0];
    if split_table_row(header_text).as_deref()
        != Some(&["Package", "Allowed path dependencies"][..])
    {
        add(
            header_line,
            "table header must be `| Package | Allowed path dependencies |`".to_string(),
        );
        return None;
    }
    let (sep_line, ref sep_text) = table_lines[1];
    if !split_table_row(sep_text)
        .is_some_and(|cells| cells.len() == 2 && cells.iter().all(|cell| is_separator_cell(cell)))
    {
        add(sep_line, "table separator row is malformed".to_string());
        return None;
    }

    let mut rows: BTreeMap<String, (usize, BTreeSet<String>)> = BTreeMap::new();
    for (line_no, row) in &table_lines[2..] {
        let line_no = *line_no;
        let Some(cells) = split_table_row(row) else {
            add(line_no, "table row is malformed".to_string());
            continue;
        };
        if cells.len() != 2 {
            add(line_no, "table row must have two columns".to_string());
            continue;
        }
        let Some(pkg) = parse_backtick_package(cells[0]) else {
            add(
                line_no,
                format!(
                    "package cell {:?} must be a backtick-quoted package name",
                    cells[0]
                ),
            );
            continue;
        };
        let mut allowed_deps = BTreeSet::new();
        if cells[1] != "none" {
            for part in cells[1].split(',').map(str::trim) {
                let Some(dep) = parse_backtick_package(part) else {
                    add(
                        line_no,
                        format!(
                            "{pkg}: allowed dependency {part:?} must be `none` or backtick-quoted package names"
                        ),
                    );
                    continue;
                };
                if dep == pkg {
                    add(
                        line_no,
                        format!("{pkg}: may not list itself as an allowed path dependency"),
                    );
                } else if !allowed_deps.insert(dep.to_string()) {
                    add(line_no, format!("{pkg}: lists {dep} more than once"));
                }
            }
        }
        match rows.entry(pkg.to_string()) {
            MapEntry::Occupied(_) => add(
                line_no,
                format!("{pkg}: appears more than once in the allowed dependencies table"),
            ),
            MapEntry::Vacant(vacant) => {
                vacant.insert((line_no, allowed_deps));
            }
        }
    }

    let mut marks = BTreeMap::new();
    let mut stack = Vec::new();
    for node in rows.keys() {
        if !marks.contains_key(node.as_str()) {
            detect_cycles(node.as_str(), &rows, &mut marks, &mut stack, problems);
        }
    }

    Some(
        rows.into_iter()
            .map(|(pkg, (_, deps))| (pkg, deps))
            .collect(),
    )
}

/// Refuses duplicate `[package].name` values within or across workspaces.
fn check_duplicate_packages(manifests: &[Manifest], problems: &mut Problems) {
    let mut seen: BTreeMap<&str, &str> = BTreeMap::new();
    for manifest in manifests {
        if let Some((name, line)) = &manifest.package {
            match seen.entry(name.as_str()) {
                MapEntry::Occupied(occupied) => {
                    let first = *occupied.get();
                    problems.add(
                        manifest.path,
                        *line,
                        format!(
                            "{name}: duplicate local package name; already declared in {first}"
                        ),
                    );
                }
                MapEntry::Vacant(vacant) => {
                    vacant.insert(manifest.path);
                }
            }
        }
    }
}

/// Resolves and validates a `path` dependency declared in a `crates/` manifest.
/// Returns `true` when the path targets a tracked `crates/` package whose
/// `[package].name` matches `decl.name`.
fn validate_path_target(
    tree: &Tree,
    manifest: &Manifest,
    decl: &Declared,
    rel: &str,
    manifests_by_path: &BTreeMap<&str, &Manifest>,
    problems: &mut Problems,
) -> bool {
    let mut err = |msg: String| {
        problems.add(manifest.path, decl.line, format!("{}: {msg}", decl.name));
        false
    };
    if rel.is_empty() || rel.contains('\\') {
        return err(format!(
            "path {rel:?} must be a relative path inside {CRATES_WORKSPACE}/"
        ));
    }
    let Some(resolved_dir) = repo::join(parent(manifest.path), rel) else {
        return err(format!("path {rel:?} leaves the repository or is absolute"));
    };
    if !resolved_dir.starts_with(&format!("{CRATES_WORKSPACE}/")) {
        return err(format!(
            "path {rel:?} resolves to {resolved_dir:?}, outside {CRATES_WORKSPACE}/"
        ));
    }
    let target_manifest_path = format!("{resolved_dir}/Cargo.toml");
    if !tree.exists(&target_manifest_path) {
        return err(format!(
            "path {rel:?} has no tracked manifest at {target_manifest_path}"
        ));
    }
    let Some(target) = manifests_by_path.get(target_manifest_path.as_str()) else {
        return false;
    };
    let Some(target_name) = target.package_name() else {
        return err(format!(
            "target manifest {target_manifest_path} has no [package].name"
        ));
    };
    if target_name != decl.name {
        return err(format!(
            "path {rel:?} points to package {target_name:?}, not {:?}",
            decl.name
        ));
    }
    if let (Some(req_ver), Some((target_ver, _))) =
        (decl.version.as_deref(), target.package_version.as_ref())
        && req_ver != target_ver
    {
        let _ = err(format!(
            "path dependency version {req_ver:?} does not match {target_name} version {target_ver:?}"
        ));
    }
    true
}

/// Checks the uniform `[package].version` rule in `crates/` and enforces
/// intra-workspace `path` dependency target, version, acyclicity, and direction
/// rules across direct and workspace-inherited declarations.
fn check_crates_workspace(
    tree: &Tree,
    manifests: &[Manifest],
    allowed: Option<&BTreeMap<String, BTreeSet<String>>>,
    problems: &mut Problems,
) {
    let manifests_by_path: BTreeMap<&str, &Manifest> = manifests
        .iter()
        .map(|manifest| (manifest.path, manifest))
        .collect();

    let mut expected_version: Option<(&str, &str)> = None;
    for manifest in manifests.iter().filter(|m| m.in_crates && m.has_package) {
        let pkg_label = manifest.package_name().unwrap_or(manifest.path);
        match &manifest.package_version {
            Some((version, line)) if is_exact(&format!("={version}")) => {
                if let Some((first_pkg, first_ver)) = expected_version {
                    if version != first_ver {
                        problems.add(
                            manifest.path,
                            *line,
                            format!(
                                "{pkg_label}: package version {version:?} must match {first_pkg} version {first_ver:?}; all packages in {CRATES_WORKSPACE}/ must share one version"
                            ),
                        );
                    }
                } else {
                    expected_version = Some((pkg_label, version.as_str()));
                }
            }
            Some((version, line)) => {
                problems.add(
                    manifest.path,
                    *line,
                    format!("{pkg_label}: [package].version must be x.y.z, not {version:?}"),
                );
            }
            None => {
                let line = if manifest.has_package_version_key {
                    manifest.package_version_key_line
                } else {
                    manifest.package_table_line
                };
                problems.add(
                    manifest.path,
                    line,
                    format!(
                        "{pkg_label}: must declare an explicit string [package].version (x.y.z or x.y.z-...; `version.workspace = true` is not supported)"
                    ),
                );
            }
        }
    }

    let mut valid_offered_paths: BTreeSet<&str> = BTreeSet::new();
    for manifest in manifests.iter().filter(|m| m.in_crates) {
        for decl in &manifest.offered {
            if let Some(rel) = decl.path.as_deref()
                && validate_path_target(tree, manifest, decl, rel, &manifests_by_path, problems)
            {
                valid_offered_paths.insert(decl.name.as_str());
            }
        }
    }

    let crates_root = format!("{CRATES_WORKSPACE}/Cargo.toml");
    let root_offered: Vec<&Declared> = manifests
        .iter()
        .filter(|m| m.path == crates_root)
        .flat_map(|m| &m.offered)
        .collect();

    for manifest in manifests.iter().filter(|m| m.in_crates) {
        let from_pkg = manifest.package_name().unwrap_or_default();
        for decl in &manifest.declared {
            let target_ok = if decl.inherited {
                let Some(offered) = root_offered.iter().find(|o| o.name == decl.name) else {
                    continue;
                };
                if !offered.has_path {
                    continue;
                }
                valid_offered_paths.contains(offered.name.as_str())
            } else if let Some(rel) = decl.path.as_deref() {
                validate_path_target(tree, manifest, decl, rel, &manifests_by_path, problems)
            } else {
                continue;
            };
            if !target_ok {
                continue;
            }
            if from_pkg == decl.name {
                problems.add(
                    manifest.path,
                    decl.line,
                    format!("{}: package {from_pkg} may not depend on itself", decl.name),
                );
                continue;
            }
            if let Some(allowed_map) = allowed {
                match allowed_map.get(from_pkg) {
                    None => {
                        problems.add(
                            manifest.path,
                            decl.line,
                            format!(
                                "{}: package {from_pkg} is not listed in {LAYOUT} allowed intra-workspace dependencies",
                                decl.name
                            ),
                        );
                    }
                    Some(targets) if !targets.contains(decl.name.as_str()) => {
                        problems.add(
                            manifest.path,
                            decl.line,
                            format!(
                                "{}: {from_pkg} is not allowed to depend on {} by {LAYOUT}",
                                decl.name, decl.name
                            ),
                        );
                    }
                    Some(_) => {}
                }
            }
        }
    }
}

/// Checks what the tracked files say.
fn check_files(
    tree: &Tree,
    listed: &Listed,
    facts: &mut Facts,
    problems: &mut Problems,
) -> Vec<Workspace> {
    listed.check(problems);
    listed.check_data(tree, problems);
    let allowed = parse_allowed_intra_deps(tree, problems);
    let mut manifests = Vec::new();
    for (path, entry) in tree.entries() {
        match entry {
            Entry::Submodule => {
                problems.add(path, 0, "is a submodule; this repository has none");
            }
            // Cargo would follow it to a file that this step takes for
            // another one.
            Entry::Symlink => {
                problems.add(path, 0, "is a symbolic link; this repository has none");
            }
            Entry::File(_) => {}
        }
        check_spelling(path, problems);
        let name = file_name(path);
        if name == "Cargo.toml" || name == "Cargo.lock" {
            let root = workspace_of(path)
                .is_some_and(|dir| name == "Cargo.toml" || path == format!("{dir}/Cargo.lock"));
            if !root {
                let message = "is not in a workspace that `cargo xtask check` covers";
                problems.add(path, 0, message);
            }
        }
        let text = tree.text(path);
        if name == "Cargo.toml" {
            match text {
                Some(text) => manifests.extend(Manifest::read(path, text, problems)),
                None => problems.add(path, 0, "is not a UTF-8 file"),
            }
        }
        if parent(path).split('/').any(|part| part == ".cargo") {
            match text {
                Some(text) => check_configuration(path, text, problems),
                None => problems.add(path, 0, "is not a UTF-8 file"),
            }
        }
    }
    check_duplicate_packages(&manifests, problems);
    check_crates_workspace(tree, &manifests, allowed.as_ref(), problems);
    let mut workspaces = Vec::new();
    for dir in WORKSPACES {
        let own = || {
            manifests
                .iter()
                .filter(move |manifest| workspace_of(manifest.path) == Some(dir))
        };
        let names = own().filter_map(Manifest::package_name).collect();
        let held = check_lock(tree, dir, &names, listed, problems);
        println!("deps: {dir}: {} packages from crates.io", held.len());
        facts.push((format!("{dir}_packages"), held.len().to_string()));
        workspaces.push(Workspace {
            dir,
            manifests: own().map(|manifest| manifest.path.to_string()).collect(),
            held,
        });
    }
    for entry in &listed.register.crates {
        let name = entry.name.get_ref();
        let package = (name.clone(), entry.version.clone());
        if !workspaces
            .iter()
            .any(|workspace| workspace.held.contains(&package))
        {
            let message = format!("{name} {} is in no lock file", entry.version);
            listed.report(&entry.name, message, problems);
        }
    }
    check_users(&manifests, listed, problems);
    let data = listed.register.data.len();
    facts.push(("data_directories".to_string(), data.to_string()));
    workspaces
}

/// A dependency that a package uses.
struct Use<'a> {
    manifest: &'a str,
    line: usize,
    package: &'a str,
    name: &'a str,
    /// Without one, the version is a problem already.
    version: Option<&'a str>,
    /// A dependency with a path is a problem already too.
    has_path: bool,
}

impl Use<'_> {
    /// Whether `entry` is for this dependency. The version in a lock file can
    /// have a `+` and more after it, which Cargo ignores in a manifest.
    fn is_of(&self, entry: &Package) -> bool {
        let release = |version: &str| version.split('+').next().map(str::to_string);
        entry.name.get_ref() == self.name
            && self
                .version
                .is_none_or(|version| release(version) == release(&entry.version))
    }
}

/// What the packages of this repository use. The version of a dependency that
/// a member inherits is that of the root of its workspace.
fn uses<'a>(manifests: &'a [Manifest]) -> Vec<Use<'a>> {
    let mut uses = Vec::new();
    for manifest in manifests {
        let root = workspace_of(manifest.path).map(|dir| format!("{dir}/Cargo.toml"));
        let offered: Vec<&Declared> = manifests
            .iter()
            .filter(|other| root.as_deref() == Some(other.path))
            .flat_map(|root| &root.offered)
            .collect();
        for used in &manifest.declared {
            let source = match used.inherited {
                true => offered.iter().find(|offered| offered.name == used.name),
                false => Some(&used),
            };
            uses.push(Use {
                manifest: manifest.path,
                line: used.line,
                package: manifest.package_name().unwrap_or_default(),
                name: &used.name,
                version: source.and_then(|source| source.version.as_deref()),
                has_path: used.has_path || source.is_some_and(|source| source.has_path),
            });
        }
    }
    uses
}

/// The dependencies that each package declares against the `used-by` of the
/// entries, in both directions.
fn check_users(manifests: &[Manifest], listed: &Listed, problems: &mut Problems) {
    let uses = uses(manifests);
    for entry in &listed.register.crates {
        for user in &entry.used_by {
            let declares = uses
                .iter()
                .any(|used| used.package == user.get_ref() && used.is_of(entry));
            if !declares {
                let (name, version) = (entry.name.get_ref(), &entry.version);
                let message = format!(
                    "{name}: {} does not declare version {version}",
                    user.get_ref()
                );
                listed.report(user, message, problems);
            }
        }
    }
    for used in uses.iter().filter(|used| !used.has_path) {
        let allowed = listed.register.crates.iter().any(|entry| {
            used.is_of(entry) && entry.used_by.iter().any(|by| by.get_ref() == used.package)
        });
        if !allowed {
            let (name, package) = (used.name, used.package);
            let version = used
                .version
                .map(|version| format!(" for version {version}"))
                .unwrap_or_default();
            let message =
                format!("{name}: no entry of {REGISTER}{version} names {package} in its `used-by`");
            problems.add(used.manifest, used.line, message);
        }
    }
}

/// The packages themselves against the files and the register.
fn check_packages(
    workspace: &Workspace,
    metadata: &Metadata,
    listed: &Listed,
    problems: &mut Problems,
) {
    let dir = workspace.dir;
    let root = format!("{dir}/Cargo.toml");
    let mut members = BTreeSet::from([root.clone()]);
    let mut missing = workspace.held.clone();
    for package in &metadata.packages {
        let (name, version) = (&package.name, &package.version);
        if metadata.workspace_members.contains(&package.id) {
            let path = package.manifest_path.strip_prefix(&metadata.workspace_root);
            members.extend(path.map(|path| format!("{dir}{path}")));
            continue;
        }
        // The configuration of the computer can replace a package without a
        // trace in the lock file.
        if package.source.as_deref() != Some(CRATES_IO) {
            let source = package.source.as_deref().unwrap_or("a path");
            let message = format!("{name} {version} comes from {source}, not from crates.io");
            problems.add(&root, 0, message);
        }
        missing.remove(&(name.clone(), version.clone()));
        let Some(entry) = listed.package(name, version) else {
            problems.add(REGISTER, 0, format!("{name} {version} is not here"));
            continue;
        };
        let license = package.license.as_deref().unwrap_or("nothing");
        if license != entry.license.get_ref() {
            let message = format!("{name}: the package declares {license:?} as its license");
            listed.report(&entry.license, message, problems);
        }
        let marks = [
            (
                "build-script",
                "a build script",
                "custom-build",
                &entry.build_script,
            ),
            (
                "proc-macro",
                "a procedural macro",
                "proc-macro",
                &entry.proc_macro,
            ),
        ];
        for (field, what, kind, text) in marks {
            match text {
                None if package.has(kind) => {
                    let message = format!(
                        "{name}: runs {what} during a build; say in `{field}` what it does"
                    );
                    listed.report(&entry.name, message, problems);
                }
                Some(text) if !package.has(kind) => {
                    listed.report(text, format!("{name}: does not have {what}"), problems);
                }
                _ => {}
            }
        }
        if let Some(library) = &package.links {
            let message = format!(
                "{name}: declares `links = {library:?}`, as a package does for a native library"
            );
            listed.report(&entry.name, message, problems);
        }
    }
    for path in &workspace.manifests {
        if !members.contains(path) {
            let message = format!("is not a member of the workspace {root}");
            problems.add(path, 0, message);
        }
    }
    for (name, version) in missing {
        let message = format!("cargo metadata does not list {name} {version}");
        problems.add(&format!("{dir}/Cargo.lock"), 0, message);
    }
}

/// Runs `cargo metadata` on the workspace `dir`. Cargo downloads the packages
/// that are missing.
fn metadata(root: &Path, dir: &str) -> Result<Metadata, String> {
    let manifest = format!("{dir}/Cargo.toml");
    let output = Command::new(check::cargo())
        .args(METADATA)
        .arg(&manifest)
        .current_dir(root)
        .output()
        .map_err(|error| format!("cannot run cargo metadata: {error}"))?;
    if !output.status.success() {
        let detail = String::from_utf8_lossy(&output.stderr);
        return Err(format!("cargo metadata failed: {}", detail.trim()));
    }
    serde_json::from_slice(&output.stdout)
        .map_err(|error| format!("cannot read the output of cargo metadata: {error}"))
}

/// The deps step.
pub fn run(root: &Path, facts: &mut Facts) -> Result<(), String> {
    check(&Tree::load(root)?, &|dir| metadata(root, dir), facts)
}

/// Checks the tracked files, and then the packages of each workspace that
/// `metadata` lists.
fn check(
    tree: &Tree,
    metadata: &dyn Fn(&str) -> Result<Metadata, String>,
    facts: &mut Facts,
) -> Result<(), String> {
    let mut problems = Problems::default();
    if let Some((text, register)) = read(tree, REGISTER, &mut problems) {
        let listed = Listed { text, register };
        let workspaces = check_files(tree, &listed, facts, &mut problems);
        // Cargo downloads the packages that the files name, so these are
        // checked first. That comes too late for the packages of xtask, which
        // Cargo had to build to run this step.
        problems.result()?;
        for workspace in &workspaces {
            let dir = workspace.dir;
            match metadata(dir) {
                Ok(metadata) => check_packages(workspace, &metadata, &listed, &mut problems),
                Err(error) => problems.add(&format!("{dir}/Cargo.toml"), 0, error),
            }
        }
    }
    problems.result()
}

#[cfg(test)]
mod tests;
