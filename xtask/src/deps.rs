//! The deps step: what this repository takes from others, against the register
//! `third-party.toml`.
//!
//! The step first reads tracked files only. Every Cargo manifest and lock file
//! belongs to a workspace of the check; every dependency that a manifest
//! declares has an exact version and comes from crates.io, never from Git or a
//! path; and the packages of the lock files are the `[[crate]]` entries of the
//! register, in both directions. The directories of `data/` are the `[[data]]`
//! entries. When all of that holds, the step asks `cargo metadata` for the
//! packages themselves and compares their licenses, build scripts and
//! procedural macros with the entries.
//!
//! It reports every problem as `<path>[:<line>]: <message>`.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

use serde::Deserialize;
use serde::de::DeserializeOwned;
use toml::Spanned;
use toml::de::{DeTable, DeValue};

use crate::check::{self, Facts, WORKSPACES};
use crate::problems::{Problems, line_of};
use crate::repo::{Entry, Tree};

/// The register of third-party code and data.
const REGISTER: &str = "third-party.toml";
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
const METADATA: [&str; 7] = [
    "metadata",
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
/// of a program that krino runs or builds.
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
}

#[derive(Debug, Deserialize)]
struct Found {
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
fn read<'t, T: DeserializeOwned>(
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

/// A Cargo manifest and the problems of what it declares.
struct Manifest<'t> {
    path: &'t str,
    text: &'t str,
    /// The name of its package, if it has one.
    package: Option<String>,
    /// The dependencies that the package declares, with their lines.
    declared: BTreeMap<String, usize>,
}

impl<'t> Manifest<'t> {
    fn read(path: &'t str, text: &'t str, problems: &mut Problems) -> Option<Manifest<'t>> {
        let table = match DeTable::parse(text) {
            Ok(table) => table.into_inner(),
            Err(error) => {
                let line = error.span().map_or(0, |span| line_of(text, span.start));
                problems.add(path, line, error.message());
                return None;
            }
        };
        let package = table_in(&table, "package")
            .and_then(|package| package.get("name"))
            .and_then(|name| name.get_ref().as_str())
            .map(str::to_string);
        let mut manifest = Manifest {
            path,
            text,
            package,
            declared: BTreeMap::new(),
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
                self.declaration(key, value.get_ref(), problems);
                if own {
                    let line = self.line(key);
                    self.declared
                        .entry(key.get_ref().to_string())
                        .or_insert(line);
                }
            }
        }
    }

    /// One declaration: an exact version from crates.io, or the declaration of
    /// the root of the workspace. A path is refused here and nowhere else, also
    /// one to another package of this repository, so a rule for those packages
    /// changes only this function.
    fn declaration(&self, key: &Spanned<Cow<str>>, value: &DeValue, problems: &mut Problems) {
        let name = key.get_ref();
        let field = |field: &str| value.as_table().and_then(|entry| entry.get(field));
        for (entry, _) in value.as_table().into_iter().flatten() {
            let message = match entry.get_ref().as_ref() {
                known if DECLARATION.contains(&known) => continue,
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
        let inherited = field("workspace").and_then(|value| value.get_ref().as_bool());
        if inherited == Some(true) || field("path").is_some() {
            return;
        }
        let version = value
            .as_str()
            .or_else(|| field("version").and_then(|version| version.get_ref().as_str()));
        if !version.is_some_and(is_exact) {
            let message = format!(
                "{name}: the version must be exact, \"=x.y.z\", not {}",
                version.map_or("missing".to_string(), |version| format!("{version:?}"))
            );
            self.report(key, message, problems);
        }
    }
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

/// What the tracked files say, and the packages of each workspace that come
/// from outside this repository.
fn check_files(tree: &Tree, listed: &Listed, facts: &mut Facts, problems: &mut Problems) {
    listed.check(problems);
    listed.check_data(tree, problems);
    let mut manifests = Vec::new();
    for (path, entry) in tree.entries() {
        if *entry == Entry::Submodule {
            problems.add(path, 0, "is a submodule; this repository has none");
        }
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
        if path == ".cargo/config.toml"
            || path == ".cargo/config"
            || path.ends_with("/.cargo/config.toml")
            || path.ends_with("/.cargo/config")
        {
            match text {
                Some(text) => check_configuration(path, text, problems),
                None => problems.add(path, 0, "is not a UTF-8 file"),
            }
        }
    }
    let mut held = BTreeSet::new();
    for dir in WORKSPACES {
        let names: BTreeSet<&str> = manifests
            .iter()
            .filter(|manifest| workspace_of(manifest.path) == Some(dir))
            .filter_map(|manifest| manifest.package.as_deref())
            .collect();
        let packages = check_lock(tree, dir, &names, listed, problems);
        println!("deps: {dir}: {} packages from crates.io", packages.len());
        facts.push((format!("{dir}_packages"), packages.len().to_string()));
        held.extend(packages);
    }
    for entry in &listed.register.crates {
        let name = entry.name.get_ref();
        if !held.contains(&(name.clone(), entry.version.clone())) {
            let message = format!("{name} {} is in no lock file", entry.version);
            listed.report(&entry.name, message, problems);
        }
    }
    check_users(&manifests, listed, problems);
    let data = listed.register.data.len();
    facts.push(("data_directories".to_string(), data.to_string()));
}

/// The dependencies that each package declares against the `used-by` of the
/// entries, in both directions. The packages of this repository have no entry;
/// one from crates.io that has the name of one of them is not in the register,
/// which `check_lock` reports.
fn check_users(manifests: &[Manifest], listed: &Listed, problems: &mut Problems) {
    let own: BTreeSet<&str> = manifests
        .iter()
        .filter_map(|manifest| manifest.package.as_deref())
        .collect();
    let mut allowed: BTreeSet<(&str, &str)> = BTreeSet::new();
    for entry in &listed.register.crates {
        let name = entry.name.get_ref().as_str();
        for user in &entry.used_by {
            let user_name = user.get_ref().as_str();
            allowed.insert((user_name, name));
            let declares = manifests.iter().any(|manifest| {
                manifest.package.as_deref() == Some(user_name)
                    && manifest.declared.contains_key(name)
            });
            if !declares {
                let message = format!("{name}: {user_name} does not declare it");
                listed.report(user, message, problems);
            }
        }
    }
    for manifest in manifests {
        let user = manifest.package.as_deref().unwrap_or_default();
        for (name, line) in &manifest.declared {
            if !own.contains(name.as_str()) && !allowed.contains(&(user, name.as_str())) {
                let message =
                    format!("{name}: no entry of {REGISTER} names {user} in its `used-by`");
                problems.add(manifest.path, *line, message);
            }
        }
    }
}

/// The packages themselves against the register.
fn check_packages(metadata: &Metadata, listed: &Listed, problems: &mut Problems) {
    let outside = |package: &&Found| package.source.is_some();
    for package in metadata.packages.iter().filter(outside) {
        let (name, version) = (&package.name, &package.version);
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
        check_files(tree, &listed, facts, &mut problems);
        // What the files say decides which packages Cargo would download.
        problems.result()?;
        for dir in WORKSPACES {
            match metadata(dir) {
                Ok(metadata) => check_packages(&metadata, &listed, &mut problems),
                Err(error) => problems.add(&format!("{dir}/Cargo.toml"), 0, error),
            }
        }
    }
    problems.result()
}

#[cfg(test)]
mod tests;
