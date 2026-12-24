//! The deps step: what this repository takes from others, against the register
//! `third-party.toml`.
//!
//! The step first reads tracked files only. Every Cargo manifest and lock file
//! belongs to a workspace of the check; every dependency that a manifest
//! declares has an exact version and comes from crates.io, never from Git or a
//! path; and the packages of the lock files are the `[[crate]]` entries of the
//! register, in both directions. The directories of `data/` are the `[[data]]`
//! entries. When all of that holds, the step asks `cargo metadata` for the
//! packages themselves. Every manifest is that of a member, and every package
//! of the lock file is there, comes from crates.io, and has the license, the
//! build script and the procedural macro that its entry says.
//!
//! It reports every problem as `<path>[:<line>]: <message>`.

use std::borrow::Cow;
use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

use serde::Deserialize;
use serde::de::DeserializeOwned;
use toml::Spanned;
use toml::de::{DeTable, DeValue};

use crate::check::{self, Facts, WORKSPACES};
use crate::problems::{Problems, line_of};
use crate::repo::{Entry, Tree, parent};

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
    /// The version, when it is exact.
    version: Option<String>,
    has_path: bool,
    /// Whether the root of the workspace gives the version.
    inherited: bool,
}

/// A Cargo manifest and the problems of what it declares.
struct Manifest<'t> {
    path: &'t str,
    text: &'t str,
    /// The name of its package, if it has one.
    package: Option<String>,
    /// What the package itself uses.
    declared: Vec<Declared>,
    /// What it offers to the members of its workspace.
    offered: Vec<Declared>,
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
                let declared = Declared {
                    name: key.get_ref().to_string(),
                    line: self.line(key),
                    version: exact.map(|version| version[1..].to_string()),
                    has_path: entry.is_some_and(|entry| entry.contains_key("path")),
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
        if inherits(value) || field("path").is_some() {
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

/// Checks what the tracked files say.
fn check_files(
    tree: &Tree,
    listed: &Listed,
    facts: &mut Facts,
    problems: &mut Problems,
) -> Vec<Workspace> {
    listed.check(problems);
    listed.check_data(tree, problems);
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
    let mut workspaces = Vec::new();
    for dir in WORKSPACES {
        let own = || {
            manifests
                .iter()
                .filter(move |manifest| workspace_of(manifest.path) == Some(dir))
        };
        let names = own()
            .filter_map(|manifest| manifest.package.as_deref())
            .collect();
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
                package: manifest.package.as_deref().unwrap_or_default(),
                name: &used.name,
                version: source.and_then(|source| source.version.as_deref()),
                has_path: source.is_some_and(|source| source.has_path),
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
