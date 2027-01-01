//! The tests change small files that agree with each other, and expect exactly
//! the problems that the change causes, at their lines.

use std::collections::BTreeMap;
use std::fs;

use serde_json::{Value, json};

use super::*;

const MANIFEST: &str = r#"[package]
name = "xtask"
version = "0.0.0"

[dependencies]
serde = { version = "=1.0.229", default-features = false, features = ["derive"] }
toml = "=1.2.0"
"#;

const LOCK: &str = r#"version = 4

[[package]]
name = "serde"
version = "1.0.229"
source = "registry+https://github.com/rust-lang/crates.io-index"

[[package]]
name = "serde_derive"
version = "1.0.229"
source = "registry+https://github.com/rust-lang/crates.io-index"

[[package]]
name = "toml"
version = "1.2.0+spec-1.1.0"
source = "registry+https://github.com/rust-lang/crates.io-index"

[[package]]
name = "xtask"
version = "0.0.0"
dependencies = ["serde", "toml"]
"#;

const LIST: &str = r#"[[crate]]
name = "serde"
version = "1.0.229"
license = "MIT OR Apache-2.0"
purpose = "Types."
used-by = ["xtask"]
build-script = "Asks rustc."

[[crate]]
name = "serde_derive"
version = "1.0.229"
license = "MIT OR Apache-2.0"
purpose = "Macros."
proc-macro = "Generates code."

[[crate]]
name = "toml"
version = "1.2.0+spec-1.1.0"
license = "MIT OR Apache-2.0"
purpose = "Reads TOML."
used-by = ["xtask"]

[[library]]
name = "GMP"
version = "6.3.0"
license = "LGPL-3.0-or-later OR GPL-2.0-or-later"
source = "https://gmplib.org/"
linked-into = "Lean."
obligations = "Its source."

[[data]]
path = "data/symbols"
source = "https://example.org/symbols"
revision = "0123456789abcdef0123456789abcdef01234567"
license = "Apache-2.0"
license-file = "data/symbols/LICENSE"
purpose = "Symbols."
"#;

const CONFIGURATION: &str = "[alias]\nxtask = \"run\"\n";

const CRATES_MANIFEST: &str = "[workspace]\nmembers = [\"app\"]\n";

const CRATES_MEMBER: &str = "[package]\nname = \"app\"\nversion = \"0.0.0\"\n";

const CRATES_LOCK: &str = r#"version = 4

[[package]]
name = "app"
version = "0.0.0"
"#;

const LAYOUT_MD: &str = r#"# Repository layout

## Allowed intra-workspace dependencies

| Package | Allowed path dependencies |
| --- | --- |
| `app` | none |
"#;

/// The tracked files, and what `cargo metadata` says of each workspace.
struct Fixture {
    files: BTreeMap<String, String>,
    metadata: BTreeMap<String, Value>,
}

fn package(name: &str, version: &str, kinds: &[&str]) -> Value {
    json!({
        "id": format!("{name}@{version}"),
        "manifest_path": format!("/registry/{name}-{version}/Cargo.toml"),
        "name": name,
        "version": version,
        "source": CRATES_IO,
        "license": "MIT OR Apache-2.0",
        "links": null,
        "targets": kinds.iter().map(|kind| json!({ "kind": [kind] })).collect::<Vec<_>>(),
    })
}

impl Fixture {
    /// Files and packages that agree with each other.
    fn new() -> Fixture {
        let files = [
            (".cargo/config.toml", CONFIGURATION),
            ("crates/Cargo.lock", CRATES_LOCK),
            ("crates/Cargo.toml", CRATES_MANIFEST),
            ("crates/app/Cargo.toml", CRATES_MEMBER),
            ("data/symbols/LICENSE", "Apache License\n"),
            ("data/symbols/table.json", "{}\n"),
            ("docs/layout.md", LAYOUT_MD),
            ("third-party.toml", LIST),
            ("xtask/Cargo.lock", LOCK),
            ("xtask/Cargo.toml", MANIFEST),
        ];
        let mut own = package("xtask", "0.0.0", &["bin"]);
        own["source"] = json!(null);
        own["license"] = json!("MIT");
        own["manifest_path"] = json!("/repository/xtask/Cargo.toml");
        let mut app = package("app", "0.0.0", &["lib"]);
        app["source"] = json!(null);
        app["license"] = json!("MIT");
        app["manifest_path"] = json!("/repository/crates/app/Cargo.toml");
        let xtask_metadata = json!({
            "packages": [
                own,
                package("serde", "1.0.229", &["lib", "custom-build"]),
                package("serde_derive", "1.0.229", &["proc-macro"]),
                package("toml", "1.2.0+spec-1.1.0", &["lib"]),
            ],
            "workspace_members": ["xtask@0.0.0"],
            "workspace_root": "/repository/xtask",
        });
        let crates_metadata = json!({
            "packages": [app],
            "workspace_members": ["app@0.0.0"],
            "workspace_root": "/repository/crates",
        });
        Fixture {
            files: files
                .map(|(path, text)| (path.to_string(), text.to_string()))
                .into(),
            metadata: BTreeMap::from([
                ("crates".to_string(), crates_metadata),
                ("xtask".to_string(), xtask_metadata),
            ]),
        }
    }

    /// Replaces `from`, which `path` holds once, by `to`.
    fn change(mut self, path: &str, from: &str, to: &str) -> Fixture {
        let text = self.files.get_mut(path).expect("the file exists");
        assert_eq!(text.matches(from).count(), 1, "{from:?} in {path}");
        *text = text.replace(from, to);
        self
    }

    fn append(mut self, path: &str, more: &str) -> Fixture {
        self.files
            .get_mut(path)
            .expect("the file exists")
            .push_str(more);
        self
    }

    fn file(mut self, path: &str, text: &str) -> Fixture {
        self.files.insert(path.to_string(), text.to_string());
        self
    }

    fn without(mut self, path: &str) -> Fixture {
        assert!(self.files.remove(path).is_some(), "{path} exists");
        self
    }

    fn package(mut self, name: &str, field: &str, value: Value) -> Fixture {
        let packages = self.metadata_mut("xtask")["packages"]
            .as_array_mut()
            .unwrap();
        let package = packages.iter_mut().find(|package| package["name"] == name);
        package.expect("the package exists")[field] = value;
        self
    }

    fn metadata_mut(&mut self, dir: &str) -> &mut Value {
        self.metadata
            .get_mut(dir)
            .unwrap_or_else(|| panic!("no metadata for {dir}"))
    }

    fn tree(&self) -> Tree {
        let files: Vec<(&str, &str)> = self
            .files
            .iter()
            .map(|(path, text)| (path.as_str(), text.as_str()))
            .collect();
        Tree::from_files(&files)
    }

    fn check(&self) -> (Result<(), String>, Facts) {
        self.check_tree(&self.tree())
    }

    fn check_tree(&self, tree: &Tree) -> (Result<(), String>, Facts) {
        let mut facts = Facts::new();
        let metadata = |dir: &str| {
            let value = self
                .metadata
                .get(dir)
                .unwrap_or_else(|| panic!("no metadata for {dir}"));
            Ok(serde_json::from_value(value.clone()).unwrap())
        };
        let result = check(tree, &metadata, &mut facts);
        (result, facts)
    }

    /// The step reports exactly `expected`, in this order.
    #[track_caller]
    fn fails(&self, expected: &[&str]) {
        assert_eq!(self.check().0, Err(expected.join("\n")));
    }
}

#[test]
fn files_that_agree_pass() {
    let (result, facts) = Fixture::new().check();
    assert_eq!(result, Ok(()));
    let fact = |key: &str, value: &str| (key.to_string(), value.to_string());
    assert_eq!(
        facts,
        [
            fact("xtask_packages", "3"),
            fact("crates_packages", "0"),
            fact("data_directories", "1"),
        ]
    );
}

#[test]
fn the_register_of_this_repository_agrees_with_its_files() {
    let tree = Tree::load(&crate::repo::root()).unwrap();
    let mut problems = Problems::default();
    let (text, register) = read(&tree, REGISTER, &mut problems).unwrap();
    let listed = Listed { text, register };
    check_files(&tree, &listed, &mut Facts::new(), &mut problems);
    assert_eq!(problems.result(), Ok(()));
}

#[test]
fn a_package_without_an_entry_is_refused() {
    let entry = "[[crate]]\nname = \"serde_derive\"\nversion = \"1.0.229\"\nlicense = \"MIT OR Apache-2.0\"\npurpose = \"Macros.\"\nproc-macro = \"Generates code.\"\n\n";
    Fixture::new()
        .change("third-party.toml", entry, "")
        .fails(&["xtask/Cargo.lock:9: serde_derive 1.0.229 is not in third-party.toml"]);
}

#[test]
fn another_version_than_the_entry_has_is_refused() {
    Fixture::new()
        .change(
            "third-party.toml",
            "version = \"1.2.0+spec-1.1.0\"",
            "version = \"1.1.0\"",
        )
        .fails(&[
            "third-party.toml:17: toml 1.1.0 is in no lock file",
            "third-party.toml:21: toml: xtask does not declare version 1.1.0",
            "xtask/Cargo.lock:14: toml 1.2.0+spec-1.1.0 is not in third-party.toml",
            "xtask/Cargo.toml:7: toml: no entry of third-party.toml for version 1.2.0 names xtask in its `used-by`",
        ]);
}

#[test]
fn a_version_that_is_not_exact_is_refused() {
    for version in [
        "1.2.0", "^1.2.0", "=1.2", "=1", "*", ">=1.2.0", "=1.2.x", "=1.2.0.0", "=1..0", "",
    ] {
        let declaration = format!("toml = {version:?}");
        let message = format!(
            "xtask/Cargo.toml:7: toml: the version must be exact, \"=x.y.z\", not {version:?}"
        );
        Fixture::new()
            .change("xtask/Cargo.toml", "toml = \"=1.2.0\"", &declaration)
            .fails(&[&message]);
    }
    Fixture::new()
        .change(
            "xtask/Cargo.toml",
            "toml = \"=1.2.0\"",
            "toml = { features = [\"parse\"] }",
        )
        .fails(&["xtask/Cargo.toml:7: toml: the version must be exact, \"=x.y.z\", not missing"]);
    for version in ["=1.2.0-rc.1", "=1.2.0+spec-1.1.0", "=0.0.10"] {
        assert!(is_exact(version), "{version}");
    }
}

#[test]
fn a_git_dependency_is_refused() {
    let git = "toml = { git = \"https://example.org/toml\", rev = \"0123456\" }";
    Fixture::new()
        .change("xtask/Cargo.toml", "toml = \"=1.2.0\"", git)
        .change(
            "xtask/Cargo.lock",
            "version = \"1.2.0+spec-1.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"",
            "version = \"1.2.0+spec-1.1.0\"\nsource = \"git+https://example.org/toml?rev=0123456#0123456\"",
        )
        .fails(&[
            "xtask/Cargo.lock:14: toml comes from git+https://example.org/toml?rev=0123456#0123456, not from crates.io",
            "xtask/Cargo.toml:7: toml: is a Git dependency; a dependency comes from crates.io only",
            "xtask/Cargo.toml:7: toml: may not have `rev`",
            "xtask/Cargo.toml:7: toml: the version must be exact, \"=x.y.z\", not missing",
        ]);
    // An exact version beside it changes nothing.
    Fixture::new()
        .change(
            "xtask/Cargo.toml",
            "toml = \"=1.2.0\"",
            "toml = { version = \"=1.2.0\", git = \"https://example.org/toml\" }",
        )
        .fails(&[
            "xtask/Cargo.toml:7: toml: is a Git dependency; a dependency comes from crates.io only",
        ]);
}

#[test]
fn a_package_of_another_registry_is_refused() {
    let toml = "name = \"toml\"\nversion = \"1.2.0+spec-1.1.0\"\n";
    let source = format!("{toml}source = \"{CRATES_IO}\"");
    let other = format!("{toml}source = \"registry+https://example.org/index\"");
    Fixture::new()
        .change("xtask/Cargo.lock", &source, &other)
        .fails(&[
            "xtask/Cargo.lock:14: toml comes from registry+https://example.org/index, not from crates.io",
        ]);
}

#[test]
fn a_path_dependency_is_refused() {
    Fixture::new()
        .change(
            "xtask/Cargo.toml",
            "toml = \"=1.2.0\"",
            "toml = { version = \"=1.2.0\", path = \"../toml\" }",
        )
        .change(
            "xtask/Cargo.lock",
            "version = \"1.2.0+spec-1.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"",
            "version = \"1.2.0+spec-1.1.0\"",
        )
        .fails(&[
            "xtask/Cargo.lock:14: toml comes from a path",
            "xtask/Cargo.toml:7: toml: is a path dependency; a dependency comes from crates.io only",
        ]);
}

/// Such a dependency is one problem, so that a rule for the packages of this
/// repository would change one place.
#[test]
fn a_path_to_a_package_of_this_repository_is_refused_once() {
    let member = "[package]\nname = \"krino-job\"\nversion = \"0.0.0\"\n";
    let locked = "\n[[package]]\nname = \"krino-job\"\nversion = \"0.0.0\"\n";
    let with = |declaration: &str| {
        Fixture::new()
            .file("xtask/job/Cargo.toml", member)
            .append("xtask/Cargo.lock", locked)
            .append("xtask/Cargo.toml", declaration)
    };
    let refused = "krino-job: is a path dependency; a dependency comes from crates.io only";
    with("krino-job = { path = \"job\" }\n").fails(&[&format!("xtask/Cargo.toml:8: {refused}")]);
    with(
        "krino-job.workspace = true\n\n[workspace.dependencies]\nkrino-job = { path = \"job\" }\n",
    )
    .fails(&[&format!("xtask/Cargo.toml:11: {refused}")]);
}

/// A package from crates.io cannot pass for one of this repository.
#[test]
fn a_package_with_the_name_of_one_of_this_repository_needs_an_entry() {
    Fixture::new()
        .file(
            "xtask/job/Cargo.toml",
            "[package]\nname = \"krino-job\"\nversion = \"0.0.0\"\n",
        )
        .append("xtask/Cargo.toml", "krino-job = \"=1.0.0\"\n")
        .append(
            "xtask/Cargo.lock",
            "\n[[package]]\nname = \"krino-job\"\nversion = \"1.0.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n",
        )
        .fails(&[
            "xtask/Cargo.lock:24: krino-job 1.0.0 is not in third-party.toml",
            "xtask/Cargo.toml:8: krino-job: no entry of third-party.toml for version 1.0.0 names xtask in its `used-by`",
        ]);
}

#[test]
fn every_table_that_declares_a_dependency_is_read() {
    let tables = [
        "[dev-dependencies]",
        "[build-dependencies]",
        "[dev_dependencies]",
        "[build_dependencies]",
        "[target.'cfg(unix)'.dependencies]",
        "[target.'cfg(unix)'.dev-dependencies]",
        "[target.x86_64-unknown-linux-gnu.build-dependencies]",
        "[workspace.dependencies]",
    ];
    for table in tables {
        let more = format!("\n{table}\ntoml = {{ version = \"=1.2.0\", path = \"../toml\" }}\n");
        Fixture::new().append("xtask/Cargo.toml", &more).fails(&[
            "xtask/Cargo.toml:10: toml: is a path dependency; a dependency comes from crates.io only",
        ]);
    }
    Fixture::new()
        .append("xtask/Cargo.toml", "\n[dependencies.serde_derive]\nversion = \"1\"\n")
        .fails(&[
            "xtask/Cargo.toml:9: serde_derive: no entry of third-party.toml names xtask in its `used-by`",
            "xtask/Cargo.toml:9: serde_derive: the version must be exact, \"=x.y.z\", not \"1\"",
        ]);
}

#[test]
fn a_replaced_source_is_refused() {
    Fixture::new()
        .append(
            "xtask/Cargo.toml",
            "\n[patch.crates-io]\ntoml = { path = \"../toml\" }\n",
        )
        .fails(&[
            "xtask/Cargo.toml:9: [patch] would take a package from another place than crates.io",
        ]);
    Fixture::new()
        .append(
            "xtask/Cargo.toml",
            "\n[replace]\n\"toml:1.2.0\" = { path = \"../toml\" }\n",
        )
        .fails(&[
            "xtask/Cargo.toml:9: [replace] would take a package from another place than crates.io",
        ]);
    let more = "\n[source.crates-io]\nreplace-with = \"mirror\"\n";
    Fixture::new()
        .append(".cargo/config.toml", more)
        .file(".cargo/more.toml", "[env]\nA = \"b\"\n")
        .file(".cargo/more/net.toml", "[http]\n")
        .file("xtask/.cargo/config", "paths = [\"../toml\"]\n")
        .fails(&[
            ".cargo/config.toml:4: may have only [alias], not `source`",
            ".cargo/more.toml:1: may have only [alias], not `env`",
            ".cargo/more/net.toml:1: may have only [alias], not `http`",
            "xtask/.cargo/config:1: may have only [alias], not `paths`",
        ]);
}

#[test]
fn a_submodule_and_a_symbolic_link_are_refused() {
    let fixture = Fixture::new();
    for (path, entry, message) in [
        ("engine/lean4", Entry::Submodule, "is a submodule"),
        ("xtask/.cargo", Entry::Symlink, "is a symbolic link"),
        ("data", Entry::Symlink, "is a symbolic link"),
    ] {
        let mut tree = fixture.tree();
        tree.insert(path, entry);
        let expected = format!("{path}: {message}; this repository has none");
        assert_eq!(fixture.check_tree(&tree).0, Err(expected));
    }
}

#[test]
fn other_keys_of_a_declaration_are_refused() {
    for key in ["registry", "package", "branch", "base"] {
        let declaration = format!("toml = {{ version = \"=1.2.0\", {key} = \"other\" }}");
        let message = format!("xtask/Cargo.toml:7: toml: may not have `{key}`");
        Fixture::new()
            .change("xtask/Cargo.toml", "toml = \"=1.2.0\"", &declaration)
            .fails(&[&message]);
    }
}

#[test]
fn a_manifest_outside_the_workspaces_of_the_check_is_refused() {
    Fixture::new()
        .file("tools/Cargo.toml", "[package]\nname = \"tools\"\n")
        .file("tools/Cargo.lock", "version = 4\n")
        .file("xtask/more/Cargo.lock", "version = 4\n")
        .file("xtask-more/Cargo.toml", "")
        .fails(&[
            "tools/Cargo.lock: is not in a workspace that `cargo xtask check` covers",
            "tools/Cargo.toml: is not in a workspace that `cargo xtask check` covers",
            "xtask-more/Cargo.toml: is not in a workspace that `cargo xtask check` covers",
            "xtask/more/Cargo.lock: is not in a workspace that `cargo xtask check` covers",
        ]);
}

#[test]
fn a_member_inherits_the_version_of_the_root() {
    let member = "[package]\nname = \"member\"\n\n[dependencies]\ntoml = { workspace = true }\n";
    let fixture = Fixture::new()
        .append(
            "xtask/Cargo.toml",
            "\n[workspace.dependencies]\ntoml = \"=1.2.0\"\n",
        )
        .append(
            "xtask/Cargo.lock",
            "\n[[package]]\nname = \"member\"\nversion = \"0.0.0\"\n",
        )
        .file("xtask/member/Cargo.toml", member);
    fixture.fails(&[
        "xtask/member/Cargo.toml:5: toml: no entry of third-party.toml for version 1.2.0 names member in its `used-by`",
    ]);
    let purpose = "purpose = \"Reads TOML.\"\nused-by = [\"xtask\"";
    let mut fixture = fixture.change(
        "third-party.toml",
        &format!("{purpose}]"),
        &format!("{purpose}, \"member\"]"),
    );
    // Cargo does not know the manifest until it is a member.
    fixture.fails(&["xtask/member/Cargo.toml: is not a member of the workspace xtask/Cargo.toml"]);
    let mut member = package("member", "0.0.0", &["lib"]);
    member["source"] = json!(null);
    member["manifest_path"] = json!("/repository/xtask/member/Cargo.toml");
    let packages = fixture.metadata_mut("xtask")["packages"]
        .as_array_mut()
        .unwrap();
    packages.push(member);
    let members = fixture.metadata_mut("xtask")["workspace_members"]
        .as_array_mut()
        .unwrap();
    members.push(json!("member@0.0.0"));
    assert_eq!(fixture.check().0, Ok(()));
}

#[test]
fn a_dependency_needs_its_user_in_the_entry_wherever_it_is_declared() {
    let entry = "serde_derive: no entry of third-party.toml for version 1.0.229 names xtask in its `used-by`";
    let declaration = "serde_derive = \"=1.0.229\"\n";
    for table in ["[build-dependencies]", "[target.'cfg(unix)'.dependencies]"] {
        Fixture::new()
            .append("xtask/Cargo.toml", &format!("\n{table}\n{declaration}"))
            .fails(&[&format!("xtask/Cargo.toml:10: {entry}")]);
    }
    // What the root offers to the members, it does not use itself.
    let offer = format!("\n[workspace.dependencies]\n{declaration}");
    let offering = Fixture::new().append("xtask/Cargo.toml", &offer);
    assert_eq!(offering.check().0, Ok(()));
    // `workspace = false` is not a declaration of the root.
    Fixture::new()
        .change("xtask/Cargo.toml", "\"=1.2.0\"", "{ workspace = false }")
        .fails(&["xtask/Cargo.toml:7: toml: the version must be exact, \"=x.y.z\", not missing"]);
}

/// The files with a second version of a package, which only another package
/// uses. Its entry is the last text of the register.
fn two_versions_of_a_package() -> Fixture {
    let old = "\n[[package]]\nname = \"toml\"\nversion = \"0.9.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n";
    let entry = "\n[[crate]]\nname = \"toml\"\nversion = \"0.9.0\"\nlicense = \"MIT\"\npurpose = \"For another package.\"\n";
    let mut two = Fixture::new()
        .append("xtask/Cargo.lock", old)
        .append("third-party.toml", entry);
    let mut other = package("toml", "0.9.0", &["lib"]);
    other["license"] = json!("MIT");
    two.metadata_mut("xtask")["packages"]
        .as_array_mut()
        .unwrap()
        .push(other);
    two
}

#[test]
fn the_user_is_in_the_entry_of_the_version_that_it_declares() {
    let two = two_versions_of_a_package();
    assert_eq!(two.check().0, Ok(()));

    let user = "used-by = [\"xtask\"]\n";
    let reads = "purpose = \"Reads TOML.\"\n";
    two.change("third-party.toml", &format!("{reads}{user}"), reads)
        .append("third-party.toml", user)
        .fails(&[
            "third-party.toml:43: toml: xtask does not declare version 0.9.0",
            "xtask/Cargo.toml:7: toml: no entry of third-party.toml for version 1.2.0 names xtask in its `used-by`",
        ]);
}

#[test]
fn the_user_is_in_the_entry_of_the_version_that_it_inherits() {
    two_versions_of_a_package()
        .append(
            "xtask/Cargo.toml",
            "\n[workspace.dependencies]\nserde = \"=1.0.229\"\ntoml = \"=1.2.0\"\n",
        )
        .append(
            "xtask/Cargo.lock",
            "\n[[package]]\nname = \"member\"\nversion = \"0.0.0\"\n",
        )
        .file(
            "xtask/member/Cargo.toml",
            "[package]\nname = \"member\"\n\n[dependencies]\ntoml.workspace = true\n",
        )
        .append("third-party.toml", "used-by = [\"member\"]\n")
        .fails(&[
            "third-party.toml:44: toml: member does not declare version 0.9.0",
            "xtask/member/Cargo.toml:5: toml: no entry of third-party.toml for version 1.2.0 names member in its `used-by`",
        ]);
}

#[test]
fn two_workspace_roots_offer_different_versions_of_a_package() {
    let old_locked = "\n[[package]]\nname = \"toml\"\nversion = \"0.9.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n";
    let old_entry = "\n[[crate]]\nname = \"toml\"\nversion = \"0.9.0\"\nlicense = \"MIT\"\npurpose = \"For another package.\"\nused-by = [\"app\"]\n";
    let mut fixture = Fixture::new()
        .append(
            "xtask/Cargo.toml",
            "\n[workspace.dependencies]\ntoml = \"=1.2.0\"\n",
        )
        .append(
            "xtask/Cargo.lock",
            "\n[[package]]\nname = \"xtask-member\"\nversion = \"0.0.0\"\n",
        )
        .file(
            "xtask/member/Cargo.toml",
            "[package]\nname = \"xtask-member\"\n\n[dependencies]\ntoml.workspace = true\n",
        )
        .append(
            "crates/Cargo.toml",
            "\n[workspace.dependencies]\ntoml = \"=0.9.0\"\n",
        )
        .append(
            "crates/app/Cargo.toml",
            "\n[dependencies]\ntoml.workspace = true\n",
        )
        .append("crates/Cargo.lock", old_locked)
        .change(
            "third-party.toml",
            "purpose = \"Reads TOML.\"\nused-by = [\"xtask\"]",
            "purpose = \"Reads TOML.\"\nused-by = [\"xtask\", \"xtask-member\"]",
        )
        .append("third-party.toml", old_entry);
    let mut xtask_member = package("xtask-member", "0.0.0", &["lib"]);
    xtask_member["source"] = json!(null);
    xtask_member["manifest_path"] = json!("/repository/xtask/member/Cargo.toml");
    fixture.metadata_mut("xtask")["packages"]
        .as_array_mut()
        .unwrap()
        .push(xtask_member);
    fixture.metadata_mut("xtask")["workspace_members"]
        .as_array_mut()
        .unwrap()
        .push(json!("xtask-member@0.0.0"));
    let mut old_toml = package("toml", "0.9.0", &["lib"]);
    old_toml["license"] = json!("MIT");
    fixture.metadata_mut("crates")["packages"]
        .as_array_mut()
        .unwrap()
        .push(old_toml);

    assert_eq!(fixture.check().0, Ok(()));

    fixture
        .change(
            "third-party.toml",
            "used-by = [\"xtask\", \"xtask-member\"]",
            "used-by = [\"xtask\", \"app\"]",
        )
        .change(
            "third-party.toml",
            "used-by = [\"app\"]\n",
            "used-by = [\"xtask-member\"]\n",
        )
        .fails(&[
            "crates/app/Cargo.toml:6: toml: no entry of third-party.toml for version 0.9.0 names app in its `used-by`",
            "third-party.toml:21: toml: app does not declare version 1.2.0+spec-1.1.0",
            "third-party.toml:44: toml: xtask-member does not declare version 0.9.0",
            "xtask/member/Cargo.toml:5: toml: no entry of third-party.toml for version 1.2.0 names xtask-member in its `used-by`",
        ]);
}

#[test]
fn a_lock_file_cannot_use_a_package_name_of_another_workspace() {
    Fixture::new()
        .append(
            "crates/Cargo.lock",
            "\n[[package]]\nname = \"xtask\"\nversion = \"0.0.0\"\n",
        )
        .fails(&[
            "crates/Cargo.lock:8: xtask 0.0.0 is not in third-party.toml",
            "crates/Cargo.lock:8: xtask comes from a path",
        ]);
}

#[test]
fn the_root_of_a_workspace_need_not_be_a_package() {
    let root = "[workspace]\nmembers = [\"member\"]\n\n[workspace.dependencies]\nserde = \"=1.0.229\"\ntoml = \"=1.2.0\"\n";
    let member = "[package]\nname = \"xtask\"\n\n[dependencies]\nserde.workspace = true\ntoml.workspace = true\n";
    let path = json!("/repository/xtask/member/Cargo.toml");
    let fixture = Fixture::new()
        .file("xtask/Cargo.toml", root)
        .file("xtask/member/Cargo.toml", member)
        .package("xtask", "manifest_path", path);
    assert_eq!(fixture.check().0, Ok(()));
}

#[test]
fn an_entry_without_a_use_is_refused() {
    Fixture::new()
        .change("xtask/Cargo.toml", "toml = \"=1.2.0\"\n", "")
        .fails(&["third-party.toml:21: toml: xtask does not declare version 1.2.0+spec-1.1.0"]);
    Fixture::new()
        .append(
            "third-party.toml",
            "\n[[crate]]\nname = \"syn\"\nversion = \"3.0.9\"\nlicense = \"MIT\"\npurpose = \"Rust.\"\n",
        )
        .fails(&["third-party.toml:40: syn 3.0.9 is in no lock file"]);
    let users = "purpose = \"Reads TOML.\"\nused-by = [\"xtask\"";
    Fixture::new()
        .change("third-party.toml", users, &format!("{users}, \"other\""))
        .fails(&["third-party.toml:21: toml: other does not declare version 1.2.0+spec-1.1.0"]);
}

#[test]
fn an_entry_is_complete_and_unique() {
    Fixture::new()
        .change("third-party.toml", "purpose = \"Macros.\"", "purpose = \" \"")
        .change("third-party.toml", "\"Asks rustc.\"", "\"\"")
        .change("third-party.toml", "\"Generates code.\"", "\"\"")
        .change("third-party.toml", "\"LGPL-3.0-or-later OR GPL-2.0-or-later\"", "\"\"")
        .change("third-party.toml", "obligations = \"Its source.\"", "obligations = \"\"")
        .append(
            "third-party.toml",
            "\n[[crate]]\nname = \"serde_derive\"\nversion = \"1.0.229\"\nlicense = \"GPL-3.0-only\"\npurpose = \"Macros.\"\n",
        )
        .fails(&[
            "third-party.toml:7: serde: must not be empty",
            "third-party.toml:13: serde_derive: must not be empty",
            "third-party.toml:14: serde_derive: must not be empty",
            "third-party.toml:26: GMP: must not be empty",
            "third-party.toml:29: GMP: must not be empty",
            "third-party.toml:40: serde_derive 1.0.229 is here twice",
            "third-party.toml:42: serde_derive: the license \"GPL-3.0-only\" is not one of those in xtask/src/deps.rs",
        ]);
    let (result, _) = Fixture::new()
        .change("third-party.toml", "linked-into", "linked-to")
        .check();
    let detail = result.unwrap_err();
    assert!(
        detail.starts_with("third-party.toml:28: unknown field `linked-to`"),
        "{detail}"
    );
}

#[test]
fn a_package_that_differs_from_its_entry_is_refused() {
    Fixture::new()
        .package("toml", "license", json!("MIT"))
        .package("serde", "license", json!(null))
        .fails(&[
            "third-party.toml:4: serde: the package declares \"nothing\" as its license",
            "third-party.toml:19: toml: the package declares \"MIT\" as its license",
        ]);
    let kinds = |kinds: &[&str]| package("any", "1.0.0", kinds)["targets"].clone();
    Fixture::new()
        .package("serde", "targets", kinds(&["lib"]))
        .package("serde_derive", "targets", kinds(&["lib"]))
        .package("toml", "targets", kinds(&["proc-macro", "custom-build"]))
        .package("toml", "links", json!("toml"))
        .fails(&[
            "third-party.toml:7: serde: does not have a build script",
            "third-party.toml:14: serde_derive: does not have a procedural macro",
            "third-party.toml:17: toml: declares `links = \"toml\"`, as a package does for a native library",
            "third-party.toml:17: toml: runs a build script during a build; say in `build-script` what it does",
            "third-party.toml:17: toml: runs a procedural macro during a build; say in `proc-macro` what it does",
        ]);
}

#[test]
fn a_package_that_the_computer_takes_from_elsewhere_is_refused() {
    let mirror = "registry+https://example.org/index";
    Fixture::new()
        .package("toml", "source", json!(null))
        .package("serde", "source", json!(mirror))
        .fails(&[
            "xtask/Cargo.toml: serde 1.0.229 comes from registry+https://example.org/index, not from crates.io",
            "xtask/Cargo.toml: toml 1.2.0+spec-1.1.0 comes from a path, not from crates.io",
        ]);
}

#[test]
fn cargo_metadata_lists_the_packages_of_the_lock_file() {
    let mut fixture = Fixture::new();
    fixture.metadata_mut("xtask")["packages"]
        .as_array_mut()
        .unwrap()
        .pop();
    fixture.fails(&["xtask/Cargo.lock: cargo metadata does not list toml 1.2.0+spec-1.1.0"]);
    let mut fixture = Fixture::new();
    let more = package("syn", "3.0.9", &["lib"]);
    fixture.metadata_mut("xtask")["packages"]
        .as_array_mut()
        .unwrap()
        .push(more);
    fixture.fails(&["third-party.toml: syn 3.0.9 is not here"]);
}

#[test]
fn cargo_metadata_does_not_change_the_lock_file() {
    let name = format!("target/deps-test-{}", std::process::id());
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join(name);
    let dir = root.join("made-up");
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("src/lib.rs"), "").unwrap();
    let package = |version: &str| format!("name = \"made-up\"\nversion = {version:?}\n");
    let manifest = |version: &str| format!("[package]\n{}\n[workspace]\n", package(version));
    let lock = format!("version = 4\n\n[[package]]\n{}", package("0.1.0"));
    fs::write(dir.join("Cargo.lock"), &lock).unwrap();

    fs::write(dir.join("Cargo.toml"), manifest("0.1.0")).unwrap();
    let agreeing = metadata(&root, "made-up");
    fs::write(dir.join("Cargo.toml"), manifest("0.2.0")).unwrap();
    let other = metadata(&root, "made-up");
    let after = fs::read_to_string(dir.join("Cargo.lock"));
    fs::remove_dir_all(&root).unwrap();

    assert_eq!(agreeing.unwrap().packages[0].name, "made-up");
    let error = other.unwrap_err();
    assert!(error.starts_with("cargo metadata failed: "), "{error}");
    assert_eq!(after.unwrap(), lock);
}

#[test]
fn a_name_in_other_letters_is_refused() {
    Fixture::new()
        .file(".Cargo/config.toml", CONFIGURATION)
        .file("Data/symbols/table.json", "{}\n")
        .file("tools/cargo.toml", "")
        .file("tools/data/cargo.LOCK", "")
        .fails(&[
            ".Cargo/config.toml: .Cargo must be written .cargo",
            "Data/symbols/table.json: Data must be written data",
            "tools/cargo.toml: cargo.toml must be written Cargo.toml",
            "tools/data/cargo.LOCK: cargo.LOCK must be written Cargo.lock",
        ]);
    // The rules for `data/` are for the one in the root.
    let below = Fixture::new().file("docs/Data/notes.md", "Notes.\n");
    assert_eq!(below.check().0, Ok(()));
}

#[test]
fn a_data_directory_and_its_entry_belong_together() {
    Fixture::new()
        .file("data/loose.json", "{}\n")
        .file("data/other/table.json", "{}\n")
        .fails(&[
            "data/loose.json: must be in a directory of data/",
            "data/other/table.json: data/other has no [[data]] entry in third-party.toml",
        ]);
    Fixture::new()
        .without("data/symbols/LICENSE")
        .without("data/symbols/table.json")
        .fails(&[
            "third-party.toml:32: data/symbols has no tracked file",
            "third-party.toml:36: data/symbols: the license text data/symbols/LICENSE is not a tracked file inside it",
        ]);
    Fixture::new()
        .change(
            "third-party.toml",
            "path = \"data/symbols\"",
            "path = \"data\"",
        )
        .fails(&[
            "data/symbols/LICENSE: data/symbols has no [[data]] entry in third-party.toml",
            "data/symbols/table.json: data/symbols has no [[data]] entry in third-party.toml",
            "third-party.toml:32: data: must be a directory directly in data/",
        ]);
    let start = LIST.find("[[data]]").unwrap();
    Fixture::new()
        .append("third-party.toml", &format!("\n{}", &LIST[start..]))
        .fails(&["third-party.toml:40: data/symbols is here twice"]);
    Fixture::new()
        .change(
            "third-party.toml",
            "path = \"data/symbols\"",
            "path = \"data/symbols/a\"",
        )
        .fails(&[
            "data/symbols/LICENSE: data/symbols has no [[data]] entry in third-party.toml",
            "data/symbols/table.json: data/symbols has no [[data]] entry in third-party.toml",
            "third-party.toml:32: data/symbols/a: must be a directory directly in data/",
        ]);
}

#[test]
fn a_data_entry_names_its_source_and_its_license() {
    Fixture::new()
        .change("third-party.toml", "https://example.org/symbols", "symbols")
        .change(
            "third-party.toml",
            "revision = \"0123456789abcdef0123456789abcdef01234567\"",
            "revision = \"\"",
        )
        .change("third-party.toml", "license = \"Apache-2.0\"", "license = \"CC-BY-NC-4.0\"")
        .change("third-party.toml", "data/symbols/LICENSE", "xtask/Cargo.toml")
        .fails(&[
            "third-party.toml:33: data/symbols: the source must be an https address",
            "third-party.toml:34: data/symbols: must not be empty",
            "third-party.toml:35: data/symbols: the license \"CC-BY-NC-4.0\" is not one of those in xtask/src/deps.rs",
            "third-party.toml:36: data/symbols: the license text xtask/Cargo.toml is not a tracked file inside it",
        ]);
}

#[test]
fn the_text_of_a_data_license_is_there_and_beside_the_data() {
    let problem = |file: &str| {
        format!(
            "third-party.toml:36: data/symbols: the license text {file} is not a tracked file inside it"
        )
    };
    Fixture::new()
        .file("data/symbols/LICENSE", " \n")
        .fails(&[&problem("data/symbols/LICENSE")]);
    Fixture::new()
        .file("data/symbols-2/LICENSE", "Apache License\n")
        .change(
            "third-party.toml",
            "\"data/symbols/LICENSE\"",
            "\"data/symbols-2/LICENSE\"",
        )
        .fails(&[
            "data/symbols-2/LICENSE: data/symbols-2 has no [[data]] entry in third-party.toml",
            &problem("data/symbols-2/LICENSE"),
        ]);
    Fixture::new()
        .change(
            "third-party.toml",
            "https://example.org/symbols",
            "http://example.org/symbols",
        )
        .change(
            "third-party.toml",
            "purpose = \"Symbols.\"",
            "purpose = \"\"",
        )
        .fails(&[
            "third-party.toml:33: data/symbols: the source must be an https address",
            "third-party.toml:37: data/symbols: must not be empty",
        ]);
}

#[test]
fn a_file_that_is_not_text_is_refused() {
    for path in [
        "xtask/more/Cargo.toml",
        ".cargo/config",
        "xtask/.cargo/config.toml",
    ] {
        let fixture = Fixture::new();
        let mut tree = fixture.tree();
        tree.insert(path, Entry::File(vec![0xff]));
        let expected = format!("{path}: is not a UTF-8 file");
        assert_eq!(fixture.check_tree(&tree).0, Err(expected));
    }
}

#[test]
fn a_file_that_is_missing_or_broken_is_reported() {
    Fixture::new()
        .without("third-party.toml")
        .fails(&["third-party.toml: is missing or is not a UTF-8 file"]);
    let (result, _) = Fixture::new()
        .append("xtask/Cargo.toml", "toml = \n")
        .check();
    let detail = result.unwrap_err();
    assert!(
        detail.starts_with("third-party.toml:6: serde: xtask"),
        "{detail}"
    );
    assert!(detail.contains("\nxtask/Cargo.toml:8: "), "{detail}");
}

#[test]
fn cargo_is_asked_only_when_the_files_agree() {
    let mut fixture = Fixture::new().change("xtask/Cargo.toml", "=1.2.0", "1.2.0");
    fixture
        .metadata
        .insert("xtask".to_string(), json!("not read"));
    fixture
        .metadata
        .insert("crates".to_string(), json!("not read"));
    assert!(fixture.check().0.is_err());
    let failing = |_: &str| Err("cargo metadata failed: offline".to_string());
    assert_eq!(
        check(&Fixture::new().tree(), &failing, &mut Facts::new()),
        Err(
            "crates/Cargo.toml: cargo metadata failed: offline\nxtask/Cargo.toml: cargo metadata failed: offline"
                .to_string()
        )
    );
}

#[test]
fn duplicate_local_package_names_are_refused() {
    // Within the same workspace (`crates/`).
    Fixture::new()
        .file(
            "crates/other/Cargo.toml",
            "[package]\nname = \"app\"\nversion = \"0.0.0\"\n",
        )
        .fails(&[
            "crates/other/Cargo.toml:2: app: duplicate local package name; already declared in crates/app/Cargo.toml",
        ]);

    // Across workspaces (`crates/` and `xtask/`).
    Fixture::new()
        .file(
            "crates/dup/Cargo.toml",
            "[package]\nname = \"xtask\"\nversion = \"0.0.0\"\n",
        )
        .fails(&[
            "xtask/Cargo.toml:2: xtask: duplicate local package name; already declared in crates/dup/Cargo.toml",
        ]);
}

#[test]
fn allowed_intra_workspace_dependencies_table_is_validated() {
    Fixture::new()
        .without(LAYOUT)
        .fails(&["docs/layout.md: is missing or is not a UTF-8 file"]);

    Fixture::new()
        .file(LAYOUT, "# Repository layout\n\nNo table here.\n")
        .fails(&[
            "docs/layout.md: is missing the `## Allowed intra-workspace dependencies` section",
        ]);

    Fixture::new()
        .file(
            LAYOUT,
            "# Repository layout\n\n## Allowed intra-workspace dependencies\n\nProse only.\n",
        )
        .fails(&[
            "docs/layout.md:3: the allowed intra-workspace dependencies table is missing or empty",
        ]);

    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n| Crate | Deps |\n| --- | --- |\n| `app` | none |\n",
        )
        .fails(&[
            "docs/layout.md:3: table header must be `| Package | Allowed path dependencies |`",
        ]);

    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n| Package | Allowed path dependencies |\n| --- | --- |\n| `app` | none |\n| `app` | none |\n",
        )
        .fails(&[
            "docs/layout.md:6: app: appears more than once in the allowed dependencies table",
        ]);

    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n| Package | Allowed path dependencies |\n| --- | --- |\n| `app` | `app` |\n",
        )
        .fails(&["docs/layout.md:5: app: may not list itself as an allowed path dependency"]);

    // Cycle even among planned packages that have no manifests yet.
    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n\
             | Package | Allowed path dependencies |\n\
             | --- | --- |\n\
             | `app` | none |\n\
             | `planned-a` | `planned-b` |\n\
             | `planned-b` | `planned-c` |\n\
             | `planned-c` | `planned-a` |\n",
        )
        .fails(&[
            "docs/layout.md:8: allowed intra-workspace dependencies contain a cycle: planned-a -> planned-b -> planned-c -> planned-a",
        ]);
}

/// Fixture with `krino-check`, `krino-job`, and `krino-export` in `crates/`
/// matching the real allowed dependency table.
fn crates_graph_fixture() -> Fixture {
    let layout = "\
# Repository layout

## Allowed intra-workspace dependencies

| Package | Allowed path dependencies |
| --- | --- |
| `krino-check` | none |
| `krino-job` | none |
| `krino-export` | `krino-check`, `krino-job` |
| `krino-build` | `krino-job` |
";
    let crates_toml = "[workspace]\nmembers = [\"krino-check\", \"krino-job\", \"krino-export\"]\n";
    let check_toml = "[package]\nname = \"krino-check\"\nversion = \"0.1.0-dev.1\"\n";
    let job_toml = "[package]\nname = \"krino-job\"\nversion = \"0.1.0-dev.1\"\n";
    let export_toml = "[package]\nname = \"krino-export\"\nversion = \"0.1.0-dev.1\"\n";
    let crates_lock = "\
version = 4

[[package]]
name = \"krino-check\"
version = \"0.1.0-dev.1\"

[[package]]
name = \"krino-export\"
version = \"0.1.0-dev.1\"

[[package]]
name = \"krino-job\"
version = \"0.1.0-dev.1\"
";
    let mut fixture = Fixture::new()
        .without("crates/app/Cargo.toml")
        .file(LAYOUT, layout)
        .file("crates/Cargo.toml", crates_toml)
        .file("crates/Cargo.lock", crates_lock)
        .file("crates/krino-check/Cargo.toml", check_toml)
        .file("crates/krino-job/Cargo.toml", job_toml)
        .file("crates/krino-export/Cargo.toml", export_toml);
    let member_pkg = |name: &str| {
        let mut p = package(name, "0.1.0-dev.1", &["lib"]);
        p["source"] = json!(null);
        p["license"] = json!("MIT");
        p["manifest_path"] = json!(format!("/repository/crates/{name}/Cargo.toml"));
        p
    };
    *fixture.metadata_mut("crates") = json!({
        "packages": [
            member_pkg("krino-check"),
            member_pkg("krino-job"),
            member_pkg("krino-export"),
        ],
        "workspace_members": [
            "krino-check@0.1.0-dev.1",
            "krino-job@0.1.0-dev.1",
            "krino-export@0.1.0-dev.1",
        ],
        "workspace_root": "/repository/crates",
    });
    fixture
}

#[test]
fn valid_intra_workspace_path_dependencies_in_crates_pass() {
    // Direct path dependency.
    let direct = crates_graph_fixture().append(
        "crates/krino-export/Cargo.toml",
        "\n[dependencies]\nkrino-check = { path = \"../krino-check\", version = \"=0.1.0-dev.1\" }\nkrino-job = { path = \"../krino-job\", version = \"=0.1.0-dev.1\", default-features = false, optional = true }\n",
    );
    assert_eq!(direct.check().0, Ok(()));

    // Inherited via `[workspace.dependencies]`.
    let inherited = crates_graph_fixture()
        .append(
            "crates/Cargo.toml",
            "\n[workspace.dependencies]\nkrino-check = { path = \"krino-check\", version = \"=0.1.0-dev.1\" }\nkrino-job = { path = \"krino-job\", version = \"=0.1.0-dev.1\" }\n",
        )
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nkrino-check = { workspace = true }\nkrino-job.workspace = true\n",
        );
    assert_eq!(inherited.check().0, Ok(()));
}

#[test]
fn invalid_path_targets_in_crates_are_refused() {
    // Outside repository (`../../../outside`).
    crates_graph_fixture()
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nkrino-job = { path = \"../../../outside\", version = \"=0.1.0-dev.1\" }\n",
        )
        .fails(&[
            "crates/krino-export/Cargo.toml:6: krino-job: path \"../../../outside\" leaves the repository or is absolute",
        ]);

    // Inside repository but outside `crates/` (`../../outside`).
    crates_graph_fixture()
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nkrino-job = { path = \"../../outside\", version = \"=0.1.0-dev.1\" }\n",
        )
        .fails(&[
            "crates/krino-export/Cargo.toml:6: krino-job: path \"../../outside\" resolves to \"outside\", outside crates/",
        ]);

    // Cross-workspace path into `xtask/`.
    crates_graph_fixture()
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nxtask = { path = \"../../xtask\", version = \"=0.1.0-dev.1\" }\n",
        )
        .fails(&[
            "crates/krino-export/Cargo.toml:6: xtask: path \"../../xtask\" resolves to \"xtask\", outside crates/",
        ]);

    // Absolute path.
    crates_graph_fixture()
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nkrino-job = { path = \"/etc/krino-job\", version = \"=0.1.0-dev.1\" }\n",
        )
        .fails(&[
            "crates/krino-export/Cargo.toml:6: krino-job: path \"/etc/krino-job\" leaves the repository or is absolute",
        ]);

    // Non-existent target manifest inside `crates/`.
    crates_graph_fixture()
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nkrino-missing = { path = \"../krino-missing\", version = \"=0.1.0-dev.1\" }\n",
        )
        .fails(&[
            "crates/krino-export/Cargo.toml:6: krino-missing: path \"../krino-missing\" has no tracked manifest at crates/krino-missing/Cargo.toml",
        ]);

    // Target package name mismatch.
    crates_graph_fixture()
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nkrino-check = { path = \"../krino-job\", version = \"=0.1.0-dev.1\" }\n",
        )
        .fails(&[
            "crates/krino-export/Cargo.toml:6: krino-check: path \"../krino-job\" points to package \"krino-job\", not \"krino-check\"",
        ]);

    // Self-dependency (direct and inherited).
    crates_graph_fixture()
        .append(
            "crates/krino-job/Cargo.toml",
            "\n[dependencies]\nkrino-job = { path = \"../krino-job\", version = \"=0.1.0-dev.1\" }\n",
        )
        .fails(&[
            "crates/krino-job/Cargo.toml:6: krino-job: package krino-job may not depend on itself",
        ]);
    crates_graph_fixture()
        .append(
            "crates/Cargo.toml",
            "\n[workspace.dependencies]\nkrino-job = { path = \"krino-job\", version = \"=0.1.0-dev.1\" }\n",
        )
        .append(
            "crates/krino-job/Cargo.toml",
            "\n[dependencies]\nkrino-job.workspace = true\n",
        )
        .fails(&[
            "crates/krino-job/Cargo.toml:6: krino-job: package krino-job may not depend on itself",
        ]);
}

#[test]
fn disallowed_intra_workspace_directions_are_refused_in_every_dependency_table() {
    for table in [
        "[dependencies]",
        "[dev-dependencies]",
        "[build-dependencies]",
        "[target.'cfg(unix)'.dependencies]",
    ] {
        // `krino-check` must never depend on `krino-job`.
        crates_graph_fixture()
            .append(
                "crates/krino-check/Cargo.toml",
                &format!(
                    "\n{table}\nkrino-job = {{ path = \"../krino-job\", version = \"=0.1.0-dev.1\" }}\n"
                ),
            )
            .fails(&[
                "crates/krino-check/Cargo.toml:6: krino-job: krino-check is not allowed to depend on krino-job by docs/layout.md",
            ]);

        // `krino-job` must never depend on `krino-check`.
        crates_graph_fixture()
            .append(
                "crates/krino-job/Cargo.toml",
                &format!(
                    "\n{table}\nkrino-check = {{ path = \"../krino-check\", version = \"=0.1.0-dev.1\" }}\n"
                ),
            )
            .fails(&[
                "crates/krino-job/Cargo.toml:6: krino-check: krino-job is not allowed to depend on krino-check by docs/layout.md",
            ]);
    }

    // Inherited workspace path dependency in a disallowed direction is also refused.
    crates_graph_fixture()
        .append(
            "crates/Cargo.toml",
            "\n[workspace.dependencies]\nkrino-job = { path = \"krino-job\", version = \"=0.1.0-dev.1\" }\n",
        )
        .append(
            "crates/krino-check/Cargo.toml",
            "\n[dev-dependencies]\nkrino-job = { workspace = true }\n",
        )
        .fails(&[
            "crates/krino-check/Cargo.toml:6: krino-job: krino-check is not allowed to depend on krino-job by docs/layout.md",
        ]);

    // Unlisted package declaring a path dependency is refused.
    crates_graph_fixture()
        .file(
            "crates/krino-unlisted/Cargo.toml",
            "[package]\nname = \"krino-unlisted\"\nversion = \"0.1.0-dev.1\"\n\n[dependencies]\nkrino-job = { path = \"../krino-job\", version = \"=0.1.0-dev.1\" }\n",
        )
        .fails(&[
            "crates/krino-unlisted/Cargo.toml:6: krino-job: package krino-unlisted is not listed in docs/layout.md allowed intra-workspace dependencies",
        ]);
}

#[test]
fn path_dependency_versions_and_uniform_crates_versions_are_enforced() {
    // Missing version on path dependency.
    crates_graph_fixture()
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nkrino-job = { path = \"../krino-job\" }\n",
        )
        .fails(&[
            "crates/krino-export/Cargo.toml:6: krino-job: the version must be exact, \"=x.y.z\", not missing",
        ]);

    // Non-exact version on path dependency.
    crates_graph_fixture()
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nkrino-job = { path = \"../krino-job\", version = \"0.1.0-dev.1\" }\n",
        )
        .fails(&[
            "crates/krino-export/Cargo.toml:6: krino-job: the version must be exact, \"=x.y.z\", not \"0.1.0-dev.1\"",
        ]);

    // Exact version mismatch with target package version.
    crates_graph_fixture()
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nkrino-job = { path = \"../krino-job\", version = \"=0.2.0\" }\n",
        )
        .fails(&[
            "crates/krino-export/Cargo.toml:6: krino-job: path dependency version \"0.2.0\" does not match krino-job version \"0.1.0-dev.1\"",
        ]);

    // Non-uniform `[package].version` across `crates/` members.
    crates_graph_fixture()
        .change(
            "crates/krino-job/Cargo.toml",
            "version = \"0.1.0-dev.1\"",
            "version = \"0.2.0\"",
        )
        .fails(&[
            "crates/krino-job/Cargo.toml:3: krino-job: package version \"0.2.0\" must match krino-check version \"0.1.0-dev.1\"; all packages in crates/ must share one version",
        ]);

    // Missing `[package].version` in `crates/`.
    crates_graph_fixture()
        .change(
            "crates/krino-job/Cargo.toml",
            "version = \"0.1.0-dev.1\"\n",
            "",
        )
        .fails(&[
            "crates/krino-job/Cargo.toml:1: krino-job: must declare an explicit string [package].version (x.y.z or x.y.z-...; `version.workspace = true` is not supported)",
        ]);

    // `version.workspace = true` is not supported for `[package].version` in `crates/`.
    crates_graph_fixture()
        .change(
            "crates/krino-job/Cargo.toml",
            "version = \"0.1.0-dev.1\"",
            "version.workspace = true",
        )
        .fails(&[
            "crates/krino-job/Cargo.toml:3: krino-job: must declare an explicit string [package].version (x.y.z or x.y.z-...; `version.workspace = true` is not supported)",
        ]);

    // Non-`x.y.z` `[package].version` string in `crates/`.
    crates_graph_fixture()
        .change(
            "crates/krino-job/Cargo.toml",
            "version = \"0.1.0-dev.1\"",
            "version = \"dev\"",
        )
        .fails(&["crates/krino-job/Cargo.toml:3: krino-job: [package].version must be x.y.z, not \"dev\""]);

    // Forbidden keys and malformed `path` values on a `crates/` path dependency.
    crates_graph_fixture()
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nkrino-job = { path = \"../krino-job\", version = \"=0.1.0-dev.1\", package = \"other\" }\n",
        )
        .fails(&["crates/krino-export/Cargo.toml:6: krino-job: may not have `package`"]);
    crates_graph_fixture()
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nkrino-job = { path = \"../krino-job\", workspace = true }\n",
        )
        .fails(&[
            "crates/krino-export/Cargo.toml:6: krino-job: may not combine `path` and `workspace`",
        ]);
    crates_graph_fixture()
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nkrino-job = { path = \"../krino-job\", version = \"=0.1.0-dev.1\", git = \"https://example.org/krino\" }\n",
        )
        .fails(&[
            "crates/krino-export/Cargo.toml:6: krino-job: is a Git dependency; a dependency comes from crates.io only",
        ]);
    crates_graph_fixture()
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nkrino-job = { path = 123, version = \"=0.1.0-dev.1\" }\n",
        )
        .fails(&["crates/krino-export/Cargo.toml:6: krino-job: `path` must be a string"]);
    crates_graph_fixture()
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nkrino-job = { path = \"\", version = \"=0.1.0-dev.1\" }\n",
        )
        .fails(&[
            "crates/krino-export/Cargo.toml:6: krino-job: path \"\" must be a relative path inside crates/",
        ]);
    crates_graph_fixture()
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nkrino-check = { path = \"..\\\\krino-check\", version = \"=0.1.0-dev.1\" }\n",
        )
        .fails(&[
            "crates/krino-export/Cargo.toml:6: krino-check: path \"..\\\\krino-check\" must be a relative path inside crates/",
        ]);
    crates_graph_fixture()
        .file(
            "crates/nameless/Cargo.toml",
            "[package]\nversion = \"0.1.0-dev.1\"\n",
        )
        .append(
            "crates/krino-export/Cargo.toml",
            "\n[dependencies]\nnameless = { path = \"../nameless\", version = \"=0.1.0-dev.1\" }\n",
        )
        .fails(&[
            "crates/krino-export/Cargo.toml:6: nameless: target manifest crates/nameless/Cargo.toml has no [package].name",
        ]);
}

#[test]
fn real_layout_forbids_krino_check_intra_workspace_dependencies() {
    let tree = Tree::load(&crate::repo::root()).unwrap();
    let mut problems = Problems::default();
    let allowed =
        parse_allowed_intra_deps(&tree, &mut problems).expect("real docs/layout.md parses cleanly");
    assert_eq!(problems.result(), Ok(()));
    assert_eq!(
        allowed.get("krino-check"),
        Some(&BTreeSet::new()),
        "krino-check must allow no intra-workspace path dependencies"
    );
}

#[test]
fn allowed_table_hardening_and_edge_cases_are_enforced() {
    // HTML comment wrapping the target heading.
    Fixture::new()
        .file(
            LAYOUT,
            "<!--\n## Allowed intra-workspace dependencies\n\n| Package | Allowed path dependencies |\n| --- | --- |\n| `app` | none |\n-->\n",
        )
        .fails(&[
            "docs/layout.md: is missing the `## Allowed intra-workspace dependencies` section",
            "docs/layout.md:2: HTML comment may not hide `## Allowed intra-workspace dependencies`",
        ]);

    // HTML comment inside the allowed dependencies section.
    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n<!-- note -->\n\n| Package | Allowed path dependencies |\n| --- | --- |\n| `app` | none |\n",
        )
        .fails(&[
            "docs/layout.md:3: HTML comments are not permitted in the allowed intra-workspace dependencies section",
        ]);

    // 4-space indented, tab-indented, mixed space+tab, and NBSP-indented table rows.
    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n| Package | Allowed path dependencies |\n| --- | --- |\n    | `app` | none |\n",
        )
        .fails(&[
            "docs/layout.md:1: the allowed intra-workspace dependencies table is missing or empty",
            "docs/layout.md:5: indented table row in allowed intra-workspace dependencies section",
        ]);
    for bad_row in [
        "\t| `extra` | none |",
        " \t| `krino-check` | none |",
        "\u{00A0}| `krino-check` | none |",
    ] {
        Fixture::new()
            .file(
                LAYOUT,
                &format!(
                    "## Allowed intra-workspace dependencies\n\n| Package | Allowed path dependencies |\n| --- | --- |\n| `app` | none |\n{bad_row}\n"
                ),
            )
            .fails(&[
                "docs/layout.md:6: indented table row in allowed intra-workspace dependencies section",
            ]);
    }

    // Table row after a fenced code block following the table.
    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n| Package | Allowed path dependencies |\n| --- | --- |\n| `app` | none |\n```\nexample\n```\n| `extra` | none |\n",
        )
        .fails(&[
            "docs/layout.md:9: unexpected extra table in allowed intra-workspace dependencies section",
        ]);

    // Table inside a fenced code block only (no real table).
    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n```md\n| Package | Allowed path dependencies |\n| --- | --- |\n| `app` | none |\n```\n",
        )
        .fails(&[
            "docs/layout.md:1: the allowed intra-workspace dependencies table is missing or empty",
        ]);

    // Duplicate section heading.
    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n| Package | Allowed path dependencies |\n| --- | --- |\n| `app` | none |\n\n## Allowed intra-workspace dependencies\n",
        )
        .fails(&["docs/layout.md:7: duplicate `## Allowed intra-workspace dependencies` section"]);

    // Extra table after blank line.
    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n| Package | Allowed path dependencies |\n| --- | --- |\n| `app` | none |\n\n| `extra` | none |\n",
        )
        .fails(&[
            "docs/layout.md:7: unexpected extra table in allowed intra-workspace dependencies section",
        ]);

    // Malformed separator row, malformed data row, column count != 2, unquoted package,
    // malformed dependency cell, and duplicate dependency on the same row.
    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n| Package | Allowed path dependencies |\n| === | === |\n| `app` | none |\n",
        )
        .fails(&["docs/layout.md:4: table separator row is malformed"]);
    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n| Package | Allowed path dependencies |\n| --- | --- |\n| `app` | none\n",
        )
        .fails(&["docs/layout.md:5: table row is malformed"]);
    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n| Package | Allowed path dependencies |\n| --- | --- |\n| `app` | none | extra |\n",
        )
        .fails(&["docs/layout.md:5: table row must have two columns"]);
    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n| Package | Allowed path dependencies |\n| --- | --- |\n| app | none |\n",
        )
        .fails(&["docs/layout.md:5: package cell \"app\" must be a backtick-quoted package name"]);
    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n| Package | Allowed path dependencies |\n| --- | --- |\n| `app` | dep |\n",
        )
        .fails(&[
            "docs/layout.md:5: app: allowed dependency \"dep\" must be `none` or backtick-quoted package names",
        ]);
    Fixture::new()
        .file(
            LAYOUT,
            "## Allowed intra-workspace dependencies\n\n| Package | Allowed path dependencies |\n| --- | --- |\n| `app` | `other`, `other` |\n",
        )
        .fails(&["docs/layout.md:5: app: lists other more than once"]);

    // Trailing slash and leading `./` on valid intra-workspace `path` dependencies pass.
    for path in ["../krino-check/", "./../krino-check"] {
        let valid = crates_graph_fixture().append(
            "crates/krino-export/Cargo.toml",
            &format!("\n[dependencies]\nkrino-check = {{ path = {path:?}, version = \"=0.1.0-dev.1\" }}\n"),
        );
        assert_eq!(valid.check().0, Ok(()), "path {path:?} should pass");
    }
}
