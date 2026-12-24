//! The tests change small files that agree with each other, and expect exactly
//! the problems that the change causes, at their lines.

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

/// The tracked files, and what `cargo metadata` says of `xtask/`.
struct Fixture {
    files: BTreeMap<String, String>,
    metadata: Value,
}

fn package(name: &str, version: &str, kinds: &[&str]) -> Value {
    json!({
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
            ("data/symbols/LICENSE", "Apache License\n"),
            ("data/symbols/table.json", "{}\n"),
            ("third-party.toml", LIST),
            ("xtask/Cargo.lock", LOCK),
            ("xtask/Cargo.toml", MANIFEST),
        ];
        let mut own = package("xtask", "0.0.0", &["bin"]);
        own["source"] = json!(null);
        own["license"] = json!("MIT");
        Fixture {
            files: files
                .map(|(path, text)| (path.to_string(), text.to_string()))
                .into(),
            metadata: json!({ "packages": [
                own,
                package("serde", "1.0.229", &["lib", "custom-build"]),
                package("serde_derive", "1.0.229", &["proc-macro"]),
                package("toml", "1.2.0+spec-1.1.0", &["lib"]),
            ] }),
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
        let packages = self.metadata["packages"].as_array_mut().unwrap();
        let package = packages.iter_mut().find(|package| package["name"] == name);
        package.expect("the package exists")[field] = value;
        self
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
        let mut facts = Facts::new();
        let metadata = |dir: &str| {
            assert_eq!(dir, "xtask");
            Ok(serde_json::from_value(self.metadata.clone()).unwrap())
        };
        let result = check(&self.tree(), &metadata, &mut facts);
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
        [fact("xtask_packages", "3"), fact("data_directories", "1")]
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
            "xtask/Cargo.lock:14: toml 1.2.0+spec-1.1.0 is not in third-party.toml",
        ]);
}

#[test]
fn a_version_that_is_not_exact_is_refused() {
    for version in [
        "1.2.0", "^1.2.0", "=1.2", "=1", "*", ">=1.2.0", "=1.2.x", "",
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
        .fails(&["xtask/Cargo.lock:24: krino-job 1.0.0 is not in third-party.toml"]);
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
    let more = "\n[source.crates-io]\nreplace-with = \"mirror\"\n";
    Fixture::new()
        .append(".cargo/config.toml", more)
        .file("xtask/.cargo/config", "paths = [\"../toml\"]\n")
        .fails(&[
            ".cargo/config.toml:4: may have only [alias], not `source`",
            "xtask/.cargo/config:1: may have only [alias], not `paths`",
        ]);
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
        .fails(&[
            "tools/Cargo.lock: is not in a workspace that `cargo xtask check` covers",
            "tools/Cargo.toml: is not in a workspace that `cargo xtask check` covers",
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
        "xtask/member/Cargo.toml:5: toml: no entry of third-party.toml names member in its `used-by`",
    ]);
    let purpose = "purpose = \"Reads TOML.\"\nused-by = [\"xtask\"";
    let fixture = fixture.change(
        "third-party.toml",
        &format!("{purpose}]"),
        &format!("{purpose}, \"member\"]"),
    );
    assert_eq!(fixture.check().0, Ok(()));
}

#[test]
fn an_entry_without_a_use_is_refused() {
    Fixture::new()
        .change("xtask/Cargo.toml", "toml = \"=1.2.0\"\n", "")
        .fails(&["third-party.toml:21: toml: xtask does not declare it"]);
    Fixture::new()
        .append(
            "third-party.toml",
            "\n[[crate]]\nname = \"syn\"\nversion = \"3.0.9\"\nlicense = \"MIT\"\npurpose = \"Rust.\"\n",
        )
        .fails(&["third-party.toml:40: syn 3.0.9 is in no lock file"]);
}

#[test]
fn an_entry_is_complete_and_unique() {
    Fixture::new()
        .change("third-party.toml", "purpose = \"Macros.\"", "purpose = \" \"")
        .change("third-party.toml", "obligations = \"Its source.\"", "obligations = \"\"")
        .append(
            "third-party.toml",
            "\n[[crate]]\nname = \"serde_derive\"\nversion = \"1.0.229\"\nlicense = \"GPL-3.0-only\"\npurpose = \"Macros.\"\n",
        )
        .fails(&[
            "third-party.toml:13: serde_derive: must not be empty",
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
    fixture.metadata = json!("not read");
    assert!(fixture.check().0.is_err());
    let failing = |_: &str| Err("cargo metadata failed: offline".to_string());
    assert_eq!(
        check(&Fixture::new().tree(), &failing, &mut Facts::new()),
        Err("xtask/Cargo.toml: cargo metadata failed: offline".to_string())
    );
}
