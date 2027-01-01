//! The tests change small files that agree with each other, and expect exactly
//! the problems that the change causes, at their lines.

use std::collections::BTreeMap;

use super::*;

const LOCKED: &str = r#"version = "4.37.1"
commit = "0123456789abcdef0123456789abcdef01234567"
released = 2026-12-17
use-until = 2027-06-17
exporter = "lean4export"
exporter-version = "3.1.0"
export-format = "3.1.0"
con-ron = "89abcdef0123456789abcdef0123456789abcdef"

[package]
url = "https://github.com/leanprover/lean4/releases/download/v4.37.1/lean-4.37.1-linux_aarch64.tar.zst"
sha256 = "0000000000000000000000000000000000000000000000000000000000000000"

[programs]
lean = "1111111111111111111111111111111111111111111111111111111111111111"
lake = "2222222222222222222222222222222222222222222222222222222222222222"
leanexport = "3333333333333333333333333333333333333333333333333333333333333333"
con-ron = "4444444444444444444444444444444444444444444444444444444444444444"
leanchecker-paranoid = "5555555555555555555555555555555555555555555555555555555555555555"
leanc = "6666666666666666666666666666666666666666666666666666666666666666"
clang = "7777777777777777777777777777777777777777777777777777777777777777"
"ld.lld" = "8888888888888888888888888888888888888888888888888888888888888888"

[files]
"include/lean/config.h" = "9999999999999999999999999999999999999999999999999999999999999999"
"#;

const WHITELIST_RS: &str = r#"pub const EXPORTER_NAME: &str = "lean4export";
pub const EXPORTER_VERSION: &str = "3.1.0";
pub const FORMAT_VERSION: &str = "3.1.0";
pub const LEAN_VERSION: &str = "4.37.1";
pub const LEAN_GITHASH: &str = "0123456789abcdef0123456789abcdef01234567";
"#;

const CHECKER_PINS_RS: &str = r#"pub const CON_RON_COMMIT: &str = "89abcdef0123456789abcdef0123456789abcdef";
pub const CON_RON_SHA256: &str = "4444444444444444444444444444444444444444444444444444444444444444";
pub const LEANCHECKER_PARANOID_SHA256: &str =
    "5555555555555555555555555555555555555555555555555555555555555555";
"#;

const BASE: &str = r#"repository = "https://github.com/leanprover/lean4"
tag = "v4.37.1"
commit = "0123456789abcdef0123456789abcdef01234567"
"#;

const LIST: &str = r#"[[patch]]
file = "0001-event-loop.patch"
class = "platform"
reason = "The system has no epoll."
upstream = "Not sent yet."

[[patch]]
file = "0002-compiler-name.patch"
class = "build"
reason = "The compiler has another name."
upstream = "https://example.org/1"
"#;

/// A patch that changes a line of each of `files`.
fn patch(files: &[&str]) -> String {
    let mut text = String::from("From: A Person <person@example.org>\nSubject: A change\n\n---\n");
    for file in files {
        text += &format!(
            "diff --git a/{file} b/{file}\n--- a/{file}\n+++ b/{file}\n\
             @@ -1,2 +1,2 @@\n first\n--- a/src/Init/Core.lean\n+second\n"
        );
    }
    text
}

/// The files of a small repository.
struct Fixture(BTreeMap<String, String>);

impl Fixture {
    fn new() -> Fixture {
        let files = [
            (LOCK, LOCKED.to_string()),
            (UPSTREAM, BASE.to_string()),
            (PATCHES, LIST.to_string()),
            (WHITELIST, WHITELIST_RS.to_string()),
            (CHECKER_PINS, CHECKER_PINS_RS.to_string()),
            (
                "engine/patches/0001-event-loop.patch",
                patch(&["src/runtime/libuv.cpp", "src/Initialize.lean"]),
            ),
            (
                "engine/patches/0002-compiler-name.patch",
                patch(&["src/CMakeLists.txt"]),
            ),
        ];
        Fixture(
            files
                .map(|(path, text)| (path.to_string(), text))
                .into_iter()
                .collect(),
        )
    }

    /// Replaces `from`, which `path` holds once, by `to`.
    fn change(mut self, path: &str, from: &str, to: &str) -> Fixture {
        let text = self.0.get_mut(path).expect("the file exists");
        assert_eq!(text.matches(from).count(), 1, "{from:?} in {path}");
        *text = text.replace(from, to);
        self
    }

    fn file(mut self, path: &str, text: &str) -> Fixture {
        self.0.insert(path.to_string(), text.to_string());
        self
    }

    fn without(mut self, path: &str) -> Fixture {
        assert!(self.0.remove(path).is_some(), "{path} exists");
        self
    }

    fn tree(&self) -> Tree {
        let files: Vec<(&str, &str)> = self
            .0
            .iter()
            .map(|(path, text)| (path.as_str(), text.as_str()))
            .collect();
        Tree::from_files(&files)
    }

    fn check(&self) -> (Result<(), String>, Facts) {
        let mut facts = Facts::new();
        let result = check(&repo::root(), &self.tree(), &mut facts);
        (result, facts)
    }

    fn passes(&self) {
        assert_eq!(self.check().0, Ok(()));
    }

    fn fails(&self, problems: &[&str]) {
        assert_eq!(self.check().0, Err(problems.join("\n")));
    }
}

#[test]
fn files_that_agree_pass() {
    let (result, facts) = Fixture::new().check();
    assert_eq!(result, Ok(()));
    let facts: Vec<(&str, &str)> = facts
        .iter()
        .map(|(name, value)| (name.as_str(), value.as_str()))
        .collect();
    assert_eq!(facts, [("lean", "4.37.1"), ("patches", "2")]);
}

#[test]
fn other_commands_read_the_same_files() {
    let files = Fixture::new();
    let tree = files.tree();
    assert_eq!(lock(&tree).unwrap().version.get_ref(), "4.37.1");
    let (lock, upstream) = release(&tree).unwrap();
    assert_eq!(lock.last_day(), "2027-06-17");
    assert_eq!(upstream.tag.get_ref(), "v4.37.1");
    let names = ["0001-event-loop.patch", "0002-compiler-name.patch"].map(str::to_string);
    assert_eq!(patches(&tree), Ok(names.to_vec()));
    let files =
        files
            .file(PATCHES, "[[patch]]\n")
            .change(UPSTREAM, "commit = \"0123", "commit = \"1123");
    assert!(patches(&files.tree()).is_err());
    assert_eq!(
        release(&files.tree()).unwrap_err(),
        "toolchain/lean.toml and engine/upstream.toml name different commits"
    );
}

#[test]
fn the_files_of_this_repository_pass() {
    let mut facts = Facts::new();
    assert_eq!(run(&repo::root(), &mut facts), Ok(()));
    let names: Vec<&str> = facts.iter().map(|(name, _)| name.as_str()).collect();
    assert_eq!(names, ["lean", "patches"]);
}

#[test]
fn no_patch_at_all_passes() {
    Fixture::new()
        .file(PATCHES, "# There is none yet.\n")
        .without("engine/patches/0001-event-loop.patch")
        .without("engine/patches/0002-compiler-name.patch")
        .passes();
}

#[test]
fn a_missing_file_is_refused() {
    for path in [LOCK, UPSTREAM, PATCHES, WHITELIST, CHECKER_PINS] {
        let mut fixture = Fixture::new().without(path);
        if path == PATCHES {
            fixture = fixture
                .without("engine/patches/0001-event-loop.patch")
                .without("engine/patches/0002-compiler-name.patch");
        }
        fixture.fails(&[&format!("{path}: is missing or is not a UTF-8 file")]);
    }
}

#[test]
fn an_unknown_or_missing_field_is_refused() {
    for (path, before, line) in [
        (LOCK, "[package]\n", 10),
        (LOCK, "\n[programs]\n", 13),
        (LOCK, "leanchecker-paranoid = ", 19),
        (LOCK, "\"ld.lld\" = ", 22),
        (LOCK, "\"include/lean/config.h\" = ", 25),
        (UPSTREAM, "tag = ", 2),
        (PATCHES, "[[patch]]\nfile = \"0001", 1),
        (PATCHES, "file = \"0002", 8),
    ] {
        let (result, _) = Fixture::new()
            .change(path, before, &format!("more = 1\n{before}"))
            .check();
        let error = result.unwrap_err();
        let expected = format!("{path}:{line}: unknown field `more`");
        assert!(error.starts_with(&expected), "{error}");
    }
    for (entry, field) in [
        ("lean = ", "lean"),
        ("lake = ", "lake"),
        ("leanexport = ", "leanexport"),
        ("con-ron = \"4444", "con-ron"),
        ("leanchecker-paranoid = ", "leanchecker-paranoid"),
        ("leanc = ", "leanc"),
        ("clang = ", "clang"),
        ("\"ld.lld\" = ", "ld.lld"),
        ("\"include/lean/config.h\" = ", "include/lean/config.h"),
    ] {
        let (result, _) = Fixture::new().change(LOCK, entry, "# ").check();
        let error = result.unwrap_err();
        assert!(
            error.contains(&format!("missing field `{field}`")),
            "{error}"
        );
    }
}

#[test]
fn another_version_must_change_every_place() {
    Fixture::new()
        .change(LOCK, "version = \"4.37.1\"", "version = \"4.37.2\"")
        .fails(&[
            "crates/krino-check/src/whitelist.rs:4: LEAN_VERSION: must be \"4.37.2\", matching toolchain/lean.toml",
            "engine/upstream.toml:2: must be \"v4.37.2\"",
            "toolchain/lean.toml:11: must be \"https://github.com/leanprover/lean4/releases/download/v4.37.2/lean-4.37.2-linux_aarch64.tar.zst\"",
        ]);
    let commit = "fedcba9876543210fedcba9876543210fedcba98";
    Fixture::new()
        .change(LOCK, "0123456789abcdef0123456789abcdef01234567", commit)
        .fails(&[
            &format!(
                "crates/krino-check/src/whitelist.rs:5: LEAN_GITHASH: must be {commit:?}, matching toolchain/lean.toml"
            ),
            &format!("engine/upstream.toml:3: must be {commit:?}"),
        ]);
    Fixture::new()
        .change(UPSTREAM, "leanprover/lean4", "example/lean4")
        .fails(&["engine/upstream.toml:1: must be \"https://github.com/leanprover/lean4\""]);
}

#[test]
fn a_version_that_is_not_a_release_is_refused() {
    for version in ["3.1", "3.1.0.0", "3.1.0-rc1", "3.1.a", "3..0", "v3.1.0", ""] {
        Fixture::new()
            .change(
                LOCK,
                "export-format = \"3.1.0\"",
                &format!("export-format = {version:?}"),
            )
            .change(
                WHITELIST,
                "FORMAT_VERSION: &str = \"3.1.0\"",
                &format!("FORMAT_VERSION: &str = {version:?}"),
            )
            .fails(&["toolchain/lean.toml:7: must be a version x.y.z"]);
        Fixture::new()
            .change(
                LOCK,
                "exporter-version = \"3.1.0\"",
                &format!("exporter-version = {version:?}"),
            )
            .change(
                WHITELIST,
                "EXPORTER_VERSION: &str = \"3.1.0\"",
                &format!("EXPORTER_VERSION: &str = {version:?}"),
            )
            .fails(&["toolchain/lean.toml:6: must be a version x.y.z"]);
    }
    let release = "4.38.0-rc2";
    let mut fixture = Fixture::new();
    for path in [LOCK, UPSTREAM, WHITELIST] {
        let text = fixture.0.get_mut(path).unwrap();
        *text = text.replace("4.37.1", release);
    }
    fixture.fails(&["toolchain/lean.toml:1: must be a version x.y.z"]);
}

#[test]
fn a_digest_that_is_not_complete_is_refused() {
    let commit = "89abcdef0123456789abcdef0123456789abcdef";
    for other in [
        &commit[1..],
        &format!("{commit}0"),
        &commit.to_uppercase(),
        &commit.replace('8', "g"),
    ] {
        Fixture::new()
            .change(LOCK, commit, other)
            .change(CHECKER_PINS, commit, other)
            .fails(&["toolchain/lean.toml:8: must be 40 hexadecimal digits in lower case"]);
    }
    for (digit, line) in [
        ('0', 12),
        ('1', 15),
        ('2', 16),
        ('3', 17),
        ('4', 18),
        ('5', 19),
        ('6', 20),
        ('7', 21),
        ('8', 22),
        ('9', 25),
    ] {
        let digest = digit.to_string().repeat(64);
        for other in [&digest[1..], &format!("{digest}0")] {
            let mut fixture = Fixture::new().change(LOCK, &digest, other);
            if matches!(digit, '4' | '5') {
                fixture = fixture.change(CHECKER_PINS, &digest, other);
            }
            fixture.fails(&[&format!(
                "toolchain/lean.toml:{line}: must be 64 hexadecimal digits in lower case"
            )]);
        }
    }
    let mut fixture = Fixture::new();
    for path in [LOCK, UPSTREAM] {
        let text = fixture.0.get_mut(path).unwrap();
        *text = text.replace("commit = \"0", "commit = \"");
    }
    let whitelist = fixture.0.get_mut(WHITELIST).unwrap();
    *whitelist = whitelist.replace("LEAN_GITHASH: &str = \"0", "LEAN_GITHASH: &str = \"");
    fixture.fails(&["toolchain/lean.toml:2: must be 40 hexadecimal digits in lower case"]);
}

#[test]
fn an_invalid_exporter_name_is_refused() {
    for bad in ["", "lean 4", "lean\u{00e9}"] {
        Fixture::new()
            .change(
                LOCK,
                "exporter = \"lean4export\"",
                &format!("exporter = {bad:?}"),
            )
            .change(
                WHITELIST,
                "EXPORTER_NAME: &str = \"lean4export\"",
                &format!("EXPORTER_NAME: &str = {bad:?}"),
            )
            .fails(&["toolchain/lean.toml:5: must be a non-empty ASCII name without whitespace"]);
    }
    Fixture::new()
        .change(
            LOCK,
            "exporter = \"lean4export\"",
            "exporter = \"lean\\t4\"",
        )
        .fails(&[
            "crates/krino-check/src/whitelist.rs:1: EXPORTER_NAME: must be \"lean\\t4\", matching toolchain/lean.toml",
            "toolchain/lean.toml:5: must be a non-empty ASCII name without whitespace",
        ]);
}

#[test]
fn a_mismatched_whitelist_constant_is_refused() {
    for (line, const_name, from, to, expected) in [
        (
            1,
            "EXPORTER_NAME",
            "EXPORTER_NAME: &str = \"lean4export\"",
            "EXPORTER_NAME: &str = \"other\"",
            "lean4export",
        ),
        (
            2,
            "EXPORTER_VERSION",
            "EXPORTER_VERSION: &str = \"3.1.0\"",
            "EXPORTER_VERSION: &str = \"3.0.0\"",
            "3.1.0",
        ),
        (
            3,
            "FORMAT_VERSION",
            "FORMAT_VERSION: &str = \"3.1.0\"",
            "FORMAT_VERSION: &str = \"3.2.0\"",
            "3.1.0",
        ),
        (
            4,
            "LEAN_VERSION",
            "LEAN_VERSION: &str = \"4.37.1\"",
            "LEAN_VERSION: &str = \"4.37.0\"",
            "4.37.1",
        ),
        (
            5,
            "LEAN_GITHASH",
            "LEAN_GITHASH: &str = \"0123456789abcdef0123456789abcdef01234567\"",
            "LEAN_GITHASH: &str = \"ffffffffffffffffffffffffffffffffffffffff\"",
            "0123456789abcdef0123456789abcdef01234567",
        ),
    ] {
        Fixture::new()
            .change(WHITELIST, from, to)
            .fails(&[&format!(
                "crates/krino-check/src/whitelist.rs:{line}: {const_name}: must be {expected:?}, matching toolchain/lean.toml"
            )]);
    }
}

#[test]
fn a_missing_duplicate_or_malformed_whitelist_constant_is_refused() {
    Fixture::new()
        .change(
            WHITELIST,
            "pub const EXPORTER_NAME: &str = \"lean4export\";\n",
            "",
        )
        .fails(&[
            "crates/krino-check/src/whitelist.rs: is missing `pub const EXPORTER_NAME: &str`",
        ]);
    Fixture::new()
        .file(
            WHITELIST,
            &format!("{WHITELIST_RS}pub const FORMAT_VERSION: &str = \"3.1.0\";\n"),
        )
        .fails(&["crates/krino-check/src/whitelist.rs:6: FORMAT_VERSION: defined more than once"]);
    Fixture::new()
        .change(
            WHITELIST,
            "pub const LEAN_VERSION: &str = \"4.37.1\";",
            "pub const LEAN_VERSION: &str = OTHER;",
        )
        .fails(&[
            "crates/krino-check/src/whitelist.rs:4: LEAN_VERSION: must be a plain string literal",
        ]);
}

#[test]
fn a_mismatched_checker_pin_constant_is_refused() {
    for (line, const_name, from, to, expected) in [
        (
            1,
            "CON_RON_COMMIT",
            "89abcdef0123456789abcdef0123456789abcdef",
            "0000000000000000000000000000000000000000",
            "89abcdef0123456789abcdef0123456789abcdef",
        ),
        (
            2,
            "CON_RON_SHA256",
            "4444444444444444444444444444444444444444444444444444444444444444",
            "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            "4444444444444444444444444444444444444444444444444444444444444444",
        ),
        (
            3,
            "LEANCHECKER_PARANOID_SHA256",
            "5555555555555555555555555555555555555555555555555555555555555555",
            "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
            "5555555555555555555555555555555555555555555555555555555555555555",
        ),
    ] {
        Fixture::new()
            .change(CHECKER_PINS, from, to)
            .fails(&[&format!(
                "crates/krino-check/src/checker.rs:{line}: {const_name}: must be {expected:?}, matching toolchain/lean.toml"
            )]);
    }
}

#[test]
fn a_missing_duplicate_or_malformed_checker_pin_constant_is_refused() {
    Fixture::new()
        .change(
            CHECKER_PINS,
            "pub const CON_RON_COMMIT: &str = \"89abcdef0123456789abcdef0123456789abcdef\";\n",
            "",
        )
        .fails(&["crates/krino-check/src/checker.rs: is missing `pub const CON_RON_COMMIT: &str`"]);
    Fixture::new()
        .file(
            CHECKER_PINS,
            &format!(
                "{CHECKER_PINS_RS}pub const CON_RON_SHA256: &str = \"4444444444444444444444444444444444444444444444444444444444444444\";\n"
            ),
        )
        .fails(&[
            "crates/krino-check/src/checker.rs:5: CON_RON_SHA256: defined more than once",
        ]);
    Fixture::new()
        .change(
            CHECKER_PINS,
            "\"5555555555555555555555555555555555555555555555555555555555555555\";",
            "OTHER;",
        )
        .fails(&[
            "crates/krino-check/src/checker.rs:3: LEANCHECKER_PARANOID_SHA256: must be a plain string literal",
        ]);
    // Missing semicolon.
    Fixture::new()
        .change(
            CHECKER_PINS,
            "pub const CON_RON_COMMIT: &str = \"89abcdef0123456789abcdef0123456789abcdef\";",
            "pub const CON_RON_COMMIT: &str = \"89abcdef0123456789abcdef0123456789abcdef\"",
        )
        .fails(&["crates/krino-check/src/checker.rs:1: CON_RON_COMMIT: must end with `;`"]);
    // File ends right after `=`.
    Fixture::new()
        .change(
            CHECKER_PINS,
            "pub const LEANCHECKER_PARANOID_SHA256: &str =\n    \"5555555555555555555555555555555555555555555555555555555555555555\";\n",
            "pub const LEANCHECKER_PARANOID_SHA256: &str =",
        )
        .fails(&[
            "crates/krino-check/src/checker.rs:3: LEANCHECKER_PARANOID_SHA256: must end with `;`",
        ]);
    // Escaped string literal is refused.
    Fixture::new()
        .change(
            CHECKER_PINS,
            "\"89abcdef0123456789abcdef0123456789abcdef\";",
            "\"89abcdef\\x00\";",
        )
        .fails(&[
            "crates/krino-check/src/checker.rs:1: CON_RON_COMMIT: must be an unescaped plain string literal",
        ]);
    // Missing `=`.
    Fixture::new()
        .change(
            CHECKER_PINS,
            "pub const CON_RON_COMMIT: &str = \"89abcdef0123456789abcdef0123456789abcdef\";",
            "pub const CON_RON_COMMIT: &str ;",
        )
        .fails(&[
            "crates/krino-check/src/checker.rs:1: CON_RON_COMMIT: must be `pub const NAME: &str = \"...\";`",
        ]);
    // Comment line inserted between `=` and value is refused.
    Fixture::new()
        .change(
            CHECKER_PINS,
            "pub const LEANCHECKER_PARANOID_SHA256: &str =\n    \"5555555555555555555555555555555555555555555555555555555555555555\";",
            "pub const LEANCHECKER_PARANOID_SHA256: &str =\n    // \"5555555555555555555555555555555555555555555555555555555555555555\";\n    \"5555555555555555555555555555555555555555555555555555555555555555\";",
        )
        .fails(&[
            "crates/krino-check/src/checker.rs:3: LEANCHECKER_PARANOID_SHA256: must be a plain string literal",
        ]);
    // Line comment carrying the true value cannot mask a wrong constant.
    Fixture::new()
        .file(
            CHECKER_PINS,
            &format!(
                "// pub const CON_RON_COMMIT: &str = \"89abcdef0123456789abcdef0123456789abcdef\";\n{}",
                CHECKER_PINS_RS.replace(
                    "89abcdef0123456789abcdef0123456789abcdef",
                    "0000000000000000000000000000000000000000",
                )
            ),
        )
        .fails(&[
            "crates/krino-check/src/checker.rs:2: CON_RON_COMMIT: must be \"89abcdef0123456789abcdef0123456789abcdef\", matching toolchain/lean.toml",
        ]);
    // Shadow declarations in block comments, raw strings, or nested modules are refused.
    for (extra, expected_err) in [
        (
            "/*\npub const CON_RON_COMMIT: &str = \"89abcdef0123456789abcdef0123456789abcdef\";\n*/\n",
            "crates/krino-check/src/checker.rs:6: CON_RON_COMMIT: defined more than once",
        ),
        (
            "const DOC: &str = r#\"\npub const CON_RON_COMMIT: &str = \"89abcdef0123456789abcdef0123456789abcdef\";\n\"#;\n",
            "crates/krino-check/src/checker.rs:6: CON_RON_COMMIT: defined more than once",
        ),
        (
            "#[cfg(test)]\nmod shadow {\n    pub(crate) const CON_RON_COMMIT: &str = \"89abcdef0123456789abcdef0123456789abcdef\";\n}\n",
            "crates/krino-check/src/checker.rs:7: CON_RON_COMMIT: must appear only as a single `pub const CON_RON_COMMIT: &str = \"...\";`",
        ),
    ] {
        Fixture::new()
            .file(CHECKER_PINS, &format!("{CHECKER_PINS_RS}{extra}"))
            .fails(&[expected_err]);
    }
    // Non-`pub const ...: &str` forms paired with a block-comment true value are refused.
    for real_decl in [
        "pub(crate) const CON_RON_COMMIT: &str = \"0000000000000000000000000000000000000000\";",
        "pub static CON_RON_COMMIT: &str = \"0000000000000000000000000000000000000000\";",
        "pub const CON_RON_COMMIT: &'static str = \"0000000000000000000000000000000000000000\";",
    ] {
        let body = format!(
            "/*\npub const CON_RON_COMMIT: &str = \"89abcdef0123456789abcdef0123456789abcdef\";\n*/\n{}",
            CHECKER_PINS_RS.replace(
                "pub const CON_RON_COMMIT: &str = \"89abcdef0123456789abcdef0123456789abcdef\";",
                real_decl,
            )
        );
        Fixture::new().file(CHECKER_PINS, &body).fails(&[
            "crates/krino-check/src/checker.rs:4: CON_RON_COMMIT: must appear only as a single `pub const CON_RON_COMMIT: &str = \"...\";`",
        ]);
    }
    // Unrelated `pub const` constants (including prefix-sharing names, escapes, or repeated names in impl blocks) are allowed.
    Fixture::new()
        .file(
            CHECKER_PINS,
            &format!(
                "{CHECKER_PINS_RS}pub const CON_RON_COMMIT_SHORT: &str = \"89abcdef\";\npub const UNRELATED_ESCAPED: &str = \"a\\\"b\";\npub const UNRELATED_DUP: &str = \"x\";\npub const UNRELATED_DUP: &str = \"y\";\n"
            ),
        )
        .passes();
}

#[test]
fn the_last_day_is_six_months_after_the_release() {
    for until in ["2027-06-16", "2027-06-18"] {
        Fixture::new()
            .change(LOCK, "2027-06-17", until)
            .fails(&["toolchain/lean.toml:4: must be 2027-06-17, six months after the release"]);
    }
    for (released, until) in [
        ("2026-06-30", "2026-12-30"),
        ("2026-07-01", "2027-01-01"),
        ("2026-07-31", "2027-01-31"),
        ("2026-08-31", "2027-02-28"),
        ("2027-08-31", "2028-02-29"),
        ("2099-08-30", "2100-02-28"),
        ("1999-08-30", "2000-02-29"),
        ("2026-03-31", "2026-09-30"),
        ("2026-01-31", "2026-07-31"),
        ("2026-10-31", "2027-04-30"),
        ("2026-12-31", "2027-06-30"),
        ("2026-05-31", "2026-11-30"),
    ] {
        Fixture::new()
            .change(LOCK, "2026-12-17", released)
            .change(LOCK, "2027-06-17", until)
            .passes();
    }
}

#[test]
fn a_date_with_a_time_is_refused() {
    for (line, date) in [(3, "2026-12-17"), (4, "2027-06-17")] {
        for time in ["13:52:55Z", "13:52:55"] {
            Fixture::new()
                .change(LOCK, date, &format!("{date}T{time}"))
                .fails(&[&format!(
                    "toolchain/lean.toml:{line}: must be a date without a time"
                )]);
        }
    }
}

#[test]
fn a_patch_without_an_entry_and_an_entry_without_a_patch_are_refused() {
    Fixture::new()
        .file("engine/patches/0003-more.patch", &patch(&["src/a.cpp"]))
        .file("engine/patches/notes/README.md", "Notes.\n")
        .file("engine/Patches/0004-more.patch", &patch(&["src/a.cpp"]))
        .fails(&[
            "engine/Patches/0004-more.patch: has no [[patch]] entry in engine/patches.toml",
            "engine/patches/0003-more.patch: has no [[patch]] entry in engine/patches.toml",
            "engine/patches/notes/README.md: has no [[patch]] entry in engine/patches.toml",
        ]);
    Fixture::new()
        .without("engine/patches/0002-compiler-name.patch")
        .fails(&[
            "engine/patches.toml:8: engine/patches/0002-compiler-name.patch is missing or is not a UTF-8 file",
        ]);
    Fixture::new()
        .change(PATCHES, "0002-compiler-name", "0001-event-loop")
        .without("engine/patches/0002-compiler-name.patch")
        .fails(&[
            "engine/patches.toml:8: 0001-event-loop.patch: the entries must be in the order of their names",
        ]);
    Fixture::new()
        .change(PATCHES, "0002-compiler-name", "0000-compiler-name")
        .without("engine/patches/0002-compiler-name.patch")
        .file("engine/patches/0000-compiler-name.patch", &patch(&["src/a.cpp"]))
        .fails(&[
            "engine/patches.toml:8: 0000-compiler-name.patch: the entries must be in the order of their names",
        ]);
    // The third entry is after the first one and before the second.
    let third = LIST.lines().skip(6).collect::<Vec<_>>().join("\n");
    let third = third.replace("0002-compiler-name", "0001-more");
    Fixture::new()
        .file(PATCHES, &format!("{LIST}\n{third}\n"))
        .file("engine/patches/0001-more.patch", &patch(&["src/a.cpp"]))
        .fails(&[
            "engine/patches.toml:14: 0001-more.patch: the entries must be in the order of their names",
        ]);
}

#[test]
fn the_entry_of_a_patch_is_complete() {
    let (result, _) = Fixture::new()
        .change(PATCHES, "\"platform\"", "\"format\"")
        .check();
    let error = result.unwrap_err();
    assert!(
        error.starts_with("engine/patches.toml:3: unknown variant `format`"),
        "{error}"
    );
    Fixture::new()
        .change(PATCHES, "The system has no epoll.", " ")
        .change(PATCHES, "https://example.org/1", "")
        .fails(&[
            "engine/patches.toml:4: 0001-event-loop.patch: must not be empty",
            "engine/patches.toml:11: 0002-compiler-name.patch: must not be empty",
        ]);
    for name in [
        "0002-compiler-name.diff",
        "../patches/0002-compiler-name.patch",
        "notes/0002-compiler-name.patch",
        ".patch",
    ] {
        Fixture::new()
            .change(PATCHES, "0002-compiler-name.patch", name)
            .without("engine/patches/0002-compiler-name.patch")
            .fails(&[&format!(
                "engine/patches.toml:8: {name}: must be the name of a .patch file in engine/patches/"
            )]);
    }
}

#[test]
fn a_patch_to_a_protected_file_is_refused() {
    let path = "engine/patches/0002-compiler-name.patch";
    for file in [
        "src/Init.lean",
        "src/Init/Core.lean",
        "SRC/init/Core.lean",
        "src/Std.lean",
        "src/Std/A.lean",
        "src/Std/Data/A.lean",
    ] {
        Fixture::new()
            .file(path, &patch(&["src/CMakeLists.txt", file]))
            .fails(&[&format!(
                "{path}: changes {file}, a part of the core library, which needs a decision of the maintainers first"
            )]);
    }
    for file in ["stage0/src/CMakeLists.txt", "stage0/stdlib/Init.c"] {
        Fixture::new().file(path, &patch(&[file])).fails(&[&format!(
            "{path}: changes {file}, which upstream generates from the rest of the source"
        )]);
    }
}

#[test]
fn a_patch_with_another_kind_of_path_is_refused() {
    let path = "engine/patches/0002-compiler-name.patch";
    for file in [
        "./src/Init/Core.lean",
        "src/a/../Init.lean",
        "/src/Init.lean",
    ] {
        Fixture::new().file(path, &patch(&[file])).fails(&[&format!(
            "{path}: changes {file}, which is not a plain path"
        )]);
    }
}

#[test]
fn a_patch_that_renames_or_copies_a_file_is_refused() {
    let path = "engine/patches/0002-compiler-name.patch";
    let hunk = "--- a/src/Init/Core.lean\n+++ b/src/Core.lean\n@@ -1 +1 @@\n-first\n+second\n";
    for lines in [
        "rename from src/Init/Core.lean\nrename to src/Core.lean\n",
        "rename old src/Init/Core.lean\nrename new src/Core.lean\n",
        "copy from src/Init/Core.lean\ncopy to src/Core.lean\n",
        hunk,
    ] {
        let text = format!("diff --git a/src/Init/Core.lean b/src/Core.lean\n{lines}");
        Fixture::new().file(path, &text).fails(&[&format!(
            "{path}: renames or copies a file; docs/engine.md says how to make a patch"
        )]);
    }
    let rename = |from: &str, to: &str| {
        format!("diff --git a/{from} b/{to}\nrename from {from}\nrename to {to}\n")
    };
    let swap = rename("src/a.cpp", "src/b.cpp") + &rename("src/b.cpp", "src/a.cpp");
    Fixture::new().file(path, &swap).fails(&[&format!(
        "{path}: renames or copies a file; docs/engine.md says how to make a patch"
    )]);
}

#[test]
fn a_patch_in_another_form_is_refused() {
    let path = "engine/patches/0002-compiler-name.patch";
    let text = patch(&["src/a.cpp", "src/Init/Core.lean"]).replace("a/src/Init", "src/Init");
    Fixture::new()
        .file(path, &text.replace("b/src/Init", "src/Init"))
        .fails(&[&format!(
            "{path}:12: has no `a/` before the file; docs/engine.md says how to make a patch"
        )]);
    let change = "--- a/src/a.cpp\n+++ b/src/a.cpp\n@@ -1 +1 @@\n-first\n+second\n";
    let header = "diff --git a/src/a.cpp b/src/a.cpp\n";
    for (headers, text) in [
        (0, change.to_string()),
        (2, format!("{header}\n{header}{change}")),
    ] {
        Fixture::new().file(path, &text).fails(&[&format!(
            "{path}: has {headers} `diff --git` lines and 1 changed files; docs/engine.md says how to make a patch"
        )]);
    }
}

#[test]
fn a_binary_file_without_its_content_is_refused() {
    let path = "engine/patches/0002-compiler-name.patch";
    let text = "diff --git a/src/a.bin b/src/a.bin\nindex bdc955b..8835708 100644\n\
                Binary files a/src/a.bin and b/src/a.bin differ\n";
    Fixture::new().file(path, text).fails(&[&format!(
        "{path}:3: lacks the content of a binary file; docs/engine.md says how to make a patch"
    )]);
}

#[test]
fn a_new_file_and_a_quoted_name_pass() {
    let text = "diff --git a/src/new.cpp b/src/new.cpp\nnew file mode 100644\n--- /dev/null\n\
                +++ b/src/new.cpp\n@@ -0,0 +1,2 @@\n\
                +diff --git src/Init/Core.lean  \n+Binary files a and b differ\n\
                diff --git \"a/src/\\303\\251.cpp\" \"b/src/\\303\\251.cpp\"\n\
                old mode 100644\nnew mode 100755\n";
    Fixture::new()
        .file("engine/patches/0002-compiler-name.patch", text)
        .change(PATCHES, "\"build\"", "\"frontend\"")
        .passes();
}

#[test]
fn a_file_that_is_not_a_patch_is_refused() {
    let path = "engine/patches/0002-compiler-name.patch";
    // The last one stops in the middle, after a line with a space at its end.
    let cut = patch(&["src/a.cpp"])
        .replace("+second", "+second ")
        .replace("1,2 @@", "1,3 @@");
    for text in ["", "Nothing to apply.\n", &cut] {
        let (result, _) = Fixture::new().file(path, text).check();
        let error = result.unwrap_err();
        let expected = format!("{path}: git apply cannot read it: ");
        assert!(error.starts_with(&expected), "{error}");
        assert_eq!(error.lines().count(), 1, "{error}");
    }
}
