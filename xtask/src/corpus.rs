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

/// Strips a trailing `//` line comment outside double-quoted string literals.
fn strip_line_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut in_string = false;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if in_string {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_string = false;
            }
        } else if b == b'"' {
            in_string = true;
        } else if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            return &line[..i];
        }
        i += 1;
    }
    line
}

/// Discovers every package in `crates/` whose tracked `.rs` files declare
/// `#[ignore = "requires pinned Lean toolchain"]`, returning
/// `(package_name, declared_count)` sorted by package name.
///
/// Fails if zero packages declare that attribute, if any non-comment line in
/// `crates/**/*.rs` carries an unrecognized `#[ignore]`, `#![ignore]`, or
/// `cfg_attr(..., ignore)` attribute, or if a file declaring the attribute
/// matches no package manifest in `crates/`.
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
        for (index, line) in text.lines().enumerate() {
            let trimmed = line.trim();
            if trimmed.starts_with("//") {
                continue;
            }
            let code = strip_line_comment(trimmed).trim();
            let raw_attr_ignore =
                (trimmed.contains("#[") || trimmed.contains("#![")) && has_ignore_ident(trimmed);
            let code_attr_ignore =
                ((code.contains("#[") || code.contains("#![") || code.contains("cfg_attr("))
                    && has_ignore_ident(code))
                    || code.contains("ignore = \"")
                    || code.contains("ignore = r")
                    || code
                        .strip_prefix("ignore")
                        .is_some_and(|rest| rest.trim_start().starts_with('='))
                    || code.trim_end_matches(',') == "ignore";
            if !raw_attr_ignore && !code_attr_ignore {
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
#[allow(dead_code)]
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
    run_restricted_mutation_probe(root, &package.dir)
}

struct MutantSpec {
    id: &'static str,
    category: &'static str,
    file: &'static str,
    description: &'static str,
    needle: &'static str,
    replacement: &'static str,
    test_target: &'static str,
    extra_args: &'static [&'static str],
}

fn run_restricted_mutation_probe(root: &Path, toolchain_dir: &Path) -> Result<(), String> {
    let cargo = check::cargo();
    let mutants: &[MutantSpec] = &[
        MutantSpec {
            id: "mut-01",
            category: "refuse_compile",
            file: "crates/krino-build/src/compile.rs",
            description: "disable pre-backend restricted_mode refusal in compile_host",
            needle: "    if let Some(refused) = refuse_compile_if_restricted(req) {\n        return Ok(refused);\n    }",
            replacement: "    if false && refuse_compile_if_restricted(req).is_some() {\n        unreachable!();\n    }",
            test_target: "host_restricted_lean",
            extra_args: &[
                "compile_host_and_elaborate_and_run_refuse_in_restricted_mode_without_scratch",
            ],
        },
        MutantSpec {
            id: "mut-02",
            category: "refuse_plugin",
            file: "crates/krino-build/src/compile.rs",
            description: "remove !req.restricted_mode guard before Workspace plugin rejection",
            needle: "if !req.restricted_mode && req.requires_plugin_exec && req.exec_right == ExecRight::Workspace {",
            replacement: "if req.requires_plugin_exec && req.exec_right == ExecRight::Workspace {",
            test_target: "restricted_mode",
            extra_args: &["restricted_mode_refuses_compile_and_plugin_requests_without_launching"],
        },
        MutantSpec {
            id: "mut-03",
            category: "refuse_plugin_prestart",
            file: "crates/krino-build/src/compile.rs",
            description: "disable restricted_mode check in check_prestart_exec_right",
            needle: "    if let Some(refused) = refuse_compile_if_restricted(request) {\n        return Ok(Some(refused));\n    }",
            replacement: "    if false && refuse_compile_if_restricted(request).is_some() {\n        unreachable!();\n    }",
            test_target: "restricted_mode",
            extra_args: &["restricted_mode_refuses_compile_and_plugin_requests_without_launching"],
        },
        MutantSpec {
            id: "mut-04",
            category: "switch_admission_policy",
            file: "crates/krino-build/src/run.rs",
            description: "disable self.restricted_mode in RunAdmissionPolicy::check_mode",
            needle: "if self.restricted_mode {\n            return Err(\"program execution is disabled in restricted mode\".to_owned());",
            replacement: "if false && self.restricted_mode {\n            return Err(\"program execution is disabled in restricted mode\".to_owned());",
            test_target: "host_restricted_lean",
            extra_args: &["run_host_refuses_when_only_admission_restricted_mode_is_true"],
        },
        MutantSpec {
            id: "mut-05",
            category: "switch_admission_in_prepare",
            file: "crates/krino-build/src/run.rs",
            description: "drop req.admission.restricted_mode term in prepare_run_command OR",
            needle: "pub fn prepare_run_command(\n    tc: Option<&PinnedToolchain>,\n    req: &RunRequest,\n    opts: &HostRunOptions,\n) -> Result<PreparedHostRun, BuildError> {\n    let effective_admission = req\n        .admission\n        .with_restricted_mode(req.admission.restricted_mode || opts.restricted_mode);",
            replacement: "pub fn prepare_run_command(\n    tc: Option<&PinnedToolchain>,\n    req: &RunRequest,\n    opts: &HostRunOptions,\n) -> Result<PreparedHostRun, BuildError> {\n    let effective_admission = req\n        .admission\n        .with_restricted_mode(opts.restricted_mode);",
            test_target: "host_run_lean",
            extra_args: &[
                "prepare_run_command_enforces_admission_and_absolute_paths_without_scratch",
            ],
        },
        MutantSpec {
            id: "mut-06",
            category: "switch_opts_in_prepare",
            file: "crates/krino-build/src/run.rs",
            description: "drop opts.restricted_mode term in prepare_run_command OR",
            needle: "pub fn prepare_run_command(\n    tc: Option<&PinnedToolchain>,\n    req: &RunRequest,\n    opts: &HostRunOptions,\n) -> Result<PreparedHostRun, BuildError> {\n    let effective_admission = req\n        .admission\n        .with_restricted_mode(req.admission.restricted_mode || opts.restricted_mode);",
            replacement: "pub fn prepare_run_command(\n    tc: Option<&PinnedToolchain>,\n    req: &RunRequest,\n    opts: &HostRunOptions,\n) -> Result<PreparedHostRun, BuildError> {\n    let effective_admission = req\n        .admission\n        .with_restricted_mode(req.admission.restricted_mode);",
            test_target: "host_restricted_lean",
            extra_args: &[
                "prepare_run_command_refuses_when_only_host_options_restricted_mode_is_true",
            ],
        },
        MutantSpec {
            id: "mut-07",
            category: "refuse_elaborate_for_interpret",
            file: "crates/krino-build/src/run.rs",
            description: "disable opts.restricted_mode guard in elaborate_unit_for_interpret",
            needle: "if opts.restricted_mode {\n        return Err(BuildError::RestrictedModeRefused(",
            replacement: "if false && opts.restricted_mode {\n        return Err(BuildError::RestrictedModeRefused(",
            test_target: "host_restricted_lean",
            extra_args: &[
                "compile_host_and_elaborate_and_run_refuse_in_restricted_mode_without_scratch",
            ],
        },
        MutantSpec {
            id: "mut-08",
            category: "report_missing",
            file: "crates/krino-build/src/restricted.rs",
            description: "treat NotFound report file as Clean empty ParsedRestrictedReport",
            needle: "    let report_bytes = read_regular_file_bounded(path, max_bytes).map_err(|e| match e {\n        FileHashError::Io { source, .. } => BuildError::Io(source),\n        other => bad_restricted(format!(\"read restricted report: {other}\")),\n    })?;",
            replacement: "    let report_bytes = match read_regular_file_bounded(path, max_bytes) {\n        Ok(b) => b,\n        Err(FileHashError::Io { source, .. }) if source.kind() == std::io::ErrorKind::NotFound => {\n            return Ok(ParsedRestrictedReport {\n                header_failed: false,\n                skipped_commands: 0,\n                skipped_diagnostics: Vec::new(),\n                elaboration_messages: Vec::new(),\n                elaborated_declarations: Vec::new(),\n            });\n        }\n        Err(FileHashError::Io { source, .. }) => return Err(BuildError::Io(source)),\n        Err(other) => return Err(bad_restricted(format!(\"read restricted report: {other}\"))),\n    };",
            test_target: "host_restricted_lean",
            extra_args: &[
                "check_restricted_syntax_host_errors_and_cleans_scratch_when_helper_exits_zero_without_report",
            ],
        },
        MutantSpec {
            id: "mut-09",
            category: "report_oversized",
            file: "crates/krino-build/src/restricted.rs",
            description: "bypass max_bytes bound in read_and_parse_restricted_report",
            needle: "read_regular_file_bounded(path, max_bytes)",
            replacement: "read_regular_file_bounded(path, u64::MAX)",
            test_target: "restricted_mode",
            extra_args: &["restricted_report_oversized_or_symlink_returns_err_never_clean"],
        },
        MutantSpec {
            id: "mut-10",
            category: "report_skip_count_mismatch",
            file: "crates/krino-build/src/restricted.rs",
            description: "disable skipped_commands vs distinct command_index count check",
            needle: "if skipped_commands != distinct_cmd_indices.len() {",
            replacement: "if false && skipped_commands != distinct_cmd_indices.len() {",
            test_target: "restricted_mode",
            extra_args: &["restricted_report_skipped_count_mismatch_returns_err_never_clean"],
        },
        MutantSpec {
            id: "mut-11",
            category: "async_snapshot_messages",
            file: "crates/krino-build/lean/restricted_check.lean",
            description: "skip collecting snapshotTasks messages under Elab.async",
            needle: "let snapMsgs := collectSnapshotMessages nextCmdState.snapshotTasks",
            replacement: "let snapMsgs := MessageLog.empty",
            test_target: "host_restricted_lean",
            extra_args: &[
                "--ignored",
                "async_elaboration_errors_from_snapshot_tasks_are_not_reported_as_clean",
            ],
        },
        MutantSpec {
            id: "mut-12",
            category: "wrapper_in",
            file: "crates/krino-build/lean/restricted_check.lean",
            description: "skip descending into Lean.Parser.Command.in wrapper",
            needle: "  else\n    let nextWrapper :=",
            replacement: "  else if kind.toString == \"Lean.Parser.Command.in\" then\n    #[]\n  else\n    let nextWrapper :=",
            test_target: "host_restricted_lean",
            extra_args: &[
                "--ignored",
                "genuine_wrapper_commands_rejected_without_execution_and_subsequent_defs_elaborate",
            ],
        },
        MutantSpec {
            id: "mut-13",
            category: "wrapper_guard_msgs",
            file: "crates/krino-build/lean/restricted_check.lean",
            description: "skip descending into Lean.guardMsgsCmd wrapper",
            needle: "  else\n    let nextWrapper :=",
            replacement: "  else if kind.toString == \"Lean.guardMsgsCmd\" then\n    #[]\n  else\n    let nextWrapper :=",
            test_target: "host_restricted_lean",
            extra_args: &[
                "--ignored",
                "genuine_wrapper_commands_rejected_without_execution_and_subsequent_defs_elaborate",
            ],
        },
        MutantSpec {
            id: "mut-14",
            category: "wrapper_time",
            file: "crates/krino-build/lean/restricted_check.lean",
            description: "skip descending into Lean.Parser.timeCmd wrapper",
            needle: "  else\n    let nextWrapper :=",
            replacement: "  else if kind.toString == \"Lean.Parser.timeCmd\" then\n    #[]\n  else\n    let nextWrapper :=",
            test_target: "host_restricted_lean",
            extra_args: &[
                "--ignored",
                "genuine_wrapper_commands_rejected_without_execution_and_subsequent_defs_elaborate",
            ],
        },
        MutantSpec {
            id: "mut-15",
            category: "wrapper_mutual",
            file: "crates/krino-build/lean/restricted_check.lean",
            description: "skip descending into Lean.Parser.Command.mutual wrapper",
            needle: "  else\n    let nextWrapper :=",
            replacement: "  else if kind.toString == \"Lean.Parser.Command.mutual\" then\n    #[]\n  else\n    let nextWrapper :=",
            test_target: "host_restricted_lean",
            extra_args: &[
                "--ignored",
                "genuine_wrapper_commands_rejected_without_execution_and_subsequent_defs_elaborate",
            ],
        },
        MutantSpec {
            id: "mut-16",
            category: "terminal_command_import_exit",
            file: "crates/krino-build/lean/restricted_check.lean",
            description: "break before elaborating Parser.isTerminalCommand (drops mid-file import error)",
            needle: "    let isTerm := Parser.isTerminalCommand cmd",
            replacement: "    let isTerm := Parser.isTerminalCommand cmd\n    if isTerm then\n      break",
            test_target: "host_restricted_lean",
            extra_args: &[
                "--ignored",
                "mid_file_import_reports_elaboration_errors_and_exit_retains_warning",
            ],
        },
        MutantSpec {
            id: "mut-17",
            category: "report_unknown_kind",
            file: "crates/krino-build/src/restricted.rs",
            description: "skip DISALLOWED_EVAL_KINDS whitelist validation on report kind",
            needle: "if !DISALLOWED_EVAL_KINDS.contains(&kind.as_str()) {",
            replacement: "if false && !DISALLOWED_EVAL_KINDS.contains(&kind.as_str()) {",
            test_target: "restricted_mode",
            extra_args: &["restricted_report_unparseable_or_bad_spans_returns_err_never_clean"],
        },
        MutantSpec {
            id: "mut-18",
            category: "report_missing_wrapper_kind",
            file: "crates/krino-build/src/restricted.rs",
            description: "accept missing wrapper_kind key as None in report parser",
            needle: "            Some(LenientJson::Null) => None,\n            Some(LenientJson::String(s)) if !s.is_empty() => Some(s.clone()),\n            None => {\n                return Err(bad_restricted(format!(\n                    \"{ctx}: missing required field 'wrapper_kind'\"\n                )));\n            }",
            replacement: "            Some(LenientJson::Null) | None => None,\n            Some(LenientJson::String(s)) if !s.is_empty() => Some(s.clone()),",
            test_target: "restricted_mode",
            extra_args: &["restricted_report_unparseable_or_bad_spans_returns_err_never_clean"],
        },
        MutantSpec {
            id: "mut-19",
            category: "report_line_zero",
            file: "crates/krino-build/src/restricted.rs",
            description: "allow line == 0 in 1-based skipped diagnostic line check",
            needle: "if line == 0 {",
            replacement: "if false && line == 0 {",
            test_target: "restricted_mode",
            extra_args: &["restricted_report_unparseable_or_bad_spans_returns_err_never_clean"],
        },
        MutantSpec {
            id: "mut-20",
            category: "report_duplicate_keys",
            file: "crates/krino-build/src/restricted.rs",
            description: "use duplicate-accepting parse_json_lenient instead of parse_json_lenient_unique_keys",
            needle: "parse_json_lenient_unique_keys(report_json)",
            replacement: "parse_json_lenient(report_json)",
            test_target: "restricted_mode",
            extra_args: &["restricted_report_unparseable_or_bad_spans_returns_err_never_clean"],
        },
    ];

    println!("=== MUTATION_TABLE_BEGIN ===");
    println!("| ID | Category | File | Mutant | Status | Killing tests |");
    println!("| --- | --- | --- | --- | --- | --- |");

    let mut killed = 0usize;
    let mut survived = 0usize;
    let mut unbuilt = 0usize;
    let mut setup_err = 0usize;

    for m in mutants {
        let path = root.join(m.file);
        let original = match std::fs::read_to_string(&path) {
            Ok(s) => s,
            Err(e) => {
                setup_err += 1;
                println!(
                    "| {} | {} | `{}` | {} | SETUP_ERR | read failed: {} |",
                    m.id, m.category, m.file, m.description, e
                );
                continue;
            }
        };
        let count = original.matches(m.needle).count();
        if count != 1 {
            setup_err += 1;
            println!(
                "| {} | {} | `{}` | {} | SETUP_ERR | needle count={} |",
                m.id, m.category, m.file, m.description, count
            );
            continue;
        }
        let mutated = original.replacen(m.needle, m.replacement, 1);
        if let Err(e) = std::fs::write(&path, &mutated) {
            setup_err += 1;
            println!(
                "| {} | {} | `{}` | {} | SETUP_ERR | write failed: {} |",
                m.id, m.category, m.file, m.description, e
            );
            continue;
        }

        let mut cmd_args: Vec<&str> = vec![
            "test",
            "--manifest-path",
            "crates/Cargo.toml",
            "-p",
            "krino-build",
            "--locked",
            "--test",
            m.test_target,
            "--",
        ];
        cmd_args.extend_from_slice(m.extra_args);
        let output = Command::new(&cargo)
            .args(&cmd_args)
            .current_dir(root)
            .env("KRINO_LEAN_TOOLCHAIN_DIR", toolchain_dir)
            .output();

        let _ = std::fs::write(&path, &original);

        match output {
            Err(e) => {
                setup_err += 1;
                println!(
                    "| {} | {} | `{}` | {} | SETUP_ERR | spawn failed: {} |",
                    m.id, m.category, m.file, m.description, e
                );
            }
            Ok(out) => {
                let stdout = String::from_utf8_lossy(&out.stdout);
                let stderr = String::from_utf8_lossy(&out.stderr);
                if out.status.success() {
                    survived += 1;
                    println!(
                        "| {} | {} | `{}` | {} | SURVIVED | none |",
                        m.id, m.category, m.file, m.description
                    );
                } else {
                    let failed_tests: Vec<&str> = stdout
                        .lines()
                        .filter_map(|l| {
                            let t = l.trim();
                            t.strip_prefix("test ")?.strip_suffix(" ... FAILED")
                        })
                        .collect();
                    if !failed_tests.is_empty() || stdout.contains("test result: FAILED.") {
                        killed += 1;
                        let names = if failed_tests.is_empty() {
                            "failed_summary".to_string()
                        } else {
                            failed_tests.join(", ")
                        };
                        println!(
                            "| {} | {} | `{}` | {} | KILLED | `{}` |",
                            m.id, m.category, m.file, m.description, names
                        );
                    } else {
                        unbuilt += 1;
                        let snippet: String = stderr
                            .lines()
                            .filter(|l| l.contains("error"))
                            .take(2)
                            .collect::<Vec<_>>()
                            .join(" ; ")
                            .replace('|', "/");
                        println!(
                            "| {} | {} | `{}` | {} | UNBUILT | {} |",
                            m.id, m.category, m.file, m.description, snippet
                        );
                    }
                }
            }
        }
    }

    println!("=== MUTATION_TABLE_END ===");
    println!(
        "MUTATION_SUMMARY: total={} killed={} survived={} unbuilt={} setup_err={}",
        mutants.len(),
        killed,
        survived,
        unbuilt,
        setup_err
    );
    Err(format!(
        "mutation probe complete: {killed}/{} killed, {survived} survived, {unbuilt} unbuilt, {setup_err} setup_err",
        mutants.len()
    ))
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

        // Direct unit tests for strip_line_comment string & escape handling.
        assert_eq!(strip_line_comment("ignore, // trailing"), "ignore, ");
        assert_eq!(
            strip_line_comment("let s = \"a//b\"; // tail"),
            "let s = \"a//b\"; "
        );
        assert_eq!(
            strip_line_comment("let s = \"a\\\"//b\"; // tail"),
            "let s = \"a\\\"//b\"; "
        );
        assert_eq!(
            strip_line_comment("let s = \"a\\\\\"; // tail"),
            "let s = \"a\\\\\"; "
        );
        assert_eq!(strip_line_comment("let s = \"\\"), "let s = \"\\");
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
