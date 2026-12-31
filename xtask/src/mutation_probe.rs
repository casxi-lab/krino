//! Temporary single-point mutation probe for multi-workspace checks.

use std::fmt::Write;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

use crate::check;
use crate::repo;

struct Mutant {
    id: &'static str,
    file: &'static str,
    old: &'static str,
    new: &'static str,
}

const MUTANTS: [Mutant; 8] = [
    Mutant {
        id: "root_filter_bypass",
        file: "xtask/src/deps.rs",
        old: ".filter(|other| root.as_deref() == Some(other.path))",
        new: ".filter(|_| root.is_some())",
    },
    Mutant {
        id: "root_filter_inverted",
        file: "xtask/src/deps.rs",
        old: ".filter(|other| root.as_deref() == Some(other.path))",
        new: ".filter(|other| root.as_deref() != Some(other.path))",
    },
    Mutant {
        id: "workspaces_drop_crates",
        file: "xtask/src/check.rs",
        old: "pub const WORKSPACES: [&str; 2] = [\"xtask\", \"crates\"];",
        new: "pub const WORKSPACES: [&str; 1] = [\"xtask\"];",
    },
    Mutant {
        id: "workspaces_dup_xtask",
        file: "xtask/src/check.rs",
        old: "pub const WORKSPACES: [&str; 2] = [\"xtask\", \"crates\"];",
        new: "pub const WORKSPACES: [&str; 2] = [\"xtask\", \"xtask\"];",
    },
    Mutant {
        id: "workspace_of_xtask_only",
        file: "xtask/src/deps.rs",
        old: "path.strip_prefix(dir)",
        new: "{ let _ = dir; path.strip_prefix(\"xtask\") }",
    },
    Mutant {
        id: "check_files_no_workspace_filter",
        file: "xtask/src/deps.rs",
        old: ".filter(move |manifest| workspace_of(manifest.path) == Some(dir))",
        new: ".filter(move |manifest| workspace_of(manifest.path).is_some())",
    },
    Mutant {
        id: "lock_register_first_workspace_only",
        file: "xtask/src/deps.rs",
        old: "        if !workspaces\n            .iter()\n            .any(|workspace| workspace.held.contains(&package))",
        new: "        if !workspaces\n            .iter()\n            .take(1)\n            .any(|workspace| workspace.held.contains(&package))",
    },
    Mutant {
        id: "check_lock_names_all_workspaces",
        file: "xtask/src/deps.rs",
        old: "        let names = own()\n            .filter_map(|manifest| manifest.package.as_deref())\n            .collect();",
        new: "        let names = manifests\n            .iter()\n            .filter_map(|manifest| manifest.package.as_deref())\n            .collect();",
    },
];

fn run_suite(work: &Path, target_dir: &Path) -> (bool, bool, Vec<String>, String) {
    let output = Command::new(check::cargo())
        .args([
            "test",
            "--locked",
            "--manifest-path",
            "xtask/Cargo.toml",
            "--",
            "deps::",
            "check::",
            "--skip",
            "mutation_probe",
        ])
        .current_dir(work)
        .env("CARGO_TARGET_DIR", target_dir)
        .env("CARGO_TERM_COLOR", "never")
        .output()
        .expect("run cargo test");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let compiled = stdout.contains("test result:")
        && !stderr.contains("could not compile")
        && !stdout.contains("could not compile");
    let failed: Vec<String> = stdout
        .lines()
        .filter(|line| line.starts_with("test ") && line.ends_with("FAILED"))
        .filter_map(|line| line.split_whitespace().nth(1).map(str::to_string))
        .collect();
    let summary = stdout
        .lines()
        .find(|line| line.starts_with("test result:"))
        .map(str::to_string)
        .unwrap_or_else(|| {
            stderr
                .lines()
                .filter(|line| line.starts_with("error"))
                .take(3)
                .collect::<Vec<_>>()
                .join(" | ")
        });
    (compiled, output.status.success(), failed, summary)
}

#[test]
fn z_probe_workspace_mutations() {
    let root = repo::root();
    let probe_dir = root
        .join("target")
        .join(format!("mutation-probe-{}", std::process::id()));
    let work = probe_dir.join("work");
    let target_dir = probe_dir.join("target");
    let _ = fs::remove_dir_all(&probe_dir);
    fs::create_dir_all(&probe_dir).expect("create probe dir");

    let clone = repo::git(&root)
        .args(["clone", "--quiet", "--no-hardlinks"])
        .arg(&root)
        .arg(&work)
        .output()
        .expect("clone repo");
    assert!(
        clone.status.success(),
        "clone failed: {}",
        String::from_utf8_lossy(&clone.stderr)
    );

    let mut report = String::new();
    let t0 = Instant::now();
    let (base_compiled, base_passed, base_failed, base_summary) = run_suite(&work, &target_dir);
    let _ = writeln!(
        report,
        "BASE compiled={base_compiled} passed={base_passed} elapsed_ms={} summary={base_summary:?} failed={base_failed:?}",
        t0.elapsed().as_millis()
    );

    let mut killed = 0usize;
    let mut survived = 0usize;
    let mut not_built = 0usize;
    let mut bad = 0usize;

    for mutant in &MUTANTS {
        let path = work.join(mutant.file);
        let orig = fs::read_to_string(&path).expect("read target file");
        let count = orig.matches(mutant.old).count();
        if count != 1 {
            bad += 1;
            let _ = writeln!(
                report,
                "MUTANT id={} file={} unique_match=false count={count} outcome=BAD_MUTANT",
                mutant.id, mutant.file
            );
            continue;
        }
        let mutated = orig.replacen(mutant.old, mutant.new, 1);
        fs::write(&path, mutated).expect("write mutated file");
        let started = Instant::now();
        let (compiled, passed, failed, summary) = run_suite(&work, &target_dir);
        fs::write(&path, orig).expect("restore original file");
        let outcome = if !compiled {
            not_built += 1;
            "NOT_BUILT"
        } else if !passed && !failed.is_empty() {
            killed += 1;
            "KILLED"
        } else {
            survived += 1;
            "SURVIVED"
        };
        let _ = writeln!(
            report,
            "MUTANT id={} file={} unique_match=true compiled={compiled} outcome={outcome} elapsed_ms={} failed={failed:?} summary={summary:?}",
            mutant.id,
            mutant.file,
            started.elapsed().as_millis()
        );
    }

    let _ = writeln!(
        report,
        "SUMMARY base_passed={base_passed} total={} killed={killed} survived={survived} not_built={not_built} bad={bad}",
        MUTANTS.len()
    );
    let _ = fs::remove_dir_all(&probe_dir);
    panic!("MUTATION_PROBE_REPORT\n{report}");
}
