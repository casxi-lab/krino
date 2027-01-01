#![forbid(unsafe_code)]

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

#[derive(Clone, Copy)]
enum Suite {
    ExportUnit,
    LeanPipeline,
}

struct Mutant {
    id: &'static str,
    file: &'static str,
    suite: Suite,
    old: &'static str,
    new: &'static str,
    why: &'static str,
}

const MUTANTS: &[Mutant] = &[
    Mutant {
        id: "fm01",
        file: "crates/krino-export/src/runner.rs",
        suite: Suite::ExportUnit,
        old: "    if unconsumed && layer.backend().record(job_id).is_some() {",
        new: "    if false && unconsumed && layer.backend().record(job_id).is_some() {",
        why: "force unwired ExportDispatch record check false",
    },
    Mutant {
        id: "fm02",
        file: "crates/krino-export/src/runner.rs",
        suite: Suite::ExportUnit,
        old: "    check_cancelled(cancel, final_side)?;",
        new: "    let _ = final_side;",
        why: "remove pre-seal cancellation check before seal_export_bundle",
    },
    Mutant {
        id: "fm03",
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        suite: Suite::ExportUnit,
        old: "    out.push_str(&tail_s[tail_start..]);",
        new: "    let _ = (&tail_s, tail_start);",
        why: "drop tail slice in worker drain_bounded",
    },
    Mutant {
        id: "fm04",
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        suite: Suite::ExportUnit,
        old: "const WORKER_DIAG_HEADROOM: usize = 2048;",
        new: "const WORKER_DIAG_HEADROOM: usize = 0;",
        why: "remove diagnostic prefix headroom in worker caps",
    },
    Mutant {
        id: "fm05",
        file: "crates/krino-export/src/runner.rs",
        suite: Suite::ExportUnit,
        old: "    if let Some(pe) = rec\n        .handoff_report\n        .as_ref()\n        .and_then(|h| h.protocol_error.as_deref())\n    {\n        push_line(&mut combined, format!(\"protocol_error: {pe}\").as_bytes());\n    }",
        new: "    if false && rec.handoff_report.is_some() {\n        push_line(&mut combined, b\"\");\n    }",
        why: "omit protocol_error from runner diagnostics",
    },
    Mutant {
        id: "fm06",
        file: "crates/krino-export/lean/extract_proof_spans.lean",
        suite: Suite::LeanPipeline,
        old: "    allMessages := allMessages ++ parseMessages",
        new: "    let _ := parseMessages",
        why: "drop parseMessages accumulation across commands in span extractor",
    },
    Mutant {
        id: "fm07",
        file: "crates/krino-export/lean/extract_proof_spans.lean",
        suite: Suite::LeanPipeline,
        old: "                  match declVal.getPos? (canonicalOnly := true), declVal.getTailPos? (canonicalOnly := true) with",
        new: "                  let endPos? := if declVal.getKind == ``Lean.Parser.Command.declValSimple then declVal[1].getTailPos? (canonicalOnly := true) else declVal.getTailPos? (canonicalOnly := true)\n                  match declVal.getPos? (canonicalOnly := true), endPos? with",
        why: "truncate declValSimple span end at declVal[1] leaving trailing where/termination_by clauses",
    },
];

enum Verdict {
    Killed,
    Survived,
    Timeout,
    NotBuilt,
    Error,
}

impl Verdict {
    fn as_str(&self) -> &'static str {
        match self {
            Self::Killed => "KILLED",
            Self::Survived => "SURVIVED",
            Self::Timeout => "TIMEOUT",
            Self::NotBuilt => "NOT_BUILT",
            Self::Error => "ERROR",
        }
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn run_suite(
    work: &Path,
    target_dir: &Path,
    suite: Suite,
    timeout_secs: Option<u64>,
) -> (Verdict, String) {
    let cargo_bin = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let cargo_args: &[&str] = match suite {
        Suite::ExportUnit => &[
            "test",
            "--manifest-path",
            "crates/Cargo.toml",
            "-p",
            "krino-export",
            "--locked",
            "--offline",
            "--test",
            "export_unit",
            "--",
            "--no-fail-fast",
        ],
        Suite::LeanPipeline => &[
            "test",
            "--manifest-path",
            "crates/Cargo.toml",
            "-p",
            "krino-export",
            "--locked",
            "--offline",
            "--test",
            "leanexport_pipeline",
            "pinned_corpus_and_syntax_fixtures_end_to_end_dual_seal_and_name_edges",
            "--",
            "--ignored",
            "--exact",
        ],
    };

    let mut cmd = if cfg!(target_os = "linux")
        && let Some(secs) = timeout_secs
    {
        let mut c = Command::new("timeout");
        c.args(["-k", "2", &secs.to_string()]);
        c.arg(&cargo_bin);
        c.args(cargo_args);
        c
    } else {
        let mut c = Command::new(&cargo_bin);
        c.args(cargo_args);
        c
    };

    let output = cmd
        .current_dir(work)
        .env("CARGO_TARGET_DIR", target_dir)
        .output()
        .expect("spawn cargo test");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);

    if output.status.code() == Some(124) {
        return (Verdict::Timeout, "timeout-124".to_owned());
    }
    if stderr.contains("could not compile") || stderr.contains("error[E") {
        let detail = stderr
            .lines()
            .find(|line| line.starts_with("error"))
            .unwrap_or("compile error")
            .to_owned();
        return (Verdict::NotBuilt, detail);
    }
    if output.status.success() {
        return (Verdict::Survived, String::new());
    }
    let failed_tests: Vec<&str> = stdout
        .lines()
        .filter_map(|line| {
            let rest = line.strip_prefix("test ")?;
            let name = rest.strip_suffix(" ... FAILED")?;
            Some(name)
        })
        .collect();
    if !failed_tests.is_empty() {
        let panic_excerpt: String = stdout
            .lines()
            .skip_while(|l| !l.contains("panicked at"))
            .take(8)
            .map(str::trim)
            .collect::<Vec<_>>()
            .join(" | ");
        let detail = if panic_excerpt.is_empty() {
            failed_tests.join(",")
        } else {
            format!("{} :: {}", failed_tests.join(","), panic_excerpt)
        };
        return (Verdict::Killed, detail);
    }
    let tail = |s: &str| -> String {
        let mut chars: Vec<char> = s.chars().rev().take(200).collect();
        chars.reverse();
        chars.into_iter().collect()
    };
    let combined = format!(
        "status={} stderr={:?} stdout_tail={:?}",
        output.status,
        tail(&stderr),
        tail(&stdout),
    );
    (Verdict::Error, combined)
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn run_export_and_span_extractor_targeted_mutations() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let root = repo_root();
        let work =
            std::env::temp_dir().join(format!("krino-export-mut3-probe-{}", std::process::id()));
        let _ = fs::remove_dir_all(&work);
        let clone = Command::new("git")
            .args(["clone", "--quiet", "--shared"])
            .arg(&root)
            .arg(&work)
            .status()
            .expect("git clone");
        assert!(clone.success(), "git clone failed");
        let target_dir = work.join("mut-target");

        for (label, suite) in [
            ("export_unit", Suite::ExportUnit),
            ("lean_pipeline", Suite::LeanPipeline),
        ] {
            let t0 = Instant::now();
            let (base, detail) = run_suite(&work, &target_dir, suite, None);
            let _ = writeln!(
                std::io::stderr(),
                "BASELINE\t{label}\t{}\t{:.1}s\t{detail}",
                base.as_str(),
                t0.elapsed().as_secs_f32()
            );
            assert!(
                matches!(base, Verdict::Survived),
                "baseline {label} failed: {} ({detail})",
                base.as_str()
            );
        }

        let mut killed = 0usize;
        let mut survived = 0usize;
        let mut timed_out = 0usize;
        let mut not_built = 0usize;
        let mut errored = 0usize;
        let mut lines = Vec::new();
        let started_all = Instant::now();

        for mutant in MUTANTS {
            let path = work.join(mutant.file);
            let original = fs::read_to_string(&path)
                .unwrap_or_else(|err| panic!("{}: read {}: {err}", mutant.id, mutant.file));
            let occurrences = original.matches(mutant.old).count();
            assert_eq!(
                occurrences, 1,
                "{}: expected 1 occurrence in {}, found {occurrences}",
                mutant.id, mutant.file
            );
            let mutated = original.replacen(mutant.old, mutant.new, 1);
            fs::write(&path, &mutated).expect("write mutated file");
            let started = Instant::now();
            let timeout_secs = match mutant.suite {
                Suite::ExportUnit => 60,
                Suite::LeanPipeline => 180,
            };
            let (verdict, detail) = run_suite(&work, &target_dir, mutant.suite, Some(timeout_secs));
            fs::write(&path, &original).expect("restore original file");
            let elapsed = started.elapsed().as_secs_f32();
            match verdict {
                Verdict::Killed => killed += 1,
                Verdict::Survived => survived += 1,
                Verdict::Timeout => timed_out += 1,
                Verdict::NotBuilt => not_built += 1,
                Verdict::Error => errored += 1,
            }
            let line = format!(
                "{}\t{}\t{:.1}s\t{}\t{}\t{}",
                mutant.id,
                verdict.as_str(),
                elapsed,
                mutant.file,
                mutant.why,
                detail
            );
            let _ = writeln!(std::io::stderr(), "{line}");
            lines.push(line);
        }

        let _ = fs::remove_dir_all(&work);
        let summary = format!(
            "TOTAL={} KILLED={} SURVIVED={} TIMEOUT={} NOT_BUILT={} ERROR={} ELAPSED={:.1}s",
            MUTANTS.len(),
            killed,
            survived,
            timed_out,
            not_built,
            errored,
            started_all.elapsed().as_secs_f32()
        );
        let _ = writeln!(std::io::stderr(), "{summary}");
        panic!(
            "\nTARGETED_MUTATION_PROBE_REPORT_START\n{summary}\n{}\nTARGETED_MUTATION_PROBE_REPORT_END\n",
            lines.join("\n")
        );
    }
}
