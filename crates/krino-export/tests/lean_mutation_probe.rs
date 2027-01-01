#![forbid(unsafe_code)]

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

struct LeanMutant {
    id: &'static str,
    old: &'static str,
    new: &'static str,
    why: &'static str,
}

const LEAN_FILE: &str = "crates/krino-export/lean/extract_proof_spans.lean";

const LEAN_MUTANTS: &[LeanMutant] = &[
    LeanMutant {
        id: "lm01",
        old: "      | some hb => pure (Options.empty.set `maxHeartbeats hb)",
        new: "      | some _ => pure Options.empty",
        why: "ignore maxHeartbeats option argument in span extractor",
    },
    LeanMutant {
        id: "lm02",
        old: "                  match declVal.getPos? (canonicalOnly := true), declVal.getTailPos? (canonicalOnly := true) with",
        new: "                  match declVal.getPos? (canonicalOnly := true), declVal[1].getTailPos? (canonicalOnly := true) with",
        why: "truncate extracted span end at declVal[1] instead of full declVal",
    },
    LeanMutant {
        id: "lm03",
        old: "  if allMessages.hasErrors then",
        new: "  if cmdState.messages.hasErrors then",
        why: "check per-command messages instead of accumulated allMessages at exit",
    },
    LeanMutant {
        id: "lm04",
        old: "  else if stx.getKind == ``Lean.Parser.Command.mutual then",
        new: "  else if false && stx.getKind == ``Lean.Parser.Command.mutual then",
        why: "disable mutual block recursion in collectDeclNodes",
    },
    LeanMutant {
        id: "lm05",
        old: "  else if stx.getKind == ``Lean.Parser.Command.in then",
        new: "  else if false && stx.getKind == ``Lean.Parser.Command.in then",
        why: "disable `... in` command wrapper recursion in collectDeclNodes",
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

fn run_lean_pipeline(
    work: &Path,
    target_dir: &Path,
    timeout_secs: Option<u64>,
) -> (Verdict, String) {
    let cargo_bin = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let cargo_args: &[&str] = &[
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
    ];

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
            .take(5)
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
fn run_lean_span_extractor_single_point_mutations() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let root = repo_root();
        let work =
            std::env::temp_dir().join(format!("krino-lean-mut-probe-{}", std::process::id()));
        let _ = fs::remove_dir_all(&work);
        let clone = Command::new("git")
            .args(["clone", "--quiet", "--shared"])
            .arg(&root)
            .arg(&work)
            .status()
            .expect("git clone");
        assert!(clone.success(), "git clone failed");
        let target_dir = work.join("mut-target");

        let t0 = Instant::now();
        let (base, detail) = run_lean_pipeline(&work, &target_dir, None);
        let _ = writeln!(
            std::io::stderr(),
            "BASELINE\tlean-extractor\t{}\t{:.1}s\t{detail}",
            base.as_str(),
            t0.elapsed().as_secs_f32()
        );
        assert!(
            matches!(base, Verdict::Survived),
            "baseline leanexport_pipeline failed: {} ({detail})",
            base.as_str()
        );

        let mut killed = 0usize;
        let mut survived = 0usize;
        let mut timed_out = 0usize;
        let mut not_built = 0usize;
        let mut errored = 0usize;
        let mut lines = Vec::new();
        let started_all = Instant::now();
        let path = work.join(LEAN_FILE);

        for mutant in LEAN_MUTANTS {
            let original = fs::read_to_string(&path)
                .unwrap_or_else(|err| panic!("{}: read {}: {err}", mutant.id, LEAN_FILE));
            let occurrences = original.matches(mutant.old).count();
            assert_eq!(
                occurrences, 1,
                "{}: expected 1 occurrence in {}, found {occurrences}",
                mutant.id, LEAN_FILE
            );
            let mutated = original.replacen(mutant.old, mutant.new, 1);
            fs::write(&path, &mutated).expect("write mutated lean file");
            let started = Instant::now();
            let (verdict, detail) = run_lean_pipeline(&work, &target_dir, Some(180));
            fs::write(&path, &original).expect("restore original lean file");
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
                LEAN_FILE,
                mutant.why,
                detail
            );
            let _ = writeln!(std::io::stderr(), "{line}");
            lines.push(line);
        }

        let _ = fs::remove_dir_all(&work);
        let summary = format!(
            "TOTAL={} KILLED={} SURVIVED={} TIMEOUT={} NOT_BUILT={} ERROR={} ELAPSED={:.1}s",
            LEAN_MUTANTS.len(),
            killed,
            survived,
            timed_out,
            not_built,
            errored,
            started_all.elapsed().as_secs_f32()
        );
        let _ = writeln!(std::io::stderr(), "{summary}");
        panic!(
            "\nLEAN_MUTATION_PROBE_REPORT_START\n{summary}\n{}\nLEAN_MUTATION_PROBE_REPORT_END\n",
            lines.join("\n")
        );
    }
}
