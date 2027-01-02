#![forbid(unsafe_code)]

//! Temporary hosted isolated-process telemetry probe (do not merge).
//!
//! Runs each memory-telemetry and 29-sample cross-check test in an isolated
//! single-test child process (`--exact --test-threads=1 --nocapture`) and
//! slices from the marker token inside each stdout line (so the first output
//! line printed right after libtest's `test <name> ... ` prefix is captured).

#[cfg(target_os = "linux")]
mod linux_probe {
    use std::fs;
    use std::io::Write;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::time::Instant;

    const MARKERS: &[&str] = &["ISOLATED_MEM ", "SYNTH_MEM ", "XCHECK_MEM ", "XCHECK_ROW "];

    fn repo_root() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("crates/krino-export -> repo root")
            .to_path_buf()
    }

    fn run_telemetry_cmd(
        work: &Path,
        crates_target: &Path,
        label: &str,
        args: &[&str],
    ) -> Vec<String> {
        let cargo_bin = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
        let t0 = Instant::now();
        let output = match Command::new(&cargo_bin)
            .args(args)
            .current_dir(work)
            .env("CARGO_TARGET_DIR", crates_target)
            .env_remove("RUSTFLAGS")
            .output()
        {
            Ok(out) => out,
            Err(e) => {
                let line = format!("TELEMETRY_HEADER\t{label}\tSPAWN_ERR\t{e}");
                let _ = writeln!(std::io::stderr(), "{line}");
                return vec![line];
            }
        };
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let status_tag = if output.status.success() {
            "ok".to_owned()
        } else {
            format!("FAILED({})", output.status)
        };
        let mut collected = vec![format!(
            "TELEMETRY_HEADER\t{label}\t{status_tag}\t{:.2}s",
            t0.elapsed().as_secs_f32()
        )];
        for line in stdout.lines() {
            if let Some(pos) = MARKERS.iter().filter_map(|m| line.find(m)).min() {
                collected.push(line[pos..].to_owned());
            }
        }
        if !output.status.success() {
            let excerpt: Vec<&str> = stdout
                .lines()
                .filter(|l| {
                    l.contains("panicked") || l.contains("FAILED") || l.contains("mismatch")
                })
                .take(8)
                .collect();
            collected.push(format!(
                "TELEMETRY_ERR\t{label}\tstdout={:?}\tstderr_tail={:?}",
                excerpt.join(" | "),
                stderr.lines().rev().take(5).collect::<Vec<_>>().join(" | ")
            ));
        }
        for line in &collected {
            let _ = writeln!(std::io::stderr(), "{line}");
        }
        collected
    }

    pub(super) fn run_all() {
        let root = repo_root();
        let work = std::env::temp_dir().join(format!(
            "krino-conron-fuzz-mem-probe-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&work);
        let clone = Command::new("git")
            .args(["clone", "--quiet", "--shared"])
            .arg(&root)
            .arg(&work)
            .status()
            .expect("git clone");
        assert!(clone.success(), "git clone failed");
        let crates_target = work.join("probe-target-crates");

        let mut telemetry_lines = Vec::new();
        let telemetry_jobs: &[(&str, &[&str])] = &[
            (
                "isolated_quotient_dual_mem",
                &[
                    "test",
                    "--manifest-path",
                    "crates/Cargo.toml",
                    "-p",
                    "krino-check",
                    "--locked",
                    "--offline",
                    "--test",
                    "leanexport_conron_crosscheck",
                    "--",
                    "--ignored",
                    "--exact",
                    "measure_quotient_dual_memory",
                    "--test-threads=1",
                    "--nocapture",
                ],
            ),
            (
                "isolated_sig_with_proof_mem",
                &[
                    "test",
                    "--manifest-path",
                    "crates/Cargo.toml",
                    "-p",
                    "krino-check",
                    "--locked",
                    "--offline",
                    "--test",
                    "leanexport_conron_crosscheck",
                    "--",
                    "--ignored",
                    "--exact",
                    "measure_sig_with_proof_memory",
                    "--test-threads=1",
                    "--nocapture",
                ],
            ),
            (
                "isolated_synthetic_dual_mem",
                &[
                    "test",
                    "--manifest-path",
                    "crates/Cargo.toml",
                    "-p",
                    "krino-check",
                    "--locked",
                    "--offline",
                    "--test",
                    "analysis_compare_fuzz_prop",
                    "--",
                    "--exact",
                    "synthetic_large_dual_export_memory_matches_analytical_model",
                    "--test-threads=1",
                    "--nocapture",
                ],
            ),
            (
                "xcheck_all_29_rows",
                &[
                    "test",
                    "--manifest-path",
                    "crates/Cargo.toml",
                    "-p",
                    "krino-check",
                    "--locked",
                    "--offline",
                    "--test",
                    "leanexport_conron_crosscheck",
                    "--",
                    "--ignored",
                    "--exact",
                    "cross_check_all_29_samples_against_con_ron_and_measure_dual_memory",
                    "--test-threads=1",
                    "--nocapture",
                ],
            ),
        ];
        for &(label, args) in telemetry_jobs {
            telemetry_lines.extend(run_telemetry_cmd(&work, &crates_target, label, args));
        }

        let _ = fs::remove_dir_all(&work);
        panic!(
            "\nCONRON_FUZZ_MEMORY_PROBE_REPORT_START\n{}\nCONRON_FUZZ_MEMORY_PROBE_REPORT_END\n",
            telemetry_lines.join("\n"),
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn run_conron_fuzz_memory_probe() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    linux_probe::run_all();
}
