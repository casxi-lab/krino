#![forbid(unsafe_code)]

//! Bounded worker executable launched by `krino-export` inside `krino-job`'s
//! `Compile(ExecRight::None)` host jobs.

use std::collections::BTreeMap;
use std::env;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, ExitStatus, Stdio};

use krino_export::{
    EXTRACT_PROOF_SPANS_LEAN, MAX_ELAB_DIAGNOSTICS_BYTES, WORKER_EXIT_ELAB_ERROR,
    WORKER_EXIT_EXPORT_OVERSIZED, WORKER_EXIT_EXPORT_TRUNCATED, WORKER_EXIT_SPAN_EXTRACTOR_ERROR,
    WORKER_EXIT_USAGE, bound_diagnostics, build_lean_compile_args, build_lean_extract_args,
    build_leanexport_args, validate_export_targets, validate_module_name,
};
use krino_job::{JobBudget, REPORT_FILE_ENV};

struct CommonArgs {
    tc_root: PathBuf,
    lean_bin: PathBuf,
    export_bin: Option<PathBuf>,
    module: String,
    source_src: PathBuf,
    handoff_dir: PathBuf,
    out_file: String,
    max_bytes: u64,
    budget: JobBudget,
    targets: Vec<String>,
}

fn exit_code(code: i32) -> ExitCode {
    ExitCode::from(u8::try_from(code).unwrap_or(1))
}

fn write_report(line: &str) -> io::Result<()> {
    let Ok(report_path) = env::var(REPORT_FILE_ENV) else {
        return Ok(());
    };
    let mut f = OpenOptions::new()
        .create(true)
        .append(true)
        .open(&report_path)?;
    f.write_all(line.as_bytes())?;
    f.flush()
}

fn validate_single_filename(name: &str) -> Result<(), String> {
    if name.is_empty()
        || name.starts_with('.')
        || !name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
    {
        return Err(format!("invalid output filename {name:?}"));
    }
    Ok(())
}

/// Headroom reserved inside `MAX_ELAB_DIAGNOSTICS_BYTES` for worker prefixes
/// and coordinator protocol, teardown, and cleanup notes so trailing stderr
/// lines survive dual-stream floods.
const WORKER_DIAG_HEADROOM: usize = 2048;
const WORKER_PER_STREAM_DIAG_CAP: usize =
    (MAX_ELAB_DIAGNOSTICS_BYTES - WORKER_DIAG_HEADROOM - 1) / 2;

/// Drains `reader` completely until EOF (preventing child SIGPIPE), retaining
/// both head and tail slices within `cap` UTF-8 bytes so trailing diagnostics survive floods.
fn drain_bounded<R: Read>(mut reader: R, cap: usize) -> Vec<u8> {
    const MARKER: &str = "\n...[omitted]\n";
    let avail = cap.saturating_sub(MARKER.len());
    let head_cap = if cap >= MARKER.len() { avail / 2 } else { cap };
    let tail_cap = if cap >= MARKER.len() {
        avail - head_cap
    } else {
        0
    };
    let mut head = Vec::new();
    let mut tail = Vec::new();
    let mut truncated = false;
    let mut buf = [0u8; 8192];
    loop {
        match reader.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                let mut slice = &buf[..n];
                if head.len() < head_cap {
                    let take = (head_cap - head.len()).min(slice.len());
                    head.extend_from_slice(&slice[..take]);
                    slice = &slice[take..];
                }
                if !slice.is_empty() {
                    if tail_cap == 0 {
                        truncated = true;
                    } else if slice.len() > tail_cap
                        || (slice.len() == tail_cap && !tail.is_empty())
                    {
                        truncated = true;
                        tail.clear();
                        tail.extend_from_slice(&slice[slice.len() - tail_cap..]);
                    } else {
                        let overflow = tail
                            .len()
                            .saturating_add(slice.len())
                            .saturating_sub(tail_cap);
                        if overflow > 0 {
                            truncated = true;
                            tail.drain(..overflow);
                        }
                        tail.extend_from_slice(slice);
                    }
                }
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        }
    }
    let slice_head_tail = |head_s: &str, tail_s: &str| -> Vec<u8> {
        if cap < MARKER.len() {
            let mut end = cap.min(head_s.len());
            while end > 0 && !head_s.is_char_boundary(end) {
                end -= 1;
            }
            return head_s.as_bytes()[..end].to_vec();
        }
        let mut head_end = head_cap.min(head_s.len());
        while head_end > 0 && !head_s.is_char_boundary(head_end) {
            head_end -= 1;
        }
        let mut tail_start = tail_s.len().saturating_sub(tail_cap);
        while tail_start < tail_s.len() && !tail_s.is_char_boundary(tail_start) {
            tail_start += 1;
        }
        let mut out = String::with_capacity(head_end + MARKER.len() + (tail_s.len() - tail_start));
        out.push_str(&head_s[..head_end]);
        out.push_str(MARKER);
        out.push_str(&tail_s[tail_start..]);
        out.into_bytes()
    };
    if !truncated {
        head.extend_from_slice(&tail);
        let text = String::from_utf8_lossy(&head);
        if text.len() <= cap {
            return text.into_owned().into_bytes();
        }
        return slice_head_tail(&text, &text);
    }
    let head_s = String::from_utf8_lossy(&head);
    let tail_s = String::from_utf8_lossy(&tail);
    slice_head_tail(&head_s, &tail_s)
}

/// Runs `cmd` while draining both stdout and stderr completely to EOF with a
/// hard per-stream memory ceiling, returning combined diagnostics from both streams.
fn run_command_bounded(
    cmd: &mut Command,
    per_stream_cap: usize,
) -> io::Result<(ExitStatus, Vec<u8>)> {
    let mut child = cmd.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?;
    let stdout = child.stdout.take().expect("piped stdout");
    let stderr = child.stderr.take().expect("piped stderr");
    let h_out = std::thread::spawn(move || drain_bounded(stdout, per_stream_cap));
    let h_err = std::thread::spawn(move || drain_bounded(stderr, per_stream_cap));
    let status = child.wait()?;
    let out_bytes = h_out.join().unwrap_or_default();
    let err_bytes = h_err.join().unwrap_or_default();

    let mut combined = Vec::with_capacity(out_bytes.len() + err_bytes.len() + 1);
    if !out_bytes.is_empty() {
        combined.extend_from_slice(&out_bytes);
    }
    if !err_bytes.is_empty() {
        if !combined.is_empty() && !combined.ends_with(b"\n") {
            combined.push(b'\n');
        }
        combined.extend_from_slice(&err_bytes);
    }
    Ok((status, combined))
}

fn parse_common_args(
    args: &[String],
    need_exporter: bool,
    limit_flag: &str,
) -> Result<CommonArgs, String> {
    let mut allowed = vec![
        "--toolchain-root",
        "--lean",
        "--module",
        "--source",
        "--handoff-dir",
        "--output-file",
        limit_flag,
        "--parallelism",
        "--memory-mb",
        "--max-heartbeats",
    ];
    if need_exporter {
        allowed.push("--leanexport");
    }
    let mut map = BTreeMap::new();
    let mut i = 0;
    let mut targets = None;
    while i < args.len() {
        let tok = &args[i];
        if tok == "--" {
            targets = Some(args[i + 1..].to_vec());
            break;
        }
        if !allowed.contains(&tok.as_str()) {
            return Err(format!("unknown argument {tok:?}"));
        }
        if map.contains_key(tok) {
            return Err(format!("duplicate argument {tok:?}"));
        }
        let val = args
            .get(i + 1)
            .ok_or_else(|| format!("missing value for {tok:?}"))?;
        map.insert(tok.clone(), val.clone());
        i += 2;
    }
    let targets = targets.ok_or_else(|| "missing '--' target separator".to_owned())?;
    let req = |k: &str| -> Result<&str, String> {
        map.get(k)
            .map(String::as_str)
            .ok_or_else(|| format!("missing required argument {k}"))
    };
    let module = req("--module")?.to_owned();
    validate_module_name(&module).map_err(|e| e.to_string())?;
    let t_refs: Vec<&str> = targets.iter().map(String::as_str).collect();
    validate_export_targets(&t_refs).map_err(|e| e.to_string())?;
    let out_file = req("--output-file")?.to_owned();
    validate_single_filename(&out_file)?;
    let max_bytes: u64 = req(limit_flag)?
        .parse()
        .map_err(|_| format!("invalid {limit_flag}"))?;
    if max_bytes == 0 {
        return Err(format!("{limit_flag} must be >= 1"));
    }
    let par: u32 = req("--parallelism")?
        .parse()
        .map_err(|_| "invalid --parallelism".to_owned())?;
    if par == 0 {
        return Err("--parallelism must be >= 1".to_owned());
    }
    let mem_hard = match map.get("--memory-mb") {
        Some(s) => {
            let mb: u64 = s.parse().map_err(|_| "invalid --memory-mb".to_owned())?;
            if mb == 0 {
                return Err("--memory-mb must be >= 1".to_owned());
            }
            Some(mb.saturating_mul(1024 * 1024))
        }
        None => None,
    };
    let max_hb = match map.get("--max-heartbeats") {
        Some(s) => Some(
            s.parse()
                .map_err(|_| "invalid --max-heartbeats".to_owned())?,
        ),
        None => None,
    };
    Ok(CommonArgs {
        tc_root: PathBuf::from(req("--toolchain-root")?),
        lean_bin: PathBuf::from(req("--lean")?),
        export_bin: if need_exporter {
            Some(PathBuf::from(req("--leanexport")?))
        } else {
            None
        },
        module,
        source_src: PathBuf::from(req("--source")?),
        handoff_dir: PathBuf::from(req("--handoff-dir")?),
        out_file,
        max_bytes,
        budget: JobBudget::new(par, 1_000_000_000)
            .with_memory_limits(None, mem_hard)
            .with_max_heartbeats(max_hb),
        targets,
    })
}

fn scratch_dir_from_env() -> Result<PathBuf, String> {
    let dir = env::var_os("TMPDIR")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .ok_or_else(|| "TMPDIR must be set to job private scratch directory".to_owned())?;
    let meta =
        fs::symlink_metadata(&dir).map_err(|e| format!("stat TMPDIR '{}': {e}", dir.display()))?;
    if !meta.is_dir() || meta.file_type().is_symlink() {
        return Err(format!(
            "TMPDIR '{}' is not a real directory",
            dir.display()
        ));
    }
    Ok(dir)
}

fn create_temp_artifact(path: &Path) -> io::Result<File> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    opts.open(path)
}

fn clean_command(bin: &Path, args: &[String], scratch: &Path, tc_root: &Path) -> Command {
    let mut cmd = Command::new(bin);
    cmd.args(args)
        .current_dir(scratch)
        .env_clear()
        .env("LEAN_SYSROOT", tc_root)
        .env("LEAN_PATH", scratch)
        .env("LEAN_ABORT_ON_PANIC", "1")
        .env("TMPDIR", scratch)
        .stdin(Stdio::null());
    cmd
}

fn finish_handoff(tmp_path: &Path, final_path: &Path, out_file: &str, size: u64) -> ExitCode {
    if let Err(e) = fs::rename(tmp_path, final_path) {
        let _ = fs::remove_file(tmp_path);
        eprintln!("atomic rename to handoff file failed: {e}");
        return exit_code(1);
    }
    if let Err(e) = write_report(&format!("final ok export={out_file} size={size}\n")) {
        let _ = fs::remove_file(final_path);
        eprintln!("write structured report failed: {e}");
        return exit_code(1);
    }
    ExitCode::SUCCESS
}

fn run_compile_and_export(args: &[String]) -> ExitCode {
    let cfg = match parse_common_args(args, true, "--max-export-bytes") {
        Ok(c) => c,
        Err(e) => {
            eprintln!("krino-export-worker usage error: {e}");
            return exit_code(WORKER_EXIT_USAGE);
        }
    };
    let scratch = match scratch_dir_from_env() {
        Ok(d) => d,
        Err(e) => {
            eprintln!("{e}");
            return exit_code(1);
        }
    };
    let lean_file = format!("{}.lean", cfg.module);
    let olean_file = format!("{}.olean", cfg.module);
    if let Err(e) = fs::copy(&cfg.source_src, scratch.join(&lean_file)) {
        eprintln!("failed to copy source into scratch: {e}");
        return exit_code(1);
    }

    let compile_args = build_lean_compile_args(&olean_file, &lean_file, &cfg.budget);
    let mut compile_cmd = clean_command(&cfg.lean_bin, &compile_args, &scratch, &cfg.tc_root);
    let (compile_status, compile_diag) =
        match run_command_bounded(&mut compile_cmd, WORKER_PER_STREAM_DIAG_CAP) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("failed to spawn lean: {e}");
                return exit_code(1);
            }
        };
    if !compile_status.success() {
        eprintln!("{}", bound_diagnostics(&compile_diag));
        if compile_status.code().is_some() {
            let _ = write_report("final elaboration_error\n");
            return exit_code(WORKER_EXIT_ELAB_ERROR);
        }
        return exit_code(1);
    }

    let tmp_path = cfg
        .handoff_dir
        .join(format!(".tmp-{}.{}", cfg.out_file, std::process::id()));
    let final_path = cfg.handoff_dir.join(&cfg.out_file);
    let mut tmp_file = match create_temp_artifact(&tmp_path) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("failed to create temp export file: {e}");
            return exit_code(1);
        }
    };

    let t_refs: Vec<&str> = cfg.targets.iter().map(String::as_str).collect();
    let export_args = build_leanexport_args(&cfg.module, &t_refs);
    let export_bin = cfg.export_bin.as_deref().expect("exporter required");
    let mut child = match clean_command(export_bin, &export_args, &scratch, &cfg.tc_root)
        .env(
            "LEAN_NUM_THREADS",
            cfg.budget.parallelism.max(1).to_string(),
        )
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(c) => c,
        Err(e) => {
            drop(tmp_file);
            let _ = fs::remove_file(&tmp_path);
            eprintln!("failed to spawn leanexport: {e}");
            return exit_code(1);
        }
    };

    let mut stdout = child.stdout.take().expect("piped stdout");
    let stderr = child.stderr.take().expect("piped stderr");
    let stderr_handle = std::thread::spawn(move || {
        drain_bounded(
            stderr,
            MAX_ELAB_DIAGNOSTICS_BYTES.saturating_sub(WORKER_DIAG_HEADROOM),
        )
    });

    let (mut total, mut last_byte, mut oversized, mut io_failed) = (0u64, None, false, None);
    let mut buf = [0u8; 8192];
    loop {
        match stdout.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                let next = total.saturating_add(n as u64);
                if next > cfg.max_bytes {
                    oversized = true;
                    let _ = child.kill();
                    break;
                }
                if let Err(e) = tmp_file.write_all(&buf[..n]) {
                    io_failed = Some(format!("write temp export: {e}"));
                    let _ = child.kill();
                    break;
                }
                total = next;
                last_byte = Some(buf[n - 1]);
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => {
                io_failed = Some(format!("read leanexport stdout: {e}"));
                let _ = child.kill();
                break;
            }
        }
    }
    drop(stdout);
    let status = child.wait();
    let stderr_bytes = stderr_handle.join().unwrap_or_default();

    let abort = |msg: String, code: i32, f: File| -> ExitCode {
        drop(f);
        let _ = fs::remove_file(&tmp_path);
        eprintln!("{msg}");
        exit_code(code)
    };
    if oversized {
        return abort(
            format!("leanexport output exceeded {} bytes", cfg.max_bytes),
            WORKER_EXIT_EXPORT_OVERSIZED,
            tmp_file,
        );
    }
    if let Some(msg) = io_failed {
        return abort(msg, 1, tmp_file);
    }
    let Ok(status) = status else {
        return abort("failed waiting for leanexport".to_owned(), 1, tmp_file);
    };
    if !status.success() {
        // Never forward raw child exit codes (which could collide with worker codes 2..=5).
        return abort(
            format!(
                "leanexport exited with {status}: {}",
                bound_diagnostics(&stderr_bytes)
            ),
            1,
            tmp_file,
        );
    }
    if total == 0 || last_byte != Some(b'\n') {
        return abort(
            format!("leanexport output empty or missing trailing LF (bytes={total})"),
            WORKER_EXIT_EXPORT_TRUNCATED,
            tmp_file,
        );
    }
    if let Err(e) = tmp_file.flush() {
        return abort(format!("flush temp export failed: {e}"), 1, tmp_file);
    }
    drop(tmp_file);
    finish_handoff(&tmp_path, &final_path, &cfg.out_file, total)
}

fn run_extract_spans(args: &[String]) -> ExitCode {
    let cfg = match parse_common_args(args, false, "--max-report-bytes") {
        Ok(c) => c,
        Err(e) => {
            eprintln!("krino-export-worker usage error: {e}");
            return exit_code(WORKER_EXIT_USAGE);
        }
    };
    let scratch = match scratch_dir_from_env() {
        Ok(d) => d,
        Err(e) => {
            eprintln!("{e}");
            return exit_code(1);
        }
    };
    let script_file = "krino-extract-proof-spans.lean";
    let lean_file = format!("{}.lean", cfg.module);
    if let Err(e) = fs::write(scratch.join(script_file), EXTRACT_PROOF_SPANS_LEAN)
        .and_then(|()| fs::copy(&cfg.source_src, scratch.join(&lean_file)).map(|_| ()))
    {
        eprintln!("failed to stage span extraction inputs: {e}");
        return exit_code(1);
    }

    let tmp_path = cfg
        .handoff_dir
        .join(format!(".tmp-{}.{}", cfg.out_file, std::process::id()));
    let final_path = cfg.handoff_dir.join(&cfg.out_file);
    let t_refs: Vec<&str> = cfg.targets.iter().map(String::as_str).collect();
    let extract_args = build_lean_extract_args(
        script_file,
        &cfg.module,
        &lean_file,
        &tmp_path.to_string_lossy(),
        &t_refs,
        &cfg.budget,
    );
    let mut cmd = clean_command(&cfg.lean_bin, &extract_args, &scratch, &cfg.tc_root);
    let (status, diag) = match run_command_bounded(&mut cmd, WORKER_PER_STREAM_DIAG_CAP) {
        Ok(v) => v,
        Err(e) => {
            let _ = fs::remove_file(&tmp_path);
            eprintln!("failed to spawn lean --run for span extraction: {e}");
            return exit_code(1);
        }
    };
    if !status.success() {
        let _ = fs::remove_file(&tmp_path);
        eprintln!(
            "span extractor exited with {status}: {}",
            bound_diagnostics(&diag)
        );
        if status.code() == Some(WORKER_EXIT_ELAB_ERROR) {
            let _ = write_report("final elaboration_error\n");
            return exit_code(WORKER_EXIT_ELAB_ERROR);
        }
        // Map any non-elaboration extractor exit code (including script code 3) to
        // WORKER_EXIT_SPAN_EXTRACTOR_ERROR so it never collides with ExportOversized/Truncated.
        return exit_code(WORKER_EXIT_SPAN_EXTRACTOR_ERROR);
    }

    let size = match fs::symlink_metadata(&tmp_path) {
        Ok(m) if m.file_type().is_file() => m.len(),
        Ok(_) => {
            let _ = fs::remove_file(&tmp_path);
            eprintln!("span report is not a regular file");
            return exit_code(WORKER_EXIT_SPAN_EXTRACTOR_ERROR);
        }
        Err(e) => {
            eprintln!("span report missing: {e}");
            return exit_code(WORKER_EXIT_SPAN_EXTRACTOR_ERROR);
        }
    };
    if size == 0 || size > cfg.max_bytes {
        let _ = fs::remove_file(&tmp_path);
        eprintln!(
            "span report size {size} out of bounds (max {})",
            cfg.max_bytes
        );
        return exit_code(WORKER_EXIT_SPAN_EXTRACTOR_ERROR);
    }
    finish_handoff(&tmp_path, &final_path, &cfg.out_file, size)
}

fn main() -> ExitCode {
    let mut args = Vec::new();
    for raw in env::args_os().skip(1) {
        match raw.into_string() {
            Ok(s) => args.push(s),
            Err(_) => {
                eprintln!("krino-export-worker usage error: non-UTF-8 argument");
                return exit_code(WORKER_EXIT_USAGE);
            }
        }
    }
    let Some((mode, rest)) = args.split_first() else {
        eprintln!("usage: krino-export-worker <compile-and-export|extract-spans> ...");
        return exit_code(WORKER_EXIT_USAGE);
    };
    match mode.as_str() {
        "compile-and-export" => run_compile_and_export(rest),
        "extract-spans" => run_extract_spans(rest),
        other => {
            eprintln!("unknown krino-export-worker mode {other:?}");
            exit_code(WORKER_EXIT_USAGE)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::drain_bounded;
    use std::io::Cursor;

    #[test]
    fn drain_bounded_keeps_head_marker_and_tail_when_lossy_utf8_expands_past_cap() {
        // Raw bytes stay within cap - MARKER.len() (86 bytes for cap = 100), so `truncated`
        // is false during read, yet invalid 0xFF bytes expand 3x to U+FFFD and exceed cap.
        let mut raw = b"HEAD_START:".to_vec();
        raw.extend(std::iter::repeat_n(0xFFu8, 40));
        raw.extend_from_slice(b":TAIL_END");
        assert!(raw.len() <= 86);

        let out = drain_bounded(Cursor::new(&raw), 100);
        assert!(out.len() <= 100, "output {} exceeded cap 100", out.len());
        let text = std::str::from_utf8(&out).expect("valid UTF-8");
        assert!(text.starts_with("HEAD_START:"), "missing head in {text:?}");
        assert!(
            text.contains("\n...[omitted]\n"),
            "missing omission marker in {text:?}"
        );
        assert!(text.ends_with(":TAIL_END"), "missing tail in {text:?}");
    }

    #[test]
    fn drain_bounded_respects_small_caps_and_large_floods() {
        // Small caps below and around marker length (14 bytes) must never exceed cap.
        assert_eq!("\n...[omitted]\n".len(), 14);
        let mixed: Vec<u8> = [b"abc".as_slice(), &[0xFF; 12], b"xyz".as_slice()].concat();
        for cap in [0usize, 1, 2, 10, 13, 14, 15, 16, 20, 27, 28, 30] {
            let out = drain_bounded(Cursor::new(&mixed), cap);
            assert!(
                out.len() <= cap,
                "cap={cap}: output len {} exceeded cap",
                out.len()
            );
            let s = std::str::from_utf8(&out).expect("valid utf8");
            if cap == 14 {
                assert_eq!(s, "\n...[omitted]\n", "cap=14 must emit exact marker");
            } else if cap < 14 {
                let expected = match cap {
                    0 => "",
                    1 => "a",
                    2 => "ab",
                    10 => "abc\u{FFFD}\u{FFFD}",
                    13 => "abc\u{FFFD}\u{FFFD}\u{FFFD}",
                    _ => unreachable!("unexpected cap {cap}"),
                };
                assert_eq!(s, expected, "cap={cap}: unexpected small-cap prefix");
            }
        }

        // Exact raw-length boundary around cap - 14 (verbatim) vs cap - 13 (omission marker).
        let cap = 40usize;
        let exact_fit = "a".repeat(cap - 14);
        assert_eq!(
            drain_bounded(Cursor::new(exact_fit.as_bytes()), cap),
            exact_fit.as_bytes()
        );
        let one_over = "a".repeat(cap - 13);
        let out_over = drain_bounded(Cursor::new(one_over.as_bytes()), cap);
        assert!(out_over.len() <= cap);
        assert!(
            std::str::from_utf8(&out_over)
                .unwrap()
                .contains("\n...[omitted]\n"),
            "expected omission marker at cap - 13"
        );

        // Real multi-byte UTF-8 (3-byte and 4-byte scalars) straddling head_cap/tail_cap boundaries.
        let mut mb = "A".to_owned();
        for _ in 0..40 {
            mb.push_str("\u{20AC}\u{1F389}");
        }
        mb.push('Z');
        for mb_cap in [15usize, 18, 21, 25, 31, 40] {
            let out = drain_bounded(Cursor::new(mb.as_bytes()), mb_cap);
            assert!(out.len() <= mb_cap, "mb_cap={mb_cap}: len={}", out.len());
            let s = std::str::from_utf8(&out).expect("valid utf8 across multibyte boundary");
            assert!(
                s.contains("\n...[omitted]\n"),
                "mb_cap={mb_cap}: missing marker in {s:?}"
            );
        }

        // Large flood drains to EOF and retains head + marker + tail within cap.
        let mut flood = b"FIRST_LINE\n".to_vec();
        flood.extend(std::iter::repeat_n(b'x', 64 * 1024));
        flood.extend_from_slice(b"\nLAST_ERROR");
        let out = drain_bounded(Cursor::new(&flood), 120);
        assert!(out.len() <= 120);
        let text = std::str::from_utf8(&out).unwrap();
        assert!(text.starts_with("FIRST_LINE\n"), "{text:?}");
        assert!(text.contains("\n...[omitted]\n"), "{text:?}");
        assert!(text.ends_with("\nLAST_ERROR"), "{text:?}");

        // Small-chunk reader (7 bytes/read) exercises multi-chunk tail accumulation and truncation.
        struct SmallChunkReader<'a> {
            data: &'a [u8],
            pos: usize,
            chunk: usize,
        }
        impl std::io::Read for SmallChunkReader<'_> {
            fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
                if self.pos >= self.data.len() {
                    return Ok(0);
                }
                let n = (self.data.len() - self.pos).min(self.chunk).min(buf.len());
                buf[..n].copy_from_slice(&self.data[self.pos..self.pos + n]);
                self.pos += n;
                Ok(n)
            }
        }
        let chunked_out = drain_bounded(
            SmallChunkReader {
                data: &flood,
                pos: 0,
                chunk: 7,
            },
            120,
        );
        assert!(chunked_out.len() <= 120);
        assert_eq!(chunked_out, out);
        let chunked_text = std::str::from_utf8(&chunked_out).unwrap();
        assert!(chunked_text.starts_with("FIRST_LINE\n"), "{chunked_text:?}");
        assert!(
            chunked_text.contains("\n...[omitted]\n"),
            "{chunked_text:?}"
        );
        assert!(chunked_text.ends_with("\nLAST_ERROR"), "{chunked_text:?}");
    }
}
