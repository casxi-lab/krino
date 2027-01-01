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
    run_checker_behavior_probe(root, &package.dir)?;
    run_crates_lean_tests(root, &tree, &package.dir, facts)
}

fn run_checker_behavior_probe(root: &Path, package_dir: &Path) -> Result<(), String> {
    let work_dir = root.join("target").join("checker-probe-work");
    let status = Command::new("python3")
        .arg("-I")
        .arg("-c")
        .arg(CHECKER_PROBE_SCRIPT)
        .arg(package_dir)
        .arg(root)
        .arg(&work_dir)
        .stdin(Stdio::null())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit())
        .status()
        .map_err(|error| format!("cannot run python3 checker probe: {error}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("checker behavior probe exited with {status}"))
    }
}

const CHECKER_PROBE_SCRIPT: &str = r####"
import hashlib, json, os, resource, shutil, signal, subprocess, sys, threading, time
from pathlib import Path

pkg = Path(sys.argv[1]).resolve()
repo = Path(sys.argv[2]).resolve()
work = Path(sys.argv[3]).resolve()
if work.exists():
    shutil.rmtree(work)
work.mkdir(parents=True)

lean = pkg / "bin" / "lean"
leanexport = pkg / "bin" / "leanexport"
con_ron = pkg / "bin" / "con-ron"
paranoid = pkg / "bin" / "leanchecker-paranoid"

def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()

def clip(data: bytes, limit: int = 1200) -> str:
    text = data.decode("utf-8", errors="replace")
    if len(text) <= limit:
        return repr(text)
    half = limit // 2
    return repr(text[:half]) + f" ...<{len(text) - 2*half} omitted>... " + repr(text[-half:])

def _drain(stream, cap: int, out_list: list):
    buf = bytearray()
    while True:
        chunk = stream.read(8192)
        if not chunk:
            break
        if len(buf) < cap:
            buf.extend(chunk[: cap - len(buf)])
    out_list.append(bytes(buf))

def run_wait4(cmd, cwd=None, env=None, timeout=120, preexec_fn=None):
    t0 = time.monotonic()
    p = subprocess.Popen(
        [str(c) for c in cmd],
        cwd=str(cwd) if cwd else None,
        env=env if env is not None else {},
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        preexec_fn=preexec_fn,
    )
    out_box, err_box = [], []
    t_out = threading.Thread(target=_drain, args=(p.stdout, 65536, out_box), daemon=True)
    t_err = threading.Thread(target=_drain, args=(p.stderr, 65536, err_box), daemon=True)
    t_out.start()
    t_err.start()
    timed_out = [False]
    def on_timeout():
        timed_out[0] = True
        try:
            os.kill(p.pid, signal.SIGKILL)
        except OSError:
            pass
    timer = threading.Timer(timeout, on_timeout)
    timer.start()
    try:
        _, status, rusage = os.wait4(p.pid, 0)
    finally:
        timer.cancel()
    p.returncode = -os.WTERMSIG(status) if os.WIFSIGNALED(status) else os.WEXITSTATUS(status)
    t_out.join(timeout=5)
    t_err.join(timeout=5)
    p.stdout.close()
    p.stderr.close()
    dt_ms = (time.monotonic() - t0) * 1000.0
    sig = os.WTERMSIG(status) if os.WIFSIGNALED(status) else None
    code = os.WEXITSTATUS(status) if os.WIFEXITED(status) else None
    return {
        "code": code,
        "sig": sig,
        "timed_out": timed_out[0],
        "dt_ms": round(dt_ms, 2),
        "rss_kib": rusage.ru_maxrss,
        "stdout": out_box[0] if out_box else b"",
        "stderr": err_box[0] if err_box else b"",
    }

def show(label: str, r: dict):
    print(
        f"  [{label}] code={r['code']} sig={r['sig']} to={r['timed_out']} "
        f"ms={r['dt_ms']} rss_kib={r['rss_kib']} "
        f"out={clip(r['stdout'])} err={clip(r['stderr'])}",
        flush=True,
    )

SCOPE_WRAPPER = """cg=$(sed -n 's/^0:://p' /proc/self/cgroup)
sf="$1"; shift
(echo 500 > /proc/self/oom_score_adj 2>/dev/null || true; exec /usr/bin/env -i -- "$@") &
wpid=$!
wait "$wpid"
rc=$?
sig=""
if [ "$rc" -gt 128 ] && [ "$rc" -le 192 ]; then sig=$(kill -l "$rc" 2>/dev/null || true); fi
oom=$(awk '$1=="oom_kill"{print $2}' "/sys/fs/cgroup$cg/memory.events" 2>/dev/null || echo -1)
peak=$(cat "/sys/fs/cgroup$cg/memory.peak" 2>/dev/null || echo -1)
printf 'rc=%s\\nsig=%s\\noom_kill=%s\\nmemory_peak=%s\\ncg=%s\\n' "$rc" "$sig" "$oom" "$peak" "$cg" > "$sf.done"
exit "$rc"
"""

scope_seq = [0]
def run_in_scope(label: str, mem_max_bytes: int, env_pairs: list, prog_and_args: list, cwd: Path, timeout: int = 120):
    scope_seq[0] += 1
    unit = f"krino-probe-{os.getpid()}-{scope_seq[0]}.scope"
    sf = work / f"scope-{scope_seq[0]}"
    cmd = [
        "systemd-run", "--user", "--scope", "--quiet",
        f"--unit={unit}",
        "-p", "Delegate=yes",
        "-p", "MemoryAccounting=yes",
        "-p", f"MemoryMax={mem_max_bytes}",
        "-p", "MemorySwapMax=0",
        "--", "/bin/sh", "-c", SCOPE_WRAPPER, "_", str(sf),
    ] + list(env_pairs) + [str(x) for x in prog_and_args]
    host_env = dict(os.environ)
    host_env.pop("LD_PRELOAD", None)
    host_env.pop("LD_LIBRARY_PATH", None)
    r = run_wait4(cmd, cwd=cwd, env=host_env, timeout=timeout)
    done_path = Path(f"{sf}.done")
    meta = {}
    if done_path.is_file():
        for line in done_path.read_text(encoding="utf-8", errors="replace").splitlines():
            if "=" in line:
                k, v = line.split("=", 1)
                meta[k] = v
    print(
        f"  [scope:{label}] mem_max={mem_max_bytes} code={r['code']} sig={r['sig']} to={r['timed_out']} "
        f"ms={r['dt_ms']} done_rc={meta.get('rc')} done_sig={meta.get('sig')} "
        f"oom_kill={meta.get('oom_kill')} peak_bytes={meta.get('memory_peak')} "
        f"out={clip(r['stdout'])} err={clip(r['stderr'])}",
        flush=True,
    )
    return r, meta

def compile_and_export(tag: str, module: str, source: str, targets: list, abort_on_panic: bool = True):
    d = work / f"exp_{tag}"
    d.mkdir(parents=True, exist_ok=True)
    lean_f = f"{module}.lean"
    olean_f = f"{module}.olean"
    (d / lean_f).write_text(source, encoding="utf-8")
    rc = run_wait4([lean, "-o", olean_f, lean_f], cwd=d, env={})
    if rc["code"] != 0:
        show(f"compile-fail:{tag}", rc)
        raise RuntimeError(f"lean failed for {tag}")
    exp_env = {"LEAN_SYSROOT": str(pkg), "LEAN_PATH": str(d), "TMPDIR": str(d)}
    if abort_on_panic:
        exp_env["LEAN_ABORT_ON_PANIC"] = "1"
    args = [leanexport, module, "--"] + list(targets)
    out_path = d / f"{tag}.ndjson"
    t0 = time.monotonic()
    with open(out_path, "wb") as out_f:
        p = subprocess.Popen(
            [str(c) for c in args],
            cwd=str(d),
            env=exp_env,
            stdin=subprocess.DEVNULL,
            stdout=out_f,
            stderr=subprocess.PIPE,
        )
        err_box = []
        t_err = threading.Thread(target=_drain, args=(p.stderr, 65536, err_box), daemon=True)
        t_err.start()
        timed_out = [False]
        def on_timeout():
            timed_out[0] = True
            try:
                os.kill(p.pid, signal.SIGKILL)
            except OSError:
                pass
        timer = threading.Timer(120, on_timeout)
        timer.start()
        try:
            _, status, rusage = os.wait4(p.pid, 0)
        finally:
            timer.cancel()
        t_err.join(timeout=5)
        p.stderr.close()
    dt_ms = (time.monotonic() - t0) * 1000.0
    sig = os.WTERMSIG(status) if os.WIFSIGNALED(status) else None
    code = os.WEXITSTATUS(status) if os.WIFEXITED(status) else None
    re = {
        "code": code,
        "sig": sig,
        "timed_out": timed_out[0],
        "dt_ms": round(dt_ms, 2),
        "rss_kib": rusage.ru_maxrss,
        "stdout": out_path.read_bytes()[:4096],
        "stderr": err_box[0] if err_box else b"",
    }
    return out_path, re

print("================ CHECKER BEHAVIOR PROBE START ================", flush=True)
print(f"cpu_count={os.cpu_count()}", flush=True)
for line in Path("/proc/meminfo").read_text().splitlines()[:3]:
    print(" ", line, flush=True)

print("\n--- SECTION 1: BINARIES AND DYNAMIC LIBRARIES ---", flush=True)
for name, binp in [("con-ron", con_ron), ("leanchecker-paranoid", paranoid)]:
    print(f"  binary={name} size={binp.stat().st_size} sha256={sha256_file(binp)}", flush=True)
    for tool, targs in [("ldd", ["ldd", str(binp)]), ("readelf", ["readelf", "-d", str(binp)])]:
        if shutil.which(tool):
            r = run_wait4(targs, env={"PATH": "/usr/bin:/bin"})
            print(f"  [{name}:{tool}] code={r['code']}\n{r['stdout'].decode('utf-8', 'replace').rstrip()}", flush=True)
            if r["stderr"]:
                print(f"  [{name}:{tool}:stderr] {clip(r['stderr'])}", flush=True)

print("\n--- SECTION 2: EMPTY EXPORTS, HELP, CLI AND NONEXISTENT TARGETS ---", flush=True)
scratch = work / "scratch"
scratch.mkdir()
base_env = {"TMPDIR": str(scratch), "LEAN_NUM_THREADS": "1"}

empty_f = work / "empty.ndjson"
empty_f.write_bytes(b"")

meta_line = (
    '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},'
    '"format":{"version":"3.1.0"},'
    '"lean":{"version":"4.37.1","githash":"6be762c4573d467cf3159beda61a8e74cc269a36"}}}\n'
)
hdr_only_f = work / "header_only.ndjson"
hdr_only_f.write_text(meta_line, encoding="utf-8")

ind_src = (repo / "corpus" / "core" / "induction.lean").read_text(encoding="utf-8")
ind_path, _ = compile_and_export("induction_probe", "InductionProbe", ind_src, ["total_append"])

# Nonexistent target passed to leanexport without and with LEAN_ABORT_ON_PANIC=1
notgt_noabort_path, notgt_noabort_re = compile_and_export(
    "notgt_noabort", "NoTgtA", ind_src, ["NoSuchTheorem"], abort_on_panic=False
)
show("leanexport-notgt-noabort", notgt_noabort_re)
print(f"  [notgt-noabort-bytes] len={notgt_noabort_path.stat().st_size} content={clip(notgt_noabort_path.read_bytes())}", flush=True)

notgt_abort_path, notgt_abort_re = compile_and_export(
    "notgt_abort", "NoTgtB", ind_src, ["NoSuchTheorem"], abort_on_panic=True
)
show("leanexport-notgt-abort", notgt_abort_re)
print(f"  [notgt-abort-bytes] len={notgt_abort_path.stat().st_size} content={clip(notgt_abort_path.read_bytes())}", flush=True)

missing_f = work / "does_not_exist.ndjson"
dir_f = work / "some_dir"
dir_f.mkdir()
fifo_f = work / "some_fifo"
os.mkfifo(fifo_f)

cli_cases = [
    ("con-ron:empty-file", [con_ron, "--jobs=1", "--", empty_f]),
    ("paranoid:empty-file", [paranoid, "--from-export", empty_f]),
    ("con-ron:header-only", [con_ron, "--jobs=1", "--", hdr_only_f]),
    ("paranoid:header-only", [paranoid, "--from-export", hdr_only_f]),
    ("con-ron:notgt-noabort-export", [con_ron, "--jobs=1", "--", notgt_noabort_path]),
    ("paranoid:notgt-noabort-export", [paranoid, "--from-export", notgt_noabort_path]),
    ("con-ron:help", [con_ron, "--help"]),
    ("paranoid:help", [paranoid, "--help"]),
    ("paranoid:from-export-help", [paranoid, "--from-export", "--help"]),
    ("con-ron:no-args", [con_ron]),
    ("paranoid:from-export-no-file", [paranoid, "--from-export"]),
    ("con-ron:missing-file", [con_ron, "--jobs=1", "--", missing_f]),
    ("paranoid:missing-file", [paranoid, "--from-export", missing_f]),
    ("con-ron:dir", [con_ron, "--jobs=1", "--", dir_f]),
    ("paranoid:dir", [paranoid, "--from-export", dir_f]),
    ("con-ron:fifo", [con_ron, "--jobs=1", "--", fifo_f]),
    ("paranoid:fifo-3s", [paranoid, "--from-export", fifo_f]),
    ("con-ron:unknown-flag", [con_ron, "--bogus", "--", ind_path]),
    ("paranoid:unknown-flag", [paranoid, "--from-export", "--bogus", ind_path]),
    ("con-ron:empty-env", [con_ron, "--jobs=1", "--", ind_path]),
    ("paranoid:empty-env", [paranoid, "--from-export", ind_path]),
]
for label, cmd in cli_cases:
    env = {} if label.endswith("empty-env") else base_env
    to = 3 if "fifo" in label else 30
    show(label, run_wait4(cmd, cwd=scratch, env=env, timeout=to))

print("\n--- SECTION 3: FULL EXIT CODE TABLE AND QUOT POST-CHECK ---", flush=True)
# 3a. Corrupted proof term (valid 3.1.0 schema & closure, wrong type in thm.value)
triv_path, _ = compile_and_export("triv_ok", "TrivOk", "theorem bad_proof : 1 = 1 := rfl\n", ["bad_proof"])
triv_lines = triv_path.read_text(encoding="utf-8").splitlines()
mut_lines = []
t_parents = {}
bad_proof_nid = None
sort0_ie = None
mutated_thm = 0
for line in triv_lines:
    obj = json.loads(line)
    if "in" in obj and "str" in obj:
        nid = obj["in"]
        t_parents[nid] = (obj["str"]["pre"], obj["str"]["str"])
        segs, cur = [], nid
        while cur != 0 and cur in t_parents:
            p_id, s_val = t_parents[cur]
            segs.append(s_val)
            cur = p_id
        segs.reverse()
        if segs == ["bad_proof"]:
            bad_proof_nid = nid
    if "ie" in obj and obj.get("sort") == 0 and sort0_ie is None:
        sort0_ie = obj["ie"]
    if "thm" in obj and bad_proof_nid is not None and obj["thm"]["name"] == bad_proof_nid:
        assert sort0_ie is not None, "expected sort 0 before thm"
        obj["thm"]["value"] = sort0_ie
        mutated_thm += 1
        mut_lines.append(json.dumps(obj, separators=(",", ":")))
    else:
        mut_lines.append(line)
assert mutated_thm == 1, f"expected 1 bad_proof thm mutation, got {mutated_thm}"
bad_proof_f = work / "bad_proof.ndjson"
bad_proof_f.write_text("\n".join(mut_lines) + "\n", encoding="utf-8")

# 3b. Custom axiom
custom_ax_path, _ = compile_and_export(
    "custom_ax", "CustomAx",
    "axiom my_custom_ax : False\ntheorem uses_custom : False := my_custom_ax\n",
    ["uses_custom"],
)

# 3c. native_decide
native_path, _ = compile_and_export(
    "native_dec", "NativeDec",
    "theorem uses_native : 2 + 2 = 4 := by native_decide\n",
    ["uses_native"],
)

# 3d. sorryAx
unfin_src = (repo / "corpus" / "core" / "unfinished.lean").read_text(encoding="utf-8")
sorry_path, _ = compile_and_export("sorry_case", "SorryCase", unfin_src, ["later"])

# 3e. Malformed formats
bad_json_f = work / "bad_json.ndjson"
bad_json_f.write_text(meta_line + "{not valid json\n", encoding="utf-8")

no_meta_f = work / "no_meta.ndjson"
no_meta_f.write_text('{"in":1,"str":{"pre":0,"str":"A"}}\n', encoding="utf-8")

bad_utf8_f = work / "bad_utf8.ndjson"
bad_utf8_f.write_bytes(meta_line.encode("utf-8") + b'{"in":1,"str":{"pre":0,"str":"\xff"}}\n')

bad_surrogate_f = work / "bad_surrogate.ndjson"
bad_surrogate_f.write_text(meta_line + '{"in":1,"str":{"pre":0,"str":"\\uD800"}}\n', encoding="utf-8")

# 3f. Quotient post-check tamper on quotient.lean -> Difference.shift
quot_src = (repo / "corpus" / "core" / "quotient.lean").read_text(encoding="utf-8")
quot_path, _ = compile_and_export("quot_ok", "QuotOk", quot_src, ["Difference.shift"])
q_lines = quot_path.read_text(encoding="utf-8").splitlines()
parents = {}
quot_mk_nid = None
q_sort0_ie = None
q_mut_lines = []
q_mut_cnt = 0
for line in q_lines:
    obj = json.loads(line)
    if "in" in obj and "str" in obj:
        nid = obj["in"]
        parents[nid] = (obj["str"]["pre"], obj["str"]["str"])
        # Reconstruct full name
        segs, cur = [], nid
        while cur != 0 and cur in parents:
            p, s = parents[cur]
            segs.append(s)
            cur = p
        segs.reverse()
        if segs == ["Quot", "mk"]:
            quot_mk_nid = nid
    if "ie" in obj and obj.get("sort") == 0 and q_sort0_ie is None:
        q_sort0_ie = obj["ie"]
    if "quot" in obj and quot_mk_nid is not None and obj["quot"]["name"] == quot_mk_nid:
        assert q_sort0_ie is not None
        obj["quot"]["levelParams"] = []
        obj["quot"]["type"] = q_sort0_ie
        q_mut_cnt += 1
        q_mut_lines.append(json.dumps(obj, separators=(",", ":")))
    else:
        q_mut_lines.append(line)
assert q_mut_cnt == 1, f"expected 1 Quot.mk mutation, got {q_mut_cnt}"
bad_quot_f = work / "bad_quot.ndjson"
bad_quot_f.write_text("\n".join(q_mut_lines) + "\n", encoding="utf-8")

exit_cases = [
    ("accepted", ind_path),
    ("rejected-bad-proof", bad_proof_f),
    ("custom-axiom", custom_ax_path),
    ("native-decide", native_path),
    ("sorry-ax", sorry_path),
    ("malformed-json", bad_json_f),
    ("malformed-no-meta", no_meta_f),
    ("malformed-bad-utf8", bad_utf8_f),
    ("malformed-lone-surrogate", bad_surrogate_f),
    ("quot-postcheck-tamper", bad_quot_f),
]
for label, fpath in exit_cases:
    show(f"con-ron:{label}", run_wait4([con_ron, "--jobs=1", "--", fpath], cwd=scratch, env=base_env))
    show(f"paranoid:{label}", run_wait4([paranoid, "--from-export", fpath], cwd=scratch, env=base_env))

# 3g. Signal termination on a kernel-reduction theorem
slow_src = """def work : Nat -> Nat -> Nat
  | 0, k => k
  | n + 1, k => work n (k + 1) + work n (k + 2)
set_option maxHeartbeats 2000000 in
theorem slow_thm : work 15 0 = 737280 := rfl
"""
try:
    slow_path, _ = compile_and_export("slow_sig", "SlowSig", slow_src, ["slow_thm"])
    for sig_name, sig_num in [("SIGTERM", signal.SIGTERM), ("SIGKILL", signal.SIGKILL)]:
        for cname, cmd in [
            ("con-ron", [con_ron, "--jobs=1", "--", slow_path]),
            ("paranoid", [paranoid, "--from-export", slow_path]),
        ]:
            t0 = time.monotonic()
            p = subprocess.Popen([str(c) for c in cmd], cwd=str(scratch), env=base_env,
                                 stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            time.sleep(0.03)
            try:
                os.kill(p.pid, sig_num)
            except ProcessLookupError:
                pass
            _, st, ru = os.wait4(p.pid, 0)
            out_b = p.stdout.read(4096)
            err_b = p.stderr.read(4096)
            p.stdout.close(); p.stderr.close()
            code = os.WEXITSTATUS(st) if os.WIFEXITED(st) else None
            sig = os.WTERMSIG(st) if os.WIFSIGNALED(st) else None
            print(
                f"  [signal:{cname}:{sig_name}] code={code} sig={sig} ms={round((time.monotonic()-t0)*1000,2)} "
                f"out={clip(out_b)} err={clip(err_b)}",
                flush=True,
            )
except Exception as exc:
    print(f"  [signal-probe-error] {exc}", flush=True)

print("\n--- SECTION 4: OOM AND RLIMIT_AS BEHAVIOR ---", flush=True)
num_src = (repo / "corpus" / "core" / "numbers.lean").read_text(encoding="utf-8")
num_both_path, _ = compile_and_export("numbers_both", "NumbersBoth", num_src, ["factors_of_mersenne_67", "remainder"])

# Check systemd-run --user memory delegation
probe_env_pairs = [f"TMPDIR={scratch}", "LEAN_NUM_THREADS=1"]
for mem_mib in [4, 8, 16, 32, 64]:
    mem_bytes = mem_mib * 1024 * 1024
    run_in_scope(f"con-ron-oom-{mem_mib}M", mem_bytes, probe_env_pairs, [con_ron, "--jobs=1", "--", num_both_path], scratch, timeout=60)
    run_in_scope(f"paranoid-oom-{mem_mib}M", mem_bytes, probe_env_pairs, [paranoid, "--from-export", num_both_path], scratch, timeout=60)

# Worker + child checker OOM test inside cgroup v2 scope: check if parent worker survives to write result file
WORKER_OOM_PY = """import os, subprocess, sys
out_path = sys.argv[1]
child_adj = sys.argv[2]
cmd = sys.argv[3:]
def bump_adj():
    if child_adj != "none":
        try:
            with open("/proc/self/oom_score_adj", "w") as f:
                f.write(child_adj)
        except OSError:
            pass
p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, preexec_fn=bump_adj)
out, err = p.communicate()
cg = ""
for l in open("/proc/self/cgroup"):
    if l.startswith("0::"):
        cg = l[3:].strip()
peak = open(f"/sys/fs/cgroup{cg}/memory.peak").read().strip() if cg else "-1"
oom = "-1"
if cg:
    for l in open(f"/sys/fs/cgroup{cg}/memory.events"):
        if l.startswith("oom_kill "):
            oom = l.split()[1]
with open(out_path, "w") as f:
    f.write(f"worker_survived=1 child_rc={p.returncode} peak={peak} oom={oom} out_len={len(out)} err_len={len(err)}\\n")
print(f"worker_survived=1 child_rc={p.returncode} peak={peak} oom={oom}")
"""
worker_oom_script = work / "worker_oom.py"
worker_oom_script.write_text(WORKER_OOM_PY, encoding="utf-8")
print("\n--- SECTION 4b: WORKER+CHILD OOM SURVIVAL IN CGROUP V2 ---", flush=True)
for cname, ccmd in [
    ("con-ron", [con_ron, "--jobs=1", "--", num_both_path]),
    ("paranoid", [paranoid, "--from-export", num_both_path]),
]:
    for mem_mib in [8, 16, 32]:
        for adj in ["none", "900"]:
            res_f = work / f"wres_{cname}_{mem_mib}_{adj}.txt"
            if res_f.exists():
                res_f.unlink()
            run_in_scope(
                f"worker-oom:{cname}:{mem_mib}M:adj={adj}",
                mem_mib * 1024 * 1024,
                probe_env_pairs,
                [sys.executable, "-I", str(worker_oom_script), str(res_f), adj] + [str(x) for x in ccmd],
                scratch,
                timeout=60,
            )
            if res_f.is_file():
                print(f"    result_file={res_f.read_text().strip()}", flush=True)
            else:
                print("    result_file=ABSENT", flush=True)

# Compare RLIMIT_AS on con-ron (demonstrating 1 GiB virtual stack reservation vs cgroup MemoryMax)
for as_mib in [256, 512, 2048]:
    def set_as(limit=as_mib * 1024 * 1024):
        resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    show(f"con-ron:rlimit_as={as_mib}M:jobs=1", run_wait4([con_ron, "--jobs=1", "--", ind_path], cwd=scratch, env=base_env, preexec_fn=set_as))

print("\n--- SECTION 5: 7 FROZEN THEOREMS + JOBS=1,2,4 + /usr/bin/time -v vs memory.peak ---", flush=True)
has_gnu_time = Path("/usr/bin/time").is_file()
print(f"  has_usr_bin_time={has_gnu_time}", flush=True)
def run_gnu_time(label: str, cmd: list):
    if not has_gnu_time:
        return
    r = run_wait4(["/usr/bin/time", "-v"] + [str(x) for x in cmd], cwd=scratch, env=base_env)
    rss_line = ""
    for line in r["stderr"].decode("utf-8", errors="replace").splitlines():
        if "Maximum resident set size" in line or "Elapsed (wall clock)" in line:
            rss_line += line.strip() + " | "
    print(f"  [time-v:{label}] code={r['code']} {rss_line.rstrip(' | ')}", flush=True)

frozen = [
    ("case-induction", "induction", "IndM", ["total_append"]),
    ("case-indexed", "indexed", "IdxM", ["Vec.length_toList"]),
    ("case-quotient-equiv", "quotient", "QuotM1", ["Same.equivalence"]),
    ("case-quotient-shift", "quotient", "QuotM2", ["Difference.shift"]),
    ("case-numbers-mersenne", "numbers", "NumM1", ["factors_of_mersenne_67"]),
    ("case-numbers-rem", "numbers", "NumM2", ["remainder"]),
    ("case-recursion", "recursion", "RecM", ["euclid_zero"]),
    ("file-quotient", "quotient", "QuotAll", ["Same.equivalence", "Difference.shift"]),
    ("file-numbers", "numbers", "NumAll", ["factors_of_mersenne_67", "remainder"]),
]
largest_path = None
largest_bytes = 0
for cid, stem, mod, tgts in frozen:
    src = (repo / "corpus" / "core" / f"{stem}.lean").read_text(encoding="utf-8")
    epath, _ = compile_and_export(cid.replace("-", "_"), mod, src, tgts)
    ebytes = epath.stat().st_size
    elines = epath.read_bytes().count(b"\n")
    if ebytes > largest_bytes:
        largest_bytes = ebytes
        largest_path = (cid, epath)
    print(f"  === {cid} ({stem}.lean {tgts}) bytes={ebytes} lines={elines} ===", flush=True)
    for jobs in [1, 2, 4]:
        env_j = {"TMPDIR": str(scratch), "LEAN_NUM_THREADS": str(jobs)}
        show(f"{cid}:con-ron:j={jobs}", run_wait4([con_ron, f"--jobs={jobs}", "--", epath], cwd=scratch, env=env_j))
    show(f"{cid}:paranoid", run_wait4([paranoid, "--from-export", epath], cwd=scratch, env=base_env))
    run_gnu_time(f"{cid}:con-ron:j=1", [con_ron, "--jobs=1", "--", epath])
    run_gnu_time(f"{cid}:paranoid", [paranoid, "--from-export", epath])
    run_in_scope(f"{cid}:con-ron:j=1:256M", 256 * 1024 * 1024, probe_env_pairs, [con_ron, "--jobs=1", "--", epath], scratch)
    run_in_scope(f"{cid}:paranoid:256M", 256 * 1024 * 1024, probe_env_pairs, [paranoid, "--from-export", epath], scratch)

if largest_path is not None:
    lcid, lpath = largest_path
    print(f"\n--- SECTION 6: CON-RON JOBS=1,2,4 UNDER CGROUP MEMORYMAX ON LARGEST ({lcid}) ---", flush=True)
    for mem_mib in [128, 256, 512]:
        for jobs in [1, 2, 4]:
            ep = [f"TMPDIR={scratch}", f"LEAN_NUM_THREADS={jobs}"]
            run_in_scope(f"largest:con-ron:j={jobs}:{mem_mib}M", mem_mib * 1024 * 1024, ep, [con_ron, f"--jobs={jobs}", "--", lpath], scratch)

print("\n--- SECTION 7: INDUCTION LOW-MEMORY OOM REPEATABILITY (NO WORKER, 3 TRIALS EACH) ---", flush=True)
for mem_mib in [4, 8, 12]:
    for trial in [1, 2, 3]:
        run_in_scope(
            f"ind-oom:paranoid:{mem_mib}M:t{trial}",
            mem_mib * 1024 * 1024,
            probe_env_pairs,
            [paranoid, "--from-export", ind_path],
            scratch,
            timeout=60,
        )
for mem_mib in [4, 8, 12, 16]:
    for trial in [1, 2, 3]:
        run_in_scope(
            f"ind-oom:con-ron:{mem_mib}M:t{trial}",
            mem_mib * 1024 * 1024,
            probe_env_pairs,
            [con_ron, "--jobs=1", "--", ind_path],
            scratch,
            timeout=60,
        )

print("================ CHECKER BEHAVIOR PROBE END ================", flush=True)
"####;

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
