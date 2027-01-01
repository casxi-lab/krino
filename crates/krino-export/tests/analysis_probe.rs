#![forbid(unsafe_code)]

//! Temporary pinned-toolchain empirical probe for export analysis and statement
//! comparison behavior on the pinned Lean release and `con-ron`.

#[cfg(target_os = "linux")]
use std::collections::{BTreeMap, BTreeSet, HashSet};
#[cfg(target_os = "linux")]
use std::fmt::Write as _;
#[cfg(target_os = "linux")]
use std::fs;
#[cfg(target_os = "linux")]
use std::io::{Read, Write as IoWrite};
#[cfg(target_os = "linux")]
use std::path::{Path, PathBuf};
#[cfg(target_os = "linux")]
use std::process::{Command, Stdio};
#[cfg(target_os = "linux")]
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
#[cfg(target_os = "linux")]
use std::time::{Duration, Instant};

#[cfg(target_os = "linux")]
use krino_check::export::{ExportLimits, validate_export_stream};
#[cfg(target_os = "linux")]
use krino_check::json::{JsonValue, parse_json_line};
#[cfg(target_os = "linux")]
use krino_check::rewrite::rewrite_proof_spans_to_sorry;
#[cfg(target_os = "linux")]
use krino_check::seal::{RewriteSpan, SealBundleRequest, seal_export_bundle};
#[cfg(target_os = "linux")]
use krino_check::sha256::{Digest, sha256};
#[cfg(target_os = "linux")]
use krino_export::{
    ExportDispatch, ExportOptions, ExportRequest, StatementSideMode, ToolchainPaths,
    export_and_seal, make_export_resolver,
};
#[cfg(target_os = "linux")]
use krino_job::{
    CgroupPolicy, HostBackend, HostBackendConfig, JobBudget, JobClock, JobLayer, Versions,
};

#[cfg(target_os = "linux")]
const SUBPROCESS_TIMEOUT_SECS: u64 = 120;

#[cfg(target_os = "linux")]
struct TempDir(PathBuf);

#[cfg(target_os = "linux")]
impl TempDir {
    fn new(prefix: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let pid = std::process::id();
        for _ in 0..1024 {
            let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
            let p = std::env::temp_dir().join(format!("{prefix}-{pid}-{seq}"));
            match fs::create_dir(&p) {
                Ok(()) => return Self(p),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("create temp dir {}: {e}", p.display()),
            }
        }
        panic!("unique temp dir exhausted");
    }
    fn path(&self) -> &Path {
        &self.0
    }
}

#[cfg(target_os = "linux")]
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(target_os = "linux")]
#[derive(Clone)]
struct MonotonicClock(Instant);

#[cfg(target_os = "linux")]
impl JobClock for MonotonicClock {
    fn now_ns(&mut self) -> u64 {
        u64::try_from(self.0.elapsed().as_nanos()).unwrap_or(u64::MAX)
    }
    fn fork(&self) -> Box<dyn JobClock> {
        Box::new(self.clone())
    }
}

#[cfg(target_os = "linux")]
enum TimedOutput {
    Finished {
        code: Option<i32>,
        stdout: Vec<u8>,
        stderr: Vec<u8>,
        elapsed_ms: u128,
    },
    TimedOut {
        timeout_secs: u64,
        stdout: Vec<u8>,
        stderr: Vec<u8>,
    },
}

#[cfg(target_os = "linux")]
fn run_with_timeout(cmd: &mut Command, timeout_secs: u64) -> Result<TimedOutput, String> {
    let start = Instant::now();
    let mut child = cmd
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawn failed: {e}"))?;
    let mut stdout_pipe = child.stdout.take().expect("piped stdout");
    let mut stderr_pipe = child.stderr.take().expect("piped stderr");
    let h_out = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stdout_pipe.read_to_end(&mut buf);
        buf
    });
    let h_err = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stderr_pipe.read_to_end(&mut buf);
        buf
    });
    let deadline = Duration::from_secs(timeout_secs);
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                let stdout = h_out.join().unwrap_or_default();
                let stderr = h_err.join().unwrap_or_default();
                return Ok(TimedOutput::Finished {
                    code: status.code(),
                    stdout,
                    stderr,
                    elapsed_ms: start.elapsed().as_millis(),
                });
            }
            Ok(None) => {
                if start.elapsed() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    let stdout = h_out.join().unwrap_or_default();
                    let stderr = h_err.join().unwrap_or_default();
                    return Ok(TimedOutput::TimedOut {
                        timeout_secs,
                        stdout,
                        stderr,
                    });
                }
                std::thread::sleep(Duration::from_millis(50));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!("wait failed: {e}"));
            }
        }
    }
}

#[cfg(target_os = "linux")]
fn fmt_timed_output(res: Result<TimedOutput, String>) -> String {
    match res {
        Ok(TimedOutput::Finished {
            code,
            stdout,
            stderr,
            elapsed_ms,
        }) => format!(
            "code={code:?} ms={elapsed_ms} stdout={:?} stderr={:?}",
            String::from_utf8_lossy(&stdout),
            String::from_utf8_lossy(&stderr)
        ),
        Ok(TimedOutput::TimedOut {
            timeout_secs,
            stdout,
            stderr,
        }) => format!(
            "TIMEOUT({timeout_secs}s) stdout={:?} stderr={:?}",
            String::from_utf8_lossy(&stdout),
            String::from_utf8_lossy(&stderr)
        ),
        Err(e) => format!("ERR({e})"),
    }
}

#[cfg(target_os = "linux")]
fn flush_section(report: &mut String, section: &str) {
    report.push_str(section);
    let mut err = std::io::stderr();
    let _ = err.write_all(section.as_bytes());
    let _ = err.flush();
}

#[cfg(target_os = "linux")]
fn parse_pinned_program_digest(toml_text: &str, program: &str) -> Digest {
    let mut in_programs = false;
    for raw in toml_text.lines() {
        let line = raw.trim();
        if line.starts_with('[') {
            in_programs = line == "[programs]";
            continue;
        }
        if !in_programs || line.is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some((k, v)) = line.split_once('=')
            && k.trim() == program
        {
            return Digest::from_hex(v.trim().trim_matches('"')).expect("valid hex digest");
        }
    }
    panic!("program {program:?} not found in toolchain/lean.toml");
}

#[cfg(target_os = "linux")]
struct ProbeTools {
    tc: ToolchainPaths,
    con_ron: PathBuf,
    paranoid: PathBuf,
}

#[cfg(target_os = "linux")]
impl ProbeTools {
    fn load() -> Self {
        let root = match std::env::var_os("KRINO_LEAN_TOOLCHAIN_DIR") {
            Some(v) if !v.is_empty() => PathBuf::from(v),
            _ => panic!("KRINO_LEAN_TOOLCHAIN_DIR must be set"),
        };
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let lean_toml = fs::read_to_string(repo_root.join("toolchain/lean.toml"))
            .expect("read toolchain/lean.toml");
        let bin = root.join("bin");
        let tc = ToolchainPaths {
            root: root.clone(),
            lean: bin.join("lean"),
            leanexport: bin.join("leanexport"),
            expected_lean_sha256: parse_pinned_program_digest(&lean_toml, "lean"),
            expected_leanexport_sha256: parse_pinned_program_digest(&lean_toml, "leanexport"),
        };
        tc.verify_digests().expect("verify toolchain digests");
        Self {
            tc,
            con_ron: bin.join("con-ron"),
            paranoid: bin.join("leanchecker-paranoid"),
        }
    }

    fn compile_and_export(
        &self,
        dir: &Path,
        module: &str,
        source: &str,
        targets: &[&str],
    ) -> Result<Vec<u8>, String> {
        let lean_file = format!("{module}.lean");
        let olean_file = format!("{module}.olean");
        fs::write(dir.join(&lean_file), source).map_err(|e| format!("write: {e}"))?;
        let mut compile_cmd = Command::new(&self.tc.lean);
        compile_cmd
            .args(["-j", "1", "-o", &olean_file, &lean_file])
            .current_dir(dir)
            .env_clear()
            .env("LEAN_SYSROOT", &self.tc.root)
            .env("LEAN_PATH", dir)
            .env("LEAN_ABORT_ON_PANIC", "1")
            .env("TMPDIR", dir);
        match run_with_timeout(&mut compile_cmd, SUBPROCESS_TIMEOUT_SECS)? {
            TimedOutput::Finished { code: Some(0), .. } => {}
            other => return Err(format!("lean failed: {}", fmt_timed_output(Ok(other)))),
        }

        let mut args = vec![module, "--"];
        args.extend_from_slice(targets);
        let mut exp_cmd = Command::new(&self.tc.leanexport);
        exp_cmd
            .args(args)
            .current_dir(dir)
            .env_clear()
            .env("LEAN_SYSROOT", &self.tc.root)
            .env("LEAN_PATH", dir)
            .env("LEAN_ABORT_ON_PANIC", "1")
            .env("LEAN_NUM_THREADS", "1")
            .env("TMPDIR", dir);
        match run_with_timeout(&mut exp_cmd, SUBPROCESS_TIMEOUT_SECS)? {
            TimedOutput::Finished {
                code: Some(0),
                stdout,
                ..
            } => Ok(stdout),
            other => Err(format!(
                "leanexport failed: {}",
                fmt_timed_output(Ok(other))
            )),
        }
    }

    fn run_con_ron(&self, path: &Path) -> String {
        let mut cmd = Command::new(&self.con_ron);
        cmd.args(["--verified", "--jobs=1", "--"])
            .arg(path)
            .env_clear();
        fmt_timed_output(run_with_timeout(&mut cmd, SUBPROCESS_TIMEOUT_SECS))
    }

    fn run_con_ron_compare(&self, challenge: &Path, solution: &Path) -> String {
        let mut cmd = Command::new(&self.con_ron);
        cmd.args(["--verified", "--jobs=1", "--compare", "--"])
            .arg(challenge)
            .arg(solution)
            .env_clear();
        fmt_timed_output(run_with_timeout(&mut cmd, SUBPROCESS_TIMEOUT_SECS))
    }

    fn run_paranoid(&self, path: &Path) -> String {
        let mut cmd = Command::new(&self.paranoid);
        cmd.arg("--from-export")
            .arg(path)
            .env_clear()
            .env("LEAN_ABORT_ON_PANIC", "1");
        fmt_timed_output(run_with_timeout(&mut cmd, SUBPROCESS_TIMEOUT_SECS))
    }
}

#[cfg(target_os = "linux")]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum NamePart {
    Str(String),
    Num(u64),
}

#[cfg(target_os = "linux")]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct StructName(Vec<NamePart>);

#[cfg(target_os = "linux")]
impl StructName {
    fn display(&self) -> String {
        if self.0.is_empty() {
            return "[anonymous]".to_owned();
        }
        self.0
            .iter()
            .map(|p| match p {
                NamePart::Str(s) => s.clone(),
                NamePart::Num(n) => n.to_string(),
            })
            .collect::<Vec<_>>()
            .join(".")
    }
}

#[cfg(target_os = "linux")]
#[derive(Clone, Debug)]
enum ProbeLevel {
    Zero,
    Succ(usize),
    Max(usize, usize),
    Imax(usize, usize),
    Param(usize),
}

#[cfg(target_os = "linux")]
#[derive(Clone, Debug)]
enum ProbeExpr {
    BVar(u64),
    Sort(usize),
    Const(usize, Vec<usize>),
    App(usize, usize),
    Lam(usize, usize, usize, String),
    ForallE(usize, usize, usize, String),
    LetE(usize, usize, usize, usize, bool),
    Proj(usize, u64, usize),
    NatVal(String),
    StrVal(String),
}

#[cfg(target_os = "linux")]
#[derive(Clone, Debug, PartialEq, Eq)]
struct ProbeRecRule {
    ctor: StructName,
    nfields: u64,
    rhs: usize,
}

#[cfg(target_os = "linux")]
#[derive(Clone, Debug)]
enum ProbeDeclDetail {
    Axiom,
    Quot(String),
    Def {
        value: usize,
        hints: String,
    },
    Opaque {
        value: usize,
    },
    Thm {
        value: usize,
    },
    Ind {
        num_params: u64,
        num_indices: u64,
        num_nested: u64,
        is_rec: bool,
        is_reflexive: bool,
        all: Vec<StructName>,
        ctors: Vec<StructName>,
    },
    Ctor {
        induct: StructName,
        cidx: u64,
        num_params: u64,
        num_fields: u64,
    },
    Rec {
        all: Vec<StructName>,
        num_params: u64,
        num_indices: u64,
        num_motives: u64,
        num_minors: u64,
        k: bool,
        rules: Vec<ProbeRecRule>,
    },
}

#[cfg(target_os = "linux")]
impl ProbeDeclDetail {
    fn kind_str(&self) -> &'static str {
        match self {
            Self::Axiom => "axiom",
            Self::Quot(_) => "quot",
            Self::Def { .. } => "def",
            Self::Opaque { .. } => "opaque",
            Self::Thm { .. } => "thm",
            Self::Ind { .. } => "ind",
            Self::Ctor { .. } => "ctor",
            Self::Rec { .. } => "rec",
        }
    }
}

#[cfg(target_os = "linux")]
#[derive(Clone, Debug)]
struct ProbeDecl {
    level_params: Vec<StructName>,
    ty: usize,
    detail: ProbeDeclDetail,
    block_mates: Vec<StructName>,
}

#[cfg(target_os = "linux")]
struct ProbeEnv {
    bytes: usize,
    lines: usize,
    names: Vec<StructName>,
    levels: Vec<ProbeLevel>,
    exprs: Vec<ProbeExpr>,
    decls: BTreeMap<StructName, ProbeDecl>,
    by_display: BTreeMap<String, StructName>,
    axioms: Vec<String>,
}

#[cfg(target_os = "linux")]
fn j_u64(v: &JsonValue) -> u64 {
    match v {
        JsonValue::Number(s) => s.parse().expect("u64"),
        _ => panic!("expected number, got {v:?}"),
    }
}

#[cfg(target_os = "linux")]
fn j_usize(v: &JsonValue) -> usize {
    usize::try_from(j_u64(v)).expect("usize")
}

#[cfg(target_os = "linux")]
fn j_str(v: &JsonValue) -> &str {
    match v {
        JsonValue::String(s) => s.as_str(),
        _ => panic!("expected string, got {v:?}"),
    }
}

#[cfg(target_os = "linux")]
fn j_bool(v: &JsonValue) -> bool {
    match v {
        JsonValue::Bool(b) => *b,
        _ => panic!("expected bool, got {v:?}"),
    }
}

#[cfg(target_os = "linux")]
fn j_obj(v: &JsonValue) -> &BTreeMap<String, JsonValue> {
    match v {
        JsonValue::Object(m) => m,
        _ => panic!("expected object, got {v:?}"),
    }
}

#[cfg(target_os = "linux")]
fn j_arr(v: &JsonValue) -> &[JsonValue] {
    match v {
        JsonValue::Array(a) => a,
        _ => panic!("expected array, got {v:?}"),
    }
}

#[cfg(target_os = "linux")]
fn j_hints(v: &JsonValue) -> String {
    match v {
        JsonValue::String(s) => s.clone(),
        JsonValue::Object(m) => format!("regular({})", j_u64(&m["regular"])),
        _ => panic!("unexpected hints {v:?}"),
    }
}

#[cfg(target_os = "linux")]
impl ProbeEnv {
    fn parse(bytes: &[u8]) -> Self {
        let text = std::str::from_utf8(bytes).expect("export utf8");
        let mut names = vec![StructName(Vec::new())];
        let mut levels = vec![ProbeLevel::Zero];
        let mut exprs = Vec::new();
        let mut decls = BTreeMap::new();
        let mut by_display = BTreeMap::new();
        let mut axioms = Vec::new();
        let mut line_count = 0usize;

        for (i, line) in text.lines().enumerate() {
            line_count += 1;
            if i == 0 {
                continue;
            }
            let obj = match parse_json_line(line, 32).expect("parse export line") {
                JsonValue::Object(m) => m,
                _ => panic!("line not object"),
            };
            if obj.contains_key("in") {
                let mut parts = if let Some(s) = obj.get("str") {
                    let o = j_obj(s);
                    let mut p = names[j_usize(&o["pre"])].0.clone();
                    p.push(NamePart::Str(j_str(&o["str"]).to_owned()));
                    p
                } else if let Some(n) = obj.get("num") {
                    let o = j_obj(n);
                    let mut p = names[j_usize(&o["pre"])].0.clone();
                    p.push(NamePart::Num(j_u64(&o["i"])));
                    p
                } else {
                    panic!("unknown name line")
                };
                parts.shrink_to_fit();
                names.push(StructName(parts));
            } else if obj.contains_key("il") {
                let lv = if let Some(v) = obj.get("succ") {
                    ProbeLevel::Succ(j_usize(v))
                } else if let Some(v) = obj.get("param") {
                    ProbeLevel::Param(j_usize(v))
                } else if let Some(v) = obj.get("max") {
                    let a = j_arr(v);
                    ProbeLevel::Max(j_usize(&a[0]), j_usize(&a[1]))
                } else if let Some(v) = obj.get("imax") {
                    let a = j_arr(v);
                    ProbeLevel::Imax(j_usize(&a[0]), j_usize(&a[1]))
                } else {
                    panic!("unknown level")
                };
                levels.push(lv);
            } else if obj.contains_key("ie") {
                let ex = if let Some(v) = obj.get("bvar") {
                    ProbeExpr::BVar(j_u64(v))
                } else if let Some(v) = obj.get("sort") {
                    ProbeExpr::Sort(j_usize(v))
                } else if let Some(v) = obj.get("const") {
                    let o = j_obj(v);
                    let us = j_arr(&o["us"]).iter().map(j_usize).collect();
                    ProbeExpr::Const(j_usize(&o["name"]), us)
                } else if let Some(v) = obj.get("app") {
                    let o = j_obj(v);
                    ProbeExpr::App(j_usize(&o["fn"]), j_usize(&o["arg"]))
                } else if let Some(v) = obj.get("lam") {
                    let o = j_obj(v);
                    ProbeExpr::Lam(
                        j_usize(&o["name"]),
                        j_usize(&o["type"]),
                        j_usize(&o["body"]),
                        j_str(&o["binderInfo"]).to_owned(),
                    )
                } else if let Some(v) = obj.get("forallE") {
                    let o = j_obj(v);
                    ProbeExpr::ForallE(
                        j_usize(&o["name"]),
                        j_usize(&o["type"]),
                        j_usize(&o["body"]),
                        j_str(&o["binderInfo"]).to_owned(),
                    )
                } else if let Some(v) = obj.get("letE") {
                    let o = j_obj(v);
                    ProbeExpr::LetE(
                        j_usize(&o["name"]),
                        j_usize(&o["type"]),
                        j_usize(&o["value"]),
                        j_usize(&o["body"]),
                        j_bool(&o["nondep"]),
                    )
                } else if let Some(v) = obj.get("proj") {
                    let o = j_obj(v);
                    ProbeExpr::Proj(
                        j_usize(&o["typeName"]),
                        j_u64(&o["idx"]),
                        j_usize(&o["struct"]),
                    )
                } else if let Some(v) = obj.get("natVal") {
                    ProbeExpr::NatVal(j_str(v).to_owned())
                } else if let Some(v) = obj.get("strVal") {
                    ProbeExpr::StrVal(j_str(v).to_owned())
                } else {
                    panic!("unknown expr line {line}")
                };
                exprs.push(ex);
            } else if let Some((kind, val)) = obj.iter().next() {
                if kind == "inductive" {
                    let ind = j_obj(val);
                    let mut mates = Vec::new();
                    for sec in ["types", "ctors", "recs"] {
                        for item in j_arr(&ind[sec]) {
                            mates.push(names[j_usize(&j_obj(item)["name"])].clone());
                        }
                    }
                    for item in j_arr(&ind["types"]) {
                        let o = j_obj(item);
                        let name = names[j_usize(&o["name"])].clone();
                        let lps = j_arr(&o["levelParams"])
                            .iter()
                            .map(|x| names[j_usize(x)].clone())
                            .collect();
                        let detail = ProbeDeclDetail::Ind {
                            num_params: j_u64(&o["numParams"]),
                            num_indices: j_u64(&o["numIndices"]),
                            num_nested: j_u64(&o["numNested"]),
                            is_rec: j_bool(&o["isRec"]),
                            is_reflexive: j_bool(&o["isReflexive"]),
                            all: j_arr(&o["all"])
                                .iter()
                                .map(|x| names[j_usize(x)].clone())
                                .collect(),
                            ctors: j_arr(&o["ctors"])
                                .iter()
                                .map(|x| names[j_usize(x)].clone())
                                .collect(),
                        };
                        by_display.insert(name.display(), name.clone());
                        decls.insert(
                            name,
                            ProbeDecl {
                                level_params: lps,
                                ty: j_usize(&o["type"]),
                                detail,
                                block_mates: mates.clone(),
                            },
                        );
                    }
                    for item in j_arr(&ind["ctors"]) {
                        let o = j_obj(item);
                        let name = names[j_usize(&o["name"])].clone();
                        let lps = j_arr(&o["levelParams"])
                            .iter()
                            .map(|x| names[j_usize(x)].clone())
                            .collect();
                        let detail = ProbeDeclDetail::Ctor {
                            induct: names[j_usize(&o["induct"])].clone(),
                            cidx: j_u64(&o["cidx"]),
                            num_params: j_u64(&o["numParams"]),
                            num_fields: j_u64(&o["numFields"]),
                        };
                        by_display.insert(name.display(), name.clone());
                        decls.insert(
                            name,
                            ProbeDecl {
                                level_params: lps,
                                ty: j_usize(&o["type"]),
                                detail,
                                block_mates: mates.clone(),
                            },
                        );
                    }
                    for item in j_arr(&ind["recs"]) {
                        let o = j_obj(item);
                        let name = names[j_usize(&o["name"])].clone();
                        let lps = j_arr(&o["levelParams"])
                            .iter()
                            .map(|x| names[j_usize(x)].clone())
                            .collect();
                        let rules = j_arr(&o["rules"])
                            .iter()
                            .map(|r| {
                                let ro = j_obj(r);
                                ProbeRecRule {
                                    ctor: names[j_usize(&ro["ctor"])].clone(),
                                    nfields: j_u64(&ro["nfields"]),
                                    rhs: j_usize(&ro["rhs"]),
                                }
                            })
                            .collect();
                        let detail = ProbeDeclDetail::Rec {
                            all: j_arr(&o["all"])
                                .iter()
                                .map(|x| names[j_usize(x)].clone())
                                .collect(),
                            num_params: j_u64(&o["numParams"]),
                            num_indices: j_u64(&o["numIndices"]),
                            num_motives: j_u64(&o["numMotives"]),
                            num_minors: j_u64(&o["numMinors"]),
                            k: j_bool(&o["k"]),
                            rules,
                        };
                        by_display.insert(name.display(), name.clone());
                        decls.insert(
                            name,
                            ProbeDecl {
                                level_params: lps,
                                ty: j_usize(&o["type"]),
                                detail,
                                block_mates: mates.clone(),
                            },
                        );
                    }
                } else {
                    let o = j_obj(val);
                    let name = names[j_usize(&o["name"])].clone();
                    let lps = j_arr(&o["levelParams"])
                        .iter()
                        .map(|x| names[j_usize(x)].clone())
                        .collect();
                    let ty = j_usize(&o["type"]);
                    let detail = match kind.as_str() {
                        "axiom" => {
                            axioms.push(name.display());
                            ProbeDeclDetail::Axiom
                        }
                        "quot" => ProbeDeclDetail::Quot(j_str(&o["kind"]).to_owned()),
                        "def" => ProbeDeclDetail::Def {
                            value: j_usize(&o["value"]),
                            hints: j_hints(&o["hints"]),
                        },
                        "opaque" => ProbeDeclDetail::Opaque {
                            value: j_usize(&o["value"]),
                        },
                        "thm" => ProbeDeclDetail::Thm {
                            value: j_usize(&o["value"]),
                        },
                        other => panic!("unknown decl kind {other}"),
                    };
                    by_display.insert(name.display(), name.clone());
                    decls.insert(
                        name,
                        ProbeDecl {
                            level_params: lps,
                            ty,
                            detail,
                            block_mates: Vec::new(),
                        },
                    );
                }
            }
        }

        Self {
            bytes: bytes.len(),
            lines: line_count,
            names,
            levels,
            exprs,
            decls,
            by_display,
            axioms,
        }
    }

    fn lookup_display(&self, disp: &str) -> Option<&StructName> {
        self.by_display.get(disp)
    }

    fn fmt_level(&self, id: usize, depth: usize) -> String {
        if depth > 16 {
            return "...".to_owned();
        }
        match self.levels[id] {
            ProbeLevel::Zero => "0".to_owned(),
            ProbeLevel::Succ(u) => format!("succ({})", self.fmt_level(u, depth + 1)),
            ProbeLevel::Max(a, b) => format!(
                "max({},{})",
                self.fmt_level(a, depth + 1),
                self.fmt_level(b, depth + 1)
            ),
            ProbeLevel::Imax(a, b) => format!(
                "imax({},{})",
                self.fmt_level(a, depth + 1),
                self.fmt_level(b, depth + 1)
            ),
            ProbeLevel::Param(n) => self.names[n].display(),
        }
    }

    fn fmt_expr(&self, id: usize, depth: usize) -> String {
        if depth > 18 {
            return "...".to_owned();
        }
        match &self.exprs[id] {
            ProbeExpr::BVar(i) => format!("#{i}"),
            ProbeExpr::Sort(l) => format!("Sort({})", self.fmt_level(*l, 0)),
            ProbeExpr::Const(n, us) => {
                if us.is_empty() {
                    self.names[*n].display()
                } else {
                    let ls: Vec<String> = us.iter().map(|u| self.fmt_level(*u, 0)).collect();
                    format!("{}.{{{}}}", self.names[*n].display(), ls.join(","))
                }
            }
            ProbeExpr::App(f, a) => {
                format!(
                    "({} {})",
                    self.fmt_expr(*f, depth + 1),
                    self.fmt_expr(*a, depth + 1)
                )
            }
            ProbeExpr::Lam(n, t, b, bi) => format!(
                "(lam[{bi}] {}:{} => {})",
                self.names[*n].display(),
                self.fmt_expr(*t, depth + 1),
                self.fmt_expr(*b, depth + 1)
            ),
            ProbeExpr::ForallE(n, t, b, bi) => format!(
                "(forall[{bi}] {}:{} => {})",
                self.names[*n].display(),
                self.fmt_expr(*t, depth + 1),
                self.fmt_expr(*b, depth + 1)
            ),
            ProbeExpr::LetE(n, t, v, b, nd) => format!(
                "(let[nd={nd}] {}:{} := {} in {})",
                self.names[*n].display(),
                self.fmt_expr(*t, depth + 1),
                self.fmt_expr(*v, depth + 1),
                self.fmt_expr(*b, depth + 1)
            ),
            ProbeExpr::Proj(tn, idx, s) => {
                format!(
                    "(proj {}.{} {})",
                    self.names[*tn].display(),
                    idx,
                    self.fmt_expr(*s, depth + 1)
                )
            }
            ProbeExpr::NatVal(s) => format!("nat({s})"),
            ProbeExpr::StrVal(s) => format!("str({s:?})"),
        }
    }

    fn expr_consts(&self, root: usize) -> BTreeSet<StructName> {
        let mut out = BTreeSet::new();
        let mut seen = HashSet::new();
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            match &self.exprs[id] {
                ProbeExpr::BVar(_) | ProbeExpr::Sort(_) => {}
                ProbeExpr::NatVal(_) => {
                    out.insert(StructName(vec![NamePart::Str("Nat".to_owned())]));
                }
                ProbeExpr::StrVal(_) => {
                    out.insert(StructName(vec![
                        NamePart::Str("Char".to_owned()),
                        NamePart::Str("ofNat".to_owned()),
                    ]));
                    out.insert(StructName(vec![
                        NamePart::Str("String".to_owned()),
                        NamePart::Str("ofList".to_owned()),
                    ]));
                }
                ProbeExpr::Const(n, _) => {
                    out.insert(self.names[*n].clone());
                }
                ProbeExpr::App(f, a) => {
                    stack.push(*f);
                    stack.push(*a);
                }
                ProbeExpr::Lam(_, t, b, _) | ProbeExpr::ForallE(_, t, b, _) => {
                    stack.push(*t);
                    stack.push(*b);
                }
                ProbeExpr::LetE(_, t, v, b, _) => {
                    stack.push(*t);
                    stack.push(*v);
                    stack.push(*b);
                }
                ProbeExpr::Proj(tn, _, s) => {
                    out.insert(self.names[*tn].clone());
                    stack.push(*s);
                }
            }
        }
        out
    }

    /// Statement-closure: starts from `target`'s type only; follows def/opaque values
    /// and full inductive blocks (including recursor rule RHS), while for `thm`/`axiom`/`quot`
    /// follows type only.
    fn statement_dep_closure(&self, target: &StructName) -> BTreeSet<StructName> {
        let Some(tdecl) = self.decls.get(target) else {
            return BTreeSet::new();
        };
        let mut visited = BTreeSet::new();
        let mut queue: Vec<StructName> = self.expr_consts(tdecl.ty).into_iter().collect();
        while let Some(name) = queue.pop() {
            if !visited.insert(name.clone()) {
                continue;
            }
            let Some(d) = self.decls.get(&name) else {
                continue;
            };
            for c in self.expr_consts(d.ty) {
                if !visited.contains(&c) {
                    queue.push(c);
                }
            }
            match &d.detail {
                ProbeDeclDetail::Def { value, .. } | ProbeDeclDetail::Opaque { value } => {
                    for c in self.expr_consts(*value) {
                        if !visited.contains(&c) {
                            queue.push(c);
                        }
                    }
                }
                ProbeDeclDetail::Rec { rules, .. } => {
                    for r in rules {
                        if !visited.contains(&r.ctor) {
                            queue.push(r.ctor.clone());
                        }
                        for c in self.expr_consts(r.rhs) {
                            if !visited.contains(&c) {
                                queue.push(c);
                            }
                        }
                    }
                }
                _ => {}
            }
            for mate in &d.block_mates {
                if !visited.contains(mate) {
                    queue.push(mate.clone());
                }
            }
        }
        visited
    }
}

#[cfg(target_os = "linux")]
fn levels_eq(
    a: &ProbeEnv,
    b: &ProbeEnv,
    lps_a: &[StructName],
    lps_b: &[StructName],
    la: usize,
    lb: usize,
) -> bool {
    let mut stack = vec![(la, lb)];
    let mut seen: HashSet<(usize, usize)> = HashSet::new();
    while let Some((x, y)) = stack.pop() {
        if !seen.insert((x, y)) {
            continue;
        }
        match (&a.levels[x], &b.levels[y]) {
            (ProbeLevel::Zero, ProbeLevel::Zero) => {}
            (ProbeLevel::Succ(u), ProbeLevel::Succ(v)) => stack.push((*u, *v)),
            (ProbeLevel::Max(u1, u2), ProbeLevel::Max(v1, v2))
            | (ProbeLevel::Imax(u1, u2), ProbeLevel::Imax(v1, v2)) => {
                stack.push((*u1, *v1));
                stack.push((*u2, *v2));
            }
            (ProbeLevel::Param(na), ProbeLevel::Param(nb)) => {
                let pa = lps_a.iter().position(|n| n == &a.names[*na]);
                let pb = lps_b.iter().position(|n| n == &b.names[*nb]);
                match (pa, pb) {
                    (Some(i), Some(j)) => {
                        if i != j {
                            return false;
                        }
                    }
                    (None, None) => {
                        if a.names[*na] != b.names[*nb] {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    true
}

/// Full non-recursive structural expression comparison up to level-parameter position
/// renaming, ignoring binder names, `binderInfo`, and `letE.nondep`, memoized on `(ea, eb)`.
#[cfg(target_os = "linux")]
fn exprs_eq(
    a: &ProbeEnv,
    b: &ProbeEnv,
    lps_a: &[StructName],
    lps_b: &[StructName],
    ea: usize,
    eb: usize,
) -> bool {
    let mut stack = vec![(ea, eb)];
    let mut seen: HashSet<(usize, usize)> = HashSet::new();
    while let Some((x, y)) = stack.pop() {
        if !seen.insert((x, y)) {
            continue;
        }
        match (&a.exprs[x], &b.exprs[y]) {
            (ProbeExpr::BVar(i), ProbeExpr::BVar(j)) => {
                if i != j {
                    return false;
                }
            }
            (ProbeExpr::Sort(la), ProbeExpr::Sort(lb)) => {
                if !levels_eq(a, b, lps_a, lps_b, *la, *lb) {
                    return false;
                }
            }
            (ProbeExpr::Const(na, usa), ProbeExpr::Const(nb, usb)) => {
                if a.names[*na] != b.names[*nb] || usa.len() != usb.len() {
                    return false;
                }
                for (&ua, &ub) in usa.iter().zip(usb.iter()) {
                    if !levels_eq(a, b, lps_a, lps_b, ua, ub) {
                        return false;
                    }
                }
            }
            (ProbeExpr::App(fa, aa), ProbeExpr::App(fb, ab)) => {
                stack.push((*fa, *fb));
                stack.push((*aa, *ab));
            }
            (ProbeExpr::Lam(_, ta, ba, _), ProbeExpr::Lam(_, tb, bb, _))
            | (ProbeExpr::ForallE(_, ta, ba, _), ProbeExpr::ForallE(_, tb, bb, _)) => {
                stack.push((*ta, *tb));
                stack.push((*ba, *bb));
            }
            (ProbeExpr::LetE(_, ta, va, ba, _), ProbeExpr::LetE(_, tb, vb, bb, _)) => {
                stack.push((*ta, *tb));
                stack.push((*va, *vb));
                stack.push((*ba, *bb));
            }
            (ProbeExpr::Proj(tna, ia, sa), ProbeExpr::Proj(tnb, ib, sb)) => {
                if a.names[*tna] != b.names[*tnb] || ia != ib {
                    return false;
                }
                stack.push((*sa, *sb));
            }
            (ProbeExpr::NatVal(sa), ProbeExpr::NatVal(sb))
            | (ProbeExpr::StrVal(sa), ProbeExpr::StrVal(sb)) => {
                if sa != sb {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

#[cfg(target_os = "linux")]
fn compare_decl_content(
    proof_env: &ProbeEnv,
    stmt_env: &ProbeEnv,
    name: &StructName,
) -> Result<Option<&'static str>, String> {
    let pd = proof_env
        .decls
        .get(name)
        .ok_or_else(|| format!("{}: missing in proof", name.display()))?;
    let sd = stmt_env
        .decls
        .get(name)
        .ok_or_else(|| format!("{}: missing in stmt", name.display()))?;
    if pd.detail.kind_str() != sd.detail.kind_str() {
        return Err(format!(
            "{}: kind mismatch (proof={} stmt={})",
            name.display(),
            pd.detail.kind_str(),
            sd.detail.kind_str()
        ));
    }
    if pd.level_params.len() != sd.level_params.len() {
        return Err(format!(
            "{}: level_params len mismatch (proof={} stmt={})",
            name.display(),
            pd.level_params.len(),
            sd.level_params.len()
        ));
    }
    if !exprs_eq(
        proof_env,
        stmt_env,
        &pd.level_params,
        &sd.level_params,
        pd.ty,
        sd.ty,
    ) {
        return Err(format!("{}: type differs", name.display()));
    }
    match (&pd.detail, &sd.detail) {
        (ProbeDeclDetail::Axiom, ProbeDeclDetail::Axiom) => Ok(None),
        (ProbeDeclDetail::Quot(ka), ProbeDeclDetail::Quot(kb)) => {
            if ka != kb {
                Err(format!(
                    "{}: quot kind differs ({ka} vs {kb})",
                    name.display()
                ))
            } else {
                Ok(None)
            }
        }
        (
            ProbeDeclDetail::Def {
                value: va,
                hints: ha,
            },
            ProbeDeclDetail::Def {
                value: vb,
                hints: hb,
            },
        ) => {
            if ha != hb {
                return Err(format!(
                    "{}: def hints differ ({ha} vs {hb})",
                    name.display()
                ));
            }
            if !exprs_eq(
                proof_env,
                stmt_env,
                &pd.level_params,
                &sd.level_params,
                *va,
                *vb,
            ) {
                return Err(format!("{}: def value differs", name.display()));
            }
            Ok(None)
        }
        (ProbeDeclDetail::Opaque { value: va }, ProbeDeclDetail::Opaque { value: vb }) => {
            if !exprs_eq(
                proof_env,
                stmt_env,
                &pd.level_params,
                &sd.level_params,
                *va,
                *vb,
            ) {
                return Err(format!("{}: opaque value differs", name.display()));
            }
            Ok(None)
        }
        (ProbeDeclDetail::Thm { value: va }, ProbeDeclDetail::Thm { value: vb }) => {
            let val_eq = exprs_eq(
                proof_env,
                stmt_env,
                &pd.level_params,
                &sd.level_params,
                *va,
                *vb,
            );
            Ok(if val_eq {
                None
            } else {
                Some("thm_value_differs_allowed")
            })
        }
        (
            ProbeDeclDetail::Ind {
                num_params: p1,
                num_indices: i1,
                num_nested: n1,
                is_rec: r1,
                is_reflexive: rf1,
                all: a1,
                ctors: c1,
            },
            ProbeDeclDetail::Ind {
                num_params: p2,
                num_indices: i2,
                num_nested: n2,
                is_rec: r2,
                is_reflexive: rf2,
                all: a2,
                ctors: c2,
            },
        ) => {
            if (p1, i1, n1, r1, rf1, a1, c1) != (p2, i2, n2, r2, rf2, a2, c2) {
                Err(format!("{}: ind metadata differs", name.display()))
            } else {
                Ok(None)
            }
        }
        (
            ProbeDeclDetail::Ctor {
                induct: in1,
                cidx: ci1,
                num_params: p1,
                num_fields: f1,
            },
            ProbeDeclDetail::Ctor {
                induct: in2,
                cidx: ci2,
                num_params: p2,
                num_fields: f2,
            },
        ) => {
            if (in1, ci1, p1, f1) != (in2, ci2, p2, f2) {
                Err(format!("{}: ctor metadata differs", name.display()))
            } else {
                Ok(None)
            }
        }
        (
            ProbeDeclDetail::Rec {
                all: a1,
                num_params: p1,
                num_indices: i1,
                num_motives: m1,
                num_minors: mn1,
                k: k1,
                rules: r1,
            },
            ProbeDeclDetail::Rec {
                all: a2,
                num_params: p2,
                num_indices: i2,
                num_motives: m2,
                num_minors: mn2,
                k: k2,
                rules: r2,
            },
        ) => {
            if (a1, p1, i1, m1, mn1, k1) != (a2, p2, i2, m2, mn2, k2) || r1.len() != r2.len() {
                return Err(format!("{}: rec metadata differs", name.display()));
            }
            for (idx, (x, y)) in r1.iter().zip(r2.iter()).enumerate() {
                if x.ctor != y.ctor
                    || x.nfields != y.nfields
                    || !exprs_eq(
                        proof_env,
                        stmt_env,
                        &pd.level_params,
                        &sd.level_params,
                        x.rhs,
                        y.rhs,
                    )
                {
                    return Err(format!("{}: rec rule[{idx}] differs", name.display()));
                }
            }
            Ok(None)
        }
        _ => unreachable!(),
    }
}

#[cfg(target_os = "linux")]
fn make_layer() -> (JobLayer<HostBackend, MonotonicClock>, ExportDispatch) {
    let dispatch = ExportDispatch::new();
    let clock = MonotonicClock(Instant::now());
    let cfg = HostBackendConfig {
        cgroup_policy: CgroupPolicy::ForceFallbackNoCgroup,
        ..HostBackendConfig::default()
    };
    let backend = HostBackend::new(clock.fork(), cfg, make_export_resolver(&dispatch))
        .expect("HostBackend::new");
    (JobLayer::new(backend, clock), dispatch)
}

#[cfg(target_os = "linux")]
fn summarize_diff(
    out: &mut String,
    label: &str,
    proof_env: &ProbeEnv,
    stmt_env: &ProbeEnv,
    targets: &[&str],
) {
    let _ = writeln!(
        out,
        "  [{label}] proof: {}B / {}L / names={} levels={} exprs={} decls={} | stmt: {}B / {}L / names={} levels={} exprs={} decls={}",
        proof_env.bytes,
        proof_env.lines,
        proof_env.names.len() - 1,
        proof_env.levels.len() - 1,
        proof_env.exprs.len(),
        proof_env.decls.len(),
        stmt_env.bytes,
        stmt_env.lines,
        stmt_env.names.len() - 1,
        stmt_env.levels.len() - 1,
        stmt_env.exprs.len(),
        stmt_env.decls.len(),
    );
    for &t in targets {
        let Some(tname_s) = stmt_env.lookup_display(t).cloned() else {
            let _ = writeln!(out, "    target={t} MISSING in stmt!");
            continue;
        };
        let Some(tname_p) = proof_env.lookup_display(t).cloned() else {
            let _ = writeln!(out, "    target={t} MISSING in proof!");
            continue;
        };
        let sd = &stmt_env.decls[&tname_s];
        let pd = &proof_env.decls[&tname_p];
        let val_s = match &sd.detail {
            ProbeDeclDetail::Thm { value }
            | ProbeDeclDetail::Def { value, .. }
            | ProbeDeclDetail::Opaque { value } => stmt_env.fmt_expr(*value, 0),
            _ => "<none>".to_owned(),
        };
        let truncated = if val_s.chars().count() > 400 {
            let prefix: String = val_s.chars().take(400).collect();
            format!("{prefix}...(bytes={})", val_s.len())
        } else {
            val_s
        };
        let target_ty_eq = pd.detail.kind_str() == sd.detail.kind_str()
            && pd.level_params.len() == sd.level_params.len()
            && exprs_eq(
                proof_env,
                stmt_env,
                &pd.level_params,
                &sd.level_params,
                pd.ty,
                sd.ty,
            );
        let _ = writeln!(
            out,
            "    target={t} target_ty_eq={target_ty_eq} stmt.kind={} stmt.lps={:?} stmt.val={truncated}",
            sd.detail.kind_str(),
            sd.level_params
                .iter()
                .map(StructName::display)
                .collect::<Vec<_>>()
        );
        let p_deps = proof_env.statement_dep_closure(&tname_p);
        let s_deps = stmt_env.statement_dep_closure(&tname_s);
        let only_proof: Vec<String> = p_deps
            .difference(&s_deps)
            .map(StructName::display)
            .collect();
        let only_stmt: Vec<String> = s_deps
            .difference(&p_deps)
            .map(StructName::display)
            .collect();
        let mut content_mismatches = Vec::new();
        let mut thm_val_diffs = Vec::new();
        for common in p_deps.intersection(&s_deps) {
            match compare_decl_content(proof_env, stmt_env, common) {
                Ok(None) => {}
                Ok(Some(_)) => thm_val_diffs.push(common.display()),
                Err(msg) => content_mismatches.push(msg),
            }
        }
        let aux_names: Vec<String> = p_deps
            .union(&s_deps)
            .map(StructName::display)
            .filter(|n| n.contains("_proof") || n.contains("_private") || n.contains("match_"))
            .collect();
        let _ = writeln!(
            out,
            "    deps: proof={} stmt={} only_proof={only_proof:?} only_stmt={only_stmt:?} content_mismatches={content_mismatches:?} thm_val_diffs={thm_val_diffs:?} aux={aux_names:?}",
            p_deps.len(),
            s_deps.len()
        );
    }
}

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn pinned_toolchain_analysis_and_compare_probe() {
    #[cfg(not(target_os = "linux"))]
    panic!("pinned Lean toolchain tests require 64-bit Arm Linux");

    #[cfg(target_os = "linux")]
    {
        let tools = ProbeTools::load();
        let tmp = TempDir::new("krino-analysis-probe");
        let corpus_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../corpus/core");
        let mut report = String::new();

        // Section 0: list toolchain bin/ contents
        {
            let mut sec = String::new();
            let _ = writeln!(sec, "=== SECTION 0: TOOLCHAIN BIN ===");
            let mut bins: Vec<String> = fs::read_dir(tools.tc.root.join("bin"))
                .expect("read bin dir")
                .filter_map(|e| e.ok().map(|x| x.file_name().to_string_lossy().into_owned()))
                .collect();
            bins.sort();
            let _ = writeln!(sec, "bins={bins:?}");
            flush_section(&mut report, &sec);
        }

        let (mut layer, dispatch) = make_layer();
        let session = layer.open_session().unwrap();
        let options = ExportOptions {
            budget: JobBudget::new(2, 5_000_000_000),
            limits: ExportLimits::default(),
            worker_bin: PathBuf::from(env!("CARGO_BIN_EXE_krino-export-worker")),
        };
        let cancel = AtomicBool::new(false);
        let mut ver_seq = 1u64;

        let mut std_ax_snapshots: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
        let mut record_std_axioms = |tag: &str, env: &ProbeEnv| {
            for ax in ["propext", "Classical.choice", "Quot.sound"] {
                if let Some(ax_name) = env.lookup_display(ax)
                    && let Some(d) = env.decls.get(ax_name)
                {
                    let deps = env.statement_dep_closure(ax_name);
                    let dep_summary: Vec<String> = deps
                        .iter()
                        .map(|n| {
                            let k = env
                                .decls
                                .get(n)
                                .map(|x| x.detail.kind_str())
                                .unwrap_or("missing");
                            format!("{}:{k}", n.display())
                        })
                        .collect();
                    let snap = format!(
                        "lps={:?} ty={} deps=[{}]",
                        d.level_params
                            .iter()
                            .map(StructName::display)
                            .collect::<Vec<_>>(),
                        env.fmt_expr(d.ty, 0),
                        dep_summary.join(", ")
                    );
                    std_ax_snapshots
                        .entry(ax.to_owned())
                        .or_default()
                        .push((tag.to_owned(), snap));
                }
            }
        };

        // Section 1: 7 frozen corpus theorems (single-target + multi-target files)
        {
            let mut sec = String::new();
            let _ = writeln!(
                sec,
                "\n=== SECTION 1: FROZEN CORPUS DUAL EXPORT & COMPARE ==="
            );
            let corpus_cases: &[(&str, &str, &str, &[&str])] = &[
                (
                    "induction_single",
                    "induction",
                    "ProbeInd",
                    &["total_append"],
                ),
                (
                    "indexed_single",
                    "indexed",
                    "ProbeIdx",
                    &["Vec.length_toList"],
                ),
                (
                    "quotient_equiv",
                    "quotient",
                    "ProbeQuotA",
                    &["Same.equivalence"],
                ),
                (
                    "quotient_shift",
                    "quotient",
                    "ProbeQuotB",
                    &["Difference.shift"],
                ),
                (
                    "quotient_both",
                    "quotient",
                    "ProbeQuotBoth",
                    &["Same.equivalence", "Difference.shift"],
                ),
                (
                    "numbers_mersenne",
                    "numbers",
                    "ProbeNumA",
                    &["factors_of_mersenne_67"],
                ),
                ("numbers_rem", "numbers", "ProbeNumB", &["remainder"]),
                (
                    "numbers_both",
                    "numbers",
                    "ProbeNumBoth",
                    &["factors_of_mersenne_67", "remainder"],
                ),
                (
                    "recursion_single",
                    "recursion",
                    "ProbeRec",
                    &["euclid_zero"],
                ),
            ];

            for &(label, stem, module, targets) in corpus_cases {
                let source = fs::read(corpus_dir.join(format!("{stem}.lean"))).unwrap();
                let out_dir = tmp.path().join(format!("s1-{label}"));
                let outcome = export_and_seal(
                    &mut layer,
                    &dispatch,
                    session,
                    Versions::new(1, 1, ver_seq),
                    &tools.tc,
                    &options,
                    &ExportRequest {
                        module_name: module,
                        source: &source,
                        targets,
                        output_dir: &out_dir,
                        statement_mode: StatementSideMode::RewriteToSorry,
                    },
                    &cancel,
                )
                .unwrap_or_else(|e| panic!("section 1 {label} failed: {e}"));
                ver_seq += 1;

                let proof_bytes = fs::read(&outcome.bundle.proof_path).unwrap();
                let stmt_path = outcome.bundle.statement_path.as_ref().unwrap();
                let stmt_bytes = fs::read(stmt_path).unwrap();
                let proof_env = ProbeEnv::parse(&proof_bytes);
                let stmt_env = ProbeEnv::parse(&stmt_bytes);
                summarize_diff(&mut sec, label, &proof_env, &stmt_env, targets);
                let cmp = tools.run_con_ron_compare(stmt_path, &outcome.bundle.proof_path);
                let _ = writeln!(sec, "    con-ron --compare: {cmp}");
                record_std_axioms(label, &proof_env);
            }
            flush_section(&mut report, &sec);
        }

        // Section 2: High-risk statement comparison cases
        {
            let mut sec = String::new();
            let _ = writeln!(sec, "\n=== SECTION 2: HIGH-RISK STATEMENT COMPARISON ===");
            let risk_cases: &[(&str, &str, &str, &[&str])] = &[
                (
                    "sig_with_proof",
                    "RiskSigA",
                    concat!(
                        "def boundedVal (n : Nat) (h : n < 10) : Nat := n + 1\n\n",
                        "theorem sig_with_proof (a : Nat) (h : a < 5) :\n",
                        "    boundedVal a (by omega) = a + 1 ∧ (⟨a, by omega⟩ : Fin 10).val = a := by\n",
                        "  have p1 : a + 0 = a := by omega\n",
                        "  have p2 : a + 1 < 10 := by omega\n",
                        "  have p3 : (⟨a + 1, by omega⟩ : Fin 10).val = a + 1 := rfl\n",
                        "  exact ⟨by unfold boundedVal; omega, rfl⟩\n",
                    ),
                    &["sig_with_proof"],
                ),
                (
                    "sig_proof_heavy",
                    "RiskSigB",
                    concat!(
                        "theorem sig_proof_heavy (xs : List Nat) (h : xs.length > 0) :\n",
                        "    xs[0]'(by omega) = xs.head (by intro he; subst he; simp at h) := by\n",
                        "  cases xs with\n",
                        "  | nil => cases h\n",
                        "  | cons x rest =>\n",
                        "    have q1 : (x :: rest)[0]'(by simp) = x := rfl\n",
                        "    have q2 : (x :: rest).length > 0 := by simp\n",
                        "    exact q1\n",
                    ),
                    &["sig_proof_heavy"],
                ),
                (
                    "multi_target_dep",
                    "RiskMultiDep",
                    concat!(
                        "theorem base_thm (n : Nat) : n + 0 = n := Nat.add_zero n\n\n",
                        "theorem dep_thm (n : Nat) :\n",
                        "    (fun (_ : n + 0 = n) => n + 0) (base_thm n) = n := by\n",
                        "  exact base_thm n\n",
                    ),
                    &["base_thm", "dep_thm"],
                ),
            ];

            for &(label, module, src, targets) in risk_cases {
                let out_dir = tmp.path().join(format!("s2-{label}"));
                match export_and_seal(
                    &mut layer,
                    &dispatch,
                    session,
                    Versions::new(1, 1, ver_seq),
                    &tools.tc,
                    &options,
                    &ExportRequest {
                        module_name: module,
                        source: src.as_bytes(),
                        targets,
                        output_dir: &out_dir,
                        statement_mode: StatementSideMode::RewriteToSorry,
                    },
                    &cancel,
                ) {
                    Ok(outcome) => {
                        ver_seq += 1;
                        let proof_bytes = fs::read(&outcome.bundle.proof_path).unwrap();
                        let stmt_path = outcome.bundle.statement_path.as_ref().unwrap();
                        let stmt_bytes = fs::read(stmt_path).unwrap();
                        let proof_env = ProbeEnv::parse(&proof_bytes);
                        let stmt_env = ProbeEnv::parse(&stmt_bytes);
                        summarize_diff(&mut sec, label, &proof_env, &stmt_env, targets);
                        let cmp = tools.run_con_ron_compare(stmt_path, &outcome.bundle.proof_path);
                        let _ = writeln!(sec, "    con-ron --compare: {cmp}");
                    }
                    Err(e) => {
                        ver_seq += 1;
                        let _ = writeln!(sec, "  [{label}] export_and_seal ERR: {e}");
                    }
                }
            }

            // Case def_body_sorry: span intentionally falls inside a depended-on `def` body
            {
                let src = concat!(
                    "def helper_val (n : Nat) : Nat := n + 1\n\n",
                    "theorem uses_helper (n : Nat) : helper_val n = n + 1 := rfl\n",
                );
                let def_body = ":= n + 1";
                let thm_body = ":= rfl";
                let def_start = src.find(def_body).unwrap();
                let thm_start = src.find(thm_body).unwrap();
                let spans = vec![
                    RewriteSpan {
                        start: def_start as u64,
                        end: (def_start + def_body.len()) as u64,
                    },
                    RewriteSpan {
                        start: thm_start as u64,
                        end: (thm_start + thm_body.len()) as u64,
                    },
                ];
                let rewritten = rewrite_proof_spans_to_sorry(src.as_bytes(), &spans).unwrap();
                let rew_str = std::str::from_utf8(&rewritten).unwrap();
                let d_proof = tmp.path().join("s2-def-hole-proof");
                let d_stmt = tmp.path().join("s2-def-hole-stmt");
                let d_seal = tmp.path().join("s2-def-hole-seal");
                fs::create_dir(&d_proof).unwrap();
                fs::create_dir(&d_stmt).unwrap();
                let p_bytes = tools
                    .compile_and_export(&d_proof, "DefHole", src, &["uses_helper"])
                    .expect("compile proof DefHole");
                let s_bytes = tools
                    .compile_and_export(&d_stmt, "DefHole", rew_str, &["uses_helper"])
                    .expect("compile stmt DefHole");
                let mut p_cur = p_bytes.as_slice();
                let mut s_cur = s_bytes.as_slice();
                let pv =
                    validate_export_stream(&mut p_cur, &["uses_helper"], ExportLimits::default());
                let sv =
                    validate_export_stream(&mut s_cur, &["uses_helper"], ExportLimits::default());
                let bundle = seal_export_bundle(&SealBundleRequest {
                    output_dir: &d_seal,
                    proof_filename: "proof.ndjson",
                    proof_bytes: &p_bytes,
                    statement: Some(("statement.ndjson", &s_bytes)),
                    targets: &["uses_helper"],
                    rewrite_spans: Some(spans),
                    source_sha256: sha256(src.as_bytes()),
                    exporter_sha256: tools.tc.expected_leanexport_sha256,
                    compile_job_id: 999,
                    limits: ExportLimits::default(),
                });
                let p_path = d_proof.join("proof.ndjson");
                let s_path = d_stmt.join("statement.ndjson");
                fs::write(&p_path, &p_bytes).unwrap();
                fs::write(&s_path, &s_bytes).unwrap();
                let cmp = tools.run_con_ron_compare(&s_path, &p_path);
                let p_env = ProbeEnv::parse(&p_bytes);
                let s_env = ProbeEnv::parse(&s_bytes);
                summarize_diff(&mut sec, "def_body_sorry", &p_env, &s_env, &["uses_helper"]);
                let _ = writeln!(
                    sec,
                    "    validate_proof={} validate_stmt={} seal_ok={} con-ron --compare: {cmp}",
                    pv.is_ok(),
                    sv.is_ok(),
                    bundle.is_ok(),
                );
            }

            // Case opaque_val_diff: same type, different opaque bodies
            {
                let p_src = "opaque secret_num : Nat := 42\ntheorem about_secret : secret_num = secret_num := rfl\n";
                let s_src = "opaque secret_num : Nat := 99\ntheorem about_secret : secret_num = secret_num := sorry\n";
                let d_p = tmp.path().join("s2-opaque-p");
                let d_s = tmp.path().join("s2-opaque-s");
                fs::create_dir(&d_p).unwrap();
                fs::create_dir(&d_s).unwrap();
                let p_bytes = tools
                    .compile_and_export(&d_p, "OpaqueDiff", p_src, &["about_secret"])
                    .expect("compile opaque proof");
                let s_bytes = tools
                    .compile_and_export(&d_s, "OpaqueDiff", s_src, &["about_secret"])
                    .expect("compile opaque stmt");
                let p_path = d_p.join("proof.ndjson");
                let s_path = d_s.join("statement.ndjson");
                fs::write(&p_path, &p_bytes).unwrap();
                fs::write(&s_path, &s_bytes).unwrap();
                let p_env = ProbeEnv::parse(&p_bytes);
                let s_env = ProbeEnv::parse(&s_bytes);
                summarize_diff(
                    &mut sec,
                    "opaque_val_diff",
                    &p_env,
                    &s_env,
                    &["about_secret"],
                );
                let cmp = tools.run_con_ron_compare(&s_path, &p_path);
                let _ = writeln!(sec, "    con-ron --compare: {cmp}");
            }
            flush_section(&mut report, &sec);
        }

        // Section 3: Axiom categories & con-ron cross-check (fast cases; bv_decide runs in Section 5)
        {
            let mut sec = String::new();
            let _ = writeln!(
                sec,
                "\n=== SECTION 3: AXIOM CATEGORIES & CON-RON CROSS-CHECK ==="
            );
            let ax_cases: &[(&str, &str, &str, &[&str])] = &[
                (
                    "native_decide",
                    "AxNativeDecide",
                    "theorem uses_native : 2 + 2 = 4 := by native_decide\n",
                    &["uses_native"],
                ),
                (
                    "decide_plus_native",
                    "AxDecideNative",
                    "theorem uses_decide_native : 2 + 2 = 4 := by decide +native\n",
                    &["uses_decide_native"],
                ),
                (
                    "std_all_three",
                    "AxStdAll",
                    concat!(
                        "theorem use_propext : (True ↔ True) → (True = True) := propext\n",
                        "theorem use_choice : True := let _ := Classical.choice (⟨0⟩ : Nonempty Nat); trivial\n",
                        "theorem use_em (p : Prop) : p ∨ ¬p := Classical.em p\n",
                    ),
                    &["use_propext", "use_choice", "use_em"],
                ),
                (
                    "custom_axiom",
                    "AxCustom",
                    "axiom my_custom_ax : False\ntheorem uses_custom : False := my_custom_ax\n",
                    &["uses_custom"],
                ),
                (
                    "fake_native_axiom",
                    "AxFakeNative",
                    "axiom fake_decl._native.native_decide.ax_1_1 : False\ntheorem uses_fake : False := fake_decl._native.native_decide.ax_1_1\n",
                    &["uses_fake"],
                ),
                (
                    "unused_custom_axiom",
                    "AxUnused",
                    "axiom unused_ax : False\ntheorem ok_thm : True := trivial\n",
                    &["ok_thm", "unused_ax"],
                ),
                (
                    "legacy_trust_compiler",
                    "AxLegacyTrust",
                    "axiom Lean.trustCompiler : True\ntheorem uses_trust : True := Lean.trustCompiler\n",
                    &["uses_trust"],
                ),
                (
                    "legacy_of_reduce_nat",
                    "AxLegacyRedNat",
                    concat!(
                        "opaque Lean.reduceNat : Nat → Nat := fun x => x\n",
                        "axiom Lean.ofReduceNat : ∀ a b : Nat, Lean.reduceNat a = b → a = b\n",
                        "theorem uses_red_nat (a b : Nat) (h : Lean.reduceNat a = b) : a = b := Lean.ofReduceNat a b h\n",
                    ),
                    &["uses_red_nat"],
                ),
                (
                    "legacy_of_reduce_bool",
                    "AxLegacyRedBool",
                    concat!(
                        "opaque Lean.reduceBool : Bool → Bool := fun x => x\n",
                        "axiom Lean.ofReduceBool : ∀ a b : Bool, Lean.reduceBool a = b → a = b\n",
                        "theorem uses_red_bool (a b : Bool) (h : Lean.reduceBool a = b) : a = b := Lean.ofReduceBool a b h\n",
                    ),
                    &["uses_red_bool"],
                ),
            ];

            for &(label, module, src, targets) in ax_cases {
                let d = tmp.path().join(format!("s3-{label}"));
                fs::create_dir(&d).unwrap();
                match tools.compile_and_export(&d, module, src, targets) {
                    Ok(bytes) => {
                        let p = d.join("export.ndjson");
                        fs::write(&p, &bytes).unwrap();
                        let env = ProbeEnv::parse(&bytes);
                        let cr = tools.run_con_ron(&p);
                        let pr = tools.run_paranoid(&p);
                        let _ = writeln!(
                            sec,
                            "  [{label}] bytes={} lines={} decls={} exprs={} axioms={:?}\n    con-ron: {cr}\n    paranoid: {pr}",
                            bytes.len(),
                            env.lines,
                            env.decls.len(),
                            env.exprs.len(),
                            env.axioms
                        );
                        if label == "std_all_three" {
                            record_std_axioms("std_all_three", &env);
                        }
                    }
                    Err(e) => {
                        let _ = writeln!(sec, "  [{label}] compile/export ERR: {e}");
                    }
                }
            }

            // Impersonated propext (1): type changed to False
            {
                let d_spoof1 = tmp.path().join("s3-spoof-propext-false");
                fs::create_dir(&d_spoof1).unwrap();
                let spoof1 = concat!(
                    r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4.37.1","githash":"6be762c4573d467cf3159beda61a8e74cc269a36"}}}"#,
                    "\n",
                    r#"{"in":1,"str":{"pre":0,"str":"False"}}"#,
                    "\n",
                    r#"{"in":2,"str":{"pre":1,"str":"rec"}}"#,
                    "\n",
                    r#"{"in":3,"str":{"pre":0,"str":"u"}}"#,
                    "\n",
                    r#"{"in":4,"str":{"pre":0,"str":"motive"}}"#,
                    "\n",
                    r#"{"in":5,"str":{"pre":0,"str":"t"}}"#,
                    "\n",
                    r#"{"in":6,"str":{"pre":0,"str":"propext"}}"#,
                    "\n",
                    r#"{"in":7,"str":{"pre":0,"str":"bad"}}"#,
                    "\n",
                    r#"{"il":1,"param":3}"#,
                    "\n",
                    r#"{"ie":0,"sort":0}"#,
                    "\n",
                    r#"{"ie":1,"sort":1}"#,
                    "\n",
                    r#"{"ie":2,"const":{"name":1,"us":[]}}"#,
                    "\n",
                    r#"{"ie":3,"bvar":0}"#,
                    "\n",
                    r#"{"ie":4,"bvar":1}"#,
                    "\n",
                    r#"{"ie":5,"app":{"fn":4,"arg":3}}"#,
                    "\n",
                    r#"{"ie":6,"forallE":{"name":5,"type":2,"body":5,"binderInfo":"default"}}"#,
                    "\n",
                    r#"{"ie":7,"forallE":{"name":5,"type":2,"body":1,"binderInfo":"default"}}"#,
                    "\n",
                    r#"{"ie":8,"forallE":{"name":4,"type":7,"body":6,"binderInfo":"default"}}"#,
                    "\n",
                    r#"{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[],"recs":[{"name":2,"levelParams":[3],"type":8,"all":[1],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":0,"rules":[],"k":false,"isUnsafe":false}]}}"#,
                    "\n",
                    r#"{"axiom":{"name":6,"levelParams":[],"type":2,"isUnsafe":false}}"#,
                    "\n",
                    r#"{"ie":9,"const":{"name":6,"us":[]}}"#,
                    "\n",
                    r#"{"thm":{"name":7,"levelParams":[],"type":2,"value":9,"all":[7]}}"#,
                    "\n",
                );
                let p1 = d_spoof1.join("spoof1.ndjson");
                fs::write(&p1, spoof1).unwrap();
                let mut c1 = spoof1.as_bytes();
                let v1 = validate_export_stream(&mut c1, &["bad"], ExportLimits::default());
                let _ = writeln!(
                    sec,
                    "  [spoof_propext_false] validate={:?}\n    con-ron: {}\n    paranoid: {}",
                    v1.map(|x| x.declaration_count),
                    tools.run_con_ron(&p1),
                    tools.run_paranoid(&p1),
                );
            }

            // Impersonated propext (2): keep propext type expression identical, replace Iff inductive definition
            {
                let d_spoof2 = tmp.path().join("s3-spoof-iff");
                fs::create_dir(&d_spoof2).unwrap();
                let bogus_src = concat!(
                    "inductive BogusIff (a b : Prop) : Prop where\n",
                    "  | intro : BogusIff a b\n",
                    "axiom fake_propext {a b : Prop} : BogusIff a b → a = b\n",
                    "theorem uses_bogus_propext : True = False := fake_propext BogusIff.intro\n",
                );
                match tools.compile_and_export(
                    &d_spoof2,
                    "BogusIffMod",
                    bogus_src,
                    &["uses_bogus_propext"],
                ) {
                    Ok(raw) => {
                        let s = std::str::from_utf8(&raw).unwrap();
                        let mutated = s
                            .replace("\"BogusIff\"", "\"Iff\"")
                            .replace("\"fake_propext\"", "\"propext\"");
                        let p2 = d_spoof2.join("spoof2.ndjson");
                        fs::write(&p2, mutated.as_bytes()).unwrap();
                        let mut c2 = mutated.as_bytes();
                        let v2 = validate_export_stream(
                            &mut c2,
                            &["uses_bogus_propext"],
                            ExportLimits::default(),
                        );
                        let _ = writeln!(
                            sec,
                            "  [spoof_propext_bad_iff] validate={:?}\n    con-ron: {}\n    paranoid: {}",
                            v2.map(|x| x.declaration_count),
                            tools.run_con_ron(&p2),
                            tools.run_paranoid(&p2),
                        );
                    }
                    Err(e) => {
                        let _ = writeln!(sec, "  [spoof_propext_bad_iff] compile ERR: {e}");
                    }
                }
            }

            // Standard axiom stability summary
            let _ = writeln!(sec, "\n=== SECTION 3B: STANDARD AXIOM STABILITY ===");
            for (ax, entries) in &std_ax_snapshots {
                let distinct: BTreeSet<&String> = entries.iter().map(|(_, s)| s).collect();
                let _ = writeln!(
                    sec,
                    "  {ax}: seen_in={} distinct_shapes={}",
                    entries.len(),
                    distinct.len()
                );
                if let Some((first_tag, first_snap)) = entries.first() {
                    let _ = writeln!(sec, "    sample[{first_tag}]: {first_snap}");
                }
                if distinct.len() > 1 {
                    for (tag, snap) in entries {
                        let _ = writeln!(sec, "    DIFF[{tag}]: {snap}");
                    }
                }
            }
            flush_section(&mut report, &sec);
        }

        // Section 4: Lean.collectAxioms comparison on 7 corpus theorems + unfinished
        {
            let mut sec = String::new();
            let _ = writeln!(sec, "\n=== SECTION 4: LEAN COLLECT_AXIOMS COMPARISON ===");
            let d_col = tmp.path().join("s4-collect");
            fs::create_dir(&d_col).unwrap();
            let collect_script = concat!(
                "import Lean\n",
                "open Lean\n",
                "def main (args : List String) : IO Unit := do\n",
                "  let [modStr, constStr] := args | throw (IO.userError \"args\")\n",
                "  let sysroot ← Lean.findSysroot\n",
                "  Lean.initSearchPath sysroot\n",
                "  let env ← importModules #[{ module := modStr.toName }] {}\n",
                "  let (axs, _) ← ((Lean.collectAxioms constStr.toName : CoreM (Array Name)).toIO { fileName := \"<probe>\", fileMap := default } { env })\n",
                "  let sorted := axs.qsort Name.lt\n",
                "  IO.println (String.intercalate \", \" (sorted.toList.map toString))\n",
            );
            let script_path = d_col.join("collect_probe.lean");
            fs::write(&script_path, collect_script).unwrap();

            let col_targets: &[(&str, &str, &str)] = &[
                ("induction", "ColInd", "total_append"),
                ("indexed", "ColIdx", "Vec.length_toList"),
                ("quotient", "ColQuot", "Same.equivalence"),
                ("quotient", "ColQuot", "Difference.shift"),
                ("numbers", "ColNum", "factors_of_mersenne_67"),
                ("numbers", "ColNum", "remainder"),
                ("recursion", "ColRec", "euclid_zero"),
                ("unfinished", "ColUnf", "later"),
            ];
            let mut compiled_mods: BTreeSet<&str> = BTreeSet::new();
            for &(stem, module, target) in col_targets {
                if compiled_mods.insert(module) {
                    let src = fs::read_to_string(corpus_dir.join(format!("{stem}.lean"))).unwrap();
                    let _ = tools
                        .compile_and_export(&d_col, module, &src, &[target])
                        .expect("compile for collectAxioms");
                }
                let mut exp_cmd = Command::new(&tools.tc.leanexport);
                exp_cmd
                    .args([module, "--", target])
                    .current_dir(&d_col)
                    .env_clear()
                    .env("LEAN_SYSROOT", &tools.tc.root)
                    .env("LEAN_PATH", &d_col)
                    .env("LEAN_ABORT_ON_PANIC", "1")
                    .env("LEAN_NUM_THREADS", "1")
                    .env("TMPDIR", &d_col);
                let exp_bytes = match run_with_timeout(&mut exp_cmd, SUBPROCESS_TIMEOUT_SECS) {
                    Ok(TimedOutput::Finished {
                        code: Some(0),
                        stdout,
                        ..
                    }) => stdout,
                    other => panic!("leanexport for collect failed: {}", fmt_timed_output(other)),
                };
                let env = ProbeEnv::parse(&exp_bytes);
                let mut run_cmd = Command::new(&tools.tc.lean);
                run_cmd
                    .args(["--run", script_path.to_str().unwrap(), module, target])
                    .current_dir(&d_col)
                    .env_clear()
                    .env("LEAN_SYSROOT", &tools.tc.root)
                    .env("LEAN_PATH", &d_col)
                    .env("LEAN_ABORT_ON_PANIC", "1")
                    .env("TMPDIR", &d_col);
                let run_res =
                    fmt_timed_output(run_with_timeout(&mut run_cmd, SUBPROCESS_TIMEOUT_SECS));
                let _ = writeln!(
                    sec,
                    "  [{stem}/{target}] export_axioms={:?} | collectAxioms: {run_res}",
                    env.axioms,
                );
            }
            flush_section(&mut report, &sec);
        }

        // Section 5 (last): bv_decide cases (potentially large exports; timed out safely at 120s)
        {
            let mut sec = String::new();
            let _ = writeln!(
                sec,
                "\n=== SECTION 5: BV_DECIDE CASES (SIZING & AXIOMS) ==="
            );
            let bv_cases: &[(&str, &str, &str, &[&str])] = &[
                (
                    "bv_decide_simp_only",
                    "AxBvSimp",
                    "import Std.Tactic.BVDecide\ntheorem uses_bv_simp (x : BitVec 8) : x + 0 = x := by bv_decide\n",
                    &["uses_bv_simp"],
                ),
                (
                    "bv_decide_sat",
                    "AxBvSat",
                    "import Std.Tactic.BVDecide\ntheorem uses_bv_sat (a b : BitVec 8) : (a &&& b) + (a ^^^ b) = a ||| b := by bv_decide\n",
                    &["uses_bv_sat"],
                ),
            ];
            for &(label, module, src, targets) in bv_cases {
                let d = tmp.path().join(format!("s5-{label}"));
                fs::create_dir(&d).unwrap();
                match tools.compile_and_export(&d, module, src, targets) {
                    Ok(bytes) => {
                        let p = d.join("export.ndjson");
                        fs::write(&p, &bytes).unwrap();
                        let env = ProbeEnv::parse(&bytes);
                        let cr = tools.run_con_ron(&p);
                        let pr = tools.run_paranoid(&p);
                        let _ = writeln!(
                            sec,
                            "  [{label}] bytes={} lines={} names={} levels={} exprs={} decls={} axioms={:?}\n    con-ron: {cr}\n    paranoid: {pr}",
                            env.bytes,
                            env.lines,
                            env.names.len() - 1,
                            env.levels.len() - 1,
                            env.exprs.len(),
                            env.decls.len(),
                            env.axioms
                        );
                    }
                    Err(e) => {
                        let _ = writeln!(sec, "  [{label}] compile/export ERR: {e}");
                    }
                }
            }
            flush_section(&mut report, &sec);
        }

        panic!("\n=== PROBE_REPORT_BEGIN ===\n{report}\n=== PROBE_REPORT_END ===\n");
    }
}
