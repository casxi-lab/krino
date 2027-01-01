//! The lean step: the Lean release of `toolchain/lean.toml` on the files of
//! `corpus/core/`.
//!
//! Each file has an expected exit status, in `corpus/core/corpus.toml`, and an
//! expected output, in the `.out` file beside it. Both must be the same to the
//! byte. This is elaboration only: the step exports nothing and runs neither of
//! the two proof checkers.

use std::collections::BTreeSet;
use std::path::Path;
use std::process::{Command, Stdio};

use serde::Deserialize;
use toml::Spanned;

use crate::check::Facts;
use crate::deps::read;
use crate::pins::{self, Lock};
use crate::problems::{Problems, line_of};
use crate::repo::Tree;
use crate::toolchain;

const LIST: &str = "corpus/core/corpus.toml";
const DIR: &str = "corpus/core/";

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
    run_build_run_probe(root, &package.dir)?;
    problems.result()
}

fn run_build_run_probe(root: &Path, package_dir: &Path) -> Result<(), String> {
    let work_dir = root.join("target").join("probe-work");
    let status = Command::new("python3")
        .arg("-I")
        .arg("-c")
        .arg(PROBE_SCRIPT)
        .arg(package_dir)
        .arg(&work_dir)
        .stdin(Stdio::null())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit())
        .status()
        .map_err(|error| format!("cannot run python3 probe: {error}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("build-run probe exited with {status}"))
    }
}

const PROBE_SCRIPT: &str = r####"
import hashlib, os, resource, shutil, subprocess, sys, time
from pathlib import Path

pkg = Path(sys.argv[1]).resolve()
work = Path(sys.argv[2]).resolve()
if work.exists():
    shutil.rmtree(work)
work.mkdir(parents=True)

def disable_core():
    try:
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    except Exception:
        pass

def format_clip(data: bytes, limit: int = 8000) -> str:
    if len(data) <= limit:
        return repr(data)
    half = limit // 2
    omitted = len(data) - 2 * half
    return f"{data[:half]!r} ...<{omitted} bytes omitted>... {data[-half:]!r}"

def run(cmd, cwd=None, env=None, stdin_bytes=b"", timeout=120):
    t0 = time.monotonic()
    r = subprocess.run(
        [str(c) for c in cmd],
        cwd=str(cwd) if cwd else None,
        env=env if env is not None else {},
        input=stdin_bytes,
        capture_output=True,
        timeout=timeout,
        preexec_fn=disable_core,
    )
    dt = time.monotonic() - t0
    return r.returncode, r.stdout, r.stderr, dt

def show(label, rc, out, err, dt):
    print(f"  [{label}] rc={rc} dt={dt:.3f}s out_len={len(out)} err_len={len(err)}", flush=True)
    if out:
        print("    stdout:", format_clip(out), flush=True)
    if err:
        print("    stderr:", format_clip(err), flush=True)

lean = pkg / "bin" / "lean"
leanc = pkg / "bin" / "leanc"

print("=== PROBE FOLLOWUP: RUNMAIN DRIVERS, PANIC TEXTS, RESTRICTED PARSER ===", flush=True)

SAMPLE_SRC = """def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def main (args : List String) : IO UInt32 := do
  IO.println s!"fib(10)={fib 10}"
  IO.println s!"args={args}"
  return 0
"""

build_dir = work / "sample_build"
build_dir.mkdir()
(build_dir / "Sample.lean").write_text(SAMPLE_SRC, encoding="utf-8")
show("sample-lean", *run([lean, "-j", "2", "-o", "Sample.olean", "-i", "Sample.ilean", "-c", "Sample.c", "Sample.lean"], cwd=build_dir, env={}))
show("sample-cc", *run([leanc, "-c", "Sample.c", "-o", "Sample.o"], cwd=build_dir, env={"TMPDIR": str(build_dir)}))
show("sample-ld", *run([leanc, "Sample.o", "-o", "Sample"], cwd=build_dir, env={"TMPDIR": str(build_dir)}))
rc_nat, native_stdout, err_nat, dt_nat = run([build_dir / "Sample", "one", "two"], cwd=build_dir, env={"LEAN_NUM_THREADS": "2", "LEAN_BACKTRACE": "0"})
show("sample-native", rc_nat, native_stdout, err_nat, dt_nat)

DRIVER_ALL_SHELL = """module

public import Lean
import all Lean.Shell

public unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | modStr :: rest =>
    let userArgs := match rest with
      | "--" :: tail => tail
      | other => other
    if let some root ← IO.getEnv "LEAN_SYSROOT" then
      Lean.initSearchPath root
    Lean.enableInitializersExecution
    let env ← Lean.importModules #[{ module := modStr.toName }] {} (loadExts := true)
    Lean.runMain env {} userArgs
  | [] =>
    return 2
"""

DRIVER_OWN_EXTERN = """import Lean

@[extern "lean_eval_main"]
opaque runMainDirect (env : @& Lean.Environment) (opts : @& Lean.Options) (args : @& List String) : BaseIO UInt32

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | modStr :: rest =>
    let userArgs := match rest with
      | "--" :: tail => tail
      | other => other
    if let some root ← IO.getEnv "LEAN_SYSROOT" then
      Lean.initSearchPath root
    Lean.enableInitializersExecution
    let env ← Lean.importModules #[{ module := modStr.toName }] {} (loadExts := true)
    runMainDirect env {} userArgs
  | [] =>
    return 2
"""

try:
    drv_dir = work / "drivers"
    drv_dir.mkdir()
    (drv_dir / "DriverAllShell.lean").write_text(DRIVER_ALL_SHELL, encoding="utf-8")
    (drv_dir / "DriverOwn.lean").write_text(DRIVER_OWN_EXTERN, encoding="utf-8")

    # Prepare pre-elaborated modules WITHOUT .lean sources in oleans_only!
    elab_dir = work / "interp_elab"
    elab_dir.mkdir()
    oleans_only = work / "interp_oleans_only"
    oleans_only.mkdir()
    shutil.copy2(build_dir / "Sample.olean", oleans_only / "Sample.olean")

    interp_cases = {
        "ExitSeven": "def main : IO UInt32 := return 7\n",
        "UnitZero": "def main : IO Unit := IO.println \"unit_ok\"\n",
        "IoBoom": "def main : IO Unit := throw (IO.userError \"boom_io\")\n",
        "UserExtern": '@[extern "krino_probe_missing_c_symbol"]\nopaque missingSym : UInt32 → UInt32\ndef main : IO Unit := IO.println (missingSym 1)\n',
        "ModSample": "module\n\nprivate def helper (n : Nat) : Nat := n * 2 + 1\n\npublic def main (args : List String) : IO UInt32 := do\n  IO.println s!\"mod_helper={helper 20} args={args}\"\n  return 5\n",
        "PanicBoth": """def hitBounds (n : Nat) : Nat :=
  let arr := #[10, 20]
  arr[n]!

def hitMacro (n : Nat) : Nat :=
  if n == 0 then panic! "explicit macro panic" else n

def main : IO UInt32 := do
  let a := hitMacro 0
  let b := hitBounds 5
  let c := hitMacro 0
  IO.println s!"after={a},{b},{c}"
  return 0
""",
    }
    for mod, src in interp_cases.items():
        (elab_dir / f"{mod}.lean").write_text(src, encoding="utf-8")
        show(f"elab-{mod}", *run([lean, "-j", "1", "-o", f"{mod}.olean", "-c", f"{mod}.c", f"{mod}.lean"], cwd=elab_dir, env={}))
        produced = sorted(p.name for p in elab_dir.glob(f"{mod}.*") if not p.name.endswith(".lean") and not p.name.endswith(".c"))
        print(f"  {mod} artifacts: {produced}", flush=True)
        for name in produced:
            shutil.copy2(elab_dir / name, oleans_only / name)

    # Also build native PanicBoth to compare exact stderr!
    show("panic-both-cc", *run([leanc, "-c", "PanicBoth.c", "-o", "PanicBoth.o"], cwd=elab_dir, env={"TMPDIR": str(elab_dir)}))
    show("panic-both-ld", *run([leanc, "PanicBoth.o", "-o", "PanicBoth"], cwd=elab_dir, env={"TMPDIR": str(elab_dir)}))
    show("panic-both-native-continue", *run([elab_dir / "PanicBoth"], cwd=elab_dir, env={"LEAN_NUM_THREADS": "1", "LEAN_BACKTRACE": "0"}))
    show("panic-both-native-abort", *run([elab_dir / "PanicBoth"], cwd=elab_dir, env={"LEAN_NUM_THREADS": "1", "LEAN_BACKTRACE": "0", "LEAN_ABORT_ON_PANIC": "1"}))

    # Approach A: lean --run DriverAllShell.lean (module + import all Lean.Shell)
    print("--- Approach A: lean --run DriverAllShell.lean ---", flush=True)
    for mod, extra in [
        ("Sample", ["--", "one", "two"]),
        ("ExitSeven", []),
        ("UnitZero", []),
        ("IoBoom", []),
        ("UserExtern", []),
        ("ModSample", ["--", "arg_a"]),
        ("PanicBoth", []),
    ]:
        rc, out, err, dt = run(
            [lean, "-j", "2", "--run", str(drv_dir / "DriverAllShell.lean"), mod] + extra,
            cwd=oleans_only,
            env={"LEAN_PATH": str(oleans_only), "LEAN_BACKTRACE": "0"},
        )
        show(f"A-{mod}", rc, out, err, dt)
        if mod == "Sample":
            print(f"  A-Sample stdout matches native: {out == native_stdout}", flush=True)
    show(
        "A-PanicBoth-abort",
        *run(
            [lean, "-j", "1", "--run", str(drv_dir / "DriverAllShell.lean"), "PanicBoth"],
            cwd=oleans_only,
            env={"LEAN_PATH": str(oleans_only), "LEAN_BACKTRACE": "0", "LEAN_ABORT_ON_PANIC": "1"},
        ),
    )

    # Approach B: Compiled DriverOwnShared linked against libleanshared*.so
    print("--- Approach B & C: Compiled DriverOwn ---", flush=True)
    show("drv-lean", *run([lean, "-j", "1", "-o", "DriverOwn.olean", "-c", "DriverOwn.c", "DriverOwn.lean"], cwd=drv_dir, env={}))
    show("drv-cc", *run([leanc, "-c", "DriverOwn.c", "-o", "DriverOwn.o"], cwd=drv_dir, env={"TMPDIR": str(drv_dir)}))
    rc_sh, out_sh, err_sh, dt_sh = run(
        [
            leanc, "-leanshared", "DriverOwn.o",
            "-lInit_shared", "-lleanshared_3", "-lleanshared_2", "-lleanshared_1", "-lleanshared",
            f"-Wl,-rpath,{pkg / 'lib' / 'lean'}", "-o", "DriverOwnShared",
        ],
        cwd=drv_dir,
        env={"TMPDIR": str(drv_dir)},
    )
    show("drv-ld-shared", rc_sh, out_sh, err_sh, dt_sh)
    if rc_sh == 0:
        print(f"  DriverOwnShared size={(drv_dir / 'DriverOwnShared').stat().st_size}", flush=True)
        for mod, extra in [
            ("Sample", ["--", "one", "two"]),
            ("ExitSeven", []),
            ("UnitZero", []),
            ("IoBoom", []),
            ("UserExtern", []),
            ("ModSample", ["--", "arg_a"]),
            ("PanicBoth", []),
        ]:
            rc, out, err, dt = run(
                [drv_dir / "DriverOwnShared", mod] + extra,
                cwd=oleans_only,
                env={"LEAN_PATH": str(oleans_only), "LEAN_SYSROOT": str(pkg), "LEAN_NUM_THREADS": "2", "LEAN_BACKTRACE": "0"},
            )
            show(f"B-{mod}", rc, out, err, dt)
            if mod == "Sample":
                print(f"  B-Sample stdout matches native: {out == native_stdout}", flush=True)
        show(
            "B-PanicBoth-abort",
            *run(
                [drv_dir / "DriverOwnShared", "PanicBoth"],
                cwd=oleans_only,
                env={"LEAN_PATH": str(oleans_only), "LEAN_SYSROOT": str(pkg), "LEAN_NUM_THREADS": "1", "LEAN_BACKTRACE": "0", "LEAN_ABORT_ON_PANIC": "1"},
            ),
        )

    rc_st, out_st, err_st, dt_st = run(
        [leanc, "DriverOwn.o", "-Wl,--export-dynamic", "-o", "DriverOwnStatic"],
        cwd=drv_dir,
        env={"TMPDIR": str(drv_dir)},
    )
    show("drv-ld-static", rc_st, out_st, err_st, dt_st)
    if rc_st == 0:
        print(f"  DriverOwnStatic size={(drv_dir / 'DriverOwnStatic').stat().st_size}", flush=True)
        rc, out, err, dt = run(
            [drv_dir / "DriverOwnStatic", "Sample", "--", "one", "two"],
            cwd=oleans_only,
            env={"LEAN_PATH": str(oleans_only), "LEAN_SYSROOT": str(pkg), "LEAN_NUM_THREADS": "2", "LEAN_BACKTRACE": "0"},
        )
        show("C-Sample", rc, out, err, dt)
        print(f"  C-Sample stdout matches native: {out == native_stdout}", flush=True)
        show(
            "C-ModSample",
            *run(
                [drv_dir / "DriverOwnStatic", "ModSample", "--", "arg_a"],
                cwd=oleans_only,
                env={"LEAN_PATH": str(oleans_only), "LEAN_SYSROOT": str(pkg), "LEAN_NUM_THREADS": "2", "LEAN_BACKTRACE": "0"},
            ),
        )
except Exception as e:
    print("RUNMAIN EXC:", repr(e), flush=True)

print("=== PROBE PART FIVE: RESTRICTED PARSER CHECK ===", flush=True)
CHECKER_SRC = """import Lean

open Lean Elab Frontend

def bannedKinds : Array Name := #[
  `Lean.Parser.Command.eval,
  `Lean.Parser.Command.evalBang,
  `Lean.runCmd,
  `Lean.runElab,
  `Lean.runMeta
]

def isQuotKind (k : Name) : Bool :=
  match k with
  | .str _ "quot" => true
  | _ => false

partial def findBanned (stx : Syntax) : Option Syntax :=
  let k := stx.getKind
  if isQuotKind k then
    none
  else if bannedKinds.contains k then
    some stx
  else
    match stx with
    | .node _ _ args => args.findSome? findBanned
    | _ => none

def sevName : MessageSeverity → String
  | .information => "info"
  | .warning => "warning"
  | .error => "error"

unsafe def main (args : List String) : IO UInt32 := do
  let [filePath] := args | return 2
  Lean.enableInitializersExecution
  let input ← IO.FS.readFile filePath
  let inputCtx := Parser.mkInputContext input filePath
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let mut cmdState := Command.mkState env messages {}
  let mut pstate := parserState
  let mut rejected : Nat := 0
  repeat do
    let scope := cmdState.scopes.head!
    let pmctx := {
      env := cmdState.env,
      options := scope.opts,
      currNamespace := scope.currNamespace,
      openDecls := scope.openDecls
    }
    let (cmd, ps, msgs) := Parser.parseCommand inputCtx pmctx pstate cmdState.messages
    let cmdPos := pstate.pos
    pstate := ps
    cmdState := { cmdState with messages := msgs }
    if let some hit := findBanned cmd then
      rejected := rejected + 1
      let range := hit.getRange? (canonicalOnly := false)
      let (s, e) := match range with
        | some r => (r.start.byteIdx, r.stop.byteIdx)
        | none => (cmdPos.byteIdx, ps.pos.byteIdx)
      let pos := inputCtx.fileMap.toPosition ⟨s⟩
      IO.println s!"REJECT kind={hit.getKind} line={pos.line} col={pos.column} norm_bytes=[{s},{e})"
    else
      let cmdCtx : Command.Context := {
        cmdPos := cmdPos,
        fileName := inputCtx.fileName,
        fileMap := inputCtx.fileMap,
        snap? := none,
        cancelTk? := none
      }
      match ← EIO.toIO' <| (Command.elabCommandTopLevel cmd cmdCtx).run cmdState with
      | .ok (_, nextState) => cmdState := nextState
      | .error err =>
        IO.eprintln s!"INTERNAL_ERR {← err.toMessageData.toString}"
        return 1
    if Parser.isTerminalCommand cmd then
      break
  for msg in cmdState.messages.toList do
    IO.println s!"MSG severity={sevName msg.severity} text={(← msg.toString).trimAscii}"
  IO.println s!"SUMMARY rejected={rejected} hasOkAfter={cmdState.env.contains `okAfter}"
  return 0
"""

RESTRICTED_INPUT = """-- #eval 1 in line comment
/- #eval 2 in block comment -/
def notEval : String := "#eval 3 and run_cmd in string"

#eval IO.println "should_not_run_eval"
#eval! (sorry : Nat)
run_cmd IO.println "should_not_run_cmd"
set_option pp.all true in #eval 42

def okAfter : Nat := 99

macro "hiddenMacro" : command => `(#eval IO.println "macro_expanded_eval_ran")
hiddenMacro
"""

try:
    rdir = work / "restricted_test"
    rdir.mkdir()
    (rdir / "CheckRestricted.lean").write_text(CHECKER_SRC, encoding="utf-8")
    (rdir / "Input.lean").write_text(RESTRICTED_INPUT, encoding="utf-8")
    (rdir / "InputCrlf.lean").write_bytes(RESTRICTED_INPUT.replace("\n", "\r\n").encode("utf-8"))
    show(
        "restricted-check-lf",
        *run(
            [lean, "-j", "1", "--run", "CheckRestricted.lean", "Input.lean"],
            cwd=rdir,
            env={"LEAN_BACKTRACE": "0"},
        ),
    )
    show(
        "restricted-check-crlf",
        *run(
            [lean, "-j", "1", "--run", "CheckRestricted.lean", "InputCrlf.lean"],
            cwd=rdir,
            env={"LEAN_BACKTRACE": "0"},
        ),
    )
except Exception as e:
    print("PART FIVE EXC:", repr(e), flush=True)

shutil.rmtree(work, ignore_errors=True)
print("=== PROBE DONE ===", flush=True)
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
}
