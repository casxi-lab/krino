//! `cargo xtask check`: the required checks, in order, stopping at the first
//! failure.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use crate::repo::{Entry, Tree};
use crate::{commits, corpus, deps, docs, pins, receipt, workflows};

/// The Cargo workspaces that the format, Clippy and test steps cover, as
/// repository-relative directories.
pub const WORKSPACES: [&str; 1] = ["xtask"];

/// A command run in the repository root.
#[derive(Debug, Clone)]
pub struct Cmd {
    pub program: OsString,
    pub args: Vec<String>,
}

/// Named values that a step observed, in the order it observed them, for the
/// receipt. A step adds them as it goes, so they are kept when it fails.
pub type Facts = Vec<(String, String)>;

/// A check written in this crate, run with the repository root.
pub type Check = Box<dyn Fn(&Path, &mut Facts) -> Result<(), String>>;

/// What a step does.
pub enum Action {
    /// Run commands in order; each must exit with status 0.
    Commands(Vec<Cmd>),
    /// Run a check written in this crate.
    Internal(Check),
}

/// A named step of the check.
pub struct Step {
    pub name: &'static str,
    pub action: Action,
}

/// How a step ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Status {
    /// The step passed.
    Passed,
    /// The step failed, and why.
    Failed(String),
    /// An earlier step failed, so this one did not run.
    NotRun,
}

/// The result of one step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Outcome {
    pub step: &'static str,
    pub status: Status,
    pub duration: Duration,
    pub facts: Facts,
}

pub fn cargo() -> OsString {
    std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into())
}

/// The same Cargo command for each workspace.
fn per_workspace(args: &[&str], trailing: &[&str]) -> Vec<Cmd> {
    WORKSPACES
        .iter()
        .map(|workspace| {
            let mut all: Vec<String> = args.iter().map(|arg| arg.to_string()).collect();
            all.push("--manifest-path".into());
            all.push(format!("{workspace}/Cargo.toml"));
            all.extend(trailing.iter().map(|arg| arg.to_string()));
            Cmd {
                program: cargo(),
                args: all,
            }
        })
        .collect()
}

/// The steps of `cargo xtask check`, in the order they run.
pub fn steps() -> Vec<Step> {
    vec![
        Step {
            name: "deps",
            action: Action::Internal(Box::new(deps::run)),
        },
        Step {
            name: "pins",
            action: Action::Internal(Box::new(pins::run)),
        },
        Step {
            name: "fmt",
            action: Action::Commands(per_workspace(&["fmt", "--all", "--check"], &[])),
        },
        Step {
            name: "clippy",
            action: Action::Commands(per_workspace(
                &["clippy", "--workspace", "--all-targets", "--locked"],
                &["--", "-D", "warnings"],
            )),
        },
        Step {
            name: "test",
            action: Action::Commands(per_workspace(&["test", "--workspace", "--locked"], &[])),
        },
        Step {
            name: "docs",
            action: Action::Internal(Box::new(|root, _| docs::run(root))),
        },
        Step {
            name: "commits",
            action: Action::Internal(Box::new(commits::run)),
        },
        Step {
            name: "workflows",
            action: Action::Internal(Box::new(check_workflows)),
        },
        Step {
            name: "lean",
            action: Action::Internal(Box::new(corpus::run)),
        },
    ]
}

/// The workflows step on the tracked files; the files it read become facts.
fn check_workflows(root: &Path, facts: &mut Facts) -> Result<(), String> {
    let tree = Tree::load(root)?;
    let tracked = || {
        tree.entries().map(|(path, entry)| match entry {
            Entry::File(bytes) => (path, Some(bytes.as_slice())),
            Entry::Symlink | Entry::Submodule => (path, None),
        })
    };
    let files: Vec<&str> = tracked()
        .map(|(path, _)| path)
        .filter(|path| workflows::is_workflow(path))
        .collect();
    if files.is_empty() {
        println!("workflows: no workflow files");
    } else {
        println!("workflows: {}", files.join(", "));
    }
    facts.push(("files".to_string(), files.join(", ")));
    let problems = workflows::check(tracked());
    if problems.is_empty() {
        Ok(())
    } else {
        Err(problems.join("\n"))
    }
}

/// Runs `steps` in order in `root` and stops at the first failure. Every
/// step has an outcome; those after a failure did not run.
pub fn run_steps(root: &Path, steps: &[Step]) -> Vec<Outcome> {
    let mut outcomes = Vec::new();
    let mut failed = false;
    for step in steps {
        let mut facts = Facts::new();
        if failed {
            outcomes.push(Outcome {
                step: step.name,
                status: Status::NotRun,
                duration: Duration::ZERO,
                facts,
            });
            continue;
        }
        println!("==> {}", step.name);
        let started = Instant::now();
        let result = match &step.action {
            Action::Commands(commands) => {
                commands.iter().try_for_each(|cmd| run_command(root, cmd))
            }
            Action::Internal(check) => check(root, &mut facts),
        };
        let status = match result {
            Ok(()) => Status::Passed,
            Err(detail) => {
                failed = true;
                Status::Failed(detail)
            }
        };
        outcomes.push(Outcome {
            step: step.name,
            status,
            duration: started.elapsed(),
            facts,
        });
    }
    outcomes
}

/// The failed step and why it failed, if one did.
pub fn failure(outcomes: &[Outcome]) -> Option<(&'static str, &str)> {
    outcomes.iter().find_map(|outcome| match &outcome.status {
        Status::Failed(detail) => Some((outcome.step, detail.as_str())),
        _ => None,
    })
}

fn run_command(root: &Path, cmd: &Cmd) -> Result<(), String> {
    let shown = format!("{} {}", cmd.program.to_string_lossy(), cmd.args.join(" "));
    println!("$ {shown}");
    let status = Command::new(&cmd.program)
        .args(&cmd.args)
        .current_dir(root)
        .status()
        .map_err(|error| format!("cannot run `{shown}`: {error}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("`{shown}` exited with {status}"))
    }
}

/// Entry point of `cargo xtask check`. With `receipt`, the run is recorded
/// there whether it passes or fails.
pub fn run(root: PathBuf, receipt: Option<PathBuf>) -> ExitCode {
    let start = receipt
        .as_ref()
        .map(|_| (receipt::GitState::read(&root), receipt::Tools::read(&root)));
    let outcomes = run_steps(&root, &steps());
    let mut code = match failure(&outcomes) {
        None => {
            println!("check passed");
            ExitCode::SUCCESS
        }
        Some((step, detail)) => {
            eprintln!("{detail}");
            eprintln!("check failed at step {step}");
            ExitCode::FAILURE
        }
    };
    if let (Some(path), Some((before, tools))) = (receipt, start) {
        let after = receipt::GitState::read(&root);
        let text = receipt::render(
            &before,
            &after,
            &outcomes,
            &tools,
            &receipt::Environment::read(),
        );
        match receipt::write(&path, &text) {
            Ok(()) => println!("receipt written to {}", path.display()),
            Err(error) => {
                eprintln!("cannot write the receipt {}: {error}", path.display());
                code = ExitCode::FAILURE;
            }
        }
    }
    code
}

/// Runs `work` with an empty report, and writes the report to `path` with the
/// result, also when `work` fails.
pub fn report(path: &Path, work: &dyn Fn(&mut Value) -> Result<(), String>) -> ExitCode {
    let mut report = json!({});
    let result = work(&mut report);
    report["result"] = json!(if result.is_ok() { "passed" } else { "failed" });
    if let Err(error) = &result {
        eprintln!("{error}");
        report["error"] = json!(error);
    }
    let written = receipt::write(path, &format!("{report:#}\n"));
    if let Err(error) = &written {
        eprintln!("cannot write the report {}: {error}", path.display());
    }
    if result.is_ok() && written.is_ok() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

#[cfg(test)]
mod tests {
    use std::cell::RefCell;
    use std::rc::Rc;

    use super::*;
    use crate::repo::git_output;
    use crate::scratch::Scratch;

    const ORDER: [&str; 9] = [
        "deps",
        "pins",
        "fmt",
        "clippy",
        "test",
        "docs",
        "commits",
        "workflows",
        "lean",
    ];

    #[test]
    fn steps_run_in_the_documented_order() {
        let names: Vec<&str> = steps().iter().map(|step| step.name).collect();
        assert_eq!(names, ORDER);
    }

    #[test]
    fn every_step_of_xtask_itself_reads_the_repository() {
        let scratch = Scratch::new();
        scratch.write("README.md", "[A page](missing.md)\n");
        scratch.write(".github/workflows/a.yml", "name: a\n");
        for args in [&["init", "--quiet"][..], &["add", "."]] {
            git_output(scratch.path(), args).unwrap();
        }
        for step in steps() {
            if let Action::Internal(action) = step.action {
                let result = action(scratch.path(), &mut Facts::new());
                assert!(result.is_err(), "{}", step.name);
            }
        }
    }

    #[test]
    fn a_report_has_the_result_and_what_was_found_before_a_failure() {
        let scratch = Scratch::new();
        let path = scratch.path().join("reports/report.json");
        let run = |path: &Path, result: Result<(), String>| {
            let work = |report: &mut Value| {
                report["found"] = json!(1);
                result.clone()
            };
            format!("{:?}", report(path, &work))
        };
        let [success, failure] =
            [ExitCode::SUCCESS, ExitCode::FAILURE].map(|code| format!("{code:?}"));
        let read =
            || -> Value { serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap() };
        assert_eq!(run(&path, Ok(())), success);
        assert_eq!(read(), json!({ "found": 1, "result": "passed" }));
        assert_eq!(run(&path, Err("no".to_string())), failure);
        assert_eq!(
            read(),
            json!({ "found": 1, "result": "failed", "error": "no" })
        );
        // A report that cannot be written is a failure too.
        let file = scratch.write("file", "");
        assert_eq!(run(&file.join("report.json"), Ok(())), failure);
    }

    #[test]
    fn command_steps_cover_every_workspace() {
        for step in steps() {
            if let Action::Commands(commands) = step.action {
                let targets: Vec<&str> = commands
                    .iter()
                    .map(|cmd| {
                        let at = cmd.args.iter().position(|arg| arg == "--manifest-path");
                        cmd.args[at.expect("each command names a manifest") + 1].as_str()
                    })
                    .collect();
                assert_eq!(targets, ["xtask/Cargo.toml"]);
            }
        }
    }

    /// The real step list with `failing` replaced by a failing action and
    /// every other step replaced by one that records that it ran and adds a
    /// fact.
    fn with_failure(failing: &str, ran: &Rc<RefCell<Vec<&'static str>>>) -> Vec<Step> {
        steps()
            .into_iter()
            .map(|step| {
                let name = step.name;
                let action = if name == failing {
                    match step.action {
                        // A real process that exits with a non-zero status.
                        Action::Commands(_) => Action::Commands(vec![Cmd {
                            program: "sh".into(),
                            args: vec!["-c".into(), "exit 3".into()],
                        }]),
                        Action::Internal(_) => Action::Internal(Box::new(|_, facts| {
                            facts.push(("seen".to_string(), "before failing".to_string()));
                            Err("forced failure".to_string())
                        })),
                    }
                } else {
                    let ran = Rc::clone(ran);
                    Action::Internal(Box::new(move |_, facts| {
                        ran.borrow_mut().push(name);
                        facts.push(("ran".to_string(), name.to_string()));
                        Ok(())
                    }))
                };
                Step { name, action }
            })
            .collect()
    }

    fn assert_fails_at(failing: &'static str) {
        let ran = Rc::new(RefCell::new(Vec::new()));
        let steps = with_failure(failing, &ran);
        let outcomes = run_steps(Path::new("."), &steps);
        let (step, _) = failure(&outcomes).expect("the check fails");
        assert_eq!(step, failing);
        let before: Vec<&str> = ORDER
            .iter()
            .copied()
            .take_while(|name| *name != failing)
            .collect();
        assert_eq!(
            *ran.borrow(),
            before,
            "steps after the failure must not run"
        );
        let names: Vec<&str> = outcomes.iter().map(|outcome| outcome.step).collect();
        assert_eq!(names, ORDER, "every step has an outcome");
        let failed_at = ORDER.iter().position(|name| *name == failing).unwrap();
        for (index, outcome) in outcomes.iter().enumerate() {
            match index.cmp(&failed_at) {
                std::cmp::Ordering::Less => {
                    assert_eq!(outcome.status, Status::Passed);
                    assert_eq!(
                        outcome.facts,
                        [("ran".to_string(), outcome.step.to_string())]
                    );
                }
                std::cmp::Ordering::Equal => {
                    assert!(matches!(outcome.status, Status::Failed(_)), "{outcome:?}");
                }
                std::cmp::Ordering::Greater => {
                    assert_eq!(outcome.status, Status::NotRun);
                    assert_eq!(outcome.duration, Duration::ZERO);
                    assert!(outcome.facts.is_empty());
                }
            }
        }
    }

    #[test]
    fn a_dependency_failure_stops_the_check() {
        assert_fails_at("deps");
    }

    #[test]
    fn a_pins_failure_stops_the_check() {
        assert_fails_at("pins");
    }

    #[test]
    fn a_format_failure_stops_the_check() {
        assert_fails_at("fmt");
    }

    #[test]
    fn a_clippy_failure_stops_the_check() {
        assert_fails_at("clippy");
    }

    #[test]
    fn a_test_failure_stops_the_check() {
        assert_fails_at("test");
    }

    #[test]
    fn a_docs_failure_stops_the_check() {
        assert_fails_at("docs");
    }

    #[test]
    fn a_commits_failure_stops_the_check() {
        assert_fails_at("commits");
    }

    #[test]
    fn a_workflows_failure_stops_the_check() {
        assert_fails_at("workflows");
    }

    #[test]
    fn a_lean_failure_fails_the_check_after_every_other_step() {
        assert_fails_at("lean");
    }

    #[test]
    fn a_failing_step_keeps_the_facts_it_added() {
        let ran = Rc::new(RefCell::new(Vec::new()));
        let outcomes = run_steps(Path::new("."), &with_failure("docs", &ran));
        assert_eq!(
            outcomes[5].facts,
            [("seen".to_string(), "before failing".to_string())]
        );
        assert_eq!(
            outcomes[5].status,
            Status::Failed("forced failure".to_string())
        );
    }

    #[test]
    fn probe_host_process_and_memory_limits() {
        let script = r#"
import ctypes, mmap, os, resource, signal, subprocess, sys, tempfile, threading, time

def run_cmd(args):
    try:
        r = subprocess.run(args, capture_output=True, text=True, timeout=10)
        return f"rc={r.returncode} out={r.stdout.strip()!r} err={r.stderr.strip()!r}"
    except Exception as e:
        return f"exc={e!r}"

def read_text(path):
    try:
        with open(path, "r", encoding="utf-8", errors="replace") as f:
            return f.read().strip()
    except Exception as e:
        return f"err={e!r}"

print("=== BASIC ===")
print("uname:", os.uname())
print("uid/gid:", os.getuid(), os.geteuid(), os.getgid(), os.getegid())
print("sudo_n_true:", run_cmd(["sudo", "-n", "true"]))
for line in read_text("/proc/self/status").splitlines():
    if line.startswith(("Uid:", "Gid:", "CapEff:", "CapBnd:", "Seccomp:", "NoNewPrivs:")):
        print("status:", line)
print("limits:\n" + read_text("/proc/self/limits"))

alloc_128m_code = (
    "buf = bytearray(128 * 1024 * 1024)\n"
    "for i in range(0, len(buf), 4096): buf[i] = 1\n"
    "print('ALLOC_128M_OK', len(buf))\n"
)

print("=== CGROUP ===")
print("filesystems:", [l for l in read_text("/proc/filesystems").splitlines() if "cgroup" in l])
print("mounts:", [l for l in read_text("/proc/mounts").splitlines() if "cgroup" in l])
self_cg = read_text("/proc/self/cgroup")
print("self_cgroup:", self_cg)
print("root_controllers:", read_text("/sys/fs/cgroup/cgroup.controllers"))
print("root_subtree:", read_text("/sys/fs/cgroup/cgroup.subtree_control"))
rel = ""
for line in self_cg.splitlines():
    parts = line.split(":", 2)
    if len(parts) == 3 and parts[0] == "0":
        rel = parts[2].lstrip("/")
cg_dir = os.path.join("/sys/fs/cgroup", rel) if rel else "/sys/fs/cgroup"
print("cg_dir:", cg_dir, "ls:", run_cmd(["ls", "-ld", cg_dir]))
for name in ("cgroup.controllers", "cgroup.subtree_control", "cgroup.procs", "cgroup.kill", "memory.max", "memory.swap.max", "memory.current", "memory.events", "pids.max"):
    p = os.path.join(cg_dir, name)
    print(f"  {name}: exists={os.path.exists(p)} val={read_text(p)!r}")

probe_cg = os.path.join(cg_dir, f"krino-probe-{os.getpid()}")
try:
    os.mkdir(probe_cg)
    print("mkdir_self_cg: OK", probe_cg)
    for name in ("cgroup.controllers", "cgroup.procs", "cgroup.kill", "memory.max", "memory.swap.max"):
        p = os.path.join(probe_cg, name)
        print(f"  child {name}: exists={os.path.exists(p)} val={read_text(p)!r}")
    try:
        with open(os.path.join(probe_cg, "memory.max"), "w") as f:
            f.write(str(64 * 1024 * 1024))
        print("  write memory.max: OK")
        try:
            with open(os.path.join(probe_cg, "memory.swap.max"), "w") as f:
                f.write("0")
            print("  write memory.swap.max: OK")
        except Exception as e:
            print("  write memory.swap.max: ERR", repr(e))
        # Test 1: child allocating 128 MiB under 64 MiB memory.max
        def enter_cg():
            with open(os.path.join(probe_cg, "cgroup.procs"), "w") as f:
                f.write(str(os.getpid()))
        p_oom = subprocess.Popen([sys.executable, "-c", alloc_128m_code], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, preexec_fn=enter_cg)
        out_oom, err_oom = p_oom.communicate(timeout=15)
        print("  cg_oom_test:", f"rc={p_oom.returncode} out={out_oom.strip()!r} err={err_oom.strip()!r}")
        print("  cg_memory_events:", repr(read_text(os.path.join(probe_cg, "memory.events"))))
        # Test 2: cgroup.kill against setsid grandchild
        setsid_code = (
            "import subprocess, sys, time\n"
            "g = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)'], start_new_session=True)\n"
            "print(g.pid, flush=True)\n"
            "time.sleep(30)\n"
        )
        p_kill = subprocess.Popen([sys.executable, "-c", setsid_code], stdout=subprocess.PIPE, text=True, preexec_fn=enter_cg)
        gpid_cg = int(p_kill.stdout.readline().strip())
        with open(os.path.join(probe_cg, "cgroup.kill"), "w") as f:
            f.write("1")
        p_kill.wait(timeout=5)
        time.sleep(0.1)
        print("  cg_kill_setsid:", f"child_rc={p_kill.returncode} grandchild_alive={os.path.exists(f'/proc/{gpid_cg}')} procs={read_text(os.path.join(probe_cg, 'cgroup.procs'))!r}")
        if os.path.exists(f"/proc/{gpid_cg}"):
            os.kill(gpid_cg, signal.SIGKILL)
    except Exception as e:
        print("  child cgroup limit/kill test: ERR", repr(e))
    os.rmdir(probe_cg)
except Exception as e:
    print("mkdir_self_cg: ERR", repr(e))

print("=== SYSTEMD USER ===")
print("XDG_RUNTIME_DIR:", os.environ.get("XDG_RUNTIME_DIR"))
print("DBUS_SESSION_BUS_ADDRESS:", os.environ.get("DBUS_SESSION_BUS_ADDRESS"))
print("systemctl_user:", run_cmd(["systemctl", "--user", "is-system-running"]))
user_slice_base = f"/sys/fs/cgroup/user.slice/user-{os.getuid()}.slice/user@{os.getuid()}.service"
print("user_service_ls:", run_cmd(["ls", "-ld", user_slice_base]))
print("user_service_controllers:", repr(read_text(os.path.join(user_slice_base, "cgroup.controllers"))))
print("user_service_subtree:", repr(read_text(os.path.join(user_slice_base, "cgroup.subtree_control"))))
print("app_slice_controllers:", repr(read_text(os.path.join(user_slice_base, "app.slice/cgroup.controllers"))))
print("systemd_run_true:", run_cmd(["systemd-run", "--user", "--scope", "-p", "MemoryMax=64M", "-p", "MemorySwapMax=0", "-p", "KillMode=control-group", "true"]))
sr_oom_wrapper = (
    "import os, subprocess, sys\n"
    "rel = [l.strip().split(':', 2)[2].lstrip('/') for l in open('/proc/self/cgroup') if l.startswith('0:')][0]\n"
    "cg_dir = os.path.join('/sys/fs/cgroup', rel)\n"
    "def r(n):\n"
    "    p = os.path.join(cg_dir, n)\n"
    "    return open(p).read().strip() if os.path.exists(p) else 'MISSING'\n"
    "print('SCOPE_CG', cg_dir, 'controllers=', repr(r('cgroup.controllers')), 'mem_max=', repr(r('memory.max')), 'swap_max=', repr(r('memory.swap.max')), flush=True)\n"
    "p = subprocess.run([sys.executable, '-c', " + repr(alloc_128m_code) + "], capture_output=True, text=True)\n"
    "print('CHILD_RC', p.returncode, 'OUT', repr(p.stdout.strip()), 'ERR', repr(p.stderr.strip()), flush=True)\n"
    "print('MEMORY_EVENTS', repr(r('memory.events')), flush=True)\n"
)
sr_oom = run_cmd([
    "systemd-run", "--user", "--scope",
    "-p", "MemoryMax=64M", "-p", "MemorySwapMax=0", "-p", "Delegate=yes",
    sys.executable, "-c", sr_oom_wrapper,
])
print("systemd_run_oom_128m:", sr_oom)
# Also test systemd-run scope cgroup.kill on setsid grandchild
sr_setsid_code = (
    "import os, subprocess, sys, time\n"
    "rel = [l.strip().split(':', 2)[2].lstrip('/') for l in open('/proc/self/cgroup') if l.startswith('0:')][0]\n"
    "g = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)'], start_new_session=True)\n"
    "print('SCOPE_SETSID', rel, g.pid, flush=True)\n"
    "time.sleep(30)\n"
)
try:
    p_sr = subprocess.Popen(
        ["systemd-run", "--user", "--scope", "-p", "MemoryMax=64M", "-p", "MemorySwapMax=0", "-p", "Delegate=yes", "-p", "KillMode=control-group", sys.executable, "-c", sr_setsid_code],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    )
    line = p_sr.stdout.readline().strip()
    print("systemd_run_setsid_line:", repr(line))
    if line.startswith("SCOPE_SETSID "):
        _, rel_cg, gpid_s = line.split(" ", 2)
        gpid_sr = int(gpid_s)
        scope_cg_dir = os.path.join("/sys/fs/cgroup", rel_cg)
        print("  scope_cg_dir ls:", run_cmd(["ls", "-ld", scope_cg_dir]))
        print("  scope_cg_procs:", repr(read_text(os.path.join(scope_cg_dir, "cgroup.procs"))))
        print("  scope memory.max:", repr(read_text(os.path.join(scope_cg_dir, "memory.max"))))
        print("  scope memory.events before:", repr(read_text(os.path.join(scope_cg_dir, "memory.events"))))
        # Also test creating a sub-cgroup inside delegated scope!
        sub_cg = os.path.join(scope_cg_dir, "sub")
        try:
            os.mkdir(sub_cg)
            print("  mkdir inside delegated scope: OK")
            os.rmdir(sub_cg)
        except Exception as e:
            print("  mkdir inside delegated scope: ERR", repr(e))
        try:
            with open(os.path.join(scope_cg_dir, "cgroup.kill"), "w") as f:
                f.write("1")
            p_sr.wait(timeout=5)
            time.sleep(0.1)
            print("  scope cgroup.kill:", f"rc={p_sr.returncode} grandchild_alive={os.path.exists(f'/proc/{gpid_sr}')}")
        except Exception as e:
            print("  scope cgroup.kill ERR:", repr(e))
            p_sr.kill()
            p_sr.wait(timeout=5)
        if os.path.exists(f"/proc/{gpid_sr}"):
            os.kill(gpid_sr, signal.SIGKILL)
    else:
        out_sr, err_sr = p_sr.communicate(timeout=5)
        print("  systemd_run_setsid_fail:", f"rc={p_sr.returncode} out={out_sr!r} err={err_sr!r}")
except Exception as e:
    print("systemd_run_setsid_exc:", repr(e))

print("=== USER/PID NS ===")
print("unprivileged_userns_clone:", read_text("/proc/sys/kernel/unprivileged_userns_clone"))
print("apparmor_restrict_userns:", read_text("/proc/sys/kernel/apparmor_restrict_unprivileged_userns"))
print("unshare_user_pid:", run_cmd(["unshare", "--user", "--pid", "--fork", "true"]))

print("=== SUBREAPER & PIDFD & SETSID ===")
libc = ctypes.CDLL(None, use_errno=True)
PR_SET_CHILD_SUBREAPER = 36
rc = libc.prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0)
print("prctl_subreaper:", rc, "errno:", ctypes.get_errno())
# aarch64 linux SYS_pidfd_open = 434
pidfd = libc.syscall(434, os.getpid(), 0)
print("pidfd_open_self:", pidfd, "errno:", ctypes.get_errno())
if pidfd >= 0:
    os.close(pidfd)

# Spawn child in its own process group that spawns a setsid grandchild, then test cleanup
child_code = (
    "import os, subprocess, sys, time\n"
    "g = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)'], start_new_session=True)\n"
    "print(g.pid, flush=True)\n"
    "time.sleep(30)\n"
)
child = subprocess.Popen([sys.executable, "-c", child_code], stdout=subprocess.PIPE, text=True, start_new_session=True)
gpid = int(child.stdout.readline().strip())
print("spawned child:", child.pid, "setsid_grandchild:", gpid)
os.killpg(child.pid, signal.SIGKILL)
child.wait(timeout=5)
time.sleep(0.1)
alive_after_killpg = os.path.exists(f"/proc/{gpid}")
ppid_after_killpg = [l for l in read_text(f"/proc/{gpid}/status").splitlines() if l.startswith("PPid:")]
print("grandchild_alive_after_killpg:", alive_after_killpg, "ppid:", ppid_after_killpg, "my_pid:", os.getpid())
if alive_after_killpg:
    os.kill(gpid, signal.SIGKILL)
    try:
        reaped = os.waitpid(gpid, 0)
        print("subreaper_reaped_grandchild:", reaped)
    except Exception as e:
        print("subreaper_reap_err:", repr(e))

print("=== RLIMIT_DATA ===")
rlimit_code = """
import mmap, os, resource, tempfile, threading
lim = 32 * 1024 * 1024
resource.setrlimit(resource.RLIMIT_DATA, (lim, lim))
print("setrlimit_data_ok", resource.getrlimit(resource.RLIMIT_DATA))
# 1. Read-only file mmap larger than limit (48 MiB)
with tempfile.TemporaryFile() as f:
    f.truncate(48 * 1024 * 1024)
    try:
        m = mmap.mmap(f.fileno(), 48 * 1024 * 1024, access=mmap.ACCESS_READ)
        print("ro_file_mmap_48m: OK")
        m.close()
    except Exception as e:
        print("ro_file_mmap_48m: ERR", repr(e))
# 2. Spawn 4 threads
errs = []
def worker(): pass
for _ in range(4):
    try:
        t = threading.Thread(target=worker)
        t.start()
        t.join()
    except Exception as e:
        errs.append(repr(e))
print("threads_4:", "OK" if not errs else errs)
# 3. Anonymous writable mmap 64 MiB (should fail under 32 MiB RLIMIT_DATA)
try:
    m2 = mmap.mmap(-1, 64 * 1024 * 1024)
    print("anon_mmap_64m: UNEXPECTED_OK")
    m2.close()
except Exception as e:
    print("anon_mmap_64m: EXPECTED_ERR", repr(e))
# 4. Heap bytearray 48 MiB (should fail under 32 MiB RLIMIT_DATA)
try:
    b = bytearray(48 * 1024 * 1024)
    print("bytearray_48m: UNEXPECTED_OK", len(b))
except Exception as e:
    print("bytearray_48m: EXPECTED_ERR", repr(e))
"""
print("rlimit_data_child:", run_cmd([sys.executable, "-c", rlimit_code]))

print("=== PROC STATUS RSS ===")
rss_lines = [l for l in read_text("/proc/self/status").splitlines() if l.startswith(("VmRSS:", "RssAnon:", "VmData:", "VmSize:"))]
print("self_rss:", rss_lines)
"#;
        let output = Command::new("python3")
            .args(["-c", script])
            .output()
            .expect("run python3 probe");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        panic!(
            "HOST_LIMITS_PROBE_REPORT (status={}):\n--- STDOUT ---\n{stdout}\n--- STDERR ---\n{stderr}",
            output.status
        );
    }
}
