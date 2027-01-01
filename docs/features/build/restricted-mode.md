# Restricted mode

`krino-build` defines a machine-readable restricted-mode entry inventory,
pre-launch admission guards for compilation and program execution, and an
auxiliary pre-elaboration syntax check for Lean 4.37.1 source units on the
64-bit Arm Linux host bench (`ubuntu-24.04-arm`).

## Host honesty boundary

Restricted mode on the host development bench is at verification level **A0**:

- All host executions run via `krino_job::HostBackend` and record
  `ExecutionMode::HostSimulated`.
- Host restricted-mode admission guards make **no** operating-system or
  hardware isolation claims; on the device, krepi enforces execution
  restrictions at every service boundary.
- The auxiliary pre-elaboration syntax check is **not a security boundary**.
  During elaboration on the host, Lean executes elaboration-time code
  (`run_tac`, `by_elab`, `include_str`, `native_decide`, `bv_decide`,
  `initialize` hooks of imported modules, and user-defined tactics and macros)
  with the host user's permissions inside `lean`, **and can also spawn external
  child processes** (for example `bv_decide` invoking the binary configured by
  `sat.solver`, defaulting to `cadical` beside `lean`, then `cadical` from
  `PATH`, or user tactics and macros calling `IO.Process.spawn`). A user macro
  can expand to `#eval` after syntax inspection, and elaboration-time code runs
  as the same OS user and can tamper with files inside the scratch directory,
  including in-scratch report files.

## Entry inventory

The table below matches
[restricted-entries.json](../../../crates/krino-build/data/restricted-entries.json)
(`schema: "krino.restricted-entries/0"`) 1-to-1 and is verified by automated
tests in [restricted_mode.rs](../../../crates/krino-build/tests/restricted_mode.rs).
Entries that are not yet exposed in krino are explicitly marked as planned
specification entries rather than claiming interception.

| ID | Category | Name | What executes | Blocked by revoking ExecRight | Restricted-mode disposition | Current host enforcement |
| --- | --- | --- | --- | --- | --- | --- |
| `run_native` | `closed_entry` | Native binary execution | Compiled native ELF executable launched via RunMode::NativeCompiled | `no` — RunRoleConfig has no ExecRight field; gated by RunAdmissionPolicy | `refused` — Unconditionally refused with ExitReason::LaunchRefused before spawn | Refused by `RunAdmissionPolicy::check_mode`, `prepare_run_command`, and `run_host`; tested by `admission_policy_matrix_env_whitelist_and_panic_prefixes`, `prepare_run_command_enforces_admission_and_absolute_paths_without_scratch`, and `compile_host_and_elaborate_and_run_refuse_in_restricted_mode_without_scratch` |
| `run_interpreted` | `closed_entry` | Interpreted Lean execution | Lean IR interpreter via Lean.runMain (InterpretedRunMain) or lean --run (InterpretedSource), plus pre-interpretation elaboration via elaborate_unit_for_interpret | `no` — RunRoleConfig has no ExecRight field; gated by RunAdmissionPolicy and HostRunOptions::restricted_mode | `refused` — Runs refused with ExitReason::LaunchRefused; elaborate_unit_for_interpret refused with BuildError::RestrictedModeRefused | Refused by `RunAdmissionPolicy::check_mode`, `prepare_run_command`, `run_host`, and `elaborate_unit_for_interpret`; tested by `admission_policy_matrix_env_whitelist_and_panic_prefixes`, `prepare_run_command_enforces_admission_and_absolute_paths_without_scratch`, and `compile_host_and_elaborate_and_run_refuse_in_restricted_mode_without_scratch` |
| `native_compile` | `closed_entry` | Native host compilation | Host lean, leanc -c, and leanc link compilation pipeline producing native ELF binaries via compile_host | `no` — Toolchain binaries run under ExecRight::None; does not execute newly built output | `refused` — Refused before scratch creation or process spawn with CompileOutcome::RestrictedModeRefused | Refused by `compile_host` and `check_prestart_exec_right`; tested by `restricted_mode_refuses_compile_and_plugin_requests_without_launching` and `compile_host_and_elaborate_and_run_refuse_in_restricted_mode_without_scratch` |
| `plugins_cli_flag` | `closed_entry` | Lean CLI plugin flag (--plugin) | Dynamic native plugin loaded into lean via --plugin (CompileRequest::requires_plugin_exec) | `yes` — Short-circuits to Completed(NeedsExecRight) when ExecRight::None | `refused` — Unconditionally refused with CompileOutcome::RestrictedModeRefused even when ExecRight::Workspace is granted | Gated by `check_prestart_exec_right` and `compile_host`; tested by `needs_exec_right_prestart_short_circuits_with_zero_launches`, `restricted_mode_refuses_compile_and_plugin_requests_without_launching`, and `compile_host_and_elaborate_and_run_refuse_in_restricted_mode_without_scratch` |
| `plugins_load_dynlib` | `closed_entry` | Dynamic library loading (--load-dynlib) | Arbitrary shared library loaded into lean via --load-dynlib | `yes` — Requires ExecRight::Workspace when exposed; forbidden in check workers | `refused` — Refused unconditionally in restricted mode once exposed | not exposed in krino yet (specification / planned entry only) |
| `plugins_precompile_modules` | `closed_entry` | Lake precompiled modules (precompileModules) | Native shared objects compiled and loaded during module elaboration via Lake precompileModules | `yes` — Requires ExecRight::Workspace when Lake builds are implemented | `refused` — Refused unconditionally in restricted mode once Lake support is added | not exposed in krino yet (specification / planned entry only) |
| `lake_scripts` | `closed_entry` | Lake executables and scripts | lake exe, lake script run, and Lake build scripts invoking workspace code or subprocesses | `yes` — Requires ExecRight::Workspace when krino-lake is implemented | `refused` — Refused unconditionally in restricted mode once krino-lake is added | not exposed in krino yet (specification / planned entry only) |
| `check_job` | `allowed_entry` | Independent proof checking | Restricted proof checker verifying sealed proof exports under WorkerRole::Check / CheckRoleConfig | `no` — CheckRoleConfig has no execution-right field and always enforces strict_clean_env | `allowed` — Remains enabled in restricted mode without granting any program execution right | Enforced by `CheckRoleConfig`, `validate_role_declaration`, and `validate_clean_check_launch`; tested by `check_role_remains_allowed_without_exec_right` and `clean_check_prelaunch_rejects_plugins_olean_prefixes_and_deep_dirs_without_spawning` |
| `elab_run_tac` | `unclosable_elaboration` | Elaboration tactic execution (run_tac) | Tactic-monad metaprogramming executed inside lean during proof elaboration | `no` — Runs inside lean under ExecRight::None without OS isolation on host | `unclosable_declared` — Honestly declared unclosable during host elaboration | unclosable during host elaboration (honestly declared; not intercepted) |
| `elab_by_elab` | `unclosable_elaboration` | Elaboration term metaprogramming (by_elab) | Term-elaborator metaprogramming executed inside lean during elaboration | `no` — Runs inside lean under ExecRight::None without OS isolation on host | `unclosable_declared` — Honestly declared unclosable during host elaboration | unclosable during host elaboration (honestly declared; not intercepted) |
| `elab_include_str` | `unclosable_elaboration` | Compile-time file read (include_str) | Evaluates the path term, then reads the resulting host file (resolved against the source directory) during term elaboration (Lean 4.37.1 src/Lean/Elab/BuiltinTerm.lean:432,437-446) | `no` — Runs inside lean under ExecRight::None with the host process user's filesystem access | `unclosable_declared` — Honestly declared unclosable during host elaboration | unclosable during host elaboration (honestly declared; not intercepted) |
| `elab_native_decide` | `unclosable_elaboration` | Native decision procedure (native_decide) | Compiles and evaluates a decidable proposition during elaboration and records the result as an added axiom | `no` — Runs inside lean under ExecRight::None; the resulting proof rests on the Lean compiler (see Lean version) | `unclosable_declared` — Honestly declared unclosable during host elaboration | unclosable during host elaboration (honestly declared; not intercepted) |
| `elab_bv_decide` | `unclosable_elaboration` | Bit-vector decision procedure (bv_decide) | Runs bit-blasting and spawns an external SAT solver process configured by sat.solver (defaulting to cadical beside lean, then cadical from PATH, or any program set via set_option sat.solver) via IO.Process.spawn (Lean 4.37.1 Attr.lean:32-42, TacticContext.lean:55-65, External.lean:99-101,219-231), then records the verified result as an added axiom | `no` — Runs under ExecRight::None without host OS isolation; can launch arbitrary external processes via sat.solver and the resulting proof rests on the Lean compiler (see Lean version) | `unclosable_declared` — Honestly declared unclosable during host elaboration | unclosable during host elaboration (honestly declared; not intercepted) |
| `elab_initialize` | `unclosable_elaboration` | Module initializer (initialize) | Executes user IO initializer hooks when a file imports the module that defines them, not when elaborating the defining file itself (Lean 4.37.1 src/Lean/Compiler/InitAttr.lean:104-105) | `no` — Runs inside lean under ExecRight::None when initializers are enabled and the defining module is imported | `unclosable_declared` — Honestly declared unclosable during host elaboration | unclosable during host elaboration (honestly declared; not intercepted) |
| `elab_builtin_initialize` | `unclosable_elaboration` | Builtin module initializer (builtin_initialize) | Builtin IO initializer hook for Lean bootstrapping; registered with runAfterImport = false and not run when importing user modules in Lean 4.37.1 (InitAttr.lean:36,125, ir_interpreter.cpp:1365-1366), listed because the syntax is available | `no` — Not executed on user-module import in Lean 4.37.1; listed honestly alongside initialize | `unclosable_declared` — Honestly declared unclosable during host elaboration | unclosable during host elaboration (honestly declared; not intercepted) |
| `elab_user_tactics_macros` | `unclosable_elaboration` | User-defined tactics and macros | Arbitrary Lean metaprograms during elaboration, including macros expanding to #eval after syntax inspection | `no` — Runs inside lean under ExecRight::None and bypasses pre-elaboration syntax checks | `unclosable_declared` — Honestly declared unclosable during host elaboration; proves syntax check is auxiliary only | unclosable during host elaboration (honestly declared; not intercepted) |

## Execution-right placement and environment whitelist

### Execution rights vs. run admission

- **Compile workers (`CompileRoleConfig`).** Document proof units default to
  `CompileRoleConfig::document_default()` (`ExecRight::None`). Invoking
  read-only toolchain binaries (`lean`, `leanc`, `clang`, `ld.lld`) writes
  build outputs inside private scratch without executing newly built user code.
  Loading dynamic workspace extensions (`--plugin`, `--load-dynlib`,
  `precompileModules`) requires `ExecRight::Workspace`: when ungranted
  (`ExecRight::None`), jobs short-circuit to `Completed(NeedsExecRight)` before
  launch. In restricted mode (`CompileRequest::restricted_mode == true`),
  `compile_host` and `check_prestart_exec_right` unconditionally refuse both
  native compilation and plugin requests with
  `CompileOutcome::RestrictedModeRefused` before creating scratch or spawning
  any process, even when `ExecRight::Workspace` is granted.
- **Run workers (`RunRoleConfig`) and `RunAdmissionPolicy`.** The two-tier
  `ExecRight` enum belongs strictly to `CompileRoleConfig`. `RunRoleConfig`
  carries no execution-right field. Program execution admission is governed by
  `RunAdmissionPolicy { allow_native_run, restricted_mode }` in `krino-build`'s
  admission layer (not a third `ExecRight` tier): it defaults to denying native
  execution (`allow_native_run = false`). A host run in `prepare_run_command`
  or `run_host` is treated as restricted if **either**
  `req.admission.restricted_mode` **or** `opts.restricted_mode` is `true`,
  unconditionally refusing both native and interpreted runs with
  `ExitReason::LaunchRefused` before creating scratch or spawning any process
  (even when `allow_native_run` is `true`). Likewise,
  `elaborate_unit_for_interpret` refuses with
  `BuildError::RestrictedModeRefused` when `opts.restricted_mode` is `true` so
  callers cannot pre-elaborate modules to bypass restricted-mode checks.
- **Check workers (`CheckRoleConfig`).** `CheckRoleConfig` omits any
  execution-right field or setter, always enforces `strict_clean_env`, and
  remains allowed in restricted mode.

### Strict three-role environment whitelist

Environment isolation spans two distinct enforcement layers:

1. **`krino_job::HostBackend` base strip and protected variables.** For all
   three worker roles (`Compile`, `Run`, `Check`), `HostBackend` unconditionally
   clears the inherited host environment and injects four protected variables
   after any caller `extra_env`: `PATH=/usr/bin:/bin`, `TMPDIR`,
   `LEAN_NUM_THREADS`, and `KRINO_REPORT_FILE`. For `Compile` and `Run` roles,
   `HostBackend` forwards validated caller `extra_env` entries unchanged.
2. **Per-role entrypoint whitelists vs. check pre-launch deny-list.** The
   `Compile` and `Run` rows below are constructed and enforced by
   `krino-build`'s entrypoints (`compile_host`, `elaborate_unit_for_interpret`,
   `check_restricted_syntax_host`, and `build_run_env`); `LEAN_PATH` in the
   `Compile` row is reserved for future multi-module builds and is not passed
   by current single-unit compile entrypoints. The `Check` row is enforced by
   `HostBackend`'s pre-launch deny-list (`validate_clean_check_launch` /
   `is_forbidden_check_env_key`), which rejects `LD_*`, any `LEAN_*` key other
   than protected `LEAN_NUM_THREADS`, and any `.olean` token in arguments,
   environment values, or working directory.

| Worker role / mode | Protected base variables | Extra variables / enforcement layer |
| --- | --- | --- |
| `Compile` (`compile_host`, `elaborate_unit_for_interpret`, `check_restricted_syntax_host`) | `PATH=/usr/bin:/bin`, `TMPDIR`, `LEAN_NUM_THREADS`, `KRINO_REPORT_FILE` | Enforced by `krino-build`: `LEAN_SYSROOT` only for current single-unit entrypoints (`LEAN_PATH` reserved for future multi-module builds) |
| `Run` — native (`RunMode::NativeCompiled`) | `PATH=/usr/bin:/bin`, `TMPDIR`, `LEAN_NUM_THREADS`, `KRINO_REPORT_FILE` | Enforced by `krino-build::build_run_env`: `LEAN_BACKTRACE=0`, optional `LEAN_ABORT_ON_PANIC=1` (`PanicPolicy::Terminate`), optional `LEAN_STACK_SIZE_KB` (strictly omits `LEAN_SYSROOT` and `LEAN_PATH`) |
| `Run` — interpreted (`InterpretedRunMain`, `InterpretedSource`) | `PATH=/usr/bin:/bin`, `TMPDIR`, `LEAN_NUM_THREADS`, `KRINO_REPORT_FILE` | Enforced by `krino-build::build_run_env`: `LEAN_BACKTRACE=0`, optional `LEAN_ABORT_ON_PANIC=1`, optional `LEAN_STACK_SIZE_KB`, `LEAN_SYSROOT`, `LEAN_PATH` (optional for `InterpretedSource`) |
| `Check` (`WorkerRole::Check`) | `PATH=/usr/bin:/bin`, `TMPDIR`, `LEAN_NUM_THREADS`, `KRINO_REPORT_FILE` | Enforced by `HostBackend` pre-launch deny-list (`is_forbidden_check_env_key`): rejects `LD_*`, `LEAN_*` other than `LEAN_NUM_THREADS`, and `.olean` tokens in arguments, environment, or working directory |

## Auxiliary pre-elaboration syntax check

To provide fast, structured diagnostics when top-level evaluation commands
appear in a restricted document without executing them, `krino-build`
implements an auxiliary pre-elaboration syntax check in
[restricted_check.lean](../../../crates/krino-build/lean/restricted_check.lean)
and `check_restricted_syntax_host` in
[restricted.rs](../../../crates/krino-build/src/restricted.rs), built directly
on Lean 4.37.1's parser (`Parser.parseHeader`, `Elab.processHeader`, and
`Parser.parseCommand`) before invoking `Command.elabCommandTopLevel`:

- **Skipped quotation `SyntaxNodeKind`s (6 exact kinds).** Syntax quotations do
  not execute commands when parsed; the AST walker stops without descending
  into any node whose `SyntaxNodeKind` is one of:
  - `Lean.Parser.Term.quot`
  - `Lean.Parser.Term.precheckedQuot`
  - `Lean.Parser.Command.quot`
  - `Lean.Parser.Term.dynamicQuot`
  - `Lean.Parser.Tactic.quot`
  - `Lean.Parser.Tactic.quotSeq`
- **Rejected evaluation command `SyntaxNodeKind`s (7 exact kinds).** Any
  top-level command AST containing one of the following kinds outside skipped
  quotations is skipped before `Command.elabCommandTopLevel`:
  - `Lean.Parser.Command.eval` (`#eval`)
  - `Lean.Parser.Command.evalBang` (`#eval!`)
  - `Lean.Parser.Command.guardCmd` (`#guard`)
  - `Lean.runCmd` (`run_cmd`)
  - `Lean.runElab` (`run_elab`)
  - `Lean.runMeta` (`run_meta`)
  - `Lean.testExternCmd` (`test_extern`)
- **Genuine wrapper commands vs. scoping commands.** The recursive AST walk
  descends into genuine wrapper commands including `... in`
  (`Lean.Parser.Command.in`), `#guard_msgs in` (`Lean.guardMsgsCmd`), `#time`
  (`Lean.Parser.timeCmd`), and `mutual ... end` (`Lean.Parser.Command.mutual`).
  Scoping commands such as `section ... end` and `namespace ... end` are parsed
  by Lean as separate top-level commands rather than AST wrappers around their
  body commands, so evaluation commands inside them are encountered directly as
  top-level commands.
- **CRLF raw UTF-8 byte-range mapping.** Lean's `Parser.mkInputContext`
  normalizes `\r\n` to `\n` via `crlfToLf` while preserving line and column
  positions. `LfToRawByteMap::from_raw_bytes` in
  [restricted.rs](../../../crates/krino-build/src/restricted.rs) maps every
  LF-normalized `(start, end)` byte offset back to a validated raw-file
  `Utf8ByteRange` (`start..end`) on UTF-8 character boundaries.
- **Skip-and-continue, `MessageLog` accumulation, and async snapshots.** When
  a parsed command contains a disallowed evaluation node, the checker records a
  structured diagnostic, skips `Command.elabCommandTopLevel` for that command,
  and continues parsing and elaborating subsequent commands. Non-skipped
  commands run with a fresh per-command `MessageLog` whose messages — together
  with diagnostics drained from `Command.State.snapshotTasks` under
  `Elab.async` — are accumulated into an outer `MessageLog` (and
  `snapshotTasks` cleared between commands) so neither Lean's per-command log
  reset nor asynchronous proof elaboration can silently drop warnings or
  errors.
- **Top-level status visibility (`RestrictedCheckStatus`).** Every completed or
  stopped host check classifies into one of four top-level variants:

  | `RestrictedCheckStatus` | Meaning |
  | --- | --- |
  | `Clean` | Zero disallowed commands skipped and zero header or elaboration errors. Covers commands only up to any terminal command such as `#exit`, after which checking stops with a warning matching Lean's own behavior. |
  | `CompletedWithSkipped { skipped_count }` | One or more disallowed evaluation commands were skipped before elaboration while all remaining commands elaborated cleanly without failing the job. |
  | `ElaborationErrors { error_count, skipped_count }` | Header processing failed (`header_failed == true`) or parsing/elaboration of non-skipped commands produced errors (including async errors drained from `snapshotTasks`). |
  | `Stopped { terminal }` | Worker process stopped before completion due to cancellation, resource budget exhaustion, or worker crash. |

- **Non-stdout scratch report file, default ceiling, and declaration scope.**
  The Lean helper writes its structured JSON report to a dedicated path inside
  the private `0o700` scratch directory using `IO.FS.Mode.writeNew`
  (`O_WRONLY | O_CREAT | O_TRUNC | O_EXCL`), never to stdout, and the host
  driver reads it via `read_and_parse_restricted_report` (bounded non-symlink
  regular-file I/O, default `max_report_bytes = 4 MiB` via
  `DEFAULT_MAX_RESTRICTED_REPORT_BYTES`) only after confirmed backend teardown
  (`ProcessTreeConfirmed` or `ProcessGroupOnly`). While in-process user
  elaboration code could still rewrite the report file to valid JSON claiming
  zero skips (because the syntax check is auxiliary and not a security
  boundary), any missing, symlinked, oversized, non-UTF-8, unparseable,
  duplicate-key, out-of-range, unrecognized-kind, zero-line, or internally
  inconsistent report file (including any mismatch between `skipped_commands`
  and the distinct `command_index` count in `skipped_diagnostics`, or
  non-monotonic `command_index` values) is rejected as an error and **never**
  treated as `RestrictedCheckStatus::Clean`.
  `RestrictedCheckRecord::elaborated_declarations` records top-level named
  `def`, `theorem`, `abbrev`, `opaque`, `axiom`, `inductive`,
  `class inductive`, `structure`, and `class` declarations from commands
  without parse or elaboration errors (descending into `mutual` and `... in`
  only), and omits `example`, all `instance` declarations (named and
  anonymous), `coinductive`, declarations from commands that reported errors,
  and declarations nested inside other wrapper commands such as `#guard_msgs`.

### Rust usage example

```rust
use krino_build::{
    HostRestrictedCheckOptions, PinnedToolchain, RestrictedCheckRequest, RestrictedCheckStatus,
    check_restricted_syntax_host,
};
use krino_job::{HostMonotonicClock, JobBudget};

fn inspect_restricted_unit(
    tc: &PinnedToolchain,
    source_bytes: Vec<u8>,
) -> Result<RestrictedCheckStatus, krino_build::BuildError> {
    let budget = JobBudget::new(2, 1_000_000_000).with_time_limit_ns(Some(30_000_000_000));
    let req = RestrictedCheckRequest::new("unit.lean", source_bytes, budget);
    let record = check_restricted_syntax_host(
        tc,
        &req,
        &HostRestrictedCheckOptions::default(),
        HostMonotonicClock::new(),
    )?;
    Ok(record.status)
}
```

Use `HostMonotonicClock::new()` for real wall-clock enforcement; `ManualClock`
only advances when driven explicitly via `advance_ns` and does not trigger
wall-clock timeouts on non-terminating inputs.

## Running tests

Portable restricted-mode tests (inventory JSON-vs-Markdown 1-to-1 parity,
`enforced_by` symbol existence verification, `LfToRawByteMap` CRLF/UTF-8
coverage, compile/plugin restricted-mode refusal, and `CheckRoleConfig`
allowance):

```sh
cargo test --manifest-path crates/Cargo.toml --locked -p krino-build --test restricted_mode
```

Linux restricted-mode admission tests (zero toolchain needed, in
[host_restricted_lean.rs](../../../crates/krino-build/tests/host_restricted_lean.rs)):

```sh
cargo test --manifest-path crates/Cargo.toml --locked -p krino-build --test host_restricted_lean
```

Pinned-toolchain Linux integration tests (`KRINO_LEAN_TOOLCHAIN_DIR` set to an
unpacked pinned Lean 4.37.1 directory):

```sh
KRINO_LEAN_TOOLCHAIN_DIR=/path/to/lean-4.37.1 \
  cargo test --manifest-path crates/Cargo.toml --locked -p krino-build \
    --test host_restricted_lean -- --ignored --nocapture
```
