# Interactive host elaboration channel comparison

This document records the empirical host-side comparison between two candidate
interactive Lean 4 elaboration channels for `krino-source` on the pinned Lean
v4.37.1 toolchain (`aarch64-unknown-linux-gnu`, commit `6be762c4573d467c`).

Host measurements are development-only (`ExecutionMode::HostSimulated`). They
do not imply device isolation, do not represent target hardware latency or
memory budgets, and never produce proof-checking verdicts.

## Selection status

- **Selected channel:** Channel A — Lean built-in language server
  (`lean --server` with LSP and Lean Widget RPC).
- **Not selected:** Channel B (`leanprover-community/repl`).
- **Recommendation and rationale:** Channel A is recommended and selected
  because it provides arbitrary-cursor structured tactic and term-mode goals,
  per-unit elaboration progress, per-request withdrawal via `$/cancelRequest`
  (noting that withdrawing a request does not interrupt an already-running
  elaboration), accurate missing-import fatal diagnostics, and zero
  third-party dependencies. The measured host trade-offs are:
  - Roughly double single-problem memory on the tested core-library sample
    with `-Dserver.reportDelayMs=0` (`100.6 MiB` vs `45.9 MiB`).
  - Under the separate default `200 ms` report-debounce configuration used in
    the cold-start benchmark, first minimal elaboration measured `300 ms` vs
    `146 ms` (~`154 ms` apart as measured); Channel A's `300 ms` figure
    includes the fixed `200 ms` report debounce, and cold start was not
    measured with `-Dserver.reportDelayMs=0`.
  - A future device runtime requirement for child processes, pipes, and
    multithreading.
- **Implementation status:** Channel selection is settled; the interactive
  elaboration session itself is not implemented yet (`planned`).

## Experimental setup

Both candidates were measured on 2027-01-02 by a one-off hosted CI probe (two
probe runs were executed after refining the induction sample; all figures below
come from the second run; the probe is not merged into this repository, routine
`cargo xtask check` does not re-run these benchmarks, and measurements must be
repeated if the pinned Lean release changes) on the same `ubuntu-24.04-arm`
Linux host with delegated systemd user scopes (`cgroup v2`
`MemoryAccounting=yes`, `LEAN_NUM_THREADS=2` on both channels) against the
pinned Lean v4.37.1 release package and the same frozen 10-sample core-library
corpus (zero external Lean packages):

| Sample | What it tests |
| --- | --- |
| `tactic_induction` | Induction with case names (`case zero`, `case succ`), tactic goal at `rw`, empty goals after `rfl` |
| `let_and_inst` | Grouped hypothesis names (`x y : α`), local `let` value (`z : Nat := 42`), typeclass instance (`isInstance`), type universe (`isType`) |
| `conv_goal` | `conv =>` goal prefix (`\| `) |
| `term_mode` | Expected type and source range in term mode (`def term_demo (n : Nat) : Nat := n + 1`) |
| `no_goal_blank` | Leading blank line with neither tactic nor term goal |
| `sorry_warning` | Warning diagnostic (`hasSorry`) plus active goal at `sorry` |
| `unsolved_goals` | Error diagnostic with `leanTags = [1]` (`Tactic.unsolvedGoals`) and distinct `range` vs `fullRange` |
| `goals_accomplished` | Silent info diagnostic (`isSilent = true`, `leanTags = [2]`) when `silentDiagnosticSupport = true` |
| `unicode_astral` | Multi-byte UTF-8 (`𝔽` 4-byte astral scalar, `ℕ` 3-byte scalar, combining mark) comparing LSP UTF-16 vs `lean --json` codepoint columns |
| `import_fatal` | Missing module import (`import NonExistentKrinoModule99999`) fatal failure behavior |

Every timed and memory measurement in the reference tables below was repeated
three times and is reported as `median (min..max)` (the one-time REPL build
duration below is a single run). Standalone `lean --json` served as the
diagnostic reference, separating silent diagnostics from normal diagnostics
before comparison.

### Candidates evaluated

- **Channel A (`lean --server` + RPC):** Ships directly inside the pinned Lean
  v4.37.1 release package (zero third-party code). Client advertises
  `capabilities.lean = { "silentDiagnosticSupport": true, "rpcWireFormat": "v1" }`
  and opens documents with `dependencyBuildMode = "never"` while setting `LAKE`
  to a nonexistent path inside private scratch storage.
- **Channel B (`leanprover-community/repl`):** External community package. No
  `v4.37.1` tag exists upstream as of 2027-01-02 (tags jump past `v4.37.0` to
  `v4.38.0-rc1` / `rc2`); tag `v4.37.0` (commit
  `a82fa1a9e4bbfb669e9d2c36dab876dd0aa68b68`) built cleanly against Lean v4.37.1
  in a single run (`6,973 ms`) and was benchmarked in both command mode (`cmd`)
  and file mode (`path` with `allTactics = true`).

## Capability comparison

| Dimension | Channel A: `lean --server` + RPC | Channel B: `leanprover-community/repl` |
| --- | --- | --- |
| Arbitrary-cursor goal query | Supported (`getInteractiveGoals`, `getInteractiveTermGoal`, `$/lean/plainGoal`, `$/lean/plainTermGoal`) at any `(line, character)` | Not supported; `allTactics = true` only dumps pre-recorded tactic nodes and cannot query blank lines or positions after `rfl` |
| Structured goal skeleton | Full structure: case name, grouped hypotheses (`names`, `type`, `val`, `isInstance`, `isType`), `goalPrefix` (`\| `), goal type, and empty-goal vs no-goal distinction | Flat rendered text strings only (`goals` field on tactic entries); no hypothesis grouping, `let` value, `isInstance`, `isType`, or `goalPrefix` fields |
| Term-mode goals | Supported (`getInteractiveTermGoal` returns expected type `Nat` and exact range `(0,33)..(0,34)`) | Not supported (omits the `tactics` field on `term_mode`, returning `{"env":4}`) |
| Goal text fidelity | Flattened `getInteractiveGoals` matches `$/lean/plainGoal` byte-for-byte on all six samples that have a tactic goal, and both return no tactic goal on the remaining four (`term_mode`, `no_goal_blank`, `unicode_astral`, `import_fatal`) | Matches Channel A byte-for-byte on the six samples that contain tactic nodes; unavailable on the other four |
| Normal diagnostics vs `lean --json` | 10/10 match in count and severity, and message text matched across the logged 160-character prefix (`let_and_inst` and `import_fatal` messages were truncated at 160 chars in probe logs); LSP positions are 0-based UTF-16 while `lean --json` is 1-based line / 0-based codepoint | 9/10 match; **fails on `import_fatal`** (see below). Positions use 1-based line / 0-based codepoint |
| Silent `goalsAccomplished` diagnostic | Supported (`isSilent = true`, `leanTags = [2]`) when `silentDiagnosticSupport = true` | Not supported |
| Missing-import fatal handling | Reports `unknown module prefix 'NonExistentKrinoModule99999'` error plus fatal `$/lean/fileProgress` (`kind = 2`) | **Drops the missing-import error** in command mode, file mode, and fresh single-file invocation; only emits ``Unknown identifier `trivial` `` with empty `stderr` |
| Per-unit elaboration progress | Supported via `$/lean/fileProgress` (non-empty processing ranges observed on every edit with `-Dserver.reportDelayMs=0`) | No such command in the measured commit (`a82fa1a9`) |
| Incremental elaboration | Command-level snapshot reuse via `textDocument/didChange`; inserting `section _krino_sep` / `end _krino_sep` isolates edits to body, first token, and leading whitespace without re-elaborating the prior unit (`delta = 0`) | Explicit `env` integer handle reuse; retains historical environments in memory unless the caller restarts the process |
| Request cancellation | `$/cancelRequest` returns JSON-RPC error `-32800`; however, on a blocking `IO.sleep 2000` elaboration the cancelled `waitForDiagnostics` request was answered only after elaboration finished (`2,332 ms`) — cancellation did not interrupt the running elaboration | No such command in the measured commit (`a82fa1a9`; `runCommand` passes `cancelTk? := none`) |
| Process teardown (`cgroup.kill`) | `lean --server` watchdog spawns `lean --worker` in a new session (`setsid`); `HostBackend` with `CgroupPolicy::RequireSystemdUserScope` keeps both in one scope and kills the entire tree (`TeardownScope::ProcessTreeConfirmed`, both PIDs `ESRCH`, `cgroup.procs` removed) | Single process; forced teardown via `cgroup.kill` was not measured (probe closed stdin for normal exit) |
| Blocking `lake setup-file` | Verified against a same-directory `lakefile.lean` positive control: passing `dependencyBuildMode = "never"` alone still invokes `lake` (passing `--no-build --no-cache`) and creates the sentinel; additionally setting `LAKE` to a nonexistent path (or using an `untitled:` URI) prevents `lake` execution (`sentinel_exists = false`) | Requires `lake build repl` beforehand; runtime commands do not invoke `lake` |
| RPC handle lifecycle | `rpcWireFormat = "v1"` (`{"__rpcref":"..."}`), verified `$/lean/rpc/connect`, `keepAlive`, and immediate `$/lean/rpc/release` after flattening | No RPC handles |
| Third-party dependency & version lag | Zero third-party dependencies; always matches the pinned Lean release | External repository and build step; no `v4.37.1` tag exists upstream as of 2027-01-02 (`v4.37.0` source builds against Lean v4.37.1, while newer tags target `v4.38.0-rc*`) |

## Reference latency and memory measurements

All figures below are host reference measurements on `ubuntu-24.04-arm` (3 runs
each, `median (min..max)`, `LEAN_NUM_THREADS=2`). Single-edit benchmarks use
the exact same induction theorem (`add_assoc_ind`) and single-line proof edit:
Channel A times `didChange` + `waitForDiagnostics` + goal query at the edit
position, while Channel B times re-submitting the edited unit with
`allTactics = true` reusing the prior `env` (without a position-addressed
query).

| Metric | Channel A (`lean --server` + RPC) | Channel B (`repl` v4.37.0) |
| --- | --- | --- |
| Cold start to first minimal elaboration | Default `200 ms` debounce: `300 ms (297..301 ms)` (`initialize`: `57 ms (53..58 ms)`); not measured with `-Dserver.reportDelayMs=0` | `146 ms (145..147 ms)` |
| Single edit to goal result (same theorem and edit; scope noted above) | `-Dserver.reportDelayMs=0`: `15 ms (13..16 ms)`<br>Default (`200 ms` debounce): `205 ms (205..205 ms)` | `13 ms (13..13 ms)` (reusing prior `env`) |
| Single-problem `memory.peak` (fresh scope) | `-Dserver.reportDelayMs=0`: `100.6 MiB (94.5..100.8 MiB)`<br>Default debounce: `126.3 MiB (124.3..126.6 MiB)` | `45.9 MiB (44.0..46.0 MiB)` |

Non-comparable multi-sample observations (recorded separately because the
workloads differ in structure and must not be compared head-to-head):

- **Channel A — 10 concurrent open documents in one server (watchdog plus one
  `lean --worker` per document, default `200 ms` debounce):** opening and
  waiting for all 10 corpus documents sequentially took
  `2,410 ms (2,403..2,417 ms)` (roughly `2,000 ms` of which is the default
  `200 ms` debounce across 10 sequential opens). Across all 3 runs, the 3-run
  median goal-query time was `40 ms (39..48 ms)` and the 3-run median
  `memory.peak` was `755.2 MiB (752.0..865.3 MiB)`. Run 1 additionally ran
  secondary-position goal queries and opened an 11th `import Lean` document
  for the cancellation probe before reading `memory.peak`, producing the
  `48 ms` and `865.3 MiB` upper bounds; the two clean 10-document runs
  recorded `39 ms` / `40 ms` and `752.0 MiB` / `755.2 MiB`.
- **Channel B — 20 sequential fresh-import runs in one process without restart:**
  running all 10 samples sequentially in command mode
  (`3,591 ms (3,552..3,629 ms)`) and again in file mode
  (`3,606 ms (3,588..3,640 ms)`) inside one REPL process re-imported on each
  run and retained 20 separate environments
  (`memory.peak` `7.98 GiB (7.98..7.98 GiB)`, raw
  `8,564,916,224..8,567,578,624 B`). The normal single-import pattern that
  reuses one base environment across units was not measured in that sequential
  loop, so that peak reflects retained duplicate imports rather than
  steady-state single-problem memory.

### Key takeaways from the numbers

1. **Interactive edit latency is effectively tied once server debounce is disabled.**
   On the same single-edit benchmark with `-Dserver.reportDelayMs=0`, Channel A
   answers in `15 ms` versus `13 ms` for Channel B.
2. **Single-problem memory overhead on this small core-library problem is ~2.2x (~101 MiB vs ~46 MiB).**
   Channel B uses less memory for a single short-lived environment, while
   Channel A keeps this single active problem near `101 MiB` (and ten
   concurrent open documents near `752–755 MiB` across the two clean runs).
   This single small problem does not establish a general memory upper bound.
3. **Channel B has structural capability gaps that cannot be patched cleanly on the client side.**
   Missing arbitrary-cursor queries, flat-only goal strings, absent term-mode
   goals, missing progress/cancellation commands, dropped `import_fatal`
   errors, and maintaining an external package without patch-aligned tags make
   Channel B unable to satisfy structured goals, per-unit progress, or clean
   fatal-import reporting without maintaining a custom fork of `repl`.

## Device prerequisites and host boundary

- On the Linux host, Channel A requires `CgroupPolicy::RequireSystemdUserScope`
  in `krino-job` because `lean --server` spawns `lean --worker` with
  `setsid := true`, so process-group fallback cannot guarantee worker teardown.
- Because the host channel choice is intended to carry forward onto the casξ
  device, selecting Channel A carries a concrete device-side runtime cost: the
  device environment must support child processes, pipes, and multithreading
  for the language server.
- Interactive elaboration remains outside proof checking: the planned
  `krino-source` interactive session will consume untrusted elaboration output
  behind bounded parsers, will never emit proof-checked verdicts, and will
  leave restricted-mode interactive admission policy to the line-mode front
  end.

## Planned configuration

When implementing the interactive session, adopt **Channel A (`lean --server`
+ RPC)** with `-Dserver.reportDelayMs=0`, `dependencyBuildMode = "never"`,
nonexistent `LAKE` path, `silentDiagnosticSupport = true`,
`rpcWireFormat = "v1"`, immediate `WithRpcRef` flattening plus
`$/lean/rpc/release`, and mandatory `CgroupPolicy::RequireSystemdUserScope`
teardown (relying on session-level hung-request teardown when a blocking
elaboration does not respond to `$/cancelRequest` within its grace window).
