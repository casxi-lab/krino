# Scope

This page describes the complete target scope of krino: what it will provide,
which other parts of casξ it builds on, and the status of each capability.
The `crates/` workspace now holds `krino-job` (the job state machine, host
runner, checking coordinator, parallel quota decorator, and interactive
elaboration session controller), `krino-check` (the export first-line header
whitelist, streaming format 3.1.0 body and closure validation, single-pass
retained export loading, canonical
JCS/SHA-256 `krino.seal/0` sealing, safe private handoff opening and
reverification, `.olean` path/magic rejection, pure-byte statement-side
source rewriting and verification, proof-side axiom/`sorryAx`/`_native`/legacy-native
and `krino.canon/0` standard-axiom digest analysis, statement-side comparison
and bounded safe proposition rendering, and dual-checker pins, exit-code
classification, synthesis, and binary staging), `krino-check-runner` (serial
host dual-checker and single-checker orchestration over `CheckedHandoff` and
`krino-job`), `krino-export` (bounded proof-side and
independent statement-side export orchestration over `krino-job`),
`krino-build` (host native Lean compilation, canonical JCS build manifests,
pure-Rust SHA-256 hashing, stage-attributed compile diagnostics, managed host
native and interpreted execution, panic policies, compile/run/check
isolation, and restricted-mode entry inventory, admission guards, and auxiliary
pre-elaboration syntax check), and `krino-source` (LF-only source text
ingestion, unified UTF-8 byte-range position conversion across LSP UTF-16,
Lean `--json` codepoint, and virtual-module segment coordinates, fixed-seed
property tests, strict-subset `problem.toml` problem directories with safe
option whitelisting, deterministic virtual-module assembly with synthetic-byte
diagnostic attribution, bounded JSON/LSP framing, long-lived interactive
`lean --server` sessions over `krino-job`, Layer-2 version filtering, per-unit
elaboration progress with recursive `documentSymbol` boundary verification, and
content-addressed problem staleness), so
`Host checking bench` has the status `partial`; every device capability remains
`planned`.

| Status | Meaning |
| --- | --- |
| `planned` | Described on this page; nothing is implemented |
| `partial` | Part of the capability works and is tested; its feature document states which part |
| `implemented` | The capability works and is tested as its feature document describes |

When a capability is implemented, the same change gives its row the new status
and a link to its feature document under `docs/features/`.

## Responsibilities

krino owns the formal workbench of casξ. It connects formal source editing,
proof goals and diagnostics, elaboration, the checking of proof objects, and
the compiling and running of programs to the proof system, each as a separate
step, and it keeps a record of what each result rests on. Its implementation
and tests belong in this repository.

The proof system is Lean, with Lake as its build tool. Their port to krepi
belongs in this repository too: the Lean runtime, the Lean and Lake programs,
the changes the port makes to their source, the recipes that build them and
their component tests. krino uses the release that
[Lean version](lean-version.md) names; the library set is an open question
below. Other proof systems are outside the scope of krino.

The casξ device is built on the Raspberry Pi Compute Module 5 with carrier
boards designed for it. The development boards are the Raspberry Pi 5 and the
Compute Module 5 on its IO board.

The specifications and proofs of the casξ kernel are not part of krino. The
kernel's requirements, contracts, specifications, proofs and proof tooling
stay in krepi. krino and the kernel proofs are accepted separately: a proof
checked in krino never stands in for the proofs about the kernel's source
code, its concurrency or its machine level, and those proofs never stand in
for running and checking proofs locally in krino.

Other parts of casξ will provide what krino builds on:

- **krepi**, the operating system, will provide the platform that Lean and
  Lake need on the device: the platform adaptation layer, the standard
  libraries, a shell and a native C and C++ toolchain, dynamic linking and
  plugins, networking with TLS, and the recipes for the system image. It
  will also provide the job service (budgets, cancellation and isolated
  workers), the document service (versioned shared values in a problem's
  scope, and the check of the pre-bound checker endpoint and digests before a
  check conclusion is accepted), the application platform that krino runs on,
  and the isolation of the compile, run and check processes. The joint tests
  that run Lean and Lake on the device belong to krepi. The proof checker's
  internal workings are not part of krepi.
- **kosmo**, the desktop environment and GUI framework, will provide the
  framework that the interface of krino is built on, with the code editor, the
  views that show proof goals and diagnostics, the terminal view and the stop
  control. krino provides the document regions that use these views. Keyboard
  focus and the dispatch of commands belong to kosmo, which delivers the check
  proof command to the focused region.
- **kalyx**, the computer algebra library, will compute mathematics. Its
  target scope includes certificates that an independent checker re-verifies
  and that can be exported to formal tools; whether krino uses them is an open
  question below. A computer algebra simplification is never a proof.

## Target scope by capability

| Capability | What krino will provide | Builds on | Status |
| --- | --- | --- | --- |
| Formal source in documents | Formal source kept as the source content of a proof unit in a document and saved and restored with the document and its references; within a problem, the proof environment keeps its own logical context; proof objects shared with other regions are versioned values, never runtime pointers | kosmo code editor, krepi document service | `planned` |
| Goals and diagnostics | Goal states and diagnostics from elaboration, returned as typed results for the source version they were computed from. Each text diagnostic carries the source file or unit, the source version and a half-open range of UTF-8 bytes; a diagnostic of an older version is never shown on newer input | kosmo proof-goal and diagnostic views, krepi job service | `planned` |
| Elaboration | Parsing, elaboration and tactic execution on the device, from the source and its fixed dependencies, producing diagnostics, goal states and elaborated objects. Elaboration is reported as its own result; finishing it is not an independent proof check | Lean and Lake port, krepi platform for Lean and Lake, krepi job service | `planned` |
| Proof checking | Checking of proof terms against a declared logic, context and library versions by a separate, restricted checking process that reads sealed proof objects and a fixed logical environment. Correct proofs are accepted and wrong or corrupted ones rejected; unfinished items, axioms and assumptions are shown explicitly; the result is bound to the source, dependency and checker versions | Lean and Lake port, krepi isolated workers and document service | `planned` |
| Check records | Each check result records the checker, the logic and its version, an environment digest, the proposition, its dependencies, the axioms and assumptions, any unfinished (admitted) items, the library versions and the resources used. "Proof passed" is shown only when an explicit acceptance policy is met, and the formal check status is shown apart from any typeset proof text | krepi document service | `planned` |
| Compiling | Compiling elaborated programs on the device from a fixed snapshot of source and dependencies into identifiable artifacts in a declared format that can be loaded again; syntax, type and dependency errors point to their location. The artifact format is an open question below, and the feature document states it with its semantics; running a program by arbitrary interpretation is not called compiling. On a route through generated C, the C file is an intermediate artifact, and the local C compile and link complete the step | Lean and Lake port, krepi native C and C++ toolchain, krepi job service | `planned` |
| Running | Loading and running declared artifacts with their input; output, exit reason, exceptions, stopping and budget are reported, and each artifact is tied to its source and toolchain versions. Proof terms and ordinary executables are labeled separately; a program that runs, or returns true, never counts as a proof. A restricted usage mode can turn off program execution; krepi enforces such a restriction at every service entry, including this one | Lean and Lake port, krepi job service, krepi policy and session services | `planned` |
| Lean and Lake projects | Working on Lake projects in the workbench: their builds, runs and checks run as proof jobs, and their diagnostics, output and check records are reported like those of any other proof job. The build runs natively on the device from fixed source and dependencies, with the C compiling and linking it needs; downloaded prebuilt results never replace it, dependency sources are checked against locked digests, and plugins are isolated by process permissions. The on-device build, run, check and reproducible offline rebuild of Lake projects, with library imports, external git dependencies, external C libraries, shared-library targets, dynamic plugins, Lake scripts that call subprocesses and shell tools, and network and TLS errors, are part of krepi's joint tests | Lean and Lake port, krepi shell, native C and C++ toolchain, dynamic linking and plugins, networking and TLS | `planned` |
| Proof jobs in documents | Proof jobs started from a document, for example with the check proof command delivered to the focused region; a check is a service request, not a system call of its own. Each job carries its document scope, source, environment and settings versions and a resource budget. Output is bounded; stop first requests cancellation and ends the isolated worker when the job exceeds its limit; cancelled, failed or stale jobs publish no further updates; each job publishes exactly one final state, and the document keeps the source and reports that state | krepi job service and document service, kosmo command dispatch and stop control | `planned` |
| Parallel jobs | Proof jobs running on their own cores at the same time as computer algebra, plotting and Python jobs, within the budget of their parent scope. Independent compilation units are one kind of work that can be split; krino states which work it splits and tests that the split results are correct | krepi parallel jobs | `planned` |
| Host checking bench | The steps of a proof job on an AArch64 Linux host, without the casξ device: elaborating, checking, recording, compiling, running and stopping, used through a line-mode front end. A host run does not test isolation, device memory or power loss, and it never shows "Proof passed". It is for development and does not replace the chain on the device. Every other row describes the device, so its status does not change when the capability works on a host | Lean and Lake on Linux | `partial` ([Job model](features/jobs/job-model.md), [Source positions](features/source/positions.md), [Elaboration channel comparison](features/source/channel-comparison.md), [Problem format and assembly](features/source/problem-format.md), [Interactive elaboration sessions](features/source/problem-session.md), [Version filtering, progress, and staleness](features/source/version-progress-staleness.md), [Export and sealing](features/checking/export-sealing.md), [Dual proof checkers](features/checking/dual-checkers.md), [Proof analysis and statement comparison](features/checking/analysis-comparison.md), [Host native compilation](features/build/host-compile.md), [Host program execution](features/build/host-run.md), [Artifact semantics](features/build/artifact-semantics.md), [Restricted mode](features/build/restricted-mode.md)) |

## Rules every proof job follows

Elaboration, proof checking, compiling and running are separate capabilities.
Each records its own supported range and test results, and success means
something different for each:

| Capability | Input and output | What success means |
| --- | --- | --- |
| Elaboration and tactic execution | Source, dependencies, diagnostics, goal states, elaborated objects | The front end has finished; this is not an independent proof check |
| Proof checking | Proof terms, the proposition, the logical environment and library versions | The designated checker accepts, with the allowed axioms and assumptions and any unfinished items recorded |
| Compiling | Elaborated programs, a target configuration, compiled artifacts | An executable or interpretable artifact for that target exists |
| Running | Artifacts, input, output, exit reason | The run finished; returning true or a successful computer algebra simplification does not establish a proposition |

- Compiling, running and checking happen in separate worker processes, each
  authorized for its own step. Compiling reads a fixed snapshot of source and
  dependencies, read-only, with a private scratch area; the sub-compilers,
  linkers and build scripts it starts inherit the same budget with fewer
  permissions, and it has no way to approve a proof. Running executes only
  permitted artifacts and returns their results; it cannot submit proof
  conclusions or commit to the document. Checking reads sealed proof objects,
  the logical environment and dependencies.
- The checker need not come from a different project than the compiler, but
  it runs as a separate restricted process with an authenticated result
  endpoint.
- The checking process never directly loads user-supplied native plugins,
  build scripts or arbitrary executables, and it never holds the right to make
  memory executable. Where Lean uses native evaluation or extensions in a
  check, that code and its extra assumptions belong to the declared logical
  trusted base and are checked separately.
- Only an authenticated checker session submits a check conclusion. The
  conclusion is bound to the proposition, the source, environment and artifact
  digests, the checker and logic versions, and the axioms and unfinished
  items. The document service checks the pre-bound checker endpoint and the
  digests and never accepts a result that a process marks as verified by
  itself. The authenticated identity shows only where a result came from, not
  that its logic is sound. A modified file is bound and checked again.
- "Proof passed" appears only when an explicit acceptance policy is met. A
  successful compile, a program that returns true, a computer algebra
  simplification, the absence of tactic errors, a typeset proof template or a
  GUI display never counts as a passed proof, and "program ran" and
  "proposition verified" never share a status. A geometric observation, or a
  reference answer or score in a learning activity, is not a formal proof
  either.
- The checker's kernel is part of the logical trusted base. It is a different
  thing from the kernel of the casξ operating system.
- Where Lean merges several stages, the actual dependencies and trusted base
  are recorded; three interface names do not make three isolated domains.
- The whole chain runs on the device. Precompiling on a host computer,
  downloading prebuilt results, syntax coloring alone, a checker without the
  front end and compiler, or computing on another computer and sending the
  answer back never replaces it. A required capability that does not work yet
  stays marked as incomplete. A small checker that runs, or a matching CPU
  architecture, is no evidence of full Lean support. A build assisted by a
  host computer may be used during development, and remote computation is at
  most a later option; neither replaces the local chain.
- A restricted usage mode can turn off program execution. krepi enforces such
  a restriction at every service entry, including the one that runs compiled
  artifacts; hiding a command in the interface is not a restriction.
- Diagnostics and results are shown only against the source version they were
  computed from. Proof objects and results are versioned: caches or
  attachments tagged with the proof system and input versions, never
  serialized runtime memory or shared pointers. Jobs bind dependency versions
  and content digests, so a library change makes older results stale.
- Proof jobs never block the GUI and never drive the display directly; they
  return typed results that kosmo's views show. A program that needs its own
  graphics gets a restricted canvas whose size, command count, buffer size and
  lifetime the service controls. Output, progress and messages are bounded,
  and the stop control stays usable. Memory budgets are set from measurements
  on real samples; the proof compiler never gets the board's whole nominal
  memory.
- Dependencies that Lake fetches are workspace code: their sources are checked
  against locked digests, and they run under the platform's rule for
  executable code.

## Whole-machine flows

casξ as a whole is accepted against four flows. One of them involves krino.

| Flow | Steps | krino's part | Status |
| --- | --- | --- | --- |
| Programming and proof | Run Python or a proof job in a document; read versioned diagnostics; stop the job when it exceeds its limit; the GUI stays editable; the source content and an explicit result state are saved | The proof job: elaboration, checking, compiling or running in an isolated worker, goals and diagnostics for the matching source version, and the final state of the job with its check record. Python runs in its own runtime; the code editor, terminal view and stop control are kosmo's, and cancellation and limits are enforced by krepi's job service | `planned` |

## Open questions

- **Library set.** It has not been chosen. The Lean version has, together with
  the Lake that belongs to it; see [Lean version](lean-version.md).
- **Artifact format and trusted base.** The format of compiled artifacts, and
  whether they go through generated C, has not been decided; the feature
  document on compiling will state it. What a proof check rests on with the
  chosen Lean version is recorded in
  [Lean version](lean-version.md#what-a-check-rests-on).
- **Certificates from kalyx.** kalyx's target scope includes certificates that
  an independent checker re-verifies and that can be exported to formal
  tools. Whether krino uses such certificates, and what krino and kalyx would
  exchange, is not recorded.
- **Screen and keyboard.** The device comes in two forms, a landscape handheld
  and a clamshell. The casξ hardware project, kyto, chooses the screen and the
  keyboard of each form, and not all of them have been chosen. krino does not
  depend on a key count or a screen size.
- **Response times and budgets.** No numeric targets for start-up,
  cancellation or response time have been set; they are set after
  measurements on a prototype. Memory budgets, including the share of the
  proof compiler, are set from measurements on real samples.
- **TI-Nspire compatibility.** The capabilities of casξ draw on the TI-Nspire
  CX II CAS handheld as a reference, but the formal workbench is not a
  TI-Nspire feature, and the proof template of its Notes is
  statement-and-reason typesetting, not a machine-checked proof. Reading or
  writing its `.tns` documents is an open compatibility question and is not a
  planned feature.
