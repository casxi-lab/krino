# Repository layout

This page names the directories of this repository, what each one holds, and
the Rust packages that krino will consist of. A directory or a package marked
planned does not exist yet: it appears with the first change that puts
something into it, and that change updates this page.

## Directories

| Path | Holds | Status |
| --- | --- | --- |
| `docs/` | The documentation, with one feature document per implemented capability in `docs/features/` | present |
| `xtask/` | The repository checks, a Cargo workspace of its own that is not part of krino | present |
| `.cargo/` | The alias that makes `cargo xtask` run the checks | present |
| `.githooks/` | The commit message hook | present |
| `.github/` | The CI workflows and the krino logo | present |
| `third-party.toml` | The register of third-party code and data; [Third-party code and data](third-party.md) describes it | present |
| `crates/` | The Rust packages of krino, one Cargo workspace | present |
| `crates/test-vectors/` | Shared checked-in test vectors for cross-crate validation | present |
| `engine/` | The port of Lean and Lake: which upstream commit it starts from, the patches to it, and the recipes that build it. It is not a Cargo workspace, because Lean is built with CMake. [The port of Lean](engine.md) describes it | present; patches and recipes planned |
| `toolchain/` | Which Lean release krino uses, with the digests of the release package and of the programs in it. [Lean version](lean-version.md) describes it | present |
| `corpus/` | The Lean sources that the checks run, with the results they must give: `corpus/core/` for files that use the core library only, and `corpus/build/` for frozen native-compilation samples. `corpus/upstream-failures.toml` lists the tests of Lean itself that fail for a known reason | present |
| `data/` | Third-party data files, one directory for each source | planned |

Build output and downloaded files belong under `target/` or `artifacts/`,
which Git ignores.

## Packages

The names are working names; a package may get another one when it is added.

| Package | Role | Status |
| --- | --- | --- |
| `krino-check` | Reads exported proofs, compares statements, lists axioms and unfinished items, applies the acceptance policy and writes the check record | present; export first-line header whitelist, streaming format 3.1.0 body and closure validation, canonical JCS/SHA-256 `krino.seal/0` sealing, safe private handoff opening and reverification, `.olean` path/magic rejection, pure-byte statement-side source rewriting and verification, single-pass retained export loading, proof-side axiom/`sorryAx`/`_native`/legacy-native and `krino.canon/0` standard-axiom digest analysis, statement-side comparison and minimal safe proposition rendering, and compiled proof-checker pins, exit-code classification, exhaustive 5x4 synthesis, and no-follow binary verification and staging implemented; acceptance policy planned |
| `krino-check-runner` | Runs the pinned proof checkers serially over sealed handoffs through `krino-job` and delegates verdict synthesis to `krino-check` | present; `krino-check-worker` subprocess binary, outside-cgroup private staging with pre-exec second digest check, bounded EOF stream draining, atomic JSON result protocol, serial composite-parent orchestration with post-check reverification and commit-gate check, named host budgets, single-checker API, and pinned-toolchain frozen-sample end-to-end CI suite implemented |
| `krino-job` | Runs elaboration, compiling, running and checking as jobs with budgets, cancellation and one final state | present; pure state machine, backend-independent ports, role/execution-right model, bounded output/diagnostics/control-channel pipeline with raw-byte line-prefix counting, Linux host process runner with bounded initial stdin, signal and no-core-dump `RLIMIT_CORE` handling, `HostMonotonicClock`, sideband structured reporting, per-job scratch management, three-worker checking coordinator, parallel live-job quota decorator, and interactive elaboration session controller implemented |
| `krino-export` | Runs the pinned Lean exporter and hands bounded exports to `krino-check` | present; bounded `Compile(ExecRight::None)` host orchestration via `krino-job`, embedded `lean/extract_proof_spans.lean` helper, independent statement-side compilation and export, and dual proof/statement `krino.seal/0` sealing implemented |
| `krino-source` | Holds versions of the source, with the goals and diagnostics that belong to each version | present; LF-only source ingestion with CRLF normalization provenance and standalone-CR rejection, unified UTF-8 byte-range position types, single-source LSP UTF-16, Lean `--json` codepoint, and virtual-module segment converter, strict and lenient modes, fixed-seed property tests, pinned-toolchain multi-byte diagnostic mapping, `problem.toml` problem directories, deterministic virtual-module assembly with diagnostic attribution, bounded zero-dependency JSON/LSP framing, managed interactive `lean --server` sessions (`krino-source-worker`), Layer-2 version filtering, per-unit elaboration progress with recursive `documentSymbol` boundary verification, and content-addressed problem staleness implemented; goal snapshots planned |
| `krino-build` | Compiles and runs programs written in Lean | present; host native Lean compilation, canonical JCS build manifests, pure-Rust SHA-256 hashing, stage-attributed compile diagnostics, managed host native and interpreted (`Lean.runMain` and `lean --run` fallback) execution, panic policies and full-stream panic counting, mutually exclusive exit classification, compile/run/check type and label isolation, and restricted-mode entry inventory, admission guards, and auxiliary pre-elaboration syntax check implemented |
| `krino-lake` | Opens and builds Lake projects from fixed sources | planned |
| `krino-cli` | The line-mode front end | planned |
| `krino-view` | The types that carry goals, diagnostics and results to the views of kosmo | planned |
| `krino-region` | The proof region inside a document | planned |
| `krino-app` | The workbench application | planned |

What a passed proof means rests on `krino-check`, so it keeps
`#![forbid(unsafe_code)]` and takes the fewest packages from others: it
implements strict JSON parsing, canonical JCS, and SHA-256 internally and
reuses only the pinned `libc` constants on Unix for safe file-open flags.

## Allowed intra-workspace dependencies

The `deps` step of `cargo xtask check` reads the table below directly to govern
intra-workspace `path` dependencies inside `crates/`. Every `path` dependency
in `crates/` must follow an edge listed here, target a tracked member package
in `crates/`, and pin the exact uniform workspace version. The graph must stay
acyclic.

| Package | Allowed path dependencies |
| --- | --- |
| `krino-check` | none |
| `krino-job` | none |
| `krino-check-runner` | `krino-check`, `krino-job` |
| `krino-export` | `krino-check`, `krino-job` |
| `krino-build` | `krino-job` |
| `krino-source` | `krino-job` |

## What stays outside

The source of Lean, its release packages and Mathlib are not in this
repository, neither as files nor as a submodule. `engine/` names the commit of
the Lean source, and `toolchain/` the release package with its digest; whoever
needs them downloads them and compares. The `deps` step of `cargo xtask check`
refuses a submodule.
