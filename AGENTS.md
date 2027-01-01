# Repository instructions

- krino is the formal workbench application. The requirements, contracts,
  specifications, proofs and proof tooling of the casξ kernel belong to krepi;
  never put them here, and never present a proof checked in krino as a proof
  about the kernel. The port of Lean and Lake belongs here: the Lean runtime,
  the Lean and Lake programs, the changes the port makes to their source, the
  recipes that build them and their component tests. The platform that Lean
  and Lake need on the device, such as the platform adaptation layer, the
  standard libraries and sysroot, the native C and C++ toolchain and the
  recipes for the system image, belongs to krepi, and computer algebra belongs
  to kalyx.
- Treat elaboration, proof checking, compiling and running as four separate
  capabilities, each with its own supported range and test results. Finishing
  elaboration is not an independent proof check.
- Run compiling, running and checking as separately authorized isolated
  worker processes. The compiler reads source and dependencies read-only with
  a private scratch area and has no channel to approve proofs; the
  sub-compilers, linkers and build scripts it starts inherit the same budget
  with fewer permissions. A run cannot submit proof conclusions or commit to
  documents. The checker reads sealed proof objects and a fixed logical
  environment, never directly loads user-supplied native plugins, build
  scripts or arbitrary executables, and holds no right to make memory
  executable. The proof system is Lean. If Lean merges stages, record its
  actual dependencies and trusted base; do not name three isolated domains
  that do not exist.
- Only an authenticated checker session submits a check conclusion, bound to
  the proposition, the source, environment and artifact digests, the checker
  and logic versions, the axioms and the unfinished items. Nothing marks
  itself verified, and a modified file is bound and checked again. Show "Proof
  passed" only under an explicit acceptance policy: a successful compile, a
  program that returns true, a computer algebra simplification, the absence
  of tactic errors or a GUI display never counts as a passed proof, and
  "program ran" and "proposition verified" never share a status.
- Show a goal, diagnostic or result only against the source version it was
  computed from. Text diagnostics carry the source file or unit, the source
  version and a half-open range of UTF-8 bytes; cancelled, failed or stale
  jobs publish no further updates, and each job publishes exactly one final
  state. Proof objects and results are versioned representations bound to
  dependency versions and content digests, never runtime pointers or
  serialized memory; a library change makes old results stale.
- Keep the whole chain local on the device. Host precompilation, downloaded
  prebuilt results, syntax coloring alone, a checker-only build, an SDK or
  mock, or remote computation never replaces it, and a required capability
  that does not work yet stays marked as incomplete. A build assisted by a
  host computer may be used during development. State the semantics of
  compiled artifacts; on a route through generated C, the local C compile,
  link and run are part of the chain.
- Keep the GUI usable while proof jobs run. Output is bounded; stop first
  requests cancellation, and the isolated worker is ended when it exceeds its
  limit; the document keeps the source and reports the final state. Proof
  jobs never drive the display directly: they return goals, diagnostics and
  results as typed results that kosmo's views show. A program that needs its
  own graphics gets a restricted canvas whose size, command count, buffer size
  and lifetime the service controls. Do not hardcode memory budgets or give
  the proof compiler the board's whole nominal memory; budgets come from
  measurements.
- Dependencies that Lake fetches are workspace code: check their sources
  against locked digests, and run them only under the platform's rule for
  executable code.
- Write all documentation and code comments in English, from the point of
  view of a person who uses or builds on krino: what a feature does, how to
  use it, its limits, and commands that actually run. Write mathematics in
  LaTeX as `CONTRIBUTING.md` describes. `docs/scope.md` holds the target scope
  and the status of each capability; mark anything that does not exist as
  planned.
- Keep milestone, task, proposal and decision numbers, capability and interface
  codes, stage codes, agent narratives, review histories and evidence ledgers
  in the project's coordination records outside this repository. Documents and
  comments here state the technical content: the rule, the condition that
  lifts a limit, or the module that will hold a planned item.
- Take external Rust packages only from crates.io, at an exact version and
  with an entry in `third-party.toml`; `docs/third-party.md` has the rules,
  also for other libraries and for data files. Intra-workspace `path`
  dependencies are allowed only within `crates/` along the directions in
  `docs/layout.md` at the exact uniform workspace version. Do not add a Git
  dependency, an outside-repository or cross-workspace path dependency, a path
  dependency in `xtask/`, a submodule, the source of Lean or a Lean release
  package. `docs/layout.md` names the directories; a directory appears with the
  first change that needs it.
- krino follows the patch releases of Lean. Do not move to another minor
  version, replace one of the two checkers or accept another export format
  without a decision of the maintainers; `docs/lean-version.md` has the rules.
  A patch in `engine/patches/` never changes the format of the compiled files,
  and one to the core library needs a decision first; `docs/engine.md` has the
  rules.
- Keep implementation, tests and fixtures in this repository, with tests and
  fixtures next to the code they test. Generated output belongs under the
  ignored `artifacts/` or `target/`.
- Use English Conventional Commit subjects of at most 72 characters and the
  local `.githooks/commit-msg` hook. Preserve history. Do not create remotes,
  tags or releases without authorization.
- The krino packages live in the Cargo workspace in `crates/` (including
  `krino-check`, `krino-job`, `krino-export`, and `krino-build`), alongside the
  repository-task workspace in `xtask/`. CI runs `cargo xtask check` on every pull request to `main` and
  every push to `main`, covering both workspaces, and its result decides: do
  not run it locally first. When it fails, fix the change from the log, and
  reproduce the failing step locally only when the log does not show the cause.
  Before committing, run `git diff --check` and `git diff --cached --check` and
  review the staged diff.
