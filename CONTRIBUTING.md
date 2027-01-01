# Contributing

The krino packages live in the Cargo workspace in `crates/`, alongside the
repository-task workspace in `xtask/`. Before proposing a change, enable the
commit message hook once and run these commands from the repository root:

```sh
git config --local core.hooksPath .githooks
git diff --check
git diff --cached --check
```

The first command enables the commit message hook in `.githooks/commit-msg`.
The last two report whitespace errors in unstaged and staged changes. The
required checks, which the next section describes, run in CI on every pull
request to `main`, and that run decides, so there is no need to run them
locally first. When the check fails, its log names the step that failed. If
the log does not show the cause, reproduce the failure locally: the log prints
each `fmt`, `clippy` and `test` command after a `$`, and `cargo xtask check`
runs all the steps in order.

## Building and checking

The Rust toolchain is pinned in `rust-toolchain.toml`, and rustup installs it
on first use. The repository tasks are a Cargo workspace of their own in
`xtask/`, with its own `Cargo.lock`, run as `cargo xtask`. `cargo xtask check`
runs these steps in order and stops at the first one that fails:

1. `deps`: local package names are unique within and across workspaces; every
   external dependency comes from crates.io at an exact version, and the
   packages, their licenses and the third-party data files are those of
   `third-party.toml`; intra-workspace `path` dependencies are allowed only
   inside `crates/` along the acyclic directions in
   [Repository layout](docs/layout.md#allowed-intra-workspace-dependencies) at
   the exact uniform workspace version.
   [Third-party code and data](docs/third-party.md) describes the rules and how
   to add a package;
2. `pins`: `engine/upstream.toml` names the Lean release of
   `toolchain/lean.toml`, the constants in
   `crates/krino-check/src/whitelist.rs` and
   `crates/krino-check/src/checker.rs` are those of `toolchain/lean.toml`,
   and the patches in `engine/patches/` are those of `engine/patches.toml`.
   [Lean version](docs/lean-version.md) and [The port of Lean](docs/engine.md)
   describe the rules;
3. `fmt`, `clippy` with warnings as errors, and `test`, in the `xtask` and
   `crates` workspaces;
4. `docs`: relative links and anchors in the Markdown files;
5. `commits`: the header of every commit message in `<base>..HEAD` keeps to
   the rules of the commit message hook. The base is the commit that the
   environment variable `CHECK_BASE` names; when it is unset, empty or all
   zeros, the base is the merge base of `origin/main` and `HEAD`;
6. `workflows`: `.github/workflows/` holds only regular files, and every
   `.yml` or `.yaml` file there, in any subdirectory, is UTF-8 and one YAML
   document with scalar keys, without anchors, aliases, merge keys, repeated
   keys or characters that YAML parsers read differently. No workflow
   mentions `pull_request_target` in any letter case, not even in a comment
   or through an escape; every job sets its own `permissions`; and in a
   workflow that runs on `pull_request`, no job requests write access and
   nothing outside `on`, neither the workflow `env` nor any job, names
   `secrets` in an expression, an `if` condition or a key, even inside a
   string literal;
7. `lean`: the Lean release of `toolchain/lean.toml` gives the expected exit
   status and output for every file of `corpus/core/`, and every package in
   `crates/` declaring `#[ignore = "requires pinned Lean toolchain"]` passes
   its ignored Lean integration tests when run per package with
   `KRINO_LEAN_TOOLCHAIN_DIR` pointing at the unpacked verified package
   (requiring at least one discovered package and each package's passing
   ignored test count to be at least its declared count, recording both
   per-package `crates_lean_tests_<pkg>` facts and total `crates_lean_tests` in
   the receipt; see [Pinned Lean toolchain tests](#pinned-lean-toolchain-tests)
   below). The step downloads the release package, about 660 MB, to
   `target/lean/`, compares its digest, unpacks it, which takes about 4 GB, and
   compares the digests of the programs that `toolchain/lean.toml` lists. The
   package runs on 64-bit Arm Linux only, so on another computer this last step
   fails after the others have passed.

The tests need `sha256sum` and a `tar` that can write and read zstd archives.

Of the files in the repository, the `deps`, `pins`, `docs`, `workflows` and
`lean` steps read only those that Git tracks, so other files do not change the
result; add a new file to the index with `git add` before running the check. The
`lean` step also reads the release package in `target/lean/`. The `deps` step
also asks `cargo metadata` for the licenses, the build scripts and the
procedural macros of the packages, for which Cargo downloads those that are
missing.

`cargo xtask check --receipt <path>` also writes a JSON receipt of the run to
`<path>`, whether the check passes or fails. It records, in this order, the
receipt format version, the command (`cargo xtask check`), the commit checked
out when the run started, whether the working tree was clean before and after
the run, the result, each step with its name, status, duration in
milliseconds, the reason it failed if it did, and the values it observed, the
first line of `rustc --version`, the runner image (`ImageOS`, `ImageVersion`,
read from `/etc/environment` when the process environment lacks them) and the
GitHub Actions run (`GITHUB_RUN_ID`, `GITHUB_RUN_ATTEMPT`,
`GITHUB_EVENT_NAME`, `GITHUB_REF`, `GITHUB_SHA`). A value that cannot be
read, or an environment variable that is not set or is empty, is `null`. The
receipt is the pretty form of `serde_json`, with two-space indentation, and
ends in a newline.

CI runs the check as the job `cargo xtask check` of
`.github/workflows/check.yml` on a GitHub-hosted `ubuntu-24.04-arm` runner,
for the head commit of every pull request to `main` and for every push to
`main`. It sets `CHECK_BASE` to the base commit of the pull request or to the
commit before the push, installs the toolchain of `rust-toolchain.toml` with
rustup, and uploads the receipt as the artifact
`check-receipt-<commit>-<attempt>`.

The runner keeps the Lean release package in the cache of GitHub Actions. A new
commit of a pull request stops the run of the commit before it.

Two more workflows are not required for a merge. They run when the Lean
release or one of the modules of `xtask` that do their work changes, once a
month, and by hand; `engine` also runs for a change to the patches. The `paths`
of each workflow list the files.

- `lean-tests` runs `cargo xtask upstream-tests <report>`: the elaboration
  tests of Lean itself, with the release package. A test that fails must be in
  `corpus/upstream-failures.toml`, with the reason. The command also fails when
  the last day of use in `toolchain/lean.toml` has passed.
- `engine` runs `cargo xtask engine-build <report>`: it builds Lean from source
  with the patches of the port and compares the core library with the release
  package. [The port of Lean](docs/engine.md#comparing-the-core-library)
  describes it.

Do not rely on the monthly runs without a look at them. GitHub may drop a
scheduled run under load, and it disables the schedules of a public repository
after 60 days without activity. It sends the notification of a scheduled run
only to the person who last changed the schedule or enabled it again, and a
failed run does not stop a merge. The page of each workflow shows its last run
and enables a disabled schedule again.

To add a file to `corpus/core/`, add its entry to `corpus/core/corpus.toml` and
an `.out` file with the output you expect. When the output differs, the step
prints what Lean wrote; read it before you copy it.

## Commit messages

Commit messages use English Conventional Commits with a header of at most 72
characters, for example `docs(scope): describe the check record`. The accepted
types are `feat`, `fix`, `docs`, `style`, `refactor`, `perf`, `test`, `build`,
`ci`, `chore` and `revert`. Headers that start with `Merge `, `Revert `,
`fixup! ` or `squash! ` are accepted as they are. The `commits` step of the
check applies the same rules to the commits of a branch. Do not bypass the
hook or change global Git configuration.

## Documentation

Documentation and code comments are English and written for a person who uses
or builds on krino. A document states what a feature does, how to use it, its
limits, and commands that actually run. Nothing is described as working before
it does.

Mathematics in Markdown is written in LaTeX. Inline formulas are written as
`$...$` on one line, without a backslash followed by ASCII punctuation and
without any of `* | < > & ~`; display formulas go in a fenced block with the
info string `math`, never inside a list item, and `$$` is not used. Input
syntax, commands, program input and output, code items, identifiers, file
paths and option values keep code formatting.

[Repository layout](docs/layout.md) names the directories and what each one
holds. [Scope](docs/scope.md) describes the complete target scope of krino,
one row per capability, with its status. When a capability is implemented, it
gets one feature document at `docs/features/<area>/<feature>.md` that
describes its interface, examples, limitations and tests, and the same change
links that document from its row in the scope and updates the row's status.

Plans and their records belong to the project's coordination records, kept
outside this repository: milestone and task numbers, proposal and decision
numbers, capability and interface codes, stage codes, agent narratives, review
histories and evidence ledgers. No document or code comment here uses them. A
document states the technical content:

- an item that does not exist yet is named by the module or file that will hold
  it and marked planned;
- a limit that waits for other work states the condition that lifts it;
- a decision is stated as the rule it made and where the rule applies.

## Tests

Tests and fixtures stay in this repository, next to the code they test. Raw
output belongs under the ignored `artifacts/` or `target/`.

Test elaboration, proof checking, compiling and running as separate
capabilities, each with its own supported range and results. Test that correct
proofs are accepted and wrong or corrupted ones rejected, that unfinished
items, axioms and assumptions are shown, that a successful compile or a
program that returns true never yields a passed proof, and that goals,
diagnostics and results of an older source version are never shown against
newer input. Test errors, cancellation and resource limits beside the
successful paths. Precompiling on a host computer or checking elsewhere does
not replace tests of the local chain on the device, and the joint tests that
run Lean and Lake on krepi belong to krepi.

Tests produce observations; they do not admit a release. The release decision
is recorded separately in the coordination records. Creating a tag or
publishing is a separate authorized action.

### Pinned Lean toolchain tests

Tests in `crates/` that invoke the pinned Lean release follow these rules so
the `lean` step of `cargo xtask check` discovers and runs them reliably:

- Mark each such test with `#[ignore = "requires pinned Lean toolchain"]`,
  written verbatim on its own line, and read the unpacked package directory
  from `KRINO_LEAN_TOOLCHAIN_DIR`.
- The test must fail (never return early) when `KRINO_LEAN_TOOLCHAIN_DIR` is
  unset, empty, or does not contain the expected programs.
- No tracked `.rs` file in `crates/` may carry any other `#[ignore]` attribute
  or a misspelled reason: the `lean` step runs all ignored tests in each
  discovered package and rejects any unrecognized `#[ignore]` attribute.
- Each package declaring such a test must have a library target, because the
  `lean` step runs
  `cargo test --manifest-path crates/Cargo.toml -p <pkg> --locked --lib --bins --tests -- --ignored`;
  doctests, examples, and benches are not run by this step.

## License

krino is released under the [MIT License](LICENSE). The copyright holders are
the casξ Authors, listed in [AUTHORS](AUTHORS). Contributions are accepted
under the same license.
