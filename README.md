<picture>
  <source media="(prefers-color-scheme: dark)" srcset=".github/assets/logo-dark.svg">
  <img alt="krino" src=".github/assets/logo.svg" height="64">
</picture>

# krino

krino is the formal workbench of casξ, a portable workstation for mathematics,
science and programming. The device is built on the Raspberry Pi Compute
Module 5 with carrier boards designed for it; the development boards are the
Raspberry Pi 5 and the Compute Module 5 on its IO board. On the device krino
will let you edit Lean source, see proof goals and diagnostics, check proofs,
and compile and run programs, each as a separate step, and it will record
what each result rests on. The name comes from the Greek κρίνω, to judge.

krino is the workbench for the proofs and programs you write. The
specifications and proofs of the casξ kernel are not part of it: they stay in
krepi, the casξ operating system, and krino neither holds them nor stands in
for them. The proof system is Lean, with Lake as its build tool, and their
port to krepi, including the Lean runtime, will live in this repository. krino
uses the release that [Lean version](docs/lean-version.md) names; the library
set has not been chosen yet. Other proof systems are outside the scope of
krino. Computer algebra belongs to kalyx.

## What it will let you do

- Write formal source in a document. The source of a proof unit is saved and
  reopened with the document, and the proof environment of a problem keeps
  its own logical context.
- See proof goals and diagnostics for what you wrote. Each one belongs to the
  source version it was computed from, so a diagnostic of an older version is
  never shown on newer input.
- Elaborate and check proofs on the device. Elaboration and checking are
  separate steps. The checker accepts correct proofs and rejects wrong or
  corrupted ones, and unfinished items, axioms and assumptions are shown
  explicitly. "Proof passed" appears only when an explicit acceptance policy
  is met.
- See what a result rests on. Every check records the checker, the logic and
  its version, an environment digest, the proposition, its dependencies, the
  axioms and assumptions, unfinished items, the library versions and the
  resources used. When a library changes, older results are marked stale.
- Compile programs written in the formal language, run them on the device and
  see their output, exit reason and errors. A program that runs, or returns
  true, is never counted as a proof.
- Work on Lean and Lake projects in the workbench. A Lake project builds on
  the device from fixed sources and dependencies, including the C compiling
  and linking it needs, and rebuilds offline once its dependencies are
  present.
- Do it all on the device. Compiling, running and checking happen on casξ
  itself; precompiling on another computer, downloading prebuilt results or
  checking remotely does not take their place.
- Keep working while a proof job runs. Output is bounded, the stop control
  stays reachable, and the document keeps your source and the final state of
  the job.

[Scope](docs/scope.md) describes each of these in detail, with what krino
relies on from the other parts of casξ.

## Status

krino is under early development. The repository holds documentation, the krino
logo, a commit hook, the repository checks in `xtask/`, and six packages in
`crates/`: `krino-job`, which runs jobs on a Linux host for development;
`krino-source`, which provides LF-only source text ingestion, unified UTF-8
byte-range position conversion across LSP UTF-16, Lean `--json` codepoint, and
virtual-module segment coordinates with fixed-seed property tests, `problem.toml`
problem directories, deterministic virtual-module assembly with diagnostic
attribution, bounded zero-dependency JSON/LSP framing, and managed interactive
`lean --server` sessions (`krino-source-worker`);
`krino-check`, which verifies export headers, streaming format 3.1.0 closure,
single-pass retained export loading, canonical JCS/SHA-256 sealing, safe
private check handoff, `.olean` rejection, pure-byte statement-side source
rewriting, proof-side axiom and standard-axiom canonical digest analysis,
statement-side comparison, bounded safe proposition rendering, pure-data
acceptance policy resolution, cross-process analysis facts, and exhaustive
verdict evaluation;
`krino-check-runner`, which runs the pinned dual proof checkers (`con-ron` and
`leanchecker-paranoid`) through `krino-job` on a Linux host for development;
`krino-export`, which runs pinned `lean` and `leanexport` jobs through
`krino-job` to produce sealed proof and statement exports; and `krino-build`,
which provides host native Lean compilation, canonical JCS build manifests, and
stage-attributed compile diagnostics on a Linux host for development. CI runs
the repository checks, which cover both Cargo workspaces, on every pull request
to `main` and every push to `main`.
None of the workbench features above work today.

The repository checks run from the repository root:

```sh
cargo xtask check
```

The checks are a Rust program in `xtask/`; rustup installs the toolchain
pinned in `rust-toolchain.toml` on first use. The last step downloads the Lean
release package, about 660 MB, and passes on 64-bit Arm Linux only; on another
computer it fails after the other steps have run.
[Contributing](CONTRIBUTING.md) describes the steps of the check and the commit
rules.

## Related repositories

- **krepi** (`casxi-lab/krepi`): the casξ operating system. It will provide
  the platform that the Lean and Lake port runs on, the job and document
  services, the application platform and the isolation of the compile, run and
  check processes. The specifications and proofs of the casξ kernel live
  there, not in krino.
- **kalyx** (`casxi-lab/kalyx`): the casξ computer algebra library. It will
  compute mathematics; a simplification it returns never counts as a proof in
  krino. Whether krino will use the certificates that kalyx plans to export
  to formal tools is an open question.
- **kosmo** (`casxi-lab/kosmo`): the casξ desktop environment and GUI
  framework. The interface of krino will be built on the framework, which will
  provide the code editor, the views that show proof goals and diagnostics,
  the terminal view and the stop control.
- **kyto** (`casxi-lab/kyto`): the hardware of the casξ device, with its
  screens and keyboards.

## Documentation

- [Scope](docs/scope.md): the complete target scope of krino and the status of
  each capability.
- [Repository layout](docs/layout.md): the directories of this repository and
  the packages that krino will consist of.
- [Lean version](docs/lean-version.md): the Lean release that krino uses, its
  checkers and export format, and when another release replaces it.
- [The port of Lean](docs/engine.md): which upstream source the port to krepi
  starts from, and what a patch to it may change.
- [Third-party code and data](docs/third-party.md): what krino takes from
  others, and the rules for adding to it.
- [Contributing](CONTRIBUTING.md) and [repository instructions](AGENTS.md).

## License

krino is released under the [MIT License](LICENSE). Copyright (c) 2026 The
casξ Authors; see [AUTHORS](AUTHORS).
