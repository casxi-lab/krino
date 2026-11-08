<picture>
  <source media="(prefers-color-scheme: dark)" srcset=".github/assets/logo-dark.svg">
  <img alt="krino" src=".github/assets/logo.svg" height="64">
</picture>

# krino

krino is the formal workbench of casξ, a portable workstation for mathematics,
science and programming built on the Raspberry Pi 5. On the device it will
let you edit Lean source, see proof goals and diagnostics, check proofs, and
compile and run programs, each as a separate step, and it will record what
each result rests on. The name comes from the Greek κρίνω, to judge.

krino is the workbench for the proofs and programs you write. The
specifications and proofs of the casξ kernel are not part of it: they stay in
krepi, the casξ operating system, and krino neither holds them nor stands in
for them. Lean and Lake are a required target; the Lean version, the library
set and any other proof system have not been chosen. Computer algebra belongs
to kalyx.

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

krino is newly initialized. The repository holds documentation, the krino
logo, a commit hook and the repository checks, which CI runs on every pull
request to `main` and every push to `main`. krino itself has no code yet, so
there is nothing to build or run, and none of the features above work today.

The repository checks run from the repository root:

```sh
cargo xtask check
```

The checks are a Rust program in `xtask/`; rustup installs the toolchain
pinned in `rust-toolchain.toml` on first use. [Contributing](CONTRIBUTING.md)
describes the steps of the check and the commit rules.

## Related repositories

- **krepi** (`casxi-lab/krepi`): the casξ operating system. It will provide
  the platform that Lean and Lake need on the device, the job and document
  services, the GUI bridge and the isolation of the compile, run and check
  processes. The specifications and proofs of the casξ kernel live there, not
  in krino.
- **kalyx** (`casxi-lab/kalyx`): the casξ computer algebra library. It will
  compute mathematics; a simplification it returns never counts as a proof in
  krino. Whether krino will use the certificates that kalyx plans to export
  to formal tools is an open question.
- **kosmo** (`casxi-lab/kosmo`): the casξ user interface and shell. It will
  provide the code editor, the regions that show proof goals and diagnostics,
  the terminal view and the stop control.
- **kyklo** (`casxi-lab/kyklo`): the casξ dynamic geometry application. A
  geometric observation made there is not a formal proof.

## Documentation

- [Scope](docs/scope.md): the complete target scope of krino and the status of
  each capability.
- [Contributing](CONTRIBUTING.md) and [repository instructions](AGENTS.md).

## License

krino is released under the [MIT License](LICENSE). Copyright (c) 2026 The
casξ Authors; see [AUTHORS](AUTHORS).
