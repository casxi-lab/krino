# Lean version

krino uses one release of Lean, with the Lake, the exporter and the proof
checkers that this release contains. This page says which one it is, what a
proof check rests on, and when another release replaces it.
`toolchain/lean.toml` holds the exact values: the commit, the address and the
SHA-256 digest of the release package, the commit of `con-ron`, the name and
version of the exporter, the export format, the digests of the programs that
krino will start (`[programs]`), and the digests of checked non-executable
package files such as `include/lean/config.h` (`[files]`).

| Item | Value |
| --- | --- |
| Lean release | v4.37.1, published on 2026-12-17 |
| Last day of use | 2027-06-17 |
| Checkers | `leanchecker-paranoid` and `con-ron`, both from the release package |
| Export format | 3.1.0 |

The repository checks run this release on a few small files, and two more
workflows run the tests of Lean with it and compare a build from source with
it; [Contributing](../CONTRIBUTING.md#building-and-checking) describes them.
Checking proofs and the applications of krino that will use this release are
planned; [Scope](scope.md) gives the status of each capability.

## Why this release

- It is the newest stable release at the time of the choice. Release
  candidates are not used.
- Its package contains both checkers, so krino does not build a checker of its
  own. In the job that built the package, upstream exported the `Init` library
  with the `leanexport` of that build, and its `con-ron` accepted the export.

## Checkers

A proof counts as checked only when both checkers accept the exported proof.
Neither can be left out, and no other checker replaces one of them without a
decision of the maintainers. If a Lean release comes without one of the two, or
with one that cannot read the export format of that release, krino does not
move to it.

- `leanchecker-paranoid` is the kernel of Lean itself, the same code that runs
  in `lean`, linked with a memory allocator that detects more errors. Its
  answer rests on the Lean compiler, the Lean runtime and GMP. On `linux_aarch64`,
  `readelf -d` lists `libc.so.6`, `ld-linux-aarch64.so.1`, `libpthread.so.0`,
  `libdl.so.2`, `librt.so.1`, and `libm.so.6` (not `libleanshared.so`), along
  with `DT_RUNPATH: [$ORIGIN/../lib:$ORIGIN/../lib/lean]`, and `ldd`
  additionally shows `linux-vdso.so.1`.
- `con-ron` is a second kernel, written in Rust. It shares neither the compiler
  nor the runtime nor GMP with Lean. Its authors prove in Lean, on a
  translation of its Rust source, that a file it accepts in its default mode
  proves no theorem of type `False`. On `linux_aarch64`, `readelf -d` lists
  `libgcc_s.so.1`, `libpthread.so.0`, `libm.so.6`, `libdl.so.2`, and
  `libc.so.6` (`BIND_NOW`, `PIE`, no `RUNPATH`/`RPATH`), `ldd` additionally
  shows `linux-vdso.so.1` and `/lib/ld-linux-aarch64.so.1`, and `con-ron --help`
  reports `mimalloc` as its global allocator.

On a mutable host filesystem, pre-launch SHA-256 verification and private
staging (`D/bin/<program>` with `D/lib` absent) narrow risk against
`leanchecker-paranoid`'s `$ORIGIN/../lib` `RUNPATH` and concurrent tampering
but cannot eliminate TOCTOU or replace OS-level isolation; immutable, signed
read-only binary delivery belongs to the device build. See
[Dual proof checkers and synthesis](features/checking/dual-checkers.md)
for the compiled checker pins, exit-code classification, exhaustive 5x4
six-state synthesis table, binary verification and private staging, and
measured host budgets.

## Export format

krino accepts exports in format 3.1.0 only, the format that the `leanexport` of
this release writes. Neither checker compares the format version in the first
line of the file, so `krino-check` verifies the first-line header whitelist
(`crates/krino-check/src/whitelist.rs` and `crates/krino-check/src/header.rs`)
against all five pinned fields (`exporter`, `exporter-version`,
`export-format`, `version`, and `commit` in `toolchain/lean.toml`), and the
`pins` step of `cargo xtask check` checks that the compiled constants match
`toolchain/lean.toml`. `krino-check` now implements export header whitelisting,
streaming format 3.1.0 body and closure validation, single-pass retained export
loading, canonical `krino.seal/0` sealing, safe private handoff opening and
reverification, `.olean` rejection, pure-byte statement-side source rewriting
and verification, proof-side axiom/`sorryAx`/`_native`/legacy-native and
`krino.canon/0` standard-axiom transitive digest analysis
(`crates/krino-check/src/analyze.rs` and `crates/krino-check/src/canon.rs`),
statement-side comparison and bounded safe proposition rendering
(`crates/krino-check/src/compare.rs` and `crates/krino-check/src/render.rs`),
plus compiled proof-checker pins, exit-code classification, exhaustive 5x4
six-state synthesis, and no-follow binary verification/staging
(`crates/krino-check/src/checker.rs`, whose three pinned constants are checked
against `toolchain/lean.toml` by `xtask/src/pins.rs`), `krino-export`
orchestrates bounded proof-side and independent statement-side exports through
`krino-job`, and `krino-check-runner` implements the host dual-checker and
single-checker runners, worker protocol, and pinned-toolchain frozen-sample CI
runs; pure-data acceptance policy resolution, cross-process analysis facts, and
the exhaustive verdict combination table are implemented in `krino-check`
(`crates/krino-check/src/policy.rs`, `crates/krino-check/src/facts.rs`, and
`crates/krino-check/src/verdict.rs`), while check-record serialization,
staleness evaluation, and the host trusted-base declaration remain planned; see
[Export and sealing](features/checking/export-sealing.md),
[Dual proof checkers and synthesis](features/checking/dual-checkers.md),
[Proof analysis and statement comparison](features/checking/analysis-comparison.md),
and
[Acceptance policy, check records, and staleness](features/checking/policy-record-staleness.md). When
the release changes, the accepted format changes with it; two formats are never
accepted at the same time.

## What a check rests on

The program `lean` does three things in one process: it elaborates source, it
checks the result with its kernel, and it compiles definitions. It also runs
the macros and tactics that the source contains. So krino will not count a file
that `lean` accepts as checked: the check is a separate step on the exported
proof.

The tactics `native_decide` and `bv_decide` compile a computation, run it and
add its result as an axiom. A proof that uses one of them rests on the Lean
compiler, not only on a kernel.

The two checkers treat axioms differently. `leanchecker-paranoid` accepts every
axiom (and exits `0`). `con-ron` accepts the standard axioms `propext`,
`Classical.choice` and `Quot.sound`, and declines (exit `2`) proofs that use
custom axioms, `native_decide`/`bv_decide` axioms, or `sorryAx` — sharing exit
code `2` with `Native` internal table limits. The exceptions are
`Lean.trustCompiler`, `Lean.ofReduceBool` and `Lean.ofReduceNat`, which older
releases of Lean had and this one does not: `con-ron` accepts them when an
export declares them. Neither checker lists the axioms that an accepted proof
uses; `krino-check` lists and classifies them (including flagging those three
legacy native axioms as non-standard; see
[Proof analysis and statement comparison](features/checking/analysis-comparison.md)),
and its acceptance policy will decide.

## When the release changes

- **Patch releases.** krino follows every patch release of its minor version,
  such as v4.37.2 after v4.37.1.
- **Minor versions.** For each version of krino the maintainers consider
  whether to move to a newer minor version of Lean. The move needs their
  decision before the change is made.
- **Age.** krino uses no release for longer than six months, counted from the
  day on which upstream published it. A patch release starts the six months
  again from its own date. If no newer release has two usable checkers when the
  time is over, the maintainers decide what to do.

Once a month the patches of the port will also be tried on the newest stable
release, which keeps a later move small. That does not change the release that
krino uses. It is planned.

A change of the release updates these together:

1. `toolchain/lean.toml`, `engine/upstream.toml`,
   `crates/krino-check/src/whitelist.rs`, and
   `crates/krino-check/src/checker.rs`. The `pins` step of `cargo xtask
   check` compares all four files and refuses a last day of use that is not
   six months after the release. It downloads nothing. The `lean` step
   downloads the package and compares its digest, those of the programs
   (`[programs]`), those of the checked files (`[files]`), and the commit that
   `lean` prints. It also runs the `leanexport` of the package and
   compares the first line that it writes with the whitelist, so a wrong
   exporter name, exporter version or export format fails there. Whether the
   day of the release and the commit of `con-ron` are those of upstream is for
   the reviewer of the change. The workflow `lean-tests` compares the last day
   of use with the current date and fails when it has passed. It runs once a
   month, so it says so up to a month late, or later when a run is dropped or
   the schedule is disabled. Nothing else compares the date.
2. The table and the text of this page, the pinned whitelist table and
   example in [Export and sealing](features/checking/export-sealing.md), the
   pinned binary table, dynamic library lists, exit-code contract, and
   measured host budgets in
   [Dual proof checkers and synthesis](features/checking/dual-checkers.md), and
   the pinned `krino.canon/0` standard-axiom digests in
   `crates/krino-check/src/analyze.rs` and
   [Proof analysis and statement comparison](features/checking/analysis-comparison.md)
   (verified against the pinned toolchain by `leanexport_analyze.rs` during the
   `lean` step, alongside `leanexport_compare.rs` verifying statement
   comparison on the pinned toolchain).
3. The entry of GMP in `third-party.toml`.
4. The output that `corpus/core/` and `corpus/build/` expect, and
   `corpus/upstream-failures.toml`, when the new release gives another result
   for a reason that is understood.
5. The places in the source of Lean and of the checkers that krino relies on,
   such as the exit codes of the checkers, the header of the compiled files
   and how upstream runs its own tests. They are read again at the new commit.
6. What the build from source takes from the workflow in which upstream builds
   the release package: the options in `xtask/src/engine.rs`, the tables in
   [The port of Lean](engine.md#comparing-the-core-library), and the version
   and the digest of libuv in `.github/workflows/engine.yml`. CMake only warns
   about an option that the source no longer has, and its files may download
   more than that page lists.

### Moving to v4.38 or later

The release candidates of v4.38.0 differ from v4.37.1 in these ways, among
others:

- **GMP.** Lean no longer uses GMP. krino plans to build GMP for the device,
  so the maintainers decide about GMP again before they decide about the move.
- **Export format.** It is 3.2.0, not 3.1.0.
- **Compiled files.** Their header has format version 5, not 4, and each
  release loads only files with its own version.
- **Exit code of `con-ron`.** For a file that is not in the format it is 1, the
  code of a rejected proof, and no longer 3.
