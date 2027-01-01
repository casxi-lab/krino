# Third-party code and data

krino uses packages, libraries and data that others wrote. `third-party.toml`
in the repository root is the register, with their licenses. This page states
what may be used and how to add it. The `deps` step of `cargo xtask check`
compares the register with the repository, and reports each difference with its
file and, where there is one, its line.

## Rust packages

- Every external dependency comes from crates.io. A Git repository, another
  registry and a `[patch]` or `[replace]` table are refused, and so is a file
  in a `.cargo` directory that sets anything but `[alias]`.
- Intra-workspace `path` dependencies are permitted only inside `crates/`,
  along the acyclic directions listed in
  [Repository layout](layout.md#allowed-intra-workspace-dependencies). Every
  package in `crates/` declares an explicit string `[package].version`
  (`version.workspace = true` is not supported by the check) and all `crates/`
  packages share one uniform version; each intra-workspace `path` dependency
  pins that exact version (`=x.y.z`), targets a tracked member manifest in `crates/`
  whose `[package].name` matches the dependency name, and never points to
  itself. Outside-repository `path` dependencies, cross-workspace `path`
  dependencies, and all `path` dependencies in `xtask/` remain refused.
- Local `[package].name` values must be unique within and across all
  workspaces.
- A manifest gives the exact version, `=x.y.z`. The lock file of every
  workspace is in the repository, and the check runs Cargo with `--locked`.
- Every manifest belongs to a workspace that the check covers, as its root or
  as a member.
- A symbolic link anywhere in the repository is refused, because Cargo would
  follow it to a file that the check does not read as Cargo does. So is a name
  that differs from `Cargo.toml`, `Cargo.lock`, `.cargo` or the `data/` in the
  root only in upper and lower case.
- Every external package in a lock file has a `[[crate]]` entry, also one that
  only comes in through another package. An entry that no lock file needs is
  refused. Intra-workspace `path` dependencies in `crates/` do not have
  `[[crate]]` entries.
- `used-by` names the packages of this repository that may declare the
  dependency. The step compares it with the manifests in both directions.
- A build script and a procedural macro run on the computer that builds krino.
  The entry of a package that has one says what it does.
- A package that declares a native library with `links` is refused.
- The entry gives the license expression that the package declares. The step
  accepts these:

  | Expression |
  | --- |
  | `(MIT OR Apache-2.0) AND Unicode-3.0` |
  | `Apache-2.0` |
  | `Apache-2.0 OR MIT` |
  | `MIT` |
  | `MIT OR Apache-2.0` |
  | `MIT/Apache-2.0` |
  | `Unlicense OR MIT` |
  | `Zlib` |

  A package with another way to write these licenses may add its expression to
  the list in `xtask/src/deps.rs`. A package that MIT, Apache-2.0, Unicode-3.0
  and Zlib do not cover needs a decision of the maintainers first.

To add or update a package, change the manifest and let Cargo update the lock
file. Read the build script and the macros of a new package before anything
builds it: `cargo xtask` compiles the packages of `xtask` before its first step
runs. Then run `cargo xtask check`. The `deps` step names the entries that are
missing, that differ or that nothing needs any more.

These rules find mistakes. They do not find a package that hides what it does:
the step compares what a package declares, not its source.

## Libraries that are not Rust packages

Before krino hands out a program, each library that is linked into it has a
`[[library]]` entry: its version, its license, where its source is, the
programs that contain it, and what its license asks of whoever hands out these
programs. The step checks that every field is there; whether they are right is
for the reviewer of the change. krino does not hand out a program yet.

The first entry is GMP, the big-number library of Lean. It is here early
because its license asks for more than a notice, and krino has to plan for
that. In the official release packages of Lean it is linked statically into the
Lean library, and into the checkers that are written in Lean and do not load
that library. The compiler in these packages links it into the programs that it
builds, too, so what the entry lists also concerns a person who hands out a
program of their own. The port in this repository will use GMP as well. GMP is
offered under the LGPL, version 3 or later, or the GPL, version 2 or later;
krino uses it under the LGPL, and the entry lists what that asks for.

The release packages also link other libraries statically, among them libuv,
OpenSSL, mimalloc, CaDiCaL, libunwind and libc++. They have no entry yet,
because krino hands out neither these packages nor a program built with them.

The version in the entry is the one in the packages of the Lean release that
krino uses. [Lean version](lean-version.md) names that release and says what
happens to GMP when krino moves to a later one.

## Data files

A table, a font or another file of data that comes from others gets a
directory of its own, `data/<name>/`, with nothing in it from another source
and nothing that krino generates. The directory contains the text of the
license. Its `[[data]]` entry gives the https address of the source, the
commit or version that the files were taken from, the license expression, the
path of the license text, and what the files are needed for. The accepted
expressions are those of the Rust packages.

The step refuses a file directly in `data/`, a directory without an entry, an
entry without a directory, and an entry whose license text is missing or
outside the directory. There are no data files yet.
