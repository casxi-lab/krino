# Third-party code and data

krino uses packages, libraries and data that others wrote. `third-party.toml`
in the repository root is the register of all of them, with their licenses.
This page states what may be used and how to add it. The `deps` step of
`cargo xtask check` compares the register with the repository, and reports
each difference with its file and line.

## Rust packages

- A dependency comes from crates.io. A Git repository, a path, another
  registry and a `[patch]` or `[replace]` table are refused, and so is a Cargo
  configuration in the repository that sets anything but `[alias]`. A
  dependency between two packages of this repository is a path dependency too
  and is refused as well; there is no such pair yet.
- A manifest gives the exact version, `=x.y.z`. The lock file of every
  workspace is in the repository, and the check runs Cargo with `--locked`.
- Every package in a lock file has a `[[crate]]` entry, also one that only
  comes in through another package. An entry that no lock file needs is
  refused.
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

To add or update a package, change the manifest, let Cargo update the lock
file, and run `cargo xtask check`: the `deps` step names the entries that are
missing, that differ or that nothing needs any more. Read the build script and
the macros of a new package before you describe them.

These rules find mistakes. They do not find a package that hides what it does:
the step compares what a package declares, not its source.

## Libraries that are not Rust packages

A library that is linked into a program that krino runs or builds has a
`[[library]]` entry: its version, its license, where its source is, the
programs that contain it, and what its license asks of whoever hands out these
programs. The step checks that every field is there; whether they are right is
for the reviewer of the change.

The only one is GMP, the big-number library of Lean. The official release
packages of Lean contain it, linked statically, and the port in this
repository will use it too. GMP is offered under the LGPL, version 3 or later,
or the GPL, version 2 or later; krino uses it under the LGPL. krino does not
hand out a program that contains GMP yet. Before it does, that release needs
what the entry lists: the notice and the license texts, the source of the GMP
version it contains, and what a person needs to link the program with a changed
GMP and to install the result on the device.

The Lean version that krino uses has not been chosen yet. The change that
chooses it compares this entry with that version.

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
