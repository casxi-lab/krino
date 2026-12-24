# The port of Lean

`engine/` is the place of the port of Lean and Lake to krepi. It holds which
upstream source the port starts from and the patches to that source; the
recipes that build it are planned. There is no patch yet, and Lean does not run
on krepi yet.

| File | Holds |
| --- | --- |
| `engine/upstream.toml` | The repository, the tag and the commit of the Lean source. They belong to the release in `toolchain/lean.toml`, see [Lean version](lean-version.md) |
| `engine/patches.toml` | One `[[patch]]` entry for each patch, in the order in which they are applied. The names of the files are in the same order |
| `engine/patches/` | The patches. The directory appears with the first one |

The source itself is not in this repository. A build takes a clone of the
upstream repository at that commit and applies the patches to its working tree
without committing them. Lean records the commit of its source in the programs
and in the header of every compiled file (`.olean`), so a build with patches
records the upstream commit, the same as the official release does, and
`lean --githash` prints it. The commit therefore does not tell the two apart.
The recipes that build Lean for krepi will write a manifest with the digests of
the patches and of the build's inputs, which does; they are planned.
[Comparing the core library](#comparing-the-core-library) describes the build
that exists, for 64-bit Arm Linux.

## What a patch may change

A patch never changes the format of the compiled files: neither the fields of
their header, with the commit and the flags in it, nor the layout of the
objects in them. A compiled file of the official release will then load in the
port, and one of the port in the official release, so krino will be able to use
libraries that others have compiled, and to compare the two builds file by
file.

Every patch belongs to one of three classes:

| Class | For |
| --- | --- |
| `platform` | What krepi does in another way than the systems that upstream supports, such as files, processes, signals and memory |
| `build` | The build system and the choice of compilers and libraries |
| `frontend` | The programs `lean` and `lake`, such as their options and how they report results |

There is no class for a change of the format. These changes are not patches,
and need a decision of the maintainers before anyone makes them:

- a change that alters the format of the compiled files, the commit or the
  flags in their header;
- a change to the core library, `src/Init` or `src/Std`, because it alters the
  content of the compiled files that every program and proof builds on.

No patch changes `stage0/` either. Upstream generates that directory from the
rest of the source.

## Adding a patch

A patch makes one change. Start from a clone of the upstream repository at the
commit of `engine/upstream.toml`, with the earlier patches applied and added to
the index. Leave the change itself out of the index, because the command below
does not see what is there: delete a file with `rm`, not `git rm`, and tell Git
about a new one with `git add --intent-to-add`. Then write the patch:

```sh
git diff-files --patch --no-renames --binary > 0001-short-name.patch
```

Unlike `git diff`, this command does not read settings of Git such as
`diff.relative`, which hides a part of every name. Save the patch in
`engine/patches/` with the next number in front of its name, and add an entry
at the end of `engine/patches.toml`:

```toml
[[patch]]
file = "0001-short-name.patch"
class = "platform"
reason = "What does not work without the patch."
upstream = "Where the change was sent to upstream, or why it was not."
```

## What the check covers

The `pins` step of `cargo xtask check` compares `engine/upstream.toml` with
`toolchain/lean.toml`. About the patches, it refuses

- a patch without an entry, an entry without a patch, an entry with an empty
  field or another class, and entries that are not in the order of their names;
- a file that `git apply` cannot read as a patch, or that is not in the form
  that the command above gives: it has a `diff --git a/` line for every change,
  plain paths and the content of binary files, and renames and copies nothing;
- a patch that changes `src/Init`, `src/Std` or `stage0/`.

It does not apply the patches.

It does not build Lean, so it does not find a patch that changes the format in
another way. The next section describes the check that does.

## Comparing the core library

`cargo xtask engine-build <report>` builds Lean from source and compares the
result with the release package of `toolchain/lean.toml`. It runs on 64-bit Arm
Linux, needs what `.github/workflows/engine.yml` installs, and takes about an
hour on the runner of that workflow. It

1. clones the source at the commit of `engine/upstream.toml` into
   `target/engine/lean4`, and applies the patches without committing them;
2. builds stage 2, which is what the release packages hold, and checks that the
   source is still that commit with those patches;
3. checks that the built `lean --githash` prints the commit, and that this
   `lean` refuses a compiled file whose header has another commit;
4. compares every compiled file of the core library (`.olean`, `.olean.server`,
   `.olean.private`, `.ir`, `.ir.sig` and `.ilean`) with the one in the release
   package, first the header and then the whole file.

It fails when a file is missing on one side or differs, and writes the names of
these files to the JSON report. The refusal in step 3 is what the option
`CHECK_OLEAN_VERSION` is for. No compiled file of stage 2 shows whether the
build had that option, because there it changes only how Lean loads a file.

The workflow `engine` runs the command when the source, the patches, the
release or the code of the comparison changes, once a month, and by hand.

The build uses the options of the job in which upstream builds the release
package, except these:

| Left out | Why |
| --- | --- |
| `LEAN_STANDALONE`, `CADICAL_USE_LEANC_LINKER_FLAGS`, `OPENSSL_ROOT_DIR`, `CMAKE_C_COMPILER`, `CMAKE_CXX_COMPILER`, `CMAKE_C_COMPILER_WORKS`, `CMAKE_CXX_COMPILER_WORKS`, `CMAKE_CXX_FLAGS`, `LEAN_CXX_STDLIB`, `LEAN_EXTRA_LINKER_FLAGS`, `LEANC_INTERNAL_FLAGS`, `LEANC_INTERNAL_LINKER_FLAGS` | They pack a compiler, a C library and static libraries with Lean, so that its programs run on many systems. This build runs where it is made, with the Clang and the libraries of Ubuntu |
| `LEAN_HEADER_SNAPSHOTS`, `LEAN_TEST_VARS` | They are for the tests of Lean |
| `LEAN_INSTALL_SUFFIX`, `LEAN_INSTALL_PREFIX` | Nothing is installed |

It names three options that the job of upstream does not. Two have the values
that this job has without them: `USE_GMP`, which is on unless it is switched
off, and `LEAN_PLATFORM_TARGET`, for which the build otherwise asks the
compiler. The third, `LEANTAR`, is the path of the `leantar` in the release
package: without it, the build downloads this program and compares no digest.

The build takes these from elsewhere:

| From elsewhere | How it is checked |
| --- | --- |
| The packages of Ubuntu | By the package manager of Ubuntu. Their versions are not pinned |
| libuv | By the version and the digest in upstream's own workflow `build-template.yml`. The workflow `engine` builds it, because the one in Ubuntu 24.04 is too old for this source |
| CaDiCaL and mimalloc | They are not: the build clones them at the tags in upstream's `CMakeLists.txt`, and nobody compares the commits |

Nothing that comes out of this build is handed out.

### Files that a patch may change

Without a patch, every compiled file must be the same to the byte. That also
holds for patches that change no Lean file. The C++ code of Lean writes the
compiled files but is not in them, so a patch to it that changes one of them
has changed the format or how Lean compiles, and it is refused. The build writes
the path of the C compiler into `Leanc.lean` before it compiles that file; a
patch leaves this path as it is.

A patch to a Lean file changes the compiled files of some modules. They follow
from the patches:

1. Take the module of every `.lean` file that a patch adds, changes or removes.
2. Add every module of the patched source that imports a module of the set,
   because its compiled files can hold code and definitions of the imported
   one. Every form of `import` counts, and so does the import of `Init` that a
   file without `prelude` has.
3. Repeat step 2 until it adds nothing.

A file of a module in the set may have another content, but not another
header, and the files of a module that a patch adds or removes are on one side
only. Every other file must be the same to the byte. When it is not, the patch
has changed how Lean compiles and not only what it compiles, and it is refused.

The command does not compute this set yet: it refuses a patch to a `.lean`
file. The first such patch adds the computation.
