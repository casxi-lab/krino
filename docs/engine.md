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

The source itself is not in this repository. A build will take a clone of the
upstream repository at that commit and apply the patches to its working tree
without committing them. Lean records the commit of its source in the programs
and in the header of every compiled file (`.olean`), so a build of the port
will record the upstream commit, the same as the official release does, and
`lean --githash` will print it. The commit will therefore not tell the two
apart. A manifest with the digests of the patches and of the build's inputs
will; it is planned with the build recipes.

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

Unlike `git diff`, this command does not read the settings of Git that change
the names or the form of a patch, such as `diff.relative`. Save the patch in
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
another way. A build of the core library, compared with the compiled files of
the official release, will find that; it is planned.
