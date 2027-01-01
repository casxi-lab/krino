# Artifact formats and semantics

This page states the artifact formats recognized by `krino-build`, what each
format represents, how it is linked or loaded on the host development bench,
and the semantic boundaries that apply across compilation, execution, and proof
checking.

## Recognized artifact formats

`ArtifactFormat` in [manifest.rs](../../../crates/krino-build/src/manifest.rs)
records the canonical format identifier in `ArtifactIdentity::artifact_format`.
Today `compile_host` emits only `elf_executable`; LLVM bitcode (`--bc`) is
unsupported:

| Format | `ArtifactFormat` string | Producer | Loader / executor | Counts as compiled artifact? | Current status |
| --- | --- | --- | --- | --- | --- |
| Native PIE ELF executable | `elf_executable` | `bin/leanc` link (`ld.lld`) | Host Linux dynamic loader (`/lib/ld-linux-aarch64.so.1`) | Yes | Implemented in `compile_host` and `run_host` (`NativeCompiled`) |
| Native shared library | `shared_library` | `bin/leanc -shared` | Host/runtime dynamic loader | Yes | Planned (not emitted yet) |
| Serialized Lean IR (`.ir` / `.ir.sig`) | `lean_ir` | `bin/lean` compiler IR | Module imports and `Lean.runMain` interpreter (`InterpretedRunMain`) | Intermediate / planned public artifact | Produced for `module` files by `elaborate_unit_for_interpret`; scratch-only in `compile_host` |
| Generated C source (`.c`) | `generated_c` | `bin/lean -c` | `bin/leanc -c` (`clang`) | Internal intermediate only | Scratch-only intermediate (not emitted) |
| Module archive (`.olean` / `.ilean`) | `olean` | `bin/lean -o` / `-i` | `bin/lean` elaborator and `Lean.runMain` interpreter | Elaboration / module artifact | Produced by `elaborate_unit_for_interpret`; scratch-only in `compile_host` |
| LLVM bitcode (`--bc`) | — | Not used | Not used | No | Unsupported |

### Linkage model of `elf_executable`

- `compile_host` emits a position-independent (`-pie`) ELF executable that
  statically links Lean's runtime, core archives, and bundled third-party
  libraries (including `libInit.a`, `libleanrt.a`, `libStd.a`, `mimalloc`,
  GMP, `libuv`, `libunwind`, `libssl`, `libcrypto`, and `libc++` /
  `libc++abi`; see [Third-party code and data](../../third-party.md) for the
  GMP entry and the bundled libraries that do not yet have entries).
- At runtime the executable dynamically links the host's `glibc` and dynamic
  loader (`/lib/ld-linux-aarch64.so.1`). The `lib/glibc` files shipped inside
  the Lean release package are link-time stubs only; `toolchain.package_sha256`
  covers the pinned release package archives and tools, not the host's runtime
  `glibc` or dynamic loader.

## Semantic declarations

1. **Lean has no portable bytecode format.** Neither `.olean` nor `.ir` is a
   stable, portable cross-version bytecode format; both are tied to the exact
   Lean release format and toolchain commit.
2. **Interpreted execution is not compilation.** Executing a module via
   `Lean.runMain` (`InterpretedRunMain`) or `lean --run <source>`
   (`InterpretedSource`) runs the Lean IR interpreter; it is never called
   compiling and never produces a compiled artifact manifest.
3. **Compiling or running is not proof checking.** Neither a successful build
   (`CompileOutcome::Built`) nor a program execution (`RunRecord`, even one
   returning `true` or printing `"Proof passed ✓"`) establishes a proposition
   or submits a proof-check conclusion.
4. **Intermediate artifacts and runtime semantics.** On the generated-C route,
   `.c` and `.o` files are internal scratch intermediates and the local C
   compile and link complete the compilation step. Native executables follow
   the C toolchain's IEEE 754 floating-point rules (`-ffp-contract=off`),
   default to continue-on-panic mode (printing a panic diagnostic to stderr and
   returning the type's `Inhabited` default value unless
   `PanicPolicy::Terminate` sets `LEAN_ABORT_ON_PANIC=1`, except that
   `Promise.result!` blocks indefinitely after printing its panic line under
   continue-on-panic until stopped by a budget or cancellation), map `IO Unit` to
   exit `0`, `IO UInt32` to its numeric status, and uncaught `IO.Error` to
   stderr `uncaught exception: ...` with exit `1`, and size their Lean
   task-manager thread pool from `LEAN_NUM_THREADS` with unspecified scheduling
   order across concurrent tasks.
5. **Host results are development evidence only.** Every host build and host
   run records `ExecutionMode::HostSimulated`, makes no OS or hardware
   isolation claims, and binds loadability to the target CPU architecture, host
   `glibc` / dynamic loader ABI, and pinned Lean toolchain version. Host
   results never replace the local on-device build, run, and check chain.
6. **GMP licensing.** Statically linked Lean executables built against the
   pinned release package include GMP (`LGPL-3.0-or-later`). krino follows the
   existing GMP terms and current non-distribution status recorded in
   [Third-party code and data](../../third-party.md) and introduces no new
   distribution or device pre-installation compliance claims here.

See [Host native compilation](host-compile.md) for the compilation pipeline and
manifest format, [Host program execution](host-run.md) for managed native and
interpreted execution, and [Restricted mode](restricted-mode.md) for the
restricted-mode entry inventory, admission guards, and auxiliary
pre-elaboration syntax check.
