# Working with `wky`

[Whisky manual](../README.md) / [Building and shipping a program](../README.md#building-and-shipping-a-program)

For a single file, `wky run read.wky` is enough. How does `wky run`
know which file to use when we leave the name out?

```sh
wky init replay
cd replay
wky run
```

The new project prints `Hello from replay! (21 * 2 = 42)`.
Its manifest points to `src/main.wky`. There a public function
doubles a number. The precondition bounds the input and the
postcondition specifies the answer.

Without the `requires` clause, `wky check` reports a possible overflow.
How can that be? Doubling 21 still works, but another caller could pass
the largest `u64`. With the clause in place, `wky verify` shows which
properties Still proved.

## Which command do I need?

| Task | Command | Result |
| --- | --- | --- |
| Check an edit | `wky check` or `wky c` | Check the source and proofs without linking. |
| Inspect the proof | `wky verify` | Include the inventory, [inferred contracts](../verification/inference.md) and, when enabled, cache statistics. |
| Run with arguments | `wky run -- quotes.csv 50` or `wky r -- quotes.csv 50` | Pass everything after `--` to the program and return its exit status. |
| Keep a binary | `wky build` or `wky b` | Write `replay` in the working directory. Use `-o path` to choose another name. |
| Run tests | `wky test` or `wky t` | Compile and run the [test runner](testing.md). |
| Check formatting in CI | `wky fmt --check` | Return a failure if formatting would change the files. |
| Preview one file | `wky fmt --stdout src/main.wky` | Print the formatted source. `wky fmt src/main.wky` writes it back. |
| Make a release | `wky release` | Apply [release policy](../verification/release.md) and emit a manifest alongside the artifact. |
| Understand a diagnostic | `wky explain E0009` | Explain the error code. See [diagnostics](diagnostics.md). |

`wky help` lists the options. Each command has its own help page,
such as `wky help release`. The output of `wky version` identifies
both the wrapper and the compiler it found.
`wky run` leaves standard output for the program. Use `-v` to see
the build commands and cache decisions on standard error.

## How does it find the program?

From `replay/src`, `wky check` still finds the enclosing `wky.toml`.
It uses the manifest's `entry`. You can also give a directory,
`--manifest path/to/wky.toml` or an explicit source file. For a
directory without a manifest, `wky` looks for `main.wky` or `src/main.wky`.
Library checks can also use `lib.wky` or `src/lib.wky`.

```sh
wky check src/main.wky
wky build src/main.wky -o replay
wky run src/main.wky -- quotes.csv
```

`wky src/main.wky` is shorthand for `wky build src/main.wky`.
For a quick experiment, `wky run main.wky helper.wky` bundles
the sources, using the file containing `main` as the entry. For a
lasting dependency, [import the file](projects.md) and pass just
the entry. You can also supply [C or C++ files](../interop/c.md)
alongside the Whisky source.

## What does the compiler check?

```sh
wky check --dry-run
wky build --dry-run
```

Both commands ask Still to verify **all** non-extern
functions, even ones without written contracts. This includes proving
that checked operations cannot trap and, except for `@partial`,
that functions terminate. `--bounds-check=safe` keeps bounds checks
where required. The default optimization level is `-O2`.

The build also requests `--asm-gate`. It checks properties of the
emitted object, including stack limits and selected instruction
patterns. A program can pass `check` and fail at this later stage.
`--no-asm-gate` skips that inspection outside release mode. It leaves
the source proof settings alone.

| Option | When to use it |
| --- | --- |
| `--contracts` | Check declared contracts and applicable obligations, including calls with preconditions. Useful for checking a library interface in isolation. |
| `--draft` | Try an edit without body proofs or the object gate. Ownership and runtime checks still apply. |
| `--strict` | Request full verification with independent certificate checks. Disables proof-cache reuse. |
| `--vir` | Request the separate [Vir check](../compiler/vir.md) on supported code. |
| `--check-concurrency` | Request additional [concurrency checks](../concurrency/checks.md). |
| `--diag-json` | Emit structured diagnostics and reports where supported. |

Choose one verification profile. For example, `wky run --contracts train.wky`
checks a [training example](../ml/training.md) under a narrower policy.
A successful run in that mode leaves open whether every function can
pass `wky check`. Use [the inventory](../verification/review.md#read-the-inventory)
to see the difference. Release builds reject `--contracts`, `--draft`,
`--no-asm-gate` and `--bounds-check=never`.

## Will I need Lean?

Most programs need only the ordinary proof tools. The default
`--lean-fallback=auto` asks for a Lean proof when Still detects
supported cases of nested recursion. A missing proof stops the check.
The diagnostic names the expected theorem and the generated stub.

| Setting | Effect |
| --- | --- |
| `--lean-fallback=auto` or `--auto-lean` | Route detected nested recursion to Lean. Ordinary induction stays with the built-in checker. |
| `--lean-fallback=off` | Leave the proof to the built-in checker. This is the default in draft mode and for direct `still` invocations. |
| `--lean-fallback=require` | Also route ordinary `@induction` lemmas to Lean. |

The [fallback example](../verification/lean-model.md#when-still-asks-for-a-proof)
shows how the theorem name relates to the Whisky declaration.
For a theorem of your own, the command
`wky check --verify-lean-model Proof.lean level.wky` checks it
against the extracted program.

## Build options and incremental runs

Use `-g` or `--debug` for debug information. That selects `-O0` unless
you also choose `-O0` through `-O3`. `--native` targets the current CPU.
`--lto` enables link-time optimization. Use `-c` for an object,
`--shared` for a shared library or `--static-library` for an archive.

A second `wky run -v` can report `up-to-date` and run the previous
binary. The project keeps several kinds of files between builds.

* `.wky-build/` holds intermediate files, dependency lists, build
  stamps and the programs used by `run` and `test`. Changing an
  imported source invalidates the build. `--force` or `-B` forces a
  rebuild while still allowing reuse of proof results.
* `.wky-cache/shards/` holds per-function proof results.
  `--vc-cache-dir path` changes this location.
* `.wky-cache/lean_models/` holds Lean proof receipts and generated
  fallback files. `--lean-model-cache path` selects another directory.
  Completed proofs belong beside the source, outside the cache.

For an entry named `orders.wky`, changes to a neighboring
`orders.proof.lean` or `orders.lean` also invalidate the incremental
build. `--no-cache` bypasses both proof caches and the build shortcut.
Strict and release checks disable fallback receipt reuse.

Outside draft mode, `wky` looks for a matching `.wgen` file beside
the entry. For releases it also looks for `policy.toml` or
`release-policy.toml`. `--no-auto` turns off this sidecar discovery.
Use `--dry-run` to inspect the resolved arguments without compiling.

## What does cleanup remove?

`wky clear --dry-run` lists the paths without deleting anything.

| Command | Removes |
| --- | --- |
| `wky clean` | `.wky-build/` |
| `wky clean --all` | The build directory and `.wky-cache/` |
| `wky clear` | Both directories and the files `output.o`, `output.bc` and `output.ll` left by direct compiler invocations |

From a subdirectory, `clear` covers both the project root and the
current directory. An explicit target selects that directory or the
parent of a named file and its project root. For a separate cache
selected by `--vc-cache-dir` or `WKY_VC_CACHE_DIR`, cleanup targets
recognized proof shards and temporary shards. A final executable
outside the build directory remains in place.

## Calling Still directly

`wky` passes additional compiler options through. For example,
`wky build --emit-ir replay.ll` requests LLVM IR. The `wky still`
subcommand passes its arguments straight to the compiler, as in
`wky still --help`. See the
[Still CLI tutorial and reference](commands.md). The regular
`wky check` command also accepts [Lean model options](../verification/lean-model.md).
Choose a particular compiler with `--still path/to/still` or the
`WKY_STILL` environment variable.
