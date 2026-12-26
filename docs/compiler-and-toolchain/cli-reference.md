# The Still command line

```text
still [options] source.wky
still [options] project-directory
still [options] --manifest path/to/wky.toml
```

## Check and build

A plain invocation builds a native executable. `--check` runs the
usual compiler checks without linking. When a diagnostic depends on a
concrete call or on the origin of a borrow, `--check-mir --emit-mir`
lets you see the representation used for that check.
`--verify-contracts` selects the source proof workflow, including when
you are requesting a separate MIR artifact. [MIR stages](mir.md#reading-mir) · [Proof and artifact commands](verification.md)

## Build outputs and linking

`still source.wky` compiles one entry file and its imports through
MIR and LLVM, then links a native executable. The defaults are `-O2`
and `--bounds-check=safe`.
The executable path defaults to the input path with the extension
removed. The three intermediate files `output.ll`, `output.bc` and
`output.o` go in the working directory unless you select explicit artifacts.

| Option | Effect |
| --- | --- |
| `-o <path>` | Name the executable, library, or object when using `-c`. |
| `-c` | Compile without the final link. Without explicit artifacts, writes IR, bitcode and a native object. |
| `--emit-obj <path>`, `--emit-bc <path>`, `--emit-ir <path>` | Write explicit native object, bitcode or textual LLVM IR. |
| `--emit-deps <path>`, `--emit-interface <path>` | Write import dependencies or a JSON interface summary. These also select explicit artifact mode. |
| `--shared -o <path>`, `--static-library -o <path>` | Link a shared library or archive the generated object. Static archive mode does not take extra native object or library inputs. |
| `--link-object <path>`, `--link-bitcode <path>` | Include a native object at link time or merge LLVM bitcode before optimization. |
| `--link-c++`, `-L <dir>`, `-l <name>` | Select the C++ driver, add a library search directory, or link a named library. |
| `--emit-c-header <path>` | Generate C declarations for supported Whisky exports. |
| `--runtime-mode=embed`, `--runtime-mode=external` | Embed runtime code (default) or reference one external runtime library. |
| `--emit-hash` | Print a SHA-256 digest of the LLVM bitcode. |

An explicit emission option selects explicit artifact mode, so the
three unnamed intermediate files are skipped. The link still runs
unless `-c` or a standalone action applies. [Separate compilation](projects-and-modules.md)
has examples combining outputs and runtime modes.

## Source tools

| Option | Effect |
| --- | --- |
| `--check` | Run the normal compilation checks, including applicable source contracts, without writing build outputs or invoking the linker. |
| `--emit-mir` | Print canonical MIR and the module digest. |
| `--emit-mir-ir <path>`, `--emit-mir-obj <path>` | Emit LLVM IR or a native object from verified MIR. |
| `--check-mir` | Verify MIR ownership, origins and structural rules without LLVM emission. |
| `--verify-contracts` | Explicitly check annotated bodies, including with standalone MIR IR or object emission. |
| `--format` (or `--fmt`) | Check syntax and print canonical source to stdout. |
| `--format-check` | Return 1 when the source needs formatting. |
| `--symbols` | Print the declaration inventory as JSON. |
| `--definition <[file:]line:col>` | Look up a declaration at a source location and print JSON. |
| `--test` | Build an executable with a runner for `@test` declarations, skipping `@ignore` tests. Run the executable separately. |
| `--diagnostic-format=text`, `--diagnostic-format=json` | Select [diagnostic output](diagnostics-and-errors.md). `--diag-json` also selects JSON. |
| `--explain <code>` | Explain a conventional diagnostic code. |
| `--color=auto`, `--color=always`, `--color=never` | Set diagnostic color. |
| `--version`, `--help` (or `-h`) | Print version or usage information. |

A successful command returns 0. Compile-time rejection generally returns
1. Usage, file and linker failures generally return 2. Program exit codes
and traps come from running the generated program.

## Code generation and instrumentation

| Option | Effect |
| --- | --- |
| `-O0` through `-O3` | Set the LLVM optimization level. |
| `-g` or `--debug` | Emit source debug metadata. Bounds checks use the policy below. |
| `--simd-target=<feature>` | Choose native vector width and instruction feature. See [SIMD](../language-guide/simd.md#choose-a-target). |
| `--torch-ldflags` | Print native link flags for a build with LibTorch. |
| `--lto` | Request link-time optimization in the normal build. |
| `--pgo-gen[=<file>]` | Build with instrumentation. Set `LLVM_PROFILE_FILE` when running the program to select the profile path. |
| `--pgo-use=<file>` | Build using merged profile data. |
| `--bounds-check=<safe\|always\|never>` | Select how the default backend emits ordinary array and slice checks. |
| `--optimization-report[=<file>]` | Emit static IR facts in JSON. The default path is `optimization.json`. |

See [optimization and benchmarks](performance-guide.md) for a profile use
example. [MIR commands](mir.md) and [verification commands](verification.md)
use separate checks and options.

Run `still --help` for the full option inventory for your build. In
particular, [verification](verification.md) covers release policy,
certificate tools, baseline comparison and Lean exports, while
[concurrency](../design/concurrency-and-threads.md) covers lock,
progress and contention checks.
