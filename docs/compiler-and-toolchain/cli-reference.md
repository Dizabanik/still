# still command-line reference

```text
still [options] source.wky
still [options] project-directory
still [options] --manifest path/to/wky.toml
```

## Choose a command

| Task | Command |
| --- | --- |
| Build a program | `still source.wky -o program` |
| Check the regular MIR build without linking | `still --check source.wky` |
| Prove source contracts | `still --verify-contracts source.wky` |
| Generate a Lean challenge from source | `still --emit-lean-challenge Challenge.lean spec.wky` |
| Check an existing Lean challenge and solution | `still --qed-leaf --qed-challenge Challenge.lean --qed-candidate Solution.lean` |
| Verify the binding between an existing object and certificate | `still --vcc-verify-obj unit.o --vcc-verify-cert Cert.lean` |

Regular builds and source verification use MIR. Use `--check-mir`
for the verifier alone. `--build-mir` is a compatibility spelling for
requesting a build. Artifact-only checks take existing files directly.
[MIR stages](mir.md#inspect-a-stage-of-compilation) ·
[Artifact checks](verification.md#check-existing-artifacts)

## Default build outputs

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

With any of `--emit-obj`, `--emit-bc`, `--emit-ir`, `--emit-deps` or
`--emit-interface`, the driver skips unnamed default intermediate files.
Use `-c` when you want only artifacts. [Separate compilation](projects-and-modules.md)
has examples combining outputs and runtime modes.

## Checks and source tools

| Option | Effect |
| --- | --- |
| `--check` | Run the normal compilation checks, including applicable source contracts, without writing build outputs or invoking the linker. |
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

## Optimization and instrumentation

| Option | Effect |
| --- | --- |
| `-O0` through `-O3` | Set the LLVM optimization level. |
| `-g` or `--debug` | Emit source debug metadata. Bounds checks use the policy below. |
| `--lto` | Request link-time optimization in the normal build. |
| `--pgo-gen[=<file>]` | Build with instrumentation. Set `LLVM_PROFILE_FILE` when running the program to select the profile path. |
| `--pgo-use=<file>` | Build using merged profile data. |
| `--bounds-check=<safe\|always\|never>` | Select how the default backend emits ordinary array and slice checks. |
| `--optimization-report[=<file>]` | Emit static IR facts in JSON. The default path is `optimization.json`. |

See [optimization and benchmarks](performance-guide.md) for a profile use
example. [MIR commands](mir.md) and [verification commands](verification.md)
use separate checks and options.
