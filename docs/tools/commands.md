# The Still command line

[Whisky manual](../README.md) / [Building and shipping a program](../README.md#building-and-shipping-a-program)

For day-to-day use start with [`wky`](wky.md). Here we'll run
the compiler directly to see which choices the wrapper makes for us.

## Compile one file by hand

How much work does `wky build` ask the compiler to do for the
[hello program](../../examples/hello.wky)?

```sh
wky build --dry-run examples/hello.wky -o hello
still --verify-all --bounds-check=safe -O2 --asm-gate examples/hello.wky -o hello
./hello
```

The first line prints the command `wky` would use. The second keeps
the same proof, bounds, optimization and object checks. It leaves out
the wrapper's dependency and cache paths. The executable prints `42`.

A plain `still --check examples/hello.wky` checks a smaller set
of obligations. Adding `--verify-all` requests proofs even for
unannotated bodies. You can also
write `wky still --check examples/hello.wky`. Everything after `still`
goes directly to the compiler.

```text
still [options] source.wky
still [options] project-directory
still [options] --manifest path/to/wky.toml
```

`still --help` lists the options available in your build.

[Build outputs](#build-outputs-and-linking) · [Source tools](#source-tools) ·
[Optimization](#code-generation-and-instrumentation) · [Proofs](#contracts-and-compatibility) ·
[Release](#release-and-machine-code) · [Concurrency](#concurrency) · [Proof files](#independent-checkers)

## Check and build

A plain invocation builds a native executable. `--check` runs the
usual compiler checks without linking. When a diagnostic depends on a
concrete call or on the origin of a borrow, `--check-mir --emit-mir`
lets you see the representation used for that check.
`--verify-contracts` selects the source proof workflow, including when
you are requesting a separate MIR artifact. [MIR stages](../compiler/mir.md#reading-mir) · [Proof modes](../verification/modes.md)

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
unless `-c` or a standalone action applies. [Separate compilation](projects.md)
has examples combining outputs and runtime modes.

## Source tools

| Option | Effect |
| --- | --- |
| `--manifest <path>` | Use a particular [project file](projects.md). |
| `--validate-package <path>` | Validate a manifest and print its digest. |
| `--build-mir` | Select the default MIR pipeline explicitly. |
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
| `--diagnostic-format=text`, `--diagnostic-format=json` | Select [diagnostic output](diagnostics.md). `--diag-json` also selects JSON. |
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
| `--target-cpu=<cpu>`, `-march=<cpu>` | Select a CPU for code generation. Use `native` for the current host when the binary will run there. |
| `--simd-target=<feature>` | Choose native vector width and instruction feature. See [SIMD](../performance/simd.md#choose-a-target). |
| `--torch-ldflags` | Print native link flags for a build with LibTorch. |
| `--lto` | Request link-time optimization in the normal build. |
| `--pgo-gen[=<file>]` | Build with instrumentation. Set `LLVM_PROFILE_FILE` when running the program to select the profile path. |
| `--pgo-use=<file>` | Build using merged profile data. |
| `--bounds-check=<safe\|always\|never>` | Select how the default backend emits ordinary array and slice checks. |
| `--optimization-report[=<file>]` | Emit static IR facts in JSON. The default path is `optimization.json`. |

See [optimization and benchmarks](../performance/measurement.md) for a profile use
example. [MIR commands](../compiler/mir.md) and [verification commands](#contracts-and-compatibility)
use separate checks and options.

## Contracts and compatibility

Start with [a small proof](../verification/intro.md). Use [the inventory](../verification/review.md#read-the-inventory)
to find out which properties were checked for each function.

| Option | Effect |
| --- | --- |
| `--verify-all` | Request trap freedom and termination across non-extern functions, respecting `@partial` for termination. |
| `--verify-inventory`, `--explain-facts` | Report proof coverage or show inferred facts and their origins. |
| `--explain-contracts` | Show [inferred helper conditions](../verification/inference.md), writes, callers and retained guards. |
| `--reinstate-checks` | Keep proof-based checks for comparison with the optimized program. Verification still runs. |
| `--draft` | Keep runtime checks and disable proof-based trap removal. |
| `--strict-cert` | Apply strict policy and require independent checking of applicable proofs. |
| `--today YYYY-MM-DD` | Fix the date for checking experiment expiry. |
| `--no-vc-cache`, `--vc-cache-dir=<path>`, `--vc-cache-stats` | Disable, relocate or report on the per-function [proof cache](../verification/modes.md#inspect-proof-evidence). |
| `--migrate-contracts` | Print a migration of legacy postconditions to explicit `@contract_v2`. |
| `--check-genesis`, `--genesis-file <file.wgen>` | Check a specification and optionally supply a projection of the intended domain. |
| `--anchor-base <file.wky>`, `--anchor-release <file.wky>` | [Compare contracts](../verification/compatibility.md) against a base or a release. |
| `--delta-file <file.wdelta>` | Declare the exact change allowed in an anchor comparison. |
| `--spec-bind <spec.wky>` | Bind a separate specification to implementation MIR. |
| `--vir-check`, `--vir-math-int` | Use [Vir](../compiler/vir.md), optionally selecting its linear mathematical-integer fragment. |
| `--interp-func <name>`, `--interp-args <csv>` | Evaluate a supported function with comma-separated integer arguments in the MIR interpreter. |

## Release and machine code

See [release policy](../verification/release.md) for a complete invocation.

| Option | Effect |
| --- | --- |
| `--release` | Combine strict certificates, whole-program verification, policy and the assembly gate without cache reuse. |
| `--release-policy <toml>`, `--emit-release-manifest <file>` | Read release constraints and write the resulting evidence for an artifact. |
| `--emit-c-shells <file.c>` | Generate C entry wrappers. |
| `--asm-gate`, `--asm-gate-obj <file.o>` | Inspect the generated machine code or check an existing object separately. |
| `--max-stack-bytes <n>` | Set the default stack budget in bytes (65536 by default). |
| `--forbid-entry-traps` | Reject release entry wrappers that can reach the precondition trap. |
| `--check-ct`, `--check-dit` | Request the instruction scan for all checked symbols or require ARM64 DIT setup. |

## Concurrency

See [concurrency checks](../concurrency/checks.md) for the modeled properties.

| Option | Effect |
| --- | --- |
| `--check-concurrency` | Check modeled lock order, progress, linearizability and sharding. |
| `--sanitize-thread` | Request ThreadSanitizer instrumentation. Link the sanitizer runtime separately. |
| `--meter-mesi <function>` | Run the cache coherence model. |
| `--mesi-cores <n>`, `--mesi-ops <n>`, `--mesi-seed <n>` | Set the core count (4), operations per core (256) and random seed. |
| `--mesi-min-scaling <f>`, `--mesi-max-skew <f>`, `--mesi-no-false-sharing` | Set limits on scaling and shard skew or reject false sharing. |

## Independent checkers

The [certificate guide](../verification/certificates.md) describes the tool dependencies and proof tiers.

| Option | Effect |
| --- | --- |
| `--check-alethe <proof>`, `--alethe-problem <smt2>`, `--require-carcara` | Check Alethe, supply the matching problem and optionally require Carcara. |
| `--check-cpc <proof>`, `--cpc-problem <smt2>`, `--cpc-sig <file>`, `--require-ethos` | Check CPC against a problem and signature. Require Ethos and its signature to be present with the last flag. |
| `--lean-fallback=off`, `auto` or `require` | Select [Lean fallback](wky.md#will-i-need-lean) for recursion and induction. Direct Still defaults to `off`. `--auto-lean` selects `auto`. |
| `--no-lean-cache` | Disable reuse and writing of Lean proof receipts. |
| `--emit-lean-model <file>` | Extract [pure Lean definitions](../verification/lean-model.md) from supported MIR. |
| `--verify-lean-model <proof>` | Generate the model and check a Lean proof against it. Can be combined with `--emit-lean-model`. |
| `--lean-model-cache <dir>` | Select a directory for Lean proof receipts, fallback models and stubs. |
| `--emit-lean-challenge <file>`, `--only-lean-shards` | Export a Lean challenge, optionally limited to `@proof_shard(lean)` functions. |
| `--qed-leaf`, `--qed-tier <tier>` | Run the Lean release checks at L0, L1 (default) or L2. |
| `--qed-challenge <file>`, `--qed-candidate <file>` | Supply the locked challenge and candidate source. |
| `--qed-challenge-module <name>`, `--qed-candidate-module <name>` | Identify compiled Lean modules for comparison and audit. |
| `--qed-search-path <dirs>`, `--qed-env-audit <script>` | Supply a colon-separated Lean search path and an environment audit script. |
| `--qed-pins <file>`, `--qed-cpc-sig <file>`, `--qed-axioms <file>` | Supply the pin manifest, pinned signature and axiom report. |
| `--require-external-checkers` | Fail if required external checkers are missing. |
