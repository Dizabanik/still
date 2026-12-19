# Whisky

[![CI](https://github.com/Dizabanik/still/actions/workflows/tests.yml/badge.svg)](https://github.com/Dizabanik/still/actions/workflows/tests.yml)
[![License: Apache 2.0](https://img.shields.io/badge/license-Apache%202.0-blue.svg)](LICENSE)

Whisky is an experimental low-level systems language built for deterministic
ownership and anti-gaming formal verification. Its compiler, **still**, is written
in C using LLVM 21. Whisky source files use **`.wky`**. The language targets
direct raw-pointer control with zero GC, zero hidden reference counting, zero
hidden copy-on-write, no Rust-style `<'a>` lifetime generics, and no viral
region parameters.

Whisky is mid-turnaround onto a clean-slate architecture centered on a flat,
typed **`wky_mir`** intermediate representation behind the frontend:

- **Deterministic ownership and origin sets:** single `owner<T>` (exact layout,
  field-level partial moves, lexical auto-drop, explicit `try_clone()`),
  second-class `read`/`mut`/`take` parameter modes (`readonly` / `noalias`),
  and first-class `view` types (including heap-allocated `Vec<TokenView>`) with
  compiler-inferred monotone origin sets and `from(...)`/`holds(...)`/`slot(k)`
  boundary contracts—lowered directly to descriptor-free LLVM 21 IR.
- **Anti-gaming contract enforcement:** `@boundary` functions carry strict
  default Assurance Tuples (`@deterministic`, `@total`, `@effects(pure)`,
  `@no_abort`, `@fallible_alloc`, `@strong_fault_rollback`, `@space(c1,c2,c0)`).
  `--strict-cert` rejects transitive `@draft`, `unsafe`, unverified FFI,
  `@abort_on_oom`, and expired `@experiment` declarations, while Z3-backed
  dual-anchor delta checks verify exact bidirectional contract changes in a
  20-node Primitive Delta DSL and render PR Delta Cards.
- **Optional project separation:** `wky.toml` manifests are recommended for
  separating locked `*-spec` and fluid `*-impl` packages, and remain optional
  so single-file `.wky` builds need no manifest.

The `wky_mir` pipeline, descriptor-free backend, `--strict-cert` hygiene gate,
and dual-anchor `delta_check` are implemented alongside the existing language
tests. Day-one genesis uniqueness/stub refutation, sealed `Fault<Oom>`/`Fault<Io>`,
post-O3 ARM64/x86-64 machine gates, proof certificates, Alive2 translation
validation, deterministic CI metering, and hardened OS-thread concurrency are
next. See [IMPLEMENTATION.md](IMPLEMENTATION.md) for current coverage and
remaining work.

## Build

Requirements: LLVM/Clang **21**, CMake **3.28+**, a C11 compiler, Python **3.9+**,
and a POSIX host. CI covers Ubuntu 24.04 x86-64 and macOS 15 ARM64. **Z3** is
required for dual-anchor contract delta checks (`--anchor-base` /
`--anchor-release`). Rust is required only for the comparison benchmarks.

```sh
git clone --recurse-submodules https://github.com/Dizabanik/still.git still
cd still
```

On macOS, install the toolchain and use Apple's compiler for the sanitized C tests:

```sh
brew install llvm@21 cmake ninja
export PATH="$(brew --prefix llvm@21)/bin:$PATH"
export CC=/usr/bin/clang
```

On Ubuntu, install LLVM 21 from the [official LLVM packages](https://apt.llvm.org/)
and put `/usr/lib/llvm-21/bin` first on `PATH`. Detailed instructions, binary
release requirements, and installation options are in [INSTALL.md](INSTALL.md).

```sh
cmake -S . -B build-cmake -G Ninja -DCMAKE_BUILD_TYPE=Release
cmake --build build-cmake --parallel
ctest --test-dir build-cmake --output-on-failure --parallel 2
```

Already cloned without submodules? Run `git submodule update --init --recursive`.
CMake and Make generate all embedded runtimes with the selected LLVM toolchain;
no generated bitcode header needs to be committed.

## Try Whisky

[examples/hello.wky](examples/hello.wky):

```wky
fn i32 main() {
    owner<i64> numbers = own(2);
    numbers[0] = 20;
    numbers[1] = 22;
    ref<i64> view = ref_of(numbers);
    stable(view) {
        println("{view[0] + view[1]}");
    }
    return 0;
}
```

Explicit declarations put the type first: `int x = 10;`,
`owner<i64> numbers = own(2);`, or `ref<i64> view = ref_of(numbers);`.
Use `let k = 10;` to infer a binding's type from its initializer. Multiple
bindings work too: `let x = 2, y = 10;`.
See [ownership and typed errors](docs/language-guide/memory-and-errors.md) for
`option<T>`, `result<T,E>`, `try(...)`, and explicit raw access.

```sh
./build-cmake/still examples/hello.wky -o build-cmake/hello
./build-cmake/hello             # prints 42
./build-cmake/still --check examples/hello.wky
./build-cmake/still --check-mir path/to/file.wky
./build-cmake/still --build-mir path/to/file.wky -o build-cmake/out
./build-cmake/still --strict-cert --anchor-base base.wky --delta-file change.wdelta path/to/file.wky
./build-cmake/still --help
```

The compiler currently writes `output.bc`, `output.ll`, and `output.o` in the
working directory. Tests and benchmarks isolate these outputs in temporary
directories. The formatter writes formatted source to stdout; use
`--format-check` to check without rewriting a file.

## Tests and measurements

[tests/README.md](tests/README.md) explains output, rejection, trap, and IR
contracts. CTest runs strict language checks at O0/O2/O3, ASan/UBSan runtime
checks, compiler tooling, and the harness itself.

```sh
# All CI benchmark correctness gates; requires rustc on PATH.
bash scripts/ci/verify_benchmarks.sh build-cmake

# Actual measurements: run on an idle machine, separate from CI.
python3 scripts/bench.py --still build-cmake/still \
  --runs 9 --warmups 2 --json build-cmake/bench.json
```

Benchmarks rebuild every implementation, verify against independent oracles,
and record samples and toolchains. Hosted CI checks correctness and safety
counters, without speed thresholds. See [bench/README.md](bench/README.md)
for workload policies and measurement limits.

## Repository

| Path | Contents |
| --- | --- |
| `src/frontend/`, `src/backend/` | Parser, semantic checks, and LLVM lowering (including `mir_to_llvm.c`) |
| `src/mir/` | Flat typed `wky_mir`, ownership, origin sets, auto-drop, hygiene, and hashing |
| `src/verify/` | Z3-backed dual-anchor exact delta checker and PR Delta Card renderer |
| `src/driver/`, `src/support/`, `include/still/` | Driver, optional `wky.toml` loader, shared support, and compiler interfaces |
| `src/runtime/` | Embedded I/O and legacy debug/FFI managed memory runtimes |
| `timbr/` | Pinned diagnostics library submodule |
| `tests/` | Executable contracts, `tests/mir/` verifier tests, and future acceptance specs |
| `bench/`, `scripts/` | Matched workloads, independent oracles, and tooling |
| `.github/` | Linux/macOS CI, verified releases, and contribution templates |

[CONTRIBUTING.md](CONTRIBUTING.md) covers changes and validation.
[CODE_STYLE.md](CODE_STYLE.md) defines naming and code conventions.
[Source architecture](docs/compiler-and-toolchain/source-architecture.md) maps
the compiler modules and their dependency boundaries.
[.github/REPOSITORY_SETUP.md](.github/REPOSITORY_SETUP.md) documents the required
GitHub check and the tagged release process.

## License

Whisky is licensed under [Apache 2.0](LICENSE). Attribution is in [NOTICE](NOTICE).
The timbr dependency retains its [MIT license](third_party/timbr.LICENSE).
LLVM and Clang are external dependencies and are not bundled in release archives.
