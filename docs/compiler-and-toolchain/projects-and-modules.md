# Projects, separate compilation, and reproducible builds

## Isolated outputs and depfiles

By default (legacy mode), `still` writes `output.bc`, `output.ll`, and `output.o`
into the current working directory. Pass any explicit artifact option to isolate
outputs so concurrent builds in the same directory never overwrite shared files:

- `--emit-obj <path>`: write the native object file to `<path>`.
- `--emit-bc <path>`: write LLVM bitcode to `<path>`.
- `--emit-ir <path>`: write LLVM IR to `<path>`.
- `--emit-deps <path>`: write a Make/Ninja depfile listing the entry file and
  all transitively imported `.wky` files (escaping spaces, `\`, `#`, and `$`).
- `--emit-interface <path>`: write a JSON module interface summary containing
  `still_version`, `target`, `source_hash` (SHA-256 of expanded source),
  `runtime`, `dependencies`, `public_functions` (with `c_abi`, `unsafe`,
  return/parameter types), `public_structs`, and `public_enums`.
- `--emit-c-header <path>` / `--emit-cpp-header <path>`: write C/C++ headers
  and C++17 `namespace wky` facades for `@c_abi` exports.

When linking an executable or library with isolated flags and no `--emit-obj`,
the driver emits the intermediate object into a unique temporary directory and
removes it after linking.

## Separate compilation and shared runtime identity

The default `--runtime-mode=embed` embeds and internalizes `wky_memory.c` and
`wky_runtime.c` inside each compiled module for single-module specialization.

When linking multiple separately compiled Whisky libraries into one binary,
compile each library with `--runtime-mode=external` and link a single copy of
`libwky_runtime.a` (or `libwky_runtime_metrics.a` when using `--memory-metrics`).
All linked Whisky objects then share one descriptor pool, generation counter,
allocation registry, and stdout buffer. `wky_trap` uses `linkonce_odr` linkage so separate Whisky objects link without duplicate symbol collisions while keeping the standard calling convention.

## CMake consumer workflow

After `cmake --install <build> --prefix <prefix>`, the install tree provides:

- `bin/still`, `bin/still-import-header`, `bin/cpp_class_bindings.py`
- `lib/libwky_runtime.a`, `lib/libwky_runtime_metrics.a`
- `include/whisky/wky_memory.h`
- `share/whisky/std/{text,fs,math}.wky`

```cmake
add_custom_command(
    OUTPUT ${CMAKE_CURRENT_BINARY_DIR}/math_wky.o ${CMAKE_CURRENT_BINARY_DIR}/math_wky.h
    COMMAND ${STILL_EXECUTABLE} -O2 --runtime-mode=external
        --emit-obj ${CMAKE_CURRENT_BINARY_DIR}/math_wky.o
        --emit-deps ${CMAKE_CURRENT_BINARY_DIR}/math_wky.d
        --emit-interface ${CMAKE_CURRENT_BINARY_DIR}/math_wky.iface.json
        --emit-c-header ${CMAKE_CURRENT_BINARY_DIR}/math_wky.h
        -c ${CMAKE_CURRENT_SOURCE_DIR}/math.wky
    DEPFILE ${CMAKE_CURRENT_BINARY_DIR}/math_wky.d
    DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/math.wky)
```

## Header-binding cache

Pass `--cache-dir <dir>` to `still-import-header`. The cache key hashes
`generator_version`, compiler path and version, target triple, language,
standard, `-I`/`-D`, `--cpp-errors`, selected declarations, and the SHA-256 of
every transitive `#include` reported by Clang `-M -MT wky`. Editing any
transitive header invalidates the entry automatically; `--metadata` records
`transitive_headers`, `cache_key`, and `cache_hit`.

## Tooling and optimization reports

- `--symbols <file.wky>`: prints JSON symbol inventory (`function`, `struct`,
  `union`, `field`, `method`, `enum`, `variant`, `alias`, `const`, `global`)
  with real source file, line, and column without writing artifacts or linking.
- `--definition <[file:]line:col> <file.wky>`: resolves the identifier at the
  given location to its declaration (local or top-level) as JSON.
- `--optimization-report[=<file>]`: records static IR facts before and after
  optimization plus per-site `delta` counts (`tagged_instructions`,
  `conditional_branches`, `calls`). Use `--memory-metrics` and `mem_metric(...)`
  to measure actual executed checks and pins rather than inferring elimination
  from missing metadata tags.
