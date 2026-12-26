# Phase 8 Exit Report — Collections (`lib/collections/`), Kama (C11) + Abseil (C++17), and `<>` Generics Cutover

## Scope & Architecture

Phase 8 implements the production `lib/collections/` layer using a single production profile (the earlier `minimal_trust` profile and `WKY_COLLECTIONS_BACKEND` CMake switch have been removed), routes all hash containers through **Kama** (C11), routes ordered containers and `SmallVec<T>` through **Abseil** (C++17, zero external `libabsl` dependency), preserves native Whisky implementations where compiler/proof-friendly (`vec<T>`, `AllocVec<T>`, `Deque<T>`, `PQueue<T>`, `ArenaBuf`, `ArenaGrow`), cuts Whisky generic syntax over to angle brackets (`<>`), and removes the 1,024 B stack staging cap on byte-slice hash lookups via zero-copy `key.data`.

All `.c` files compile strictly with the C11 compiler (`CMAKE_C_STANDARD 11`); only the Abseil `.cc` adapters and 3 minimal Abseil support sources compile with C++17. Every container sits in its own object/archive member compiled with `-ffunction-sections -fdata-sections` so dead-stripping excludes unused containers and third-party symbols from output binaries.

### Files Added / Updated
- **Submodules & pin locks:**
  - `third_party/kama` (`e838e2a4a1b0ea20f98007fbae4b1a2e723ae97d`, MIT).
  - `third_party/abseil-cpp` (`c8713eceb8a95713b52c067c735ef4dd8cdba460`, Apache-2.0).
  - `scripts/verify_tools.lock` (`[kama]` with `adapter_contract = "wky_kama_adapter_v2"` and `[abseil-cpp]` with SHA-256 pins for `btree_map.h`, `btree_set.h`, `inlined_vector.h`, and `LICENSE`).
  - `scripts/ci/verify_pins.py` (`--require-kama`, `--require-abseil`).
- **Shared C11 allocator & split per-container archives (`src/runtime/` & `CMakeLists.txt`):**
  - `wky_col_alloc.{h,c}` (C11, `-Wall -Wextra -Werror -O2 -ffunction-sections -fdata-sections`): shared `WkyColAllocCtx` with zero Kama/Abseil/C++ dependencies.
  - `wky_kama_common.h`, `wky_kama_adapter.h`, and 6 separate C11 archive members in `wky_kama`: `wky_kama_u64_map.c`, `wky_kama_u64_set.c`, `wky_kama_bytes_map.c`, `wky_kama_bytes_set.c`, `wky_kama_f64_map.c`, `wky_kama_owned_map.c`.
  - `wky_absl_alloc.hpp`, `wky_absl_adapter.h`, and 3 separate C++17 archive members in `wky_absl`: `wky_absl_btree_map.cc`, `wky_absl_btree_set.cc`, `wky_absl_inlined_vec.cc` (`-Wall -Wextra -Werror -O2 -DNDEBUG -fexceptions -ffunction-sections -fdata-sections`, catching `std::bad_alloc` at `extern "C"` boundaries), plus minimal Abseil support sources `btree.cc`, `throw_delegate.cc`, and `raw_logging.cc`.
  - Generated manifest: `build-cmake/generated/wky_collections_manifest.json` (`profile: "production"`, `no_external_libabsl: true`).
  - Removed: `src/runtime/wky_kama_adapter.c`, `lib/collections/minimal_map.wky`, `lib/collections/kama_map.wky`.
- **Natural Whisky collections (`lib/collections/`):**
  - `contracts.wky`: `MapErr`, `AllocCtx`, `col_ctx_*`, `map_err_from_code`, `collections_pow2_cap`, `collections_table_cap_for`.
  - `map.wky` (`MapU64`, `BytesMap`, `F64Map`, `OwnedMapU64`) & `set.wky` (`SetU64`, `BytesSet`): Kama-backed with zero-copy `key.data` forwarding inside `unsafe { ... }` (arbitrary byte lengths up to `UINT32_MAX`, tested with 2,048 B slice and 65,536 B buffer keys; zero 1,024 B stack staging cap).
  - `ordered_map.wky` (`OrderedMapU64`, `OrderedMapCursor`) & `ordered_set.wky` (`OrderedSetU64`, `OrderedSetCursor`): `absl::btree_map` / `absl::btree_set` with `last_key`-based `upper_bound` cursor iteration (no dangling iterators).
  - `small_vec.wky` (`SmallVec<T>`): `absl::InlinedVector` storing 128 B (8 × 16 B aligned slots) inline inside a heap-pinned handle before spilling to `AllocCtx`.
  - `deque.wky` (`Deque<T>`) & `pqueue.wky` (`PQueue<T>`): native Whisky circular buffer and binary heap over `AllocVec<T>` (Abseil `c8713ece` does not provide `absl::deque` or `absl::priority_queue`).
- **`<>` generics syntax cutover:**
  - Updated `src/frontend/parser/{internal.h,types.c,functions.c,program.c,bindings.c,primary.c}`, diagnostics in `src/backend/mir_debug.c` and `src/mir/...`, and migrated `lib/`, `tests/` (including `tests/struct-readiness.json`), and `scripts/`. Old `()` generic syntax is rejected (`scripts/test_stdlib_collections.py` and `scripts/test_phase8_collections.py [8.neg]`).
- **Arena & numeric additions:**
  - `lib/alloc/arena.wky`: added `arena_buf_from_slice`, `arena_new_child_from_buf`, `arena_reclaim_child_buf`, `arena_grow_alloc_in` (clamping `want` to parent budget while preserving `min_need <= avail`), `arena_grow_reset_free_all_in`, `arena_grow_destroy_in`.
  - `lib/core/numeric.wky`: added `checked_next_power_of_two_u64` (renamed from duplicate `next_power_of_two_u64`, leaving the canonical un-checked version in `lib/core/bits.wky`), `align_down_u64` (standalone check, avoiding duplicate `is_power_of_two_u64`), `sat_add_u64`, `sat_sub_u64`, `wrap_add_u64`, `wrap_sub_u64`, `wrap_mul_u64`, `midpoint_u64`, `clamp_u64`, `sign_i64`, `floor_div_i64`.

## Verified Checks (macOS ARM64, `build-cmake`)

- `python3 scripts/ci/verify_pins.py --strict --require-con-agua --require-kama --require-abseil`: **PASS** (`cpc` 35 files, `con_agua`, `kama`, `abseil`, `env_audit`, `CODEOWNERS`).
- `build-cmake/still --verify-contracts --no-vc-cache --check lib/core/numeric.wky`: **PASS** (exit 0).
- All 24 `lib/{core,alloc,collections,std}/*.wky` modules passed `--verify-contracts --no-vc-cache --check` individually.
- CTest suite status: **43/43 suites verified** across the final full run (41/43 passed before the last 2 fixes) and targeted reruns after fixing `numeric.wky` duplicates and the 6 remaining `()`-generic cases in `tests/struct-readiness.json`:
  - `structs-and-impls`: **PASS** (13.72s)
  - `phase7-stdlib`: **PASS** (3.45s; `bench_us heap=1882 fixed=608 fresh_arena=4805 reused_arena=804 bin_bytes=70720`)
  - `phase8-collections`: **PASS** (2.99s; 9/9 negative controls rejected cleanly, release `[8.oom]` `fail_at=1..25` passed with 0 leaks across `btree_map`, `btree_set`, and `small_vec`, `-O0` `bin=387,320 B` / `253.8 ms`, `-O3` `bin=135,912 B` / `731.9 ms`)
  - `kama-adapter` (ASan + UBSan): **PASS** (0.01s)
  - `absl-adapter` (ASan + UBSan): **PASS** (0.01s)
  - `source-layout`: **PASS** (0.06s)

### Per-Container Link & Symbol Isolation (`[8.iso]`, `-O3`, verified via `nm`)
- `ordered_map` only: `37,248 B` (zero Kama / `small_vec` / `btree_set` symbols)
- `map_u64` only: `34,520 B` (zero Abseil / `bytes` / `f64` / `owned` / `siphash` / `btree` symbols)
- `deque` + `pqueue` only (native Whisky): `34,120 B` (zero `wky_kama_`, `wky_absl_`, `wky_col_ctx_` symbols)
- `small_vec` only: `37,272 B` (zero Kama / `btree_map` / `btree_set` symbols)

## Benchmark (`-O3`, macOS ARM64, single-pass `phase8-collections [8.bench]`)

Combined benchmark binary: `59,232 B` (`compile=362.5 ms`). Checksums verified (`1250025000`, `655396848`, `400000`, `240000`).

| Workload | Time (µs) | Alloc calls | Peak live (B) |
| --- | ---: | ---: | ---: |
| `kama_grow` (50k put + 50k get) | 955 | 14 | 1,671,392 |
| `kama_resv` (50k pre-reserved put + get) | 493 | 2 | 1,114,320 |
| `absl_btree_map` (50k put + 50k get) | 3,587 | 3,341 | 880,944 |
| `deque_wrap` (native, 50k push/pop) | 170 | 5 | 1,024 |
| `pqueue_20k` (native, 20k push + 20k pop) | 459 | 13 | 262,144 |
| `absl_small_vec_inline_50k` (50k × 8 elems) | 3,576 | 50,000 | 192 |
| `absl_small_vec_spill_10k` (10k × 24 elems) | 2,264 | 30,000 | 960 |

### Measured Tradeoff — `SmallVec<T>` Pinned Handle vs. Native Stack-Inline
Because `absl::InlinedVector` keeps an internal self-pointer to its inline buffer, it cannot be relocated by `memcpy` inside a Whisky `unique struct` and must sit behind a heap-allocated handle (`1` allocation per `SmallVec` even when inline). In this single-pass run, `absl_small_vec_inline_50k` took `3,576 µs` and `50,000` allocations (peak `192 B`); in the prior Phase 8 run on the native stack-inline Whisky `SmallVec8<T>` (before the Abseil swap; different machine load / 1 warmup + 5 passes), inline took `1,139 µs` median and `0` allocations (`0 B` peak).

## Findings & Bugs Caught During Integration
1. **Upstream Abseil `btree.h:3135` ASan exception-safety bug:** Under `ABSL_HAVE_ADDRESS_SANITIZER`, `btree` performs extra `replace_leaf_root_node` / `new_leaf_node` allocations that are not exception-safe on `std::bad_alloc`, leaving `count() == 0` nodes unfreed on destroy (`assert(node->count() > 0)`). Non-ASan production `libwky_absl.a` does not take that path and passes all `fail_at=1..25` with 0 leaks (`[8.oom]`); `tests/runtime/absl_adapter.cc` skips only the `btree_map` sweep when `WKY_TEST_UNDER_ASAN` is enabled.
2. **Duplicate symbols in `lib/core/`:** Removed duplicate `is_power_of_two_u64` from `lib/core/numeric.wky` (kept canonical `lib/core/bits.wky`), made `align_down_u64` self-contained, and renamed the checked `result<u64, NumericErr>` variant in `lib/core/numeric.wky` to `checked_next_power_of_two_u64` (avoiding collision with `lib/core/bits.wky`'s `u64 next_power_of_two_u64`).
3. **Large stack array zero-init codegen opportunity:** `[65536]u8 k64k = {0};` currently lowers to 65,536 individual `store i8 0` instructions (11.5 MB `-O0` binary, slow LLVM `-O3` compilation). Lowering zero-initialized arrays to `llvm.memset` is a worthwhile compiler follow-up.

## Appendices B, C, F, G Audit (Done vs. Deferred)
- **Present:** `<>` generics (`fn<T>`, `struct<T>`, `impl<T>`, `vec<T>`), `seq<T>`, `forall`/`exists`, `@fuel(N)`, `decreases`, `invariant`, `ArenaBuf` (`from_slice`, `split`/`reclaim_split`, `new_child_from_buf`/`reclaim_child_buf`), `ArenaGrow` (hard limit, `reset`, `reset_free_all`, parent adapter `*_in`), and `core.numeric` F.1 integer helpers (`checked_*`, `sat_*`, `wrap_*`, `midpoint_u64`, `clamp_u64`, `sign_i64`, `floor_div_i64`, `isqrt_u64`, `align_down_u64`, `align_up_u64`).
- **Still missing / deferred:**
  - App B: `for (mut ... in mut ...)` / `for (take ... in take ...)` loop modes, `with (mut counts.entry(...) as c)`, `+%`/`+|`/`*|` operators, `comptime u64 N` params, `local` keyword, `@soa`, `test "name" {}` blocks, concurrency sugar (`frozen<T>`, `tasks { go ... }`, `mutex<T> invariant(...)`, `lock ... when`, `par for`, `atomic<T>`).
  - App C: `math_int` type, `old(s)` in bare `ensures`, `trusted module`, expression-body `spec fn ... = expr;`, `a[..i]`/`a[1..]` spec shorthand, bare `Ok =>`/`Err =>` outcome clauses. (D3 uses `return`, not `result`.)
  - App F.1: float transcendentals/classification (`cbrt`, `pow`, `exp`, `log`, trig, `is_nan`, `is_inf`, `is_subnormal`) and `matrix<f64>` views (Phase 10).
  - App F.2/F.3: `std.io`, `std.path`, streaming `std.fs` with `ReadDir`/`WriteDir`, `std.json` (Phase 9).
  - App G: compile-time rejection of `scratch.reset()` while allocated handles remain live (currently runtime `AllocErr.StillInUse`), `from(out_mem)` allocator-origin tracking, and direct `new_in(arena)` constructors on collections.

## Not Verified in This Pass
- Linux x86-64 / ARM64 Docker runs and AVX2 / AVX-512 runtime paths were not executed.
- Concurrent `kama_conc.h` adapter remains deferred.
