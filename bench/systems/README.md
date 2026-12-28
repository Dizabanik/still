# Systems Microbenchmarks (Whisky vs C++20 vs Rust)

Reproducible suite comparing Whisky (`still -O3 --target-cpu=native`), C++20 (`clang++ -std=c++20 -O3 -march=native -ffp-contract=off`), and Rust (`rustc --edition=2021 -C opt-level=3 -C target-cpu=native -C codegen-units=1 -C panic=abort -C overflow-checks=no`) using internal monotonic timers and exact checksum verification across all 3 languages.

## Run

```bash
python3 bench/systems/run_bench.py build-cmake/still
```

Each binary is warmed up once, then measured across 7 consecutive runs reporting median milliseconds and exact checksum parity.

## Workloads

- `simd_dot_f32x8` — 65,536-element `f32` dot product × 2,000 reps using Whisky `f32x8` SIMD
- `simd_newline_count` — 1 MiB byte scan × 200 reps using `for (u8xN chunk, live in text)`
- `simd_grayscale_rgb` — 65,536 RGB pixels × 500 reps using `unzip3<u8x16>` (C++20 uses `#ifdef __ARM_NEON` `vld3q_u8`)
- `hashmap_u64_mixed` — 100k inserts, 200k lookups, and 50k removals on `std.map<u64, u64>` vs `std::unordered_map<uint64_t, uint64_t>` vs `std::collections::HashMap<u64, u64>`
- `parse_u64_csv` — 200k decimal `u64` values × 10 reps
- `matmul_f64_128` — 128×128 `f64` matrix multiplication (`ikj` order) × 30 reps
- `sort_wide_struct_200k` — unstable sort of 200,000 32-byte structs (`std.algo.sort_by` BlockQuicksort vs `std::sort` vs `slice::sort_unstable_by_key`)

## Measured Results (macOS Apple M4 Pro ARM64, `-O3`, native CPU, 7 runs)

| Benchmark | Whisky ms | C++20 ms | Rust ms | w/cpp | w/rs | Checksum |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `simd_dot_f32x8` | 10.50 | 10.55 | 10.78 | 1.00 | 0.97 | OK |
| `simd_newline_count` | 7.07 | 23.52 | 24.68 | 0.30 | 0.29 | OK |
| `simd_grayscale_rgb` | 1.40 | 1.40 | 18.96 | 0.99 | 0.07 | OK |
| `hashmap_u64_mixed` | 2.57 | 2.33 | 3.17 | 1.10 | 0.81 | OK |
| `parse_u64_csv` | 19.88 | 23.81 | 19.91 | 0.83 | 1.00 | OK |
| `matmul_f64_128` | 6.08 | 6.09 | 6.12 | 1.00 | 0.99 | OK |
| `sort_wide_struct_200k` | 3.96 | 7.60 | 3.91 | 0.52 | 1.01 | OK |

## Notes

- **`hashmap_u64_mixed`:** On macOS libc++, `std::hash<uint64_t>` is the unseeded identity function (`h(x) = x`), avoiding mixing cost on pre-multiplied keys. Whisky's `std.map<u64, u64>` uses an inline 64-bit word fast path backed by Kama SwissTable with full SplitMix64 hashing (`wky_kama` compiled at `-O3` plus an embedded branchless bitcode fast path `wky_kama_u64_fast_bc.h` with `KAMA_PREFETCH` that inlines `get_ptr`/`put`/`pop` without dead `options.hash`/`options.equal` indirect calls), and Rust's `HashMap` uses SipHash-1-3.
- **`sort_wide_struct_200k`:** Uses hoisted `off_l`/`off_r` buffers, 32-element branchless BlockQuicksort blocks with pairwise swaps, and a 48-element insertion cutoff for `sizeof(T) > 16` (`4.13 -> 3.96 ms`, `0.52x` C++20, `1.01x` Rust).
- **`simd_grayscale_rgb`:** Rust's scalar reference loop does not auto-vectorize the stride-3 RGB deinterleave into `ld3`/`vld3q_u8`, whereas Whisky emits `ld3` via `unzip3<u8x16>` and C++20 uses explicit ARM NEON `vld3q_u8`.
- **Linux x86-64:** Verified functionally in Docker (`still-ci-llvm21-x86-local:latest`, Ubuntu Clang 21.1.8, `-DSTILL_NATIVE_CPU=OFF`) with exact checksum parity across all 7 workloads; emulated amd64-on-arm64 timings are not reported as native numbers.
