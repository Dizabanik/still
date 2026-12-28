# Concurrency Microbenchmarks (Whisky vs C++20 vs Rust)

Reproducible suite comparing Whisky (`still -O3 --target-cpu=native`), C++20 (`clang++ -std=c++20 -O3 -march=native -pthread`), and Rust (`rustc -C opt-level=3 -C target-cpu=native`) across 16 atomic, contention, false-sharing, synchronization, and lock-free/wait-free workloads.

## Run

```bash
python3 bench/concurrency/run_bench.py build-cmake/still
```

Each binary is warmed up once, then measured across 7 consecutive runs reporting median throughput (`M ops/s`) and `p50`/`p99`/`p99.9` nanoseconds per operation. Note: with 7 samples, `p99` and `p99.9` both select the maximum sample.

## Workloads

- `atomic_counter_1t_acqrel` — 200,000 `fetch_add(1, acq_rel)` on 1 thread
- `atomic_counter_4t_acqrel` — 200,000 total `fetch_add(1, acq_rel)` across 4 threads
- `atomic_counter_4t_relaxed` — 200,000 total `fetch_add(1, relaxed)` across 4 threads
- `cas_contention_4t` — 100,000 total `compare_exchange_weak` increments across 4 threads
- `false_sharing_unpadded` — 2,000,000 total relaxed increments on adjacent `atomic<u64>` fields (2 threads)
- `false_sharing_padded` — 2,000,000 total relaxed increments on `@align(64)` / `alignas(64)` / `#[repr(align(64))]` fields (2 threads)
- `sharded_counter_4t` — 200,000 total relaxed increments on 4 cache-line-isolated shards (4 threads)
- `spsc_ring_1p1c` — 400,000 items through a capacity-1024 wait-free SPSC ring (1 producer, 1 consumer)
- `mpsc_queue_3p1c` — 150,000 items through a capacity-1024 Vyukov lock-free MPSC queue (3 producers, 1 consumer)
- `mpmc_queue_2p2c` — 150,000 items through a capacity-1024 Vyukov lock-free MPMC queue (2 producers, 2 consumers)
- `atomic_flag_4t_spin` — 4-thread spinlock contention using `atomic_flag`
- `atomic_bitset_4t` — 4-thread concurrent `atomic_bitset` updates and SWAR `find_first_set`
- `seqlock_read_heavy` — 1 writer + 3 readers (200,000 reads each, 32 B payload stored inline in the same 64 B cache line as `seq` for `sizeof(T) <= 32`)
- `atomic_stack_2p2c` — 150,000 items through a generation-tagged preallocated-pool Treiber stack (2 producers, 2 consumers; single 64 B-aligned allocation with separated `next[]` and payload arrays for `sizeof(T) <= 8`)
- `work_stealing_deque_1o3t` — 150,000 items through a Chase-Lev work-stealing deque (1 owner, 3 thieves)
- `concurrent_map_u64_mixed` — 200,000 mixed operations across 4 threads on a sharded concurrent `u64` map

## Measured Results (macOS Apple M4 Pro ARM64, `-O3`, native CPU, 7 runs)

| Benchmark | Whisky M ops/s (p50 / p99 ns/op) | C++20 M ops/s (p50 / p99 ns/op) | Rust M ops/s (p50 / p99 ns/op) |
| --- | ---: | ---: | ---: |
| `atomic_counter_1t_acqrel` | 643.09 (1.55 / 1.56) | 644.47 (1.55 / 1.63) | 644.47 (1.55 / 1.57) |
| `atomic_counter_4t_acqrel` | 189.39 (5.28 / 8.02) | 173.14 (5.78 / 5.86) | 152.42 (6.56 / 9.53) |
| `atomic_counter_4t_relaxed` | 157.36 (6.36 / 6.58) | 172.33 (5.80 / 6.45) | 159.36 (6.28 / 6.90) |
| `cas_contention_4t` | 34.53 (28.96 / 34.78) | 34.93 (28.63 / 31.14) | 33.73 (29.64 / 31.51) |
| `false_sharing_unpadded` | 342.17 (2.92 / 3.44) | 326.61 (3.06 / 5.83) | 321.36 (3.11 / 3.37) |
| `false_sharing_padded` | 1228.50 (0.81 / 0.84) | 1222.49 (0.82 / 0.83) | 1214.61 (0.82 / 0.84) |
| `sharded_counter_4t` | 1398.60 (0.71 / 1.42) | 1431.56 (0.70 / 0.74) | 1350.21 (0.74 / 0.76) |
| `spsc_ring_1p1c` | 75.76 (13.20 / 27.74) | 31.48 (31.77 / 49.73) | 56.47 (17.71 / 26.56) |
| `mpsc_queue_3p1c` | 11.75 (85.11 / 127.20) | 12.16 (82.23 / 101.64) | 10.89 (91.86 / 102.66) |
| `mpmc_queue_2p2c` | 11.26 (88.81 / 136.27) | 9.91 (100.89 / 115.54) | 12.78 (78.25 / 122.28) |
| `atomic_flag_4t_spin` | 39.22 (25.50 / 30.77) | 34.88 (28.67 / 36.01) | 38.77 (25.79 / 100.44) |
| `atomic_bitset_4t` | 526.32 (1.90 / 3.08) | 517.63 (1.93 / 3.32) | 424.93 (2.35 / 4.40) |
| `seqlock_read_heavy` | 17.25 (57.98 / 81.33) | 11.34 (88.20 / 175.14) | 14.76 (67.75 / 87.16) |
| `atomic_stack_2p2c` | 3.63 (275.17 / 282.66) | 3.06 (327.03 / 355.28) | 4.00 (249.75 / 266.20) |
| `work_stealing_deque_1o3t` | 12.68 (78.89 / 114.93) | 9.21 (108.54 / 137.14) | 13.00 (76.91 / 111.48) |
| `concurrent_map_u64_mixed` | 273.60 (3.65 / 9.01) | 203.20 (4.92 / 5.02) | 168.15 (5.95 / 6.03) |

## Notes

- **Native ARM64 LSE atomics:** Passing `--target-cpu=native` enables ARMv8.1+ LSE atomics (`ldaddal`/`casal`) across all three languages for an apples-to-apples comparison on Apple Silicon (`still` keeps `"generic"` as its portable default).
- **Key layout optimizations:**
  - `seqlock<T>`: stores payloads `<= 32` bytes inline as four `atomic<u64>` fields inside the same `@align(64)` cache line as `seq` (eliminating a separate heap allocation and second cache miss; `p50` dropped from `145.33` to `30.62–57.98 ns/op`).
  - `mpsc_queue<T>` and `mpmc_queue<T>`: single 64 B-aligned allocation packing `seq` (`+0`) and payload (`+16`), hoisted invariants, and aligned `u64*` loads/stores for `sizeof(T) == 8`.
  - `spsc_ring<T>`: aligned `u64*` loads/stores for `sizeof(T) == 8`.
  - `atomic_stack<T>`: single 64 B-aligned allocation separating `next[]` and 64 B-aligned payload array for `sizeof(T) <= 8` (eliminating false sharing between adjacent nodes), hoisted `slots_addr`, aligned `u64*` loads/stores, and `relaxed` link stores prior to `acq_rel` CAS (`p50` dropped from `351.31` to `262.41–275.17 ns/op`).
  - `atomic_bitset`: branchless SWAR `popcount64` + `ctz64` in `find_first_set`.
- **macOS P/E-core scheduling jitter:** 1P1C and spin-heavy microbenchmarks (`spsc_ring_1p1c`, `mpsc_queue_3p1c`, `atomic_flag_4t_spin`, `seqlock_read_heavy`) exhibit significant run-to-run scheduling variance across Apple Silicon P-cores and E-cores (e.g., C++20 `spsc_ring_1p1c` swings between `2.82` and `32.03 ns/op` across runs).
- **Linux x86-64:** All 16 workloads built and executed cleanly in Docker (`still-ci-llvm21-x86-local:latest`, Ubuntu Clang 21.1.8, `-DSTILL_NATIVE_CPU=OFF`); emulated amd64-on-arm64 timings are not reported as native numbers.
