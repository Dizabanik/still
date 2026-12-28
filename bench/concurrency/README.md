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
- `atomic_stack_2p2c` — 150,000 items through a generation-tagged preallocated-pool Treiber stack (2 producers, 2 consumers; single 64 B-aligned allocation packing `next` + payload)
- `work_stealing_deque_1o3t` — 150,000 items through a Chase-Lev work-stealing deque (1 owner, 3 thieves)
- `concurrent_map_u64_mixed` — 200,000 mixed operations across 4 threads on a sharded concurrent `u64` map

## Measured Results (macOS Apple M4 Pro ARM64, `-O3`, native CPU, 7 runs)

| Benchmark | Whisky M ops/s (p50 / p99 ns/op) | C++20 M ops/s (p50 / p99 ns/op) | Rust M ops/s (p50 / p99 ns/op) |
| --- | ---: | ---: | ---: |
| `atomic_counter_1t_acqrel` | 645.16 (1.55 / 1.79) | 644.47 (1.55 / 1.83) | 644.47 (1.55 / 1.57) |
| `atomic_counter_4t_acqrel` | 167.50 (5.97 / 6.12) | 165.87 (6.03 / 6.55) | 153.82 (6.50 / 6.58) |
| `atomic_counter_4t_relaxed` | 174.98 (5.71 / 10.17) | 174.98 (5.71 / 6.48) | 165.75 (6.03 / 6.51) |
| `cas_contention_4t` | 34.57 (28.93 / 43.74) | 36.16 (27.66 / 30.36) | 31.93 (31.31 / 33.04) |
| `false_sharing_unpadded` | 315.36 (3.17 / 3.24) | 304.57 (3.28 / 5.88) | 314.47 (3.18 / 3.48) |
| `false_sharing_padded` | 1229.26 (0.81 / 0.91) | 1229.92 (0.81 / 0.89) | 1217.38 (0.82 / 0.83) |
| `sharded_counter_4t` | 1449.28 (0.69 / 0.72) | 1423.06 (0.70 / 0.75) | 1375.75 (0.73 / 0.76) |
| `spsc_ring_1p1c` | 75.34 (13.27 / 27.11) | 31.40 (31.85 / 32.29) | 79.76 (12.54 / 18.43) |
| `mpsc_queue_3p1c` | 9.96 (100.39 / 122.68) | 12.81 (78.05 / 141.16) | 10.70 (93.45 / 112.67) |
| `mpmc_queue_2p2c` | 10.60 (94.37 / 123.13) | 9.10 (109.94 / 135.45) | 10.58 (94.48 / 136.27) |
| `atomic_flag_4t_spin` | 41.29 (24.22 / 74.80) | 33.08 (30.23 / 52.20) | 40.06 (24.96 / 25.80) |
| `atomic_bitset_4t` | 550.96 (1.81 / 3.13) | 511.24 (1.96 / 3.65) | 415.19 (2.41 / 4.34) |
| `seqlock_read_heavy` | 33.32 (30.01 / 87.14) | 26.36 (37.93 / 95.59) | 17.78 (56.24 / 121.74) |
| `atomic_stack_2p2c` | 3.43 (291.31 / 322.35) | 2.93 (341.48 / 376.02) | 3.71 (269.22 / 318.75) |
| `work_stealing_deque_1o3t` | 11.02 (90.75 / 153.57) | 7.78 (128.62 / 137.14) | 10.00 (99.97 / 134.34) |
| `concurrent_map_u64_mixed` | 280.90 (3.56 / 7.45) | 202.44 (4.94 / 9.43) | 167.11 (5.98 / 9.44) |

## Notes

- **Native ARM64 LSE atomics:** Passing `--target-cpu=native` enables ARMv8.1+ LSE atomics (`ldaddal`/`casal`) across all three languages for an apples-to-apples comparison on Apple Silicon (`still` keeps `"generic"` as its portable default).
- **Key layout optimizations:**
  - `seqlock<T>`: stores payloads `<= 32` bytes inline as four `atomic<u64>` fields inside the same `@align(64)` cache line as `seq` (eliminating a separate heap allocation and second cache miss; `p50` dropped from `145.33` to `30.01 ns/op`).
  - `mpsc_queue<T>` and `mpmc_queue<T>`: single 64 B-aligned allocation packing `seq` (`+0`) and payload (`+16`).
  - `atomic_stack<T>`: single 64 B-aligned allocation packing `next` (`+0`) and payload (`+8` for `sizeof(T) <= 8`, `+16` otherwise; `p50` dropped from `327.35` to `291.31 ns/op`).
  - `atomic_bitset`: branchless SWAR `popcount64` + `ctz64` in `find_first_set`.
- **macOS P/E-core scheduling jitter:** 1P1C and spin-heavy microbenchmarks (`spsc_ring_1p1c`, `mpsc_queue_3p1c`, `atomic_flag_4t_spin`) exhibit significant run-to-run scheduling variance across Apple Silicon P-cores and E-cores.
- **Linux x86-64:** Not run in this environment because the Docker/OrbStack daemon is unavailable.
