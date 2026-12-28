# Concurrency Microbenchmarks (Whisky vs C++20 vs Rust)

Reproducible suite comparing Whisky (`still -O3`), C++20 (`clang++ -std=c++20 -O3 -pthread`), and Rust (`rustc -O`) across 10 atomic, contention, false-sharing, and lock-free/wait-free queue workloads.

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

## Measured Results (macOS Apple Silicon ARM64, `-O3`, 7 runs)

| Benchmark | Whisky M ops/s (p50 / p99 ns/op) | C++20 M ops/s (p50 / p99 ns/op) | Rust M ops/s (p50 / p99 ns/op) |
| --- | ---: | ---: | ---: |
| `atomic_counter_1t_acqrel` | 299.40 (3.34 / 4.00) | 644.29 (1.55 / 1.58) | 644.47 (1.55 / 1.62) |
| `atomic_counter_4t_acqrel` | 137.65 (7.26 / 8.46) | 173.50 (5.76 / 6.47) | 154.13 (6.49 / 6.53) |
| `atomic_counter_4t_relaxed` | 220.02 (4.54 / 4.99) | 172.66 (5.79 / 6.45) | 146.17 (6.84 / 9.16) |
| `cas_contention_4t` | 136.99 (7.30 / 7.84) | 33.31 (30.02 / 37.07) | 33.56 (29.80 / 33.66) |
| `false_sharing_unpadded` | 282.37 (3.54 / 4.65) | 308.42 (3.24 / 5.74) | 321.02 (3.12 / 3.42) |
| `false_sharing_padded` | 947.87 (1.05 / 1.25) | 1234.50 (0.81 / 0.81) | 1225.05 (0.82 / 0.83) |
| `sharded_counter_4t` | 1169.59 (0.85 / 0.98) | 1437.56 (0.70 / 0.71) | 1358.62 (0.74 / 0.79) |
| `spsc_ring_1p1c` | 41.50 (24.10 / 31.07) | 316.05 (3.16 / 35.14) | 81.58 (12.26 / 17.35) |
| `mpsc_queue_3p1c` | 11.41 (87.62 / 134.37) | 6.64 (150.58 / 160.13) | 12.20 (81.99 / 98.54) |
| `mpmc_queue_2p2c` | 8.62 (115.99 / 149.69) | 8.38 (119.28 / 149.62) | 11.35 (88.10 / 103.71) |

## Notes on Architectural Differences

- **ARM64 LL/SC vs LSE:** `still` currently emits generic ARMv8.0 LL/SC atomics (`ldaxr`/`stlxr`/`clrex`) in Whisky code, whereas Homebrew LLVM `clang++` and `rustc` emit ARMv8.1+ LSE atomics (`ldaddal`/`casal`) on Apple Silicon. Verified directly by compiling `bench.cc` with `-mcpu=apple-m1` (LSE) vs `-mcpu=generic` (LL/SC) on the same host (single run):
  - `cas_contention_4t`: `7.42 ms` (`apple-m1` LSE) vs `1.12 ms` (`generic` LL/SC) — LL/SC avoids LSE retry bouncing under heavy 4-core CAS contention.
  - `atomic_counter_4t_relaxed`: `3.45 ms` (`apple-m1` LSE) vs `1.34 ms` (`generic` LL/SC).
  - `atomic_counter_1t_acqrel`: `0.81 ms` (`apple-m1` LSE) vs `1.10 ms` (`generic` LL/SC) — LSE is faster uncontended.
- **False sharing isolation:** `@align(64)` improves throughput by `3.36x` (`282.37` → `947.87 M ops/s`, `3.54` → `1.05 ns/op`), matching the scaling seen in C++20 (`4.00x`) and Rust (`3.82x`).
- **`spsc_ring_1p1c`:** Whisky's `spsc_ring.try_push`/`try_pop` are currently compiled as non-inlined methods with checked slot byte-offset arithmetic (`lsr`/`cbnz`/`adds`/`b.hs`), whereas the C++20 and Rust references inline `try_push`/`try_pop` directly into the spin loop without offset-overflow traps. Also note macOS P-core/E-core scheduling variance on 1P1C spin loops (C++20 `p50` 3.16 ns/op vs `p99` 35.14 ns/op).
- **Linux x86-64:** Not run in this environment because the Docker/OrbStack daemon is unavailable.
