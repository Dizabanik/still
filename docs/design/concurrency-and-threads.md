# OS threads and concurrency checks

Two threads can each own a different buffer and work without sharing
access to its contents. A queue changes who owns a message, while a lock
allows access to shared state under a synchronization rule. The concurrency
checks model those operations separately.
[Check a send](../language-guide/coroutines-and-channels.md)

## Use the native library

`lib/std/sync.wky` provides `MutexHandle`, `ChannelU64` and
`ShardTable`. If a producer can do other work while the queue is full,
`chan_u64_try_send` lets it handle that condition immediately. A consumer
can do the same with `chan_u64_try_recv` on an empty queue. Blocking
variants let the calling thread wait. Close a queue to end sends,
and transfer its handle to the matching free operation after use.

`lib/std/thread.wky` exposes task-scope creation, cancellation status
and joining. Keep a scope live until its work has joined. Use cancellation
to request cooperative cleanup and inspect the first error when joining.
The native implementation is in [`wky_concurrency.h`](../../src/runtime/wky_concurrency.h).
Link `libwky_concurrency.a` and the platform thread library for APIs
that call it. [Runnable runtime fixtures](../../scripts/test_phase10_net_sync_http.py)

## Verify a synchronization claim

Suppose one function acquires a lock while its caller already holds
another. The important ordering is across the call path. The
`@lock_level(N)` annotation gives the checker the acquisition level,
and `--check-concurrency` checks supported paths against that order. The checker inspects
modeled paths for inversions and unreleased locks. Use
`@linearizable(State)` and `@progress(...)` for the supported
linearizability and progress patterns. The [verifier fixtures](../../scripts/test_phase4.py)
include calls rejected for lock ordering, sendability or progress.

Use `--sanitize-thread` to request LLVM thread sanitizer instrumentation.
Link the platform TSan runtime and exercise actual concurrent work. This
checks the workloads you run. Static checking follows the verifier's
modeled patterns.

## Model contention

Run `still --meter-mesi function source.wky` for a deterministic
contention model. Choose a workload with `--mesi-cores`,
`--mesi-ops` and `--mesi-seed`. Set thresholds with
`--mesi-min-scaling`, `--mesi-max-skew` or
`--mesi-no-false-sharing`. Use the model to compare layouts under the
same assumptions and hardware measurements to establish actual throughput.
