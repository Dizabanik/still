# OS threads and concurrency checks

Two threads can each own a different buffer and work without sharing
access to its contents. A queue changes who owns a message, while a lock
allows access to shared state under a synchronization rule. The concurrency
checks model those operations separately.
[Check a send](../language-guide/coroutines-and-channels.md)

## Channels

Import `std.sync` and call `channel<T>.new(capacity)` for a bounded
FIFO queue. Use `share()` to give another task an owning handle to
the same queue. Messages must be sendable. A successful send transfers
the payload to the queue. An unsuccessful send returns a
`send_error<T>` containing both the reason and the original value.

Use `try_send` or `try_recv` when the caller can do other work.
`send` and `recv` wait for a slot or message. With `send_until`
and `recv_until`, use `deadline.after(nanoseconds)` to bound the
wait from the current monotonic time. A deadline of zero nanoseconds
still allows an operation that is ready immediately.

`select(choices, until)` receives one message from a slice of
channels with the same payload type. It returns the zero-based
`index` of the channel and its `value`. Closed channels can still
deliver queued messages. Once drained, they stop participating.
Call `close()` to stop new sends on all handles. The last handle
drops any messages left in the queue.

## Mutexes

`mutex<T>` owns a value. Construct it with `mutex_new(value)` and
access the payload through a scoped `lock`. To lock two mutexes
together, use `lock (a as x, b as y)`. The runtime acquires them
in address order. A single-mutex `when` guard waits for its predicate
and checks it again after waking.

```wky
pub fn i32 main() {
    mutex<i64> counter = mutex_new(41);
    lock (counter as value) {
        value += 1;
        println("{value}");
    }
    return 0;
}
```

## Use the native library

`std.sync` also provides `shard_table` for partitioned state with
lock-level checks and poisoning.

`lib/std/thread.wky` exposes task-scope creation, cancellation status
and joining. Keep a scope live until its work has joined. Use cancellation
to request cooperative cleanup and inspect the first error when joining.
The native implementation is in [`wky_concurrency.h`](../../src/runtime/wky_concurrency.h).
Still links the concurrency runtime when building an executable that uses
`std.sync` or a built-in mutex. For a separate native link, include
`libwky_concurrency.a` and the platform thread library.
[Runnable runtime fixtures](../../scripts/test_phase10_net_sync_http.py)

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
