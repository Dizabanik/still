# Sharing state

[Whisky manual](../README.md) / [The language](../README.md#the-language)

The easiest queue bug to reproduce needs only one thread. Fill a
bounded queue and then make a blocking send. If the receiver was
supposed to run later on that same thread, you'll wait forever.
Choose what happens on a full queue before you choose a capacity.

[Working with parallel calls](intro.md) · [Channel API](../api/std.sync.md) · [Atomic helpers](../api/std.atomic.md) · [Concurrent collections](../api/std.concurrent.md)

## Channels

Import `std.sync` and call `channel<T>.new(capacity)` for a bounded
FIFO queue. `channel<T>` (including `try_send` and `try_recv`) is
mutex-backed, not lock-free or wait-free. For specialized nonblocking queues, see `std.concurrent` (`spsc_ring<T>`, `mpsc_queue<T>`,
and `mpmc_queue<T>`). Use `share()` to give another task an owning handle to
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

<!-- run: 42 -->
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

## Atomics and memory order

Suppose we need to sample a counter while a worker is updating it.
Here the counter is the only information we want to communicate.
A relaxed load reads the value atomically. It doesn't tell us whether
other writes the worker made are visible to us.

<!-- run: 7 -->
```wky
pub fn i32 main() {
    atomic<u128> n = atomic_new((u128)7);
    println("{n.load(memory_order.relaxed)}");
    return 0;
}
```

On x86-64, 128-bit atomics require `CMPXCHG16B`. When a counter
announces that other data is ready, consider a release store paired
with an acquire load that observes that store. You also need to keep
the data alive and prevent overlapping writes.

`atomic<T>` is a first-class, opaque, non-copyable MIR type (`MIR_TY_ATOMIC`)
with natural alignment (`bool` stored as `i8`) and no accessible `.val` field.
Ordinary loads, stores, and copies of `atomic<T>` storage are rejected by
the verifier. Use the following methods and built-ins.

- `atomic_new(val)` — initialize a new atomic storage slot.
- `load(order)`, `store(val, order)`, `exchange(val, order)`
- `cas(expected, desired)` (seq_cst), `compare_exchange_strong(mut expected, desired, success, fail)`,
  `compare_exchange_weak(mut expected, desired, success, fail)`
- `fetch_add`, `fetch_sub`, `fetch_and`, `fetch_or`, `fetch_xor`, `fetch_min`, `fetch_max`
- `wait(expected, order)`, `notify_one()`, `notify_all()` (backed by a
  64-stripe wait/notify table in `wky_concurrency.c` with `seq_cst` fences)
- `is_lock_free()`, `is_always_lock_free()`, `atomic_is_lock_free<T>()`,
  `atomic_always_lock_free<T>()`, and `atomic_fence(order)`

`memory_order` provides `relaxed`, `acquire`, `release`, `acq_rel`, and
`seq_cst`. The verifier rejects invalid orderings statically (for example,
`release` or `acq_rel` on loads, `acquire` or `acq_rel` on stores, `relaxed`
on `atomic_fence`, and CAS `fail` orders that are `release`/`acq_rel` or
stronger than `success`).

Still tracks `Send` and `Shareable` separately.

- `atomic<T>` is `!Copy`, `Shareable` when `T` is a supported atomic value,
  and `Send` when `T` is a supported non-raw-pointer atomic value.
- Sibling tasks in a `parallel` scope require `Shareable` for read-only
  shared parameters and `Send` for transferred values.

## When the flag publishes a value

A producer writes a payload and sets a flag. A consumer reads the
flag before it looks at the payload. Would two relaxed operations
be enough? Save this as `publish.wky`.

```wky
pub fn void publish(mut [4]u64 buf, atomic<u64> ready, u64 value) {
    buf[0] = value;
    ready.store(1, memory_order.release);
}

pub fn u64 read_if_ready(mut [4]u64 buf, atomic<u64> ready) {
    if (ready.load(memory_order.acquire) != 0) { return buf[0]; }
    return 0;
}
```

Run `wky check --check-concurrency publish.wky`. Now change the store
to `relaxed`. Still reports a publication race under the ARM64 memory
model. Restore the release store and change just the load to `relaxed`
to see the corresponding visibility problem.

The acquire load must observe the release for the earlier write to
be visible through this handoff. The checker also recognizes a release
fence before a relaxed publication store. These functions illustrate
the ordering check in isolation. Both take exclusive access to `buf`,
so you can't launch them as sibling tasks on the same mutable array.
Use a [queue](../performance/queue.md) to transfer successive values.

## `std.atomic` and `std.concurrent`

The [`std.atomic` module](../api/std.atomic.md) adds the following helpers.

- `atomic_flag`, cache-line-aligned `atomic_counter`, `atomic_ptr<T>`
- `atomic_bit_set`, `atomic_bit_clear`, `atomic_bit_toggle`, `atomic_bit_test`
- `fence_acquire`, `fence_release`, `fence_acq_rel`, `fence_seq_cst`
- `is_bool_lock_free`, `is_u8_lock_free`, `is_u16_lock_free`, `is_u32_lock_free`,
  `is_u64_lock_free`, `is_ptr_lock_free`

The [`std.concurrent` module](../api/std.concurrent.md) includes ten concurrent data structures.

1. `atomic_bitset` — 1024-bit inline wait-free bitset
2. `seqlock<T>` — sequence lock using `atomic<u64>` payload words (TSan-clean)
3. `spsc_ring<T>` — wait-free bounded SPSC ring with cache-line-isolated
   producer/consumer indices, cached remote indices, and `err(move(value))` on full
4. `mpsc_queue<T>` — bounded Vyukov lock-free MPSC queue
5. `mpmc_queue<T>` — bounded Vyukov lock-free MPMC queue
6. `epoch_domain` — 3-epoch epoch-based reclamation (64B-aligned tables)
7. `hazard_domain` — fixed-capacity 64-slot hazard pointers (64B-aligned tables)
8. `atomic_stack<T>` — preallocated pool stack with ABA-safe 32-bit generation +
   32-bit index tagged head and freelist
9. `work_stealing_deque<T>` — bounded Chase-Lev deque using atomic slot words
10. `concurrent_map_u64` — fixed-capacity 3-state tombstone-aware lock-free
    open-addressing map supporting all `u64` keys

## Blocking under a lock

A function may have permission to block and still be called at the
wrong time. Suppose the thread that produces a reply needs the lock
that the waiting thread holds. Neither can finish.

Save this as `wait.wky` and run `wky check --check-concurrency wait.wky`.
The numbered lock operations make the acquisition order explicit in
this verifier example.

<!-- reject: while holding lock -->
```wky
@effects(blocking, syscall)
extern "c" fn void wait_for_reply();

fn void flush() {
    unsafe { wait_for_reply(); }
}

@effects(sync, blocking, syscall)
pub fn void publish() {
    lock_acquire(1);
    flush();
    lock_release(1);
}
```

The error points at `flush()` and traces the wait to `wait_for_reply`.
Moving the call below `lock_release(1)` removes the conflict. If the
call needs shared data, take a snapshot under the lock first.

The checker follows modeled blocking operations across calls,
including foreign functions declared with `@effects(blocking)`.
Widening the caller's [effect budget](../language/effects.md) doesn't
make a wait safe inside a critical section.

## Verify a synchronization claim

Suppose one function acquires a lock while its caller already holds
another. The important ordering is across the call path. The
`@lock_level(N)` annotation gives the checker the acquisition level,
and `--check-concurrency` checks supported paths against that order. The checker inspects
modeled paths for inversions and unreleased locks. The following annotations select additional checks.

- `@progress(lock_free)`, `@progress(wait_free)`, `@progress(obstruction_free)`,
  and `@progress(sharded(K))` (alias `@sharded(K)`)
- `@no_blocking` — forbids lock acquisitions, channel waits, `atomic.wait`,
  and blocking runtime calls transitively
- `@no_syscall` — forbids `syscall`-effect operations transitively (tracked
  separately from `@effects(sync)`)
- `@bounded_steps(N)` — enforces constant-bounded loops and rejects unbounded
  loops or indirect calls
- `@linearizable(State)` — checks linearizability against the named specification
  (requiring `@ensures` or `@ensures_ok`)

A progress claim also constrains atomic widths, memory order and
retry loops. A wait-free loop can use a runtime bound. For example,
Still recognizes `for (u64 i = 0; i < n; i += 1)` with an immutable
`n` and a supported body. The caller can supply a large `n`, but the
number of iterations doesn't depend on another thread making progress.
Changing the comparison to `<=` or advancing by two can wrap the
counter near the maximum. A weak CAS or a CAS retry loop also fails
the wait-free check. An atomic read-modify-write can count as a
progress operation.

Check helpers too. Adding a diagnostic print under `@no_syscall`
fails even when a helper does the printing. So can reading the system
clock. The checker follows recognized native functions, runtime calls
and declared `syscall` and `blocking` effects across `unsafe` blocks.
Move tracing and timing to the caller of a latency-sensitive function.

The [verifier fixtures](../../scripts/test_phase4.py) and
[atomics and lock-free suite](../../scripts/test_atomics_and_lockfree.py)
cover lock ordering, sendability, progress classes, `-O0`/`-O3`, TSan,
ASan+UBSan, and move-only destructor counts. Exhaustive bounded model checking
lives in [`scripts/bmc_concurrent_queues.py`](../../scripts/bmc_concurrent_queues.py),
weak-memory litmus tests (`MP`, `SB`, `LB`, `IRIW`) live in
[`scripts/test_weak_memory_litmus.py`](../../scripts/test_weak_memory_litmus.py),
and Whisky vs C++20 vs Rust benchmarks live in
[`bench/concurrency/`](../../bench/concurrency/README.md).

Use `--sanitize-thread` to request LLVM thread sanitizer instrumentation.
Link the platform TSan runtime and exercise actual concurrent work. On macOS
ARM64, link with `/usr/bin/clang -fsanitize=thread` (Apple Clang's TSan
runtime) using `--emit-mir-ir` and `wky_concurrency.c`/`wky_floor.c`. Static
checking follows the verifier's modeled patterns.

## Model contention

Run `still --meter-mesi function source.wky` for a deterministic
contention model. Choose a workload with `--mesi-cores`,
`--mesi-ops` and `--mesi-seed`. Set thresholds with
`--mesi-min-scaling`, `--mesi-max-skew` or
`--mesi-no-false-sharing`. Use the model to compare layouts under the
same assumptions and hardware measurements to establish actual throughput.
