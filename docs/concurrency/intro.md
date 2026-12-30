# Can we run these calls at the same time?

[Whisky manual](../README.md) / [The language](../README.md#the-language)

We'll give each worker one number to write. The work is small enough
that we can see every location either worker touches.

<!-- run: 42 -->
```wky
@effects(sync)
fn void fill(mut u64 slot, u64 value) {
    slot = value;
}

@effects(sync, blocking, stdout)
pub fn i32 main() {
    u64 left = 0;
    u64 right = 0;
    parallel {
        fill(mut left, 20);
        fill(mut right, 22);
    }
    println("{left + right}");
    return 0;
}
```

What stops `println` from running too soon? The closing brace of
`parallel` joins both calls. The parent can read the two slots afterwards.
Joining can wait, so the parent needs `blocking` as well as `sync`.
The print adds `stdout`. [Effect bounds](../language/effects.md) apply
to the whole function.

Each statement directly inside `parallel` must be a call. Writing
`left = compute();` there is an error. Give a worker a writable
output as `fill` does here, or make the assignment inside the worker.

Now let the second worker write to `left` as well.

<!-- reject: concurrency -->
```wky
@effects(sync)
fn void fill(mut u64 slot, u64 value) { slot = value; }

@effects(sync, blocking)
pub fn i32 main() {
    u64 left = 0;
    parallel {
        fill(mut left, 20);
        fill(mut left, 22);
    }
    return 0;
}
```

Joining afterwards can't fix a conflict while both calls are running.
Use separate slots and combine their values after the join. For a
shared counter use [an atomic or a mutex](checks.md). For independent
iterations you can also write `par for (i in 0..4) { fill_slot(i, mut out); }`
where each worker writes its own index. [Complete loop example](../../scripts/test_appendix_bc.py)

## What is allowed to cross a thread boundary?

A worker can take ownership of a packet and clean it up after processing
it. A slice of the sender's local packet is a different case. The sender
could leave its scope while the worker is still reading. At a thread
boundary, Still checks that the message has a sendable type and carries
no borrowed origin. A single-threaded `shared<T>` also fails this check.

```wky
unique struct Packet {
    u64 id;
    u64 payload;
}

@boundary
@effects(sync, alloc)
pub fn void send_packet(take Packet packet) {
    thread_send(packet);
}
```

`--check-mir --emit-mir` exposes the transfer in this example.
`--check-concurrency` also examines supported synchronization and progress
properties. Use `channel<T>` from `std.sync` to queue a typed
message for another thread. [Runtime APIs and checks](checks.md)

The same test applies to a [lambda](../language/lambdas.md).
What if we send a price rule to the worker?

<!-- reject: non-empty origins across threads -->
```wky
pub fn void send_rule() {
    i32 limit = 100;
    auto rule = [&limit](i32 price) { return price <= limit; };
    thread_send(rule);
}
```

`[&limit]` would send a borrow across the thread boundary. So would
`[mut limit]`. Change the capture to `[limit]` and the worker gets
its own copy. Moving a value in with `take` only helps if the value
itself is `Send`. For example, `[take cache]` still fails if `cache`
has type `shared<i32>`.

Use `tasks { go worker(...); ... }` when the parent also needs to
coordinate work or check for cancellation inside the scope. `go` must
belong to a structured task scope. Use `request_cancel(code)` to request
cancellation and `cancel_check()` at cooperative checkpoints. For
immutable sharing, `freeze` moves eligible owned data into
`atomic_shared<T>`. The value must be sendable and carry no borrowed
origin. [Task and cancellation examples](../../scripts/test_phase6_concurrency.py)

A scoped worker can finish before the parent reuses its local slot.
A queued value might wait for a reader long after the producer returns.
Send the owned bytes, or use an immutable shared representation.
[Channels and atomics](checks.md) · [A bounded handoff](../performance/queue.md)
