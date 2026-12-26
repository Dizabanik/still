# Send values across threads

A worker can take ownership of a packet and clean it up after processing
it. A slice of the sender's local packet is a different case: the sender
could leave its scope while the worker is still reading. At a thread
boundary, Still checks that the message has a sendable type and carries
no borrowed origin. A single-threaded `Shared<T>` also fails this check.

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
properties. The library provides bounded queue endpoints for `u64`
messages in `lib/std/sync.wky`. [Runtime APIs and checks](../design/concurrency-and-threads.md)

## Join work before leaving its scope

If two pieces of work have disjoint outputs, they can run in a
`parallel` block. In this example the first call writes `left` and the
second writes `right`. The block joins the work before the print reads
either slot.

```wky
@effects(sync)
fn void fill(mut u64 slot, u64 value) {
    slot = value;
}

@effects(sync)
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

The sum is `42`. If the second call also took `mut left`, both threads
would write to the same storage. `--check-concurrency` rejects that pair
of accesses. Native code using these operations links against
`wky_concurrency`. [Linking the runtime](../design/concurrency-and-threads.md#use-the-native-library)

Use `tasks { go worker(...); ... }` when the parent also needs to
coordinate work or check for cancellation inside the scope. `go` must
belong to a structured task scope. Use `request_cancel(code)` to request
cancellation and `cancel_check()` at cooperative checkpoints. For
immutable sharing, `freeze` moves eligible owned data into
`atomic_shared<T>`. The value must be sendable and carry no borrowed
origin. [Task and cancellation examples](../../scripts/test_phase6_concurrency.py)

The cooperative `drip`, `sip`, and `chan<T>` APIs in older examples have
been retired.
