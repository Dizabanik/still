# Send values across threads

MIR's `thread_send` operation checks that a message can cross a thread
boundary. Use a scalar or an owned sendable value. An owning record can
transfer its payload, so the sending side can give up ownership at the
boundary. A view of local storage carries an origin and cannot cross.
Single-threaded `Shared<T>` values are also rejected.

Save this as `send.wky` for a source-level check.

```wky
unique struct Packet {
    u64 id;
    u64 payload;
}

@boundary
@effects(sync, alloc)
pub fn send_packet(take Packet packet) -> void {
    thread_send(packet);
}
```

```sh
still --check-mir send.wky
still --check-concurrency send.wky
```

This example checks the send operation in MIR. For native channel
endpoints, the concurrency runtime exposes a bounded pthread channel.
The old `drip`, `sip` and `chan<T>` coroutine APIs are retired.
[Concurrency checks and native runtime](../design/concurrency-and-threads.md)
