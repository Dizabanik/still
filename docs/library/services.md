# Host services and networking

[Whisky manual](../README.md) / [Libraries and native code](../README.md#libraries-and-native-code)

A timeout needs a clock. A log entry needs one too. If the wall clock
is corrected while we're waiting, the deadline should stay put.
Use a monotonic instant for the wait and a timestamp for the log.
In tests, advance a `mock_clock` instead of sleeping.

| Need | Use |
| --- | --- |
| Elapsed time | `std.time` distinguishes monotonic instants, wall-clock timestamps and durations. Use `mock_clock` for tests that must advance time deterministically. |
| Repeatable sampling | Use `rng_seed(seed)` and pass the `rng` with `mut` on each draw. Use `rng_from_os_entropy()` when a seed should come from the OS and handle its error. |
| Working directory and environment | Use `os_getcwd_into` and `os_env_get_into` from `std.os` with caller-provided buffers. Inspect the returned byte count. |
| Encoding and logs | Use `std.encoding` for byte encodings with explicit buffers. Use `std.log` for level-filtered logging and a buffer you can inspect in tests. |

[Service examples](../../scripts/test_phase9_services.py)

## Network and HTTP

A TCP server owns a listener and obtains a different handle for each
accepted stream. The client obtains a stream directly.
`std.net` calls these operations
`tcp_listen4`, `tcp_accept` and `tcp_connect4`. They link against
`wky_net_posix`. Supply timeouts in milliseconds where
the API requests them. Inspect the byte count from `tcp_read` or
`tcp_write`, and use `tcp_write_all` when the whole source must be sent.
Close a stream with `tcp_close(take stream)`. UDP has its own bind,
send and receive functions and returns datagram metadata. Try the
[loopback quote receiver](../performance/feed.md).

## Parsing a request before opening a socket

<!-- run: /prices -->
```wky
import std.http;

pub fn i32 main() {
    []u8 request = "GET /prices HTTP/1.1\r\nHost: local\r\n\r\n";
    match http_parse_request_head(request, 1024, 8, 4096) {
        ok(head) => {
            auto path = head.target;
            println("{request[path.off..+path.len]}");
        },
        err(_) => { return 1; },
    }
    return 0;
}
```

The limits are header bytes, header count and body bytes, in that order.
The target is a pair of numbers, an offset and a length. A pair of
numbers doesn't keep the request alive. Use them on the original bytes
before you refill the buffer. This is different from returning a
[borrowed slice](../ownership/views.md).

Use `std.http` when you need to parse or
write supported HTTP/1.1 messages in caller-owned buffers. Start with
`http_parse_request_head` or `http_parse_response_head` and use the
returned spans while their input is live. Choose
`http_write_request_into` or `http_write_response_into` to write a message
into a bounded destination. Transport, reading the remaining body and any
TLS integration belong to the caller.
[Loopback and HTTP examples](../../scripts/test_phase10_net_sync_http.py)

[Networking](../api/std.net.md) · [HTTP](../api/std.http.md) · [Time](../api/std.time.md) · [Random](../api/std.random.md) · [Encoding](../api/std.encoding.md) · [Logs](../api/std.log.md) · [OS](../api/std.os.md)
