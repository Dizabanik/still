# Host services and networking

An operation such as reading the working directory can fail for reasons
that have nothing to do with the type of its arguments. The host APIs
return a typed result, including when a caller-supplied buffer is too
short. Obtain the API by importing its source module.
[Library linking](README.md#source-imports-and-native-libraries)

| Need | Use |
| --- | --- |
| Elapsed time | `std/time.wky` distinguishes monotonic instants, wall-clock timestamps and durations. Use `mock_clock` for tests that must advance time deterministically. |
| Repeatable sampling | Use `rng_seed(seed)` and pass the `rng` with `mut` on each draw. Use `rng_from_os_entropy()` when a seed should come from the OS and handle its error. |
| Working directory and environment | Use `os_getcwd_into` and `os_env_get_into` from `std/os.wky` with caller-provided buffers. Inspect the returned byte count. |
| Encoding and logs | Use `std/encoding.wky` for byte encodings with explicit buffers. Use `std/log.wky` for level-filtered logging and a buffer you can inspect in tests. |

[Service examples](../../scripts/test_phase9_services.py)

## Network and HTTP

A TCP server owns a listener and obtains a different handle for each
accepted stream. The client obtains a stream directly.
[`std/net.wky`](../../lib/std/net.wky) calls these operations
`tcp_listen4`, `tcp_accept` and `tcp_connect4`. They link against
`wky_net_posix`. Supply timeouts in milliseconds where
the API requests them. Inspect the byte count from `tcp_read` or
`tcp_write`, and use `tcp_write_all` when the whole source must be sent.
Close a stream with `tcp_close(take stream)`. UDP has its own bind,
send and receive functions and returns datagram metadata.

Use [`std/http.wky`](../../lib/std/http.wky) when you need to parse or
write supported HTTP/1.1 messages in caller-owned buffers. Start with
`http_parse_request_head` or `http_parse_response_head` and use the
returned spans while their input is live. Choose
`http_write_request_into` or `http_write_response_into` to write a message
into a bounded destination. Transport, reading the remaining body and any
TLS integration belong to the caller.
[Loopback and HTTP examples](../../scripts/test_phase10_net_sync_http.py)
