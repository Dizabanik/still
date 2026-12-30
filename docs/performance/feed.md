# Reading a quote from a UDP datagram

[Whisky manual](../README.md) / [Low-latency systems and HFT](../README.md#low-latency-systems-and-hft)

Our [midpoint function](quotes.md) needs two prices. A socket gives us
bytes. Suppose a feed sends one quote per datagram, with a one-byte
sequence number and two unsigned 16-bit prices, high byte first.

| Offset | Bytes in this example | Meaning |
| --- | --- | --- |
| 0 | `07` | Sequence number 7 |
| 1–2 | `00 64` | Bid of 100 ticks |
| 3–4 | `00 67` | Ask of 103 ticks |

We'll send one packet to ourselves over the loopback interface.
Port zero asks the OS to pick an available port. Use `udp_local_port`
to find out which one we got.

<!-- run: 7 101 -->
```wky
import std.net;

@noalloc, no_abort, no_blocking, no_syscall
fn u64 midpoint(u64 bid, u64 ask)
    requires bid <= ask
    ensures result >= bid && result <= ask
{
    return bid + (ask - bid) / 2;
}

pub fn i32 main() {
    udp_socket feed = match udp_bind4("127.0.0.1", 0) {
        ok(s) => s, err(_) => { return 1; },
    };
    defer _ = udp_close(take feed);
    u16 port = match udp_local_port(feed) {
        ok(p) => p, err(_) => { return 2; },
    };

    [5]u8 quote = {7, 0, 100, 0, 103};
    match udp_send_to4(mut feed, "127.0.0.1", port, quote, 500) {
        ok(_) => {}, err(_) => { return 3; },
    }

    [32]u8 peer = {};
    [64]u8 buf = {};
    udp_recv_info info = match udp_recv_from4(mut feed, mut buf, 500, mut peer) {
        ok(packet) => packet, err(_) => { return 4; },
    };
    if (info.bytes != 5) { return 5; }
    u64 bid = ((u64)buf[1] << 8) | buf[2];
    u64 ask = ((u64)buf[3] << 8) | buf[4];
    if (bid > ask) { return 6; }
    println("{buf[0]} {midpoint(bid, ask)}");
    return 0;
}
```

Save the program as `feed.wky` and run `wky run --contracts -O0 feed.wky`.
The socket library calls native code outside the full proof. With
optimization, the [object check](measurement.md#which-function-did-the-object-check-inspect)
can follow the inlined `midpoint` into `main` and report a possible
trap in the print routine. Here `-O0` keeps the calculation separate.

You should see `7 101`. To check the byte order, change
the prices to `1, 0, 1, 4`. The bid is now 256 and the ask 260.

## Why bother checking the length?

Try sending just `[3]u8 quote = {7, 0, 100};`. The program exits with
status 5. Even with this short packet, `buf[4]` would be a perfectly
legal read. It's inside the 64-byte buffer. But it doesn't belong to the
packet. If we reused the buffer, we might be reading the previous packet's ask.

Check the byte count on every receive. A packet too large for the
destination can give `net_err.truncated`. Handle that in the error arm
before decoding anything. The `500` on the socket calls is a timeout in
milliseconds. Neither the timeout nor the system calls are part of the
contract on `midpoint`.

## Where to put the queue

A receiver can reuse `buf` as soon as it has extracted the numbers.
Pass the sequence number and the computed price together to the
[consumer](queue.md). If a receiver instead queues a view into `buf`,
it must keep that storage live and unchanged. See [what can cross a
thread boundary](../concurrency/intro.md).

For a real feed use its framing, sequence and recovery rules. This tiny
format can't tell a gap of 256 packets from no gap at all. The exercise
uses one local socket so you can test the decoder without a live market
connection.

[UDP API](../api/std.net.md) · [Socket error and truncation tests](../../scripts/test_phase10_net_sync_http.py)
