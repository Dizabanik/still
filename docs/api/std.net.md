# `std.net`

[Library index](README.md) · [Guide](../library/services.md) · [Source](../../lib/std/net.wky)

`import std.net;`

## Types

- [`pub enum net_err { invalid_addr, addr_in_use, connection_refused, connection_reset, timed_out, would_block, interrupted, buffer_too_small, truncated, permission_denied, closed, io_error }`](../../lib/std/net.wky#L22)
- [`pub unique struct tcp_listener { pub i32 fd; }`](../../lib/std/net.wky#L53)
- [`pub unique struct tcp_stream { pub i32 fd; }`](../../lib/std/net.wky#L57)
- [`pub unique struct udp_socket { pub i32 fd; }`](../../lib/std/net.wky#L61)
- [`pub struct udp_recv_info { pub u64 bytes; pub u16 peer_port; pub u64 peer_ip_len; }`](../../lib/std/net.wky#L65)

## Functions

- [`pub fn result<tcp_listener, net_err> tcp_listen4([]u8 ip, u16 port, i32 backlog)`](../../lib/std/net.wky#L71)
- [`pub fn result<u16, net_err> tcp_listener_port(tcp_listener l)`](../../lib/std/net.wky#L82)
- [`pub fn result<tcp_stream, net_err> tcp_accept(mut tcp_listener l, u32 timeout_ms)`](../../lib/std/net.wky#L91)
- [`pub fn result<i32, net_err> tcp_listener_close(take tcp_listener l)`](../../lib/std/net.wky#L100)
- [`pub fn result<tcp_stream, net_err> tcp_connect4([]u8 ip, u16 port, u32 timeout_ms)`](../../lib/std/net.wky#L108)
- [`pub fn result<u64, net_err> tcp_read(mut tcp_stream s, mut []u8 dst, u32 timeout_ms)`](../../lib/std/net.wky#L120)
- [`pub fn result<u64, net_err> tcp_write(mut tcp_stream s, []u8 src, u32 timeout_ms)`](../../lib/std/net.wky#L131)
- [`pub fn result<i32, net_err> tcp_write_all(mut tcp_stream s, []u8 src, u32 timeout_ms)`](../../lib/std/net.wky#L142)
- [`pub fn result<i32, net_err> tcp_shutdown_write(mut tcp_stream s)`](../../lib/std/net.wky#L159)
- [`pub fn result<i32, net_err> tcp_close(take tcp_stream s)`](../../lib/std/net.wky#L167)
- [`pub fn result<udp_socket, net_err> udp_bind4([]u8 ip, u16 port)`](../../lib/std/net.wky#L175)
- [`pub fn result<u16, net_err> udp_local_port(udp_socket s)`](../../lib/std/net.wky#L186)
- [`pub fn result<u64, net_err> udp_send_to4(mut udp_socket s, []u8 ip, u16 port, []u8 data, u32 timeout_ms)`](../../lib/std/net.wky#L195)
- [`pub fn result<udp_recv_info, net_err> udp_recv_from4(mut udp_socket s, mut []u8 dst, u32 timeout_ms, mut []u8 peer_ip_dst)`](../../lib/std/net.wky#L210)
- [`pub fn result<i32, net_err> udp_close(take udp_socket s)`](../../lib/std/net.wky#L227)
