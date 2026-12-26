/* SPDX-License-Identifier: Apache-2.0 */
/* Strict C11 POSIX TCP/UDP socket shim with explicit timeouts, bounds, and truncation status. */
#ifndef WKY_NET_POSIX_H
#define WKY_NET_POSIX_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

enum {
    WKY_NET_OK = 0,
    WKY_NET_ERR_INVALID_ADDR = 1,
    WKY_NET_ERR_ADDR_IN_USE = 2,
    WKY_NET_ERR_CONN_REFUSED = 3,
    WKY_NET_ERR_CONN_RESET = 4,
    WKY_NET_ERR_TIMED_OUT = 5,
    WKY_NET_ERR_WOULD_BLOCK = 6,
    WKY_NET_ERR_INTERRUPTED = 7,
    WKY_NET_ERR_BUFFER_TOO_SMALL = 8,
    WKY_NET_ERR_TRUNCATED = 9,
    WKY_NET_ERR_PERMISSION = 10,
    WKY_NET_ERR_CLOSED = 11,
    WKY_NET_ERR_IO = 12
};

int32_t wky_net_close(int32_t fd);
int32_t wky_net_local_port(int32_t fd, uint16_t *out_port);
int32_t wky_net_shutdown_write(int32_t fd);

/* IPv4 TCP */
int32_t wky_net_tcp_listen4(const uint8_t *ip, uint64_t ip_len, uint16_t port,
                            int32_t backlog, int32_t *out_fd);
int32_t wky_net_tcp_accept(int32_t listen_fd, uint32_t timeout_ms, int32_t *out_client_fd);
int32_t wky_net_tcp_connect4(const uint8_t *ip, uint64_t ip_len, uint16_t port,
                             uint32_t timeout_ms, int32_t *out_fd);
int32_t wky_net_tcp_read(int32_t fd, uint8_t *dst, uint64_t cap,
                         uint32_t timeout_ms, uint64_t *out_n);
int32_t wky_net_tcp_write(int32_t fd, const uint8_t *src, uint64_t len,
                          uint32_t timeout_ms, uint64_t *out_n);

/* IPv4 UDP (preserves datagram boundaries; reports WKY_NET_ERR_TRUNCATED if payload > cap) */
int32_t wky_net_udp_bind4(const uint8_t *ip, uint64_t ip_len, uint16_t port, int32_t *out_fd);
int32_t wky_net_udp_send_to4(int32_t fd, const uint8_t *ip, uint64_t ip_len, uint16_t port,
                             const uint8_t *src, uint64_t len, uint32_t timeout_ms, uint64_t *out_n);
int32_t wky_net_udp_recv_from4(int32_t fd, uint8_t *dst, uint64_t cap, uint32_t timeout_ms,
                               uint8_t *out_ip, uint64_t out_ip_cap, uint64_t *out_ip_len,
                               uint16_t *out_port, uint64_t *out_n);

#ifdef __cplusplus
}
#endif

#endif /* WKY_NET_POSIX_H */
