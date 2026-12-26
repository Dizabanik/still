/* SPDX-License-Identifier: Apache-2.0 */
#ifdef __APPLE__
#ifndef _DARWIN_C_SOURCE
#define _DARWIN_C_SOURCE
#endif
#else
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#endif

#include "wky_net_posix.h"

#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <poll.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <unistd.h>

static int32_t map_net_errno(int err) {
    switch (err) {
    case EADDRINUSE:   return WKY_NET_ERR_ADDR_IN_USE;
    case ECONNREFUSED: return WKY_NET_ERR_CONN_REFUSED;
    case ECONNRESET:
    case EPIPE:        return WKY_NET_ERR_CONN_RESET;
    case ETIMEDOUT:    return WKY_NET_ERR_TIMED_OUT;
    case EAGAIN:
#if EWOULDBLOCK != EAGAIN
    case EWOULDBLOCK:
#endif
                       return WKY_NET_ERR_WOULD_BLOCK;
    case EINTR:        return WKY_NET_ERR_INTERRUPTED;
    case EACCES:
    case EPERM:        return WKY_NET_ERR_PERMISSION;
    case EBADF:        return WKY_NET_ERR_CLOSED;
    case EINVAL:
    case EAFNOSUPPORT: return WKY_NET_ERR_INVALID_ADDR;
    default:           return WKY_NET_ERR_IO;
    }
}

static void configure_socket(int fd) {
    int fl = fcntl(fd, F_GETFL);
    if (fl >= 0) (void)fcntl(fd, F_SETFL, fl | O_NONBLOCK);
    int fdfl = fcntl(fd, F_GETFD);
    if (fdfl >= 0) (void)fcntl(fd, F_SETFD, fdfl | FD_CLOEXEC);
#ifdef SO_NOSIGPIPE
    int one = 1;
    (void)setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#endif
}

static int32_t parse_ipv4(const uint8_t *ip, uint64_t ip_len, uint16_t port, struct sockaddr_in *out) {
    if (!ip || ip_len == 0 || ip_len >= 64) return WKY_NET_ERR_INVALID_ADDR;
    char buf[64];
    for (uint64_t i = 0; i < ip_len; ++i) {
        if (ip[i] == 0) return WKY_NET_ERR_INVALID_ADDR;
        buf[i] = (char)ip[i];
    }
    buf[ip_len] = '\0';
    memset(out, 0, sizeof(*out));
    out->sin_family = AF_INET;
    out->sin_port = htons(port);
    if (inet_pton(AF_INET, buf, &out->sin_addr) != 1) return WKY_NET_ERR_INVALID_ADDR;
    return WKY_NET_OK;
}

static int32_t wait_fd(int fd, short events, uint32_t timeout_ms) {
    struct pollfd pfd;
    pfd.fd = fd;
    pfd.events = events;
    pfd.revents = 0;
    int tmo = (timeout_ms == 0) ? -1 : (timeout_ms > 2147483647u ? 2147483647 : (int)timeout_ms);
    for (;;) {
        int r = poll(&pfd, 1, tmo);
        if (r > 0) return WKY_NET_OK;
        if (r == 0) return WKY_NET_ERR_TIMED_OUT;
        if (errno == EINTR) return WKY_NET_ERR_INTERRUPTED;
        return map_net_errno(errno);
    }
}

int32_t wky_net_close(int32_t fd) {
    if (fd < 0) return WKY_NET_OK;
    if (close(fd) != 0) return map_net_errno(errno);
    return WKY_NET_OK;
}

int32_t wky_net_local_port(int32_t fd, uint16_t *out_port) {
    if (fd < 0 || !out_port) return WKY_NET_ERR_CLOSED;
    struct sockaddr_in sa;
    socklen_t sl = sizeof(sa);
    if (getsockname(fd, (struct sockaddr *)&sa, &sl) != 0) return map_net_errno(errno);
    *out_port = ntohs(sa.sin_port);
    return WKY_NET_OK;
}

int32_t wky_net_shutdown_write(int32_t fd) {
    if (fd < 0) return WKY_NET_ERR_CLOSED;
    if (shutdown(fd, SHUT_WR) != 0) return map_net_errno(errno);
    return WKY_NET_OK;
}

int32_t wky_net_tcp_listen4(const uint8_t *ip, uint64_t ip_len, uint16_t port,
                            int32_t backlog, int32_t *out_fd) {
    if (!out_fd) return WKY_NET_ERR_INVALID_ADDR;
    *out_fd = -1;
    struct sockaddr_in sa;
    int32_t rc = parse_ipv4(ip, ip_len, port, &sa);
    if (rc != WKY_NET_OK) return rc;
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) return map_net_errno(errno);
    configure_socket(fd);
    int one = 1;
    (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    if (bind(fd, (struct sockaddr *)&sa, sizeof(sa)) != 0) {
        rc = map_net_errno(errno);
        close(fd);
        return rc;
    }
    if (listen(fd, backlog > 0 ? backlog : 16) != 0) {
        rc = map_net_errno(errno);
        close(fd);
        return rc;
    }
    *out_fd = fd;
    return WKY_NET_OK;
}

int32_t wky_net_tcp_accept(int32_t listen_fd, uint32_t timeout_ms, int32_t *out_client_fd) {
    if (listen_fd < 0 || !out_client_fd) return WKY_NET_ERR_CLOSED;
    *out_client_fd = -1;
    for (;;) {
        int cfd = accept(listen_fd, NULL, NULL);
        if (cfd >= 0) {
            configure_socket(cfd);
            *out_client_fd = cfd;
            return WKY_NET_OK;
        }
        if (errno == EINTR) return WKY_NET_ERR_INTERRUPTED;
        if (errno != EAGAIN
#if EWOULDBLOCK != EAGAIN
            && errno != EWOULDBLOCK
#endif
        ) {
            return map_net_errno(errno);
        }
        int32_t wrc = wait_fd(listen_fd, POLLIN, timeout_ms);
        if (wrc != WKY_NET_OK) return wrc;
    }
}

int32_t wky_net_tcp_connect4(const uint8_t *ip, uint64_t ip_len, uint16_t port,
                             uint32_t timeout_ms, int32_t *out_fd) {
    if (!out_fd) return WKY_NET_ERR_INVALID_ADDR;
    *out_fd = -1;
    struct sockaddr_in sa;
    int32_t rc = parse_ipv4(ip, ip_len, port, &sa);
    if (rc != WKY_NET_OK) return rc;
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) return map_net_errno(errno);
    configure_socket(fd);
    int cr = connect(fd, (struct sockaddr *)&sa, sizeof(sa));
    if (cr == 0) {
        *out_fd = fd;
        return WKY_NET_OK;
    }
    if (errno != EINPROGRESS) {
        rc = map_net_errno(errno);
        close(fd);
        return rc;
    }
    rc = wait_fd(fd, POLLOUT, timeout_ms);
    if (rc != WKY_NET_OK) {
        close(fd);
        return rc;
    }
    int so_err = 0;
    socklen_t len = sizeof(so_err);
    if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &so_err, &len) != 0) {
        rc = map_net_errno(errno);
        close(fd);
        return rc;
    }
    if (so_err != 0) {
        close(fd);
        return map_net_errno(so_err);
    }
    *out_fd = fd;
    return WKY_NET_OK;
}

int32_t wky_net_tcp_read(int32_t fd, uint8_t *dst, uint64_t cap,
                         uint32_t timeout_ms, uint64_t *out_n) {
    if (fd < 0 || !out_n) return WKY_NET_ERR_CLOSED;
    *out_n = 0;
    if (cap == 0) return WKY_NET_OK;
    if (!dst) return WKY_NET_ERR_INVALID_ADDR;
    for (;;) {
        ssize_t n = recv(fd, dst, (size_t)cap, 0);
        if (n >= 0) {
            *out_n = (uint64_t)n;
            return WKY_NET_OK;
        }
        if (errno == EINTR) return WKY_NET_ERR_INTERRUPTED;
        if (errno != EAGAIN
#if EWOULDBLOCK != EAGAIN
            && errno != EWOULDBLOCK
#endif
        ) {
            return map_net_errno(errno);
        }
        int32_t wrc = wait_fd(fd, POLLIN, timeout_ms);
        if (wrc != WKY_NET_OK) return wrc;
    }
}

int32_t wky_net_tcp_write(int32_t fd, const uint8_t *src, uint64_t len,
                          uint32_t timeout_ms, uint64_t *out_n) {
    if (fd < 0 || !out_n) return WKY_NET_ERR_CLOSED;
    *out_n = 0;
    if (len == 0) return WKY_NET_OK;
    if (!src) return WKY_NET_ERR_INVALID_ADDR;
    int flags = 0;
#ifdef MSG_NOSIGNAL
    flags |= MSG_NOSIGNAL;
#endif
    for (;;) {
        ssize_t n = send(fd, src, (size_t)len, flags);
        if (n >= 0) {
            *out_n = (uint64_t)n;
            return WKY_NET_OK;
        }
        if (errno == EINTR) return WKY_NET_ERR_INTERRUPTED;
        if (errno != EAGAIN
#if EWOULDBLOCK != EAGAIN
            && errno != EWOULDBLOCK
#endif
        ) {
            return map_net_errno(errno);
        }
        int32_t wrc = wait_fd(fd, POLLOUT, timeout_ms);
        if (wrc != WKY_NET_OK) return wrc;
    }
}

int32_t wky_net_udp_bind4(const uint8_t *ip, uint64_t ip_len, uint16_t port, int32_t *out_fd) {
    if (!out_fd) return WKY_NET_ERR_INVALID_ADDR;
    *out_fd = -1;
    struct sockaddr_in sa;
    int32_t rc = parse_ipv4(ip, ip_len, port, &sa);
    if (rc != WKY_NET_OK) return rc;
    int fd = socket(AF_INET, SOCK_DGRAM, 0);
    if (fd < 0) return map_net_errno(errno);
    configure_socket(fd);
    if (bind(fd, (struct sockaddr *)&sa, sizeof(sa)) != 0) {
        rc = map_net_errno(errno);
        close(fd);
        return rc;
    }
    *out_fd = fd;
    return WKY_NET_OK;
}

int32_t wky_net_udp_send_to4(int32_t fd, const uint8_t *ip, uint64_t ip_len, uint16_t port,
                             const uint8_t *src, uint64_t len, uint32_t timeout_ms, uint64_t *out_n) {
    if (fd < 0 || !out_n) return WKY_NET_ERR_CLOSED;
    *out_n = 0;
    struct sockaddr_in sa;
    int32_t rc = parse_ipv4(ip, ip_len, port, &sa);
    if (rc != WKY_NET_OK) return rc;
    if (len > 0 && !src) return WKY_NET_ERR_INVALID_ADDR;
    int flags = 0;
#ifdef MSG_NOSIGNAL
    flags |= MSG_NOSIGNAL;
#endif
    for (;;) {
        ssize_t n = sendto(fd, src ? src : (const uint8_t *)"", (size_t)len, flags,
                           (struct sockaddr *)&sa, sizeof(sa));
        if (n >= 0) {
            *out_n = (uint64_t)n;
            return WKY_NET_OK;
        }
        if (errno == EINTR) return WKY_NET_ERR_INTERRUPTED;
        if (errno != EAGAIN
#if EWOULDBLOCK != EAGAIN
            && errno != EWOULDBLOCK
#endif
        ) {
            return map_net_errno(errno);
        }
        int32_t wrc = wait_fd(fd, POLLOUT, timeout_ms);
        if (wrc != WKY_NET_OK) return wrc;
    }
}

int32_t wky_net_udp_recv_from4(int32_t fd, uint8_t *dst, uint64_t cap, uint32_t timeout_ms,
                               uint8_t *out_ip, uint64_t out_ip_cap, uint64_t *out_ip_len,
                               uint16_t *out_port, uint64_t *out_n) {
    if (fd < 0 || !out_n) return WKY_NET_ERR_CLOSED;
    *out_n = 0;
    if (out_ip_len) *out_ip_len = 0;
    if (out_port) *out_port = 0;
    if (cap > 0 && !dst) return WKY_NET_ERR_INVALID_ADDR;
    uint8_t dummy = 0;
    for (;;) {
        struct sockaddr_in peer;
        memset(&peer, 0, sizeof(peer));
        struct iovec iov;
        iov.iov_base = (cap > 0) ? dst : &dummy;
        iov.iov_len = (size_t)cap;
        struct msghdr msg;
        memset(&msg, 0, sizeof(msg));
        msg.msg_name = &peer;
        msg.msg_namelen = sizeof(peer);
        msg.msg_iov = &iov;
        msg.msg_iovlen = 1;
        ssize_t n = recvmsg(fd, &msg, 0);
        if (n >= 0) {
            *out_n = (uint64_t)n;
            if (out_port) *out_port = ntohs(peer.sin_port);
            if (out_ip && out_ip_len) {
                char ipbuf[INET_ADDRSTRLEN];
                if (inet_ntop(AF_INET, &peer.sin_addr, ipbuf, sizeof(ipbuf))) {
                    uint64_t l = (uint64_t)strlen(ipbuf);
                    if (l <= out_ip_cap) {
                        memcpy(out_ip, ipbuf, (size_t)l);
                        *out_ip_len = l;
                    }
                }
            }
            if (msg.msg_flags & MSG_TRUNC) return WKY_NET_ERR_TRUNCATED;
            return WKY_NET_OK;
        }
        if (errno == EINTR) return WKY_NET_ERR_INTERRUPTED;
        if (errno != EAGAIN
#if EWOULDBLOCK != EAGAIN
            && errno != EWOULDBLOCK
#endif
        ) {
            return map_net_errno(errno);
        }
        int32_t wrc = wait_fd(fd, POLLIN, timeout_ms);
        if (wrc != WKY_NET_OK) return wrc;
    }
}
