#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "wky_floor.h"
#include <errno.h>
#include <fcntl.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static _Atomic uint64_t g_live_bytes = 0;
static _Atomic uint64_t g_peak_bytes = 0;
static _Atomic uint64_t g_alloc_count = 0;
static _Atomic uint64_t g_free_count = 0;

static WkyFault make_fault(WkyFaultKind kind, int32_t err) {
    WkyFault f;
    f.kind = kind;
    f.os_errno = err;
    return f;
}

const char *wky_floor_trust_stamp(void) {
#if defined(__linux__) && (defined(__x86_64__) || defined(__aarch64__))
    return "DIRECT_SYSCALL";
#elif defined(__APPLE__)
    return "HOST_OS_LIBC";
#else
    return "HOST_OS_LIBC";
#endif
}

void *wky_floor_try_alloc(size_t count, size_t elem_size, WkyFault *fault_out) {
    int zero_req = (count == 0 || elem_size == 0);
    if (zero_req) {
        count = 1;
        elem_size = 1;
    }
    if (count > SIZE_MAX / elem_size) {
        if (fault_out) *fault_out = make_fault(WKY_FAULT_OOM, ENOMEM);
        return NULL;
    }
    size_t total = zero_req ? 0 : (count * elem_size);
    void *p = calloc(count, elem_size);
    if (!p) {
        if (fault_out) *fault_out = make_fault(WKY_FAULT_OOM, ENOMEM);
        return NULL;
    }
    atomic_fetch_add_explicit(&g_alloc_count, 1u, memory_order_relaxed);
    uint64_t live = atomic_fetch_add_explicit(&g_live_bytes, (uint64_t)total, memory_order_relaxed) + (uint64_t)total;
    uint64_t peak = atomic_load_explicit(&g_peak_bytes, memory_order_relaxed);
    while (live > peak &&
           !atomic_compare_exchange_weak_explicit(&g_peak_bytes, &peak, live,
                                                  memory_order_relaxed, memory_order_relaxed)) {}
    if (fault_out) *fault_out = make_fault(WKY_FAULT_NONE, 0);
    return p;
}

void wky_floor_free(void *ptr, size_t total_bytes) {
    if (!ptr) return;
    atomic_fetch_add_explicit(&g_free_count, 1u, memory_order_relaxed);
    uint64_t cur = atomic_load_explicit(&g_live_bytes, memory_order_relaxed);
    for (;;) {
        uint64_t next = (cur >= (uint64_t)total_bytes) ? (cur - (uint64_t)total_bytes) : 0u;
        if (atomic_compare_exchange_weak_explicit(&g_live_bytes, &cur, next,
                                                  memory_order_relaxed, memory_order_relaxed))
            break;
    }
    free(ptr);
}

WkyFloorStats wky_floor_stats(void) {
    WkyFloorStats s;
    s.live_bytes = atomic_load_explicit(&g_live_bytes, memory_order_acquire);
    s.peak_bytes = atomic_load_explicit(&g_peak_bytes, memory_order_acquire);
    s.alloc_count = atomic_load_explicit(&g_alloc_count, memory_order_acquire);
    s.free_count = atomic_load_explicit(&g_free_count, memory_order_acquire);
    return s;
}

void wky_floor_stats_reset(void) {
    atomic_store_explicit(&g_live_bytes, 0u, memory_order_release);
    atomic_store_explicit(&g_peak_bytes, 0u, memory_order_release);
    atomic_store_explicit(&g_alloc_count, 0u, memory_order_release);
    atomic_store_explicit(&g_free_count, 0u, memory_order_release);
}

#if defined(__linux__) && defined(__x86_64__)
static long wky_sys3(long nr, long a1, long a2, long a3) {
    long ret;
    __asm__ volatile("syscall" : "=a"(ret) : "a"(nr), "D"(a1), "S"(a2), "d"(a3) : "rcx", "r11", "memory");
    return ret;
}
static long wky_sys4(long nr, long a1, long a2, long a3, long a4) {
    long ret;
    register long r10 __asm__("r10") = a4;
    __asm__ volatile("syscall" : "=a"(ret) : "a"(nr), "D"(a1), "S"(a2), "d"(a3), "r"(r10) : "rcx", "r11", "memory");
    return ret;
}
#define WKY_SYS_READ    0
#define WKY_SYS_WRITE   1
#define WKY_SYS_CLOSE   3
#define WKY_SYS_OPENAT  257
#elif defined(__linux__) && defined(__aarch64__)
static long wky_sys3(long nr, long a1, long a2, long a3) {
    register long x8 __asm__("x8") = nr;
    register long x0 __asm__("x0") = a1;
    register long x1 __asm__("x1") = a2;
    register long x2 __asm__("x2") = a3;
    __asm__ volatile("svc #0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2) : "memory");
    return x0;
}
static long wky_sys4(long nr, long a1, long a2, long a3, long a4) {
    register long x8 __asm__("x8") = nr;
    register long x0 __asm__("x0") = a1;
    register long x1 __asm__("x1") = a2;
    register long x2 __asm__("x2") = a3;
    register long x3 __asm__("x3") = a4;
    __asm__ volatile("svc #0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2), "r"(x3) : "memory");
    return x0;
}
#define WKY_SYS_CLOSE   57
#define WKY_SYS_READ    63
#define WKY_SYS_WRITE   64
#define WKY_SYS_OPENAT  56
#endif

static int open_flags_to_posix(WkyOpenFlags flags) {
    switch (flags) {
    case WKY_OPEN_READ:        return O_RDONLY;
    case WKY_OPEN_WRITE_TRUNC: return O_WRONLY | O_CREAT | O_TRUNC;
    case WKY_OPEN_APPEND:      return O_WRONLY | O_CREAT | O_APPEND;
    }
    return -1;
}

WkyFd wky_floor_open(const char *path, WkyOpenFlags flags, WkyFault *fault_out) {
    WkyFd invalid = { -1, 0 };
    int pflags = open_flags_to_posix(flags);
    if (!path || pflags < 0) {
        if (fault_out) *fault_out = make_fault(WKY_FAULT_IO, EINVAL);
        return invalid;
    }
#if defined(__linux__) && (defined(__x86_64__) || defined(__aarch64__))
    long r = wky_sys4(WKY_SYS_OPENAT, AT_FDCWD, (long)path, (long)pflags, 0644);
    if (r < 0) {
        if (fault_out) *fault_out = make_fault(WKY_FAULT_IO, (int32_t)(-r));
        return invalid;
    }
    if (fault_out) *fault_out = make_fault(WKY_FAULT_NONE, 0);
    return (WkyFd){ (int32_t)r, 1 };
#else
    int fd = open(path, pflags, 0644);
    if (fd < 0) {
        if (fault_out) *fault_out = make_fault(WKY_FAULT_IO, errno);
        return invalid;
    }
    if (fault_out) *fault_out = make_fault(WKY_FAULT_NONE, 0);
    return (WkyFd){ (int32_t)fd, 1 };
#endif
}

WkyFloorIoResult wky_floor_read(WkyFd *fd, uint8_t *buf, size_t len) {
    WkyFloorIoResult res;
    memset(&res, 0, sizeof(res));
    if (!fd || !fd->valid || fd->raw_fd < 0 || (!buf && len > 0)) {
        res.fault = make_fault(WKY_FAULT_IO, EBADF);
        return res;
    }
#if defined(__linux__) && (defined(__x86_64__) || defined(__aarch64__))
    long r = wky_sys3(WKY_SYS_READ, (long)fd->raw_fd, (long)buf, (long)len);
    if (r < 0) {
        int32_t e = (int32_t)(-r);
        if (e == EINTR || e == EAGAIN) res.retry = 1;
        res.fault = make_fault(WKY_FAULT_IO, e);
        return res;
    }
    res.ok = 1;
    res.bytes = (uint64_t)r;
    return res;
#else
    ssize_t r = read(fd->raw_fd, buf, len);
    if (r < 0) {
        if (errno == EINTR || errno == EAGAIN) res.retry = 1;
        res.fault = make_fault(WKY_FAULT_IO, errno);
        return res;
    }
    res.ok = 1;
    res.bytes = (uint64_t)r;
    return res;
#endif
}

WkyFloorIoResult wky_floor_write(WkyFd *fd, const uint8_t *buf, size_t len) {
    WkyFloorIoResult res;
    memset(&res, 0, sizeof(res));
    if (!fd || !fd->valid || fd->raw_fd < 0 || (!buf && len > 0)) {
        res.fault = make_fault(WKY_FAULT_IO, EBADF);
        return res;
    }
#if defined(__linux__) && (defined(__x86_64__) || defined(__aarch64__))
    long r = wky_sys3(WKY_SYS_WRITE, (long)fd->raw_fd, (long)buf, (long)len);
    if (r < 0) {
        int32_t e = (int32_t)(-r);
        if (e == EINTR || e == EAGAIN) res.retry = 1;
        res.fault = make_fault(WKY_FAULT_IO, e);
        return res;
    }
    res.ok = 1;
    res.bytes = (uint64_t)r;
    return res;
#else
    ssize_t r = write(fd->raw_fd, buf, len);
    if (r < 0) {
        if (errno == EINTR || errno == EAGAIN) res.retry = 1;
        res.fault = make_fault(WKY_FAULT_IO, errno);
        return res;
    }
    res.ok = 1;
    res.bytes = (uint64_t)r;
    return res;
#endif
}

void wky_floor_close(WkyFd *fd) {
    if (!fd || !fd->valid || fd->raw_fd < 0) return;
#if defined(__linux__) && (defined(__x86_64__) || defined(__aarch64__))
    (void)wky_sys3(WKY_SYS_CLOSE, (long)fd->raw_fd, 0, 0);
#else
    (void)close(fd->raw_fd);
#endif
    fd->raw_fd = -1;
    fd->valid = 0;
}
