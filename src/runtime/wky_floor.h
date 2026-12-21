#ifndef WKY_FLOOR_H
#define WKY_FLOOR_H

#include <stddef.h>
#include <stdint.h>

/* Sealed fault tokens — constructible ONLY inside wky_floor.c.
 * Zero unverified EBADF/EINVAL laundering on valid linear WkyFd handles. */
typedef enum {
    WKY_FAULT_NONE = 0,
    WKY_FAULT_OOM  = 1,
    WKY_FAULT_IO   = 2
} WkyFaultKind;

typedef struct WkyFault {
    WkyFaultKind kind;
    int32_t os_errno;
} WkyFault;

/* Closed capability flag enum (prevents arbitrary integer flags -> EINVAL). */
typedef enum {
    WKY_OPEN_READ = 1,
    WKY_OPEN_WRITE_TRUNC = 2,
    WKY_OPEN_APPEND = 3
} WkyOpenFlags;

/* Linear OS file descriptor capability (invalid when raw_fd < 0). */
typedef struct WkyFd {
    int32_t raw_fd;
    uint32_t valid;
} WkyFd;

typedef struct WkyFloorIoResult {
    uint64_t bytes;
    int32_t ok;       /* 1 = success (may be short count), 0 = Fault<Io> */
    int32_t retry;    /* 1 = EINTR or EAGAIN (caller may retry) */
    WkyFault fault;
} WkyFloorIoResult;

typedef struct WkyFloorStats {
    uint64_t live_bytes;
    uint64_t peak_bytes;
    uint64_t alloc_count;
    uint64_t free_count;
} WkyFloorStats;

/* Runtime trust-surface stamp ("DIRECT_SYSCALL" on Linux, "HOST_OS_LIBC" on macOS). */
const char *wky_floor_trust_stamp(void);

/* Fallible zero-initialized allocation returning sealed Fault<Oom> on failure. */
void *wky_floor_try_alloc(size_t count, size_t elem_size, WkyFault *fault_out);
void wky_floor_free(void *ptr, size_t total_bytes);
WkyFloorStats wky_floor_stats(void);
void wky_floor_stats_reset(void);

/* Linear Fd operations via closed flag enum (direct syscall on Linux, libSystem on macOS). */
WkyFd wky_floor_open(const char *path, WkyOpenFlags flags, WkyFault *fault_out);
WkyFloorIoResult wky_floor_read(WkyFd *fd, uint8_t *buf, size_t len);
WkyFloorIoResult wky_floor_write(WkyFd *fd, const uint8_t *buf, size_t len);
void wky_floor_close(WkyFd *fd);

#endif
