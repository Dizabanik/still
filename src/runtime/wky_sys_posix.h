/* SPDX-License-Identifier: Apache-2.0 */
/* Strict C11 POSIX shim for clocks, OS entropy, environment, cwd/pid, and posix_spawn processes. */
#ifndef WKY_SYS_POSIX_H
#define WKY_SYS_POSIX_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

enum {
    WKY_SYS_OK = 0,
    WKY_SYS_ERR_NOT_FOUND = 1,
    WKY_SYS_ERR_BUFFER_TOO_SMALL = 2,
    WKY_SYS_ERR_INVALID_INPUT = 3,
    WKY_SYS_ERR_EMBEDDED_NUL = 4,
    WKY_SYS_ERR_PERMISSION = 5,
    WKY_SYS_ERR_INTERRUPTED = 6,
    WKY_SYS_ERR_LIMIT_EXCEEDED = 7,
    WKY_SYS_ERR_IO = 8,
    WKY_SYS_ERR_TIMEOUT = 9
};

/* Clocks */
int32_t wky_sys_monotonic_ns(uint64_t *out_ns);
int32_t wky_sys_realtime_ns(int64_t *out_unix_ns);

/* OS cryptographic entropy (getentropy in <=256B chunks; zero fallback to weak PRNG) */
int32_t wky_sys_entropy(uint8_t *dst, uint64_t len);

/* Process metadata / environment */
uint32_t wky_sys_pid(void);
int32_t wky_sys_platform_id(void); /* 1 = darwin, 2 = linux, 3 = other */
int32_t wky_sys_env_get(const uint8_t *name, uint64_t name_len,
                        uint8_t *dst, uint64_t dst_cap, uint64_t *out_len);
int32_t wky_sys_getcwd(uint8_t *dst, uint64_t dst_cap, uint64_t *out_len);

/* Subprocess spawning via posix_spawn (explicit argv, NEVER invokes a shell).
 * `argv_buf` holds `argc` NUL-terminated strings packed back-to-back; `argv_len` is total bytes.
 * Returns pid > 0 and readable stdout/stderr pipe fds (caller owns & closes them). */
int32_t wky_proc_spawn(const uint8_t *exe, uint64_t exe_len,
                       const uint8_t *argv_buf, uint64_t argv_len, uint32_t argc,
                       int32_t *out_pid, int32_t *out_stdout_fd, int32_t *out_stderr_fd);

/* Wait for child pid. `out_kind`: 0 = exited (`out_code` = exit status), 1 = signaled (`out_code` = sig). */
int32_t wky_proc_wait(int32_t pid, int32_t no_hang,
                      int32_t *out_done, int32_t *out_kind, int32_t *out_code);

/* Send signal (e.g. SIGTERM=15, SIGKILL=9) to child pid. */
int32_t wky_proc_kill(int32_t pid, int32_t sig);

/* Bounded drain of a non-blocking/pipe fd up to `max_bytes`. Distinguishes exact fit vs LimitExceeded. */
int32_t wky_proc_read_pipe(int32_t fd, uint8_t *dst, uint64_t dst_cap,
                           uint64_t max_bytes, uint64_t *out_len);

/* Close raw pipe fd. */
int32_t wky_proc_close_fd(int32_t fd);

/* Helper: spawn + capture stdout & stderr into caller buffers + wait + close pipes cleanly. */
int32_t wky_proc_run_capture(const uint8_t *exe, uint64_t exe_len,
                             const uint8_t *argv_buf, uint64_t argv_len, uint32_t argc,
                             uint8_t *stdout_dst, uint64_t stdout_cap, uint64_t *out_stdout_len,
                             uint8_t *stderr_dst, uint64_t stderr_cap, uint64_t *out_stderr_len,
                             uint32_t timeout_ms, int32_t *out_kind, int32_t *out_code);

#ifdef __cplusplus
}
#endif

#endif /* WKY_SYS_POSIX_H */
