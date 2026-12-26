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

#include "wky_sys_posix.h"

#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <spawn.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#if defined(__APPLE__) || defined(__linux__)
#include <sys/random.h>
#endif

extern char **environ;

static int has_nul(const uint8_t *p, uint64_t len) {
    if (!p && len > 0) return 1;
    for (uint64_t i = 0; i < len; ++i) {
        if (p[i] == 0) return 1;
    }
    return 0;
}

static int copy_to_cstr(const uint8_t *p, uint64_t len, char **out) {
    if (has_nul(p, len)) return WKY_SYS_ERR_EMBEDDED_NUL;
    if (len > (uint64_t)(SIZE_MAX - 1)) return WKY_SYS_ERR_INVALID_INPUT;
    char *s = (char *)malloc((size_t)len + 1u);
    if (!s) return WKY_SYS_ERR_IO;
    if (len > 0) memcpy(s, p, (size_t)len);
    s[len] = '\0';
    *out = s;
    return WKY_SYS_OK;
}

static int32_t map_sys_errno(int err) {
    switch (err) {
    case ENOENT: return WKY_SYS_ERR_NOT_FOUND;
    case EACCES:
    case EPERM:  return WKY_SYS_ERR_PERMISSION;
    case EINTR:  return WKY_SYS_ERR_INTERRUPTED;
    case EINVAL: return WKY_SYS_ERR_INVALID_INPUT;
    default:     return WKY_SYS_ERR_IO;
    }
}

int32_t wky_sys_monotonic_ns(uint64_t *out_ns) {
    if (!out_ns) return WKY_SYS_ERR_INVALID_INPUT;
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return map_sys_errno(errno);
    if (ts.tv_sec < 0 || ts.tv_nsec < 0) return WKY_SYS_ERR_IO;
    uint64_t sec = (uint64_t)ts.tv_sec;
    uint64_t nsec = (uint64_t)ts.tv_nsec;
    if (sec > UINT64_MAX / UINT64_C(1000000000)) return WKY_SYS_ERR_LIMIT_EXCEEDED;
    uint64_t base = sec * UINT64_C(1000000000);
    if (nsec > UINT64_MAX - base) return WKY_SYS_ERR_LIMIT_EXCEEDED;
    *out_ns = base + nsec;
    return WKY_SYS_OK;
}

int32_t wky_sys_realtime_ns(int64_t *out_unix_ns) {
    if (!out_unix_ns) return WKY_SYS_ERR_INVALID_INPUT;
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) != 0) return map_sys_errno(errno);
    int64_t sec = (int64_t)ts.tv_sec;
    int64_t nsec = (int64_t)ts.tv_nsec;
    if (sec > INT64_MAX / INT64_C(1000000000) || sec < INT64_MIN / INT64_C(1000000000))
        return WKY_SYS_ERR_LIMIT_EXCEEDED;
    int64_t base = sec * INT64_C(1000000000);
    if ((nsec > 0 && base > INT64_MAX - nsec) || (nsec < 0 && base < INT64_MIN - nsec))
        return WKY_SYS_ERR_LIMIT_EXCEEDED;
    *out_unix_ns = base + nsec;
    return WKY_SYS_OK;
}

int32_t wky_sys_entropy(uint8_t *dst, uint64_t len) {
    if (len == 0) return WKY_SYS_OK;
    if (!dst) return WKY_SYS_ERR_INVALID_INPUT;
    uint64_t off = 0;
    while (off < len) {
        uint64_t rem = len - off;
        size_t chunk = (rem > 256u) ? 256u : (size_t)rem;
        if (getentropy(dst + off, chunk) != 0) {
            return map_sys_errno(errno);
        }
        off += (uint64_t)chunk;
    }
    return WKY_SYS_OK;
}

uint32_t wky_sys_pid(void) {
    return (uint32_t)getpid();
}

int32_t wky_sys_platform_id(void) {
#if defined(__APPLE__)
    return 1;
#elif defined(__linux__)
    return 2;
#else
    return 3;
#endif
}

int32_t wky_sys_env_get(const uint8_t *name, uint64_t name_len,
                        uint8_t *dst, uint64_t dst_cap, uint64_t *out_len) {
    if (!out_len || name_len == 0 || !name) return WKY_SYS_ERR_INVALID_INPUT;
    for (uint64_t i = 0; i < name_len; ++i) {
        if (name[i] == 0) return WKY_SYS_ERR_EMBEDDED_NUL;
        if (name[i] == '=') return WKY_SYS_ERR_INVALID_INPUT;
    }
    char *cname = NULL;
    int32_t rc = copy_to_cstr(name, name_len, &cname);
    if (rc != WKY_SYS_OK) return rc;
    const char *val = getenv(cname);
    free(cname);
    if (!val) return WKY_SYS_ERR_NOT_FOUND;
    uint64_t vlen = (uint64_t)strlen(val);
    *out_len = vlen;
    if (vlen > dst_cap) return WKY_SYS_ERR_BUFFER_TOO_SMALL;
    if (vlen > 0) {
        if (!dst) return WKY_SYS_ERR_INVALID_INPUT;
        memcpy(dst, val, (size_t)vlen);
    }
    return WKY_SYS_OK;
}

int32_t wky_sys_getcwd(uint8_t *dst, uint64_t dst_cap, uint64_t *out_len) {
    if (!out_len || !dst || dst_cap == 0) return WKY_SYS_ERR_INVALID_INPUT;
    char stack_buf[4096];
    char *res = getcwd(stack_buf, sizeof(stack_buf));
    if (!res) {
        if (errno == ERANGE) return WKY_SYS_ERR_BUFFER_TOO_SMALL;
        return map_sys_errno(errno);
    }
    uint64_t len = (uint64_t)strlen(res);
    *out_len = len;
    if (len > dst_cap) return WKY_SYS_ERR_BUFFER_TOO_SMALL;
    memcpy(dst, res, (size_t)len);
    return WKY_SYS_OK;
}

static int32_t unpack_argv(const uint8_t *buf, uint64_t len, uint32_t argc,
                           char *exe_cstr, char ***out_argv, char **out_storage) {
    if (argc > 1024u) return WKY_SYS_ERR_LIMIT_EXCEEDED;
    char **argv = (char **)calloc((size_t)argc + 2u, sizeof(char *));
    if (!argv) return WKY_SYS_ERR_IO;
    char *copy = NULL;
    if (argc == 0) {
        argv[0] = exe_cstr;
        argv[1] = NULL;
        *out_argv = argv;
        *out_storage = NULL;
        return WKY_SYS_OK;
    }
    if (!buf || len == 0) {
        free(argv);
        return WKY_SYS_ERR_INVALID_INPUT;
    }
    copy = (char *)malloc((size_t)len);
    if (!copy) {
        free(argv);
        return WKY_SYS_ERR_IO;
    }
    memcpy(copy, buf, (size_t)len);
    /* Caller packs `argc` NUL-terminated strings; argv[0] is exe unless caller included it. */
    uint64_t pos = 0;
    argv[0] = exe_cstr;
    for (uint32_t i = 0; i < argc; ++i) {
        if (pos >= len) {
            free(copy);
            free(argv);
            return WKY_SYS_ERR_INVALID_INPUT;
        }
        uint64_t start = pos;
        while (pos < len && copy[pos] != '\0') pos++;
        if (pos >= len) {
            free(copy);
            free(argv);
            return WKY_SYS_ERR_INVALID_INPUT;
        }
        argv[i + 1u] = copy + start;
        pos++;
    }
    if (pos != len) {
        free(copy);
        free(argv);
        return WKY_SYS_ERR_INVALID_INPUT;
    }
    argv[argc + 1u] = NULL;
    *out_argv = argv;
    *out_storage = copy;
    return WKY_SYS_OK;
}

static void set_cloexec(int fd) {
    int fl = fcntl(fd, F_GETFD);
    if (fl >= 0) (void)fcntl(fd, F_SETFD, fl | FD_CLOEXEC);
}

int32_t wky_proc_spawn(const uint8_t *exe, uint64_t exe_len,
                       const uint8_t *argv_buf, uint64_t argv_len, uint32_t argc,
                       int32_t *out_pid, int32_t *out_stdout_fd, int32_t *out_stderr_fd) {
    if (!exe || exe_len == 0 || !out_pid || !out_stdout_fd || !out_stderr_fd)
        return WKY_SYS_ERR_INVALID_INPUT;
    *out_pid = -1;
    *out_stdout_fd = -1;
    *out_stderr_fd = -1;

    char *cexe = NULL;
    int32_t rc = copy_to_cstr(exe, exe_len, &cexe);
    if (rc != WKY_SYS_OK) return rc;

    char **argv = NULL;
    char *arg_storage = NULL;
    rc = unpack_argv(argv_buf, argv_len, argc, cexe, &argv, &arg_storage);
    if (rc != WKY_SYS_OK) {
        free(cexe);
        return rc;
    }

    int p_out[2] = { -1, -1 };
    int p_err[2] = { -1, -1 };
    if (pipe(p_out) != 0) {
        rc = map_sys_errno(errno);
        free(arg_storage); free(argv); free(cexe);
        return rc;
    }
    if (pipe(p_err) != 0) {
        rc = map_sys_errno(errno);
        close(p_out[0]); close(p_out[1]);
        free(arg_storage); free(argv); free(cexe);
        return rc;
    }
    set_cloexec(p_out[0]);
    set_cloexec(p_err[0]);

    posix_spawn_file_actions_t fa;
    if (posix_spawn_file_actions_init(&fa) != 0) {
        close(p_out[0]); close(p_out[1]);
        close(p_err[0]); close(p_err[1]);
        free(arg_storage); free(argv); free(cexe);
        return WKY_SYS_ERR_IO;
    }
    int src_err = 0;
    if ((src_err = posix_spawn_file_actions_adddup2(&fa, p_out[1], STDOUT_FILENO)) != 0 ||
        (src_err = posix_spawn_file_actions_adddup2(&fa, p_err[1], STDERR_FILENO)) != 0 ||
        (src_err = posix_spawn_file_actions_addclose(&fa, p_out[0])) != 0 ||
        (src_err = posix_spawn_file_actions_addclose(&fa, p_out[1])) != 0 ||
        (src_err = posix_spawn_file_actions_addclose(&fa, p_err[0])) != 0 ||
        (src_err = posix_spawn_file_actions_addclose(&fa, p_err[1])) != 0) {
        posix_spawn_file_actions_destroy(&fa);
        close(p_out[0]); close(p_out[1]);
        close(p_err[0]); close(p_err[1]);
        free(arg_storage); free(argv); free(cexe);
        return map_sys_errno(src_err);
    }

    pid_t pid = -1;
    int sp = (strchr(cexe, '/') != NULL)
                 ? posix_spawn(&pid, cexe, &fa, NULL, argv, environ)
                 : posix_spawnp(&pid, cexe, &fa, NULL, argv, environ);

    posix_spawn_file_actions_destroy(&fa);
    close(p_out[1]);
    close(p_err[1]);
    free(arg_storage);
    free(argv);
    free(cexe);

    if (sp != 0) {
        close(p_out[0]);
        close(p_err[0]);
        return map_sys_errno(sp);
    }
    *out_pid = (int32_t)pid;
    *out_stdout_fd = p_out[0];
    *out_stderr_fd = p_err[0];
    return WKY_SYS_OK;
}

int32_t wky_proc_wait(int32_t pid, int32_t no_hang,
                      int32_t *out_done, int32_t *out_kind, int32_t *out_code) {
    if (pid <= 0 || !out_done || !out_kind || !out_code) return WKY_SYS_ERR_INVALID_INPUT;
    *out_done = 0;
    *out_kind = 0;
    *out_code = 0;
    int status = 0;
    pid_t r;
    do {
        r = waitpid((pid_t)pid, &status, no_hang ? WNOHANG : 0);
    } while (r < 0 && errno == EINTR);
    if (r < 0) return map_sys_errno(errno);
    if (r == 0) return WKY_SYS_OK;
    *out_done = 1;
    if (WIFEXITED(status)) {
        *out_kind = 0;
        *out_code = WEXITSTATUS(status);
    } else if (WIFSIGNALED(status)) {
        *out_kind = 1;
        *out_code = WTERMSIG(status);
    } else {
        *out_kind = 2;
        *out_code = status;
    }
    return WKY_SYS_OK;
}

int32_t wky_proc_kill(int32_t pid, int32_t sig) {
    if (pid <= 0 || sig <= 0) return WKY_SYS_ERR_INVALID_INPUT;
    if (kill((pid_t)pid, sig) != 0) return map_sys_errno(errno);
    return WKY_SYS_OK;
}

int32_t wky_proc_close_fd(int32_t fd) {
    if (fd < 0) return WKY_SYS_OK;
    if (close(fd) != 0) return map_sys_errno(errno);
    return WKY_SYS_OK;
}

int32_t wky_proc_read_pipe(int32_t fd, uint8_t *dst, uint64_t dst_cap,
                           uint64_t max_bytes, uint64_t *out_len) {
    if (fd < 0 || !out_len) return WKY_SYS_ERR_INVALID_INPUT;
    uint64_t limit = (max_bytes < dst_cap) ? max_bytes : dst_cap;
    uint64_t total = 0;
    for (;;) {
        uint8_t sink[256];
        uint8_t *target = (total < limit && dst) ? (dst + total) : sink;
        size_t want = (total < limit && dst) ? (size_t)(limit - total) : sizeof(sink);
        ssize_t n;
        do {
            n = read(fd, target, want);
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            *out_len = total;
            return map_sys_errno(errno);
        }
        if (n == 0) {
            *out_len = total;
            return WKY_SYS_OK;
        }
        if (total < limit && dst) {
            total += (uint64_t)n;
        } else {
            *out_len = total;
            return WKY_SYS_ERR_LIMIT_EXCEEDED;
        }
    }
}

static void set_nonblock(int fd) {
    int fl = fcntl(fd, F_GETFL);
    if (fl >= 0) (void)fcntl(fd, F_SETFL, fl | O_NONBLOCK);
}

int32_t wky_proc_run_capture(const uint8_t *exe, uint64_t exe_len,
                             const uint8_t *argv_buf, uint64_t argv_len, uint32_t argc,
                             uint8_t *stdout_dst, uint64_t stdout_cap, uint64_t *out_stdout_len,
                             uint8_t *stderr_dst, uint64_t stderr_cap, uint64_t *out_stderr_len,
                             uint32_t timeout_ms, int32_t *out_kind, int32_t *out_code) {
    if (!out_stdout_len || !out_stderr_len || !out_kind || !out_code)
        return WKY_SYS_ERR_INVALID_INPUT;
    *out_stdout_len = 0;
    *out_stderr_len = 0;
    *out_kind = 0;
    *out_code = 0;

    int32_t pid = -1, out_fd = -1, err_fd = -1;
    int32_t rc = wky_proc_spawn(exe, exe_len, argv_buf, argv_len, argc, &pid, &out_fd, &err_fd);
    if (rc != WKY_SYS_OK) return rc;

    set_nonblock(out_fd);
    set_nonblock(err_fd);
    uint64_t start_ns = 0;
    (void)wky_sys_monotonic_ns(&start_ns);

    int out_open = 1, err_open = 1;
    int32_t cap_err = WKY_SYS_OK;

    while (out_open || err_open) {
        int poll_ms = -1;
        if (timeout_ms > 0) {
            uint64_t now_ns = 0;
            (void)wky_sys_monotonic_ns(&now_ns);
            uint64_t elapsed_ms = (now_ns >= start_ns) ? ((now_ns - start_ns) / UINT64_C(1000000)) : 0;
            if (elapsed_ms >= (uint64_t)timeout_ms) {
                (void)kill((pid_t)pid, SIGKILL);
                cap_err = WKY_SYS_ERR_TIMEOUT;
                break;
            }
            uint64_t rem = (uint64_t)timeout_ms - elapsed_ms;
            poll_ms = (rem > 60000u) ? 60000 : (int)rem;
        }
        struct pollfd fds[2];
        fds[0].fd = out_open ? out_fd : -1;
        fds[0].events = POLLIN;
        fds[0].revents = 0;
        fds[1].fd = err_open ? err_fd : -1;
        fds[1].events = POLLIN;
        fds[1].revents = 0;
        int pr = poll(fds, 2, poll_ms);
        if (pr < 0) {
            if (errno == EINTR) continue;
            cap_err = map_sys_errno(errno);
            (void)kill((pid_t)pid, SIGKILL);
            break;
        }
        if (pr == 0) continue;

        for (int s = 0; s < 2; ++s) {
            int *is_open = (s == 0) ? &out_open : &err_open;
            if (!*is_open || !(fds[s].revents & (POLLIN | POLLHUP | POLLERR | POLLNVAL))) continue;
            int fd = (s == 0) ? out_fd : err_fd;
            uint8_t *dst = (s == 0) ? stdout_dst : stderr_dst;
            uint64_t cap = (s == 0) ? stdout_cap : stderr_cap;
            uint64_t *tot = (s == 0) ? out_stdout_len : out_stderr_len;
            for (;;) {
                uint8_t sink[256];
                uint8_t *target = (*tot < cap && dst) ? (dst + *tot) : sink;
                size_t want = (*tot < cap && dst) ? (size_t)(cap - *tot) : sizeof(sink);
                ssize_t n = read(fd, target, want);
                if (n > 0) {
                    if (*tot < cap && dst) {
                        *tot += (uint64_t)n;
                    } else {
                        cap_err = WKY_SYS_ERR_LIMIT_EXCEEDED;
                        (void)kill((pid_t)pid, SIGKILL);
                        *is_open = 0;
                        break;
                    }
                } else if (n == 0) {
                    *is_open = 0;
                    break;
                } else if (errno == EAGAIN || errno == EWOULDBLOCK) {
                    break;
                } else if (errno == EINTR) {
                    continue;
                } else {
                    cap_err = map_sys_errno(errno);
                    *is_open = 0;
                    break;
                }
            }
        }
        if (cap_err != WKY_SYS_OK) break;
    }

    (void)close(out_fd);
    (void)close(err_fd);
    int32_t done = 0;
    int32_t wrc = wky_proc_wait(pid, 0, &done, out_kind, out_code);
    if (cap_err != WKY_SYS_OK) return cap_err;
    return wrc;
}
