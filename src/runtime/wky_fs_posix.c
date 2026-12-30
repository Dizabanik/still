/* SPDX-License-Identifier: Apache-2.0 */
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#else
#define _POSIX_C_SOURCE 200809L
#endif
#include "wky_fs_posix.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

static int32_t map_errno(int e) {
    switch (e) {
    case ENOENT: return WKY_FS_ERR_NOT_FOUND;
    case EACCES:
    case EPERM:  return WKY_FS_ERR_PERMISSION;
    case ELOOP:  return WKY_FS_ERR_SYMLINK_ESCAPE;
    case EINTR:  return WKY_FS_ERR_INTERRUPTED;
    case EAGAIN: return WKY_FS_ERR_WOULD_BLOCK;
    case EEXIST: return WKY_FS_ERR_EXISTS;
    case ENOTDIR: return WKY_FS_ERR_NOT_DIR;
    case EISDIR: return WKY_FS_ERR_IS_DIR;
    case ENOMEM: return WKY_FS_ERR_OOM;
    case EINVAL:
    case ENAMETOOLONG: return WKY_FS_ERR_INVALID_PATH;
    default: return WKY_FS_ERR_IO;
    }
}

static int validate_cstr_no_nul(const uint8_t *s, uint64_t len) {
    if (len == 0 || !s) return WKY_FS_ERR_INVALID_PATH;
    if (memchr(s, '\0', (size_t)len) != NULL) return WKY_FS_ERR_EMBEDDED_NUL;
    return WKY_FS_OK;
}

static _Atomic uint64_t g_tmp_seq = 0;

/* Walk relative path components strictly within dir_fd using O_NOFOLLOW at every hop.
 * Rejects leading '/', empty segments (except trailing '/' when allow_empty_leaf),
 * '.', '..', and embedded NUL. Returns an owned parent_fd in *out_parent_fd and a
 * heap-copied NUL-terminated leaf name in *out_leaf. */
static int32_t resolve_parent_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len,
                                 int32_t *out_parent_fd, char **out_leaf) {
    if (dir_fd < 0) return WKY_FS_ERR_INVALID_PATH;
    int32_t vr = validate_cstr_no_nul(rel, rel_len);
    if (vr != WKY_FS_OK) return vr;
    if (rel[0] == '/') return WKY_FS_ERR_INVALID_PATH;

    /* Split into segments while forbidding '.', '..', empty segments. */
    int32_t cur_fd = dup(dir_fd);
    if (cur_fd < 0) return map_errno(errno);

    uint64_t i = 0;
    while (i < rel_len) {
        uint64_t seg_start = i;
        while (i < rel_len && rel[i] != '/') i++;
        uint64_t seg_len = i - seg_start;
        if (seg_len == 0) {
            close(cur_fd);
            return WKY_FS_ERR_INVALID_PATH;
        }
        if ((seg_len == 1 && rel[seg_start] == '.') ||
            (seg_len == 2 && rel[seg_start] == '.' && rel[seg_start + 1] == '.')) {
            close(cur_fd);
            return WKY_FS_ERR_SYMLINK_ESCAPE;
        }
        char *seg = (char *)malloc((size_t)seg_len + 1u);
        if (!seg) {
            close(cur_fd);
            return WKY_FS_ERR_OOM;
        }
        memcpy(seg, rel + seg_start, (size_t)seg_len);
        seg[seg_len] = '\0';

        if (i == rel_len) {
            *out_parent_fd = cur_fd;
            *out_leaf = seg;
            return WKY_FS_OK;
        }
        i++; /* skip '/' */
        if (i == rel_len) {
            free(seg);
            close(cur_fd);
            return WKY_FS_ERR_INVALID_PATH;
        }
        int32_t next_fd = openat(cur_fd, seg, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
        int saved_e = errno;
        free(seg);
        close(cur_fd);
        if (next_fd < 0) return map_errno(saved_e);
        cur_fd = next_fd;
    }
    close(cur_fd);
    return WKY_FS_ERR_INVALID_PATH;
}

int32_t wky_fs_open_dir(const uint8_t *path, uint64_t path_len, int32_t *out_fd) {
    if (!out_fd) return WKY_FS_ERR_INVALID_PATH;
    *out_fd = -1;
    int32_t vr = validate_cstr_no_nul(path, path_len);
    if (vr != WKY_FS_OK) return vr;
    char *cpath = (char *)malloc((size_t)path_len + 1u);
    if (!cpath) return WKY_FS_ERR_OOM;
    memcpy(cpath, path, (size_t)path_len);
    cpath[path_len] = '\0';
    int fd = open(cpath, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    int saved_e = errno;
    free(cpath);
    if (fd < 0) return map_errno(saved_e);
    *out_fd = fd;
    return WKY_FS_OK;
}

int32_t wky_fs_close_fd(int32_t fd) {
    if (fd < 0) return WKY_FS_ERR_INVALID_PATH;
    if (close(fd) != 0) return map_errno(errno);
    return WKY_FS_OK;
}

int32_t wky_fs_exists_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len, int32_t *out_exists) {
    if (!out_exists) return WKY_FS_ERR_INVALID_PATH;
    *out_exists = 0;
    int32_t pfd = -1;
    char *leaf = NULL;
    int32_t rc = resolve_parent_at(dir_fd, rel, rel_len, &pfd, &leaf);
    if (rc != WKY_FS_OK) {
        if (rc == WKY_FS_ERR_NOT_FOUND) return WKY_FS_OK;
        return rc;
    }
    struct stat st;
    int sr = fstatat(pfd, leaf, &st, AT_SYMLINK_NOFOLLOW);
    int saved_e = errno;
    free(leaf);
    close(pfd);
    if (sr == 0) {
        *out_exists = 1;
        return WKY_FS_OK;
    }
    if (saved_e == ENOENT) return WKY_FS_OK;
    return map_errno(saved_e);
}

int32_t wky_fs_mkdir_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len) {
    int32_t pfd = -1;
    char *leaf = NULL;
    int32_t rc = resolve_parent_at(dir_fd, rel, rel_len, &pfd, &leaf);
    if (rc != WKY_FS_OK) return rc;
    int mr = mkdirat(pfd, leaf, 0755);
    int saved_e = errno;
    free(leaf);
    close(pfd);
    return (mr == 0) ? WKY_FS_OK : map_errno(saved_e);
}

int32_t wky_fs_file_open_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len,
                            int32_t writable, int32_t create, int32_t truncate,
                            int32_t *out_fd) {
    if (!out_fd) return WKY_FS_ERR_INVALID_PATH;
    *out_fd = -1;
    int32_t pfd = -1;
    char *leaf = NULL;
    int32_t rc = resolve_parent_at(dir_fd, rel, rel_len, &pfd, &leaf);
    if (rc != WKY_FS_OK) return rc;
    int flags = (writable ? O_RDWR : O_RDONLY) | O_NOFOLLOW | O_CLOEXEC;
    if (create) flags |= O_CREAT;
    if (truncate) flags |= O_TRUNC;
    int fd = openat(pfd, leaf, flags, 0644);
    int saved_e = errno;
    free(leaf);
    close(pfd);
    if (fd < 0) return map_errno(saved_e);
    struct stat st;
    if (fstat(fd, &st) != 0) {
        saved_e = errno;
        close(fd);
        return map_errno(saved_e);
    }
    if (S_ISDIR(st.st_mode)) {
        close(fd);
        return WKY_FS_ERR_IS_DIR;
    }
    *out_fd = fd;
    return WKY_FS_OK;
}

int32_t wky_fs_file_read(int32_t fd, uint8_t *buf, uint64_t cap, uint64_t *out_n) {
    if (fd < 0 || !out_n || (cap > 0 && !buf)) return WKY_FS_ERR_INVALID_PATH;
    *out_n = 0;
    if (cap == 0) return WKY_FS_OK;
    for (;;) {
        ssize_t n = read(fd, buf, (size_t)cap);
        if (n >= 0) {
            *out_n = (uint64_t)n;
            return WKY_FS_OK;
        }
        if (errno == EINTR) continue;
        return map_errno(errno);
    }
}

int32_t wky_fs_file_write(int32_t fd, const uint8_t *buf, uint64_t len, uint64_t *out_n) {
    if (fd < 0 || !out_n || (len > 0 && !buf)) return WKY_FS_ERR_INVALID_PATH;
    *out_n = 0;
    if (len == 0) return WKY_FS_OK;
    for (;;) {
        ssize_t n = write(fd, buf, (size_t)len);
        if (n >= 0) {
            *out_n = (uint64_t)n;
            return WKY_FS_OK;
        }
        if (errno == EINTR) continue;
        return map_errno(errno);
    }
}

int32_t wky_fs_file_seek(int32_t fd, int64_t offset, int32_t whence, int64_t *out_pos) {
    if (fd < 0 || !out_pos) return WKY_FS_ERR_INVALID_PATH;
    int w = (whence == 1) ? SEEK_CUR : ((whence == 2) ? SEEK_END : SEEK_SET);
    off_t p = lseek(fd, (off_t)offset, w);
    if (p == (off_t)-1) return map_errno(errno);
    *out_pos = (int64_t)p;
    return WKY_FS_OK;
}

int32_t wky_fs_file_fsync(int32_t fd) {
    if (fd < 0) return WKY_FS_ERR_INVALID_PATH;
    if (fsync(fd) != 0) return map_errno(errno);
    return WKY_FS_OK;
}

int32_t wky_fs_read_file_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len,
                            uint64_t max_bytes, uint8_t **out_buf, uint64_t *out_len) {
    if (!out_buf || !out_len) return WKY_FS_ERR_INVALID_PATH;
    *out_buf = NULL;
    *out_len = 0;
    int32_t fd = -1;
    int32_t rc = wky_fs_file_open_at(dir_fd, rel, rel_len, 0, 0, 0, &fd);
    if (rc != WKY_FS_OK) return rc;

    /* Use fstat only as a sizing hint; enforce max_bytes strictly while streaming. */
    struct stat st;
    uint64_t cap = 4096u;
    if (fstat(fd, &st) == 0 && S_ISREG(st.st_mode) && st.st_size >= 0) {
        if ((uint64_t)st.st_size > max_bytes) {
            close(fd);
            return WKY_FS_ERR_TOO_LARGE;
        }
        cap = (uint64_t)st.st_size + 1u;
        if (cap < 64u) cap = 64u;
    }
    if (max_bytes != UINT64_MAX && cap > max_bytes + 1u) cap = max_bytes + 1u;
    uint8_t *buf = (uint8_t *)malloc((size_t)cap);
    if (!buf) {
        close(fd);
        return WKY_FS_ERR_OOM;
    }
    uint64_t len = 0;
    for (;;) {
        if (len == cap) {
            if (len > max_bytes) {
                free(buf);
                close(fd);
                return WKY_FS_ERR_TOO_LARGE;
            }
            uint64_t new_cap = (cap <= UINT64_MAX / 2u) ? (cap * 2u) : cap;
            if (max_bytes != UINT64_MAX && new_cap > max_bytes + 1u) new_cap = max_bytes + 1u;
            if (new_cap <= cap) {
                free(buf);
                close(fd);
                return WKY_FS_ERR_TOO_LARGE;
            }
            uint8_t *nb = (uint8_t *)realloc(buf, (size_t)new_cap);
            if (!nb) {
                free(buf);
                close(fd);
                return WKY_FS_ERR_OOM;
            }
            buf = nb;
            cap = new_cap;
        }
        ssize_t n = read(fd, buf + len, (size_t)(cap - len));
        if (n < 0) {
            if (errno == EINTR) continue;
            int saved_e = errno;
            free(buf);
            close(fd);
            return map_errno(saved_e);
        }
        if (n == 0) break;
        len += (uint64_t)n;
        if (len > max_bytes) {
            free(buf);
            close(fd);
            return WKY_FS_ERR_TOO_LARGE;
        }
    }
    close(fd);
    *out_buf = buf;
    *out_len = len;
    return WKY_FS_OK;
}

void wky_fs_free_buf(uint8_t *buf) {
    free(buf);
}

int32_t wky_fs_write_atomic_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len,
                               const uint8_t *data, uint64_t data_len, int32_t sync_dir) {
    if (data_len > 0 && !data) return WKY_FS_ERR_INVALID_PATH;
    int32_t pfd = -1;
    char *leaf = NULL;
    int32_t rc = resolve_parent_at(dir_fd, rel, rel_len, &pfd, &leaf);
    if (rc != WKY_FS_OK) return rc;

    /* Unique temporary file in destination directory via O_CREAT|O_EXCL|O_NOFOLLOW. */
    char tmp_name[128];
    int tmp_fd = -1;
    for (int attempt = 0; attempt < 32; ++attempt) {
        struct timespec ts;
        clock_gettime(CLOCK_REALTIME, &ts);
        uint64_t seq = atomic_fetch_add_explicit(&g_tmp_seq, 1u, memory_order_relaxed) + 1u;
        unsigned long long nonce = ((unsigned long long)ts.tv_nsec ^ (seq * 0x9e3779b97f4a7c15ULL));
        snprintf(tmp_name, sizeof(tmp_name), ".wky_tmp_%ld_%llx_%d",
                 (long)getpid(), nonce, attempt);
        tmp_fd = openat(pfd, tmp_name, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0600);
        if (tmp_fd >= 0) break;
        if (errno != EEXIST) {
            int saved_e = errno;
            free(leaf);
            close(pfd);
            return map_errno(saved_e);
        }
    }
    if (tmp_fd < 0) {
        free(leaf);
        close(pfd);
        return WKY_FS_ERR_EXISTS;
    }

    uint64_t off = 0;
    while (off < data_len) {
        ssize_t w = write(tmp_fd, data + off, (size_t)(data_len - off));
        if (w < 0) {
            if (errno == EINTR) continue;
            int saved_e = errno;
            close(tmp_fd);
            unlinkat(pfd, tmp_name, 0);
            free(leaf);
            close(pfd);
            return map_errno(saved_e);
        }
        off += (uint64_t)w;
    }
    if (fsync(tmp_fd) != 0) {
        int saved_e = errno;
        close(tmp_fd);
        unlinkat(pfd, tmp_name, 0);
        free(leaf);
        close(pfd);
        return map_errno(saved_e);
    }
    if (close(tmp_fd) != 0) {
        int saved_e = errno;
        unlinkat(pfd, tmp_name, 0);
        free(leaf);
        close(pfd);
        return map_errno(saved_e);
    }
    /* Reject replacing a symlink target with a regular file? POSIX renameat atomically
     * replaces the directory entry itself without following a symlink target. */
    if (renameat(pfd, tmp_name, pfd, leaf) != 0) {
        int saved_e = errno;
        unlinkat(pfd, tmp_name, 0);
        free(leaf);
        close(pfd);
        return map_errno(saved_e);
    }
    free(leaf);
    if (sync_dir && fsync(pfd) != 0) {
        close(pfd);
        return WKY_FS_ERR_DURABILITY_AFTER_PUBLISH;
    }
    close(pfd);
    return WKY_FS_OK;
}

static int32_t open_sub_dir_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len, int32_t *out_fd) {
    if (rel_len == 0 || (rel_len == 1 && rel && rel[0] == '.')) {
        int d = dup(dir_fd);
        if (d < 0) return map_errno(errno);
        *out_fd = d;
        return WKY_FS_OK;
    }
    int32_t pfd = -1;
    char *leaf = NULL;
    int32_t rc = resolve_parent_at(dir_fd, rel, rel_len, &pfd, &leaf);
    if (rc != WKY_FS_OK) return rc;
    int fd = openat(pfd, leaf, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    int saved_e = errno;
    free(leaf);
    close(pfd);
    if (fd < 0) return map_errno(saved_e);
    *out_fd = fd;
    return WKY_FS_OK;
}

int32_t wky_fs_list_dir_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len,
                           uint64_t max_entries, uint64_t *out_count) {
    if (!out_count) return WKY_FS_ERR_INVALID_PATH;
    *out_count = 0;
    int32_t dfd = -1;
    int32_t rc = open_sub_dir_at(dir_fd, rel, rel_len, &dfd);
    if (rc != WKY_FS_OK) return rc;
    DIR *dp = fdopendir(dfd);
    if (!dp) {
        int saved_e = errno;
        close(dfd);
        return map_errno(saved_e);
    }
    rewinddir(dp);
    uint64_t cnt = 0;
    struct dirent *ent;
    errno = 0;
    while ((ent = readdir(dp)) != NULL) {
        if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
        if (cnt >= max_entries) {
            closedir(dp);
            return WKY_FS_ERR_ENTRY_LIMIT;
        }
        cnt++;
    }
    int saved_e = errno;
    closedir(dp);
    if (saved_e != 0) return map_errno(saved_e);
    *out_count = cnt;
    return WKY_FS_OK;
}

typedef struct {
    dev_t dev;
    ino_t ino;
} DevIno;

typedef struct {
    DevIno *ancestors;
    uint32_t anc_len;
    uint32_t anc_cap;
    uint32_t max_depth;
    uint64_t max_entries;
    uint64_t entries_seen;
    uint64_t files;
    uint64_t dirs;
    int32_t follow_symlinks;
} WalkState;

static int anc_contains(const WalkState *ws, dev_t dev, ino_t ino) {
    for (uint32_t i = 0; i < ws->anc_len; ++i)
        if (ws->ancestors[i].dev == dev && ws->ancestors[i].ino == ino) return 1;
    return 0;
}

static int32_t walk_rec(int32_t dfd, uint32_t depth, WalkState *ws) {
    struct stat dst;
    if (fstat(dfd, &dst) != 0) return map_errno(errno);
    if (anc_contains(ws, dst.st_dev, dst.st_ino)) return WKY_FS_ERR_CYCLE;
    if (ws->anc_len == ws->anc_cap) {
        uint32_t nc = ws->anc_cap ? ws->anc_cap * 2u : 16u;
        DevIno *g = (DevIno *)realloc(ws->ancestors, sizeof(*g) * nc);
        if (!g) return WKY_FS_ERR_OOM;
        ws->ancestors = g;
        ws->anc_cap = nc;
    }
    ws->ancestors[ws->anc_len++] = (DevIno){ dst.st_dev, dst.st_ino };

    int dup_fd = dup(dfd);
    if (dup_fd < 0) { ws->anc_len--; return map_errno(errno); }
    DIR *dp = fdopendir(dup_fd);
    if (!dp) {
        int saved_e = errno;
        close(dup_fd);
        ws->anc_len--;
        return map_errno(saved_e);
    }
    rewinddir(dp);
    int32_t rc = WKY_FS_OK;
    struct dirent *ent;
    while ((ent = readdir(dp)) != NULL) {
        if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
        if (ws->entries_seen >= ws->max_entries) { rc = WKY_FS_ERR_ENTRY_LIMIT; break; }
        ws->entries_seen++;
        struct stat st;
        int at_flags = ws->follow_symlinks ? 0 : AT_SYMLINK_NOFOLLOW;
        if (fstatat(dfd, ent->d_name, &st, at_flags) != 0) {
            rc = map_errno(errno);
            break;
        }
        if (S_ISDIR(st.st_mode)) {
            ws->dirs++;
            if (depth >= ws->max_depth) { rc = WKY_FS_ERR_DEPTH_LIMIT; break; }
            int sub_flags = O_RDONLY | O_DIRECTORY | O_CLOEXEC | (ws->follow_symlinks ? 0 : O_NOFOLLOW);
            int sfd = openat(dfd, ent->d_name, sub_flags);
            if (sfd < 0) { rc = map_errno(errno); break; }
            rc = walk_rec(sfd, depth + 1u, ws);
            close(sfd);
            if (rc != WKY_FS_OK) break;
        } else {
            ws->files++;
        }
    }
    closedir(dp);
    ws->anc_len--;
    return rc;
}

int32_t wky_fs_walk_count_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len,
                             uint32_t max_depth, uint64_t max_entries,
                             int32_t follow_symlinks,
                             uint64_t *out_files, uint64_t *out_dirs) {
    if (!out_files || !out_dirs) return WKY_FS_ERR_INVALID_PATH;
    *out_files = 0;
    *out_dirs = 0;
    int32_t dfd = -1;
    int32_t rc = open_sub_dir_at(dir_fd, rel, rel_len, &dfd);
    if (rc != WKY_FS_OK) return rc;
    WalkState ws;
    memset(&ws, 0, sizeof(ws));
    ws.max_depth = max_depth;
    ws.max_entries = max_entries;
    ws.follow_symlinks = follow_symlinks;
    rc = walk_rec(dfd, 0, &ws);
    close(dfd);
    free(ws.ancestors);
    if (rc == WKY_FS_OK) {
        *out_files = ws.files;
        *out_dirs = ws.dirs;
    }
    return rc;
}

int32_t wky_fs_stat_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len,
                       int32_t follow_symlinks, uint64_t *out_size,
                       uint32_t *out_kind, uint32_t *out_mode, int64_t *out_mtime_sec) {
    if (!out_size || !out_kind || !out_mode || !out_mtime_sec) return WKY_FS_ERR_INVALID_PATH;
    *out_size = 0;
    *out_kind = 0;
    *out_mode = 0;
    *out_mtime_sec = 0;
    int32_t pfd = -1;
    char *leaf = NULL;
    int32_t rc = resolve_parent_at(dir_fd, rel, rel_len, &pfd, &leaf);
    if (rc != WKY_FS_OK) return rc;
    struct stat st;
    int sr = fstatat(pfd, leaf, &st, follow_symlinks ? 0 : AT_SYMLINK_NOFOLLOW);
    int saved_e = errno;
    free(leaf);
    close(pfd);
    if (sr != 0) return map_errno(saved_e);
    *out_size = (st.st_size >= 0) ? (uint64_t)st.st_size : 0u;
    if (S_ISREG(st.st_mode)) *out_kind = 1u;
    else if (S_ISDIR(st.st_mode)) *out_kind = 2u;
    else if (S_ISLNK(st.st_mode)) *out_kind = 3u;
    else *out_kind = 4u;
    *out_mode = (uint32_t)(st.st_mode & 07777u);
    *out_mtime_sec = (int64_t)st.st_mtime;
    return WKY_FS_OK;
}

int32_t wky_fs_remove_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len, int32_t is_dir) {
    int32_t pfd = -1;
    char *leaf = NULL;
    int32_t rc = resolve_parent_at(dir_fd, rel, rel_len, &pfd, &leaf);
    if (rc != WKY_FS_OK) return rc;
    int ur = unlinkat(pfd, leaf, is_dir ? AT_REMOVEDIR : 0);
    int saved_e = errno;
    free(leaf);
    close(pfd);
    return (ur == 0) ? WKY_FS_OK : map_errno(saved_e);
}

int32_t wky_fs_rename_at(int32_t dir_fd, const uint8_t *from_rel, uint64_t from_len,
                         const uint8_t *to_rel, uint64_t to_len) {
    int32_t fpfd = -1, tpfd = -1;
    char *fleaf = NULL, *tleaf = NULL;
    int32_t rc = resolve_parent_at(dir_fd, from_rel, from_len, &fpfd, &fleaf);
    if (rc != WKY_FS_OK) return rc;
    rc = resolve_parent_at(dir_fd, to_rel, to_len, &tpfd, &tleaf);
    if (rc != WKY_FS_OK) {
        free(fleaf);
        close(fpfd);
        return rc;
    }
    int rr = renameat(fpfd, fleaf, tpfd, tleaf);
    int saved_e = errno;
    free(fleaf);
    free(tleaf);
    close(fpfd);
    close(tpfd);
    return (rr == 0) ? WKY_FS_OK : map_errno(saved_e);
}

int32_t wky_fs_copy_at(int32_t dir_fd, const uint8_t *from_rel, uint64_t from_len,
                       const uint8_t *to_rel, uint64_t to_len, uint64_t max_bytes,
                       uint64_t *out_copied) {
    if (!out_copied) return WKY_FS_ERR_INVALID_PATH;
    *out_copied = 0;
    int32_t sfd = -1, dfd = -1;
    int32_t rc = wky_fs_file_open_at(dir_fd, from_rel, from_len, 0, 0, 0, &sfd);
    if (rc != WKY_FS_OK) return rc;
    rc = wky_fs_file_open_at(dir_fd, to_rel, to_len, 1, 1, 1, &dfd);
    if (rc != WKY_FS_OK) {
        close(sfd);
        return rc;
    }
    uint8_t buf[8192];
    uint64_t total = 0;
    for (;;) {
        ssize_t nr = read(sfd, buf, sizeof(buf));
        if (nr < 0) {
            if (errno == EINTR) continue;
            rc = map_errno(errno);
            break;
        }
        if (nr == 0) break;
        if ((uint64_t)nr > max_bytes || total > max_bytes - (uint64_t)nr) {
            rc = WKY_FS_ERR_TOO_LARGE;
            break;
        }
        uint64_t off = 0;
        while (off < (uint64_t)nr) {
            ssize_t nw = write(dfd, buf + off, (size_t)((uint64_t)nr - off));
            if (nw < 0) {
                if (errno == EINTR) continue;
                rc = map_errno(errno);
                break;
            }
            off += (uint64_t)nw;
        }
        if (rc != WKY_FS_OK) break;
        total += (uint64_t)nr;
    }
    int c1 = close(sfd);
    int e1 = (c1 != 0) ? errno : 0;
    int c2 = close(dfd);
    int e2 = (c2 != 0) ? errno : 0;
    if (rc != WKY_FS_OK) return rc;
    if (c1 != 0) return map_errno(e1);
    if (c2 != 0) return map_errno(e2);
    *out_copied = total;
    return WKY_FS_OK;
}

int32_t wky_fs_create_dirs_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len) {
    if (dir_fd < 0) return WKY_FS_ERR_INVALID_PATH;
    int32_t vr = validate_cstr_no_nul(rel, rel_len);
    if (vr != WKY_FS_OK) return vr;
    if (rel[0] == '/') return WKY_FS_ERR_INVALID_PATH;
    int32_t cur_fd = dup(dir_fd);
    if (cur_fd < 0) return map_errno(errno);
    uint64_t i = 0;
    while (i < rel_len) {
        uint64_t start = i;
        while (i < rel_len && rel[i] != '/') i++;
        uint64_t seg_len = i - start;
        if (seg_len == 0) { close(cur_fd); return WKY_FS_ERR_INVALID_PATH; }
        if ((seg_len == 1 && rel[start] == '.') ||
            (seg_len == 2 && rel[start] == '.' && rel[start + 1] == '.')) {
            close(cur_fd);
            return WKY_FS_ERR_SYMLINK_ESCAPE;
        }
        char *seg = (char *)malloc((size_t)seg_len + 1u);
        if (!seg) { close(cur_fd); return WKY_FS_ERR_OOM; }
        memcpy(seg, rel + start, (size_t)seg_len);
        seg[seg_len] = '\0';
        if (mkdirat(cur_fd, seg, 0755) != 0 && errno != EEXIST) {
            int saved_e = errno;
            free(seg);
            close(cur_fd);
            return map_errno(saved_e);
        }
        int32_t next_fd = openat(cur_fd, seg, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
        int saved_e = errno;
        free(seg);
        close(cur_fd);
        if (next_fd < 0) return map_errno(saved_e);
        cur_fd = next_fd;
        if (i < rel_len) i++;
    }
    close(cur_fd);
    return WKY_FS_OK;
}

int32_t wky_fs_append_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len,
                         const uint8_t *data, uint64_t data_len) {
    if (data_len > 0 && !data) return WKY_FS_ERR_INVALID_PATH;
    int32_t pfd = -1;
    char *leaf = NULL;
    int32_t rc = resolve_parent_at(dir_fd, rel, rel_len, &pfd, &leaf);
    if (rc != WKY_FS_OK) return rc;
    int fd = openat(pfd, leaf, O_WRONLY | O_CREAT | O_APPEND | O_NOFOLLOW | O_CLOEXEC, 0644);
    int saved_e = errno;
    free(leaf);
    close(pfd);
    if (fd < 0) return map_errno(saved_e);
    struct stat st;
    if (fstat(fd, &st) != 0) { saved_e = errno; close(fd); return map_errno(saved_e); }
    if (S_ISDIR(st.st_mode)) { close(fd); return WKY_FS_ERR_IS_DIR; }
    uint64_t off = 0;
    while (off < data_len) {
        ssize_t w = write(fd, data + off, (size_t)(data_len - off));
        if (w < 0) {
            if (errno == EINTR) continue;
            saved_e = errno;
            close(fd);
            return map_errno(saved_e);
        }
        off += (uint64_t)w;
    }
    if (close(fd) != 0) return map_errno(errno);
    return WKY_FS_OK;
}
