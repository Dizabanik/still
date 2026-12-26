/* SPDX-License-Identifier: Apache-2.0 */
/* Strict C11 POSIX confinement, streaming file I/O, bounded walk, and atomic replace shim. */
#ifndef WKY_FS_POSIX_H
#define WKY_FS_POSIX_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

enum {
    WKY_FS_OK = 0,
    WKY_FS_ERR_NOT_FOUND = 1,
    WKY_FS_ERR_PERMISSION = 2,
    WKY_FS_ERR_TOO_LARGE = 3,
    WKY_FS_ERR_SYMLINK_ESCAPE = 4,
    WKY_FS_ERR_INVALID_PATH = 5,
    WKY_FS_ERR_EMBEDDED_NUL = 6,
    WKY_FS_ERR_IO = 7,
    WKY_FS_ERR_DURABILITY_AFTER_PUBLISH = 8,
    WKY_FS_ERR_DEPTH_LIMIT = 9,
    WKY_FS_ERR_ENTRY_LIMIT = 10,
    WKY_FS_ERR_CYCLE = 11,
    WKY_FS_ERR_INTERRUPTED = 12,
    WKY_FS_ERR_WOULD_BLOCK = 13,
    WKY_FS_ERR_OOM = 14,
    WKY_FS_ERR_EXISTS = 15,
    WKY_FS_ERR_NOT_DIR = 16,
    WKY_FS_ERR_IS_DIR = 17
};

int32_t wky_fs_open_dir(const uint8_t *path, uint64_t path_len, int32_t *out_fd);
int32_t wky_fs_close_fd(int32_t fd);

int32_t wky_fs_exists_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len, int32_t *out_exists);
int32_t wky_fs_mkdir_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len);

int32_t wky_fs_file_open_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len,
                            int32_t writable, int32_t create, int32_t truncate,
                            int32_t *out_fd);
int32_t wky_fs_file_read(int32_t fd, uint8_t *buf, uint64_t cap, uint64_t *out_n);
int32_t wky_fs_file_write(int32_t fd, const uint8_t *buf, uint64_t len, uint64_t *out_n);
int32_t wky_fs_file_seek(int32_t fd, int64_t offset, int32_t whence, int64_t *out_pos);
int32_t wky_fs_file_fsync(int32_t fd);

/* Streaming read bounded strictly by max_bytes (reads up to max_bytes + 1 without
 * trusting st_size alone). Distinguishes exact limit from too-large cleanly. */
int32_t wky_fs_read_file_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len,
                            uint64_t max_bytes, uint8_t **out_buf, uint64_t *out_len);
void wky_fs_free_buf(uint8_t *buf);

/* Atomic replacement inside destination directory:
 * O_CREAT|O_EXCL|O_NOFOLLOW temp file -> full write -> fsync -> close -> renameat
 * -> optional directory fsync. Cleans up temp file on pre-publication failure.
 * Distinguishes post-publication durability failure (WKY_FS_ERR_DURABILITY_AFTER_PUBLISH). */
int32_t wky_fs_write_atomic_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len,
                               const uint8_t *data, uint64_t data_len, int32_t sync_dir);

/* Bounded directory listing (returns direct child count, excluding "." and ".."). */
int32_t wky_fs_list_dir_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len,
                           uint64_t max_entries, uint64_t *out_count);

/* Bounded recursive directory walk with cycle detection via (dev, ino) pairs. */
int32_t wky_fs_walk_count_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len,
                             uint32_t max_depth, uint64_t max_entries,
                             int32_t follow_symlinks,
                             uint64_t *out_files, uint64_t *out_dirs);

/* Appendix F.2 conveniences confined strictly inside dir_fd. */
int32_t wky_fs_stat_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len,
                       int32_t follow_symlinks, uint64_t *out_size,
                       uint32_t *out_kind, uint32_t *out_mode, int64_t *out_mtime_sec);
int32_t wky_fs_remove_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len, int32_t is_dir);
int32_t wky_fs_rename_at(int32_t dir_fd, const uint8_t *from_rel, uint64_t from_len,
                         const uint8_t *to_rel, uint64_t to_len);
int32_t wky_fs_copy_at(int32_t dir_fd, const uint8_t *from_rel, uint64_t from_len,
                       const uint8_t *to_rel, uint64_t to_len, uint64_t max_bytes,
                       uint64_t *out_copied);
int32_t wky_fs_create_dirs_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len);
int32_t wky_fs_append_at(int32_t dir_fd, const uint8_t *rel, uint64_t rel_len,
                         const uint8_t *data, uint64_t data_len);

#ifdef __cplusplus
}
#endif

#endif /* WKY_FS_POSIX_H */
