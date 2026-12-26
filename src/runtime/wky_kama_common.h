/* SPDX-License-Identifier: Apache-2.0 */
/* Private shared helpers for per-container Kama C11 archive members. */
#ifndef WKY_KAMA_COMMON_H
#define WKY_KAMA_COMMON_H

#include "wky_col_alloc.h"
#include "kama.h"
#include <limits.h>
#include <string.h>

static inline void *wky_kama_cb_alloc(void *context, size_t bytes, size_t alignment) {
    return wky_col_ctx_alloc((WkyColAllocCtx *)context, bytes, alignment);
}

static inline void wky_kama_cb_dealloc(void *context, void *ptr, size_t bytes, size_t alignment) {
    wky_col_ctx_free((WkyColAllocCtx *)context, ptr, bytes, alignment);
}

static inline kama_options_t wky_kama_make_options(WkyColAllocCtx *ctx, uint64_t seed, int copy_keys) {
    kama_options_t opts;
    memset(&opts, 0, sizeof(opts));
    opts.allocate = wky_kama_cb_alloc;
    opts.deallocate = wky_kama_cb_dealloc;
    opts.allocator_context = ctx;
    opts.seed = seed;
    opts.copy_keys = copy_keys;
    opts.hash_policy = KAMA_HASH_FULL;
    return opts;
}

static inline uint64_t wky_kama_estimate_table(uint64_t entries, size_t pair_size, size_t meta_size, size_t align) {
    if (entries > (uint64_t)SIZE_MAX) return 0;
    size_t cap = 0;
    if (!kama_capacity_for((size_t)entries, &cap)) return 0;
    size_t meta = 0, offset = 0, data = 0, bytes = 0;
    if (!kama_mul_size(cap, meta_size, &meta) ||
        !kama_add_size(meta, align - 1, &offset)) return 0;
    offset &= ~(align - 1);
    if (!kama_mul_size(cap, pair_size, &data) ||
        !kama_add_size(offset, data, &bytes) ||
        !kama_add_size(bytes, cap, &bytes) ||
        !kama_add_size(bytes, KAMA_GROUP_WIDTH, &bytes)) return 0;
    return (uint64_t)bytes;
}

static inline int wky_kama_validate_bytes(const uint8_t *key, uint64_t key_len, const char **out_ptr) {
    if (key_len > (uint64_t)UINT32_MAX) return 0;
    if (!key && key_len > 0) return 0;
    *out_ptr = key ? (const char *)key : "";
    return 1;
}

#endif /* WKY_KAMA_COMMON_H */
