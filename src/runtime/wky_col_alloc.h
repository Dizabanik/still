/* SPDX-License-Identifier: Apache-2.0 */
/* Shared C11 allocator and fault-injection context for both Kama (C) and Abseil (C++)
 * collection adapters. Contains zero Kama, Abseil, or C++ headers. */
#ifndef WKY_COL_ALLOC_H
#define WKY_COL_ALLOC_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define WKY_COL_CTX_STORAGE_BYTES 128u

enum {
    WKY_COL_OK = 0,
    WKY_COL_ERR_NOT_FOUND = 1,
    WKY_COL_ERR_INVALID_ARG = 2,
    WKY_COL_ERR_SIZE_OVERFLOW = 3,
    WKY_COL_ERR_LIMIT = 4,
    WKY_COL_ERR_OOM = 5,
    WKY_COL_ERR_MISMATCH = 6,
    WKY_COL_ERR_DUPLICATE = 7,
    WKY_COL_ERR_REENTERED = 8,
    WKY_COL_ERR_BUFFER_TOO_SMALL = 9
};

typedef struct WkyColAllocCtx WkyColAllocCtx;

size_t wky_col_ctx_size(void);
int32_t wky_col_ctx_init(void *storage, size_t storage_bytes,
                         uint64_t provider_id, uint64_t fail_at_call,
                         uint64_t byte_budget, WkyColAllocCtx **out_ctx);
WkyColAllocCtx *wky_col_ctx_create(uint64_t provider_id,
                                   uint64_t fail_at_call,
                                   uint64_t byte_budget);
WkyColAllocCtx *wky_col_ctx_create_buffer(uint64_t provider_id,
                                          void *base, size_t capacity);
WkyColAllocCtx *wky_col_ctx_create_grow_arena(uint64_t provider_id,
                                              uint64_t limit_bytes,
                                              uint64_t initial_block_bytes);
int32_t wky_col_ctx_arena_reset(WkyColAllocCtx *ctx, int32_t free_all);
uint64_t wky_col_ctx_live_allocs(const WkyColAllocCtx *ctx);
uint64_t wky_col_ctx_generation(const WkyColAllocCtx *ctx);
void wky_col_ctx_destroy(WkyColAllocCtx *ctx);
void wky_col_ctx_set_fault(WkyColAllocCtx *ctx,
                           uint64_t fail_at_call, uint64_t byte_budget);
void wky_col_ctx_reset_call_counter(WkyColAllocCtx *ctx);
uint64_t wky_col_ctx_provider_id(const WkyColAllocCtx *ctx);
uint64_t wky_col_ctx_live_bytes(const WkyColAllocCtx *ctx);
uint64_t wky_col_ctx_consumed_bytes(const WkyColAllocCtx *ctx);
uint64_t wky_col_ctx_reserved_bytes(const WkyColAllocCtx *ctx);
uint64_t wky_col_ctx_peak_live_bytes(const WkyColAllocCtx *ctx);
uint64_t wky_col_ctx_alloc_calls(const WkyColAllocCtx *ctx);
uint64_t wky_col_ctx_free_calls(const WkyColAllocCtx *ctx);
uint64_t wky_col_ctx_fail_calls(const WkyColAllocCtx *ctx);

/* Primitive adapter-internal allocation hooks (shared by C and C++ adapters). */
void *wky_col_ctx_alloc(WkyColAllocCtx *ctx, size_t bytes, size_t alignment);
void wky_col_ctx_free(WkyColAllocCtx *ctx, void *ptr, size_t bytes, size_t alignment);
int32_t wky_col_ctx_take_error(WkyColAllocCtx *ctx);
void wky_col_ctx_clear_error(WkyColAllocCtx *ctx);
int wky_col_ctx_provider_ok(const WkyColAllocCtx *owner, uint64_t owner_id,
                            const WkyColAllocCtx *caller);

#ifdef __cplusplus
}
#endif

#endif /* WKY_COL_ALLOC_H */
