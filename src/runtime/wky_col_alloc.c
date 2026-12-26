/* SPDX-License-Identifier: Apache-2.0 */
#define _POSIX_C_SOURCE 200809L
#include "wky_col_alloc.h"

#include <stdlib.h>
#include <string.h>

struct WkyColAllocCtx {
    uint64_t provider_id;
    uint64_t fail_at_call;
    uint64_t byte_budget;
    uint64_t live_bytes;
    uint64_t consumed_bytes;
    uint64_t reserved_bytes;
    uint64_t peak_live_bytes;
    uint64_t peak_reserved_bytes;
    uint64_t alloc_calls;
    uint64_t free_calls;
    uint64_t fail_calls;
    int32_t last_error;
    int32_t heap_owned;
};

_Static_assert(sizeof(WkyColAllocCtx) <= WKY_COL_CTX_STORAGE_BYTES,
               "WkyColAllocCtx must fit within WKY_COL_CTX_STORAGE_BYTES");

void *wky_col_ctx_alloc(WkyColAllocCtx *ctx, size_t bytes, size_t alignment) {
    if (!ctx) return NULL;
    if (bytes == 0 || alignment == 0 || alignment > 4096 || (alignment & (alignment - 1)) != 0) {
        ctx->fail_calls += 1;
        ctx->last_error = WKY_COL_ERR_INVALID_ARG;
        return NULL;
    }
    uint64_t next_call = ctx->alloc_calls + 1;
    if (ctx->fail_at_call != 0 && next_call == ctx->fail_at_call) {
        ctx->alloc_calls = next_call;
        ctx->fail_calls += 1;
        ctx->last_error = WKY_COL_ERR_OOM;
        return NULL;
    }
    if ((uint64_t)bytes > UINT64_MAX - ctx->live_bytes ||
        (uint64_t)bytes > UINT64_MAX - ctx->reserved_bytes) {
        ctx->fail_calls += 1;
        ctx->last_error = WKY_COL_ERR_SIZE_OVERFLOW;
        return NULL;
    }
    if (ctx->byte_budget != 0 && ctx->live_bytes + (uint64_t)bytes > ctx->byte_budget) {
        ctx->alloc_calls = next_call;
        ctx->fail_calls += 1;
        ctx->last_error = WKY_COL_ERR_LIMIT;
        return NULL;
    }
    size_t eff_align = alignment < sizeof(void *) ? sizeof(void *) : alignment;
    void *ptr = NULL;
    if (posix_memalign(&ptr, eff_align, bytes) != 0 || !ptr) {
        ctx->alloc_calls = next_call;
        ctx->fail_calls += 1;
        ctx->last_error = WKY_COL_ERR_OOM;
        return NULL;
    }
    ctx->alloc_calls = next_call;
    ctx->live_bytes += (uint64_t)bytes;
    ctx->consumed_bytes += (uint64_t)bytes;
    ctx->reserved_bytes += (uint64_t)bytes;
    if (ctx->live_bytes > ctx->peak_live_bytes) ctx->peak_live_bytes = ctx->live_bytes;
    if (ctx->reserved_bytes > ctx->peak_reserved_bytes) ctx->peak_reserved_bytes = ctx->reserved_bytes;
    ctx->last_error = WKY_COL_OK;
    return ptr;
}

void wky_col_ctx_free(WkyColAllocCtx *ctx, void *ptr, size_t bytes, size_t alignment) {
    (void)alignment;
    if (!ptr) return;
    free(ptr);
    if (ctx) {
        ctx->free_calls += 1;
        ctx->live_bytes = ctx->live_bytes >= (uint64_t)bytes ? ctx->live_bytes - (uint64_t)bytes : 0;
        ctx->reserved_bytes = ctx->reserved_bytes >= (uint64_t)bytes ? ctx->reserved_bytes - (uint64_t)bytes : 0;
    }
}

int32_t wky_col_ctx_take_error(WkyColAllocCtx *ctx) {
    if (!ctx) return WKY_COL_ERR_INVALID_ARG;
    int32_t err = ctx->last_error;
    ctx->last_error = WKY_COL_OK;
    return err == WKY_COL_OK ? WKY_COL_ERR_SIZE_OVERFLOW : err;
}

void wky_col_ctx_clear_error(WkyColAllocCtx *ctx) {
    if (ctx) ctx->last_error = WKY_COL_OK;
}

int wky_col_ctx_provider_ok(const WkyColAllocCtx *owner, uint64_t owner_id,
                            const WkyColAllocCtx *caller) {
    return owner && caller && owner == caller && caller->provider_id == owner_id;
}

size_t wky_col_ctx_size(void) { return sizeof(WkyColAllocCtx); }

int32_t wky_col_ctx_init(void *storage, size_t storage_bytes,
                         uint64_t provider_id, uint64_t fail_at_call,
                         uint64_t byte_budget, WkyColAllocCtx **out_ctx) {
    if (!storage || !out_ctx || storage_bytes < sizeof(WkyColAllocCtx)) {
        return WKY_COL_ERR_INVALID_ARG;
    }
    uintptr_t addr = (uintptr_t)storage;
    if ((addr & (_Alignof(WkyColAllocCtx) - 1u)) != 0) {
        return WKY_COL_ERR_INVALID_ARG;
    }
    WkyColAllocCtx *ctx = (WkyColAllocCtx *)storage;
    memset(ctx, 0, sizeof(*ctx));
    ctx->provider_id = provider_id;
    ctx->fail_at_call = fail_at_call;
    ctx->byte_budget = byte_budget;
    ctx->heap_owned = 0;
    *out_ctx = ctx;
    return WKY_COL_OK;
}

WkyColAllocCtx *wky_col_ctx_create(uint64_t provider_id,
                                   uint64_t fail_at_call,
                                   uint64_t byte_budget) {
    WkyColAllocCtx *ctx = (WkyColAllocCtx *)calloc(1, sizeof(*ctx));
    if (!ctx) return NULL;
    ctx->provider_id = provider_id;
    ctx->fail_at_call = fail_at_call;
    ctx->byte_budget = byte_budget;
    ctx->heap_owned = 1;
    return ctx;
}

void wky_col_ctx_destroy(WkyColAllocCtx *ctx) {
    if (!ctx) return;
    if (ctx->heap_owned) free(ctx);
}

void wky_col_ctx_set_fault(WkyColAllocCtx *ctx,
                           uint64_t fail_at_call, uint64_t byte_budget) {
    if (!ctx) return;
    ctx->fail_at_call = fail_at_call;
    ctx->byte_budget = byte_budget;
}

void wky_col_ctx_reset_call_counter(WkyColAllocCtx *ctx) {
    if (!ctx) return;
    ctx->alloc_calls = 0;
}

uint64_t wky_col_ctx_provider_id(const WkyColAllocCtx *ctx) { return ctx ? ctx->provider_id : 0; }
uint64_t wky_col_ctx_live_bytes(const WkyColAllocCtx *ctx) { return ctx ? ctx->live_bytes : 0; }
uint64_t wky_col_ctx_consumed_bytes(const WkyColAllocCtx *ctx) { return ctx ? ctx->consumed_bytes : 0; }
uint64_t wky_col_ctx_reserved_bytes(const WkyColAllocCtx *ctx) { return ctx ? ctx->reserved_bytes : 0; }
uint64_t wky_col_ctx_peak_live_bytes(const WkyColAllocCtx *ctx) { return ctx ? ctx->peak_live_bytes : 0; }
uint64_t wky_col_ctx_alloc_calls(const WkyColAllocCtx *ctx) { return ctx ? ctx->alloc_calls : 0; }
uint64_t wky_col_ctx_free_calls(const WkyColAllocCtx *ctx) { return ctx ? ctx->free_calls : 0; }
uint64_t wky_col_ctx_fail_calls(const WkyColAllocCtx *ctx) { return ctx ? ctx->fail_calls : 0; }
