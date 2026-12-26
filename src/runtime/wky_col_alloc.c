/* SPDX-License-Identifier: Apache-2.0 */
#define _POSIX_C_SOURCE 200809L
#include "wky_col_alloc.h"

#include <stdlib.h>
#include <string.h>

enum {
    WKY_COL_BACKEND_HEAP = 0,
    WKY_COL_BACKEND_BUFFER = 1,
    WKY_COL_BACKEND_GROW = 2
};

#define WKY_ARENA_MAX_BLOCKS 64u

typedef struct WkyColArenaState {
    int32_t backend;
    uint64_t generation;
    uint64_t live_allocs;
    uint64_t limit_bytes;
    uint64_t next_block_size;
    /* Fixed buffer backend (owned by caller). */
    uint8_t *buf_base;
    size_t buf_cap;
    size_t buf_cur;
    /* Growable stable-block backend. */
    uint32_t block_count;
    uint32_t cur_block;
    uint8_t *blocks[WKY_ARENA_MAX_BLOCKS];
    size_t block_caps[WKY_ARENA_MAX_BLOCKS];
    size_t block_curs[WKY_ARENA_MAX_BLOCKS];
} WkyColArenaState;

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
    WkyColArenaState *arena;
};

_Static_assert(sizeof(WkyColAllocCtx) <= WKY_COL_CTX_STORAGE_BYTES,
               "WkyColAllocCtx must fit within WKY_COL_CTX_STORAGE_BYTES");

static void *arena_try_bump(uint8_t *base, size_t cap, size_t *cur_io,
                            size_t bytes, size_t alignment, size_t *pad_out) {
    uintptr_t base_addr = (uintptr_t)base;
    size_t cur = *cur_io;
    size_t mask = alignment - 1u;
    size_t cur_mod = ((size_t)(base_addr & mask) + (cur & mask)) & mask;
    size_t pad = (cur_mod == 0) ? 0 : (alignment - cur_mod);
    size_t remaining = cap - cur;
    if (pad > remaining || bytes > remaining - pad) return NULL;
    size_t off = cur + pad;
    *cur_io = off + bytes;
    if (pad_out) *pad_out = pad;
    return base + off;
}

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
    if ((uint64_t)bytes > UINT64_MAX - ctx->live_bytes) {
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
    if (ctx->arena) {
        WkyColArenaState *ar = ctx->arena;
        size_t pad = 0;
        if (ar->backend == WKY_COL_BACKEND_BUFFER) {
            ptr = arena_try_bump(ar->buf_base, ar->buf_cap, &ar->buf_cur, bytes, eff_align, &pad);
            if (!ptr) {
                ctx->alloc_calls = next_call;
                ctx->fail_calls += 1;
                ctx->last_error = WKY_COL_ERR_OOM;
                return NULL;
            }
            ctx->consumed_bytes += (uint64_t)(pad + bytes);
        } else {
            for (uint32_t idx = ar->cur_block; idx < ar->block_count; ++idx) {
                ptr = arena_try_bump(ar->blocks[idx], ar->block_caps[idx], &ar->block_curs[idx],
                                     bytes, eff_align, &pad);
                if (ptr) { ar->cur_block = idx; ctx->consumed_bytes += (uint64_t)(pad + bytes); break; }
            }
            if (!ptr) {
                if (ar->block_count >= WKY_ARENA_MAX_BLOCKS ||
                    (uint64_t)bytes > UINT64_MAX - (uint64_t)eff_align) {
                    ctx->alloc_calls = next_call;
                    ctx->fail_calls += 1;
                    ctx->last_error = WKY_COL_ERR_LIMIT;
                    return NULL;
                }
                size_t min_need = bytes + (eff_align - 1u);
                uint64_t want64 = ar->next_block_size >= (uint64_t)min_need ? ar->next_block_size : (uint64_t)min_need;
                if (ar->limit_bytes != 0) {
                    if (ctx->reserved_bytes >= ar->limit_bytes ||
                        (uint64_t)min_need > ar->limit_bytes - ctx->reserved_bytes) {
                        ctx->alloc_calls = next_call;
                        ctx->fail_calls += 1;
                        ctx->last_error = WKY_COL_ERR_LIMIT;
                        return NULL;
                    }
                    uint64_t avail = ar->limit_bytes - ctx->reserved_bytes;
                    if (want64 > avail) want64 = avail;
                }
                size_t want = (size_t)want64;
                uint8_t *blk = NULL;
                if (posix_memalign((void **)&blk, eff_align, want) != 0 || !blk) {
                    ctx->alloc_calls = next_call;
                    ctx->fail_calls += 1;
                    ctx->last_error = WKY_COL_ERR_OOM;
                    return NULL;
                }
                uint32_t slot = ar->block_count++;
                ar->blocks[slot] = blk;
                ar->block_caps[slot] = want;
                ar->block_curs[slot] = 0;
                ar->cur_block = slot;
                ctx->reserved_bytes += (uint64_t)want;
                if (ctx->reserved_bytes > ctx->peak_reserved_bytes) ctx->peak_reserved_bytes = ctx->reserved_bytes;
                if (ar->next_block_size < 1048576u) {
                    uint64_t doubled = ar->next_block_size * 2u;
                    ar->next_block_size = doubled <= 1048576u ? doubled : 1048576u;
                }
                ptr = arena_try_bump(blk, want, &ar->block_curs[slot], bytes, eff_align, &pad);
                if (!ptr) {
                    ctx->alloc_calls = next_call;
                    ctx->fail_calls += 1;
                    ctx->last_error = WKY_COL_ERR_OOM;
                    return NULL;
                }
                ctx->consumed_bytes += (uint64_t)(pad + bytes);
            }
        }
        ar->live_allocs += 1;
        ctx->alloc_calls = next_call;
        ctx->live_bytes += (uint64_t)bytes;
        if (ctx->live_bytes > ctx->peak_live_bytes) ctx->peak_live_bytes = ctx->live_bytes;
        ctx->last_error = WKY_COL_OK;
        return ptr;
    }
    if ((uint64_t)bytes > UINT64_MAX - ctx->reserved_bytes) {
        ctx->fail_calls += 1;
        ctx->last_error = WKY_COL_ERR_SIZE_OVERFLOW;
        return NULL;
    }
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
    if (ctx && ctx->arena) {
        ctx->free_calls += 1;
        if (ctx->arena->live_allocs > 0) ctx->arena->live_allocs -= 1;
        ctx->live_bytes = ctx->live_bytes >= (uint64_t)bytes ? ctx->live_bytes - (uint64_t)bytes : 0;
        return;
    }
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

WkyColAllocCtx *wky_col_ctx_create_buffer(uint64_t provider_id,
                                          void *base, size_t capacity) {
    if (capacity > 0 && !base) return NULL;
    WkyColAllocCtx *ctx = wky_col_ctx_create(provider_id, 0, 0);
    if (!ctx) return NULL;
    WkyColArenaState *ar = (WkyColArenaState *)calloc(1, sizeof(*ar));
    if (!ar) { free(ctx); return NULL; }
    ar->backend = WKY_COL_BACKEND_BUFFER;
    ar->generation = 1;
    ar->buf_base = (uint8_t *)base;
    ar->buf_cap = capacity;
    ar->buf_cur = 0;
    ctx->arena = ar;
    ctx->reserved_bytes = (uint64_t)capacity;
    ctx->peak_reserved_bytes = (uint64_t)capacity;
    return ctx;
}

WkyColAllocCtx *wky_col_ctx_create_grow_arena(uint64_t provider_id,
                                              uint64_t limit_bytes,
                                              uint64_t initial_block_bytes) {
    WkyColAllocCtx *ctx = wky_col_ctx_create(provider_id, 0, 0);
    if (!ctx) return NULL;
    WkyColArenaState *ar = (WkyColArenaState *)calloc(1, sizeof(*ar));
    if (!ar) { free(ctx); return NULL; }
    uint64_t init_sz = initial_block_bytes >= 64u ? initial_block_bytes : 4096u;
    if (limit_bytes != 0 && init_sz > limit_bytes) init_sz = limit_bytes;
    ar->backend = WKY_COL_BACKEND_GROW;
    ar->generation = 1;
    ar->limit_bytes = limit_bytes;
    ar->next_block_size = init_sz;
    ctx->arena = ar;
    return ctx;
}

int32_t wky_col_ctx_arena_reset(WkyColAllocCtx *ctx, int32_t free_all) {
    if (!ctx || !ctx->arena) return WKY_COL_ERR_INVALID_ARG;
    WkyColArenaState *ar = ctx->arena;
    if (ar->live_allocs != 0) return WKY_COL_ERR_REENTERED;
    if (ar->backend == WKY_COL_BACKEND_BUFFER) {
        ar->buf_cur = 0;
    } else if (free_all) {
        for (uint32_t i = 0; i < ar->block_count; ++i) {
            free(ar->blocks[i]);
            ar->blocks[i] = NULL;
            ar->block_caps[i] = 0;
            ar->block_curs[i] = 0;
        }
        ar->block_count = 0;
        ar->cur_block = 0;
        ctx->reserved_bytes = 0;
    } else {
        for (uint32_t i = 0; i < ar->block_count; ++i) ar->block_curs[i] = 0;
        ar->cur_block = 0;
    }
    ctx->live_bytes = 0;
    ctx->consumed_bytes = 0;
    ar->generation += 1;
    return WKY_COL_OK;
}

uint64_t wky_col_ctx_live_allocs(const WkyColAllocCtx *ctx) {
    return (ctx && ctx->arena) ? ctx->arena->live_allocs : 0;
}

uint64_t wky_col_ctx_generation(const WkyColAllocCtx *ctx) {
    return (ctx && ctx->arena) ? ctx->arena->generation : 0;
}

void wky_col_ctx_destroy(WkyColAllocCtx *ctx) {
    if (!ctx) return;
    if (ctx->arena) {
        if (ctx->arena->backend == WKY_COL_BACKEND_GROW) {
            for (uint32_t i = 0; i < ctx->arena->block_count; ++i) {
                free(ctx->arena->blocks[i]);
            }
        }
        free(ctx->arena);
        ctx->arena = NULL;
    }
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
