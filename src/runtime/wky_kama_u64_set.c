/* SPDX-License-Identifier: Apache-2.0 */
#include "wky_kama_adapter.h"
#include "wky_kama_common.h"

kama_u64_set(wk_u64_set)

struct WkyKamaU64Set {
    wk_u64_set_t set;
    WkyColAllocCtx *ctx;
    uint64_t provider_id;
};

uint64_t wky_kama_u64_set_estimate_bytes(uint64_t entries) {
    return wky_kama_estimate_table(entries, sizeof(wk_u64_set_pair_t), 0, wk_u64_set_alignment());
}

int32_t wky_kama_u64_set_create(WkyColAllocCtx *ctx, uint64_t initial_entries,
                                uint64_t seed, WkyKamaU64Set **out_set) {
    if (!ctx || !out_set) return WKY_COL_ERR_INVALID_ARG;
    *out_set = NULL;
    size_t cap = 0;
    if (initial_entries > 0) {
        if (initial_entries > (uint64_t)SIZE_MAX || !kama_capacity_for((size_t)initial_entries, &cap)) {
            return WKY_COL_ERR_SIZE_OVERFLOW;
        }
    }
    WkyKamaU64Set *s = (WkyKamaU64Set *)wky_col_ctx_alloc(ctx, sizeof(*s), _Alignof(WkyKamaU64Set));
    if (!s) return wky_col_ctx_take_error(ctx);
    s->ctx = ctx;
    s->provider_id = wky_col_ctx_provider_id(ctx);
    kama_options_t opts = wky_kama_make_options(ctx, seed, 0);
    if (!wk_u64_set_init_ex(&s->set, cap, &opts)) {
        int32_t err = wky_col_ctx_take_error(ctx);
        wky_col_ctx_free(ctx, s, sizeof(*s), _Alignof(WkyKamaU64Set));
        return err;
    }
    *out_set = s;
    return WKY_COL_OK;
}

int32_t wky_kama_u64_set_destroy(WkyKamaU64Set *set, WkyColAllocCtx *ctx) {
    if (!set) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(set->ctx, set->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wk_u64_set_free(&set->set);
    wky_col_ctx_free(ctx, set, sizeof(*set), _Alignof(WkyKamaU64Set));
    return WKY_COL_OK;
}

uint64_t wky_kama_u64_set_count(const WkyKamaU64Set *set) { return set ? (uint64_t)wk_u64_set_count(&set->set) : 0; }
uint64_t wky_kama_u64_set_capacity(const WkyKamaU64Set *set) { return set ? (uint64_t)set->set.capacity : 0; }
uint64_t wky_kama_u64_set_allocated_bytes(const WkyKamaU64Set *set) { return set ? (uint64_t)wk_u64_set_allocated_bytes(&set->set) : 0; }

int32_t wky_kama_u64_set_reserve(WkyKamaU64Set *set, WkyColAllocCtx *ctx, uint64_t entries) {
    if (!set) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(set->ctx, set->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    if (entries > (uint64_t)SIZE_MAX) return WKY_COL_ERR_SIZE_OVERFLOW;
    wky_col_ctx_clear_error(ctx);
    return wk_u64_set_reserve_entries(&set->set, (size_t)entries) ? WKY_COL_OK : wky_col_ctx_take_error(ctx);
}

int32_t wky_kama_u64_set_compact(WkyKamaU64Set *set, WkyColAllocCtx *ctx) {
    if (!set) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(set->ctx, set->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wky_col_ctx_clear_error(ctx);
    return wk_u64_set_compact(&set->set) ? WKY_COL_OK : wky_col_ctx_take_error(ctx);
}

int32_t wky_kama_u64_set_shrink_to_fit(WkyKamaU64Set *set, WkyColAllocCtx *ctx) {
    if (!set) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(set->ctx, set->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wky_col_ctx_clear_error(ctx);
    return wk_u64_set_shrink_to_fit(&set->set) ? WKY_COL_OK : wky_col_ctx_take_error(ctx);
}

int32_t wky_kama_u64_set_clear(WkyKamaU64Set *set, WkyColAllocCtx *ctx) {
    if (!set) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(set->ctx, set->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wk_u64_set_clear(&set->set);
    return WKY_COL_OK;
}

int32_t wky_kama_u64_set_insert(WkyKamaU64Set *set, WkyColAllocCtx *ctx,
                                uint64_t key, int32_t *out_inserted) {
    if (!set) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(set->ctx, set->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    if (wk_u64_set_contains(&set->set, key)) {
        if (out_inserted) *out_inserted = 0;
        return WKY_COL_OK;
    }
    wky_col_ctx_clear_error(ctx);
    if (!wk_u64_set_insert(&set->set, key)) return wky_col_ctx_take_error(ctx);
    if (out_inserted) *out_inserted = 1;
    return WKY_COL_OK;
}

int32_t wky_kama_u64_set_contains(const WkyKamaU64Set *set, uint64_t key) {
    if (!set) return 0;
    return wk_u64_set_contains(&set->set, key) ? 1 : 0;
}

int32_t wky_kama_u64_set_delete(WkyKamaU64Set *set, WkyColAllocCtx *ctx, uint64_t key) {
    if (!set) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(set->ctx, set->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    return wk_u64_set_delete(&set->set, key) ? WKY_COL_OK : WKY_COL_ERR_NOT_FOUND;
}

int32_t wky_kama_u64_set_iter_next(const WkyKamaU64Set *set, uint64_t *io_cursor,
                                   uint64_t *out_key) {
    if (!set || !io_cursor || !out_key) return WKY_COL_ERR_INVALID_ARG;
    for (size_t i = (size_t)*io_cursor; i < set->set.capacity; ++i) {
        if (set->set.ctrl[i] >= 0) {
            *out_key = set->set.slots[i].key;
            *io_cursor = (uint64_t)(i + 1);
            return WKY_COL_OK;
        }
    }
    *io_cursor = (uint64_t)set->set.capacity;
    return WKY_COL_ERR_NOT_FOUND;
}
