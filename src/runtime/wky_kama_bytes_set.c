/* SPDX-License-Identifier: Apache-2.0 */
#include "wky_kama_adapter.h"
#include "wky_kama_common.h"

kama_set(wk_bytes_set)

struct WkyKamaBytesSet {
    wk_bytes_set_t set;
    WkyColAllocCtx *ctx;
    uint64_t provider_id;
};

int32_t wky_kama_bytes_set_create(WkyColAllocCtx *ctx, uint64_t initial_entries,
                                  uint64_t seed, WkyKamaBytesSet **out_set) {
    if (!ctx || !out_set) return WKY_COL_ERR_INVALID_ARG;
    *out_set = NULL;
    size_t cap = 0;
    if (initial_entries > 0) {
        if (initial_entries > (uint64_t)SIZE_MAX || !kama_capacity_for((size_t)initial_entries, &cap)) {
            return WKY_COL_ERR_SIZE_OVERFLOW;
        }
    }
    WkyKamaBytesSet *s = (WkyKamaBytesSet *)wky_col_ctx_alloc(ctx, sizeof(*s), _Alignof(WkyKamaBytesSet));
    if (!s) return wky_col_ctx_take_error(ctx);
    s->ctx = ctx;
    s->provider_id = wky_col_ctx_provider_id(ctx);
    kama_options_t opts = wky_kama_make_options(ctx, seed, 1);
    if (!wk_bytes_set_init_ex(&s->set, cap, &opts)) {
        int32_t err = wky_col_ctx_take_error(ctx);
        wky_col_ctx_free(ctx, s, sizeof(*s), _Alignof(WkyKamaBytesSet));
        return err;
    }
    *out_set = s;
    return WKY_COL_OK;
}

int32_t wky_kama_bytes_set_destroy(WkyKamaBytesSet *set, WkyColAllocCtx *ctx) {
    if (!set) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(set->ctx, set->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wk_bytes_set_free(&set->set);
    wky_col_ctx_free(ctx, set, sizeof(*set), _Alignof(WkyKamaBytesSet));
    return WKY_COL_OK;
}

uint64_t wky_kama_bytes_set_count(const WkyKamaBytesSet *set) { return set ? (uint64_t)wk_bytes_set_count(&set->set) : 0; }
uint64_t wky_kama_bytes_set_capacity(const WkyKamaBytesSet *set) { return set ? (uint64_t)set->set.capacity : 0; }
uint64_t wky_kama_bytes_set_allocated_bytes(const WkyKamaBytesSet *set) { return set ? (uint64_t)wk_bytes_set_allocated_bytes(&set->set) : 0; }

int32_t wky_kama_bytes_set_reserve(WkyKamaBytesSet *set, WkyColAllocCtx *ctx, uint64_t entries) {
    if (!set) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(set->ctx, set->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    if (entries > (uint64_t)SIZE_MAX) return WKY_COL_ERR_SIZE_OVERFLOW;
    wky_col_ctx_clear_error(ctx);
    return wk_bytes_set_reserve_entries(&set->set, (size_t)entries) ? WKY_COL_OK : wky_col_ctx_take_error(ctx);
}

int32_t wky_kama_bytes_set_clear(WkyKamaBytesSet *set, WkyColAllocCtx *ctx) {
    if (!set) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(set->ctx, set->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wk_bytes_set_clear(&set->set);
    return WKY_COL_OK;
}

int32_t wky_kama_bytes_set_insert(WkyKamaBytesSet *set, WkyColAllocCtx *ctx,
                                  const uint8_t *key, uint64_t key_len, int32_t *out_inserted) {
    if (!set) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(set->ctx, set->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    const char *k = NULL;
    if (!wky_kama_validate_bytes(key, key_len, &k)) return WKY_COL_ERR_INVALID_ARG;
    if (wk_bytes_set_contains(&set->set, k, (size_t)key_len)) {
        if (out_inserted) *out_inserted = 0;
        return WKY_COL_OK;
    }
    wky_col_ctx_clear_error(ctx);
    if (!wk_bytes_set_insert(&set->set, k, (size_t)key_len)) return wky_col_ctx_take_error(ctx);
    if (out_inserted) *out_inserted = 1;
    return WKY_COL_OK;
}

int32_t wky_kama_bytes_set_contains(const WkyKamaBytesSet *set,
                                    const uint8_t *key, uint64_t key_len) {
    if (!set) return 0;
    const char *k = NULL;
    if (!wky_kama_validate_bytes(key, key_len, &k)) return 0;
    return wk_bytes_set_contains(&set->set, k, (size_t)key_len) ? 1 : 0;
}

int32_t wky_kama_bytes_set_delete(WkyKamaBytesSet *set, WkyColAllocCtx *ctx,
                                  const uint8_t *key, uint64_t key_len) {
    if (!set) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(set->ctx, set->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    const char *k = NULL;
    if (!wky_kama_validate_bytes(key, key_len, &k)) return WKY_COL_ERR_INVALID_ARG;
    return wk_bytes_set_delete(&set->set, k, (size_t)key_len) ? WKY_COL_OK : WKY_COL_ERR_NOT_FOUND;
}
