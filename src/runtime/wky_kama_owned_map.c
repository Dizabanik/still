/* SPDX-License-Identifier: Apache-2.0 */
#include "wky_kama_adapter.h"
#include "wky_kama_common.h"

kama_u64(wk_owned_u64_map, uint64_t)

struct WkyKamaOwnedU64Map {
    wk_owned_u64_map_t map;
    WkyColAllocCtx *ctx;
    uint64_t provider_id;
    WkyKamaDropFn drop_fn;
    void *drop_ctx;
    uint64_t dropped_count;
    int32_t in_callback;
};

static void wky_owned_drop_one(WkyKamaOwnedU64Map *map, uint64_t handle) {
    map->dropped_count += 1;
    if (map->drop_fn) {
        map->in_callback = 1;
        map->drop_fn(map->drop_ctx, handle);
        map->in_callback = 0;
    }
}

int32_t wky_kama_owned_map_create(WkyColAllocCtx *ctx, uint64_t initial_entries,
                                  uint64_t seed, WkyKamaDropFn drop_fn, void *drop_ctx,
                                  WkyKamaOwnedU64Map **out_map) {
    if (!ctx || !out_map) return WKY_COL_ERR_INVALID_ARG;
    *out_map = NULL;
    size_t cap = 0;
    if (initial_entries > 0) {
        if (initial_entries > (uint64_t)SIZE_MAX || !kama_capacity_for((size_t)initial_entries, &cap)) {
            return WKY_COL_ERR_SIZE_OVERFLOW;
        }
    }
    WkyKamaOwnedU64Map *m = (WkyKamaOwnedU64Map *)wky_col_ctx_alloc(ctx, sizeof(*m), _Alignof(WkyKamaOwnedU64Map));
    if (!m) return wky_col_ctx_take_error(ctx);
    m->ctx = ctx;
    m->provider_id = wky_col_ctx_provider_id(ctx);
    m->drop_fn = drop_fn;
    m->drop_ctx = drop_ctx;
    m->dropped_count = 0;
    m->in_callback = 0;
    kama_options_t opts = wky_kama_make_options(ctx, seed, 0);
    if (!wk_owned_u64_map_init_ex(&m->map, cap, &opts)) {
        int32_t err = wky_col_ctx_take_error(ctx);
        wky_col_ctx_free(ctx, m, sizeof(*m), _Alignof(WkyKamaOwnedU64Map));
        return err;
    }
    *out_map = m;
    return WKY_COL_OK;
}

int32_t wky_kama_owned_map_destroy(WkyKamaOwnedU64Map *map, WkyColAllocCtx *ctx) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    if (map->in_callback) return WKY_COL_ERR_REENTERED;
    wky_kama_owned_map_clear(map, ctx);
    wk_owned_u64_map_free(&map->map);
    wky_col_ctx_free(ctx, map, sizeof(*map), _Alignof(WkyKamaOwnedU64Map));
    return WKY_COL_OK;
}

uint64_t wky_kama_owned_map_count(const WkyKamaOwnedU64Map *map) { return map ? (uint64_t)wk_owned_u64_map_count(&map->map) : 0; }
uint64_t wky_kama_owned_map_dropped_count(const WkyKamaOwnedU64Map *map) { return map ? map->dropped_count : 0; }

int32_t wky_kama_owned_map_reserve(WkyKamaOwnedU64Map *map, WkyColAllocCtx *ctx, uint64_t entries) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    if (map->in_callback) return WKY_COL_ERR_REENTERED;
    if (entries > (uint64_t)SIZE_MAX) return WKY_COL_ERR_SIZE_OVERFLOW;
    wky_col_ctx_clear_error(ctx);
    return wk_owned_u64_map_reserve_entries(&map->map, (size_t)entries) ? WKY_COL_OK : wky_col_ctx_take_error(ctx);
}

int32_t wky_kama_owned_map_put(WkyKamaOwnedU64Map *map, WkyColAllocCtx *ctx,
                               uint64_t key, uint64_t handle, int32_t *out_replaced) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    if (map->in_callback) return WKY_COL_ERR_REENTERED;
    uint64_t *existing = wk_owned_u64_map_get_mut(&map->map, key);
    if (existing) {
        uint64_t old = *existing;
        *existing = handle;
        if (out_replaced) *out_replaced = 1;
        wky_owned_drop_one(map, old);
        return WKY_COL_OK;
    }
    wky_col_ctx_clear_error(ctx);
    if (!wk_owned_u64_map_put(&map->map, key, handle)) return wky_col_ctx_take_error(ctx);
    if (out_replaced) *out_replaced = 0;
    return WKY_COL_OK;
}

int32_t wky_kama_owned_map_put_replace_take(WkyKamaOwnedU64Map *map, WkyColAllocCtx *ctx,
                                            uint64_t key, uint64_t handle,
                                            int32_t *out_had_old, uint64_t *out_old) {
    if (!map || !out_had_old || !out_old) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    if (map->in_callback) return WKY_COL_ERR_REENTERED;
    uint64_t *existing = wk_owned_u64_map_get_mut(&map->map, key);
    if (existing) {
        *out_old = *existing;
        *existing = handle;
        *out_had_old = 1;
        return WKY_COL_OK;
    }
    wky_col_ctx_clear_error(ctx);
    if (!wk_owned_u64_map_put(&map->map, key, handle)) return wky_col_ctx_take_error(ctx);
    *out_had_old = 0;
    *out_old = 0;
    return WKY_COL_OK;
}

int32_t wky_kama_owned_map_contains(const WkyKamaOwnedU64Map *map, uint64_t key) {
    if (!map) return 0;
    return wk_owned_u64_map_contains(&map->map, key) ? 1 : 0;
}

int32_t wky_kama_owned_map_visit(WkyKamaOwnedU64Map *map, uint64_t key,
                                 WkyKamaVisitFn fn, void *visit_ctx) {
    if (!map || !fn) return WKY_COL_ERR_INVALID_ARG;
    if (map->in_callback) return WKY_COL_ERR_REENTERED;
    uint64_t const *val = wk_owned_u64_map_get_ptr(&map->map, key);
    if (!val) return WKY_COL_ERR_NOT_FOUND;
    map->in_callback = 1;
    fn(visit_ctx, *val);
    map->in_callback = 0;
    return WKY_COL_OK;
}

int32_t wky_kama_owned_map_take_remove(WkyKamaOwnedU64Map *map, WkyColAllocCtx *ctx,
                                       uint64_t key, uint64_t *out_handle) {
    if (!map || !out_handle) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    if (map->in_callback) return WKY_COL_ERR_REENTERED;
    size_t idx = wk_owned_u64_map_find_idx(&map->map, key);
    if (idx == map->map.capacity) return WKY_COL_ERR_NOT_FOUND;
    *out_handle = map->map.slots[idx].val;
    wk_owned_u64_map_erase_idx(&map->map, idx);
    return WKY_COL_OK;
}

int32_t wky_kama_owned_map_delete(WkyKamaOwnedU64Map *map, WkyColAllocCtx *ctx, uint64_t key) {
    uint64_t old = 0;
    int32_t err = wky_kama_owned_map_take_remove(map, ctx, key, &old);
    if (err != WKY_COL_OK) return err;
    wky_owned_drop_one(map, old);
    return WKY_COL_OK;
}

int32_t wky_kama_owned_map_clear(WkyKamaOwnedU64Map *map, WkyColAllocCtx *ctx) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    if (map->in_callback) return WKY_COL_ERR_REENTERED;
    for (size_t i = 0; i < map->map.capacity; ++i) {
        if (map->map.ctrl[i] >= 0) {
            uint64_t old = map->map.slots[i].val;
            wk_owned_u64_map_erase_idx(&map->map, i);
            wky_owned_drop_one(map, old);
        }
    }
    wk_owned_u64_map_clear(&map->map);
    return WKY_COL_OK;
}
