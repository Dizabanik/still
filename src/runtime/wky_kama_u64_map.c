/* SPDX-License-Identifier: Apache-2.0 */
#include "wky_kama_adapter.h"
#include "wky_kama_common.h"

kama_u64(wk_u64_map, uint64_t)

struct WkyKamaU64Map {
    wk_u64_map_t map;
    WkyColAllocCtx *ctx;
    uint64_t provider_id;
};

uint64_t wky_kama_u64_map_estimate_bytes(uint64_t entries) {
    return wky_kama_estimate_table(entries, sizeof(wk_u64_map_pair_t), 0, wk_u64_map_alignment());
}

int32_t wky_kama_u64_map_create(WkyColAllocCtx *ctx, uint64_t initial_entries,
                                uint64_t seed, WkyKamaU64Map **out_map) {
    if (!ctx || !out_map) return WKY_COL_ERR_INVALID_ARG;
    *out_map = NULL;
    size_t cap = 0;
    if (initial_entries > 0) {
        if (initial_entries > (uint64_t)SIZE_MAX || !kama_capacity_for((size_t)initial_entries, &cap)) {
            return WKY_COL_ERR_SIZE_OVERFLOW;
        }
    }
    WkyKamaU64Map *m = (WkyKamaU64Map *)wky_col_ctx_alloc(ctx, sizeof(*m), _Alignof(WkyKamaU64Map));
    if (!m) return wky_col_ctx_take_error(ctx);
    m->ctx = ctx;
    m->provider_id = wky_col_ctx_provider_id(ctx);
    kama_options_t opts = wky_kama_make_options(ctx, seed, 0);
    if (!wk_u64_map_init_ex(&m->map, cap, &opts)) {
        int32_t err = wky_col_ctx_take_error(ctx);
        wky_col_ctx_free(ctx, m, sizeof(*m), _Alignof(WkyKamaU64Map));
        return err;
    }
    *out_map = m;
    return WKY_COL_OK;
}

int32_t wky_kama_u64_map_destroy(WkyKamaU64Map *map, WkyColAllocCtx *ctx) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wk_u64_map_free(&map->map);
    wky_col_ctx_free(ctx, map, sizeof(*map), _Alignof(WkyKamaU64Map));
    return WKY_COL_OK;
}

uint64_t wky_kama_u64_map_count(const WkyKamaU64Map *map) { return map ? (uint64_t)wk_u64_map_count(&map->map) : 0; }
uint64_t wky_kama_u64_map_capacity(const WkyKamaU64Map *map) { return map ? (uint64_t)map->map.capacity : 0; }
uint64_t wky_kama_u64_map_allocated_bytes(const WkyKamaU64Map *map) { return map ? (uint64_t)wk_u64_map_allocated_bytes(&map->map) : 0; }

int32_t wky_kama_u64_map_reserve(WkyKamaU64Map *map, WkyColAllocCtx *ctx, uint64_t entries) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    if (entries > (uint64_t)SIZE_MAX) return WKY_COL_ERR_SIZE_OVERFLOW;
    wky_col_ctx_clear_error(ctx);
    return wk_u64_map_reserve_entries(&map->map, (size_t)entries) ? WKY_COL_OK : wky_col_ctx_take_error(ctx);
}

int32_t wky_kama_u64_map_compact(WkyKamaU64Map *map, WkyColAllocCtx *ctx) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wky_col_ctx_clear_error(ctx);
    return wk_u64_map_compact(&map->map) ? WKY_COL_OK : wky_col_ctx_take_error(ctx);
}

int32_t wky_kama_u64_map_shrink_to_fit(WkyKamaU64Map *map, WkyColAllocCtx *ctx) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wky_col_ctx_clear_error(ctx);
    return wk_u64_map_shrink_to_fit(&map->map) ? WKY_COL_OK : wky_col_ctx_take_error(ctx);
}

int32_t wky_kama_u64_map_clear(WkyKamaU64Map *map, WkyColAllocCtx *ctx) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wk_u64_map_clear(&map->map);
    return WKY_COL_OK;
}

int32_t wky_kama_u64_map_put(WkyKamaU64Map *map, WkyColAllocCtx *ctx,
                             uint64_t key, uint64_t val, int32_t *out_replaced) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    uint64_t *existing = wk_u64_map_get_mut(&map->map, key);
    if (existing) {
        *existing = val;
        if (out_replaced) *out_replaced = 1;
        return WKY_COL_OK;
    }
    wky_col_ctx_clear_error(ctx);
    if (!wk_u64_map_put(&map->map, key, val)) return wky_col_ctx_take_error(ctx);
    if (out_replaced) *out_replaced = 0;
    return WKY_COL_OK;
}

int32_t wky_kama_u64_map_entry_ptr(WkyKamaU64Map *map, WkyColAllocCtx *ctx,
                                   uint64_t key, uint64_t default_val,
                                   uint64_t **out_val_ptr, int32_t *out_inserted) {
    if (!map || !out_val_ptr) return WKY_COL_ERR_INVALID_ARG;
    *out_val_ptr = NULL;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    uint64_t *existing = wk_u64_map_get_mut(&map->map, key);
    if (existing) {
        *out_val_ptr = existing;
        if (out_inserted) *out_inserted = 0;
        return WKY_COL_OK;
    }
    wky_col_ctx_clear_error(ctx);
    if (!wk_u64_map_put(&map->map, key, default_val)) return wky_col_ctx_take_error(ctx);
    existing = wk_u64_map_get_mut(&map->map, key);
    if (!existing) return WKY_COL_ERR_OOM;
    *out_val_ptr = existing;
    if (out_inserted) *out_inserted = 1;
    return WKY_COL_OK;
}

uint64_t *wky_kama_u64_map_entry_mut(WkyKamaU64Map *map, uint64_t key, uint64_t default_val) {
    if (!map) return NULL;
    uint64_t *p = NULL;
    return wky_kama_u64_map_entry_ptr(map, map->ctx, key, default_val, &p, NULL) == WKY_COL_OK ? p : NULL;
}

int32_t wky_kama_u64_map_get(const WkyKamaU64Map *map, uint64_t key, uint64_t *out_val) {
    if (!map || !out_val) return WKY_COL_ERR_INVALID_ARG;
    return wk_u64_map_get(&map->map, key, out_val) ? WKY_COL_OK : WKY_COL_ERR_NOT_FOUND;
}

int32_t wky_kama_u64_map_contains(const WkyKamaU64Map *map, uint64_t key) {
    if (!map) return 0;
    return wk_u64_map_contains(&map->map, key) ? 1 : 0;
}

int32_t wky_kama_u64_map_delete(WkyKamaU64Map *map, WkyColAllocCtx *ctx, uint64_t key) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    return wk_u64_map_delete(&map->map, key) ? WKY_COL_OK : WKY_COL_ERR_NOT_FOUND;
}

int32_t wky_kama_u64_map_iter_next(const WkyKamaU64Map *map, uint64_t *io_cursor,
                                   uint64_t *out_key, uint64_t *out_val) {
    if (!map || !io_cursor || !out_key || !out_val) return WKY_COL_ERR_INVALID_ARG;
    for (size_t i = (size_t)*io_cursor; i < map->map.capacity; ++i) {
        if (map->map.ctrl[i] >= 0) {
            *out_key = map->map.slots[i].key;
            *out_val = map->map.slots[i].val;
            *io_cursor = (uint64_t)(i + 1);
            return WKY_COL_OK;
        }
    }
    *io_cursor = (uint64_t)map->map.capacity;
    return WKY_COL_ERR_NOT_FOUND;
}
