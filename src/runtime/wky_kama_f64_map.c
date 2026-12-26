/* SPDX-License-Identifier: Apache-2.0 */
#include "wky_kama_adapter.h"
#include "wky_kama_common.h"
#include <math.h>

kama_u64(wk_f64_u64_map, uint64_t)

struct WkyKamaF64Map {
    wk_f64_u64_map_t map;
    WkyColAllocCtx *ctx;
    uint64_t provider_id;
};

static int32_t wky_canon_f64(double key, uint64_t *out_bits) {
    if (isnan(key)) return WKY_COL_ERR_INVALID_ARG;
    if (key == 0.0) {
        *out_bits = 0;
        return WKY_COL_OK;
    }
    memcpy(out_bits, &key, sizeof(*out_bits));
    return WKY_COL_OK;
}

int32_t wky_kama_f64_map_create(WkyColAllocCtx *ctx, uint64_t initial_entries,
                                uint64_t seed, WkyKamaF64Map **out_map) {
    if (!ctx || !out_map) return WKY_COL_ERR_INVALID_ARG;
    *out_map = NULL;
    size_t cap = 0;
    if (initial_entries > 0) {
        if (initial_entries > (uint64_t)SIZE_MAX || !kama_capacity_for((size_t)initial_entries, &cap)) {
            return WKY_COL_ERR_SIZE_OVERFLOW;
        }
    }
    WkyKamaF64Map *m = (WkyKamaF64Map *)wky_col_ctx_alloc(ctx, sizeof(*m), _Alignof(WkyKamaF64Map));
    if (!m) return wky_col_ctx_take_error(ctx);
    m->ctx = ctx;
    m->provider_id = wky_col_ctx_provider_id(ctx);
    kama_options_t opts = wky_kama_make_options(ctx, seed, 0);
    if (!wk_f64_u64_map_init_ex(&m->map, cap, &opts)) {
        int32_t err = wky_col_ctx_take_error(ctx);
        wky_col_ctx_free(ctx, m, sizeof(*m), _Alignof(WkyKamaF64Map));
        return err;
    }
    *out_map = m;
    return WKY_COL_OK;
}

int32_t wky_kama_f64_map_destroy(WkyKamaF64Map *map, WkyColAllocCtx *ctx) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wk_f64_u64_map_free(&map->map);
    wky_col_ctx_free(ctx, map, sizeof(*map), _Alignof(WkyKamaF64Map));
    return WKY_COL_OK;
}

uint64_t wky_kama_f64_map_count(const WkyKamaF64Map *map) { return map ? (uint64_t)wk_f64_u64_map_count(&map->map) : 0; }

int32_t wky_kama_f64_map_put(WkyKamaF64Map *map, WkyColAllocCtx *ctx,
                             double key, uint64_t val, int32_t *out_replaced) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    uint64_t bits = 0;
    int32_t err = wky_canon_f64(key, &bits);
    if (err != WKY_COL_OK) return err;
    uint64_t *existing = wk_f64_u64_map_get_mut(&map->map, bits);
    if (existing) {
        *existing = val;
        if (out_replaced) *out_replaced = 1;
        return WKY_COL_OK;
    }
    wky_col_ctx_clear_error(ctx);
    if (!wk_f64_u64_map_put(&map->map, bits, val)) return wky_col_ctx_take_error(ctx);
    if (out_replaced) *out_replaced = 0;
    return WKY_COL_OK;
}

int32_t wky_kama_f64_map_get(const WkyKamaF64Map *map, double key, uint64_t *out_val) {
    if (!map || !out_val) return WKY_COL_ERR_INVALID_ARG;
    uint64_t bits = 0;
    int32_t err = wky_canon_f64(key, &bits);
    if (err != WKY_COL_OK) return err;
    return wk_f64_u64_map_get(&map->map, bits, out_val) ? WKY_COL_OK : WKY_COL_ERR_NOT_FOUND;
}

int32_t wky_kama_f64_map_delete(WkyKamaF64Map *map, WkyColAllocCtx *ctx, double key) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    uint64_t bits = 0;
    int32_t err = wky_canon_f64(key, &bits);
    if (err != WKY_COL_OK) return err;
    return wk_f64_u64_map_delete(&map->map, bits) ? WKY_COL_OK : WKY_COL_ERR_NOT_FOUND;
}
