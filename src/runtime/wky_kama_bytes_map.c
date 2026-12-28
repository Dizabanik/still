/* SPDX-License-Identifier: Apache-2.0 */
#include "wky_kama_adapter.h"
#include "wky_kama_common.h"

kama(wk_bytes_map, uint64_t)

struct WkyKamaBytesMap {
    wk_bytes_map_t map;
    WkyColAllocCtx *ctx;
    uint64_t provider_id;
    kama_siphash_key_t sip_key;
};

uint64_t wky_kama_bytes_map_estimate_bytes(uint64_t entries, uint64_t extra_long_key_bytes) {
    uint64_t tbl = wky_kama_estimate_table(entries, sizeof(wk_bytes_map_pair_t), sizeof(kama_meta_t), wk_bytes_map_alignment());
    if (tbl == 0 || extra_long_key_bytes > UINT64_MAX - tbl) return 0;
    return tbl + extra_long_key_bytes;
}

static int32_t wky_bytes_map_create_impl(WkyColAllocCtx *ctx, uint64_t initial_entries,
                                         uint64_t seed, int use_siphash,
                                         uint64_t k0, uint64_t k1,
                                         WkyKamaBytesMap **out_map) {
    if (!ctx || !out_map) return WKY_COL_ERR_INVALID_ARG;
    *out_map = NULL;
    size_t cap = 0;
    if (initial_entries > 0) {
        if (initial_entries > (uint64_t)SIZE_MAX || !kama_capacity_for((size_t)initial_entries, &cap)) {
            return WKY_COL_ERR_SIZE_OVERFLOW;
        }
    }
    WkyKamaBytesMap *m = (WkyKamaBytesMap *)wky_col_ctx_alloc(ctx, sizeof(*m), _Alignof(WkyKamaBytesMap));
    if (!m) return wky_col_ctx_take_error(ctx);
    m->ctx = ctx;
    m->provider_id = wky_col_ctx_provider_id(ctx);
    m->sip_key.k0 = k0;
    m->sip_key.k1 = k1;
    kama_options_t opts = wky_kama_make_options(ctx, seed, 1);
    if (use_siphash) {
        opts.hash = kama_siphash24;
        opts.key_context = &m->sip_key;
    }
    if (!wk_bytes_map_init_ex(&m->map, cap, &opts)) {
        int32_t err = wky_col_ctx_take_error(ctx);
        wky_col_ctx_free(ctx, m, sizeof(*m), _Alignof(WkyKamaBytesMap));
        return err;
    }
    *out_map = m;
    return WKY_COL_OK;
}

int32_t wky_kama_bytes_map_create(WkyColAllocCtx *ctx, uint64_t initial_entries,
                                  uint64_t seed, WkyKamaBytesMap **out_map) {
    return wky_bytes_map_create_impl(ctx, initial_entries, seed, 0, 0, 0, out_map);
}

int32_t wky_kama_bytes_map_create_siphash(WkyColAllocCtx *ctx, uint64_t initial_entries,
                                          uint64_t seed, uint64_t k0, uint64_t k1,
                                          WkyKamaBytesMap **out_map) {
    return wky_bytes_map_create_impl(ctx, initial_entries, seed, 1, k0, k1, out_map);
}

int32_t wky_kama_bytes_map_destroy(WkyKamaBytesMap *map, WkyColAllocCtx *ctx) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wk_bytes_map_free(&map->map);
    wky_col_ctx_free(ctx, map, sizeof(*map), _Alignof(WkyKamaBytesMap));
    return WKY_COL_OK;
}

uint64_t wky_kama_bytes_map_count(const WkyKamaBytesMap *map) { return map ? (uint64_t)wk_bytes_map_count(&map->map) : 0; }
uint64_t wky_kama_bytes_map_capacity(const WkyKamaBytesMap *map) { return map ? (uint64_t)map->map.capacity : 0; }
uint64_t wky_kama_bytes_map_allocated_bytes(const WkyKamaBytesMap *map) { return map ? (uint64_t)wk_bytes_map_allocated_bytes(&map->map) : 0; }

int32_t wky_kama_bytes_map_reserve(WkyKamaBytesMap *map, WkyColAllocCtx *ctx, uint64_t entries) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    if (entries > (uint64_t)SIZE_MAX) return WKY_COL_ERR_SIZE_OVERFLOW;
    wky_col_ctx_clear_error(ctx);
    return wk_bytes_map_reserve_entries(&map->map, (size_t)entries) ? WKY_COL_OK : wky_col_ctx_take_error(ctx);
}

int32_t wky_kama_bytes_map_compact(WkyKamaBytesMap *map, WkyColAllocCtx *ctx) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wky_col_ctx_clear_error(ctx);
    return wk_bytes_map_compact(&map->map) ? WKY_COL_OK : wky_col_ctx_take_error(ctx);
}

int32_t wky_kama_bytes_map_shrink_to_fit(WkyKamaBytesMap *map, WkyColAllocCtx *ctx) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wky_col_ctx_clear_error(ctx);
    return wk_bytes_map_shrink_to_fit(&map->map) ? WKY_COL_OK : wky_col_ctx_take_error(ctx);
}

int32_t wky_kama_bytes_map_clear(WkyKamaBytesMap *map, WkyColAllocCtx *ctx) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wk_bytes_map_clear(&map->map);
    return WKY_COL_OK;
}

int32_t wky_kama_bytes_map_put(WkyKamaBytesMap *map, WkyColAllocCtx *ctx,
                               const uint8_t *key, uint64_t key_len, uint64_t val,
                               int32_t *out_replaced) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    const char *k = NULL;
    if (!wky_kama_validate_bytes(key, key_len, &k)) return WKY_COL_ERR_INVALID_ARG;
    wky_col_ctx_clear_error(ctx);
    wk_bytes_map_entry_t entry = wk_bytes_map_entry(&map->map, k, (size_t)key_len);
    if (!entry.result) return wky_col_ctx_take_error(ctx);
    *entry.value = val;
    if (out_replaced) *out_replaced = entry.inserted ? 0 : 1;
    return WKY_COL_OK;
}

int32_t wky_kama_bytes_map_upsert(WkyKamaBytesMap *map, WkyColAllocCtx *ctx,
                                  const uint8_t *key, uint64_t key_len, uint64_t new_val,
                                  uint64_t *out_val, int32_t *out_inserted) {
    if (!map || !out_val || !out_inserted) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    const char *k = NULL;
    if (!wky_kama_validate_bytes(key, key_len, &k)) return WKY_COL_ERR_INVALID_ARG;
    wky_col_ctx_clear_error(ctx);
    wk_bytes_map_entry_t entry = wk_bytes_map_entry(&map->map, k, (size_t)key_len);
    if (!entry.result) return wky_col_ctx_take_error(ctx);
    if (entry.inserted) {
        *entry.value = new_val;
        *out_val = new_val;
        *out_inserted = 1;
    } else {
        *out_val = *entry.value;
        *out_inserted = 0;
    }
    return WKY_COL_OK;
}

int32_t wky_kama_bytes_map_pop(WkyKamaBytesMap *map, WkyColAllocCtx *ctx,
                               const uint8_t *key, uint64_t key_len, uint64_t *out_val) {
    if (!map || !out_val) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    const char *k = NULL;
    if (!wky_kama_validate_bytes(key, key_len, &k)) return WKY_COL_ERR_INVALID_ARG;
    size_t idx = wk_bytes_map_find_idx(&map->map, k, (size_t)key_len);
    if (idx == map->map.capacity) return WKY_COL_ERR_NOT_FOUND;
    *out_val = map->map.slots[idx].val;
    wk_bytes_map_erase_idx(&map->map, idx);
    return WKY_COL_OK;
}

int32_t wky_kama_bytes_map_entry_ptr(WkyKamaBytesMap *map, WkyColAllocCtx *ctx,
                                     const uint8_t *key, uint64_t key_len, uint64_t default_val,
                                     uint64_t **out_val_ptr, int32_t *out_inserted) {
    if (!map || !out_val_ptr) return WKY_COL_ERR_INVALID_ARG;
    *out_val_ptr = NULL;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    const char *k = NULL;
    if (!wky_kama_validate_bytes(key, key_len, &k)) return WKY_COL_ERR_INVALID_ARG;
    uint64_t *existing = wk_bytes_map_get_mut(&map->map, k, (size_t)key_len);
    if (existing) {
        *out_val_ptr = existing;
        if (out_inserted) *out_inserted = 0;
        return WKY_COL_OK;
    }
    wky_col_ctx_clear_error(ctx);
    if (!wk_bytes_map_put(&map->map, k, (size_t)key_len, default_val)) return wky_col_ctx_take_error(ctx);
    existing = wk_bytes_map_get_mut(&map->map, k, (size_t)key_len);
    if (!existing) return WKY_COL_ERR_OOM;
    *out_val_ptr = existing;
    if (out_inserted) *out_inserted = 1;
    return WKY_COL_OK;
}

uint64_t *wky_kama_bytes_map_entry_mut(WkyKamaBytesMap *map, const uint8_t *key,
                                       uint64_t key_len, uint64_t default_val) {
    if (!map) return NULL;
    uint64_t *p = NULL;
    return wky_kama_bytes_map_entry_ptr(map, map->ctx, key, key_len, default_val, &p, NULL) == WKY_COL_OK ? p : NULL;
}

int32_t wky_kama_bytes_map_entry_addr(WkyKamaBytesMap *map, const uint8_t *key,
                                      uint64_t key_len, uint64_t default_val,
                                      uint64_t *out_addr) {
    if (!map || !out_addr) return WKY_COL_ERR_INVALID_ARG;
    *out_addr = 0;
    uint64_t *p = NULL;
    int32_t rc = wky_kama_bytes_map_entry_ptr(map, map->ctx, key, key_len, default_val, &p, NULL);
    if (rc != WKY_COL_OK) return rc;
    *out_addr = (uint64_t)(uintptr_t)p;
    return WKY_COL_OK;
}

int32_t wky_kama_bytes_map_get(const WkyKamaBytesMap *map,
                               const uint8_t *key, uint64_t key_len, uint64_t *out_val) {
    if (!map || !out_val) return WKY_COL_ERR_INVALID_ARG;
    const char *k = NULL;
    if (!wky_kama_validate_bytes(key, key_len, &k)) return WKY_COL_ERR_INVALID_ARG;
    return wk_bytes_map_get(&map->map, k, (size_t)key_len, out_val) ? WKY_COL_OK : WKY_COL_ERR_NOT_FOUND;
}

int32_t wky_kama_bytes_map_contains(const WkyKamaBytesMap *map,
                                    const uint8_t *key, uint64_t key_len) {
    if (!map) return 0;
    const char *k = NULL;
    if (!wky_kama_validate_bytes(key, key_len, &k)) return 0;
    return wk_bytes_map_contains(&map->map, k, (size_t)key_len) ? 1 : 0;
}

int32_t wky_kama_bytes_map_delete(WkyKamaBytesMap *map, WkyColAllocCtx *ctx,
                                  const uint8_t *key, uint64_t key_len) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    const char *k = NULL;
    if (!wky_kama_validate_bytes(key, key_len, &k)) return WKY_COL_ERR_INVALID_ARG;
    return wk_bytes_map_delete(&map->map, k, (size_t)key_len) ? WKY_COL_OK : WKY_COL_ERR_NOT_FOUND;
}

int32_t wky_kama_bytes_map_iter_next(const WkyKamaBytesMap *map, uint64_t *io_cursor,
                                     uint8_t *out_key_buf, uint64_t key_buf_cap,
                                     uint64_t *out_key_len, uint64_t *out_val) {
    if (!map || !io_cursor || !out_key_len || !out_val) return WKY_COL_ERR_INVALID_ARG;
    for (size_t i = (size_t)*io_cursor; i < map->map.capacity; ++i) {
        if (map->map.ctrl[i] >= 0) {
            size_t len = wk_bytes_map_key_len(&map->map, i);
            *out_key_len = (uint64_t)len;
            if (len > key_buf_cap) return WKY_COL_ERR_BUFFER_TOO_SMALL;
            if (len > 0) {
                if (!out_key_buf) return WKY_COL_ERR_INVALID_ARG;
                memcpy(out_key_buf, wk_bytes_map_key(&map->map, i), len);
            }
            *out_val = map->map.slots[i].val;
            *io_cursor = (uint64_t)(i + 1);
            return WKY_COL_OK;
        }
    }
    *io_cursor = (uint64_t)map->map.capacity;
    return WKY_COL_ERR_NOT_FOUND;
}
