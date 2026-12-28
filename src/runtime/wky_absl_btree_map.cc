/* SPDX-License-Identifier: Apache-2.0 */
#include "wky_absl_adapter.h"
#include "wky_absl_alloc.hpp"
#include "absl/container/btree_map.h"

#include <functional>
#include <new>
#include <utility>

using WkyBtreeMapImpl = absl::btree_map<
    uint64_t, uint64_t, std::less<uint64_t>,
    WkyAbseilAllocator<std::pair<const uint64_t, uint64_t>>>;

struct WkyAbslBtreeMap {
    WkyBtreeMapImpl map;
    WkyColAllocCtx *ctx;
    uint64_t provider_id;

    explicit WkyAbslBtreeMap(WkyColAllocCtx *c)
        : map(std::less<uint64_t>{}, WkyAbseilAllocator<std::pair<const uint64_t, uint64_t>>(c)),
          ctx(c),
          provider_id(wky_col_ctx_provider_id(c)) {}
};

extern "C" {

int32_t wky_absl_btree_map_create(WkyColAllocCtx *ctx, WkyAbslBtreeMap **out_map) {
    if (!ctx || !out_map) return WKY_COL_ERR_INVALID_ARG;
    *out_map = nullptr;
    wky_col_ctx_clear_error(ctx);
    void *mem = wky_col_ctx_alloc(ctx, sizeof(WkyAbslBtreeMap), alignof(WkyAbslBtreeMap));
    if (!mem) return wky_col_ctx_take_error(ctx);
    try {
        *out_map = ::new (mem) WkyAbslBtreeMap(ctx);
        return WKY_COL_OK;
    } catch (const std::bad_alloc &) {
        int32_t err = wky_col_ctx_take_error(ctx);
        wky_col_ctx_free(ctx, mem, sizeof(WkyAbslBtreeMap), alignof(WkyAbslBtreeMap));
        return err;
    }
}

int32_t wky_absl_btree_map_destroy(WkyAbslBtreeMap *map, WkyColAllocCtx *ctx) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    map->~WkyAbslBtreeMap();
    wky_col_ctx_free(ctx, map, sizeof(WkyAbslBtreeMap), alignof(WkyAbslBtreeMap));
    return WKY_COL_OK;
}

uint64_t wky_absl_btree_map_count(const WkyAbslBtreeMap *map) {
    return map ? static_cast<uint64_t>(map->map.size()) : 0;
}

int32_t wky_absl_btree_map_clear(WkyAbslBtreeMap *map, WkyColAllocCtx *ctx) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    map->map.clear();
    return WKY_COL_OK;
}

int32_t wky_absl_btree_map_put(WkyAbslBtreeMap *map, WkyColAllocCtx *ctx,
                               uint64_t key, uint64_t val, int32_t *out_replaced) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wky_col_ctx_clear_error(ctx);
    try {
        auto it = map->map.find(key);
        if (it != map->map.end()) {
            it->second = val;
            if (out_replaced) *out_replaced = 1;
            return WKY_COL_OK;
        }
        map->map.emplace(key, val);
        if (out_replaced) *out_replaced = 0;
        return WKY_COL_OK;
    } catch (const std::bad_alloc &) {
        return wky_col_ctx_take_error(ctx);
    }
}

int32_t wky_absl_btree_map_entry_ptr(WkyAbslBtreeMap *map, WkyColAllocCtx *ctx,
                                     uint64_t key, uint64_t default_val,
                                     uint64_t **out_val_ptr, int32_t *out_inserted) {
    if (!map || !out_val_ptr) return WKY_COL_ERR_INVALID_ARG;
    *out_val_ptr = nullptr;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wky_col_ctx_clear_error(ctx);
    try {
        auto [it, inserted] = map->map.try_emplace(key, default_val);
        *out_val_ptr = &it->second;
        if (out_inserted) *out_inserted = inserted ? 1 : 0;
        return WKY_COL_OK;
    } catch (const std::bad_alloc &) {
        return wky_col_ctx_take_error(ctx);
    }
}

uint64_t *wky_absl_btree_map_entry_mut(WkyAbslBtreeMap *map, uint64_t key, uint64_t default_val) {
    if (!map) return nullptr;
    uint64_t *p = nullptr;
    return wky_absl_btree_map_entry_ptr(map, map->ctx, key, default_val, &p, nullptr) == WKY_COL_OK ? p : nullptr;
}

int32_t wky_absl_btree_map_get(const WkyAbslBtreeMap *map, uint64_t key, uint64_t *out_val) {
    if (!map || !out_val) return WKY_COL_ERR_INVALID_ARG;
    auto it = map->map.find(key);
    if (it == map->map.end()) return WKY_COL_ERR_NOT_FOUND;
    *out_val = it->second;
    return WKY_COL_OK;
}

int32_t wky_absl_btree_map_contains(const WkyAbslBtreeMap *map, uint64_t key) {
    if (!map) return 0;
    return map->map.contains(key) ? 1 : 0;
}

int32_t wky_absl_btree_map_delete(WkyAbslBtreeMap *map, WkyColAllocCtx *ctx, uint64_t key) {
    if (!map) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    return map->map.erase(key) > 0 ? WKY_COL_OK : WKY_COL_ERR_NOT_FOUND;
}

int32_t wky_absl_btree_map_lower_bound(const WkyAbslBtreeMap *map, uint64_t min_key,
                                       uint64_t *out_key, uint64_t *out_val) {
    if (!map || !out_key || !out_val) return WKY_COL_ERR_INVALID_ARG;
    auto it = map->map.lower_bound(min_key);
    if (it == map->map.end()) return WKY_COL_ERR_NOT_FOUND;
    *out_key = it->first;
    *out_val = it->second;
    return WKY_COL_OK;
}

int32_t wky_absl_btree_map_iter_next(const WkyAbslBtreeMap *map, int32_t *io_started,
                                     uint64_t *io_last_key, uint64_t *out_key, uint64_t *out_val) {
    if (!map || !io_started || !io_last_key || !out_key || !out_val) return WKY_COL_ERR_INVALID_ARG;
    auto it = (*io_started == 0) ? map->map.begin() : map->map.upper_bound(*io_last_key);
    if (it == map->map.end()) return WKY_COL_ERR_NOT_FOUND;
    *io_started = 1;
    *io_last_key = it->first;
    *out_key = it->first;
    *out_val = it->second;
    return WKY_COL_OK;
}

int32_t wky_absl_btree_map_cursor_next(const WkyAbslBtreeMap *map, uint64_t *io_pos,
                                       int32_t *io_started, uint64_t *io_key,
                                       uint64_t *out_key, uint64_t *out_val) {
    if (!map || !io_pos || !io_started || !io_key || !out_key || !out_val)
        return WKY_COL_ERR_INVALID_ARG;
    uint64_t st = (*io_started == 0) ? 0 : (*io_pos == 0 ? 1 : *io_pos);
    if (st == 3) return WKY_COL_ERR_NOT_FOUND;
    auto it = map->map.end();
    if (st == 0) it = map->map.begin();
    else if (st == 1) it = map->map.upper_bound(*io_key);
    else if (st == 2) it = map->map.lower_bound(*io_key);
    else return WKY_COL_ERR_INVALID_ARG;
    if (it == map->map.end()) {
        *io_pos = 3;
        *io_started = 1;
        return WKY_COL_ERR_NOT_FOUND;
    }
    *io_pos = 1;
    *io_started = 1;
    *io_key = it->first;
    *out_key = it->first;
    *out_val = it->second;
    return WKY_COL_OK;
}

int32_t wky_absl_btree_map_cursor_prev(const WkyAbslBtreeMap *map, uint64_t *io_pos,
                                       int32_t *io_started, uint64_t *io_key,
                                       uint64_t *out_key, uint64_t *out_val) {
    if (!map || !io_pos || !io_started || !io_key || !out_key || !out_val)
        return WKY_COL_ERR_INVALID_ARG;
    uint64_t st = (*io_started == 0) ? 0 : (*io_pos == 0 ? 1 : *io_pos);
    if (st == 0) return WKY_COL_ERR_NOT_FOUND;
    auto it = map->map.end();
    if (st == 3) {
        if (map->map.empty()) { *io_pos = 0; *io_started = 0; return WKY_COL_ERR_NOT_FOUND; }
        it = map->map.end();
        --it;
    } else if (st == 1) {
        it = map->map.lower_bound(*io_key);
        if (it == map->map.end()) {
            if (map->map.empty()) { *io_pos = 0; *io_started = 0; return WKY_COL_ERR_NOT_FOUND; }
            --it;
        } else if (*io_key < it->first) {
            if (it == map->map.begin()) { *io_pos = 0; *io_started = 0; return WKY_COL_ERR_NOT_FOUND; }
            --it;
        }
    } else if (st == 2) {
        it = map->map.lower_bound(*io_key);
        if (it == map->map.begin()) { *io_pos = 0; *io_started = 0; return WKY_COL_ERR_NOT_FOUND; }
        --it;
    } else {
        return WKY_COL_ERR_INVALID_ARG;
    }
    *io_pos = 2;
    *io_started = 1;
    *io_key = it->first;
    *out_key = it->first;
    *out_val = it->second;
    return WKY_COL_OK;
}

} /* extern "C" */
