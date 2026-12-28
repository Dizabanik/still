/* SPDX-License-Identifier: Apache-2.0 */
#include "wky_kama_index_internal.h"
#include "wky_kama_common.h"

kama_u64(wk_u64_map, uint64_t)

struct WkyKamaU64Map {
    wk_u64_map_t map;
    WkyColAllocCtx *ctx;
    uint64_t provider_id;
};

#ifndef WKY_KAMA_FAST_BC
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
    wky_col_ctx_clear_error(ctx);
    wk_u64_map_entry_t entry = wk_u64_map_entry(&map->map, key);
    if (!entry.result) return wky_col_ctx_take_error(ctx);
    *entry.value = val;
    if (out_replaced) *out_replaced = entry.inserted ? 0 : 1;
    return WKY_COL_OK;
}

int32_t wky_kama_u64_map_upsert(WkyKamaU64Map *map, WkyColAllocCtx *ctx,
                                uint64_t key, uint64_t new_val,
                                uint64_t *out_val, int32_t *out_inserted) {
    if (!map || !out_val || !out_inserted) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wky_col_ctx_clear_error(ctx);
    wk_u64_map_entry_t entry = wk_u64_map_entry(&map->map, key);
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

int32_t wky_kama_u64_map_pop(WkyKamaU64Map *map, WkyColAllocCtx *ctx,
                             uint64_t key, uint64_t *out_val) {
    if (!map || !out_val) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(map->ctx, map->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    size_t idx = wk_u64_map_find_idx(&map->map, key);
    if (idx == map->map.capacity) return WKY_COL_ERR_NOT_FOUND;
    *out_val = map->map.slots[idx].val;
    wk_u64_map_erase_idx(&map->map, idx);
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

uint64_t *wky_kama_u64_map_get_ptr(const WkyKamaU64Map *map, uint64_t key) {
    if (!map) return NULL;
    return wk_u64_map_get_mut((wk_u64_map_t *)&map->map, key);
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

int32_t wky_kama_u64_map_iter_next_ptr(const WkyKamaU64Map *map, uint64_t *io_cursor,
                                       uint64_t *out_key, uint64_t **out_val_ptr) {
    if (!map || !io_cursor || !out_key || !out_val_ptr) return WKY_COL_ERR_INVALID_ARG;
    for (size_t i = (size_t)*io_cursor; i < map->map.capacity; ++i) {
        if (map->map.ctrl[i] >= 0) {
            *out_key = map->map.slots[i].key;
            *out_val_ptr = (uint64_t *)&map->map.slots[i].val;
            *io_cursor = (uint64_t)(i + 1);
            return WKY_COL_OK;
        }
    }
    *io_cursor = (uint64_t)map->map.capacity;
    return WKY_COL_ERR_NOT_FOUND;
}
#endif /* !WKY_KAMA_FAST_BC */

/* Direct owned-index entrypoints: avoid cross-TU wrapper hops and redundant
 * allocator-provider checks (KamaIndex exclusively owns its context). */
#ifndef WKY_KAMA_FAST_BC
int32_t wky_std_hash_word_put_slow(WkyCollectionIndex *base, uint64_t key, uint64_t val, int32_t *out_replaced) {
    if (!base || base->kind != WKY_INDEX_WORD) return WKY_COL_ERR_INVALID_ARG;
    KamaIndex *index = (KamaIndex *)base;
    WkyKamaU64Map *m = index->table.words;
    if (!m) return WKY_COL_ERR_INVALID_ARG;
    wky_col_ctx_clear_error(index->ctx);
    wk_u64_map_entry_t entry = wk_u64_map_entry(&m->map, key);
    if (!entry.result) return wky_col_ctx_take_error(index->ctx);
    *entry.value = val;
    if (out_replaced) *out_replaced = entry.inserted ? 0 : 1;
    return WKY_COL_OK;
}

uint64_t *wky_std_hash_word_get_ptr(const WkyCollectionIndex *base, uint64_t key) {
    if (!base || base->kind != WKY_INDEX_WORD) return NULL;
    WkyKamaU64Map *m = ((const KamaIndex *)base)->table.words;
    return m ? wk_u64_map_get_mut(&m->map, key) : NULL;
}

int32_t wky_std_hash_word_put(WkyCollectionIndex *base, uint64_t key, uint64_t val, int32_t *out_replaced) {
    return wky_std_hash_word_put_slow(base, key, val, out_replaced);
}

int32_t wky_std_hash_word_pop(WkyCollectionIndex *base, uint64_t key, uint64_t *out_val) {
    if (!base) return WKY_COL_ERR_NOT_FOUND;
    if (base->kind != WKY_INDEX_WORD || !out_val) return WKY_COL_ERR_INVALID_ARG;
    WkyKamaU64Map *m = ((KamaIndex *)base)->table.words;
    if (!m) return WKY_COL_ERR_INVALID_ARG;
    size_t idx = wk_u64_map_find_idx(&m->map, key);
    if (idx == m->map.capacity) return WKY_COL_ERR_NOT_FOUND;
    *out_val = m->map.slots[idx].val;
    wk_u64_map_erase_idx(&m->map, idx);
    return WKY_COL_OK;
}
#else
/* Embedded bitcode fast path: WkyKamaU64Map never installs custom hash/equal callbacks,
 * so probing omits the dead options.hash / options.equal indirect branches and keeps
 * the IR compact enough to inline cleanly into caller loops. */
extern int32_t wky_std_hash_word_put_slow(WkyCollectionIndex *base, uint64_t key, uint64_t val, int32_t *out_replaced);

static inline size_t wky_u64_find_fast(const wk_u64_map_t *m, uint64_t key) {
    size_t cap = m->capacity;
    if (!cap) return 0;
    uint64_t hash = kama_hash_u64(key ^ m->options.seed);
    size_t mask = cap - 1;
    size_t pos = (size_t)hash & mask;
    size_t stride = 0;
    int8_t h2 = KAMA_H2(hash);
    const int8_t *ctrl = m->ctrl;
    const wk_u64_map_pair_t *slots = m->slots;
    for (;;) {
        KAMA_PREFETCH(slots + pos);
        kama_group_t g = kama_group_load(ctrl + pos);
        uint64_t match = kama_group_match(g, h2);
        while (match) {
            size_t idx = (pos + kama_mask_first(match)) & mask;
            if (slots[idx].key == key) return idx;
            match &= match - 1;
        }
        if (kama_group_match(g, KAMA_CTRL_EMPTY)) return cap;
        pos = kama_probe_next(pos, &stride, mask);
    }
}

uint64_t *wky_std_hash_word_get_ptr(const WkyCollectionIndex *base, uint64_t key) {
    if (!base || base->kind != WKY_INDEX_WORD) return NULL;
    WkyKamaU64Map *m = ((const KamaIndex *)base)->table.words;
    if (!m) return NULL;
    size_t idx = wky_u64_find_fast(&m->map, key);
    return idx < m->map.capacity ? &m->map.slots[idx].val : NULL;
}

int32_t wky_std_hash_word_put(WkyCollectionIndex *base, uint64_t key, uint64_t val, int32_t *out_replaced) {
    if (!base || base->kind != WKY_INDEX_WORD) return WKY_COL_ERR_INVALID_ARG;
    WkyKamaU64Map *wm = ((KamaIndex *)base)->table.words;
    if (!wm) return WKY_COL_ERR_INVALID_ARG;
    wk_u64_map_t *m = &wm->map;
    size_t cap = m->capacity;
    if (!cap) return wky_std_hash_word_put_slow(base, key, val, out_replaced);
    uint64_t hash = kama_hash_u64(key ^ m->options.seed);
    size_t mask = cap - 1;
    size_t pos = (size_t)hash & mask;
    size_t stride = 0;
    size_t first_del = cap;
    int8_t h2 = KAMA_H2(hash);
    int8_t *ctrl = m->ctrl;
    wk_u64_map_pair_t *slots = m->slots;
    for (;;) {
        KAMA_PREFETCH(slots + pos);
        kama_group_t g = kama_group_load(ctrl + pos);
        uint64_t match = kama_group_match(g, h2);
        while (match) {
            size_t idx = (pos + kama_mask_first(match)) & mask;
            if (slots[idx].key == key) {
                slots[idx].val = val;
                if (out_replaced) *out_replaced = 1;
                return WKY_COL_OK;
            }
            match &= match - 1;
        }
        if (first_del == cap) {
            uint64_t del = kama_group_match(g, KAMA_CTRL_DELETED);
            if (del) first_del = (pos + kama_mask_first(del)) & mask;
        }
        uint64_t empty = kama_group_match(g, KAMA_CTRL_EMPTY);
        if (empty) {
            if (m->size >= m->resize_threshold)
                return wky_std_hash_word_put_slow(base, key, val, out_replaced);
            size_t dst = first_del != cap ? first_del : (pos + kama_mask_first(empty)) & mask;
            if (first_del == cap && m->size + m->tombstones >= m->resize_threshold)
                return wky_std_hash_word_put_slow(base, key, val, out_replaced);
            if (first_del != cap) --m->tombstones;
            slots[dst].key = key;
            slots[dst].val = val;
            kama_set_ctrl(ctrl, cap, dst, h2);
            ++m->size;
            if (out_replaced) *out_replaced = 0;
            return WKY_COL_OK;
        }
        pos = kama_probe_next(pos, &stride, mask);
    }
}

int32_t wky_std_hash_word_pop(WkyCollectionIndex *base, uint64_t key, uint64_t *out_val) {
    if (!base) return WKY_COL_ERR_NOT_FOUND;
    if (base->kind != WKY_INDEX_WORD || !out_val) return WKY_COL_ERR_INVALID_ARG;
    WkyKamaU64Map *wm = ((KamaIndex *)base)->table.words;
    if (!wm) return WKY_COL_ERR_INVALID_ARG;
    wk_u64_map_t *m = &wm->map;
    size_t cap = m->capacity;
    size_t idx = wky_u64_find_fast(m, key);
    if (idx == cap) return WKY_COL_ERR_NOT_FOUND;
    *out_val = m->slots[idx].val;
    int8_t tag = kama_can_erase_empty(m->ctrl, cap, idx) ? KAMA_CTRL_EMPTY : KAMA_CTRL_DELETED;
    kama_set_ctrl(m->ctrl, cap, idx, tag);
    --m->size;
    if (tag == KAMA_CTRL_DELETED) ++m->tombstones;
    if (!m->size) {
        memset(m->ctrl, KAMA_CTRL_EMPTY, cap + KAMA_GROUP_WIDTH);
        m->tombstones = 0;
        m->put_streak = 0;
    }
    return WKY_COL_OK;
}
#endif /* WKY_KAMA_FAST_BC */

int32_t wky_std_hash_word_next_ptr(const WkyCollectionIndex *base, uint64_t *io_pos,
                                   uint64_t *out_key, int32_t *out_started, int32_t *out_kind,
                                   uint64_t **out_val_ptr) {
    if (!base) return WKY_COL_ERR_NOT_FOUND;
    if (base->kind != WKY_INDEX_WORD || !io_pos || !out_key || !out_val_ptr)
        return WKY_COL_ERR_INVALID_ARG;
    WkyKamaU64Map *m = ((const KamaIndex *)base)->table.words;
    if (!m) return WKY_COL_ERR_INVALID_ARG;
    for (size_t i = (size_t)*io_pos; i < m->map.capacity; ++i) {
        if (m->map.ctrl[i] >= 0) {
            *out_key = m->map.slots[i].key;
            *out_val_ptr = (uint64_t *)&m->map.slots[i].val;
            *io_pos = (uint64_t)(i + 1);
            if (out_started) *out_started = 1;
            if (out_kind) *out_kind = WKY_INDEX_WORD;
            return WKY_COL_OK;
        }
    }
    *io_pos = (uint64_t)m->map.capacity;
    return WKY_COL_ERR_NOT_FOUND;
}
