/* SPDX-License-Identifier: Apache-2.0 */
#include "wky_kama_index_internal.h"

static int32_t find_slot(const WkyCollectionIndex *base, WkyIndexKey key, uint64_t *slot) {
    const KamaIndex *index = (const KamaIndex *)base;
    if (base->kind == WKY_INDEX_WORD)
        return wky_kama_u64_map_get(index->table.words, key.word, slot);
    return wky_kama_bytes_map_get(index->table.bytes, key.bytes, key.len, slot);
}

static int32_t put_slot(WkyCollectionIndex *base, WkyIndexKey key, uint64_t slot) {
    KamaIndex *index = (KamaIndex *)base;
    if (base->kind == WKY_INDEX_WORD)
        return wky_kama_u64_map_put(index->table.words, index->ctx, key.word, slot, NULL);
    return wky_kama_bytes_map_put(index->table.bytes, index->ctx, key.bytes, key.len, slot, NULL);
}

static int32_t remove_key(WkyCollectionIndex *base, WkyIndexKey key) {
    KamaIndex *index = (KamaIndex *)base;
    if (base->kind == WKY_INDEX_WORD)
        return wky_kama_u64_map_delete(index->table.words, index->ctx, key.word);
    return wky_kama_bytes_map_delete(index->table.bytes, index->ctx, key.bytes, key.len);
}

static int32_t reserve_index(WkyCollectionIndex *base, uint64_t count) {
    KamaIndex *index = (KamaIndex *)base;
    if (base->kind == WKY_INDEX_WORD)
        return wky_kama_u64_map_reserve(index->table.words, index->ctx, count);
    return wky_kama_bytes_map_reserve(index->table.bytes, index->ctx, count);
}

static int32_t next_slot(const WkyCollectionIndex *base, WkyIndexCursor *cursor,
                         uint8_t *bytes, uint64_t capacity, uint64_t *needed, uint64_t *slot) {
    const KamaIndex *index = (const KamaIndex *)base;
    if (base->kind == WKY_INDEX_WORD)
        return wky_kama_u64_map_iter_next(index->table.words, &cursor->position, &cursor->word, slot);
    int32_t status = wky_kama_bytes_map_iter_next(index->table.bytes, &cursor->position,
                                                  bytes, capacity, needed, slot);
    if (status == WKY_COL_OK) cursor->len = *needed;
    return status;
}

static void destroy_index(WkyCollectionIndex *base) {
    KamaIndex *index = (KamaIndex *)base;
    WkyColAllocCtx *ctx = index->ctx;
    if (base->kind == WKY_INDEX_WORD) wky_kama_u64_map_destroy(index->table.words, ctx);
    else wky_kama_bytes_map_destroy(index->table.bytes, ctx);
    wky_col_ctx_free(ctx, index, sizeof(*index), _Alignof(KamaIndex));
    wky_col_ctx_destroy(ctx);
}

static int32_t upsert_slot(WkyCollectionIndex *base, WkyIndexKey key, uint64_t new_slot,
                           uint64_t *out_slot, int32_t *out_inserted) {
    KamaIndex *index = (KamaIndex *)base;
    if (base->kind == WKY_INDEX_WORD)
        return wky_kama_u64_map_upsert(index->table.words, index->ctx, key.word, new_slot, out_slot, out_inserted);
    return wky_kama_bytes_map_upsert(index->table.bytes, index->ctx, key.bytes, key.len, new_slot, out_slot, out_inserted);
}

static int32_t pop_key(WkyCollectionIndex *base, WkyIndexKey key, uint64_t *out_slot) {
    KamaIndex *index = (KamaIndex *)base;
    if (base->kind == WKY_INDEX_WORD)
        return wky_kama_u64_map_pop(index->table.words, index->ctx, key.word, out_slot);
    return wky_kama_bytes_map_pop(index->table.bytes, index->ctx, key.bytes, key.len, out_slot);
}

static const WkyIndexOps ops = {
    find_slot, put_slot, remove_key, reserve_index, NULL, next_slot, destroy_index,
    upsert_slot, pop_key, NULL
};

int32_t wky_std_hash_index_new(int32_t kind, uint64_t reserve, WkyCollectionIndex **out) {
    if (!out || (kind != WKY_INDEX_WORD && kind != WKY_INDEX_BYTES))
        return WKY_COL_ERR_INVALID_ARG;
    *out = NULL;
    WkyColAllocCtx *ctx = wky_col_ctx_create(0, 0, 0);
    if (!ctx) return WKY_COL_ERR_OOM;
    KamaIndex *index = wky_col_ctx_alloc(ctx, sizeof(*index), _Alignof(KamaIndex));
    if (!index) {
        int32_t error = wky_col_ctx_take_error(ctx);
        wky_col_ctx_destroy(ctx);
        return error;
    }
    index->base = (WkyCollectionIndex){&ops, kind};
    index->ctx = ctx;
    int32_t status = kind == WKY_INDEX_WORD
        ? wky_kama_u64_map_create(ctx, reserve, 0, &index->table.words)
        : wky_kama_bytes_map_create(ctx, reserve, 0, &index->table.bytes);
    if (status != WKY_COL_OK) {
        wky_col_ctx_free(ctx, index, sizeof(*index), _Alignof(KamaIndex));
        wky_col_ctx_destroy(ctx);
        return status;
    }
    *out = &index->base;
    return WKY_COL_OK;
}
