/* SPDX-License-Identifier: Apache-2.0 */
#include "wky_collection_index.h"
#include <string.h>

uint64_t wky_std_float_key(double key) {
    uint64_t bits;
    memcpy(&bits, &key, sizeof(bits));
    uint64_t sign = UINT64_C(0x8000000000000000);
    uint64_t magnitude = bits & ~sign;
    if (magnitude > UINT64_C(0x7ff0000000000000)) return UINT64_MAX;
    if (!magnitude) return sign;
    return bits & sign ? ~bits : bits ^ sign;
}

static int valid_key(const WkyCollectionIndex *index, int32_t kind,
                     const uint8_t *bytes, uint64_t len) {
    return index && index->kind == kind &&
           (kind == WKY_INDEX_WORD || (len <= UINT32_MAX && (bytes || !len)));
}

int32_t wky_std_index_find(const WkyCollectionIndex *index, int32_t kind, uint64_t word,
                          const uint8_t *bytes, uint64_t len, uint64_t *slot) {
    if (!index) return WKY_COL_ERR_NOT_FOUND;
    if (!valid_key(index, kind, bytes, len) || !slot) return WKY_COL_ERR_INVALID_ARG;
    return index->ops->find(index, (WkyIndexKey){word, bytes, len}, slot);
}

int32_t wky_std_index_put(WkyCollectionIndex *index, int32_t kind, uint64_t word,
                         const uint8_t *bytes, uint64_t len, uint64_t slot) {
    if (!valid_key(index, kind, bytes, len)) return WKY_COL_ERR_INVALID_ARG;
    return index->ops->put(index, (WkyIndexKey){word, bytes, len}, slot);
}

int32_t wky_std_index_upsert(WkyCollectionIndex *index, int32_t kind, uint64_t word,
                             const uint8_t *bytes, uint64_t len, uint64_t new_slot,
                             uint64_t *out_slot, int32_t *out_inserted) {
    if (!valid_key(index, kind, bytes, len) || !out_slot || !out_inserted)
        return WKY_COL_ERR_INVALID_ARG;
    WkyIndexKey key = {word, bytes, len};
    if (index->ops->upsert) return index->ops->upsert(index, key, new_slot, out_slot, out_inserted);
    int32_t st = index->ops->find(index, key, out_slot);
    if (st == WKY_COL_OK) { *out_inserted = 0; return WKY_COL_OK; }
    st = index->ops->put(index, key, new_slot);
    if (st != WKY_COL_OK) return st;
    *out_slot = new_slot;
    *out_inserted = 1;
    return WKY_COL_OK;
}

int32_t wky_std_index_remove(WkyCollectionIndex *index, int32_t kind, uint64_t word,
                            const uint8_t *bytes, uint64_t len) {
    if (!index) return WKY_COL_ERR_NOT_FOUND;
    if (!valid_key(index, kind, bytes, len)) return WKY_COL_ERR_INVALID_ARG;
    return index->ops->remove(index, (WkyIndexKey){word, bytes, len});
}

int32_t wky_std_index_pop(WkyCollectionIndex *index, int32_t kind, uint64_t word,
                          const uint8_t *bytes, uint64_t len, uint64_t *out_slot) {
    if (!index) return WKY_COL_ERR_NOT_FOUND;
    if (!valid_key(index, kind, bytes, len) || !out_slot) return WKY_COL_ERR_INVALID_ARG;
    WkyIndexKey key = {word, bytes, len};
    if (index->ops->pop) return index->ops->pop(index, key, out_slot);
    int32_t st = index->ops->find(index, key, out_slot);
    if (st != WKY_COL_OK) return st;
    return index->ops->remove(index, key);
}

int32_t wky_std_index_reserve(WkyCollectionIndex *index, uint64_t count) {
    return index && index->ops->reserve ? index->ops->reserve(index, count) : WKY_COL_OK;
}

int32_t wky_std_index_lower_bound(const WkyCollectionIndex *index, int32_t kind, uint64_t word,
                                 const uint8_t *bytes, uint64_t len, uint64_t *slot) {
    if (!index) return WKY_COL_ERR_NOT_FOUND;
    if (!valid_key(index, kind, bytes, len) || !slot || !index->ops->lower_bound)
        return WKY_COL_ERR_INVALID_ARG;
    return index->ops->lower_bound(index, (WkyIndexKey){word, bytes, len}, slot);
}

void wky_std_index_destroy(WkyCollectionIndex *index) {
    if (index) index->ops->destroy(index);
}

int32_t wky_std_index_kind(const WkyCollectionIndex *index) {
    return index ? index->kind : -1;
}

int32_t wky_std_index_next(const WkyCollectionIndex *index, uint64_t *position,
                          uint64_t *word, uint64_t *len, int32_t *started,
                          int32_t *kind, uint8_t *bytes, uint64_t capacity,
                          uint64_t *needed, uint64_t *slot) {
    if (!index) return WKY_COL_ERR_NOT_FOUND;
    if (!position || !word || !len || !started || !kind ||
        (!bytes && capacity) || !needed || !slot)
        return WKY_COL_ERR_INVALID_ARG;
    WkyIndexCursor cursor = {*position, *word, *len, *started};
    *needed = 0;
    int32_t status = index->ops->next(index, &cursor, bytes, capacity, needed, slot);
    if (status == WKY_COL_OK) {
        *position = cursor.position;
        *word = cursor.word;
        *len = cursor.len;
        *started = cursor.started;
        *kind = index->kind;
    } else if (status == WKY_COL_ERR_NOT_FOUND) {
        *position = cursor.position;
        *started = cursor.started;
    }
    return status;
}

int32_t wky_std_index_prev(const WkyCollectionIndex *index, uint64_t *position,
                          uint64_t *word, uint64_t *len, int32_t *started,
                          int32_t *kind, uint8_t *bytes, uint64_t capacity,
                          uint64_t *needed, uint64_t *slot) {
    if (!index) return WKY_COL_ERR_NOT_FOUND;
    if (!position || !word || !len || !started || !kind ||
        (!bytes && capacity) || !needed || !slot || !index->ops->prev)
        return WKY_COL_ERR_INVALID_ARG;
    WkyIndexCursor cursor = {*position, *word, *len, *started};
    *needed = 0;
    int32_t status = index->ops->prev(index, &cursor, bytes, capacity, needed, slot);
    if (status == WKY_COL_OK) {
        *position = cursor.position;
        *word = cursor.word;
        *len = cursor.len;
        *started = cursor.started;
        *kind = index->kind;
    } else if (status == WKY_COL_ERR_NOT_FOUND) {
        *position = cursor.position;
        *started = cursor.started;
    }
    return status;
}
