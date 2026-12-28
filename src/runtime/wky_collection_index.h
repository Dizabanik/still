/* SPDX-License-Identifier: Apache-2.0 */
#ifndef WKY_COLLECTION_INDEX_H
#define WKY_COLLECTION_INDEX_H

#include "wky_col_alloc.h"

#ifdef __cplusplus
extern "C" {
#endif

enum { WKY_INDEX_WORD, WKY_INDEX_BYTES };

typedef struct {
    uint64_t word;
    const uint8_t *bytes;
    uint64_t len;
} WkyIndexKey;

typedef struct {
    uint64_t position;
    uint64_t word;
    uint64_t len;
    int32_t started;
} WkyIndexCursor;

typedef struct WkyCollectionIndex WkyCollectionIndex;
typedef struct {
    int32_t (*find)(const WkyCollectionIndex *, WkyIndexKey, uint64_t *);
    int32_t (*put)(WkyCollectionIndex *, WkyIndexKey, uint64_t);
    int32_t (*remove)(WkyCollectionIndex *, WkyIndexKey);
    int32_t (*reserve)(WkyCollectionIndex *, uint64_t);
    int32_t (*lower_bound)(const WkyCollectionIndex *, WkyIndexKey, uint64_t *);
    int32_t (*next)(const WkyCollectionIndex *, WkyIndexCursor *, uint8_t *, uint64_t,
                     uint64_t *, uint64_t *);
    void (*destroy)(WkyCollectionIndex *);
    int32_t (*upsert)(WkyCollectionIndex *, WkyIndexKey, uint64_t, uint64_t *, int32_t *);
    int32_t (*pop)(WkyCollectionIndex *, WkyIndexKey, uint64_t *);
    int32_t (*prev)(const WkyCollectionIndex *, WkyIndexCursor *, uint8_t *, uint64_t,
                     uint64_t *, uint64_t *);
} WkyIndexOps;

struct WkyCollectionIndex {
    const WkyIndexOps *ops;
    int32_t kind;
};

int32_t wky_std_hash_index_new(int32_t kind, uint64_t reserve, WkyCollectionIndex **out);
uint64_t *wky_std_hash_word_get_ptr(const WkyCollectionIndex *base, uint64_t key);
int32_t wky_std_hash_word_put(WkyCollectionIndex *base, uint64_t key, uint64_t val, int32_t *out_replaced);
int32_t wky_std_hash_word_pop(WkyCollectionIndex *base, uint64_t key, uint64_t *out_val);
int32_t wky_std_hash_word_next_ptr(const WkyCollectionIndex *base, uint64_t *io_pos,
                                   uint64_t *out_key, int32_t *out_started, int32_t *out_kind,
                                   uint64_t **out_val_ptr);
int32_t wky_std_ordered_index_new(int32_t kind, WkyCollectionIndex **out);
int32_t wky_std_index_find(const WkyCollectionIndex *, int32_t, uint64_t,
                           const uint8_t *, uint64_t, uint64_t *);
int32_t wky_std_index_put(WkyCollectionIndex *, int32_t, uint64_t,
                          const uint8_t *, uint64_t, uint64_t);
int32_t wky_std_index_upsert(WkyCollectionIndex *, int32_t, uint64_t,
                             const uint8_t *, uint64_t, uint64_t,
                             uint64_t *, int32_t *);
int32_t wky_std_index_remove(WkyCollectionIndex *, int32_t, uint64_t, const uint8_t *, uint64_t);
int32_t wky_std_index_pop(WkyCollectionIndex *, int32_t, uint64_t,
                          const uint8_t *, uint64_t, uint64_t *);
int32_t wky_std_index_reserve(WkyCollectionIndex *, uint64_t);
int32_t wky_std_index_lower_bound(const WkyCollectionIndex *, int32_t, uint64_t,
                                  const uint8_t *, uint64_t, uint64_t *);
int32_t wky_std_index_next(const WkyCollectionIndex *, uint64_t *, uint64_t *, uint64_t *,
                          int32_t *, int32_t *, uint8_t *, uint64_t, uint64_t *, uint64_t *);
int32_t wky_std_index_prev(const WkyCollectionIndex *, uint64_t *, uint64_t *, uint64_t *,
                          int32_t *, int32_t *, uint8_t *, uint64_t, uint64_t *, uint64_t *);
void wky_std_index_destroy(WkyCollectionIndex *);
int32_t wky_std_index_kind(const WkyCollectionIndex *);
uint64_t wky_std_float_key(double);

#ifdef __cplusplus
}
#endif
#endif
