/* SPDX-License-Identifier: Apache-2.0 */
#ifndef WKY_KAMA_INDEX_INTERNAL_H
#define WKY_KAMA_INDEX_INTERNAL_H

#include "wky_collection_index.h"
#include "wky_kama_adapter.h"

typedef struct {
    WkyCollectionIndex base;
    WkyColAllocCtx *ctx;
    union {
        WkyKamaU64Map *words;
        WkyKamaBytesMap *bytes;
    } table;
} KamaIndex;

#endif /* WKY_KAMA_INDEX_INTERNAL_H */
