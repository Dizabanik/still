/* SPDX-License-Identifier: Apache-2.0 */
/* Narrow C ABI for Abseil C++17 adapters (btree_map, btree_set, InlinedVector).
 * Each container lives in its own archive member inside libwky_absl.a so programs
 * link only the containers they reference. Zero C++ types or exceptions cross this ABI. */
#ifndef WKY_ABSL_ADAPTER_H
#define WKY_ABSL_ADAPTER_H

#include "wky_col_alloc.h"

#ifdef __cplusplus
extern "C" {
#endif

#define WKY_ABSL_ADAPTER_ABI_VERSION 1u
#define WKY_ABSL_PINNED_COMMIT "c8713eceb8a95713b52c067c735ef4dd8cdba460"

typedef struct WkyAbslBtreeMap WkyAbslBtreeMap;
typedef struct WkyAbslBtreeSet WkyAbslBtreeSet;
typedef struct WkyAbslSmallVec WkyAbslSmallVec;

/* --- Ordered Map (u64 -> u64) backed by absl::btree_map (wky_absl_btree_map.o) --- */
int32_t wky_absl_btree_map_create(WkyColAllocCtx *ctx, WkyAbslBtreeMap **out_map);
int32_t wky_absl_btree_map_destroy(WkyAbslBtreeMap *map, WkyColAllocCtx *ctx);
uint64_t wky_absl_btree_map_count(const WkyAbslBtreeMap *map);
int32_t wky_absl_btree_map_clear(WkyAbslBtreeMap *map, WkyColAllocCtx *ctx);
int32_t wky_absl_btree_map_put(WkyAbslBtreeMap *map, WkyColAllocCtx *ctx,
                               uint64_t key, uint64_t val, int32_t *out_replaced);
int32_t wky_absl_btree_map_entry_ptr(WkyAbslBtreeMap *map, WkyColAllocCtx *ctx,
                                     uint64_t key, uint64_t default_val,
                                     uint64_t **out_val_ptr, int32_t *out_inserted);
uint64_t *wky_absl_btree_map_entry_mut(WkyAbslBtreeMap *map, uint64_t key, uint64_t default_val);
int32_t wky_absl_btree_map_get(const WkyAbslBtreeMap *map, uint64_t key, uint64_t *out_val);
int32_t wky_absl_btree_map_contains(const WkyAbslBtreeMap *map, uint64_t key);
int32_t wky_absl_btree_map_delete(WkyAbslBtreeMap *map, WkyColAllocCtx *ctx, uint64_t key);
int32_t wky_absl_btree_map_lower_bound(const WkyAbslBtreeMap *map, uint64_t min_key,
                                       uint64_t *out_key, uint64_t *out_val);
int32_t wky_absl_btree_map_iter_next(const WkyAbslBtreeMap *map, int32_t *io_started,
                                     uint64_t *io_last_key, uint64_t *out_key, uint64_t *out_val);
int32_t wky_absl_btree_map_cursor_next(const WkyAbslBtreeMap *map, uint64_t *io_pos,
                                       int32_t *io_started, uint64_t *io_key,
                                       uint64_t *out_key, uint64_t *out_val);
int32_t wky_absl_btree_map_cursor_prev(const WkyAbslBtreeMap *map, uint64_t *io_pos,
                                       int32_t *io_started, uint64_t *io_key,
                                       uint64_t *out_key, uint64_t *out_val);

/* --- Ordered Set (u64) backed by absl::btree_set (wky_absl_btree_set.o) --- */
int32_t wky_absl_btree_set_create(WkyColAllocCtx *ctx, WkyAbslBtreeSet **out_set);
int32_t wky_absl_btree_set_destroy(WkyAbslBtreeSet *st, WkyColAllocCtx *ctx);
uint64_t wky_absl_btree_set_count(const WkyAbslBtreeSet *st);
int32_t wky_absl_btree_set_clear(WkyAbslBtreeSet *st, WkyColAllocCtx *ctx);
int32_t wky_absl_btree_set_insert(WkyAbslBtreeSet *st, WkyColAllocCtx *ctx,
                                  uint64_t key, int32_t *out_inserted);
int32_t wky_absl_btree_set_contains(const WkyAbslBtreeSet *st, uint64_t key);
int32_t wky_absl_btree_set_delete(WkyAbslBtreeSet *st, WkyColAllocCtx *ctx, uint64_t key);
int32_t wky_absl_btree_set_iter_next(const WkyAbslBtreeSet *st, int32_t *io_started,
                                     uint64_t *io_last_key, uint64_t *out_key);
int32_t wky_absl_btree_set_cursor_next(const WkyAbslBtreeSet *st, uint64_t *io_pos,
                                       int32_t *io_started, uint64_t *io_key, uint64_t *out_key);
int32_t wky_absl_btree_set_cursor_prev(const WkyAbslBtreeSet *st, uint64_t *io_pos,
                                       int32_t *io_started, uint64_t *io_key, uint64_t *out_key);

/* --- SmallVec (inline 8 x 16B slots + spill) backed by absl::InlinedVector (wky_absl_inlined_vec.o) --- */
int32_t wky_absl_small_vec_create(WkyColAllocCtx *ctx, uint64_t elem_size,
                                  WkyAbslSmallVec **out_vec);
int32_t wky_absl_small_vec_destroy(WkyAbslSmallVec *vec, WkyColAllocCtx *ctx);
uint64_t wky_absl_small_vec_len(const WkyAbslSmallVec *vec);
uint64_t wky_absl_small_vec_cap(const WkyAbslSmallVec *vec);
int32_t wky_absl_small_vec_is_spilled(const WkyAbslSmallVec *vec);
int32_t wky_absl_small_vec_reserve(WkyAbslSmallVec *vec, WkyColAllocCtx *ctx, uint64_t total_elems);
int32_t wky_absl_small_vec_push(WkyAbslSmallVec *vec, WkyColAllocCtx *ctx, const void *elem);
int32_t wky_absl_small_vec_get(const WkyAbslSmallVec *vec, uint64_t idx, void *out_elem);
int32_t wky_absl_small_vec_set(WkyAbslSmallVec *vec, uint64_t idx, const void *elem);
int32_t wky_absl_small_vec_pop(WkyAbslSmallVec *vec, void *out_elem);
void wky_absl_small_vec_clear(WkyAbslSmallVec *vec);

#ifdef __cplusplus
}
#endif

#endif /* WKY_ABSL_ADAPTER_H */
