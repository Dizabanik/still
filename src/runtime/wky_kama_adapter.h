/* SPDX-License-Identifier: Apache-2.0 */
/* Narrow C11 adapter for Kama hash maps and hash sets.
 * Compiled strictly with the C compiler as independent per-container archive members
 * so programs link only the containers they actually use. */
#ifndef WKY_KAMA_ADAPTER_H
#define WKY_KAMA_ADAPTER_H

#include "wky_col_alloc.h"

#ifdef __cplusplus
extern "C" {
#endif

#define WKY_KAMA_ADAPTER_ABI_VERSION 2u
#define WKY_KAMA_PINNED_COMMIT "e838e2a4a1b0ea20f98007fbae4b1a2e723ae97d"

typedef struct WkyKamaU64Map WkyKamaU64Map;
typedef struct WkyKamaU64Set WkyKamaU64Set;
typedef struct WkyKamaBytesMap WkyKamaBytesMap;
typedef struct WkyKamaBytesSet WkyKamaBytesSet;
typedef struct WkyKamaF64Map WkyKamaF64Map;
typedef struct WkyKamaOwnedU64Map WkyKamaOwnedU64Map;

typedef void (*WkyKamaDropFn)(void *drop_ctx, uint64_t handle);
typedef void (*WkyKamaVisitFn)(void *visit_ctx, uint64_t handle);

/* --- u64 -> u64 Map (wky_kama_u64_map.o) --- */
uint64_t wky_kama_u64_map_estimate_bytes(uint64_t entries);
int32_t wky_kama_u64_map_create(WkyColAllocCtx *ctx, uint64_t initial_entries,
                                uint64_t seed, WkyKamaU64Map **out_map);
int32_t wky_kama_u64_map_destroy(WkyKamaU64Map *map, WkyColAllocCtx *ctx);
uint64_t wky_kama_u64_map_count(const WkyKamaU64Map *map);
uint64_t wky_kama_u64_map_capacity(const WkyKamaU64Map *map);
uint64_t wky_kama_u64_map_allocated_bytes(const WkyKamaU64Map *map);
int32_t wky_kama_u64_map_reserve(WkyKamaU64Map *map, WkyColAllocCtx *ctx, uint64_t entries);
int32_t wky_kama_u64_map_compact(WkyKamaU64Map *map, WkyColAllocCtx *ctx);
int32_t wky_kama_u64_map_shrink_to_fit(WkyKamaU64Map *map, WkyColAllocCtx *ctx);
int32_t wky_kama_u64_map_clear(WkyKamaU64Map *map, WkyColAllocCtx *ctx);
int32_t wky_kama_u64_map_put(WkyKamaU64Map *map, WkyColAllocCtx *ctx,
                             uint64_t key, uint64_t val, int32_t *out_replaced);
int32_t wky_kama_u64_map_upsert(WkyKamaU64Map *map, WkyColAllocCtx *ctx,
                                uint64_t key, uint64_t new_val,
                                uint64_t *out_val, int32_t *out_inserted);
int32_t wky_kama_u64_map_pop(WkyKamaU64Map *map, WkyColAllocCtx *ctx,
                             uint64_t key, uint64_t *out_val);
int32_t wky_kama_u64_map_entry_ptr(WkyKamaU64Map *map, WkyColAllocCtx *ctx,
                                   uint64_t key, uint64_t default_val,
                                   uint64_t **out_val_ptr, int32_t *out_inserted);
uint64_t *wky_kama_u64_map_entry_mut(WkyKamaU64Map *map, uint64_t key, uint64_t default_val);
int32_t wky_kama_u64_map_get(const WkyKamaU64Map *map, uint64_t key, uint64_t *out_val);
uint64_t *wky_kama_u64_map_get_ptr(const WkyKamaU64Map *map, uint64_t key);
int32_t wky_kama_u64_map_contains(const WkyKamaU64Map *map, uint64_t key);
int32_t wky_kama_u64_map_delete(WkyKamaU64Map *map, WkyColAllocCtx *ctx, uint64_t key);
int32_t wky_kama_u64_map_iter_next(const WkyKamaU64Map *map, uint64_t *io_cursor,
                                   uint64_t *out_key, uint64_t *out_val);
int32_t wky_kama_u64_map_iter_next_ptr(const WkyKamaU64Map *map, uint64_t *io_cursor,
                                       uint64_t *out_key, uint64_t **out_val_ptr);

/* --- u64 Set (wky_kama_u64_set.o) --- */
uint64_t wky_kama_u64_set_estimate_bytes(uint64_t entries);
int32_t wky_kama_u64_set_create(WkyColAllocCtx *ctx, uint64_t initial_entries,
                                uint64_t seed, WkyKamaU64Set **out_set);
int32_t wky_kama_u64_set_destroy(WkyKamaU64Set *set, WkyColAllocCtx *ctx);
uint64_t wky_kama_u64_set_count(const WkyKamaU64Set *set);
uint64_t wky_kama_u64_set_capacity(const WkyKamaU64Set *set);
uint64_t wky_kama_u64_set_allocated_bytes(const WkyKamaU64Set *set);
int32_t wky_kama_u64_set_reserve(WkyKamaU64Set *set, WkyColAllocCtx *ctx, uint64_t entries);
int32_t wky_kama_u64_set_compact(WkyKamaU64Set *set, WkyColAllocCtx *ctx);
int32_t wky_kama_u64_set_shrink_to_fit(WkyKamaU64Set *set, WkyColAllocCtx *ctx);
int32_t wky_kama_u64_set_clear(WkyKamaU64Set *set, WkyColAllocCtx *ctx);
int32_t wky_kama_u64_set_insert(WkyKamaU64Set *set, WkyColAllocCtx *ctx,
                                uint64_t key, int32_t *out_inserted);
int32_t wky_kama_u64_set_contains(const WkyKamaU64Set *set, uint64_t key);
int32_t wky_kama_u64_set_delete(WkyKamaU64Set *set, WkyColAllocCtx *ctx, uint64_t key);
int32_t wky_kama_u64_set_iter_next(const WkyKamaU64Set *set, uint64_t *io_cursor,
                                   uint64_t *out_key);

/* --- Binary/UTF-8 Bytes -> u64 Map (wky_kama_bytes_map.o) --- */
uint64_t wky_kama_bytes_map_estimate_bytes(uint64_t entries, uint64_t extra_long_key_bytes);
int32_t wky_kama_bytes_map_create(WkyColAllocCtx *ctx, uint64_t initial_entries,
                                  uint64_t seed, WkyKamaBytesMap **out_map);
int32_t wky_kama_bytes_map_create_siphash(WkyColAllocCtx *ctx, uint64_t initial_entries,
                                          uint64_t seed, uint64_t k0, uint64_t k1,
                                          WkyKamaBytesMap **out_map);
int32_t wky_kama_bytes_map_destroy(WkyKamaBytesMap *map, WkyColAllocCtx *ctx);
uint64_t wky_kama_bytes_map_count(const WkyKamaBytesMap *map);
uint64_t wky_kama_bytes_map_capacity(const WkyKamaBytesMap *map);
uint64_t wky_kama_bytes_map_allocated_bytes(const WkyKamaBytesMap *map);
int32_t wky_kama_bytes_map_reserve(WkyKamaBytesMap *map, WkyColAllocCtx *ctx, uint64_t entries);
int32_t wky_kama_bytes_map_compact(WkyKamaBytesMap *map, WkyColAllocCtx *ctx);
int32_t wky_kama_bytes_map_shrink_to_fit(WkyKamaBytesMap *map, WkyColAllocCtx *ctx);
int32_t wky_kama_bytes_map_clear(WkyKamaBytesMap *map, WkyColAllocCtx *ctx);
int32_t wky_kama_bytes_map_put(WkyKamaBytesMap *map, WkyColAllocCtx *ctx,
                               const uint8_t *key, uint64_t key_len, uint64_t val,
                               int32_t *out_replaced);
int32_t wky_kama_bytes_map_upsert(WkyKamaBytesMap *map, WkyColAllocCtx *ctx,
                                  const uint8_t *key, uint64_t key_len, uint64_t new_val,
                                  uint64_t *out_val, int32_t *out_inserted);
int32_t wky_kama_bytes_map_pop(WkyKamaBytesMap *map, WkyColAllocCtx *ctx,
                               const uint8_t *key, uint64_t key_len, uint64_t *out_val);
int32_t wky_kama_bytes_map_entry_ptr(WkyKamaBytesMap *map, WkyColAllocCtx *ctx,
                                     const uint8_t *key, uint64_t key_len, uint64_t default_val,
                                     uint64_t **out_val_ptr, int32_t *out_inserted);
uint64_t *wky_kama_bytes_map_entry_mut(WkyKamaBytesMap *map, const uint8_t *key,
                                       uint64_t key_len, uint64_t default_val);
int32_t wky_kama_bytes_map_entry_addr(WkyKamaBytesMap *map, const uint8_t *key,
                                      uint64_t key_len, uint64_t default_val,
                                      uint64_t *out_addr);
int32_t wky_kama_bytes_map_get(const WkyKamaBytesMap *map,
                               const uint8_t *key, uint64_t key_len, uint64_t *out_val);
int32_t wky_kama_bytes_map_contains(const WkyKamaBytesMap *map,
                                    const uint8_t *key, uint64_t key_len);
int32_t wky_kama_bytes_map_delete(WkyKamaBytesMap *map, WkyColAllocCtx *ctx,
                                  const uint8_t *key, uint64_t key_len);
int32_t wky_kama_bytes_map_iter_next(const WkyKamaBytesMap *map, uint64_t *io_cursor,
                                     uint8_t *out_key_buf, uint64_t key_buf_cap,
                                     uint64_t *out_key_len, uint64_t *out_val);

/* --- Binary/UTF-8 Bytes Set (wky_kama_bytes_set.o) --- */
int32_t wky_kama_bytes_set_create(WkyColAllocCtx *ctx, uint64_t initial_entries,
                                  uint64_t seed, WkyKamaBytesSet **out_set);
int32_t wky_kama_bytes_set_destroy(WkyKamaBytesSet *set, WkyColAllocCtx *ctx);
uint64_t wky_kama_bytes_set_count(const WkyKamaBytesSet *set);
uint64_t wky_kama_bytes_set_capacity(const WkyKamaBytesSet *set);
uint64_t wky_kama_bytes_set_allocated_bytes(const WkyKamaBytesSet *set);
int32_t wky_kama_bytes_set_reserve(WkyKamaBytesSet *set, WkyColAllocCtx *ctx, uint64_t entries);
int32_t wky_kama_bytes_set_clear(WkyKamaBytesSet *set, WkyColAllocCtx *ctx);
int32_t wky_kama_bytes_set_insert(WkyKamaBytesSet *set, WkyColAllocCtx *ctx,
                                  const uint8_t *key, uint64_t key_len, int32_t *out_inserted);
int32_t wky_kama_bytes_set_contains(const WkyKamaBytesSet *set,
                                    const uint8_t *key, uint64_t key_len);
int32_t wky_kama_bytes_set_delete(WkyKamaBytesSet *set, WkyColAllocCtx *ctx,
                                  const uint8_t *key, uint64_t key_len);

/* --- Canonical IEEE-754 f64 -> u64 Map (wky_kama_f64_map.o) --- */
int32_t wky_kama_f64_map_create(WkyColAllocCtx *ctx, uint64_t initial_entries,
                                uint64_t seed, WkyKamaF64Map **out_map);
int32_t wky_kama_f64_map_destroy(WkyKamaF64Map *map, WkyColAllocCtx *ctx);
uint64_t wky_kama_f64_map_count(const WkyKamaF64Map *map);
int32_t wky_kama_f64_map_put(WkyKamaF64Map *map, WkyColAllocCtx *ctx,
                             double key, uint64_t val, int32_t *out_replaced);
int32_t wky_kama_f64_map_get(const WkyKamaF64Map *map, double key, uint64_t *out_val);
int32_t wky_kama_f64_map_delete(WkyKamaF64Map *map, WkyColAllocCtx *ctx, double key);

/* --- Owned-Value u64 Map (wky_kama_owned_map.o) --- */
int32_t wky_kama_owned_map_create(WkyColAllocCtx *ctx, uint64_t initial_entries,
                                  uint64_t seed, WkyKamaDropFn drop_fn, void *drop_ctx,
                                  WkyKamaOwnedU64Map **out_map);
int32_t wky_kama_owned_map_destroy(WkyKamaOwnedU64Map *map, WkyColAllocCtx *ctx);
uint64_t wky_kama_owned_map_count(const WkyKamaOwnedU64Map *map);
uint64_t wky_kama_owned_map_dropped_count(const WkyKamaOwnedU64Map *map);
int32_t wky_kama_owned_map_reserve(WkyKamaOwnedU64Map *map, WkyColAllocCtx *ctx, uint64_t entries);
int32_t wky_kama_owned_map_put(WkyKamaOwnedU64Map *map, WkyColAllocCtx *ctx,
                               uint64_t key, uint64_t handle, int32_t *out_replaced);
int32_t wky_kama_owned_map_put_replace_take(WkyKamaOwnedU64Map *map, WkyColAllocCtx *ctx,
                                            uint64_t key, uint64_t handle,
                                            int32_t *out_had_old, uint64_t *out_old);
int32_t wky_kama_owned_map_contains(const WkyKamaOwnedU64Map *map, uint64_t key);
int32_t wky_kama_owned_map_visit(WkyKamaOwnedU64Map *map, uint64_t key,
                                 WkyKamaVisitFn fn, void *visit_ctx);
int32_t wky_kama_owned_map_take_remove(WkyKamaOwnedU64Map *map, WkyColAllocCtx *ctx,
                                       uint64_t key, uint64_t *out_handle);
int32_t wky_kama_owned_map_delete(WkyKamaOwnedU64Map *map, WkyColAllocCtx *ctx, uint64_t key);
int32_t wky_kama_owned_map_clear(WkyKamaOwnedU64Map *map, WkyColAllocCtx *ctx);

#ifdef __cplusplus
}
#endif

#endif /* WKY_KAMA_ADAPTER_H */
