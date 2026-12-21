#ifndef WKY_CONCURRENCY_H
#define WKY_CONCURRENCY_H

#include "wky_floor.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>

/* --- 1. Immutable AtomicShared<T> (thread-safe RC, zero interior mutability) --- */
typedef void (*WkyArcDropFn)(void *payload);

typedef struct WkyAtomicArc {
    _Atomic uint64_t refcount;
    size_t payload_size;
    WkyArcDropFn drop_fn;
    _Alignas(16) uint8_t payload[];
} WkyAtomicArc;

WkyAtomicArc *wky_arc_new(const void *init_data, size_t payload_size,
                          WkyArcDropFn drop_fn, WkyFault *fault_out);
WkyAtomicArc *wky_arc_clone(WkyAtomicArc *arc);
const void *wky_arc_get(const WkyAtomicArc *arc);
uint64_t wky_arc_strong_count(const WkyAtomicArc *arc);
void wky_arc_release(WkyAtomicArc *arc);

/* --- 2. Bounded OS-Thread MPMC Channel (moves origin == empty values) --- */
typedef struct WkyChan {
    _Alignas(64) pthread_mutex_t mu;
    pthread_cond_t not_empty;
    pthread_cond_t not_full;
    uint8_t *ring;
    size_t elem_size;
    size_t capacity;
    size_t head;
    size_t tail;
    size_t count;
    int closed;
} WkyChan;

typedef enum {
    WKY_CHAN_OK     = 0,
    WKY_CHAN_CLOSED = 1,
    WKY_CHAN_FULL   = 2,
    WKY_CHAN_EMPTY  = 3
} WkyChanStatus;

WkyChan *wky_chan_create(size_t capacity, size_t elem_size, WkyFault *fault_out);
WkyChanStatus wky_chan_send(WkyChan *ch, const void *elem);
WkyChanStatus wky_chan_try_send(WkyChan *ch, const void *elem);
WkyChanStatus wky_chan_recv(WkyChan *ch, void *out_elem);
WkyChanStatus wky_chan_try_recv(WkyChan *ch, void *out_elem);
void wky_chan_close(WkyChan *ch);
void wky_chan_destroy(WkyChan *ch);

/* --- 3. Cache-Line-Isolated (@align(64)) Sharded Mutex Table + Lock-Level Audit --- */
typedef struct WkyShardSlot {
    _Alignas(64) pthread_mutex_t mu;
    uint64_t value;
    uint64_t hits;
} WkyShardSlot;

typedef struct WkyShardTable {
    WkyShardSlot *slots;
    size_t shard_count;
    uint32_t lock_level;
} WkyShardTable;

WkyShardTable *wky_shard_table_create(size_t shard_count, uint32_t lock_level, WkyFault *fault_out);
/* Returns 1 on success, 0 if runtime lock-level inversion/re-entry was attempted. */
int wky_shard_lock(WkyShardTable *tbl, size_t shard_idx);
int wky_shard_unlock(WkyShardTable *tbl, size_t shard_idx);
uint64_t wky_shard_add(WkyShardTable *tbl, size_t shard_idx, uint64_t delta, int *ok_out);
uint64_t wky_shard_total_sum(WkyShardTable *tbl);
void wky_shard_table_destroy(WkyShardTable *tbl);

/* --- 4. Compiled MIR Runtime Entrypoints (linked by mir_to_llvm.c) --- */
void wky_rt_lock_acquire(uint32_t level, uint64_t shard_idx, uint32_t is_sharded);
void wky_rt_lock_release(uint32_t level, uint64_t shard_idx, uint32_t is_sharded);
void wky_rt_set_default_chan(WkyChan *ch);
void wky_rt_send_u64(uint64_t val);

#endif
