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
typedef struct WkyChanWaitLink WkyChanWaitLink;
typedef struct WkyChan {
    _Alignas(64) pthread_mutex_t mu;
    pthread_cond_t not_empty;
    pthread_cond_t not_full;
    _Atomic size_t references;
    void *allocation;
    void *ring_allocation;
    size_t ring_bytes;
    uint8_t *ring;
    size_t elem_size;
    size_t capacity;
    size_t head;
    size_t tail;
    size_t count;
    int closed;
    WkyArcDropFn drop_elem;
    WkyChanWaitLink *selectors;
} WkyChan;

typedef enum {
    WKY_CHAN_OK        = 0,
    WKY_CHAN_CLOSED    = 1,
    WKY_CHAN_FULL      = 2,
    WKY_CHAN_EMPTY     = 3,
    WKY_CHAN_CANCELLED = 4,
    WKY_CHAN_TIMEOUT   = 5,
    WKY_CHAN_OOM       = 6
} WkyChanStatus;

typedef struct WkyTaskScope WkyTaskScope;

WkyChan *wky_chan_create(size_t capacity, size_t elem_size, WkyFault *fault_out);
WkyChan *wky_chan_create_owned(size_t capacity, size_t elem_size, size_t alignment,
                               WkyArcDropFn drop_elem);
WkyChan *wky_chan_share(WkyChan *ch);
WkyChanStatus wky_chan_send(WkyChan *ch, const void *elem);
WkyChanStatus wky_chan_send_ctx(WkyChan *ch, const void *elem, WkyTaskScope *scope);
WkyChanStatus wky_chan_try_send(WkyChan *ch, const void *elem);
WkyChanStatus wky_chan_recv(WkyChan *ch, void *out_elem);
WkyChanStatus wky_chan_recv_ctx(WkyChan *ch, void *out_elem, WkyTaskScope *scope);
WkyChanStatus wky_chan_try_recv(WkyChan *ch, void *out_elem);
uint64_t wky_chan_deadline_after(uint64_t nanos);
WkyChanStatus wky_chan_send_move(WkyChan *ch, void *elem, uint64_t deadline, int try_only);
WkyChanStatus wky_chan_recv_until(WkyChan *ch, void *out_elem, uint64_t deadline, int try_only);
WkyChanStatus wky_chan_select_recv(WkyChan *const *channels, size_t count,
                                  void *out_elem, uint64_t deadline, size_t *selected);
void wky_chan_close(WkyChan *ch);
void wky_chan_wake_all(WkyChan *ch);
void wky_chan_destroy(WkyChan *ch);

/* --- 3. Cache-Line-Isolated (@align(64)) Sharded Mutex Table + Lock-Level Audit & Poisoning --- */
typedef struct WkyShardSlot {
    _Alignas(64) pthread_mutex_t mu;
    _Atomic int poisoned;
    uint64_t value;
    uint64_t hits;
} WkyShardSlot;

typedef struct WkyShardTable {
    WkyShardSlot *slots;
    size_t shard_count;
    uint32_t lock_level;
} WkyShardTable;

WkyShardTable *wky_shard_table_create(size_t shard_count, uint32_t lock_level, WkyFault *fault_out);
/* Returns 1 on success, 0 if runtime lock-level inversion/re-entry or poisoned lock was hit. */
int wky_shard_lock(WkyShardTable *tbl, size_t shard_idx);
int wky_shard_unlock(WkyShardTable *tbl, size_t shard_idx);
void wky_shard_poison(WkyShardTable *tbl, size_t shard_idx);
int wky_shard_is_poisoned(WkyShardTable *tbl, size_t shard_idx);
uint64_t wky_shard_add(WkyShardTable *tbl, size_t shard_idx, uint64_t delta, int *ok_out);
uint64_t wky_shard_total_sum(WkyShardTable *tbl);
void wky_shard_table_destroy(WkyShardTable *tbl);

/* --- 4. Structured Task Scope (no detached threads, fallible spawn, cooperative cancel) --- */
typedef int (*WkyTaskFn)(void *arg, WkyTaskScope *scope);

WkyTaskScope *wky_task_scope_create(size_t stack_bytes, WkyFault *fault_out);
int wky_task_scope_spawn(WkyTaskScope *sc, WkyTaskFn fn, const void *arg, size_t arg_size);
void wky_task_scope_register_chan(WkyTaskScope *sc, WkyChan *ch);
void wky_task_scope_request_cancel(WkyTaskScope *sc, int err_code);
int wky_task_scope_is_cancelled(const WkyTaskScope *sc);
int wky_task_scope_first_error(const WkyTaskScope *sc);
/* Joins every spawned child thread and destroys the scope; returns first non-zero error or 0. */
int wky_task_scope_join_all(WkyTaskScope *sc);

/* --- 5. Compiled MIR Runtime Entrypoints (linked by mir_to_llvm.c) --- */
void wky_rt_lock_acquire(uint32_t level, uint64_t shard_idx, uint32_t is_sharded);
int32_t wky_rt_lock_acquire_checked(uint32_t level, uint64_t shard_idx, uint32_t is_sharded);
void wky_rt_lock_release(uint32_t level, uint64_t shard_idx, uint32_t is_sharded);
void wky_rt_lock_poison(uint32_t level, uint64_t shard_idx, uint32_t is_sharded);

/* --- 6. Portable Atomic Wait / Notify Table (zero busy-spin, TSan-clean) --- */
void wky_atomic_wait_bits(const void *addr, uint64_t expected, uint32_t byte_width, int32_t order);
void wky_atomic_wait_bits128(const void *addr, unsigned __int128 expected, int32_t order);
void wky_atomic_notify_one(const void *addr);
void wky_atomic_notify_all(const void *addr);

/* --- 6. Data-Owning Mutex + Condvar (deadlock-free address-ordered dual lock) --- */
typedef struct WkyMutex WkyMutex;
WkyMutex *wky_mutex_new(void);
void wky_mutex_destroy(WkyMutex *mu);
void wky_mutex_lock(WkyMutex *mu);
void wky_mutex_unlock(WkyMutex *mu);
void wky_mutex_lock_pair(WkyMutex *a, WkyMutex *b);
void wky_mutex_unlock_pair(WkyMutex *a, WkyMutex *b);
void wky_mutex_wait(WkyMutex *mu);
void wky_mutex_notify_all(WkyMutex *mu);
void wky_rt_set_default_chan(WkyChan *ch);
void wky_rt_send_u64(uint64_t val);
uint64_t wky_rt_recv_u64(void);
void *wky_rt_task_scope_begin(uint64_t stack_bytes);
int32_t wky_rt_task_spawn(void *scope_ptr, void (*thunk)(void *), const void *arg, uint64_t arg_size);
int32_t wky_rt_task_scope_join(void *scope_ptr);
uint32_t wky_rt_cancel_check(void);
void wky_rt_request_cancel(int32_t err_code);
void *wky_rt_freeze_bytes(const void *data, uint64_t size);

#endif
