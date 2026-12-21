#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "wky_concurrency.h"
#include <stdlib.h>
#include <string.h>

_Static_assert(sizeof(WkyShardSlot) % 64 == 0 || _Alignof(WkyShardSlot) >= 64,
               "WkyShardSlot must be 64-byte cache-line aligned");

/* --- 1. WkyAtomicArc (immutable AtomicShared<T>) --- */
WkyAtomicArc *wky_arc_new(const void *init_data, size_t payload_size,
                          WkyArcDropFn drop_fn, WkyFault *fault_out) {
    size_t total = sizeof(WkyAtomicArc) + payload_size;
    if (total < sizeof(WkyAtomicArc)) {
        if (fault_out) *fault_out = (WkyFault){ WKY_FAULT_OOM, 0 };
        return NULL;
    }
    WkyAtomicArc *arc = (WkyAtomicArc *)wky_floor_try_alloc(1, total, fault_out);
    if (!arc) return NULL;
    atomic_init(&arc->refcount, 1u);
    arc->payload_size = payload_size;
    arc->drop_fn = drop_fn;
    if (init_data && payload_size) memcpy(arc->payload, init_data, payload_size);
    return arc;
}

WkyAtomicArc *wky_arc_clone(WkyAtomicArc *arc) {
    if (!arc) return NULL;
    atomic_fetch_add_explicit(&arc->refcount, 1u, memory_order_relaxed);
    return arc;
}

const void *wky_arc_get(const WkyAtomicArc *arc) {
    return arc ? (const void *)arc->payload : NULL;
}

uint64_t wky_arc_strong_count(const WkyAtomicArc *arc) {
    return arc ? atomic_load_explicit(&arc->refcount, memory_order_acquire) : 0u;
}

void wky_arc_release(WkyAtomicArc *arc) {
    if (!arc) return;
    if (atomic_fetch_sub_explicit(&arc->refcount, 1u, memory_order_release) == 1u) {
        atomic_thread_fence(memory_order_acquire);
        size_t total = sizeof(WkyAtomicArc) + arc->payload_size;
        if (arc->drop_fn) arc->drop_fn(arc->payload);
        wky_floor_free(arc, total);
    }
}

/* --- 2. WkyChan (bounded MPMC OS-thread channel) --- */
WkyChan *wky_chan_create(size_t capacity, size_t elem_size, WkyFault *fault_out) {
    if (capacity == 0 || elem_size == 0) {
        if (fault_out) *fault_out = (WkyFault){ WKY_FAULT_OOM, 0 };
        return NULL;
    }
    WkyChan *ch = (WkyChan *)wky_floor_try_alloc(1, sizeof(WkyChan), fault_out);
    if (!ch) return NULL;
    ch->ring = (uint8_t *)wky_floor_try_alloc(capacity, elem_size, fault_out);
    if (!ch->ring) {
        wky_floor_free(ch, sizeof(WkyChan));
        return NULL;
    }
    pthread_mutex_init(&ch->mu, NULL);
    pthread_cond_init(&ch->not_empty, NULL);
    pthread_cond_init(&ch->not_full, NULL);
    ch->elem_size = elem_size;
    ch->capacity = capacity;
    ch->head = 0;
    ch->tail = 0;
    ch->count = 0;
    ch->closed = 0;
    return ch;
}

WkyChanStatus wky_chan_send(WkyChan *ch, const void *elem) {
    if (!ch || !elem) return WKY_CHAN_CLOSED;
    pthread_mutex_lock(&ch->mu);
    while (ch->count == ch->capacity && !ch->closed)
        pthread_cond_wait(&ch->not_full, &ch->mu);
    if (ch->closed) {
        pthread_mutex_unlock(&ch->mu);
        return WKY_CHAN_CLOSED;
    }
    memcpy(ch->ring + ch->tail * ch->elem_size, elem, ch->elem_size);
    ch->tail = (ch->tail + 1) % ch->capacity;
    ch->count++;
    pthread_cond_signal(&ch->not_empty);
    pthread_mutex_unlock(&ch->mu);
    return WKY_CHAN_OK;
}

WkyChanStatus wky_chan_try_send(WkyChan *ch, const void *elem) {
    if (!ch || !elem) return WKY_CHAN_CLOSED;
    pthread_mutex_lock(&ch->mu);
    if (ch->closed) { pthread_mutex_unlock(&ch->mu); return WKY_CHAN_CLOSED; }
    if (ch->count == ch->capacity) { pthread_mutex_unlock(&ch->mu); return WKY_CHAN_FULL; }
    memcpy(ch->ring + ch->tail * ch->elem_size, elem, ch->elem_size);
    ch->tail = (ch->tail + 1) % ch->capacity;
    ch->count++;
    pthread_cond_signal(&ch->not_empty);
    pthread_mutex_unlock(&ch->mu);
    return WKY_CHAN_OK;
}

WkyChanStatus wky_chan_recv(WkyChan *ch, void *out_elem) {
    if (!ch || !out_elem) return WKY_CHAN_CLOSED;
    pthread_mutex_lock(&ch->mu);
    while (ch->count == 0 && !ch->closed)
        pthread_cond_wait(&ch->not_empty, &ch->mu);
    if (ch->count == 0 && ch->closed) {
        pthread_mutex_unlock(&ch->mu);
        return WKY_CHAN_CLOSED;
    }
    memcpy(out_elem, ch->ring + ch->head * ch->elem_size, ch->elem_size);
    ch->head = (ch->head + 1) % ch->capacity;
    ch->count--;
    pthread_cond_signal(&ch->not_full);
    pthread_mutex_unlock(&ch->mu);
    return WKY_CHAN_OK;
}

WkyChanStatus wky_chan_try_recv(WkyChan *ch, void *out_elem) {
    if (!ch || !out_elem) return WKY_CHAN_CLOSED;
    pthread_mutex_lock(&ch->mu);
    if (ch->count == 0) {
        int cl = ch->closed;
        pthread_mutex_unlock(&ch->mu);
        return cl ? WKY_CHAN_CLOSED : WKY_CHAN_EMPTY;
    }
    memcpy(out_elem, ch->ring + ch->head * ch->elem_size, ch->elem_size);
    ch->head = (ch->head + 1) % ch->capacity;
    ch->count--;
    pthread_cond_signal(&ch->not_full);
    pthread_mutex_unlock(&ch->mu);
    return WKY_CHAN_OK;
}

void wky_chan_close(WkyChan *ch) {
    if (!ch) return;
    pthread_mutex_lock(&ch->mu);
    ch->closed = 1;
    pthread_cond_broadcast(&ch->not_empty);
    pthread_cond_broadcast(&ch->not_full);
    pthread_mutex_unlock(&ch->mu);
}

void wky_chan_destroy(WkyChan *ch) {
    if (!ch) return;
    pthread_cond_destroy(&ch->not_empty);
    pthread_cond_destroy(&ch->not_full);
    pthread_mutex_destroy(&ch->mu);
    wky_floor_free(ch->ring, ch->capacity * ch->elem_size);
    wky_floor_free(ch, sizeof(WkyChan));
}

/* --- 3. Cache-Line-Isolated Sharded Mutex Table + Runtime Lock-Level Guard --- */
static _Thread_local uint64_t g_tls_lock_mask = 0;

static uint32_t tls_max_level(uint64_t mask) {
    uint32_t m = 0;
    for (uint32_t i = 0; i < 64; ++i)
        if (mask & (1ULL << i)) m = i + 1;
    return m;
}

WkyShardTable *wky_shard_table_create(size_t shard_count, uint32_t lock_level, WkyFault *fault_out) {
    if (shard_count == 0 || lock_level < 1 || lock_level > 64) {
        if (fault_out) *fault_out = (WkyFault){ WKY_FAULT_OOM, 0 };
        return NULL;
    }
    WkyShardTable *tbl = (WkyShardTable *)wky_floor_try_alloc(1, sizeof(WkyShardTable), fault_out);
    if (!tbl) return NULL;
    void *raw = NULL;
    if (posix_memalign(&raw, 64, shard_count * sizeof(WkyShardSlot)) != 0 || !raw) {
        if (fault_out) *fault_out = (WkyFault){ WKY_FAULT_OOM, 0 };
        wky_floor_free(tbl, sizeof(WkyShardTable));
        return NULL;
    }
    memset(raw, 0, shard_count * sizeof(WkyShardSlot));
    tbl->slots = (WkyShardSlot *)raw;
    tbl->shard_count = shard_count;
    tbl->lock_level = lock_level;
    for (size_t i = 0; i < shard_count; ++i)
        pthread_mutex_init(&tbl->slots[i].mu, NULL);
    return tbl;
}

int wky_shard_lock(WkyShardTable *tbl, size_t shard_idx) {
    if (!tbl || shard_idx >= tbl->shard_count) return 0;
    uint32_t lvl = tbl->lock_level;
    uint64_t bit = 1ULL << (lvl - 1);
    uint32_t max_h = tls_max_level(g_tls_lock_mask);
    if ((g_tls_lock_mask & bit) || (max_h > 0 && lvl <= max_h))
        return 0; /* Deadlock order violation rejected at runtime! */
    pthread_mutex_lock(&tbl->slots[shard_idx].mu);
    g_tls_lock_mask |= bit;
    return 1;
}

int wky_shard_unlock(WkyShardTable *tbl, size_t shard_idx) {
    if (!tbl || shard_idx >= tbl->shard_count) return 0;
    uint64_t bit = 1ULL << (tbl->lock_level - 1);
    if (!(g_tls_lock_mask & bit)) return 0;
    g_tls_lock_mask &= ~bit;
    pthread_mutex_unlock(&tbl->slots[shard_idx].mu);
    return 1;
}

uint64_t wky_shard_add(WkyShardTable *tbl, size_t shard_idx, uint64_t delta, int *ok_out) {
    if (!wky_shard_lock(tbl, shard_idx)) {
        if (ok_out) *ok_out = 0;
        return 0;
    }
    tbl->slots[shard_idx].value += delta;
    tbl->slots[shard_idx].hits++;
    uint64_t res = tbl->slots[shard_idx].value;
    wky_shard_unlock(tbl, shard_idx);
    if (ok_out) *ok_out = 1;
    return res;
}

uint64_t wky_shard_total_sum(WkyShardTable *tbl) {
    if (!tbl) return 0;
    uint64_t sum = 0;
    for (size_t i = 0; i < tbl->shard_count; ++i) {
        pthread_mutex_lock(&tbl->slots[i].mu);
        sum += tbl->slots[i].value;
        pthread_mutex_unlock(&tbl->slots[i].mu);
    }
    return sum;
}

void wky_shard_table_destroy(WkyShardTable *tbl) {
    if (!tbl) return;
    for (size_t i = 0; i < tbl->shard_count; ++i)
        pthread_mutex_destroy(&tbl->slots[i].mu);
    free(tbl->slots);
    wky_floor_free(tbl, sizeof(WkyShardTable));
}

/* --- 4. Compiled MIR Runtime Entrypoints (cache-line-aligned lock pool + channel send) --- */
typedef struct WkyRtLockSlot {
    _Alignas(64) pthread_mutex_t mu;
} WkyRtLockSlot;

static WkyRtLockSlot g_rt_locks[16][64];
static pthread_once_t g_rt_locks_once = PTHREAD_ONCE_INIT;

static void wky_rt_locks_init(void) {
    for (size_t l = 0; l < 16; ++l)
        for (size_t s = 0; s < 64; ++s)
            pthread_mutex_init(&g_rt_locks[l][s].mu, NULL);
}

void wky_rt_lock_acquire(uint32_t level, uint64_t shard_idx, uint32_t is_sharded) {
    pthread_once(&g_rt_locks_once, wky_rt_locks_init);
    uint32_t lidx = (level >= 1 && level <= 16) ? (level - 1u) : 0u;
    uint32_t sidx = is_sharded ? (uint32_t)(shard_idx & 63u) : 0u;
    pthread_mutex_lock(&g_rt_locks[lidx][sidx].mu);
}

void wky_rt_lock_release(uint32_t level, uint64_t shard_idx, uint32_t is_sharded) {
    uint32_t lidx = (level >= 1 && level <= 16) ? (level - 1u) : 0u;
    uint32_t sidx = is_sharded ? (uint32_t)(shard_idx & 63u) : 0u;
    pthread_mutex_unlock(&g_rt_locks[lidx][sidx].mu);
}

static _Atomic(WkyChan *) g_rt_default_chan = NULL;

void wky_rt_set_default_chan(WkyChan *ch) {
    atomic_store_explicit(&g_rt_default_chan, ch, memory_order_release);
}

void wky_rt_send_u64(uint64_t val) {
    WkyChan *ch = atomic_load_explicit(&g_rt_default_chan, memory_order_acquire);
    if (ch) (void)wky_chan_send(ch, &val);
}
