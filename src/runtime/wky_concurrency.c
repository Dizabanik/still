#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE
#endif
#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "wky_concurrency.h"
#include <errno.h>
#include <limits.h>
#include <stdio.h>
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
    /* Keep the last owner's acquire on the decrement itself. TSan cannot
     * model the equivalent release decrement followed by an acquire fence. */
    if (atomic_fetch_sub_explicit(&arc->refcount, 1u, memory_order_acq_rel) == 1u) {
        size_t total = sizeof(WkyAtomicArc) + arc->payload_size;
        if (arc->drop_fn) arc->drop_fn(arc->payload);
        wky_floor_free(arc, total);
    }
}

/* --- 2. Bounded OS-thread channels --- */
typedef struct {
    pthread_mutex_t mutex;
    pthread_cond_t ready;
    int notified;
} WkyChanWaiter;

struct WkyChanWaitLink {
    WkyChanWaiter *waiter;
    WkyChanWaitLink *next;
};

static uint64_t chan_monotonic_ns(void) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (uint64_t)now.tv_sec * UINT64_C(1000000000) + (uint64_t)now.tv_nsec;
}

uint64_t wky_chan_deadline_after(uint64_t nanos) {
    uint64_t now = chan_monotonic_ns();
    return nanos > UINT64_MAX - now ? UINT64_MAX : now + nanos;
}

static int chan_cond_init(pthread_cond_t *cond) {
#ifdef __APPLE__
    return pthread_cond_init(cond, NULL);
#else
    pthread_condattr_t attr;
    int status = pthread_condattr_init(&attr);
    if (status) return status;
    status = pthread_condattr_setclock(&attr, CLOCK_MONOTONIC);
    if (!status) status = pthread_cond_init(cond, &attr);
    pthread_condattr_destroy(&attr);
    return status;
#endif
}

static int chan_wait_until(pthread_cond_t *cond, pthread_mutex_t *mu, uint64_t deadline) {
    if (deadline == UINT64_MAX) return pthread_cond_wait(cond, mu);
    uint64_t now = chan_monotonic_ns();
    if (deadline <= now) return ETIMEDOUT;
#ifdef __APPLE__
    uint64_t ns = deadline - now;
#else
    uint64_t ns = deadline;
#endif
    const struct timespec ts = { (time_t)(ns / UINT64_C(1000000000)),
                                 (long)(ns % UINT64_C(1000000000)) };
#ifdef __APPLE__
    return pthread_cond_timedwait_relative_np(cond, mu, &ts);
#else
    return pthread_cond_timedwait(cond, mu, &ts);
#endif
}

static void *chan_aligned_address(void *allocation, size_t alignment) {
    uintptr_t address = (uintptr_t)allocation;
    return (void *)((address + alignment - 1) & ~(uintptr_t)(alignment - 1));
}

static WkyChan *chan_create(size_t capacity, size_t elem_size, size_t alignment,
                           WkyArcDropFn drop_elem, WkyFault *fault_out) {
    size_t header_bytes = sizeof(WkyChan) + _Alignof(WkyChan) - 1;
    if (!capacity || !alignment || (alignment & (alignment - 1)) ||
        elem_size % alignment ||
        (elem_size && capacity > (SIZE_MAX - (alignment - 1)) / elem_size)) {
        if (fault_out) *fault_out = (WkyFault){ WKY_FAULT_OOM, 0 };
        return NULL;
    }
    void *header = wky_floor_try_alloc(1, header_bytes, fault_out);
    if (!header) return NULL;
    WkyChan *ch = chan_aligned_address(header, _Alignof(WkyChan));
    size_t ring_bytes = capacity * elem_size + alignment - 1;
    void *ring = wky_floor_try_alloc(1, ring_bytes, fault_out);
    if (!ring) {
        wky_floor_free(header, header_bytes);
        return NULL;
    }
    int status = pthread_mutex_init(&ch->mu, NULL);
    if (status) goto fail;
    status = chan_cond_init(&ch->not_empty);
    if (status) goto fail_mutex;
    status = chan_cond_init(&ch->not_full);
    if (status) goto fail_empty;
    ch->allocation = header;
    ch->ring_allocation = ring;
    ch->ring_bytes = ring_bytes;
    ch->ring = chan_aligned_address(ring, alignment);
    ch->elem_size = elem_size;
    ch->capacity = capacity;
    ch->drop_elem = drop_elem;
    atomic_init(&ch->references, 1);
    return ch;

fail_empty:
    pthread_cond_destroy(&ch->not_empty);
fail_mutex:
    pthread_mutex_destroy(&ch->mu);
fail:
    wky_floor_free(ring, ring_bytes);
    wky_floor_free(header, header_bytes);
    if (fault_out) *fault_out = (WkyFault){ WKY_FAULT_OOM, status };
    return NULL;
}

WkyChan *wky_chan_create(size_t capacity, size_t elem_size, WkyFault *fault_out) {
    if (!elem_size) {
        if (fault_out) *fault_out = (WkyFault){ WKY_FAULT_OOM, 0 };
        return NULL;
    }
    return chan_create(capacity, elem_size, 1, NULL, fault_out);
}

WkyChan *wky_chan_create_owned(size_t capacity, size_t elem_size, size_t alignment,
                               WkyArcDropFn drop_elem) {
    return chan_create(capacity, elem_size, alignment, drop_elem, NULL);
}

WkyChan *wky_chan_share(WkyChan *ch) {
    if (ch) atomic_fetch_add_explicit(&ch->references, 1, memory_order_relaxed);
    return ch;
}

/* Called with the channel mutex held. Selectors never hold their waiter
 * mutex while acquiring a channel mutex. */
static void chan_notify_selectors(WkyChan *ch) {
    for (WkyChanWaitLink *link = ch->selectors; link; link = link->next) {
        WkyChanWaiter *waiter = link->waiter;
        pthread_mutex_lock(&waiter->mutex);
        waiter->notified = 1;
        pthread_cond_signal(&waiter->ready);
        pthread_mutex_unlock(&waiter->mutex);
    }
}

static WkyChanStatus chan_send(WkyChan *ch, const void *elem, void *moved_from,
                               WkyTaskScope *scope, uint64_t deadline, int try_only) {
    if (!ch || !elem) return WKY_CHAN_CLOSED;
    if (scope) wky_task_scope_register_chan(scope, ch);
    pthread_mutex_lock(&ch->mu);
    WkyChanStatus result = WKY_CHAN_OK;
    int wait_status = 0;
    while (ch->count == ch->capacity && !ch->closed && !try_only && !wait_status &&
           !(scope && wky_task_scope_is_cancelled(scope)))
        wait_status = chan_wait_until(&ch->not_full, &ch->mu, deadline);
    if (scope && wky_task_scope_is_cancelled(scope)) result = WKY_CHAN_CANCELLED;
    else if (ch->closed) result = WKY_CHAN_CLOSED;
    else if (ch->count == ch->capacity) {
        result = try_only ? WKY_CHAN_FULL :
            wait_status == ETIMEDOUT ? WKY_CHAN_TIMEOUT : WKY_CHAN_CANCELLED;
    } else {
        memcpy(ch->ring + ch->tail * ch->elem_size, elem, ch->elem_size);
        if (moved_from) memset(moved_from, 0, ch->elem_size);
        ch->tail = (ch->tail + 1) % ch->capacity;
        ch->count++;
        pthread_cond_signal(&ch->not_empty);
        if (ch->count == 1) chan_notify_selectors(ch);
    }
    pthread_mutex_unlock(&ch->mu);
    return result;
}

static WkyChanStatus chan_recv(WkyChan *ch, void *out_elem, WkyTaskScope *scope,
                               uint64_t deadline, int try_only) {
    if (!ch || !out_elem) return WKY_CHAN_CLOSED;
    if (scope) wky_task_scope_register_chan(scope, ch);
    pthread_mutex_lock(&ch->mu);
    WkyChanStatus result = WKY_CHAN_OK;
    int wait_status = 0;
    while (ch->count == 0 && !ch->closed && !try_only && !wait_status &&
           !(scope && wky_task_scope_is_cancelled(scope)))
        wait_status = chan_wait_until(&ch->not_empty, &ch->mu, deadline);
    if (scope && wky_task_scope_is_cancelled(scope)) result = WKY_CHAN_CANCELLED;
    else if (ch->count == 0) {
        if (ch->closed) result = WKY_CHAN_CLOSED;
        else if (try_only) result = WKY_CHAN_EMPTY;
        else result = wait_status == ETIMEDOUT ? WKY_CHAN_TIMEOUT : WKY_CHAN_CANCELLED;
    } else {
        memcpy(out_elem, ch->ring + ch->head * ch->elem_size, ch->elem_size);
        ch->head = (ch->head + 1) % ch->capacity;
        ch->count--;
        pthread_cond_signal(&ch->not_full);
    }
    pthread_mutex_unlock(&ch->mu);
    return result;
}

WkyChanStatus wky_chan_send_ctx(WkyChan *ch, const void *elem, WkyTaskScope *scope) {
    return chan_send(ch, elem, NULL, scope, UINT64_MAX, 0);
}

WkyChanStatus wky_chan_recv_ctx(WkyChan *ch, void *elem, WkyTaskScope *scope) {
    return chan_recv(ch, elem, scope, UINT64_MAX, 0);
}

WkyChanStatus wky_chan_send(WkyChan *ch, const void *elem) {
    return wky_chan_send_ctx(ch, elem, NULL);
}

WkyChanStatus wky_chan_recv(WkyChan *ch, void *elem) {
    return wky_chan_recv_ctx(ch, elem, NULL);
}

WkyChanStatus wky_chan_try_send(WkyChan *ch, const void *elem) {
    return chan_send(ch, elem, NULL, NULL, UINT64_MAX, 1);
}

WkyChanStatus wky_chan_try_recv(WkyChan *ch, void *elem) {
    return chan_recv(ch, elem, NULL, UINT64_MAX, 1);
}

WkyChanStatus wky_chan_send_move(WkyChan *ch, void *elem, uint64_t deadline, int try_only) {
    return chan_send(ch, elem, elem, NULL, deadline, try_only);
}

WkyChanStatus wky_chan_recv_until(WkyChan *ch, void *elem, uint64_t deadline, int try_only) {
    return chan_recv(ch, elem, NULL, deadline, try_only);
}

WkyChanStatus wky_chan_select_recv(WkyChan *const *channels, size_t count,
                                  void *out_elem, uint64_t deadline, size_t *selected) {
    if (!count) return WKY_CHAN_CLOSED;
    WkyChanWaitLink stack_links[16];
    WkyChanWaitLink *links = count <= 16 ? stack_links : calloc(count, sizeof(*links));
    if (!links) return WKY_CHAN_OOM;
    WkyChanWaiter waiter;
    WkyChanStatus result = WKY_CHAN_CANCELLED;
    if (pthread_mutex_init(&waiter.mutex, NULL)) goto done;
    if (chan_cond_init(&waiter.ready)) goto done_mutex;
    waiter.notified = 0;
    for (size_t i = 0; i < count; ++i) {
        WkyChan *ch = channels[i];
        if (!ch) continue;
        pthread_mutex_lock(&ch->mu);
        links[i] = (WkyChanWaitLink){ &waiter, ch->selectors };
        ch->selectors = &links[i];
        pthread_mutex_unlock(&ch->mu);
    }
    static _Thread_local size_t next_choice;
    size_t first = next_choice % count;
    int wait_status = 0;
    for (;;) {
        size_t open = 0;
        for (size_t i = 0, index = first; i < count; ++i, index = (index + 1) % count) {
            WkyChanStatus status = wky_chan_try_recv(channels[index], out_elem);
            if (status == WKY_CHAN_OK) {
                *selected = index;
                next_choice = index + 1;
                result = WKY_CHAN_OK;
                goto detach;
            }
            if (status != WKY_CHAN_CLOSED) ++open;
        }
        if (!open || wait_status) {
            result = !open ? WKY_CHAN_CLOSED :
                wait_status == ETIMEDOUT ? WKY_CHAN_TIMEOUT : WKY_CHAN_CANCELLED;
            break;
        }
        pthread_mutex_lock(&waiter.mutex);
        while (!waiter.notified && !wait_status)
            wait_status = chan_wait_until(&waiter.ready, &waiter.mutex, deadline);
        waiter.notified = 0;
        pthread_mutex_unlock(&waiter.mutex);
    }

detach:
    for (size_t i = 0; i < count; ++i) {
        WkyChan *ch = channels[i];
        if (!ch) continue;
        pthread_mutex_lock(&ch->mu);
        WkyChanWaitLink **entry = &ch->selectors;
        while (*entry != &links[i]) entry = &(*entry)->next;
        *entry = links[i].next;
        pthread_mutex_unlock(&ch->mu);
    }
    pthread_cond_destroy(&waiter.ready);
done_mutex:
    pthread_mutex_destroy(&waiter.mutex);
done:
    if (links != stack_links) free(links);
    return result;
}

void wky_chan_wake_all(WkyChan *ch) {
    if (!ch) return;
    pthread_mutex_lock(&ch->mu);
    pthread_cond_broadcast(&ch->not_empty);
    pthread_cond_broadcast(&ch->not_full);
    pthread_mutex_unlock(&ch->mu);
}

void wky_chan_close(WkyChan *ch) {
    if (!ch) return;
    pthread_mutex_lock(&ch->mu);
    ch->closed = 1;
    pthread_cond_broadcast(&ch->not_empty);
    pthread_cond_broadcast(&ch->not_full);
    chan_notify_selectors(ch);
    pthread_mutex_unlock(&ch->mu);
}

void wky_chan_destroy(WkyChan *ch) {
    if (!ch || atomic_fetch_sub_explicit(&ch->references, 1, memory_order_acq_rel) != 1) return;
    if (ch->drop_elem) {
        for (size_t i = 0, index = ch->head; i < ch->count; ++i, index = (index + 1) % ch->capacity)
            ch->drop_elem(ch->ring + index * ch->elem_size);
    }
    pthread_cond_destroy(&ch->not_empty);
    pthread_cond_destroy(&ch->not_full);
    pthread_mutex_destroy(&ch->mu);
    wky_floor_free(ch->ring_allocation, ch->ring_bytes);
    wky_floor_free(ch->allocation, sizeof(WkyChan) + _Alignof(WkyChan) - 1);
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
    for (size_t i = 0; i < shard_count; ++i) {
        pthread_mutex_init(&tbl->slots[i].mu, NULL);
        atomic_init(&tbl->slots[i].poisoned, 0);
    }
    return tbl;
}

int wky_shard_lock(WkyShardTable *tbl, size_t shard_idx) {
    if (!tbl || shard_idx >= tbl->shard_count) return 0;
    if (atomic_load_explicit(&tbl->slots[shard_idx].poisoned, memory_order_seq_cst))
        return 0; /* Poisoned mutex: refuse to expose potentially torn state. */
    uint32_t lvl = tbl->lock_level;
    uint64_t bit = 1ULL << (lvl - 1);
    uint32_t max_h = tls_max_level(g_tls_lock_mask);
    if ((g_tls_lock_mask & bit) || (max_h > 0 && lvl <= max_h))
        return 0; /* Deadlock order violation rejected at runtime! */
    pthread_mutex_lock(&tbl->slots[shard_idx].mu);
    if (atomic_load_explicit(&tbl->slots[shard_idx].poisoned, memory_order_seq_cst)) {
        pthread_mutex_unlock(&tbl->slots[shard_idx].mu);
        return 0;
    }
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

void wky_shard_poison(WkyShardTable *tbl, size_t shard_idx) {
    if (!tbl || shard_idx >= tbl->shard_count) return;
    atomic_store_explicit(&tbl->slots[shard_idx].poisoned, 1, memory_order_seq_cst);
}

int wky_shard_is_poisoned(WkyShardTable *tbl, size_t shard_idx) {
    if (!tbl || shard_idx >= tbl->shard_count) return 1;
    return atomic_load_explicit(&tbl->slots[shard_idx].poisoned, memory_order_seq_cst) != 0;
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

/* --- 4. Structured Task Scope (no detached threads, cooperative cancellation, join-all) --- */
typedef struct WkyTaskNode {
    pthread_t tid;
    WkyTaskFn fn;
    void (*thunk)(void *);
    void *arg;
    size_t arg_size;
    WkyTaskScope *scope;
    struct WkyTaskNode *next;
} WkyTaskNode;

typedef struct WkyChanNode {
    WkyChan *ch;
    struct WkyChanNode *next;
} WkyChanNode;

struct WkyTaskScope {
    pthread_mutex_t mu;
    WkyTaskNode *tasks;
    WkyChanNode *chans;
    size_t stack_bytes;
    _Atomic int cancelled;
    _Atomic int first_err;
    struct WkyTaskScope *prev_tls;
};

static _Thread_local WkyTaskScope *g_tls_task_scope = NULL;

static void *wky_task_trampoline(void *ptr) {
    WkyTaskNode *node = (WkyTaskNode *)ptr;
    WkyTaskScope *prev = g_tls_task_scope;
    g_tls_task_scope = node->scope;
    if (node->fn) {
        int rc = node->fn(node->arg, node->scope);
        if (rc != 0) wky_task_scope_request_cancel(node->scope, rc);
    } else if (node->thunk) {
        node->thunk(node->arg);
    }
    g_tls_task_scope = prev;
    return NULL;
}

WkyTaskScope *wky_task_scope_create(size_t stack_bytes, WkyFault *fault_out) {
    WkyTaskScope *sc = (WkyTaskScope *)wky_floor_try_alloc(1, sizeof(WkyTaskScope), fault_out);
    if (!sc) return NULL;
    memset(sc, 0, sizeof(*sc));
    pthread_mutex_init(&sc->mu, NULL);
    if (stack_bytes > 0) {
#ifdef PTHREAD_STACK_MIN
        size_t min_st = (size_t)PTHREAD_STACK_MIN;
        sc->stack_bytes = stack_bytes < min_st ? min_st : stack_bytes;
#else
        sc->stack_bytes = stack_bytes < 65536u ? 65536u : stack_bytes;
#endif
    }
    atomic_init(&sc->cancelled, 0);
    atomic_init(&sc->first_err, 0);
    return sc;
}

void wky_task_scope_register_chan(WkyTaskScope *sc, WkyChan *ch) {
    if (!sc || !ch) return;
    pthread_mutex_lock(&sc->mu);
    for (WkyChanNode *c = sc->chans; c; c = c->next) {
        if (c->ch == ch) { pthread_mutex_unlock(&sc->mu); return; }
    }
    WkyChanNode *cn = (WkyChanNode *)malloc(sizeof(*cn));
    if (cn) {
        cn->ch = ch;
        cn->next = sc->chans;
        sc->chans = cn;
    }
    pthread_mutex_unlock(&sc->mu);
}

void wky_task_scope_request_cancel(WkyTaskScope *sc, int err_code) {
    if (!sc) return;
    int expected = 0;
    int code = err_code != 0 ? err_code : ECANCELED;
    (void)atomic_compare_exchange_strong_explicit(
        &sc->first_err, &expected, code, memory_order_seq_cst, memory_order_seq_cst);
    atomic_store_explicit(&sc->cancelled, 1, memory_order_seq_cst);
    pthread_mutex_lock(&sc->mu);
    for (WkyChanNode *c = sc->chans; c; c = c->next)
        wky_chan_wake_all(c->ch);
    pthread_mutex_unlock(&sc->mu);
}

int wky_task_scope_is_cancelled(const WkyTaskScope *sc) {
    if (!sc) return 0;
    return atomic_load_explicit(&sc->cancelled, memory_order_seq_cst) != 0;
}

int wky_task_scope_first_error(const WkyTaskScope *sc) {
    if (!sc) return 0;
    return atomic_load_explicit(&sc->first_err, memory_order_seq_cst);
}

static int task_scope_spawn_internal(WkyTaskScope *sc, WkyTaskFn fn, void (*thunk)(void *),
                                     const void *arg, size_t arg_size) {
    if (!sc || (!fn && !thunk)) return EINVAL;
    WkyFault flt = {0};
    WkyTaskNode *node = (WkyTaskNode *)wky_floor_try_alloc(1, sizeof(WkyTaskNode), &flt);
    if (!node) {
        wky_task_scope_request_cancel(sc, ENOMEM);
        return ENOMEM;
    }
    memset(node, 0, sizeof(*node));
    node->fn = fn;
    node->thunk = thunk;
    node->scope = sc;
    node->arg_size = arg_size;
    if (arg && arg_size > 0) {
        node->arg = wky_floor_try_alloc(1, arg_size, &flt);
        if (!node->arg) {
            wky_floor_free(node, sizeof(*node));
            wky_task_scope_request_cancel(sc, ENOMEM);
            return ENOMEM;
        }
        memcpy(node->arg, arg, arg_size);
    }
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    if (sc->stack_bytes > 0)
        (void)pthread_attr_setstacksize(&attr, sc->stack_bytes);
    int rc = pthread_create(&node->tid, &attr, wky_task_trampoline, node);
    pthread_attr_destroy(&attr);
    if (rc != 0) {
        if (node->arg) wky_floor_free(node->arg, node->arg_size);
        wky_floor_free(node, sizeof(*node));
        wky_task_scope_request_cancel(sc, rc);
        return rc;
    }
    pthread_mutex_lock(&sc->mu);
    node->next = sc->tasks;
    sc->tasks = node;
    pthread_mutex_unlock(&sc->mu);
    return 0;
}

int wky_task_scope_spawn(WkyTaskScope *sc, WkyTaskFn fn, const void *arg, size_t arg_size) {
    return task_scope_spawn_internal(sc, fn, NULL, arg, arg_size);
}

int wky_task_scope_join_all(WkyTaskScope *sc) {
    if (!sc) return 0;
    WkyTaskNode *head = NULL;
    pthread_mutex_lock(&sc->mu);
    head = sc->tasks;
    sc->tasks = NULL;
    pthread_mutex_unlock(&sc->mu);
    while (head) {
        WkyTaskNode *next = head->next;
        (void)pthread_join(head->tid, NULL);
        if (head->arg) wky_floor_free(head->arg, head->arg_size);
        wky_floor_free(head, sizeof(*head));
        head = next;
    }
    int err = atomic_load_explicit(&sc->first_err, memory_order_seq_cst);
    WkyChanNode *cn = sc->chans;
    while (cn) {
        WkyChanNode *cnext = cn->next;
        free(cn);
        cn = cnext;
    }
    sc->chans = NULL;
    pthread_mutex_destroy(&sc->mu);
    wky_floor_free(sc, sizeof(*sc));
    return err;
}

/* --- 5. Compiled MIR Runtime Entrypoints (poisoned lock pool + task scope + channel + freeze) --- */
typedef struct WkyRtLockSlot {
    _Alignas(64) pthread_mutex_t mu;
    _Atomic int poisoned;
} WkyRtLockSlot;

static WkyRtLockSlot g_rt_locks[16][64];
static pthread_once_t g_rt_locks_once = PTHREAD_ONCE_INIT;

static void wky_rt_locks_init(void) {
    for (size_t l = 0; l < 16; ++l)
        for (size_t s = 0; s < 64; ++s) {
            pthread_mutex_init(&g_rt_locks[l][s].mu, NULL);
            atomic_init(&g_rt_locks[l][s].poisoned, 0);
        }
}

int32_t wky_rt_lock_acquire_checked(uint32_t level, uint64_t shard_idx, uint32_t is_sharded) {
    pthread_once(&g_rt_locks_once, wky_rt_locks_init);
    uint32_t lidx = (level >= 1 && level <= 16) ? (level - 1u) : 0u;
    uint32_t sidx = is_sharded ? (uint32_t)(shard_idx & 63u) : 0u;
    if (atomic_load_explicit(&g_rt_locks[lidx][sidx].poisoned, memory_order_seq_cst))
        return 0;
    pthread_mutex_lock(&g_rt_locks[lidx][sidx].mu);
    if (atomic_load_explicit(&g_rt_locks[lidx][sidx].poisoned, memory_order_seq_cst)) {
        pthread_mutex_unlock(&g_rt_locks[lidx][sidx].mu);
        return 0;
    }
    return 1;
}

void wky_rt_lock_acquire(uint32_t level, uint64_t shard_idx, uint32_t is_sharded) {
    if (!wky_rt_lock_acquire_checked(level, shard_idx, is_sharded)) {
        fprintf(stderr, "Whisky: trap: poisoned mutex at lock level %u\n", level);
        abort();
    }
}

void wky_rt_lock_release(uint32_t level, uint64_t shard_idx, uint32_t is_sharded) {
    uint32_t lidx = (level >= 1 && level <= 16) ? (level - 1u) : 0u;
    uint32_t sidx = is_sharded ? (uint32_t)(shard_idx & 63u) : 0u;
    pthread_mutex_unlock(&g_rt_locks[lidx][sidx].mu);
}

void wky_rt_lock_poison(uint32_t level, uint64_t shard_idx, uint32_t is_sharded) {
    pthread_once(&g_rt_locks_once, wky_rt_locks_init);
    uint32_t lidx = (level >= 1 && level <= 16) ? (level - 1u) : 0u;
    uint32_t sidx = is_sharded ? (uint32_t)(shard_idx & 63u) : 0u;
    atomic_store_explicit(&g_rt_locks[lidx][sidx].poisoned, 1, memory_order_seq_cst);
}

static _Atomic(WkyChan *) g_rt_default_chan = NULL;

void wky_rt_set_default_chan(WkyChan *ch) {
    atomic_store_explicit(&g_rt_default_chan, ch, memory_order_release);
}

void wky_rt_send_u64(uint64_t val) {
    WkyChan *ch = atomic_load_explicit(&g_rt_default_chan, memory_order_acquire);
    if (ch) (void)wky_chan_send_ctx(ch, &val, g_tls_task_scope);
}

uint64_t wky_rt_recv_u64(void) {
    WkyChan *ch = atomic_load_explicit(&g_rt_default_chan, memory_order_acquire);
    uint64_t val = 0;
    if (ch) (void)wky_chan_recv_ctx(ch, &val, g_tls_task_scope);
    return val;
}

void *wky_rt_task_scope_begin(uint64_t stack_bytes) {
    WkyFault flt = {0};
    WkyTaskScope *sc = wky_task_scope_create((size_t)stack_bytes, &flt);
    if (!sc) {
        fprintf(stderr, "Whisky: trap: failed to allocate structured task scope\n");
        abort();
    }
    sc->prev_tls = g_tls_task_scope;
    g_tls_task_scope = sc;
    return sc;
}

int32_t wky_rt_task_spawn(void *scope_ptr, void (*thunk)(void *), const void *arg, uint64_t arg_size) {
    WkyTaskScope *sc = (WkyTaskScope *)scope_ptr;
    if (!sc) {
        fprintf(stderr, "Whisky: trap: task spawn outside structured task scope\n");
        abort();
    }
    return (int32_t)task_scope_spawn_internal(sc, NULL, thunk, arg, (size_t)arg_size);
}

int32_t wky_rt_task_scope_join(void *scope_ptr) {
    WkyTaskScope *sc = (WkyTaskScope *)scope_ptr;
    if (!sc) return 0;
    if (g_tls_task_scope == sc) g_tls_task_scope = sc->prev_tls;
    return (int32_t)wky_task_scope_join_all(sc);
}

uint32_t wky_rt_cancel_check(void) {
    return (uint32_t)wky_task_scope_is_cancelled(g_tls_task_scope);
}

void wky_rt_request_cancel(int32_t err_code) {
    wky_task_scope_request_cancel(g_tls_task_scope, err_code);
}

void *wky_rt_freeze_bytes(const void *data, uint64_t size) {
    WkyFault flt = {0};
    WkyAtomicArc *arc = wky_arc_new(data, (size_t)size, NULL, &flt);
    if (!arc) {
        fprintf(stderr, "Whisky: trap: freeze allocation failed (OOM)\n");
        abort();
    }
    return arc;
}

struct WkyMutex {
    pthread_mutex_t mu;
    pthread_cond_t cv;
};

WkyMutex *wky_mutex_new(void) {
    WkyFault flt = {0};
    WkyMutex *m = (WkyMutex *)wky_floor_try_alloc(1, sizeof(WkyMutex), &flt);
    if (!m) {
        fprintf(stderr, "Whisky: trap: mutex allocation failed (OOM)\n");
        abort();
    }
    int status = pthread_mutex_init(&m->mu, NULL);
    if (!status) {
        status = pthread_cond_init(&m->cv, NULL);
        if (status) pthread_mutex_destroy(&m->mu);
    }
    if (status) {
        wky_floor_free(m, sizeof(WkyMutex));
        fprintf(stderr, "Whisky: trap: mutex initialization failed\n");
        abort();
    }
    return m;
}

void wky_mutex_destroy(WkyMutex *mu) {
    if (!mu) return;
    pthread_cond_destroy(&mu->cv);
    pthread_mutex_destroy(&mu->mu);
    wky_floor_free(mu, sizeof(WkyMutex));
}

void wky_mutex_lock(WkyMutex *mu) {
    if (mu) pthread_mutex_lock(&mu->mu);
}

void wky_mutex_unlock(WkyMutex *mu) {
    if (mu) pthread_mutex_unlock(&mu->mu);
}

void wky_mutex_lock_pair(WkyMutex *a, WkyMutex *b) {
    if (!a && !b) return;
    if (!a) { pthread_mutex_lock(&b->mu); return; }
    if (!b || a == b) { pthread_mutex_lock(&a->mu); return; }
    if ((uintptr_t)a < (uintptr_t)b) {
        pthread_mutex_lock(&a->mu);
        pthread_mutex_lock(&b->mu);
    } else {
        pthread_mutex_lock(&b->mu);
        pthread_mutex_lock(&a->mu);
    }
}

void wky_mutex_unlock_pair(WkyMutex *a, WkyMutex *b) {
    if (!a && !b) return;
    if (!a) { pthread_mutex_unlock(&b->mu); return; }
    if (!b || a == b) { pthread_mutex_unlock(&a->mu); return; }
    if ((uintptr_t)a < (uintptr_t)b) {
        pthread_mutex_unlock(&b->mu);
        pthread_mutex_unlock(&a->mu);
    } else {
        pthread_mutex_unlock(&a->mu);
        pthread_mutex_unlock(&b->mu);
    }
}

void wky_mutex_wait(WkyMutex *mu) {
    if (mu) pthread_cond_wait(&mu->cv, &mu->mu);
}

void wky_mutex_notify_all(WkyMutex *mu) {
    if (mu) pthread_cond_broadcast(&mu->cv);
}

/* --- 6. Portable Atomic Wait / Notify Table (zero busy-spin, TSan-clean) --- */
#define WKY_ATOMIC_WAIT_STRIPES 64u

typedef struct {
    _Alignas(64) pthread_mutex_t mu;
    pthread_cond_t cv;
    uint64_t seq;
    uint32_t initialized;
} WkyAtomicWaitStripe;

static pthread_once_t g_atomic_wait_once = PTHREAD_ONCE_INIT;
static WkyAtomicWaitStripe g_atomic_wait_stripes[WKY_ATOMIC_WAIT_STRIPES];

static void atomic_wait_init_once(void) {
    for (uint32_t i = 0; i < WKY_ATOMIC_WAIT_STRIPES; ++i) {
        pthread_mutex_init(&g_atomic_wait_stripes[i].mu, NULL);
        pthread_cond_init(&g_atomic_wait_stripes[i].cv, NULL);
        g_atomic_wait_stripes[i].seq = 0;
        g_atomic_wait_stripes[i].initialized = 1;
    }
}

static WkyAtomicWaitStripe *atomic_wait_stripe(const void *addr) {
    pthread_once(&g_atomic_wait_once, atomic_wait_init_once);
    uintptr_t h = (uintptr_t)addr;
    h ^= h >> 33;
    h *= UINT64_C(0xff51afd7ed558ccd);
    h ^= h >> 33;
    return &g_atomic_wait_stripes[h & (WKY_ATOMIC_WAIT_STRIPES - 1u)];
}

static memory_order map_c11_order(int32_t order) {
    switch (order) {
    case 0: return memory_order_relaxed;
    case 1: return memory_order_acquire;
    case 4: return memory_order_seq_cst;
    default: return memory_order_acquire;
    }
}

static uint64_t atomic_load_bits(const void *addr, uint32_t byte_width, memory_order ord) {
    switch (byte_width) {
    case 1: return (uint64_t)atomic_load_explicit((const _Atomic uint8_t *)addr, ord);
    case 2: return (uint64_t)atomic_load_explicit((const _Atomic uint16_t *)addr, ord);
    case 4: return (uint64_t)atomic_load_explicit((const _Atomic uint32_t *)addr, ord);
    case 8: return atomic_load_explicit((const _Atomic uint64_t *)addr, ord);
    default: return 0;
    }
}

void wky_atomic_wait_bits(const void *addr, uint64_t expected, uint32_t byte_width, int32_t order) {
    if (!addr || (byte_width != 1 && byte_width != 2 && byte_width != 4 && byte_width != 8))
        return;
    memory_order ord = map_c11_order(order);
    if (atomic_load_bits(addr, byte_width, ord) != expected) return;
    WkyAtomicWaitStripe *st = atomic_wait_stripe(addr);
    for (;;) {
        pthread_mutex_lock(&st->mu);
        atomic_thread_fence(memory_order_seq_cst);
        if (atomic_load_bits(addr, byte_width, ord) != expected) {
            pthread_mutex_unlock(&st->mu);
            return;
        }
        uint64_t observed = st->seq;
        while (st->seq == observed)
            pthread_cond_wait(&st->cv, &st->mu);
        pthread_mutex_unlock(&st->mu);
    }
}

#if defined(__clang__)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Watomic-alignment"
#endif
#if defined(__has_feature)
#define WKY_HAS_TSAN __has_feature(thread_sanitizer)
#else
#define WKY_HAS_TSAN 0
#endif
#if defined(__SANITIZE_THREAD__) || WKY_HAS_TSAN
#define WKY_TSAN_ACTIVE 1
#else
#define WKY_TSAN_ACTIVE 0
#endif

static unsigned __int128 atomic_load_bits128(const void *addr, memory_order ord) {
#if defined(__x86_64__) && !WKY_TSAN_ACTIVE
    /* Both GCC and Clang emit calls to libatomic (__atomic_load_16) for 16-byte
     * __atomic_load when -mcx16 is omitted; emit lock cmpxchg16b directly so
     * runtime object files link cleanly without libatomic on x86-64. */
    (void)ord;
    uint64_t lo = 0, hi = 0;
    __asm__ __volatile__(
        "lock cmpxchg16b %2"
        : "+a"(lo), "+d"(hi), "+m"(*(volatile unsigned __int128 *)(uintptr_t)addr)
        : "b"((uint64_t)0), "c"((uint64_t)0)
        : "cc", "memory");
    return ((unsigned __int128)hi << 64) | (unsigned __int128)lo;
#else
    unsigned __int128 out = 0;
    __atomic_load((const unsigned __int128 *)addr, &out, (int)ord);
    return out;
#endif
}
#if defined(__clang__)
#pragma clang diagnostic pop
#endif

void wky_atomic_wait_bits128(const void *addr, unsigned __int128 expected, int32_t order) {
    if (!addr) return;
    memory_order ord = map_c11_order(order);
    if (atomic_load_bits128(addr, ord) != expected) return;
    WkyAtomicWaitStripe *st = atomic_wait_stripe(addr);
    for (;;) {
        pthread_mutex_lock(&st->mu);
        atomic_thread_fence(memory_order_seq_cst);
        if (atomic_load_bits128(addr, ord) != expected) {
            pthread_mutex_unlock(&st->mu);
            return;
        }
        uint64_t observed = st->seq;
        while (st->seq == observed)
            pthread_cond_wait(&st->cv, &st->mu);
        pthread_mutex_unlock(&st->mu);
    }
}

void wky_atomic_notify_one(const void *addr) {
    if (!addr) return;
    atomic_thread_fence(memory_order_seq_cst);
    WkyAtomicWaitStripe *st = atomic_wait_stripe(addr);
    pthread_mutex_lock(&st->mu);
    st->seq++;
    pthread_cond_broadcast(&st->cv);
    pthread_mutex_unlock(&st->mu);
}

void wky_atomic_notify_all(const void *addr) {
    wky_atomic_notify_one(addr);
}
