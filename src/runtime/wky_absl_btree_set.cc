/* SPDX-License-Identifier: Apache-2.0 */
#include "wky_absl_adapter.h"
#include "wky_absl_alloc.hpp"
#include "absl/container/btree_set.h"

#include <functional>
#include <new>

using WkyBtreeSetImpl = absl::btree_set<
    uint64_t, std::less<uint64_t>, WkyAbseilAllocator<uint64_t>>;

struct WkyAbslBtreeSet {
    WkyBtreeSetImpl set;
    WkyColAllocCtx *ctx;
    uint64_t provider_id;

    explicit WkyAbslBtreeSet(WkyColAllocCtx *c)
        : set(std::less<uint64_t>{}, WkyAbseilAllocator<uint64_t>(c)),
          ctx(c),
          provider_id(wky_col_ctx_provider_id(c)) {}
};

extern "C" {

int32_t wky_absl_btree_set_create(WkyColAllocCtx *ctx, WkyAbslBtreeSet **out_set) {
    if (!ctx || !out_set) return WKY_COL_ERR_INVALID_ARG;
    *out_set = nullptr;
    wky_col_ctx_clear_error(ctx);
    void *mem = wky_col_ctx_alloc(ctx, sizeof(WkyAbslBtreeSet), alignof(WkyAbslBtreeSet));
    if (!mem) return wky_col_ctx_take_error(ctx);
    try {
        *out_set = ::new (mem) WkyAbslBtreeSet(ctx);
        return WKY_COL_OK;
    } catch (const std::bad_alloc &) {
        int32_t err = wky_col_ctx_take_error(ctx);
        wky_col_ctx_free(ctx, mem, sizeof(WkyAbslBtreeSet), alignof(WkyAbslBtreeSet));
        return err;
    }
}

int32_t wky_absl_btree_set_destroy(WkyAbslBtreeSet *st, WkyColAllocCtx *ctx) {
    if (!st) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(st->ctx, st->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    st->~WkyAbslBtreeSet();
    wky_col_ctx_free(ctx, st, sizeof(WkyAbslBtreeSet), alignof(WkyAbslBtreeSet));
    return WKY_COL_OK;
}

uint64_t wky_absl_btree_set_count(const WkyAbslBtreeSet *st) {
    return st ? static_cast<uint64_t>(st->set.size()) : 0;
}

int32_t wky_absl_btree_set_clear(WkyAbslBtreeSet *st, WkyColAllocCtx *ctx) {
    if (!st) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(st->ctx, st->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    st->set.clear();
    return WKY_COL_OK;
}

int32_t wky_absl_btree_set_insert(WkyAbslBtreeSet *st, WkyColAllocCtx *ctx,
                                  uint64_t key, int32_t *out_inserted) {
    if (!st) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(st->ctx, st->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    wky_col_ctx_clear_error(ctx);
    try {
        auto res = st->set.insert(key);
        if (out_inserted) *out_inserted = res.second ? 1 : 0;
        return WKY_COL_OK;
    } catch (const std::bad_alloc &) {
        return wky_col_ctx_take_error(ctx);
    }
}

int32_t wky_absl_btree_set_contains(const WkyAbslBtreeSet *st, uint64_t key) {
    if (!st) return 0;
    return st->set.contains(key) ? 1 : 0;
}

int32_t wky_absl_btree_set_delete(WkyAbslBtreeSet *st, WkyColAllocCtx *ctx, uint64_t key) {
    if (!st) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(st->ctx, st->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    return st->set.erase(key) > 0 ? WKY_COL_OK : WKY_COL_ERR_NOT_FOUND;
}

int32_t wky_absl_btree_set_iter_next(const WkyAbslBtreeSet *st, int32_t *io_started,
                                     uint64_t *io_last_key, uint64_t *out_key) {
    if (!st || !io_started || !io_last_key || !out_key) return WKY_COL_ERR_INVALID_ARG;
    auto it = (*io_started == 0) ? st->set.begin() : st->set.upper_bound(*io_last_key);
    if (it == st->set.end()) return WKY_COL_ERR_NOT_FOUND;
    *io_started = 1;
    *io_last_key = *it;
    *out_key = *it;
    return WKY_COL_OK;
}

int32_t wky_absl_btree_set_cursor_next(const WkyAbslBtreeSet *s, uint64_t *io_pos,
                                       int32_t *io_started, uint64_t *io_key, uint64_t *out_key) {
    if (!s || !io_pos || !io_started || !io_key || !out_key)
        return WKY_COL_ERR_INVALID_ARG;
    uint64_t st = (*io_started == 0) ? 0 : (*io_pos == 0 ? 1 : *io_pos);
    if (st == 3) return WKY_COL_ERR_NOT_FOUND;
    auto it = s->set.end();
    if (st == 0) it = s->set.begin();
    else if (st == 1) it = s->set.upper_bound(*io_key);
    else if (st == 2) it = s->set.lower_bound(*io_key);
    else return WKY_COL_ERR_INVALID_ARG;
    if (it == s->set.end()) {
        *io_pos = 3;
        *io_started = 1;
        return WKY_COL_ERR_NOT_FOUND;
    }
    *io_pos = 1;
    *io_started = 1;
    *io_key = *it;
    *out_key = *it;
    return WKY_COL_OK;
}

int32_t wky_absl_btree_set_cursor_prev(const WkyAbslBtreeSet *s, uint64_t *io_pos,
                                       int32_t *io_started, uint64_t *io_key, uint64_t *out_key) {
    if (!s || !io_pos || !io_started || !io_key || !out_key)
        return WKY_COL_ERR_INVALID_ARG;
    uint64_t st = (*io_started == 0) ? 0 : (*io_pos == 0 ? 1 : *io_pos);
    if (st == 0) return WKY_COL_ERR_NOT_FOUND;
    auto it = s->set.end();
    if (st == 3) {
        if (s->set.empty()) { *io_pos = 0; *io_started = 0; return WKY_COL_ERR_NOT_FOUND; }
        it = s->set.end();
        --it;
    } else if (st == 1) {
        it = s->set.lower_bound(*io_key);
        if (it == s->set.end()) {
            if (s->set.empty()) { *io_pos = 0; *io_started = 0; return WKY_COL_ERR_NOT_FOUND; }
            --it;
        } else if (*io_key < *it) {
            if (it == s->set.begin()) { *io_pos = 0; *io_started = 0; return WKY_COL_ERR_NOT_FOUND; }
            --it;
        }
    } else if (st == 2) {
        it = s->set.lower_bound(*io_key);
        if (it == s->set.begin()) { *io_pos = 0; *io_started = 0; return WKY_COL_ERR_NOT_FOUND; }
        --it;
    } else {
        return WKY_COL_ERR_INVALID_ARG;
    }
    *io_pos = 2;
    *io_started = 1;
    *io_key = *it;
    *out_key = *it;
    return WKY_COL_OK;
}

} /* extern "C" */
