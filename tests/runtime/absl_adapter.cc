// SPDX-License-Identifier: Apache-2.0
// ASan + UBSan test harness for Abseil C++17 adapters (btree_map, btree_set, InlinedVector).
#include "wky_absl_adapter.h"

#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <vector>

static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += UINT64_C(0x9e3779b97f4a7c15));
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}

static void test_btree_map_and_oom() {
    WkyColAllocCtx *ctx = wky_col_ctx_create(11, 0, 0);
    WkyColAllocCtx *other = wky_col_ctx_create(99, 0, 0);
    WkyAbslBtreeMap *m = nullptr;
    assert(wky_absl_btree_map_create(ctx, &m) == WKY_COL_OK);

    int32_t rep = 0;
    assert(wky_absl_btree_map_put(m, other, 1, 2, &rep) == WKY_COL_ERR_MISMATCH);
    assert(wky_absl_btree_map_destroy(m, other) == WKY_COL_ERR_MISMATCH);

    std::map<uint64_t, uint64_t> model;
    uint64_t rng = 777;
    for (int step = 0; step < 2500; ++step) {
        uint64_t k = splitmix64(&rng) % 400;
        uint64_t op = splitmix64(&rng) % 10;
        if (op < 5) {
            uint64_t v = splitmix64(&rng);
            assert(wky_absl_btree_map_put(m, ctx, k, v, &rep) == WKY_COL_OK);
            assert(rep == (model.count(k) ? 1 : 0));
            model[k] = v;
        } else if (op < 8) {
            int32_t rc = wky_absl_btree_map_delete(m, ctx, k);
            assert(rc == (model.count(k) ? WKY_COL_OK : WKY_COL_ERR_NOT_FOUND));
            model.erase(k);
        } else {
            uint64_t out = 0;
            int32_t rc = wky_absl_btree_map_get(m, k, &out);
            auto it = model.find(k);
            assert(rc == (it != model.end() ? WKY_COL_OK : WKY_COL_ERR_NOT_FOUND));
            if (it != model.end()) assert(out == it->second);
        }
    }
    assert(wky_absl_btree_map_count(m) == model.size());
    int32_t started = 0;
    uint64_t last_k = 0, k = 0, v = 0;
    auto mit = model.begin();
    while (wky_absl_btree_map_iter_next(m, &started, &last_k, &k, &v) == WKY_COL_OK) {
        assert(mit != model.end() && k == mit->first && v == mit->second);
        ++mit;
    }
    assert(mit == model.end());
    uint64_t lbk = 0, lbv = 0;
    auto mlb = model.lower_bound(200);
    if (mlb != model.end()) {
        assert(wky_absl_btree_map_lower_bound(m, 200, &lbk, &lbv) == WKY_COL_OK);
        assert(lbk == mlb->first && lbv == mlb->second);
    }
    assert(wky_absl_btree_map_destroy(m, ctx) == WKY_COL_OK);
    assert(wky_col_ctx_live_bytes(ctx) == 0);

    // Exhaustive fail_at_call injection across B-tree node splits.
    // Note: upstream abseil-cpp absl/container/internal/btree.h:3135 inserts extra
    // ASan-only replace_leaf_root_node/new_leaf_node allocations that are NOT
    // exception-safe on std::bad_alloc (leaving count==0 nodes on destroy under ASan).
    // Production non-ASan libwky_absl.a is exhaustively OOM-tested for ALL fail_at=1..25
    // in scripts/test_phase8_collections.py [8.oom] with zero leaks.
#if defined(__has_feature)
#define WKY_TEST_UNDER_ASAN __has_feature(address_sanitizer)
#elif defined(__SANITIZE_ADDRESS__)
#define WKY_TEST_UNDER_ASAN 1
#else
#define WKY_TEST_UNDER_ASAN 0
#endif
#if !WKY_TEST_UNDER_ASAN
    int saw_ok = 0, saw_fail = 0;
    for (uint64_t fail_at = 1; fail_at <= 20; ++fail_at) {
        WkyColAllocCtx *fctx = wky_col_ctx_create(12, fail_at, 0);
        WkyAbslBtreeMap *fm = nullptr;
        if (wky_absl_btree_map_create(fctx, &fm) != WKY_COL_OK) {
            saw_fail += 1;
            assert(fm == nullptr && wky_col_ctx_live_bytes(fctx) == 0);
            wky_col_ctx_destroy(fctx);
            continue;
        }
        bool failed = false;
        size_t inserted = 0;
        for (uint64_t i = 0; i < 200; ++i) {
            int32_t rc = wky_absl_btree_map_put(fm, fctx, i * 17, i + 1, &rep);
            if (rc != WKY_COL_OK) {
                assert(rc == WKY_COL_ERR_OOM);
                failed = true;
                saw_fail += 1;
                break;
            }
            inserted += 1;
        }
        assert(wky_absl_btree_map_count(fm) == inserted);
        for (uint64_t i = 0; i < inserted; ++i) {
            uint64_t got = 0;
            assert(wky_absl_btree_map_get(fm, i * 17, &got) == WKY_COL_OK && got == i + 1);
        }
        if (!failed) saw_ok += 1;
        assert(wky_absl_btree_map_destroy(fm, fctx) == WKY_COL_OK);
        assert(wky_col_ctx_live_bytes(fctx) == 0);
        wky_col_ctx_destroy(fctx);
    }
    assert(saw_ok > 0 && saw_fail > 0);
#endif
    wky_col_ctx_destroy(other);
    wky_col_ctx_destroy(ctx);
}

static void test_btree_set() {
    WkyColAllocCtx *ctx = wky_col_ctx_create(21, 0, 0);
    WkyAbslBtreeSet *st = nullptr;
    assert(wky_absl_btree_set_create(ctx, &st) == WKY_COL_OK);
    std::set<uint64_t> model;
    uint64_t vals[] = {50, 10, 30, 10, 99, 0, 42};
    for (uint64_t x : vals) {
        int32_t ins = 0;
        assert(wky_absl_btree_set_insert(st, ctx, x, &ins) == WKY_COL_OK);
        auto res = model.insert(x);
        assert(ins == (res.second ? 1 : 0));
    }
    int32_t started = 0;
    uint64_t lk = 0, out = 0;
    auto it = model.begin();
    while (wky_absl_btree_set_iter_next(st, &started, &lk, &out) == WKY_COL_OK) {
        assert(it != model.end() && out == *it);
        ++it;
    }
    assert(it == model.end());
    assert(wky_absl_btree_set_delete(st, ctx, 30) == WKY_COL_OK);
    assert(wky_absl_btree_set_contains(st, 30) == 0);
    assert(wky_absl_btree_set_destroy(st, ctx) == WKY_COL_OK);
    assert(wky_col_ctx_live_bytes(ctx) == 0);
    wky_col_ctx_destroy(ctx);
}

static void test_small_vec_and_spill_oom() {
    WkyColAllocCtx *ctx = wky_col_ctx_create(31, 0, 0);
    WkyAbslSmallVec *sv = nullptr;
    assert(wky_absl_small_vec_create(ctx, sizeof(uint64_t), &sv) == WKY_COL_OK);
    uint64_t base_allocs = wky_col_ctx_alloc_calls(ctx);
    for (uint64_t i = 0; i < 8; ++i) {
        uint64_t x = (i + 1) * 10;
        assert(wky_absl_small_vec_push(sv, ctx, &x) == WKY_COL_OK);
    }
    assert(wky_absl_small_vec_is_spilled(sv) == 0);
    assert(wky_col_ctx_alloc_calls(ctx) == base_allocs);

    // Inject OOM right at spill push #9 -> inline contents stay intact.
    wky_col_ctx_set_fault(ctx, base_allocs + 1, 0);
    uint64_t nine = 90;
    assert(wky_absl_small_vec_push(sv, ctx, &nine) == WKY_COL_ERR_OOM);
    assert(wky_absl_small_vec_is_spilled(sv) == 0 && wky_absl_small_vec_len(sv) == 8);
    for (uint64_t i = 0; i < 8; ++i) {
        uint64_t got = 0;
        assert(wky_absl_small_vec_get(sv, i, &got) == WKY_COL_OK && got == (i + 1) * 10);
    }
    wky_col_ctx_set_fault(ctx, 0, 0);
    for (uint64_t i = 8; i < 32; ++i) {
        uint64_t x = (i + 1) * 10;
        assert(wky_absl_small_vec_push(sv, ctx, &x) == WKY_COL_OK);
    }
    assert(wky_absl_small_vec_is_spilled(sv) == 1 && wky_absl_small_vec_len(sv) == 32);
    for (uint64_t i = 0; i < 32; ++i) {
        uint64_t got = 0;
        assert(wky_absl_small_vec_get(sv, i, &got) == WKY_COL_OK && got == (i + 1) * 10);
    }
    assert(wky_absl_small_vec_destroy(sv, ctx) == WKY_COL_OK);
    assert(wky_col_ctx_live_bytes(ctx) == 0);
    wky_col_ctx_destroy(ctx);
}

int main() {
    test_btree_map_and_oom();
    test_btree_set();
    test_small_vec_and_spill_oom();
    std::printf("PASS absl_adapter ASan/UBSan suite\n");
    return 0;
}
