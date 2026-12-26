/* SPDX-License-Identifier: Apache-2.0 */
/* Comprehensive ASan + UBSan test harness for split Kama C11 archive members. */
#include "wky_kama_adapter.h"

#include <assert.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint64_t key;
    uint64_t val;
    int used;
} RefSlot;

static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += UINT64_C(0x9e3779b97f4a7c15));
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}

static void check_u64_model(const WkyKamaU64Map *m, const RefSlot *ref, size_t nref) {
    size_t expected_count = 0;
    for (size_t i = 0; i < nref; ++i) {
        uint64_t v = 0;
        int32_t rc = wky_kama_u64_map_get(m, ref[i].key, &v);
        if (ref[i].used) {
            expected_count += 1;
            assert(rc == WKY_COL_OK);
            assert(v == ref[i].val);
            assert(wky_kama_u64_map_contains(m, ref[i].key) == 1);
        } else {
            assert(rc == WKY_COL_ERR_NOT_FOUND);
            assert(wky_kama_u64_map_contains(m, ref[i].key) == 0);
        }
    }
    assert(wky_kama_u64_map_count(m) == expected_count);
    uint64_t cur = 0, k = 0, v = 0, seen = 0;
    while (wky_kama_u64_map_iter_next(m, &cur, &k, &v) == WKY_COL_OK) {
        int found = 0;
        for (size_t i = 0; i < nref; ++i) {
            if (ref[i].used && ref[i].key == k) {
                assert(ref[i].val == v);
                found = 1;
                break;
            }
        }
        assert(found);
        seen += 1;
    }
    assert(seen == expected_count);
}

static void test_u64_map_and_set(void) {
    _Alignas(16) unsigned char buf[WKY_COL_CTX_STORAGE_BYTES];
    WkyColAllocCtx *ctx = NULL;
    assert(wky_col_ctx_size() <= WKY_COL_CTX_STORAGE_BYTES);
    assert(wky_col_ctx_init(buf, sizeof(buf), 101, 0, 0, &ctx) == WKY_COL_OK);

    WkyKamaU64Map *m = NULL;
    assert(wky_kama_u64_map_create(ctx, 0, 0x123456789abcdef0ULL, &m) == WKY_COL_OK);
    WkyColAllocCtx *other = wky_col_ctx_create(999, 0, 0);
    assert(other != NULL);
    int32_t rep = 0;
    assert(wky_kama_u64_map_put(m, other, 1, 2, &rep) == WKY_COL_ERR_MISMATCH);
    assert(wky_kama_u64_map_delete(m, other, 1) == WKY_COL_ERR_MISMATCH);
    assert(wky_kama_u64_map_destroy(m, other) == WKY_COL_ERR_MISMATCH);

    enum { NREF = 256 };
    RefSlot ref[NREF];
    memset(ref, 0, sizeof(ref));
    for (size_t i = 0; i < NREF; ++i) {
        ref[i].key = (i < 64) ? (uint64_t)(i * 1024 + 7) : ((uint64_t)i << 32) ^ (uint64_t)(i * 2654435761U);
    }
    uint64_t rng = 42;
    for (int step = 0; step < 3000; ++step) {
        size_t idx = (size_t)(splitmix64(&rng) % NREF);
        uint64_t op = splitmix64(&rng) % 10;
        if (op < 5) {
            uint64_t val = splitmix64(&rng);
            int32_t replaced = -1;
            assert(wky_kama_u64_map_put(m, ctx, ref[idx].key, val, &replaced) == WKY_COL_OK);
            assert(replaced == ref[idx].used);
            ref[idx].used = 1;
            ref[idx].val = val;
        } else if (op < 8) {
            int32_t rc = wky_kama_u64_map_delete(m, ctx, ref[idx].key);
            assert(rc == (ref[idx].used ? WKY_COL_OK : WKY_COL_ERR_NOT_FOUND));
            ref[idx].used = 0;
        } else {
            uint64_t out = 0;
            int32_t rc = wky_kama_u64_map_get(m, ref[idx].key, &out);
            assert(rc == (ref[idx].used ? WKY_COL_OK : WKY_COL_ERR_NOT_FOUND));
            if (ref[idx].used) assert(out == ref[idx].val);
        }
        if ((step % 250) == 0) check_u64_model(m, ref, NREF);
    }
    check_u64_model(m, ref, NREF);
    assert(wky_kama_u64_map_compact(m, ctx) == WKY_COL_OK);
    check_u64_model(m, ref, NREF);
    assert(wky_kama_u64_map_shrink_to_fit(m, ctx) == WKY_COL_OK);
    check_u64_model(m, ref, NREF);

    uint64_t est = wky_kama_u64_map_estimate_bytes(1024);
    assert(est > 0);
    assert(wky_kama_u64_map_reserve(m, ctx, 1024) == WKY_COL_OK);
    assert(wky_kama_u64_map_allocated_bytes(m) == est);
    assert(wky_kama_u64_map_estimate_bytes(UINT64_MAX) == 0);
    assert(wky_kama_u64_map_reserve(m, ctx, UINT64_MAX) == WKY_COL_ERR_SIZE_OVERFLOW);

    assert(wky_kama_u64_map_clear(m, ctx) == WKY_COL_OK);
    assert(wky_kama_u64_map_count(m) == 0);
    assert(wky_kama_u64_map_shrink_to_fit(m, ctx) == WKY_COL_OK);
    assert(wky_kama_u64_map_allocated_bytes(m) == 0);
    assert(wky_kama_u64_map_destroy(m, ctx) == WKY_COL_OK);
    assert(wky_col_ctx_live_bytes(ctx) == 0);

    WkyKamaU64Set *s = NULL;
    assert(wky_kama_u64_set_create(ctx, 16, 77, &s) == WKY_COL_OK);
    int32_t ins = 0;
    assert(wky_kama_u64_set_insert(s, ctx, 10, &ins) == WKY_COL_OK && ins == 1);
    assert(wky_kama_u64_set_insert(s, ctx, 10, &ins) == WKY_COL_OK && ins == 0);
    assert(wky_kama_u64_set_insert(s, ctx, 20, &ins) == WKY_COL_OK && ins == 1);
    assert(wky_kama_u64_set_contains(s, 10) == 1);
    assert(wky_kama_u64_set_delete(s, ctx, 10) == WKY_COL_OK);
    assert(wky_kama_u64_set_delete(s, ctx, 10) == WKY_COL_ERR_NOT_FOUND);
    assert(wky_kama_u64_set_count(s) == 1);
    uint64_t scur = 0, sk = 0;
    assert(wky_kama_u64_set_iter_next(s, &scur, &sk) == WKY_COL_OK && sk == 20);
    assert(wky_kama_u64_set_iter_next(s, &scur, &sk) == WKY_COL_ERR_NOT_FOUND);
    assert(wky_kama_u64_set_destroy(s, ctx) == WKY_COL_OK);
    assert(wky_col_ctx_live_bytes(ctx) == 0);
    wky_col_ctx_destroy(other);
}

static void test_bytes_map_copy_keys_and_oom(void) {
    WkyColAllocCtx *ctx = wky_col_ctx_create(202, 0, 0);
    WkyKamaBytesMap *m = NULL;
    assert(wky_kama_bytes_map_create(ctx, 0, 55, &m) == WKY_COL_OK);

    int32_t rep = 0;
    assert(wky_kama_bytes_map_put(m, ctx, NULL, 0, 111, &rep) == WKY_COL_OK && rep == 0);
    assert(wky_kama_bytes_map_put(m, ctx, (const uint8_t *)"", 0, 222, &rep) == WKY_COL_OK && rep == 1);
    uint64_t v = 0;
    assert(wky_kama_bytes_map_get(m, NULL, 0, &v) == WKY_COL_OK && v == 222);
    assert(wky_kama_bytes_map_put(m, ctx, NULL, 5, 1, &rep) == WKY_COL_ERR_INVALID_ARG);
    assert(wky_kama_bytes_map_put(m, ctx, (const uint8_t *)"x", (uint64_t)UINT32_MAX + 1ULL, 1, &rep) == WKY_COL_ERR_INVALID_ARG);

    uint8_t scratch[4096];
    size_t lens[] = {1, 8, 9, 15, 16, 17, 32, 64, 1500, 4096};
    for (size_t i = 0; i < sizeof(lens) / sizeof(lens[0]); ++i) {
        memset(scratch, 0x41 + (int)i, lens[i]);
        scratch[0] = 0;
        if (lens[i] > 2) scratch[lens[i] / 2] = 0;
        assert(wky_kama_bytes_map_put(m, ctx, scratch, lens[i], 1000 + i, &rep) == WKY_COL_OK && rep == 0);
        memset(scratch, 0xFE, lens[i]);
    }
    for (size_t i = 0; i < sizeof(lens) / sizeof(lens[0]); ++i) {
        memset(scratch, 0x41 + (int)i, lens[i]);
        scratch[0] = 0;
        if (lens[i] > 2) scratch[lens[i] / 2] = 0;
        assert(wky_kama_bytes_map_get(m, scratch, lens[i], &v) == WKY_COL_OK && v == 1000 + i);
    }

    uint64_t cur = 0, klen = 0;
    uint8_t tiny[4];
    int saw_too_small = 0;
    size_t iter_count = 0;
    for (;;) {
        int32_t rc = wky_kama_bytes_map_iter_next(m, &cur, tiny, sizeof(tiny), &klen, &v);
        if (rc == WKY_COL_ERR_NOT_FOUND) break;
        if (rc == WKY_COL_ERR_BUFFER_TOO_SMALL) {
            saw_too_small = 1;
            uint8_t big[4096];
            uint64_t klen2 = 0, v2 = 0;
            assert(wky_kama_bytes_map_iter_next(m, &cur, big, sizeof(big), &klen2, &v2) == WKY_COL_OK);
            assert(klen2 == klen);
        } else {
            assert(rc == WKY_COL_OK);
        }
        iter_count += 1;
    }
    assert(saw_too_small == 1 && iter_count == wky_kama_bytes_map_count(m));
    assert(wky_kama_bytes_map_destroy(m, ctx) == WKY_COL_OK);
    assert(wky_col_ctx_live_bytes(ctx) == 0);

    WkyKamaBytesMap *sm = NULL;
    assert(wky_kama_bytes_map_create_siphash(ctx, 8, 9, 0x0123456789abcdefULL, 0xfedcba9876543210ULL, &sm) == WKY_COL_OK);
    const uint8_t *sk = (const uint8_t *)"adversarial_middle_diff_0123456789";
    assert(wky_kama_bytes_map_put(sm, ctx, sk, 34, 777, &rep) == WKY_COL_OK);
    assert(wky_kama_bytes_map_get(sm, sk, 34, &v) == WKY_COL_OK && v == 777);
    assert(wky_kama_bytes_map_destroy(sm, ctx) == WKY_COL_OK);

    WkyKamaBytesSet *bs = NULL;
    assert(wky_kama_bytes_set_create(ctx, 0, 12, &bs) == WKY_COL_OK);
    int32_t ins = 0;
    const uint8_t *longk = (const uint8_t *)"long_set_key_over_16_bytes!";
    assert(wky_kama_bytes_set_insert(bs, ctx, longk, 27, &ins) == WKY_COL_OK && ins == 1);
    assert(wky_kama_bytes_set_contains(bs, longk, 27) == 1);
    assert(wky_kama_bytes_set_delete(bs, ctx, longk, 27) == WKY_COL_OK);
    assert(wky_kama_bytes_set_contains(bs, longk, 27) == 0);
    assert(wky_kama_bytes_set_destroy(bs, ctx) == WKY_COL_OK);

    int saw_ok = 0, saw_fail = 0;
    for (uint64_t fail_at = 1; fail_at <= 60; ++fail_at) {
        WkyColAllocCtx *fctx = wky_col_ctx_create(303, fail_at, 0);
        WkyKamaBytesMap *fm = NULL;
        int32_t rc = wky_kama_bytes_map_create(fctx, 0, 1, &fm);
        if (rc != WKY_COL_OK) {
            saw_fail += 1;
            assert(fm == NULL && wky_col_ctx_live_bytes(fctx) == 0);
            wky_col_ctx_destroy(fctx);
            continue;
        }
        int failed = 0;
        size_t inserted = 0;
        for (size_t i = 0; i < 40; ++i) {
            uint8_t kbuf[24];
            memset(kbuf, 'a' + (int)(i % 26), sizeof(kbuf));
            kbuf[10] = (uint8_t)i;
            kbuf[23] = (uint8_t)(i >> 1);
            rc = wky_kama_bytes_map_put(fm, fctx, kbuf, sizeof(kbuf), 500 + i, &rep);
            if (rc != WKY_COL_OK) {
                failed = 1;
                saw_fail += 1;
                assert(rc == WKY_COL_ERR_OOM);
                if (inserted > 0) {
                    uint8_t oldk[24];
                    memset(oldk, 'a', sizeof(oldk));
                    oldk[10] = 0; oldk[23] = 0;
                    assert(wky_kama_bytes_map_put(fm, fctx, oldk, sizeof(oldk), 9999, &rep) == WKY_COL_OK && rep == 1);
                }
                break;
            }
            inserted += 1;
        }
        assert(wky_kama_bytes_map_count(fm) == inserted);
        for (size_t i = 0; i < inserted; ++i) {
            uint8_t kbuf[24];
            memset(kbuf, 'a' + (int)(i % 26), sizeof(kbuf));
            kbuf[10] = (uint8_t)i;
            kbuf[23] = (uint8_t)(i >> 1);
            uint64_t got = 0;
            assert(wky_kama_bytes_map_get(fm, kbuf, sizeof(kbuf), &got) == WKY_COL_OK);
            assert(got == ((failed && i == 0) ? 9999 : (500 + i)));
        }
        if (!failed) saw_ok += 1;
        assert(wky_kama_bytes_map_destroy(fm, fctx) == WKY_COL_OK);
        assert(wky_col_ctx_live_bytes(fctx) == 0 && wky_col_ctx_reserved_bytes(fctx) == 0);
        wky_col_ctx_destroy(fctx);
    }
    assert(saw_ok > 0 && saw_fail > 0);

    WkyColAllocCtx *bctx = wky_col_ctx_create(304, 0, 512);
    WkyKamaU64Map *bm = NULL;
    assert(wky_kama_u64_map_create(bctx, 0, 1, &bm) == WKY_COL_OK);
    int hit_limit = 0;
    size_t bcount = 0;
    for (size_t i = 0; i < 64; ++i) {
        int32_t rc = wky_kama_u64_map_put(bm, bctx, i, i * 3 + 1, &rep);
        if (rc == WKY_COL_ERR_LIMIT) { hit_limit = 1; break; }
        assert(rc == WKY_COL_OK);
        bcount += 1;
    }
    assert(hit_limit == 1);
    for (size_t i = 0; i < bcount; ++i) {
        uint64_t got = 0;
        assert(wky_kama_u64_map_get(bm, i, &got) == WKY_COL_OK && got == i * 3 + 1);
    }
    assert(wky_kama_u64_map_destroy(bm, bctx) == WKY_COL_OK);
    assert(wky_col_ctx_live_bytes(bctx) == 0);
    wky_col_ctx_destroy(bctx);
    wky_col_ctx_destroy(ctx);
}

static void test_f64_canonical_keys(void) {
    WkyColAllocCtx *ctx = wky_col_ctx_create(404, 0, 0);
    WkyKamaF64Map *m = NULL;
    assert(wky_kama_f64_map_create(ctx, 0, 1, &m) == WKY_COL_OK);
    int32_t rep = 0;
    uint64_t v = 0;
    assert(wky_kama_f64_map_put(m, ctx, -0.0, 42, &rep) == WKY_COL_OK && rep == 0);
    assert(wky_kama_f64_map_get(m, +0.0, &v) == WKY_COL_OK && v == 42);
    assert(wky_kama_f64_map_put(m, ctx, +0.0, 99, &rep) == WKY_COL_OK && rep == 1);
    assert(wky_kama_f64_map_count(m) == 1);
    assert(wky_kama_f64_map_put(m, ctx, NAN, 1, &rep) == WKY_COL_ERR_INVALID_ARG);
    assert(wky_kama_f64_map_get(m, NAN, &v) == WKY_COL_ERR_INVALID_ARG);
    assert(wky_kama_f64_map_delete(m, ctx, -0.0) == WKY_COL_OK);
    assert(wky_kama_f64_map_count(m) == 0);
    assert(wky_kama_f64_map_destroy(m, ctx) == WKY_COL_OK);
    assert(wky_col_ctx_live_bytes(ctx) == 0);
    wky_col_ctx_destroy(ctx);
}

typedef struct {
    uint64_t drops[64];
    size_t n;
    WkyKamaOwnedU64Map *map;
    WkyColAllocCtx *ctx;
    int32_t reentry_put_rc;
    int32_t reentry_del_rc;
    int32_t reentry_destroy_rc;
    uint64_t last_visited;
} OwnedAudit;

static void audit_drop(void *p, uint64_t h) {
    OwnedAudit *a = (OwnedAudit *)p;
    assert(a->n < 64);
    a->drops[a->n++] = h;
    if (a->map && a->n == 1) {
        int32_t rep = 0;
        a->reentry_put_rc = wky_kama_owned_map_put(a->map, a->ctx, 999, 999, &rep);
        a->reentry_destroy_rc = wky_kama_owned_map_destroy(a->map, a->ctx);
    }
}

static void audit_visit(void *p, uint64_t h) {
    OwnedAudit *a = (OwnedAudit *)p;
    a->last_visited = h;
    a->reentry_del_rc = wky_kama_owned_map_delete(a->map, a->ctx, 1);
}

static void test_owned_map_exact_once_and_reentrancy(void) {
    WkyColAllocCtx *ctx = wky_col_ctx_create(505, 0, 0);
    OwnedAudit audit;
    memset(&audit, 0, sizeof(audit));
    audit.ctx = ctx;

    WkyKamaOwnedU64Map *m = NULL;
    assert(wky_kama_owned_map_create(ctx, 4, 3, audit_drop, &audit, &m) == WKY_COL_OK);
    audit.map = m;

    int32_t rep = 0;
    assert(wky_kama_owned_map_put(m, ctx, 1, 100, &rep) == WKY_COL_OK && rep == 0);
    assert(wky_kama_owned_map_put(m, ctx, 2, 200, &rep) == WKY_COL_OK && rep == 0);
    assert(wky_kama_owned_map_put(m, ctx, 3, 300, &rep) == WKY_COL_OK && rep == 0);
    assert(wky_kama_owned_map_put(m, ctx, 1, 101, &rep) == WKY_COL_OK && rep == 1);
    assert(audit.n == 1 && audit.drops[0] == 100);
    assert(audit.reentry_put_rc == WKY_COL_ERR_REENTERED);
    assert(audit.reentry_destroy_rc == WKY_COL_ERR_REENTERED);

    assert(wky_kama_owned_map_visit(m, 1, audit_visit, &audit) == WKY_COL_OK);
    assert(audit.last_visited == 101 && audit.reentry_del_rc == WKY_COL_ERR_REENTERED);

    wky_col_ctx_set_fault(ctx, wky_col_ctx_alloc_calls(ctx) + 1, 0);
    assert(wky_kama_owned_map_reserve(m, ctx, 128) == WKY_COL_ERR_OOM);
    assert(audit.n == 1);
    wky_col_ctx_set_fault(ctx, 0, 0);

    uint64_t taken = 0;
    assert(wky_kama_owned_map_take_remove(m, ctx, 2, &taken) == WKY_COL_OK && taken == 200);
    assert(audit.n == 1);
    assert(wky_kama_owned_map_delete(m, ctx, 3) == WKY_COL_OK);
    assert(audit.n == 2 && audit.drops[1] == 300);
    assert(wky_kama_owned_map_destroy(m, ctx) == WKY_COL_OK);
    assert(audit.n == 3 && audit.drops[2] == 101);
    assert(wky_col_ctx_live_bytes(ctx) == 0);
    wky_col_ctx_destroy(ctx);
}

int main(void) {
    test_u64_map_and_set();
    test_bytes_map_copy_keys_and_oom();
    test_f64_canonical_keys();
    test_owned_map_exact_once_and_reentrancy();
    printf("PASS kama_adapter ASan/UBSan suite\n");
    return 0;
}
