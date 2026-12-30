// SPDX-License-Identifier: Apache-2.0
// C23/C11 reference suite for bench/proof_opt (identical algorithms & checksums).
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t monotonic_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void fill_const_helper(uint8_t *buf, size_t n, uint8_t v) {
    memset(buf, v, n);
}

static void reverse_copy_c(const uint8_t *src, uint8_t *dst, size_t n) {
    for (size_t i = 0; i < n; ++i) dst[i] = src[n - 1 - i];
}

static uint64_t linear_fill_sum_c(uint64_t *buf, size_t n) {
    for (size_t i = 0; i < n; ++i) buf[i] = (uint64_t)i * 3ULL + 7ULL;
    uint64_t acc = 0;
    for (size_t i = 0; i < n; ++i) acc += buf[i];
    return acc;
}

static void diamond_fill_c(uint8_t *buf, size_t n) {
    for (size_t i = 0; i < n; ++i) buf[i] = (i < 4096) ? 1u : 2u;
}

typedef struct {
    int64_t *data;
    size_t len;
    size_t cap;
} I64Vec;

static uint64_t vec_reserved_push_pop_c(I64Vec *v, int64_t seed) {
    int64_t acc = 0;
    for (int64_t k = 0; k < 8; ++k) v->data[v->len++] = seed + k;
    for (int k = 0; k < 8; ++k) acc = (int64_t)((uint64_t)acc + (uint64_t)v->data[--v->len]);
    return (uint64_t)acc;
}

static uint64_t helper_fill_read_c(uint8_t *buf, size_t n, uint8_t v) {
    fill_const_helper(buf, n, v);
    return (uint64_t)buf[0] + (uint64_t)buf[1024] + (uint64_t)buf[4095] + (uint64_t)buf[8191];
}

int main(void) {
    const size_t N = 8192;
    uint8_t *src = malloc(N);
    uint8_t *dst = calloc(N, 1);
    uint64_t *u64v = calloc(N, sizeof(uint64_t));
    for (size_t i = 0; i < N; ++i) src[i] = (uint8_t)(i & 255u);

    uint64_t t0 = monotonic_ns(), chk1 = 0;
    for (uint64_t r = 0; r < 20000; ++r) {
        reverse_copy_c(src, dst, N);
        chk1 += dst[r & 8191u];
    }
    uint64_t t1 = monotonic_ns();
    printf("slice_reverse_copy ns=%llu chk=%llu\n", (unsigned long long)(t1 - t0), (unsigned long long)chk1);

    t0 = monotonic_ns(); uint64_t chk2 = 0;
    for (uint64_t r = 0; r < 10000; ++r) chk2 += linear_fill_sum_c(u64v, N);
    t1 = monotonic_ns();
    printf("slice_linear_fill_sum ns=%llu chk=%llu\n", (unsigned long long)(t1 - t0), (unsigned long long)chk2);

    t0 = monotonic_ns(); uint64_t chk3 = 0;
    for (uint64_t r = 0; r < 20000; ++r) {
        diamond_fill_c(dst, N);
        chk3 += dst[r & 8191u];
    }
    t1 = monotonic_ns();
    printf("slice_diamond_fill ns=%llu chk=%llu\n", (unsigned long long)(t1 - t0), (unsigned long long)chk3);

    I64Vec pv = { malloc(16 * sizeof(int64_t)), 0, 16 };
    t0 = monotonic_ns(); uint64_t chk4 = 0;
    for (uint64_t r = 0; r < 500000; ++r) chk4 += vec_reserved_push_pop_c(&pv, (int64_t)r);
    t1 = monotonic_ns();
    printf("vec_reserved_push_pop ns=%llu chk=%llu\n", (unsigned long long)(t1 - t0), (unsigned long long)chk4);

    t0 = monotonic_ns(); uint64_t chk5 = 0;
    for (uint64_t r = 0; r < 20000; ++r) chk5 += helper_fill_read_c(dst, N, (uint8_t)(r & 255u));
    t1 = monotonic_ns();
    printf("forall_helper_fill ns=%llu chk=%llu\n", (unsigned long long)(t1 - t0), (unsigned long long)chk5);

    free(pv.data); free(u64v); free(dst); free(src);
    return 0;
}
