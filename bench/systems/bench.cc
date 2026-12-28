// SPDX-License-Identifier: Apache-2.0
// C++20 reference suite for bench/systems (identical algorithms & checksums).
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <unordered_map>
#include <vector>
#ifdef __ARM_NEON
#include <arm_neon.h>
#endif

static uint64_t now_ns() {
    return (uint64_t)std::chrono::duration_cast<std::chrono::nanoseconds>(
               std::chrono::steady_clock::now().time_since_epoch()).count();
}

struct WideItem {
    int64_t key, a, b, c;
};
static_assert(sizeof(WideItem) == 32);

static float bench_dot_f32x8(const float *a, const float *b, uint64_t n) {
    float acc[8] = {0, 0, 0, 0, 0, 0, 0, 0};
    for (uint64_t i = 0; i < n; i += 8) {
        for (int k = 0; k < 8; ++k) acc[k] += a[i + k] * b[i + k];
    }
    return ((acc[0] + acc[1]) + (acc[2] + acc[3])) + ((acc[4] + acc[5]) + (acc[6] + acc[7]));
}

static uint64_t bench_count_newlines(const uint8_t *text, uint64_t n) {
    uint64_t cnt = 0;
    for (uint64_t i = 0; i < n; ++i) cnt += (text[i] == '\n');
    return cnt;
}

static void bench_grayscale(const uint8_t *rgb, uint8_t *gray, uint64_t n) {
#ifdef __ARM_NEON
    for (uint64_t i = 0; i < n; i += 16) {
        uint8x16x3_t px = vld3q_u8(rgb + 3 * i);
        uint16x8_t lo = vmull_u8(vget_low_u8(px.val[0]), vdup_n_u8(77));
        lo = vmlal_u8(lo, vget_low_u8(px.val[1]), vdup_n_u8(150));
        lo = vmlal_u8(lo, vget_low_u8(px.val[2]), vdup_n_u8(29));
        uint16x8_t hi = vmull_u8(vget_high_u8(px.val[0]), vdup_n_u8(77));
        hi = vmlal_u8(hi, vget_high_u8(px.val[1]), vdup_n_u8(150));
        hi = vmlal_u8(hi, vget_high_u8(px.val[2]), vdup_n_u8(29));
        uint8x8_t out_lo = vshrn_n_u16(lo, 8);
        uint8x8_t out_hi = vshrn_n_u16(hi, 8);
        vst1q_u8(gray + i, vcombine_u8(out_lo, out_hi));
    }
#else
    for (uint64_t i = 0; i < n; ++i) {
        uint16_t y = (uint16_t)rgb[3 * i] * 77 + (uint16_t)rgb[3 * i + 1] * 150 + (uint16_t)rgb[3 * i + 2] * 29;
        gray[i] = (uint8_t)(y >> 8);
    }
#endif
}

static uint64_t bench_parse_csv(const uint8_t *buf, uint64_t len) {
    uint64_t sum = 0, val = 0;
    for (uint64_t i = 0; i < len; ++i) {
        uint8_t ch = buf[i];
        if (ch == ',') { sum += val; val = 0; }
        else val = val * 10 + (uint64_t)(ch - 48);
    }
    return sum + val;
}

static void bench_matmul_128(const double *a, const double *b, double *c) {
    constexpr uint64_t n = 128;
    std::memset(c, 0, n * n * sizeof(double));
    for (uint64_t i = 0; i < n; ++i) {
        uint64_t io = i * n;
        for (uint64_t k = 0; k < n; ++k) {
            double aik = a[io + k];
            uint64_t ko = k * n;
            for (uint64_t j = 0; j < n; ++j) c[io + j] += aik * b[ko + j];
        }
    }
}

int main() {
    // 1. simd_dot_f32x8
    constexpr uint64_t dot_n = 65536, dot_reps = 2000;
    std::vector<float> va(dot_n), vb(dot_n);
    for (uint64_t i = 0; i < dot_n; ++i) {
        va[i] = (float)((i & 255) + 1) * 0.015625f;
        vb[i] = (float)(((i * 3) & 255) + 1) * 0.0078125f;
    }
    float dot_acc = 0.0f;
    uint64_t t0 = now_ns();
    for (uint64_t r = 0; r < dot_reps; ++r) dot_acc += bench_dot_f32x8(va.data(), vb.data(), dot_n);
    std::printf("simd_dot_f32x8 ns=%llu chk=%lld\n", (unsigned long long)(now_ns() - t0), (long long)dot_acc);

    // 2. simd_newline_count
    constexpr uint64_t nl_n = 1048576, nl_reps = 200;
    std::vector<uint8_t> text(nl_n);
    for (uint64_t i = 0; i < nl_n; ++i) text[i] = ((i % 37) == 0) ? '\n' : 'x';
    uint64_t nl_acc = 0;
    t0 = now_ns();
    for (uint64_t r = 0; r < nl_reps; ++r) nl_acc += bench_count_newlines(text.data(), nl_n);
    std::printf("simd_newline_count ns=%llu chk=%llu\n", (unsigned long long)(now_ns() - t0), (unsigned long long)nl_acc);

    // 3. simd_grayscale_rgb
    constexpr uint64_t px_n = 65536, px_reps = 500;
    std::vector<uint8_t> rgb(px_n * 3), gray(px_n, 0);
    for (uint64_t i = 0; i < px_n; ++i) {
        rgb[3 * i] = (uint8_t)((i * 7) & 255);
        rgb[3 * i + 1] = (uint8_t)((i * 13) & 255);
        rgb[3 * i + 2] = (uint8_t)((i * 19) & 255);
    }
    uint64_t g_acc = 0;
    t0 = now_ns();
    for (uint64_t r = 0; r < px_reps; ++r) {
        bench_grayscale(rgb.data(), gray.data(), px_n);
        g_acc += gray[r & 65535];
    }
    std::printf("simd_grayscale_rgb ns=%llu chk=%llu\n", (unsigned long long)(now_ns() - t0), (unsigned long long)g_acc);

    // 4. hashmap_u64_mixed
    constexpr uint64_t hm_ins = 100000;
    std::unordered_map<uint64_t, uint64_t> mp;
    uint64_t hm_acc = 0;
    t0 = now_ns();
    for (uint64_t i = 0; i < hm_ins; ++i) mp[(i * 2654435761ULL) & 1048575ULL] = i;
    for (uint64_t i = 0; i < hm_ins * 2; ++i) {
        auto it = mp.find(((i % hm_ins) * 2654435761ULL) & 1048575ULL);
        if (it != mp.end()) hm_acc += it->second;
    }
    for (uint64_t i = 0; i < hm_ins / 2; ++i) {
        if (mp.erase((i * 2654435761ULL) & 1048575ULL)) hm_acc += 1;
    }
    std::printf("hashmap_u64_mixed ns=%llu chk=%llu\n", (unsigned long long)(now_ns() - t0), (unsigned long long)hm_acc);

    // 5. parse_u64_csv
    constexpr uint64_t csv_n = 200000, csv_reps = 10;
    std::vector<uint8_t> csv;
    csv.reserve(csv_n * 11);
    for (uint64_t i = 0; i < csv_n; ++i) {
        if (i > 0) csv.push_back(',');
        uint64_t v = (i * 1103515245ULL + 12345ULL) & 99999999ULL;
        uint8_t digs[20]; uint64_t dc = 0;
        if (v == 0) { digs[dc++] = '0'; }
        else while (v > 0) { digs[dc++] = (uint8_t)((v % 10) + '0'); v /= 10; }
        while (dc > 0) csv.push_back(digs[--dc]);
    }
    uint64_t csv_acc = 0;
    t0 = now_ns();
    for (uint64_t r = 0; r < csv_reps; ++r) csv_acc += bench_parse_csv(csv.data(), csv.size());
    std::printf("parse_u64_csv ns=%llu chk=%llu\n", (unsigned long long)(now_ns() - t0), (unsigned long long)csv_acc);

    // 6. matmul_f64_128
    constexpr uint64_t mm_sz = 16384, mm_reps = 30;
    std::vector<double> ma(mm_sz), mb(mm_sz), mc(mm_sz, 0.0);
    for (uint64_t i = 0; i < mm_sz; ++i) {
        ma[i] = (double)((i & 63) + 1) * 0.015625;
        mb[i] = (double)(((i * 5) & 63) + 1) * 0.015625;
    }
    double mm_acc = 0.0;
    t0 = now_ns();
    for (uint64_t r = 0; r < mm_reps; ++r) {
        bench_matmul_128(ma.data(), mb.data(), mc.data());
        mm_acc += mc[r * 129];
    }
    std::printf("matmul_f64_128 ns=%llu chk=%lld\n", (unsigned long long)(now_ns() - t0), (long long)mm_acc);

    // 7. sort_wide_struct_200k
    constexpr int64_t wn = 200000;
    std::vector<WideItem> items;
    items.reserve(wn);
    int64_t ws = 12345;
    for (int64_t i = 0; i < wn; ++i) {
        ws = (ws * 1103515245LL + 12345LL) & 2147483647LL;
        items.push_back({ws, i, i ^ 43690, ws ^ i});
    }
    t0 = now_ns();
    std::sort(items.begin(), items.end(), [](const WideItem &l, const WideItem &r) { return l.key < r.key; });
    uint64_t dt_ws = now_ns() - t0;
    int64_t wchk = 0;
    for (int64_t i = 0; i < wn; ++i) wchk = (wchk * 31 + items[i].key) & 2147483647LL;
    std::printf("sort_wide_struct_200k ns=%llu chk=%lld\n", (unsigned long long)dt_ws, (long long)wchk);
    return 0;
}
