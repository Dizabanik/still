#!/usr/bin/env python3
"""Fair, reproducible lambda benchmark comparing Whisky vs C++20 vs Rust at -O3.

Workloads (all verify identical output checksums before timing):
  1. for_each_fold:         capturing [k, mut total] for_each over 1M i64s x 50 rounds
  2. mutable_gen:           [state, step]() mutable generator x 20M steps
  3. higher_order_pipeline: nested generic filter/map/fold lambdas over 1M i64s x 30 rounds
  4. box_lambda_dispatch:   4 heterogeneous capturing boxed closures x 10M dispatches
  5. callback_dispatch:     non-capturing [] -> C ABI callback pointer x 10M calls
"""
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
import time


WKY_SRC = r"""
fn<T, F> void for_each([]T xs, F f)
    where F: lambda<void(T)> mut
{
    for (x in xs) { f(x); }
}

fn<T, F, G> i64 filter_map_fold([]T xs, i64 init, F pred, G map_fn)
    where F: lambda<bool(T)>, G: lambda<i64(T)>
{
    i64 acc = init;
    for (x in xs) {
        if (pred(x)) { acc = acc +% map_fn(x); }
    }
    return acc;
}

fn i64 call_cb_loop(callback<i64, i64> cb, i64 n, i64 seed) {
    i64 acc = seed;
    i64 i = 0;
    while (i < n) {
        unsafe { acc = cb(acc); }
        i = i + 1;
    }
    return acc;
}

fn i64 bench_for_each([]i64 xs, i64 rounds, i64 k) {
    i64 total = 0;
    i64 r = 0;
    while (r < rounds) {
        i64 rk = k +% r;
        for_each(xs, [rk, mut total](i64 x) {
            total = total +% (x ^ rk);
        });
        r = r + 1;
    }
    return total;
}

fn i64 bench_mutable_gen(i64 n, i64 seed) {
    auto next = [s = seed, c = (i64)6364136223846793005]() mutable -> i64 {
        s = (s *% c) +% 1442695040888963407;
        return s;
    };
    i64 acc = 0;
    i64 i = 0;
    while (i < n) {
        acc = acc ^ (next() >> 17);
        i = i + 1;
    }
    return acc;
}

fn i64 bench_pipeline([]i64 xs, i64 rounds, i64 mask, i64 bias) {
    i64 total = 0;
    i64 r = 0;
    while (r < rounds) {
        i64 b = bias +% r;
        total = total +% filter_map_fold(
            xs, 0,
            [mask](i64 x) -> bool { return (x & mask) != 0; },
            [b](i64 x) -> i64 { return (x +% b) ^ (x >> 3); }
        );
        r = r + 1;
    }
    return total;
}

fn i64 bench_box_lambda(i64 n, i64 k0, i64 k1, i64 k2, i64 k3) {
    box_lambda<i64(i64)> f0 = [k0](i64 x) -> i64 { return (x +% k0) ^ (x >> 2); };
    box_lambda<i64(i64)> f1 = [k1](i64 x) -> i64 { return (x *% k1) +% 7; };
    box_lambda<i64(i64)> f2 = [k2](i64 x) -> i64 { return (x ^ k2) +% (x << 1); };
    box_lambda<i64(i64)> f3 = [k3](i64 x) -> i64 { return (x -% k3) ^ (x >> 3); };
    i64 acc = 1;
    i64 i = 0;
    while (i < n) {
        i64 sel = i & 3;
        if (sel == 0) { acc = f0(acc); }
        else if (sel == 1) { acc = f1(acc); }
        else if (sel == 2) { acc = f2(acc); }
        else { acc = f3(acc); }
        i = i + 1;
    }
    return acc;
}

fn i64 bench_callback(i64 n, i64 seed) {
    callback<i64, i64> cb = [](i64 x) -> i64 {
        return ((x +% 17) ^ (x >> 5)) *% 1315423911;
    };
    return call_cb_loop(cb, n, seed);
}

pub fn i32 main() {
    u64 n_arg = 1000000;
    []u8 mode = "";
    // Read workload selector from args if passed via env? Use argv via simple fixed dispatch per binary!
    return 0;
}
"""


def make_wky_workload(workload):
    # Replace main() cleanly and avoid any unused overhead in the timed binary.
    head = WKY_SRC.split("fn i64 call_cb_loop")[0]
    body_map = {
        "for_each_fold": r"""
fn i64 bench_for_each([]i64 xs, i64 rounds, i64 k) {
    i64 total = 0;
    i64 r = 0;
    while (r < rounds) {
        i64 rk = k +% r;
        for_each(xs, [rk, mut total](i64 x) {
            total = total +% (x ^ rk);
        });
        r = r + 1;
    }
    return total;
}

pub fn i32 main() {
    vec<i64> xs = vec_new();
    vec_reserve(xs, 1000000);
    i64 i = 0;
    while (i < 1000000) {
        vec_push(xs, (i *% 2654435761) ^ (i >> 3));
        i = i + 1;
    }
    []i64 s = xs;
    i64 out = bench_for_each(s, 50, 1234567);
    println("{out}");
    return 0;
}
""",
        "mutable_gen": r"""
fn i64 bench_mutable_gen(i64 n, i64 seed) {
    auto next = [s = seed, c = (i64)6364136223846793005]() mutable -> i64 {
        s = (s *% c) +% 1442695040888963407;
        return s;
    };
    i64 acc = 0;
    i64 i = 0;
    while (i < n) {
        acc = acc ^ (next() >> 17);
        i = i + 1;
    }
    return acc;
}

pub fn i32 main() {
    i64 out = bench_mutable_gen(20000000, 42);
    println("{out}");
    return 0;
}
""",
        "higher_order_pipeline": r"""
fn i64 bench_pipeline([]i64 xs, i64 rounds, i64 mask, i64 bias) {
    i64 total = 0;
    i64 r = 0;
    while (r < rounds) {
        i64 b = bias +% r;
        total = total +% filter_map_fold(
            xs, 0,
            [mask](i64 x) -> bool { return (x & mask) != 0; },
            [b](i64 x) -> i64 { return (x +% b) ^ (x >> 3); }
        );
        r = r + 1;
    }
    return total;
}

pub fn i32 main() {
    vec<i64> xs = vec_new();
    vec_reserve(xs, 1000000);
    i64 i = 0;
    while (i < 1000000) {
        vec_push(xs, (i *% 2654435761) ^ (i >> 3));
        i = i + 1;
    }
    []i64 s = xs;
    i64 out = bench_pipeline(s, 30, 1, 99);
    println("{out}");
    return 0;
}
""",
        "box_lambda_dispatch": r"""
fn i64 bench_box_lambda(i64 n, i64 k0, i64 k1, i64 k2, i64 k3) {
    box_lambda<i64(i64)> f0 = [k0](i64 x) -> i64 { return (x +% k0) ^ (x >> 2); };
    box_lambda<i64(i64)> f1 = [k1](i64 x) -> i64 { return (x *% k1) +% 7; };
    box_lambda<i64(i64)> f2 = [k2](i64 x) -> i64 { return (x ^ k2) +% (x << 1); };
    box_lambda<i64(i64)> f3 = [k3](i64 x) -> i64 { return (x -% k3) ^ (x >> 3); };
    i64 acc = 1;
    i64 i = 0;
    while (i < n) {
        i64 sel = i & 3;
        if (sel == 0) { acc = f0(acc); }
        else if (sel == 1) { acc = f1(acc); }
        else if (sel == 2) { acc = f2(acc); }
        else { acc = f3(acc); }
        i = i + 1;
    }
    return acc;
}

pub fn i32 main() {
    i64 out = bench_box_lambda(10000000, 17, 31, 97, 53);
    println("{out}");
    return 0;
}
""",
        "box_lambda_dynamic_vec": r"""
fn i64 bench_dyn_box(i64 n, i64 k0, i64 k1, i64 k2, i64 k3) {
    vec<box_lambda<i64(i64)>> ops = vec_new();
    vec_push(ops, [k0](i64 x) -> i64 { return (x +% k0) ^ (x >> 2); });
    vec_push(ops, [k1](i64 x) -> i64 { return (x *% k1) +% 7; });
    vec_push(ops, [k2](i64 x) -> i64 { return (x ^ k2) +% (x << 1); });
    vec_push(ops, [k3](i64 x) -> i64 { return (x -% k3) ^ (x >> 3); });
    i64 acc = 1;
    i64 i = 0;
    while (i < n) {
        i64 sel = (acc ^ i) & 3;
        acc = ops[sel](acc);
        i = i + 1;
    }
    return acc;
}

pub fn i32 main() {
    i64 out = bench_dyn_box(10000000, 17, 31, 97, 53);
    println("{out}");
    return 0;
}
""",
        "callback_dispatch": r"""
fn i64 call_cb_loop(callback<i64, i64> cb, i64 n, i64 seed) {
    i64 acc = seed;
    i64 i = 0;
    while (i < n) {
        unsafe { acc = cb(acc); }
        i = i + 1;
    }
    return acc;
}

fn i64 bench_callback(i64 n, i64 seed) {
    callback<i64, i64> cb = [](i64 x) -> i64 {
        return ((x +% 17) ^ (x >> 5)) *% 1315423911;
    };
    return call_cb_loop(cb, n, seed);
}

pub fn i32 main() {
    i64 out = bench_callback(10000000, 1);
    println("{out}");
    return 0;
}
""",
    }
    return head + body_map[workload]


def make_cpp_workload(workload):
    header = r"""
#include <cstdint>
#include <cstdio>
#include <functional>
#include <vector>

static inline int64_t wadd(int64_t a, int64_t b) { return (int64_t)((uint64_t)a + (uint64_t)b); }
static inline int64_t wsub(int64_t a, int64_t b) { return (int64_t)((uint64_t)a - (uint64_t)b); }
static inline int64_t wmul(int64_t a, int64_t b) { return (int64_t)((uint64_t)a * (uint64_t)b); }
"""
    body_map = {
        "for_each_fold": r"""
template <typename T, typename F>
static inline void for_each_fn(const std::vector<T>& xs, F&& f) {
    for (T x : xs) f(x);
}
__attribute__((noinline)) static int64_t bench(const std::vector<int64_t>& xs, int64_t rounds, int64_t k) {
    int64_t total = 0;
    for (int64_t r = 0; r < rounds; ++r) {
        int64_t rk = wadd(k, r);
        for_each_fn(xs, [rk, &total](int64_t x) { total = wadd(total, x ^ rk); });
    }
    return total;
}
int main() {
    std::vector<int64_t> xs; xs.reserve(1000000);
    for (int64_t i = 0; i < 1000000; ++i) xs.push_back(wmul(i, 2654435761LL) ^ (i >> 3));
    std::printf("%lld\n", (long long)bench(xs, 50, 1234567));
    return 0;
}
""",
        "mutable_gen": r"""
__attribute__((noinline)) static int64_t bench(int64_t n, int64_t seed) {
    auto next = [s = seed, c = (int64_t)6364136223846793005ULL]() mutable -> int64_t {
        s = wadd(wmul(s, c), 1442695040888963407LL);
        return s;
    };
    int64_t acc = 0;
    for (int64_t i = 0; i < n; ++i) acc ^= (next() >> 17);
    return acc;
}
int main() { std::printf("%lld\n", (long long)bench(20000000, 42)); return 0; }
""",
        "higher_order_pipeline": r"""
template <typename T, typename F, typename G>
static inline int64_t filter_map_fold(const std::vector<T>& xs, int64_t init, F pred, G map_fn) {
    int64_t acc = init;
    for (T x : xs) if (pred(x)) acc = wadd(acc, map_fn(x));
    return acc;
}
__attribute__((noinline)) static int64_t bench(const std::vector<int64_t>& xs, int64_t rounds, int64_t mask, int64_t bias) {
    int64_t total = 0;
    for (int64_t r = 0; r < rounds; ++r) {
        int64_t b = wadd(bias, r);
        total = wadd(total, filter_map_fold(xs, 0,
            [mask](int64_t x) { return (x & mask) != 0; },
            [b](int64_t x) { return wadd(x, b) ^ (x >> 3); }));
    }
    return total;
}
int main() {
    std::vector<int64_t> xs; xs.reserve(1000000);
    for (int64_t i = 0; i < 1000000; ++i) xs.push_back(wmul(i, 2654435761LL) ^ (i >> 3));
    std::printf("%lld\n", (long long)bench(xs, 30, 1, 99));
    return 0;
}
""",
        "box_lambda_dispatch": r"""
__attribute__((noinline)) static int64_t bench(int64_t n, int64_t k0, int64_t k1, int64_t k2, int64_t k3) {
    std::function<int64_t(int64_t)> f0 = [k0](int64_t x) { return wadd(x, k0) ^ (x >> 2); };
    std::function<int64_t(int64_t)> f1 = [k1](int64_t x) { return wadd(wmul(x, k1), 7); };
    std::function<int64_t(int64_t)> f2 = [k2](int64_t x) { return wadd(x ^ k2, (int64_t)((uint64_t)x << 1)); };
    std::function<int64_t(int64_t)> f3 = [k3](int64_t x) { return wsub(x, k3) ^ (x >> 3); };
    int64_t acc = 1;
    for (int64_t i = 0; i < n; ++i) {
        int64_t sel = i & 3;
        if (sel == 0) acc = f0(acc);
        else if (sel == 1) acc = f1(acc);
        else if (sel == 2) acc = f2(acc);
        else acc = f3(acc);
    }
    return acc;
}
int main() { std::printf("%lld\n", (long long)bench(10000000, 17, 31, 97, 53)); return 0; }
""",
        "box_lambda_dynamic_vec": r"""
__attribute__((noinline)) static int64_t bench(int64_t n, int64_t k0, int64_t k1, int64_t k2, int64_t k3) {
    std::vector<std::function<int64_t(int64_t)>> ops;
    ops.emplace_back([k0](int64_t x) { return wadd(x, k0) ^ (x >> 2); });
    ops.emplace_back([k1](int64_t x) { return wadd(wmul(x, k1), 7); });
    ops.emplace_back([k2](int64_t x) { return wadd(x ^ k2, (int64_t)((uint64_t)x << 1)); });
    ops.emplace_back([k3](int64_t x) { return wsub(x, k3) ^ (x >> 3); });
    int64_t acc = 1;
    for (int64_t i = 0; i < n; ++i) {
        int64_t sel = (acc ^ i) & 3;
        acc = ops[(size_t)sel](acc);
    }
    return acc;
}
int main() { std::printf("%lld\n", (long long)bench(10000000, 17, 31, 97, 53)); return 0; }
""",
        "callback_dispatch": r"""
__attribute__((noinline)) static int64_t call_cb_loop(int64_t (*cb)(int64_t), int64_t n, int64_t seed) {
    int64_t acc = seed;
    for (int64_t i = 0; i < n; ++i) acc = cb(acc);
    return acc;
}
__attribute__((noinline)) static int64_t bench(int64_t n, int64_t seed) {
    int64_t (*cb)(int64_t) = [](int64_t x) -> int64_t {
        return wmul(wadd(x, 17) ^ (x >> 5), 1315423911LL);
    };
    return call_cb_loop(cb, n, seed);
}
int main() { std::printf("%lld\n", (long long)bench(10000000, 1)); return 0; }
""",
    }
    return header + body_map[workload]


def make_rust_workload(workload):
    body_map = {
        "for_each_fold": r"""
fn for_each<T: Copy, F: FnMut(T)>(xs: &[T], mut f: F) {
    for &x in xs { f(x); }
}
#[inline(never)]
fn bench(xs: &[i64], rounds: i64, k: i64) -> i64 {
    let mut total: i64 = 0;
    for r in 0..rounds {
        let rk = k.wrapping_add(r);
        for_each(xs, |x| { total = total.wrapping_add(x ^ rk); });
    }
    total
}
fn main() {
    let mut xs = Vec::with_capacity(1_000_000);
    for i in 0i64..1_000_000 { xs.push(i.wrapping_mul(2654435761) ^ (i >> 3)); }
    println!("{}", bench(&xs, 50, 1234567));
}
""",
        "mutable_gen": r"""
#[inline(never)]
fn bench(n: i64, seed: i64) -> i64 {
    let mut s = seed;
    let c: i64 = 6364136223846793005;
    let mut next = || -> i64 {
        s = s.wrapping_mul(c).wrapping_add(1442695040888963407);
        s
    };
    let mut acc: i64 = 0;
    for _ in 0..n { acc ^= next() >> 17; }
    acc
}
fn main() { println!("{}", bench(20_000_000, 42)); }
""",
        "higher_order_pipeline": r"""
fn filter_map_fold<T: Copy, F: Fn(T) -> bool, G: Fn(T) -> i64>(xs: &[T], init: i64, pred: F, map_fn: G) -> i64 {
    let mut acc = init;
    for &x in xs { if pred(x) { acc = acc.wrapping_add(map_fn(x)); } }
    acc
}
#[inline(never)]
fn bench(xs: &[i64], rounds: i64, mask: i64, bias: i64) -> i64 {
    let mut total: i64 = 0;
    for r in 0..rounds {
        let b = bias.wrapping_add(r);
        total = total.wrapping_add(filter_map_fold(xs, 0, |x| (x & mask) != 0, |x| x.wrapping_add(b) ^ (x >> 3)));
    }
    total
}
fn main() {
    let mut xs = Vec::with_capacity(1_000_000);
    for i in 0i64..1_000_000 { xs.push(i.wrapping_mul(2654435761) ^ (i >> 3)); }
    println!("{}", bench(&xs, 30, 1, 99));
}
""",
        "box_lambda_dispatch": r"""
#[inline(never)]
fn bench(n: i64, k0: i64, k1: i64, k2: i64, k3: i64) -> i64 {
    let f0: Box<dyn Fn(i64) -> i64> = Box::new(move |x| x.wrapping_add(k0) ^ (x >> 2));
    let f1: Box<dyn Fn(i64) -> i64> = Box::new(move |x| x.wrapping_mul(k1).wrapping_add(7));
    let f2: Box<dyn Fn(i64) -> i64> = Box::new(move |x| (x ^ k2).wrapping_add(x << 1));
    let f3: Box<dyn Fn(i64) -> i64> = Box::new(move |x| x.wrapping_sub(k3) ^ (x >> 3));
    let mut acc: i64 = 1;
    for i in 0..n {
        let sel = i & 3;
        acc = if sel == 0 { f0(acc) } else if sel == 1 { f1(acc) } else if sel == 2 { f2(acc) } else { f3(acc) };
    }
    acc
}
fn main() { println!("{}", bench(10_000_000, 17, 31, 97, 53)); }
""",
        "box_lambda_dynamic_vec": r"""
#[inline(never)]
fn bench(n: i64, k0: i64, k1: i64, k2: i64, k3: i64) -> i64 {
    let ops: Vec<Box<dyn Fn(i64) -> i64>> = vec![
        Box::new(move |x| x.wrapping_add(k0) ^ (x >> 2)),
        Box::new(move |x| x.wrapping_mul(k1).wrapping_add(7)),
        Box::new(move |x| (x ^ k2).wrapping_add(x << 1)),
        Box::new(move |x| x.wrapping_sub(k3) ^ (x >> 3)),
    ];
    let mut acc: i64 = 1;
    for i in 0..n {
        let sel = ((acc ^ i) & 3) as usize;
        acc = ops[sel](acc);
    }
    acc
}
fn main() { println!("{}", bench(10_000_000, 17, 31, 97, 53)); }
""",
        "callback_dispatch": r"""
#[inline(never)]
fn call_cb_loop(cb: extern "C" fn(i64) -> i64, n: i64, seed: i64) -> i64 {
    let mut acc = seed;
    for _ in 0..n { acc = cb(acc); }
    acc
}
extern "C" fn cb_impl(x: i64) -> i64 {
    (x.wrapping_add(17) ^ (x >> 5)).wrapping_mul(1315423911)
}
#[inline(never)]
fn bench(n: i64, seed: i64) -> i64 { call_cb_loop(cb_impl, n, seed) }
fn main() { println!("{}", bench(10_000_000, 1)); }
""",
    }
    return body_map[workload]


def time_cmd(cmd, runs=7):
    # One warmup + interleaved median
    subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL)
    samples = []
    for _ in range(runs):
        t0 = time.perf_counter()
        subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL)
        samples.append((time.perf_counter() - t0) * 1000.0)
    return statistics.median(samples)


def main():
    still = sys.argv[1] if len(sys.argv) > 1 else "build-cmake/still"
    runs = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    workloads = [
        "for_each_fold",
        "mutable_gen",
        "higher_order_pipeline",
        "box_lambda_dispatch",
        "box_lambda_dynamic_vec",
        "callback_dispatch",
    ]
    cpp = shutil.which("clang++") or shutil.which("g++")
    rustc = shutil.which("rustc")
    if not cpp or not rustc:
        raise SystemExit("clang++/g++ and rustc are required")

    print(f"{'workload':24s} {'Whisky (ms)':>12s} {'C++20 (ms)':>12s} {'Rust (ms)':>12s} {'W/C++':>8s} {'W/Rust':>8s}  checksum")
    print("-" * 92)
    with tempfile.TemporaryDirectory(prefix="wky_bench_lam_") as td:
        for wl in workloads:
            w_src = os.path.join(td, f"{wl}.wky")
            c_src = os.path.join(td, f"{wl}.cpp")
            r_src = os.path.join(td, f"{wl}.rs")
            w_bin = os.path.join(td, f"{wl}_wky")
            c_bin = os.path.join(td, f"{wl}_cpp")
            r_bin = os.path.join(td, f"{wl}_rs")
            open(w_src, "w").write(make_wky_workload(wl))
            open(c_src, "w").write(make_cpp_workload(wl))
            open(r_src, "w").write(make_rust_workload(wl))

            subprocess.run([still, "-O3", "-march=native", w_src, "-o", w_bin], check=True)
            subprocess.run([cpp, "-std=c++20", "-O3", "-march=native", c_src, "-o", c_bin], check=True)
            subprocess.run([rustc, "-O", "-C", "target-cpu=native", r_src, "-o", r_bin], check=True)

            ow = subprocess.check_output([w_bin], text=True).strip()
            oc = subprocess.check_output([c_bin], text=True).strip()
            orr = subprocess.check_output([r_bin], text=True).strip()
            if not (ow == oc == orr):
                raise AssertionError(f"[{wl}] checksum mismatch: W={ow} C++={oc} Rust={orr}")

            # Interleave timings to avoid thermal/frequency bias.
            w_samples, c_samples, r_samples = [], [], []
            for b in (w_bin, c_bin, r_bin):
                subprocess.run([b], check=True, stdout=subprocess.DEVNULL)
            for _ in range(runs):
                for arr, b in ((w_samples, w_bin), (c_samples, c_bin), (r_samples, r_bin)):
                    t0 = time.perf_counter()
                    subprocess.run([b], check=True, stdout=subprocess.DEVNULL)
                    arr.append((time.perf_counter() - t0) * 1000.0)
            tw = statistics.median(w_samples)
            tc = statistics.median(c_samples)
            tr = statistics.median(r_samples)
            print(f"{wl:24s} {tw:12.2f} {tc:12.2f} {tr:12.2f} {tw/tc:7.3f}x {tw/tr:7.3f}x  {ow}")


if __name__ == "__main__":
    main()
