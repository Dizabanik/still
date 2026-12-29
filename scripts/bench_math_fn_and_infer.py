#!/usr/bin/env python3
"""Fair side-by-side benchmark for:
  1. fill / debit (50M ops)
  2. imperative sum_squares over []u16 (1M elems x 100 rounds)
  3. fused |> pipeline sum_squares over []u16 (1M elems x 100 rounds)
  4. execute / allowed matching rule (50M ops)
Compares Whisky proved (-O2 --verify-all), Whisky --reinstate-checks (-O2),
C++20 (clang++ -O3), and Rust (rustc -O), using repeated median measurements.
"""
import argparse
import os
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

WKY_BENCH = """
enum Policy { Partial, AllOrNothing }

fn void debit(mut u64 remaining, u64 qty) { remaining -= qty; }

pub fn bool fill(mut u64 remaining, u64 qty) {
    if (qty > remaining) { return false; }
    debit(mut remaining, qty);
    return true;
}

math fn u64 allowed(Policy policy, u64 left, u64 requested) =
    match policy {
        Partial      => if (requested <= left) { requested } else { left },
        AllOrNothing => if (requested <= left) { requested } else { 0 },
    };

pub fn u64 execute(Policy policy, mut u64 left, u64 requested)
    ensures return == allowed(policy, old(left), requested)
    ensures left == old(left) - return
{
    if (requested <= left) { left -= requested; return requested; }
    return match policy {
        Partial => { u64 filled = left; left = 0; filled },
        AllOrNothing => 0,
    };
}

pub fn u64 sum_squares_imp([]u16 xs) {
    if (xs.len > 1000000) { return 0; }
    u64 sum = 0;
    for (x in xs) {
        u64 y = (u64)x;
        sum += y * y;
    }
    return sum;
}

math fn u64 sum_squares_pipe([]u16 xs) {
    if (xs.len > 1000000) { 0 } else {
        xs
        |> map([](u16 x) -> u64 { return (u64)x * (u64)x; })
        |> fold((u64)0, [](u64 sum, u64 y) -> u64 { return sum + y; })
             invariant (sum, seen) => sum <= (u64)seen.len * 4294836225
    }
}

pub fn i32 main() {
    u64 n = 1000000;
    vec<u16> v = {};
    v.reserve(n);
    u64 i = 0;
    while (i < n) {
        v.push((u16)(i & 65535));
        i += 1;
    }
    i32 mode = 0;
    u64 acc = 0;
    u64 r = 0;
    while (r < 100) {
        acc +%= sum_squares_imp(v);
        r += 1;
    }
    if (acc == 0) { return 1; }
    u64 acc2 = 0;
    r = 0;
    while (r < 100) {
        acc2 +%= sum_squares_pipe(v);
        r += 1;
    }
    if (acc2 != acc) { return 2; }
    return 0;
}
"""

WKY_SINGLE = """
enum Policy { Partial, AllOrNothing }
fn void debit(mut u64 remaining, u64 qty) { remaining -= qty; }
pub fn bool fill(mut u64 remaining, u64 qty) {
    if (qty > remaining) { return false; }
    debit(mut remaining, qty);
    return true;
}
math fn u64 allowed(Policy policy, u64 left, u64 requested) =
    match policy {
        Partial      => if (requested <= left) { requested } else { left },
        AllOrNothing => if (requested <= left) { requested } else { 0 },
    };
pub fn u64 execute(Policy policy, mut u64 left, u64 requested)
    ensures return == allowed(policy, old(left), requested)
    ensures left == old(left) - return
{
    if (requested <= left) { left -= requested; return requested; }
    return match policy {
        Partial => { u64 filled = left; left = 0; filled },
        AllOrNothing => 0,
    };
}
pub fn u64 sum_squares_imp([]u16 xs) {
    if (xs.len > 1000000) { return 0; }
    u64 sum = 0;
    for (x in xs) {
        u64 y = (u64)x;
        sum += y * y;
    }
    return sum;
}
math fn u64 sum_squares_pipe([]u16 xs) {
    if (xs.len > 1000000) { 0 } else {
        xs
        |> map([](u16 x) -> u64 { return (u64)x * (u64)x; })
        |> fold((u64)0, [](u64 sum, u64 y) -> u64 { return sum + y; })
             invariant (sum, seen) => sum <= (u64)seen.len * 4294836225
    }
}
pub fn i32 main() {
    u64 acc = 0;
    __BODY__
    if (acc == 123456789) { println("x"); }
    return 0;
}
"""

CPP_TMPL = """
#include <cstdint>
#include <cstdio>
#include <vector>
#include <chrono>
enum class Policy { Partial, AllOrNothing };
static inline bool fill(uint64_t &rem, uint64_t qty) {
    if (qty > rem) return false;
    rem -= qty;
    return true;
}
static inline uint64_t execute(Policy p, uint64_t &left, uint64_t req) {
    if (req <= left) { left -= req; return req; }
    if (p == Policy::Partial) { uint64_t f = left; left = 0; return f; }
    return 0;
}
static inline uint64_t sum_sq(const uint16_t *xs, size_t n) {
    if (n > 1000000) return 0;
    uint64_t s = 0;
    for (size_t i = 0; i < n; ++i) { uint64_t y = xs[i]; s += y * y; }
    return s;
}
int main() {
    std::vector<uint16_t> v(1000000);
    for (size_t i = 0; i < v.size(); ++i) v[i] = static_cast<uint16_t>(i & 65535);
    volatile uint64_t sink = 0;
    auto t0 = std::chrono::steady_clock::now();
    __BODY__
    auto t1 = std::chrono::steady_clock::now();
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    std::printf("%.3f %llu\\n", ms, (unsigned long long)sink);
    return 0;
}
"""

RUST_TMPL = """
use std::hint::black_box;
use std::time::Instant;
#[derive(Copy, Clone)]
enum Policy { Partial, AllOrNothing }
#[inline(always)]
fn fill(rem: &mut u64, qty: u64) -> bool {
    if qty > *rem { return false; }
    *rem -= qty;
    true
}
#[inline(always)]
fn execute(p: Policy, left: &mut u64, req: u64) -> u64 {
    if req <= *left { *left -= req; return req; }
    match p { Policy::Partial => { let f = *left; *left = 0; f }, Policy::AllOrNothing => 0 }
}
#[inline(always)]
fn sum_sq(xs: &[u16]) -> u64 {
    if xs.len() > 1_000_000 { return 0; }
    let mut s = 0u64;
    for &x in xs { let y = x as u64; s += y * y; }
    s
}
fn main() {
    let v: Vec<u16> = (0..1_000_000usize).map(|i| (i & 65535) as u16).collect();
    let t0 = Instant::now();
    let mut acc: u64 = 0;
    __BODY__
    let ms = t0.elapsed().as_secs_f64() * 1000.0;
    black_box(acc);
    println!("{:.3} {}", ms, acc);
}
"""


def bench_exec(cmd: list[str], runs: int = 5) -> float:
    ts = []
    for _ in range(runs):
        t0 = time.perf_counter()
        subprocess.run(cmd, check=True, capture_output=True)
        ts.append((time.perf_counter() - t0) * 1000.0)
    return statistics.median(ts)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("still", nargs="?", default=str(ROOT / "build-cmake" / "still"))
    args = ap.parse_args()
    still = args.still
    clangxx = shutil.which("clang++") or shutil.which("g++")
    rustc = shutil.which("rustc")

    workloads = [
        ("fill_debit_50m",
         "for (u64 i = 0; i < 50000000; i += 1) { u64 r = (i & 15) + 5; if (fill(mut r, (i & 7) + 1)) { acc = acc +% r; } }",
         "uint64_t acc=0; for(uint64_t i=0;i<50000000;++i){uint64_t r=(i&15)+5; if(fill(r,(i&7)+1)) acc+=r;} sink=acc;",
         "for i in 0..50_000_000u64 { let mut r=(i&15)+5; if fill(&mut r,(i&7)+1){ acc=acc.wrapping_add(r); } }"),
        ("execute_allowed_50m",
         "for (u64 i = 0; i < 50000000; i += 1) { u64 l = (i & 15); Policy p = ((i & 1) == 0) ? Policy.Partial : Policy.AllOrNothing; u64 g = execute(p, mut l, (i & 7) + 1); acc = acc +% (g +% l); }",
         "uint64_t acc=0; for(uint64_t i=0;i<50000000;++i){uint64_t l=(i&15); Policy p=((i&1)==0)?Policy::Partial:Policy::AllOrNothing; acc+=execute(p,l,(i&7)+1)+l;} sink=acc;",
         "for i in 0..50_000_000u64 { let mut l=i&15; let p=if (i&1)==0{Policy::Partial}else{Policy::AllOrNothing}; acc=acc.wrapping_add(execute(p,&mut l,(i&7)+1)+l); }"),
        ("sum_squares_imp_1m_x200",
         "[1000000]u16 arr = {3; 1000000}; for (u64 k = 0; k < 200; k += 1) { acc = acc +% sum_squares_imp(arr); }",
         "std::fill(v.begin(), v.end(), 3); uint64_t acc=0; for(int k=0;k<200;++k){acc+=sum_sq(v.data(),v.size());} sink=acc;",
         "let v = vec![3u16; 1_000_000]; for _ in 0..200 { acc = acc.wrapping_add(sum_sq(&v)); }"),
        ("sum_squares_pipe_1m_x200",
         "[1000000]u16 arr = {3; 1000000}; for (u64 k = 0; k < 200; k += 1) { acc = acc +% sum_squares_pipe(arr); }",
         "std::fill(v.begin(), v.end(), 3); uint64_t acc=0; for(int k=0;k<200;++k){acc+=sum_sq(v.data(),v.size());} sink=acc;",
         "let v = vec![3u16; 1_000_000]; for _ in 0..200 { acc = acc.wrapping_add(v.iter().map(|&x| (x as u64)*(x as u64)).fold(0u64, |s,y| s+y)); }"),
    ]

    with tempfile.TemporaryDirectory() as t:
        td = Path(t)
        print(f"{'Workload (wall-clock, 5-run median)':<36} {'WkyProved(ms)':>14} {'WkyReinst(ms)':>14} {'C++20(ms)':>10} {'Rust(ms)':>10}")
        for wname, wbody, cbody, rbody in workloads:
            wp = td / f"{wname}.wky"
            wp.write_text(WKY_SINGLE.replace("__BODY__", wbody))
            wb_p = td / f"{wname}_wp"
            wb_r = td / f"{wname}_wr"
            rp = subprocess.run([still, "--verify-all", "--no-vc-cache", "-O2", "-o", str(wb_p), str(wp)],
                                capture_output=True, text=True)
            rr = subprocess.run([still, "--verify-all", "--reinstate-checks", "--no-vc-cache", "-O2", "-o", str(wb_r), str(wp)],
                                capture_output=True, text=True)
            if rp.returncode != 0 or rr.returncode != 0:
                print(f"{wname:<36} BUILD_ERR rp={rp.returncode} rr={rr.returncode}")
                print(rp.stderr or rr.stderr)
                continue
            wp_ms = bench_exec([str(wb_p)])
            wr_ms = bench_exec([str(wb_r)])
            c_ms = float("nan")
            r_ms = float("nan")
            if clangxx:
                cp = td / f"{wname}.cpp"
                cp.write_text(CPP_TMPL.replace("__BODY__", cbody))
                cb = td / f"{wname}_cpp"
                subprocess.run([clangxx, "-std=c++20", "-O3", str(cp), "-o", str(cb)], check=True)
                c_ms = bench_exec([str(cb)])
            if rustc:
                rsp = td / f"{wname}.rs"
                rsp.write_text(RUST_TMPL.replace("__BODY__", rbody))
                rb = td / f"{wname}_rs"
                subprocess.run([rustc, "-O", str(rsp), "-o", str(rb)], check=True, capture_output=True)
                r_ms = bench_exec([str(rb)])
            print(f"{wname:<36} {wp_ms:>14.2f} {wr_ms:>14.2f} {c_ms:>10.2f} {r_ms:>10.2f}")

        # Compile-time overhead check (cold vs warm VC cache)
        cp = td / "compile_time.wky"
        cp.write_text(WKY_SINGLE.replace("__BODY__", "u64 r = 7; (fill(mut r, 5));"))
        cd = td / "vc_bench"
        t0 = time.perf_counter()
        subprocess.run([still, "--verify-all", "--vc-cache-dir", str(cd), "--check", str(cp)], check=True, capture_output=True)
        cold_ms = (time.perf_counter() - t0) * 1000.0
        t0 = time.perf_counter()
        subprocess.run([still, "--verify-all", "--vc-cache-dir", str(cd), "--check", str(cp)], check=True, capture_output=True)
        warm_ms = (time.perf_counter() - t0) * 1000.0
        print(f"compile_time --verify-all: cold={cold_ms:.1f} ms  warm={warm_ms:.1f} ms")


if __name__ == "__main__":
    main()
