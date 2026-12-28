#!/usr/bin/env python3
"""Weak-memory litmus tests (SB, MP, LB, IRIW) compiled with Whisky and run
natively on hardware (Apple Silicon ARM64 macOS; Linux x86-64 when available).

Verifies:
  - MP (Message Passing) with release/acquire forbids (r1=1, r2=0)
  - SB (Store Buffering) with seq_cst forbids (r1=0, r2=0)
  - LB (Load Buffering) with acquire/release forbids (r1=1, r2=1)
  - IRIW (Independent Reads of Independent Writes) with seq_cst forbids
    (r1=1, r2=0, r3=1, r4=0)
"""

import platform
import subprocess
import sys
import tempfile
from pathlib import Path

STILL = sys.argv[1] if len(sys.argv) > 1 else str(
    Path(__file__).resolve().parents[1] / "build-cmake" / "still"
)
REPO = Path(__file__).resolve().parents[1]


def compile_and_run(td, name, src):
    f = td / f"{name}.wky"
    f.write_text(src)
    bin_p = td / name
    r = subprocess.run([STILL, "-O3", str(f), "-o", str(bin_p)], capture_output=True, text=True)
    assert r.returncode == 0, f"{name} compile failed:\n{r.stdout}\n{r.stderr}"
    rr = subprocess.run([str(bin_p)], capture_output=True, text=True)
    assert rr.returncode == 0, f"{name} run failed (rc={rr.returncode}):\n{rr.stdout}\n{rr.stderr}"
    return rr.stdout.strip()


LITMUS_SRC = """
@align(64)
struct cl_u64 { atomic<u64> v; }

// Barrier synchronization via atomic turn counter.
struct litmus_ctx {
    cl_u64 x;
    cl_u64 y;
    cl_u64 start;
    cl_u64 done;
    cl_u64 r1;
    cl_u64 r2;
    cl_u64 r3;
    cl_u64 r4;
    u64 iters;
}

fn void wait_go(litmus_ctx c, u64 iter) {
    while (c.start.v.load(memory_order.acquire) != iter) {}
}

fn void signal_done(litmus_ctx c) {
    c.done.v.fetch_add((u64)1, memory_order.acq_rel);
}

// --- MP: release/acquire MUST forbid (flag==1 && data==0) ---
fn i32 mp_t0(litmus_ctx c) {
    for (u64 i = 1; i <= c.iters; i += 1) {
        wait_go(c, i);
        c.x.v.store((u64)1, memory_order.relaxed);
        c.y.v.store((u64)1, memory_order.release);
        signal_done(c);
    }
    return 0;
}
fn i32 mp_t1(litmus_ctx c) {
    for (u64 i = 1; i <= c.iters; i += 1) {
        wait_go(c, i);
        u64 f = c.y.v.load(memory_order.acquire);
        u64 d = c.x.v.load(memory_order.relaxed);
        c.r1.v.store(f, memory_order.relaxed);
        c.r2.v.store(d, memory_order.relaxed);
        signal_done(c);
    }
    return 0;
}

// --- SB: seq_cst MUST forbid (r1==0 && r2==0) ---
fn i32 sb_t0(litmus_ctx c) {
    for (u64 i = 1; i <= c.iters; i += 1) {
        wait_go(c, i);
        c.x.v.store((u64)1, memory_order.seq_cst);
        u64 v = c.y.v.load(memory_order.seq_cst);
        c.r1.v.store(v, memory_order.relaxed);
        signal_done(c);
    }
    return 0;
}
fn i32 sb_t1(litmus_ctx c) {
    for (u64 i = 1; i <= c.iters; i += 1) {
        wait_go(c, i);
        c.y.v.store((u64)1, memory_order.seq_cst);
        u64 v = c.x.v.load(memory_order.seq_cst);
        c.r2.v.store(v, memory_order.relaxed);
        signal_done(c);
    }
    return 0;
}

// --- LB: acquire/release MUST forbid (r1==1 && r2==1) ---
fn i32 lb_t0(litmus_ctx c) {
    for (u64 i = 1; i <= c.iters; i += 1) {
        wait_go(c, i);
        u64 v = c.x.v.load(memory_order.acquire);
        c.y.v.store((u64)1, memory_order.release);
        c.r1.v.store(v, memory_order.relaxed);
        signal_done(c);
    }
    return 0;
}
fn i32 lb_t1(litmus_ctx c) {
    for (u64 i = 1; i <= c.iters; i += 1) {
        wait_go(c, i);
        u64 v = c.y.v.load(memory_order.acquire);
        c.x.v.store((u64)1, memory_order.release);
        c.r2.v.store(v, memory_order.relaxed);
        signal_done(c);
    }
    return 0;
}

// --- IRIW: seq_cst MUST forbid (r1==1 && r2==0 && r3==1 && r4==0) ---
fn i32 iriw_w0(litmus_ctx c) {
    for (u64 i = 1; i <= c.iters; i += 1) {
        wait_go(c, i);
        c.x.v.store((u64)1, memory_order.seq_cst);
        signal_done(c);
    }
    return 0;
}
fn i32 iriw_w1(litmus_ctx c) {
    for (u64 i = 1; i <= c.iters; i += 1) {
        wait_go(c, i);
        c.y.v.store((u64)1, memory_order.seq_cst);
        signal_done(c);
    }
    return 0;
}
fn i32 iriw_r0(litmus_ctx c) {
    for (u64 i = 1; i <= c.iters; i += 1) {
        wait_go(c, i);
        u64 a = c.x.v.load(memory_order.seq_cst);
        u64 b = c.y.v.load(memory_order.seq_cst);
        c.r1.v.store(a, memory_order.relaxed);
        c.r2.v.store(b, memory_order.relaxed);
        signal_done(c);
    }
    return 0;
}
fn i32 iriw_r1(litmus_ctx c) {
    for (u64 i = 1; i <= c.iters; i += 1) {
        wait_go(c, i);
        u64 a = c.y.v.load(memory_order.seq_cst);
        u64 b = c.x.v.load(memory_order.seq_cst);
        c.r3.v.store(a, memory_order.relaxed);
        c.r4.v.store(b, memory_order.relaxed);
        signal_done(c);
    }
    return 0;
}

fn i32 driver(litmus_ctx c, u64 kind, u64 expected_workers, atomic<u64> bad_out) {
    u64 bad = (u64)0;
    for (u64 i = 1; i <= c.iters; i += 1) {
        c.x.v.store((u64)0, memory_order.seq_cst);
        c.y.v.store((u64)0, memory_order.seq_cst);
        c.done.v.store((u64)0, memory_order.seq_cst);
        c.start.v.store(i, memory_order.release);
        while (c.done.v.load(memory_order.acquire) != expected_workers) {}
        u64 a = c.r1.v.load(memory_order.relaxed);
        u64 b = c.r2.v.load(memory_order.relaxed);
        if (kind == (u64)0 && a == (u64)1 && b == (u64)0) { bad += (u64)1; }
        if (kind == (u64)1 && a == (u64)0 && b == (u64)0) { bad += (u64)1; }
        if (kind == (u64)2 && a == (u64)1 && b == (u64)1) { bad += (u64)1; }
        if (kind == (u64)3) {
            u64 c3 = c.r3.v.load(memory_order.relaxed);
            u64 c4 = c.r4.v.load(memory_order.relaxed);
            if (a == (u64)1 && b == (u64)0 && c3 == (u64)1 && c4 == (u64)0) { bad += (u64)1; }
        }
    }
    bad_out.store(bad, memory_order.release);
    return 0;
}

fn litmus_ctx make_ctx(u64 iters) {
    return litmus_ctx{
        x: cl_u64{v: atomic_new((u64)0)},
        y: cl_u64{v: atomic_new((u64)0)},
        start: cl_u64{v: atomic_new((u64)0)},
        done: cl_u64{v: atomic_new((u64)0)},
        r1: cl_u64{v: atomic_new((u64)0)},
        r2: cl_u64{v: atomic_new((u64)0)},
        r3: cl_u64{v: atomic_new((u64)0)},
        r4: cl_u64{v: atomic_new((u64)0)},
        iters: iters
    };
}

pub fn i32 main() {
    u64 iters = (u64)20000;
    auto c_mp = make_ctx(iters);
    atomic<u64> bad_mp = atomic_new((u64)0);
    parallel { driver(c_mp, (u64)0, (u64)2, bad_mp); mp_t0(c_mp); mp_t1(c_mp); }

    auto c_sb = make_ctx(iters);
    atomic<u64> bad_sb = atomic_new((u64)0);
    parallel { driver(c_sb, (u64)1, (u64)2, bad_sb); sb_t0(c_sb); sb_t1(c_sb); }

    auto c_lb = make_ctx(iters);
    atomic<u64> bad_lb = atomic_new((u64)0);
    parallel { driver(c_lb, (u64)2, (u64)2, bad_lb); lb_t0(c_lb); lb_t1(c_lb); }

    auto c_iriw = make_ctx(iters);
    atomic<u64> bad_iriw = atomic_new((u64)0);
    parallel {
        driver(c_iriw, (u64)3, (u64)4, bad_iriw);
        iriw_w0(c_iriw); iriw_w1(c_iriw); iriw_r0(c_iriw); iriw_r1(c_iriw);
    }

    u64 bmp = bad_mp.load();
    u64 bsb = bad_sb.load();
    u64 blb = bad_lb.load();
    u64 biriw = bad_iriw.load();
    println("MP_bad={bmp} SB_bad={bsb} LB_bad={blb} IRIW_bad={biriw} iters={iters}");
    if (bmp != (u64)0 || bsb != (u64)0 || blb != (u64)0 || biriw != (u64)0) {
        return 1;
    }
    return 0;
}
"""


def main():
    print(f"Running weak-memory litmus tests (SB, MP, LB, IRIW) on {platform.machine()} / {platform.system()}...")
    with tempfile.TemporaryDirectory() as tmp:
        out = compile_and_run(Path(tmp), "litmus", LITMUS_SRC)
        print(f"  [ok] {out}")
    print("Weak-memory litmus suite PASSED.")


if __name__ == "__main__":
    main()
