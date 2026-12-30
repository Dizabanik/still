#!/usr/bin/env python3
"""Comprehensive regression suite for Whisky first-class atomics, memory orders,
Send/Shareable capabilities, concurrency verifier hardening, std.atomic, and
std.concurrent (compiled at -O0, -O3, TSan, and ASan+UBSan)."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

STILL = sys.argv[1] if len(sys.argv) > 1 else str(
    Path(__file__).resolve().parents[1] / "build-cmake" / "still"
)
REPO = Path(__file__).resolve().parents[1]


def run(cmd, check=False, env=None):
    return subprocess.run(cmd, text=True, capture_output=True, check=check, env=env)


def expect_fail(td, name, flags, src, substr):
    f = td / f"{name}.wky"
    f.write_text(src)
    r = run([STILL] + flags + [str(f)])
    combined = r.stdout + "\n" + r.stderr
    assert r.returncode != 0, f"{name} unexpectedly PASSED!\n{combined}"
    assert substr in combined, (
        f"{name} failed with unexpected message (expected {substr!r}):\n{combined}"
    )


def expect_pass(td, name, flags, src):
    f = td / f"{name}.wky"
    f.write_text(src)
    r = run([STILL] + flags + [str(f)])
    combined = r.stdout + "\n" + r.stderr
    assert r.returncode == 0, f"{name} unexpectedly FAILED!\n{combined}"


def compile_and_run(td, name, src, opt="-O0", tsan=False, asan=False):
    f = td / f"{name}.wky"
    f.write_text(src)
    obj = td / f"{name}.o"
    bin_p = td / name
    if tsan:
        cc = "/usr/bin/clang" if Path("/usr/bin/clang").exists() else "cc"
        ll = td / f"{name}.ll"
        r = run([STILL, "--sanitize-thread", opt, "--emit-mir-ir", str(ll), str(f)])
        assert r.returncode == 0, f"{name} compile failed ({opt}, tsan=True):\n{r.stdout}\n{r.stderr}"
        cr = run([cc, "-fsanitize=thread", "-Wno-override-module", opt, "-c", str(ll), "-o", str(obj)])
        assert cr.returncode == 0, f"{name} tsan obj failed:\n{cr.stdout}\n{cr.stderr}"
        conc_srcs = [
            str(REPO / "src" / "runtime" / "wky_concurrency.c"),
            str(REPO / "src" / "runtime" / "wky_floor.c"),
        ]
        link_cmd = [cc, "-std=c11", opt, "-fsanitize=thread", "-g", "-pthread", str(obj)] + conc_srcs + [
            "-I" + str(REPO / "src" / "runtime"), "-o", str(bin_p)
        ]
    elif asan:
        cc = "/usr/bin/clang" if Path("/usr/bin/clang").exists() else "cc"
        r = run([STILL, opt, "--emit-mir-obj", str(obj), str(f)])
        assert r.returncode == 0, f"{name} compile failed ({opt}, asan=True):\n{r.stdout}\n{r.stderr}"
        conc_srcs = [
            str(REPO / "src" / "runtime" / "wky_concurrency.c"),
            str(REPO / "src" / "runtime" / "wky_floor.c"),
        ]
        link_cmd = [cc, "-std=c11", opt, "-fsanitize=address,undefined", "-fno-omit-frame-pointer", str(obj)] + conc_srcs + [
            "-I" + str(REPO / "src" / "runtime"), "-lpthread", "-o", str(bin_p)
        ]
    else:
        cc = "/usr/bin/clang" if Path("/usr/bin/clang").exists() else "cc"
        r = run([STILL, opt, "--emit-mir-obj", str(obj), str(f)])
        assert r.returncode == 0, f"{name} compile failed ({opt}):\n{r.stdout}\n{r.stderr}"
        link_cmd = [
            cc, opt, str(obj),
            str(REPO / "build-cmake" / "libwky_concurrency.a"),
            "-lpthread", "-o", str(bin_p),
        ]
    lr = run(link_cmd)
    assert lr.returncode == 0, f"{name} link failed:\n{lr.stdout}\n{lr.stderr}"
    env = os.environ.copy()
    if asan:
        env["ASAN_OPTIONS"] = "detect_leaks=0:halt_on_error=1"
        env["UBSAN_OPTIONS"] = "print_stacktrace=1:halt_on_error=1"
    if tsan:
        env["TSAN_OPTIONS"] = "halt_on_error=1:second_deadlock_stack=1"
    rr = run([str(bin_p)], env=env)
    assert rr.returncode == 0, f"{name} run failed (rc={rr.returncode}):\nSTDOUT:\n{rr.stdout}\nSTDERR:\n{rr.stderr}"
    return rr.stdout


def test_static_negatives(td):
    print("  [1/5] Static type, opacity, copyability, ordering, and Send/Shareable negatives...")
    expect_fail(td, "neg_atomic_move_after_copy", ["--check-mir"], """
pub fn u64 f() {
    atomic<u64> a = atomic_new((u64)5);
    atomic<u64> b = a;
    return a.load();
}
""", "moved")

    expect_fail(td, "neg_atomic_opaque_val", ["--check-mir"], """
pub fn u64 f() {
    atomic<u64> a = atomic_new((u64)5);
    return a.val;
}
""", "opaque")

    expect_fail(td, "neg_atomic_non_atomic_assign", ["--check-mir"], """
pub fn void f() {
    atomic<u64> a = atomic_new((u64)5);
    a = (u64)10;
}
""", "non-atomic")

    expect_fail(td, "neg_atomic_bad_inner_f64", ["--check-mir"], """
pub fn void f() {
    atomic<f64> a = atomic_new(1.5);
}
""", "only supports bool, i8..i128, u8..u128, and raw pointer")

    expect_fail(td, "neg_atomic_bad_inner_struct", ["--check-mir"], """
struct pair { u64 a; u64 b; }
pub fn void f(pair p) {
    atomic<pair> x = atomic_new(p);
}
""", "only supports bool, i8..i128, u8..u128, and raw pointer")

    expect_fail(td, "neg_atomic_load_release", ["--check-mir"], """
pub fn u64 f() {
    atomic<u64> a = atomic_new((u64)0);
    return a.load(memory_order.release);
}
""", "atomic.load forbids release/acq_rel")

    expect_fail(td, "neg_atomic_store_acquire", ["--check-mir"], """
pub fn void f() {
    atomic<u64> a = atomic_new((u64)0);
    a.store((u64)1, memory_order.acquire);
}
""", "atomic.store forbids acquire/acq_rel")

    expect_fail(td, "neg_atomic_fence_relaxed", ["--check-mir"], """
pub fn void f() {
    atomic_fence(memory_order.relaxed);
}
""", "atomic_fence forbids relaxed")

    expect_fail(td, "neg_atomic_wait_release", ["--check-mir"], """
pub fn void f() {
    atomic<u64> a = atomic_new((u64)0);
    a.wait((u64)0, memory_order.release);
}
""", "atomic.wait forbids release/acq_rel")

    expect_fail(td, "neg_atomic_cas_fail_stronger", ["--check-mir"], """
pub fn bool f() {
    atomic<u64> a = atomic_new((u64)0);
    u64 e = (u64)0;
    return a.compare_exchange_strong(mut e, (u64)1, memory_order.acquire, memory_order.seq_cst);
}
""", "invalid compare_exchange failure memory ordering")

    expect_fail(td, "neg_atomic_cas_fail_release", ["--check-mir"], """
pub fn bool f() {
    atomic<u64> a = atomic_new((u64)0);
    u64 e = (u64)0;
    return a.compare_exchange_strong(mut e, (u64)1, memory_order.seq_cst, memory_order.release);
}
""", "invalid compare_exchange failure memory ordering")

    expect_fail(td, "neg_atomic_ptr_send", ["--check-mir"], """
pub fn void f() {
    unsafe {
        atomic<u8*> p = atomic_new((u8*)0);
        thread_send(take p);
    }
}
""", "Send")

    expect_fail(td, "neg_private_wky_atomic_load", ["--check-mir"], """
pub fn u64 f() {
    atomic<u64> a = atomic_new((u64)0);
    return __wky_atomic_load(a);
}
""", "private runtime helper")

    expect_fail(td, "neg_private_wky_forget", ["--check-mir"], """
pub fn void f() {
    u64 x = (u64)1;
    __wky_forget(x);
}
""", "private runtime helper")

    expect_fail(td, "neg_share_non_shareable_shared", ["--check-concurrency"], """
@effects(sync)
fn i32 reader(shared<u64> s) { return 0; }
@effects(sync, blocking, alloc)
pub fn void f() {
    shared<u64> s = shared(1);
    parallel {
        reader(s);
        reader(s);
    }
}
""", "non-Send")


def test_verifier_upgrades(td):
    print("  [2/5] Concurrency verifier upgrades (wait_free/lock_free/obstruction_free/@no_blocking/@no_syscall/@sharded)...")
    expect_fail(td, "vf_wf_alloc", ["--check-concurrency"], """
@effects(sync, alloc) @linearizable(S) @progress(wait_free)
pub fn u64 f(atomic<u64> a) {
    auto p = try_own(8);
    u64 v = a.load(memory_order.acquire);
    linearize(S);
    return v;
}
""", "forbids allocation")

    expect_fail(td, "vf_wf_wait", ["--check-concurrency"], """
@effects(sync, blocking) @linearizable(S) @progress(wait_free)
pub fn void f(atomic<u64> a) {
    a.wait((u64)0, memory_order.acquire);
    linearize(S);
}
""", "forbids blocking")

    expect_fail(td, "vf_wf_weak_cas", ["--check-concurrency"], """
@effects(sync) @linearizable(S) @progress(wait_free)
pub fn bool f(atomic<u64> a) {
    u64 e = (u64)0;
    bool ok = a.compare_exchange_weak(mut e, (u64)1, memory_order.acq_rel, memory_order.acquire);
    linearize(S);
    return ok;
}
""", "forbids compare_exchange_weak")

    expect_fail(td, "vf_wf_indirect", ["--check-concurrency"], """
@effects(sync, ffi) @linearizable(S) @progress(wait_free)
pub fn u64 f(atomic<u64> a, callback<u64, u64> cb) {
    u64 v = a.load(memory_order.acquire);
    unsafe { v = cb(v); }
    linearize(S);
    return v;
}
""", "forbids indirect calls")

    expect_fail(td, "vf_wf_all_relaxed", ["--check-concurrency"], """
@effects(sync) @linearizable(S) @progress(wait_free)
pub fn u64 f(atomic<u64> a) {
    u64 v = a.load(memory_order.relaxed);
    linearize(S);
    return v;
}
""", "uses only Relaxed atomics")

    expect_fail(td, "vf_no_blocking_lock", ["--check-concurrency"], """
@no_blocking @effects(sync, blocking)
pub fn void f() {
    lock_acquire(1);
    lock_release(1);
}
""", "@no_blocking")

    expect_fail(td, "vf_no_syscall_wait", ["--check-concurrency"], """
@no_syscall @effects(sync, blocking)
pub fn void f(atomic<u64> a) {
    a.wait((u64)0, memory_order.seq_cst);
}
""", "@no_syscall")

    expect_fail(td, "vf_no_syscall_println", ["--check-concurrency"], """
@no_syscall
pub fn void f() {
    println("hi");
}
""", "@no_syscall")

    expect_fail(td, "vf_no_syscall_print_view", ["--check-concurrency"], """
@no_syscall
pub fn void f([]u8 msg) {
    println("{msg}");
}
""", "@no_syscall")

    expect_fail(td, "vf_no_syscall_helper_print", ["--check-concurrency"], """
fn void say() { println("hi"); }
@no_syscall
pub fn void f() { say(); }
""", "@no_syscall")

    for cname, src in [
        ("vf_no_syscall_unsafe_fopen",
         'extern "c" fn u8* fopen(u8* p, u8* m);\n@no_syscall\npub fn u8* f(u8* p, u8* m) { unsafe { return fopen(p, m); } }\n'),
        ("vf_no_syscall_unsafe_clock_gt",
         'extern "c" fn i32 clock_gettime(i32 id, u8* tp);\n@no_syscall\npub fn i32 f(u8* tp) { unsafe { return clock_gettime(0, tp); } }\n'),
        ("vf_no_syscall_unsafe_socket",
         'extern "c" fn i32 socket(i32 a, i32 b, i32 c);\n@no_syscall\npub fn i32 f() { unsafe { return socket(2, 1, 0); } }\n'),
        ("vf_no_syscall_unsafe_fprintf",
         'extern "c" fn i32 fprintf(u8* s, u8* fmt);\n@no_syscall\npub fn i32 f(u8* s, u8* fmt) { unsafe { return fprintf(s, fmt); } }\n'),
        ("vf_no_syscall_unsafe_flush",
         'extern "c" fn void __wky_flush();\n@no_syscall\npub fn void f() { unsafe { __wky_flush(); } }\n'),
        ("vf_no_syscall_unsafe_eff",
         '@effects(syscall)\nextern "c" fn i32 custom_sys();\n@no_syscall\npub fn i32 f() { unsafe { return custom_sys(); } }\n'),
        ("vf_no_syscall_rt_lock",
         'extern "c" fn void wky_rt_lock_acquire(u64 lvl);\n@no_syscall\npub fn void f() { unsafe { wky_rt_lock_acquire(1); } }\n'),
    ]:
        expect_fail(td, cname, ["--check-concurrency"], src, "@no_syscall")

    for cname, src in [
        ("vf_no_blocking_unsafe_eff",
         '@effects(blocking)\nextern "c" fn i32 custom_blk();\n@no_blocking\npub fn i32 f() { unsafe { return custom_blk(); } }\n'),
        ("vf_no_blocking_rt_lock",
         'extern "c" fn void wky_rt_lock_acquire(u64 lvl);\n@no_blocking\npub fn void f() { unsafe { wky_rt_lock_acquire(1); } }\n'),
    ]:
        expect_fail(td, cname, ["--check-concurrency"], src, "@no_blocking")

    expect_fail(td, "vf_lf_print_view", ["--check-concurrency"], """
@progress(lock_free)
pub fn u64 f(atomic<u64> a, []u8 msg) {
    while (true) {
        u64 old = a.load();
        if (a.compare_exchange_strong(mut old, old + 1)) {
            linearize();
            print("{msg}");
            return old;
        }
    }
}
""", "forbids OS syscalls")

    expect_pass(td, "vf_no_syscall_pure_ok", ["--check-concurrency"], """
@no_syscall @no_blocking
pub fn u64 f(u64 x, u64 y) { return x +% y; }
""")

    expect_fail(td, "vf_lin_spec_missing_ensures", ["--check-concurrency"], """
spec fn u64 model_inc(u64 x) = x + 1;
@effects(sync) @linearizable(model_inc)
pub fn u64 f(atomic<u64> a) {
    u64 v = a.fetch_add((u64)1, memory_order.seq_cst);
    linearize(model_inc);
    return v;
}
""", "lacks an `@ensures`")

    expect_pass(td, "vf_wf_rmw_ok", ["--check-concurrency"], """
@effects(sync) @no_blocking @no_syscall @linearizable(C) @progress(wait_free)
pub fn u64 wf_inc(atomic<u64> c) {
    u64 old = c.fetch_add((u64)1, memory_order.acq_rel);
    linearize(C);
    return old;
}
""")

    expect_pass(td, "vf_wf_bounded_loop_ok", ["--check-concurrency"], """
@effects(sync) @no_blocking @no_syscall @linearizable(C) @progress(wait_free)
pub fn u64 wf_sum(atomic<u64> c) {
    u64 acc = (u64)0;
    for (u64 i = 0; i < (u64)4; i += 1) {
        acc = acc +% c.load(memory_order.acquire);
    }
    linearize(C);
    return acc;
}
""")

    expect_pass(td, "vf_obstruction_free_ok", ["--check-concurrency"], """
@effects(sync) @linearizable(C) @progress(obstruction_free)
pub fn u64 of_inc(atomic<u64> c) {
    u64 cur = c.load(memory_order.acquire);
    while (!c.compare_exchange_weak(mut cur, cur +% (u64)1, memory_order.acq_rel, memory_order.acquire)) {}
    linearize(C);
    return cur;
}
""")

    expect_pass(td, "vf_relaxed_metric_ok", ["--check-concurrency"], """
@effects(sync)
pub fn u64 metric_inc(atomic<u64> m) {
    return m.fetch_add((u64)1, memory_order.relaxed);
}
""")

    expect_pass(td, "vf_sharded_alias_ok", ["--check-concurrency"], """
@align(64)
struct shard_s { u64 val; }
@effects(sync, blocking) @sharded(16) @shard_struct(shard_s)
pub fn u64 bump(u64 id) {
    u64 s = id & (u64)15;
    lock_acquire(1, s);
    lock_release(1, s);
    return s;
}
""")

    expect_pass(td, "vf_parallel_atomic_share_ok", ["--check-concurrency"], """
@effects(sync)
fn i32 worker(atomic<u64> c) {
    c.fetch_add((u64)1, memory_order.acq_rel);
    return 0;
}
@effects(sync, blocking, alloc)
pub fn u64 run_par() {
    atomic<u64> c = atomic_new((u64)0);
    parallel {
        worker(c);
        worker(c);
    }
    return c.load(memory_order.seq_cst);
}
""")


def test_runtime_all_ops_and_wait_notify(td):
    print("  [3/5] All atomic ops (load/store/xchg/cas/rmw/fence/wait/notify, all widths)...")
    src = """
import std.atomic;

fn i32 waiter_fn(atomic<u64> flag) {
    flag.wait((u64)0, memory_order.acquire);
    if (flag.load(memory_order.acquire) != (u64)42) { return 1; }
    return 0;
}

fn i32 notifier_fn(atomic<u64> flag) {
    flag.store((u64)42, memory_order.release);
    flag.notify_all();
    return 0;
}

fn i32 counter_worker(atomic_counter c) {
    for (u64 i = 0; i < (u64)25000; i += 1) {
        c.inc();
    }
    return 0;
}

pub fn i32 main() {
    // Capability queries
    if (!is_bool_lock_free() || !is_u8_lock_free() || !is_u16_lock_free() ||
        !is_u32_lock_free() || !is_u64_lock_free() || !is_ptr_lock_free()) {
        return 1;
    }

    // All integer RMW ops on u64
    atomic<u64> a = atomic_new((u64)10);
    if (!a.is_lock_free() || !a.is_always_lock_free()) { return 2; }
    if (a.fetch_add((u64)5, memory_order.acq_rel) != (u64)10) { return 3; }
    if (a.fetch_sub((u64)3, memory_order.acq_rel) != (u64)15) { return 4; }
    if (a.fetch_or((u64)16, memory_order.acq_rel) != (u64)12) { return 5; }
    if (a.fetch_and((u64)28, memory_order.acq_rel) != (u64)28) { return 6; }
    if (a.fetch_xor((u64)4, memory_order.acq_rel) != (u64)28) { return 7; }
    if (a.fetch_min((u64)10, memory_order.acq_rel) != (u64)24) { return 8; }
    if (a.fetch_max((u64)99, memory_order.acq_rel) != (u64)10) { return 9; }
    if (a.exchange((u64)7, memory_order.seq_cst) != (u64)99) { return 10; }

    // compare_exchange_strong writeback on failure + success
    u64 exp = (u64)123;
    if (a.compare_exchange_strong(mut exp, (u64)50, memory_order.acq_rel, memory_order.acquire)) { return 11; }
    if (exp != (u64)7) { return 12; }
    if (!a.compare_exchange_strong(mut exp, (u64)50, memory_order.acq_rel, memory_order.acquire)) { return 13; }
    if (a.load(memory_order.acquire) != (u64)50) { return 14; }

    // compare_exchange_weak loop
    u64 cur = a.load(memory_order.acquire);
    while (!a.compare_exchange_weak(mut cur, cur +% (u64)1, memory_order.acq_rel, memory_order.acquire)) {}
    if (a.load() != (u64)51) { return 15; }

    // Signed i32 min/max + narrower widths
    atomic<i32> s32 = atomic_new(-10);
    if (s32.fetch_min(-20) != -10) { return 16; }
    if (s32.fetch_max(5) != -20) { return 17; }
    if (s32.load() != 5) { return 18; }

    atomic<u8> b8 = atomic_new((u8)3);
    if (b8.fetch_add((u8)4) != (u8)3 || b8.load() != (u8)7) { return 19; }
    atomic<u16> b16 = atomic_new((u16)100);
    if (b16.fetch_sub((u16)25) != (u16)100 || b16.load() != (u16)75) { return 20; }

    // atomic_flag & atomic_bit_*
    auto fl = atomic_flag.new();
    if (fl.test()) { return 21; }
    if (fl.test_and_set()) { return 22; }
    if (!fl.test_and_set_acquire()) { return 23; }
    fl.clear_release();
    if (fl.test_acquire()) { return 24; }

    atomic<u64> bits = atomic_new((u64)0);
    if (atomic_bit_set(bits, (u64)5)) { return 25; }
    if (!atomic_bit_test(bits, (u64)5)) { return 26; }
    if (!atomic_bit_toggle(bits, (u64)5)) { return 27; }
    if (atomic_bit_test(bits, (u64)5)) { return 28; }
    atomic_bit_set(bits, (u64)9);
    if (!atomic_bit_clear(bits, (u64)9)) { return 29; }

    // atomic_ptr<u64>
    u64 v1 = (u64)111;
    u64 v2 = (u64)222;
    unsafe {
        u64* p1 = &v1;
        u64* p2 = &v2;
        auto ap = atomic_ptr<u64>.new(p1);
        u64* pexp = (u64*)0;
        if (ap.compare_exchange_strong(mut pexp, p2)) { return 30; }
        if ((u64)pexp != (u64)p1) { return 31; }
        if (!ap.compare_exchange_strong(mut pexp, p2)) { return 32; }
        if ((u64)ap.load_acquire() != (u64)p2) { return 33; }
    }

    // Fences
    fence_acquire();
    fence_release();
    fence_acq_rel();
    fence_seq_cst();

    // Multi-threaded wait / notify_all
    atomic<u64> gate = atomic_new((u64)0);
    parallel {
        waiter_fn(gate);
        notifier_fn(gate);
    }

    // 4-thread atomic_counter stress
    auto cnt = atomic_counter.new((u64)0);
    parallel {
        counter_worker(cnt);
        counter_worker(cnt);
        counter_worker(cnt);
        counter_worker(cnt);
    }
    if (cnt.get() != (u64)100000) { return 35; }
    return 0;
}
"""
    compile_and_run(td, "all_ops_o0", src, opt="-O0")
    compile_and_run(td, "all_ops_o3", src, opt="-O3")
    compile_and_run(td, "all_ops_tsan", src, opt="-O2", tsan=True)
    compile_and_run(td, "all_ops_asan", src, opt="-O2", asan=True)


def test_concurrent_structures_and_move_drops(td):
    print("  [4/5] All 10 std.concurrent structures (-O0, -O3, TSan, ASan+UBSan)...")
    src = """
import std.atomic;
import std.concurrent;

struct seq_pair {
    u64 a;
    u64 b;
}

fn i32 bitset_worker(atomic_bitset bs, u64 base) {
    for (u64 i = 0; i < (u64)128; i += 1) {
        u64 b = base + i;
        bs.set(b);
        if (!bs.test(b)) { return 1; }
    }
    return 0;
}

fn i32 seqlock_writer(seqlock<seq_pair> sl, atomic<bool> done) {
    for (u64 i = 1; i <= (u64)5000; i += 1) {
        sl.write(seq_pair{a: i, b: i * (u64)3});
    }
    done.store(true, memory_order.release);
    return 0;
}

fn i32 seqlock_reader(seqlock<seq_pair> sl, atomic<bool> done) {
    while (!done.load(memory_order.acquire)) {
        auto p = sl.read();
        if (p.a * (u64)3 != p.b) { return 1; }
    }
    auto last = sl.read();
    if (last.a * (u64)3 != last.b) { return 2; }
    return 0;
}

fn i32 spsc_prod(spsc_ring<u64> q) {
    for (u64 i = 1; i <= (u64)50000; i += 1) {
        u64 v = i;
        while (true) {
            auto r = q.try_push(take v);
            match (r) {
                ok(_) => { break; },
                err(back) => { v = back; }
            }
        }
    }
    return 0;
}

fn i32 spsc_cons(spsc_ring<u64> q) {
    u64 expected = (u64)1;
    while (expected <= (u64)50000) {
        auto it = q.try_pop();
        match (it) {
            some(v) => {
                if (v != expected) { return 1; }
                expected += (u64)1;
            },
            none() => {}
        }
    }
    return 0;
}

fn i32 mpsc_prod(mpsc_queue<u64> q, u64 tid, u64 n) {
    for (u64 i = 1; i <= n; i += 1) {
        u64 v = tid * (u64)100000 + i;
        while (true) {
            auto r = q.try_push(take v);
            match (r) {
                ok(_) => { break; },
                err(back) => { v = back; }
            }
        }
    }
    return 0;
}

fn i32 mpsc_cons(mpsc_queue<u64> q, u64 total, atomic<u64> sum_out) {
    u64 got = (u64)0;
    u64 acc = (u64)0;
    while (got < total) {
        auto it = q.try_pop();
        match (it) {
            some(v) => { acc = acc +% v; got += (u64)1; },
            none() => {}
        }
    }
    sum_out.fetch_add(acc, memory_order.acq_rel);
    return 0;
}

fn i32 mpmc_prod(mpmc_queue<u64> q, u64 start, u64 n) {
    for (u64 i = 1; i <= n; i += 1) {
        u64 v = start + i;
        while (true) {
            auto r = q.try_push(take v);
            match (r) {
                ok(_) => { break; },
                err(back) => { v = back; }
            }
        }
    }
    return 0;
}

fn i32 mpmc_cons(mpmc_queue<u64> q, atomic<u64> rem, atomic<u64> sum_out) {
    u64 acc = (u64)0;
    while (true) {
        if (rem.load(memory_order.acquire) == (u64)0) { break; }
        auto it = q.try_pop();
        match (it) {
            some(v) => {
                acc = acc +% v;
                rem.fetch_sub((u64)1, memory_order.acq_rel);
            },
            none() => {}
        }
    }
    sum_out.fetch_add(acc, memory_order.acq_rel);
    return 0;
}

fn i32 stack_worker(atomic_stack<u64> st, u64 tid, atomic<u64> popped_sum) {
    u64 acc = (u64)0;
    for (u64 i = 1; i <= (u64)3000; i += 1) {
        u64 v = tid * (u64)10000 + i;
        while (true) {
            auto r = st.try_push(take v);
            match (r) {
                ok(_) => { break; },
                err(back) => { v = back; }
            }
        }
        auto p = st.try_pop();
        match (p) {
            some(pv) => { acc = acc +% pv; },
            none() => {}
        }
    }
    popped_sum.fetch_add(acc, memory_order.acq_rel);
    return 0;
}

fn i32 ws_owner(work_stealing_deque<u64> dq, atomic<u64> done, atomic<u64> sum_out) {
    u64 acc = (u64)0;
    for (u64 i = 1; i <= (u64)4000; i += 1) {
        u64 v = i;
        while (true) {
            auto r = dq.push_bottom(take v);
            match (r) {
                ok(_) => { break; },
                err(back) => {
                    v = back;
                    auto p = dq.pop_bottom();
                    match (p) {
                        some(pv) => { acc = acc +% pv; },
                        none() => {}
                    }
                }
            }
        }
        if ((i & (u64)3) == (u64)0) {
            auto p = dq.pop_bottom();
            match (p) {
                some(pv) => { acc = acc +% pv; },
                none() => {}
            }
        }
    }
    while (true) {
        auto p = dq.pop_bottom();
        match (p) {
            some(pv) => { acc = acc +% pv; },
            none() => { break; }
        }
    }
    done.store((u64)1, memory_order.release);
    sum_out.fetch_add(acc, memory_order.acq_rel);
    return 0;
}

fn i32 ws_thief(work_stealing_deque<u64> dq, atomic<u64> done, atomic<u64> sum_out) {
    u64 acc = (u64)0;
    while (true) {
        auto p = dq.steal();
        match (p) {
            some(pv) => { acc = acc +% pv; },
            none() => {
                if (done.load(memory_order.acquire) != (u64)0) {
                    auto p2 = dq.steal();
                    match (p2) {
                        some(pv2) => { acc = acc +% pv2; },
                        none() => { break; }
                    }
                }
            }
        }
    }
    sum_out.fetch_add(acc, memory_order.acq_rel);
    return 0;
}

fn i32 cmap_worker(concurrent_map_u64 mp, u64 tid) {
    for (u64 i = 1; i <= (u64)100; i += 1) {
        u64 k = tid * (u64)1000 + i;
        if (!mp.insert(k, k * (u64)7)) { return 1; }
    }
    for (u64 i = 1; i <= (u64)100; i += 1) {
        u64 k = tid * (u64)1000 + i;
        auto g = mp.get(k);
        match (g) {
            some(v) => { if (v != k * (u64)7) { return 2; } },
            none() => { return 3; }
        }
    }
    for (u64 i = 1; i <= (u64)50; i += 1) {
        u64 k = tid * (u64)1000 + i;
        auto rm = mp.remove(k);
        match (rm) {
            some(v) => { if (v != k * (u64)7) { return 4; } },
            none() => { return 5; }
        }
    }
    // Re-insert into tombstoned keys (no duplicates!)
    for (u64 i = 1; i <= (u64)50; i += 1) {
        u64 k = tid * (u64)1000 + i;
        if (!mp.insert(k, k * (u64)11)) { return 6; }
        auto g = mp.get(k);
        match (g) {
            some(v) => { if (v != k * (u64)11) { return 7; } },
            none() => { return 8; }
        }
    }
    return 0;
}

pub fn i32 main() {
    // 1. atomic_bitset
    auto bs = atomic_bitset.new();
    parallel {
        bitset_worker(bs, (u64)0);
        bitset_worker(bs, (u64)128);
        bitset_worker(bs, (u64)256);
        bitset_worker(bs, (u64)384);
    }
    if (bs.count() != (u64)512) { return 1; }
    match (bs.find_first_set()) {
        some(i) => { if (i != (u64)0) { return 2; } },
        none() => { return 2; }
    }
    bs.clear_all();
    if (bs.count() != (u64)0) { return 3; }

    // 2. seqlock
    auto sl = seqlock<seq_pair>.new(seq_pair{a: (u64)0, b: (u64)0});
    atomic<bool> sdone = atomic_new(false);
    parallel {
        seqlock_writer(sl, sdone);
        seqlock_reader(sl, sdone);
        seqlock_reader(sl, sdone);
    }

    // 3. spsc_ring (wait-free FIFO + full backpressure)
    auto spsc_opt = spsc_ring<u64>.new((u64)64);
    match move(spsc_opt) {
        some(sq) => {
            parallel {
                spsc_prod(sq);
                spsc_cons(sq);
            }
            if (!sq.is_empty()) { return 5; }
        },
        none() => { return 5; }
    }

    // 4. mpsc_queue (3 producers + 1 consumer)
    auto mpsc_opt = mpsc_queue<u64>.new((u64)64);
    match move(mpsc_opt) {
        some(mq) => {
            atomic<u64> msum = atomic_new((u64)0);
            parallel {
                mpsc_prod(mq, (u64)1, (u64)2000);
                mpsc_prod(mq, (u64)2, (u64)2000);
                mpsc_prod(mq, (u64)3, (u64)2000);
                mpsc_cons(mq, (u64)6000, msum);
            }
            u64 expected_sum = (u64)6 * (u64)2000 * (u64)100000 + (u64)3 * ((u64)2000 * (u64)2001 / (u64)2);
            if (msum.load() != expected_sum) { return 6; }
        },
        none() => { return 6; }
    }

    // 5. mpmc_queue (2 producers + 2 consumers)
    auto mpmc_opt = mpmc_queue<u64>.new((u64)64);
    match move(mpmc_opt) {
        some(q) => {
            atomic<u64> rem = atomic_new((u64)6000);
            atomic<u64> psum = atomic_new((u64)0);
            parallel {
                mpmc_prod(q, (u64)0, (u64)3000);
                mpmc_prod(q, (u64)3000, (u64)3000);
                mpmc_cons(q, rem, psum);
                mpmc_cons(q, rem, psum);
            }
            u64 expected = (u64)6000 * (u64)6001 / (u64)2;
            if (psum.load() != expected) { return 7; }
        },
        none() => { return 7; }
    }

    // 6. epoch_domain
    auto ebr_opt = epoch_domain.new();
    match move(ebr_opt) {
        some(ebr) => {
            auto t0 = ebr.register_thread();
            u64 tid = (u64)0;
            match (t0) { some(x) => { tid = x; }, none() => { return 8; } }
            ebr.enter(tid);
            unsafe {
                void* p = calloc((u64)1, (u64)32);
                if (!ebr.retire((u64)p)) { return 8; }
            }
            if (ebr.reclaim() != (u64)0) { return 9; } // cannot reclaim while active
            ebr.exit(tid);
            ebr.try_advance();
            ebr.try_advance();
            if (ebr.reclaim() != (u64)1) { return 10; }
            if (ebr.pending_count() != (u64)0) { return 11; }
            ebr.unregister_thread(tid);
        },
        none() => { return 8; }
    }

    // 7. hazard_domain
    auto hz_opt = hazard_domain.new();
    match move(hz_opt) {
        some(hz) => {
            auto s0 = hz.acquire_slot();
            u64 sl_id = (u64)0;
            match (s0) { some(x) => { sl_id = x; }, none() => { return 12; } }
            u64 pa = (u64)0;
            unsafe { pa = (u64)calloc((u64)1, (u64)32); }
            hz.protect(sl_id, pa);
            if (!hz.is_protected(pa)) { return 13; }
            if (!hz.retire(pa)) { return 14; }
            if (hz.scan() != (u64)0) { return 15; } // still protected!
            hz.clear(sl_id);
            if (hz.scan() != (u64)1) { return 16; }
            if (hz.pending_count() != (u64)0) { return 17; }
            hz.release_slot(sl_id);
        },
        none() => { return 12; }
    }

    // 8. atomic_stack (ABA-safe generation-tagged Treiber stack)
    auto st_opt = atomic_stack<u64>.new((u64)128);
    match move(st_opt) {
        some(st) => {
            atomic<u64> psum = atomic_new((u64)0);
            parallel {
                stack_worker(st, (u64)1, psum);
                stack_worker(st, (u64)2, psum);
            }
            while (true) {
                auto p = st.try_pop();
                match (p) {
                    some(v) => { psum.fetch_add(v, memory_order.acq_rel); },
                    none() => { break; }
                }
            }
            u64 expected = (u64)3 * (u64)3000 * (u64)10000 + (u64)2 * ((u64)3000 * (u64)3001 / (u64)2);
            if (psum.load() != expected) { return 19; }
        },
        none() => { return 18; }
    }

    // 9. work_stealing_deque (Chase-Lev)
    auto dq_opt = work_stealing_deque<u64>.new((u64)128);
    match move(dq_opt) {
        some(dq) => {
            atomic<u64> ddone = atomic_new((u64)0);
            atomic<u64> dsum = atomic_new((u64)0);
            parallel {
                ws_owner(dq, ddone, dsum);
                ws_thief(dq, ddone, dsum);
                ws_thief(dq, ddone, dsum);
            }
            u64 expected = (u64)4000 * (u64)4001 / (u64)2;
            if (dsum.load() != expected) { return 20; }
        },
        none() => { return 20; }
    }

    // 10. concurrent_map_u64 (including 0, UINT64_MAX, and tombstone reuse)
    auto mp_opt = concurrent_map_u64.new((u64)2048);
    match move(mp_opt) {
        some(mp) => {
            if (!mp.insert((u64)0, (u64)101)) { return 21; }
            if (!mp.insert((u64)18446744073709551615, (u64)202)) { return 22; }
            match (mp.get((u64)0)) { some(v) => { if (v != (u64)101) { return 23; } }, none() => { return 23; } }
            match (mp.get((u64)18446744073709551615)) { some(v) => { if (v != (u64)202) { return 24; } }, none() => { return 24; } }
            parallel {
                cmap_worker(mp, (u64)1);
                cmap_worker(mp, (u64)2);
                cmap_worker(mp, (u64)3);
                cmap_worker(mp, (u64)4);
            }
            if (mp.len() != (u64)402) { return 25; }
        },
        none() => { return 21; }
    }

    return 0;
}
"""
    compile_and_run(td, "conc_o0", src, opt="-O0")
    compile_and_run(td, "conc_o3", src, opt="-O3")
    compile_and_run(td, "conc_tsan", src, opt="-O2", tsan=True)
    compile_and_run(td, "conc_asan", src, opt="-O2", asan=True)


def test_unique_move_drop_counts(td):
    print("  [5/5] Move-only unique struct drop-count verification in spsc_ring/mpmc_queue/atomic_stack...")
    src = """
import std.concurrent;

u64 g_drops = (u64)0;

unique struct token {
    u64 id;
}

impl token {
    @destroy fn void finish(self*) {
        g_drops = g_drops +% (u64)1;
    }
}

pub fn i32 main() {
    // 1. spsc_ring: full push preserves value, popped + leftover drop EXACTLY once each
    {
        auto q_opt = spsc_ring<token>.new((u64)2);
        match move(q_opt) {
            some(q) => {
                token t1 = token{id: (u64)1};
                token t2 = token{id: (u64)2};
                token t3 = token{id: (u64)3};
                match (q.try_push(take t1)) { ok(_) => {}, err(_) => { return 1; } }
                match (q.try_push(take t2)) { ok(_) => {}, err(_) => { return 2; } }
                // Ring is full: t3 MUST be returned intact via err(back)
                match (q.try_push(take t3)) {
                    ok(_) => { return 3; },
                    err(back) => {
                        if (back.id != (u64)3) { return 4; }
                    } // back drops here (drop #1)
                }
                if (g_drops != (u64)1) { return 5; }
                // Pop t1 (drops here -> drop #2)
                match (q.try_pop()) {
                    some(p) => { if (p.id != (u64)1) { return 6; } },
                    none() => { return 7; }
                }
                if (g_drops != (u64)2) { return 8; }
                // t2 left in ring: drops inside q.@destroy (drop #3)
            },
            none() => { return 9; }
        }
    }
    if (g_drops != (u64)3) { return 10; }

    // 2. mpmc_queue: leftover + popped + rejected exact drop count
    {
        auto q_opt = mpmc_queue<token>.new((u64)2);
        match move(q_opt) {
            some(q) => {
                match (q.try_push(take token{id: (u64)10})) { ok(_) => {}, err(_) => { return 11; } }
                match (q.try_push(take token{id: (u64)11})) { ok(_) => {}, err(_) => { return 12; } }
                match (q.try_push(take token{id: (u64)12})) {
                    ok(_) => { return 13; },
                    err(b) => { if (b.id != (u64)12) { return 14; } }
                } // drop #4
            },
            none() => { return 15; }
        }
    }
    if (g_drops != (u64)6) { return 16; }

    // 3. atomic_stack: leftover + popped + rejected exact drop count
    {
        auto st_opt = atomic_stack<token>.new((u64)2);
        match move(st_opt) {
            some(st) => {
                match (st.try_push(take token{id: (u64)20})) { ok(_) => {}, err(_) => { return 17; } }
                match (st.try_push(take token{id: (u64)21})) { ok(_) => {}, err(_) => { return 18; } }
                match (st.try_push(take token{id: (u64)22})) {
                    ok(_) => { return 19; },
                    err(b) => { if (b.id != (u64)22) { return 20; } }
                } // drop #7
                match (st.try_pop()) {
                    some(p) => { if (p.id != (u64)21) { return 21; } },
                    none() => { return 22; }
                } // drop #8
            },
            none() => { return 23; }
        }
    }
    if (g_drops != (u64)9) { return 24; }
    return 0;
}
"""
    compile_and_run(td, "move_drops_o0", src, opt="-O0")
    compile_and_run(td, "move_drops_o3", src, opt="-O3")
    compile_and_run(td, "move_drops_asan", src, opt="-O2", asan=True)


def test_wave13_14_hb_and_dyn_waitfree(td):
    cases = [
        ("wf_dyn_ok", """
@progress(wait_free)
pub fn u64 sum_dyn(atomic<u64> c, u64 n) {
    linearize();
    u64 acc = 0;
    for (u64 i = 0; i < n; i += 1) { acc = acc +% c.fetch_add(1); }
    return acc;
}
""", True, None),
        ("wf_dyn_bad_step", """
@progress(wait_free)
pub fn u64 sum_dyn(atomic<u64> c, u64 n) {
    linearize();
    u64 acc = 0;
    for (u64 i = 0; i < n; i += 2) { acc = acc +% c.fetch_add(1); }
    return acc;
}
""", False, "unbounded"),
        ("wf_dyn_bad_le", """
@progress(wait_free)
pub fn u64 sum_dyn(atomic<u64> c, u64 n) {
    linearize();
    u64 acc = 0;
    for (u64 i = 0; i <= n; i += 1) { acc = acc +% c.fetch_add(1); }
    return acc;
}
""", False, "unbounded"),
        ("hb_pub_bad", """
pub fn void pub_bad(mut [4]u64 buf, atomic<u64> flag, u64 v) {
    buf[0] = v;
    flag.store(1, memory_order.relaxed);
}
""", False, "ARM64 publication race"),
        ("hb_pub_rel_ok", """
pub fn void pub_rel(mut [4]u64 buf, atomic<u64> flag, u64 v) {
    buf[0] = v;
    flag.store(1, memory_order.release);
}
""", True, None),
        ("hb_pub_fence_ok", """
pub fn void pub_fence(mut [4]u64 buf, atomic<u64> flag, u64 v) {
    buf[0] = v;
    atomic_fence(memory_order.release);
    flag.store(1, memory_order.relaxed);
}
""", True, None),
        ("hb_acq_bad", """
pub fn u64 acq_bad(mut [4]u64 buf, atomic<u64> flag) {
    u64 f = flag.load(memory_order.relaxed);
    if (f != 0) { return buf[0]; }
    return 0;
}
""", False, "ARM64 visibility race"),
        ("hb_acq_ok", """
pub fn u64 acq_ok(mut [4]u64 buf, atomic<u64> flag) {
    u64 f = flag.load(memory_order.acquire);
    if (f != 0) { return buf[0]; }
    return 0;
}
""", True, None),
        ("hb_stats_ok", """
pub fn u64 bump_stats(atomic<u64> hits) {
    return hits.fetch_add(1, memory_order.relaxed);
}
""", True, None),
    ]
    for nm, src, exp_ok, msg in cases:
        p = td / f"{nm}.wky"
        p.write_text(src)
        r = subprocess.run([STILL, "--check", "--check-concurrency", str(p)],
                           capture_output=True, text=True)
        assert (r.returncode == 0) == exp_ok, (nm, exp_ok, r.returncode, r.stdout, r.stderr)
        if msg:
            assert msg in r.stderr, (nm, msg, r.stderr)
    print("  [ok] ARM64 release/acquire happens-before & dynamic-bound wait-free loops")


def main():
    print("Running Whisky Atomics & Lock-Free Concurrency suite...")
    with tempfile.TemporaryDirectory() as tmp:
        td = Path(tmp)
        test_static_negatives(td)
        test_verifier_upgrades(td)
        test_wave13_14_hb_and_dyn_waitfree(td)
        test_runtime_all_ops_and_wait_notify(td)
        test_concurrent_structures_and_move_drops(td)
        test_unique_move_drop_counts(td)
    print("Atomics & Lock-Free Concurrency suite PASSED.")


if __name__ == "__main__":
    main()
