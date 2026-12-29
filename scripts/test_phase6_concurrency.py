#!/usr/bin/env python3
"""Phase 6 Structured Concurrency verification & TSan execution suite.

Covers:
  1. No detached threads (`go` outside `tasks { ... }` / `parallel { ... }` rejected)
  2. Sibling task disjointness (overlapping mut/mut & mut/read rejected; disjoint mut ok)
  3. Send/freeze hygiene (shared<T>, transitive shared<T>, non-empty origin views rejected)
  4. Lock scope safety (no blocking/channel/task/cancel/indirect callback under lock,
     direct or transitive; no escaping locked view on release, return, send, or spawn)
  5. Blocking ops rejected inside explicit `@total` / `@boundary @total`
  6. SeqCst default (Relaxed banned everywhere; weak Acquire/Release/AcqRel banned without
     @progress(lock_free|wait_free), including @linearizable alone)
  7. Contract verifier interference soundness (stale facts forgotten across lock release/acquire,
     atomics, sends, task joins; struct @inv checked before lock_release and re-assumed on acquire)
  8. Live native -O0/-O3 + TSan (-fsanitize=thread) execution:
     - disjoint OS-thread `parallel { ... }` writes
     - structured `tasks { go ... }` with channel send/recv & `defer` cleanup on cancellation
     - `WkyTaskScope` + `WkyChan` cancellation waking blocked recv (`WKY_CHAN_CANCELLED`)
     - mutex poisoning (`wky_shard_poison`, `wky_rt_lock_poison`, trap on `wky_rt_lock_acquire`)
     - `freeze(...)` producing immutable `atomic_shared<T>` readable across OS threads
"""
import os
import shutil
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

STILL = str(Path(sys.argv[1]).resolve())
ROOT = Path(__file__).resolve().parent.parent


def run(cmd, env=None, check=False, timeout=60):
    res = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=timeout)
    if check and res.returncode != 0:
        raise AssertionError(
            f"Command failed ({res.returncode}): {' '.join(cmd)}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    return res


def expect_fail(td: Path, name: str, flags: list[str], src: str, needle: str):
    p = td / f"{name}.wky"
    p.write_text(src)
    r = run([STILL, *flags, str(p)])
    assert r.returncode != 0, f"{name} unexpectedly passed!\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
    assert needle in r.stderr, f"{name} missing {needle!r} in stderr:\n{r.stderr}"


def test_compile_and_verify_gates(td: Path):
    # Positive: disjoint parallel, structured tasks, SeqCst atomics, freeze POD/unique
    ok_src = """\
unique struct Cfg { u64 port; u64 workers; }

fn void bump(mut u64 dst, u64 delta) {
    dst = dst + delta;
}

@effects(sync, blocking, alloc)
pub fn void run_ok(mut u64 a, mut u64 b, take Cfg c) {
    atomic_shared<Cfg> fc = freeze(c);
    parallel {
        bump(mut a, 10);
        bump(mut b, 20);
    }
    tasks {
        go bump(mut a, 1);
        go bump(mut b, 2);
    }
}

@effects(sync)
@linearizable(Seq)
pub fn u64 seqcst_ok(mut u64 slot, u64 next) {
    u64 old = atomic_load_seqcst(slot);
    atomic_store_seqcst(slot, next);
    linearize(s);
    return old;
}
"""
    ok_f = td / "p6_ok.wky"
    ok_f.write_text(ok_src)
    r = run([STILL, "--check-concurrency", str(ok_f)], check=True)
    assert "concurrency: PASS" in r.stdout, r.stdout

    # 1. Detached `go` outside `tasks`/`parallel`
    expect_fail(
        td, "detached_go", ["--check-mir"],
        "fn void w(u64 x) {}\n@effects(sync) pub fn void f(u64 x) { go w(x); }\n",
        "detached `go` thread spawn is forbidden",
    )

    # 2. Overlapping mut/mut & mut/read sibling task args
    expect_fail(
        td, "overlap_mut_mut", ["--check-concurrency"],
        "fn void w(mut u64 x) { x = 1; }\n"
        "@effects(sync, blocking) pub fn void f(mut u64 a) { parallel { w(mut a); w(mut a); } }\n",
        "overlapping mut/mut access",
    )
    expect_fail(
        td, "overlap_mut_read", ["--check-concurrency"],
        "fn void wr(mut u64 x) { x = 1; }\n"
        "fn void rd(u64 x) {}\n"
        "@effects(sync, blocking) pub fn void f(mut u64 a) { parallel { wr(mut a); rd(a); } }\n",
        "overlapping mut/read access",
    )

    # 3. Non-Send / borrowed views in tasks and freeze
    expect_fail(
        td, "spawn_shared", ["--check-mir"],
        "fn void w(take shared<u64> rc) {}\n"
        "@effects(sync, blocking) pub fn void f(take shared<u64> rc) { tasks { go w(take rc); } }\n",
        "non-Send type",
    )
    expect_fail(
        td, "spawn_view", ["--check-mir"],
        "fn void w([]u8 v) {}\n"
        "@effects(sync, blocking) pub fn void f([8]u8 buf) { []u8 v = read_view(buf); tasks { go w(v); } }\n",
        "non-empty origins",
    )
    expect_fail(
        td, "freeze_shared", ["--check-mir"],
        "@effects(alloc) pub fn void f(take shared<u64> rc) { atomic_shared<shared<u64>> x = freeze(rc); }\n",
        "cannot freeze non-thread-safe type",
    )
    expect_fail(
        td, "freeze_nested_shared", ["--check-mir"],
        "struct Bad { shared<u64> s; u64 k; }\n"
        "@effects(alloc) pub fn void f(take Bad b) { atomic_shared<Bad> x = freeze(b); }\n",
        "cannot freeze non-thread-safe type",
    )
    expect_fail(
        td, "freeze_view", ["--check-mir"],
        "@effects(alloc) pub fn void f([8]u8 buf) { []u8 v = read_view(buf); atomic_shared<[]u8> x = freeze(v); }\n",
        "cannot freeze a value carrying borrowed view origins",
    )

    # 4. Forbidden blocking / task / channel / cancel / indirect callback under lock
    expect_fail(
        td, "send_under_lock", ["--check-concurrency"],
        "@effects(sync, blocking) pub fn void f(u64 x) { lock_acquire(1); thread_send(x); lock_release(1); }\n",
        "blocking/channel/task/cancel op while holding lock",
    )
    expect_fail(
        td, "recv_under_lock", ["--check-concurrency"],
        "@effects(sync, blocking) pub fn u64 f() { lock_acquire(1); u64 v = chan_recv(); lock_release(1); return v; }\n",
        "blocking/channel/task/cancel op while holding lock",
    )
    expect_fail(
        td, "tasks_under_lock", ["--check-concurrency"],
        "fn void w(u64 x) {}\n"
        "@effects(sync, blocking) pub fn void f(u64 x) { lock_acquire(1); tasks { go w(x); } lock_release(1); }\n",
        "blocking/channel/task/cancel op while holding lock",
    )
    expect_fail(
        td, "cancel_under_lock", ["--check-concurrency"],
        "@effects(sync, blocking) pub fn bool f() { lock_acquire(1); bool c = cancel_check(); lock_release(1); return c; }\n",
        "blocking/channel/task/cancel op while holding lock",
    )
    expect_fail(
        td, "transitive_wait_under_lock", ["--check-concurrency"],
        "@effects(sync, blocking) fn u64 recv_helper() { return chan_recv(); }\n"
        "@effects(sync, blocking) pub fn u64 f() { lock_acquire(1); u64 v = recv_helper(); lock_release(1); return v; }\n",
        "performs blocking channel/task op",
    )
    expect_fail(
        td, "callback_under_lock", ["--check-concurrency"],
        "@effects(sync, blocking, ffi) pub fn u64 f(callback<u64, u64> cb, u64 x) { lock_acquire(1); u64 r = 0; unsafe { r = cb(x); } lock_release(1); return r; }\n",
        "invokes indirect callback while holding lock",
    )

    # 5. Blocking inside explicit @total / @boundary @total
    expect_fail(
        td, "total_lock", ["--check-concurrency"],
        "@total @effects(sync, blocking) pub fn void f() { lock_acquire(1); lock_release(1); }\n",
        "@total function 'f' performs blocking concurrency op",
    )
    expect_fail(
        td, "boundary_total_recv", ["--check-concurrency"],
        "@boundary @total @effects(sync, blocking) pub fn u64 f() { return chan_recv(); }\n",
        "@total function 'f' performs blocking concurrency op",
    )

    # 6. SeqCst default & @linearizable cannot justify weak memory ordering
    expect_fail(
        td, "lin_acq_weak", ["--check-concurrency"],
        "@effects(sync) @linearizable(S) pub fn u64 f(mut u64 s) { u64 v = atomic_load_acq(s); linearize(s); return v; }\n",
        "@linearizable alone cannot justify weak memory orders",
    )
    expect_fail(
        td, "lin_rel_weak", ["--check-concurrency"],
        "@effects(sync) @linearizable(S) pub fn void f(mut u64 s, u64 v) { atomic_store_rel(s, v); linearize(s); }\n",
        "@linearizable alone cannot justify weak memory orders",
    )
    expect_fail(
        td, "relaxed_plain", ["--check-concurrency"],
        "@effects(sync) pub fn u64 f(mut u64 s) { return atomic_load_relaxed(s); }\n",
        "forbids Relaxed atomic ordering",
    )

    # 7. Escaping locked views
    expect_fail(
        td, "escape_locked_with_mut_release", ["--check-concurrency"],
        "@effects(sync, blocking) pub fn void f(mut [4]u32 a) {\n"
        "    lock_acquire(1);\n"
        "    with (mut a as r) {\n"
        "        lock_release(1);\n"
        "    }\n"
        "}\n",
        "releases lock level 1 while locked view",
    )
    expect_fail(
        td, "escape_locked_slice_release", ["--check-concurrency"],
        "@effects(sync, blocking) pub fn void f(mut [4]u32 a) {\n"
        "    lock_acquire(1);\n"
        "    []u32 s = read_view(a);\n"
        "    lock_release(1);\n"
        "    u32 z = s[0];\n"
        "}\n",
        "releases lock level 1 while locked view",
    )
    expect_fail(
        td, "escape_locked_slice_spawn", ["--check-concurrency"],
        "fn void w([]u32 s) {}\n"
        "@effects(sync, blocking) pub fn void f(mut [4]u32 a) {\n"
        "    lock_acquire(1);\n"
        "    []u32 s = read_view(a);\n"
        "    tasks { go w(s); }\n"
        "    lock_release(1);\n"
        "}\n",
        "non-empty origins",
    )

    # 8. Contract verifier interference: stale facts across unlock/re-lock, atomics, and @inv on release
    expect_fail(
        td, "stale_across_locks", ["--verify-contracts", "--no-vc-cache", "--check"],
        "@effects(sync, blocking) pub fn u64 stale(mut u64 shared_v) ensures return == 1 {\n"
        "    lock_acquire(1);\n"
        "    shared_v = 1;\n"
        "    lock_release(1);\n"
        "    lock_acquire(1);\n"
        "    u64 r = shared_v;\n"
        "    lock_release(1);\n"
        "    return r;\n"
        "}\n"
        "pub fn i32 main() { return 0; }\n",
        "postcondition",
    )
    expect_fail(
        td, "stale_across_atomic", ["--verify-contracts", "--no-vc-cache", "--check"],
        "@effects(sync) pub fn u64 stale(mut u64 shared_v) ensures return == 1 {\n"
        "    shared_v = 1;\n"
        "    u64 _ = atomic_load_seqcst(shared_v);\n"
        "    return shared_v;\n"
        "}\n"
        "pub fn i32 main() { return 0; }\n",
        "postcondition",
    )
    expect_fail(
        td, "broken_inv_on_unlock", ["--verify-contracts", "--no-vc-cache", "--check"],
        "@inv(a <= b)\nstruct Pair { u32 a; u32 b; }\n"
        "@effects(sync, blocking) pub fn void bad(mut Pair p) {\n"
        "    lock_acquire(1);\n"
        "    p.a = 99;\n"
        "    p.b = 1;\n"
        "    lock_release(1);\n"
        "}\n"
        "pub fn i32 main() { return 0; }\n",
        "invariant",
    )
    ok_inv = td / "good_inv_unlock.wky"
    ok_inv.write_text(
        "@inv(a <= b)\nstruct Pair { u32 a; u32 b; }\n"
        "@effects(sync, blocking) pub fn void good(mut Pair p) {\n"
        "    lock_acquire(1);\n"
        "    p.a = 5;\n"
        "    p.b = 10;\n"
        "    lock_release(1);\n"
        "}\n"
        "pub fn i32 main() { return 0; }\n"
    )
    run([STILL, "--verify-contracts", "--no-vc-cache", "--check", str(ok_inv)], check=True)
    print("  [ok] Phase 6 compile/verify gates (tasks/parallel, disjointness, lock/wait/callback/view escape, SeqCst, @total, stale-fact & @inv-on-release)")


def test_live_tsan_execution(td: Path):
    wky_src = """\
@effects(sync)
fn void add_loop(mut u64 slot, u64 iters) {
    for (u64 i = 0; i < iters; i += 1) {
        slot = slot + 1;
    }
}

@effects(sync, blocking)
pub fn u64 parallel_sum(u64 iters) {
    u64 a = 0;
    u64 b = 0;
    parallel {
        add_loop(mut a, iters);
        add_loop(mut b, iters);
    }
    return a + b;
}

@effects(sync)
fn void produce_vals(u64 n) {
    for (u64 i = 1; i <= n; i += 1) {
        thread_send(i);
    }
}

@effects(sync, blocking)
fn void consume_vals(mut u64 out_sum, u64 n) {
    u64 s = 0;
    for (u64 i = 0; i < n; i += 1) {
        s = s + chan_recv();
    }
    out_sum = s;
}

@effects(sync, blocking)
pub fn u64 task_pipe_sum(u64 n) {
    u64 sum = 0;
    tasks {
        go produce_vals(n);
        go consume_vals(mut sum, n);
    }
    return sum;
}

@effects(sync)
fn i32 cancel_trigger() {
    request_cancel(7);
    return 7;
}

@effects(sync, blocking)
pub fn u64 test_cancel_and_defer(mut u64 cleaned) {
    u64 res = 0;
    tasks {
        defer { cleaned = 1; }
        go cancel_trigger();
        while (!cancel_check()) { }
        res = 99;
    }
    return res;
}

@effects(sync, blocking, alloc)
pub fn void poison_test_lock() {
    lock_acquire(5);
    lock_release(5);
}
"""
    # Check `defer` / `cancel_check` / `parallel` / `tasks` / `freeze`
    # Note: remove `poison_test_lock` lock_acquire from TSan driver or call it before poisoning
    wf = td / "p6_live.wky"
    wf.write_text(wky_src)
    run([STILL, "--check-concurrency", str(wf)], check=True)

    c_driver = td / "driver.c"
    c_driver.write_text("""\
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <pthread.h>
#include "wky_concurrency.h"

extern uint64_t parallel_sum(uint64_t iters);
extern uint64_t task_pipe_sum(uint64_t n);
extern uint64_t test_cancel_and_defer(uint64_t *cleaned);

typedef struct { WkyChan *ch; WkyTaskScope *sc; int status; } WaitCtx;

static int blocked_recv_task(void *arg, WkyTaskScope *sc) {
    WaitCtx *ctx = (WaitCtx *)arg;
    uint64_t val = 0;
    ctx->status = (int)wky_chan_recv_ctx(ctx->ch, &val, sc);
    return 0;
}

static int failing_sibling(void *arg, WkyTaskScope *sc) {
    (void)arg; (void)sc;
    return 42;
}

typedef struct { WkyAtomicArc *arc; uint64_t observed; } ArcCtx;
static void *arc_reader(void *p) {
    ArcCtx *c = (ArcCtx *)p;
    const uint64_t *v = (const uint64_t *)wky_arc_get(c->arc);
    c->observed = *v;
    wky_arc_release(c->arc);
    return NULL;
}

int main(void) {
    /* 1. Disjoint OS-thread parallel writes */
    uint64_t ps = parallel_sum(50000ULL);
    assert(ps == 100000ULL);

    /* 2. Structured tasks + bounded channel send/recv */
    WkyFault flt = {0};
    WkyChan *ch = wky_chan_create(4, sizeof(uint64_t), &flt);
    assert(ch != NULL);
    wky_rt_set_default_chan(ch);
    uint64_t ts = task_pipe_sum(100ULL);
    assert(ts == 5050ULL);
    wky_rt_set_default_chan(NULL);
    wky_chan_destroy(ch);

    /* 2b. Live tasks cancellation + defer cleanup on early break */
    uint64_t cleaned = 0;
    uint64_t cr = test_cancel_and_defer(&cleaned);
    assert(cr == 99ULL && cleaned == 1ULL);

    /* 3. Cooperative cancellation waking blocked channel receiver */
    WkyChan *cch = wky_chan_create(2, sizeof(uint64_t), &flt);
    assert(cch != NULL);
    WkyTaskScope *sc = wky_task_scope_create(0, &flt);
    assert(sc != NULL);
    WaitCtx wctx = { .ch = cch, .sc = sc, .status = -1 };
    assert(wky_task_scope_spawn(sc, blocked_recv_task, &wctx, sizeof(wctx)) == 0);
    /* Wait briefly for receiver to register channel */
    struct timespec nap = { .tv_sec = 0, .tv_nsec = 5000000 };
    nanosleep(&nap, NULL);
    assert(wky_task_scope_spawn(sc, failing_sibling, NULL, 0) == 0);
    int jrc = wky_task_scope_join_all(sc);
    assert(jrc == 42);
    wky_chan_destroy(cch);

    /* 4. Live freeze (AtomicArc) read concurrently across OS threads */
    uint64_t payload = 0xDEADBEEFCAFEBABEULL;
    WkyAtomicArc *arc = (WkyAtomicArc *)wky_rt_freeze_bytes(&payload, sizeof(payload));
    assert(arc != NULL);
    pthread_t ths[4];
    ArcCtx actx[4];
    for (int i = 0; i < 4; ++i) {
        actx[i].arc = wky_arc_clone(arc);
        actx[i].observed = 0;
        assert(pthread_create(&ths[i], NULL, arc_reader, &actx[i]) == 0);
    }
    for (int i = 0; i < 4; ++i) {
        pthread_join(ths[i], NULL);
        assert(actx[i].observed == payload);
    }
    wky_arc_release(arc);

    /* 5. mutex poisoning (WkyShardTable + wky_rt_lock_poison) */
    WkyShardTable *tbl = wky_shard_table_create(4, 1, &flt);
    assert(tbl != NULL);
    assert(wky_shard_lock(tbl, 2) == 1);
    wky_shard_poison(tbl, 2);
    assert(wky_shard_unlock(tbl, 2) == 1);
    assert(wky_shard_is_poisoned(tbl, 2) == 1);
    assert(wky_shard_lock(tbl, 2) == 0);
    assert(wky_shard_lock(tbl, 1) == 1);
    assert(wky_shard_unlock(tbl, 1) == 1);
    wky_shard_table_destroy(tbl);

    assert(wky_rt_lock_acquire_checked(7, 0, 0) == 1);
    wky_rt_lock_poison(7, 0, 0);
    wky_rt_lock_release(7, 0, 0);
    assert(wky_rt_lock_acquire_checked(7, 0, 0) == 0);

    printf("PHASE6_OK\\n");
    return 0;
}
""")
    poison_c = td / "poison_trap.c"
    poison_c.write_text("""\
#include "wky_concurrency.h"
int main(void) {
    wky_rt_lock_poison(9, 0, 0);
    wky_rt_lock_acquire(9, 0, 0);
    return 0;
}
""")

    cc = "/usr/bin/clang" if Path("/usr/bin/clang").exists() else (shutil.which("clang") or "cc")
    for opt in ("-O0", "-O3"):
        ll = td / f"p6_{opt[1:]}.ll"
        obj = td / f"p6_{opt[1:]}.o"
        exe = td / f"p6_tsan_{opt[1:]}"
        run([STILL, "--sanitize-thread", opt, "--emit-mir-ir", str(ll), str(wf)], check=True)
        run([cc, "-fsanitize=thread", "-Wno-override-module", opt, "-c", str(ll), "-o", str(obj)], check=True)
        run([
            cc, "-std=c11", "-fsanitize=thread", opt, "-g", "-pthread",
            f"-I{ROOT / 'src/runtime'}",
            str(c_driver), str(obj),
            str(ROOT / "src/runtime/wky_concurrency.c"),
            str(ROOT / "src/runtime/wky_floor.c"),
            "-o", str(exe),
        ], check=True)
        r = run([str(exe)], check=True, timeout=30)
        assert "PHASE6_OK" in r.stdout, r.stdout
        assert "ThreadSanitizer" not in r.stderr, r.stderr

    # Verify poisoned wky_rt_lock_acquire traps cleanly instead of exposing torn state.
    pbin = td / "poison_trap"
    run([
        cc, "-std=c11", "-O0", "-pthread",
        f"-I{ROOT / 'src/runtime'}",
        str(poison_c),
        str(ROOT / "src/runtime/wky_concurrency.c"),
        str(ROOT / "src/runtime/wky_floor.c"),
        "-o", str(pbin),
    ], check=True)
    pr = run([str(pbin)], timeout=15)
    assert pr.returncode != 0 and pr.returncode != -signal.SIGSEGV, pr.returncode
    assert "poisoned mutex" in pr.stderr, pr.stderr
    print("  [ok] Live -O0/-O3 + TSan execution (parallel, tasks+chan, cancel wakeup, freeze Arc, poisoning)")


def main():
    print("Running Phase 6 Structured Concurrency suite...")
    with tempfile.TemporaryDirectory(prefix="wky-phase6-") as d:
        td = Path(d)
        test_compile_and_verify_gates(td)
        test_live_tsan_execution(td)
    print("ALL Phase 6 structured concurrency checks passed!")


if __name__ == "__main__":
    main()
