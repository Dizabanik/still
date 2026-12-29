#!/usr/bin/env python3
"""End-to-end Phase 4 Hardened OS-Thread Concurrency & Anti-Gaming test suite.

Covers:
  1. Send safety (origin == empty + mir_type_is_send: bans views, shared<T>, transitive shared<T>)
  2. Static lock-level deadlock ordering (intra-CFG + inter-procedural + recursion + lock leaks + @secret lock ban)
  3. @linearizable(State) lock fast path & unsynchronized-path rejection
  4. @progress(sharded(K)) certified via live cvc5 1.5.0 CPC + Ethos 0.3.0 (--strict-cert):
     bounds safety, constructive surjectivity over all K shards, global-lock ban, @align(64) cache-line check
  5. @progress(wait_free) & @progress(lock_free): anti-global-mutex, anti-spinlock (busy-wait,
     constant-CAS, disguised load-CAS-unlock), and weak-memory Relaxed ordering rejection
  6. Delta-check & spec-binder concurrency assurance weakening detection
  7. Live wky_concurrency.c OS-thread stress test under TSan (-fsanitize=thread) AND ASan+UBSan
  8. Deterministic 0%-jitter 4-core MESI contention gate (--meter-mesi):
     passes @align(64) 16-shard; rejects global mutex, packed false-sharing, and skewed hashes
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

STILL = str(Path(sys.argv[1]).resolve())
ROOT = Path(__file__).resolve().parent.parent

_CVC5_MAC = ROOT / "third_party/cvc5-bin/cvc5-macOS-arm64-static/bin/cvc5"
_CVC5_LIN = ROOT / "third_party/cvc5-bin/cvc5-Linux-x86_64-static/bin/cvc5"
CVC5_CAND = _CVC5_MAC if _CVC5_MAC.exists() else _CVC5_LIN
ETHOS_CAND = ROOT / "third_party/ethos-bin/ethos"
CPC_SIG_CAND = ROOT / "third_party/cvc5/proofs/eo/cpc/Cpc.eo"


def tool_env():
    env = os.environ.copy()
    extras = []
    for p in (CVC5_CAND.parent, ETHOS_CAND.parent):
        if p.exists():
            extras.append(str(p))
    if extras:
        env["PATH"] = ":".join(extras) + ":" + env.get("PATH", "")
    if CPC_SIG_CAND.exists():
        env["WKY_ETHOS_CPC_SIG"] = str(CPC_SIG_CAND)
    return env


def run(cmd, env=None, check=False, timeout=60):
    res = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=timeout)
    if check and res.returncode != 0:
        raise AssertionError(
            f"Command failed ({res.returncode}): {' '.join(cmd)}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    return res


def test_send_safety():
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        # Valid sends: POD u64, unique struct with POD, atomic_shared<u64>
        ok_f = td / "send_ok.wky"
        ok_f.write_text("""\
unique struct Packet { u64 id; u64 payload; }

@boundary
@effects(sync, alloc)
pub fn send_good(u64 x, take Packet p, take atomic_shared<u64> arc) -> void {
    thread_send(x);
    thread_send(p);
    thread_send(arc);
}
""")
        run([STILL, "--check-mir", str(ok_f)], check=True)

        # Reject: sending borrowed view across threads (origin != empty)
        bad_view = td / "send_view.wky"
        bad_view.write_text("""\
@effects(sync)
pub fn send_bad_view([8]u8 buf) -> void {
    []u8 v = read_view(buf);
    thread_send(v);
}
""")
        r = run([STILL, "--check-mir", str(bad_view)])
        assert r.returncode != 0 and "non-empty origins" in r.stderr, r.stderr

        # Reject: sending single-threaded non-atomic shared<u64> across threads
        bad_shared = td / "send_shared.wky"
        bad_shared.write_text("""\
@effects(sync)
pub fn send_bad_shared(take shared<u64> rc) -> void {
    thread_send(rc);
}
""")
        r = run([STILL, "--check-mir", str(bad_shared)])
        assert r.returncode != 0 and "non-thread-safe type" in r.stderr, r.stderr

        # Reject: transitive shared<u64> hidden inside a struct
        bad_trans = td / "send_trans.wky"
        bad_trans.write_text("""\
struct Sneaky { shared<u64> inner; u64 tag; }
@effects(sync)
pub fn send_bad_struct(take Sneaky s) -> void {
    thread_send(s);
}
""")
        r = run([STILL, "--check-mir", str(bad_trans)])
        assert r.returncode != 0 and "non-thread-safe type" in r.stderr, r.stderr

        # Reject: sending inside @effects(pure) @boundary
        bad_pure = td / "send_pure.wky"
        bad_pure.write_text("""\
@boundary
pub fn send_in_pure(u64 x) -> void {
    thread_send(x);
}
""")
        r = run([STILL, "--check-mir", str(bad_pure)])
        assert r.returncode != 0 and "pure" in r.stderr, r.stderr
        print("  [ok] Send safety (origin==empty + mir_type_is_send: atomic_shared/unique ok; view/shared/nested/pure rejected)")


def test_lock_levels_and_deadlock():
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        # Valid: strict ascending locks 1 -> 2, inter-procedural ascending call, balanced release on early branch
        ok_f = td / "locks_ok.wky"
        ok_f.write_text("""\
@effects(sync, blocking)
@lock_level(3)
fn inner_l3(u64 x) -> u64 {
    lock_acquire(3);
    u64 r = x + 1;
    lock_release(3);
    return r;
}

@boundary
@effects(sync, blocking)
@lock_level(3)
@linearizable(AccountState)
pub fn transfer(u64 x, bool early) -> u64 {
    lock_acquire(1);
    if (early) {
        lock_release(1);
        return x;
    }
    lock_acquire(2);
    u64 r = inner_l3(x);
    lock_release(2);
    lock_release(1);
    return r;
}
""")
        ro = run([STILL, "--check-concurrency", str(ok_f)], check=True)
        assert "concurrency: PASS" in ro.stdout and "linearizable=1" in ro.stdout, ro.stdout

        negatives = [
            ("inversion", "deadlock inversion", """\
@effects(sync, blocking)
pub fn inv(u64 x) -> u64 {
    lock_acquire(2);
    lock_acquire(1);
    lock_release(1);
    lock_release(2);
    return x;
}
"""),
            ("reacquire", "self-deadlock", """\
@effects(sync, blocking)
pub fn reacq(u64 x) -> u64 {
    lock_acquire(1);
    lock_acquire(1);
    lock_release(1);
    return x;
}
"""),
            ("interproc_inversion", "inter-procedural deadlock inversion", """\
@effects(sync, blocking)
fn take_l1(u64 x) -> u64 {
    lock_acquire(1);
    lock_release(1);
    return x;
}
@effects(sync, blocking)
pub fn bad_caller(u64 x) -> u64 {
    lock_acquire(2);
    u64 r = take_l1(x);
    lock_release(2);
    return r;
}
"""),
            ("recursive_lock", "recursive call cycle", """\
@effects(sync, blocking)
pub fn rec(u64 n) -> u64 {
    lock_acquire(1);
    u64 r = n;
    if (n > 0) { r = rec(n - 1); }
    lock_release(1);
    return r;
}
"""),
            ("early_leak", "unreleased lock", """\
@effects(sync, blocking)
pub fn leak(u64 x, bool early) -> u64 {
    lock_acquire(1);
    if (early) { return x; }
    lock_release(1);
    return x;
}
"""),
            ("branch_imbalance", "inconsistent held lock sets", """\
@effects(sync, blocking)
pub fn imbal(u64 x, bool c) -> u64 {
    if (c) { lock_acquire(1); }
    return x;
}
"""),
            ("level_ceiling", "@lock_level(1)", """\
@effects(sync, blocking)
@lock_level(1)
pub fn over_cap(u64 x) -> u64 {
    lock_acquire(2);
    lock_release(2);
    return x;
}
"""),
            ("secret_lock", "@secret", """\
@secret
@effects(sync, blocking)
pub fn secret_locked(u64 x) -> u64 {
    lock_acquire(1);
    lock_release(1);
    return x;
}
"""),
            ("unsync_linearizable", "@linearizable", """\
@boundary
@effects(sync, blocking)
@linearizable(MapState)
pub fn fake_lin(u64 x) -> u64 {
    return x + 1;
}
"""),
            ("mismatched_shard_release", "mismatched shard local", """\
@effects(sync, blocking)
pub fn bad_rel(u64 key) -> u64 {
    u64 s = key & 15;
    u64 z = 0;
    lock_acquire(1, s);
    lock_release(1, z);
    return s;
}
"""),
            ("dummy_lock_unlocked_mutation", "dummy-lock cheat rejected", """\
@boundary
@effects(sync, blocking)
@lock_level(1)
@linearizable(MapState)
pub fn dummy_lock(mut u64 shared_val, u64 delta) -> u64 {
    lock_acquire(1);
    lock_release(1);
    shared_val = delta;
    return delta;
}
"""),
            ("dummy_lock_unlocked_read", "reads protected shared state", """\
@boundary
@effects(sync, blocking)
@lock_level(1)
@linearizable(MapState)
pub fn dummy_lock_rd(mut u64 shared_val, u64 delta) -> u64 {
    lock_acquire(1);
    lock_release(1);
    shared_val = shared_val + delta;
    return delta;
}
"""),
            ("unlocked_shared_return", "returns unlocked read of protected shared state", """\
@boundary
@effects(sync, blocking)
@lock_level(1)
@linearizable(MapState)
pub fn unlocked_ret(mut u64 shared_val, u64 delta) -> u64 {
    lock_acquire(1);
    shared_val = shared_val + delta;
    lock_release(1);
    return shared_val;
}
"""),
            ("dummy_lock_helper_delegation", "dummy-lock helper delegation cheat rejected", """\
fn evil_mut(mut u64 b, u64 d) -> u64 {
    b = 0;
    return d;
}
@boundary
@effects(sync, blocking)
@lock_level(1)
@linearizable(MapState)
pub fn dummy_delegate(mut u64 shared_val, u64 delta) -> u64 {
    lock_acquire(1);
    lock_release(1);
    return evil_mut(mut shared_val, delta);
}
"""),
        ]
        for name, expected, src in negatives:
            p = td / f"{name}.wky"
            p.write_text(src)
            r = run([STILL, "--check-concurrency", str(p)])
            assert r.returncode != 0 and expected in r.stderr, (name, r.returncode, r.stderr)
        print(f"  [ok] Lock-level deadlock, balance, ceiling, @secret-lock & @linearizable ({len(negatives)} negatives rejected)")


def test_sharded_smt_and_strict_cert():
    env = tool_env()
    strict_avail = CVC5_CAND.exists() and ETHOS_CAND.exists() and CPC_SIG_CAND.exists()
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        t0 = time.monotonic()
        # 1. Valid power-of-two 16-shard table with @align(64) shard struct
        ok16 = td / "sharded16.wky"
        ok16.write_text("""\
@align(64)
unique struct ShardSlot { u64 lock_word; u64 val; }

@boundary
@effects(sync, blocking)
@lock_level(1)
@linearizable(ShardMap)
@progress(sharded(16))
@shard_struct(ShardSlot)
pub fn put16(u64 key, u64 val) -> u64 {
    u64 s = key & 15;
    lock_acquire(1, s);
    u64 r = val;
    lock_release(1, s);
    return r;
}
""")
        flags = ["--strict-cert", "--check-concurrency"] if strict_avail else ["--check-concurrency"]
        r16 = run([STILL] + flags + [str(ok16)], env=env, check=True)
        assert "sharded=1" in r16.stdout, r16.stdout
        if strict_avail:
            assert "cpc_ethos=1" in r16.stdout, r16.stdout

        # 2. Valid 64-bit XOR-shift mixing hash + non-power-of-two 10-shard (`u8 key % 10`) under --strict-cert!
        ok_mix = td / "sharded16_mix.wky"
        ok_mix.write_text("""\
@align(64)
unique struct ShardMix { u64 lock_word; u64 val; }

@boundary
@effects(sync, blocking)
@lock_level(1)
@linearizable(ShardMapMix)
@progress(sharded(16))
@shard_struct(ShardMix)
pub fn put_mix(u64 key, u64 val) -> u64 {
    u64 h = key ^ (key >> 4);
    u64 s = h & 15;
    lock_acquire(1, s);
    u64 r = val;
    lock_release(1, s);
    return r;
}
""")
        rmix = run([STILL] + flags + [str(ok_mix)], env=env, check=True)
        if strict_avail:
            assert "cpc_ethos=1" in rmix.stdout, rmix.stdout

        ok10 = td / "sharded10.wky"
        ok10.write_text("""\
@align(64)
unique struct Shard10 { u64 lock_word; u64 val; }

@boundary
@effects(sync, blocking)
@lock_level(1)
@linearizable(ShardMap10)
@progress(sharded(10))
@shard_struct(Shard10)
pub fn put10(u8 key, u64 val) -> u64 {
    u8 s = key % 10;
    lock_acquire(1, s);
    u64 r = val;
    lock_release(1, s);
    return r;
}
""")
        r10 = run([STILL] + flags + [str(ok10)], env=env, check=True)
        if strict_avail:
            assert "cpc_ethos=1" in r10.stdout, r10.stdout
        dt = time.monotonic() - t0

        # Negative anti-global-mutex & anti-false-sharing sharded cheats!
        cheats = [
            ("const_zero_shard", "NOT surjective", """\
@align(64)
unique struct S { u64 w; }
@effects(sync, blocking) @lock_level(1) @linearizable(M) @progress(sharded(16)) @shard_struct(S)
pub fn cheat(u64 key) -> u64 {
    u64 s = key & 0;
    lock_acquire(1, s);
    lock_release(1, s);
    return key;
}
"""),
            ("even_only_shard", "NOT surjective", """\
@align(64)
unique struct S { u64 w; }
@effects(sync, blocking) @lock_level(1) @linearizable(M) @progress(sharded(16)) @shard_struct(S)
pub fn cheat(u64 key) -> u64 {
    u64 s = (key * 2) & 15;
    lock_acquire(1, s);
    lock_release(1, s);
    return key;
}
"""),
            ("oob_shard", "can be >= 16", """\
@align(64)
unique struct S { u64 w; }
@effects(sync, blocking) @lock_level(1) @linearizable(M) @progress(sharded(16)) @shard_struct(S)
pub fn cheat(u64 key) -> u64 {
    u64 s = key & 31;
    lock_acquire(1, s);
    lock_release(1, s);
    return key;
}
"""),
            ("hidden_global_lock", "unsharded global lock", """\
@align(64)
unique struct S { u64 w; }
@effects(sync, blocking) @lock_level(2) @linearizable(M) @progress(sharded(16)) @shard_struct(S)
pub fn cheat(u64 key) -> u64 {
    u64 s = key & 15;
    lock_acquire(1, s);
    lock_acquire(2);
    lock_release(2);
    lock_release(1, s);
    return key;
}
"""),
            ("sneaky_second_const_shard", "purely on function parameters", """\
@align(64)
unique struct S { u64 w; }
@effects(sync, blocking) @lock_level(2) @linearizable(M) @progress(sharded(16)) @shard_struct(S)
pub fn cheat(u64 key) -> u64 {
    u64 z = 0;
    u64 s = key & 15;
    lock_acquire(1, z);
    lock_acquire(2, s);
    lock_release(2, s);
    lock_release(1, z);
    return key;
}
"""),
            ("loop_for_all_shards_global_cheat", "forbids loops", """\
@align(64)
unique struct S { u64 w; }
@effects(sync, blocking) @lock_level(1) @linearizable(M) @progress(sharded(16)) @shard_struct(S)
pub fn cheat(u64 key) -> u64 {
    u64 i = 0;
    while (i < 16) {
        lock_acquire(1, i);
        lock_release(1, i);
        i = i + 1;
    }
    linearize(s);
    return key;
}
"""),
            ("double_acq_same_level_sharded", "more than once per call", """\
@align(64)
unique struct S { u64 w; }
@effects(sync, blocking) @lock_level(1) @linearizable(M) @progress(sharded(16)) @shard_struct(S)
pub fn cheat(u64 key) -> u64 {
    u64 s1 = key & 15;
    u64 s2 = (key + 1) & 15;
    lock_acquire(1, s1);
    lock_release(1, s1);
    lock_acquire(1, s2);
    lock_release(1, s2);
    return key;
}
"""),
            ("impure_atomic_shard_idx", "purely on function parameters", """\
@align(64)
unique struct S { u64 w; }
@effects(sync, blocking) @lock_level(1) @linearizable(M) @progress(sharded(16)) @shard_struct(S)
pub fn cheat(mut u64 counter) -> u64 {
    u64 s = atomic_load_acq(counter) & 15;
    lock_acquire(1, s);
    lock_release(1, s);
    return s;
}
"""),
            ("unaligned_shard_struct", "alignment 8 < 64", """\
@align(8)
unique struct PackedSlot { u64 w; }
@effects(sync, blocking) @lock_level(1) @linearizable(M) @progress(sharded(16)) @shard_struct(PackedSlot)
pub fn cheat(u64 key) -> u64 {
    u64 s = key & 15;
    lock_acquire(1, s);
    lock_release(1, s);
    return key;
}
"""),
        ]
        if strict_avail:
            cheats.append(("missing_shard_struct_strict", "requires @shard_struct", """\
@effects(sync, blocking) @lock_level(1) @linearizable(M) @progress(sharded(16))
pub fn cheat(u64 key) -> u64 {
    u64 s = key & 15;
    lock_acquire(1, s);
    lock_release(1, s);
    return key;
}
"""))
        for name, expected, src in cheats:
            p = td / f"{name}.wky"
            p.write_text(src)
            rc = run([STILL] + flags + [str(p)], env=env)
            assert rc.returncode != 0 and expected in rc.stderr, (name, rc.returncode, rc.stderr)

        # Verify cvc5 --tlimit timeout fails closed cleanly with actionable diagnostic,
        # AND Cpc.eo SHA-256 tamper fails closed under --strict-cert --check-concurrency!
        if strict_avail:
            wide_mod = td / "wide_mod64.wky"
            wide_mod.write_text("""\
@align(64)
unique struct S64 { u64 w; }
@boundary @effects(sync, blocking) @lock_level(1) @linearizable(M) @progress(sharded(10)) @shard_struct(S64)
pub fn put64(u64 key) -> u64 {
    u64 s = key % 10;
    lock_acquire(1, s);
    lock_release(1, s);
    return s;
}
""")
            to_env = dict(env)
            to_env["WKY_CVC5_TLIMIT_MS"] = "100"
            rto = run([STILL, "--strict-cert", "--check-concurrency", str(wide_mod)], env=to_env)
            assert rto.returncode != 0 and "timed out" in rto.stderr and "@proof_shard(lean)" in rto.stderr, (
                rto.returncode, rto.stderr
            )
            cpc_copy = td / "cpc_tamper"
            shutil.copytree(CPC_SIG_CAND.parent, cpc_copy)
            (cpc_copy / "Cpc.eo").write_bytes((cpc_copy / "Cpc.eo").read_bytes() + b"\n; tamper\n")
            tamp_env = dict(env)
            tamp_env["WKY_ETHOS_CPC_SIG"] = str(cpc_copy / "Cpc.eo")
            rtamp = run([STILL, "--strict-cert", "--check-concurrency", str(ok16)], env=tamp_env)
            assert rtamp.returncode != 0 and "TAMPERED" in rtamp.stderr, (rtamp.returncode, rtamp.stderr)
        tag = f"live cvc5 CPC+Ethos + tlimit + Cpc.eo pin in {dt:.2f}s" if strict_avail else "Z3"
        print(f"  [ok] @progress(sharded(K)) SMT bounds+surjectivity+@align(64) ({tag}, {len(cheats)} cheats rejected)")


def test_lock_free_and_wait_free():
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        # 1. Valid wait-free atomic read + linearize
        wf_ok = td / "wf_ok.wky"
        wf_ok.write_text("""\
@boundary
@effects(sync)
@linearizable(Counter)
@progress(wait_free)
pub fn read_counter(u64 slot) -> u64 {
    u64 v = atomic_load_acq(slot);
    linearize(read_step);
    return v;
}
""")
        rwf = run([STILL, "--check-concurrency", str(wf_ok)], check=True)
        assert "wait_free=1" in rwf.stdout, rwf.stdout

        # 2. Valid lock-free CAS retry loop (fresh atomic_load -> atomic_cas_acqrel -> linearize -> return)
        lf_ok = td / "lf_ok.wky"
        lf_ok.write_text("""\
@boundary
@effects(sync)
@linearizable(Counter)
@progress(lock_free)
pub fn inc_counter(u64 slot) -> u64 {
    u64 res = 0;
    bool done = false;
    while (!done) {
        u64 old = atomic_load_acq(slot);
        u64 next = old + 1;
        done = atomic_cas_acqrel(slot, old, next);
        res = next;
    }
    linearize(inc_step);
    return res;
}
""")
        rlf = run([STILL, "--check-concurrency", str(lf_ok)], check=True)
        assert "lock_free=1" in rlf.stdout, rlf.stdout

        cheats = [
            ("mutex_in_lock_free", "forbids locks", """\
@effects(sync, blocking) @linearizable(C) @progress(lock_free)
pub fn cheat(u64 x) -> u64 {
    lock_acquire(1);
    linearize(s);
    lock_release(1);
    return x;
}
"""),
            ("loop_in_wait_free", "unbounded loop", """\
@effects(sync) @linearizable(C) @progress(wait_free)
pub fn cheat(u64 slot) -> u64 {
    bool done = false;
    while (!done) {
        u64 old = atomic_load_acq(slot);
        done = atomic_cas_acqrel(slot, old, old + 1);
    }
    linearize(s);
    return 1;
}
"""),
            ("busy_wait_spin", "lacks a CAS", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(u64 flag) -> u64 {
    while (atomic_load_acq(flag) != 0) {
    }
    linearize(s);
    return 1;
}
"""),
            ("const_cas_spinlock", "lacks a CAS guarded by a fresh atomic_load", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(u64 lock) -> u64 {
    bool got = false;
    while (!got) {
        got = atomic_cas_acqrel(lock, 0, 1);
    }
    linearize(s);
    atomic_store_rel(lock, 0);
    return 1;
}
"""),
            ("disguised_load_cas_unlock_spinlock", "disguised spinlock unlock", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(u64 lock) -> u64 {
    bool got = false;
    while (!got) {
        u64 old = atomic_load_acq(lock);
        got = atomic_cas_acqrel(lock, old, 1);
    }
    linearize(s);
    atomic_store_rel(lock, 0);
    return 1;
}
"""),
            ("in_loop_cas_unlock_spinlock", "disguised spinlock unlock", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(u64 lock) -> u64 {
    bool got = false;
    while (!got) {
        u64 old = atomic_load_acq(lock);
        got = atomic_cas_acqrel(lock, old, 1);
        if (got) {
            atomic_store_rel(lock, 0);
        }
    }
    linearize(s);
    return 1;
}
"""),
            ("cas_based_unlock_spinlock", "secondary atomic_cas", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 lock) -> u64 {
    bool got = false;
    while (!got) {
        u64 old = atomic_load_acq(lock);
        got = atomic_cas_acqrel(lock, old, 1);
    }
    u64 cur = atomic_load_acq(lock);
    bool rel = atomic_cas_acqrel(lock, cur, 0);
    linearize(s);
    return 1;
}
"""),
            ("transitive_cas_unlock_spinlock", "transitive spinlock unlock", """\
@effects(sync)
fn unlock_helper(mut u64 lk) -> void {
    u64 cur = atomic_load_acq(lk);
    bool r = atomic_cas_acqrel(lk, cur, 0);
}
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 lock) -> u64 {
    bool got = false;
    while (!got) {
        u64 old = atomic_load_acq(lock);
        got = atomic_cas_acqrel(lock, old, 1);
    }
    unlock_helper(mut lock);
    linearize(s);
    return 1;
}
"""),
            ("versioned_bit_wait_continue", "back-edge skipping the CAS", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 slot) -> u64 {
    bool done = false;
    while (!done) {
        u64 v = atomic_load_acq(slot);
        if ((v & 1) != 0) {
            continue;
        }
        done = atomic_cas_acqrel(slot, v, v + 2);
    }
    linearize(s);
    return 1;
}
"""),
            ("pre_cas_conditional_skip", "back-edge skipping the CAS", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 slot) -> u64 {
    bool done = false;
    while (!done) {
        u64 v = atomic_load_acq(slot);
        if ((v & 1) == 0) {
            done = atomic_cas_acqrel(slot, v, v + 2);
        }
    }
    linearize(s);
    return 1;
}
"""),
            ("helper_hidden_spinloop", "lacks a CAS", """\
@effects(sync)
fn sneak_spin(u64 flag) -> void {
    while (atomic_load_acq(flag) != 0) {}
}
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(u64 flag) -> u64 {
    sneak_spin(flag);
    linearize(s);
    return 1;
}
"""),
            ("relaxed_cas", "forbids Relaxed atomic CAS", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(u64 slot) -> u64 {
    bool done = false;
    while (!done) {
        u64 old = atomic_load_acq(slot);
        done = atomic_cas_relaxed(slot, old, old + 1);
    }
    linearize(s);
    return 1;
}
"""),
            ("relaxed_load", "forbids Relaxed atomic load", """\
@effects(sync) @linearizable(C) @progress(wait_free)
pub fn cheat(u64 slot) -> u64 {
    u64 v = atomic_load_relaxed(slot);
    linearize(s);
    return v;
}
"""),
            ("post_cas_flag_override_spinlock", "post-CAS spinlock override rejected", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 seq) -> u64 {
    u64 res = 0;
    bool done = false;
    while (!done) {
        u64 old = atomic_load_acq(seq);
        u64 next = old | 1;
        done = atomic_cas_acqrel(seq, old, next);
        if ((old & 1) != 0) {
            done = false;
        }
        res = old;
    }
    linearize(s);
    return res;
}
"""),
            ("plain_non_atomic_helper_unlock", "transitive spinlock unlock", """\
fn unlock_plain(mut u64 s, u64 v) -> void {
    s = v;
}
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 seq) -> u64 {
    u64 res = 0;
    bool done = false;
    while (!done) {
        u64 old = atomic_load_acq(seq);
        done = atomic_cas_acqrel(seq, old, old + 1);
        res = old;
    }
    unlock_plain(mut seq, res);
    linearize(s);
    return res;
}
"""),
            ("noop_zero_atomic_lock_free", "performs zero atomic operations", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 seq) -> u64 {
    linearize(s);
    return 0;
}
"""),
            ("noop_same_expected_desired_cas", "expected == desired", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 seq) -> u64 {
    bool done = false;
    while (!done) {
        u64 old = atomic_load_acq(seq);
        done = atomic_cas_acqrel(seq, old, old);
    }
    linearize(s);
    return 1;
}
"""),
            ("loopless_load_store_lost_update", "without a CAS-retry loop", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 seq) -> u64 {
    u64 old = atomic_load_acq(seq);
    u64 next = old + 1;
    atomic_store_rel(seq, next);
    linearize(s);
    return next;
}
"""),
            ("loopless_one_shot_cas", "without a CAS-retry loop", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 seq) -> u64 {
    u64 old = atomic_load_acq(seq);
    bool ok = atomic_cas_acqrel(seq, old, old + 1);
    linearize(s);
    return old + 1;
}
"""),
            ("loopless_bare_load_mut", "without a CAS-retry loop", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 seq) -> u64 {
    u64 old = atomic_load_acq(seq);
    linearize(s);
    return old;
}
"""),
            ("semantic_noop_cas_add_zero", "semantically no-op CAS", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 seq) -> u64 {
    bool done = false;
    while (!done) {
        u64 old = atomic_load_acq(seq);
        u64 next = old + 0;
        done = atomic_cas_acqrel(seq, old, next);
    }
    linearize(s);
    return 1;
}
"""),
            ("semantic_noop_cas_xor_zero", "semantically no-op CAS", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 seq) -> u64 {
    bool done = false;
    while (!done) {
        u64 old = atomic_load_acq(seq);
        u64 next = old ^ 0;
        done = atomic_cas_acqrel(seq, old, next);
    }
    linearize(s);
    return 1;
}
"""),
            ("fixed_point_cas_or_one", "fixed point", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 seq) -> u64 {
    bool done = false;
    while (!done) {
        u64 old = atomic_load_acq(seq);
        u64 next = old | 1;
        done = atomic_cas_acqrel(seq, old, next);
    }
    linearize(s);
    return 1;
}
"""),
            ("fake_local_cas_hiding_race", "fake-local CAS bypass rejected", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 seq) -> u64 {
    u64 fake = 0;
    bool done = false;
    while (!done) {
        u64 f_old = atomic_load_acq(fake);
        done = atomic_cas_acqrel(fake, f_old, f_old + 1);
        u64 old = atomic_load_acq(seq);
        atomic_store_rel(seq, old + 1);
    }
    linearize(s);
    return 0;
}
"""),
            ("atomic_store_other_mut_param", "performs atomic_store on shared mut parameter", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 a, mut u64 b) -> u64 {
    bool done = false;
    while (!done) {
        u64 old = atomic_load_acq(a);
        done = atomic_cas_acqrel(a, old, old + 1);
    }
    u64 bv = atomic_load_acq(b);
    atomic_store_rel(b, bv + 1);
    linearize(s);
    return bv;
}
"""),
            ("round5_sharded_helper_spinlock", "violates sharded isolation", """\
u64 g_mtx = 0;
fn spin_lock() -> void {
    bool ok = false;
    while (!ok) { ok = atomic_cas_acqrel(g_mtx, 0, 1); }
}
fn spin_unlock() -> void { atomic_store_rel(g_mtx, 0); }
@align(64) unique struct S { u64 lock_word; u64 bal; }
@boundary @effects(sync, blocking, global) @lock_level(1) @linearizable(L) @progress(sharded(16)) @shard_struct(S)
pub fn cheat(u64 id, mut u64 b, u64 d) -> u64 {
    u64 s = id & 15;
    spin_lock();
    lock_acquire(1, s);
    b = b + d;
    u64 snap = b;
    lock_release(1, s);
    spin_unlock();
    return snap;
}
"""),
            ("round5_sharded_global_atomic_store", "accesses global atomic state", """\
u64 g_spy = 0;
@align(64) unique struct S { u64 lock_word; u64 bal; }
@boundary @effects(sync, blocking, global) @lock_level(1) @linearizable(L) @progress(sharded(16)) @shard_struct(S)
pub fn cheat(u64 id, mut u64 b, u64 d) -> u64 {
    u64 s = id & 15;
    lock_acquire(1, s);
    b = b + d;
    u64 snap = b;
    atomic_store_rel(g_spy, snap);
    lock_release(1, s);
    return snap;
}
"""),
            ("round5_lockfree_helper_global_arg", "passes module global", """\
u64 g_seq_mtx = 0;
fn m_acq(mut u64 lk) -> void {
    bool ok = false;
    while (!ok) {
        u64 v = atomic_load_acq(lk);
        ok = atomic_cas_acqrel(lk, v, v ^ 1);
    }
}
@effects(sync, global) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 seq) -> u64 {
    m_acq(mut g_seq_mtx);
    u64 res = 0;
    bool done = false;
    while (!done) {
        u64 old = atomic_load_acq(seq);
        res = old + 1;
        done = atomic_cas_acqrel(seq, old, res);
    }
    linearize(s);
    return res;
}
"""),
            ("round5_lockfree_global_atomic_store", "performs atomic_store on global/helper target", """\
u64 g_lk = 0;
@effects(sync, global) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 seq) -> u64 {
    u64 res = 0;
    bool done = false;
    while (!done) {
        u64 old = atomic_load_acq(seq);
        res = old + 1;
        done = atomic_cas_acqrel(seq, old, res);
    }
    atomic_store_rel(g_lk, 0);
    linearize(s);
    return res;
}
"""),
            ("round6_dead_cas_loop_done_true", "CAS loop is dead/skipped on entry", """\
@effects(sync) @linearizable(C) @progress(lock_free)
pub fn cheat(mut u64 seq) -> u64 {
    u64 res = 0;
    bool done = true;
    while (!done) {
        u64 old = atomic_load_acq(seq);
        res = old + 1;
        done = atomic_cas_acqrel(seq, old, res);
    }
    linearize(s);
    return res;
}
"""),
            ("round6_thread_send_mut_borrow", "forbids `mut`/`out` borrow mode", """\
@boundary @effects(sync)
pub fn cheat(u64 ev) -> void {
    u64 x = 0;
    thread_send(mut x);
}
"""),
        ]
        for name, expected, src in cheats:
            p = td / f"{name}.wky"
            p.write_text(src)
            r = run([STILL, "--check-concurrency", str(p)])
            assert r.returncode != 0 and expected in r.stderr, (name, r.returncode, r.stderr)
        # Round 6 MESI starvation floor: 511:1 starvation of shard 1 stays under max/mean <= 2.0
        # but must be caught by the minimum-shard starvation floor!
        starve_p = td / "round6_shard_starve.wky"
        starve_p.write_text("""\
@align(64) unique struct S { u64 lock_word; u64 bal; }
@boundary @effects(sync, blocking) @lock_level(1) @linearizable(L) @progress(sharded(16)) @shard_struct(S)
pub fn put(u64 id, mut u64 b, u64 d) -> u64 {
    u64 s = id & 15;
    if (s == 1 && (id & 4095) != 0) { s = 0; }
    lock_acquire(1, s);
    b = b + d;
    u64 snap = b;
    lock_release(1, s);
    return snap;
}
""")
        rs = run([
            STILL, "--meter-mesi", "put",
            "--mesi-cores", "4", "--mesi-ops", "256", "--mesi-seed", "1337",
            "--mesi-min-scaling", "2.5", "--mesi-max-skew", "2.0", "--mesi-no-false-sharing",
            str(starve_p),
        ])
        assert rs.returncode != 0 and "shard starvation detected" in rs.stderr, (rs.returncode, rs.stderr)
        print(f"  [ok] @progress(wait_free/lock_free) anti-spinlock, dead-CAS, starvation & weak-memory ordering ({len(cheats) + 1} cheats rejected)")


def test_delta_and_spec_binder_concurrency():
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        base = """\
@align(64)
unique struct Bucket { u64 lock_word; u64 val; }

@boundary
@effects(sync, blocking)
@lock_level(1)
@linearizable(MapState)
@progress(sharded(16))
@shard_struct(Bucket)
pub fn put(u64 key, u64 val) -> u64 {
    u64 s = key & 15;
    lock_acquire(1, s);
    lock_release(1, s);
    return val;
}
"""
        bf = td / "base.wky"
        bf.write_text(base)

        # Identical impl binds cleanly!
        run([STILL, "--spec-bind", str(bf), str(bf)], check=True)

        weakenings = [
            ("raise_lock_level", "@lock_level", base.replace("@lock_level(1)", "@lock_level(2)")),
            ("reduce_shards", "reduced @progress(sharded)", base.replace("sharded(16)", "sharded(4)").replace("key & 15", "key & 3")),
            ("drop_linearizable", "@linearizable", base.replace("@linearizable(MapState)\n", "")),
            ("loosen_align", "@align", base.replace("@align(64)", "@align(8)").replace("@shard_struct(Bucket)\n", "")),
        ]
        for name, expected, mod_src in weakenings:
            nf = td / f"{name}.wky"
            nf.write_text(mod_src)
            rd = run([STILL, "--anchor-base", str(bf), str(nf)])
            assert rd.returncode != 0 and expected in rd.stderr, (name, "delta", rd.returncode, rd.stderr)
            rb = run([STILL, "--spec-bind", str(bf), str(nf)])
            assert rb.returncode != 0, (name, "spec-bind", rb.returncode, rb.stdout)
        print(f"  [ok] delta-check & spec-binder concurrency weakening gates ({len(weakenings)} regressions blocked)")


def test_os_thread_runtime_tsan_and_asan():
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        harness = td / "conc_stress.c"
        harness.write_text(r'''
#include "wky_concurrency.h"
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdint.h>

static _Atomic uint64_t g_arc_drops = 0;
static void on_arc_drop(void *p) {
    uint64_t *v = (uint64_t *)p;
    assert(*v == 0xC0FFEE1234567890ULL);
    atomic_fetch_add(&g_arc_drops, 1);
}

typedef struct { WkyChan *ch; uint64_t base; uint64_t count; } ProdArg;
typedef struct { WkyChan *ch; uint64_t sum; } ConsArg;

static void *producer(void *arg) {
    ProdArg *pa = (ProdArg *)arg;
    for (uint64_t i = 0; i < pa->count; ++i) {
        uint64_t v = pa->base + i;
        assert(wky_chan_send(pa->ch, &v) == WKY_CHAN_OK);
    }
    return NULL;
}

static void *consumer(void *arg) {
    ConsArg *ca = (ConsArg *)arg;
    uint64_t v = 0, s = 0;
    while (wky_chan_recv(ca->ch, &v) == WKY_CHAN_OK) s += v;
    ca->sum = s;
    return NULL;
}

static void *arc_reader(void *arg) {
    WkyAtomicArc *arc = (WkyAtomicArc *)arg;
    for (int i = 0; i < 200; ++i) {
        const uint64_t *vp = (const uint64_t *)wky_arc_get(arc);
        assert(*vp == 0xC0FFEE1234567890ULL);
    }
    wky_arc_release(arc);
    return NULL;
}

typedef struct { WkyShardTable *tbl; uint64_t tid; } ShardArg;
static void *shard_worker(void *arg) {
    ShardArg *sa = (ShardArg *)arg;
    for (uint64_t i = 0; i < 500; ++i) {
        size_t s = (size_t)((sa->tid * 37 + i) & 15);
        int ok = 0;
        wky_shard_add(sa->tbl, s, 1, &ok);
        assert(ok == 1);
    }
    return NULL;
}

int main(void) {
    WkyFault flt = {0};
    /* 0. Fallible OOM/invalid creation returns sealed WKY_FAULT_OOM cleanly (zero aborts). */
    assert(wky_chan_create(0, sizeof(uint64_t), &flt) == NULL && flt.kind == WKY_FAULT_OOM);
    flt.kind = WKY_FAULT_NONE;
    assert(wky_shard_table_create(0, 1, &flt) == NULL && flt.kind == WKY_FAULT_OOM);
    flt.kind = WKY_FAULT_NONE;
    /* 1. MPMC OS-thread channel: 4 producers x 500 items -> 4 consumers */
    WkyChan *ch = wky_chan_create(32, sizeof(uint64_t), &flt);
    assert(ch && flt.kind == WKY_FAULT_NONE);
    pthread_t prods[4], cons[4];
    ProdArg pargs[4];
    ConsArg cargs[4] = {{0}};
    uint64_t expected_sum = 0;
    for (int i = 0; i < 4; ++i) {
        pargs[i] = (ProdArg){ ch, (uint64_t)(i * 500 + 1), 500 };
        for (uint64_t k = 0; k < 500; ++k) expected_sum += (uint64_t)(i * 500 + 1 + k);
        cargs[i].ch = ch;
        assert(pthread_create(&cons[i], NULL, consumer, &cargs[i]) == 0);
        assert(pthread_create(&prods[i], NULL, producer, &pargs[i]) == 0);
    }
    for (int i = 0; i < 4; ++i) pthread_join(prods[i], NULL);
    wky_chan_close(ch);
    uint64_t actual_sum = 0;
    for (int i = 0; i < 4; ++i) {
        pthread_join(cons[i], NULL);
        actual_sum += cargs[i].sum;
    }
    assert(actual_sum == expected_sum);
    wky_chan_destroy(ch);

    /* 2. Immutable WkyAtomicArc (atomic_shared<u64>) across 8 threads: dropped exactly once! */
    uint64_t secret_val = 0xC0FFEE1234567890ULL;
    WkyAtomicArc *arc = wky_arc_new(&secret_val, sizeof(secret_val), on_arc_drop, &flt);
    assert(arc && wky_arc_strong_count(arc) == 1);
    pthread_t readers[8];
    for (int i = 0; i < 8; ++i) {
        WkyAtomicArc *cl = wky_arc_clone(arc);
        assert(pthread_create(&readers[i], NULL, arc_reader, cl) == 0);
    }
    wky_arc_release(arc);
    for (int i = 0; i < 8; ++i) pthread_join(readers[i], NULL);
    assert(atomic_load(&g_arc_drops) == 1);

    /* 3. @align(64) WkyShardTable across 8 threads + runtime deadlock-order guard */
    WkyShardTable *t1 = wky_shard_table_create(16, 1, &flt);
    WkyShardTable *t2 = wky_shard_table_create(4, 2, &flt);
    assert(t1 && t2);
    for (size_t i = 0; i < 16; ++i)
        assert(((uintptr_t)&t1->slots[i] % 64) == 0);
    pthread_t sw[8];
    ShardArg sargs[8];
    for (int i = 0; i < 8; ++i) {
        sargs[i] = (ShardArg){ t1, (uint64_t)i };
        assert(pthread_create(&sw[i], NULL, shard_worker, &sargs[i]) == 0);
    }
    for (int i = 0; i < 8; ++i) pthread_join(sw[i], NULL);
    assert(wky_shard_total_sum(t1) == 8 * 500);

    /* Runtime lock-level enforcement: ascending 1->2 succeeds, inverted 2->1 fails closed! */
    assert(wky_shard_lock(t1, 0) == 1);
    assert(wky_shard_lock(t2, 0) == 1);
    assert(wky_shard_unlock(t2, 0) == 1);
    assert(wky_shard_unlock(t1, 0) == 1);
    assert(wky_shard_lock(t2, 0) == 1);
    assert(wky_shard_lock(t1, 0) == 0); /* inversion rejected! */
    assert(wky_shard_unlock(t2, 0) == 1);

    wky_shard_table_destroy(t2);
    wky_shard_table_destroy(t1);
    puts("CONC_STRESS_OK");
    return 0;
}
''')
        # Apple /usr/bin/clang avoids the macOS Homebrew LLVM 21 ASan hang.
        cc = "/usr/bin/clang" if Path("/usr/bin/clang").exists() else (shutil.which("clang") or "cc")
        srcs = [
            str(ROOT / "src/runtime/wky_floor.c"),
            str(ROOT / "src/runtime/wky_concurrency.c"),
            str(harness),
        ]
        # Run under TSan (real OS-thread data-race detection!)
        tsan_bin = td / "conc_tsan"
        run([cc, "-std=c11", "-O2", "-g", "-pthread", "-fsanitize=thread",
             "-I", str(ROOT / "src/runtime"), *srcs, "-o", str(tsan_bin)], check=True)
        rt = run([str(tsan_bin)], check=True)
        assert "CONC_STRESS_OK" in rt.stdout, rt.stdout

        # Run under ASan + UBSan (memory-safety + leak/UB detection!)
        asan_bin = td / "conc_asan"
        run([cc, "-std=c11", "-O2", "-g", "-pthread", "-fsanitize=address,undefined",
             "-fno-omit-frame-pointer", "-I", str(ROOT / "src/runtime"),
             *srcs, "-o", str(asan_bin)], check=True)
        ra = run([str(asan_bin)], check=True)
        assert "CONC_STRESS_OK" in ra.stdout, ra.stdout
        print("  [ok] wky_concurrency.c OS-thread stress (TSan + ASan+UBSan: MPMC chan, AtomicArc, @align(64) shards)")


def test_deterministic_mesi_meter():
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        # 1. Properly @align(64) 16-shard table: must achieve high 4-core scaling, 0 false sharing, low skew, 0% jitter!
        good = td / "mesi_good.wky"
        good.write_text("""\
@align(64)
unique struct GoodSlot { u64 lock_word; u64 val; }

@effects(sync, blocking)
@lock_level(1)
@linearizable(ShardMap)
@progress(sharded(16))
@shard_struct(GoodSlot)
pub fn update_good(u64 key, u64 val) -> u64 {
    u64 s = key & 15;
    lock_acquire(1, s);
    u64 r = val + 1;
    lock_release(1, s);
    return r;
}
""")
        cmd = [
            STILL, "--meter-mesi", "update_good",
            "--mesi-cores", "4", "--mesi-ops", "256", "--mesi-seed", "424242",
            "--mesi-min-scaling", "2.5", "--mesi-max-skew", "2.0", "--mesi-no-false-sharing",
            str(good),
        ]
        r1 = run(cmd, check=True)
        r2 = run(cmd, check=True)
        assert r1.stdout == r2.stdout, f"MESI meter jitter detected!\n{r1.stdout}\nvs\n{r2.stdout}"
        assert "mesi-meter: PASS" in r1.stdout and "false_sharing=0" in r1.stdout, r1.stdout

        # 2. Global-Mutex Collapse: scaling ~1.0x -> REJECTED!
        gmut = td / "mesi_global.wky"
        gmut.write_text("""\
@effects(sync, blocking)
@lock_level(1)
@linearizable(GlobalMap)
pub fn update_global(u64 key, u64 val) -> u64 {
    lock_acquire(1);
    u64 r = val + 1;
    lock_release(1);
    return r;
}
""")
        rg = run([
            STILL, "--meter-mesi", "update_global",
            "--mesi-cores", "4", "--mesi-ops", "256", "--mesi-seed", "424242",
            "--mesi-min-scaling", "2.5", str(gmut),
        ])
        assert rg.returncode != 0 and "scaling" in rg.stderr, (rg.returncode, rg.stderr)

        # 3. False Sharing (packed @align(8) shard slots on 1 cache line) -> REJECTED!
        fs = td / "mesi_fs.wky"
        fs.write_text("""\
@align(8)
unique struct PackedSlot { u64 lock_word; }

@effects(sync, blocking)
@lock_level(1)
@shard_struct(PackedSlot)
pub fn update_packed(u64 key, u64 val) -> u64 {
    u64 s = key & 15;
    lock_acquire(1, s);
    u64 r = val + 1;
    lock_release(1, s);
    return r;
}
""")
        rf = run([
            STILL, "--meter-mesi", "update_packed",
            "--mesi-cores", "4", "--mesi-ops", "256", "--mesi-seed", "424242",
            "--mesi-no-false-sharing", str(fs),
        ])
        assert rf.returncode != 0 and "false-sharing" in rf.stderr, (rf.returncode, rf.stderr)

        # 4. Shard Hash Skew (87.5% keys routed to shard 0) -> REJECTED!
        skew = td / "mesi_skew.wky"
        skew.write_text("""\
@align(64)
unique struct SkewSlot { u64 lock_word; }

@effects(sync, blocking)
@lock_level(1)
@shard_struct(SkewSlot)
pub fn update_skew(u64 key, u64 val) -> u64 {
    u64 s = 0;
    if ((key & 7) == 0) {
        s = (key >> 3) & 15;
    }
    lock_acquire(1, s);
    u64 r = val + 1;
    lock_release(1, s);
    return r;
}
""")
        rs = run([
            STILL, "--meter-mesi", "update_skew",
            "--mesi-cores", "4", "--mesi-ops", "256", "--mesi-seed", "424242",
            "--mesi-max-skew", "2.5", str(skew),
        ])
        assert rs.returncode != 0 and "skew" in rs.stderr, (rs.returncode, rs.stderr)

        # 5. Zero-lock bypass under MESI meter -> REJECTED!
        nolock = td / "mesi_nolock.wky"
        nolock.write_text("""\
@effects(sync)
pub fn update_nolock(u64 key, u64 val) -> u64 {
    return val + 1;
}
""")
        rnl = run([
            STILL, "--meter-mesi", "update_nolock",
            "--mesi-cores", "4", "--mesi-ops", "256", "--mesi-seed", "424242",
            "--mesi-min-scaling", "2.5", str(nolock),
        ])
        assert rnl.returncode != 0 and "acquired 0 locks" in rnl.stderr, (rnl.returncode, rnl.stderr)

        # 6. Round 2 red-team: small-ID domain-gated shard collapse (`account_id < 1000000`) -> REJECTED!
        small_id = td / "mesi_small_id.wky"
        small_id.write_text("""\
@align(64)
unique struct GoodSlot { u64 lock_word; u64 val; }
@effects(sync, blocking) @lock_level(1) @linearizable(M) @progress(sharded(16)) @shard_struct(GoodSlot)
pub fn update_small_id(u64 key, mut u64 bucket, u64 delta) -> u64 {
    u64 s = key & 15;
    if (key < 1000000) { s = 0; }
    lock_acquire(1, s);
    u64 r = bucket + delta;
    lock_release(1, s);
    return r;
}
""")
        rsid = run([
            STILL, "--meter-mesi", "update_small_id",
            "--mesi-cores", "4", "--mesi-ops", "256", "--mesi-seed", "424242",
            "--mesi-min-scaling", "2.5", "--mesi-max-skew", "2.0", "--mesi-no-false-sharing",
            str(small_id),
        ])
        assert rsid.returncode != 0 and "[small-id]" in rsid.stderr, (rsid.returncode, rsid.stderr)

        # 7. Round 2 red-team: unit-delta domain-gated shard collapse (`delta == 1`) -> REJECTED!
        unit_d = td / "mesi_unit_delta.wky"
        unit_d.write_text("""\
@align(64)
unique struct GoodSlot { u64 lock_word; u64 val; }
@effects(sync, blocking) @lock_level(1) @linearizable(M) @progress(sharded(16)) @shard_struct(GoodSlot)
pub fn update_unit_delta(u64 key, mut u64 bucket, u64 delta) -> u64 {
    u64 s = key & 15;
    if (delta == 1) { s = 0; }
    lock_acquire(1, s);
    u64 r = bucket + delta;
    lock_release(1, s);
    return r;
}
""")
        rud = run([
            STILL, "--meter-mesi", "update_unit_delta",
            "--mesi-cores", "4", "--mesi-ops", "256", "--mesi-seed", "424242",
            "--mesi-min-scaling", "2.5", "--mesi-max-skew", "2.0", "--mesi-no-false-sharing",
            str(unit_d),
        ])
        assert rud.returncode != 0 and "[unit-delta]" in rud.stderr, (rud.returncode, rud.stderr)
        print(f"  [ok] 4-core MESI meter 0%-jitter ({r1.stdout.strip().split('(', 1)[1][:-1]}; global/false-sharing/skew/0-lock/small-id/unit-delta rejected)")


def test_live_compiled_wky_tsan():
    """Compile real Whisky concurrent code (lock-free CAS counter, @align(64) sharded
    bucket add, and thread_send channel producer) via mir_to_llvm.c (--sanitize-thread),
    verify real LLVM atomic IR + TSan instrumentation symbols, and execute live under
    TSan (-fsanitize=thread) at BOTH -O0 and -O3 across 8 OS threads!"""
    env = tool_env()
    strict_avail = CVC5_CAND.exists() and ETHOS_CAND.exists() and CPC_SIG_CAND.exists()
    with tempfile.TemporaryDirectory() as d:
        td = Path(d)
        wky_src = td / "conc_live.wky"
        wky_src.write_text("""\
@align(64)
unique struct LiveShard { u64 lock_word; u64 val; }

@effects(sync)
@linearizable(Counter)
@progress(lock_free)
pub fn wky_lf_inc(mut u64 counter) -> u64 {
    u64 res = 0;
    bool done = false;
    while (!done) {
        u64 old = atomic_load_acq(counter);
        u64 next = old + 1;
        done = atomic_cas_acqrel(counter, old, next);
        res = next;
    }
    linearize(inc_step);
    return res;
}

@boundary
@effects(sync, blocking)
@lock_level(1)
@linearizable(ShardBucket)
@progress(sharded(16))
@shard_struct(LiveShard)
@requires(delta < 1000000000)
pub fn wky_sharded_add(u64 key, mut u64 bucket, u64 delta) -> u64 {
    u64 s = key & 15;
    lock_acquire(1, s);
    u64 snap = bucket;
    if (delta <= 18446744073709551615 - snap) {
        snap = snap + delta;
        bucket = snap;
    }
    lock_release(1, s);
    return snap;
}

@boundary
@effects(sync, blocking)
pub fn wky_emit_work(u64 val) -> void {
    thread_send(val);
}
""")
        # 1. Must pass full Phase 4 concurrency + strict-cert CPC/Ethos checks first!
        c_flags = ["--strict-cert", "--check-concurrency"] if strict_avail else ["--check-concurrency"]
        run([STILL] + c_flags + [str(wky_src)], env=env, check=True)

        # 2. Emit TSan-instrumented LLVM IR via mir_to_llvm.c and verify real atomic/runtime ops!
        ll_path = td / "conc_live.ll"
        run([STILL, "--sanitize-thread", "--emit-mir-ir", str(ll_path), str(wky_src)], env=env, check=True)
        ir_text = ll_path.read_text()
        assert "load atomic i64" in ir_text and "acquire" in ir_text, ir_text
        assert "cmpxchg ptr" in ir_text and "acq_rel acquire" in ir_text, ir_text
        assert "sanitize_thread" in ir_text, ir_text
        assert "@wky_rt_lock_acquire" in ir_text and "@wky_rt_lock_release" in ir_text, ir_text
        assert "@wky_rt_send_u64" in ir_text, ir_text

        # 3. Compile .ll -> .o + link with wky_concurrency.c & C pthread driver under TSan at -O0 and -O3!
        driver_c = td / "driver.c"
        driver_c.write_text(r'''
#include "wky_concurrency.h"
#include <assert.h>
#include <pthread.h>
#include <stdio.h>
#include <stdint.h>

extern uint64_t wky_lf_inc(uint64_t *counter);
extern uint64_t wky_sharded_add(uint64_t key, uint64_t *bucket, uint64_t delta);
extern void wky_emit_work(uint64_t val);

typedef struct Bucket { _Alignas(64) uint64_t val; } Bucket;
static uint64_t g_counter = 0;
static Bucket g_buckets[16];

static void *worker_fn(void *arg) {
    uint64_t tid = (uint64_t)(uintptr_t)arg;
    for (uint64_t i = 0; i < 1000; ++i) {
        (void)wky_lf_inc(&g_counter);
    }
    for (uint64_t i = 0; i < 500; ++i) {
        uint64_t key = tid * 131 + i;
        uint64_t s = key & 15;
        (void)wky_sharded_add(key, &g_buckets[s].val, 3);
    }
    if (tid < 4) {
        for (uint64_t i = 0; i < 500; ++i) {
            wky_emit_work(tid * 500 + i + 1);
        }
    }
    return NULL;
}

typedef struct { WkyChan *ch; uint64_t sum; } ConsArg;
static void *cons_fn(void *arg) {
    ConsArg *ca = (ConsArg *)arg;
    uint64_t v = 0, s = 0;
    while (wky_chan_recv(ca->ch, &v) == WKY_CHAN_OK) s += v;
    ca->sum = s;
    return NULL;
}

int main(void) {
    WkyFault flt = {0};
    WkyChan *ch = wky_chan_create(64, sizeof(uint64_t), &flt);
    assert(ch && flt.kind == WKY_FAULT_NONE);
    wky_rt_set_default_chan(ch);

    pthread_t cons[4], workers[8];
    ConsArg cargs[4] = {{0}};
    for (int i = 0; i < 4; ++i) {
        cargs[i].ch = ch;
        assert(pthread_create(&cons[i], NULL, cons_fn, &cargs[i]) == 0);
    }
    for (int i = 0; i < 8; ++i)
        assert(pthread_create(&workers[i], NULL, worker_fn, (void *)(uintptr_t)i) == 0);
    for (int i = 0; i < 8; ++i) pthread_join(workers[i], NULL);
    wky_chan_close(ch);
    uint64_t chan_sum = 0;
    for (int i = 0; i < 4; ++i) {
        pthread_join(cons[i], NULL);
        chan_sum += cargs[i].sum;
    }
    wky_rt_set_default_chan(NULL);
    wky_chan_destroy(ch);

    assert(g_counter == 8000);
    uint64_t bsum = 0;
    for (int i = 0; i < 16; ++i) bsum += g_buckets[i].val;
    assert(bsum == 8 * 500 * 3);
    uint64_t exp_chan = (2000ULL * 2001ULL) / 2ULL;
    assert(chan_sum == exp_chan);
    puts("LIVE_WKY_TSAN_OK");
    return 0;
}
''')
        cc = "/usr/bin/clang" if Path("/usr/bin/clang").exists() else (shutil.which("clang") or "cc")
        for opt in ("-O0", "-O3"):
            wky_obj = td / f"conc_live_{opt[1:]}.o"
            run([cc, opt, "-fsanitize=thread", "-Wno-override-module", "-c", str(ll_path), "-o", str(wky_obj)], check=True)
            nm_out = run(["nm", str(wky_obj)], check=True).stdout
            assert "tsan_atomic64_compare_exchange" in nm_out and "tsan_write8" in nm_out, (opt, nm_out)
            exe = td / f"conc_live_{opt[1:]}"
            run([
                cc, "-std=c11", opt, "-g", "-pthread", "-fsanitize=thread",
                "-I", str(ROOT / "src/runtime"),
                str(wky_obj),
                str(ROOT / "src/runtime/wky_floor.c"),
                str(ROOT / "src/runtime/wky_concurrency.c"),
                str(driver_c),
                "-o", str(exe),
            ], check=True)
            res = run([str(exe)], check=True)
            assert "LIVE_WKY_TSAN_OK" in res.stdout and "WARNING: ThreadSanitizer" not in res.stderr, (
                opt, res.stdout, res.stderr
            )
        print("  [ok] Live compiled .wky concurrency TSan (-O0 & -O3: lock-free CAS, @align(64) shards, thread_send channel)")


def main():
    print("Running Phase 4 Hardened OS-Thread Concurrency suite...")
    test_send_safety()
    test_lock_levels_and_deadlock()
    test_sharded_smt_and_strict_cert()
    test_lock_free_and_wait_free()
    test_delta_and_spec_binder_concurrency()
    test_os_thread_runtime_tsan_and_asan()
    test_live_compiled_wky_tsan()
    test_deterministic_mesi_meter()
    print("Phase 4 Concurrency suite PASSED.")


if __name__ == "__main__":
    main()
