#!/usr/bin/env python3
"""Tests for the Aeneas-style MIR -> pure functional Lean 4 model extractor
and SHA-256 cached proof verifier (`--emit-lean-model` / `--verify-lean-model`)."""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def run(cmd, cwd=None):
    return subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)


def main():
    still = sys.argv[1]
    have_lean = shutil.which("lean") is not None

    with tempfile.TemporaryDirectory(prefix="wky_lean_model_") as td:
        td = Path(td)
        cache_dir = td / "cache"

        # 1. Rich model: structs, struct-containing-enum, recursive heap enum,
        #    mut field borrow, diamond if/else with early return, loop with fuel,
        #    recursion with fuel, option/result, slice ops, vec ops, u128, and contracts.
        src = td / "model_all.wky"
        src.write_text(
            """
enum Shape {
    Empty,
    Circle(i32),
    Rect(i32, i32),
}

enum IntList {
    Nil,
    Cons(i64, owner<IntList>),
}

struct Wrapper {
    Shape shape;
    i32 val;
    i32 step;
}

@contract_v2
pub fn i32 bump(mut Wrapper w)
    ensures return == w.val
{
    w.val = w.val +% w.step;
    return w.val;
}

pub fn i32 shape_area(Shape s) {
    match (s) {
        Empty => { return 0; },
        Circle(r) => { return r *% r; },
        Rect(w, h) => { return w *% h; },
    }
}

pub fn i32 clamp_pos(i32 x, i32 hi) {
    if (x < 0) { return 0; }
    if (x > hi) { return hi; }
    return x;
}

pub fn i32 diamond_early(i32 x, bool flag) {
    i32 acc = x;
    if (flag) {
        if (x < 0) { return -1; }
        acc = acc +% 10;
    } else {
        acc = acc +% 20;
    }
    return acc;
}

pub fn u64 sum_n(u64 n) {
    u64 acc = 0;
    u64 i = 0;
    while (i < n) {
        acc = acc +% i;
        i = i +% 1;
    }
    return acc;
}

pub fn u64 fact_rec(u64 n) {
    if (n == 0) { return 1; }
    return n *% fact_rec(n -% 1);
}

pub fn i32 unwrap_or_zero(option<i32> o) {
    match (o) {
        some(v) => { return v; },
        none => { return 0; },
    }
}

pub fn result<i32, i32> safe_div(i32 a, i32 b) {
    if (b == 0) { return err(1); }
    return ok(a / b);
}

pub fn u128 add_u128(u128 a, u128 b) {
    return a +% b;
}

pub fn void fill_and_sort(mut []u8 buf, u8 v) {
    buf.fill(v);
    buf.sort();
}

pub fn bool slice_eq_u8([]u8 a, []u8 b) {
    return a == b;
}

pub fn option<i64> slice_find_u8([]u8 a, u8 x) {
    return a.find(x);
}

pub fn i64 slice_cnt_u8([]u8 a, u8 x) {
    return a.count(x);
}

pub fn i64 vec_push_pop(i64 x) {
    vec<i64> v = {};
    vec_push(v, x);
    vec_push(v, x +% 1);
    return vec_pop(v);
}

pub fn i64 vec_edit_demo(i64 x) {
    vec<i64> v = {};
    vec_push(v, x);
    vec_push(v, x +% 1);
    vec_push(v, x +% 2);
    v.insert(1, 99);
    v.drain(2..3);
    return vec_pop(v);
}

pub fn bool is_even(u64 n) {
    if (n == 0) { return true; }
    return is_odd(n -% 1);
}

pub fn bool is_odd(u64 n) {
    if (n == 0) { return false; }
    return is_even(n -% 1);
}

pub fn u64 split_sum([]u8 s, u64 k) {
    auto (a, b) = s.split_at(k);
    return a.len +% b.len;
}

pub fn i64 vec_cap_demo() {
    vec<i64> v = {};
    vec_reserve(v, 16);
    vec_push(v, 7);
    return vec_capacity(v);
}

pub fn i64 drain_step_demo() {
    vec<i64> v = {};
    vec_push(v, 10);
    vec_push(v, 20);
    vec_push(v, 30);
    vec_push(v, 40);
    v.drain(0..4 step 2);
    return vec_len(v);
}

pub fn u64 atomic_step(mut atomic<u64> c, u64 d) {
    u64 old = c.fetch_add(d);
    u64 exp = old +% d;
    bool ok = c.compare_exchange_strong(mut exp, exp +% 1, memory_order.seq_cst, memory_order.seq_cst);
    if (ok) { return c.load(); }
    return old;
}

@contract_v2
pub fn u32 add_bounded(u32 a, u32 b)
    requires a < 1000 && b < 1000
    ensures return == a + b
{
    return a + b;
}
"""
        )

        model = td / "Model.lean"
        r = run([still, "--check", "--emit-lean-model", str(model), str(src)])
        assert r.returncode == 0, f"emit-lean-model failed:\n{r.stderr}\n{r.stdout}"
        assert "lean-model:" in r.stdout, r.stdout
        mtext = model.read_text()
        assert "structure Wrapper" in mtext, mtext
        assert "inductive Shape" in mtext, mtext
        assert mtext.index("inductive Shape") < mtext.index("structure Wrapper"), (
            "Shape must be emitted before Wrapper (topological order)"
        )
        assert "inductive IntList" in mtext, mtext
        assert "add_bounded_model_spec" in mtext, mtext
        assert "def bump" in mtext and "def sum_n_loop_" in mtext, mtext
        assert "wky_lsort" in mtext and "wky_linsert_at" in mtext and "wky_ldrain" in mtext, mtext
        assert "mutual" in mtext and "wky_lsort_perm" in mtext and "wky_lsplit" in mtext, mtext
        assert "wky_ldrain_step" in mtext and "wky_vec_grow_cap" in mtext, mtext

        # 2. Fail-closed checks: float constant and extern/unsafe call.
        flt_src = td / "flt.wky"
        flt_src.write_text("pub fn f32 f() { return 1.5; }\n")
        rf = run([still, "--check", "--emit-lean-model", str(td / "f.lean"), str(flt_src)])
        assert rf.returncode != 0 and ("deferred" in rf.stderr or "unsupported return type" in rf.stderr), rf.stderr
        flt_body = td / "flt_body.wky"
        flt_body.write_text("pub fn i32 fb() { f32 x = 1.5; return (i32)x; }\n")
        rfb = run([still, "--check", "--emit-lean-model", str(td / "fb.lean"), str(flt_body)])
        assert rfb.returncode != 0 and "deferred" in rfb.stderr, rfb.stderr

        ext_src = td / "ext.wky"
        ext_src.write_text('extern "c" fn i32 ext_fn(i32 x);\nfn i32 wrap_unsafe(i32 x) { unsafe { return ext_fn(x); } }\npub fn i32 call_ext(i32 x) { return wrap_unsafe(x); }\n')
        re_ = run([still, "--check", "--emit-lean-model", str(td / "e.lean"), str(ext_src)])
        assert re_.returncode != 0 and "fail-closed" in re_.stderr, re_.stderr

        if not have_lean:
            print("lean binary not installed; skipping Lean kernel proof tests")
            return

        # 3. Verify real Lean 4 proofs against extracted model (cold check + cache hit).
        # Note: harmless comment containing `sorry` must be allowed by comment stripper.
        proof = td / "Proof.lean"
        proof.write_text(
            """
-- Comment mentioning sorry and native_decide must not be falsely rejected.
/- Nested /- block comment with axiom -/ sorry -/
namespace Whisky.Model.Proofs
open Whisky.Model

theorem bump_returns_sum (w : Wrapper) :
    bump w = .ok (w.val + w.step, { w with val := w.val + w.step }) := by
  rfl

theorem sum_n_three : sum_n 10 3 = .ok 3 := by
  rfl

theorem fact_rec_four : fact_rec 10 4 = .ok 24 := by
  rfl

theorem diamond_pos : diamond_early 5 true = .ok 15 := by
  rfl

theorem diamond_neg_early : diamond_early (-3) true = .ok (-1) := by
  rfl

theorem shape_rect_area :
    shape_area (.Rect 6 7) = .ok 42 := by
  rfl

theorem safe_div_zero :
    safe_div 10 0 = .ok (.error 1) := by
  rfl

theorem safe_div_ok :
    safe_div 42 6 = .ok (.ok 7) := by
  rfl

theorem add_u128_check :
    add_u128 (BitVec.ofNat 128 40) (BitVec.ofNat 128 2) = .ok (BitVec.ofNat 128 42) := by
  rfl

theorem vec_push_pop_check :
    vec_push_pop 10 = .ok 11 := by
  rfl

theorem vec_edit_demo_check :
    vec_edit_demo 10 = .ok 12 := by
  rfl

theorem even_4_check : is_even 10 4 = .ok true := by
  rfl

theorem odd_3_check : is_odd 10 3 = .ok true := by
  rfl

theorem sort_is_perm_check {α : Type} (le : α → α → Bool) (xs : List α) :
    List.Perm (wky_lsort le xs) xs :=
  wky_lsort_perm le xs

theorem split_sum_check :
    split_sum [BitVec.ofNat 8 1, BitVec.ofNat 8 2, BitVec.ofNat 8 3] 1 = .ok 3 := by
  rfl

theorem vec_cap_demo_check : vec_cap_demo = .ok 16 := by
  rfl

theorem drain_step_demo_check : drain_step_demo = .ok 2 := by
  rfl

theorem atomic_step_check : atomic_step 10 5 = .ok (16, 16) := by
  rfl

theorem slice_find_check :
    slice_find_u8 [BitVec.ofNat 8 1, BitVec.ofNat 8 7, BitVec.ofNat 8 9] (BitVec.ofNat 8 7) = .ok (some 1) := by
  rfl

theorem slice_cnt_check :
    slice_cnt_u8 [BitVec.ofNat 8 7, BitVec.ofNat 8 1, BitVec.ofNat 8 7] (BitVec.ofNat 8 7) = .ok 2 := by
  rfl

theorem add_bounded_sound (a b : BitVec 32)
    (ha : a < BitVec.ofNat 32 1000) (hb : b < BitVec.ofNat 32 1000) :
    add_bounded a b = .ok (a + b) := by
  unfold add_bounded wky_cadd_u
  have h1 : a.toNat < 1000 := ha
  have h2 : b.toNat < 1000 := hb
  have hlt : a.toNat + b.toNat < 2 ^ 32 := by omega
  simp [hlt]; rfl

end Whisky.Model.Proofs
"""
        )

        # Cold run: must typecheck cleanly and audit axioms.
        r1 = run([
            still, "--check",
            "--emit-lean-model", str(model),
            "--verify-lean-model", str(proof),
            "--lean-model-cache", str(cache_dir),
            str(src),
        ])
        assert r1.returncode == 0, f"cold verify-lean-model failed:\n{r1.stderr}\n{r1.stdout}"
        assert "(checked)" in r1.stdout, r1.stdout

        # Warm run: must report cache-hit.
        r2 = run([
            still, "--check",
            "--verify-lean-model", str(proof),
            "--lean-model-cache", str(cache_dir),
            str(src),
        ])
        assert r2.returncode == 0, f"warm verify-lean-model failed:\n{r2.stderr}\n{r2.stdout}"
        assert "(cache-hit)" in r2.stdout, r2.stdout

        # Cache invalidation when proof changes.
        bad_proof = td / "BadSorry.lean"
        bad_proof.write_text("open Whisky.Model\ntheorem bad : True := by sorry\n")
        rs = run([
            still, "--check",
            "--verify-lean-model", str(bad_proof),
            "--lean-model-cache", str(cache_dir),
            str(src),
        ])
        assert rs.returncode != 0 and "sorry" in rs.stderr, rs.stderr

        for kw, snippet in [
            ("native_decide", "open Whisky.Model\ntheorem bad : 1 = 1 := by native_decide\n"),
            ("bv_decide", "open Whisky.Model\ntheorem bad (x : BitVec 8) : x = x := by bv_decide\n"),
            ("axiom", "axiom cheat : False\n"),
            ("unsafe", "unsafe def cheat : Nat := 0\n"),
            ("partial", "partial def cheat : Nat := cheat\n"),
        ]:
            bp = td / f"bad_{kw}.lean"
            bp.write_text(snippet)
            rb = run([
                still, "--check",
                "--verify-lean-model", str(bp),
                "--lean-model-cache", str(cache_dir),
                str(src),
            ])
            assert rb.returncode != 0 and kw in rb.stderr, (kw, rb.stderr, rb.stdout)

        # Model change invalidates cache receipt.
        src_mod = td / "model_mod.wky"
        src_mod.write_text(src.read_text() + "\npub fn i32 extra(i32 x) { return x; }\n")
        r3 = run([
            still, "--check",
            "--verify-lean-model", str(proof),
            "--lean-model-cache", str(cache_dir),
            str(src_mod),
        ])
        assert r3.returncode == 0 and "(checked)" in r3.stdout, f"{r3.stdout}\n{r3.stderr}"

        # Tampered empty cache receipt is rejected and re-checked.
        for f in cache_dir.glob("*.ok"):
            f.write_text("TAMPERED")
        r4 = run([
            still, "--check",
            "--verify-lean-model", str(proof),
            "--lean-model-cache", str(cache_dir),
            str(src_mod),
        ])
        assert r4.returncode == 0 and "(checked)" in r4.stdout, f"{r4.stdout}\n{r4.stderr}"

    print("PASS: test_lean_model.py")


if __name__ == "__main__":
    main()
