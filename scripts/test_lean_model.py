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

        # 4. Waves 20-24: nested projections, mutual struct/enum datatypes,
        #    generic polymorphic enums, dynamic range vec edits, fuel-free
        #    @decreases recursion/loops (termination_by), defunctionalized
        #    box_lambda (read, mut, named fn, struct field), and differential
        #    native-vs-Lean runtime agreement.
        w24_src = td / "w24_model.wky"
        w24_body = """
struct Inner { i32 x; i32 y; }
struct Outer { [2]Inner items; }

pub fn i32 bump_nested(mut Outer o, u64 i, i32 d) {
    o.items[i].x = o.items[i].x +% d;
    return o.items[i].x;
}

struct MutA { owner<MutB> b; i32 v; }
enum MutB { Leaf(i32), Node(MutA) }

pub fn i32 get_mutual(take MutB b) {
    match move(b) {
        Leaf(x) => { return x; },
        Node(a) => { return a.v; },
    }
}

enum BoxedList<T> { Empty, Cons(T, owner<BoxedList<T>>) }

pub fn i32 head_or_zero(take BoxedList<i32> xs) {
    match move(xs) {
        Empty => { return 0; },
        Cons(h, _t) => { return h; },
    }
}

pub fn i64 dyn_drain_demo(i64 lo, i64 hi) {
    vec<i64> v = {};
    vec_push(v, 10);
    vec_push(v, 20);
    vec_push(v, 30);
    vec_push(v, 40);
    auto r = lo..hi;
    v.drain(r);
    return vec_len(v);
}

@total
@decreases(n)
pub fn u64 fact_total(u64 n) {
    if (n == 0) { return 1; }
    return n *% fact_total(n -% 1);
}

@total
@decreases(hi - lo)
pub fn u64 range_sum(u64 lo, u64 hi) {
    if (lo >= hi) { return 0; }
    return lo +% range_sum(lo +% 1, hi);
}

pub fn u64 loop_dec_sum(u64 n) {
    u64 i = 0;
    u64 acc = 0;
    while (i < n)
        @decreases(n - i)
    {
        acc = acc +% i;
        i = i +% 1;
    }
    return acc;
}

fn i32 add_one(i32 x) { return x +% 1; }

pub fn i32 apply_box(box_lambda<i32(i32)> f, i32 x) {
    return f(x);
}

pub fn i32 use_boxes(i32 k, i32 x) {
    box_lambda<i32(i32)> f1 = [k](i32 v) -> i32 { return v +% k; };
    box_lambda<i32(i32)> f2 = add_one;
    return apply_box(take f1, x) +% apply_box(take f2, x);
}

pub fn i32 use_mut_box(i32 start) {
    box_lambda<i32()> mut ctr = [n = start]() mutable -> i32 {
        n = n +% 1;
        return n;
    };
    i32 a = ctr();
    i32 b = ctr();
    return a +% b;
}

struct FnHolder {
    box_lambda<i32(i32)> f;
}

pub fn i32 use_holder(i32 k, i32 x) {
    FnHolder h = FnHolder { f: [k](i32 v) -> i32 { return v *% k; } };
    return h.f(x);
}
"""
        w24_src.write_text(w24_body)
        w24_mdl = td / "W24Model.lean"
        w24_prf = td / "W24Proof.lean"
        w24_prf.write_text(
            """
namespace Whisky.Model.W24Proofs
open Whisky.Model

theorem t_fact : fact_total 5 = .ok 120 := by
  repeat (rw [fact_total]; simp)
  rfl

theorem t_rsum : range_sum 1 5 = .ok 10 := by
  repeat (rw [range_sum]; simp)
  rfl

theorem t_lsum : loop_dec_sum 5 = .ok 10 := by
  unfold loop_dec_sum
  repeat (rw [loop_dec_sum_loop_1]; simp)

theorem t_boxes : use_boxes 10 3 = .ok 17 := by rfl
theorem t_mbox : use_mut_box 10 = .ok 23 := by rfl
theorem t_holder : use_holder 4 7 = .ok 28 := by rfl
theorem t_ddrain : dyn_drain_demo 1 3 = .ok 2 := by rfl
theorem t_ddrain_oob : dyn_drain_demo 3 1 = .ok 4 ∨ dyn_drain_demo 3 1 = .error .outOfBounds := by
  right; rfl
theorem t_mutual : get_mutual (.Node (.mk (.Leaf 1) 42)) = .ok 42 := by rfl
theorem t_generic : head_or_zero (.Cons 9 .Empty) = .ok 9 := by rfl
theorem t_nested :
    bump_nested (.mk #v[.mk 1 2, .mk 10 20]) 1 5 = .ok (15, .mk #v[.mk 1 2, .mk 15 20]) := by rfl

end Whisky.Model.W24Proofs
"""
        )
        rw24 = run([
            still, "--check",
            "--emit-lean-model", str(w24_mdl),
            "--verify-lean-model", str(w24_prf),
            "--lean-model-cache", str(cache_dir),
            str(w24_src),
        ])
        assert rw24.returncode == 0, f"w24 verify-lean-model failed:\n{rw24.stderr}\n{rw24.stdout}"
        w24_txt = w24_mdl.read_text()
        assert "inductive BoxedList (T : Type)" in w24_txt, w24_txt
        assert "inductive MutA" in w24_txt and "inductive MutB" in w24_txt, w24_txt
        assert "inductive WBoxFn_0" in w24_txt and "def wky_box_call_0" in w24_txt, w24_txt
        assert "def fact_total (n : BitVec 64)" in w24_txt, w24_txt
        assert "def range_sum (lo : BitVec 64) (hi : BitVec 64)" in w24_txt, w24_txt
        assert "def loop_dec_sum_loop_1 (v0 : BitVec 64)" in w24_txt, w24_txt
        assert "def use_boxes (k : Int32) (x : Int32)" in w24_txt, w24_txt
        assert "def use_mut_box (start : Int32)" in w24_txt, w24_txt

        # Differential check: native Whisky -O2 output matches Lean 4 theorems.
        w24_drv = td / "w24_diff.wky"
        w24_drv.write_text(w24_body + """
pub fn i32 main() {
    Outer o = Outer { items: { Inner { x: 1, y: 2 }, Inner { x: 10, y: 20 } } };
    i32 nst = bump_nested(mut o, 1, 5);
    owner<MutB> leaf = own(1);
    leaf[0] = MutB.Leaf(1);
    MutB mb = MutB.Node(MutA { b: leaf, v: 42 });
    owner<BoxedList<i32>> emp = own(1);
    emp[0] = BoxedList<i32>.Empty;
    BoxedList<i32> bl = BoxedList<i32>.Cons(9, emp);
    println("fact={fact_total(5)}");
    println("rsum={range_sum(1, 5)}");
    println("lsum={loop_dec_sum(5)}");
    println("boxes={use_boxes(10, 3)}");
    println("mbox={use_mut_box(10)}");
    println("holder={use_holder(4, 7)}");
    println("ddrain={dyn_drain_demo(1, 3)}");
    println("nested={nst}");
    println("mutual={get_mutual(take mb)}");
    println("generic={head_or_zero(take bl)}");
    return 0;
}
""")
        w24_exe = td / "w24_diff.out"
        rb = run([still, "-O2", "-o", str(w24_exe), str(w24_drv)])
        assert rb.returncode == 0, f"w24 native build failed:\n{rb.stderr}\n{rb.stdout}"
        rr = run([str(w24_exe)])
        assert rr.returncode == 0, f"w24 native run failed:\n{rr.stderr}\n{rr.stdout}"
        expected_lines = [
            "fact=120",
            "rsum=10",
            "lsum=10",
            "boxes=17",
            "mbox=23",
            "holder=28",
            "ddrain=2",
            "nested=15",
            "mutual=42",
            "generic=9",
        ]
        got_lines = [ln.strip() for ln in rr.stdout.splitlines() if ln.strip()]
        assert got_lines == expected_lines, f"differential mismatch:\ngot={got_lines}\nexp={expected_lines}"

        # 5. Direct `mut ref<T>` / `mut []T` returns, `option`/`result` wrapped
        #    mutable returns, Aeneas backward functions in Lean 4.37.0, borrow
        #    exclusivity rejections, @no_abort soundness, and -O2 differential checks.
        back_src = td / "back_model.wky"
        back_body = """
struct Pair { i32 x; i32 y; }
struct BInner { i32 x; i32 y; }
struct BOuter { [2]BInner items; }

pub fn mut ref<i32> first_mut(mut Pair p) from(p) { return mut p.x; }
pub fn mut ref<i32> elem_mut(mut []i32 s, u64 i) from(s) { return mut s[i]; }
pub fn mut []i32 head_mut(mut []i32 s) from(s) { return mut s[0..2]; }
pub fn mut []i32 id_mut(mut []i32 s) from(s) { return s; }
pub fn mut []i32 head_arr_mut(mut [4]i32 a) from(a) { return mut a[0..2]; }
pub fn mut ref<i32> nested_mut(mut BOuter o, u64 i) from(o) { return mut o.items[i].x; }
pub fn mut ref<i32> pick_mut(bool left, mut Pair a, mut Pair b) from(a, b) {
    if (left) { return mut a.x; }
    return mut b.y;
}
pub fn mut ref<i32> second_of_head(mut []i32 s) from(s) {
    return elem_mut(head_mut(mut s), 1);
}
pub fn option<mut ref<i32>> maybe_first_mut(mut []i32 s) from(s) {
    if (s.len == 0) { return none; }
    return some(mut s[0]);
}
pub fn result<mut ref<i32>, i32> try_elem_mut(mut []i32 s, u64 i) from(s) {
    if (i >= s.len) { return err(1); }
    return ok(mut s[i]);
}
pub fn i32 caller_update_pair(mut Pair p, i32 v) { auto r = first_mut(mut p); *r = v; return p.x; }
pub fn i32 caller_update_slice(mut []i32 s, i32 v) { auto h = head_mut(mut s); h[0] = v; return s[0]; }
pub fn i32 caller_update_arr(mut [4]i32 a, i32 v) { auto h = head_arr_mut(mut a); h[1] = v; return a[1]; }
pub fn i32 caller_nested(mut BOuter o, u64 i, i32 v) { *nested_mut(mut o, i) = v; return o.items[i].x; }
pub fn i32 caller_pick(bool left, mut Pair a, mut Pair b, i32 v) { auto r = pick_mut(left, mut a, mut b); *r = v; return a.x +% b.y; }
pub fn i32 caller_chain(mut []i32 s, i32 v) { *second_of_head(mut s) = v; return s[1]; }
pub fn i32 caller_maybe(mut []i32 s, i32 v) {
    match (maybe_first_mut(mut s)) {
        some(r) => { *r = v; return s[0]; },
        none => { return -1; },
    }
}
pub fn i32 caller_try(mut []i32 s, u64 i, i32 v) {
    match (try_elem_mut(mut s, i)) {
        ok(r) => { *r = v; return s[i]; },
        err(_) => { return -2; },
    }
}
"""
        back_src.write_text(back_body)
        back_mdl = td / "BackModel.lean"
        back_prf = td / "BackProof.lean"
        back_prf.write_text(
            """
namespace Whisky.Model.BackProofs
open Whisky.Model

theorem t_first : (do let (v, bk) ← first_mut (.mk 10 20); let p' ← bk 99; .ok (v, p')) = .ok (10, .mk 99 20) := by rfl
theorem t_elem : (do let (v, bk) ← elem_mut [1, 2, 3] 1; let s' ← bk 42; .ok (v, s')) = .ok (2, [1, 42, 3]) := by rfl
theorem t_head : (do let (sub, bk) ← head_mut [1, 2, 3, 4]; let s' ← bk [8, 9]; .ok (sub, s')) = .ok ([1, 2], [8, 9, 3, 4]) := by rfl
theorem t_id : (do let (sub, bk) ← id_mut [1, 2]; let s' ← bk [7, 8]; .ok (sub, s')) = .ok ([1, 2], [7, 8]) := by rfl
theorem t_arr : caller_update_arr #v[1, 2, 3, 4] 88 = .ok (88, #v[1, 88, 3, 4]) := by rfl
theorem t_nested : caller_nested (.mk #v[.mk 1 2, .mk 10 20]) 1 77 = .ok (77, .mk #v[.mk 1 2, .mk 77 20]) := by rfl
theorem t_pick_l : caller_pick true (.mk 1 2) (.mk 3 4) 50 = .ok (54, .mk 50 2, .mk 3 4) := by rfl
theorem t_pick_r : caller_pick false (.mk 1 2) (.mk 3 4) 50 = .ok (51, .mk 1 2, .mk 3 50) := by rfl
theorem t_chain : caller_chain [10, 20, 30] 55 = .ok (55, [10, 55, 30]) := by rfl
theorem t_pair : caller_update_pair (.mk 1 2) 42 = .ok (42, .mk 42 2) := by rfl
theorem t_slice : caller_update_slice [1, 2, 3] 9 = .ok (9, [9, 2, 3]) := by rfl
theorem t_maybe_some : caller_maybe [1, 2] 55 = .ok (55, [55, 2]) := by rfl
theorem t_maybe_none : caller_maybe [] 55 = .ok (-1, []) := by rfl
theorem t_try_ok : caller_try [1, 2, 3] 2 99 = .ok (99, [1, 2, 99]) := by rfl
theorem t_try_err : caller_try [1, 2] 5 99 = .ok (-2, [1, 2]) := by rfl

end Whisky.Model.BackProofs
"""
        )
        rback = run([
            still, "--check",
            "--emit-lean-model", str(back_mdl),
            "--verify-lean-model", str(back_prf),
            "--lean-model-cache", str(cache_dir),
            str(back_src),
        ])
        assert rback.returncode == 0, f"back verify-lean-model failed:\n{rback.stderr}\n{rback.stdout}"

        back_drv = td / "back_diff.wky"
        back_drv.write_text(back_body + """
pub fn i32 main() {
    Pair p = Pair { x: 1, y: 2 };
    Pair a = Pair { x: 1, y: 2 };
    Pair b = Pair { x: 3, y: 4 };
    [4]i32 arr = {1, 2, 3, 4};
    [3]i32 s1 = {1, 2, 3};
    [3]i32 s2 = {10, 20, 30};
    [3]i32 s3 = {1, 2, 3};
    BOuter o = BOuter { items: { BInner { x: 1, y: 2 }, BInner { x: 10, y: 20 } } };
    println("pair={caller_update_pair(mut p, 42)}");
    println("slice={caller_update_slice(mut s1, 9)}");
    println("arr={caller_update_arr(mut arr, 88)}");
    println("nested={caller_nested(mut o, 1, 77)}");
    println("pick={caller_pick(false, mut a, mut b, 50)}");
    println("chain={caller_chain(mut s2, 55)}");
    println("maybe={caller_maybe(mut s3, 55)}");
    println("try_ok={caller_try(mut s3, 2, 99)}");
    println("try_err={caller_try(mut s3, 5, 99)}");
    for (i64 li = 0; li < 4; li += 1) {
        auto lr = first_mut(mut p);
        *lr = *lr +% 1;
    }
    println("loop_mut={p.x}");
    return 0;
}
""")
        back_exe = td / "back_diff.out"
        rbb = run([still, "-O2", "-o", str(back_exe), str(back_drv)])
        assert rbb.returncode == 0, f"back native build failed:\n{rbb.stderr}\n{rbb.stdout}"
        rbr = run([str(back_exe)])
        assert rbr.returncode == 0, f"back native run failed:\n{rbr.stderr}\n{rbr.stdout}"
        exp_back = [
            "pair=42",
            "slice=9",
            "arr=88",
            "nested=77",
            "pick=51",
            "chain=55",
            "maybe=55",
            "try_ok=99",
            "try_err=-2",
            "loop_mut=46",
        ]
        got_back = [ln.strip() for ln in rbr.stdout.splitlines() if ln.strip()]
        assert got_back == exp_back, f"back differential mismatch:\ngot={got_back}\nexp={exp_back}"

        # Exclusivity / origin / @no_abort negative checks for mut returns.
        neg_mut = [
            ("mut_ret_alias", "fn mut []i32 hm(mut []i32 s) from(s) { return mut s[0..1]; }\npub fn i32 main() { [2]i32 a = {1, 2}; auto h = hm(mut a); a[0] = 5; return h[0]; }\n", ["--check"]),
            ("mut_ret_read_param", "fn mut []i32 hm([]i32 s) from(s) { return mut s[0..1]; }\n", ["--check"]),
            ("mut_ret_local_esc", "fn mut ref<i32> bad() { i32 x = 5; return mut x; }\n", ["--check"]),
            ("mut_ret_unlisted", "fn mut []i32 bad(mut []i32 a, mut []i32 b) from(a) { return mut b[0..1]; }\n", ["--check"]),
            ("mut_ret_vec_push", "fn mut ref<i32> va(mut vec<i32> v, u64 i) from(v) { return mut v[i]; }\npub fn i32 main() { vec<i32> v = {}; vec_push(v, 1); auto r = va(mut v, 0); vec_push(v, 2); return *r; }\n", ["--check"]),
            ("mut_ret_sound_ref", "struct P { i32 x; i32 y; }\nfn mut ref<i32> fm(mut P p) from(p) { return mut p.x; }\n@no_abort pub fn void bad() { P p = P { x: 0, y: 0 }; [4]i32 b = {1, 2, 3, 4}; auto r = fm(mut p); *r = 1000000; b[p.x] = 5; }\n", ["--verify-contracts", "--no-vc-cache", "--check"]),
            ("mut_ret_sound_slice", "fn mut []i32 hm(mut []i32 s) from(s) { return mut s[0..1]; }\n@no_abort pub fn void bad() { [4]i32 a = {0, 0, 0, 0}; [4]i32 b = {1, 2, 3, 4}; auto h = hm(mut a); h[0] = 1000000; b[a[0]] = 5; }\n", ["--verify-contracts", "--no-vc-cache", "--check"]),
        ]
        for nm, code, fl in neg_mut:
            np = td / f"{nm}.wky"
            np.write_text(code)
            rn = run([still] + fl + [str(np)])
            assert rn.returncode != 0, f"expected failure for {nm}"

        # 6. Strided views (`stride<T>`, `mut stride<T>`, positive & negative steps,
        #    empty/zero-step bounds, fill/copy_from, dynamic range step override,
        #    and Aeneas backward functions) verified against native -O2 stdout.
        st_src = td / "stride_model.wky"
        st_body = """
pub fn mut stride<i32> evens_mut(mut []i32 s) from(s) { return mut s[0..6 step 2]; }
pub fn mut stride<i32> rev_evens_mut(mut []i32 s) from(s) { return mut s[0..6 step -2]; }
pub fn mut stride<i32> arr_evens_mut(mut [6]i32 a) from(a) { return mut a[0..6 step -2]; }
pub fn option<mut stride<i32>> maybe_evens_mut(mut []i32 s) from(s) {
    if (s.len < 6) { return none; }
    return some(mut s[0..6 step 2]);
}
pub fn i32 sum_stride(stride<i32> st) {
    i32 acc = 0;
    for (u64 i = 0; i < (u64)st.len; i += 1) { acc = acc +% st[i]; }
    return acc;
}
pub fn i32 caller_stride_update(mut []i32 s, i32 v) { auto ev = evens_mut(mut s); ev[1] = v; return s[2]; }
pub fn i32 caller_rev_stride_update(mut []i32 s, i32 v) { auto rev = rev_evens_mut(mut s); rev[0] = v; return s[5]; }
pub fn i32 caller_arr_stride_update(mut [6]i32 a, i32 v) { auto rev = arr_evens_mut(mut a); rev[2] = v; return a[1]; }
pub fn i32 caller_stride_fill(mut []i32 s, i32 v) { auto ev = evens_mut(mut s); ev.fill(v); return s[0] +% s[2] +% s[4]; }
pub fn i32 caller_stride_copy(mut []i32 s, []i32 src) { auto ev = evens_mut(mut s); ev[0] = src[0]; ev[1] = src[1]; ev[2] = src[2]; return s[0] +% s[2] +% s[4]; }
pub fn i32 caller_stride_len([]i32 s) { auto ev = s[0..6 step 2]; return (i32)ev.len +% sum_stride(ev); }
pub fn i32 caller_dyn_stride([]i32 s, i64 lo, i64 hi, i64 k) { auto r = lo..hi step -3; auto st = s[r step k]; return sum_stride(st); }
pub fn i32 caller_step_zero([]i32 s, i64 k) { auto st = s[0..6 step k]; return (i32)st.len; }
"""
        st_src.write_text(st_body)
        st_mdl = td / "StrideModel.lean"
        st_prf = td / "StrideProof.lean"
        st_prf.write_text(
            """
namespace Whisky.Model.StrideProofs
open Whisky.Model

theorem t_evens_back :
    (do let (ev, bk) ← evens_mut [1, 2, 3, 4, 5, 6]; let s' ← bk [10, 30, 50]; .ok (ev, s')) =
    .ok ([1, 3, 5], [10, 2, 30, 4, 50, 6]) := by rfl

theorem t_rev_back :
    (do let (ev, bk) ← rev_evens_mut [1, 2, 3, 4, 5, 6]; let s' ← bk [60, 40, 20]; .ok (ev, s')) =
    .ok ([6, 4, 2], [1, 20, 3, 40, 5, 60]) := by rfl

theorem t_update : caller_stride_update [1, 2, 3, 4, 5, 6] 33 = .ok (33, [1, 2, 33, 4, 5, 6]) := by rfl
theorem t_rev_update : caller_rev_stride_update [1, 2, 3, 4, 5, 6] 99 = .ok (99, [1, 2, 3, 4, 5, 99]) := by rfl
theorem t_arr_update : caller_arr_stride_update #v[1, 2, 3, 4, 5, 6] 88 = .ok (88, #v[1, 88, 3, 4, 5, 6]) := by rfl
theorem t_fill : caller_stride_fill [1, 2, 3, 4, 5, 6] 7 = .ok (21, [7, 2, 7, 4, 7, 6]) := by rfl
theorem t_copy : caller_stride_copy [1, 2, 3, 4, 5, 6] [10, 20, 30] = .ok (60, [10, 2, 20, 4, 30, 6]) := by rfl
theorem t_len_sum : caller_stride_len 10 [1, 2, 3, 4, 5, 6] = .ok 12 := by rfl
theorem t_dyn_stride : caller_dyn_stride 10 [1, 2, 3, 4, 5, 6] 1 6 2 = .ok 12 := by rfl
theorem t_dyn_empty : caller_dyn_stride 10 [1, 2, 3, 4, 5, 6] 2 2 (-2) = .ok 0 := by rfl
theorem t_step_zero : caller_step_zero [1, 2, 3, 4, 5, 6] 0 = .error .outOfBounds := by rfl
theorem t_maybe_none : maybe_evens_mut [1, 2] = .ok none := by rfl

end Whisky.Model.StrideProofs
"""
        )
        rst = run([
            still, "--check",
            "--emit-lean-model", str(st_mdl),
            "--verify-lean-model", str(st_prf),
            "--lean-model-cache", str(cache_dir),
            str(st_src),
        ])
        assert rst.returncode == 0, f"stride verify-lean-model failed:\n{rst.stderr}\n{rst.stdout}"

        st_drv = td / "stride_diff.wky"
        st_drv.write_text(st_body + """
pub fn i32 main() {
    [6]i32 a = {1, 2, 3, 4, 5, 6};
    [6]i32 b = {1, 2, 3, 4, 5, 6};
    [6]i32 c = {1, 2, 3, 4, 5, 6};
    [6]i32 d = {1, 2, 3, 4, 5, 6};
    [6]i32 e = {1, 2, 3, 4, 5, 6};
    [6]i32 f = {1, 2, 3, 4, 5, 6};
    [3]i32 src = {10, 20, 30};
    println("upd={caller_stride_update(mut a, 33)}");
    println("rev={caller_rev_stride_update(mut b, 99)}");
    println("arr={caller_arr_stride_update(mut c, 88)}");
    println("fill={caller_stride_fill(mut d, 7)}");
    println("copy={caller_stride_copy(mut e, src)}");
    println("lensum={caller_stride_len(f)}");
    println("dyn={caller_dyn_stride(f, 1, 6, 2)}");
    println("empty={caller_dyn_stride(f, 2, 2, -2)}");
    return 0;
}
""")
        st_exe = td / "stride_diff.out"
        rsb = run([still, "-O2", "-o", str(st_exe), str(st_drv)])
        assert rsb.returncode == 0, f"stride native build failed:\n{rsb.stderr}\n{rsb.stdout}"
        rsr = run([str(st_exe)])
        assert rsr.returncode == 0, f"stride native run failed:\n{rsr.stderr}\n{rsr.stdout}"
        exp_st = ["upd=33", "rev=99", "arr=88", "fill=21", "copy=60", "lensum=12", "dyn=12", "empty=0"]
        got_st = [ln.strip() for ln in rsr.stdout.splitlines() if ln.strip()]
        assert got_st == exp_st, f"stride differential mismatch:\ngot={got_st}\nexp={exp_st}"

    print("PASS: test_lean_model.py")


if __name__ == "__main__":
    main()
