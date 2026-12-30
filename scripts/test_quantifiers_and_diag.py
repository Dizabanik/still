#!/usr/bin/env python3
"""Tests for bounded quantifiers (forall), mir_interp counterexample replay,
and vacuous ensures warnings (ensures not constraining any output).
"""
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

STILL = pathlib.Path(sys.argv[1]).resolve()
ROOT = pathlib.Path(__file__).resolve().parent.parent


def build_env():
    env = dict(os.environ)
    extra_bins = []
    for rel in [
        "third_party/cvc5-bin/cvc5-macOS-arm64-static/bin",
        "third_party/ethos-bin",
    ]:
        p = ROOT / rel
        if p.is_dir():
            extra_bins.append(str(p))
    if extra_bins:
        env["PATH"] = ":".join(extra_bins) + ":" + env.get("PATH", "")
    cpc = ROOT / "third_party/cvc5/proofs/eo/cpc/Cpc.eo"
    if cpc.is_file():
        env["WKY_ETHOS_CPC_SIG"] = str(cpc)
    return env


ENV = build_env()
HAS_STRICT = (shutil.which("cvc5", path=ENV["PATH"]) is not None and
              shutil.which("ethos", path=ENV["PATH"]) is not None and
              "WKY_ETHOS_CPC_SIG" in ENV)


def run_check(td: pathlib.Path, name: str, src: str, strict: bool = False):
    p = td / f"{name}.wky"
    p.write_text(src + "\npub fn i32 main() { return 0; }\n")
    cmd = [str(STILL), "--verify-contracts", "--no-vc-cache"]
    if strict:
        cmd.append("--strict-cert")
    cmd.extend(["--check", str(p)])
    return subprocess.run(cmd, capture_output=True, text=True, env=ENV)


def expect_ok(td, name, src, strict=False, no_warn=False):
    r = run_check(td, name, src, strict=strict)
    assert r.returncode == 0, (
        f"{name} unexpectedly failed (strict={strict}):\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
    )
    if no_warn:
        assert "does not constrain the return value" not in r.stderr, (
            f"{name} emitted unexpected vacuous-output warning:\n{r.stderr}"
        )
    return r.stderr


def expect_fail(td, name, src, needle=None, strict=False):
    r = run_check(td, name, src, strict=strict)
    assert r.returncode != 0, (
        f"{name} unexpectedly passed (strict={strict}):\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
    )
    if needle is not None:
        assert needle in r.stderr, (
            f"{name} missing {needle!r} in stderr:\n{r.stderr}"
        )
    return r.stderr


def test_feature_a_quantifiers(td: pathlib.Path):
    print("  [A] Bounded quantifiers (forall)...")
    clear_src = """
pub fn void clear(mut [4096]u8 buf)
    ensures forall(i in 0..4096) buf[i] == 0
{
    for (u64 i = 0; i < 4096; i += 1) {
        buf[i] = 0;
    }
}
"""
    expect_ok(td, "q_clear_infer", clear_src, no_warn=True)

    # Same clear with explicit handwritten forall loop invariant.
    expect_ok(td, "q_clear_inv", """
pub fn void clear_inv(mut [4096]u8 buf)
    ensures forall(i in 0..4096) buf[i] == 0
{
    for (u64 i = 0; i < 4096; i += 1)
        @invariant(forall(k in 0..i) buf[k] == 0)
    {
        buf[i] = 0;
    }
}
""", no_warn=True)

    # Also verify clear + monotonic sortedness forall(i in 0..4095) buf[i] <= buf[i + 1].
    expect_ok(td, "q_clear_sorted", """
pub fn void clear_sorted(mut [4096]u8 buf)
    ensures forall(i in 0..4095) buf[i] <= buf[i + 1]
{
    for (u64 i = 0; i < 4096; i += 1) {
        buf[i] = 0;
    }
}
""", no_warn=True)

    # Inclusive range ..=
    expect_ok(td, "q_clear_incl", """
pub fn void clear_incl(mut [4096]u8 buf)
    ensures forall(i in 0..=4095) buf[i] == 0
{
    for (u64 i = 0; i <= 4095; i += 1) {
        buf[i] = 0;
    }
}
""", no_warn=True)

    # Small array (<= 16 elements)
    expect_ok(td, "q_clear16", """
pub fn void clear16(mut [16]u8 buf)
    ensures forall(i in 0..16) buf[i] == 0
{
    for (u64 i = 0; i < 16; i += 1) {
        buf[i] = 0;
    }
}
""", no_warn=True)

    # Copy loop dst[i] = src[i]
    copy_src = """
pub fn void copy_arr(mut [2048]u8 dst, [2048]u8 src)
    ensures forall(i in 0..2048) dst[i] == src[i]
{
    for (u64 i = 0; i < 2048; i += 1) {
        dst[i] = src[i];
    }
}
"""
    expect_ok(td, "q_copy", copy_src, no_warn=True)

    # Fill with loop-invariant scalar parameter
    expect_ok(td, "q_fill", """
pub fn void fill_val(mut [4096]u8 buf, u8 v)
    ensures forall(i in 0..4096) buf[i] == v
{
    for (u64 i = 0; i < 4096; i += 1) {
        buf[i] = v;
    }
}
""", no_warn=True)

    # requires forall instantiated at touched index
    expect_ok(td, "q_req_inst", """
pub fn u8 get_bounded([4096]u8 a, u64 k)
    requires k < 4096 && forall(i in 0..4096) a[i] < 100
    ensures return < 100
{
    return a[k];
}
""", no_warn=True)

    # requires forall with adjacent neighbor (a[i] <= a[i + 1])
    expect_ok(td, "q_req_sorted", """
pub fn u8 check_adj([4096]u8 a, u64 k)
    requires k < 4095 && forall(i in 0..4095) a[i] <= a[i + 1]
    ensures a[k] <= a[k + 1]
{
    return a[k];
}
""")

    # Nested forall in requires
    expect_ok(td, "q_nested", """
pub fn u8 eq_all([4]u8 a)
    requires forall(i in 0..4) forall(j in 0..4) a[i] == a[j]
    ensures a[1] == a[3]
{
    return a[1];
}
""")

    # Negative: off-by-one clear leaving byte 4095 untouched
    expect_fail(td, "q_clear_offby1", """
pub fn void clear_bad(mut [4096]u8 buf)
    ensures forall(i in 0..4096) buf[i] == 0
{
    for (u64 i = 0; i < 4095; i += 1) {
        buf[i] = 0;
    }
}
""")

    # Negative: wrong constant value
    expect_fail(td, "q_clear_one", """
pub fn void clear_one(mut [4096]u8 buf)
    ensures forall(i in 0..4096) buf[i] == 0
{
    for (u64 i = 0; i < 4096; i += 1) {
        buf[i] = 1;
    }
}
""")

    # Negative: conditional write skipping i == 5
    expect_fail(td, "q_clear_cond", """
pub fn void clear_cond(mut [4096]u8 buf)
    ensures forall(i in 0..4096) buf[i] == 0
{
    for (u64 i = 0; i < 4096; i += 1) {
        if (i != 5) {
            buf[i] = 0;
        }
    }
}
""")

    # Negative: off-by-one copy
    expect_fail(td, "q_copy_offby1", """
pub fn void copy_bad(mut [2048]u8 dst, [2048]u8 src)
    ensures forall(i in 0..2048) dst[i] == src[i]
{
    for (u64 i = 0; i < 2047; i += 1) {
        dst[i] = src[i];
    }
}
""")

    # Negative: out-of-bounds definedness in ensures (..=4096 hits 4096!)
    expect_fail(td, "q_oob_ens", """
pub fn void clear_oob(mut [4096]u8 buf)
    ensures forall(i in 0..=4096) buf[i] == 0
{
    for (u64 i = 0; i < 4096; i += 1) {
        buf[i] = 0;
    }
}
""")

    # Negative: out-of-bounds definedness in requires
    expect_fail(td, "q_oob_req", """
pub fn u8 req_oob([4096]u8 a)
    requires forall(i in 0..5000) a[i] == 0
    ensures return == 0
{
    return a[0];
}
""")

    # Negative: weaker requires cannot prove tighter postcondition
    expect_fail(td, "q_req_weak", """
pub fn u8 get_weak([4096]u8 a, u64 k)
    requires k < 4096 && forall(i in 0..4096) a[i] < 100
    ensures return < 50
{
    return a[k];
}
""")

    # Negative: precedence soundness (x == 1 must NOT be swallowed into vacuous forall)
    expect_fail(td, "q_prec_vacuous", """
pub fn u32 prec_bad([4]u8 buf, u64 n)
    requires n == 0
    ensures forall(i in 0..n) buf[i] == 0 && return == 1
{
    return 2;
}
""")

    # Negated forall lowered via De Morgan duality to exists(...):
    # witnessed case succeeds; unwitnessed case fails cleanly with Lean fallback hint.
    neg_q_ok_src = """
pub fn void neg_q(mut [16]u8 buf)
    ensures !forall(i in 0..16) buf[i] == 0
{
    buf[0] = 1;
}
"""
    expect_ok(td, "q_negated_ok", neg_q_ok_src, no_warn=True)
    expect_fail(td, "q_negated_bad", """
pub fn void neg_q_bad(mut [16]u8 buf)
    ensures !forall(i in 0..16) buf[i] == 0
{
    buf[0] = 0;
}
""", needle="Lean")

    # Strict-cert (cvc5 1.5.0 CPC + Ethos 0.3.0) live proof check
    if HAS_STRICT:
        print("  [A-strict] Checking forall with cvc5 CPC + Ethos...")
        expect_ok(td, "q_clear_strict", clear_src, strict=True, no_warn=True)
        expect_ok(td, "q_copy_strict", copy_src, strict=True, no_warn=True)
        expect_ok(td, "q_negated_strict", neg_q_ok_src, strict=True, no_warn=True)
        expect_ok(td, "q_clear_inv_strict", """
pub fn void clear_inv_s(mut [4096]u8 buf)
    ensures forall(i in 0..4096) buf[i] == 0
{
    for (u64 i = 0; i < 4096; i += 1)
        @invariant(forall(k in 0..i) buf[k] == 0)
    {
        buf[i] = 0;
    }
}
""", strict=True, no_warn=True)
    else:
        print("  [A-strict] SKIPPED (cvc5/ethos/Cpc.eo not present)")


def test_feature_b_counterexample_replay(td: pathlib.Path):
    print("  [B] Real counterexample replay via mir_interp...")
    err_add = expect_fail(td, "ce_add_ovf", """
@no_abort
pub fn u32 add(u32 a, u32 b) {
    return a + b;
}
""", needle="replayed counterexample: add(")
    assert "overflows" in err_add, f"Expected 'overflows' in:\n{err_add}"

    err_div = expect_fail(td, "ce_div0", """
@no_abort
pub fn u32 div_fn(u32 a, u32 d) {
    return a / d;
}
""", needle="replayed counterexample: div_fn(")
    assert "divides by zero" in err_div, f"Expected 'divides by zero' in:\n{err_div}"

    err_shl = expect_fail(td, "ce_shl", """
@no_abort
pub fn u32 shl_fn(u32 a, u32 s) {
    return a << s;
}
""", needle="replayed counterexample: shl_fn(")
    assert "shifts out of range" in err_shl, f"Expected 'shifts out of range' in:\n{err_shl}"

    err_inc = expect_fail(td, "ce_wrong_inc", """
pub fn u32 wrong_inc(u32 a)
    requires a < 100
    ensures return == a + 1
{
    return a;
}
""", needle="replayed counterexample: wrong_inc(")
    assert "->" in err_inc, f"Expected '->' in:\n{err_inc}"


def test_feature_c_vacuous_ensures_warning(td: pathlib.Path):
    print("  [C] Vacuous ensures warning...")
    w1 = expect_ok(td, "w_legacy_mut", """
@requires(x < 5)
@ensures(x < 5)
pub fn void legacy_mut(mut u32 x) {
    x = 100;
}
""")
    assert "does not constrain the return value" in w1, f"Missing warning in:\n{w1}"

    w2 = expect_ok(td, "w_old_mut", """
pub fn void old_mut(mut u32 x)
    requires x < 5
    ensures old(x) < 5
{
    x = 100;
}
""")
    assert "does not constrain the return value" in w2, f"Missing warning in:\n{w2}"

    w3 = expect_ok(td, "w_true", """
pub fn u32 ens_true(u32 x)
    ensures true
{
    return x;
}
""")
    assert "does not constrain the return value" in w3, f"Missing warning in:\n{w3}"

    w4 = expect_ok(td, "w_param_ret", """
pub fn u32 param_named_ret(u32 ret)
    requires ret < 5
    ensures ret < 5
{
    return 99;
}
""")
    assert "does not constrain the return value" in w4, f"Missing warning in:\n{w4}"

    # Positive controls: must NOT warn
    expect_ok(td, "nw_return", """
pub fn u32 ok_ret(u32 x)
    ensures return == x
{
    return x;
}
""", no_warn=True)

    expect_ok(td, "nw_mut_v2", """
pub fn void ok_mut(mut u32 x)
    ensures x == 1
{
    x = 1;
}
""", no_warn=True)

    expect_ok(td, "nw_lemma", """
@lemma
pub fn void comm_lemma(u32 a, u32 b)
    ensures a + b == b + a
{
}
""", no_warn=True)

    # Mut-parameter postcondition counterexample must report the exit value post(x).
    ce_mut = expect_fail(td, "ce_mut_post", """
@no_abort
pub fn void bump(mut i32 x) ensures x < 5 {
    x = 100;
}
""", needle="post(x) = 100")
    assert "post(x) = 100" in ce_mut, ce_mut


def main():
    with tempfile.TemporaryDirectory(prefix="wky_qdiag_") as tmp:
        td = pathlib.Path(tmp)
        test_feature_a_quantifiers(td)
        test_feature_b_counterexample_replay(td)
        test_feature_c_vacuous_ensures_warning(td)
        expect_ok(td, "slice_contents_and_length", """
@no_abort pub fn i32 read_zero([]i32 a, i64 i)
    requires i >= 0 && i < a.len && forall(j in 0..a.len) a[j] == 0
    ensures return == 0
{ return a[i]; }
@no_abort pub fn bool at_end([]i32 a, u64 i)
    ensures return == (i >= a.len)
{ return i >= a.len; }
""")
        expect_fail(td, "negative_slice_index", """
@no_abort pub fn i32 read_at([]i32 a, i64 i)
    requires i < a.len
{ return a[i]; }
""", "slice index may be out of bounds")
        expect_fail(td, "inclusive_slice_range", """
pub fn i32 read_zero([]i32 a)
    requires forall(i in 0..=a.len) a[i] == 0
{ return 0; }
""", "slice index in specification may be out of bounds")
        expect_fail(td, "existential_slice_index", """
pub fn i32 read_zero([]i32 a)
    ensures exists(i in a.len..=a.len) a[i] == 0
{ return 0; }
""", "slice indexing in quantified expressions requires a forall body")
        expect_fail(td, "float_contract_literal", """
pub fn f64 f(f64 x) requires x > 0.5 { return x; }
""", "floating-point literals are not supported")
        expect_fail(td, "contract_method", """
struct Item { i32 value; }
pub fn i32 f(Item item) requires item.ready() { return item.value; }
""", "method calls are not supported")
    print("quantifiers_and_diag: ALL PASSED")


if __name__ == "__main__":
    main()
