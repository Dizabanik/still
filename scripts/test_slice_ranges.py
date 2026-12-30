#!/usr/bin/env python3
"""Exercise range checks, borrow lifetimes, and slice operations."""

from pathlib import Path
import sys
import tempfile

from test_support import invoke


def main():
    still = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory(prefix="whisky-slice-ranges-") as directory:
        work = Path(directory)

        def compile_case(name, source, *flags):
            path = work / f"{name}.wky"
            path.write_text(source)
            return invoke([str(still), *flags, str(path)], work)

        def reject(name, source, message, *flags):
            result = compile_case(name, source, "--check", *flags)
            assert result.returncode == 1 and message in result.stderr, (name, result)

        def run_case(name, source, diagnostic=None):
            binary = work / name
            for optimization in ("-O0", "-O2"):
                compiled = compile_case(name, source, optimization, "-o", str(binary))
                assert compiled.returncode == 0, (name, compiled)
                result = invoke([str(binary)], work)
                if diagnostic:
                    assert result.returncode != 0 and diagnostic in result.stderr, (name, result)
                else:
                    assert result.returncode == 0, (name, result)

        reject("slice_scalar", "@no_abort pub fn i64 bad([]i32 s) { i64 x = s; return x; }",
               b"cannot implicitly convert view_slice to i64", "--verify-contracts")
        reject("slice_struct", "struct pair { i32 x; i32 y; } fn pair bad([]i32 s) { return s; }",
               b"cannot implicitly convert view_slice to struct")
        reject("array_scalar", "fn i32 bad([2]i32 a) { return a; }", b"fixed array")
        reject("unbounded_copy", "fn [2]i32 bad([]i32 a) { return a; }", b"fixed array")
        reject("short_simd", "fn i32x4 bad([]i32 a) { return a[0..2]; }", b"number of SIMD lanes")
        reject("short_simd_expr", "fn i32x4 bad([]i32 a) { return a[0..1 + 1]; }",
               b"number of SIMD lanes")
        reject("short_simd_store", "fn void bad(mut []i32 a, i32x4 v) { a[0..2] = v; }",
               b"number of SIMD lanes")
        reject("static_oob", "fn []i32 bad([]i32 a) from(a) { return a[1..=0]; }",
               b"constant slice range is out of bounds")
        reject("slice_arithmetic", "fn i32 bad([]i32 a) { return a + a; }", b"operator is not defined")
        reject("slice_print", 'fn void bad([]i32 a) { println("{a}"); }', b"no built-in print format")
        reject("secret_equality", "@secret fn bool eq([]i32 a, []i32 b) { return a == b; }",
               b"data-dependent comparison is forbidden for secret slices; use ct_eq")
        reject("unknown_method", "fn i32 bad([]i32 a) { return a.unknown(); }", b"slice method")
        reject("utf8_static", 'fn str bad() { return "héllo"[0..2]; }', b"UTF-8 character")
        reject("utf8_from_end", 'fn u8 bad() { return "héllo"[^4]; }', b"UTF-8 character")
        reject("read_only", "fn void bad([]i32 a) { mut []i32 w = mut a[0..2]; w[0] = 3; }", b"immutable")
        reject("mutable_overlap", """
fn i32 bad(mut []i32 s) {
    mut []i32 a = mut s[0..3]; mut []i32 b = mut s[2..4];
    return a[0] + b[0];
}
""", b"exclusive")
        reject("stride_ffi_type", """
fn i64 take_slice([]i32 s) { return s.len; }
fn i64 bad([]i32 s) { return take_slice(s[.. step -1]); }
""", b"cannot implicitly convert stride to view_slice")
        reject("stride_simd", """
fn i32x4 bad(stride<i32> s) { return s[..]; }
""", b"SIMD memory operations require contiguous")
        reject("zero_step", "fn stride<i32> bad([]i32 s) from(s) { return s[.. step 0]; }", b"step cannot be zero")
        reject("nonexhaustive", "fn i32 bad([]i32 s) { return match s { [value] => value }; }", b"non-exhaustive")
        reject("allocating_spread", "@noalloc fn vec<i32> bad([]i32 s) { vec<i32> v = {...s}; return move(v); }",
               b"noalloc")
        reject("invalidated_view", """
fn i32 bad(mut vec<i32> v) {
    []i32 view = v[..]; v.drain(0..1); return view[0];
}
""", b"read-only")
        reject("pure_slice_edit", """
pure fn void bad(mut []i32 s) {
    mut []i32 view = mut s[1..];
    view.fill(7);
}
""", b"externally visible write")
        reject("pure_stride_edit", """
pure fn void bad(mut []i32 s) {
    mut stride<i32> view = mut s[.. step 2];
    view[0] = 7;
}
""", b"externally visible write")
        reject("pure_vec_edit", "pure fn void bad(mut vec<i32> v) { v.drain(0..1); }",
               b"externally visible write")
        reject("slice_rollback", """
@boundary @strong_fault_rollback
pub fn i32 fail(mut []i32 s) { s.fill(7); return err(1); }
""", b"@strong_fault_rollback violated", "--verify-contracts", "--no-vc-cache")
        for edit in ("for (i in 0..2) { a.fill(9); }",
                     "{ mut []i32 s = mut a[..]; s[0] = 9; }",
                     "{ mut stride<i32> s = mut a[.. step 2]; s[0] = 9; }"):
            reject("stale_slice_contents", f"""
@no_abort pub fn i32 wrong() ensures return == 0 {{
    [2]i32 a = {{0, 0}};
    {edit}
    return a[0];
}}
""", b"postcondition", "--verify-contracts", "--no-vc-cache")

        checked = compile_case("proof", """
@no_abort pub fn i32 guarded([]i32 s) {
    if (s.len < 2) { return 0; }
    return s[1..][0];
}
@no_abort pub fn []i32 tail([]i32 s) from(s)
    requires s.len > 0
    ensures return.len == s.len - 1
{ return s[1..]; }
@no_abort pub fn []i32 portion([]i32 s, i64 i) from(s)
    requires i >= 0 && s.len >= 2 && i <= s.len - 2
    ensures return.len == 2
{ return s[i..+2]; }
@no_abort pub fn i32 last([]i32 s) requires s.len > 0 { return s[^1]; }
@no_abort pub fn i64 partition(mut []i32 s) requires s.len >= 2 {
    auto(left, right) = mut s.split_at(1);
    left[0] = 2;
    return right.len;
}
@no_abort pub fn i64 text_len(str s) { return s[..].len; }
@no_abort pub fn i64 clamped_len([]i32 s)
    ensures return == s.len
{ return s.clamp(-2..).len; }
@no_abort pub fn i64 stepped_len([]i32 s) requires s.len == 4
    ensures return == 2
{ return s[.. step -2].len; }
@no_abort pub fn option<[]i32> checked_slice([]i32 s, i64 i) from(s) {
    return s.get(i..+2);
}
@no_abort pub fn i32 checked_first([]i32 s, i64 i) {
    option<[]i32> part = s.get(i..+2);
    return match part { none => 0, some(view) => view[0] };
}
@no_abort pub fn i64 checked_present([]i32 s)
    requires s.len >= 2
    ensures return == 2
{ return match s.get(0..+2) { none => 0, some(view) => view.len }; }
@no_abort pub fn i64 match_len([]i32 s) {
    return match s { [] => 0, [x] => (i64)x, [_, ...rest, _] => rest.len };
}
@no_abort pub fn i32 at_zero([]i32 a, i64 i)
    requires i >= 0 && i < a.len
    requires forall(j in 0..a.len) a[j] == 0
    ensures return == 0
{ return a[i]; }
""", "--verify-contracts", "--no-vc-cache", "--check")
        assert checked.returncode == 0, checked

        run_case("ranges", """
fn void put(mut []i32 s) { s[0] = 9; }
fn i32 bounded_load([]i32 s, i64 n) {
    i32x4 pack = s[0..n];
    return pack[0] + pack[3];
}
@noalloc fn void edit(mut []i32 s) {
    s[0..3] = s[1..4];
    auto(left, right) = mut s.split_at(2);
    put(mut left[0..1]);
    right[..].fill(42);
}
pub fn i32 main() {
    [4]i32 a = {1, 2, 3, 4};
    if (bounded_load(a, 4) != 5) { return 1; }
    edit(mut a);
    [2]i32 b = a[1..+2];
    if (b[0] != 3 || b[^1] != 42) { return 2; }
    mut []i32 lo = mut a[0..2];
    mut []i32 hi = mut a[^2..];
    lo[0] = 7; hi[0] = 8;
    if (lo[0] + hi[0] != 15) { return 3; }
    range pick = 1..3;
    if (a[pick].len != 2 || a.clamp(-2..100).len != 4) { return 4; }
    if (match a.get(7) { none => false, some(_) => true }) { return 5; }
    u64 largest = 18446744073709551615;
    if (match a.get(largest) { none => false, some(_) => true }) { return 9; }
    if (a.clamp(largest..).len != 0) { return 10; }
    if (match "héllo".get(^4) { none => false, some(_) => true }) { return 11; }
    if (match a.get(pick) { none => true, some(s) => s[0] != 3 }) { return 6; }
    return match a.get(^1) { none => 7, some(x) => *x == 42 ? 0 : 8 };
}
""")
        run_case("adapters", """
pub fn i32 main() {
    [4]i32 a = {1, 2, 3, 4};
    i64 total = 0;
    for ((i, x) in enumerate(a)) { total += i + x; }
    for ((x, y) in zip(a, a)) { total += x + y; }
    for ((x, y) in zip_shortest(a, a[1..3])) { total += x * y; }
    for (chunk in a.chunks(3)) { total += chunk.sum(); }
    for (pair in a.windows(2)) { total += pair.sum(); }
    for (i in 0..10 step 2) { total += i; }
    for (i in 1..4 step -1) { total += i; }
    for (mut x in mut a) { x += 1; }
    stride<i32> reversed = a[.. step -1];
    if (reversed.len != 4 || reversed[1] != 4) { return 1; }
    if (match a.get(.. step 2) { none => true, some(s) => s.len != 2 || s[1] != 4 }) { return 3; }
    if (match a.get(.. step 0) { none => false, some(_) => true }) { return 4; }
    mut stride<i32> every = mut a[.. step 2];
    every[1] = 7;
    return total == 95 && a[2] == 7 ? 0 : 2;
}
""")
        run_case("collections", """
@noalloc fn bool compare([]i32 a, []i32 b) { return a < b && a.ct_eq(a); }
pure fn i32 sort_local() { [2]i32 a = {2, 1}; a.sort(); return a[0]; }
pub fn i32 main() {
    if (sort_local() != 1) { return 8; }
    [4]i32 a = {1, 4, 2, 3};
    a.sort();
    [4]i32 b = {...a[0..+2], ...a[^2..]};
    [16]u8 zeros = {0; 16};
    if (b != a || zeros[15] != 0 || !compare(a, a[1..])) { return 1; }
    vec<i32> v = {...a, ...b[0..+2]};
    v.drain(1..3); v.insert(1, 9); v.splice(0..+2, a[^3..]); v.extend(a[..^2]);
    if (v.len != 8 || v[0] != 2 || !(3 in a[..]) || !("llo" in "héllo")) { return 2; }
    if (a[..].count(1) != 1 || "aaa".count("aa") != 1) { return 3; }
    if (match a[..].find(3) { some(i) => i != 2, none => true }) { return 4; }
    return match a[..] { [] => 5, [x] => 6, [first, ...middle, last] => first + middle.sum() + last == 10 ? 0 : 7 };
}
""")
        run_case("simd_runtime", """
fn i32 widths([]i32 data, i64 end) { i32x4 v = data[0..end]; return v[0]; }
pub fn i32 main() { [4]i32 a = {}; return widths(a, 3); }
""", b"wrong SIMD length")
        run_case("utf8_runtime", """
fn i64 split_char(str s, i64 i) { return s[..i].len; }
pub fn i32 main() { return (i32)split_char("héllo", 2); }
""", b"UTF-8 character boundaries")
        run_case("zip_length", """
fn i32 count([]i32 a, []i32 b) {
    i32 n = 0; for ((x, y) in zip(a, b)) { n += x + y; } return n;
}
pub fn i32 main() { [2]i32 a = {}; return count(a, a[1..]); }
""", b"zip requires equal lengths")
        run_case("step_runtime", """
fn i32 count([]i32 a, i64 k) { stride<i32> view = a[.. step k]; return (i32)view.len; }
pub fn i32 main() { [2]i32 a = {}; return count(a, 0); }
""", b"zero step")

        # --- Expanded fallible API, non-destructured split_at, windows, and borrow rejections ---
        reject("noalloc_try_splice", """
@noalloc fn i64 bad(mut vec<i32> v, []i32 s) {
    return match v.try_splice(0..0, s) { none => 0, some(n) => n };
}
""", b"noalloc")
        reject("noalloc_try_insert", """
@noalloc fn i64 bad(mut vec<i32> v) {
    return match v.try_insert(0, 1) { none => 0, some(n) => n };
}
""", b"noalloc")
        reject("noalloc_try_extend", """
@noalloc fn i64 bad(mut vec<i32> v, []i32 s) {
    return match v.try_extend(s) { none => 0, some(n) => n };
}
""", b"noalloc")
        reject("self_extend_origin", """
fn void bad(mut vec<i32> v) { v.extend(v); }
""", b"borrows from its destination")
        reject("mutate_under_split_tuple", """
fn i64 bad(mut []i32 s) {
    auto parts = s.split_at(1);
    s[0] = 9;
    return parts.0.len + parts.1.len;
}
""", b"cannot mutate")
        reject("mutate_under_try_split", """
fn i64 bad(mut []i32 s) {
    auto opt = s.try_split_at(1);
    s[0] = 9;
    return match opt { none => 0, some(p) => p.0.len };
}
""", b"cannot mutate")
        reject("mutate_under_try_zip", """
fn i64 bad(mut []i32 a, []i32 b) {
    auto opt = try_zip(a, b);
    a[0] = 9;
    return match opt { none => 0, some(p) => p.0.len };
}
""", b"cannot mutate")
        reject("slice_rb_unrestored_elem", """
@boundary @strong_fault_rollback
pub fn i32 fail(mut []i32 s) requires s.len > 0 { s[0] = 7; return err(1); }
""", b"@strong_fault_rollback", "--verify-contracts", "--no-vc-cache")
        reject("slice_ret_elem_wrong", """
@no_abort pub fn []i32 bad([]i32 s) from(s)
    requires s.len >= 2 && s[0] == 42
    ensures return[0] == 42
{ return s[1..]; }
""", b"postcondition", "--verify-contracts", "--no-vc-cache")
        reject("slice_mut_subslice_invalidates", """
@no_abort pub fn i32 bad(mut []i32 s)
    requires s.len >= 2 && s[0] == 0
    ensures return == 0
{
    mut []i32 part = mut s[0..2];
    return s[0];
}
""", b"postcondition", "--verify-contracts", "--no-vc-cache")
        reject("vec_unproved_insert", """
@no_abort pub fn void bad() {
    vec<i32> v = {};
    v.insert(0, 7);
}
""", b"vec edit", "--verify-contracts", "--no-vc-cache")
        reject("vec_unproved_drain", """
@no_abort pub fn void bad(mut vec<i32> v) {
    v.drain(0..1);
}
""", b"vec drain", "--verify-contracts", "--no-vc-cache")
        reject("vec_oob_drain", """
@no_abort pub fn void bad() {
    vec<i32> v = {};
    v.drain(0..1);
}
""", b"vec drain", "--verify-contracts", "--no-vc-cache")
        reject("vec_param_unmodeled_extend", """
@no_abort pub fn void bad(mut vec<i32> v, []i32 s) {
    v.extend(s);
}
""", b"vec edit", "--verify-contracts", "--no-vc-cache")

        expanded_proof = compile_case("proof_expanded", """
@noalloc @no_abort pub fn i64 try_drain_noalloc(mut vec<i32> v) {
    return match v.try_drain(0..1) { none => -1, some(n) => n };
}
@fallible_alloc @no_abort pub fn i64 try_vec_ops_ok([]i32 s) {
    vec<i32> v = {};
    i64 n0 = match v.try_extend(s) { none => 0, some(n) => n };
    i64 n1 = match v.try_insert(0, 5) { none => n0, some(n) => n };
    i64 n2 = match v.try_splice(0..1, s) { none => n1, some(n) => n };
    return match v.try_drain(0..1) { none => n2, some(n) => n };
}
@no_abort pub fn i64 vec_reserve_then_edit([]i32 s)
    requires s.len == 2
    ensures return == 3
{
    vec<i32> v = {};
    if (!vec_try_reserve(v, 4)) { return 3; }
    v.extend(s);
    v.insert(0, 9);
    v.drain(0..0);
    return vec_len(v);
}
@no_abort pub fn i64 copy_try(mut []i32 dst, []i32 src) {
    return match dst.try_copy_from(src) { none => -1, some(n) => n };
}
@no_abort pub fn i64 split_tuple_lens([]i32 s)
    requires s.len >= 2
    ensures return == s.len
{
    auto parts = s.split_at(2);
    return parts.0.len + parts.1.len;
}
@no_abort pub fn i64 try_split_lens([]i32 s, i64 m)
    ensures return == 0 || return == s.len
{
    return match s.try_split_at(m) {
        none => 0,
        some(parts) => parts.0.len + parts.1.len
    };
}
@no_abort pub fn []i32 tail_zero([]i32 s) from(s)
    requires s.len >= 3
    requires forall(j in 0..s.len) s[j] == 0
    ensures forall(k in 0..return.len) return[k] == 0
{ return s[3..]; }
@no_abort pub fn []i32 tail_elem([]i32 s) from(s)
    requires s.len >= 2 && s[1] == 42
    ensures return[0] == 42
{ return s[1..]; }
@no_abort pub fn i32 get_sub_elem([]i32 s, i64 i)
    requires forall(j in 0..s.len) s[j] == 0
    ensures return == 0
{
    return match s.get(i..+2) { none => 0, some(v) => v[0] };
}
@boundary @strong_fault_rollback
pub fn i32 slice_rb_restored(mut []i32 s) requires s.len > 0 {
    i32 prev = s[0];
    errdefer { s[0] = prev; }
    s[0] = 7;
    return err(1);
}
@no_abort pub fn i64 try_zip_eq_lens([]i32 a, []i32 b)
    ensures return == -1 || (return == a.len && a.len == b.len)
{
    return match try_zip(a, b) {
        none => -1,
        some(p) => p.0.len == p.1.len ? p.0.len : -2
    };
}
""", "--verify-contracts", "--no-vc-cache", "--check")
        assert expanded_proof.returncode == 0, expanded_proof

        run_case("fallible_slices_and_vecs", """
pub fn i32 main() {
    [4]i32 a = {10, 20, 30, 40};
    u64 max_u = 18446744073709551615;
    // try_split_at: valid, OOB, from-end, u64 max, UTF-8
    if (match a.try_split_at(2) { none => true, some(p) => p.0.len != 2 || p.1[0] != 30 }) { return 1; }
    if (match a.try_split_at(5) { none => false, some(_) => true }) { return 2; }
    if (match a.try_split_at(^1) { none => true, some(p) => p.0.len != 3 || p.1[0] != 40 }) { return 3; }
    if (match a.try_split_at(max_u) { none => false, some(_) => true }) { return 4; }
    if (match "héllo".try_split_at(2) { none => false, some(_) => true }) { return 5; }
    if (match "héllo".try_split_at(3) { none => true, some(p) => p.0.len != 3 || p.1.len != 3 }) { return 6; }

    // Non-destructured split_at (read-only and mutable)
    auto ro = a.split_at(2);
    if (ro.0[1] != 20 || ro.1[1] != 40) { return 7; }
    [4]i32 mut_arr = {1, 2, 3, 4};
    auto rw = mut mut_arr.split_at(2);
    rw.0[0] = 11;
    rw.1[1] = 44;
    if (mut_arr[0] != 11 || mut_arr[3] != 44) { return 8; }
    match mut mut_arr.try_split_at(3) {
        none => { return 9; }
        some(p) => { p.1[0] = 99; }
    }
    if (mut_arr[3] != 99) { return 10; }

    // try_zip: equal, unequal, stride, direct match
    [4]i32 b = {1, 2, 3, 4};
    i64 sum = 0;
    match try_zip(a, b) {
        none => { return 11; }
        some(p) => { for ((x, y) in p) { sum += x + y; } }
    }
    if (sum != 110) { return 12; }
    if (match try_zip(a, a[1..]) { none => false, some(_) => true }) { return 13; }
    i64 ssum = 0;
    match try_zip(a[.. step 2], b[.. step -2]) {
        none => { return 14; }
        some(p) => { for ((x, y) in p) { ssum += x * y; } }
    }
    if (ssum != 10 * 4 + 30 * 2) { return 15; }

    // try_copy_from: equal (including overlap) and unequal
    [4]i32 dst = {0, 0, 0, 0};
    if (match dst[..].try_copy_from(a[..]) { none => true, some(n) => n != 4 }) { return 16; }
    if (dst[2] != 30) { return 17; }
    if (match dst[0..2].try_copy_from(a[..]) { none => false, some(_) => true }) { return 18; }
    if (dst[0] != 10 || dst[1] != 20) { return 19; }
    if (match dst[0..3].try_copy_from(dst[1..4]) { none => true, some(n) => n != 3 }) { return 20; }
    if (dst[0] != 20 || dst[1] != 30 || dst[2] != 40) { return 21; }

    // try_drain / try_splice / try_insert / try_extend
    vec<i32> v = {...a};
    if (match v.try_drain(5..6) { none => false, some(_) => true }) { return 22; }
    if (match v.try_drain(max_u..+2) { none => false, some(_) => true }) { return 23; }
    if (match v.try_drain(1..=4) { none => false, some(_) => true }) { return 24; }
    if (v.len != 4) { return 25; }
    if (match v.try_drain(1..=2) { none => true, some(n) => n != 2 }) { return 26; }
    if (v[0] != 10 || v[1] != 40) { return 27; }
    if (match v.try_insert(3, 55) { none => false, some(_) => true }) { return 28; }
    if (match v.try_insert(1, 25) { none => true, some(n) => n != 3 }) { return 29; }
    [2]i32 mid = {30, 35};
    if (match v.try_splice(2..+5, mid) { none => false, some(_) => true }) { return 30; }
    if (match v.try_splice(2..+0, mid) { none => true, some(n) => n != 5 }) { return 31; }
    if (match v.try_extend(a[0..2]) { none => true, some(n) => n != 7 }) { return 32; }
    if (v[0] != 10 || v[1] != 25 || v[2] != 30 || v[3] != 35 || v[4] != 40 || v[6] != 20) { return 33; }

    // windows(w) when s.len < w yields 0 iterations (no underflow trap)
    i64 wc = 0;
    for (w in a[0..2].windows(5)) { wc += w.sum(); }
    if (wc != 0) { return 34; }
    for (w in a[0..2].windows(2)) { wc += w.sum(); }
    return wc == 30 ? 0 : 35;
}
""")

        # --- Task 1: Canonical sequence_header loops under @no_abort @total ---
        seq_loops = compile_case("seq_loops_verified", """
@no_abort @total
pub fn i64 try_zip_loop([]i32 a, []i32 b) {
    return match try_zip(a, b) {
        none => 0,
        some(p) => {
            i64 n = 0;
            for ((x, y) in p) { n = n +% (i64)x +% (i64)y; }
            return n;
        }
    };
}
@no_abort @total
pub fn i64 try_zip_loop_expr([]i32 a, []i32 b) {
    auto opt = try_zip(a, b);
    return match opt {
        none => 0,
        some(p) => {
            i64 n = 0;
            for ((x, y) in p) { n = n +% (i64)x +% (i64)y; }
            return n;
        }
    };
}
@no_abort @total
pub fn i64 zip_ok([]i32 a, []i32 b) requires a.len == b.len {
    i64 n = 0;
    for ((x, y) in zip(a, b)) { n = n +% (i64)x +% (i64)y; }
    return n;
}
@no_abort @total
pub fn i64 pair_ok([]i32 a, []i32 b) requires a.len == b.len {
    auto p = (a, b);
    i64 n = 0;
    for ((x, y) in p) { n = n +% (i64)x +% (i64)y; }
    return n;
}
@no_abort @total
pub fn i64 zip_short_loop([]i32 a, []i32 b) {
    i64 n = 0;
    for ((x, y) in zip_shortest(a, b)) { n = n +% (i64)x +% (i64)y; }
    return n;
}
@no_abort @total
pub fn i64 enum_loop([]i32 a) {
    i64 n = 0;
    for ((i, x) in enumerate(a)) { n = n +% i +% (i64)x; }
    return n;
}
@no_abort @total
pub fn i64 win_loop([]i32 a) {
    i64 n = 0;
    for (w in a.windows(2)) { n = n +% (i64)w[0]; }
    return n;
}
@no_abort @total
pub fn i64 chunk_loop([]i32 a) {
    i64 n = 0;
    for (c in a.chunks(2)) { n = n +% c.len; }
    return n;
}
@no_abort @total
pub fn i64 stepped_loop() {
    i64 n = 0;
    for (i in 0..10 step 2) { n = n +% i; }
    return n;
}
""", "--verify-contracts", "--no-vc-cache", "--check")
        assert seq_loops.returncode == 0, seq_loops
        reject("zip_bad_loop", """
@no_abort @total
pub fn i64 zip_bad([]i32 a, []i32 b) {
    i64 n = 0;
    for ((x, y) in zip(a, b)) { n = n +% (i64)x +% (i64)y; }
    return n;
}
""", b"iteration range guard may trap under @no_abort", "--verify-contracts", "--no-vc-cache")
        reject("pair_bad_loop", """
@no_abort @total
pub fn i64 pair_bad([]i32 a, []i32 b) {
    auto p = (a, b);
    i64 n = 0;
    for ((x, y) in p) { n = n +% (i64)x +% (i64)y; }
    return n;
}
""", b"iteration range guard may trap under @no_abort", "--verify-contracts", "--no-vc-cache")

        # --- Task 2: Generalized reusable range values ---
        run_case("generalized_ranges", """
fn range make_tail() { return ^2..; }
fn range take_range(range r) { return r; }
pub fn i32 main() {
    [6]i32 a = {10, 20, 30, 40, 50, 60};
    range r_tail = make_tail();
    range r_mid = 1..^1;
    range r_cnt = 2..+3;
    range r_inc = 1..=3;
    range r_pre = ..3;
    range r_all = ..;
    range r_step = 0..6 step 2;
    range r_rev = .. step -1;
    u64 small_u = 3;
    u64 big_u = 18446744073709551615;
    range r_usmall = 0..small_u;
    range r_ubig = 0..big_u;

    auto s_tail = a[take_range(r_tail)];
    if (s_tail.len != 2 || s_tail[0] != 50 || s_tail[1] != 60) { return 1; }
    auto s_mid = a[r_mid];
    if (s_mid.len != 4 || s_mid[0] != 20 || s_mid[3] != 50) { return 2; }
    auto s_cnt = a[r_cnt];
    if (s_cnt.len != 3 || s_cnt[0] != 30 || s_cnt[2] != 50) { return 3; }
    auto s_inc = a[r_inc];
    if (s_inc.len != 3 || s_inc[0] != 20 || s_inc[2] != 40) { return 4; }
    auto s_pre = a[r_pre];
    if (s_pre.len != 3 || s_pre[2] != 30) { return 5; }
    auto s_all = a[r_all];
    if (s_all.len != 6 || s_all[5] != 60) { return 6; }

    // Mut slicing via reusable range
    mut []i32 m_mid = mut a[r_tail];
    m_mid[0] = 55;
    if (a[4] != 55) { return 7; }

    // Clamping and get with generalized ranges + u64 bounds
    auto c_big = a.clamp(r_ubig);
    if (c_big.len != 6) { return 8; }
    if (match a.get(r_ubig) { none => false, some(_) => true }) { return 9; }
    if (match a.get(r_usmall) { none => true, some(v) => v.len != 3 }) { return 10; }
    if (match a.get(r_step) { none => false, some(_) => true }) { return 11; }
    if (match a.get(r_mid) { none => true, some(v) => v.len != 4 }) { return 12; }

    // Override step on reusable range for stride slicing
    auto st = a[r_mid step 2];
    if (st.len != 2 || st[0] != 20 || st[1] != 40) { return 13; }
    auto st_rev = a[r_all step -2];
    if (st_rev.len != 3 || st_rev[0] != 60 || st_rev[2] != 20) { return 14; }

    // Integer iteration with reusable ranges
    i64 sum = 0;
    for (i in r_step) { sum += i; }
    if (sum != 6) { return 15; }
    i64 rsum = 0;
    for (i in r_pre step -1) { rsum = rsum * 10 + i; }
    if (rsum != 210) { return 16; }
    i64 usum = 0;
    for (i in r_usmall) { usum += i; }
    if (usum != 3) { return 17; }
    i64 inc_sum = 0;
    for (i in r_inc) { inc_sum += i; }
    if (inc_sum != 6) { return 18; }
    i64 cnt_sum = 0;
    for (i in r_cnt) { cnt_sum += i; }
    if (cnt_sum != 9) { return 19; }
    i64 ov_sum = 0;
    range r_fin_rev = 1..4 step -1;
    for (i in r_fin_rev step 1) { ov_sum += i; }
    if (ov_sum != 6) { return 20; }

    // vec edits with reusable ranges (including step == 1 and strided drain)
    range r_one = 1..4 step 1;
    auto s_one = a[r_one];
    if (s_one.len != 3 || s_one[0] != 20 || s_one[2] != 40) { return 21; }
    if (match a.get(r_one) { none => true, some(v1) => v1.len != 3 }) { return 21; }
    if (a.clamp(r_one).len != 3) { return 21; }
    vec<i32> v = {...a};
    if (match v.try_splice(r_step, a[0..1]) { none => false, some(_) => true }) { return 21; }
    if (match v.try_drain(r_step) { none => true, some(n) => n != 3 }) { return 21; }
    if (v.len != 3 || v[0] != 20 || v[1] != 40 || v[2] != 60) { return 21; }
    v = {...a};
    if (match v.try_drain(r_tail) { none => true, some(n) => n != 4 }) { return 22; }
    [2]i32 rep = {77, 88};
    if (match v.try_splice(r_inc, rep) { none => true, some(n) => n != 3 }) { return 23; }
    if (v[0] != 10 || v[1] != 77 || v[2] != 88) { return 24; }
    range r_one_sp = 0..2 step 1;
    v.splice(r_one_sp, rep);
    if (v.len != 3 || v[0] != 77 || v[1] != 88 || v[2] != 88) { return 25; }
    v.splice(r_all, rep);
    if (v.len != 2 || v[0] != 77 || v[1] != 88) { return 25; }
    v.drain(r_all);
    return v.len == 0 ? 0 : 26;
}
""")
        # Runtime traps on invalid reusable range uses
        run_case("dyn_range_slice_step_trap", """
pub fn i32 main() {
    [4]i32 a = {1, 2, 3, 4};
    range r = 0..4 step 2;
    auto s = a[r];
    return (i32)s.len;
}
""", b"contiguous slice range requires step == 1")
        run_case("dyn_range_clamp_step_trap", """
pub fn i32 main() {
    [4]i32 a = {1, 2, 3, 4};
    range r = 0..4 step 2;
    auto s = a.clamp(r);
    return (i32)s.len;
}
""", b"contiguous slice range requires step == 1")
        run_case("dyn_range_drain_zero_step_trap", """
pub fn i32 main() {
    vec<i32> v = {1, 2, 3, 4};
    range r = 0..2 step 0;
    v.drain(r);
    return 0;
}
""", b"vec edit range out of bounds")
        run_case("dyn_range_splice_step_trap", """
pub fn i32 main() {
    vec<i32> v = {1, 2, 3, 4};
    [1]i32 rep = {9};
    range r = 0..4 step 2;
    v.splice(r, rep);
    return 0;
}
""", b"vec edit range out of bounds")
        run_case("dyn_range_iter_from_end_trap", """
pub fn i32 main() {
    range r = ^2..4;
    i64 n = 0;
    for (i in r) { n += i; }
    return (i32)n;
}
""", b"from-end range bounds require a slice or array")
        reject("static_iter_from_end_reject", """
pub fn i32 main() {
    i64 n = 0;
    for (i in ^2..4) { n += i; }
    return (i32)n;
}
""", b"from-end range bounds require a slice or array")
        run_case("dyn_range_iter_open_overflow_trap", """
pub fn i32 main() {
    range r = 9223372036854775806..;
    i64 n = 0;
    for (i in r) { n = i; }
    return (i32)n;
}
""", b"overflow")
        run_case("dyn_range_iter_u64_trap", """
pub fn i32 main() {
    u64 big = 18446744073709551615;
    range r = 0..big;
    i64 n = 0;
    for (i in r) { n += i; }
    return (i32)n;
}
""", b"unsigned range bound exceeds i64 range")
        run_case("dyn_range_iter_u64_neg_trap", """
pub fn i32 main() {
    i64 neg = -1;
    range r = neg..4;
    u64 n = 0;
    for (u64 i in r) { n = i; }
    return (i32)n;
}
""", b"negative range bound for u64 iteration")
        run_case("open_and_u64_ranges_and_strided_drain", """
i64 g_sd = 0;
unique struct SD { i32 id; }
impl SD { @destroy fn void drop_sd(self*) { g_sd = g_sd + 1; } }
fn SD mk_sd(i32 id) { return SD { id: id }; }
pub fn i32 main() {
    // Open-ended literal and reusable range loops
    i64 s1 = 0;
    for (i in 1..) { s1 += i; if (i == 4) { break; } }
    if (s1 != 10) { return 1; }
    i64 s2 = 0;
    range r_open = 2.. step 3;
    for (i in r_open) { s2 += i; if (i == 8) { break; } }
    if (s2 != 2 + 5 + 8) { return 2; }
    i64 s3 = 0;
    range r_down = 5.. step -2;
    for (i in r_down) { s3 = s3 * 10 + i; if (i == 1) { break; } }
    if (s3 != 531) { return 3; }
    i64 s4 = 0;
    for (i in 9223372036854775806..) { s4 = i; if (i == 9223372036854775807) { break; } }
    if (s4 != 9223372036854775807) { return 4; }

    // Full u64 iteration above i64::MAX (bounded inclusive, dynamic, open-ended, negative step)
    u64 umax = 18446744073709551615;
    u64 cnt = 0;
    u64 last = 0;
    for (u64 i in (umax - 2)..=umax) { cnt += 1; last = i; }
    if (cnt != 3 || last != umax) { return 5; }
    cnt = 0;
    range r_hi = (umax - 2)..umax;
    for (u64 i in r_hi) { cnt += 1; last = i; }
    if (cnt != 2 || last != umax - 1) { return 6; }
    cnt = 0;
    range r_hi_open = (umax - 2)..;
    for (u64 i in r_hi_open) { cnt += 1; last = i; if (i == umax) { break; } }
    if (cnt != 3 || last != umax) { return 7; }
    u64 first = 0;
    cnt = 0;
    for (u64 i in (umax - 2)..=umax step -1) { if (cnt == 0) { first = i; } cnt += 1; last = i; }
    if (cnt != 3 || first != umax || last != umax - 2) { return 8; }

    // Strided drain: positive, negative, subrange, empty, INT64_MIN, zero-step none
    vec<i32> dv = {10, 20, 30, 40, 50, 60};
    range r_neg_sub = 1..5 step -2;
    dv.drain(r_neg_sub);
    if (dv.len != 4 || dv[0] != 10 || dv[1] != 20 || dv[2] != 40 || dv[3] != 60) { return 9; }
    range r_empty = 2..2 step -2;
    dv.drain(r_empty);
    if (dv.len != 4) { return 10; }
    range r_zero = 0..2 step 0;
    if (match dv.try_drain(r_zero) { none => false, some(_) => true }) { return 11; }
    if (dv.len != 4) { return 12; }
    range r_min = 0..4 step (-9223372036854775807 - 1);
    dv.drain(r_min);
    if (dv.len != 3 || dv[0] != 10 || dv[1] != 20 || dv[2] != 40) { return 13; }

    // Strided drain on non-Copy Tracked with exact drop counts
    g_sd = 0;
    {
        vec<SD> tv = {};
        tv.insert(0, mk_sd(0));
        tv.insert(1, mk_sd(1));
        tv.insert(2, mk_sd(2));
        tv.insert(3, mk_sd(3));
        tv.insert(4, mk_sd(4));
        tv.insert(5, mk_sd(5));
        range r_ev = 0..6 step 2;
        if (match tv.try_drain(r_ev) { none => true, some(n) => n != 3 }) { return 14; }
        if (g_sd != 3 || tv.len != 3 || tv[0].id != 1 || tv[1].id != 3 || tv[2].id != 5) { return 15; }
    }
    if (g_sd != 6) { return 16; }

    // Strided drain on nested vec<vec<i32>>
    vec<vec<i32>> nv = {};
    nv.insert(0, {1});
    nv.insert(1, {2});
    nv.insert(2, {3});
    nv.insert(3, {4});
    range r_n = 0..4 step -2;
    nv.drain(r_n);
    return nv.len == 2 && nv[0][0] == 1 && nv[1][0] == 3 ? 0 : 17;
}
""")
        reject("open_iter_total_reject", """
@total pub fn i64 bad() {
    i64 n = 0;
    for (i in 1..) { n = i; if (i == 5) { break; } }
    return n;
}
""", b"loop", "--verify-contracts", "--no-vc-cache")
        strided_drain_ok = compile_case("strided_drain_no_abort_ok", """
@no_abort pub fn i64 sd_ok(mut vec<i32> v)
    requires v.len == 6
    ensures v.len == 3
{
    range r = 0..6 step 2;
    v.drain(r);
    return v.len;
}
""", "--verify-contracts", "--no-vc-cache", "--check")
        assert strided_drain_ok.returncode == 0, strided_drain_ok
        dyn_range_ok = compile_case("dyn_range_no_abort_ok", """
@no_abort pub fn []i32 last_two([]i32 s) from(s)
    requires s.len >= 2
    ensures return.len == 2
{
    range r = ^2..;
    return s[r];
}
""", "--verify-contracts", "--no-vc-cache", "--check")
        assert dyn_range_ok.returncode == 0, dyn_range_ok
        reject("dyn_range_no_abort_bad", """
@no_abort pub fn []i32 last_two([]i32 s) from(s)
    ensures return.len == 2
{
    range r = ^2..;
    return s[r];
}
""", b"subslice operation may trap under @no_abort", "--verify-contracts", "--no-vc-cache")

        # --- Task 3A: Read-only borrow origins in bulk copy, fill, and vec edits ---
        run_case("borrow_origin_bulk_ops", """
fn void copy_views(mut [][]u8 dst, [][]u8 src) holds(dst <- src) {
    dst[0..2] = src[0..2];
}
fn void fill_view(mut [][]u8 dst, []u8 val) holds(dst <- val) {
    dst[..].fill(val);
}
fn void extend_from_local_holder(mut vec<[]u8> out, []u8 p) holds(out <- p) {
    [2][]u8 tmp = {p, p};
    out.extend(tmp[0..2]);
}
pub fn i32 main() {
    [3]u8 a = {1, 2, 3};
    [3]u8 b = {4, 5, 6};
    [2][]u8 src = {a[..], b[..]};
    [2][]u8 dst = {a[..], a[..]};
    copy_views(mut dst, src);
    if (dst[0][0] != 1 || dst[1][0] != 4) { return 1; }
    if (match dst.try_copy_from(src) { none => true, some(n) => n != 2 }) { return 2; }
    fill_view(mut dst, b[..]);
    if (dst[0][0] != 4 || dst[1][2] != 6) { return 3; }

    vec<[]u8> v = {};
    v.insert(0, a[..]);
    v.extend(src[..]);
    v.splice(1..2, dst[0..1]);
    extend_from_local_holder(mut v, b[..]);
    if (v.len != 5) { return 4; }
    if (v[0][0] != 1 || v[1][0] != 4 || v[2][0] != 4 || v[3][0] != 4 || v[4][2] != 6) { return 5; }
    return 0;
}
""")
        reject("escape_extend_local", """
fn void bad(mut vec<[]u8> out) {
    [2]u8 local = {1, 2};
    [2][]u8 tmp = {local[..], local[..]};
    out.extend(tmp[0..2]);
}
""", b"local")
        reject("escape_extend_missing_holds", """
fn void bad(mut vec<[]u8> out, [][]u8 src) {
    out.extend(src);
}
""", b"holds")
        reject("escape_fill_local", """
fn void bad(mut [][]u8 dst) {
    [2]u8 local = {1, 2};
    dst[..].fill(local[..]);
}
""", b"local")
        reject("escape_copy_local", """
fn void bad(mut [][]u8 dst) {
    [2]u8 local = {1, 2};
    [1][]u8 src = {local[..]};
    dst[0..1] = src[0..1];
}
""", b"local")
        reject("mut_view_vec_edit", """
struct MutHolder { mut []u8 s; }
fn void bad(mut vec<MutHolder> v, mut vec<MutHolder> src) {
    v.extend(src);
}
""", b"mutable borrows")
        reject("mut_stride_slice_copy", """
struct StrideHolder { mut stride<u8> s; }
fn void bad(mut []StrideHolder dst, []StrideHolder src) {
    dst[0..1] = src[0..1];
}
""", b"mutable borrows")
        reject("mut_view_slice_fill", """
struct MutHolder { mut []u8 s; }
fn void bad(mut []MutHolder dst, MutHolder val) {
    dst[..].fill(val);
}
""", b"mutable borrows")
        reject("self_extend_subslice", """
fn void bad(mut vec<[]u8> v) {
    v.extend(v[0..1]);
}
""", b"borrows from its destination")

        # --- Task 3B: Non-Copy owned elements in bulk copy and vec edits ---
        run_case("non_copy_owned_vec_edits", """
i64 g_drops = 0;
unique struct Tracked { i32 id; }
impl Tracked {
    @destroy fn void drop_tracked(self*) {
        g_drops = g_drops + 1;
    }
}
fn Tracked mk(i32 id) { return Tracked { id: id }; }
pub fn i32 main() {
    g_drops = 0;
    {
        vec<Tracked> v = {};
        v.insert(0, mk(1));
        v.insert(1, mk(2));
        v.insert(2, mk(3));
        v.insert(3, mk(4));
        // try_insert OOB must drop moved item exactly once and leave v unchanged
        if (match v.try_insert(9, mk(99)) { none => false, some(_) => true }) { return 1; }
        if (g_drops != 1 || v.len != 4) { return 2; }
        // try_drain OOB must drop nothing
        if (match v.try_drain(2..9) { none => false, some(_) => true }) { return 3; }
        if (g_drops != 1 || v.len != 4) { return 4; }
        // drain(1..3) drops 2 items (ids 2, 3)
        v.drain(1..3);
        if (g_drops != 3 || v.len != 2 || v[0].id != 1 || v[1].id != 4) { return 5; }
        // try_extend from vec<Tracked> moves ownership without dropping moved items
        vec<Tracked> extra = {};
        extra.insert(0, mk(5));
        extra.insert(1, mk(6));
        if (match v.try_extend(extra) { none => true, some(n) => n != 4 }) { return 6; }
        if (g_drops != 3 || v.len != 4 || v[2].id != 5 || v[3].id != 6) { return 7; }
        // try_splice OOB drops moved source vec (2 items) and keeps v intact
        vec<Tracked> bad_rep = {};
        bad_rep.insert(0, mk(70));
        bad_rep.insert(1, mk(80));
        if (match v.try_splice(9..10, bad_rep) { none => false, some(_) => true }) { return 8; }
        if (g_drops != 5 || v.len != 4) { return 9; }
        // try_splice(1..3, rep) drops ids 4, 5 (2 items) and moves [2]Tracked in
        [2]Tracked rep = {mk(10), mk(20)};
        if (match v.try_splice(1..3, rep) { none => true, some(n) => n != 4 }) { return 10; }
        if (g_drops != 7 || v[0].id != 1 || v[1].id != 10 || v[2].id != 20 || v[3].id != 6) { return 11; }
        // try_copy_from unequal drops moved source (1 item) and keeps dst intact
        vec<Tracked> wrong_len = {};
        wrong_len.insert(0, mk(55));
        if (match v[0..2].try_copy_from(wrong_len) { none => false, some(_) => true }) { return 12; }
        if (g_drops != 8 || v[0].id != 1 || v[1].id != 10) { return 13; }
        // try_copy_from equal drops overwritten dst[0..2] (2 items) and moves src without double drop
        vec<Tracked> same_len = {};
        same_len.insert(0, mk(100));
        same_len.insert(1, mk(200));
        if (match v[0..2].try_copy_from(same_len) { none => true, some(n) => n != 2 }) { return 14; }
        if (g_drops != 10 || v[0].id != 100 || v[1].id != 200 || v[2].id != 20 || v[3].id != 6) { return 15; }
        // infallible slice copy from [2]Tracked drops overwritten dst[2..4] (2 items)
        [2]Tracked tail = {mk(300), mk(400)};
        v[2..4] = tail;
        if (g_drops != 12 || v[2].id != 300 || v[3].id != 400) { return 16; }
        // try_drain valid drops 1 item
        if (match v.try_drain(0..1) { none => true, some(n) => n != 3 }) { return 17; }
        if (g_drops != 13 || v[0].id != 200) { return 18; }
    }
    // Scope exit drops remaining 3 items -> 16 total allocations, 16 total drops
    if (g_drops != 16) { return 19; }

    // Nested heap-allocated vec<vec<i32>>
    vec<vec<i32>> nested = {};
    nested.insert(0, {1, 2});
    nested.insert(1, {3, 4, 5});
    vec<vec<i32>> more = {};
    more.insert(0, {6, 7});
    nested.splice(0..1, more);
    if (nested.len != 2 || nested[0][1] != 7 || nested[1][2] != 5) { return 20; }
    nested.drain(0..1);
    return nested.len == 1 && nested[0][0] == 3 ? 0 : 21;
}
""")
        reject("non_copy_fill_reject", """
unique struct U { i32 x; }
fn void bad(mut []U dst, U val) { dst[..].fill(val); }
""", b"range fill needs a Copy element type")
        reject("non_copy_slice_src_extend_reject", """
unique struct U { i32 x; }
fn void bad(mut vec<U> dst, []U src) { dst.extend(src); }
""", b"owning arrays or vecs")
        reject("non_copy_slice_src_copy_reject", """
unique struct U { i32 x; }
fn void bad(mut []U dst, []U src) { dst[0..1] = src[0..1]; }
""", b"owning arrays or vecs")
        reject("non_copy_double_move_reject", """
unique struct U { i32 x; }
fn void bad(mut vec<U> a, mut vec<U> b) {
    vec<U> src = {};
    a.extend(src);
    b.extend(src);
}
""", b"moved")
        reject("non_copy_readonly_param_move", """
unique struct U { i32 x; }
fn void bad(mut vec<U> dst, vec<U> src) {
    dst.extend(src);
}
""", b"immutable")
        reject("non_copy_dtor_no_abort", """
i64 g_d = 0;
unique struct T { i32 x; }
impl T { @destroy fn void drop_t(self*) { g_d = g_d + 1; } }
@no_abort pub fn void bad(mut vec<T> v) requires v.len >= 1 {
    v.drain(0..1);
}
""", b"implicit destructor", "--verify-contracts", "--no-vc-cache")
        verified_dtor_ok = compile_case("verified_dtor_no_abort_ok", """
i64 g_ok_d = 0;
unique struct SafeT { i32 x; }
impl SafeT { @destroy @no_abort fn void drop_safe(self*) { g_ok_d = g_ok_d +% 1; } }
@no_abort pub fn i64 ok_drain(mut vec<SafeT> v) requires v.len >= 1 {
    v.drain(0..1);
    return v.len;
}
@no_abort pub fn i64 ok_try_drain(mut vec<SafeT> v) {
    return match v.try_drain(0..1) { none => -1, some(n) => n };
}
@no_abort pub fn i64 ok_try_copy(mut []SafeT dst, take vec<SafeT> src) {
    return match dst.try_copy_from(src) { none => -1, some(n) => n };
}
@no_abort pub fn i32 ok_scope() {
    SafeT s = SafeT { x: 7 };
    return s.x;
}
""", "--verify-contracts", "--no-vc-cache", "--check")
        assert verified_dtor_ok.returncode == 0, verified_dtor_ok
        reject("verified_dtor_trapping_body", """
i64 g_bad_d = 0;
unique struct BadT { i32 x; }
impl BadT { @destroy @no_abort fn void drop_bad(self*) { g_bad_d = g_bad_d + 1; } }
@no_abort pub fn void use_bad(mut vec<BadT> v) requires v.len >= 1 {
    v.drain(0..1);
}
""", b"overflow", "--verify-contracts", "--no-vc-cache")
        reject("verified_dtor_global_havoc", """
i64 g_h = 0;
unique struct SideT { i32 x; }
impl SideT { @destroy @no_abort fn void drop_side(self*) { g_h = g_h +% 1; } }
@no_abort pub fn bool use_side(mut vec<SideT> v)
    requires v.len >= 1
    ensures return == true
{
    g_h = 0;
    v.drain(0..1);
    return g_h == 0;
}
""", b"postcondition", "--verify-contracts", "--no-vc-cache")
        reject("verified_dtor_not_total", """
i64 g_nt = 0;
unique struct NonTot { i32 x; }
impl NonTot { @destroy @no_abort fn void drop_nt(self*) { g_nt = g_nt +% 1; } }
@no_abort @total pub fn void use_nt(mut vec<NonTot> v) requires v.len >= 1 {
    v.drain(0..1);
}
""", b"implicit destructor", "--verify-contracts", "--no-vc-cache")
        owner_no_abort = compile_case("non_copy_owner_no_abort", """
@no_abort pub fn i64 ok(mut vec<owner<i32>> v) {
    return match v.try_drain(0..1) { none => -1, some(n) => n };
}
""", "--verify-contracts", "--no-vc-cache", "--check")
        assert owner_no_abort.returncode == 0, owner_no_abort

        # Regressions: literal step in drain/splice/try_splice, non-sequence indexing,
        # inclusive loops at type maxima, u64 reductions + formatting, empty min/max trap,
        # and full stride<T> methods/errors.
        reject("scalar_index", "pub fn i32 bad() { i32 z = 42; return z[100000000]; }",
               b"cannot index non-sequence value")
        reject("flat_array_2d_index", "pub fn i32 bad() { [4]i32 a = {1,2,3,4}; return a[1][9]; }",
               b"cannot index non-sequence value")
        reject("simd_lane_2d_index", "pub fn i32 bad() { i32x4 v = 1; return v[0][1]; }",
               b"cannot index non-sequence value")
        reject("drain_assign_void", """
import std.vec;
pub fn i64 bad() {
    vec<i32> v = vec_new();
    v.push(1); v.push(2);
    auto d = v.drain(.. step 2);
    return d.len();
}
""", b"cannot call method 'len' on void value")
        reject("splice_literal_step", """
import std.vec;
pub fn void bad() {
    vec<i32> v = vec_new();
    v.push(1); v.push(2); v.push(3);
    [1]i32 r = {99};
    v.splice(.. step 2, r);
}
""", b"splice requires a contiguous range (unit step)")
        reject("stride_unknown_method", """
pub fn void bad() {
    [4]i32 a = {1, 2, 3, 4};
    auto st = a[.. step 2];
    st.bogus();
}
""", b"unknown or incorrectly called slice method 'bogus'")
        run_case("literal_step_max_u64_stride", """
import std.vec;
pub fn i32 main() {
    vec<i32> v = vec_new();
    v.push(10); v.push(20); v.push(30); v.push(40); v.push(50);
    v.drain(.. step 2);
    if (v.len() != 2 || v[0] != 20 || v[1] != 40) { return 1; }
    [1]i32 rep = {99};
    if (match v.try_splice(.. step 2, rep) { none => false, some(_) => true }) { return 2; }
    if (v.len() != 2) { return 3; }

    u8 ulo = 250; u8 uhi = 255; i64 uc = 0;
    for (i in ulo..=uhi) { uc += 1; if (i == 252) { continue; } }
    if (uc != 6) { return 4; }
    i64 ucb = 0;
    for (u8 i in ulo..=uhi) { ucb += 1; }
    if (ucb != 6) { return 5; }
    i8 ilo = 125; i8 ihi = 127; i64 ic = 0;
    for (i in ilo..=ihi) { ic += 1; }
    if (ic != 3) { return 6; }
    u64 umax = 18446744073709551615;
    u64 rlo = umax - 2; i64 rc = 0;
    for (i in rlo..=umax) { rc += 1; }
    if (rc != 3) { return 7; }

    [2]u64 big = {10000000000000000000, 5};
    if (big.sum() != (u64)10000000000000000005) { return 8; }
    if (big.max() != (u64)10000000000000000000) { return 9; }
    if (big.min() != (u64)5) { return 10; }
    println("{big.sum()} {big.max()} {big.min()}");

    [5]i32 a = {10, 2, 30, 4, 50};
    auto st = a[.. step 2];
    if (st.sum() != 90 || st.min() != 10 || st.max() != 50) { return 11; }
    if (match st.find(30) { none => -1, some(k) => k } != 1) { return 12; }
    if (st.count(30) != 1 || !(30 in st) || (2 in st)) { return 13; }
    [3]i32 e = {50, 30, 10};
    [3]i32 ne = {50, 31, 10};
    auto rev = a[.. step -2];
    if (!(rev == e) || (rev != e) || !rev.ct_eq(e) || rev.ct_eq(ne) || !(rev != ne)) { return 14; }
    if (st.dot(e) != 1900) { return 15; }
    mut stride<i32> ms = mut a[.. step 2];
    ms.fill(7);
    if (a.sum() != 27) { return 16; }
    return 0;
}
""")
        for op in ("min", "max"):
            run_case(f"empty_{op}_trap", f"""
pub fn i32 main() {{
    [0]i32 e = {{}};
    []i32 s = e;
    println("{{s.{op}()}}");
    return 0;
}}
""", b"min/max of empty slice")
        print("PASS slice range syntax, checked borrows, adapters and vec edits")


if __name__ == "__main__":
    main()
