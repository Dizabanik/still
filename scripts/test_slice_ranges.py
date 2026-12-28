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
""", b"does not model rollback", "--verify-contracts", "--no-vc-cache")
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
        print("PASS slice range syntax, checked borrows, adapters and vec edits")


if __name__ == "__main__":
    main()
