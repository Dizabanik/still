#!/usr/bin/env python3
"""Regression tests for value generics, prefix borrows, and checked loop inference."""

import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

from test_support import environment, invoke


def main():
    still = Path(sys.argv[1]).resolve()

    with tempfile.TemporaryDirectory(prefix="whisky-language-proposals-") as directory:
        work = Path(directory)

        def compile_case(name, source, *flags, env=None):
            path = work / f"{name}.wky"
            path.write_text(source)
            return invoke([str(still), *flags, str(path)], work, env=env)

        def reject(name, source, message, *flags):
            run = compile_case(name, source, "--check", *flags)
            assert run.returncode == 1 and message in run.stderr, (name, run)

        positive = """
struct matrix<T, u64 R, u64 C> where R > 0, C > 0 {
    pub [R][C]T elements;
}
impl<T, u64 R, u64 C> matrix<T, R, C> {
    fn u64 area(self) { return R * C; }
}
fn<T, u64 N> T dot([N]T left, [N]T right) where N > 0 {
    T sum = 0;
    for (i in 0..N) { sum += left[i] * right[i]; }
    return sum;
}
fn<u64 R, u64 C> u64 concrete_size()
    where R > 0, C > 0
{
    [R*C]u8 bytes = {};
    [C*R]u8 same = bytes;
    return (u64)same.len;
}
fn<u64 N> u64 choice() {
    comptime if (N == 3) { return 7; } else { return 8; }
}
fn<T, u64 R, u64 C> u64 get_size(matrix<T, R, C> value) {
    return value.area();
}
interface record {
    const u64 SIZE;
    fn void encode(self, mut [record::SIZE]u8 out);
}
struct word { u8 byte; }
impl word : record {
    const u64 SIZE = 1;
    fn void encode(self, mut [word::SIZE]u8 out) { out[0] = self.byte; }
}
@align(A)
struct buffer<T, u64 N, u64 A> where N > 0, is_pow2(A), A >= alignof(T), A <= 4096 {
    [N]T bytes;
}
fn option<u8> fourth([]u8 source) {
    ref<[4]u8> head = try(prefix(source));
    return some(head[3]);
}
pub fn i32 main() {
    [3]i32 values = {1, 2, 3};
    matrix<i32, 2, 3> shape = {};
    f32x4 lanes = (f32)0.0;
    simd<f32, 4> same_lanes = lanes;
    [4]u8 bytes = {1, 2, 3, 42};
    [word::SIZE]u8 encoded = {};
    word example = {9};
    example.encode(mut encoded);
    if (dot(values, values) != 14 || get_size(shape) != 6 || encoded[0] != 9 ||
        concrete_size<2, 3>() != 6 || choice<3>() != 7 || choice<4>() != 8 ||
        alignof(buffer<u64, 4, 32>) != 32 || same_lanes[0] != 0.0) { return 1; }
    if (match fourth(bytes[0..3]) { none => false, some(_) => true }) { return 2; }
    return match fourth(bytes[..]) { none => 3, some(value) => value == 42 ? 0 : 4 };
}
"""
        built = compile_case("positive", positive, "-o", str(work / "positive"))
        assert built.returncode == 0, built
        ran = invoke([str(work / "positive")], work)
        assert ran.returncode == 0, ran

        reject("different_lengths", """
fn<T,u64 N> u64 size([N]T a, [N]T b) { return N; }
pub fn i32 main() { [2]u8 a = {}; [3]u8 b = {}; return (i32)size(a, b); }
""", b"cannot infer consistent type arguments")
        reject("wrong_where", """
fn<u64 N> u64 size([N]u8 a) where N > 0 { return N; }
pub fn i32 main() { [0]u8 a = {}; return (i32)size(a); }
""", b"violates 'where N > 0'")
        reject("contradictory", """
fn<u64 N,u64 M> u64 size() where N == M, M > N { return N; }
""", b"unsatisfiable compile-time value constraints")
        reject("overflow", "fn void sizes([18446744073709551615 + 1]u8 a) {}", b"u64 overflow")
        reject("layout_overflow", "fn void sizes([9223372036854775807]u64 a) {}", b"storage size exceeds")
        reject("recursive_instance", """
fn<u64 N> u64 grow() { return grow<N+1>(); }
pub fn i32 main() { return (i32)grow<1>(); }
""", b"specialization exceeds the compiler limit")
        reject("missing_constant", """
interface record { const u64 SIZE; }
struct word { u8 element; }
impl word : record { }
""", b"must supply one u64 constant 'SIZE'")
        reject("escape", """
fn option<ref<[1]u8>> escape() { [1]u8 local = {1}; return prefix(local[..]); }
""", b"returned view borrows from local")
        reject("unproved_release", "pub fn<u64 N> u64 size() { return N; }",
               b"release requires proof for all instances", "--release")

        proof_source = """
const u64 N = 99;
@verify_generic
pub fn<u64 N> u64 add(u64 value) where N <= 20
    requires value <= 10
    ensures return == N + value
{ return N + value; }
pub fn i32 main() { return add<(3)>(2) == 5 ? 0 : 1; }
"""
        inventory = compile_case("proof", proof_source, "--verify-inventory", "--diag-json", "--check")
        assert inventory.returncode == 0, inventory
        data = json.loads(inventory.stdout)
        assert data["generic_templates"][0]["reason"] == "symbolic_all_instances", data
        reject("bad_proof", proof_source.replace("return N + value;", "return N;"), b"unverified")

        old = work / "old.wky"
        old.write_text("pub fn<u64 N> u64 size([N]u8 a) where N > 0 { return N; }")
        new = "pub fn<u64 N> u64 size([N]u8 a) where N == 4 { return N; }"
        reject("tightening", new, b"drop_instances", "--anchor-base", str(old))
        delta = work / "sizes.wdelta"
        delta.write_text("function: size;\ndrop_instances: |N| N != 4;\n")
        accepted = compile_case("accepted_delta", new, "--check", "--anchor-base", str(old), "--delta-file", str(delta))
        assert accepted.returncode == 0, accepted

        loop = """
@total
pub fn u8 count(u8 n) ensures return == n {
    u8 i = 0;
    while (i < n) { i += 1; }
    return i;
}
"""
        result = compile_case("loop", loop, "--verify-contracts", "--no-vc-cache", "--explain-facts", "--check")
        assert result.returncode == 0 and b"loop candidates" in result.stderr, result
        stride = "@total pub fn u32 stride() ensures return == 16 { u32 i = 0; while (i < 16) { i += 4; } return i; }"
        congruence = compile_case("stride", stride, "--verify-contracts", "--no-vc-cache",
                                  "--explain-facts", "--check")
        assert congruence.returncode == 0 and b"i % 4 == 0" in congruence.stderr, congruence
        reject("early_exit", loop.replace("i += 1;", "if (i == 1) { break; } i += 1;"),
               b"postcondition", "--verify-contracts", "--no-vc-cache")
        search = """
@total
pub fn i64 lower_bound([]i32 items, i32 key)
    ensures return >= 0 && return <= items.len
{
    i64 lo = 0;
    i64 hi = items.len;
    while (lo < hi) {
        i64 mid = lo + (hi - lo) / 2;
        if (items[mid] < key) { lo = mid + 1; }
        else { hi = mid; }
    }
    return lo;
}
"""
        interval = compile_case("interval", search, "--verify-contracts", "--no-vc-cache",
                                "--explain-facts", "--check")
        assert interval.returncode == 0 and b"lo <= hi && hi <= items.len" in interval.stderr, interval
        reject("stuck_search", search.replace("lo = mid + 1", "lo = mid"),
               b"decreases", "--verify-contracts", "--no-vc-cache")
        sorted_items = "forall(i in 0..items.len) forall(j in i..items.len) items[i] <= items[j]"
        partition = search.replace(
            "    ensures return >= 0 && return <= items.len",
            f"""    requires {sorted_items}
    ensures return >= 0 && return <= items.len
    ensures forall(i in 0..return) items[i] < key
    ensures forall(i in return..items.len) items[i] >= key""",
        )
        searched = compile_case("partition", partition, "--verify-contracts", "--no-vc-cache",
                                "--explain-facts", "--check")
        assert searched.returncode == 0 and b"forall(_wky_partition_index" in searched.stderr, searched
        reject("unsorted_search", partition.replace(sorted_items, "forall(i in 0..items.len) items[i] >= 0"),
               b"invariant", "--verify-contracts", "--no-vc-cache")
        fill = """
@total
pub fn void fill(mut [4]u8 bytes) ensures forall(j in 0..4) bytes[j] == 7 {
    u32 i = 0;
    while (i < 4) { bytes[i] = 7; i += 1; }
}
"""
        refined = compile_case("fill", fill, "--verify-contracts", "--no-vc-cache", "--explain-facts", "--check")
        assert refined.returncode == 0 and b"forall(_wky_prefix_index" in refined.stderr, refined
        reject("wrong_fill", fill.replace("bytes[i] = 7", "bytes[i] = 8"),
               b"postcondition", "--verify-contracts", "--no-vc-cache")

        root = Path(__file__).resolve().parent.parent
        native_bins = [str(root / name) for name in (
            "third_party/cvc5-bin/cvc5-macOS-arm64-static/bin", "third_party/ethos-bin",
        )]
        env = environment({"PATH": os.pathsep.join([*native_bins, os.environ.get("PATH", "")])})
        if shutil.which("cvc5", path=env["PATH"]) and shutil.which("ethos", path=env["PATH"]):
            vir = compile_case("vir_loop", loop, "--vir-check", "--vir-math-int", env=env)
            assert vir.returncode == 0 and b"vir: PASS" in vir.stdout, vir

    print("PASS value generics, checked borrows, and loop candidates")


if __name__ == "__main__":
    main()
