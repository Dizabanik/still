#!/usr/bin/env python3
"""End-to-end wky_mir -> LLVM 21 IR -> native execution tests (descriptor-free)."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

STILL = Path(sys.argv[1]).resolve()


def compile_and_run(name: str, source: str, opt: str = "-O2", expect_exit: int = 0):
    with tempfile.TemporaryDirectory(prefix="wky-mir-cg-") as tmp:
        src = Path(tmp) / "prog.wky"
        ll = Path(tmp) / "prog.ll"
        exe = Path(tmp) / "prog"
        src.write_text(source)
        r = subprocess.run(
            [str(STILL), "--emit-ir", str(ll), opt, "-o", str(exe), str(src)],
            capture_output=True,
            text=True,
        )
        assert r.returncode == 0, f"{name} build failed:\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
        ir = ll.read_text()
        assert "__wky_mem_" not in ir, f"{name} unexpectedly referenced WkyDescriptor runtime:\n{ir}"
        run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert run.returncode == expect_exit, (
            f"{name} exit={run.returncode} expected={expect_exit}\nIR:\n{ir}"
        )
        return ir


def main():
    compile_and_run(
        "signed_unsigned_comparisons_and_string_switch",
        """
pub fn i32 main() {
    i64 negative = -1;
    u64 largest = 18446744073709551615;
    u64 one = 1;
    if (negative == largest || !(negative < one) || !(largest > negative)) { return 1; }
    if (negative >= one || !(largest != negative)) { return 2; }
    str command = "start";
    switch (command) {
        case "stop": return 3;
        case "start": return 0;
        default: return 4;
    }
}
""",
    )

    # 1. Recursion + arithmetic + loops (fib(10) == 55)
    compile_and_run(
        "fib",
        """
fn fib(i32 n) -> i32 {
    if (n <= 1) { return n; }
    return fib(n - 1) + fib(n - 2);
}
pub fn main() -> i32 {
    return fib(10);
}
""",
        opt="-O2",
        expect_exit=55,
    )

    # 2. vec<i32> push past initial cap (8 -> 16 -> 32) + pop + sum
    # Push 0..19 (sum = 190), pop last (19), remaining sum = 171
    compile_and_run(
        "vec_grow_and_pop",
        """
pub fn main() -> i32 {
    vec<i32> v = vec_new();
    for (i32 i = 0; i < 20; i = i + 1) {
        vec_push(v, i);
    }
    i32 last = vec_pop(v);
    i32 sum = 0;
    for (i32 j = 0; j < 19; j = j + 1) {
        sum = sum + v[j];
    }
    release(v);
    if (last != 19) { return 99; }
    return sum;
}
""",
        opt="-O2",
        expect_exit=171,
    )

    # 3. `mut` params emit `noalias` and `read` params emit `readonly` (not `noalias`)
    with tempfile.TemporaryDirectory(prefix="wky-mir-ir-") as tmp:
        src = Path(tmp) / "attrs.wky"
        ll = Path(tmp) / "attrs.ll"
        obj = Path(tmp) / "attrs.o"
        src.write_text(
            """
pub fn swap_elem(mut i32 a, mut i32 b) -> void {
    i32 tmp = a;
    a = b;
    b = tmp;
}
pub fn read_two(ref<i32> x, ref<i32> y) -> i32 {
    return *x + *y;
}
"""
        )
        r = subprocess.run(
            [str(STILL), "-c", "--emit-ir", str(ll), "--emit-obj", str(obj), "-O0", str(src)],
            capture_output=True,
            text=True,
        )
        assert r.returncode == 0, f"attrs build failed:\n{r.stderr}"
        ir = ll.read_text()
        assert "__wky_mem_" not in ir, ir
        assert obj.exists() and obj.stat().st_size > 0
        swap_line = [ln for ln in ir.splitlines() if "define " in ln and "@swap_elem(" in ln][0]
        assert swap_line.count("noalias") >= 2, f"expected noalias on both mut params: {swap_line}"
        read_line = [ln for ln in ir.splitlines() if "define " in ln and "@read_two(" in ln][0]
        assert read_line.count("readonly") >= 2, f"expected readonly on both read params: {read_line}"
        assert "noalias" not in read_line, f"read params must NOT be marked noalias: {read_line}"

    # 4. In-place swap(mut v[i], mut v[j]) inside `if (i != j)` executes natively!
    compile_and_run(
        "swap_in_place",
        """
fn swap_elem(mut i32 a, mut i32 b) -> void {
    i32 t = a;
    a = b;
    b = t;
}
pub fn main() -> i32 {
    vec<i32> v = vec_new();
    vec_push(v, 10);
    vec_push(v, 42);
    i32 i = 0;
    i32 j = 1;
    if (i != j) {
        swap_elem(v[i], v[j]);
    }
    i32 out = v[0];
    release(v);
    return out;
}
""",
        opt="-O2",
        expect_exit=42,
    )

    # 5. Deterministic owner<i32> calloc + release
    compile_and_run(
        "owner_alloc_free",
        """
pub fn main() -> i32 {
    owner<i32> buf = own(4);
    buf[0] = 7;
    buf[3] = 35;
    i32 res = buf[0] + buf[3];
    release(buf);
    return res;
}
""",
        opt="-O2",
        expect_exit=42,
    )

    # 6. Verification gate blocks codegen on unsafe/invalid MIR
    with tempfile.TemporaryDirectory(prefix="wky-mir-gate-") as tmp:
        src = Path(tmp) / "bad.wky"
        exe = Path(tmp) / "bad"
        src.write_text(
            """
fn bad(take owner<u8> x) -> void {
    owner<u8> y = move(x);
    owner<u8> z = move(x);
}
"""
        )
        r = subprocess.run(
            [str(STILL), "-o", str(exe), str(src)],
            capture_output=True,
            text=True,
        )
        assert r.returncode != 0
        assert "MIR error [2]" in r.stderr
        assert not exe.exists()

    # 7. Checked arithmetic overflow traps at runtime (non-zero/signal exit)
    with tempfile.TemporaryDirectory(prefix="wky-mir-ov-") as tmp:
        src = Path(tmp) / "ov.wky"
        exe = Path(tmp) / "ov"
        src.write_text(
            """
fn add(i32 a, i32 b) -> i32 { return a + b; }
pub fn main() -> i32 {
    return add(2147483647, 1);
}
"""
        )
        r = subprocess.run(
            [str(STILL), "-O2", "-o", str(exe), str(src)],
            capture_output=True,
            text=True,
        )
        assert r.returncode == 0, r.stderr
        run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert run.returncode != 0, "expected checked i32 overflow to abort"

    # 8. Deterministic auto-drop (zero leaks, zero double-frees) verified via
    # exact calloc/realloc/free instrumentation around `pub fn entry()`!
    run_leak_check(
        "reserved_vec_and_introsort",
        """
import std.vec;
import std.algo;

pub fn entry() -> i32 {
    vec<i32> values = std.vec.with_capacity(128);
    for (i32 i = 127; i >= 0; i -= 1) { values.push(i); }
    std.algo.sort(mut values);
    []i32 view = values.view();
    return view[20] + view[22];
}
""",
        expect_exit=42,
        expect_min_allocs=1,
        expect_max_allocs=1,
    )

    run_leak_check(
        "ordered_mergesort_no_scratch",
        """
import std.algo;

pub fn entry() -> i32 {
    [128]i32 values = {};
    for (i32 i = 0; i < 128; i += 1) { values[i] = i / 2; }
    std.algo.mergesort(mut values);
    return values[40] + values[44];
}
""",
        expect_exit=42,
        expect_min_allocs=0,
        expect_max_allocs=0,
    )

    run_leak_check(
        "autodrop_loop_1000",
        """
pub fn entry() -> i32 {
    i32 acc = 0;
    for (i32 i = 0; i < 1000; i = i + 1) {
        owner<i32> tmp = own(4);
        tmp[0] = 1;
        acc = acc + tmp[0];
    }
    return acc - 990;
}
""",
        expect_exit=10,
        expect_min_allocs=1000,
    )

    run_leak_check(
        "autodrop_returned_vec",
        """
fn make_vec() -> vec<i32> {
    vec<i32> v = vec_new();
    for (i32 i = 0; i < 12; i = i + 1) {
        vec_push(v, i);
    }
    return v;
}
pub fn entry() -> i32 {
    vec<i32> v = make_vec();
    return v[11];
}
""",
        expect_exit=11,
        expect_min_allocs=1,
    )

    run_leak_check(
        "autodrop_conditional_move",
        """
fn run_case(i32 flag) -> i32 {
    owner<i32> buf = own(4);
    buf[0] = 7;
    if (flag != 0) {
        release(buf);
    }
    return flag;
}
pub fn entry() -> i32 {
    return run_case(0) + run_case(1);
}
""",
        expect_exit=1,
        expect_min_allocs=2,
    )

    run_leak_check(
        "autodrop_overwrite",
        """
pub fn entry() -> i32 {
    owner<i32> b = own(4);
    b[0] = 1;
    b = own(8);
    b[0] = 25;
    return b[0];
}
""",
        expect_exit=25,
        expect_min_allocs=2,
    )

    run_leak_check(
        "autodrop_partial_struct",
        """
struct Pair {
    owner<i32> a;
    owner<i32> b;
}
pub fn entry() -> i32 {
    owner<i32> x = own(2);
    owner<i32> y = own(2);
    x[0] = 12;
    y[0] = 30;
    Pair p = Pair { a: x, b: y };
    owner<i32> taken = move(p.a);
    return taken[0] + p.b[0];
}
""",
        expect_exit=42,
        expect_min_allocs=2,
    )

    run_leak_check(
        "autodrop_return_field_from_struct",
        """
struct Pair {
    owner<i32> a;
    owner<i32> b;
}
fn take_first() -> owner<i32> {
    owner<i32> x = own(2);
    owner<i32> y = own(2);
    x[0] = 42;
    y[0] = 99;
    Pair p = Pair { a: x, b: y };
    return p.a;
}
pub fn entry() -> i32 {
    owner<i32> v = take_first();
    return v[0];
}
""",
        expect_exit=42,
        expect_min_allocs=2,
    )

    run_leak_check(
        "result_payload_cleanup",
        """
fn value(bool pass) -> result<owner<i32>, i32> {
    owner<i32> values = own(1);
    values[0] = 42;
    if (!pass) { return err(8); }
    return ok(move(values));
}
fn read(bool pass) -> result<i32, i32> {
    owner<i32> values = try(value(pass));
    return ok(values[0]);
}
pub fn entry() -> i32 {
    auto a = match read(true) { ok(number) => number, err(code) => -code };
    auto b = match read(false) { ok(number) => number, err(code) => -code };
    return a - b;
}
""",
        expect_exit=50,
        expect_min_allocs=2,
    )

    run_leak_check(
        "option_payload_cleanup",
        """
fn make(bool pass) -> option<owner<i32>> {
    if (!pass) { return none(); }
    owner<i32> values = own(1);
    values[0] = 7;
    return some(move(values));
}
fn read(bool pass) -> option<i32> {
    owner<i32> values = try(make(pass));
    return some(values[0]);
}
pub fn entry() -> i32 {
    auto a = match read(true) { some(number) => number, none => -1 };
    auto b = match read(false) { some(number) => number, none => -1 };
    return a - b;
}
""",
        expect_exit=8,
        expect_min_allocs=1,
    )

    run_leak_check(
        "owned_error_cleanup",
        """
fn fail() -> result<i64, owner<i64>> {
    owner<i64> error = own(1);
    error[0] = 19;
    return err(move(error));
}
fn relay() -> result<i64, owner<i64>> {
    owner<i64> local = own(3);
    return ok(try(fail()));
}
pub fn entry() -> i32 {
    return match relay() { ok(_) => 1, err(error) => (i32)error[0] };
}
""",
        expect_exit=19,
        expect_min_allocs=2,
    )

    for name, pair_decl, initializer in (
        ("partial_literal_cleanup", "struct Pair { owner<i64> first; i64 last; }",
         "{first: own(1), last: try(fail())}"),
        ("partial_call_cleanup", "enum Pair { Value(owner<i64>, i64), Empty }",
         "Pair.Value(own(1), try(fail()))"),
    ):
        run_leak_check(
            name,
            f"""
{pair_decl}
fn fail() -> result<i64, i32> {{ return err(9); }}
fn make() -> result<i64, i32> {{
    Pair pair = {initializer};
    return ok(1);
}}
pub fn entry() -> i32 {{
    return match make() {{ ok(value) => (i32)value, err(code) => code }};
}}
""",
            expect_exit=9,
            expect_min_allocs=1,
        )

    # 9. Dynamic own(n) and negative-size trap
    run_leak_check(
        "dynamic_own_ok",
        """
fn sum_dyn(i32 n) -> i32 {
    owner<i32> buf = own(n);
    i32 acc = 0;
    for (i32 i = 0; i < n; i = i + 1) {
        buf[i] = i + 1;
        acc = acc + buf[i];
    }
    return acc;
}
pub fn entry() -> i32 {
    return sum_dyn(10);
}
""",
        expect_exit=55,
        expect_min_allocs=1,
    )

    with tempfile.TemporaryDirectory(prefix="wky-mir-neg-") as tmp:
        src = Path(tmp) / "neg.wky"
        exe = Path(tmp) / "neg"
        src.write_text(
            """
fn alloc_n(i32 n) -> i32 {
    owner<i32> buf = own(n);
    return buf[0];
}
pub fn main() -> i32 { return alloc_n(0 - 1); }
"""
        )
        r = subprocess.run([str(STILL), "-O2", "-o", str(exe), str(src)],
                           capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert run.returncode != 0, "expected negative dynamic own(n) to abort"

    # 10. Optional wky.toml: directory auto-detect, sibling *-spec verification,
    # and invalid *-spec blocking *-impl build
    with tempfile.TemporaryDirectory(prefix="wky-pkg-") as tmp:
        root = Path(tmp)
        spec_dir = root / "calc-spec"
        impl_dir = root / "calc-impl"
        (spec_dir / "src").mkdir(parents=True)
        (impl_dir / "src").mkdir(parents=True)
        (spec_dir / "wky.toml").write_text(
            '[package]\nname = "calc-spec"\nversion = "0.1.0"\nkind = "spec"\nentry = "src/spec.wky"\n'
        )
        (spec_dir / "src" / "spec.wky").write_text(
            'pub fn add(i32 a, i32 b) -> i32 { return a + b; }\n'
        )
        (impl_dir / "wky.toml").write_text(
            '[package]\nname = "calc-impl"\nversion = "0.1.0"\nkind = "impl"\n'
            'entry = "src/main.wky"\nspec = "../calc-spec/wky.toml"\n'
        )
        (impl_dir / "src" / "main.wky").write_text(
            'pub fn main() -> i32 { return 21 + 21; }\n'
        )
        exe = root / "calc"
        r = subprocess.run(
            [str(STILL), "--emit-mir", "-O2", "-o", str(exe), str(impl_dir)],
            capture_output=True, text=True,
        )
        assert r.returncode == 0, f"pkg build failed:\n{r.stderr}"
        assert "wky_spec_mir_sha256:" in r.stdout, r.stdout
        assert "pkg=calc-impl" in r.stdout, r.stdout
        run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert run.returncode == 42, f"pkg exit={run.returncode}"

        # Break spec with escaping local view -> impl build must fail!
        (spec_dir / "src" / "spec.wky").write_text(
            'pub fn bad() -> []u8 { heap<u8> t = heap(4); []u8 v = read_view(t); return v; }\n'
        )
        exe2 = root / "calc2"
        r2 = subprocess.run(
            [str(STILL), "-o", str(exe2), str(impl_dir)],
            capture_output=True, text=True,
        )
        assert r2.returncode != 0 and "SPEC MIR error [4]" in r2.stderr, r2.stderr
        assert not exe2.exists()

    run_leak_check(
        "match_cleanup_each_iteration",
        """
enum Value { Owned(owner<i64>), Empty }
pub fn entry() -> i32 {
    for (i32 i = 0; i < 30; i += 1) {
        owner<i64> pointer = own(1);
        Value value = Value.Owned(move(pointer));
        match move(value) { else => {} }
    }
    return 0;
}
""",
        expect_exit=0,
        expect_min_allocs=30,
        expect_peak_live=1,
    )

    run_leak_check(
        "tagged_cleanup_on_loop_exit",
        """
enum Value { Pair(owner<i64>, owner<i64>), Empty }
pub fn entry() -> i32 {
    for (i32 i = 0; i < 10; i += 1) {
        Value value = Value.Pair(own(1), own(1));
        match move(value) {
            else => { if (i < 9) { continue; } break; }
        }
    }
    option<owner<i64>> some_owner = some(own(1));
    result<i32, owner<i64>> error_owner = err(own(1));
    release(some_owner);
    release(error_owner);
    return 0;
}
""",
        expect_exit=0,
        expect_min_allocs=22,
        expect_peak_live=2,
    )

    compile_and_run(
        "try_alloc_size_and_oom",
        """
fn bool succeeds(u64 count) {
    owner<u8> bytes = try_own(count);
    return allocated(bytes);
}
fn bool succeeds_wide(i64 count) {
    owner<i64> values = try_own(count);
    return allocated(values);
}
pub fn main() -> i32 {
    if (!succeeds(1)) { return 1; }
    if (succeeds(18446744073709551615)) { return 2; }
    if (succeeds_wide(9223372036854775807)) { return 3; }
    if (succeeds_wide(-1)) { return 4; }
    return 0;
}
""",
        opt="-O0",
    )

    # 11. Large stack array/struct zero-init & copy use llvm.memset/llvm.memmove (no giant aggregate stores)
    ir_big = compile_and_run(
        "large_zero_init_memset",
        """
struct Big {
    [128]u8 data;
    u64 tag;
}
fn u8 check_big() {
    [65536]u8 k = {0};
    for (u64 i = 0; i < 65536; i += 1) {
        if (k[i] != 0) { return 1; }
    }
    k[1234] = 42;
    [65536]u8 k2 = k;
    if (k2[1234] != 42 || k2[1233] != 0 || k2[65535] != 0) { return 2; }
    Big b = {data: {0}, tag: 7};
    Big b2 = b;
    b2.data[127] = 9;
    b = b2;
    if (b.tag != 7 || b.data[127] != 9 || b.data[0] != 0) { return 3; }
    return 42;
}
pub fn main() -> i32 {
    return (i32)check_big();
}
""",
        opt="-O0",
        expect_exit=42,
    )
    assert "llvm.memset" in ir_big, f"expected llvm.memset for large zero-init:\n{ir_big[:1500]}"
    assert "llvm.memmove" in ir_big, f"expected llvm.memmove for large copy:\n{ir_big[:1500]}"
    assert "store [65536 x i8] zeroinitializer" not in ir_big, ir_big[:1500]
    compile_and_run(
        "large_zero_init_memset_O3",
        """
pub fn main() -> i32 {
    [65536]u8 k = {0};
    k[65535] = 17;
    u64 s = 0;
    for (u64 i = 0; i < 65536; i += 1) { s += (u64)k[i]; }
    return s == 17 ? 0 : 1;
}
""",
        opt="-O3",
        expect_exit=0,
    )
    with tempfile.TemporaryDirectory(prefix="wky-big-sz-") as tmp:
        src = Path(tmp) / "big.wky"
        exe = Path(tmp) / "big0"
        src.write_text("pub fn i32 main() { [65536]u8 k = {0}; return (i32)k[0]; }\n")
        subprocess.run([str(STILL), "-O0", "-o", str(exe), str(src)], check=True)
        assert exe.stat().st_size < 200_000, f"expected compact -O0 exe, got {exe.stat().st_size}B"

    # 12. Internal `sret` lowering for >64B by-value returns (zero heap allocation).
    import time as _time
    sret_src = """
pub struct Exact64 {
    [8]u64 w;
}
pub struct Big4K {
    [4096]u8 data;
    u64 tag;
}
@c_layout
pub struct CBig4K {
    [4096]u8 data;
    u64 tag;
}
pub struct ArenaSized {
    [256]u64 words;
}
pub struct Secret80 {
    [10]u64 state;
}

@noalloc
pub fn Exact64 make_64(u64 v) {
    Exact64 e = {0};
    e.w[0] = v;
    e.w[7] = v + 7;
    return e;
}

@noalloc
pub fn Big4K make_big(u64 seed) {
    Big4K b = {0};
    for (u64 i = 0; i < 4096; i += 1) {
        b.data[i] = (u8)((seed +% (i *% 3)) & 255);
    }
    b.tag = (seed *% 100) +% 42;
    return b;
}

@noalloc
pub fn Big4K chain_big(u64 seed) {
    return make_big(seed);
}

@noalloc
pub fn Big4K reverse_big(Big4K src) {
    Big4K out = {0};
    for (u64 i = 0; i < 4096; i += 1) {
        out.data[i] = src.data[4095 - i];
    }
    out.tag = src.tag + 1;
    return out;
}

@noalloc
pub fn ArenaSized make_arena_sized(u64 k) {
    ArenaSized a = {0};
    a.words[0] = k;
    a.words[255] = k ^ 0x55AA;
    return a;
}

@noalloc
pub fn result<Big4K, i32> try_big(u64 seed, bool fail) {
    if (fail) { return err(77); }
    return ok(make_big(seed));
}

@requires(seed < 100)
@no_abort
@noalloc
pub fn Big4K checked_big(u64 seed) {
    Big4K b = {0};
    b.data[0] = 42;
    b.tag = seed * 100 + 42;
    return b;
}

@noalloc
pub fn CBig4K make_cbig(u64 seed) {
    CBig4K b = {0};
    b.data[0] = (u8)(seed & 255);
    b.data[4095] = (u8)((seed +% (4095 *% 3)) & 255);
    b.tag = (seed *% 100) +% 42;
    return b;
}

fn CBig4K call_via_cb(callback<CBig4K, u64> cb, u64 s) {
    unsafe { return cb(s); }
}

@secret
@noalloc
pub fn Secret80 secret_big(u64 key) {
    Secret80 b = {0};
    b.state[0] = key;
    b.state[9] = key ^ 0x1234;
    return b;
}

pub fn i32 main() {
    Exact64 e = make_64(10);
    if (e.w[0] != 10 || e.w[7] != 17) { return 1; }

    // Direct call + discarded return
    make_big(99);
    Big4K b = chain_big(5);
    if (b.data[0] != 5 || b.data[2047] != (u8)((5 + 2047 * 3) & 255) ||
        b.data[4095] != (u8)((5 + 4095 * 3) & 255) || b.tag != 542) { return 2; }

    // Aliasing self-assignment: dst == arg!
    b = reverse_big(b);
    if (b.data[0] != (u8)((5 + 4095 * 3) & 255) || b.data[4095] != 5 || b.tag != 543) { return 3; }

    // result<Big4K, i32> ok and err
    result<Big4K, i32> rok = try_big(9, false);
    match rok {
        ok(x) => { if (x.tag != 942 || x.data[0] != 9) { return 4; } }
        err(_) => { return 5; }
    }
    result<Big4K, i32> rerr = try_big(9, true);
    match rerr {
        ok(_) => { return 6; }
        err(c) => { if (c != 77) { return 7; } }
    }

    // 2 KB struct return
    ArenaSized ar = make_arena_sized(123);
    if (ar.words[0] != 123 || ar.words[255] != (123 ^ 0x55AA)) { return 8; }

    // Checked entry wrapper returning >64B
    Big4K cb_chk = checked_big(12);
    if (cb_chk.tag != 1242 || cb_chk.data[0] != 42) { return 9; }

    // Indirect callback returning >64B (non-@c_abi target wrapped via cb_export)
    CBig4K via_cb = call_via_cb(make_cbig, 7);
    if (via_cb.tag != 742 || via_cb.data[4095] != (u8)((7 + 4095 * 3) & 255)) { return 10; }

    // @secret returning >64B (80B > 64B, zero libc memmove/memset)
    Secret80 sec = secret_big(0xAB12);
    if (sec.state[0] != 0xAB12 || sec.state[9] != (0xAB12 ^ 0x1234)) { return 11; }

    return 0;
}
"""
    for opt in ("-O0", "-O2", "-O3"):
        t0 = _time.monotonic()
        ir = compile_and_run(f"sret_{opt}", sret_src, opt=opt, expect_exit=0)
        elapsed = _time.monotonic() - t0
        assert elapsed < 5.0, f"sret {opt} took too long ({elapsed:.2f}s) — possible LLVM cliff!"
        # Exact64 (64B) must NOT use sret; >64B internal functions MUST use sret + noalias + ret void.
        m64 = [ln for ln in ir.splitlines() if "define " in ln and "@make_64(" in ln][0]
        assert "sret(" not in m64, f"64B struct unexpectedly used sret at {opt}: {m64}"
        for fn_nm in ("@make_big(", "@chain_big(", "@reverse_big(", "@make_arena_sized(", "@try_big(", "@checked_big(", "@secret_big("):
            ln = [l for l in ir.splitlines() if "define " in l and fn_nm in l][0]
            assert "sret(" in ln and "noalias" in ln and "void " in ln, f"{fn_nm} missing sret/noalias/void at {opt}: {ln}"
        # Zero heap allocation calls inside @noalloc functions
        for bad in ("@malloc(", "@calloc(", "@realloc("):
            assert not any("call " in ln and bad in ln for ln in ir.splitlines()), (
                f"sret unexpectedly called {bad} at {opt}"
            )
        print(f"  sret {opt}: PASS in {elapsed:.3f}s")

    # Verify checked_big wrapper traps on invalid precondition (seed=200 >= 100) from C caller
    with tempfile.TemporaryDirectory(prefix="wky-sret-trap-") as tmp:
        src = Path(tmp) / "w.wky"
        obj = Path(tmp) / "w.o"
        drv = Path(tmp) / "drv.c"
        exe = Path(tmp) / "drv"
        src.write_text(
            """
pub struct Big4K {
    [4096]u8 data;
    u64 tag;
}
@requires(seed < 100)
@no_abort
@noalloc
pub fn Big4K checked_big(u64 seed) {
    Big4K b = {0};
    b.tag = seed;
    return b;
}
"""
        )
        r = subprocess.run([str(STILL), "-c", "--emit-obj", str(obj), "-O2", str(src)],
                           capture_output=True, text=True)
        assert r.returncode == 0, f"sret trap build failed:\n{r.stderr}"
        # Also verify @c_abi struct >64B is NOT turned into Whisky internal sret
        cabi_src = Path(tmp) / "cabi.wky"
        cabi_ll = Path(tmp) / "cabi.ll"
        cabi_src.write_text(
            """
@c_layout
pub struct CBig {
    [16]u64 w;
}
@c_abi
pub fn CBig cabi_make(u64 x) {
    CBig c = {0};
    c.w[0] = x;
    return c;
}
"""
        )
        rc = subprocess.run([str(STILL), "-c", "--emit-ir", str(cabi_ll), "-O0", str(cabi_src)],
                            capture_output=True, text=True)
        assert rc.returncode == 0, f"cabi >64B build failed:\n{rc.stderr}"
        cabi_ir = cabi_ll.read_text()
        body_lines = [l for l in cabi_ir.splitlines() if "define " in l and "@__wky_c_body" in l]
        assert body_lines and all("sret(" not in l for l in body_lines), (
            f"@c_abi Whisky body should not use internal Whisky sret: {body_lines}"
        )
        # Also verify true C caller <-> @c_abi cabi_make ABI round-trip!
        cabi_obj = Path(tmp) / "cabi.o"
        cabi_drv = Path(tmp) / "cabi_drv.c"
        cabi_exe = Path(tmp) / "cabi_drv"
        subprocess.run([str(STILL), "-c", "--emit-obj", str(cabi_obj), "-O2", str(cabi_src)], check=True)
        cabi_drv.write_text(
            """
#include <stdint.h>
struct CBig { uint64_t w[16]; };
extern struct CBig cabi_make(uint64_t x);
int main(void) {
    struct CBig c = cabi_make(99);
    return (c.w[0] == 99 && c.w[15] == 0) ? 0 : 1;
}
"""
        )
        subprocess.run(["clang", str(cabi_obj), str(cabi_drv), "-o", str(cabi_exe)], check=True)
        cr = subprocess.run([str(cabi_exe)], capture_output=True, text=True)
        assert cr.returncode == 0, f"@c_abi CBig round-trip failed: exit={cr.returncode}"
        drv.write_text(
            """
#include <stdint.h>
struct Big4K { uint8_t data[4096]; uint64_t tag; };
extern void checked_big(struct Big4K *out, uint64_t seed);
int main(void) {
    struct Big4K b;
    checked_big(&b, 200);
    return (int)b.tag;
}
"""
        )
        subprocess.run(["clang", str(obj), str(drv), "-o", str(exe)], check=True)
        rr = subprocess.run([str(exe)], capture_output=True, text=True)
        assert rr.returncode != 0, f"expected trap on violated @requires(seed < 100), got exit 0"

    # Zero-heap stack BufReader benchmark (4 KB buffer returned by value under @noalloc)
    stack_br = """
pub struct stack_buf_reader {
    [4096]u8 buf;
    u64 pos;
    u64 len;
}
@noalloc
pub fn stack_buf_reader sbr_new(u8 fill) {
    stack_buf_reader r = {0};
    for (u64 i = 0; i < 4096; i += 1) { r.buf[i] = fill; }
    r.len = 4096;
    return r;
}
pub fn i32 main() {
    u64 acc = 0;
    for (u64 k = 0; k < 200; k += 1) {
        stack_buf_reader r = sbr_new((u8)(k & 31));
        acc += (u64)r.buf[0] + (u64)r.buf[4095];
    }
    return acc > 0 ? 0 : 1;
}
"""
    t0 = _time.monotonic()
    compile_and_run("sret_stack_bufreader", stack_br, opt="-O2", expect_exit=0)
    br_elapsed = _time.monotonic() - t0
    assert br_elapsed < 3.0, f"stack buf_reader -O2 took {br_elapsed:.2f}s"
    print(f"  sret stack buf_reader (4KB @noalloc, -O2): PASS in {br_elapsed:.3f}s")

    # 13. @inline (enforced alwaysinline, even >96 MIR insts & at -O0) and @cold (cold + noinline)
    big_steps = "\n".join([f"    v = (v +% {k}) ^ (v >> {(k % 7) + 1});" for k in range(1, 55)])
    inline_cold_src = f"""
struct Boxed {{
    i64 val;
}}

impl Boxed {{
    @inline
    fn i64 get(self) {{
        return self.val;
    }}
}}

@inline
fn u64 big_hot_helper(u64 x) {{
    u64 v = x;
{big_steps}
    return v;
}}

@inline
fn<T> T gen_double(T x) {{
    return x + x;
}}

@cold
fn i64 slow_path(i64 x) {{
    return x * 3 + 7;
}}

@secret
@cold
fn u64 secret_cold(u64 k) {{
    return k ^ 0x5A;
}}

pub fn i32 main() {{
    u64 seed = (u64)std.process.arg_at(0).len;
    Boxed b = Boxed{{ val: (i64)seed }};
    u64 h = big_hot_helper(seed +% 123);
    i64 g = gen_double(b.get());
    i64 s = g;
    if (seed > 999999) {{
        s = slow_path(g);
    }}
    u64 sc = secret_cold(seed);
    if (sc != (seed ^ 0x5A)) {{ return 1; }}
    return (s == (i64)(seed + seed) && h != 0) ? 0 : 2;
}}
"""
    for opt in ("-O0", "-O3"):
        ir_ic = compile_and_run(f"inline_cold_{opt}", inline_cold_src, opt=opt, expect_exit=0)
        # Check @big_hot_helper is completely inlined into @main even at -O0 and >96 MIR insts!
        main_body = ir_ic.split("define ")[0]
        for chunk in ir_ic.split("define ")[1:]:
            if chunk.splitlines()[0].find("@main(") >= 0:
                main_body = chunk
                break
        assert "@big_hot_helper(" not in main_body, f"@inline big_hot_helper was not inlined at {opt}:\n{main_body[:1500]}"
        assert "@Boxed__get(" not in main_body, f"@inline impl method was not inlined at {opt}"
        assert "@gen_double" not in main_body, f"@inline generic fn was not inlined at {opt}"
        assert "@slow_path(" in main_body, f"@cold slow_path was unexpectedly inlined at {opt}"
        # Check LLVM attribute groups on @slow_path and @secret_cold
        import re as _re
        def _fn_attrs(ir_txt, sym):
            m = _re.search(rf"define [^\n]*@{_re.escape(sym)}\([^\n]*#(\d+)", ir_txt)
            assert m, f"missing definition for @{sym} at {opt}"
            am = _re.search(rf"^attributes #{m.group(1)} = \{{([^}}]*)\}}", ir_txt, _re.M)
            assert am, f"missing attributes #{m.group(1)} for @{sym}"
            return am.group(1).split()
        sp_attrs = _fn_attrs(ir_ic, "slow_path")
        assert "cold" in sp_attrs and "noinline" in sp_attrs, f"slow_path attrs={sp_attrs} at {opt}"
        assert "inlinehint" not in sp_attrs and "alwaysinline" not in sp_attrs, f"slow_path attrs={sp_attrs} at {opt}"
        sc_attrs = _fn_attrs(ir_ic, "secret_cold")
        assert "cold" in sc_attrs and "noinline" in sc_attrs, f"secret_cold attrs={sc_attrs} at {opt}"
        # Verify @inline function has alwaysinline (not inlinehint/noinline) in --draft where it stays defined
    with tempfile.TemporaryDirectory(prefix="wky-inline-attr-") as tmp:
        src = Path(tmp) / "ic.wky"
        ll = Path(tmp) / "ic.ll"
        exe = Path(tmp) / "ic"
        src.write_text(
            "@inline pub fn i64 pub_hot(i64 x) { return x + 1; }\n"
            "@cold pub fn i64 pub_cold(i64 x) { return x + 2; }\n"
            "pub fn i32 main() { return (pub_hot(1) == 2 && pub_cold(1) == 3) ? 0 : 1; }\n"
        )
        r_mir = subprocess.run([str(STILL), "--emit-mir", "-O0", "-o", str(exe), str(src)],
                               capture_output=True, text=True)
        assert r_mir.returncode == 0, r_mir.stderr
        assert "inline=1" in r_mir.stdout and "cold=1" in r_mir.stdout, r_mir.stdout
        r_ir = subprocess.run([str(STILL), "-O2", "--emit-ir", str(ll), "-o", str(exe), str(src)],
                              capture_output=True, text=True)
        assert r_ir.returncode == 0, r_ir.stderr
        txt_ir = ll.read_text()
        import re as _re
        def _attrs_of(sym):
            m = _re.search(rf"define [^\n]*@{_re.escape(sym)}\([^\n]*#(\d+)", txt_ir)
            assert m, f"missing @{sym}"
            am = _re.search(rf"^attributes #{m.group(1)} = \{{([^}}]*)\}}", txt_ir, _re.M)
            assert am, f"missing attributes #{m.group(1)}"
            return am.group(1).split()
        ph = _attrs_of("pub_hot")
        assert "alwaysinline" in ph and "inlinehint" not in ph and "noinline" not in ph, ph
        pc = _attrs_of("pub_cold")
        assert "cold" in pc and "noinline" in pc and "inlinehint" not in pc, pc

        # Verify @cold runtime path actually executes and returns the exact value
        r_cold = subprocess.run([str(exe)], capture_output=True, text=True)
        assert r_cold.returncode == 0, r_cold.returncode

        # Negative validation matrix for @inline and @cold
        bad_cases = [
            ("inline_and_cold", "@inline @cold fn i32 f() { return 0; }\npub fn i32 main() { return f(); }\n",
             "@inline and @cold cannot be combined"),
            ("inline_secret", "@inline @secret fn u64 f(u64 x) { return x; }\npub fn i32 main() { return 0; }\n",
             "@inline cannot be combined with @secret"),
            ("inline_boundary", "@inline @boundary fn i32 f(i32 x) { return x; }\npub fn i32 main() { return 0; }\n",
             "@inline cannot be combined with @boundary"),
            ("inline_c_abi", "@inline @c_abi pub fn i32 f(i32 x) { return x; }\npub fn i32 main() { return 0; }\n",
             "@inline cannot be combined with @c_abi"),
            ("inline_test", "@inline @test fn void t() {}\npub fn i32 main() { return 0; }\n",
             "@inline cannot be applied to @test"),
            ("inline_main", "@inline pub fn i32 main() { return 0; }\n",
             "@inline cannot be applied to main"),
            ("inline_rec", "@inline fn i32 r(i32 n) { if (n <= 0) { return 0; } return r(n - 1); }\npub fn i32 main() { return r(3); }\n",
             "cannot be directly recursive"),
            ("inline_drip", "@inline fn drip c() {}\npub fn i32 main() { return 0; }\n",
             "@inline cannot be applied to coroutines"),
            ("inline_spec", "@inline spec fn i64 s(i64 x) = x;\npub fn i32 main() { return 0; }\n",
             "cannot be applied to spec or proof"),
            ("cold_spec", "@cold spec fn i64 s(i64 x) = x;\npub fn i32 main() { return 0; }\n",
             "cannot be applied to spec or proof"),
            ("inline_iface", "interface I { @inline fn i32 m(self); }\npub fn i32 main() { return 0; }\n",
             "cannot be applied to interface method declarations"),
            ("cold_iface", "interface I { @cold fn i32 m(self); }\npub fn i32 main() { return 0; }\n",
             "cannot be applied to interface method declarations"),
        ]
        for cname, csrc, needle in bad_cases:
            cf = Path(tmp) / f"{cname}.wky"
            co = Path(tmp) / cname
            cf.write_text(csrc)
            rr = subprocess.run([str(STILL), "-O0", "-o", str(co), str(cf)],
                                capture_output=True, text=True)
            assert rr.returncode != 0 and needle in rr.stderr, (
                f"{cname}: expected failure containing {needle!r}, rc={rr.returncode}, stderr={rr.stderr!r}"
            )
    print("  @inline/@cold (alwaysinline at -O0/-O3, >96 insts, generic, impl, cold+noinline, secret+cold, MIR, 12 neg): PASS")

    # 14. Comma-separated attribute lists: @a, b, c(x), d (plus multi-line / mixed forms)
    with tempfile.TemporaryDirectory(prefix="wky-attr-list-") as tmp:
        src = Path(tmp) / "attrs.wky"
        ll = Path(tmp) / "attrs.ll"
        exe = Path(tmp) / "attrs"
        src.write_text(
            "@c_layout, packed, align(16)\n"
            "struct Padded {\n"
            "    u8 a;\n"
            "    u32 b;\n"
            "}\n"
            "@inv(x >= 0), align(8)\n"
            "struct InvSt {\n"
            "    i32 x;\n"
            "}\n"
            "@inline, noalloc, nocapture\n"
            "@fp_contract,fp_reassoc\n"
            "pub fn f64 hot_calc(f64 a, f64 b, f64 c) {\n"
            "    return a * b + c;\n"
            "}\n"
            "@noalloc, requires(n >= 0 && n <= 100), ensures(ret == n), no_abort\n"
            "@total\n"
            "pub fn i64 count_loop(i64 n) {\n"
            "    i64 i = 0;\n"
            "    while (i < n) @invariant(i >= 0 && i <= n), decreases(n - i) {\n"
            "        i += 1;\n"
            "    }\n"
            "    return i;\n"
            "}\n"
            "@noalloc, space(2, 0, 64), boundary, effects(pure)\n"
            "pub fn i64 bound_ok(i64 x) {\n"
            "    return x;\n"
            "}\n"
            "trusted module tm {\n"
            "    @no_abort, total, noalloc extern \"c\" fn i32 abs(i32 x);\n"
            "}\n"
            "pub fn i32 main() {\n"
            "    Padded p = Padded{ a: 1, b: 2 };\n"
            "    InvSt s = InvSt{ x: 5 };\n"
            "    f64 r = hot_calc(2.0, 3.0, 4.0);\n"
            "    i64 c = count_loop(10);\n"
            "    i64 b = bound_ok(7);\n"
            "    return (p.a == 1 && p.b == 2 && s.x == 5 && r == 10.0 && c == 10 && b == 7) ? 0 : 1;\n"
            "}\n"
        )
        r_mir = subprocess.run([str(STILL), "--emit-mir", "-O2", "--emit-ir", str(ll), "-o", str(exe), str(src)],
                               capture_output=True, text=True)
        assert r_mir.returncode == 0, f"comma-attr build failed:\n{r_mir.stderr}"
        assert "inline=1" in r_mir.stdout and "noalloc=1" in r_mir.stdout, r_mir.stdout
        assert "c1=2,c2=0,c0=64" in r_mir.stdout, r_mir.stdout
        r_run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert r_run.returncode == 0, f"comma-attr run rc={r_run.returncode}"
        import re as _re
        ir_txt = ll.read_text()
        m = _re.search(r"define [^\n]*@hot_calc\([^\n]*#(\d+)", ir_txt)
        assert m, "missing @hot_calc"
        am = _re.search(rf"^attributes #{m.group(1)} = \{{([^}}]*)\}}", ir_txt, _re.M)
        assert am and "alwaysinline" in am.group(1).split(), am.group(1) if am else None

        # Mixed multi-line where @c follows a bare comma-list item `noalloc` (tests lexer prev_ends_expr fix)
        src_ext = Path(tmp) / "ext_attr.wky"
        exe_ext = Path(tmp) / "ext_attr"
        src_ext.write_text(
            "@no_abort, total\n"
            "@noalloc\n"
            "extern \"c\" fn i32 abs(i32 x);\n"
            "@inline, noalloc\n"
            "@cold\n"
            "fn i32 bad() { return 0; }\n"
            "pub fn i32 main() { return 0; }\n"
        )
        r_bad_ml = subprocess.run([str(STILL), "-O0", "-o", str(exe_ext), str(src_ext)],
                                  capture_output=True, text=True)
        assert r_bad_ml.returncode != 0 and "@inline and @cold cannot be combined" in r_bad_ml.stderr, r_bad_ml.stderr

        # Negative comma-list syntax & validation cases
        bad_lists = [
            ("trailing_comma", "@inline, fn i32 f() { return 0; }\npub fn i32 main() { return f(); }\n",
             "Expected attribute name after ','"),
            ("comma_then_at", "@inline, @noalloc fn i32 f() { return 0; }\npub fn i32 main() { return f(); }\n",
             "Expected attribute name after ','"),
            ("double_comma", "@inline,, noalloc fn i32 f() { return 0; }\npub fn i32 main() { return f(); }\n",
             "Expected attribute name after ','"),
            ("conflict_in_list", "@inline, cold fn i32 f() { return 0; }\npub fn i32 main() { return f(); }\n",
             "@inline and @cold cannot be combined"),
            ("unknown_in_list", "@inline, bogus_attr fn i32 f() { return 0; }\npub fn i32 main() { return f(); }\n",
             "Unknown function attribute"),
            ("struct_trailing", "@c_layout, struct S { i32 x; }\npub fn i32 main() { return 0; }\n",
             "Expected attribute name after ','"),
            ("struct_unknown", "@c_layout, bogus struct S { i32 x; }\npub fn i32 main() { return 0; }\n",
             "Only @soa, @inv, and C layout attributes are supported"),
        ]
        for cname, csrc, needle in bad_lists:
            cf = Path(tmp) / f"{cname}.wky"
            co = Path(tmp) / cname
            cf.write_text(csrc)
            rr = subprocess.run([str(STILL), "-O0", "-o", str(co), str(cf)],
                                capture_output=True, text=True)
            assert rr.returncode != 0 and needle in rr.stderr, (
                f"{cname}: expected {needle!r}, rc={rr.returncode}, stderr={rr.stderr!r}"
            )
    print("  comma-separated attrs (@a, b, c(x), d + multi-line + struct/extern/loop + 8 neg): PASS")

    print("PASS: mir-codegen (fib, vec growth+pop, noalias/readonly IR, in-place swap, owner calloc/free, gate, overflow trap, autodrop leak checks, dynamic own, optional wky.toml, large zero-init llvm.memset, sret >64B, @inline/@cold, comma-attrs)")


ALLOC_SPY_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

#define MAX_SLOTS 8192
static int g_active = 0;
static void *g_live_ptrs[MAX_SLOTS];
static long long g_allocs = 0;
static long long g_frees = 0;
static long long g_live = 0;
static long long g_peak_live = 0;

void spy_set_active(int on) {
    g_active = on;
    if (!on) {
        fprintf(stderr, "ALLOC_STATS allocs=%lld frees=%lld live=%lld peak_live=%lld\n",
                g_allocs, g_frees, g_live, g_peak_live);
    }
}

static void track_add(void *p) {
    if (!g_active || !p) return;
    g_allocs++;
    g_live++;
    if (g_live > g_peak_live) g_peak_live = g_live;
    for (int i = 0; i < MAX_SLOTS; ++i) {
        if (!g_live_ptrs[i]) { g_live_ptrs[i] = p; return; }
    }
    fprintf(stderr, "SPY_TABLE_FULL\n");
    abort();
}
static void track_remove(void *p) {
    if (!g_active || !p) return;
    for (int i = 0; i < MAX_SLOTS; ++i) {
        if (g_live_ptrs[i] == p) { g_live_ptrs[i] = NULL; g_frees++; g_live--; return; }
    }
    fprintf(stderr, "DOUBLE_FREE\n");
    abort();
}

#if defined(__APPLE__)
#define REAL_CALLOC calloc
#define REAL_REALLOC realloc
#define REAL_FREE free
#else
extern void *__real_calloc(size_t n, size_t sz);
extern void *__real_realloc(void *ptr, size_t sz);
extern void __real_free(void *ptr);
#define REAL_CALLOC __real_calloc
#define REAL_REALLOC __real_realloc
#define REAL_FREE __real_free
#define spy_calloc __wrap_calloc
#define spy_realloc __wrap_realloc
#define spy_free __wrap_free
#endif

void *spy_calloc(size_t n, size_t sz) {
    void *p = REAL_CALLOC(n, sz);
    track_add(p);
    return p;
}
void *spy_realloc(void *ptr, size_t sz) {
    if (ptr) track_remove(ptr);
    void *p = REAL_REALLOC(ptr, sz);
    track_add(p);
    return p;
}
void spy_free(void *ptr) {
    if (ptr) track_remove(ptr);
    REAL_FREE(ptr);
}

#if defined(__APPLE__)
typedef struct { const void *replacement; const void *replacee; } Interpose;
__attribute__((used, section("__DATA,__interpose")))
static const Interpose interposers[] = {
    { (const void *)spy_calloc,  (const void *)calloc },
    { (const void *)spy_realloc, (const void *)realloc },
    { (const void *)spy_free,    (const void *)free },
};
#endif
"""

ALLOC_DRV_C = r"""
extern int entry(void);
extern void spy_set_active(int on);
int main(void) {
    spy_set_active(1);
    int rc = entry();
    spy_set_active(0);
    return rc;
}
"""


def run_leak_check(
    name: str, source: str, expect_exit: int, expect_min_allocs: int,
    expect_peak_live: int | None = None, expect_max_allocs: int | None = None,
):
    with tempfile.TemporaryDirectory(prefix="wky-mir-leak-") as tmp:
        src = Path(tmp) / "prog.wky"
        obj = Path(tmp) / "prog.o"
        spy_c = Path(tmp) / "spy.c"
        drv_c = Path(tmp) / "drv.c"
        spy_dylib = Path(tmp) / "libspy.dylib"
        exe = Path(tmp) / "prog"
        src.write_text(source)
        spy_c.write_text(ALLOC_SPY_C)
        drv_c.write_text(ALLOC_DRV_C)
        # Compile at -O0 so LLVM does not elide dead calloc/free pairs,
        # exercising every emitted auto-drop instruction at runtime.
        r = subprocess.run(
            [str(STILL), "-c", "--emit-obj", str(obj), "-O0", str(src)],
            capture_output=True, text=True, timeout=30,
        )
        assert r.returncode == 0, f"{name} compile failed:\n{r.stderr}"
        # Also verify -O2 compiles cleanly.
        obj_o2 = Path(tmp) / "prog_o2.o"
        r_o2 = subprocess.run(
            [str(STILL), "-c", "--emit-obj", str(obj_o2), "-O2", str(src)],
            capture_output=True, text=True, timeout=30,
        )
        assert r_o2.returncode == 0, f"{name} -O2 compile failed:\n{r_o2.stderr}"
        if sys.platform == "darwin":
            subprocess.run(["clang", "-shared", "-fPIC", str(spy_c), "-o", str(spy_dylib)], check=True, timeout=30)
            subprocess.run(["clang", str(obj), str(drv_c), str(spy_dylib), "-Wl,-rpath," + str(tmp), "-o", str(exe)], check=True, timeout=30)
            env = dict(os.environ)
            env["DYLD_INSERT_LIBRARIES"] = str(spy_dylib)
            run = subprocess.run([str(exe)], capture_output=True, text=True, env=env, timeout=10)
        else:
            subprocess.run(
                ["clang", str(obj), str(spy_c), str(drv_c),
                 "-Wl,--wrap=calloc,--wrap=realloc,--wrap=free", "-o", str(exe)],
                check=True, timeout=30,
            )
            run = subprocess.run([str(exe)], capture_output=True, text=True, timeout=10)
        assert run.returncode == expect_exit, (
            f"{name} exit={run.returncode} expected={expect_exit}\nSTDERR:\n{run.stderr}"
        )
        assert "DOUBLE_FREE" not in run.stderr, f"{name} double free!\n{run.stderr}"
        stats = [line for line in run.stderr.splitlines() if line.startswith("ALLOC_STATS ")]
        assert len(stats) == 1, f"{name} expected one ALLOC_STATS line:\n{run.stderr}"
        parts = dict(field.split("=") for field in stats[0].split()[1:])
        allocations = int(parts["allocs"])
        assert int(parts["live"]) == 0, f"{name} leaked memory: {stats[0]}"
        assert allocations >= expect_min_allocs, f"{name} too few allocations: {stats[0]}"
        if expect_max_allocs is not None:
            assert allocations <= expect_max_allocs, f"{name} too many allocations: {stats[0]}"
        assert int(parts["frees"]) == allocations, f"{name} mismatched frees: {stats[0]}"
        if expect_peak_live is not None:
            assert int(parts["peak_live"]) == expect_peak_live, f"{name} wrong peak: {stats[0]}"


if __name__ == "__main__":
    main()
