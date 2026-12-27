#!/usr/bin/env python3
"""Permanent regression suite for Appendices B & C:
  - Appendix B.1/B.2: wrapping/saturating ops (+%, -%, *%, +|, -|, *|),
    test "name" {} blocks, local stack-only keyword,
    for (mut ... in mut ...) / for (take ... in take ...),
    with (mut m.entry(k, default) as c) on map_u64/bytes_map/ordered_map_u64,
    comptime u64 N generic params, @soa structs, lowercase wrappers
    (heap<T>, shared<T>, frozen<T>, atomic<T>, mutex<T>),
    single/dual/when lock blocks, par for.
  - Appendix C: math_int, old(...), expression-body spec fn,
    recursive sum_slice([1, 2, 3]), push_model, prefix_model,
    trusted module extern fn (callable without unsafe), bare ok => / err =>,
    withdraw, ternary ?: in ensures, and negative controls.
"""
import argparse
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
COL = ROOT / "lib" / "collections"
ALLOC = ROOT / "lib" / "alloc"


def dead_strip_flag():
    return "-Wl,-dead_strip" if sys.platform == "darwin" else "-Wl,--gc-sections"


def run_cmd(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def compile_and_run_obj(still: pathlib.Path, td: pathlib.Path, name: str, src: str,
                        opt: str = "-O2", link_mode: str = "none", sanitize: str = ""):
    wky = td / f"{name}.wky"
    obj = td / f"{name}.o"
    exe = td / f"{name}.bin"
    wky.write_text(src)
    r = run_cmd([str(still), opt, "--emit-mir-obj", str(obj), str(wky)])
    assert r.returncode == 0, f"{name} ({opt}) compile failed:\n{r.stderr}"
    bdir = still.parent
    cc = "c++" if link_mode in ("absl", "both") else "cc"
    cmd = [cc, opt, dead_strip_flag(), str(obj)]
    if sanitize:
        cmd.insert(2, f"-fsanitize={sanitize}")
    if link_mode in ("kama", "both"):
        cmd.append(str(bdir / "libwky_kama.a"))
    if link_mode in ("absl", "both"):
        cmd.append(str(bdir / "libwky_absl.a"))
    if link_mode in ("kama", "absl", "both"):
        cmd.append(str(bdir / "libwky_col_alloc.a"))
    if link_mode == "conc":
        for stem in ("wky_concurrency", "wky_floor"):
            rt_obj = td / f"{stem}_{opt[1:]}.o"
            if not rt_obj.exists():
                cc_args = ["cc", "-std=c11", opt, "-pthread", "-I", str(ROOT / "src/runtime"),
                           "-c", str(ROOT / f"src/runtime/{stem}.c"), "-o", str(rt_obj)]
                if sanitize:
                    cc_args.insert(3, f"-fsanitize={sanitize}")
                cr = run_cmd(cc_args)
                assert cr.returncode == 0, f"{stem}.c compile failed:\n{cr.stderr}"
            cmd.append(str(rt_obj))
        cmd.append("-pthread")
    cmd.extend(["-o", str(exe)])
    lnk = run_cmd(cmd)
    assert lnk.returncode == 0, f"{name} ({opt}) link failed:\n{lnk.stderr}"
    ex = run_cmd([str(exe)])
    assert ex.returncode == 0, f"{name} ({opt}) exited {ex.returncode}:\n{ex.stdout}\n{ex.stderr}"
    return ex.stdout


def expect_fail(still: pathlib.Path, td: pathlib.Path, name: str, src: str,
                substr: str, flags=None):
    wky = td / f"{name}.wky"
    wky.write_text(src)
    cmd = [str(still), *(flags or ["--check"]), str(wky)]
    r = run_cmd(cmd)
    assert r.returncode != 0, f"{name} unexpectedly PASSED!\n{r.stdout}\n{r.stderr}"
    assert substr in r.stderr, f"{name} failed with wrong diagnostic (wanted {substr!r}):\n{r.stderr}"


def test_appendix_b_batch1(still: pathlib.Path, td: pathlib.Path):
    print("  [B.1] Wrapping/saturating ops, test blocks, local, mut/take loops...")
    src = """
pub fn i32 test_ops() {
    u8 a = 250;
    u8 ten = 10;
    u8 two = 2;
    u8 five = 5;
    u8 twenty = 20;
    u8 wa = a +% ten;
    u8 ws = two -% five;
    u8 wm = twenty *% twenty;
    u8 sa = a +| ten;
    u8 ss = two -| five;
    u8 sm = twenty *| twenty;
    if (wa != 4) { return 1; }
    if (ws != 253) { return 2; }
    if (wm != 144) { return 3; }
    if (sa != 255) { return 4; }
    if (ss != 0) { return 5; }
    if (sm != 255) { return 6; }
    // Literals must take operand width for wrapping/saturating ops (no i32 trap).
    u8 u200 = 200;
    u8 wl1 = u200 +% 100;
    u8 wl2 = 100 +% u200;
    u8 wl3 = u200 -% 250;
    u8 wl4 = u200 *% 2;
    u8 sl1 = u200 +| 100;
    if (wl1 != 44 || wl2 != 44 || wl3 != 206 || wl4 != 144 || sl1 != 255) { return 10; }

    local [4]u32 scratch = {1, 2, 3, 4};
    if (scratch[3] != 4) { return 7; }

    vec<u32> v = vec_new();
    vec_push(mut v, 10);
    vec_push(mut v, 20);
    vec_push(mut v, 30);
    for (mut u32 x in mut v) {
        x = x + 5;
    }
    if (v[0] != 15 || v[1] != 25 || v[2] != 35) { return 8; }

    u32 total = 0;
    for (take u32 y in take v) {
        total = total + y;
    }
    if (total != 75) { return 9; }
    return 0;
}

pub fn i32 main() {
    return test_ops();
}
"""
    compile_and_run_obj(still, td, "app_b1_O0", src, opt="-O0")
    compile_and_run_obj(still, td, "app_b1_O2", src, opt="-O2")

    test_src = """
test "wrap and sat" {
    u8 a = 250;
    u8 ten = 10;
    if ((a +% ten) != 4) {
        u32 z = 0;
        u32 t = 1 / z;
        println("{t}");
    }
    if ((a +| ten) != 255) {
        u32 z = 0;
        u32 t = 1 / z;
        println("{t}");
    }
}
"""
    tf = td / "app_b_test_block.wky"
    te = td / "app_b_test_block.bin"
    tf.write_text(test_src)
    r = run_cmd([str(still), "--test", "-o", str(te), str(tf)])
    assert r.returncode == 0, f"test block build failed:\n{r.stderr}"
    tr = run_cmd([str(te)])
    assert tr.returncode == 0, f"test block execution failed ({tr.returncode}):\n{tr.stdout}\n{tr.stderr}"

    expect_fail(still, td, "neg_local_escape", """
pub fn []u8 bad() {
    local [16]u8 buf = {0};
    return buf[0..4];
}
""", "local")
    expect_fail(still, td, "neg_take_reuse", """
pub fn u32 bad() {
    vec<u32> v = vec_new();
    vec_push(mut v, 1);
    u32 s = 0;
    for (take u32 x in take v) { s = s + x; }
    return v[0];
}
""", "moved")
    expect_fail(still, td, "neg_mut_loop_alias", """
pub fn void bad() {
    vec<u32> v = vec_new();
    vec_push(mut v, 1);
    for (mut u32 x in mut v) {
        x = x + 1;
        v.push(2);
    }
}
""", "borrow")


def test_appendix_b_entry_mut(still: pathlib.Path, td: pathlib.Path):
    print("  [B.2] with (mut m.entry(k, default) as c) on map_u64/bytes_map/ordered_map_u64...")
    src = f"""
import "{COL / 'map.wky'}";
import "{COL / 'ordered_map.wky'}";

pub fn i32 main() {{
    alloc_ctx ctx = match (col_ctx_new(1, 0, 0)) {{
        ok(c) => c,
        err(_) => {{ return 10; }}
    }};
    defer col_ctx_destroy(take ctx);

    map_u64 m = match (map_u64_new(mut ctx, 16, 1)) {{
        ok(v) => v,
        err(_) => {{ return 11; }}
    }};
    defer _ = map_u64_destroy(take m, mut ctx);
    with (mut m.entry(7, 10) as c) {{
        c = c + 5;
    }}
    with (mut m.entry(7, 99) as c2) {{
        c2 = c2 + 1;
    }}
    match (map_u64_get(m, 7)) {{
        ok(val) => {{ if (val != 16) {{ return 1; }} }}
        err(_) => {{ return 2; }}
    }}

    bytes_map bm = match (bytes_map_new(mut ctx, 16, 1)) {{
        ok(v) => v,
        err(_) => {{ return 12; }}
    }};
    defer _ = bytes_map_destroy(take bm, mut ctx);
    [3]u8 k = {{97, 98, 99}};
    with (mut bm.entry(k[0..3], 100) as bv) {{
        bv = bv + 23;
    }}
    match (bytes_map_get(bm, k[0..3])) {{
        ok(val) => {{ if (val != 123) {{ return 3; }} }}
        err(_) => {{ return 4; }}
    }}

    ordered_map_u64 om = match (ordered_map_new(mut ctx)) {{
        ok(v) => v,
        err(_) => {{ return 13; }}
    }};
    defer _ = ordered_map_destroy(take om, mut ctx);
    with (mut om.entry(42, 1) as ov) {{
        ov = ov + 41;
    }}
    match (ordered_map_get(om, 42)) {{
        ok(val) => {{ if (val != 42) {{ return 5; }} }}
        err(_) => {{ return 6; }}
    }}
    return 0;
}}
"""
    compile_and_run_obj(still, td, "app_b_entry_O0", src, opt="-O0", link_mode="both")
    compile_and_run_obj(still, td, "app_b_entry_O2", src, opt="-O2", link_mode="both")

    expect_fail(still, td, "neg_entry_alias", f"""
import "{COL / 'map.wky'}";
pub fn u64 bad() {{
    alloc_ctx ctx = match (col_ctx_new(1, 0, 0)) {{
        ok(c) => c,
        err(_) => {{ return 0; }}
    }};
    defer col_ctx_destroy(take ctx);
    map_u64 m = match (map_u64_new(mut ctx, 16, 1)) {{
        ok(v) => v,
        err(_) => {{ return 0; }}
    }};
    defer _ = map_u64_destroy(take m, mut ctx);
    with (mut m.entry(1, 0) as c) {{
        c = c + map_u64_count(m);
    }}
    return 0;
}}
""", "borrow")


def test_appendix_b_batch2(still: pathlib.Path, td: pathlib.Path):
    print("  [B.3] comptime N, @soa, lowercase wrappers, mutex/lock/when, par for...")
    src = """
struct FixedBuf<comptime u64 N> {
    [N]u8 data;
}

@soa
struct Particle {
    f32 x;
    f32 y;
}

struct Bank {
    u64 a;
    u64 b;
    u64 total;
}

pub fn void fill_slot(u64 i, mut [4]u64 out) {
    out[i] = i * 3 + 1;
}

pub fn i32 main() {
    FixedBuf<16> fb16 = { data: {0} };
    FixedBuf<32> fb32 = { data: {0} };
    fb16.data[15] = 7;
    fb32.data[31] = 9;
    if (fb16.data[15] != 7 || fb32.data[31] != 9) { return 1; }

    Particle pt = { x: 1.5, y: 2.5 };
    if (pt.x != 1.5 || pt.y != 2.5) { return 2; }

    heap<u64> h = heap(42);
    shared<u64> s = shared(11);
    frozen<u64> fr = freeze(take h);
    atomic<u64> at = atomic_new((u64)5);
    at.store(10);
    if (at.load() != 10) { return 3; }

    mutex<Bank> b1 = mutex_new(Bank { a: 50, b: 50, total: 100 });
    mutex<Bank> b2 = mutex_new(Bank { a: 20, b: 80, total: 100 });
    lock (b1 as x) {
        x.a = x.a - 10;
        x.b = x.b + 10;
    }
    lock (b1 as x, b2 as y) {
        x.a = x.a + 5;
        y.a = y.a - 5;
    }
    lock (b1 as x) when (x.a == 45) {
        x.total = x.a + x.b;
    }
    lock (b1 as x) {
        if (x.a != 45 || x.b != 60 || x.total != 105) { return 4; }
    }

    [4]u64 out = {0};
    par for (i in 0..4) {
        fill_slot(i, mut out);
    }
    if (out[0] != 1 || out[1] != 4 || out[2] != 7 || out[3] != 10) { return 5; }
    return 0;
}
"""
    compile_and_run_obj(still, td, "app_b2_O0", src, opt="-O0", link_mode="conc")
    compile_and_run_obj(still, td, "app_b2_O2", src, opt="-O2", link_mode="conc")

    expect_fail(still, td, "neg_freeze_shared", """
pub fn void bad() {
    shared<u64> s = shared(11);
    frozen<u64> fr = freeze(take s);
}
""", "cannot freeze non-thread-safe type")


def test_appendix_c(still: pathlib.Path, td: pathlib.Path):
    print("  [C.1] math_int, old(), spec fn = expr, sum_slice, push/prefix, trusted module, ok/err =>...")
    cases = [
        ("double_val", True, None, "spec fn math_int double_val(u32 x) = x + x;\n@no_abort\npub fn u32 twice(u32 x) requires x < 100 ensures return == double_val(x) { return x + x; }\n"),
        ("sum_slice_call", True, None, "@fuel(4)\nspec fn math_int sum_slice(seq<i32> s) decreases s.len = s.len == 0 ? 0 : s[0] + sum_slice(s[1..]);\n@no_abort\npub fn i32 test_sum() ensures sum_slice([1, 2, 3]) == 6 ensures return == 6 { return 6; }\n"),
        ("sum_slice_wrong_neg", False, "may be violated", "@fuel(4)\nspec fn math_int sum_slice(seq<i32> s) decreases s.len = s.len == 0 ? 0 : s[0] + sum_slice(s[1..]);\n@no_abort\npub fn i32 test_sum_bad() ensures sum_slice([1, 2, 3]) == 7 ensures return == 6 { return 6; }\n"),
        ("push_model", True, None, "spec fn seq<i32> push_model(seq<i32> s, i32 x) = s ++ [x];\n@no_abort\npub fn u64 check_seq(u64 a) requires a < 10 ensures push_model([], 7).len == 1 ensures push_model([], 7)[0] == 7 ensures return == a { return a; }\n"),
        ("push_model_wrong_neg", False, "may be violated", "spec fn seq<i32> push_model(seq<i32> s, i32 x) = s ++ [x];\n@no_abort\npub fn u64 check_seq_bad(u64 a) requires a < 10 ensures push_model([], 7)[0] == 8 ensures return == a { return a; }\n"),
        ("prefix_model", True, None, "spec fn seq<i32> prefix_model([4]i32 a, u64 i) = a[..i];\n@no_abort\npub fn i32 first4([4]i32 a) ensures prefix_model(a, 1)[0] == a[0] ensures return == a[0] { return a[0]; }\n"),
        ("trusted_module_direct", True, None, "trusted module clib {\n    @no_abort\n    extern fn i32 abs_c(i32 x) requires x != -2147483648 ensures return == (x < 0 ? -x : x);\n}\n@no_abort\npub fn i32 call_abs(i32 x) requires x >= -100 && x <= 100 ensures return >= 0 { return abs_c(x); }\n"),
        ("inc_check_old", True, None, "@no_abort\npub fn void inc_check(mut u32 x) requires x < 100 ensures x == old(x) + 1 { x = x + 1; }\n"),
        ("inc_check_neg", False, "may be violated", "@no_abort\npub fn void inc_wrong(mut u32 x) requires x < 100 ensures x == old(x) + 2 { x = x + 1; }\n"),
        ("bare_outcome_err", True, None, "@no_abort\npub fn i32 checked_sub_i32(u32 x) requires x < 100 ok => return == 0 err => return == 1 { if (x == 0) { return err(1); } return 0; }\n"),
        ("bare_outcome_neg", False, "may be violated", "@no_abort\npub fn i32 checked_sub_bad(u32 x) requires x < 100 ok => return == 0 err => return == 2 { if (x == 0) { return err(1); } return 0; }\n"),
        ("withdraw_i32", True, None, "struct Account { u64 balance; }\n@no_abort\npub fn i32 withdraw(mut Account a, u64 amount) ok => return == 0 && a.balance + amount == old(a.balance) err => return == 1 && a.balance == old(a.balance) { if (amount <= a.balance) { a.balance = a.balance - amount; return 0; } return err(1); }\n"),
        ("ternary_ensures", True, None, "@no_abort\npub fn i32 my_abs(i32 x) requires x > -1000 && x < 1000 ensures return == (x < 0 ? -x : x) { if (x < 0) { return -x; } return x; }\n"),
    ]
    for name, expect_pass, expect_sub, src in cases:
        p = td / f"c_{name}.wky"
        p.write_text(src)
        r = run_cmd([str(still), "--verify-contracts", "--no-vc-cache", "--check", str(p)])
        if expect_pass:
            assert r.returncode == 0, f"{name} failed unexpectedly:\n{r.stderr}"
        else:
            assert r.returncode != 0, f"{name} passed unexpectedly!"
            if expect_sub:
                assert expect_sub in r.stderr, f"{name} wrong stderr:\n{r.stderr}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("still", type=pathlib.Path)
    args = ap.parse_args()
    still = args.still.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        td = pathlib.Path(tmp)
        test_appendix_b_batch1(still, td)
        test_appendix_b_entry_mut(still, td)
        test_appendix_b_batch2(still, td)
        test_appendix_c(still, td)
    print("appendix-bc: ALL PASS")


if __name__ == "__main__":
    main()
