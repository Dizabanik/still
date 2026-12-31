#!/usr/bin/env python3
"""Phase 7 acceptance suite:
  - Spec features: seq<T>, exists, recursive spec fn with @fuel(N)
  - Core-only zero-heap layering (verified via nm symbol inspection)
  - core.{bits,numeric,mem,cursor,fmt,testing} native runtime tests
  - alloc.{allocator,arena,vec_buf,fmt_alloc} native runtime tests + exhaustive fault injection
  - std.{algo,text} extensions (scratch mergesort, binary search, utf8_concat_into, boundary slicing)
  - Appendix G compile-time negative controls (legacy arena, move/use-after-move, @noalloc, seq runtime ban)
  - Performance benchmark: direct heap vs fixed-buffer vs fresh arena vs reused arena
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


def run_check(td: pathlib.Path, name: str, src: str, flags=()):
    p = td / f"{name}.wky"
    p.write_text(src)
    cmd = [str(STILL), "--verify-contracts", "--no-vc-cache", *flags, "--check", str(p)]
    return subprocess.run(cmd, capture_output=True, text=True, env=ENV)


def run_native(td: pathlib.Path, name: str, src: str, opt="-O2"):
    p = td / f"{name}.wky"
    exe = td / f"{name}.bin"
    p.write_text(src)
    obj = td / f"{name}.o"
    r = subprocess.run([str(STILL), opt, "--emit-mir-obj", str(obj), str(p)],
                       capture_output=True, text=True, env=ENV)
    assert r.returncode == 0, f"{name} compile failed:\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
    cc = subprocess.run(["cc", opt, str(obj), "-o", str(exe)], capture_output=True, text=True)
    assert cc.returncode == 0, f"{name} link failed:\n{cc.stderr}"
    run = subprocess.run([str(exe)], capture_output=True, text=True)
    assert run.returncode == 0, f"{name} exited {run.returncode}:\nSTDOUT:\n{run.stdout}\nSTDERR:\n{run.stderr}"
    return run.stdout, exe.stat().st_size


def test_spec_features(td: pathlib.Path):
    print("  [7.2-spec] seq<T>, exists, recursive spec fn...")
    r = run_check(td, "seq_ok", """
pub fn void copy_seq(mut [16]u8 dst, [16]u8 src)
    ensures dst.contents == src.contents
{
    for (u64 i = 0; i < 16; i += 1) { dst[i] = src[i]; }
}
pub fn u8 seq_ops([8]u8 a)
    requires a.contents.len == 8 && a.contents.slice(2, 5).len == 3 && a.contents.slice(2, 5)[0] == 7
    ensures return == 7 && seq_push(seq_empty(), 42).len == 1 && seq_push(seq_empty(), 42)[0] == 42
{
    return a[2];
}
pub fn u8 seq_concat_ok([4]u8 a)
    ensures (a.contents.slice(0, 2) ++ a.contents.slice(2, 4)) == a.contents
{
    return a[0];
}
pub fn u8 exists_goal_ok(mut [8]u8 a)
    ensures exists(i in 0..8) a[i] == 42
{
    a[0] = 42;
    return a[0];
}
pub fn u8 exists_req_ok([8]u8 a)
    requires exists(i in 0..8) a[i] == 99
    ensures exists(j in 0..8) a[j] >= 50
{
    return a[0];
}
@fuel(6)
spec fn u64 sum_to(u64 n)
    decreases n
{
    if (n == 0) { return 0; }
    return n + sum_to(n - 1);
}
pub fn u64 use_rec_spec()
    ensures return == sum_to(5) && return == 15
{
    return 15;
}
pub fn i32 main() { return 0; }
""")
    assert r.returncode == 0, f"seq_ok failed:\n{r.stderr}"

    if HAS_STRICT:
        r_s = run_check(td, "seq_strict", """
pub fn void copy_large(mut [4096]u8 dst, [4096]u8 src)
    ensures dst.contents == src.contents
{
    for (u64 i = 0; i < 4096; i += 1) { dst[i] = src[i]; }
}
pub fn i32 main() { return 0; }
""", flags=["--strict-cert"])
        assert r_s.returncode == 0, f"seq_strict failed:\n{r_s.stderr}"

    # Negative: broken seq equality
    r_bad_seq = run_check(td, "seq_bad", """
pub fn void bad_copy(mut [8]u8 dst, [8]u8 src)
    ensures dst.contents == src.contents
{
    for (u64 i = 0; i < 7; i += 1) { dst[i] = src[i]; }
}
pub fn i32 main() { return 0; }
""")
    assert r_bad_seq.returncode != 0, "seq_bad unexpectedly passed"

    # Negative: seq OOB definedness
    r_oob = run_check(td, "seq_oob", """
pub fn u8 oob_s([8]u8 a)
    requires a.contents[10] == 0
    ensures return == 0
{ return a[0]; }
pub fn i32 main() { return 0; }
""")
    assert r_oob.returncode != 0, "seq_oob unexpectedly passed"

    # Negative: exists goal without witness
    r_bad_ex = run_check(td, "ex_bad", """
pub fn void no_hit(mut [8]u8 a)
    ensures exists(i in 0..8) a[i] == 42
{
    for (u64 i = 0; i < 8; i += 1) { a[i] = 0; }
}
pub fn i32 main() { return 0; }
""")
    assert r_bad_ex.returncode != 0, "ex_bad unexpectedly passed"

    # Negative: recursive spec fn exceeding @fuel(2)
    r_fuel = run_check(td, "fuel_bad", """
@fuel(2)
spec fn u64 sum_f(u64 n)
    decreases n
{
    if (n == 0) { return 0; }
    return n + sum_f(n - 1);
}
pub fn u64 use_f()
    ensures return == sum_f(5)
{ return 15; }
pub fn i32 main() { return 0; }
""")
    assert r_fuel.returncode != 0 and "fuel" in r_fuel.stderr, f"fuel_bad stderr: {r_fuel.stderr}"

    # Negative: seq != on identical sequences must fail
    r_ne_bad = run_check(td, "seq_ne_bad", """
pub fn void bad_ne(mut [8]u8 dst, [8]u8 src)
    ensures dst.contents != src.contents
{
    for (u64 i = 0; i < 8; i += 1) { dst[i] = src[i]; }
}
pub fn i32 main() { return 0; }
""")
    assert r_ne_bad.returncode != 0, "seq_ne_bad unexpectedly passed"

    # Positive: seq != (different lengths, differing element at 0, differing at k, requires)
    r_ne_ok = run_check(td, "seq_ne_ok", """
pub fn u8 ne_len([8]u8 a)
    ensures a.contents.slice(0, 2) != a.contents.slice(0, 3)
{ return a[0]; }
pub fn void ne_elem0(mut [8]u8 dst, [8]u8 src)
    requires src[0] == 0
    ensures dst.contents != src.contents
{ dst[0] = 1; }
pub fn void ne_elemk(mut [8]u8 dst, [8]u8 src, u64 k)
    requires k < 8 && src[k] == 0
    ensures dst.contents != src.contents
{ dst[k] = 1; }
pub fn u32 ne_req_deduce([4]u8 a, [4]u8 b)
    requires a.contents != b.contents && a.contents[0] == b.contents[0] && a.contents[1] == b.contents[1] && a.contents[2] == b.contents[2]
    ensures a.contents[3] != b.contents[3]
{ return 0; }
pub fn i32 main() { return 0; }
""")
    assert r_ne_ok.returncode == 0, f"seq_ne_ok failed:\n{r_ne_ok.stderr}"

    # Negative: seq<T> rejected in runtime code
    r_rt_seq = run_check(td, "rt_seq", """
pub fn seq<i32> bad_rt() { }
pub fn i32 main() { return 0; }
""")
    assert r_rt_seq.returncode != 0 and "seq<T>" in r_rt_seq.stderr, f"rt_seq stderr: {r_rt_seq.stderr}"


def test_core_zero_heap_symbols(td: pathlib.Path):
    print("  [7.1] Core-only zero-heap/zero-OS symbol check...")
    core_dir = ROOT / "lib/core"
    for name in ["bits.wky", "numeric.wky", "mem.wky", "cursor.wky", "fmt.wky", "testing.wky"]:
        obj = td / f"core_{name}.o"
        r = subprocess.run([str(STILL), "--emit-mir-obj", str(obj), str(core_dir / name)],
                           capture_output=True, text=True, env=ENV)
        assert r.returncode == 0, f"core/{name} obj emit failed:\n{r.stderr}"
        nm = subprocess.run(["nm", "-u", str(obj)], capture_output=True, text=True)
        assert nm.returncode == 0
        for forbidden in ["_malloc", "_free", "_calloc", "_realloc", "_fopen", "_fread", "_fwrite"]:
            assert forbidden not in nm.stdout.split(), f"core/{name} imports forbidden {forbidden}:\n{nm.stdout}"


def test_core_native(td: pathlib.Path):
    print("  [7.2] Core modules live native verification...")
    src = f"""
import "{ROOT}/lib/core/bits.wky";
import "{ROOT}/lib/core/numeric.wky";
import "{ROOT}/lib/core/mem.wky";
import "{ROOT}/lib/core/cursor.wky";
import core.fmt;
import "{ROOT}/lib/core/testing.wky";

fn bool fail_ge_37(u64 x) {{ return x >= 37; }}

pub fn i32 main() {{
    // bits
    if (!is_power_of_two_u64(1) || !is_power_of_two_u64(1024)) {{ return 1; }}
    if (is_power_of_two_u64(0) || is_power_of_two_u64(6)) {{ return 2; }}
    if (popcount_u64(0xF0F0000012340000) != 13) {{ return 3; }}
    if (clz_u64(0) != 64 || clz_u64(1) != 63) {{ return 4; }}
    if (ctz_u64(0) != 64 || ctz_u64(8) != 3) {{ return 5; }}
    if (next_power_of_two_u64(0) != 1 || next_power_of_two_u64(5) != 8) {{ return 6; }}
    if (next_power_of_two_u64(9223372036854775809) != 0) {{ return 7; }}
    if (rotl32(0x12345678, 8) != 0x34567812) {{ return 8; }}
    if (bswap32(0x11223344) != 0x44332211) {{ return 9; }}

    // numeric (incl. Appendix F.1 boundaries)
    u64 max_u64 = 18446744073709551615;
    i64 min_i64 = (-9223372036854775807) - 1;
    match checked_add_u64(max_u64, 1) {{ err(e) => match e {{ numeric_err.overflow => {{}}, else => {{ return 10; }} }}, else => {{ return 10; }} }}
    match checked_mul_u64(max_u64, 2) {{ err(e) => match e {{ numeric_err.overflow => {{}}, else => {{ return 11; }} }}, else => {{ return 11; }} }}
    match ceil_div_u64(10, 0) {{ err(e) => match e {{ numeric_err.div_by_zero => {{}}, else => {{ return 12; }} }}, else => {{ return 12; }} }}
    match ceil_div_u64(max_u64, 2) {{ ok(v) => {{ if (v != 9223372036854775808) {{ return 13; }} }}, else => {{ return 14; }} }}
    match align_up_u64(13, 8) {{ ok(v) => {{ if (v != 16) {{ return 15; }} }}, else => {{ return 16; }} }}
    match align_up_u64(13, 3) {{ err(e) => match e {{ numeric_err.invalid_alignment => {{}}, else => {{ return 17; }} }}, else => {{ return 17; }} }}
    match align_up_u64(max_u64, 8) {{ err(e) => match e {{ numeric_err.overflow => {{}}, else => {{ return 18; }} }}, else => {{ return 18; }} }}
    match checked_neg_i64(min_i64) {{ err(e) => match e {{ numeric_err.overflow => {{}}, else => {{ return 19; }} }}, else => {{ return 19; }} }}
    match abs_i64(min_i64) {{ ok(v) => {{ if (v != 9223372036854775808) {{ return 20; }} }}, else => {{ return 21; }} }}
    match checked_div_i64(min_i64, -1) {{ err(e) => match e {{ numeric_err.overflow => {{}}, else => {{ return 22; }} }}, else => {{ return 22; }} }}
    match mul_div_u64(max_u64, max_u64, max_u64) {{ ok(v) => {{ if (v != max_u64) {{ return 23; }} }}, else => {{ return 24; }} }}
    if (gcd_u64(48, 18) != 6) {{ return 25; }}
    if (isqrt_u64(max_u64) != 4294967295) {{ return 26; }}

    // mem (disjoint copy + overlapping move in both directions)
    [8]u8 a = {{1, 2, 3, 4, 5, 6, 7, 8}};
    [8]u8 b = {{0}};
    match mem_copy(mut b, 0, a, 0, 8) {{ ok(n) => {{ if (n != 8) {{ return 30; }} }}, else => {{ return 31; }} }}
    if (!mem_eq(a, b)) {{ return 32; }}
    // overlap forward shift right: b[2..6] = b[0..4] => {{1,2,1,2,3,4,7,8}}
    match mem_move(mut b, 2, 0, 4) {{ ok(n) => {{ if (n != 4) {{ return 33; }} }}, else => {{ return 34; }} }}
    if (b[2] != 1 || b[3] != 2 || b[4] != 3 || b[5] != 4 || b[6] != 7) {{ return 35; }}
    // overlap backward shift left: b[0..4] = b[2..6] => {{1,2,3,4,3,4,7,8}}
    match mem_move(mut b, 0, 2, 4) {{ ok(_) => {{}}, else => {{ return 36; }} }}
    if (b[0] != 1 || b[1] != 2 || b[2] != 3 || b[3] != 4) {{ return 37; }}
    match mem_find_byte(b, 7) {{ some(idx) => {{ if (idx != 6) {{ return 38; }} }}, none => {{ return 39; }} }}
    match mem_copy(mut b, 6, a, 0, 4) {{ err(e) => match e {{ mem_err.out_of_range => {{}}, else => {{ return 40; }} }}, else => {{ return 40; }} }}

    // cursor (Appendix G.4 worked example: base=16, cap=32, cursor=13, align=8 => pad=3)
    fixed_cursor c = cursor_init(16, 32);
    match cursor_alloc_aligned(mut c, 13, 1, 1) {{ ok(s) => {{ if (s.offset != 0 || s.pad != 0) {{ return 41; }} }}, else => {{ return 42; }} }}
    match cursor_alloc_aligned(mut c, 17, 1, 8) {{ err(e) => match e {{ cursor_err.exhausted => {{}}, else => {{ return 43; }} }}, else => {{ return 43; }} }}
    if (c.cursor != 13) {{ return 44; }}
    match cursor_alloc_aligned(mut c, 16, 1, 8) {{ ok(s) => {{ if (s.offset != 16 || s.pad != 3 || c.cursor != 32) {{ return 45; }} }}, else => {{ return 46; }} }}
    match cursor_alloc_aligned(mut c, 0, 8, 8) {{ ok(s) => {{ if (s.len != 0) {{ return 47; }} }}, else => {{ return 48; }} }}
    match cursor_alloc_aligned(mut c, max_u64, 2, 1) {{ err(e) => match e {{ cursor_err.size_overflow => {{}}, else => {{ return 49; }} }}, else => {{ return 49; }} }}
    match cursor_alloc_aligned(mut c, 1, 1, 3) {{ err(e) => match e {{ cursor_err.invalid_alignment => {{}}, else => {{ return 50; }} }}, else => {{ return 50; }} }}
    fixed_cursor c_empty = cursor_init(3, 0);
    match cursor_alloc_aligned(mut c_empty, 1, 1, 1) {{ err(e) => match e {{ cursor_err.exhausted => {{}}, else => {{ return 51; }} }}, else => {{ return 51; }} }}

    // fmt (core bounded formatter: exact fit, short buffer, invalid format)
    [6]u8 pat = {{118, 61, 123, 117, 125, 33}}; // "v={{u}}!"
    [1]u8 s_empty = {{0}};
    [6]u8 exact_buf = {{0}};
    match fmt_format_into(mut exact_buf, pat, 123, s_empty) {{
        ok(o) => {{
            if (!o.ok_fit || o.written != 6 || o.required != 6) {{ return 60; }}
            if (exact_buf[2] != 49 || exact_buf[3] != 50 || exact_buf[4] != 51) {{ return 61; }}
        }},
        err(_) => {{ return 62; }}
    }}
    [4]u8 short_buf = {{0}};
    match fmt_format_into(mut short_buf, pat, 123, s_empty) {{
        ok(o) => {{
            if (o.ok_fit || o.written != 4 || o.required != 6) {{ return 63; }}
            if (short_buf[0] != 118 || short_buf[1] != 61 || short_buf[2] != 49 || short_buf[3] != 50) {{ return 64; }}
        }},
        err(_) => {{ return 65; }}
    }}
    [3]u8 bad_pat = {{123, 122, 125}}; // "{{z}}"
    match fmt_format_into(mut exact_buf, bad_pat, 0, s_empty) {{
        err(e) => match e {{ fmt_err.invalid_format => {{}}, else => {{ return 66; }} }},
        else => {{ return 66; }}
    }}

    // testing
    test_rng r1 = rng_seed(42);
    test_rng r2 = rng_seed(42);
    if (rng_next_u64(mut r1) != rng_next_u64(mut r2)) {{ return 70; }}
    shrink_result sr = shrink_u64(100000, fail_ge_37);
    if (!sr.found || sr.value != 37) {{ return 71; }}
    return 0;
}}
"""
    run_native(td, "core_native", src)


def test_alloc_arena_and_fault_injection(td: pathlib.Path):
    print("  [7.3-7.4] Allocators, pool, debug adapter, arenas, exhaustive fault injection...")
    src = f"""
import "{ROOT}/lib/alloc/allocator.wky";
import "{ROOT}/lib/alloc/arena.wky";
import "{ROOT}/lib/alloc/vec_buf.wky";
import "{ROOT}/lib/alloc/fmt_alloc.wky";

pub fn i32 main() {{
    // 1. fixed_buf_provider: reset blocked while client live, generation bump rejects stale handle
    fixed_buf_provider fp = fixed_provider_init(10, 16, 64);
    alloc_handle fh = match fixed_alloc_bytes(mut fp, 16, 1, 8) {{
        ok(h) => h,
        err(_) => {{ return 1; }}
    }};
    match fixed_reset(mut fp) {{ err(e) => match e {{ alloc_err.still_in_use => {{}}, else => {{ return 2; }} }}, else => {{ return 2; }} }}
    match fixed_release_client(mut fp, mut fh) {{ ok(_) => {{}}, else => {{ return 3; }} }}
    match fixed_reset(mut fp) {{ ok(_) => {{}}, else => {{ return 4; }} }}
    alloc_handle stale = alloc_handle{{
        provider_id: 10, generation: 1, ptr_addr: 0, offset: 0, len: 16, align: 8, valid: true
    }};
    match fixed_release_client(mut fp, mut stale) {{ err(e) => match e {{ alloc_err.mismatched_provider => {{}}, else => {{ return 5; }} }}, else => {{ return 5; }} }}

    // 2. pool_provider: exhaust, double-free, stale handle after slot reuse
    pool_provider pool = match pool_init(20, 2, 16) {{
        ok(p) => p,
        err(_) => {{ return 10; }}
    }};
    pool_handle p1 = match pool_alloc_slot(mut pool) {{ ok(h) => h, err(_) => {{ return 11; }} }};
    pool_handle p2 = match pool_alloc_slot(mut pool) {{ ok(h) => h, err(_) => {{ return 12; }} }};
    match pool_alloc_slot(mut pool) {{ err(e) => match e {{ alloc_err.out_of_memory => {{}}, else => {{ return 13; }} }}, else => {{ return 13; }} }}
    pool_handle p1_dup = p1;
    match pool_free_slot(mut pool, mut p1) {{ ok(_) => {{}}, else => {{ return 14; }} }}
    match pool_free_slot(mut pool, mut p1_dup) {{ err(e) => match e {{ alloc_err.double_free => {{}}, else => {{ return 15; }} }}, else => {{ return 15; }} }}
    pool_handle p3 = match pool_alloc_slot(mut pool) {{ ok(h) => h, err(_) => {{ return 16; }} }};
    if (p3.generation <= p1_dup.generation) {{ return 17; }}
    match pool_free_slot(mut pool, mut p2) {{ ok(_) => {{}}, else => {{ return 18; }} }}
    match pool_free_slot(mut pool, mut p3) {{ ok(_) => {{}}, else => {{ return 19; }} }}
    if (pool.stats.live_bytes != 0) {{ return 20; }}

    // 3. debug_adapter: leak, double-free, mismatched-layout detection
    debug_adapter dbg = debug_adapter_init(30);
    match debug_record_alloc(mut dbg, 4096, 64, 8, 1) {{ ok(_) => {{}}, else => {{ return 21; }} }}
    match debug_record_free(mut dbg, 4096, 32, 8) {{ err(e) => match e {{ alloc_err.invalid_free => {{}}, else => {{ return 22; }} }}, else => {{ return 22; }} }}
    if (debug_check_leaks(mut dbg) != 1) {{ return 23; }}
    match debug_record_free(mut dbg, 4096, 64, 8) {{ ok(_) => {{}}, else => {{ return 24; }} }}
    match debug_record_free(mut dbg, 4096, 64, 8) {{ err(e) => match e {{ alloc_err.double_free => {{}}, else => {{ return 25; }} }}, else => {{ return 25; }} }}
    if (debug_check_leaks(mut dbg) != 0) {{ return 26; }}

    // 4. heap_provider: align > 16 rejected, normal alloc/free, double-free rejected
    heap_provider hp = heap_provider_init(40);
    match heap_alloc_bytes(mut hp, 16, 1, 64) {{ err(e) => match e {{ alloc_err.invalid_layout => {{}}, else => {{ return 27; }} }}, else => {{ return 27; }} }}
    alloc_handle hh = match heap_alloc_bytes(mut hp, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 28; }} }};
    match heap_free_handle(mut hp, mut hh) {{ ok(_) => {{}}, else => {{ return 29; }} }}
    if (hp.stats.live_bytes != 0 || hp.stats.reserved_bytes != 0) {{ return 30; }}

    // 5. arena_grow: growth preserves old block address & contents; reset plateaus reserved bytes; free_all releases all
    arena_grow ar = arena_new_heap(50, 8192, 128);
    u64 first_reserved = 0;
    for (u64 job = 0; job < 10; job += 1) {{
        alloc_handle a1 = match arena_grow_alloc(mut ar, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 31; }} }};
        unsafe {{
            u8* ptr1 = (u8*)a1.ptr_addr;
            ptr1[0] = 0xA5;
        }}
        alloc_handle a2 = match arena_grow_alloc(mut ar, 256, 1, 8) {{ ok(h) => h, err(_) => {{ return 32; }} }};
        // Earlier allocation must survive growth in its own stable block!
        unsafe {{
            u8* ptr1_chk = (u8*)a1.ptr_addr;
            if (ptr1_chk[0] != 0xA5) {{ return 33; }}
        }}
        // Appendix G promotes resetting `ar` while `a1`/`a2` are live to a compile-time error
        // (verified in phase8-collections); keep runtime StillInUse guard checked separately below.
        match arena_grow_end_client(mut ar, mut a1) {{ ok(_) => {{}}, else => {{ return 35; }} }}
        match arena_grow_end_client(mut ar, mut a2) {{ ok(_) => {{}}, else => {{ return 36; }} }}
        ar.live_clients = 1;
        match arena_grow_reset(mut ar) {{ err(e) => match e {{ alloc_err.still_in_use => {{}}, else => {{ return 34; }} }}, else => {{ return 34; }} }}
        ar.live_clients = 0;
        match arena_grow_reset(mut ar) {{ ok(_) => {{}}, else => {{ return 37; }} }}
        if (job == 0) {{ first_reserved = ar.stats.reserved_bytes; }}
        else if (ar.stats.reserved_bytes != first_reserved) {{ return 38; }}
    }}
    // Hard limit exceeded leaves arena intact
    match arena_grow_alloc(mut ar, 16384, 1, 8) {{ err(e) => match e {{ alloc_err.limit_exceeded => {{}}, else => {{ return 39; }} }}, else => {{ return 39; }} }}
    match arena_grow_reset_free_all(mut ar) {{ ok(_) => {{}}, else => {{ return 40; }} }}
    if (ar.stats.reserved_bytes != 0 || ar.block_count != 0) {{ return 41; }}
    match arena_grow_destroy(take ar) {{ ok(_) => {{}}, else => {{ return 42; }} }}

    // 6. Exhaustive fault injection across every allocation site of alloc_byte_vec growth
    for (u64 fail_site = 1; fail_site <= 4; fail_site += 1) {{
        counting_fail_adapter ad = adapter_init(60, fail_site, 0);
        alloc_byte_vec v = byte_vec_new(60);
        [16]u8 seed = {{10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25}};
        match byte_vec_append_checked(mut v, seed, mut ad) {{
            ok(_) => {{
                match byte_vec_push_checked(mut v, 99, mut ad) {{
                    ok(_) => {{
                        if (v.len != 17) {{ byte_vec_destroy(take v, mut ad); return 50; }}
                    }},
                    err(e) => match e {{
                        alloc_err.out_of_memory => {{
                            // Failed growth MUST preserve old prefix and length intact!
                            if (v.len != 16) {{ byte_vec_destroy(take v, mut ad); return 51; }}
                            match byte_vec_get(v, 15) {{
                                ok(val) => {{ if (val != 25) {{ byte_vec_destroy(take v, mut ad); return 52; }} }},
                                err(_) => {{ byte_vec_destroy(take v, mut ad); return 53; }}
                            }}
                        }},
                        else => {{ byte_vec_destroy(take v, mut ad); return 54; }}
                    }}
                }}
            }},
            err(e) => match e {{
                alloc_err.out_of_memory => {{
                    if (v.len != 0 || v.ptr_addr != 0) {{ byte_vec_destroy(take v, mut ad); return 55; }}
                }},
                else => {{ byte_vec_destroy(take v, mut ad); return 56; }}
            }}
        }}
        byte_vec_destroy(take v, mut ad);
        if (ad.stats.live_bytes != 0 || ad.stats.reserved_bytes != 0) {{ return 57; }}
    }}

    // 7. fmt_format_in streaming > 256 bytes (600 bytes)
    [600]u8 big_s = {{0}};
    for (u64 i = 0; i < 600; i += 1) {{ big_s[i] = 65; }} // 'A' * 600
    [5]u8 sp = {{91, 123, 115, 125, 93}}; // "[{{s}}]"
    counting_fail_adapter fad = adapter_init(70, 0, 0);
    alloc_byte_vec formatted = match fmt_format_in(70, mut fad, sp, 0, big_s) {{
        ok(b) => move(b),
        err(_) => {{ return 60; }}
    }};
    if (formatted.len != 602) {{ byte_vec_destroy(take formatted, mut fad); return 61; }}
    match byte_vec_get(formatted, 0) {{ ok(c) => {{ if (c != 91) {{ byte_vec_destroy(take formatted, mut fad); return 62; }} }}, err(_) => {{ return 63; }} }}
    match byte_vec_get(formatted, 600) {{ ok(c) => {{ if (c != 65) {{ byte_vec_destroy(take formatted, mut fad); return 64; }} }}, err(_) => {{ return 65; }} }}
    match byte_vec_get(formatted, 601) {{ ok(c) => {{ if (c != 93) {{ byte_vec_destroy(take formatted, mut fad); return 66; }} }}, err(_) => {{ return 67; }} }}
    byte_vec_destroy(take formatted, mut fad);
    if (fad.stats.live_bytes != 0) {{ return 68; }}

    // 8. Generic alloc_vec<T>: u32, struct Point, pop, set, append, fault injection
    counting_fail_adapter uad = adapter_init(80, 0, 0);
    alloc_vec<u32> uv = alloc_vec<u32>.new(80);
    [3]u32 more = {{100, 200, 300}};
    match alloc_vec_push(mut uv, (u32)11, mut uad) {{ ok(_) => {{}}, err(_) => {{ return 70; }} }}
    match alloc_vec_append(mut uv, more, mut uad) {{ ok(_) => {{}}, err(_) => {{ return 71; }} }}
    if (uv.len != 4) {{ alloc_vec_destroy(take uv, mut uad); return 72; }}
    match alloc_vec_set(mut uv, 2, (u32)222) {{ ok(_) => {{}}, err(_) => {{ return 73; }} }}
    match alloc_vec_get(uv, 2) {{ ok(v) => {{ if (v != 222) {{ return 74; }} }}, err(_) => {{ return 75; }} }}
    match alloc_vec_pop(mut uv) {{ ok(v) => {{ if (v != 300) {{ return 76; }} }}, err(_) => {{ return 77; }} }}
    alloc_vec_destroy(take uv, mut uad);
    if (uad.stats.live_bytes != 0 || uad.stats.reserved_bytes != 0) {{ return 78; }}

    // fault-inject alloc_vec<u64> growth failure preserving prefix
    counting_fail_adapter ufad = adapter_init(81, 2, 0);
    alloc_vec<u64> fv = alloc_vec<u64>.new(81);
    for (u64 i = 0; i < 8; i += 1) {{
        match alloc_vec_push(mut fv, i * 10, mut ufad) {{ ok(_) => {{}}, err(_) => {{ return 79; }} }}
    }}
    match alloc_vec_push(mut fv, (u64)999, mut ufad) {{
        err(e) => match e {{ alloc_err.out_of_memory => {{}}, else => {{ return 80; }} }},
        ok(_) => {{ return 81; }}
    }}
    if (fv.len != 8) {{ alloc_vec_destroy(take fv, mut ufad); return 82; }}
    match alloc_vec_get(fv, 7) {{ ok(v) => {{ if (v != 70) {{ return 83; }} }}, err(_) => {{ return 84; }} }}
    alloc_vec_destroy(take fv, mut ufad);
    if (ufad.stats.live_bytes != 0) {{ return 85; }}
    return 0;
}}
"""
    run_native(td, "alloc_native", src)


def test_cross_task_arena_borrowing(td: pathlib.Path):
    print("  [7.4-conc] Scoped cross-task arena borrowing (positive + TSan + negatives)...")
    pos_src = f"""
import "{ROOT}/lib/alloc/arena.wky";

fn i32 arena_worker(mut arena_buf ab) {{
    match arena_buf_alloc_aligned(mut ab, 32, 1, 8) {{
        ok(h) => {{
            alloc_handle hh = h;
            match arena_buf_end_client(mut ab, mut hh) {{
                ok(_) => {{ return 0; }},
                err(_) => {{ return 2; }}
            }}
        }},
        err(_) => {{ return 1; }}
    }}
}}

pub fn i32 main() {{
    arena_buf parent = arena_from_buffer(99, 64, 512);
    arena_buf_pair pair = match arena_buf_split(mut parent, 256) {{
        ok(p) => move(p),
        err(_) => {{ return 10; }}
    }};
    arena_buf left = move(pair.left);
    arena_buf right = move(pair.right);
    // Parent reset is blocked while split children exist.
    match arena_buf_reset(mut parent) {{
        err(e) => match e {{ alloc_err.still_in_use => {{}}, else => {{ return 11; }} }},
        ok(_) => {{ return 11; }}
    }}
    tasks {{
        go arena_worker(mut left);
        go arena_worker(mut right);
    }}
    match arena_buf_reclaim_split(mut parent, take left, take right) {{
        ok(_) => {{}},
        err(_) => {{ return 12; }}
    }}
    if (parent.stats.alloc_calls != 2) {{ return 13; }}
    match arena_buf_reset(mut parent) {{
        ok(_) => {{}},
        err(_) => {{ return 14; }}
    }}
    return 0;
}}
"""
    wf = td / "xtask_arena.wky"
    of = td / "xtask_arena.o"
    exe = td / "xtask_arena.bin"
    wf.write_text(pos_src)
    r = subprocess.run([str(STILL), "--check-concurrency", "--sanitize-thread", "-O2",
                        "--emit-mir-obj", str(of), str(wf)], capture_output=True, text=True, env=ENV)
    assert r.returncode == 0, f"xtask_arena compile failed:\n{r.stderr}"
    cc_bin = "/usr/bin/clang" if sys.platform == "darwin" else "clang"
    # TSan uses the atomic builtin instead of the x86 cmpxchg16b assembly.
    atomic_libs = ["-latomic"] if sys.platform.startswith("linux") else []
    cc = subprocess.run([cc_bin, "-fsanitize=thread", "-O2", "-pthread",
                         f"-I{ROOT / 'src/runtime'}",
                         str(of),
                         str(ROOT / "src/runtime/wky_concurrency.c"),
                         str(ROOT / "src/runtime/wky_floor.c"),
                         *atomic_libs, "-o", str(exe)],
                        capture_output=True, text=True)
    assert cc.returncode == 0, f"xtask_arena link failed:\n{cc.stderr}"
    run = subprocess.run([str(exe)], capture_output=True, text=True)
    assert run.returncode == 0, f"xtask_arena TSan run failed (rc={run.returncode}):\n{run.stderr}"

    # Negative 1: mut/mut sharing of one ArenaBuf across sibling tasks
    r1 = run_check(td, "xtask_neg_mutmut", f"""
import "{ROOT}/lib/alloc/arena.wky";
fn i32 w(mut arena_buf ab) {{ return 0; }}
pub fn i32 main() {{
    arena_buf a = arena_from_buffer(1, 64, 256);
    tasks {{ go w(mut a); go w(mut a); }}
    return 0;
}}
""", flags=["--check-concurrency"])
    assert r1.returncode != 0 and "mut/mut" in r1.stderr, r1.stderr

    # Negative 2: mut/read sharing of one ArenaBuf across sibling tasks
    r2 = run_check(td, "xtask_neg_mutread", f"""
import "{ROOT}/lib/alloc/arena.wky";
fn i32 ww(mut arena_buf ab) {{ return 0; }}
fn i32 wr(arena_buf ab) {{ return 0; }}
pub fn i32 main() {{
    arena_buf a = arena_from_buffer(1, 64, 256);
    tasks {{ go ww(mut a); go wr(a); }}
    return 0;
}}
""", flags=["--check-concurrency"])
    assert r2.returncode != 0 and "mut/read" in r2.stderr, r2.stderr

    # Negative 3: parent resets ArenaBuf while child task holds read borrow before join
    r3 = run_check(td, "xtask_neg_reset", f"""
import "{ROOT}/lib/alloc/arena.wky";
fn i32 wr(arena_buf ab) {{ return 0; }}
pub fn i32 main() {{
    arena_buf a = arena_from_buffer(1, 64, 256);
    tasks {{
        go wr(a);
        match arena_buf_reset(mut a) {{ ok(_) => {{}}, err(_) => {{}} }}
    }}
    return 0;
}}
""", flags=["--check-concurrency"])
    assert r3.returncode != 0 and "before scope join" in r3.stderr, r3.stderr

    # Negative 4: parent reads ArenaBuf while child task holds mut borrow before join
    r4 = run_check(td, "xtask_neg_read", f"""
import "{ROOT}/lib/alloc/arena.wky";
fn i32 ww(mut arena_buf ab) {{ return 0; }}
pub fn i32 main() {{
    arena_buf a = arena_from_buffer(1, 64, 256);
    tasks {{
        go ww(mut a);
        u64 g = a.generation;
    }}
    return 0;
}}
""", flags=["--check-concurrency"])
    assert r4.returncode != 0 and "before scope join" in r4.stderr, r4.stderr


def test_std_clients(td: pathlib.Path):
    print("  [7.5] std.algo scratch mergesort/binary_search + std.text utf8_concat_into...")
    src = f"""
import "{ROOT}/lib/std/algo.wky";
import std.text;

pub fn i32 main() {{
    [40]i64 vals = {{0}};
    [40]i64 scratch = {{0}};
    for (i64 i = 0; i < 40; i += 1) {{ vals[i] = 40 - i; }}
    [10]i64 tiny = {{0}};
    match std_algo_mergesort_with_scratch(mut vals, mut tiny) {{
        err(e) => match e {{ algo_err.scratch_too_small => {{}}, else => {{ return 1; }} }},
        ok(_) => {{ return 1; }}
    }}
    if (vals[0] != 40) {{ return 2; }} // untouched on error
    match std_algo_mergesort_with_scratch(mut vals, mut scratch) {{
        ok(_) => {{}},
        err(_) => {{ return 3; }}
    }}
    if (!std_algo_is_sorted(vals)) {{ return 4; }}
    match std_algo_binary_search(vals, (i64)17) {{
        some(idx) => {{ if (idx != 16) {{ return 5; }} }},
        none => {{ return 6; }}
    }}
    match std_algo_binary_search(vals, (i64)99) {{
        none => {{}},
        some(_) => {{ return 7; }}
    }}

    // UTF-8 core slice & concat_into (2-byte 'é' = 0xC3 0xA9)
    [4]u8 utf = {{97, 195, 169, 98}}; // "aéb"
    match utf8_codepoint_count_bytes(utf) {{ ok(c) => {{ if (c != 3) {{ return 10; }} }}, err(_) => {{ return 11; }} }}
    match utf8_slice_checked(utf, 1, 3) {{ ok(s) => {{ if (s.len != 2) {{ return 12; }} }}, err(_) => {{ return 13; }} }}
    match utf8_slice_checked(utf, 2, 4) {{ err(e) => match e {{ text_err.invalid_utf8 => {{}}, else => {{ return 14; }} }}, else => {{ return 14; }} }}
    [8]u8 dst = {{0}};
    match utf8_concat_into(mut dst, utf, utf) {{ ok(n) => {{ if (n != 8) {{ return 15; }} }}, err(_) => {{ return 16; }} }}
    [7]u8 short_d = {{0}};
    match utf8_concat_into(mut short_d, utf, utf) {{ err(e) => match e {{ text_err.out_of_range => {{}}, else => {{ return 17; }} }}, else => {{ return 17; }} }}
    return 0;
}}
"""
    run_native(td, "std_clients", src)


def test_appendix_g_negative_controls(td: pathlib.Path):
    print("  [G.5] Appendix G compile-time negative controls...")
    # 1. Legacy built-in `arena` type stays rejected
    r_leg = run_check(td, "neg_legacy_arena", """
pub fn i32 main() { arena a; return 0; }
""")
    assert r_leg.returncode != 0 and "legacy `arena` type has been removed" in r_leg.stderr, r_leg.stderr

    # 2. Use-after-destroy (move) on unique struct ArenaGrow
    r_uam = run_check(td, "neg_uam", f"""
import "{ROOT}/lib/alloc/arena.wky";
pub fn i32 main() {{
    arena_grow a = arena_new_heap(1, 4096, 128);
    match arena_grow_destroy(take a) {{ ok(_) => {{}}, err(_) => {{}} }}
    match arena_grow_reset(mut a) {{ ok(_) => {{}}, err(_) => {{}} }}
    return 0;
}}
""")
    assert r_uam.returncode != 0, f"neg_uam unexpectedly passed"

    # 3. @noalloc calling heap-allocating arena_new_heap
    r_na = run_check(td, "neg_noalloc_arena", f"""
import "{ROOT}/lib/alloc/arena.wky";
@noalloc
pub fn void bad() {{
    arena_grow a = arena_new_heap(1, 4096, 128);
    match arena_grow_destroy(take a) {{ ok(_) => {{}}, err(_) => {{}} }}
}}
pub fn i32 main() {{ return 0; }}
""")
    assert r_na.returncode != 0 and "@noalloc" in r_na.stderr, r_na.stderr

    # 4. Returning slice view into local buffer
    r_esc = run_check(td, "neg_esc", """
pub fn []u8 bad() {
    [16]u8 local = {0};
    return local[0..4];
}
pub fn i32 main() { return 0; }
""")
    assert r_esc.returncode != 0, "neg_esc unexpectedly passed"


def run_benchmark(td: pathlib.Path):
    print("  [7.6] Performance benchmark (direct heap vs fixed-buf vs fresh vs reused arena)...")
    src = f"""
import "{ROOT}/lib/alloc/allocator.wky";
import "{ROOT}/lib/alloc/arena.wky";

extern "c" fn i64 clock();

fn i64 now_ticks() {{
    unsafe {{ return clock(); }}
}}

pub fn i32 main() {{
    u64 jobs = 20000;
    u64 checksum = 0;

    // (a) Direct heap_provider per request
    i64 t0 = now_ticks();
    heap_provider hp = heap_provider_init(1);
    for (u64 j = 0; j < jobs; j += 1) {{
        alloc_handle h1 = match heap_alloc_bytes(mut hp, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 1; }} }};
        alloc_handle h2 = match heap_alloc_bytes(mut hp, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 1; }} }};
        alloc_handle h3 = match heap_alloc_bytes(mut hp, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 1; }} }};
        alloc_handle h4 = match heap_alloc_bytes(mut hp, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 1; }} }};
        checksum += h1.len + h2.len + h3.len + h4.len;
        match heap_free_handle(mut hp, mut h1) {{ ok(_) => {{}}, err(_) => {{ return 1; }} }}
        match heap_free_handle(mut hp, mut h2) {{ ok(_) => {{}}, err(_) => {{ return 1; }} }}
        match heap_free_handle(mut hp, mut h3) {{ ok(_) => {{}}, err(_) => {{ return 1; }} }}
        match heap_free_handle(mut hp, mut h4) {{ ok(_) => {{}}, err(_) => {{ return 1; }} }}
    }}
    i64 t1 = now_ticks();

    // (b) Fixed-buffer arena_buf
    arena_buf ab = arena_from_buffer(2, 64, 512);
    for (u64 j = 0; j < jobs; j += 1) {{
        alloc_handle h1 = match arena_buf_alloc_aligned(mut ab, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 2; }} }};
        alloc_handle h2 = match arena_buf_alloc_aligned(mut ab, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 2; }} }};
        alloc_handle h3 = match arena_buf_alloc_aligned(mut ab, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 2; }} }};
        alloc_handle h4 = match arena_buf_alloc_aligned(mut ab, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 2; }} }};
        checksum += h1.len + h2.len + h3.len + h4.len;
        match arena_buf_end_client(mut ab, mut h1) {{ ok(_) => {{}}, err(_) => {{ return 2; }} }}
        match arena_buf_end_client(mut ab, mut h2) {{ ok(_) => {{}}, err(_) => {{ return 2; }} }}
        match arena_buf_end_client(mut ab, mut h3) {{ ok(_) => {{}}, err(_) => {{ return 2; }} }}
        match arena_buf_end_client(mut ab, mut h4) {{ ok(_) => {{}}, err(_) => {{ return 2; }} }}
        match arena_buf_reset(mut ab) {{ ok(_) => {{}}, err(_) => {{ return 2; }} }}
    }}
    i64 t2 = now_ticks();

    // (c) Fresh arena_grow per job
    u64 fresh_res = 0;
    for (u64 j = 0; j < jobs; j += 1) {{
        arena_grow ag = arena_new_heap(3, 4096, 512);
        alloc_handle h1 = match arena_grow_alloc(mut ag, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 3; }} }};
        alloc_handle h2 = match arena_grow_alloc(mut ag, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 3; }} }};
        alloc_handle h3 = match arena_grow_alloc(mut ag, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 3; }} }};
        alloc_handle h4 = match arena_grow_alloc(mut ag, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 3; }} }};
        checksum += h1.len + h2.len + h3.len + h4.len;
        fresh_res = ag.stats.peak_reserved_bytes;
        match arena_grow_end_client(mut ag, mut h1) {{ ok(_) => {{}}, err(_) => {{ return 3; }} }}
        match arena_grow_end_client(mut ag, mut h2) {{ ok(_) => {{}}, err(_) => {{ return 3; }} }}
        match arena_grow_end_client(mut ag, mut h3) {{ ok(_) => {{}}, err(_) => {{ return 3; }} }}
        match arena_grow_end_client(mut ag, mut h4) {{ ok(_) => {{}}, err(_) => {{ return 3; }} }}
        match arena_grow_destroy(take ag) {{ ok(_) => {{}}, err(_) => {{ return 3; }} }}
    }}
    i64 t3 = now_ticks();

    // (d) Reused arena_grow across jobs
    arena_grow rg = arena_new_heap(4, 4096, 512);
    for (u64 j = 0; j < jobs; j += 1) {{
        alloc_handle h1 = match arena_grow_alloc(mut rg, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 4; }} }};
        alloc_handle h2 = match arena_grow_alloc(mut rg, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 4; }} }};
        alloc_handle h3 = match arena_grow_alloc(mut rg, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 4; }} }};
        alloc_handle h4 = match arena_grow_alloc(mut rg, 64, 1, 8) {{ ok(h) => h, err(_) => {{ return 4; }} }};
        checksum += h1.len + h2.len + h3.len + h4.len;
        match arena_grow_end_client(mut rg, mut h1) {{ ok(_) => {{}}, err(_) => {{ return 4; }} }}
        match arena_grow_end_client(mut rg, mut h2) {{ ok(_) => {{}}, err(_) => {{ return 4; }} }}
        match arena_grow_end_client(mut rg, mut h3) {{ ok(_) => {{}}, err(_) => {{ return 4; }} }}
        match arena_grow_end_client(mut rg, mut h4) {{ ok(_) => {{}}, err(_) => {{ return 4; }} }}
        match arena_grow_reset(mut rg) {{ ok(_) => {{}}, err(_) => {{ return 4; }} }}
    }}
    i64 t4 = now_ticks();
    u64 reused_res = rg.stats.peak_reserved_bytes;
    u64 reused_blocks = rg.block_count;
    match arena_grow_destroy(take rg) {{ ok(_) => {{}}, err(_) => {{ return 4; }} }}

    i64 d_heap = t1 - t0;
    i64 d_fixed = t2 - t1;
    i64 d_fresh = t3 - t2;
    i64 d_reused = t4 - t3;
    u64 heap_calls = hp.stats.alloc_calls;
    u64 fixed_calls = ab.stats.alloc_calls;
    println("bench_us heap={{d_heap}} fixed={{d_fixed}} fresh_arena={{d_fresh}} reused_arena={{d_reused}} heap_calls={{heap_calls}} fixed_calls={{fixed_calls}} fresh_res={{fresh_res}} reused_res={{reused_res}} reused_blocks={{reused_blocks}} checksum={{checksum}}");
    return checksum == 20480000 ? 0 : 9;
}}
"""
    out, binsz = run_native(td, "phase7_bench", src, opt="-O3")
    print(f"    {out.strip()} bin_bytes={binsz}")


def main():
    with tempfile.TemporaryDirectory(prefix="wky_p7_") as tmp:
        td = pathlib.Path(tmp)
        test_spec_features(td)
        test_core_zero_heap_symbols(td)
        test_core_native(td)
        test_alloc_arena_and_fault_injection(td)
        test_cross_task_arena_borrowing(td)
        test_std_clients(td)
        test_appendix_g_negative_controls(td)
        run_benchmark(td)
    print("phase7_stdlib: ALL PASSED")


if __name__ == "__main__":
    main()
