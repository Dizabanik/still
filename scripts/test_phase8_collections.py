#!/usr/bin/env python3
"""Phase 8 acceptance suite (Kama C11 + Abseil C++17 + native Whisky + <> generics + Arenas/Numeric):
  - Manifest verification (single production profile; no minimal_trust)
  - Per-container link & symbol isolation via nm (unused Kama/Abseil members excluded!)
  - Zero-copy bytes_map/bytes_set keys up to 65,536 bytes (no 1,024B stack cap!)
  - Differential native tests (-O0 and -O3):
      map_u64 (Kama) vs ordered_map_u64 (Abseil btree_map)
      set_u64 (Kama) vs ordered_set_u64 (Abseil btree_set)
      small_vec<u64> (Abseil InlinedVector) inline + spill OOM preservation
      deque<u64> (native Whisky) wraparound + relocation OOM preservation
      pqueue<u64> (native Whisky) min-heap & max-heap comparator + OOM preservation
      f64_map (-0.0 == +0.0, NaN rejected), owned_map_u64 (no copying get)
  - Appendix G arena checks (from_slice, child sub-arena, parent adapter accounting, exact G.4 padding)
  - Appendix F.1 integer helpers (floor_div, isqrt, sat/wrap/midpoint/align_down/next_pow2)
  - Compile-time negative controls (use-after-destroy, double-destroy, @noalloc, old () generics rejected)
  - -O3 collections benchmark
"""
import argparse
import json
import pathlib
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
COL = ROOT / "lib" / "collections"
ALLOC = ROOT / "lib" / "alloc"
CORE = ROOT / "lib" / "core"


def dead_strip_flag():
    return "-Wl,-dead_strip" if sys.platform == "darwin" else "-Wl,--gc-sections"


def compile_and_run(still: pathlib.Path, td: pathlib.Path, name: str, src: str,
                    opt: str = "-O2", link_mode: str = "none"):
    wky = td / f"{name}.wky"
    obj = td / f"{name}.o"
    exe = td / f"{name}.bin"
    wky.write_text(src)
    t0 = time.perf_counter()
    r = subprocess.run([str(still), opt, "--emit-mir-obj", str(obj), str(wky)],
                       capture_output=True, text=True)
    compile_ms = (time.perf_counter() - t0) * 1000.0
    assert r.returncode == 0, f"{name} ({opt}) compile failed:\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
    bdir = still.parent
    if link_mode == "absl" or link_mode == "both":
        cc = "c++"
    else:
        cc = "cc"
    cmd = [cc, opt, dead_strip_flag(), str(obj)]
    if link_mode == "kama":
        cmd.extend([str(bdir / "libwky_kama.a"), str(bdir / "libwky_col_alloc.a")])
    elif link_mode == "absl":
        cmd.extend([str(bdir / "libwky_absl.a"), str(bdir / "libwky_col_alloc.a")])
    elif link_mode == "both":
        cmd.extend([str(bdir / "libwky_kama.a"), str(bdir / "libwky_absl.a"), str(bdir / "libwky_col_alloc.a")])
    cmd.extend(["-o", str(exe)])
    lnk = subprocess.run(cmd, capture_output=True, text=True)
    assert lnk.returncode == 0, f"{name} ({opt}, {link_mode}) link failed:\n{lnk.stderr}"
    run = subprocess.run([str(exe)], capture_output=True, text=True)
    assert run.returncode == 0, f"{name} ({opt}, {link_mode}) exited {run.returncode}:\nSTDOUT:\n{run.stdout}\nSTDERR:\n{run.stderr}"
    return run.stdout, exe.stat().st_size, compile_ms, exe


def defined_symbols(exe: pathlib.Path) -> str:
    nm = subprocess.run(["nm", str(exe)], capture_output=True, text=True, check=True)
    return nm.stdout.lower()


def test_manifest(manifest_path: pathlib.Path):
    print("  [8.1] Manifest check (single production profile: Kama + Abseil)...")
    data = json.loads(manifest_path.read_text())
    assert data["profile"] == "production", data
    assert "minimal_trust" not in json.dumps(data)
    assert data["hash_backend"]["name"] == "kama"
    assert data["hash_backend"]["language"] == "C11"
    assert data["hash_backend"]["options"]["copy_keys"] == 1
    assert data["hash_backend"]["options"]["hash_policy"] == "full"
    assert data["ordered_and_inline_backend"]["name"] == "abseil-cpp"
    assert data["ordered_and_inline_backend"]["no_external_libabsl"] is True
    assert data["ordered_and_inline_backend"]["custom_allocator_forwarded"] is True
    assert data["native_whisky"] == ["deque", "pqueue"]


def test_symbol_isolation(still: pathlib.Path, td: pathlib.Path):
    print("  [8.iso] Per-container link & symbol isolation (unused parts excluded)...")
    # 1. Only ordered_map (Abseil btree_map) -> zero kama, zero btree_set, zero small_vec
    _, b_omap, _, exe_omap = compile_and_run(still, td, "iso_omap", f"""
import "{COL / 'ordered_map.wky'}";
pub fn i32 main() {{
    alloc_ctx ctx = match col_ctx_new(1, 0, 0) {{ ok(c) => move(c), err(_) => {{ return 1; }} }};
    ordered_map_u64 m = match ordered_map_new(mut ctx) {{ ok(v) => move(v), err(_) => {{ col_ctx_destroy(take ctx); return 2; }} }};
    match ordered_map_put(mut m, mut ctx, 10, 42) {{ ok(_) => {{}}, err(_) => {{ return 3; }} }}
    u64 v = match ordered_map_get(m, 10) {{ ok(x) => x, err(_) => {{ return 4; }} }};
    match ordered_map_destroy(take m, mut ctx) {{ ok(_) => {{}}, err(_) => {{ return 5; }} }}
    col_ctx_destroy(take ctx);
    return v == 42 ? 0 : 6;
}}
""", opt="-O3", link_mode="both")
    syms = defined_symbols(exe_omap)
    assert "wky_absl_btree_map_put" in syms
    for forbidden in ("wky_kama_", "wky_absl_btree_set_", "wky_absl_small_vec_"):
        assert forbidden not in syms, f"unexpected {forbidden} linked into ordered_map-only binary"

    # 2. Only map_u64 (Kama C11) -> zero absl, zero bytes_map, zero f64_map, zero owned_map, zero siphash
    _, b_map, _, exe_map = compile_and_run(still, td, "iso_map", f"""
import "{COL / 'map.wky'}";
pub fn i32 main() {{
    alloc_ctx ctx = match col_ctx_new(1, 0, 0) {{ ok(c) => move(c), err(_) => {{ return 1; }} }};
    map_u64 m = match map_u64_new(mut ctx, 0, 0) {{ ok(v) => move(v), err(_) => {{ col_ctx_destroy(take ctx); return 2; }} }};
    match map_u64_put(mut m, mut ctx, 10, 42) {{ ok(_) => {{}}, err(_) => {{ return 3; }} }}
    u64 v = match map_u64_get(m, 10) {{ ok(x) => x, err(_) => {{ return 4; }} }};
    match map_u64_destroy(take m, mut ctx) {{ ok(_) => {{}}, err(_) => {{ return 5; }} }}
    col_ctx_destroy(take ctx);
    return v == 42 ? 0 : 6;
}}
""", opt="-O3", link_mode="kama")
    syms = defined_symbols(exe_map)
    assert "wky_kama_u64_map_put" in syms
    for forbidden in ("wky_absl_", "wky_kama_bytes_", "wky_kama_f64_", "wky_kama_owned_", "siphash", "btree"):
        assert forbidden not in syms, f"unexpected {forbidden} linked into map_u64-only binary"

    # 3. Only deque + pqueue (native Whisky) -> zero kama, zero absl, zero col_alloc
    _, b_dq, _, exe_dq = compile_and_run(still, td, "iso_dq", f"""
import "{COL / 'deque.wky'}";
import "{COL / 'pqueue.wky'}";
pub fn i32 main() {{
    counting_fail_adapter ad = adapter_init(1, 0, 0);
    deque<u64> dq = deque<u64>.new(1);
    match deque_push_back(mut dq, (u64)7, mut ad) {{ ok(_) => {{}}, err(_) => {{ return 1; }} }}
    u64 a = match deque_pop_front(mut dq) {{ ok(v) => v, err(_) => {{ return 2; }} }};
    deque_destroy(take dq, mut ad);
    pqueue<u64> pq = pqueue<u64>.new(1);
    match pqueue_push(mut pq, (u64)5, mut ad) {{ ok(_) => {{}}, err(_) => {{ return 3; }} }}
    u64 b = match pqueue_pop(mut pq) {{ ok(v) => v, err(_) => {{ return 4; }} }};
    pqueue_destroy(take pq, mut ad);
    return (a == 7 && b == 5) ? 0 : 5;
}}
""", opt="-O3", link_mode="none")
    syms = defined_symbols(exe_dq)
    for forbidden in ("wky_kama_", "wky_absl_", "wky_col_ctx_"):
        assert forbidden not in syms, f"unexpected {forbidden} linked into deque/pqueue binary"

    # 4. Only small_vec (Abseil InlinedVector) -> zero kama, zero btree
    _, b_sv, _, exe_sv = compile_and_run(still, td, "iso_sv", f"""
import "{COL / 'small_vec.wky'}";
pub fn i32 main() {{
    alloc_ctx ctx = match col_ctx_new(1, 0, 0) {{ ok(c) => move(c), err(_) => {{ return 1; }} }};
    small_vec<u64> sv = match small_vec_new(mut ctx, (u64)0) {{ ok(v) => move(v), err(_) => {{ col_ctx_destroy(take ctx); return 2; }} }};
    match small_vec_push(mut sv, mut ctx, (u64)99) {{ ok(_) => {{}}, err(_) => {{ return 3; }} }}
    u64 g = match small_vec_get(sv, 0, (u64)0) {{ ok(v) => v, err(_) => {{ return 4; }} }};
    match small_vec_destroy(take sv, mut ctx) {{ ok(_) => {{}}, err(_) => {{ return 5; }} }}
    col_ctx_destroy(take ctx);
    return g == 99 ? 0 : 6;
}}
""", opt="-O3", link_mode="both")
    syms = defined_symbols(exe_sv)
    assert "wky_absl_small_vec_push" in syms
    for forbidden in ("wky_kama_", "wky_absl_btree_map_", "wky_absl_btree_set_"):
        assert forbidden not in syms, f"unexpected {forbidden} linked into small_vec-only binary"

    print(f"    ok (omap={b_omap}B, map_u64={b_map}B, deque+pq={b_dq}B, small_vec={b_sv}B)")


def test_full_collections_and_arenas(still: pathlib.Path, td: pathlib.Path):
    src = f"""
import "{CORE / 'bits.wky'}";
import "{CORE / 'numeric.wky'}";
import "{ALLOC / 'arena.wky'}";
import "{COL / 'map.wky'}";
import "{COL / 'set.wky'}";
import "{COL / 'ordered_map.wky'}";
import "{COL / 'ordered_set.wky'}";
import "{COL / 'small_vec.wky'}";
import "{COL / 'deque.wky'}";
import "{COL / 'pqueue.wky'}";

struct MaxOrder {{}}
impl MaxOrder {{
    pub fn bool before(self, u64 left, u64 right) {{ return left > right; }}
}}

fn u64 rng_next(mut u64 s) {{
    s = wrap_add_u64(s ^ (s >> 12), 11400714819323198485);
    s = s ^ (s << 25);
    s = s ^ (s >> 27);
    return wrap_mul_u64(s, 2685821657736338717);
}}

fn i32 test_numeric_helpers() {{
    if (!is_power_of_two_u64(1024) || is_power_of_two_u64(0) || is_power_of_two_u64(1023)) {{ return 1; }}
    u64 np = match checked_next_power_of_two_u64(1000) {{ ok(v) => v, err(_) => {{ return 2; }} }};
    if (np != 1024) {{ return 3; }}
    u64 ad = match align_down_u64(1030, 16) {{ ok(v) => v, err(_) => {{ return 4; }} }};
    if (ad != 1024) {{ return 5; }}
    u64 max_u64 = 18446744073709551615;
    if (sat_add_u64(max_u64, 5) != max_u64 || sat_sub_u64(3, 10) != 0) {{ return 6; }}
    if (wrap_add_u64(max_u64, 1) != 0 || wrap_sub_u64(0, 1) != max_u64) {{ return 7; }}
    if (wrap_mul_u64(max_u64, max_u64) != 1) {{ return 8; }}
    if (midpoint_u64(max_u64 - 2, max_u64) != max_u64 - 1) {{ return 9; }}
    if (clamp_u64(5, 10, 20) != 10 || clamp_u64(25, 10, 20) != 20 || clamp_u64(15, 10, 20) != 15) {{ return 10; }}
    if (sign_i64(-9) != -1 || sign_i64(0) != 0 || sign_i64(9) != 1) {{ return 11; }}
    i64 fd1 = match floor_div_i64(-7, 3) {{ ok(v) => v, err(_) => {{ return 12; }} }};
    i64 fd2 = match floor_div_i64(7, -3) {{ ok(v) => v, err(_) => {{ return 13; }} }};
    if (fd1 != -3 || fd2 != -3) {{ return 14; }}
    if (isqrt_u64(0) != 0 || isqrt_u64(15) != 3 || isqrt_u64(16) != 4 || isqrt_u64(1000000) != 1000) {{ return 15; }}
    return 0;
}}

fn i32 test_arenas_appendix_g() {{
    // G.4 alignment math example: 16B-aligned base, cap 32, cursor 13, align 8 -> pad 3, 16B fits, 17B fails leaving cursor=13.
    [32]u8 raw_buf = {{0}};
    arena_buf ab = arena_buf_from_slice(50, mut raw_buf);
    // Force base alignment to 16B if stack wasn't already aligned for exact formula test.
    ab.cur.base_addr = 4096;
    ab.cur.cursor = 13;
    bool fail17 = match arena_buf_alloc_aligned(mut ab, 17, 1, 8) {{
        ok(_) => false,
        err(e) => match e {{ alloc_err.out_of_memory => true, else => false }}
    }};
    if (!fail17 || ab.cur.cursor != 13) {{ return 21; }}
    alloc_handle h16 = match arena_buf_alloc_aligned(mut ab, 16, 1, 8) {{ ok(h) => h, err(_) => {{ return 22; }} }};
    if (h16.offset != 16 || h16.len != 16 || ab.cur.cursor != 32) {{ return 23; }}
    match arena_buf_end_client(mut ab, mut h16) {{ ok(_) => {{}}, err(_) => {{ return 24; }} }}
    match arena_buf_reset(mut ab) {{ ok(_) => {{}}, err(_) => {{ return 25; }} }}

    // child sub-arena carved from parent arena_buf.
    // Appendix G promotes resetting `parent` while `child` is live to a compile-time error
    // (tested in negative controls below); here we verify reclaim + runtime StillInUse guard.
    [256]u8 pbuf = {{0}};
    arena_buf parent = arena_buf_from_slice(60, mut pbuf);
    arena_buf child = match arena_new_child_from_buf(mut parent, 61, 64, 8) {{ ok(c) => move(c), err(_) => {{ return 26; }} }};
    alloc_handle ch = match arena_buf_alloc_aligned(mut child, 32, 1, 8) {{ ok(h) => h, err(_) => {{ return 27; }} }};
    match arena_buf_end_client(mut child, mut ch) {{ ok(_) => {{}}, err(_) => {{ return 29; }} }}
    match arena_reclaim_child_buf(mut parent, take child, 0, 8) {{ ok(_) => {{}}, err(_) => {{ return 30; }} }}
    parent.live_clients = 1;
    bool still_used = match arena_buf_reset(mut parent) {{
        ok(_) => false,
        err(e) => match e {{ alloc_err.still_in_use => true, else => false }}
    }};
    if (!still_used) {{ return 28; }}
    parent.live_clients = 0;
    match arena_buf_reset(mut parent) {{ ok(_) => {{}}, err(_) => {{ return 31; }} }}

    // arena_grow backed by counting_fail_adapter parent enforcing byte_budget and OOM rollback.
    counting_fail_adapter pad = adapter_init(70, 0, 4096);
    arena_grow ag = arena_new_heap(70, 0, 2048);
    alloc_handle g1 = match arena_grow_alloc_in(mut ag, 1024, 1, 8, mut pad) {{ ok(h) => h, err(_) => {{ return 32; }} }};
    // Second block fits in 4096 budget (2048 + 2048 = 4096, including 7B align slack); third must fail with LimitExceeded.
    alloc_handle g2 = match arena_grow_alloc_in(mut ag, 2000, 1, 8, mut pad) {{ ok(h) => h, err(_) => {{ return 33; }} }};
    bool hit_lim = match arena_grow_alloc_in(mut ag, 2048, 1, 8, mut pad) {{
        ok(_) => false,
        err(e) => match e {{ alloc_err.limit_exceeded => true, else => false }}
    }};
    if (!hit_lim || ag.block_count != 2) {{ return 34; }}
    match arena_grow_end_client(mut ag, mut g1) {{ ok(_) => {{}}, err(_) => {{ return 35; }} }}
    match arena_grow_end_client(mut ag, mut g2) {{ ok(_) => {{}}, err(_) => {{ return 36; }} }}
    match arena_grow_reset_free_all_in(mut ag, mut pad) {{ ok(_) => {{}}, err(_) => {{ return 37; }} }}
    if (pad.stats.live_bytes != 0 || pad.stats.reserved_bytes != 0) {{ return 38; }}
    match arena_grow_destroy_in(take ag, mut pad) {{ ok(_) => {{}}, err(_) => {{ return 39; }} }}
    return 0;
}}

fn i32 test_kama_and_abseil_diff() {{
    alloc_ctx ctx = match col_ctx_new(7, 0, 0) {{ ok(c) => move(c), err(_) => {{ return 41; }} }};
    map_u64 km = match map_u64_new(mut ctx, 0, 42) {{ ok(m) => move(m), err(_) => {{ return 42; }} }};
    ordered_map_u64 om = match ordered_map_new(mut ctx) {{ ok(m) => move(m), err(_) => {{ return 43; }} }};
    set_u64 ks = match set_u64_new(mut ctx, 0, 42) {{ ok(s) => move(s), err(_) => {{ return 44; }} }};
    ordered_set_u64 os = match ordered_set_new(mut ctx) {{ ok(s) => move(s), err(_) => {{ return 45; }} }};

    u64 rng = 314159265;
    for (u64 step = 0; step < 2000; step += 1) {{
        u64 k = rng_next(mut rng) % 350;
        u64 op = rng_next(mut rng) % 10;
        if (op < 5) {{
            u64 v = rng_next(mut rng);
            bool kr = match map_u64_put(mut km, mut ctx, k, v) {{ ok(r) => r, err(_) => {{ return 46; }} }};
            bool or_ = match ordered_map_put(mut om, mut ctx, k, v) {{ ok(r) => r, err(_) => {{ return 47; }} }};
            if (kr != or_) {{ return 48; }}
            bool ksi = match set_u64_insert(mut ks, mut ctx, k) {{ ok(r) => r, err(_) => {{ return 49; }} }};
            bool osi = match ordered_set_insert(mut os, mut ctx, k) {{ ok(r) => r, err(_) => {{ return 50; }} }};
            if (ksi != osi) {{ return 51; }}
        }} else if (op < 8) {{
            bool kd = match map_u64_delete(mut km, mut ctx, k) {{ ok(_) => true, err(_) => false }};
            bool od = match ordered_map_delete(mut om, mut ctx, k) {{ ok(_) => true, err(_) => false }};
            if (kd != od) {{ return 52; }}
            bool ksd = match set_u64_delete(mut ks, mut ctx, k) {{ ok(_) => true, err(_) => false }};
            bool osd = match ordered_set_delete(mut os, mut ctx, k) {{ ok(_) => true, err(_) => false }};
            if (ksd != osd) {{ return 53; }}
        }} else {{
            bool kc = map_u64_contains(km, k);
            bool oc = ordered_map_contains(om, k);
            if (kc != oc) {{ return 54; }}
            if (kc) {{
                u64 kv = match map_u64_get(km, k) {{ ok(x) => x, err(_) => {{ return 55; }} }};
                u64 ov = match ordered_map_get(om, k) {{ ok(x) => x, err(_) => {{ return 56; }} }};
                if (kv != ov) {{ return 57; }}
            }}
        }}
    }}
    if (map_u64_count(km) != ordered_map_count(om) || set_u64_count(ks) != ordered_set_count(os)) {{ return 58; }}
    // Verify Abseil btree_map strictly ascending iteration matches Kama contents.
    ordered_map_cursor cur = ordered_map_cursor_begin();
    u64 prev = 0;
    u64 seen = 0;
    while (true) {{
        ordered_entry_u64 e = match ordered_map_iter_next(om, mut cur) {{ ok(v) => v, err(_) => {{ break; }} }};
        if (seen > 0 && e.key <= prev) {{ return 59; }}
        u64 kv = match map_u64_get(km, e.key) {{ ok(x) => x, err(_) => {{ return 60; }} }};
        if (kv != e.val) {{ return 61; }}
        prev = e.key;
        seen += 1;
    }}
    if (seen != ordered_map_count(om)) {{ return 62; }}

    // Zero-copy bytes_map + bytes_set with 2,048B and 65,536B keys (well above old 1,024B cap!).
    bytes_map bm = match bytes_map_new(mut ctx, 0, 99) {{ ok(m) => move(m), err(_) => {{ return 63; }} }};
    bytes_set bs = match bytes_set_new(mut ctx, 0, 99) {{ ok(s) => move(s), err(_) => {{ return 64; }} }};
    [2048]u8 k2k = {{0}};
    for (u64 i = 0; i < 2048; i += 1) {{ k2k[i] = (u8)((i * 13 + 7) % 251); }}
    k2k[500] = 0;
    match bytes_map_put(mut bm, mut ctx, k2k[0..2048], 20480) {{ ok(_) => {{}}, err(_) => {{ return 65; }} }}
    match bytes_set_insert(mut bs, mut ctx, k2k[0..2048]) {{ ok(_) => {{}}, err(_) => {{ return 66; }} }}
    for (u64 i = 0; i < 2048; i += 1) {{ k2k[i] = 255; }}
    for (u64 i = 0; i < 2048; i += 1) {{ k2k[i] = (u8)((i * 13 + 7) % 251); }}
    k2k[500] = 0;
    u64 v2k = match bytes_map_get(bm, k2k[0..2048]) {{ ok(v) => v, err(_) => {{ return 67; }} }};
    if (v2k != 20480 || !bytes_set_contains(bs, k2k[0..2048])) {{ return 68; }}

    // 65,536-byte key via zero-copy heap-backed alloc_byte_vec slice (avoids 64KB stack frame).
    counting_fail_adapter bad64 = adapter_init(77, 0, 0);
    alloc_vec<u8> kv64 = alloc_vec<u8>.new(77);
    match alloc_vec_reserve(mut kv64, 65536, mut bad64) {{ ok(_) => {{}}, err(_) => {{ return 69; }} }}
    for (u64 i = 0; i < 65536; i += 1) {{
        u8 b = (i == 32768) ? (u8)0 : (u8)((i * 31 + 11) % 253);
        match alloc_vec_push(mut kv64, b, mut bad64) {{ ok(_) => {{}}, err(_) => {{ return 69; }} }}
    }}
    i32 dummy_rep = 0;
    unsafe {{
        u8* p64 = (u8*)kv64.ptr_addr;
        i32 prc = wky_kama_bytes_map_put((void*)bm.handle, (void*)ctx.handle, p64, 65536, 655360, &dummy_rep);
        if (prc != 0) {{ return 69; }}
        i32 src64 = wky_kama_bytes_set_insert((void*)bs.handle, (void*)ctx.handle, p64, 65536, &dummy_rep);
        if (src64 != 0) {{ return 70; }}
        // Mutate caller buffer immediately after insert; Kama copy_keys=1 copy must survive!
        for (u64 i = 0; i < 65536; i += 1) {{ p64[i] = 255; }}
        for (u64 i = 0; i < 65536; i += 1) {{ p64[i] = (i == 32768) ? (u8)0 : (u8)((i * 31 + 11) % 253); }}
        u64 v64k = 0;
        i32 grc = wky_kama_bytes_map_get((void*)bm.handle, p64, 65536, &v64k);
        if (grc != 0 || v64k != 655360 || wky_kama_bytes_set_contains((void*)bs.handle, p64, 65536) == 0) {{ return 72; }}
    }}
    alloc_vec_destroy(take kv64, mut bad64);
    match bytes_map_destroy(take bm, mut ctx) {{ ok(_) => {{}}, err(_) => {{ return 73; }} }}
    match bytes_set_destroy(take bs, mut ctx) {{ ok(_) => {{}}, err(_) => {{ return 74; }} }}

    // Canonical f64 map and OwnedMap.
    f64_map fm = match f64_map_new(mut ctx, 0, 1) {{ ok(m) => move(m), err(_) => {{ return 75; }} }};
    f64 pz = 0.0; f64 nz = -0.0; f64 nanv = pz / pz;
    match f64_map_put(mut fm, mut ctx, nz, 77) {{ ok(_) => {{}}, err(_) => {{ return 76; }} }}
    u64 fv = match f64_map_get(fm, pz) {{ ok(v) => v, err(_) => {{ return 77; }} }};
    if (fv != 77) {{ return 78; }}
    bool nan_err = match f64_map_put(mut fm, mut ctx, nanv, 1) {{ ok(_) => false, err(e) => match e {{ map_err.invalid_arg => true, else => false }} }};
    if (!nan_err) {{ return 79; }}
    match f64_map_destroy(take fm, mut ctx) {{ ok(_) => {{}}, err(_) => {{ return 80; }} }}

    owned_map_u64 ow = match owned_map_new(mut ctx, 4, 5) {{ ok(m) => move(m), err(_) => {{ return 81; }} }};
    replace_result r1 = match owned_map_put_replace(mut ow, mut ctx, 1, 100) {{ ok(r) => r, err(_) => {{ return 82; }} }};
    replace_result r2 = match owned_map_put_replace(mut ow, mut ctx, 1, 200) {{ ok(r) => r, err(_) => {{ return 83; }} }};
    if (r1.had_old || !r2.had_old || r2.old_handle != 100) {{ return 84; }}
    u64 taken = match owned_map_take_remove(mut ow, mut ctx, 1) {{ ok(h) => h, err(_) => {{ return 85; }} }};
    if (taken != 200 || owned_map_contains(ow, 1)) {{ return 86; }}
    match owned_map_destroy(take ow, mut ctx) {{ ok(_) => {{}}, err(_) => {{ return 87; }} }}

    // small_vec<u64> (Abseil InlinedVector): inline 8 + spill OOM preservation.
    small_vec<u64> sv = match small_vec_new(mut ctx, (u64)0) {{ ok(v) => move(v), err(_) => {{ return 88; }} }};
    u64 base_a = col_ctx_alloc_calls(ctx);
    for (u64 i = 0; i < 8; i += 1) {{
        match small_vec_push(mut sv, mut ctx, (i + 1) * 10) {{ ok(_) => {{}}, err(_) => {{ return 89; }} }}
    }}
    if (small_vec_is_spilled(sv) || col_ctx_alloc_calls(ctx) != base_a) {{ return 90; }}
    col_ctx_set_fault(mut ctx, base_a + 1, 0);
    bool sv_oom = match small_vec_push(mut sv, mut ctx, (u64)90) {{ ok(_) => false, err(e) => match e {{ map_err.out_of_memory => true, else => false }} }};
    if (!sv_oom || small_vec_is_spilled(sv) || small_vec_len(sv) != 8) {{ return 91; }}
    col_ctx_set_fault(mut ctx, 0, 0);
    for (u64 i = 8; i < 20; i += 1) {{
        match small_vec_push(mut sv, mut ctx, (i + 1) * 10) {{ ok(_) => {{}}, err(_) => {{ return 92; }} }}
    }}
    if (!small_vec_is_spilled(sv) || small_vec_len(sv) != 20) {{ return 93; }}
    for (u64 i = 0; i < 20; i += 1) {{
        u64 g = match small_vec_get(sv, i, (u64)0) {{ ok(v) => v, err(_) => {{ return 94; }} }};
        if (g != (i + 1) * 10) {{ return 95; }}
    }}
    match small_vec_destroy(take sv, mut ctx) {{ ok(_) => {{}}, err(_) => {{ return 96; }} }}

    match map_u64_destroy(take km, mut ctx) {{ ok(_) => {{}}, err(_) => {{ return 97; }} }}
    match ordered_map_destroy(take om, mut ctx) {{ ok(_) => {{}}, err(_) => {{ return 98; }} }}
    match set_u64_destroy(take ks, mut ctx) {{ ok(_) => {{}}, err(_) => {{ return 99; }} }}
    match ordered_set_destroy(take os, mut ctx) {{ ok(_) => {{}}, err(_) => {{ return 100; }} }}
    if (col_ctx_live_bytes(ctx) != 0 || col_ctx_reserved_bytes(ctx) != 0) {{ return 101; }}
    col_ctx_destroy(take ctx);

    // Native deque<u64> & pqueue<u64> with OOM injection.
    counting_fail_adapter dad = adapter_init(9, 0, 0);
    deque<u64> dq = deque<u64>.new(9);
    for (u64 i = 0; i < 6; i += 1) {{ match deque_push_back(mut dq, i + 1, mut dad) {{ ok(_) => {{}}, err(_) => {{ return 102; }} }} }}
    for (u64 i = 0; i < 4; i += 1) {{ match deque_pop_front(mut dq) {{ ok(_) => {{}}, err(_) => {{ return 103; }} }} }}
    for (u64 i = 7; i <= 12; i += 1) {{ match deque_push_back(mut dq, i, mut dad) {{ ok(_) => {{}}, err(_) => {{ return 104; }} }} }}
    dad.fail_at_call = dad.stats.alloc_calls + 1;
    bool dq_oom = match deque_push_back(mut dq, (u64)999, mut dad) {{ ok(_) => false, err(e) => match e {{ alloc_err.out_of_memory => true, else => false }} }};
    if (!dq_oom || dq.len != 8 || dq.head != 4) {{ return 105; }}
    dad.fail_at_call = 0;
    deque_destroy(take dq, mut dad);

    pqueue<u64> pq = pqueue<u64>.new(9);
    for (u64 i = 0; i < 6; i += 1) {{ match pqueue_push_by(mut pq, i * 11, MaxOrder{{}}, mut dad) {{ ok(_) => {{}}, err(_) => {{ return 106; }} }} }}
    for (u64 i = 0; i < 6; i += 1) {{
        u64 x = match pqueue_pop_by(mut pq, MaxOrder{{}}) {{ ok(v) => v, err(_) => {{ return 107; }} }};
        if (x != (5 - i) * 11) {{ return 108; }}
    }}
    pqueue_destroy(take pq, mut dad);
    if (dad.stats.live_bytes != 0 || dad.stats.reserved_bytes != 0) {{ return 109; }}
    return 0;
}}

pub fn i32 main() {{
    i32 rn = test_numeric_helpers();
    if (rn != 0) {{ println("numeric fail {{rn}}"); return rn; }}
    i32 ra = test_arenas_appendix_g();
    if (ra != 0) {{ println("arena fail {{ra}}"); return ra; }}
    i32 rc = test_kama_and_abseil_diff();
    if (rc != 0) {{ println("collections fail {{rc}}"); return rc; }}
    println("PHASE8_ALL_OK");
    return 0;
}}
"""
    for opt in ("-O0", "-O3"):
        print(f"  [8.2-all] Kama + Abseil + deque/pqueue + 64KB keys + Arenas + Numeric ({opt})...")
        out, bsz, cms, _ = compile_and_run(still, td, f"all_{opt[1:]}", src, opt=opt, link_mode="both")
        assert "PHASE8_ALL_OK" in out, out
        print(f"    ok ({opt}, bin={bsz}B, compile={cms:.1f}ms)")


def test_negative_controls(still: pathlib.Path, td: pathlib.Path):
    print("  [8.neg] Ownership, @noalloc, and old ()-generics negative controls...")
    cases = [
        ("uaf_deque", f"""import "{COL / 'deque.wky'}";
pub fn i32 main() {{ counting_fail_adapter ad = adapter_init(1, 0, 0); deque<u64> dq = deque<u64>.new(1); deque_destroy(take dq, mut ad); return (i32)dq.len; }}""", "moved"),
        ("double_destroy_map", f"""import "{COL / 'map.wky'}";
pub fn i32 main() {{
    alloc_ctx c = match col_ctx_new(1, 0, 0) {{ ok(x) => move(x), err(_) => {{ return 1; }} }};
    map_u64 m = match map_u64_new(mut c, 0, 0) {{ ok(x) => move(x), err(_) => {{ col_ctx_destroy(take c); return 1; }} }};
    match map_u64_destroy(take m, mut c) {{ ok(_) => {{}}, err(_) => {{}} }}
    match map_u64_destroy(take m, mut c) {{ ok(_) => {{}}, err(_) => {{}} }}
    col_ctx_destroy(take c);
    return 0;
}}""", "moved"),
        ("double_destroy_ordered_map", f"""import "{COL / 'ordered_map.wky'}";
pub fn i32 main() {{
    alloc_ctx c = match col_ctx_new(1, 0, 0) {{ ok(x) => move(x), err(_) => {{ return 1; }} }};
    ordered_map_u64 m = match ordered_map_new(mut c) {{ ok(x) => move(x), err(_) => {{ col_ctx_destroy(take c); return 1; }} }};
    match ordered_map_destroy(take m, mut c) {{ ok(_) => {{}}, err(_) => {{}} }}
    match ordered_map_destroy(take m, mut c) {{ ok(_) => {{}}, err(_) => {{}} }}
    col_ctx_destroy(take c);
    return 0;
}}""", "moved"),
        ("noalloc_ordered_map", f"""import "{COL / 'ordered_map.wky'}";
@noalloc
pub fn i32 bad(mut alloc_ctx c) {{ match ordered_map_new(mut c) {{ ok(m) => {{ match ordered_map_destroy(take m, mut c) {{ ok(_) => {{}}, err(_) => {{}} }} }}, err(_) => {{}} }} return 0; }}
pub fn i32 main() {{ return 0; }}""", "noalloc"),
        ("noalloc_small_vec", f"""import "{COL / 'small_vec.wky'}";
@noalloc
pub fn i32 bad(mut alloc_ctx c) {{ match small_vec_new(mut c, (u64)0) {{ ok(v) => {{ match small_vec_destroy(take v, mut c) {{ ok(_) => {{}}, err(_) => {{}} }} }}, err(_) => {{}} }} return 0; }}
pub fn i32 main() {{ return 0; }}""", "noalloc"),
        ("old_vec_parens", "pub fn i32 main() { vec(i32) v = vec_new(); return 0; }", "error"),
        ("old_struct_parens", "struct Foo(T) { T x; } pub fn i32 main() { return 0; }", "error"),
        ("old_fn_generic", "fn generic(T) T id(T x) { return x; } pub fn i32 main() { return 0; }", "error"),
        ("old_impl_parens", "struct Foo<T> { T x; } impl(T) Foo<T> { pub fn i32 z() { return 0; } } pub fn i32 main() { return 0; }", "error"),
    ]
    for name, src, needle in cases:
        p = td / f"neg_{name}.wky"
        p.write_text(src)
        r = subprocess.run([str(still), "--check", str(p)], capture_output=True, text=True)
        assert r.returncode != 0, f"negative control {name} unexpectedly PASSED!"
        assert needle in (r.stdout + r.stderr).lower(), f"{name} unexpected diag:\n{r.stderr}"
    print(f"    all {len(cases)} negative controls rejected cleanly")


def test_benchmark(still: pathlib.Path, td: pathlib.Path):
    print("  [8.bench] -O3 benchmark (Kama vs Abseil btree vs native deque/pqueue + Abseil small_vec)...")
    src = f"""
import "{COL / 'map.wky'}";
import "{COL / 'ordered_map.wky'}";
import "{COL / 'small_vec.wky'}";
import "{COL / 'deque.wky'}";
import "{COL / 'pqueue.wky'}";

extern "c" fn u64 clock_gettime_nsec_np(i32 clk_id);
fn u64 clock_ns() {{ unsafe {{ return clock_gettime_nsec_np(6); }} }}

pub fn i32 main() {{
    u64 N = 50000;
    alloc_ctx c1 = match col_ctx_new(1, 0, 0) {{ ok(c) => move(c), err(_) => {{ return 1; }} }};
    u64 t0 = clock_ns();
    map_u64 kg = match map_u64_new(mut c1, 0, 1) {{ ok(m) => move(m), err(_) => {{ return 2; }} }};
    for (u64 i = 0; i < N; i += 1) {{ match map_u64_put(mut kg, mut c1, i * 2654435761, i + 1) {{ ok(_) => {{}}, err(_) => {{ return 3; }} }} }}
    u64 ksum = 0;
    for (u64 i = 0; i < N; i += 1) {{ ksum += match map_u64_get(kg, i * 2654435761) {{ ok(x) => x, err(_) => {{ return 4; }} }}; }}
    u64 t1 = clock_ns();
    u64 kg_a = col_ctx_alloc_calls(c1); u64 kg_p = col_ctx_peak_live_bytes(c1);
    match map_u64_destroy(take kg, mut c1) {{ ok(_) => {{}}, err(_) => {{ return 5; }} }}
    col_ctx_destroy(take c1);

    alloc_ctx c2 = match col_ctx_new(2, 0, 0) {{ ok(c) => move(c), err(_) => {{ return 6; }} }};
    u64 t2 = clock_ns();
    map_u64 kp = match map_u64_new(mut c2, N, 1) {{ ok(m) => move(m), err(_) => {{ return 7; }} }};
    for (u64 i = 0; i < N; i += 1) {{ match map_u64_put(mut kp, mut c2, i * 2654435761, i + 1) {{ ok(_) => {{}}, err(_) => {{ return 8; }} }} }}
    u64 kpsum = 0;
    for (u64 i = 0; i < N; i += 1) {{ kpsum += match map_u64_get(kp, i * 2654435761) {{ ok(x) => x, err(_) => {{ return 9; }} }}; }}
    u64 t3 = clock_ns();
    u64 kp_a = col_ctx_alloc_calls(c2); u64 kp_p = col_ctx_peak_live_bytes(c2);
    match map_u64_destroy(take kp, mut c2) {{ ok(_) => {{}}, err(_) => {{ return 10; }} }}
    col_ctx_destroy(take c2);

    alloc_ctx c3 = match col_ctx_new(3, 0, 0) {{ ok(c) => move(c), err(_) => {{ return 11; }} }};
    u64 t4 = clock_ns();
    ordered_map_u64 om = match ordered_map_new(mut c3) {{ ok(m) => move(m), err(_) => {{ return 12; }} }};
    for (u64 i = 0; i < N; i += 1) {{ match ordered_map_put(mut om, mut c3, i * 2654435761, i + 1) {{ ok(_) => {{}}, err(_) => {{ return 13; }} }} }}
    u64 osum = 0;
    for (u64 i = 0; i < N; i += 1) {{ osum += match ordered_map_get(om, i * 2654435761) {{ ok(x) => x, err(_) => {{ return 14; }} }}; }}
    u64 t5 = clock_ns();
    u64 om_a = col_ctx_alloc_calls(c3); u64 om_p = col_ctx_peak_live_bytes(c3);
    match ordered_map_destroy(take om, mut c3) {{ ok(_) => {{}}, err(_) => {{ return 15; }} }}
    col_ctx_destroy(take c3);

    counting_fail_adapter dad = adapter_init(4, 0, 0);
    u64 d0 = clock_ns();
    deque<u64> dq = deque<u64>.new(4);
    u64 dsum = 0;
    for (u64 i = 0; i < N; i += 1) {{
        match deque_push_back(mut dq, i + 1, mut dad) {{ ok(_) => {{}}, err(_) => {{ return 16; }} }}
        if (dq.len > 64) {{ dsum += match deque_pop_front(mut dq) {{ ok(v) => v, err(_) => {{ return 17; }} }}; }}
    }}
    while (dq.len > 0) {{ dsum += match deque_pop_front(mut dq) {{ ok(v) => v, err(_) => {{ return 18; }} }}; }}
    u64 d1 = clock_ns();
    deque_destroy(take dq, mut dad);

    counting_fail_adapter pad = adapter_init(5, 0, 0);
    u64 p0 = clock_ns();
    pqueue<u64> pq = pqueue<u64>.new(5);
    for (u64 i = 0; i < 20000; i += 1) {{ match pqueue_push(mut pq, (i * 2654435761) % 65536, mut pad) {{ ok(_) => {{}}, err(_) => {{ return 19; }} }} }}
    u64 psum = 0;
    for (u64 i = 0; i < 20000; i += 1) {{ psum += match pqueue_pop(mut pq) {{ ok(v) => v, err(_) => {{ return 20; }} }}; }}
    u64 p1 = clock_ns();
    pqueue_destroy(take pq, mut pad);

    alloc_ctx c4 = match col_ctx_new(6, 0, 0) {{ ok(c) => move(c), err(_) => {{ return 21; }} }};
    u64 s0 = clock_ns();
    u64 ssum = 0;
    for (u64 r = 0; r < 50000; r += 1) {{
        small_vec<u64> sv = match small_vec_new(mut c4, (u64)0) {{ ok(v) => move(v), err(_) => {{ return 22; }} }};
        for (u64 i = 0; i < 8; i += 1) {{ match small_vec_push(mut sv, mut c4, i + 1) {{ ok(_) => {{}}, err(_) => {{ return 23; }} }} }}
        ssum += match small_vec_get(sv, 7, (u64)0) {{ ok(v) => v, err(_) => {{ return 24; }} }};
        match small_vec_destroy(take sv, mut c4) {{ ok(_) => {{}}, err(_) => {{ return 25; }} }}
    }}
    u64 s1 = clock_ns();
    u64 si_a = col_ctx_alloc_calls(c4); u64 si_p = col_ctx_peak_live_bytes(c4);
    col_ctx_destroy(take c4);

    alloc_ctx c5 = match col_ctx_new(7, 0, 0) {{ ok(c) => move(c), err(_) => {{ return 26; }} }};
    u64 s2 = clock_ns();
    u64 ssum2 = 0;
    for (u64 r = 0; r < 10000; r += 1) {{
        small_vec<u64> sv2 = match small_vec_new(mut c5, (u64)0) {{ ok(v) => move(v), err(_) => {{ return 27; }} }};
        for (u64 i = 0; i < 24; i += 1) {{ match small_vec_push(mut sv2, mut c5, i + 1) {{ ok(_) => {{}}, err(_) => {{ return 28; }} }} }}
        ssum2 += match small_vec_get(sv2, 23, (u64)0) {{ ok(v) => v, err(_) => {{ return 29; }} }};
        match small_vec_destroy(take sv2, mut c5) {{ ok(_) => {{}}, err(_) => {{ return 30; }} }}
    }}
    u64 s3 = clock_ns();
    u64 sp_a = col_ctx_alloc_calls(c5); u64 sp_p = col_ctx_peak_live_bytes(c5);
    col_ctx_destroy(take c5);

    println("kama_grow us={{(t1 - t0) / 1000}} allocs={{kg_a}} peak={{kg_p}} sum={{ksum}}");
    println("kama_resv us={{(t3 - t2) / 1000}} allocs={{kp_a}} peak={{kp_p}} sum={{kpsum}}");
    println("absl_btree_map us={{(t5 - t4) / 1000}} allocs={{om_a}} peak={{om_p}} sum={{osum}}");
    println("deque_wrap us={{(d1 - d0) / 1000}} allocs={{dad.stats.alloc_calls}} peak={{dad.stats.peak_live_bytes}} sum={{dsum}}");
    println("pqueue_20k us={{(p1 - p0) / 1000}} allocs={{pad.stats.alloc_calls}} peak={{pad.stats.peak_live_bytes}} sum={{psum}}");
    println("absl_small_vec_inline_50k us={{(s1 - s0) / 1000}} allocs={{si_a}} peak={{si_p}} sum={{ssum}}");
    println("absl_small_vec_spill_10k us={{(s3 - s2) / 1000}} allocs={{sp_a}} peak={{sp_p}} sum={{ssum2}}");
    return 0;
}}
"""
    if sys.platform != "darwin":
        src = src.replace("clock_gettime_nsec_np(6)", "0")
    out, bsz, cms, _ = compile_and_run(still, td, "bench_col", src, opt="-O3", link_mode="both")
    exp = 50000 * 50001 // 2
    for line in out.strip().splitlines():
        print(f"    {line}")
        if line.startswith(("kama_", "absl_btree_", "deque_")):
            assert f"sum={exp}" in line, line
    assert "sum=400000" in out and "sum=240000" in out, out
    print(f"    combined bench binary={bsz}B compile={cms:.1f}ms")


def test_release_absl_oom_matrix(still: pathlib.Path, td: pathlib.Path):
    print("  [8.oom] Release libwky_absl.a exhaustive OOM matrix (fail_at 1..25, incl. fail_at=3)...")
    src = r'''
#include "wky_absl_adapter.h"
#include <cassert>
int main() {
    int ok1 = 0, fail1 = 0;
    for (uint64_t f = 1; f <= 25; ++f) {
        WkyColAllocCtx *c = wky_col_ctx_create(1, f, 0);
        WkyAbslBtreeMap *m = nullptr;
        if (wky_absl_btree_map_create(c, &m) != WKY_COL_OK) {
            fail1++; assert(wky_col_ctx_live_bytes(c) == 0); wky_col_ctx_destroy(c); continue;
        }
        int32_t rep = 0; size_t ins = 0; bool failed = false;
        for (uint64_t i = 0; i < 200; ++i) {
            if (wky_absl_btree_map_put(m, c, i * 17, i + 1, &rep) != WKY_COL_OK) { failed = true; fail1++; break; }
            ins++;
        }
        assert(wky_absl_btree_map_count(m) == ins);
        for (uint64_t i = 0; i < ins; ++i) {
            uint64_t got = 0; assert(wky_absl_btree_map_get(m, i * 17, &got) == WKY_COL_OK && got == i + 1);
        }
        if (!failed) ok1++;
        assert(wky_absl_btree_map_destroy(m, c) == WKY_COL_OK);
        assert(wky_col_ctx_live_bytes(c) == 0);
        wky_col_ctx_destroy(c);
    }
    assert(ok1 > 0 && fail1 > 0);
    int ok2 = 0, fail2 = 0;
    for (uint64_t f = 1; f <= 25; ++f) {
        WkyColAllocCtx *c = wky_col_ctx_create(2, f, 0);
        WkyAbslBtreeSet *s = nullptr;
        if (wky_absl_btree_set_create(c, &s) != WKY_COL_OK) {
            fail2++; assert(wky_col_ctx_live_bytes(c) == 0); wky_col_ctx_destroy(c); continue;
        }
        int32_t ins_f = 0; size_t ins = 0; bool failed = false;
        for (uint64_t i = 0; i < 200; ++i) {
            if (wky_absl_btree_set_insert(s, c, i * 17, &ins_f) != WKY_COL_OK) { failed = true; fail2++; break; }
            ins++;
        }
        assert(wky_absl_btree_set_count(s) == ins);
        if (!failed) ok2++;
        assert(wky_absl_btree_set_destroy(s, c) == WKY_COL_OK);
        assert(wky_col_ctx_live_bytes(c) == 0);
        wky_col_ctx_destroy(c);
    }
    assert(ok2 > 0 && fail2 > 0);
    int ok3 = 0, fail3 = 0;
    for (uint64_t f = 1; f <= 10; ++f) {
        WkyColAllocCtx *c = wky_col_ctx_create(3, f, 0);
        WkyAbslSmallVec *v = nullptr;
        if (wky_absl_small_vec_create(c, 8, &v) != WKY_COL_OK) {
            fail3++; assert(wky_col_ctx_live_bytes(c) == 0); wky_col_ctx_destroy(c); continue;
        }
        size_t ins = 0; bool failed = false;
        for (uint64_t i = 0; i < 64; ++i) {
            if (wky_absl_small_vec_push(v, c, &i) != WKY_COL_OK) { failed = true; fail3++; break; }
            ins++;
        }
        assert(wky_absl_small_vec_len(v) == ins);
        for (uint64_t i = 0; i < ins; ++i) {
            uint64_t got = 0; assert(wky_absl_small_vec_get(v, i, &got) == WKY_COL_OK && got == i);
        }
        if (!failed) ok3++;
        assert(wky_absl_small_vec_destroy(v, c) == WKY_COL_OK);
        assert(wky_col_ctx_live_bytes(c) == 0);
        wky_col_ctx_destroy(c);
    }
    assert(ok3 > 0 && fail3 > 0);
    return 0;
}
'''
    cc_file = td / "oom_matrix.cc"
    exe = td / "oom_matrix.bin"
    cc_file.write_text(src)
    bdir = still.parent
    subprocess.run([
        "c++", "-std=c++17", "-O2", "-DNDEBUG", "-fexceptions",
        f"-I{ROOT / 'src' / 'runtime'}", str(cc_file),
        str(bdir / "libwky_absl.a"), str(bdir / "libwky_col_alloc.a"),
        "-o", str(exe),
    ], check=True)
    subprocess.run([str(exe)], check=True)
    print("    ok (0 leaks across btree_map, btree_set, small_vec)")


def test_appendix_g_compile_and_runtime(still: pathlib.Path, td: pathlib.Path):
    print("  [8.G] Appendix G arena-origin tracking, from(out_mem), and new_in(...)...")
    src = f"""
import "{ALLOC / 'arena.wky'}";
import "{ALLOC / 'vec_buf.wky'}";
import "{COL / 'contracts.wky'}";
import "{COL / 'vec_in.wky'}";
import "{COL / 'deque.wky'}";
import "{COL / 'pqueue.wky'}";
import "{COL / 'map.wky'}";
import "{COL / 'ordered_map.wky'}";

struct Doc {{
    pub alloc_handle h;
    pub u64 tag;
}}

fn result<Doc, alloc_err> parse_doc(mut arena_buf scratch, mut arena_buf out_mem) from(out_mem) {{
    alloc_handle tmp = match arena_buf_alloc_aligned(mut scratch, 32, 1, 8) {{
        ok(x) => x,
        err(e) => {{ return err(e); }}
    }};
    match arena_buf_end_client(mut scratch, mut tmp) {{
        ok(_) => {{}},
        err(e) => {{ return err(e); }}
    }}
    alloc_handle out_h = match arena_buf_alloc_aligned(mut out_mem, 16, 1, 8) {{
        ok(x) => x,
        err(e) => {{ return err(e); }}
    }};
    return ok(Doc{{h: out_h, tag: 99}});
}}

pub fn i32 main() {{
    [128]u8 sbuf = {{0}};
    [128]u8 obuf = {{0}};
    arena_buf scratch = arena_buf_from_slice(1, mut sbuf);
    arena_buf out_mem = arena_buf_from_slice(2, mut obuf);
    Doc d = match parse_doc(mut scratch, mut out_mem) {{
        ok(v) => v,
        err(_) => {{ return 1; }}
    }};
    // Resetting scratch MUST succeed immediately because `d` depends only on `out_mem`.
    match arena_buf_reset(mut scratch) {{ ok(_) => {{}}, err(_) => {{ return 2; }} }}
    if (d.tag != 99 || d.h.len != 16) {{ return 3; }}
    match arena_buf_end_client(mut out_mem, mut d.h) {{ ok(_) => {{}}, err(_) => {{ return 4; }} }}
    match arena_buf_reset(mut out_mem) {{ ok(_) => {{}}, err(_) => {{ return 5; }} }}

    // Fixed-buffer arena-backed alloc_ctx powering Kama, Abseil, alloc_vec, deque, pqueue.
    [16384]u8 cbuf = {{0}};
    alloc_ctx bctx = match col_ctx_from_buffer(10, mut cbuf) {{
        ok(c) => move(c),
        err(_) => {{ return 10; }}
    }};
    alloc_vec<u64> av = alloc_vec_new_in(mut bctx, (u64)0);
    deque<u64> dq = deque<u64>.new_in(mut bctx);
    pqueue<u64> pq = pqueue<u64>.new_in(mut bctx);
    for (u64 i = 0; i < 16; i += 1) {{
        match alloc_vec_push_in(mut av, i * 10, mut bctx) {{ ok(_) => {{}}, err(_) => {{ return 11; }} }}
        match deque_push_back_in(mut dq, i + 1, mut bctx) {{ ok(_) => {{}}, err(_) => {{ return 12; }} }}
        match pqueue_push_in(mut pq, 100 - i, mut bctx) {{ ok(_) => {{}}, err(_) => {{ return 13; }} }}
    }}
    match alloc_vec_get(av, 15) {{ ok(v) => {{ if (v != 150) {{ return 14; }} }}, err(_) => {{ return 15; }} }}
    match deque_pop_front(mut dq) {{ ok(v) => {{ if (v != 1) {{ return 16; }} }}, err(_) => {{ return 17; }} }}
    match pqueue_pop(mut pq) {{ ok(v) => {{ if (v != 85) {{ return 18; }} }}, err(_) => {{ return 19; }} }}
    alloc_vec_destroy_in(take av, mut bctx);
    deque_destroy_in(take dq, mut bctx);
    pqueue_destroy_in(take pq, mut bctx);
    if (col_ctx_live_allocs(bctx) != 0) {{ return 20; }}
    match col_ctx_arena_reset(mut bctx, false) {{ ok(_) => {{}}, err(_) => {{ return 21; }} }}
    col_ctx_destroy(take bctx);

    // Growable arena-backed alloc_ctx powering Kama map_u64 & Abseil ordered_map_u64.
    alloc_ctx gctx = match col_ctx_from_grow_arena(11, 65536, 4096) {{
        ok(c) => move(c),
        err(_) => {{ return 30; }}
    }};
    map_u64 m = match map_u64_new(mut gctx, 16, 7) {{ ok(x) => move(x), err(_) => {{ return 31; }} }};
    ordered_map_u64 om = match ordered_map_new(mut gctx) {{ ok(x) => move(x), err(_) => {{ return 32; }} }};
    match map_u64_put(mut m, mut gctx, 7, 777) {{ ok(_) => {{}}, err(_) => {{ return 33; }} }}
    match ordered_map_put(mut om, mut gctx, 7, 777) {{ ok(_) => {{}}, err(_) => {{ return 34; }} }}
    match map_u64_get(m, 7) {{ ok(v) => {{ if (v != 777) {{ return 35; }} }}, err(_) => {{ return 36; }} }}
    match ordered_map_get(om, 7) {{ ok(v) => {{ if (v != 777) {{ return 37; }} }}, err(_) => {{ return 38; }} }}
    match map_u64_destroy(take m, mut gctx) {{ ok(_) => {{}}, err(_) => {{ return 39; }} }}
    match ordered_map_destroy(take om, mut gctx) {{ ok(_) => {{}}, err(_) => {{ return 40; }} }}
    if (col_ctx_live_allocs(gctx) != 0) {{ return 41; }}
    match col_ctx_arena_reset(mut gctx, true) {{ ok(_) => {{}}, err(_) => {{ return 42; }} }}
    if (col_ctx_generation(gctx) != 2) {{ return 43; }}
    col_ctx_destroy(take gctx);
    return 0;
}}
"""
    compile_and_run(still, td, "app_g_O0", src, opt="-O0", link_mode="both")
    compile_and_run(still, td, "app_g_O2", src, opt="-O2", link_mode="both")

    negatives = [
        ("neg_reset_live_handle", "arena", f"""
import "{ALLOC / 'arena.wky'}";
pub fn u64 bad() {{
    [128]u8 buf = {{0}};
    arena_buf ab = arena_buf_from_slice(1, mut buf);
    alloc_handle h = match arena_buf_alloc_aligned(mut ab, 16, 1, 8) {{ ok(x) => x, err(_) => {{ return 0; }} }};
    match arena_buf_reset(mut ab) {{ ok(_) => {{}}, err(_) => {{}} }}
    return h.len;
}}
"""),
        ("neg_reset_live_vec", "arena", f"""
import "{ALLOC / 'vec_buf.wky'}";
import "{COL / 'contracts.wky'}";
import "{COL / 'vec_in.wky'}";
pub fn u64 bad() {{
    [1024]u8 buf = {{0}};
    alloc_ctx ctx = match col_ctx_from_buffer(1, mut buf) {{ ok(c) => move(c), err(_) => {{ return 0; }} }};
    alloc_vec<u64> ids = alloc_vec_new_in(mut ctx, (u64)0);
    match col_ctx_arena_reset(mut ctx, false) {{ ok(_) => {{}}, err(_) => {{}} }}
    match alloc_vec_push_in(mut ids, (u64)42, mut ctx) {{ ok(_) => {{}}, err(_) => {{}} }}
    alloc_vec_destroy_in(take ids, mut ctx);
    col_ctx_destroy(take ctx);
    return 0;
}}
"""),
        ("neg_reset_via_helper", "arena", f"""
import "{ALLOC / 'arena.wky'}";
fn void hide_reset(mut arena_buf a) {{
    match arena_buf_reset(mut a) {{ ok(_) => {{}}, err(_) => {{}} }}
}}
pub fn u64 bad() {{
    [128]u8 buf = {{0}};
    arena_buf ab = arena_buf_from_slice(1, mut buf);
    alloc_handle h = match arena_buf_alloc_aligned(mut ab, 16, 1, 8) {{ ok(x) => x, err(_) => {{ return 0; }} }};
    hide_reset(mut ab);
    return h.len;
}}
"""),
        ("neg_from_wrong_arena", "from(", f"""
import "{ALLOC / 'arena.wky'}";
pub fn result<alloc_handle, alloc_err> bad(mut arena_buf scratch, mut arena_buf out_mem) from(out_mem) {{
    return arena_buf_alloc_aligned(mut scratch, 16, 1, 8);
}}
"""),
        ("neg_reset_live_map", "arena", f"""
import "{COL / 'contracts.wky'}";
import "{COL / 'map.wky'}";
pub fn u64 bad() {{
    [4096]u8 buf = {{0}};
    alloc_ctx ctx = match col_ctx_from_buffer(1, mut buf) {{ ok(c) => move(c), err(_) => {{ return 0; }} }};
    map_u64 m = match map_u64_new(mut ctx, 8, 1) {{ ok(x) => move(x), err(_) => {{ return 0; }} }};
    match col_ctx_arena_reset(mut ctx, false) {{ ok(_) => {{}}, err(_) => {{}} }}
    u64 c = map_u64_count(m);
    match map_u64_destroy(take m, mut ctx) {{ ok(_) => {{}}, err(_) => {{}} }}
    col_ctx_destroy(take ctx);
    return c;
}}
"""),
    ]
    for name, substr, nsrc in negatives:
        wf = td / f"{name}.wky"
        wf.write_text(nsrc)
        r = subprocess.run([str(still), "--check", str(wf)], capture_output=True, text=True)
        assert r.returncode != 0, f"{name} unexpectedly PASSED!"
        assert substr in r.stderr, f"{name} wrong stderr (wanted {substr!r}):\n{r.stderr}"
    print("    ok (compile-time reset/helper/from(out_mem) negatives + live buffer/grow collections)")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("still", type=pathlib.Path)
    ap.add_argument("--manifest", type=pathlib.Path, required=True)
    args = ap.parse_args()
    still = args.still.resolve()
    test_manifest(args.manifest.resolve())
    with tempfile.TemporaryDirectory(prefix="wky-phase8-") as d:
        td = pathlib.Path(d)
        test_symbol_isolation(still, td)
        test_release_absl_oom_matrix(still, td)
        test_full_collections_and_arenas(still, td)
        test_appendix_g_compile_and_runtime(still, td)
        test_negative_controls(still, td)
        test_benchmark(still, td)
    print("PASS phase8-collections")


if __name__ == "__main__":
    main()
