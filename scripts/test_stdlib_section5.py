#!/usr/bin/env python3
"""Verify Section 5 stdlib text/UTF-8, fs/paths, math/complex/matmul_into, and coroutine/channel cleanup."""
import argparse
import cmath
import math
import os
from pathlib import Path
import random
import tempfile
import time

from test_support import invoke

REPO = Path(__file__).resolve().parents[1]
STD_DIR = REPO / "lib" / "std"


def run(cmd, cwd):
    result = invoke([str(x) for x in cmd], cwd, 60)
    assert result.returncode == 0, (cmd, result)
    return result


def test_text(still, work):
    src = work / "text_test.wky"
    src.write_text(f"""
import "{STD_DIR / 'text.wky'}";

fn i32 check_invalid(ref<u8> buf, i64 n) {{
    return match utf8_from_buf(buf, n) {{
        Ok(s) => {{ release(s.bytes); return 0; }},
        Err(e) => match e {{ TextErr.InvalidUtf8 => 1, _ => 0 }}
    }};
}}

fn i32 run_tests() {{
    // Valid mixed ASCII + 2-byte (U+00E9) + 3-byte (U+4E2D) + 4-byte (U+1F600) = 10 bytes, 4 codepoints.
    owner<u8> good = own(10);
    good[0] = 65;  // 'A'
    good[1] = 195; good[2] = 169; // U+00E9
    good[3] = 228; good[4] = 184; good[5] = 173; // U+4E2D
    good[6] = 240; good[7] = 159; good[8] = 152; good[9] = 128; // U+1F600
    Utf8String s = match utf8_from_buf(ref_of(good), 10) {{
        Ok(v) => move(v),
        Err(_) => {{ return 1; }}
    }};
    if (utf8_byte_len(s) != 10 || utf8_codepoint_count(s) != 4) {{ return 2; }}
    i32 cp0 = match utf8_codepoint_at_byte(s, 0) {{ Ok(v) => v, Err(_) => -1 }};
    i32 cp1 = match utf8_codepoint_at_byte(s, 1) {{ Ok(v) => v, Err(_) => -1 }};
    i32 cp2 = match utf8_codepoint_at_byte(s, 3) {{ Ok(v) => v, Err(_) => -1 }};
    i32 cp3 = match utf8_codepoint_at_byte(s, 6) {{ Ok(v) => v, Err(_) => -1 }};
    if (cp0 != 65 || cp1 != 233 || cp2 != 20013 || cp3 != 128512) {{ return 3; }}
    // Mid-sequence byte index rejected.
    i32 mid = match utf8_codepoint_at_byte(s, 2) {{ Ok(_) => 0, Err(e) => match e {{ TextErr.InvalidUtf8 => 1, _ => 0 }} }};
    if (mid != 1) {{ return 4; }}
    // Valid C-string round trip.
    ByteBuf cs = match utf8_to_cstr(s) {{ Ok(v) => move(v), Err(_) => {{ return 5; }} }};
    if (cs.len != 11 || cs.data[10] != 0) {{ return 6; }}
    // Embedded NUL allowed in Utf8String, rejected by utf8_to_cstr.
    owner<u8> nul_src = own(3);
    nul_src[0] = 97; nul_src[1] = 0; nul_src[2] = 98;
    Utf8String nul_str = match utf8_from_buf(ref_of(nul_src), 3) {{ Ok(v) => move(v), Err(_) => {{ return 7; }} }};
    i32 nul_rej = match utf8_to_cstr(nul_str) {{ Ok(_) => 0, Err(e) => match e {{ TextErr.EmbeddedNul => 1, _ => 0 }} }};
    if (nul_rej != 1) {{ return 8; }}
    // Concatenation.
    Utf8String joined = match utf8_concat(s, nul_str) {{ Ok(v) => move(v), Err(_) => {{ return 9; }} }};
    if (utf8_byte_len(joined) != 13) {{ return 10; }}
    // Malformed sequences.
    owner<u8> b = own(4);
    b[0] = 128; // lone continuation
    if (check_invalid(ref_of(b), 1) != 1) {{ return 11; }}
    b[0] = 192; b[1] = 175; // overlong 2-byte '/'
    if (check_invalid(ref_of(b), 2) != 1) {{ return 12; }}
    b[0] = 224; b[1] = 128; b[2] = 175; // overlong 3-byte
    if (check_invalid(ref_of(b), 3) != 1) {{ return 13; }}
    b[0] = 237; b[1] = 160; b[2] = 128; // UTF-16 surrogate U+D800
    if (check_invalid(ref_of(b), 3) != 1) {{ return 14; }}
    b[0] = 240; b[1] = 128; b[2] = 128; b[3] = 175; // overlong 4-byte
    if (check_invalid(ref_of(b), 4) != 1) {{ return 15; }}
    b[0] = 244; b[1] = 144; b[2] = 128; b[3] = 128; // > U+10FFFF
    if (check_invalid(ref_of(b), 4) != 1) {{ return 16; }}
    b[0] = 228; b[1] = 184; // truncated 3-byte
    if (check_invalid(ref_of(b), 2) != 1) {{ return 17; }}
    // Literal bytes + utf8_from_cstr.
    Utf8String lit = match utf8_from_bytes("hi") {{ Ok(v) => move(v), Err(_) => {{ return 18; }} }};
    if (utf8_byte_len(lit) != 2) {{ return 19; }}
    return 0;
}}

fn main() {{
    i32 rc = run_tests();
    if (rc != 0) {{ return rc; }}
    // All allocations freed.
    if (mem_metric(0) != mem_metric(1) || mem_metric(2) != 0) {{ return 99; }}
    return 0;
}}
""")
    run([still, "-O2", "--memory-metrics", str(src), "-o", work / "text_test"], work)
    run([work / "text_test"], work)


def test_fs(still, work):
    target_dir = str(work / "fs-sub")
    (work / "fs-sub").mkdir()
    src = work / "fs_test.wky"
    src.write_text(f"""
import "{STD_DIR / 'fs.wky'}";

fn i32 run_tests() {{
    Utf8String dir = match utf8_from_bytes("{target_dir}/") {{ Ok(v) => move(v), Err(_) => {{ return 1; }} }};
    Utf8String leaf = match utf8_from_bytes("data.bin") {{ Ok(v) => move(v), Err(_) => {{ return 2; }} }};
    Utf8String full = match path_join(dir, leaf) {{ Ok(v) => move(v), Err(_) => {{ return 3; }} }};
    // Normalized redundant slash: trailing '/' on dir collapsed to single '/'.
    if (full.len != dir.len + leaf.len) {{ return 4; }}
    // Absolute leaf replaces dir.
    Utf8String abs_leaf = match utf8_from_bytes("/tmp/abs") {{ Ok(v) => move(v), Err(_) => {{ return 5; }} }};
    Utf8String abs_res = match path_join(dir, abs_leaf) {{ Ok(v) => move(v), Err(_) => {{ return 6; }} }};
    if (abs_res.len != 8 || abs_res.bytes[0] != 47) {{ return 7; }}
    // Empty leaf rejected.
    Utf8String empty_leaf = match utf8_from_bytes("") {{ Ok(v) => move(v), Err(_) => {{ return 8; }} }};
    i32 emp_rej = match path_join(dir, empty_leaf) {{ Ok(_) => 0, Err(e) => match e {{ FsErr.InvalidPath => 1, _ => 0 }} }};
    if (emp_rej != 1) {{ return 9; }}
    // Binary round trip with embedded NUL.
    owner<u8> payload = own(5);
    payload[0] = 65; payload[1] = 0; payload[2] = 66; payload[3] = 255; payload[4] = 67;
    ByteBuf out = ByteBuf{{data: move(payload), len: 5}};
    i32 wrc = match file_write_bytes(full, out) {{ Ok(v) => v, Err(_) => -1 }};
    if (wrc != 0) {{ return 10; }}
    ByteBuf read_back = match file_read_bytes(full, 100) {{ Ok(v) => move(v), Err(_) => {{ return 11; }} }};
    if (read_back.len != 5 || read_back.data[1] != 0 || read_back.data[3] != 255 || read_back.data[4] != 67) {{ return 12; }}
    // TooLarge limit.
    i32 big_rej = match file_read_bytes(full, 4) {{ Ok(_) => 0, Err(e) => match e {{ FsErr.TooLarge => 1, _ => 0 }} }};
    if (big_rej != 1) {{ return 13; }}
    // Invalid UTF-8 file rejected by file_read_utf8.
    i32 utf_rej = match file_read_utf8(full, 100) {{ Ok(_) => 0, Err(e) => match e {{ FsErr.InvalidUtf8 => 1, _ => 0 }} }};
    if (utf_rej != 1) {{ return 14; }}
    // Valid UTF-8 file round trip.
    Utf8String tleaf = match utf8_from_bytes("hello.txt") {{ Ok(v) => move(v), Err(_) => {{ return 15; }} }};
    Utf8String tpath = match path_join(dir, tleaf) {{ Ok(v) => move(v), Err(_) => {{ return 16; }} }};
    Utf8String tdata = match utf8_from_bytes("whisky") {{ Ok(v) => move(v), Err(_) => {{ return 17; }} }};
    ByteBuf tb = ByteBuf{{data: move(tdata.bytes), len: tdata.len}};
    i32 tw = match file_write_bytes(tpath, tb) {{ Ok(v) => v, Err(_) => -1 }};
    if (tw != 0) {{ return 18; }}
    Utf8String tread = match file_read_utf8(tpath, 100) {{ Ok(v) => move(v), Err(_) => {{ return 19; }} }};
    if (tread.len != 6 || tread.bytes[0] != 119 || tread.bytes[5] != 121) {{ return 20; }}
    // Missing file returns IoError.
    Utf8String missing = match utf8_from_bytes("{target_dir}/does-not-exist") {{ Ok(v) => move(v), Err(_) => {{ return 21; }} }};
    i32 miss_rej = match file_read_bytes(missing, 100) {{ Ok(_) => 0, Err(e) => match e {{ FsErr.IoError => 1, _ => 0 }} }};
    if (miss_rej != 1) {{ return 22; }}
    return 0;
}}

fn main() {{
    i32 rc = run_tests();
    if (rc != 0) {{ return rc; }}
    if (mem_metric(0) != mem_metric(1) || mem_metric(2) != 0) {{ return 99; }}
    return 0;
}}
""")
    run([still, "-O2", "--memory-metrics", str(src), "-o", work / "fs_test"], work)
    run([work / "fs_test"], work)


def test_math_and_matmul_oracle(still, work):
    rng = random.Random(42)
    m, k, n = 7, 5, 6
    a = [round(rng.uniform(-5.0, 5.0), 3) for _ in range(m * k)]
    b = [round(rng.uniform(-5.0, 5.0), 3) for _ in range(k * n)]
    expected = [[0.0] * n for _ in range(m)]
    for i in range(m):
        for j in range(n):
            expected[i][j] = sum(a[i * k + p] * b[p * n + j] for p in range(k))
    flat_expected = [v for row in expected for v in row]

    s = 4
    sq = [round(rng.uniform(-3.0, 3.0), 2) for _ in range(s * s)]
    sq_expected = [sum(sq[i * s + p] * sq[p * s + j] for p in range(s))
                   for i in range(s) for j in range(s)]

    z1 = complex(3.5, -2.25)
    z2 = complex(-1.5, 4.75)
    z_huge = complex(1e200, 1e200)
    z_huge2 = complex(2e200, -1e200)
    z_add = z1 + z2
    z_mul = z1 * z2
    z_div = z1 / z2
    z_hdiv = z_huge / z_huge2
    z_habs = math.hypot(z_huge.real, z_huge.imag)

    inits = []
    for idx, val in enumerate(a):
        inits.append(f"    a[{idx}] = {val!r};")
    for idx, val in enumerate(b):
        inits.append(f"    b[{idx}] = {val!r};")
    for idx, val in enumerate(sq):
        inits.append(f"    sq[{idx}] = {val!r};")
    checks = []
    for idx, val in enumerate(flat_expected):
        checks.append(f"    if (abs_diff(c[{idx}], {val!r}) > 1e-9) {{ return {100 + idx}; }}")
    sq_checks = []
    for idx, val in enumerate(sq_expected):
        sq_checks.append(f"    if (abs_diff(sq_out[{idx}], {val!r}) > 1e-9) {{ return {200 + idx}; }}")

    src = work / "math_test.wky"
    src.write_text(f"""
import "{STD_DIR / 'math.wky'}";

fn f64 abs_diff(f64 x, f64 y) {{ f64 d = x - y; return d < 0.0 ? -d : d; }}

fn main() {{
    owner<f64> a = own({m * k});
    owner<f64> b = own({k * n});
    owner<f64> c = own({m * n});
    owner<f64> sq = own({s * s});
    owner<f64> sq_out = own({s * s});
{chr(10).join(inits)}
    u64 before_alloc = mem_metric(0);
    i32 rc1 = match matmul_into(ref_of(c), {m}, {n}, ref_of(a), {m}, {k}, ref_of(b), {k}, {n}) {{
        Ok(v) => v, Err(_) => -1
    }};
    if (rc1 != 0) {{ return 1; }}
    // Zero heap allocations inside matmul_into.
    if (mem_metric(0) != before_alloc) {{ return 2; }}
{chr(10).join(checks)}
    // A and B aliasing each other (A * A) is valid.
    i32 rc2 = match matmul_into(ref_of(sq_out), {s}, {s}, ref_of(sq), {s}, {s}, ref_of(sq), {s}, {s}) {{
        Ok(v) => v, Err(_) => -1
    }};
    if (rc2 != 0) {{ return 3; }}
{chr(10).join(sq_checks)}
    // Empty shape succeeds without writing.
    owner<f64> empty = own(0);
    i32 rc3 = match matmul_into(ref_of(empty), 0, 0, ref_of(empty), 0, 3, ref_of(empty), 3, 0) {{
        Ok(v) => v, Err(_) => -1
    }};
    if (rc3 != 0) {{ return 4; }}
    // Shape & size rejections.
    if (match matmul_into(ref_of(c), {m}, {n}, ref_of(a), {m}, {k - 1}, ref_of(b), {k}, {n}) {{ Ok(_) => 0, Err(e) => match e {{ NumErr.InvalidShape => 1, _ => 0 }} }} != 1) {{ return 5; }}
    if (match matmul_into(ref_of(c), -1, {n}, ref_of(a), -1, {k}, ref_of(b), {k}, {n}) {{ Ok(_) => 0, Err(e) => match e {{ NumErr.InvalidShape => 1, _ => 0 }} }} != 1) {{ return 6; }}
    if (match matmul_into(ref_of(c), {m}, {n}, ref_of(a), {m}, {k}, ref_of(empty), {k}, {n}) {{ Ok(_) => 0, Err(e) => match e {{ NumErr.SizeMismatch => 1, _ => 0 }} }} != 1) {{ return 7; }}
    // Exact and partial sub-slice overlap rejection.
    if (match matmul_into(ref_of(sq), {s}, {s}, ref_of(sq), {s}, {s}, ref_of(sq_out), {s}, {s}) {{ Ok(_) => 0, Err(e) => match e {{ NumErr.AliasOverlap => 1, _ => 0 }} }} != 1) {{ return 8; }}
    owner<f64> pool = own(8);
    ref<f64> lhs = ref_slice(ref_of(pool), 0, 4);
    ref<f64> rhs = ref_slice(ref_of(pool), 2, 6);
    if (match matmul_into(lhs, 2, 2, rhs, 2, 2, ref_of(sq), 2, 2) {{ Ok(_) => 0, Err(e) => match e {{ NumErr.AliasOverlap => 1, _ => 0 }} }} != 1) {{ return 9; }}
    // Complex64 oracle checks including extreme exponents.
    Complex64 z1 = Complex64{{re: {z1.real!r}, im: {z1.imag!r}}};
    Complex64 z2 = Complex64{{re: {z2.real!r}, im: {z2.imag!r}}};
    Complex64 za = c64_add(z1, z2);
    Complex64 zm = c64_mul(z1, z2);
    Complex64 zd = c64_div(z1, z2);
    Complex64 zc = c64_conj(z1);
    if (abs_diff(za.re, {z_add.real!r}) > 1e-12 || abs_diff(za.im, {z_add.imag!r}) > 1e-12) {{ return 10; }}
    if (abs_diff(zm.re, {z_mul.real!r}) > 1e-12 || abs_diff(zm.im, {z_mul.imag!r}) > 1e-12) {{ return 11; }}
    if (abs_diff(zd.re, {z_div.real!r}) > 1e-12 || abs_diff(zd.im, {z_div.imag!r}) > 1e-12) {{ return 12; }}
    if (zc.re != {z1.real!r} || zc.im != {-z1.imag!r}) {{ return 13; }}
    Complex64 zh1 = Complex64{{re: {z_huge.real!r}, im: {z_huge.imag!r}}};
    Complex64 zh2 = Complex64{{re: {z_huge2.real!r}, im: {z_huge2.imag!r}}};
    Complex64 zhd = c64_div(zh1, zh2);
    f64 zha = c64_abs(zh1);
    if (abs_diff(zhd.re, {z_hdiv.real!r}) > 1e-12 || abs_diff(zhd.im, {z_hdiv.imag!r}) > 1e-12) {{ return 14; }}
    if (abs_diff(zha / {z_habs!r}, 1.0) > 1e-12) {{ return 15; }}
    return 0;
}}
""")
    run([still, "-O2", "--memory-metrics", str(src), "-o", work / "math_test"], work)
    run([work / "math_test"], work)


def test_coroutine_and_channel_cleanup(still, work):
    src = work / "coro_cleanup.wky"
    src.write_text("""
i64 g_dropped = 0;
struct Tracked {
    i64 id;
    owner<i64> buf;
}
impl Tracked {
    @destroy fn void done(self*) { g_dropped += 1; }
}
fn Tracked make_item(i64 id) {
    owner<i64> b = own(1);
    b[0] = id;
    return Tracked{id: id, buf: move(b)};
}
chan<Tracked> ch = make_chan(4);
fn main() {
    {
        // 1. Cancel before first step (initial suspension cleanup).
        let h1 = brew {
            Tracked never_used = make_item(10);
            drop((i32)never_used.id);
        };
        cancel(h1);
        // 2. Step once (intermediate suspension): queues item 2 and retains local item 1.
        let h2 = brew {
            Tracked local = make_item(1);
            ch <- make_item(2);
            drop((i32)local.id);
            ch <- move(local);
        };
        i32 _step = sip(h2);
        cancel(h2);
        // 3. Final suspension path: queue item 3 and complete cleanly.
        let h3 = brew {
            ch <- make_item(3);
        };
        i32 _done = sip(h3);
        release(h3);
    }
    // Release channel to destroy remaining queued messages (items 2 and 3).
    release(ch);
    // h2 held local (1) + queued (2); h3 queued (3) => exactly 3 Tracked objects dropped once.
    if (g_dropped != 3 || mem_metric(0) != mem_metric(1) || mem_metric(2) != 0) {
        println("dropped={g_dropped} alloc={mem_metric(0)} free={mem_metric(1)} live={mem_metric(2)}");
        return 1;
    }
    return 0;
}
""")
    run([still, "-O2", "--memory-metrics", str(src), "-o", work / "coro_cleanup"], work)
    run([work / "coro_cleanup"], work)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("still", type=Path)
    args = parser.parse_args()
    still = args.still.resolve()
    with tempfile.TemporaryDirectory(prefix="still-sec5-") as directory:
        work = Path(directory).resolve()
        test_text(still, work)
        test_fs(still, work)
        test_math_and_matmul_oracle(still, work)
        test_coroutine_and_channel_cleanup(still, work)
    print("PASS Section 5 text/UTF-8, fs/paths, math/matmul_into/complex64 oracles, and coroutine/channel cleanup")


if __name__ == "__main__":
    main()
