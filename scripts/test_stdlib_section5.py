#!/usr/bin/env python3
"""Verify Section 5 stdlib text/UTF-8, fs/paths, math/complex/matmul_into, and deterministic ownership cleanup."""
import argparse
import math
from pathlib import Path
import random
import tempfile

from test_support import invoke

REPO = Path(__file__).resolve().parents[1]
STD_DIR = REPO / "lib" / "std"


def run(cmd, cwd):
    result = invoke([str(x) for x in cmd], cwd, 60)
    assert result.returncode == 0, (cmd, result)
    return result


def run_program(still, work, source):
    executable = source.with_suffix("")
    for level in ("-O0", "-O2", "-O3"):
        run([still, level, source, "-o", executable], work)
        run([executable], work)


def test_text(still, work):
    src = work / "text_test.wky"
    src.write_text(f"""
import "{STD_DIR / 'text.wky'}";

fn i32 check_invalid(vec<u8> buf, i64 n) {{
    return match utf8_from_buf(buf, n) {{
        Ok(s) => {{ return 0; }},
        Err(e) => match e {{ TextErr.InvalidUtf8 => 1, _ => 0 }}
    }};
}}

fn i32 run_tests() {{
    // Valid mixed ASCII + 2-byte (U+00E9) + 3-byte (U+4E2D) + 4-byte (U+1F600) = 10 bytes, 4 codepoints.
    vec<u8> good = vec_new();
    vec_push(good, (u8)65);
    vec_push(good, (u8)195); vec_push(good, (u8)169);
    vec_push(good, (u8)228); vec_push(good, (u8)184); vec_push(good, (u8)173);
    vec_push(good, (u8)240); vec_push(good, (u8)159); vec_push(good, (u8)152); vec_push(good, (u8)128);
    Utf8String s = match utf8_from_buf(good, 10) {{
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
    vec<u8> nul_src = vec_new();
    vec_push(nul_src, (u8)97); vec_push(nul_src, (u8)0); vec_push(nul_src, (u8)98);
    Utf8String nul_str = match utf8_from_buf(nul_src, 3) {{ Ok(v) => move(v), Err(_) => {{ return 7; }} }};
    i32 nul_rej = match utf8_to_cstr(nul_str) {{ Ok(_) => 0, Err(e) => match e {{ TextErr.EmbeddedNul => 1, _ => 0 }} }};
    if (nul_rej != 1) {{ return 8; }}
    // Concatenation.
    Utf8String joined = match utf8_concat(s, nul_str) {{ Ok(v) => move(v), Err(_) => {{ return 9; }} }};
    if (utf8_byte_len(joined) != 13) {{ return 10; }}
    // Malformed sequences.
    vec<u8> b = vec_new();
    vec_push(b, (u8)0); vec_push(b, (u8)0); vec_push(b, (u8)0); vec_push(b, (u8)0);
    b[0] = 128; // lone continuation
    if (check_invalid(b, 1) != 1) {{ return 11; }}
    b[0] = 192; b[1] = 175; // overlong 2-byte '/'
    if (check_invalid(b, 2) != 1) {{ return 12; }}
    b[0] = 224; b[1] = 128; b[2] = 175; // overlong 3-byte
    if (check_invalid(b, 3) != 1) {{ return 13; }}
    b[0] = 237; b[1] = 160; b[2] = 128; // UTF-16 surrogate U+D800
    if (check_invalid(b, 3) != 1) {{ return 14; }}
    b[0] = 240; b[1] = 128; b[2] = 128; b[3] = 175; // overlong 4-byte
    if (check_invalid(b, 4) != 1) {{ return 15; }}
    b[0] = 244; b[1] = 144; b[2] = 128; b[3] = 128; // > U+10FFFF
    if (check_invalid(b, 4) != 1) {{ return 16; }}
    b[0] = 228; b[1] = 184; // truncated 3-byte
    if (check_invalid(b, 2) != 1) {{ return 17; }}
    // Literal bytes.
    Utf8String lit = match utf8_from_bytes("hi") {{ Ok(v) => move(v), Err(_) => {{ return 18; }} }};
    if (utf8_byte_len(lit) != 2) {{ return 19; }}
    Utf8String prefix = match utf8_from_buf(good, 3) {{ Ok(v) => move(v), Err(_) => {{ return 20; }} }};
    if (utf8_byte_len(prefix) != 3 || utf8_codepoint_count(prefix) != 2) {{ return 21; }}
    if (match utf8_from_buf(good, 11) {{ Ok(_) => false, Err(e) => e == TextErr.OutOfRange }} == false) {{ return 22; }}
    if (match utf8_from_buf(good, -1) {{ Ok(_) => false, Err(e) => e == TextErr.OutOfRange }} == false) {{ return 23; }}
    Utf8String empty = match utf8_from_buf(good, 0) {{ Ok(v) => move(v), Err(_) => {{ return 24; }} }};
    if (utf8_byte_len(empty) != 0 || utf8_codepoint_count(empty) != 0) {{ return 25; }}
    [3]u8 cstr = {{195, 169, 0}};
    unsafe {{
        Utf8String from_c = match utf8_from_cstr(&cstr[0], 2) {{ Ok(v) => move(v), Err(_) => {{ return 26; }} }};
        if (utf8_byte_len(from_c) != 2 || utf8_codepoint_count(from_c) != 1) {{ return 27; }}
        if (match utf8_from_cstr(&cstr[0], 1) {{ Ok(_) => false, Err(e) => e == TextErr.OutOfRange }} == false) {{ return 28; }}
    }}
    return 0;
}}

fn main() {{
    return run_tests();
}}
""")
    run_program(still, work, src)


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
    Utf8String empty = match utf8_from_bytes("{target_dir}/empty.bin") {{ Ok(v) => move(v), Err(_) => {{ return 23; }} }};
    ByteBuf empty_file = match file_read_bytes(empty, 0) {{ Ok(v) => move(v), Err(_) => {{ return 24; }} }};
    if (empty_file.len != 0) {{ return 25; }}
    Utf8String empty_text = match file_read_utf8(empty, 0) {{ Ok(v) => move(v), Err(_) => {{ return 26; }} }};
    if (utf8_byte_len(empty_text) != 0) {{ return 27; }}
    return 0;
}}

fn main() {{
    return run_tests();
}}
""")
    (work / "fs-sub" / "empty.bin").write_bytes(b"")
    run_program(still, work, src)
    assert (work / "fs-sub" / "data.bin").read_bytes() == b"A\x00B\xffC"
    assert (work / "fs-sub" / "hello.txt").read_bytes() == b"whisky"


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
    for val in a:
        inits.append(f"    vec_push(a, {val!r});")
    for val in b:
        inits.append(f"    vec_push(b, {val!r});")
    for _ in range(m * n):
        inits.append("    vec_push(c, 0.0);")
    for val in sq:
        inits.append(f"    vec_push(sq, {val!r});")
    for _ in range(s * s):
        inits.append("    vec_push(sq_out, 0.0);")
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
    vec<f64> a = vec_new();
    vec<f64> b = vec_new();
    vec<f64> c = vec_new();
    vec<f64> sq = vec_new();
    vec<f64> sq_out = vec_new();
    vec<f64> empty = vec_new();
{chr(10).join(inits)}
    i32 rc1 = match matmul_into(mut c, {m}, {n}, a, {m}, {k}, b, {k}, {n}) {{
        Ok(v) => v, Err(_) => -1
    }};
    if (rc1 != 0) {{ return 1; }}
{chr(10).join(checks)}
    // A and B aliasing each other (A * A) is valid because both are read-only borrows.
    i32 rc2 = match matmul_into(mut sq_out, {s}, {s}, sq, {s}, {s}, sq, {s}, {s}) {{
        Ok(v) => v, Err(_) => -1
    }};
    if (rc2 != 0) {{ return 3; }}
{chr(10).join(sq_checks)}
    // Empty shape succeeds without writing.
    i32 rc3 = match matmul_into(mut empty, 0, 0, a, 0, 3, b, 3, 0) {{
        Ok(v) => v, Err(_) => -1
    }};
    if (rc3 != 0) {{ return 4; }}
    // Shape & size rejections.
    if (match matmul_into(mut c, {m}, {n}, a, {m}, {k - 1}, b, {k}, {n}) {{ Ok(_) => 0, Err(e) => match e {{ NumErr.InvalidShape => 1, _ => 0 }} }} != 1) {{ return 5; }}
    if (match matmul_into(mut c, -1, {n}, a, -1, {k}, b, {k}, {n}) {{ Ok(_) => 0, Err(e) => match e {{ NumErr.InvalidShape => 1, _ => 0 }} }} != 1) {{ return 6; }}
    if (match matmul_into(mut c, {m}, {n}, a, {m}, {k}, empty, {k}, {n}) {{ Ok(_) => 0, Err(e) => match e {{ NumErr.SizeMismatch => 1, _ => 0 }} }} != 1) {{ return 7; }}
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
    run_program(still, work, src)

    # Compile-time exclusivity check: aliasing `mut c` with `a` MUST be rejected at compile time!
    bad_alias = work / "bad_matmul_alias.wky"
    bad_alias.write_text(f"""
import "{STD_DIR / 'math.wky'}";
fn main() {{
    vec<f64> sq = vec_new();
    vec<f64> other = vec_new();
    vec_push(sq, 1.0);
    vec_push(other, 2.0);
    auto _ = matmul_into(mut sq, 1, 1, sq, 1, 1, other, 1, 1);
    return 0;
}}
""")
    rej = invoke([str(still), "--check", str(bad_alias)], work, 30)
    assert rej.returncode == 1, rej
    assert b"cannot read `sq`" in rej.stderr and b"holds exclusive `mut` origin" in rej.stderr, rej


def test_deterministic_cleanup_and_errdefer(still, work):
    src = work / "cleanup_test.wky"
    src.write_text("""
i64 g_steps = 0;

fn i32 work_with_errdefer(i32 fail_flag) {
    g_steps = g_steps * 10 + 1;
    errdefer { g_steps = g_steps * 10 + 9; }
    defer { g_steps = g_steps * 10 + 2; }
    if (fail_flag != 0) {
        return Err(1);
    }
    return 0;
}

fn main() {
    g_steps = 0;
    if (work_with_errdefer(0) != 0) { return 1; }
    // Normal return: 1 -> defer 2 => 12 (errdefer NOT run).
    if (g_steps != 12) { return 2; }
    g_steps = 0;
    if (work_with_errdefer(1) != 1) { return 3; }
    // Err return: 1 -> errdefer 9 -> defer 2 => 192.
    if (g_steps != 192) { return 4; }
    return 0;
}
""")
    run_program(still, work, src)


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
        test_deterministic_cleanup_and_errdefer(still, work)
    print("PASS Section 5 text/UTF-8, fs/paths, math/matmul_into/complex64 oracles, and deterministic cleanup")


if __name__ == "__main__":
    main()
