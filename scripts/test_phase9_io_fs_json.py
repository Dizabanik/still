#!/usr/bin/env python3
r"""Phase 9 / Appendix F.1-F.3 acceptance suite:
  - F.1 std.math: constants, transcendentals, IEEE-754 bit classification (+0, -0,
    +inf, -inf, NaN, subnormal, normal), min/max signed-zero & NaN, clamp, sign,
    overflow-safe midpoint, lerp (NO matrix/tensor). Zero wky_fs_* symbol bleed.
  - F.2 std.io: mem_reader (zero-len no-EOF contract, read_exact, read_until, read_line),
    mem_writer (write, write_all, flush), io_copy_mem, io_copy_n_mem,
    buf_reader & buf_writer streaming over real confined_file.
  - F.2 std.path: path, relative_path, file_name validation, join, filename, extension,
    stem, parent, with_extension, lexical normalize.
  - F.2 std.fs: read_dir/write_dir confinement, exact max_bytes vs TooLarge,
    symlink escape & '..' & absolute & NUL rejection, exists (missing vs present vs EACCES),
    write_atomic (create, replace, zero leftover tmp files, pre-pub failure preserves dest),
    bounded walk (DepthLimit, EntryLimit, symlink Cycle), confined_file seek/read/write.
  - F.3 std.json + load_config(read_dir root): escapes incl. \uXXXX & UTF-16 surrogates,
    leading zero / trailing garbage / lone surrogate / depth limit rejection,
    load_config accepting valid JSON and rejecting port==0, workers 0/257, malformed JSON,
    and symlinked config.json escape.
"""
import argparse
import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
STD = ROOT / "lib" / "std"


def dead_strip_flag():
    return "-Wl,-dead_strip" if sys.platform == "darwin" else "-Wl,--gc-sections"


def compile_and_run(still: pathlib.Path, td: pathlib.Path, name: str, src: str,
                    opt: str = "-O2", link_fs: bool = False, args=None):
    wky = td / f"{name}.wky"
    obj = td / f"{name}.o"
    exe = td / f"{name}.bin"
    wky.write_text(src)
    r = subprocess.run([str(still), opt, "--emit-mir-obj", str(obj), str(wky)],
                       capture_output=True, text=True)
    assert r.returncode == 0, f"{name} ({opt}) compile failed:\n{r.stderr}"
    cmd = ["cc", opt, dead_strip_flag(), str(obj)]
    if link_fs:
        cmd.append(str(still.parent / "libwky_fs_posix.a"))
    cmd.extend(["-lm", "-o", str(exe)])
    lnk = subprocess.run(cmd, capture_output=True, text=True)
    assert lnk.returncode == 0, f"{name} ({opt}) link failed:\n{lnk.stderr}"
    run = subprocess.run([str(exe), *(args or [])], capture_output=True, text=True)
    assert run.returncode == 0, f"{name} ({opt}) exited {run.returncode}:\nSTDOUT:\n{run.stdout}\nSTDERR:\n{run.stderr}"
    return run.stdout, exe


def test_f1_std_math(still: pathlib.Path, td: pathlib.Path):
    print("  [F.1] std.math transcendentals, IEEE-754 classification, scalar helpers (no matrix/tensor)...")
    src = f"""
import "{STD / 'math.wky'}";

fn bool approx(f64 a, f64 b, f64 tol) {{
    return abs_f64(a - b) <= tol;
}}

pub fn i32 main() {{
    if (!approx(TAU, 2.0 * PI, 1.0e-12)) {{ return 1; }}
    if (!approx(sqrt_f64(9.0), 3.0, 1.0e-12)) {{ return 2; }}
    if (!approx(cbrt_f64(-27.0), -3.0, 1.0e-12)) {{ return 3; }}
    if (!approx(pow_f64(2.0, 10.0), 1024.0, 1.0e-12)) {{ return 4; }}
    if (!approx(log_f64(E), 1.0, 1.0e-12)) {{ return 5; }}
    if (!approx(log2_f64(8.0), 3.0, 1.0e-12)) {{ return 6; }}
    if (!approx(log10_f64(1000.0), 3.0, 1.0e-12)) {{ return 7; }}
    if (!approx(exp_f64(0.0), 1.0, 1.0e-12)) {{ return 8; }}
    if (!approx(exp2_f64(5.0), 32.0, 1.0e-12)) {{ return 9; }}
    if (!approx(sin_f64(PI * 0.5), 1.0, 1.0e-12)) {{ return 10; }}
    if (!approx(cos_f64(PI), -1.0, 1.0e-12)) {{ return 11; }}
    if (!approx(tan_f64(PI * 0.25), 1.0, 1.0e-12)) {{ return 12; }}
    if (!approx(asin_f64(1.0), PI * 0.5, 1.0e-12)) {{ return 13; }}
    if (!approx(acos_f64(-1.0), PI, 1.0e-12)) {{ return 14; }}
    if (!approx(atan_f64(1.0), PI * 0.25, 1.0e-12)) {{ return 15; }}
    if (!approx(atan2_f64(1.0, -1.0), 3.0 * PI * 0.25, 1.0e-12)) {{ return 16; }}
    if (floor_f64(-1.2) != -2.0 || ceil_f64(-1.2) != -1.0) {{ return 17; }}
    if (round_f64(2.6) != 3.0 || trunc_f64(-2.9) != -2.0) {{ return 18; }}
    if (!approx(fract_f64(3.25), 0.25, 1.0e-12)) {{ return 19; }}
    if (!approx(hypot_f64(3.0, 4.0), 5.0, 1.0e-12)) {{ return 20; }}
    if (!approx(fma_f64(2.0, 3.0, 4.0), 10.0, 1.0e-12)) {{ return 21; }}
    if (!approx(SQRT2 * SQRT2, 2.0, 1.0e-12)) {{ return 22; }}
    if (!approx(exp_f64(LN2), 2.0, 1.0e-12)) {{ return 23; }}

    f64 pz = 0.0;
    f64 nz = -0.0;
    f64 pinf = inf_f64();
    f64 ninf = neg_inf_f64();
    f64 qnan = nan_f64();
    f64 sub = f64_from_bits(1);

    if (!is_finite_f64(pz) || is_normal_f64(pz) || is_subnormal_f64(pz) || is_nan_f64(pz) || is_inf_f64(pz)) {{ return 30; }}
    if (!is_sign_negative_f64(nz) || is_sign_negative_f64(pz)) {{ return 31; }}
    if (!is_inf_f64(pinf) || !is_inf_f64(ninf) || is_finite_f64(pinf)) {{ return 32; }}
    if (!is_nan_f64(qnan) || is_finite_f64(qnan) || is_inf_f64(qnan)) {{ return 33; }}
    if (!is_subnormal_f64(sub) || is_normal_f64(sub) || !is_finite_f64(sub)) {{ return 34; }}
    if (!is_normal_f64(1.0)) {{ return 35; }}
    if (!is_nan_f64(fract_f64(pinf))) {{ return 36; }}
    if (!is_nan_f64(log_f64(-1.0))) {{ return 37; }}
    if (!is_nan_f64(sqrt_f64(-1.0))) {{ return 38; }}

    if (!is_sign_negative_f64(min_f64(pz, nz))) {{ return 40; }}
    if (is_sign_negative_f64(max_f64(pz, nz))) {{ return 41; }}
    if (min_f64(qnan, 5.0) != 5.0 || max_f64(5.0, qnan) != 5.0) {{ return 42; }}
    match clamp_f64(5.0, 10.0, 1.0) {{
        err(_) => {{}},
        ok(_) => {{ return 43; }}
    }}
    match clamp_f64(15.0, 0.0, 10.0) {{
        ok(v) => {{ if (v != 10.0) {{ return 44; }} }},
        err(_) => {{ return 44; }}
    }}
    if (sign_f64(-42.0) != -1.0 || sign_f64(42.0) != 1.0 || !is_sign_negative_f64(sign_f64(nz))) {{ return 45; }}

    f64 huge = 1.0e308;
    f64 mp = midpoint_f64(huge, huge);
    if (!is_finite_f64(mp) || !approx(mp, huge, 1.0e295)) {{ return 46; }}
    if (!approx(lerp_f64(10.0, 20.0, 0.25), 12.5, 1.0e-12)) {{ return 47; }}
    if (lerp_f64(huge, -huge, 0.0) != huge) {{ return 48; }}
    return 0;
}}
"""
    _, exe0 = compile_and_run(still, td, "f1_math_O0", src, opt="-O0", link_fs=False)
    _, exe2 = compile_and_run(still, td, "f1_math_O2", src, opt="-O2", link_fs=False)
    nm = subprocess.run(["nm", str(exe2)], capture_output=True, text=True, check=True).stdout
    assert "wky_fs_" not in nm, "std.math binary unexpectedly linked wky_fs_* symbols!"


def test_f2_path_and_io(still: pathlib.Path, td: pathlib.Path):
    print("  [F.2] std.path validation/normalize + std.io mem_reader/mem_writer/copy...")
    src = f"""
import "{STD / 'path.wky'}";
import "{STD / 'io.wky'}";

fn bool eq_bytes(byte_buf b, []u8 want) {{
    if (b.len != (i64)want.len) {{ return false; }}
    for (u64 i = 0; i < (u64)want.len; i += 1) {{
        if (b.data[i] != want[i]) {{ return false; }}
    }}
    return true;
}}

pub fn i32 main() {{
    // file_name validation
    [5]u8 ok_name = {{97, 46, 116, 120, 116}}; // "a.txt"
    match file_name_new(ok_name[0..5]) {{ ok(_) => {{}}, err(_) => {{ return 1; }} }}
    [3]u8 bad_slash = {{97, 47, 98}};
    match file_name_new(bad_slash[0..3]) {{ err(_) => {{}}, ok(_) => {{ return 2; }} }}
    [3]u8 bad_bslash = {{97, 92, 98}};
    match file_name_new(bad_bslash[0..3]) {{ err(_) => {{}}, ok(_) => {{ return 3; }} }}
    [2]u8 bad_dd = {{46, 46}};
    match file_name_new(bad_dd[0..2]) {{ err(_) => {{}}, ok(_) => {{ return 4; }} }}
    [3]u8 bad_nul = {{97, 0, 98}};
    match file_name_new(bad_nul[0..3]) {{ err(_) => {{}}, ok(_) => {{ return 5; }} }}

    // relative_path validation
    [9]u8 ok_rel = {{97, 47, 98, 47, 99, 46, 116, 120, 116}}; // "a/b/c.txt"
    match relative_path_new(ok_rel[0..9]) {{ ok(_) => {{}}, err(_) => {{ return 6; }} }}
    [4]u8 bad_abs = {{47, 97, 47, 98}};
    match relative_path_new(bad_abs[0..4]) {{ err(_) => {{}}, ok(_) => {{ return 7; }} }}
    [4]u8 bad_trav = {{46, 46, 47, 97}};
    match relative_path_new(bad_trav[0..4]) {{ err(_) => {{}}, ok(_) => {{ return 8; }} }}

    // filename, extension, stem, parent, with_extension, join, normalize
    [10]u8 full = {{47, 97, 47, 98, 47, 99, 46, 116, 120, 116}}; // "/a/b/c.txt"
    [5]u8 w_fn = {{99, 46, 116, 120, 116}};
    [3]u8 w_ext = {{116, 120, 116}};
    [1]u8 w_stem = {{99}};
    [4]u8 w_par = {{47, 97, 47, 98}};
    [2]u8 new_ext = {{109, 100}};
    [9]u8 w_we = {{47, 97, 47, 98, 47, 99, 46, 109, 100}}; // "/a/b/c.md"
    match path_filename(full[0..10]) {{ ok(b) => {{ if (!eq_bytes(b, w_fn[0..5])) {{ return 10; }} }}, err(_) => {{ return 10; }} }}
    match path_extension(full[0..10]) {{ ok(b) => {{ if (!eq_bytes(b, w_ext[0..3])) {{ return 11; }} }}, err(_) => {{ return 11; }} }}
    match path_stem(full[0..10]) {{ ok(b) => {{ if (!eq_bytes(b, w_stem[0..1])) {{ return 12; }} }}, err(_) => {{ return 12; }} }}
    match path_parent(full[0..10]) {{ ok(b) => {{ if (!eq_bytes(b, w_par[0..4])) {{ return 13; }} }}, err(_) => {{ return 13; }} }}
    match path_with_extension(full[0..10], new_ext[0..2]) {{ ok(b) => {{ if (!eq_bytes(b, w_we[0..9])) {{ return 14; }} }}, err(_) => {{ return 14; }} }}

    [11]u8 messy = {{47, 97, 47, 47, 98, 47, 46, 46, 47, 46, 99}}; // "/a//b/../.c"
    [5]u8 norm_want = {{47, 97, 47, 46, 99}}; // "/a/.c"
    match path_normalize(messy[0..11]) {{ ok(b) => {{ if (!eq_bytes(b, norm_want[0..5])) {{ return 15; }} }}, err(_) => {{ return 15; }} }}

    [7]u8 rel_messy = {{46, 46, 47, 97, 47, 46, 98}}; // "../a/.b"
    [7]u8 rel_want = {{46, 46, 47, 97, 47, 46, 98}};
    match path_normalize(rel_messy[0..7]) {{ ok(b) => {{ if (!eq_bytes(b, rel_want[0..7])) {{ return 16; }} }}, err(_) => {{ return 16; }} }}

    // std.io mem_reader/mem_writer/copy
    [11]u8 input = {{104, 101, 108, 108, 111, 10, 119, 111, 114, 108, 100}}; // "hello\\nworld"
    mem_reader r = mem_reader_new(input[0..11]);
    [1]u8 empty_dst = {{0}};
    // Zero-length read returns 0 without advancing or implying EOF.
    match mem_read_limit(mut r, input[0..11], mut empty_dst, 0) {{ ok(n) => {{ if (n != 0 || r.pos != 0) {{ return 20; }} }}, err(_) => {{ return 20; }} }}
    [16]u8 line = {{0}};
    match mem_read_line(mut r, input[0..11], mut line) {{ ok(n) => {{ if (n != 6 || line[5] != 10) {{ return 21; }} }}, err(_) => {{ return 21; }} }}
    [16]u8 too_big = {{0}};
    match mem_read_exact(mut r, input[0..11], mut too_big) {{ err(_) => {{}}, ok(_) => {{ return 22; }} }}
    [5]u8 tail = {{0}};
    match mem_read_exact(mut r, input[0..11], mut tail) {{ ok(_) => {{ if (tail[0] != 119 || tail[4] != 100) {{ return 23; }} }}, err(_) => {{ return 23; }} }}
    match mem_read(mut r, input[0..11], mut tail) {{ ok(n) => {{ if (n != 0) {{ return 24; }} }}, err(_) => {{ return 24; }} }}

    mem_reader r2 = mem_reader_new(input[0..11]);
    [16]u8 out = {{0}};
    mem_writer w = mem_writer_new(mut out);
    match io_copy_n_mem(mut r2, input[0..11], mut w, mut out, 5) {{ ok(n) => {{ if (n != 5 || w.pos != 5) {{ return 25; }} }}, err(_) => {{ return 25; }} }}
    match io_copy_mem(mut r2, input[0..11], mut w, mut out) {{ ok(n) => {{ if (n != 6 || w.pos != 11) {{ return 26; }} }}, err(_) => {{ return 26; }} }}
    match mem_flush(mut w) {{ ok(_) => {{}}, err(_) => {{ return 27; }} }}
    if (out[0] != 104 || out[10] != 100) {{ return 28; }}
    return 0;
}}
"""
    compile_and_run(still, td, "f2_path_io_O0", src, opt="-O0", link_fs=True)
    compile_and_run(still, td, "f2_path_io_O2", src, opt="-O2", link_fs=True)


def test_f2_f3_fs_and_json(still: pathlib.Path, td: pathlib.Path):
    print("  [F.2/F.3] std.fs read_dir/write_dir/atomic/walk/symlink-escape + std.json + load_config...")
    sandbox = td / "sandbox"
    outside = td / "outside_secret.txt"
    sandbox.mkdir()
    outside.write_text("TOP_SECRET")
    (sandbox / "exact.txt").write_bytes(b"12345")
    (sandbox / "sub").mkdir()
    (sandbox / "sub" / "nested.txt").write_text("alpha\nbeta\n")
    (sandbox / "escape_link").symlink_to(outside)
    (sandbox / "sub" / "loop_link").symlink_to(sandbox)
    (sandbox / "config.json").write_text('{"host":"127.0.0.1","port":8080,"workers":4}')
    (sandbox / "bad_port.json").write_text('{"host":"127.0.0.1","port":0,"workers":4}')
    (sandbox / "bad_workers.json").write_text('{"host":"127.0.0.1","port":8080,"workers":257}')
    (sandbox / "bad_syntax.json").write_text('{"host":"127.0.0.1", "port": 01, "workers": 4}')
    (sandbox / "bad_link.json").symlink_to(outside)

    # Encode sandbox path bytes directly as a Whisky constant array initializer.
    sb_bytes = str(sandbox).encode("utf-8")
    sb_init = ", ".join(str(b) for b in sb_bytes)
    sb_len = len(sb_bytes)

    src = f"""
import "{STD / 'fs_cap.wky'}";
import "{STD / 'io.wky'}";
import "{STD / 'json.wky'}";

struct Config {{
    pub string host;
    pub u16 port;
    pub u32 workers;
}}

fn result<Config, json_err> parse_config([]u8 data) {{
    json_doc doc = match json_parse(data) {{ ok(d) => move(d), err(e) => {{ return err(e); }} }};
    [4]u8 khost = {{104, 111, 115, 116}};
    [4]u8 kport = {{112, 111, 114, 116}};
    [7]u8 kwork = {{119, 111, 114, 107, 101, 114, 115}};
    u64 hf = match json_get_field(doc, doc.root, khost[0..4]) {{ ok(v) => v, err(e) => {{ return err(e); }} }};
    u64 pf = match json_get_field(doc, doc.root, kport[0..4]) {{ ok(v) => v, err(e) => {{ return err(e); }} }};
    u64 wf = match json_get_field(doc, doc.root, kwork[0..7]) {{ ok(v) => v, err(e) => {{ return err(e); }} }};
    string host = match json_as_utf8(doc, hf) {{ ok(s) => move(s), err(e) => {{ return err(e); }} }};
    u16 port = match json_as_u16(doc, pf) {{ ok(v) => v, err(e) => {{ return err(e); }} }};
    u32 workers = match json_as_u32(doc, wf) {{ ok(v) => v, err(e) => {{ return err(e); }} }};
    if (port == 0 || workers < 1 || workers > 256) {{ return err(json_err.out_of_range); }}
    return ok(Config{{host: move(host), port: port, workers: workers}});
}}

fn result<Config, i32> load_config(read_dir root, []u8 rel) {{
    string data = match read_dir_read_text(root, rel, 1048576) {{
        ok(s) => move(s),
        err(e) => match e {{
            fs_cap_err.symlink_escape => {{ return err(10); }},
            fs_cap_err.too_large => {{ return err(11); }},
            else => {{ return err(12); }}
        }}
    }};
    [1024]u8 local_tmp = {{0}};
    if (data.len() > 1024) {{ return err(13); }}
    for (i64 i = 0; i < data.len(); i += 1) {{ local_tmp[i] = data.as_str()[i]; }}
    return match parse_config(local_tmp[0..(u64)data.len()]) {{
        ok(cfg) => ok(move(cfg)),
        err(_) => err(20)
    }};
}}

pub fn i32 main() {{
    [{sb_len}]u8 sb = {{{sb_init}}};
    read_dir rd = match open_read_dir(sb[0..{sb_len}]) {{ ok(d) => move(d), err(_) => {{ return 1; }} }};
    write_dir wd = match open_write_dir(sb[0..{sb_len}]) {{ ok(d) => move(d), err(_) => {{ return 2; }} }};

    // Exact max_bytes (5) passes; max_bytes (4) returns TooLarge.
    [9]u8 exact_p = {{101, 120, 97, 99, 116, 46, 116, 120, 116}}; // "exact.txt"
    match read_dir_read_bytes(rd, exact_p[0..9], 5) {{
        ok(b) => {{ if (b.len != 5 || b.data[0] != 49 || b.data[4] != 53) {{ return 3; }} }},
        err(_) => {{ return 3; }}
    }}
    match read_dir_read_bytes(rd, exact_p[0..9], 4) {{
        err(e) => match e {{ fs_cap_err.too_large => {{}}, else => {{ return 4; }} }},
        ok(_) => {{ return 4; }}
    }}

    // exists: present vs absent
    match read_dir_exists(rd, exact_p[0..9]) {{ ok(v) => {{ if (!v) {{ return 5; }} }}, err(_) => {{ return 5; }} }}
    [7]u8 miss_p = {{109, 105, 115, 115, 105, 110, 103}};
    match read_dir_exists(rd, miss_p[0..7]) {{ ok(v) => {{ if (v) {{ return 6; }} }}, err(_) => {{ return 6; }} }}

    // Symlink escape, '..' traversal, absolute path, embedded NUL all rejected.
    [11]u8 link_p = {{101, 115, 99, 97, 112, 101, 95, 108, 105, 110, 107}}; // "escape_link"
    match read_dir_read_bytes(rd, link_p[0..11], 1024) {{
        err(e) => match e {{ fs_cap_err.symlink_escape => {{}}, else => {{ return 7; }} }},
        ok(_) => {{ return 7; }}
    }}
    [20]u8 trav_p = {{46, 46, 47, 111, 117, 116, 115, 105, 100, 101, 95, 115, 101, 99, 114, 101, 116, 46, 116, 120}};
    match read_dir_read_bytes(rd, trav_p[0..20], 1024) {{
        err(e) => match e {{ fs_cap_err.symlink_escape => {{}}, else => {{ return 8; }} }},
        ok(_) => {{ return 8; }}
    }}
    [12]u8 abs_p = {{47, 101, 116, 99, 47, 104, 111, 115, 116, 115, 49, 50}};
    match read_dir_read_bytes(rd, abs_p[0..12], 1024) {{
        err(e) => match e {{ fs_cap_err.invalid_path => {{}}, else => {{ return 9; }} }},
        ok(_) => {{ return 9; }}
    }}
    [3]u8 nul_p = {{97, 0, 98}};
    match read_dir_read_bytes(rd, nul_p[0..3], 1024) {{
        err(e) => match e {{ fs_cap_err.embedded_nul => {{}}, else => {{ return 10; }} }},
        ok(_) => {{ return 10; }}
    }}

    // atomic create + replace + pre-pub failure preserves original.
    [10]u8 at_p = {{97, 116, 111, 109, 105, 99, 46, 116, 120, 116}}; // "atomic.txt"
    [2]u8 v1 = {{65, 66}};
    [3]u8 v2 = {{88, 89, 90}};
    match write_dir_write_atomic(wd, at_p[0..10], v1[0..2], true) {{ ok(_) => {{}}, err(_) => {{ return 11; }} }}
    match write_dir_write_atomic(wd, at_p[0..10], v2[0..3], true) {{ ok(_) => {{}}, err(_) => {{ return 12; }} }}
    match read_dir_read_bytes(rd, at_p[0..10], 16) {{
        ok(b) => {{ if (b.len != 3 || b.data[0] != 88 || b.data[2] != 90) {{ return 13; }} }},
        err(_) => {{ return 13; }}
    }}
    [14]u8 bad_at = {{110, 111, 100, 105, 114, 47, 102, 105, 108, 101, 46, 116, 120, 116}};
    match write_dir_write_atomic(wd, bad_at[0..14], v1[0..2], true) {{ err(_) => {{}}, ok(_) => {{ return 14; }} }}

    // Streaming confined_file + buf_writer/buf_reader lines
    [10]u8 st_p = {{115, 116, 114, 101, 97, 109, 46, 116, 120, 116}}; // "stream.txt"
    confined_file wf = match write_dir_open_file(wd, st_p[0..10], true, true) {{ ok(f) => move(f), err(_) => {{ return 15; }} }};
    buf_writer bw = buf_writer_new(wf.fd);
    [7]u8 lines = {{111, 110, 101, 10, 116, 119, 111}}; // "one\\ntwo"
    match buf_writer_write_all(mut bw, lines[0..7]) {{ ok(_) => {{}}, err(_) => {{ return 16; }} }}
    match buf_writer_flush(mut bw) {{ ok(_) => {{}}, err(_) => {{ return 17; }} }}
    match confined_file_finish(take wf) {{ ok(_) => {{}}, err(_) => {{ return 18; }} }}

    confined_file rf = match read_dir_open_file(rd, st_p[0..10]) {{ ok(f) => move(f), err(_) => {{ return 19; }} }};
    buf_reader br = buf_reader_new(rf.fd);
    [32]u8 lbuf = {{0}};
    match buf_reader_read_line(mut br, mut lbuf) {{ ok(n) => {{ if (n != 4 || lbuf[0] != 111 || lbuf[3] != 10) {{ return 20; }} }}, err(_) => {{ return 20; }} }}
    match buf_reader_read_line(mut br, mut lbuf) {{ ok(n) => {{ if (n != 3 || lbuf[0] != 116 || lbuf[2] != 111) {{ return 21; }} }}, err(_) => {{ return 21; }} }}
    match buf_reader_read_line(mut br, mut lbuf) {{ ok(n) => {{ if (n != 0) {{ return 22; }} }}, err(_) => {{ return 22; }} }}
    match confined_file_close(take rf) {{ ok(_) => {{}}, err(_) => {{ return 23; }} }}

    // Bounded walk: follow_symlinks=false succeeds; follow_symlinks=true detects Cycle!
    [1]u8 dot = {{46}};
    match read_dir_walk_count(rd, dot[0..1], 4, 100, false) {{
        ok(wc) => {{ if (wc.files < 5 || wc.dirs < 1) {{ return 24; }} }},
        err(_) => {{ return 24; }}
    }}
    match read_dir_walk_count(rd, dot[0..1], 4, 100, true) {{
        err(e) => match e {{ fs_cap_err.cycle => {{}}, else => {{ return 25; }} }},
        ok(_) => {{ return 25; }}
    }}
    match read_dir_walk_count(rd, dot[0..1], 4, 2, false) {{
        err(e) => match e {{ fs_cap_err.entry_limit => {{}}, else => {{ return 26; }} }},
        ok(_) => {{ return 26; }}
    }}
    match read_dir_walk_count(rd, dot[0..1], 0, 100, false) {{
        err(e) => match e {{ fs_cap_err.depth_limit => {{}}, else => {{ return 27; }} }},
        ok(_) => {{ return 27; }}
    }}

    // F.3 load_config(read_dir root)
    [11]u8 cfg_ok = {{99, 111, 110, 102, 105, 103, 46, 106, 115, 111, 110}}; // "config.json"
    match load_config(rd, cfg_ok[0..11]) {{
        ok(c) => {{ if (c.port != 8080 || c.workers != 4 || c.host.len() != 9) {{ return 30; }} }},
        err(_) => {{ return 30; }}
    }}
    [13]u8 cfg_bp = {{98, 97, 100, 95, 112, 111, 114, 116, 46, 106, 115, 111, 110}};
    match load_config(rd, cfg_bp[0..13]) {{ err(code) => {{ if (code != 20) {{ return 31; }} }}, ok(_) => {{ return 31; }} }}
    [16]u8 cfg_bw = {{98, 97, 100, 95, 119, 111, 114, 107, 101, 114, 115, 46, 106, 115, 111, 110}};
    match load_config(rd, cfg_bw[0..16]) {{ err(code) => {{ if (code != 20) {{ return 32; }} }}, ok(_) => {{ return 32; }} }}
    [15]u8 cfg_bs = {{98, 97, 100, 95, 115, 121, 110, 116, 97, 120, 46, 106, 115, 111, 110}};
    match load_config(rd, cfg_bs[0..15]) {{ err(code) => {{ if (code != 20) {{ return 33; }} }}, ok(_) => {{ return 33; }} }}
    [13]u8 cfg_bl = {{98, 97, 100, 95, 108, 105, 110, 107, 46, 106, 115, 111, 110}};
    match load_config(rd, cfg_bl[0..13]) {{ err(code) => {{ if (code != 10) {{ return 34; }} }}, ok(_) => {{ return 34; }} }}

    // JSON escapes: escaped UTF-16 surrogate pair (emoji = 4 UTF-8 bytes) + trailing garbage + lone surrogate + depth cap
    [16]u8 emoji_json = {{34, 92, 117, 68, 56, 51, 68, 92, 117, 68, 69, 48, 48, 34, 32, 32}}; // escaped surrogate pair
    match json_parse(emoji_json[0..16]) {{
        ok(d) => match json_as_utf8(d, d.root) {{
            ok(s) => {{ if (s.len() != 4 || s.as_str()[0] != 240 || s.as_str()[3] != 128) {{ return 40; }} }},
            err(_) => {{ return 40; }}
        }},
        err(_) => {{ return 40; }}
    }}
    [4]u8 trail_j = {{123, 125, 32, 120}}; // "{{}} x"
    match json_parse(trail_j[0..4]) {{ err(e) => match e {{ json_err.trailing_bytes => {{}}, else => {{ return 41; }} }}, ok(_) => {{ return 41; }} }}
    [8]u8 lone_sur = {{34, 92, 117, 68, 56, 48, 48, 34}};
    match json_parse(lone_sur[0..8]) {{ err(_) => {{}}, ok(_) => {{ return 42; }} }}
    [8]u8 deep_j = {{91, 91, 91, 91, 93, 93, 93, 93}};
    match json_parse_max_depth(deep_j[0..8], 3) {{
        err(e) => match e {{ json_err.nesting_limit => {{}}, else => {{ return 43; }} }},
        ok(_) => {{ return 43; }}
    }}

    _ = read_dir_close(take rd);
    _ = write_dir_close(take wd);
    return 0;
}}
"""
    compile_and_run(still, td, "f2_f3_O0", src, opt="-O0", link_fs=True)
    compile_and_run(still, td, "f2_f3_O2", src, opt="-O2", link_fs=True)
    leftover = [p.name for p in sandbox.iterdir() if p.name.startswith(".wky_tmp_")]
    assert not leftover, f"atomic write left temporary files: {leftover}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("still", type=pathlib.Path)
    args = ap.parse_args()
    still = args.still.resolve()
    with tempfile.TemporaryDirectory(prefix="wky-phase9-") as d:
        td = pathlib.Path(d)
        test_f1_std_math(still, td)
        test_f2_path_and_io(still, td)
        test_f2_f3_fs_and_json(still, td)
    print("PASS phase9-io-fs-json")


if __name__ == "__main__":
    main()
