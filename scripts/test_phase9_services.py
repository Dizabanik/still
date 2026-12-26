#!/usr/bin/env python3
"""Phase 9 services acceptance suite:
  - std.time: Instant, Timestamp, Duration checked arithmetic, MockClock, Gregorian calendar
  - std.random: deterministic xoshiro256** PRNG + unbiased range + getentropy (>256B chunks)
  - std.encoding: Hex, RFC 4648 Base64 std + URL-safe no-pad, strict canonical/padding, endian
  - std.os: pid, platform, bounded env_get_into, getcwd_into
  - std.process: explicit argv (no shell injection), capture caps, timeout kill, spawn/wait
  - std.log: level filtering, escaping, atomic BufferTooSmall, structured kv
  - std.fs_cap conveniences: create_dirs, stat, append, copy, rename, remove_file/dir
  - std.io StackBufReader: zero-heap 4096B buffered reader returned via sret
  - std.json json_write_into: full round-trip incl. floats & escapes & OOM rejection
  - Symbol isolation: pure modules pull zero OS/fs/net/collection runtime symbols
"""
import argparse
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
STD = ROOT / "lib" / "std"


def dead_strip_flag():
    return "-Wl,-dead_strip" if sys.platform == "darwin" else "-Wl,--gc-sections"


def compile_and_run(still: pathlib.Path, td: pathlib.Path, name: str, src: str,
                    opt: str = "-O2", libs=(), args=()):
    wky = td / f"{name}.wky"
    obj = td / f"{name}.o"
    exe = td / f"{name}.bin"
    wky.write_text(src)
    r = subprocess.run([str(still), opt, "--emit-mir-obj", str(obj), str(wky)],
                       capture_output=True, text=True)
    assert r.returncode == 0, f"{name} ({opt}) compile failed:\n{r.stderr}"
    cmd = ["cc", opt, dead_strip_flag(), str(obj)]
    for lib in libs:
        cmd.append(str(still.parent / f"lib{lib}.a"))
    cmd.extend(["-lm", "-o", str(exe)])
    lnk = subprocess.run(cmd, capture_output=True, text=True)
    assert lnk.returncode == 0, f"{name} ({opt}) link failed:\n{lnk.stderr}"
    run = subprocess.run([str(exe), *args], capture_output=True, text=True, timeout=15)
    assert run.returncode == 0, f"{name} ({opt}) exit={run.returncode}\nSTDOUT:\n{run.stdout}\nSTDERR:\n{run.stderr}"
    return exe, obj


def nm_undef_symbols(obj: pathlib.Path):
    r = subprocess.run(["nm", "-u", str(obj)], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else ""


def test_time_and_mock(still, td):
    print("  [9.time] Instant/Timestamp/Duration/Gregorian/MockClock...")
    src = f"""
import "{STD / 'time.wky'}";

pub fn i32 main() {{
    Duration s5 = match duration_from_secs(5) {{ Ok(v) => v, Err(_) => {{ return 1; }} }};
    Duration ms200 = match duration_from_ms(200) {{ Ok(v) => v, Err(_) => {{ return 2; }} }};
    Duration sum = match duration_add(s5, ms200) {{ Ok(v) => v, Err(_) => {{ return 3; }} }};
    if (sum.ns != 5200000000) {{ return 4; }}
    match duration_sub(ms200, s5) {{ Ok(_) => {{ return 5; }}, Err(e) => {{ match e {{ TimeErr.Underflow => {{}}, else => {{ return 6; }} }} }} }}
    match duration_from_hours(100000000) {{ Ok(_) => {{ return 7; }}, Err(_) => {{}} }}

    MockClock mc = mock_clock_new(1000, 1700000000000000000);
    Instant t0 = mock_clock_instant(mc);
    Instant dl = match instant_add(t0, s5) {{ Ok(v) => v, Err(_) => {{ return 8; }} }};
    if (instant_deadline_reached(dl, t0)) {{ return 9; }}
    match mock_clock_advance(mut mc, s5) {{ Ok(_) => {{}}, Err(_) => {{ return 10; }} }}
    Instant t1 = mock_clock_instant(mc);
    if (!instant_deadline_reached(dl, t1)) {{ return 11; }}
    Duration el = match instant_elapsed(t0, t1) {{ Ok(v) => v, Err(_) => {{ return 12; }} }};
    if (el.ns != 5000000000) {{ return 13; }}

    Instant n0 = match instant_now() {{ Ok(v) => v, Err(_) => {{ return 14; }} }};
    Instant n1 = match instant_now() {{ Ok(v) => v, Err(_) => {{ return 15; }} }};
    if (n1.ns < n0.ns) {{ return 16; }}
    Timestamp ts_now = match timestamp_now() {{ Ok(v) => v, Err(_) => {{ return 17; }} }};
    if (ts_now.unix_ns <= 1577836800000000000) {{ return 18; }}

    // Calendar checks
    if (!date_is_valid(Date{{year: 2000, month: 2, day: 29}})) {{ return 20; }}
    if (date_is_valid(Date{{year: 1900, month: 2, day: 29}})) {{ return 21; }}
    if (!date_is_valid(Date{{year: 2024, month: 2, day: 29}})) {{ return 22; }}
    if (date_is_valid(Date{{year: 2025, month: 2, day: 29}})) {{ return 23; }}
    if (date_is_valid(Date{{year: 2025, month: 13, day: 1}})) {{ return 24; }}
    if (time_is_valid(Time{{hour: 24, minute: 0, second: 0, nanos: 0}})) {{ return 25; }}

    DateTime epoch = DateTime{{date: Date{{year: 1970, month: 1, day: 1}}, time: Time{{hour: 0, minute: 0, second: 0, nanos: 0}}}};
    Timestamp ets = match datetime_to_timestamp(epoch) {{ Ok(v) => v, Err(_) => {{ return 26; }} }};
    if (ets.unix_ns != 0) {{ return 27; }}

    DateTime sample = DateTime{{date: Date{{year: 2026, month: 12, day: 26}}, time: Time{{hour: 11, minute: 20, second: 4, nanos: 123456789}}}};
    Timestamp sts = match datetime_to_timestamp(sample) {{ Ok(v) => v, Err(_) => {{ return 28; }} }};
    DateTime rt = timestamp_to_datetime(sts);
    if (rt.date.year != 2026 || rt.date.month != 12 || rt.date.day != 26 ||
        rt.time.hour != 11 || rt.time.minute != 20 || rt.time.second != 4 || rt.time.nanos != 123456789) {{
        return 29;
    }}
    DateTime pre = timestamp_to_datetime(Timestamp{{unix_ns: -1000000000}});
    if (pre.date.year != 1969 || pre.date.month != 12 || pre.date.day != 31 ||
        pre.time.hour != 23 || pre.time.minute != 59 || pre.time.second != 59 || pre.time.nanos != 0) {{
        return 30;
    }}
    return 0;
}}
"""
    compile_and_run(still, td, "t_time", src, libs=("wky_sys_posix",))


def test_random(still, td):
    print("  [9.random] Deterministic xoshiro256** + unbiased range + OS entropy (>256B)...")
    src = f"""
import "{STD / 'random.wky'}";

pub fn i32 main() {{
    Rng a = rng_seed(12345);
    Rng b = rng_seed(12345);
    Rng c = rng_seed(12346);
    u64 a0 = rng_next_u64(mut a);
    u64 b0 = rng_next_u64(mut b);
    u64 c0 = rng_next_u64(mut c);
    if (a0 != b0 || a0 == c0) {{ return 1; }}
    for (u64 i = 0; i < 200; i += 1) {{
        u64 r = rng_range_u64(mut a, 17);
        if (r >= 17) {{ return 2; }}
        f64 f = rng_next_f64(mut b);
        if (f < 0.0 || f >= 1.0) {{ return 3; }}
    }}
    [32]u8 buf = {{0}};
    rng_fill_bytes(mut a, mut buf);
    u64 acc = 0;
    for (u64 i = 0; i < 32; i += 1) {{ acc |= (u64)buf[i]; }}
    if (acc == 0) {{ return 4; }}

    // OS entropy > 256B tests chunked getentropy.
    [600]u8 e1 = {{0}};
    [600]u8 e2 = {{0}};
    match os_entropy_fill(mut e1) {{ Ok(_) => {{}}, Err(_) => {{ return 5; }} }}
    match os_entropy_fill(mut e2) {{ Ok(_) => {{}}, Err(_) => {{ return 6; }} }}
    bool diff = false;
    bool tail_nz = false;
    for (u64 i = 0; i < 600; i += 1) {{
        if (e1[i] != e2[i]) {{ diff = true; }}
        if (i >= 512 && e1[i] != 0) {{ tail_nz = true; }}
    }}
    if (!diff || !tail_nz) {{ return 7; }}
    Rng sr = match rng_from_os_entropy() {{ Ok(v) => v, Err(_) => {{ return 8; }} }};
    if ((sr.s0 | sr.s1 | sr.s2 | sr.s3) == 0) {{ return 9; }}
    return 0;
}}
"""
    compile_and_run(still, td, "t_random", src, libs=("wky_sys_posix",))


def test_encoding_and_log_isolation(still, td):
    print("  [9.encoding+log] Hex, Base64 RFC 4648, endian, structured log + zero OS symbol bleed...")
    src = f"""
import "{STD / 'encoding.wky'}";
import "{STD / 'log.wky'}";

fn bool eq_slice([]u8 a, []u8 b) {{
    if (a.len != b.len) {{ return false; }}
    for (u64 i = 0; i < (u64)a.len; i += 1) {{
        if (a[i] != b[i]) {{ return false; }}
    }}
    return true;
}}

pub fn i32 main() {{
    [4]u8 raw = {{0xde, 0xad, 0xbe, 0xef}};
    [16]u8 hbuf = {{0}};
    u64 hn = match hex_encode_into(raw[0..4], mut hbuf) {{ Ok(v) => v, Err(_) => {{ return 1; }} }};
    if (hn != 8 || !eq_slice(hbuf[0..8], "deadbeef")) {{ return 2; }}
    hn = match hex_encode_upper_into(raw[0..4], mut hbuf) {{ Ok(v) => v, Err(_) => {{ return 3; }} }};
    if (hn != 8 || !eq_slice(hbuf[0..8], "DEADBEEF")) {{ return 4; }}
    [8]u8 dbuf = {{0}};
    u64 dn = match hex_decode_into(hbuf[0..8], mut dbuf) {{ Ok(v) => v, Err(_) => {{ return 5; }} }};
    if (dn != 4 || !eq_slice(dbuf[0..4], raw[0..4])) {{ return 6; }}
    match hex_decode_into("abc", mut dbuf) {{
        Ok(_) => {{ return 7; }},
        Err(e) => {{ if (e.offset != 3) {{ return 8; }} }}
    }}
    match hex_decode_into("abzz", mut dbuf) {{
        Ok(_) => {{ return 9; }},
        Err(e) => {{ if (e.offset != 2) {{ return 10; }} }}
    }}

    // RFC 4648 vectors: "foobar" -> "Zm9vYmFy", "foob" -> "Zm9vYg==", "f" -> "Zg=="
    [32]u8 bbuf = {{0}};
    u64 bn = match b64_encode_into("foobar", mut bbuf) {{ Ok(v) => v, Err(_) => {{ return 11; }} }};
    if (bn != 8 || !eq_slice(bbuf[0..bn], "Zm9vYmFy")) {{ return 12; }}
    bn = match b64_encode_into("foob", mut bbuf) {{ Ok(v) => v, Err(_) => {{ return 13; }} }};
    if (bn != 8 || !eq_slice(bbuf[0..bn], "Zm9vYg==")) {{ return 14; }}
    bn = match b64_encode_into("f", mut bbuf) {{ Ok(v) => v, Err(_) => {{ return 15; }} }};
    if (bn != 4 || !eq_slice(bbuf[0..bn], "Zg==")) {{ return 16; }}
    [32]u8 bout = {{0}};
    u64 bon = match b64_decode_into("Zm9vYg==", mut bout) {{ Ok(v) => v, Err(_) => {{ return 17; }} }};
    if (bon != 4 || !eq_slice(bout[0..bon], "foob")) {{ return 18; }}
    // Non-canonical trailing bit in 'Zh==' must be rejected
    match b64_decode_into("Zh==", mut bout) {{
        Ok(_) => {{ return 19; }},
        Err(e) => {{ match e.kind {{ EncErrKind.NonCanonicalBits => {{}}, else => {{ return 20; }} }} }}
    }}
    // URL-safe no-pad round-trip on bytes producing + and /
    [3]u8 bin = {{0xfb, 0xff, 0xfe}};
    u64 un = match b64_url_encode_into(bin[0..3], mut bbuf) {{ Ok(v) => v, Err(_) => {{ return 21; }} }};
    if (!eq_slice(bbuf[0..un], "-__-")) {{ return 22; }}
    u64 uon = match b64_url_decode_into(bbuf[0..un], mut bout) {{ Ok(v) => v, Err(_) => {{ return 23; }} }};
    if (uon != 3 || !eq_slice(bout[0..3], bin[0..3])) {{ return 24; }}

    // Endian round-trips
    [8]u8 eb = {{0}};
    match write_u16_le(mut eb, 0, 0x1234) {{ Ok(_) => {{}}, Err(_) => {{ return 25; }} }}
    if (eb[0] != 0x34 || eb[1] != 0x12) {{ return 26; }}
    if (match read_u16_be(eb[0..8], 0) {{ Ok(v) => v, Err(_) => (u16)0 }} != 0x3412) {{ return 27; }}
    match write_u32_be(mut eb, 2, 0xdeadbeef) {{ Ok(_) => {{}}, Err(_) => {{ return 28; }} }}
    if (match read_u32_be(eb[0..8], 2) {{ Ok(v) => v, Err(_) => (u32)0 }} != 0xdeadbeef) {{ return 29; }}
    match write_u64_le(mut eb, 0, 0x0102030405060708) {{ Ok(_) => {{}}, Err(_) => {{ return 30; }} }}
    if (match read_u64_le(eb[0..8], 0) {{ Ok(v) => v, Err(_) => (u64)0 }} != 0x0102030405060708) {{ return 31; }}
    if (match read_u64_be(eb[0..8], 0) {{ Ok(v) => v, Err(_) => (u64)0 }} != 0x0807060504030201) {{ return 32; }}
    match write_u64_be(mut eb, 1, 0) {{ Ok(_) => {{ return 33; }}, Err(_) => {{}} }}

    // Structured logger
    LogBuffer lg = log_buffer_new(LogLevel.Info);
    [128]u8 lbuf = {{0}};
    [10]u8 ltiny = {{0}};
    match log_msg(mut lg, mut lbuf, LogLevel.Debug, "skip") {{
        Ok(_) => {{ return 40; }},
        Err(e) => {{ match e {{ LogErr.Filtered => {{}}, else => {{ return 41; }} }} }}
    }}
    u64 l1 = match log_kv_u64(mut lg, mut lbuf, LogLevel.Info, "ok\\t\\\"yes\\\"", "code", 42) {{
        Ok(v) => v, Err(_) => {{ return 42; }}
    }};
    if (l1 == 0 || lg.pos != l1) {{ return 43; }}
    u64 saved_pos = lg.pos;
    match log_kv_str(mut lg, mut ltiny, LogLevel.Error, "too long", "k", "v") {{
        Ok(_) => {{ return 44; }},
        Err(e) => {{ match e {{ LogErr.BufferTooSmall => {{}}, else => {{ return 45; }} }} }}
    }}
    if (lg.pos != saved_pos) {{ return 46; }}
    return 0;
}}
"""
    _, obj = compile_and_run(still, td, "t_enc_log", src)
    undef = nm_undef_symbols(obj)
    for forbidden in ("wky_fs_", "wky_sys_", "wky_net_", "wky_proc_", "wky_kama_", "wky_absl_", "wky_shard_"):
        assert forbidden not in undef, f"Symbol bleed: {forbidden} found in pure encoding+log object:\n{undef}"


def test_os_and_process(still, td):
    print("  [9.os+process] Env/cwd/pid, explicit argv (no shell), cap, timeout kill...")
    src = f"""
import "{STD / 'os.wky'}";
import "{STD / 'process.wky'}";

pub fn i32 main() {{
    if (os_pid() == 0) {{ return 1; }}
    [4096]u8 cwd = {{0}};
    u64 clen = match os_getcwd_into(mut cwd) {{ Ok(v) => v, Err(_) => {{ return 2; }} }};
    if (clen == 0) {{ return 3; }}
    [4096]u8 pathv = {{0}};
    u64 plen = match os_env_get_into("PATH", mut pathv) {{ Ok(v) => v, Err(_) => {{ return 4; }} }};
    if (plen == 0) {{ return 5; }}
    [1]u8 tiny = {{0}};
    match os_env_get_into("PATH", mut tiny) {{
        Ok(_) => {{ return 6; }},
        Err(e) => {{ match e {{ OsErr.BufferTooSmall => {{}}, else => {{ return 7; }} }} }}
    }}
    match os_env_get_into("WKY_DEFINITELY_MISSING_ENV_XYZ_99", mut pathv) {{
        Ok(_) => {{ return 8; }},
        Err(e) => {{ match e {{ OsErr.NotFound => {{}}, else => {{ return 9; }} }} }}
    }}

    // Explicit argv: shell metacharacters MUST stay literal (no implicit /bin/sh!).
    [9]u8 arg1 = {{36, 40, 105, 100, 41, 0, 0, 0, 0}}; // literal shell metacharacters + NUL (len 6)
    [256]u8 obuf = {{0}};
    [256]u8 ebuf = {{0}};
    CaptureResult cr = match proc_run_capture("/bin/echo", arg1[0..6], 1, mut obuf, mut ebuf, 5000) {{
        Ok(v) => v, Err(_) => {{ return 10; }}
    }};
    match cr.status.kind {{ ExitKind.Exited => {{}}, else => {{ return 11; }} }}
    if (cr.status.code != 0 || cr.stdout_len != 6 || obuf[0] != 36 || obuf[1] != 40 || obuf[5] != 10) {{
        return 12;
    }}

    // Output cap enforced
    [2]u8 tiny_out = {{0}};
    match proc_run_capture("/bin/echo", arg1[0..6], 1, mut tiny_out, mut ebuf, 5000) {{
        Ok(_) => {{ return 13; }},
        Err(e) => {{ match e {{ ProcErr.LimitExceeded => {{}}, else => {{ return 14; }} }} }}
    }}

    // Missing executable
    [0]u8 noargs = {{}};
    match proc_run_capture("/nonexistent/wky_missing_bin_99", noargs[0..0], 0, mut obuf, mut ebuf, 1000) {{
        Ok(_) => {{ return 15; }},
        Err(e) => {{ match e {{ ProcErr.NotFound => {{}}, else => {{ return 16; }} }} }}
    }}

    // Timeout kills /bin/sleep 5 cleanly
    [2]u8 sleep_arg = {{53, 0}}; // "5" + NUL
    match proc_run_capture("/bin/sleep", sleep_arg[0..2], 1, mut obuf, mut ebuf, 150) {{
        Ok(_) => {{ return 17; }},
        Err(e) => {{ match e {{ ProcErr.Timeout => {{}}, else => {{ return 18; }} }} }}
    }}

    // Manual spawn + wait
    Child ch = match proc_spawn("/bin/echo", arg1[0..6], 1) {{ Ok(v) => v, Err(_) => {{ return 19; }} }};
    u64 sn = match child_read_stdout(mut ch, mut obuf, 256) {{ Ok(v) => v, Err(_) => {{ return 20; }} }};
    ExitStatus st = match child_wait_and_close(take ch) {{ Ok(v) => v, Err(_) => {{ return 21; }} }};
    if (sn != 6 || st.code != 0) {{ return 22; }}
    return 0;
}}
"""
    compile_and_run(still, td, "t_os_proc", src, libs=("wky_sys_posix",))


def test_fs_sret_io_and_json_write(still, td):
    print("  [9.fs+sret_io+json_write] fs_cap conveniences, zero-heap StackBufReader (sret), JSON serializer...")
    sandbox = td / "sb"
    sandbox.mkdir()
    src = f"""
import "{STD / 'fs_cap.wky'}";
import "{STD / 'io.wky'}";
import "{STD / 'json.wky'}";

pub fn i32 main() {{
    WriteDir wd = match open_write_dir("{sandbox}") {{ Ok(v) => v, Err(_) => {{ return 1; }} }};
    match write_dir_create_dirs(mut wd, "a/b/c") {{ Ok(_) => {{}}, Err(_) => {{ return 2; }} }}
    match write_dir_append_bytes(mut wd, "a/b/c/log.txt", "hi ") {{ Ok(_) => {{}}, Err(_) => {{ return 3; }} }}
    match write_dir_append_bytes(mut wd, "a/b/c/log.txt", "all") {{ Ok(_) => {{}}, Err(_) => {{ return 4; }} }}
    u64 copied = match write_dir_copy(mut wd, "a/b/c/log.txt", "a/b/c/dup.txt", 100) {{ Ok(v) => v, Err(_) => {{ return 5; }} }};
    if (copied != 6) {{ return 6; }}
    match write_dir_copy(mut wd, "a/b/c/log.txt", "a/b/c/bad.txt", 3) {{
        Ok(_) => {{ return 7; }},
        Err(e) => {{ match e {{ FsCapErr.TooLarge => {{}}, else => {{ return 8; }} }} }}
    }}
    match write_dir_rename(mut wd, "a/b/c/dup.txt", "a/b/c/ren.txt") {{ Ok(_) => {{}}, Err(_) => {{ return 9; }} }}
    match write_dir_remove_file(mut wd, "a/b/c/bad.txt") {{ Ok(_) => {{}}, Err(_) => {{ return 10; }} }}
    // Traversal rejected on new ops
    match write_dir_remove_file(mut wd, "../escape") {{
        Ok(_) => {{ return 11; }},
        Err(_) => {{}}
    }}
    ReadDir rd = match open_read_dir("{sandbox}") {{ Ok(v) => v, Err(_) => {{ return 12; }} }};
    FileMetadata md = match read_dir_stat(rd, "a/b/c/ren.txt", false) {{ Ok(v) => v, Err(_) => {{ return 13; }} }};
    match md.kind {{ FileKind.File => {{}}, else => {{ return 14; }} }}
    if (md.size != 6) {{ return 15; }}

    // Zero-heap StackBufReader via internal sret (>4096 B) across refill boundary (5000 B)
    [5000]u8 big_src = {{0}};
    for (u64 i = 0; i < 5000; i += 1) {{ big_src[i] = (u8)((i * 7 + 13) & 255); }}
    match write_dir_append_bytes(mut wd, "a/b/c/big.bin", big_src[0..5000]) {{ Ok(_) => {{}}, Err(_) => {{ return 15; }} }}
    ConfinedFile cf = match read_dir_open_file(rd, "a/b/c/big.bin") {{ Ok(v) => v, Err(_) => {{ return 16; }} }};
    StackBufReader sbr = stack_buf_reader_new(cf.fd);
    [300]u8 rbuf = {{0}};
    u64 tot_r = 0;
    while (true) {{
        u64 gn = match stack_buf_reader_read(mut sbr, mut rbuf) {{ Ok(v) => v, Err(_) => {{ return 17; }} }};
        if (gn == 0) {{ break; }}
        for (u64 k = 0; k < gn; k += 1) {{
            if (rbuf[k] != (u8)(((tot_r + k) * 7 + 13) & 255)) {{ return 18; }}
        }}
        tot_r += gn;
    }}
    if (tot_r != 5000) {{ return 19; }}
    match confined_file_close(take cf) {{ Ok(_) => {{}}, Err(_) => {{ return 21; }} }}
    match read_dir_close(take rd) {{ Ok(_) => {{}}, Err(_) => {{ return 22; }} }}

    match write_dir_remove_file(mut wd, "a/b/c/big.bin") {{ Ok(_) => {{}}, Err(_) => {{ return 22; }} }}
    match write_dir_remove_file(mut wd, "a/b/c/ren.txt") {{ Ok(_) => {{}}, Err(_) => {{ return 23; }} }}
    match write_dir_remove_file(mut wd, "a/b/c/log.txt") {{ Ok(_) => {{}}, Err(_) => {{ return 24; }} }}
    match write_dir_remove_dir(mut wd, "a/b/c") {{ Ok(_) => {{}}, Err(_) => {{ return 25; }} }}
    match write_dir_close(take wd) {{ Ok(_) => {{}}, Err(_) => {{ return 26; }} }}

    // JSON serializer round-trip incl. float, bool, null, negative int, escaped string
    []u8 jsrc = "{{\\"ok\\":true,\\"n\\":null,\\"neg\\":-42,\\"pi\\":3.25,\\"s\\":\\"a\\\\\\"b\\\\nc\\",\\"arr\\":[1,2]}}";
    JsonDoc doc = match json_parse(jsrc) {{ Ok(v) => v, Err(_) => {{ return 30; }} }};
    [256]u8 jout = {{0}};
    u64 jn = match json_write_into(doc, doc.root, mut jout) {{ Ok(v) => v, Err(_) => {{ return 31; }} }};
    JsonDoc doc2 = match json_parse(jout[0..jn]) {{ Ok(v) => v, Err(_) => {{ return 32; }} }};
    u64 pi_id = match json_get_field(doc2, doc2.root, "pi") {{ Ok(v) => v, Err(_) => {{ return 33; }} }};
    f64 pi_v = match json_as_f64(doc2, pi_id) {{ Ok(v) => v, Err(_) => {{ return 34; }} }};
    if (pi_v < 3.24 || pi_v > 3.26) {{ return 35; }}
    u64 neg_id = match json_get_field(doc2, doc2.root, "neg") {{ Ok(v) => v, Err(_) => {{ return 36; }} }};
    i64 neg_v = match json_as_i64(doc2, neg_id) {{ Ok(v) => v, Err(_) => {{ return 37; }} }};
    if (neg_v != -42) {{ return 38; }}
    // Tight buffer rejected
    [4]u8 jtiny = {{0}};
    match json_write_into(doc, doc.root, mut jtiny) {{
        Ok(_) => {{ return 39; }},
        Err(e) => {{ match e {{ JsonErr.OutOfMemory => {{}}, else => {{ return 40; }} }} }}
    }}
    return 0;
}}
"""
    compile_and_run(still, td, "t_fs_sret_json", src, libs=("wky_fs_posix",))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("still", type=pathlib.Path)
    args = ap.parse_args()
    still = args.still.resolve()
    with tempfile.TemporaryDirectory(prefix="wky-p9-svc-") as tmp:
        td = pathlib.Path(tmp)
        test_time_and_mock(still, td)
        test_random(still, td)
        test_encoding_and_log_isolation(still, td)
        test_os_and_process(still, td)
        test_fs_sret_io_and_json_write(still, td)
    print("PASS: phase9-services (time, random, encoding, log, os, process, fs_cap, StackBufReader sret, json_write_into, symbol isolation)")


if __name__ == "__main__":
    main()
