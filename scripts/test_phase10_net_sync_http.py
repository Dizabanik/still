#!/usr/bin/env python3
"""Phase 10 infrastructure acceptance suite (NO matrix/tensor):
  - std.sync: MutexHandle + lock_pair, bounded ChannelU64 (Full/Empty/Closed),
              ShardTable multi-shard add + poisoning rejection
  - std.thread: TaskScope create, invalid stack budget, cancel, first_error, join_all
  - std.net: loopback TCP echo (127.0.0.1:0), partial progress, shutdown_write EOF,
             ConnectionRefused, TimedOut, InvalidAddr, UDP datagram + peer info + Truncated
  - std.http: bounded HTTP/1.1 parse/write round-trip, HeaderTooLarge, TooManyHeaders,
              BodyTooLarge, DuplicateContentLength, UnsupportedTransferEncoding,
              CRLF injection rejection, InvalidStatus, live loopback HTTP over std.net
  - Symbol isolation: std.net pulls zero fs/sys/collection symbols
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
                    opt: str = "-O2", libs=()):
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
    cmd.extend(["-lpthread", "-lm", "-o", str(exe)])
    lnk = subprocess.run(cmd, capture_output=True, text=True)
    assert lnk.returncode == 0, f"{name} ({opt}) link failed:\n{lnk.stderr}"
    run = subprocess.run([str(exe)], capture_output=True, text=True, timeout=15)
    assert run.returncode == 0, f"{name} ({opt}) exit={run.returncode}\nSTDOUT:\n{run.stdout}\nSTDERR:\n{run.stderr}"
    return obj


def nm_undef_symbols(obj: pathlib.Path):
    r = subprocess.run(["nm", "-u", str(obj)], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else ""


def test_sync_and_thread(still, td):
    print("  [10.sync+thread] MutexHandle, lock_pair, ChannelU64, ShardTable poisoning, TaskScope...")
    src = f"""
import "{STD / 'sync.wky'}";
import "{STD / 'thread.wky'}";

pub fn i32 main() {{
    MutexHandle m1 = match mutex_create() {{ Ok(v) => v, Err(_) => {{ return 1; }} }};
    MutexHandle m2 = match mutex_create() {{ Ok(v) => v, Err(_) => {{ return 2; }} }};
    mutex_lock_pair_h(mut m1, mut m2);
    mutex_unlock_pair_h(mut m2, mut m1); // reverse order handled safely by address sort
    mutex_free(take m2);
    mutex_free(take m1);

    match chan_u64_create(0) {{ Ok(_) => {{ return 3; }}, Err(_) => {{}} }}
    ChannelU64 ch = match chan_u64_create(2) {{ Ok(v) => v, Err(_) => {{ return 4; }} }};
    match chan_u64_try_recv(mut ch) {{
        Ok(_) => {{ return 5; }},
        Err(e) => {{ match e {{ SyncErr.Empty => {{}}, else => {{ return 6; }} }} }}
    }}
    match chan_u64_try_send(mut ch, 11) {{ Ok(_) => {{}}, Err(_) => {{ return 7; }} }}
    match chan_u64_try_send(mut ch, 22) {{ Ok(_) => {{}}, Err(_) => {{ return 8; }} }}
    match chan_u64_try_send(mut ch, 33) {{
        Ok(_) => {{ return 9; }},
        Err(e) => {{ match e {{ SyncErr.Full => {{}}, else => {{ return 10; }} }} }}
    }}
    u64 v1 = match chan_u64_try_recv(mut ch) {{ Ok(v) => v, Err(_) => {{ return 11; }} }};
    u64 v2 = match chan_u64_try_recv(mut ch) {{ Ok(v) => v, Err(_) => {{ return 12; }} }};
    if (v1 != 11 || v2 != 22) {{ return 13; }}
    chan_u64_close(mut ch);
    match chan_u64_send(mut ch, 99) {{
        Ok(_) => {{ return 14; }},
        Err(e) => {{ match e {{ SyncErr.Closed => {{}}, else => {{ return 15; }} }} }}
    }}
    chan_u64_free(take ch);

    ShardTable st = match shard_table_create(4, 1) {{ Ok(v) => v, Err(_) => {{ return 20; }} }};
    u64 r0 = match shard_table_add(mut st, 0, 10) {{ Ok(v) => v, Err(_) => {{ return 21; }} }};
    u64 r3 = match shard_table_add(mut st, 3, 25) {{ Ok(v) => v, Err(_) => {{ return 22; }} }};
    if (r0 != 10 || r3 != 25 || shard_table_total_sum(st) != 35) {{ return 23; }}
    shard_table_poison(mut st, 2);
    if (!shard_table_is_poisoned(st, 2) || shard_table_is_poisoned(st, 0)) {{ return 24; }}
    match shard_table_add(mut st, 2, 1) {{
        Ok(_) => {{ return 25; }},
        Err(e) => {{ match e {{ SyncErr.PoisonedOrInversion => {{}}, else => {{ return 26; }} }} }}
    }}
    shard_table_free(take st);

    match task_scope_create(1024) {{ Ok(_) => {{ return 30; }}, Err(_) => {{}} }}
    TaskScope sc = match task_scope_create(65536) {{ Ok(v) => v, Err(_) => {{ return 31; }} }};
    if (task_scope_is_cancelled(sc)) {{ return 32; }}
    task_scope_cancel(mut sc, 7);
    if (!task_scope_is_cancelled(sc) || task_scope_first_error(sc) != 7) {{ return 33; }}
    if (task_scope_join_all(take sc) != 7) {{ return 34; }}
    return 0;
}}
"""
    compile_and_run(still, td, "t_sync_thread", src, libs=("wky_concurrency",))


def test_net_and_http(still, td):
    print("  [10.net+http] Loopback TCP/UDP, truncation, timeouts, HTTP/1.1 anti-smuggling + symbol isolation...")
    src = f"""
import "{STD / 'net.wky'}";
import "{STD / 'http.wky'}";

pub fn i32 main() {{
    // Invalid address rejected
    match tcp_listen4("not-an-ip", 0, 8) {{
        Ok(_) => {{ return 1; }},
        Err(e) => {{ match e {{ NetErr.InvalidAddr => {{}}, else => {{ return 2; }} }} }}
    }}

    // Bind ephemeral TCP listener on 127.0.0.1:0
    TcpListener ln = match tcp_listen4("127.0.0.1", 0, 8) {{ Ok(v) => v, Err(_) => {{ return 3; }} }};
    u16 port = match tcp_listener_port(ln) {{ Ok(v) => v, Err(_) => {{ return 4; }} }};
    if (port == 0) {{ return 5; }}

    // Accept timeout when no client connects
    match tcp_accept(mut ln, 60) {{
        Ok(_) => {{ return 6; }},
        Err(e) => {{ match e {{ NetErr.TimedOut => {{}}, else => {{ return 7; }} }} }}
    }}

    // Live HTTP/1.1 request/response over loopback TCP!
    TcpStream cli = match tcp_connect4("127.0.0.1", port, 1000) {{ Ok(v) => v, Err(_) => {{ return 8; }} }};
    TcpStream srv = match tcp_accept(mut ln, 1000) {{ Ok(v) => v, Err(_) => {{ return 9; }} }};

    [256]u8 req_buf = {{0}};
    u64 req_n = match http_write_request_into(mut req_buf, "POST", "/ping", "127.0.0.1", "hello") {{
        Ok(v) => v, Err(_) => {{ return 10; }}
    }};
    match tcp_write_all(mut cli, req_buf[0..req_n], 1000) {{ Ok(_) => {{}}, Err(_) => {{ return 11; }} }}
    match tcp_shutdown_write(mut cli) {{ Ok(_) => {{}}, Err(_) => {{ return 12; }} }}

    [512]u8 srv_in = {{0}};
    [64]u8 chunk = {{0}};
    u64 srv_tot = 0;
    while (srv_tot < 512) {{
        u64 got = match tcp_read(mut srv, mut chunk, 1000) {{
            Ok(v) => v, Err(_) => {{ return 13; }}
        }};
        if (got == 0) {{ break; }}
        for (u64 k = 0; k < got && srv_tot < 512; k += 1) {{
            srv_in[srv_tot] = chunk[k];
            srv_tot += 1;
        }}
    }}
    HttpRequestHead rh = match http_parse_request_head(srv_in[0..srv_tot], 1024, 16, 1024) {{
        Ok(v) => v, Err(_) => {{ return 14; }}
    }};
    if (!rh.has_content_length || rh.content_length != 5 || rh.method.len != 4 || rh.target.len != 5) {{
        return 15;
    }}
    if (srv_in[rh.body_off] != 104 || srv_in[rh.body_off + 4] != 111) {{ return 16; }}

    [256]u8 rsp_buf = {{0}};
    u64 rsp_n = match http_write_response_into(mut rsp_buf, 200, "OK", "text/plain", "pong") {{
        Ok(v) => v, Err(_) => {{ return 17; }}
    }};
    match tcp_write_all(mut srv, rsp_buf[0..rsp_n], 1000) {{ Ok(_) => {{}}, Err(_) => {{ return 18; }} }}
    match tcp_shutdown_write(mut srv) {{ Ok(_) => {{}}, Err(_) => {{ return 19; }} }}

    [512]u8 cli_in = {{0}};
    u64 cli_tot = 0;
    while (cli_tot < 512) {{
        u64 got = match tcp_read(mut cli, mut chunk, 1000) {{
            Ok(v) => v, Err(_) => {{ return 20; }}
        }};
        if (got == 0) {{ break; }}
        for (u64 k = 0; k < got && cli_tot < 512; k += 1) {{
            cli_in[cli_tot] = chunk[k];
            cli_tot += 1;
        }}
    }}
    HttpResponseHead rsh = match http_parse_response_head(cli_in[0..cli_tot], 1024, 16, 1024) {{
        Ok(v) => v, Err(_) => {{ return 21; }}
    }};
    if (rsh.status != 200 || rsh.content_length != 4 || cli_in[rsh.body_off] != 112) {{ return 22; }}

    match tcp_close(take srv) {{ Ok(_) => {{}}, Err(_) => {{ return 23; }} }}
    match tcp_close(take cli) {{ Ok(_) => {{}}, Err(_) => {{ return 24; }} }}
    match tcp_listener_close(take ln) {{ Ok(_) => {{}}, Err(_) => {{ return 25; }} }}

    // Connecting to closed ephemeral port fails with ConnectionRefused
    match tcp_connect4("127.0.0.1", port, 500) {{
        Ok(_) => {{ return 26; }},
        Err(e) => {{ match e {{ NetErr.ConnectionRefused => {{}}, else => {{ return 27; }} }} }}
    }}

    // UDP loopback datagram + peer IP/port + explicit truncation detection
    UdpSocket u1 = match udp_bind4("127.0.0.1", 0) {{ Ok(v) => v, Err(_) => {{ return 30; }} }};
    UdpSocket u2 = match udp_bind4("127.0.0.1", 0) {{ Ok(v) => v, Err(_) => {{ return 31; }} }};
    u16 p2 = match udp_local_port(u2) {{ Ok(v) => v, Err(_) => {{ return 32; }} }};
    match udp_send_to4(mut u1, "127.0.0.1", p2, "abcdef", 500) {{ Ok(_) => {{}}, Err(_) => {{ return 33; }} }}
    [16]u8 ubuf = {{0}};
    [32]u8 ipbuf = {{0}};
    UdpRecvInfo info = match udp_recv_from4(mut u2, mut ubuf, 500, mut ipbuf) {{
        Ok(v) => v, Err(_) => {{ return 34; }}
    }};
    if (info.bytes != 6 || info.peer_port == 0 || info.peer_ip_len != 9 || ubuf[0] != 97 || ubuf[5] != 102) {{
        return 35;
    }}
    match udp_send_to4(mut u1, "127.0.0.1", p2, "0123456789", 500) {{ Ok(_) => {{}}, Err(_) => {{ return 36; }} }}
    [4]u8 small = {{0}};
    match udp_recv_from4(mut u2, mut small, 500, mut ipbuf) {{
        Ok(_) => {{ return 37; }},
        Err(e) => {{ match e {{ NetErr.Truncated => {{}}, else => {{ return 38; }} }} }}
    }}
    match udp_close(take u2) {{ Ok(_) => {{}}, Err(_) => {{ return 39; }} }}
    match udp_close(take u1) {{ Ok(_) => {{}}, Err(_) => {{ return 40; }} }}

    // HTTP/1.1 anti-smuggling & validation negatives (incl. mixed-case duplicate Content-Length)
    match http_parse_request_head("GET / HTTP/1.1\\r\\ncontent-length: 1\\r\\nCONTENT-LENGTH: 2\\r\\n\\r\\n", 1024, 16, 1024) {{
        Ok(_) => {{ return 50; }},
        Err(e) => {{ match e {{ HttpErr.DuplicateContentLength => {{}}, else => {{ return 51; }} }} }}
    }}
    match http_parse_request_head("POST / HTTP/1.1\\r\\nTransfer-Encoding: chunked\\r\\n\\r\\n", 1024, 16, 1024) {{
        Ok(_) => {{ return 52; }},
        Err(e) => {{ match e {{ HttpErr.UnsupportedTransferEncoding => {{}}, else => {{ return 53; }} }} }}
    }}
    match http_parse_request_head("GET / HTTP/1.1\\r\\nX-A: 1\\r\\nX-B: 2\\r\\n\\r\\n", 1024, 1, 1024) {{
        Ok(_) => {{ return 54; }},
        Err(e) => {{ match e {{ HttpErr.TooManyHeaders => {{}}, else => {{ return 55; }} }} }}
    }}
    match http_parse_request_head("GET / HTTP/1.1\\r\\nContent-Length: 500\\r\\n\\r\\n", 1024, 16, 100) {{
        Ok(_) => {{ return 56; }},
        Err(e) => {{ match e {{ HttpErr.BodyTooLarge => {{}}, else => {{ return 57; }} }} }}
    }}
    match http_parse_request_head("GET / HTTP/1.1\\r\\nX-Long: aaaaaaaaaaaaaaa\\r\\n\\r\\n", 20, 16, 1024) {{
        Ok(_) => {{ return 58; }},
        Err(e) => {{ match e {{ HttpErr.HeaderTooLarge => {{}}, else => {{ return 59; }} }} }}
    }}
    match http_write_request_into(mut req_buf, "GET", "/ok", "bad\\r\\nInjected: 1", "") {{
        Ok(_) => {{ return 60; }},
        Err(e) => {{ match e {{ HttpErr.InvalidHeaderByte => {{}}, else => {{ return 61; }} }} }}
    }}
    match http_write_response_into(mut rsp_buf, 99, "Bad", "text/plain", "") {{
        Ok(_) => {{ return 62; }},
        Err(e) => {{ match e {{ HttpErr.InvalidStatus => {{}}, else => {{ return 63; }} }} }}
    }}
    return 0;
}}
"""
    obj = compile_and_run(still, td, "t_net_http", src, libs=("wky_net_posix",))
    undef = nm_undef_symbols(obj)
    for forbidden in ("wky_fs_", "wky_sys_", "wky_proc_", "wky_kama_", "wky_absl_", "wky_shard_"):
        assert forbidden not in undef, f"Symbol bleed: {forbidden} found in net+http object:\n{undef}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("still", type=pathlib.Path)
    args = ap.parse_args()
    still = args.still.resolve()
    with tempfile.TemporaryDirectory(prefix="wky-p10-") as tmp:
        td = pathlib.Path(tmp)
        test_sync_and_thread(still, td)
        test_net_and_http(still, td)
    print("PASS: phase10-net-sync-http (sync, thread, tcp/udp loopback + truncation, http/1.1 anti-smuggling, symbol isolation)")


if __name__ == "__main__":
    main()
