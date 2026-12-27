#!/usr/bin/env python3
"""Phase 10 infrastructure acceptance suite (NO matrix/tensor):
  - std.sync: data-owning mutex pairs and bounded channel<u64> status,
              shard_table multi-shard add + poisoning rejection
  - std.thread: task_scope create, invalid stack budget, cancel, first_error, join_all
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
    print("  [10.sync+thread] mutex pair, channel<u64>, shard_table poisoning, task_scope...")
    src = f"""
import std.sync;
import "{STD / 'thread.wky'}";

pub fn i32 main() {{
    mutex<u64> m1 = mutex_new((u64)1);
    mutex<u64> m2 = mutex_new((u64)2);
    lock (m2 as y, m1 as x) {{ x += y; }}
    lock (m1 as x) {{ if (x != 3) {{ return 1; }} }}

    match channel<u64>.new(0) {{ ok(_) => {{ return 3; }}, err(_) => {{}} }}
    channel<u64> ch = match channel<u64>.new(2) {{ ok(v) => v, err(_) => {{ return 4; }} }};
    match ch.try_recv() {{
        ok(_) => {{ return 5; }},
        err(e) => {{ match e {{ sync_err.empty => {{}}, else => {{ return 6; }} }} }}
    }}
    match ch.try_send(11) {{ ok(_) => {{}}, err(_) => {{ return 7; }} }}
    match ch.try_send(22) {{ ok(_) => {{}}, err(_) => {{ return 8; }} }}
    match ch.try_send(33) {{
        ok(_) => {{ return 9; }},
        err(e) => {{ match e.reason {{ sync_err.full => {{ if (e.value != 33) {{ return 10; }} }}, else => {{ return 10; }} }} }}
    }}
    u64 v1 = match ch.try_recv() {{ ok(v) => v, err(_) => {{ return 11; }} }};
    u64 v2 = match ch.try_recv() {{ ok(v) => v, err(_) => {{ return 12; }} }};
    if (v1 != 11 || v2 != 22) {{ return 13; }}
    ch.close();
    match ch.send(99) {{
        ok(_) => {{ return 14; }},
        err(e) => {{ match e.reason {{ sync_err.closed => {{}}, else => {{ return 15; }} }} }}
    }}

    shard_table st = match shard_table_create(4, 1) {{ ok(v) => v, err(_) => {{ return 20; }} }};
    u64 r0 = match shard_table_add(mut st, 0, 10) {{ ok(v) => v, err(_) => {{ return 21; }} }};
    u64 r3 = match shard_table_add(mut st, 3, 25) {{ ok(v) => v, err(_) => {{ return 22; }} }};
    if (r0 != 10 || r3 != 25 || shard_table_total_sum(st) != 35) {{ return 23; }}
    shard_table_poison(mut st, 2);
    if (!shard_table_is_poisoned(st, 2) || shard_table_is_poisoned(st, 0)) {{ return 24; }}
    match shard_table_add(mut st, 2, 1) {{
        ok(_) => {{ return 25; }},
        err(e) => {{ match e {{ sync_err.poisoned_or_inversion => {{}}, else => {{ return 26; }} }} }}
    }}
    shard_table_free(take st);

    match task_scope_create(1024) {{ ok(_) => {{ return 30; }}, err(_) => {{}} }}
    task_scope sc = match task_scope_create(65536) {{ ok(v) => v, err(_) => {{ return 31; }} }};
    if (task_scope_is_cancelled(sc)) {{ return 32; }}
    task_scope_cancel(mut sc, 7);
    if (!task_scope_is_cancelled(sc) || task_scope_first_error(sc) != 7) {{ return 33; }}
    if (task_scope_join_all(take sc) != 7) {{ return 34; }}
    return 0;
}}
"""
    compile_and_run(still, td, "t_sync_thread", src, libs=("wky_concurrency",))


def test_typed_channels(still, td):
    source = td / "typed_channels.wky"
    source.write_text("""
import std.sync;
import std.text;

i32 drops = 0;
unique struct payload { string text; }
impl payload {
    @destroy fn void finish(self*) { drops += 1; }
}

fn i32 produce(take channel<payload> outgoing) {
    string text = match format("{}-{:x}", "job", (u64)232) {
        ok(value) => move(value), err(_) => { return 1; }
    };
    payload item = {text: move(text)};
    match outgoing.send(take item) { ok(_) => {}, err(_) => { return 2; } }
    return 0;
}

pub fn i32 main() {
    {
        channel<payload> pending = match channel<payload>.new(1) {
            ok(queue) => move(queue), err(_) => { return 3; }
        };
        payload first = {text: string.new()};
        match pending.try_send(take first) { ok(_) => {}, err(_) => { return 4; } }
        payload second = {text: try_string()};
        match pending.send_until(take second, deadline.after(0)) {
            ok(_) => { return 5; },
            err(problem) => {
                if (problem.reason != sync_err.timed_out || problem.value.text.as_str() != "retained") {
                    return 6;
                }
            }
        }
        if (drops != 1) { return 7; }
    }
    if (drops != 2) { return 8; }

    channel<payload> incoming = match channel<payload>.new(1) {
        ok(queue) => move(queue), err(_) => { return 9; }
    };
    channel<payload> outgoing = incoming.share();
    channel<payload> monitor = incoming.share();
    channel<payload> closed = match channel<payload>.new(1) {
        ok(queue) => move(queue), err(_) => { return 10; }
    };
    closed.close();
    [2]channel<payload> choices = {move(closed), move(incoming)};
    match select(choices, deadline.after(0)) {
        ok(_) => { return 11; },
        err(reason) => { if (reason != sync_err.timed_out) { return 12; } }
    }
    tasks {
        go produce(take outgoing);
        match select(choices, deadline.after(1000000000)) {
            ok(message) => {
                if (message.index != 1 || message.value.text.as_str() != "job-e8") { return 13; }
            },
            err(_) => { return 14; }
        }
    }
    if (drops != 3) { return 15; }
    monitor.close();
    match select(choices, deadline.never()) {
        ok(_) => { return 16; },
        err(reason) => { if (reason != sync_err.closed) { return 17; } }
    }

    {
        payload item = {text: try_string()};
        mutex<payload> protected = mutex_new(move(item));
        lock (protected as data) {
            if (data.text.as_str() != "retained") { return 18; }
        }
    }
    return drops == 4 ? 0 : 19;
}

fn string try_string() {
    return match string.from_str("retained") { ok(text) => move(text), err(_) => string.new() };
}
""")
    exe = td / "typed_channels"
    for opt in ("-O0", "-O3"):
        build = subprocess.run([str(still), opt, str(source), "-o", str(exe)], capture_output=True, text=True)
        assert build.returncode == 0, build.stderr
        run = subprocess.run([str(exe)], capture_output=True, text=True, timeout=15)
        assert run.returncode == 0, f"typed channel {opt} exit={run.returncode}\n{run.stderr}"

    negative = td / "borrowed_payload.wky"
    negative.write_text("""
import std.sync;
pub fn i32 main() { _ = channel<[]u8>.new(1); return 0; }
""")
    build = subprocess.run([str(still), "--check-mir", str(negative)], capture_output=True, text=True)
    assert build.returncode != 0 and "sendable" in build.stderr, build.stderr


def test_net_and_http(still, td):
    print("  [10.net+http] Loopback TCP/UDP, truncation, timeouts, HTTP/1.1 anti-smuggling + symbol isolation...")
    src = f"""
import "{STD / 'net.wky'}";
import "{STD / 'http.wky'}";

pub fn i32 main() {{
    // Invalid address rejected
    match tcp_listen4("not-an-ip", 0, 8) {{
        ok(_) => {{ return 1; }},
        err(e) => {{ match e {{ net_err.invalid_addr => {{}}, else => {{ return 2; }} }} }}
    }}

    // Bind ephemeral TCP listener on 127.0.0.1:0
    tcp_listener ln = match tcp_listen4("127.0.0.1", 0, 8) {{ ok(v) => v, err(_) => {{ return 3; }} }};
    u16 port = match tcp_listener_port(ln) {{ ok(v) => v, err(_) => {{ return 4; }} }};
    if (port == 0) {{ return 5; }}

    // Accept timeout when no client connects
    match tcp_accept(mut ln, 60) {{
        ok(_) => {{ return 6; }},
        err(e) => {{ match e {{ net_err.timed_out => {{}}, else => {{ return 7; }} }} }}
    }}

    // Live HTTP/1.1 request/response over loopback TCP!
    tcp_stream cli = match tcp_connect4("127.0.0.1", port, 1000) {{ ok(v) => v, err(_) => {{ return 8; }} }};
    tcp_stream srv = match tcp_accept(mut ln, 1000) {{ ok(v) => v, err(_) => {{ return 9; }} }};

    [256]u8 req_buf = {{0}};
    u64 req_n = match http_write_request_into(mut req_buf, "POST", "/ping", "127.0.0.1", "hello") {{
        ok(v) => v, err(_) => {{ return 10; }}
    }};
    match tcp_write_all(mut cli, req_buf[0..req_n], 1000) {{ ok(_) => {{}}, err(_) => {{ return 11; }} }}
    match tcp_shutdown_write(mut cli) {{ ok(_) => {{}}, err(_) => {{ return 12; }} }}

    [512]u8 srv_in = {{0}};
    [64]u8 chunk = {{0}};
    u64 srv_tot = 0;
    while (srv_tot < 512) {{
        u64 got = match tcp_read(mut srv, mut chunk, 1000) {{
            ok(v) => v, err(_) => {{ return 13; }}
        }};
        if (got == 0) {{ break; }}
        for (u64 k = 0; k < got && srv_tot < 512; k += 1) {{
            srv_in[srv_tot] = chunk[k];
            srv_tot += 1;
        }}
    }}
    http_request_head rh = match http_parse_request_head(srv_in[0..srv_tot], 1024, 16, 1024) {{
        ok(v) => v, err(_) => {{ return 14; }}
    }};
    if (!rh.has_content_length || rh.content_length != 5 || rh.method.len != 4 || rh.target.len != 5) {{
        return 15;
    }}
    if (srv_in[rh.body_off] != 104 || srv_in[rh.body_off + 4] != 111) {{ return 16; }}

    [256]u8 rsp_buf = {{0}};
    u64 rsp_n = match http_write_response_into(mut rsp_buf, 200, "OK", "text/plain", "pong") {{
        ok(v) => v, err(_) => {{ return 17; }}
    }};
    match tcp_write_all(mut srv, rsp_buf[0..rsp_n], 1000) {{ ok(_) => {{}}, err(_) => {{ return 18; }} }}
    match tcp_shutdown_write(mut srv) {{ ok(_) => {{}}, err(_) => {{ return 19; }} }}

    [512]u8 cli_in = {{0}};
    u64 cli_tot = 0;
    while (cli_tot < 512) {{
        u64 got = match tcp_read(mut cli, mut chunk, 1000) {{
            ok(v) => v, err(_) => {{ return 20; }}
        }};
        if (got == 0) {{ break; }}
        for (u64 k = 0; k < got && cli_tot < 512; k += 1) {{
            cli_in[cli_tot] = chunk[k];
            cli_tot += 1;
        }}
    }}
    http_response_head rsh = match http_parse_response_head(cli_in[0..cli_tot], 1024, 16, 1024) {{
        ok(v) => v, err(_) => {{ return 21; }}
    }};
    if (rsh.status != 200 || rsh.content_length != 4 || cli_in[rsh.body_off] != 112) {{ return 22; }}

    match tcp_close(take srv) {{ ok(_) => {{}}, err(_) => {{ return 23; }} }}
    match tcp_close(take cli) {{ ok(_) => {{}}, err(_) => {{ return 24; }} }}
    match tcp_listener_close(take ln) {{ ok(_) => {{}}, err(_) => {{ return 25; }} }}

    // Connecting to closed ephemeral port fails with ConnectionRefused
    match tcp_connect4("127.0.0.1", port, 500) {{
        ok(_) => {{ return 26; }},
        err(e) => {{ match e {{ net_err.connection_refused => {{}}, else => {{ return 27; }} }} }}
    }}

    // UDP loopback datagram + peer IP/port + explicit truncation detection
    udp_socket u1 = match udp_bind4("127.0.0.1", 0) {{ ok(v) => v, err(_) => {{ return 30; }} }};
    udp_socket u2 = match udp_bind4("127.0.0.1", 0) {{ ok(v) => v, err(_) => {{ return 31; }} }};
    u16 p2 = match udp_local_port(u2) {{ ok(v) => v, err(_) => {{ return 32; }} }};
    match udp_send_to4(mut u1, "127.0.0.1", p2, "abcdef", 500) {{ ok(_) => {{}}, err(_) => {{ return 33; }} }}
    [16]u8 ubuf = {{0}};
    [32]u8 ipbuf = {{0}};
    udp_recv_info info = match udp_recv_from4(mut u2, mut ubuf, 500, mut ipbuf) {{
        ok(v) => v, err(_) => {{ return 34; }}
    }};
    if (info.bytes != 6 || info.peer_port == 0 || info.peer_ip_len != 9 || ubuf[0] != 97 || ubuf[5] != 102) {{
        return 35;
    }}
    match udp_send_to4(mut u1, "127.0.0.1", p2, "0123456789", 500) {{ ok(_) => {{}}, err(_) => {{ return 36; }} }}
    [4]u8 small = {{0}};
    match udp_recv_from4(mut u2, mut small, 500, mut ipbuf) {{
        ok(_) => {{ return 37; }},
        err(e) => {{ match e {{ net_err.truncated => {{}}, else => {{ return 38; }} }} }}
    }}
    match udp_close(take u2) {{ ok(_) => {{}}, err(_) => {{ return 39; }} }}
    match udp_close(take u1) {{ ok(_) => {{}}, err(_) => {{ return 40; }} }}

    // HTTP/1.1 anti-smuggling & validation negatives (incl. mixed-case duplicate Content-Length)
    match http_parse_request_head("GET / HTTP/1.1\\r\\ncontent-length: 1\\r\\nCONTENT-LENGTH: 2\\r\\n\\r\\n", 1024, 16, 1024) {{
        ok(_) => {{ return 50; }},
        err(e) => {{ match e {{ http_err.duplicate_content_length => {{}}, else => {{ return 51; }} }} }}
    }}
    match http_parse_request_head("POST / HTTP/1.1\\r\\nTransfer-Encoding: chunked\\r\\n\\r\\n", 1024, 16, 1024) {{
        ok(_) => {{ return 52; }},
        err(e) => {{ match e {{ http_err.unsupported_transfer_encoding => {{}}, else => {{ return 53; }} }} }}
    }}
    match http_parse_request_head("GET / HTTP/1.1\\r\\nX-A: 1\\r\\nX-B: 2\\r\\n\\r\\n", 1024, 1, 1024) {{
        ok(_) => {{ return 54; }},
        err(e) => {{ match e {{ http_err.too_many_headers => {{}}, else => {{ return 55; }} }} }}
    }}
    match http_parse_request_head("GET / HTTP/1.1\\r\\nContent-Length: 500\\r\\n\\r\\n", 1024, 16, 100) {{
        ok(_) => {{ return 56; }},
        err(e) => {{ match e {{ http_err.body_too_large => {{}}, else => {{ return 57; }} }} }}
    }}
    match http_parse_request_head("GET / HTTP/1.1\\r\\nX-Long: aaaaaaaaaaaaaaa\\r\\n\\r\\n", 20, 16, 1024) {{
        ok(_) => {{ return 58; }},
        err(e) => {{ match e {{ http_err.header_too_large => {{}}, else => {{ return 59; }} }} }}
    }}
    match http_write_request_into(mut req_buf, "GET", "/ok", "bad\\r\\nInjected: 1", "") {{
        ok(_) => {{ return 60; }},
        err(e) => {{ match e {{ http_err.invalid_header_byte => {{}}, else => {{ return 61; }} }} }}
    }}
    match http_write_response_into(mut rsp_buf, 99, "Bad", "text/plain", "") {{
        ok(_) => {{ return 62; }},
        err(e) => {{ match e {{ http_err.invalid_status => {{}}, else => {{ return 63; }} }} }}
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
        test_typed_channels(still, td)
        test_net_and_http(still, td)
    print("PASS: phase10-net-sync-http (sync, thread, tcp/udp loopback + truncation, http/1.1 anti-smuggling, symbol isolation)")


if __name__ == "__main__":
    main()
