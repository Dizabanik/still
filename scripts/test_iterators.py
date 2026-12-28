#!/usr/bin/env python3
"""Comprehensive test suite for Whisky's single-object pull iterator system (std.iter + collections)."""
import os
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STILL = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "build-cmake" / "still"


def run_cmd(cmd, cwd=None):
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)


def build_and_run(td: Path, name: str, src: str, opt: str = "-O0", extra_flags=None):
    src_path = td / f"{name}.wky"
    bin_path = td / f"{name}_{opt.lstrip('-')}"
    src_path.write_text(src)
    cmd = [str(STILL), str(src_path), opt, "-o", str(bin_path)]
    if extra_flags:
        cmd.extend(extra_flags)
    res = run_cmd(cmd, cwd=td)
    if res.returncode != 0:
        raise AssertionError(
            f"{name} ({opt}) failed to compile (rc={res.returncode}):\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    run = run_cmd([str(bin_path)], cwd=td)
    return run


def expect_compile_fail(td: Path, name: str, src: str, substr: str):
    src_path = td / f"{name}.wky"
    bin_path = td / name
    src_path.write_text(src)
    res = run_cmd([str(STILL), str(src_path), "-O0", "-o", str(bin_path)], cwd=td)
    out = res.stdout + "\n" + res.stderr
    assert res.returncode != 0, f"{name}: expected compile failure, got success!\n{out}"
    assert substr in out, f"{name}: expected {substr!r} in compiler output, got:\n{out}"


def expect_trap(td: Path, name: str, src: str, opt: str = "-O0"):
    run = build_and_run(td, name, src, opt=opt)
    # Trap calls abort() -> SIGABRT (-6) or exit code 134 on POSIX
    assert run.returncode < 0 or run.returncode in (134, 132, 139), (
        f"{name} ({opt}): expected abort/trap, got rc={run.returncode}\n"
        f"STDOUT:\n{run.stdout}\nSTDERR:\n{run.stderr}"
    )


CORE_SRC = r"""
import std.iter;
import std.vec;

unique struct OwnedBox {
    i64 v;
}

struct Counter {
    i64 cur;
    i64 end;
}

impl Counter : iter {
    alias item = i64;
    pub fn option<i64> next(self*) {
        if (self.cur >= self.end) { return none(); }
        i64 v = self.cur;
        self.cur = v +% 1;
        return some(v);
    }
}

impl Counter {
    pub fn Counter new(i64 end) { return Counter{cur: 0, end: end}; }
}

fn void check(bool cond, i32 code) {
    if (!cond) {
        println("FAIL:{code}");
        unsafe { abort(); }
    }
}

fn i32 test_slice_and_vec_and_array() {
    [6]i64 arr = {10, 20, 30, 40, 50, 60};
    auto it = arr.iter();
    check(it.len() == 6, 1);
    check(it.pos() == 0, 2);
    check(it.remaining() == 6, 3);
    check(!it.is_empty(), 4);
    check(match it.peek() { some(x) => x == 10, none => false }, 5);
    check(match it.peek_prev() { some(_) => false, none => true }, 6);
    check(match it.prev() { some(_) => false, none => true }, 7);
    check(match it.first() { some(x) => x == 10, none => false }, 8);
    check(match it.last() { some(x) => x == 60, none => false }, 9);
    check(match it.next() { some(x) => x == 10, none => false }, 10);
    check(match it.peek_prev() { some(x) => x == 10, none => false }, 11);
    check(match it.peek() { some(x) => x == 20, none => false }, 12);
    check(it.jump(3), 13);
    check(it.pos() == 4, 14);
    check(it.remaining() == 2, 15);
    check(match it.next() { some(x) => x == 50, none => false }, 16);
    check(it.jump(-3), 17);
    check(it.pos() == 2, 18);
    check(match it.next() { some(x) => x == 30, none => false }, 19);
    // Out-of-bounds and INT64_MIN/MAX jumps must return false and leave pos unchanged!
    check(!it.jump(10), 20);
    check(it.pos() == 3, 21);
    check(!it.jump(-4), 22);
    check(it.pos() == 3, 23);
    check(!it.jump(-9223372036854775807 - 1), 24);
    check(it.pos() == 3, 25);
    check(!it.jump(9223372036854775807), 26);
    check(it.pos() == 3, 27);
    check(it.jump(0), 28);
    check(it.pos() == 3, 29);
    check(it.jump(3), 30);
    check(it.pos() == 6, 31);
    check(it.is_empty(), 32);
    check(match it.next() { some(_) => false, none => true }, 33);
    check(match it.prev() { some(x) => x == 60, none => false }, 34);
    check(it.seek(0), 35);
    check(!it.seek(-1), 36);
    check(!it.seek(7), 37);
    check(it.seek(6), 38);
    check(match it.prev() { some(x) => x == 60, none => false }, 39);
    check(it.reset_ok() == 0, 40);

    // slice_iter nth, advance_by, size_hint, at, collect_vec
    auto it2 = arr[..].iter();
    auto sh = it2.size_hint();
    check(sh.min == 6 && match sh.max { some(m) => m == 6, none => false }, 41);
    check(match it2.nth(2) { some(x) => x == 30, none => false }, 42);
    check(it2.pos() == 3, 43);
    check(it2.advance_by(2), 44);
    check(!it2.advance_by(2), 45);
    check(!it2.advance_by(-1), 46);
    check(match it2.next() { some(x) => x == 60, none => false }, 47);
    check(match it2.at(4) { some(x) => x == 50, none => false }, 48);
    check(match it2.at(-1) { some(_) => false, none => true }, 49);
    check(match it2.at(6) { some(_) => false, none => true }, 50);

    vec<i64> collected = arr.iter().skip(1).take(4).collect_vec();
    check(collected.len == 4, 51);
    check(collected[0] == 20 && collected[3] == 50, 52);

    // slice_iter empty and single element
    [0]i64 empty_arr = {};
    auto eit = empty_arr.iter();
    check(eit.is_empty() && eit.count() == 0, 53);
    check(match eit.next() { some(_) => false, none => true }, 54);
    check(match eit.prev() { some(_) => false, none => true }, 55);
    check(!eit.jump(1) && !eit.jump(-1) && eit.jump(0), 56);

    [1]i64 one = {99};
    auto oit = one.iter();
    check(match oit.next() { some(x) => x == 99, none => false }, 57);
    check(match oit.next() { some(_) => false, none => true }, 58);
    check(match oit.prev() { some(x) => x == 99, none => false }, 59);
    check(match oit.prev() { some(_) => false, none => true }, 60);

    // vec<unique> zero-copy slice_ref_iter
    vec<OwnedBox> boxes = std.vec.new();
    boxes.push(OwnedBox{v: 7});
    boxes.push(OwnedBox{v: 14});
    boxes.push(OwnedBox{v: 21});
    i64 bsum = 0;
    for (r in boxes.iter_ref()) { bsum += r.v; }
    check(bsum == 42, 61);
    auto bit = boxes.iter_ref();
    check(bit.jump(2), 62);
    check(match bit.peek() { some(r) => r.v == 21, none => false }, 63);
    check(match bit.prev() { some(r) => r.v == 14, none => false }, 64);
    check(match bit.rev().next() { some(r) => r.v == 21, none => false }, 65);
    check(arr.rev_iter().first() == some((i64)60), 66);
    return 0;
}

fn i32 reset_ok(self*) { return 0; } // unused

fn i32 test_range_and_stride_and_adapters() {
    auto r = iter_range(0, 10);
    check(r.len() == 10, 101);
    check(r.sum() == 45, 102);
    check(match r.min() { some(x) => x == 0, none => false }, 103);
    check(match r.max() { some(x) => x == 9, none => false }, 104);
    auto ri = iter_range_inclusive(1, 5);
    check(ri.sum() == 15, 105);
    auto rs = iter_range_step(10, 0, -2);
    check(rs.len() == 5 && rs.sum() == 30, 106);
    check(match rs.at(2) { some(x) => x == 6, none => false }, 107);
    auto chained = iter_range(0, 20).skip(3).take(12).step_by(2).rev();
    // 3..15 = {3,4,5,6,7,8,9,10,11,12,13,14}; step 2 => {3,5,7,9,11,13}; rev => {13,11,9,7,5,3}
    check(chained.len() == 6, 108);
    check(match chained.at(0) { some(x) => x == 13, none => false }, 109);
    check(match chained.at(5) { some(x) => x == 3, none => false }, 110);
    check(chained.jump(2), 111);
    check(match chained.next() { some(x) => x == 9, none => false }, 112);
    check(chained.rev().next() == some((i64)3), 113);
    i64 csum = 0;
    for (x in chained) { csum += x; }
    check(csum == 15, 114); // 7 + 5 + 3

    // skip > len, take > len, empty range
    check(iter_range(0, 3).skip(100).len() == 0, 115);
    check(iter_range(0, 3).take(100).len() == 3, 116);
    check(iter_range(5, 5).is_empty(), 117);
    check(iter_range(5, 2).is_empty(), 118);

    // stride_iter
    [6]i64 buf = {10, 1, 20, 2, 30, 3};
    stride<i64> st = buf[0..6 step 2];
    auto sit = st.iter();
    check(sit.len() == 3, 119);
    check(match sit.next() { some(x) => x == 10, none => false }, 120);
    check(sit.jump(1), 121);
    check(match sit.next() { some(x) => x == 30, none => false }, 122);
    check(match sit.prev() { some(x) => x == 30, none => false }, 123);
    check(match st.rev_iter().next() { some(x) => x == 30, none => false }, 124);

    // enumerate, zip, zip_shortest, chain
    [3]i64 a = {10, 20, 30};
    [5]i64 b = {1, 2, 3, 4, 5};
    i64 esum = 0;
    for ((i, x) in a.iter().enumerate()) { esum += i * 100 + x; }
    check(esum == 360, 125); // 10 + 120 + 230

    i64 zsum = 0;
    for ((x, y) in a.iter().zip(b[0..3].iter())) { zsum += x + y; }
    check(zsum == 66, 126);

    i64 zssum = 0;
    for ((x, y) in a.iter().zip_shortest(b.iter())) { zssum += x + y; }
    check(zssum == 66, 127);

    i64 chsum = 0;
    auto ch = a.iter().chain(b.iter());
    check(ch.len() == 8, 128);
    check(ch.jump(4), 129);
    check(match ch.peek() { some(x) => x == 2, none => false }, 130);
    check(match ch.prev() { some(x) => x == 1, none => false }, 131);
    check(ch.reset_noop() == 0, 132);
    ch.reset();
    for (x in ch) { chsum += x; }
    check(chsum == 75, 133);

    // chunks and windows iterators
    [5]i64 cw = {1, 2, 3, 4, 5};
    auto chks = iter_chunks(cw[..], 2);
    check(chks.len() == 3, 134);
    check(match chks.at(2) { some(s) => s.len == 1 && s[0] == 5, none => false }, 135);
    auto wins = iter_windows(cw[..], 3);
    check(wins.len() == 3, 136);
    check(match wins.at(1) { some(s) => s.len == 3 && s[0] == 2 && s[2] == 4, none => false }, 137);
    auto wrev = wins.rev();
    check(match wrev.next() { some(s) => s[0] == 3, none => false }, 138);

    // Custom user struct implementing iter (forward-only)
    auto cit = Counter.new(10).skip(2).step_by(2);
    check(cit.sum() == 20, 139); // 2 + 4 + 6 + 8
    check(Counter.new(5).count() == 5, 140);
    check(Counter.new(5).first() == some((i64)0), 141);
    check(Counter.new(5).last() == some((i64)4), 142);
    check(Counter.new(5).nth(3) == some((i64)3), 143);
    auto c2 = Counter.new(5);
    check(c2.advance_by(2), 144);
    check(c2.next() == some((i64)2), 145);
    check(Counter.new(5).min() == some((i64)0), 146);
    check(Counter.new(5).max() == some((i64)4), 147);

    // break, continue, return, nested loops
    i64 nsum = 0;
    for (x in iter_range(0, 6)) {
        if (x == 1) { continue; }
        if (x == 5) { break; }
        for (y in iter_range(0, 2)) { nsum += x + y; }
    }
    check(nsum == 22, 148); // x in {0,2,3,4}: 1 + 5 + 7 + 9 = 22
    return 0;
}

fn i32 test_bytes_and_chars() {
    str ascii = "hello";
    check(ascii.bytes().len() == 5, 201);
    check(ascii.bytes().at(1) == some((u8)101), 202);
    check(ascii.bytes().rev().next() == some((u8)111), 203);

    // Multi-byte UTF-8: 'a' (1B), 'é' (2B, 0xE9=233), '中' (3B, 0x4E2D=20013), '😀' (4B, 0x1F600=128512)
    str u = "aé中😀";
    auto ci = u.chars();
    check(match ci.next() { some(c) => c == 97, none => false }, 204);
    check(match ci.next() { some(c) => c == 233, none => false }, 205);
    check(match ci.next() { some(c) => c == 20013, none => false }, 206);
    check(match ci.next() { some(c) => c == 128512, none => false }, 207);
    check(match ci.next() { some(_) => false, none => true }, 208);
    check(match ci.prev() { some(c) => c == 128512, none => false }, 209);
    check(match ci.prev() { some(c) => c == 20013, none => false }, 210);
    check(match ci.prev() { some(c) => c == 233, none => false }, 211);
    check(match ci.prev() { some(c) => c == 97, none => false }, 212);
    check(match ci.prev() { some(_) => false, none => true }, 213);

    u64 rev_code = 0;
    for (cp in u.chars().rev()) { rev_code = rev_code * 3 + (u64)cp; }
    check(rev_code == 3650737, 214);

    str empty = "";
    check(match empty.chars().next() { some(_) => false, none => true }, 215);
    check(match empty.chars().prev() { some(_) => false, none => true }, 216);

    // Invalid UTF-8 bytes must yield U+FFFD (65533) and always terminate both ways.
    [4]u8 bad = {65, 255, 195, 66}; // 'A', invalid 0xFF, truncated 2-byte lead 0xC3, 'B'
    str bad_s = bad[..];
    auto bi = bad_s.chars();
    check(match bi.next() { some(c) => c == 65, none => false }, 217);
    check(match bi.next() { some(c) => c == 65533, none => false }, 218);
    check(match bi.next() { some(c) => c == 65533, none => false }, 219);
    check(match bi.next() { some(c) => c == 66, none => false }, 220);
    check(match bi.next() { some(_) => false, none => true }, 221);
    check(match bi.prev() { some(c) => c == 66, none => false }, 222);
    check(match bi.prev() { some(c) => c == 65533, none => false }, 223);
    check(match bi.prev() { some(c) => c == 65533, none => false }, 224);
    check(match bi.prev() { some(c) => c == 65, none => false }, 225);
    check(match bi.prev() { some(_) => false, none => true }, 226);
    return 0;
}

fn i32 slice_iter_reset_helper(self*) { return 0; }

fn i32 main() {
    auto _1 = test_slice_and_vec_and_array();
    auto _2 = test_range_and_stride_and_adapters();
    auto _3 = test_bytes_and_chars();
    println("CORE_OK");
    return 0;
}
"""

COLLECTIONS_SRC = r"""
import std.iter;
import std.map;
import std.ordered_map;
import std.set;
import std.ordered_set;
import collections.contracts;
import collections.map;
import collections.ordered_map;
import collections.set;
import collections.ordered_set;
import collections.deque;
import collections.small_vec;
import collections.pqueue;
import alloc.allocator;

struct Big {
    i64 a;
    i64 b;
}

fn void check(bool cond, i32 code) {
    if (!cond) {
        println("FAIL:{code}");
        unsafe { abort(); }
    }
}

fn i32 main() {
    // 1. std.map: empty, inline word, signed i64, non-inline struct with tombstone, >1KB byte keys
    map<u64, u64> em = map<u64, u64>.new();
    check(em.iter().count() == 0, 1);
    check(match em.iter().peek() { some(_) => false, none => true }, 2);

    map<u64, u64> m1 = map<u64, u64>.new();
    auto _i1 = m1.insert(10, 100);
    auto _i2 = m1.insert(20, 200);
    auto _i3 = m1.insert(30, 300);
    auto mv = m1.values();
    check(mv.count() == 3, 3);
    check(match mv.peek() { some(_) => true, none => false }, 4);
    u64 s1 = 0;
    for (vr in mv) { s1 += *vr; }
    check(s1 == 600, 5);
    u64 s1e = 0;
    for ((k, vr) in m1.entries_word()) { s1e += k + *vr; }
    check(s1e == 660, 6);

    map<i64, i64> ms = map<i64, i64>.new();
    auto _ms1 = ms.insert(-9223372036854775807 - 1, 1);
    auto _ms2 = ms.insert(-5, 50);
    auto _ms3 = ms.insert(7, 70);
    i64 mss = 0;
    i64 saw_min = 0;
    for ((k, vr) in ms.entries_i64()) {
        if (k == -9223372036854775807 - 1) { saw_min = *vr; }
        else { mss += k + *vr; }
    }
    check(saw_min == 1 && mss == 122, 7);

    map<u64, Big> mb = map<u64, Big>.new();
    auto _mb1 = mb.insert(1, Big{a: 11, b: 1});
    auto _mb2 = mb.insert(2, Big{a: 22, b: 2});
    auto _mb3 = mb.insert(3, Big{a: 33, b: 3});
    auto _rm = mb.remove(2);
    i64 mbs = 0;
    for (br in mb.values()) { mbs += br.a + br.b; }
    check(mbs == 48, 8);

    map<[]u8, i64> mbyte = map<[]u8, i64>.new();
    [1500]u8 bk = {0}; bk[0] = 65; bk[1499] = 90;
    auto _bki = mbyte.insert(bk[..], 777);
    i64 bks = 0;
    for (vr in mbyte.values()) { bks += *vr; }
    check(bks == 777, 9);

    // 2. std.ordered_map: empty, single, 4-state B-tree cursor, signed i64, >1KB byte keys, rev
    ordered_map<u64, i64> eom = ordered_map<u64, i64>.new();
    auto eoit = eom.iter();
    check(match eoit.next() { some(_) => false, none => true }, 10);
    check(match eoit.prev() { some(_) => false, none => true }, 11);
    eoit.to_end();
    check(match eoit.prev() { some(_) => false, none => true }, 12);

    ordered_map<u64, i64> som = ordered_map<u64, i64>.new();
    auto _so = som.insert(42, 9);
    auto soit = som.iter();
    check(match soit.next() { some(p) => p._0 == 42, none => false }, 13);
    check(match soit.prev() { some(p) => p._0 == 42, none => false }, 14);
    check(match soit.prev() { some(_) => false, none => true }, 15);
    check(match soit.next() { some(p) => p._0 == 42, none => false }, 16);
    check(match soit.next() { some(_) => false, none => true }, 17);
    check(match soit.prev() { some(p) => p._0 == 42, none => false }, 18);

    ordered_map<u64, i64> om = ordered_map<u64, i64>.new();
    auto _o1 = om.insert(30, 3);
    auto _o2 = om.insert(10, 1);
    auto _o3 = om.insert(20, 2);
    auto oit = om.iter();
    check(match oit.next() { some(p) => p._0 == 10, none => false }, 19);
    check(match oit.next() { some(p) => p._0 == 20, none => false }, 20);
    check(match oit.prev() { some(p) => p._0 == 20, none => false }, 21);
    check(match oit.prev() { some(p) => p._0 == 10, none => false }, 22);
    check(match oit.prev() { some(_) => false, none => true }, 23);
    oit.to_end();
    check(match oit.prev() { some(p) => p._0 == 30, none => false }, 24);
    check(match oit.peek() { some(p) => p._0 == 30, none => false }, 25);
    check(match oit.peek_prev() { some(p) => p._0 == 20, none => false }, 26);
    check(match oit.prev() { some(p) => p._0 == 20, none => false }, 27);
    check(match oit.next() { some(p) => p._0 == 20, none => false }, 28);
    i64 omr = 0;
    for ((_k, vr) in om.iter().rev()) { omr = omr * 10 + *vr; }
    check(omr == 321, 29);

    i64 omvr = 0;
    for (vr in iter_rev_bidi_take(take om.values())) { omvr = omvr * 10 + *vr; }
    check(omvr == 321, 30);

    ordered_map<i64, i64> omi = ordered_map<i64, i64>.new();
    auto _oi1 = omi.insert(5, 3);
    auto _oi2 = omi.insert(-10, 1);
    auto _oi3 = omi.insert(0, 2);
    i64 omio = 0;
    for ((_k, vr) in omi.entries_i64()) { omio = omio * 10 + *vr; }
    check(omio == 123, 31);
    i64 omir = 0;
    for ((_k, vr) in omi.entries_i64().rev()) { omir = omir * 10 + *vr; }
    check(omir == 321, 32);

    ordered_map<[]u8, i64> omb = ordered_map<[]u8, i64>.new();
    [1500]u8 ob1 = {0}; ob1[0] = 65;
    [1500]u8 ob2 = {0}; ob2[0] = 66;
    [1500]u8 ob3 = {0}; ob3[0] = 67;
    auto _ob1 = omb.insert(ob3[..], 33);
    auto _ob2 = omb.insert(ob1[..], 11);
    auto _ob3 = omb.insert(ob2[..], 22);
    auto obit = omb.values();
    check(match obit.next() { some(r) => *r == 11, none => false }, 33);
    check(match obit.peek() { some(r) => *r == 22, none => false }, 34);
    check(match obit.peek_prev() { some(r) => *r == 11, none => false }, 35);
    check(match obit.next() { some(r) => *r == 22, none => false }, 36);
    check(match obit.next() { some(r) => *r == 33, none => false }, 37);
    check(match obit.prev() { some(r) => *r == 33, none => false }, 38);
    check(match obit.prev() { some(r) => *r == 22, none => false }, 39);
    check(obit.count() == 2, 40);

    // 3. std.set + std.ordered_set (u64 and i64)
    set<u64> st = set<u64>.new();
    auto _st1 = st.insert(5);
    auto _st2 = st.insert(9);
    u64 ss = 0;
    for (k in st.iter()) { ss += k; }
    check(ss == 14, 41);

    set<i64> sti = set<i64>.new();
    auto _sti1 = sti.insert(-3);
    auto _sti2 = sti.insert(4);
    i64 sis = 0;
    for (k in sti.keys_i64()) { sis += k; }
    check(sis == 1, 42);

    ordered_set<u64> ost = ordered_set<u64>.new();
    auto _os1 = ost.insert(7);
    auto _os2 = ost.insert(2);
    auto _os3 = ost.insert(5);
    u64 osr = 0;
    for (k in ost.iter().rev()) { osr = osr * 10 + k; }
    check(osr == 752, 43);

    ordered_set<i64> osti = ordered_set<i64>.new();
    auto _osi1 = osti.insert(4);
    auto _osi2 = osti.insert(-2);
    auto _osi3 = osti.insert(1);
    i64 osio = 0;
    for (k in osti.keys_i64()) { osio = osio * 10 + (k + 5); }
    check(osio == 369, 44);

    // 4. collections.* (map_u64, ordered_map_u64, set_u64, ordered_set_u64, deque, small_vec, pqueue)
    alloc_ctx ctx = match col_ctx_new(1, 0, 0) { ok(c) => c, err(_) => { return 90; } };

    map_u64 cm = match map_u64_new(mut ctx, 4, 42) { ok(v) => v, err(_) => { return 91; } };
    auto _c1 = map_u64_put(mut cm, mut ctx, 1, 10);
    auto _c2 = map_u64_put(mut cm, mut ctx, 2, 20);
    check(cm.iter().count() == 2, 45);
    u64 cms = 0;
    for (e in cm.iter()) { cms += e.key + e.val; }
    check(cms == 33, 46);
    auto _c3 = map_u64_destroy(take cm, mut ctx);

    ordered_map_u64 com = match ordered_map_new(mut ctx) { ok(v) => v, err(_) => { return 92; } };
    auto _c4 = ordered_map_put(mut com, mut ctx, 3, 30);
    auto _c5 = ordered_map_put(mut com, mut ctx, 1, 10);
    auto _c6 = ordered_map_put(mut com, mut ctx, 2, 20);
    u64 comr = 0;
    for (e in com.iter().rev()) { comr = comr * 10 + e.key; }
    check(comr == 321, 47);
    auto _c7 = ordered_map_destroy(take com, mut ctx);

    set_u64 cs = match set_u64_new(mut ctx, 4, 42) { ok(v) => v, err(_) => { return 93; } };
    auto _c8 = set_u64_insert(mut cs, mut ctx, 11);
    auto _c9 = set_u64_insert(mut cs, mut ctx, 22);
    u64 css = 0;
    for (k in cs.iter()) { css += k; }
    check(css == 33, 48);
    auto _c10 = set_u64_destroy(take cs, mut ctx);

    ordered_set_u64 cos = match ordered_set_new(mut ctx) { ok(v) => v, err(_) => { return 94; } };
    auto _c11 = ordered_set_insert(mut cos, mut ctx, 9);
    auto _c12 = ordered_set_insert(mut cos, mut ctx, 4);
    auto _c13 = ordered_set_insert(mut cos, mut ctx, 7);
    u64 cosr = 0;
    for (k in cos.iter().rev()) { cosr = cosr * 10 + k; }
    check(cosr == 974, 49);
    auto _c14 = ordered_set_destroy(take cos, mut ctx);

    counting_fail_adapter ad = adapter_init(1, 0, 0);
    deque<i64> dq = deque<i64>.new(1);
    auto _d1 = deque_push_back(mut dq, (i64)10, mut ad);
    auto _d2 = deque_push_back(mut dq, (i64)20, mut ad);
    auto _d3 = deque_push_front(mut dq, (i64)5, mut ad);
    auto dit = dq.iter();
    check(dit.jump(2), 50);
    check(match dit.peek() { some(x) => x == 20, none => false }, 51);
    check(match dit.prev() { some(x) => x == 10, none => false }, 52);
    check(!dit.jump(-9223372036854775807 - 1), 53);
    check(match iter_rev(dit).next() { some(x) => x == 20, none => false }, 54);
    auto _d4 = deque_destroy(take dq, mut ad);

    // small_vec inline (<=8) and spilled (>8)
    small_vec<i64> svi = match small_vec_new(mut ctx, (i64)0) { ok(v) => v, err(_) => { return 95; } };
    for (i64 i = 1; i <= 5; i += 1) { auto _p = small_vec_push(mut svi, mut ctx, i); }
    check(!small_vec_is_spilled(svi), 55);
    i64 svis = 0;
    for (x in svi.iter()) { svis += x; }
    check(svis == 15, 56);
    auto _sdi = small_vec_destroy(take svi, mut ctx);

    small_vec<i64> sv = match small_vec_new(mut ctx, (i64)0) { ok(v) => v, err(_) => { return 96; } };
    for (i64 i = 1; i <= 12; i += 1) { auto _p = small_vec_push(mut sv, mut ctx, i); }
    check(small_vec_is_spilled(sv), 57);
    auto svit = sv.iter();
    check(svit.jump(10), 58);
    check(match svit.next() { some(x) => x == 11, none => false }, 59);
    check(match svit.prev() { some(x) => x == 11, none => false }, 60);
    auto _sds = small_vec_destroy(take sv, mut ctx);

    pqueue<i64> pq = pqueue<i64>.new(1);
    auto _p1 = pqueue_push(mut pq, (i64)30, mut ad);
    auto _p2 = pqueue_push(mut pq, (i64)10, mut ad);
    auto _p3 = pqueue_push(mut pq, (i64)20, mut ad);
    i64 pqs = 0;
    for (x in pq.iter()) { pqs += x; }
    check(pqs == 60, 61);
    check(pq.iter().at(0) == some((i64)10), 62); // min-heap root
    pqueue_destroy(take pq, mut ad);

    col_ctx_destroy(take ctx);
    println("COL_OK");
    return 0;
}
"""

VERIFIED_SRC = r"""
@no_abort @total
pub fn i64 sum_slice([]i64 xs) {
    i64 acc = 0;
    for ((_i, x) in enumerate(xs)) {
        acc = acc +% x;
    }
    return acc;
}

@no_abort @total
pub fn i64 sum_chunks([]i64 xs) {
    i64 acc = 0;
    for (c in xs.chunks(4)) {
        acc = acc +% c.len;
    }
    return acc;
}

fn i32 main() {
    [6]i64 a = {1, 2, 3, 4, 5, 6};
    i64 s = sum_slice(a[..]);
    i64 ch = sum_chunks(a[..]);
    println("{s} {ch}");
    return 0;
}
"""


def main():
    with tempfile.TemporaryDirectory(prefix="wky_iter_test_") as tmp:
        td = Path(tmp)

        # Clean up unused stub methods in CORE_SRC
        core = (
            CORE_SRC.replace("    check(it.reset_ok() == 0, 40);\n", "    it.reset();\n    check(it.pos() == 0, 40);\n")
            .replace("fn i32 reset_ok(self*) { return 0; } // unused\n\n", "")
            .replace("    check(ch.reset_noop() == 0, 132);\n", "")
            .replace("fn i32 slice_iter_reset_helper(self*) { return 0; }\n\n", "")
        )

        # 1. Core & adapter tests at both -O0 and -O3
        for opt in ("-O0", "-O3"):
            r = build_and_run(td, "core", core, opt=opt)
            assert r.returncode == 0 and r.stdout.strip() == "CORE_OK", (
                f"core ({opt}) failed: rc={r.returncode}\n{r.stdout}\n{r.stderr}"
            )
            rc = build_and_run(td, "collections", COLLECTIONS_SRC, opt=opt)
            assert rc.returncode == 0 and rc.stdout.strip() == "COL_OK", (
                f"collections ({opt}) failed: rc={rc.returncode}\n{rc.stdout}\n{rc.stderr}"
            )

        # 2. Borrow-invalidation negative compile tests (must reject mutation while iterator is live!)
        expect_compile_fail(
            td, "neg_vec_borrow",
            """
            import std.iter;
            import std.vec;
            fn i32 main() {
                vec<i64> v = std.vec.new();
                v.push(1);
                auto it = v.iter();
                v.push(2);
                auto _x = it.next();
                return 0;
            }
            """,
            "MIR error [5]",
        )
        expect_compile_fail(
            td, "neg_map_borrow",
            """
            import std.iter;
            import std.map;
            fn i32 main() {
                map<u64, u64> m = map<u64, u64>.new();
                auto _a = m.insert(1, 2);
                auto it = m.iter();
                auto _b = m.insert(2, 3);
                auto _x = it.next();
                return 0;
            }
            """,
            "MIR error [5]",
        )
        expect_compile_fail(
            td, "neg_omap_borrow",
            """
            import std.iter;
            import std.ordered_map;
            fn i32 main() {
                ordered_map<u64, u64> m = ordered_map<u64, u64>.new();
                auto _a = m.insert(1, 2);
                auto it = m.iter();
                auto _b = m.remove(1);
                auto _x = it.next();
                return 0;
            }
            """,
            "MIR error [5]",
        )
        expect_compile_fail(
            td, "neg_set_borrow",
            """
            import std.iter;
            import std.set;
            fn i32 main() {
                set<u64> s = set<u64>.new();
                auto _a = s.insert(1);
                auto it = s.iter();
                s.clear();
                auto _x = it.next();
                return 0;
            }
            """,
            "MIR error [5]",
        )
        expect_compile_fail(
            td, "neg_oset_borrow",
            """
            import std.iter;
            import std.ordered_set;
            fn i32 main() {
                ordered_set<u64> s = ordered_set<u64>.new();
                auto _a = s.insert(1);
                auto it = s.iter();
                auto _b = s.insert(2);
                auto _x = it.next();
                return 0;
            }
            """,
            "MIR error [5]",
        )
        expect_compile_fail(
            td, "neg_deque_borrow",
            """
            import collections.deque;
            import alloc.allocator;
            fn i32 main() {
                counting_fail_adapter ad = adapter_init(1, 0, 0);
                deque<i64> dq = deque<i64>.new(1);
                auto _a = deque_push_back(mut dq, (i64)1, mut ad);
                auto it = dq.iter();
                auto _b = deque_push_back(mut dq, (i64)2, mut ad);
                auto _x = it.next();
                return 0;
            }
            """,
            "MIR error [5]",
        )
        expect_compile_fail(
            td, "neg_small_vec_borrow",
            """
            import collections.contracts;
            import collections.small_vec;
            fn i32 main() {
                alloc_ctx ctx = match col_ctx_new(1, 0, 0) { ok(c) => c, err(_) => { return 1; } };
                small_vec<i64> sv = match small_vec_new(mut ctx, (i64)0) { ok(v) => v, err(_) => { return 2; } };
                auto _a = small_vec_push(mut sv, mut ctx, (i64)1);
                auto it = sv.iter();
                auto _b = small_vec_push(mut sv, mut ctx, (i64)2);
                auto _x = it.next();
                return 0;
            }
            """,
            "MIR error [5]",
        )

        # 3. Missing import hint + mut/take rejected on iterator-protocol for-loop
        expect_compile_fail(
            td, "neg_missing_import",
            """
            fn i32 main() {
                [3]i64 a = {1, 2, 3};
                auto it = a.iter();
                return 0;
            }
            """,
            "requires 'import std.iter;'",
        )
        expect_compile_fail(
            td, "neg_mut_for_iter",
            """
            import std.iter;
            fn i32 main() {
                [3]i64 a = {1, 2, 3};
                for (mut x in mut a.iter()) {
                    println("{x}");
                }
                return 0;
            }
            """,
            "iterator protocol loops use read-only bindings",
        )

        # 4. Runtime trap tests (step_by(0), chunks(0), windows(0), zip length mismatch)
        expect_trap(
            td, "trap_step0",
            "import std.iter;\nfn i32 main() { [3]i64 a = {1,2,3}; auto _x = a.iter().step_by(0); return 0; }\n",
        )
        expect_trap(
            td, "trap_chunks0",
            "import std.iter;\nfn i32 main() { [3]i64 a = {1,2,3}; auto _x = iter_chunks(a[..], 0); return 0; }\n",
        )
        expect_trap(
            td, "trap_windows0",
            "import std.iter;\nfn i32 main() { [3]i64 a = {1,2,3}; auto _x = iter_windows(a[..], 0); return 0; }\n",
        )
        expect_trap(
            td, "trap_zip_mismatch",
            "import std.iter;\nfn i32 main() { [2]i64 a = {1,2}; [3]i64 b = {1,2,3}; auto _x = a.iter().zip(b.iter()); return 0; }\n",
        )

        # 5. -O3 LLVM IR check: zero heap allocation for slice iter & chained adapters
        ir_src = td / "ir_check.wky"
        ir_src.write_text("""
import std.iter;
pub fn i64 iter_sum_chain([]i64 xs) {
    i64 acc = 0;
    for (x in xs.iter().skip(2).take(100)) {
        acc = acc +% x;
    }
    return acc;
}
fn i32 main() {
    [4]i64 a = {1, 2, 3, 4};
    println("{iter_sum_chain(a[..])}");
    return 0;
}
""")
        ir_ll = td / "ir_check.ll"
        ir_res = run_cmd([str(STILL), str(ir_src), "-O3", "--emit-mir-ir", str(ir_ll)], cwd=td)
        assert ir_res.returncode == 0, f"IR emit failed: {ir_res.stderr}"
        ll = ir_ll.read_text()
        assert "define " in ll and "iter_sum_chain" in ll, "missing iter_sum_chain in IR"
        start = ll.find("define ", max(0, ll.rfind("\n", 0, ll.find("@iter_sum_chain("))))
        if start < 0:
            start = ll.find("@iter_sum_chain(")
        body = ll[start : ll.find("\n}", start)]
        for forbidden in ("@malloc", "@calloc", "@realloc", "wky_alloc"):
            assert forbidden not in body, f"unexpected heap call {forbidden} in iter_sum_chain:\n{body}"

        # 6. @no_abort @total verification regression on canonical counted slice & chunks loops
        vr = build_and_run(td, "verified", VERIFIED_SRC, opt="-O2", extra_flags=["--verify-contracts"])
        assert vr.returncode == 0 and vr.stdout.strip() == "21 6", (
            f"verified failed: rc={vr.returncode}\n{vr.stdout}\n{vr.stderr}"
        )

    print("PASS: all iterator tests passed (-O0/-O3, collections, borrows, traps, IR, verified)")


if __name__ == "__main__":
    main()
