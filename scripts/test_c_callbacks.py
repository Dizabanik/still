#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Verify that C, C++, and Whisky agree on native callback signatures."""
import argparse
import os
from pathlib import Path
import sys
import tempfile

from test_c_struct_layout import IMPORTER, run, target_flags
from test_support import invoke


HEADER = """
#include <stdint.h>
typedef int64_t (*IntCallback)(int64_t);
struct Item {
    int64_t value;
    int64_t (*read)(struct Item *);
};
int64_t c_apply(int64_t (*call)(int64_t), int64_t input);
IntCallback c_choose(void);
int64_t (*c_raw_choose(void))(int64_t);
struct Item c_item(struct Item value);
double c_zero(double (*call)(void));
"""

NATIVE = """
#include "native.h"
static int64_t twice(int64_t input) { return input * 2; }
int64_t c_apply(IntCallback call, int64_t input) { return call(input) + 1; }
IntCallback c_choose(void) { return twice; }
int64_t (*c_raw_choose(void))(int64_t) { return twice; }
struct Item c_item(struct Item value) {
    value.value = value.read(&value);
    return value;
}
double c_zero(double (*call)(void)) { return call() * 2; }
"""

WHISKY = """
import "binding.wky";
@c_abi pub fn i64 triple(i64 value) { return value * 3; }
@c_abi pub fn f64 half() { return 0.5; }
@c_abi pub unsafe fn i64 read_item(Item* item) { return item.value + 7; }
struct Holder(T) { callback<T, T> call; }
Item stored = {value:42};
fn main() {
    let tripler = &triple;
    callback<i64, i64> f = tripler;
    Holder(i64) held = {call:tripler};
    if (f == 0) { return 1; }
    unsafe {
        let picked = c_choose();
        let selected = item_selector(picked, f);
        let item = c_item(Item{value:35,read:&read_item});
        if (f(5) != 15 || c_apply(tripler, 5) != 16 || picked(7) != 14
            || c_raw_choose()(11) != 22 || selected(11) != 33 || c_zero(&half) != 1.0
            || item.value != 42 || item.read(&stored) != 49 || held.call(8) != 24) { return 2; }
    }
    return 0;
}
fn callback<i64, i64> item_selector(callback<i64, i64> first, callback<i64, i64> second) {
    let selected = first == second ? first : second;
    return selected;
}
"""

EXPORTS = """
@c_layout pub struct State {
    pub i64 number;
    pub callback<i64, State*> read;
}
@c_abi pub unsafe fn i64 wky_read(State value, State* source) { return value.read(source); }
@c_abi pub fn i64 wky_offset(i64 value) { return value - 2; }
@c_abi pub fn callback<i64, i64> wky_return() { return &wky_offset; }
@c_abi pub unsafe fn i64 wky_invoke(callback<i64, i64> f, i64 value) { return f(value); }
"""

CONSUMER = """
#include "consumer.h"
#include "another.h"
static int64_t native_read(struct State *value) { return value->number + 1; }
static int64_t native_invoke(int64_t value) { return 2 * value; }
int main(void) {
    struct State value = {76, native_read};
    return !(wky_read(value, &value) == 77 && wky_return()(44) == 42
        && wky_invoke(native_invoke, 61) == 122);
}
"""


def verify(still, cc, work):
    (work / "native.h").write_text(HEADER)
    (work / "native.c").write_text(NATIVE)
    (work / "main.wky").write_text(WHISKY)
    (work / "export.wky").write_text(EXPORTS)
    (work / "consumer.c").write_text(CONSUMER)
    (work / "another.wky").write_text(
        "@c_abi pub unsafe fn f64 apply_double(callback<f64> f) { return f(); }\n")
    generator = [sys.executable, IMPORTER, "native.h", "--function", "c_apply",
                 "--function", "c_choose", "--function", "c_raw_choose", "--function", "c_item",
                 "--function", "c_zero"]
    generated = run(generator, work)
    assert b"callback<i64, Item*>" in generated and b"callback<f64>" in generated, generated
    (work / "binding.wky").write_bytes(generated)
    run([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", "native.c"], work)
    for level in (0, 2, 3):
        run([still, f"-O{level}", "main.wky", "--link-object", "native.o", "-o", "main"], work)
        assert not run([work / "main"], work)
    run([still, "-O2", "-c", "another.wky", "--emit-c-header", "another.h", "-o", "another.o"], work)
    run([still, "-O2", "-c", "export.wky", "--emit-c-header", "consumer.h", "-o", "export.o"], work)
    for language, standard in (("c", "c11"), ("c++", "c++17")):
        run([cc, *target_flags(work), f"-std={standard}", "-Wall", "-Wextra", "-Werror",
             "-x", language, "consumer.c", "-x", "none", "export.o", "-o", "consumer"], work)
        assert not run([work / "consumer"], work)
    failures = [
        ("fn main() { callback<i32, i32> f = 0; return f(0); }", b"requires an unsafe block"),
        ("fn main() { callback<i32, i32> f = 0; unsafe { return f(); } }", b"requires 1 arguments"),
        ("fn main() { callback<i32, i32> f = 0; unsafe { return f(value:1); } }", b"positional arguments"),
        ("fn main() { callback<i32, i32> f = 0; unsafe { let next = f + 1; } }", b"only equality"),
        ("fn main() { callback<i32, i32> f = 0; let x = *f; }", b"cannot be dereferenced"),
        ("fn main() { callback<i32, i32> f = 0; callback<i64, i32> g = f; }", b"matching signatures"),
        ("struct Plain { i32 x; } fn main() { callback<Plain, i32> f = 0; }", b"complete @c_layout records"),
        ("@c_layout struct Opaque; fn main() { callback<i32, Opaque> f = 0; }", b"complete @c_layout records"),
        ("fn void takes(callback<i32, i32> f) {} fn main() { [1]i32 buffer = {1}; takes(buffer); }",
         b"matching signatures"),
        ("fn main() { callback<i32, i32> f = 0; callback<i64, i32> g = 0; let h = true ? f : g; }",
         b"callback branches require matching signatures"),
        ("fn main() { i32 local = 1; callback<void, i32*> f = 0; unsafe { f(&local); } }",
         b"local address may escape through <indirect call>"),
        ("fn main() { i32 local = 1; callback<i16, i32*> f = 0; unsafe { f(&local); } }",
         b"local address may escape through __wky_c_cb_tramp_"),
    ]
    for source, diagnostic in failures:
        (work / "bad.wky").write_text(source)
        result = invoke([str(still), "--check", "bad.wky"], work, 45)
        assert result.returncode == 1 and diagnostic in result.stderr, (source, result)
    (work / "null.wky").write_text(
        "fn main() { callback<i32, i32> f = 0; unsafe { return f(1); } }\n")
    run([still, "-O3", "null.wky", "-o", "null"], work)
    trapped = invoke([str(work / "null")], work, 45)
    assert trapped.returncode != 0 and b"null callback" in trapped.stderr, trapped

    verify_adapted_callbacks_and_contracts(still, cc, work)


def verify_adapted_callbacks_and_contracts(still, cc, work):
    (work / "adapted.h").write_text("""
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

struct Pair { int8_t a; int16_t b; double c; };
union Num { int32_t i; double d; };

typedef int16_t (*NarrowCb)(bool, int8_t, uint8_t, int16_t, uint16_t);
typedef struct Pair (*PairCb)(struct Pair, union Num);
typedef void (*NotifyCb)(int16_t, void *);
typedef NarrowCb (*ChooseNarrowCb)(bool);

int16_t c_call_narrow(NarrowCb cb, bool flag, int8_t a, uint8_t b, int16_t c, uint16_t d);
struct Pair c_call_pair(PairCb cb, struct Pair p, union Num u);
NarrowCb c_choose_narrow(void);
ChooseNarrowCb c_meta_choose(void);

struct ByteBuffer { uint8_t *data; size_t len; };
struct ByteBuffer c_alloc_buffer(size_t len, uint8_t seed);
void c_free_buffer(struct ByteBuffer buf);
int64_t c_live_buffers(void);
uint64_t c_sum_buffer(const uint8_t *data, size_t len);

void c_register(NotifyCb cb, void *ctx);
void c_fire(int16_t delta);
void c_unregister(void);
""")
    (work / "adapted.c").write_text("""
#include "adapted.h"
#include <stdlib.h>

static int16_t native_narrow(bool flag, int8_t a, uint8_t b, int16_t c, uint16_t d) {
    return (int16_t)(flag ? (a + b + c + (int16_t)d) : (c - a));
}
static int16_t native_narrow_alt(bool flag, int8_t a, uint8_t b, int16_t c, uint16_t d) {
    (void)flag; (void)b; (void)d;
    return (int16_t)(a * c);
}
static NarrowCb pick_narrow(bool alt) { return alt ? native_narrow_alt : native_narrow; }
NarrowCb c_choose_narrow(void) { return native_narrow; }
ChooseNarrowCb c_meta_choose(void) { return pick_narrow; }
int16_t c_call_narrow(NarrowCb cb, bool flag, int8_t a, uint8_t b, int16_t c, uint16_t d) {
    return cb(flag, a, b, c, d);
}
struct Pair c_call_pair(PairCb cb, struct Pair p, union Num u) {
    return cb(p, u);
}

static int64_t g_live = 0;
struct ByteBuffer c_alloc_buffer(size_t len, uint8_t seed) {
    if (len == 0) return (struct ByteBuffer){NULL, 0};
    uint8_t *ptr = (uint8_t *)malloc(len);
    if (!ptr) return (struct ByteBuffer){NULL, 0};
    for (size_t i = 0; i < len; ++i) ptr[i] = (uint8_t)(seed + i);
    g_live += 1;
    return (struct ByteBuffer){ptr, len};
}
void c_free_buffer(struct ByteBuffer buf) {
    if (!buf.data) return;
    free(buf.data);
    g_live -= 1;
}
int64_t c_live_buffers(void) { return g_live; }
uint64_t c_sum_buffer(const uint8_t *data, size_t len) {
    if (!data && len != 0) return UINT64_MAX;
    uint64_t sum = 0;
    for (size_t i = 0; i < len; ++i) sum += data[i];
    return sum;
}

static NotifyCb g_cb = NULL;
static void *g_ctx = NULL;
void c_register(NotifyCb cb, void *ctx) { g_cb = cb; g_ctx = ctx; }
void c_fire(int16_t delta) { if (g_cb) g_cb(delta, g_ctx); }
void c_unregister(void) { g_cb = NULL; g_ctx = NULL; }
""")
    bindings = run([
        sys.executable, IMPORTER, "adapted.h",
        "--function", "c_call_narrow",
        "--function", "c_call_pair",
        "--function", "c_choose_narrow",
        "--function", "c_meta_choose",
        "--function", "c_alloc_buffer",
        "--function", "c_free_buffer",
        "--function", "c_live_buffers",
        "--function", "c_sum_buffer",
        "--function", "c_register",
        "--function", "c_fire",
        "--function", "c_unregister",
    ], work)
    (work / "adapted-bindings.wky").write_bytes(bindings)
    run([cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", "adapted.c", "-o", "adapted.o"], work)
    (work / "adapted-main.wky").write_text("""
import "adapted-bindings.wky";

@c_abi pub fn i16 wky_narrow(bool flag, i8 a, u8 b, i16 c, u16 d) {
    return flag ? (i16)((i32)a + (i32)b + (i32)c + (i32)d) : (i16)((i32)c - (i32)a);
}
@c_abi pub unsafe fn Pair wky_pair(Pair p, Num u) {
    return Pair{a: (i8)((i32)p.a + 2), b: (i16)((i32)p.b - 3), c: p.c + u.get_d()};
}
@c_abi pub unsafe fn void on_notify(i16 delta, void* ctx) {
    i32* counter = (i32*)ctx;
    *counter += (i32)delta;
}

struct OwnedBuffer {
    resource handle;
    u64 len;
}
unsafe fn void release_buf(void* raw) {
    if (raw != 0) { c_free_buffer(ByteBuffer{data: (u8*)raw, len: 1}); }
}
fn i64 use_buffer() {
    unsafe {
        ByteBuffer raw = c_alloc_buffer(8, 3);
        if (raw.data == 0 || raw.len != 8) { return -1; }
        OwnedBuffer _buf = {handle: adopt_resource((void*)raw.data, release_buf), len: raw.len};
        if (c_live_buffers() != 1) { return -2; }
        u64 before = c_sum_buffer(raw.data, raw.len);
        raw.data[0] += 10;
        u64 after = c_sum_buffer(raw.data, raw.len);
        if (before != 52 || after != 62) { return -3; }
        return 0;
    }
}

i32 g_total = 0;

fn main() {
    let narrow_cb = &wky_narrow;
    let pair_cb = &wky_pair;
    unsafe {
        if (narrow_cb(true, -2, 5, 10, 7) != 20) { return 1; }
        if (narrow_cb(false, -2, 5, 10, 7) != 12) { return 2; }
        if (c_call_narrow(narrow_cb, true, -3, 10, 20, 4) != 31) { return 3; }
        let picked = c_choose_narrow();
        if (picked(true, -1, 2, 3, 4) != 8) { return 4; }
        let meta = c_meta_choose();
        let alt = meta(true);
        if (alt(false, 3, 0, 5, 0) != 15) { return 10; }
        Pair res = c_call_pair(pair_cb, Pair{a: 5, b: 12, c: 1.5}, Num{d: 2.25});
        if (res.a != 7 || res.b != 9 || res.c != 3.75) { return 5; }
        Pair direct = pair_cb(Pair{a: 1, b: 4, c: 0.5}, Num{d: 4.0});
        if (direct.a != 3 || direct.b != 1 || direct.c != 4.5) { return 6; }
        if (use_buffer() != 0 || c_live_buffers() != 0) { return 7; }
        ByteBuffer empty = c_alloc_buffer(0, 0);
        if (empty.data != 0 || empty.len != 0 || c_sum_buffer(empty.data, empty.len) != 0) { return 8; }
        c_register(&on_notify, (void*)&g_total);
        c_fire(5);
        c_fire(-2);
        c_unregister();
        c_fire(100);
        if (g_total != 3) { return 9; }
    }
    return 0;
}
""")
    for level in (0, 2, 3):
        run([still, f"-O{level}", "adapted-main.wky", "--link-object", "adapted.o", "-o", "adapted-main"], work)
        assert not run([work / "adapted-main"], work), level

    # Also test C/C++ consumer calling a Whisky @c_abi export that takes an adapted callback.
    (work / "adapted-export.wky").write_text("""
@c_layout pub struct Pair { pub i8 a; pub i16 b; pub f64 c; }
@c_abi pub unsafe fn Pair wky_invoke_pair(callback<Pair, Pair, i16> f, Pair p, i16 d) {
    return f(p, d);
}
""")
    run([still, "-O2", "-c", "adapted-export.wky",
         "--emit-c-header", "adapted-exp.h", "--emit-cpp-header", "adapted-exp.hpp",
         "-o", "adapted-export.o"], work)
    (work / "adapted-exp-consumer.c").write_text("""
#include "adapted-exp.h"
static struct Pair scale_pair(struct Pair p, int16_t d) {
    p.a = (int8_t)(p.a + d);
    p.b = (int16_t)(p.b * 2);
    p.c += (double)d;
    return p;
}
int main(void) {
    struct Pair r = wky_invoke_pair(scale_pair, (struct Pair){1, 5, 2.5}, 3);
    return !(r.a == 4 && r.b == 10 && r.c == 5.5);
}
""")
    for language, standard, hdr in (("c", "c11", "adapted-exp.h"), ("c++", "c++17", "adapted-exp.hpp")):
        if language == "c":
            src = "adapted-exp-consumer.c"
        else:
            src = "adapted-exp-consumer.cpp"
            (work / src).write_text("""
#include "adapted-exp.hpp"
static wky::Pair scale_pair(wky::Pair p, int16_t d) {
    p.a = static_cast<int8_t>(p.a + d);
    p.b = static_cast<int16_t>(p.b * 2);
    p.c += static_cast<double>(d);
    return p;
}
int main() {
    wky::Pair r = wky::wky_invoke_pair(scale_pair, wky::Pair{1, 5, 2.5}, 3);
    return !(r.a == 4 && r.b == 10 && r.c == 5.5);
}
""")
        compiler = os.environ.get("CXX", "clang++") if language == "c++" else cc
        run([compiler, *target_flags(work), f"-std={standard}", "-Wall", "-Wextra", "-Werror",
             "-x", language, src, "-x", "none", "adapted-export.o", "-o", "adapted-exp-consumer"], work)
        assert not run([work / "adapted-exp-consumer"], work)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("still", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="still-c-callbacks-") as directory:
        verify(args.still.resolve(), os.environ.get("CC", "clang"), Path(directory))


if __name__ == "__main__":
    main()
