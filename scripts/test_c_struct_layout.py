#!/usr/bin/env python3
"""Exercise C and Whisky record layout in both directions across a native link."""
import argparse
import os
import re
import sys
from pathlib import Path
import tempfile

from test_support import invoke

IMPORTER = Path(__file__).with_name('import_c_header.py')

def run(command, directory):
    result = invoke([str(item) for item in command], directory, 45)
    assert result.returncode == 0 and not result.stderr, (command, result)
    return result.stdout


def target_flags(directory):
    if sys.platform != 'darwin':
        return []
    # Match the deployment target encoded in the Whisky object. Apple's
    # compiler can default to an earlier minor version on the same host.
    ir = (directory / 'output.ll').read_text()
    target = re.search(r'^target triple = "([^"]+)"$', ir, re.MULTILINE)
    assert target, 'Whisky object has no target triple'
    return ['-target', target.group(1)]


def verify_header_import(still, cc, work):
    (work / 'packet.h').write_text("""
#include <stdint.h>
typedef struct { int32_t x; int32_t lanes[2][3]; } Position;
struct __attribute__((packed)) Packet { uint8_t tag; Position pos; };
struct Packet c_packet(struct Packet input, int8_t delta);
int8_t c_byte(int8_t value);
struct Bits { unsigned value : 3; };
typedef struct { int32_t value; } Alias;
struct Alias { double value; };
struct Alias c_tagged(struct Alias value);
struct Link { struct Link *next; int32_t value; };
struct Link c_link(struct Link input);
""")
    (work / 'packet.hpp').write_text("""
#include <cstdint>
struct CppPacket { std::uint32_t count; double scale; };
extern "C" CppPacket cpp_packet(CppPacket input);
CppPacket cpp_only(CppPacket input);
""")
    (work / 'packet.c').write_text("""
#include "packet.h"
struct Packet c_packet(struct Packet input, int8_t delta) {
    input.pos.x += delta;
    input.pos.lanes[1][2] = 37;
    return input;
}
int8_t c_byte(int8_t value) { return value - 1; }
static struct Link leaf = {0, 29};
struct Link c_link(struct Link input) {
    input.next = &leaf;
    return input;
}
""")
    (work / 'packet.cpp').write_text("""
#include "packet.hpp"
extern "C" CppPacket cpp_packet(CppPacket input) { return {input.count + 1, input.scale * 2}; }
""")
    generate = [sys.executable, IMPORTER, 'packet.h', '--function', 'c_packet', '--function', 'c_byte',
                '--function', 'c_link']
    imported = run(generate, work)
    assert imported == run(generate, work)
    (work / 'c-bindings.wky').write_bytes(imported)
    tagged = run([sys.executable, IMPORTER, 'packet.h', '--function', 'c_tagged'], work)
    assert b'pub f64 value;' in tagged and b'c_tagged(Alias value)' in tagged, tagged
    run([sys.executable, IMPORTER, 'packet.hpp', '--function', 'cpp_packet', '-o', 'cpp-bindings.wky'], work)
    for path, option, name, diagnostic in [
            ('packet.hpp', '--function', 'cpp_only', b'no global C-linkage function')]:
        rejected = invoke([sys.executable, str(IMPORTER), path, option, name, '-o', 'invalid.wky'], work, 45)
        assert rejected.returncode == 1 and diagnostic in rejected.stderr, rejected
        assert not (work / 'invalid.wky').exists()
    bits = run([sys.executable, IMPORTER, 'packet.h', '--record', 'Bits'], work)
    assert b'@c_layout' in bits and b'pub fn u32 get_value(self*)' in bits, bits
    run([cc, '-std=c11', '-c', 'packet.c', '-o', 'packet.o'], work)
    run([cc, '-x', 'c++', '-std=c++17', '-c', 'packet.cpp', '-o', 'cpp-packet.o'], work)
    (work / 'bindings-check.wky').write_text("""
import "c-bindings.wky";
import "cpp-bindings.wky";
fn main() {
    Packet original = {tag:7,pos:Position{x:10}};
    unsafe {
        let changed = c_packet(original, -5);
        let cpp = cpp_packet(CppPacket{count:17,scale:3.5});
        Link link = c_link(Link{value:17});
        if (changed.tag != 7 || changed.pos.x != 5 || changed.pos.lanes[1][2] != 37
            || sizeof(Packet) != 29 || original.pos.x != 10
            || link.value != 17 || link.next.value != 29
            || cpp.count != 18 || cpp.scale != 7.0 || c_byte(-5) != -6) { return 1; }
    }
    return 0;
}
""")
    run([still, '--check', 'bindings-check.wky'], work)
    run([still, '-O3', 'bindings-check.wky', '--link-object', 'packet.o',
         '--link-object', 'cpp-packet.o', '-o', 'bindings-check'], work)
    assert not run([work / 'bindings-check'], work)


def verify_check_mode(still, work):
    source = work / 'checked.wky'
    source.write_text(RECORDS + """
extern "c" fn Bundle external_bundle(Bundle value);
@c_abi pub unsafe fn Bundle adapt(Bundle value) { return external_bundle(value); }
""")
    before = sorted(path.name for path in work.iterdir())
    result = invoke([str(still), '--check', str(source)], work, 45, env={'PATH': ''})
    assert result.returncode == 0 and not result.stderr, result
    assert before == sorted(path.name for path in work.iterdir())


def verify_opaque_record(still, cc, work):
    (work / "handle.h").write_text("""
typedef struct Context Context;
Context *get_context(void);
int get_value(Context *context);
struct Envelope { Context *context; };
struct Envelope pass_envelope(struct Envelope value);
""")
    (work / "handle.c").write_text("""
#include "handle.h"
struct Context { int value; };
static struct Context context = { 42 };
Context *get_context(void) { return &context; }
int get_value(Context *input) { return input->value; }
struct Envelope pass_envelope(struct Envelope value) { return value; }
""")
    run([cc, "-std=c11", "-O2", "-c", "handle.c", "-o", "handle.o"], work)
    bindings = run([sys.executable, IMPORTER, "handle.h", "--function", "get_context",
                    "--function", "get_value", "--function", "pass_envelope"], work)
    assert b"@c_layout pub struct Context;" in bindings and b"Context* context;" in bindings, bindings
    (work / "handle.wky").write_bytes(bindings)
    (work / "opaque.wky").write_text("""
import "handle.wky";
fn main() {
    unsafe {
        Context* handle = get_context();
        let wrapped = pass_envelope(Envelope{context:handle});
        return handle != 0 && wrapped.context == handle && get_value(wrapped.context) == 42 ? 0 : 1;
    }
}
""")
    for level in (0, 3):
        run([still, f"-O{level}", "opaque.wky", "--link-object", "handle.o", "-o", "opaque"], work)
        assert not run([work / "opaque"], work)
    for body in ("Context value;", "let size = sizeof(Context);",
                 "unsafe { Context* ptr = (Context*)0; let x = *ptr; }",
                 "unsafe { Context* ptr = (Context*)0; let x = ptr + 1; }",
                 "unsafe { Context* ptr = (Context*)0; let x = ptr[0]; }"):
        (work / "bad-handle.wky").write_text(f'@c_layout struct Context; fn main() {{ {body} return 0; }}')
        rejected = invoke([str(still), "--check", "bad-handle.wky"], work, 45)
        assert rejected.returncode == 1 and b"opaque C struct 'Context' requires a pointer" in rejected.stderr, rejected
    (work / "opaque-export.wky").write_text("""
@c_layout pub struct Context;
@c_abi pub fn Context* wky_identity(Context* input) { return input; }
""")
    run([still, "-c", "opaque-export.wky", "--emit-c-header", "opaque.h", "-o", "opaque.o"], work)
    generated = (work / "opaque.h").read_bytes()
    assert b"struct Context;" in generated and b"struct Context {" not in generated, generated
    (work / "opaque-consumer.c").write_text("""
#include "handle.h"
#include "opaque.h"
int main(void) {
    struct Context *handle = get_context();
    return get_value(wky_identity(handle)) == 42 ? 0 : 1;
}
""")
    run([cc, *target_flags(work), "-Wall", "-Wextra", "-Werror", "opaque-consumer.c",
         "handle.o", "opaque.o", "-o", "opaque-consumer"], work)
    assert not run([work / "opaque-consumer"], work)


RECORDS = """
@c_layout pub struct Plain { pub u8 tag; pub u64 value; }
@c_layout @packed pub struct Packed { pub u8 tag; pub u64 value; }
@c_layout pub struct Bundle { pub [2]Packed rows; pub Plain normal; }
@c_layout pub struct Floats { pub f32 x; pub f32 y; pub f32 z; }
@c_layout pub struct Mixed { pub bool flag; pub i8 delta; pub f64 wide; }
"""

C_RECORDS = """
#include <stdint.h>
#include <stddef.h>
struct Plain { uint8_t tag; uint64_t value; };
struct __attribute__((packed)) Packed { uint8_t tag; uint64_t value; };
struct Bundle { struct Packed rows[2]; struct Plain normal; };
struct Floats { float x, y, z; };
struct Mixed { _Bool flag; int8_t delta; double wide; };
_Static_assert(sizeof(struct Plain)==16 && _Alignof(struct Plain)==8, "plain");
_Static_assert(sizeof(struct Packed)==9 && _Alignof(struct Packed)==1, "packed");
_Static_assert(sizeof(struct Bundle)==40 && offsetof(struct Bundle,normal)==24, "nested");
"""


def verify_section2_c_boundary(still, cc, work):
    (work / 'boundary.h').write_text("""
#include <stdint.h>
#include <stddef.h>

enum Kind { K_NEG = -2, K_ZERO, K_BIG = 3 };
typedef enum { AE_A = 1, AE_B = 5 } AnonE;
enum Big { B_VAL = 0x100000000ULL };

union Value {
    int32_t i;
    double d;
    uint8_t bytes[8];
};

struct Bits {
    unsigned a : 3;
    int b : 5;
    unsigned : 2;
    unsigned : 0;
    uint16_t c : 9;
    uint8_t d;
    float f;
};

struct __attribute__((packed)) PackedBits {
    unsigned low : 3;
    int signed_mid : 6;
};

struct __attribute__((aligned(32))) Aligned32 {
    uint32_t x;
};

struct OuterAligned {
    uint8_t tag;
    struct Aligned32 inner;
};

struct __attribute__((packed, aligned(32))) PackedAligned32 {
    uint8_t tag;
    uint64_t val;
};

struct FieldAligned {
    uint8_t head;
    __attribute__((aligned(16))) uint32_t body;
};

struct Flex { uint32_t len; uint8_t data[]; };
union OpaqueU;
union OpaqueU *c_opaque_u(void);
void __attribute__((preserve_most)) c_nondefault_fn(int x);
typedef void (__attribute__((preserve_most)) *NonDefaultCb)(int);
void c_takes_nondefault_cb(NonDefaultCb cb);
void c_takes_var_cb(void (*cb)(int, ...));

enum Kind c_enum_roundtrip(enum Kind k, AnonE a, enum Big b);
union Value c_union_roundtrip(union Value v, int mode);
struct Bits c_bits_roundtrip(struct Bits v);
struct PackedBits c_packed_bits_roundtrip(struct PackedBits v);
struct OuterAligned c_aligned_roundtrip(struct OuterAligned v);
struct PackedAligned32 c_packed_aligned_roundtrip(struct PackedAligned32 v);
struct FieldAligned c_field_aligned_roundtrip(struct FieldAligned v);
""")
    (work / 'boundary.c').write_text("""
#include "boundary.h"
_Static_assert(sizeof(union Value) == 8 && _Alignof(union Value) == 8, "union");
_Static_assert(sizeof(struct Aligned32) == 32 && _Alignof(struct Aligned32) == 32, "al32");
_Static_assert(sizeof(struct OuterAligned) == 64 && _Alignof(struct OuterAligned) == 32
               && offsetof(struct OuterAligned, inner) == 32, "outer_al");
_Static_assert(sizeof(struct PackedAligned32) == 32 && _Alignof(struct PackedAligned32) == 32
               && offsetof(struct PackedAligned32, val) == 1, "packed_al32");
_Static_assert(sizeof(struct FieldAligned) == 32 && _Alignof(struct FieldAligned) == 16
               && offsetof(struct FieldAligned, body) == 16, "field_al");

enum Kind c_enum_roundtrip(enum Kind k, AnonE a, enum Big b) {
    if (k != K_NEG || a != AE_B || b != B_VAL) return K_ZERO;
    return K_BIG;
}
union Value c_union_roundtrip(union Value v, int mode) {
    if (mode == 0) {
        union Value out = {0};
        out.d = (double)v.i + 0.5;
        return out;
    }
    union Value out = {0};
    out.i = (int32_t)(v.d * 2.0);
    return out;
}
struct Bits c_bits_roundtrip(struct Bits v) {
    if (v.a != 5 || v.b != -7 || v.c != 311 || v.d != 0xA5 || v.f != 2.5f) {
        v.a = 0;
        return v;
    }
    v.a = 6;
    v.b = -13;
    v.c = 409;
    v.d = 0x5A;
    v.f = 7.25f;
    return v;
}
struct PackedBits c_packed_bits_roundtrip(struct PackedBits v) {
    if (v.low != 7 || v.signed_mid != -19) {
        v.low = 0;
        return v;
    }
    v.low = 3;
    v.signed_mid = -32;
    return v;
}
struct OuterAligned c_aligned_roundtrip(struct OuterAligned v) {
    v.tag += 1;
    v.inner.x *= 3;
    return v;
}
struct PackedAligned32 c_packed_aligned_roundtrip(struct PackedAligned32 v) {
    v.tag += 2;
    v.val += 100;
    return v;
}
struct FieldAligned c_field_aligned_roundtrip(struct FieldAligned v) {
    v.head += 1;
    v.body += 42;
    return v;
}
""")
    for opt, name, diag in [
        ('--record', 'Flex', b'flexible array member'),
        ('--function', 'c_opaque_u', b'opaque C union'),
        ('--function', 'c_nondefault_fn', b'nondefault calling convention'),
        ('--function', 'c_takes_nondefault_cb', b'nondefault calling convention'),
        ('--function', 'c_takes_var_cb', b'variadic callbacks'),
    ]:
        bad = invoke([sys.executable, str(IMPORTER), 'boundary.h', opt, name], work, 45)
        assert bad.returncode == 1 and diag in bad.stderr, (opt, name, bad)

    generated = run([
        sys.executable, IMPORTER, 'boundary.h',
        '--function', 'c_enum_roundtrip',
        '--function', 'c_union_roundtrip',
        '--function', 'c_bits_roundtrip',
        '--function', 'c_packed_bits_roundtrip',
        '--function', 'c_aligned_roundtrip',
        '--function', 'c_packed_aligned_roundtrip',
        '--function', 'c_field_aligned_roundtrip',
    ], work)
    (work / 'boundary-bindings.wky').write_bytes(generated)
    run([cc, '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-c', 'boundary.c', '-o', 'boundary.o'], work)
    (work / 'boundary-test.wky').write_text("""
import "boundary-bindings.wky";

OuterAligned g_outer = {tag: 9, inner: Aligned32{x: 11}};

fn main() {
    Value u = Value{i: 21};
    Bits b = {};
    b.set_a(5);
    b.set_b(-7);
    b.set_c(311);
    b.set_d(165);
    unsafe { b.set_f(2.5); }
    PackedBits pb = {};
    pb.set_low(7);
    pb.set_signed_mid(-19);
    PackedAligned32 pa = {tag: 4, val: 55};
    FieldAligned fa = {};
    fa.set_head(7);
    fa.set_body(10);
    unsafe {
        if (c_enum_roundtrip(K_NEG, AE_B, B_VAL) != K_BIG) { return 1; }
        Value u2 = c_union_roundtrip(u, 0);
        if (u2.get_d() != 21.5 || offsetof(Value, i) != 0 || offsetof(Value, d) != 0) { return 2; }
        Value u3 = c_union_roundtrip(Value{d: 12.5}, 1);
        if (u3.get_i() != 25 || sizeof(Value) != 8 || alignof(Value) != 8) { return 3; }
        Bits b2 = c_bits_roundtrip(b);
        if (b2.get_a() != 6 || b2.get_b() != -13 || b2.get_c() != 409 || b2.get_d() != 90 || b2.get_f() != 7.25) { return 4; }
        PackedBits pb2 = c_packed_bits_roundtrip(pb);
        if (pb2.get_low() != 3 || pb2.get_signed_mid() != -32) { return 5; }
        if (sizeof(Aligned32) != 32 || alignof(Aligned32) != 32
            || sizeof(OuterAligned) != 64 || alignof(OuterAligned) != 32
            || offsetof(OuterAligned, inner) != 32) { return 6; }
        if (sizeof(PackedAligned32) != 32 || alignof(PackedAligned32) != 32
            || offsetof(PackedAligned32, val) != 1) { return 7; }
        if (sizeof(FieldAligned) != 32 || alignof(FieldAligned) != 16) { return 8; }
        OuterAligned o2 = c_aligned_roundtrip(g_outer);
        if (o2.tag != 10 || o2.inner.x != 33) { return 9; }
        PackedAligned32 pa2 = c_packed_aligned_roundtrip(pa);
        if (pa2.tag != 6 || pa2.val != 155) { return 10; }
        FieldAligned fa2 = c_field_aligned_roundtrip(fa);
        if (fa2.get_head() != 8 || fa2.get_body() != 52) { return 11; }
        // Verify real stack/global alignment for @align(32).
        if ((((u64)&g_outer) & 31) != 0) { return 12; }
        OuterAligned local_o = {tag: 1, inner: Aligned32{x: 2}};
        if ((((u64)&local_o) & 31) != 0) { return 13; }
    }
    return 0;
}
""")
    for level in (0, 2, 3):
        run([still, f'-O{level}', 'boundary-test.wky', '--link-object', 'boundary.o', '-o', 'boundary-test'], work)
        assert not run([work / 'boundary-test'], work), level

    (work / 'safe-union.wky').write_text("""
@c_layout @c_union struct U { i32 i; f64 d; }
fn main() { U u = {i: 1}; return u.i; }
""")
    rejected = invoke([str(still), '--check', 'safe-union.wky'], work, 45)
    assert rejected.returncode == 1 and b'accessing a C union member' in rejected.stderr, rejected

    # Verify --emit-cpp-header facade + union + @align(32) exports.
    (work / 'facade-export.wky').write_text("""
@c_layout @c_union pub struct Word { pub i32 i; pub f32 f; }
@c_layout @align(32) pub struct Wide { pub u32 x; }
@c_abi pub fn Word wky_flip(Word w, bool as_float) {
    unsafe {
        if (as_float) { return Word{f: (f32)w.i + 0.5}; }
        return Word{i: (i32)w.f * 2};
    }
}
@c_abi pub fn Wide wky_bump_wide(Wide w, u32 delta) {
    return Wide{x: w.x + delta};
}
""")
    run([still, '-O2', '-g', '-c', 'facade-export.wky',
         '--emit-c-header', 'facade.h', '--emit-cpp-header', 'facade.hpp',
         '-o', 'facade-export.o'], work)
    (work / 'facade-user.c').write_text("""
#include "facade.h"
int main(void) {
    union Word w = {0};
    w.i = 4;
    union Word r = wky_flip(w, 1);
    struct Wide x = {7};
    return !(r.f == 4.5f && wky_bump_wide(x, 5).x == 12);
}
""")
    (work / 'facade-user.cpp').write_text("""
#include "facade.hpp"
int main() {
    wky::Word w{};
    w.f = 6.0f;
    wky::Word r = wky::wky_flip(w, false);
    wky::Wide x{9};
    return !(r.i == 12 && wky::wky_bump_wide(x, 3).x == 12 && alignof(wky::Wide) == 32);
}
""")
    run([cc, *target_flags(work), '-std=c11', '-Wall', '-Wextra', '-Werror',
         'facade-user.c', 'facade-export.o', '-lm', '-pthread', '-o', 'facade-c'], work)
    assert not run([work / 'facade-c'], work)
    cxx = os.environ.get('CXX', 'clang++')
    run([cxx, *target_flags(work), '-std=c++17', '-Wall', '-Wextra', '-Werror',
         'facade-user.cpp', 'facade-export.o', '-lm', '-pthread', '-o', 'facade-cpp'], work)
    assert not run([work / 'facade-cpp'], work)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('still', type=Path)
    args = parser.parse_args()
    still = args.still.resolve()
    cc = os.environ.get('CC', 'clang')
    with tempfile.TemporaryDirectory(prefix='still-c-layout-') as name:
        work = Path(name)
        (work / 'fill.c').write_text(C_RECORDS + """
uint64_t c_read(struct Bundle *record) {
    return record->rows[0].value + record->rows[1].value + record->normal.value;
}
struct Bundle c_adjust(struct Bundle record, int8_t delta, struct Packed packed, struct Mixed mixed) {
    record.normal.value += (int64_t)delta + mixed.delta;
    record.rows[0] = packed;
    record.rows[1].tag = mixed.flag;
    return record;
}
struct Floats c_floats(struct Floats in, float scale) {
    return (struct Floats){in.x * scale, in.y * scale, in.z * scale};
}
""")
        run([cc, '-std=c11', '-O2', '-c', 'fill.c', '-o', 'fill.o'], work)
        (work / 'read.wky').write_text(RECORDS + """
extern "c" fn u64 c_read(Bundle* value);
extern "c" fn Bundle c_adjust(Bundle record, i8 delta, Packed packed, Mixed mixed);
extern "c" fn Floats c_floats(Floats value, f32 scale);
Bundle record = {rows:{Packed{tag:1,value:8},Packed{tag:2,value:13}},normal:Plain{tag:3,value:21}};
fn main() {
    u64 sum;
    Bundle result;
    Floats floats;
    unsafe {
        sum=c_read(&record);
        result=c_adjust(record, delta: -2, packed: Packed{tag:4,value:34}, mixed: Mixed{flag:true,delta:-3,wide:0.0});
        floats=c_floats(Floats{x:2.0,y:3.0,z:4.0}, 2.0);
    }
    println("{sum} {sizeof(Bundle)} {alignof(Plain)} {alignof(Packed)} {offsetof(Bundle, normal)}");
    return result.normal.value == 16 && result.rows[0].value == 34 && result.rows[1].tag == 1
        && record.rows[0].value == 8 && floats.x == 4.0 && floats.y == 6.0 && floats.z == 8.0 ? 0 : 1;
}
""")
        (work / 'export.wky').write_text(RECORDS + """
pub unsafe fn u64 whisky_read(Bundle* record) {
    record.rows[0].value += 1;
    return record.rows[0].value + record.rows[1].value + record.normal.value;
}
@c_abi pub fn Bundle whisky_adjust(Bundle record, Packed packed, i8 delta) {
    record.normal.value -= (u64)(-(i32)delta);
    record.rows[0] = packed;
    return record;
}
@c_abi pub fn Floats whisky_floats(Floats input, f32 scale) {
    return Floats{x:input.x * scale,y:input.y * scale,z:input.z * scale};
}
@c_abi pub fn Mixed whisky_mixed(Mixed input, bool flag) {
    return Mixed{flag:flag,delta:input.delta,wide:input.wide};
}
fn Plain init_native_state() { return Plain{tag:1,value:31}; }
Plain native_state = init_native_state();
@c_abi pub fn Plain whisky_state() {
    native_state.value += 1;
    return native_state;
}
""")
        (work / 'consumer.c').write_text(C_RECORDS + """
extern uint64_t whisky_read(struct Bundle *);
extern struct Bundle whisky_adjust(struct Bundle, struct Packed, int8_t);
extern struct Floats whisky_floats(struct Floats, float);
extern struct Mixed whisky_mixed(struct Mixed, _Bool);
extern struct Plain whisky_state(void);
int main(void) {
    struct Bundle value={.rows={{1,8},{2,13}},.normal={3,21}};
    if (whisky_read(&value)!=43 || value.rows[0].value!=9) return 1;
    struct Bundle adjusted = whisky_adjust(value, (struct Packed){3,34}, -5);
    struct Floats floats = whisky_floats((struct Floats){2,3,4}, 2);
    struct Mixed mixed = whisky_mixed((struct Mixed){0,-5,3.5}, 1);
    if (whisky_state().value != 32 || whisky_state().value != 33) return 1;
    return adjusted.normal.value==16 && adjusted.rows[0].value==34
        && value.normal.value==21 && floats.x==4 && floats.y==6 && floats.z==8
        && mixed.flag && mixed.delta==-5 && mixed.wide==3.5 ? 0 : 1;
}
""")
        (work / 'consumer.cpp').write_text("""
#include <cstddef>
#include <cstdint>
struct Plain { uint8_t tag; uint64_t value; };
struct __attribute__((packed)) Packed { uint8_t tag; uint64_t value; };
struct Bundle { Packed rows[2]; Plain normal; };
static_assert(offsetof(Bundle, normal)==24 && sizeof(Bundle)==40);
extern "C" uint64_t whisky_read(Bundle *);
extern "C" Bundle whisky_adjust(Bundle, Packed, int8_t);
int main() {
    Bundle value{{{1,8},{2,13}}, {3,21}};
    if (whisky_read(&value)!=43 || value.rows[0].value!=9) return 1;
    return whisky_adjust(value, {3,34}, -5).normal.value==16 ? 0 : 1;
}
""")
        for opt in (0, 3):
            run([still, f'-O{opt}', 'read.wky', '--link-object', 'fill.o', '-o', 'read'], work)
            output = run([work / 'read'], work)
            assert output == b'42 40 8 1 24\n', output
            run([still, f'-O{opt}', '-g', '-c', 'export.wky'], work)
            run([cc, *target_flags(work), '-std=c11', '-O2', 'consumer.c', 'output.o', '-lm', '-pthread', '-o', 'consumer'], work)
            assert run([work / 'consumer'], work) == b''
        run([still, '-O3', '-c', '-o', 'records.o', '--emit-c-header', 'records.h', 'export.wky'], work)
        assert (work / 'records.o').is_file()
        (work / 'generated.c').write_text("""
#include "records.h"
int main(void) {
    struct Floats value = {2,3,4};
    return whisky_floats(value, 3).z == 12 ? 0 : 1;
}
""")
        run([cc, *target_flags(work), '-std=c11', 'generated.c', 'records.o', '-lm', '-pthread', '-o', 'generated'], work)
        assert run([work / 'generated'], work) == b''
        run([cc, *target_flags(work), '-x', 'c++', '-std=c++17', '-c', 'generated.c', '-o', 'generated.o'], work)
        run([cc, *target_flags(work), 'generated.o', 'records.o', '-lm', '-pthread', '-o', 'generated-cpp'], work)
        assert run([work / 'generated-cpp'], work) == b''
        run([still, '-O3', '--static-library', '-o', 'librecords.a', 'export.wky'], work)
        run([cc, *target_flags(work), 'consumer.c', 'librecords.a', '-lm', '-pthread', '-o', 'archive-user'], work)
        assert run([work / 'archive-user'], work) == b''
        (work / 'archive.wky').write_text("""
@c_layout struct Plain { u8 tag; u64 value; }
extern "c" fn Plain whisky_state();
fn main() { unsafe { return whisky_state().value == 32 ? 0 : 1; } }
""")
        run([still, 'archive.wky', '-L', '.', '-lrecords', '-o', 'whisky-archive-user'], work)
        assert run([work / 'whisky-archive-user'], work) == b''
        library = 'librecords.dylib' if sys.platform == 'darwin' else 'librecords.so'
        run([still, '-O3', '--shared', '-o', str(work / library), 'export.wky'], work)
        run([cc, *target_flags(work), 'consumer.c', str(work / library), '-lm', '-pthread', '-o', 'shared-user'], work)
        assert run([work / 'shared-user'], work) == b''
        run([still, '-O0', '--emit-hash', '-c', 'export.wky'], work)
        first_bitcode = (work / 'output.bc').read_bytes()
        run([still, '-O0', '--emit-hash', '-c', 'export.wky'], work)
        assert first_bitcode == (work / 'output.bc').read_bytes()
        run([cc, '-x', 'c++', '-std=c++17', '-c', 'consumer.cpp', '-o', 'cpp.o'], work)
        run([cc, *target_flags(work), 'cpp.o', 'output.o', '-lm', '-pthread', '-o', 'cpp-consumer'], work)
        assert run([work / 'cpp-consumer'], work) == b''
        verify_header_import(still, cc, work)
        verify_opaque_record(still, cc, work)
        verify_check_mode(still, work)
        verify_section2_c_boundary(still, cc, work)
        print('C and C++ record layouts passed across native links')


if __name__ == '__main__':
    main()
