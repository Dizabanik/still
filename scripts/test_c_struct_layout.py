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
            ('packet.h', '--record', 'Bits', b'ordinary layout'),
            ('packet.hpp', '--function', 'cpp_only', b'no global C-linkage function')]:
        rejected = invoke([sys.executable, str(IMPORTER), path, option, name, '-o', 'invalid.wky'], work, 45)
        assert rejected.returncode == 1 and diagnostic in rejected.stderr, rejected
        assert not (work / 'invalid.wky').exists()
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
        print('C and C++ record layouts passed across native links')


if __name__ == '__main__':
    main()
