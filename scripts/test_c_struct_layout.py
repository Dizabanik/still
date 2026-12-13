#!/usr/bin/env python3
"""Exercise C and Whisky record layout in both directions across a native link."""
import argparse
import os
import re
import sys
from pathlib import Path
import tempfile

from test_support import invoke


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


RECORDS = """
@c_layout pub struct Plain { pub u8 tag; pub u64 value; }
@c_layout @packed pub struct Packed { pub u8 tag; pub u64 value; }
@c_layout pub struct Bundle { pub [2]Packed rows; pub Plain normal; }
"""

C_RECORDS = """
#include <stdint.h>
#include <stddef.h>
struct Plain { uint8_t tag; uint64_t value; };
struct __attribute__((packed)) Packed { uint8_t tag; uint64_t value; };
struct Bundle { struct Packed rows[2]; struct Plain normal; };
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
""")
        run([cc, '-std=c11', '-O2', '-c', 'fill.c', '-o', 'fill.o'], work)
        (work / 'read.wky').write_text(RECORDS + """
extern "c" fn u64 c_read(Bundle* value);
Bundle record = {rows:{Packed{tag:1,value:8},Packed{tag:2,value:13}},normal:Plain{tag:3,value:21}};
fn main() {
    u64 sum;
    unsafe { sum=c_read(&record); }
    println("{sum} {sizeof(Bundle)} {alignof(Plain)} {alignof(Packed)} {offsetof(Bundle, normal)}");
    return 0;
}
""")
        (work / 'export.wky').write_text(RECORDS + """
pub unsafe fn u64 whisky_read(Bundle* record) {
    record.rows[0].value += 1;
    return record.rows[0].value + record.rows[1].value + record.normal.value;
}
""")
        (work / 'consumer.c').write_text(C_RECORDS + """
extern uint64_t whisky_read(struct Bundle *);
int main(void) {
    struct Bundle value={.rows={{1,8},{2,13}},.normal={3,21}};
    return whisky_read(&value)==43 && value.rows[0].value==9 ? 0 : 1;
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
int main() {
    Bundle value{{{1,8},{2,13}}, {3,21}};
    return whisky_read(&value)==43 && value.rows[0].value==9 ? 0 : 1;
}
""")
        for opt in (0, 3):
            run([still, f'-O{opt}', 'read.wky', '--link-object', 'fill.o', '-o', 'read'], work)
            output = run([work / 'read'], work)
            assert output == b'42 40 8 1 24\n', output
            run([still, f'-O{opt}', '-c', 'export.wky'], work)
            run([cc, *target_flags(work), '-std=c11', '-O2', 'consumer.c', 'output.o', '-lm', '-pthread', '-o', 'consumer'], work)
            assert run([work / 'consumer'], work) == b''
        run([cc, '-x', 'c++', '-std=c++17', '-c', 'consumer.cpp', '-o', 'cpp.o'], work)
        run([cc, *target_flags(work), 'cpp.o', 'output.o', '-lm', '-pthread', '-o', 'cpp-consumer'], work)
        assert run([work / 'cpp-consumer'], work) == b''
        print('C and C++ record layouts passed across native links')


if __name__ == '__main__':
    main()
