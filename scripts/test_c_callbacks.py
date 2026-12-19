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
        ("fn main() { callback<i16, i32> f = 0; }", b"32/64-bit C scalars"),
        ("fn void takes(callback<i32, i32> f) {} fn main() { [1]i32 buffer = {1}; takes(buffer); }",
         b"matching signatures"),
        ("fn main() { callback<i32, i32> f = 0; callback<i64, i32> g = 0; let h = true ? f : g; }",
         b"callback branches require matching signatures"),
        ("fn main() { i32 local = 1; callback<void, i32*> f = 0; unsafe { f(&local); } }",
         b"local address may escape through <indirect call>"),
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("still", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="still-c-callbacks-") as directory:
        verify(args.still.resolve(), os.environ.get("CC", "clang"), Path(directory))


if __name__ == "__main__":
    main()
