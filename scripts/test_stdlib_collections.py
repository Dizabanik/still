#!/usr/bin/env python3
"""Exercise vector ownership, comparison sorts, and static comparator dispatch."""
import argparse
from pathlib import Path
import tempfile

from test_support import invoke


VECTOR = """\
import std.vec;
import std.vec;
import std.algo;

i32 drops;
struct Ticket { i32 id; }
impl Ticket { @destroy fn void finish(self*) { drops += self.id; } }

fn main() {
    vec<i64> values = std.vec.with_capacity(4);
    println("{values.empty()} {values.len()} {values.capacity()}");
    println("{match values.pop() { Some(value) => value, None => -1 }}");
    values.push(65537);
    values.push(-7);
    println("{match values.get(-1) { Some(value) => *value, None => 0 }}");
    println("{match values.get(0) { Some(value) => *value, None => 0 }}");
    println("{values.try_reserve(-1)} {values.try_reserve(9223372036854775807)} {values.capacity()}");
    values.reserve(9);
    println("{values.len()} {values.capacity()} {values[0]}");
    for (i64 i = 0; i < 31; i += 1) { values.push(i); }
    std.algo.sort(mut values);
    println("{values.len()} {std.algo.lower_bound(values.view(), (i64)10)} {values[0]}");
    {
        vec<Ticket> tickets = std.vec.with_capacity(1);
        Ticket first = {id: 2};
        tickets.push(take first);
        tickets.push(Ticket{id: 3});
        tickets.reserve(32);
        auto last = tickets.pop();
        match move(last) { Some(value) => { release(value); }, None => {}, }
    }
    println("{drops}");
    return 0;
}
"""

SORTS = """\
import std.vec;
import std.algo;

fn i64 input(i32 id) {
    str text = std.process.arg_at(id);
    i64 value = 0;
    for (i64 i = 0; i < text.len; i += 1) { value = value * 10 + (i64)text[i] - 48; }
    return value;
}

fn main() {
    i64 length = input(1);
    i64 pattern = input(2);
    i64 algorithm = input(3);
    vec<i64> values = std.vec.with_capacity(length);
    for (i64 i = 0; i < length; i += 1) {
        i64 value = (i * 331) % 691 - 345;
        if (pattern == 1) { value = i; }
        else if (pattern == 2) { value = length - i; }
        else if (pattern == 3) { value = i % 4; }
        else if (pattern == 4) { value = 1; }
        else if (pattern == 5) { value = i % 2 == 0 ? 9223372036854775807 : -9223372036854775807; }
        values.push(value);
    }
    if (algorithm == 0) { std.algo.sort(mut values); }
    else if (algorithm == 1) { std.algo.quicksort(mut values); }
    else if (algorithm == 2) { std.algo.heapsort(mut values); }
    else if (algorithm == 3) { std.algo.insertionsort(mut values); }
    else { std.algo.mergesort(mut values); }
    for (i64 i = 0; i < values.len(); i += 1) { println("{values[i]}"); }
    return 0;
}
"""

RECORDS = """\
import std.vec;
import std.algo;

struct Record { i32 key; i32 sequence; }
impl Record {
    pub fn bool self_lt(self, Record other) { return self.key < other.key; }
}

struct ByKey { bool descending; }
impl ByKey {
    pub fn bool before(self, ref<Record> left, ref<Record> right) {
        return self.descending ? left.key > right.key : left.key < right.key;
    }
}

struct WideRecord { i64 key; i64 sequence; i64 first; i64 second; }
impl WideRecord {
    pub fn bool self_lt(self, WideRecord other) { return self.key < other.key; }
}

fn main() {
    [4]Record records = {Record{key: 4, sequence: 0}, Record{key: 2, sequence: 1},
                         Record{key: 2, sequence: 2}, Record{key: 0, sequence: 3}};
    std.algo.sort(mut records);
    println("{records[0].key} {records[3].key}");
    vec<Record> larger = std.vec.with_capacity(73);
    for (i32 i = 0; i < 73; i += 1) { larger.push(Record{key: i % 3, sequence: i}); }
    std.algo.mergesort_by(mut larger, ByKey{descending: true});
    for (i64 i = 0; i < larger.len(); i += 1) {
        println("{larger[i].key} {larger[i].sequence}");
    }
    vec<WideRecord> wide = std.vec.with_capacity(89);
    for (i64 i = 0; i < 89; i += 1) {
        wide.push(WideRecord{key: (i * 37) % 89, sequence: i, first: 3 * i, second: -i});
    }
    std.algo.sort(mut wide);
    for (i64 i = 0; i < wide.len(); i += 1) {
        WideRecord item = wide[i];
        if (item.key != i || item.key != (item.sequence * 37) % 89 ||
            item.first != 3 * item.sequence || item.second != -item.sequence) { return 1; }
    }
    return 0;
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("still", type=Path)
    compiler = str(parser.parse_args().still.resolve())
    with tempfile.TemporaryDirectory(prefix="wky-stdlib-") as directory:
        work = Path(directory)

        def compile_fixture(name, source, level):
            fixture = work / f"{name}.wky"
            fixture.write_text(source)
            executable = work / name
            result = invoke([compiler, f"-O{level}", str(fixture), "-o", str(executable)], work)
            assert result.returncode == 0, (name, level, result.stderr.decode())
            return str(executable)

        def check_run(program, arguments, expected):
            result = invoke([program, *map(str, arguments)], work)
            assert (result.returncode, result.stdout, result.stderr) == (0, expected, b""), result

        for level in (0, 2, 3):
            check_run(compile_fixture("vector", VECTOR, level), (),
                      b"true 0 4\n-1\n0\n65537\nfalse false 4\n2 9 65537\n33 11 -7\n5\n")
            sorted_records = sorted(((i % 3, i) for i in range(73)), key=lambda row: -row[0])
            expected = "0 4\n" + "".join(f"{key} {sequence}\n" for key, sequence in sorted_records)
            check_run(compile_fixture("record", RECORDS, level), (), expected.encode())
            program = compile_fixture("sort", SORTS, level)
            cases = [(count, 0) for count in (0, 1, 23, 24, 25, 47, 48, 49, 95, 96, 97)]
            cases += [(193, pattern) for pattern in range(6)]
            for count, pattern in cases:
                model = [((i * 331) % 691 - 345, i, count - i, i % 4, 1,
                          (2**63 - 1) * (1 if i % 2 == 0 else -1))[pattern]
                         for i in range(count)]
                expected = "".join(f"{x}\n" for x in sorted(model)).encode()
                for algorithm in range(5):
                    check_run(program, (count, pattern, algorithm), expected)

        rejected = [
            ("Vec<i32> v = vec_new();", "error"),
            ("vec(i32) v = vec_new();", "error"),
            ("const vec<i32> v = std.vec.new(); v.push(1);", "immutable binding or view"),
            ("[2]i32 a = {}; vec_push(a, 42);", "requires a vec"),
            ("vec<i32> v = std.vec.new(); v.push(1); auto borrowed = v.get(0);"
             " v.reserve(100); return match borrowed {Some(x) => *x, None => 0};", "holds read-only origin"),
            ("vec<i32> v = std.vec.new(); v.push(1); auto borrowed = v.view();"
             " std.algo.sort(mut v); return borrowed[0];", "holds read-only origin"),
            ("vec<i32> v = std.vec.new(); v.push(1); auto borrowed = v.view();"
             " v.pop(); return borrowed[0];", "holds read-only origin"),
            ("vec<i32> v = std.vec.new(); v.push(v[0]);", "overlapping its target"),
            ("vec<owner<i32>> v = std.vec.new(); v.push(own(1));"
             " std.algo.sort(mut v);", "copyable element types"),
        ]
        for body, diagnostic in rejected:
            fixture = work / "reject.wky"
            fixture.write_text(f"import std.vec;\nimport std.algo;\nfn main() {{ {body} return 0; }}")
            result = invoke([compiler, "--check", str(fixture)], work)
            assert result.returncode == 1 and diagnostic.encode() in result.stderr, (body, result)

        for declaration, diagnostic in [
            ("fn void f(vec<i32> v) { vec_push(v, 42); }", "immutable binding or view"),
            ("@noalloc fn void f(mut vec<i32> v) { v.try_reserve(42); }", "allocates heap memory"),
            ("fn option<ref<i32>> f() { vec<i32> v = std.vec.new(); return v.get(0); }", "returned view"),
        ]:
            fixture = work / "reject.wky"
            fixture.write_text("import std.vec;\n" + declaration)
            result = invoke([compiler, "--check", str(fixture)], work)
            assert result.returncode == 1 and diagnostic.encode() in result.stderr, result

    print("PASS collections, sorts, and borrow and ownership rejections at MIR boundaries")


if __name__ == "__main__":
    main()
