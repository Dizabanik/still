#!/usr/bin/env python3
"""Verify that the default driver checks and builds Whisky through MIR."""

import argparse
from pathlib import Path
import tempfile

from test_support import invoke


REMOVED_FEATURES = {
    "cooperative_channel": (
        "pub fn main() -> i32 { chan<i32> queue = make_chan(1); return 0; }",
        b"legacy `chan<T>` type has been removed",
    ),
    "descriptor_view": (
        "pub fn main() -> i32 { owner<i32> a = own(1); auto v = ref_of(a); return 0; }",
        b"legacy builtin 'ref_of' has been removed",
    ),
    "dynamic_interface": (
        """interface Read { fn i32 get(self*); }
struct Cell { i32 number; }
impl Cell : Read { fn i32 get(self*) { return self.number; } }
fn i32 get_value(dyn<Read> value) { return value.get(); }
pub fn main() -> i32 { return 0; }
""",
        b"legacy dynamic `dyn<I>`/`view<I>` interface types have been removed",
    ),
    "native_resource": (
        "pub fn main() -> i32 { resource item; return 0; }",
        b"descriptor types have been removed",
    ),
    "legacy_error_handler": (
        "pub fn main() -> i32 { filter { press e = 1; } dregs (e) {} return 0; }",
        b"legacy `filter`/`press` error syntax has been removed",
    ),
}

AGGREGATE_MISMATCHES = {
    "array_argument": (
        """fn void accept(mut [4]i64 values) { }
pub fn i32 main() { [2]i64 values = {1, 2}; accept(mut values); return 0; }""",
        b"fixed array length and element type must match",
    ),
    "array_element": (
        "fn [2]i64 convert([2]i32 values) { return values; }",
        b"fixed array length and element type must match",
    ),
    "array_extent": (
        """fn void accept([2][3]i32 values) { }
pub fn i32 main() { [3][2]i32 values = {}; accept(values); return 0; }""",
        b"fixed array length and element type must match",
    ),
    "slice_to_array": (
        "fn void convert([]u8 source) { [4]u8 bytes = source; }",
        b"fixed array length and element type must match",
    ),
    "vec_element": (
        """fn void accept(vec<i64> values) { }
pub fn i32 main() { vec<i32> values = vec_new(); accept(values); return 0; }""",
        b"container type and element type must match",
    ),
    "owner_element": (
        """fn void accept(take owner<i64> values) { }
pub fn i32 main() { owner<i32> values = own(2); accept(take values); return 0; }""",
        b"container type and element type must match",
    ),
    "option_payload": (
        "fn option<[4]u8> convert([2]u8 value) { return some(value); }",
        b"fixed array length and element type must match",
    ),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("still", type=Path)
    still = parser.parse_args().still.resolve()

    with tempfile.TemporaryDirectory(prefix="still-mir-default-") as directory:
        work = Path(directory)
        source = work / "sum.wky"
        source.write_text(
            """pub fn main() -> i32 {
    vec<i32> values = vec_new();
    vec_push(values, 20);
    vec_push(values, 22);
    return values[0] + values[1];
}
"""
        )
        checked = invoke([str(still), "--check", str(source)], work)
        assert checked.returncode == 0, checked
        assert set(work.iterdir()) == {source}, list(work.iterdir())

        # A plain source build must use MIR. The vector operations are
        # executable MIR operations and this command supplies no MIR flag.
        built = invoke([str(still), str(source)], work)
        assert built.returncode == 0, built
        ran = invoke([str(source.with_suffix(""))], work)
        assert (ran.returncode, ran.stdout, ran.stderr) == (42, b"", b""), ran

        rejected = work / "moved.wky"
        rejected.write_text(
            """pub fn main() -> i32 {
    owner<i32> first = own(1);
    owner<i32> second = move(first);
    return first[0];
}
"""
        )
        for flags in ([], ["--check"]):
            failure = invoke([str(still), *flags, str(rejected)], work)
            assert failure.returncode == 1, failure
            assert b"owner has already been moved or freed" in failure.stderr, failure
        assert not rejected.with_suffix("").exists()

        contracted = work / "bad-contract.wky"
        contracted.write_text(
            """@boundary
@ensures(ret == input)
pub fn changed(u32 input) -> u32 {
    return 0;
}
"""
        )
        failure = invoke([str(still), "-c", str(contracted)], work)
        assert failure.returncode == 1, failure
        assert b"postcondition @ensures(ret == input)" in failure.stderr, failure

        conversion = work / "narrow.wky"
        body = "@no_abort\npub fn narrow(i32 x) -> i8 { return (i8)x; }\n"
        conversion.write_text(body)
        command = [str(still), "--verify-contracts", "--check", str(conversion)]
        failure = invoke(command, work)
        assert failure.returncode == 1 and b"checked numeric conversion may fail" in failure.stderr, failure
        conversion.write_text("@requires(x >= 0 && x <= 127)\n" + body)
        checked = invoke(command, work)
        assert checked.returncode == 0, checked

        for name, (body, diagnostic) in REMOVED_FEATURES.items():
            fixture = work / f"{name}.wky"
            fixture.write_text(body)
            failure = invoke([str(still), "--check", str(fixture)], work)
            assert failure.returncode == 1 and diagnostic in failure.stderr, failure

        for name, (body, diagnostic) in AGGREGATE_MISMATCHES.items():
            fixture = work / f"{name}.wky"
            fixture.write_text(body)
            for flags in ([], ["--verify-contracts", "--no-vc-cache"]):
                failure = invoke([str(still), *flags, "--check", str(fixture)], work)
                assert failure.returncode == 1 and diagnostic in failure.stderr, (name, failure)

    print("PASS default MIR build, check-only ownership validation, and automatic contracts")


if __name__ == "__main__":
    main()
