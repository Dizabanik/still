#!/usr/bin/env python3
"""Exercise named imports from outside the source tree."""

from pathlib import Path
import sys
import tempfile

from test_support import invoke


def main():
    still = Path(sys.argv[1]).resolve()
    root = Path(__file__).resolve().parent.parent

    with tempfile.TemporaryDirectory(prefix="whisky-imports-") as directory:
        work = Path(directory)

        def compile_source(name, source, check=False):
            path = work / f"{name}.wky"
            path.write_text(source)
            flags = ["--check"] if check else []
            return invoke([str(still), *flags, str(path)], work)

        positive = """
import std.json as js;
from std.json import json_as_i64 as number, json_err as parse_error;
import std.math;
from std.math import PI as pi;
import std.vec as vectors;
import std.os as host;

fn bool is_trailing(parse_error error) {
    return match error { js.json_err.trailing_bytes => true, else => false };
}

pub fn i32 main() {
    if (host.os_pid() == 0) { return 5; }
    js.json_doc doc = match js.json_parse("42") {
        ok(value) => move(value),
        err(_) => { return 1; }
    };
    i64 value = match number(doc, doc.root) {
        ok(parsed) => parsed,
        err(_) => { return 2; }
    };
    vec<i64> values = vectors.with_capacity(1);
    values.push(value);
    option<ref<i64>> first = vectors.get(values, 0);
    return match first {
        some(v) => (*v == 42 && pi == std.math.PI) ? 0 : 3,
        none() => 4
    };
}
"""
        assert (built := compile_source("named", positive)).returncode == 0, built
        assert (ran := invoke([str(work / "named")], work)).returncode == 0, ran

        mixed = f"""
import "{root / 'lib/std/json.wky'}";
import std.json;
pub fn i32 main() {{
    return match std.json.json_parse("true") {{ ok(_) => 0, err(_) => 1 }};
}}
"""
        assert (built := compile_source("mixed", mixed)).returncode == 0, built
        assert (ran := invoke([str(work / "mixed")], work)).returncode == 0, ran

        (work / "helper.wky").write_text("""
import std.json as helper_json;
pub fn bool can_parse(str input) {
    return match helper_json.json_parse(input) { ok(_) => true, err(_) => false };
}
""")
        assert (built := compile_source("local_dependency", """
import "helper.wky";
pub fn i32 main() { return can_parse("null") ? 0 : 1; }
""")).returncode == 0, built
        assert (ran := invoke([str(work / "local_dependency")], work)).returncode == 0, ran

        cases = {
            "missing_module": ("import std.does_not_exist;", b"unknown module"),
            "missing_member": ("from std.json import does_not_exist;", b"no public member"),
            "wrong_module": ('import std.math as math; pub fn i32 main() { _ = math.json_parse("null"); return 0; }',
                             b"no public member"),
            "private_member": ("from std.json import jp_parse_number;", b"no public member"),
            "alias_only": ('import std.json as js; pub fn i32 main() { _ = json_parse("null"); return 0; }',
                           b"needs a qualified or selective import"),
            "select_only": ("from std.json import json_err; pub fn i32 main() { json_doc d; return 0; }",
                            b"needs a qualified or selective import"),
            "file_scope": ('import "helper.wky"; pub fn i32 main() { _ = helper_json.json_parse("null"); return 0; }',
                           b"helper_json"),
            "conflicting_alias": ("import std.json as j; import std.math as j;", b"conflicting import binding"),
        }
        for name, (source, message) in cases.items():
            failure = compile_source(name, source, check=True)
            assert failure.returncode == 1 and message in failure.stderr, (name, failure)

    print("PASS named, aliased, selective, and quoted imports")


if __name__ == "__main__":
    main()
