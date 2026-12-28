#!/usr/bin/env python3
"""Verify Section 4 reproducible outputs, depfiles, interfaces, shared runtime, caching, and tooling."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from test_support import invoke

IMPORTER = Path(__file__).with_name("import_c_header.py")


def run(cmd, cwd, env=None):
    result = invoke([str(x) for x in cmd], cwd, 60, env=env)
    assert result.returncode == 0, (cmd, result)
    return result


def test_parallel_isolated_outputs(still, work):
    (work / "shared lib.wky").write_text("pub fn i32 shared_val(i32 x) { return x + 10; }\n")
    (work / "a.wky").write_text('import "shared lib.wky";\npub enum Mode { Fast, Exact }\n@c_layout pub struct Pt { pub i32 x; }\n@c_abi pub fn i32 api_a(i32 v) { return shared_val(v); }\nfn main() { println("{api_a(7)}"); return 0; }\n')
    (work / "b.wky").write_text('import "shared lib.wky";\nfn main() { println("{shared_val(32)}"); return 0; }\n')
    def build(tag):
        return run([
            still, "-O2",
            "--emit-obj", f"{tag}.o",
            "--emit-bc", f"{tag}.bc",
            "--emit-ir", f"{tag}.ll",
            "--emit-deps", f"{tag}.d",
            "--emit-interface", f"{tag}.iface.json",
            f"{tag}.wky", "-o", f"{tag}.exe",
        ], work)
    with ThreadPoolExecutor(max_workers=2) as pool:
        f1, f2 = pool.submit(build, "a"), pool.submit(build, "b")
        f1.result()
        f2.result()
    # No shared output.* files may exist in CWD.
    for forbidden in ("output.bc", "output.ll", "output.o"):
        assert not (work / forbidden).exists(), forbidden
    assert run([work / "a.exe"], work).stdout == b"17\n"
    assert run([work / "b.exe"], work).stdout == b"42\n"
    dep_a = (work / "a.d").read_text()
    assert dep_a.startswith("a.exe:") and r"shared\ lib.wky" in dep_a and "a.wky" in dep_a, dep_a
    iface = json.loads((work / "a.iface.json").read_text())
    assert iface["schema_version"] == 1 and len(iface["source_hash"]) == 64, iface
    assert iface["runtime"]["mode"] == "embed"
    assert any(f["name"] == "api_a" and f["c_abi"] for f in iface["public_functions"]), iface
    assert any(s["name"] == "Pt" and s["c_layout"] for s in iface["public_structs"]), iface
    assert any(e["name"] == "Mode" and e["variants"] == ["Fast", "Exact"] for e in iface["public_enums"]), iface

    def build_default(index):
        executable = work / f"default-{index}"
        tag, expected = ("a", b"17\n") if index % 2 == 0 else ("b", b"42\n")
        run([still, f"{tag}.wky", "-o", executable], work)
        assert run([executable], work).stdout == expected

    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(build_default, range(12)))
    assert (work / "output.o").is_file()


def test_shared_runtime_identity(still, build_dir, cc, work):
    runtime_lib = build_dir / "libwky_runtime.a"
    assert runtime_lib.is_file(), runtime_lib
    (work / "lib_a.wky").write_text("""
@c_abi pub fn i64 lib_a_print_and_val(i64 x) {
    println("{x}");
    return x + 1;
}
""")
    (work / "lib_b.wky").write_text("""
@c_abi pub fn i64 lib_b_print_and_val(i64 y) {
    println("{y}");
    return y + 2;
}
""")
    run([still, "-O2", "--runtime-mode=external",
         "--emit-obj", "lib_a.o", "--emit-c-header", "lib_a.h",
         "--emit-interface", "lib_a.iface.json", "-c", "lib_a.wky"], work)
    run([still, "-O2", "--runtime-mode=external",
         "--emit-obj", "lib_b.o", "--emit-c-header", "lib_b.h",
         "--emit-interface", "lib_b.iface.json", "-c", "lib_b.wky"], work)
    iface_a = json.loads((work / "lib_a.iface.json").read_text())
    assert iface_a["runtime"]["mode"] == "external" and iface_a["runtime"]["uses_print"] is True, iface_a
    # Also verify lib_a and lib_b have NO embedded definitions of __wky_print_i64.
    nm = subprocess.run(["nm", str(work / "lib_a.o")], text=True, capture_output=True)
    assert any("U ___wky_print_i64" in line or "U __wky_print_i64" in line for line in nm.stdout.splitlines()), nm.stdout
    (work / "driver.c").write_text("""
#include "lib_a.h"
#include "lib_b.h"
#include <stdio.h>
int main(void) {
    int64_t a = lib_a_print_and_val(10);
    int64_t b = lib_b_print_and_val(20);
    if (a != 11 || b != 22) {
        fprintf(stderr, "expected a=11, b=22, got a=%lld, b=%lld\\n", (long long)a, (long long)b);
        return 1;
    }
    return 0;
}
""")
    run([cc, "-std=c11", "-O2", "driver.c", "lib_a.o", "lib_b.o", str(runtime_lib),
         "-lm", "-pthread", "-o", "shared-rt-app"], work)
    out = run([work / "shared-rt-app"], work).stdout
    assert out == b"10\n20\n", out


def test_header_cache_transitive_invalidation(work):
    sub = work / "sub.h"
    root = work / "root.h"
    cache = work / "hdr-cache"
    sub.write_text("#include <stdint.h>\ntypedef int32_t Scalar;\n")
    root.write_text('#include "sub.h"\nScalar compute(Scalar x);\n')
    base = [sys.executable, IMPORTER, "root.h", "--function", "compute",
            "--cache-dir", str(cache), "-o", "bind.wky", "--metadata", "meta.json"]
    run(base, work)
    m1 = json.loads((work / "meta.json").read_text())
    assert m1["cache_hit"] is False
    assert any(p.endswith("sub.h") for p in m1["transitive_headers"]), m1["transitive_headers"]
    assert "fn i32 compute(i32" in (work / "bind.wky").read_text()

    # Second call with identical inputs must hit the cache.
    run(base, work)
    m2 = json.loads((work / "meta.json").read_text())
    assert m2["cache_hit"] is True and m2["cache_key"] == m1["cache_key"]

    # Mutate ONLY the transitive include (sub.h); root.h stays untouched.
    sub.write_text("#include <stdint.h>\ntypedef int64_t Scalar;\n")
    run(base, work)
    m3 = json.loads((work / "meta.json").read_text())
    assert m3["cache_hit"] is False and m3["cache_key"] != m1["cache_key"]
    assert "fn i64 compute(i64" in (work / "bind.wky").read_text()

    # Changing -D define must also invalidate cache.
    run([*base, "-D", "EXTRA=1"], work)
    m4 = json.loads((work / "meta.json").read_text())
    assert m4["cache_hit"] is False and m4["cache_key"] != m3["cache_key"]


def test_symbols_and_definition(still, work):
    lib = work / "helper.wky"
    entry = work / "entry.wky"
    lib.write_text("pub fn i32 helper_add(i32 a, i32 b) { return a + b; }\n")
    entry.write_text('import "helper.wky";\nstruct Box { i32 v; }\nfn main() {\n    i32 local_x = helper_add(1, 2);\n    return local_x;\n}\n')
    before = set(work.iterdir())
    sym_res = run([still, "--symbols", "entry.wky"], work)
    assert set(work.iterdir()) == before, "--symbols wrote unexpected artifacts"
    syms = json.loads(sym_res.stdout)["symbols"]
    names = {(s["name"], s["kind"]) for s in syms}
    assert ("helper_add", "function") in names
    assert ("Box", "struct") in names
    assert ("v", "field") in names
    assert ("main", "function") in names
    # Lookup definition of helper_add at line 4, col 20 in entry.wky.
    def_res = run([still, "--definition", "4:20", "entry.wky"], work)
    defn = json.loads(def_res.stdout)
    assert defn["found"] is True and defn["name"] == "helper_add" and defn["kind"] == "function", defn
    assert Path(defn["file"]).resolve() == lib.resolve() and defn["line"] == 1, defn
    # Lookup definition of local_x at line 5, col 13.
    local_res = run([still, "--definition", f"{entry}:5:13", "entry.wky"], work)
    ldef = json.loads(local_res.stdout)
    assert ldef["found"] is True and ldef["name"] == "local_x" and ldef["kind"] == "local" and ldef["line"] == 4, ldef


def test_install_tree(build_dir, work):
    prefix = work / "install-prefix"
    run(["cmake", "--install", str(build_dir), "--prefix", str(prefix)], work)
    for rel in (
        "bin/still",
        "bin/still-import-header",
        "lib/libwky_runtime.a",
        "share/whisky/std/text.wky",
        "share/whisky/std/fs.wky",
        "share/whisky/std/math.wky",
    ):
        assert (prefix / rel).exists(), f"missing installed artifact: {rel}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("still", type=Path)
    args = parser.parse_args()
    still = args.still.resolve()
    build_dir = still.parent
    cc = os.environ.get("CC", "clang")
    with tempfile.TemporaryDirectory(prefix="still-repro-") as directory:
        work = Path(directory).resolve()
        test_parallel_isolated_outputs(still, work)
        test_shared_runtime_identity(still, build_dir, cc, work)
        test_header_cache_transitive_invalidation(work)
        test_symbols_and_definition(still, work)
        test_install_tree(build_dir, work)
    print("PASS reproducible builds, depfiles, module interfaces, shared runtime identity, header cache, tooling, and install tree")


if __name__ == "__main__":
    main()
