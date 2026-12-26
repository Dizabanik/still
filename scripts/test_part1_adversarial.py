#!/usr/bin/env python3
"""Part 1 + Part 2 adversarial test suite (ownership soundness holes & hardening)."""
import subprocess
import sys
import tempfile
from pathlib import Path

STILL = Path(sys.argv[1]).resolve()


def run_still(args, tmp: Path, files: dict):
    paths = {}
    for name, content in files.items():
        p = tmp / name
        p.write_text(content)
        paths[name] = str(p)
    resolved = [paths.get(a, a) for a in args]
    return subprocess.run([str(STILL)] + resolved, capture_output=True, text=True, timeout=30)


def main():
    with tempfile.TemporaryDirectory(prefix="wky-p1adv-") as d:
        tmp = Path(d)

        # --- Part 1 Required Adversarial Suite ---
        # 1. UAF via `mut` borrow of outer vec<TokenView> pushing a view of a local buffer
        r = run_still(
            ["--check-mir", "uaf.wky"], tmp,
            {
                "uaf.wky": (
                    "view struct TokenView { []u8 text; }\n"
                    "fn push_into(mut vec<TokenView> out holds(src), heap<u8> src) -> void {\n"
                    "    []u8 v = read_view(src);\n"
                    "    vec_push(out, TokenView{text: v});\n"
                    "}\n"
                    "pub fn uaf() -> void {\n"
                    "    vec<TokenView> outer = vec_new();\n"
                    "    {\n"
                    "        heap<u8> local_buf = heap(8);\n"
                    "        with (mut outer as r) {\n"
                    "            push_into(mut r, local_buf);\n"
                    "        }\n"
                    "    }\n"
                    "    TokenView dangling = vec_pop(outer);\n"
                    "}\n"
                )
            },
        )
        assert r.returncode != 0 and "MIR error [5]" in r.stderr, f"UAF not caught:\n{r.stderr}"

        # 2. Self-invalidating vec_push(v, view_of(v[0]))
        r = run_still(
            ["--check-mir", "self.wky"], tmp,
            {
                "self.wky": (
                    "pub fn bad() -> void {\n"
                    "    vec<[]u8> v = vec_new();\n"
                    "    []u8 elem = read_view(v[0]);\n"
                    "    vec_push(v, elem);\n"
                    "}\n"
                )
            },
        )
        assert r.returncode != 0 and "cannot push a view referencing its own target Vec" in r.stderr, r.stderr

        # 3. Uninitialized `out` parameter on normal return path (and Err path skips it!)
        r = run_still(
            ["--check-mir", "out_bad.wky"], tmp,
            {"out_bad.wky": "pub fn init(out i32 dst, bool ok) -> void { if (ok) { dst = 42; } }\n"},
        )
        assert r.returncode != 0 and "not definitely initialized on normal return" in r.stderr, r.stderr

        r = run_still(
            ["--check-mir", "out_ok.wky"], tmp,
            {
                "out_ok.wky": (
                    "pub fn init(out i32 dst, bool ok) -> i32 {\n"
                    "    errdefer { i32 cleaned = 1; }\n"
                    "    if (!ok) { return Err(1); }\n"
                    "    dst = 42;\n"
                    "    return 0;\n"
                    "}\n"
                )
            },
        )
        assert r.returncode == 0, f"out_ok failed:\n{r.stderr}"

        # 4. Scoped `mut` reborrow suspension rejects outer access inside `with` block
        r = run_still(
            ["--check-mir", "susp.wky"], tmp,
            {
                "susp.wky": (
                    "pub fn bad(mut i32 x) -> i32 {\n"
                    "    with (mut x as inner) {\n"
                    "        return x;\n"
                    "    }\n"
                    "    return 0;\n"
                    "}\n"
                )
            },
        )
        assert r.returncode != 0 and "suspended by scoped `mut` reborrow" in r.stderr, r.stderr

        # 5. arr.pair(i, j) rejected under @no_abort without proof of i != j; passes with @requires(i != j)
        pair_bad = (
            "@boundary\n"
            "pub fn bad_pair(mut vec<i32> arr, u64 i, u64 j) -> void {\n"
            "    with (mut arr.pair(i, j) as p) {}\n"
            "}\n"
        )
        r = run_still(["--verify-contracts", "pair_bad.wky"], tmp, {"pair_bad.wky": pair_bad})
        assert r.returncode != 0 and "arr.pair(i, j) may alias" in r.stderr, r.stderr

        pair_ok = (
            "@boundary\n"
            "@requires(i != j)\n"
            "pub fn ok_pair(mut vec<i32> arr, u64 i, u64 j) -> void {\n"
            "    with (mut arr.pair(i, j) as p) {}\n"
            "}\n"
        )
        r = run_still(["--verify-contracts", "pair_ok.wky"], tmp, {"pair_ok.wky": pair_ok})
        assert r.returncode == 0, f"pair_ok failed:\n{r.stderr}"

        # 6. Immutable shared<T> / atomic_shared<T> rejects `mut` borrow
        r = run_still(
            ["--check-mir", "sh.wky"], tmp,
            {
                "sh.wky": (
                    "fn mutate(mut i32 x) -> void {}\n"
                    "pub fn bad(shared<i32> s) -> void { mutate(mut s); }\n"
                )
            },
        )
        assert r.returncode != 0 and "strictly immutable" in r.stderr, r.stderr

        # 7. Removed syntax loudly rejected: `read`, `slot(k)`, `mut` in `view struct`, `vec<mut []u8>`
        rejected_syntax = [
            ("fn f(read []u8 x) -> void {}\n", "silent default"),
            ("fn f(read []u8 x, u32 n) -> void {}\n", "silent default"),
            ("view struct P { []u8 a slot(0); }\n", "slot(k)"),
            ("view struct M { mut []u8 a; }\n", "strictly read-only"),
            ("fn f() -> void { vec<mut []u8> v = vec_new(); }\n", "vec<mut Elem> is forbidden"),
            ("fn f([]u8 a) -> void { g(read a); }\n", "silent default"),
        ]
        for idx, (src, needle) in enumerate(rejected_syntax):
            r = run_still(["--check-mir", f"syn{idx}.wky"], tmp, {f"syn{idx}.wky": src})
            assert r.returncode != 0 and needle in r.stderr, f"syntax {idx} expected {needle!r}, got:\n{r.stderr}"

        # --- Part 2 Hardening Checks ---
        # 8. secret<T> mixed into @c_layout public ABI struct rejected
        r = run_still(
            ["--check-mir", "sec_abi.wky"], tmp,
            {
                "sec_abi.wky": (
                    "@c_layout\n"
                    "struct BadAbi { secret<u64> key; u64 tag; }\n"
                    "pub fn f() -> void {}\n"
                )
            },
        )
        assert r.returncode != 0 and "secret<T> fields cannot be mixed into @c_layout" in r.stderr, r.stderr

        # 9. @secret LLVM IR includes no-stack-coloring + volatile zero store before ret
        ll_sec = tmp / "sec.ll"
        r = run_still(
            ["--emit-mir-ir", str(ll_sec), "-O0", "sec_fn.wky"], tmp,
            {
                "sec_fn.wky": (
                    "@boundary\n@secret\n"
                    "pub fn xor_key(u64 a, u64 b) -> u64 { u64 t = a ^ b; return t; }\n"
                )
            },
        )
        assert r.returncode == 0, r.stderr
        ir = ll_sec.read_text()
        assert "no-stack-coloring" in ir and "store volatile" in ir, ir

        # 10. @logical_size body modification & struct @inv change caught in delta_check
        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"], tmp,
            {
                "old.wky": (
                    "fn lsize(u64 x) -> u64 { return x; }\n"
                    "@boundary\n@logical_size(lsize)\n"
                    "pub fn f(u64 x) -> u64 { return x; }\n"
                ),
                "new.wky": (
                    "fn lsize(u64 x) -> u64 { return x + 1000; }\n"
                    "@boundary\n@logical_size(lsize)\n"
                    "pub fn f(u64 x) -> u64 { return x; }\n"
                ),
            },
        )
        assert r.returncode != 0 and "modified @logical_size body" in r.stderr, r.stderr

        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"], tmp,
            {
                "old.wky": "@boundary\npub fn f(u64 x) -> u64 { return x; }\n",
                "new.wky": (
                    "@inv(v > 0)\nstruct ValidCap { u64 v; }\n"
                    "@boundary\npub fn f(u64 x) -> u64 { return x; }\n"
                ),
            },
        )
        assert r.returncode != 0 and "added refined struct 'ValidCap'" in r.stderr, r.stderr

        # 11. Non-total `embed` division by variable rejected
        r = run_still(
            ["--anchor-base", "old.wky", "--delta-file", "d.wdelta", "new.wky"], tmp,
            {
                "old.wky": "@boundary\npub fn f(u64 a, u64 b) -> u64 { return a; }\n",
                "new.wky": "@boundary\npub fn f(u64 x, u64 y) -> u64 { return x; }\n",
                "d.wdelta": "function: f;\nembed: x = a / b, y = b;\n",
            },
        )
        assert r.returncode != 0 and "not provably total" in r.stderr, r.stderr

    print("PASS: part1-adversarial (two-slot UAF, self-push, out-init + errdefer, scoped suspend, arr.pair, Shared immut, banned syntax, Secret ABI + zeroing, @logical_size + struct @inv, embed totality)")


if __name__ == "__main__":
    main()
