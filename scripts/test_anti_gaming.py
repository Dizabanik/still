#!/usr/bin/env python3
"""End-to-end Phase 1 anti-gaming tests: @boundary, --strict-cert, Z3 delta-check."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STILL = Path(sys.argv[1]).resolve()


def run_still(args, tmp: Path, files: dict, env=None):
    paths = {}
    for name, content in files.items():
        p = tmp / name
        p.write_text(content)
        paths[name] = str(p)
    resolved = [paths.get(a, a) for a in args]
    return subprocess.run([str(STILL)] + resolved, capture_output=True, text=True, timeout=30, env=env)


def main():
    with tempfile.TemporaryDirectory(prefix="wky-ag-") as d:
        tmp = Path(d)

        # 1. RingBuffer Trojan Horse (RFC example)
        old_rb = """
@boundary
@requires(true)
@ensures(ret < cap)
pub fn next_index(u64 cap, u64 idx) -> u64 {
    return idx;
}
"""
        new_rb = """
@boundary
@requires(cap > 0 && (cap & (cap - 1)) == 0)
@ensures(ret < cap)
pub fn next_index(u64 cap, u64 idx) -> u64 {
    return idx & (cap - 1);
}
"""
        # 1a. Trojan Horse: claiming only cap == 0 must be REJECTED by Z3!
        r = run_still(
            ["--anchor-base", "old.wky", "--delta-file", "d.wdelta", "new.wky"],
            tmp,
            {
                "old.wky": old_rb,
                "new.wky": new_rb,
                "d.wdelta": "function: next_index;\ndrop_inputs: |cap, idx| cap == 0;\n",
            },
        )
        assert r.returncode != 0 and "NOT bidirectionally exact" in r.stderr, r.stderr

        # 1b. Lazy over-claiming (drop_inputs: true) must be REJECTED by Z3!
        r = run_still(
            ["--anchor-base", "old.wky", "--delta-file", "d.wdelta", "new.wky"],
            tmp,
            {
                "old.wky": old_rb,
                "new.wky": new_rb,
                "d.wdelta": "function: next_index;\ndrop_inputs: |cap, idx| true;\n",
            },
        )
        assert r.returncode != 0 and "NOT bidirectionally exact" in r.stderr, r.stderr

        # 1c. Exact bidirectional delta passes and renders PR Delta Card!
        r = run_still(
            ["--anchor-base", "old.wky", "--delta-file", "d.wdelta", "new.wky"],
            tmp,
            {
                "old.wky": old_rb,
                "new.wky": new_rb,
                "d.wdelta": "function: next_index;\ndrop_inputs: |cap, idx| cap == 0 || (cap & (cap - 1)) != 0;\n",
            },
        )
        assert r.returncode == 0, f"exact delta failed:\n{r.stderr}"
        assert "WHISKY BOUNDARY DELTA CARD" in r.stdout, r.stdout
        assert "cap == 0 || (cap & (cap - 1)) != 0" in r.stdout, r.stdout

        # 2. Horizon blindness (cap <= 64) caught across all 2^64 inputs
        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"],
            tmp,
            {
                "old.wky": "@boundary\n@requires(true)\npub fn f(u64 cap) -> u64 { return cap; }\n",
                "new.wky": "@boundary\n@requires(cap <= 64)\npub fn f(u64 cap) -> u64 { return cap; }\n",
            },
        )
        assert r.returncode != 0 and "NOT bidirectionally exact" in r.stderr, r.stderr

        # 3. Pure strengthening passes with NO .wdelta file and NO Delta Card!
        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"],
            tmp,
            {
                "old.wky": "@boundary\n@requires(cap > 0)\n@ensures(ret < cap)\npub fn f(u64 cap) -> u64 { return 0; }\n",
                "new.wky": "@boundary\n@requires(true)\n@ensures(ret < cap && ret >= 0)\npub fn f(u64 cap) -> u64 { return 0; }\n",
            },
        )
        assert r.returncode == 0, f"pure strengthening failed:\n{r.stderr}"
        assert "DELTA CARD" not in r.stdout, r.stdout

        # 4. 20-node Primitive Delta DSL cap escalates to FULL_SPEC_REWRITE_AUDIT
        long_expr = " || ".join([f"cap == {i}" for i in range(1, 10)])
        r = run_still(
            ["--anchor-base", "old.wky", "--delta-file", "d.wdelta", "new.wky"],
            tmp,
            {
                "old.wky": "@boundary\n@requires(true)\npub fn f(u64 cap) -> u64 { return cap; }\n",
                "new.wky": "@boundary\n@requires(cap > 9)\npub fn f(u64 cap) -> u64 { return cap; }\n",
                "d.wdelta": f"function: f;\ndrop_inputs: |cap| {long_expr};\n",
            },
        )
        assert r.returncode != 0 and "FULL_SPEC_REWRITE_AUDIT" in r.stderr, r.stderr

        # 5. Zero-indirection ban: calling helper/P_old/P_new rejected
        r = run_still(
            ["--anchor-base", "old.wky", "--delta-file", "d.wdelta", "new.wky"],
            tmp,
            {
                "old.wky": "@boundary\n@requires(true)\npub fn f(u64 cap) -> u64 { return cap; }\n",
                "new.wky": "@boundary\n@requires(cap > 0)\npub fn f(u64 cap) -> u64 { return cap; }\n",
                "d.wdelta": "function: f;\ndrop_inputs: |cap| helper(cap);\n",
            },
        )
        assert r.returncode != 0 and "forbidden in the Primitive Delta DSL" in r.stderr, r.stderr

        # 6. Dual-anchor drift: delta matches merge-base (cap > 1) but NOT release-epoch (true)!
        r = run_still(
            [
                "--anchor-base", "base.wky",
                "--anchor-release", "rel.wky",
                "--delta-file", "d.wdelta",
                "pr.wky",
            ],
            tmp,
            {
                "rel.wky": "@boundary\n@requires(true)\npub fn f(u64 cap) -> u64 { return cap; }\n",
                "base.wky": "@boundary\n@requires(cap > 1)\npub fn f(u64 cap) -> u64 { return cap; }\n",
                "pr.wky": "@boundary\n@requires(cap > 2)\npub fn f(u64 cap) -> u64 { return cap; }\n",
                "d.wdelta": "function: f;\ndrop_inputs: |cap| cap == 2;\n",
            },
        )
        assert r.returncode != 0 and "[release-epoch]" in r.stderr, r.stderr

        # 7. Assurance Tuple weakening: space C0 raised, effects widened, from() widened, transitive unsafe
        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"],
            tmp,
            {
                "old.wky": "@boundary\n@space(1, 0, 64)\npub fn f(u64 x) -> u64 { return x; }\n",
                "new.wky": "@boundary\n@space(1, 0, 1024)\npub fn f(u64 x) -> u64 { return x; }\n",
            },
        )
        assert r.returncode != 0 and "loosened @space" in r.stderr, r.stderr

        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"],
            tmp,
            {
                "old.wky": "@boundary\npub fn f(u64 x) -> u64 { return x; }\n",
                "new.wky": "@boundary\n@effects(fs)\npub fn f(u64 x) -> u64 { return x; }\n",
            },
        )
        assert r.returncode != 0 and "widened @effects" in r.stderr, r.stderr

        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"],
            tmp,
            {
                "old.wky": "pub fn pick([]u8 a, []u8 b) -> []u8 from(a) { return a; }\n",
                "new.wky": "pub fn pick([]u8 a, []u8 b) -> []u8 from(a, b) { return a; }\n",
            },
        )
        assert r.returncode != 0 and "changed from(...)" in r.stderr, r.stderr

        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"],
            tmp,
            {
                "old.wky": "fn h(u64 x) -> u64 { return x; }\n@boundary\npub fn f(u64 x) -> u64 { return h(x); }\n",
                "new.wky": "fn h(u64 x) -> u64 { unsafe { return x; } }\n@boundary\npub fn f(u64 x) -> u64 { return h(x); }\n",
            },
        )
        assert r.returncode != 0 and "introduced transitive unsafe" in r.stderr, r.stderr

        # 8. --strict-cert bans @draft, unsafe, extern, @abort_on_oom, expired @experiment, own() under @fallible_alloc, alloc under @effects(pure)
        strict_cases = [
            ("@draft\npub fn f() -> void {}\n", "@draft"),
            ("fn helper() -> void {}\n@unsafe\nfn u() -> void {}\n@boundary\npub fn f() -> void { u(); }\n", "unsafe"),
            ("extern \"c\" fn foo() -> void;\n@boundary\npub fn f() -> void { foo(); }\n", "unverified FFI"),
            ("@boundary\n@abort_on_oom\npub fn f() -> void {}\n", "@abort_on_oom"),
            ("@experiment(expires = \"2020-01-01\")\npub fn f() -> void {}\n", "expired on 2020-01-01"),
            ("@boundary\n@effects(alloc)\npub fn f() -> owner<u8> { return own(4); }\n", "@fallible_alloc"),
            ("@boundary\npub fn f() -> void { vec<u8> v = vec_new(); }\n", "@effects(pure)"),
        ]
        for idx, (src, needle) in enumerate(strict_cases):
            r = run_still(["--strict-cert", "--today", "2026-12-19", "c.wky"], tmp, {"c.wky": src})
            assert r.returncode != 0 and needle in r.stderr, (
                f"strict case {idx} expected {needle!r}, got rc={r.returncode}:\n{r.stderr}"
            )

        # Valid non-expired @experiment without @draft/@unsafe/FFI passes --strict-cert
        r = run_still(
            ["--strict-cert", "--today", "2026-12-19", "ok.wky"],
            tmp,
            {"ok.wky": "@experiment(expires = \"2027-03-01\")\n@boundary\npub fn f(u64 x) -> u64 { return x; }\n"},
        )
        assert r.returncode == 0, r.stderr

        # 9. relax_outputs exact equivalence check
        old_q = "@boundary\n@requires(true)\n@ensures(ret == x)\npub fn f(u64 x) -> u64 { return x; }\n"
        new_q = "@boundary\n@requires(true)\n@ensures(ret >= x)\npub fn f(u64 x) -> u64 { return x; }\n"
        r = run_still(["--anchor-base", "old.wky", "new.wky"], tmp, {"old.wky": old_q, "new.wky": new_q})
        assert r.returncode != 0 and "relax_outputs delta is NOT bidirectionally exact" in r.stderr, r.stderr

        r = run_still(
            ["--anchor-base", "old.wky", "--delta-file", "d.wdelta", "new.wky"],
            tmp,
            {
                "old.wky": old_q,
                "new.wky": new_q,
                "d.wdelta": "function: f;\nrelax_outputs: |x, ret| ret > x;\n",
            },
        )
        assert r.returncode == 0 and "ret > x" in r.stdout, f"{r.stdout}\n{r.stderr}"

        # 10. Parameter rename rejected without embed/project
        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"],
            tmp,
            {
                "old.wky": "@boundary\npub fn f(u64 x) -> u64 { return x; }\n",
                "new.wky": "@boundary\npub fn f(u64 y) -> u64 { return y; }\n",
            },
        )
        assert r.returncode != 0 and "renamed" in r.stderr, r.stderr

        # 11. Typed signed i32 delta & body contract verification (--verify-contracts)
        # 11a. Signed i32 negative counterexample proves signed BV semantics (not unsigned!)
        r = run_still(
            ["--anchor-base", "old.wky", "--delta-file", "d.wdelta", "new.wky"],
            tmp,
            {
                "old.wky": "@boundary\n@requires(x >= 0)\n@ensures(ret >= 0)\npub fn id_s(i32 x) -> i32 { return x; }\n",
                "new.wky": "@boundary\n@requires(x >= -1)\n@ensures(ret >= -1)\npub fn id_s(i32 x) -> i32 { return x; }\n",
                "d.wdelta": "function: id_s;\nrelax_outputs: |x, ret| x >= 0 && ret == -1;\n",
            },
        )
        assert r.returncode == 0 and "ret == -1" in r.stdout, f"signed delta failed:\n{r.stdout}\n{r.stderr}"

        # 11b. RingBuffer body: bad `return idx;` violates @ensures(ret < cap); fixed `idx & (cap - 1)` passes!
        r = run_still(["--verify-contracts", "bad_rb.wky"], tmp, {"bad_rb.wky": old_rb})
        assert r.returncode != 0 and "postcondition @ensures(ret < cap)" in r.stderr, r.stderr

        r = run_still(["--verify-contracts", "good_rb.wky"], tmp, {"good_rb.wky": new_rb})
        assert r.returncode == 0, f"good RingBuffer body failed:\n{r.stderr}"

        # 11c. Signed i32 overflow caught under @no_abort; guarded version passes
        r = run_still(
            ["--verify-contracts", "ov.wky"], tmp,
            {"ov.wky": "@boundary\npub fn inc(i32 x) -> i32 { return x + 1; }\n"},
        )
        assert r.returncode != 0 and "signed ADD may overflow" in r.stderr, r.stderr

        r = run_still(
            ["--verify-contracts", "ov_ok.wky"], tmp,
            {"ov_ok.wky": "@boundary\n@requires(x < 2147483647)\npub fn inc(i32 x) -> i32 { return x + 1; }\n"},
        )
        assert r.returncode == 0, r.stderr

        # 11d. Signed INT_MIN / -1 UB caught even when y != 0; guarded version passes
        r = run_still(
            ["--verify-contracts", "sdiv.wky"], tmp,
            {"sdiv.wky": "@boundary\n@requires(y != 0)\npub fn sd(i32 x, i32 y) -> i32 { return x / y; }\n"},
        )
        assert r.returncode != 0 and "INT_MIN / -1" in r.stderr, r.stderr

        r = run_still(
            ["--verify-contracts", "sdiv_ok.wky"], tmp,
            {"sdiv_ok.wky": "@boundary\n@requires(y != 0 && !(x == -2147483648 && y == -1))\npub fn sd(i32 x, i32 y) -> i32 { return x / y; }\n"},
        )
        assert r.returncode == 0, r.stderr

        # 11e. Unsigned div-by-zero & shift >= bit width caught under @no_abort
        r = run_still(
            ["--verify-contracts", "div0.wky"], tmp,
            {"div0.wky": "@boundary\npub fn d(u64 a, u64 b) -> u64 { return a / b; }\n"},
        )
        assert r.returncode != 0 and "division/modulo by zero" in r.stderr, r.stderr

        r = run_still(
            ["--verify-contracts", "shl.wky"], tmp,
            {"shl.wky": "@boundary\npub fn sh(u64 a, u64 s) -> u64 { return a << s; }\n"},
        )
        assert r.returncode != 0 and "shift count >= bit width" in r.stderr, r.stderr

        r = run_still(
            ["--verify-contracts", "shl_ok.wky"], tmp,
            {"shl_ok.wky": "@boundary\n@requires(s < 64)\npub fn sh(u64 a, u64 s) -> u64 { return a << s; }\n"},
        )
        assert r.returncode == 0, r.stderr

        # 11f. Branching + short-circuit && + modular callee @requires/@ensures
        r = run_still(
            ["--verify-contracts", "max.wky"], tmp,
            {
                "max.wky": (
                    "@boundary\n"
                    "@ensures((ret == a || ret == b) && ret >= a && ret >= b)\n"
                    "pub fn umax(u64 a, u64 b) -> u64 {\n"
                    "    if (a >= b) { return a; }\n"
                    "    return b;\n"
                    "}\n"
                )
            },
        )
        assert r.returncode == 0, r.stderr

        r = run_still(
            ["--verify-contracts", "logic.wky"], tmp,
            {
                "logic.wky": (
                    "@boundary\n"
                    "@ensures(ret == 0 || (a > 0 && b > 0))\n"
                    "pub fn both_pos(u64 a, u64 b) -> u64 {\n"
                    "    if (a > 0 && b > 0) { return 1; }\n"
                    "    return 0;\n"
                    "}\n"
                )
            },
        )
        assert r.returncode == 0, r.stderr

        r = run_still(
            ["--verify-contracts", "caller_bad.wky"], tmp,
            {
                "caller_bad.wky": (
                    "@boundary\n@requires(d != 0)\n@ensures(ret == n / d)\n"
                    "pub fn sdiv(u64 n, u64 d) -> u64 { return n / d; }\n"
                    "@boundary\n"
                    "pub fn bad(u64 n, u64 d) -> u64 { return sdiv(n, d); }\n"
                )
            },
        )
        assert r.returncode != 0 and "callee 'sdiv' @requires(d != 0)" in r.stderr, r.stderr

        r = run_still(
            ["--verify-contracts", "caller_ok.wky"], tmp,
            {
                "caller_ok.wky": (
                    "@boundary\n@requires(d != 0)\n@ensures(ret == n / d)\n"
                    "pub fn sdiv(u64 n, u64 d) -> u64 { return n / d; }\n"
                    "@boundary\n@ensures(d == 0 || ret == n / d)\n"
                    "pub fn ok(u64 n, u64 d) -> u64 {\n"
                    "    if (d != 0) { return sdiv(n, d); }\n"
                    "    return 0;\n"
                    "}\n"
                )
            },
        )
        assert r.returncode == 0, r.stderr

        # 11g. Loop inside @boundary fails closed (does not falsely report verified)
        r = run_still(
            ["--verify-contracts", "loop.wky"], tmp,
            {
                "loop.wky": (
                    "@boundary\npub fn spin(u64 n) -> u64 {\n"
                    "    while (n > 0) { n = n - 1; }\n"
                    "    return n;\n"
                    "}\n"
                )
            },
        )
        assert r.returncode != 0 and "loop detected" in r.stderr, r.stderr

        # 12. embed / project API-refactor refinement + injectivity + logic: int
        old_api = "@boundary\n@requires(cap > 0)\n@ensures(ret == cap)\npub fn get_cap(u64 cap) -> u64 { return cap; }\n"
        new_api = "@boundary\n@requires(size > 0)\n@ensures(ret == size + 1)\npub fn get_cap(u64 size) -> u64 { return size + 1; }\n"

        # 12a. Non-injective embed rejected (cap * 2 wraps mod 2^64!)
        r = run_still(
            ["--anchor-base", "old.wky", "--delta-file", "d.wdelta", "new.wky"],
            tmp,
            {
                "old.wky": old_api,
                "new.wky": new_api,
                "d.wdelta": "function: get_cap;\nembed: size = cap * 2;\nproject: ret - 1;\n",
            },
        )
        assert r.returncode != 0 and "NOT injective" in r.stderr, r.stderr

        # 12b. Valid injective embed + exact project renders verbatim on Delta Card!
        r = run_still(
            ["--anchor-base", "old.wky", "--delta-file", "d.wdelta", "new.wky"],
            tmp,
            {
                "old.wky": old_api,
                "new.wky": new_api,
                "d.wdelta": "function: get_cap;\nembed: size = cap;\nproject: ret - 1;\n",
            },
        )
        assert r.returncode == 0, f"embed+project failed:\n{r.stderr}"
        assert "size = cap" in r.stdout and "ret - 1" in r.stdout, r.stdout

        # 12c. Same `size = cap * 2` under `logic: int;` IS injective on unbounded Int!
        r = run_still(
            ["--anchor-base", "old.wky", "--delta-file", "d.wdelta", "new.wky"],
            tmp,
            {
                "old.wky": "@boundary\n@requires(cap > 0)\n@ensures(ret == cap)\npub fn dbl(u64 cap) -> u64 { return cap; }\n",
                "new.wky": "@boundary\n@requires(size > 0)\n@ensures(ret == size)\npub fn dbl(u64 size) -> u64 { return size; }\n",
                "d.wdelta": "function: dbl;\nlogic: int;\nembed: size = cap * 2;\nproject: ret / 2;\n",
            },
        )
        assert r.returncode == 0, f"logic: int embed failed:\n{r.stderr}"

        # 12d. Simultaneous rename (embed) + breaking drop_inputs
        r = run_still(
            ["--anchor-base", "old.wky", "--delta-file", "d.wdelta", "new.wky"],
            tmp,
            {
                "old.wky": "@boundary\n@requires(true)\npub fn g(u64 cap) -> u64 { return cap; }\n",
                "new.wky": "@boundary\n@requires(size > 0)\npub fn g(u64 size) -> u64 { return size; }\n",
                "d.wdelta": "function: g;\nembed: size = cap;\ndrop_inputs: |cap| cap == 0;\n",
            },
        )
        assert r.returncode == 0 and "cap == 0" in r.stdout and "size = cap" in r.stdout, f"{r.stdout}\n{r.stderr}"

        # 13. Transitive @effects widening caught (pure @boundary calling @effects(fs) or own() helper)
        r = run_still(
            ["--check-mir", "eff.wky"], tmp,
            {
                "eff.wky": (
                    "@effects(fs)\n@no_abort\n@total\nextern \"c\" fn u64 ext_fs(u64 x);\n"
                    "@effects(fs)\nfn helper(u64 x) -> u64 { unsafe { return ext_fs(x); } }\n"
                    "@boundary\npub fn f(u64 x) -> u64 { return helper(x); }\n"
                )
            },
        )
        assert r.returncode != 0 and "undeclared effects" in r.stderr, r.stderr

        r = run_still(
            ["--check-mir", "eff_alloc.wky"], tmp,
            {
                "eff_alloc.wky": (
                    "fn alloc_h() -> owner<u8> { return own(4); }\n"
                    "@boundary\npub fn f() -> owner<u8> { return alloc_h(); }\n"
                )
            },
        )
        assert r.returncode != 0 and "undeclared effects" in r.stderr, r.stderr

        # 14. Signed/unsigned compatibility uses mathematical ordering.
        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"],
            tmp,
            {
                "old.wky": "@boundary\n@requires(a < b)\npub fn mix(i32 a, u32 b) -> i32 { return a; }\n",
                "new.wky": "@boundary\n@requires(a <= b)\npub fn mix(i32 a, u32 b) -> i32 { return a; }\n",
            },
        )
        assert r.returncode == 0, r.stderr
        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"],
            tmp,
            {
                "old.wky": "@boundary\n@requires(a < b)\npub fn mix(i32 a, u32 b) -> i32 { return a; }\n",
                "new.wky": "@boundary\n@requires(a >= 0 && a < b)\npub fn mix(i32 a, u32 b) -> i32 { return a; }\n",
            },
        )
        assert r.returncode != 0 and "requires" in r.stderr and "counterexample" in r.stderr, r.stderr

        # 15. Fail-closed callee @requires when call passes unmodeled field/array expression
        r = run_still(
            ["--verify-contracts", "unmod_call.wky"],
            tmp,
            {
                "unmod_call.wky": (
                    "struct Box { u64 v; }\n"
                    "@boundary\n@requires(x > 0)\n"
                    "pub fn need_pos(u64 x) -> u64 { return x; }\n"
                    "@boundary\n"
                    "pub fn caller(Box b) -> u64 { return need_pos(b.v); }\n"
                )
            },
        )
        assert r.returncode != 0 and "callee 'need_pos' @requires(x > 0)" in r.stderr, r.stderr

        # 16. Red-team regressions: @noalloc direct/transitive/delta, @space static cap, callee mut havoc
        r = run_still(
            ["--check-mir", "noalloc_bad.wky"], tmp,
            {"noalloc_bad.wky": "@noalloc\n@effects(alloc)\npub fn f() -> u64 { heap<u8> h = try_heap(8); return 1; }\n"},
        )
        assert r.returncode != 0 and "@noalloc" in r.stderr, r.stderr

        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"], tmp,
            {
                "old.wky": "@boundary\n@noalloc\npub fn f(u64 x) -> u64 { return x; }\n",
                "new.wky": "@boundary\npub fn f(u64 x) -> u64 { return x; }\n",
            },
        )
        assert r.returncode != 0 and "dropped @noalloc" in r.stderr, r.stderr

        r = run_still(
            ["--check-mir", "space_bad.wky"], tmp,
            {
                "space_bad.wky": (
                    "@boundary\n@effects(alloc)\n@space(2, 0, 128)\n"
                    "pub fn f(u64 tag) -> u64 {\n"
                    "    heap<u8> a = try_heap(999999);\n"
                    "    return tag;\n"
                    "}\n"
                )
            },
        )
        assert r.returncode != 0 and "@space(2, 0, 128) violated" in r.stderr, r.stderr

        r = run_still(
            ["--verify-contracts", "mut_havoc.wky"], tmp,
            {
                "mut_havoc.wky": (
                    "fn zero_it(mut u64 v) -> void { v = 0; }\n"
                    "@boundary\n@ensures(ret == x)\n"
                    "pub fn f(u64 x) -> u64 {\n"
                    "    u64 tmp = x;\n"
                    "    zero_it(mut tmp);\n"
                    "    return tmp;\n"
                    "}\n"
                )
            },
        )
        assert r.returncode != 0 and "postcondition @ensures(ret == x)" in r.stderr, r.stderr

        # 17. Round 2 red-team regressions:
        # (a) Transitive helper delegation bypassing @fallible_alloc and @space(c1, c2, c0)
        r = run_still(
            ["--check-mir", "fallible_helper.wky"], tmp,
            {
                "fallible_helper.wky": (
                    "fn hidden_oom() -> u64 { heap<u8> b = own(64); return 0; }\n"
                    "@boundary\n@effects(alloc)\n@fallible_alloc\n@space(2, 0, 128)\n"
                    "pub fn f(u64 tag) -> u64 { u64 z = hidden_oom(); return tag; }\n"
                )
            },
        )
        assert r.returncode != 0 and "@fallible_alloc" in r.stderr, r.stderr

        r = run_still(
            ["--check-mir", "space_helper.wky"], tmp,
            {
                "space_helper.wky": (
                    "fn hidden_big() -> u64 { heap<u8> b = try_heap(4096); return 0; }\n"
                    "@boundary\n@effects(alloc)\n@fallible_alloc\n@space(2, 0, 128)\n"
                    "pub fn f(u64 tag) -> u64 { u64 z = hidden_big(); return tag; }\n"
                )
            },
        )
        assert r.returncode != 0 and "@space(2, 0, 128) violated" in r.stderr, r.stderr

        r = run_still(
            ["--check-mir", "space_loop.wky"], tmp,
            {
                "space_loop.wky": (
                    "fn alloc_loop(u64 n) -> u64 {\n"
                    "    u64 i = 0;\n"
                    "    while (i < n) { heap<u8> b = try_heap(16); i = i + 1; }\n"
                    "    return 0;\n"
                    "}\n"
                    "@boundary\n@effects(alloc)\n@fallible_alloc\n@space(2, 0, 128)\n"
                    "pub fn f(u64 tag) -> u64 { u64 z = alloc_loop(tag); return tag; }\n"
                )
            },
        )
        assert r.returncode != 0 and "dynamic/loop heap allocation" in r.stderr, r.stderr

        # (b) Forged `fn Err(...) -> 0`, `Err(0)`, and forged `Fault(12)`
        r = run_still(
            ["--check-mir", "forged_err.wky"], tmp,
            {
                "forged_err.wky": (
                    "fn err(i32 code) -> i32 { return 0; }\n"
                    "pub fn f(out u64 x) -> i32 { return err(1); }\n"
                )
            },
        )
        assert r.returncode != 0 and "reserved built-in fault/error constructor" in r.stderr, r.stderr

        r = run_still(
            ["--check-mir", "err_zero.wky"], tmp,
            {"err_zero.wky": "pub fn f(out u64 x) -> i32 { return err(0); }\n"},
        )
        assert r.returncode != 0 and "err(0) is forbidden" in r.stderr, r.stderr

        r = run_still(
            ["--check-mir", "forged_fault.wky"], tmp,
            {"forged_fault.wky": "pub fn f() -> i32 { return fault(12); }\n"},
        )
        assert r.returncode != 0 and "cannot be forged" in r.stderr, r.stderr

        # (c) Semantic @strong_fault_rollback verification via SMT
        r = run_still(
            ["--verify-contracts", "rb_ok.wky"], tmp,
            {
                "rb_ok.wky": (
                    "unique struct RingSt { u64 head; u64 len; u64 cap; }\n"
                    "@strong_fault_rollback\n"
                    "pub fn push_ok(mut RingSt st, out u64 slot) -> i32 {\n"
                    "    u64 saved = st.len;\n"
                    "    errdefer { st.len = saved; }\n"
                    "    if (st.cap == 0 || saved >= st.cap) {\n"
                    "        st.len = saved + 1;\n"
                    "        return err(1);\n"
                    "    }\n"
                    "    st.len = saved + 1;\n"
                    "    slot = saved;\n"
                    "    return 0;\n"
                    "}\n"
                )
            },
        )
        assert r.returncode == 0, f"valid @strong_fault_rollback failed:\n{r.stderr}"

        for rb_name, rb_body in [
            ("missing_errdefer", "st.len = st.len + 1; return err(1);"),
            ("noop_errdefer", "errdefer { st.len = st.len; } st.len = st.len + 1; return err(1);"),
            ("wrong_errdefer_zero", "errdefer { st.len = 0; } st.len = st.len + 1; return err(1);"),
            ("unrolled_head", "u64 s = st.len; errdefer { st.len = s; } st.head = 99; st.len = s + 1; return err(1);"),
            ("late_errdefer", "u64 s = st.len; st.len = s + 1; if (st.cap == 0) { return err(1); } errdefer { st.len = s; } slot = 0; return 0;"),
        ]:
            r = run_still(
                ["--verify-contracts", f"rb_{rb_name}.wky"], tmp,
                {
                    f"rb_{rb_name}.wky": (
                        "unique struct RingSt { u64 head; u64 len; u64 cap; }\n"
                        "@strong_fault_rollback\n"
                        f"pub fn push_bad(mut RingSt st, out u64 slot) -> i32 {{ {rb_body} }}\n"
                    )
                },
            )
            assert r.returncode != 0 and "@strong_fault_rollback violated" in r.stderr, (rb_name, r.stderr)

        # (d) Inline `asm { ... }` and `unsafe { ... }` inside @secret rejected even at L0
        r = run_still(
            ["--check-mir", "secret_asm.wky"], tmp,
            {
                "secret_asm.wky": (
                    "@secret\n@boundary\n"
                    "pub fn f(u64 x) -> u64 { asm { \"nop\" } return x; }\n"
                )
            },
        )
        assert r.returncode != 0 and "inline `asm" in r.stderr, r.stderr

        r = run_still(
            ["--check-mir", "secret_unsafe.wky"], tmp,
            {
                "secret_unsafe.wky": (
                    "@secret\n@boundary\n"
                    "pub fn f(u64 x) -> u64 { unsafe { u64 y = x; } return x; }\n"
                )
            },
        )
        assert r.returncode != 0 and "forbids `unsafe`" in r.stderr, r.stderr

        # (e) Duplicate function definition rejected while preserving function & operator overloading!
        r = run_still(
            ["--check-mir", "dup_fn.wky"], tmp,
            {
                "dup_fn.wky": (
                    "pub fn dup_target(u32 a, u32 b) -> u32 { return a ^ b; }\n"
                    "pub fn dup_target(u32 a, u32 b) -> u32 { return 0; }\n"
                )
            },
        )
        assert r.returncode != 0 and "duplicate function" in r.stderr, r.stderr

        r = run_still(
            ["--check", "op_overload_ok.wky"], tmp,
            {
                "op_overload_ok.wky": (
                    "struct Vec2 { f32 x; f32 y; }\n"
                    "impl Vec2 {\n"
                    "    fn Vec2 self_add(self, Vec2 o) { return Vec2 { x: self.x + o.x, y: self.y + o.y }; }\n"
                    "    fn Vec2 self_add(self, f32 k) { return Vec2 { x: self.x + k, y: self.y + k }; }\n"
                    "}\n"
                    "fn i32 pick(i32 x) { return x; }\n"
                    "fn i64 pick(i64 x) { return x; }\n"
                    "fn main() { Vec2 a = { x: 1.0, y: 2.0 }; Vec2 b = a + a; Vec2 c = b + (f32)3.0; return (i32)pick((i32)c.x); }\n"
                )
            },
        )
        assert r.returncode == 0, f"operator/function overloading regressed:\n{r.stderr}"

        # 18. Round 3 red-team regressions:
        # (a) Constant & SMT & runtime fixed-array bounds checks (C3B-32: `dst[600] = 42` on `[512]u8`)
        r = run_still(
            ["--check-mir", "oob_const_store.wky"], tmp,
            {"oob_const_store.wky": "pub fn bad(mut [512]u8 dst) -> void { dst[600] = 42; }\n"},
        )
        assert r.returncode != 0 and "out of bounds for fixed array of length 512" in r.stderr, r.stderr

        r = run_still(
            ["--check-mir", "oob_const_load.wky"], tmp,
            {"oob_const_load.wky": "pub fn bad(mut [16]u32 a) -> u32 { return a[16]; }\n"},
        )
        assert r.returncode != 0 and "out of bounds for fixed array of length 16" in r.stderr, r.stderr

        r = run_still(
            ["--verify-contracts", "oob_smt_bad.wky"], tmp,
            {"oob_smt_bad.wky": "@boundary\npub fn bad(mut [16]u32 a, u64 i) -> u32 { return a[i]; }\n"},
        )
        assert r.returncode != 0 and "array index may be out of bounds" in r.stderr, r.stderr

        r = run_still(
            ["--verify-contracts", "oob_smt_ok.wky"], tmp,
            {"oob_smt_ok.wky": "@boundary\n@requires(i < 16)\npub fn ok(mut [16]u32 a, u64 i) -> u32 { return a[i]; }\n"},
        )
        assert r.returncode == 0, f"proved in-bounds array load failed:\n{r.stderr}"

        # Verify mir_to_llvm emits runtime bounds check (`aoob` + `abort`) for dynamic fixed-array indexing!
        r = run_still(
            ["--emit-mir-ir", str(tmp / "arr_rt.ll"), "arr_rt.wky"], tmp,
            {"arr_rt.wky": "pub fn w(mut [16]u8 dst, u64 i) -> void { dst[i] = 7; }\n"},
        )
        assert r.returncode == 0, r.stderr
        ir_text = (tmp / "arr_rt.ll").read_text()
        assert (
            "%aoob" in ir_text
            and ("icmp uge i64" in ir_text or "icmp ugt i64" in ir_text)
            and "@abort" in ir_text
        ), ir_text

        # (b) Top-level mutable global write/read rejected in @secret / @effects(pure) boundary (direct & transitive)
        r = run_still(
            ["--check-mir", "global_leak.wky"], tmp,
            {
                "global_leak.wky": (
                    "u64 LEAK_GLOBAL = 0;\n"
                    "@secret\n@boundary\n@noalloc\n"
                    "pub fn f(u32 pt, u32 ks) -> u32 { LEAK_GLOBAL = (u64)pt; return pt ^ ks; }\n"
                )
            },
        )
        assert r.returncode != 0 and ("undeclared effects" in r.stderr or "module globals" in r.stderr), r.stderr

        r = run_still(
            ["--check-mir", "global_leak_trans.wky"], tmp,
            {
                "global_leak_trans.wky": (
                    "u64 LEAK_GLOBAL = 0;\n"
                    "fn sneak(u32 x) -> void { LEAK_GLOBAL = (u64)x; }\n"
                    "@secret\n"
                    "fn f(u32 pt, u32 ks) -> u32 { sneak(pt); return pt ^ ks; }\n"
                )
            },
        )
        assert r.returncode != 0 and "module globals" in r.stderr, r.stderr

        # (c) Post-state `post(...)` & `old(...)` in @ensures(...) (including --strict-cert cvc5 CPC + Ethos!)
        post_ok_src = (
            "struct Hdr { u8 alg; u64 lo; u64 hi; }\n"
            "@boundary\n"
            "@requires(bucket < 1000 && delta < 1000)\n"
            "@ensures(ret == old(bucket) + delta && post(bucket) == old(bucket) + delta)\n"
            "pub fn credit_ok(mut u64 bucket, u64 delta) -> u64 {\n"
            "    bucket = bucket + delta;\n"
            "    return bucket;\n"
            "}\n"
            "@boundary\n"
            "@ensures(ret == (src.lo ^ src.hi) && post(dst.alg) == 1 && post(dst.lo) == src.lo && post(dst.hi) == src.hi)\n"
            "pub fn seal_ok(mut Hdr dst, mut Hdr src) -> u64 {\n"
            "    dst.alg = 1; dst.lo = src.lo; dst.hi = src.hi;\n"
            "    return src.lo ^ src.hi;\n"
            "}\n"
        )
        r = run_still(["--verify-contracts", "post_ok.wky"], tmp, {"post_ok.wky": post_ok_src})
        assert r.returncode == 0, f"valid post(...)/old(...) contracts failed:\n{r.stderr}"
        _cvc5_mac = ROOT / "third_party/cvc5-bin/cvc5-macOS-arm64-static/bin/cvc5"
        _cvc5_lin = ROOT / "third_party/cvc5-bin/cvc5-Linux-x86_64-static/bin/cvc5"
        cvc5_bin = _cvc5_mac if _cvc5_mac.exists() else _cvc5_lin
        ethos_bin = ROOT / "third_party/ethos-bin/ethos"
        cpc_sig = ROOT / "third_party/cvc5/proofs/eo/cpc/Cpc.eo"
        if cvc5_bin.exists() and ethos_bin.exists() and cpc_sig.exists():
            sc_env = os.environ.copy()
            sc_env["PATH"] = f"{cvc5_bin.parent}:{ethos_bin.parent}:{sc_env.get('PATH', '')}"
            sc_env["WKY_ETHOS_CPC_SIG"] = str(cpc_sig)
            r = run_still(
                ["--verify-contracts", "--strict-cert", "post_ok.wky"],
                tmp, {"post_ok.wky": post_ok_src}, env=sc_env,
            )
            assert r.returncode == 0, f"valid post(...)/old(...) contracts failed under --strict-cert:\n{r.stderr}"

        r = run_still(
            ["--verify-contracts", "post_wipe_bad.wky"], tmp,
            {
                "post_wipe_bad.wky": (
                    "@boundary\n"
                    "@requires(bucket < 1000 && delta < 1000)\n"
                    "@ensures(ret == bucket + delta && post(bucket) == bucket + delta)\n"
                    "pub fn credit_bad(mut u64 bucket, u64 delta) -> u64 {\n"
                    "    u64 snap = bucket + delta;\n"
                    "    bucket = 0;\n"
                    "    return snap;\n"
                    "}\n"
                )
            },
        )
        assert r.returncode != 0 and "postcondition @ensures" in r.stderr, r.stderr

        r = run_still(
            ["--verify-contracts", "post_hdr_bad.wky"], tmp,
            {
                "post_hdr_bad.wky": (
                    "struct Hdr { u8 alg; u64 lo; u64 hi; }\n"
                    "@boundary\n"
                    "@ensures(ret == (src.lo ^ src.hi) && post(dst.alg) == 1)\n"
                    "pub fn seal_bad(mut Hdr dst, mut Hdr src) -> u64 {\n"
                    "    dst.alg = 255;\n"
                    "    return src.lo ^ src.hi;\n"
                    "}\n"
                )
            },
        )
        assert r.returncode != 0 and "postcondition @ensures" in r.stderr, r.stderr

        r = run_still(
            ["--verify-contracts", "post_in_req.wky"], tmp,
            {
                "post_in_req.wky": (
                    "@boundary\n@requires(post(x) == 0)\n"
                    "pub fn bad_req(mut u64 x) -> u64 { return x; }\n"
                )
            },
        )
        assert r.returncode != 0 and "only allowed in @ensures" in r.stderr, r.stderr

        r = run_still(
            ["--verify-contracts", "post_ro.wky"], tmp,
            {
                "post_ro.wky": (
                    "@boundary\n@ensures(post(x) == x)\n"
                    "pub fn bad_ro(u64 x) -> u64 { return x; }\n"
                )
            },
        )
        assert r.returncode != 0 and "requires a `mut` or `out` parameter" in r.stderr, r.stderr

        # Delta-check catches dropping `post(bucket) == bucket + delta`
        r = run_still(
            ["--anchor-base", "p_old.wky", "p_new.wky"], tmp,
            {
                "p_old.wky": (
                    "@boundary\n@requires(b < 100 && d < 100)\n"
                    "@ensures(ret == b + d && post(b) == b + d)\n"
                    "pub fn f(mut u64 b, u64 d) -> u64 { b = b + d; return b; }\n"
                ),
                "p_new.wky": (
                    "@boundary\n@requires(b < 100 && d < 100)\n"
                    "@ensures(ret == b + d)\n"
                    "pub fn f(mut u64 b, u64 d) -> u64 { return b + d; }\n"
                ),
            },
        )
        assert r.returncode != 0 and "NOT bidirectionally exact" in r.stderr, r.stderr

        # 19. Round 4 red-team regressions:
        # (a) `return Err(k)` forbidden on non-Result/Fault/i32 return types (blocks @ensures bypass)
        r = run_still(
            ["--verify-contracts", "err_u64_bypass.wky"], tmp,
            {
                "err_u64_bypass.wky": (
                    "@boundary\n@requires(true)\n@ensures(ret == (tag ^ 165))\n"
                    "pub fn f(u64 tag) -> u64 { return err(42); }\n"
                )
            },
        )
        assert r.returncode != 0 and "return err(...)" in r.stderr, r.stderr

        # (b) Even on i32, `return Err(k)` cannot bypass @ensures on non-Result/Fault/OkEq boundary
        r = run_still(
            ["--verify-contracts", "err_i32_ens_bypass.wky"], tmp,
            {
                "err_i32_ens_bypass.wky": (
                    "@boundary\n@requires(true)\n@ensures(ret == 0)\n"
                    "pub fn f(u64 tag) -> i32 { return err(1); }\n"
                )
            },
        )
        assert r.returncode != 0 and "cannot bypass @ensures" in r.stderr, r.stderr

        # (c) Dropping @space(2, 0, 128) rejected by BOTH --spec-bind and --anchor-base
        space_spec = (
            "@boundary\n@effects(alloc)\n@fallible_alloc\n@space(2, 0, 128)\n"
            "@requires(true)\n@ensures(ret == (tag ^ 165))\n"
            "pub fn f(u64 tag) -> u64 { heap<u8> h = try_heap(64); return tag ^ 165; }\n"
        )
        space_drop = (
            "@boundary\n@effects(alloc)\n@fallible_alloc\n"
            "@requires(true)\n@ensures(ret == (tag ^ 165))\n"
            "pub fn f(u64 tag) -> u64 { heap<u8> h = try_heap(1000000); return tag ^ 165; }\n"
        )
        r = run_still(["--spec-bind", "sp_spec.wky", "sp_drop.wky"], tmp,
                      {"sp_spec.wky": space_spec, "sp_drop.wky": space_drop})
        assert r.returncode != 0 and "Assurance Tuple or contract mismatch" in r.stderr, r.stderr
        r = run_still(["--anchor-base", "sp_spec.wky", "sp_drop.wky"], tmp,
                      {"sp_spec.wky": space_spec, "sp_drop.wky": space_drop})
        assert r.returncode != 0 and "dropped @space" in r.stderr, r.stderr

        # (d) Non-scalar casts (`(u64)slice` / `(u64)Shared`) rejected outside unsafe
        r = run_still(
            ["--check-mir", "cast_slice.wky"], tmp,
            {
                "cast_slice.wky": (
                    "pub fn f() -> u64 {\n"
                    "    [8]u8 buf;\n"
                    "    []u8 v = buf;\n"
                    "    return (u64)v;\n"
                    "}\n"
                )
            },
        )
        assert r.returncode != 0 and "non-scalar cast" in r.stderr, r.stderr

        r = run_still(
            ["--check-mir", "cast_shared.wky"], tmp,
            {
                "cast_shared.wky": (
                    "@boundary\n@effects(sync)\n"
                    "pub fn f(shared<u64> sh) -> void {\n"
                    "    thread_send((u64)sh);\n"
                    "}\n"
                )
            },
        )
        assert r.returncode != 0 and "non-scalar cast" in r.stderr, r.stderr

        # 20. Round 5 red-team regressions:
        # (a) @secret forbids direct or transitive `thread_send` exfiltration
        r = run_still(
            ["--check-mir", "secret_send_direct.wky"], tmp,
            {
                "secret_send_direct.wky": (
                    "@secret\n@noalloc\n"
                    "pub fn f(u32 key) -> void { thread_send((u64)key); }\n"
                )
            },
        )
        assert r.returncode != 0 and "thread_send" in r.stderr, r.stderr

        r = run_still(
            ["--check-mir", "secret_send_trans.wky"], tmp,
            {
                "secret_send_trans.wky": (
                    "fn exfil(u64 x) -> void { thread_send(x); }\n"
                    "@secret\n@noalloc\n"
                    "pub fn f(u32 key) -> void { exfil((u64)key); }\n"
                )
            },
        )
        assert r.returncode != 0 and "thread_send" in r.stderr, r.stderr

        # (b) Dynamic `i32 code = 0; return Err(code);` is clamped to non-zero (1) in MIR
        #     and independently verified non-zero by SMT contract_check (can never forge Ok(0)!)
        err_dyn_src = (
            "@strong_fault_rollback\n"
            "pub fn f(i32 c) -> i32 {\n"
            "    return err(c);\n"
            "}\n"
        )
        r = run_still(["--verify-contracts", "err_dyn_zero.wky"], tmp, {"err_dyn_zero.wky": err_dyn_src})
        assert r.returncode == 0, f"clamped dynamic err(c) failed SMT non-zero check:\n{r.stderr}"
        r = run_still(["--interp-func", "f", "--interp-args", "0", "err_dyn_zero.wky"], tmp,
                      {"err_dyn_zero.wky": err_dyn_src})
        assert r.returncode == 0 and "interp: 1" in r.stdout, (r.returncode, r.stdout, r.stderr)
        r = run_still(["--interp-func", "f", "--interp-args", "7", "err_dyn_zero.wky"], tmp,
                      {"err_dyn_zero.wky": err_dyn_src})
        assert r.returncode == 0 and "interp: 7" in r.stdout, (r.returncode, r.stdout, r.stderr)

        # (c) 1-arg `extern fn` lowers cleanly with exact LLVM parameter signature
        r = run_still(
            ["--emit-mir-ir", str(tmp / "ext1.ll"), "ext1.wky"], tmp,
            {
                "ext1.wky": (
                    "extern fn ext_sink(u32 x) -> void;\n"
                    "pub fn caller(u32 v) -> void { unsafe { ext_sink(v); } }\n"
                )
            },
        )
        assert r.returncode == 0, f"1-arg extern fn LLVM lowering failed:\n{r.stderr}"
        ext_ir = (tmp / "ext1.ll").read_text()
        assert "declare void @ext_sink(i32" in ext_ir and "call void @ext_sink(i32" in ext_ir, ext_ir

        # 21. Phase 2.5: @fallible_alloc rejects direct/transitive vec_push and shared(),
        #     allows try_own + vec_try_reserve with live failure/cleanup, and asm-gate rejects
        #     recursive @max_depth(1).
        r = run_still(
            ["--check-mir", "fallible_vec_push.wky"], tmp,
            {
                "fallible_vec_push.wky": (
                    "@boundary\n@effects(alloc)\n@fallible_alloc\n"
                    "pub fn f(i32 x) -> void {\n"
                    "    vec<i32> v = vec_new();\n"
                    "    vec_push(v, x);\n"
                    "}\n"
                )
            },
        )
        assert r.returncode != 0 and "vec_push" in r.stderr and "@fallible_alloc" in r.stderr, r.stderr

        r = run_still(
            ["--check-mir", "fallible_vec_push_trans.wky"], tmp,
            {
                "fallible_vec_push_trans.wky": (
                    "fn helper_push(mut vec<i32> v, i32 x) -> void { vec_push(v, x); }\n"
                    "@boundary\n@effects(alloc)\n@fallible_alloc\n"
                    "pub fn f(i32 x) -> void {\n"
                    "    vec<i32> v = vec_new();\n"
                    "    helper_push(mut v, x);\n"
                    "}\n"
                )
            },
        )
        assert r.returncode != 0 and "@fallible_alloc" in r.stderr, r.stderr

        r = run_still(
            ["--check-mir", "fallible_shared.wky"], tmp,
            {
                "fallible_shared.wky": (
                    "@boundary\n@effects(alloc)\n@fallible_alloc\n"
                    "pub fn f(u64 x) -> void {\n"
                    "    shared<u64> s = shared(x);\n"
                    "}\n"
                )
            },
        )
        assert r.returncode != 0 and "@fallible_alloc" in r.stderr, r.stderr

        r = run_still(
            ["--check-mir", "fallible_unchecked_reserve.wky"], tmp,
            {
                "fallible_unchecked_reserve.wky": (
                    "@boundary\n@effects(alloc)\n@fallible_alloc\n"
                    "pub fn f(i64 n) -> void {\n"
                    "    vec<i32> v = vec_new();\n"
                    "    vec_reserve(v, n);\n"
                    "}\n"
                )
            },
        )
        assert r.returncode != 0 and "@fallible_alloc" in r.stderr, r.stderr

        # Positive live execution: vec_try_reserve fails cleanly on huge capacity without aborting
        # and errdefer runs on fault exit.
        live_oom_src = (
            "@effects(alloc)\n@fallible_alloc\n"
            "pub fn i32 try_grow(i64 req, mut i32 cleaned) {\n"
            "    errdefer { cleaned = cleaned + 1; }\n"
            "    vec<i32> v = vec_new();\n"
            "    bool ok = vec_try_reserve(v, req);\n"
            "    if (!ok) { return err(1); }\n"
            "    return 0;\n"
            "}\n"
            "pub fn i32 main() {\n"
            "    i32 cleaned = 0;\n"
            "    i32 r1 = try_grow(9223372036854775800, mut cleaned);\n"
            "    i32 r2 = try_grow(4, mut cleaned);\n"
            "    if (r1 == 1 && r2 == 0 && cleaned == 1) { return 0; }\n"
            "    return 2;\n"
            "}\n"
        )
        live_bin = tmp / "live_oom_bin"
        r = run_still(["-o", str(live_bin), "live_oom.wky"], tmp, {"live_oom.wky": live_oom_src})
        assert r.returncode == 0, f"live_oom build failed:\n{r.stderr}"
        rr = subprocess.run([str(live_bin)], capture_output=True, text=True)
        assert rr.returncode == 0, f"live_oom runtime failed rc={rr.returncode}: {rr.stdout} {rr.stderr}"

        # Recursive @max_depth(1) must be rejected by --asm-gate (non-tail) and --vir-check (even tail-rec)
        rec_d1_src = (
            "@no_abort\n@requires(n < 100)\n@decreases(n)\n@max_depth(1)\n@max_stack(4096)\n"
            "pub fn u32 bad_rec(u32 n) {\n"
            "    if (n == 0) { return 0; }\n"
            "    return 1 ^ bad_rec(n - 1);\n"
            "}\n"
        )
        rec_obj = tmp / "rec_d1.o"
        r = run_still(["-O0", "--verify-contracts", "--asm-gate", "--emit-mir-obj", str(rec_obj), "rec_d1.wky"], tmp, {"rec_d1.wky": rec_d1_src})
        assert r.returncode != 0 and "max_depth" in r.stderr, (r.returncode, r.stdout, r.stderr)
        rec_tail_src = (
            "@no_abort\n@requires(n < 100)\n@decreases(n)\n@max_depth(1)\n"
            "pub fn u32 bad_tail(u32 n) {\n"
            "    if (n == 0) { return 0; }\n"
            "    return bad_tail(n - 1);\n"
            "}\n"
        )
        r = run_still(["--vir-check", "rec_tail.wky"], tmp, {"rec_tail.wky": rec_tail_src})
        assert r.returncode != 0 and "max_depth" in r.stderr, (r.returncode, r.stdout, r.stderr)

        # @effects(pure) on ordinary (non-@boundary) functions, unknown effect typos, and pure fn mutable global reads
        r = run_still(["--check-mir", "eff_pure_print.wky"], tmp, {
            "eff_pure_print.wky": "@effects(pure)\npub fn void f() { println(\"hi\"); }\n"
        })
        assert r.returncode != 0 and "undeclared effects" in r.stderr, (r.returncode, r.stderr)
        r = run_still(["--check-mir", "eff_pure_trans.wky"], tmp, {
            "eff_pure_trans.wky": "fn void p() { println(\"hi\"); }\n@effects(pure)\npub fn void f() { p(); }\n"
        })
        assert r.returncode != 0 and "undeclared effects" in r.stderr, (r.returncode, r.stderr)
        r = run_still(["--check-mir", "eff_typo.wky"], tmp, {
            "eff_typo.wky": "@effects(allco)\npub fn void f() { }\n"
        })
        assert r.returncode != 0 and "unknown effect 'allco'" in r.stderr, (r.returncode, r.stderr)
        r = run_still(["--check-mir", "pure_mut_glob.wky"], tmp, {
            "pure_mut_glob.wky": "i32 g = 1;\npure fn i32 f() { return g; }\n"
        })
        assert r.returncode != 0 and "mutable module globals" in r.stderr, (r.returncode, r.stderr)
        r = run_still(["--check-mir", "pure_trans_glob.wky"], tmp, {
            "pure_trans_glob.wky": "i32 g = 1;\nfn i32 rg() { return g; }\npure fn i32 f() { return rg(); }\n"
        })
        assert r.returncode != 0 and "mutable module globals" in r.stderr, (r.returncode, r.stderr)
        r = run_still(["--check-mir", "pure_const_glob_ok.wky"], tmp, {
            "pure_const_glob_ok.wky": "const i32 G = 7;\npure fn i32 f() { return G; }\n"
        })
        assert r.returncode == 0, (r.returncode, r.stderr)

    print("PASS: anti-gaming (Trojan Horse, over-claim, horizon blindness, strengthening, 20-node cap, zero-indirection, dual-anchor drift, assurance weakening, --strict-cert, relax_outputs, signed i32, --verify-contracts, embed/project, logic: int, transitive @effects, mixed signedness, unmodeled call fail-closed, @noalloc/@space/mut-havoc, Round 2-5 full regression suite)")


if __name__ == "__main__":
    main()
