#!/usr/bin/env python3
"""End-to-end Phase 1 anti-gaming tests: @boundary, --strict-cert, Z3 delta-check."""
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
                "old.wky": "pub fn pick(read []u8 a, read []u8 b) -> read []u8 from(a) { return a; }\n",
                "new.wky": "pub fn pick(read []u8 a, read []u8 b) -> read []u8 from(a, b) { return a; }\n",
            },
        )
        assert r.returncode != 0 and "changed from(...)" in r.stderr, r.stderr

        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"],
            tmp,
            {
                "old.wky": "fn h(u64 x) -> u64 { return x; }\n@boundary\npub fn f(u64 x) -> u64 { return h(x); }\n",
                "new.wky": "@unsafe\nfn h(u64 x) -> u64 { return x; }\n@boundary\npub fn f(u64 x) -> u64 { return h(x); }\n",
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
            ("@boundary\npub fn f() -> void { Vec<u8> v = vec_new(); }\n", "@effects(pure)"),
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

        # 10. Parameter rename rejected
        r = run_still(
            ["--anchor-base", "old.wky", "new.wky"],
            tmp,
            {
                "old.wky": "@boundary\npub fn f(u64 x) -> u64 { return x; }\n",
                "new.wky": "@boundary\npub fn f(u64 y) -> u64 { return y; }\n",
            },
        )
        assert r.returncode != 0 and "renamed" in r.stderr, r.stderr

    print("PASS: anti-gaming (RingBuffer Trojan Horse, over-claim, horizon blindness, strengthening, 20-node cap, zero-indirection, dual-anchor drift, assurance weakening, --strict-cert, relax_outputs, param rename)")


if __name__ == "__main__":
    main()
