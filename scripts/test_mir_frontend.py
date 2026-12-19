#!/usr/bin/env python3
"""End-to-end frontend -> wky_mir -> ownership/origin verifier tests."""
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

STILL = Path(sys.argv[1]).resolve()
HASH_RE = re.compile(r"// wky_mir_sha256: ([0-9a-f]{64})")


def run_mir(source: str, emit: bool = False):
    with tempfile.NamedTemporaryFile("w", suffix=".wky", delete=False) as f:
        f.write(source)
        path = f.name
    try:
        args = [str(STILL), "--check-mir"]
        if emit:
            args.append("--emit-mir")
        args.append(path)
        return subprocess.run(args, capture_output=True, text=True)
    finally:
        os.unlink(path)


def run_pkg(content: str):
    with tempfile.NamedTemporaryFile("w", suffix=".toml", delete=False) as f:
        f.write(content)
        path = f.name
    try:
        return subprocess.run(
            [str(STILL), "--validate-package", path],
            capture_output=True,
            text=True,
        )
    finally:
        os.unlink(path)


def expect_ok(name: str, src: str, emit: bool = False):
    r = run_mir(src, emit=emit)
    assert r.returncode == 0, f"{name} failed (rc={r.returncode}):\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
    return r


def expect_err(name: str, src: str, needle: str):
    r = run_mir(src, emit=False)
    assert r.returncode != 0, f"{name} unexpectedly succeeded:\n{r.stdout}"
    assert needle in r.stderr, f"{name} expected {needle!r} in stderr, got:\n{r.stderr}"


def main():
    # 1. view struct + Vec<TokenView> + single-input inferred from(src) + deterministic hash
    lex_src = """
view struct TokenView {
    read []u8 text;
    u32 line;
}

pub fn lex(read []u8 src) -> Vec<TokenView> {
    Vec<TokenView> out = vec_new();
    read []u8 tok = read_view(src);
    vec_push(out, tok);
    return out;
}
"""
    r1 = expect_ok("lex_single_from", lex_src, emit=True)
    r2 = expect_ok("lex_single_from_repeat", lex_src, emit=True)
    assert "view struct TokenView" in r1.stdout, r1.stdout
    h1 = HASH_RE.search(r1.stdout).group(1)
    h2 = HASH_RE.search(r2.stdout).group(1)
    assert h1 == h2, (h1, h2)

    # 2. Multi-input from(src) pass vs wrong param vs missing from()
    expect_ok(
        "multi_from_ok",
        """
fn pick(read []u8 a, read []u8 b) -> read []u8 from(a) {
    return a;
}
""",
    )
    expect_err(
        "multi_from_wrong",
        """
fn pick(read []u8 a, read []u8 b) -> read []u8 from(a) {
    return b;
}
""",
        "MIR error [6]",
    )
    expect_err(
        "multi_from_missing",
        """
fn pick(read []u8 a, read []u8 b) -> read []u8 {
    return a;
}
""",
        "MIR error [6]",
    )

    # 3. Hash sensitivity to from(...) changes
    ha = HASH_RE.search(
        expect_ok(
            "hash_a",
            "fn pick(read []u8 a, read []u8 b) -> read []u8 from(a) { return a; }\n",
            emit=True,
        ).stdout
    ).group(1)
    hab = HASH_RE.search(
        expect_ok(
            "hash_ab",
            "fn pick(read []u8 a, read []u8 b) -> read []u8 from(a, b) { return a; }\n",
            emit=True,
        ).stdout
    ).group(1)
    assert ha != hab, "widening from(a) to from(a, b) must change MIR SHA-256"

    # 4. Inline holds(src) and clause holds(out <- src) + missing holds rejected
    expect_ok(
        "inline_holds_ok",
        """
view struct TokenView {
    read []u8 text;
}
fn collect(read []u8 src, mut Vec<TokenView> out holds(src)) -> void {
    read []u8 v = read_view(src);
    vec_push(out, v);
}
""",
    )
    expect_ok(
        "clause_holds_ok",
        """
view struct TokenView {
    read []u8 text;
}
fn collect(read []u8 src, mut Vec<TokenView> out) -> void holds(out <- src) {
    read []u8 v = read_view(src);
    vec_push(out, v);
}
""",
    )
    expect_err(
        "missing_holds_bad",
        """
view struct TokenView {
    read []u8 text;
}
fn collect(read []u8 src, mut Vec<TokenView> out) -> void {
    read []u8 v = read_view(src);
    vec_push(out, v);
}
""",
        "MIR error [6]",
    )

    # 5. Forward call resolution: caller declared BEFORE callee still locks src!
    expect_err(
        "forward_transitive_holds_lock",
        """
view struct TokenView {
    read []u8 text;
}
fn caller(take owner<u8> src) -> void {
    Vec<TokenView> out = vec_new();
    collect(src, out);
    release(src);
    read []u8 popped = vec_pop(out);
}
fn collect(read owner<u8> src, mut Vec<TokenView> out holds(src)) -> void {
    read []u8 v = read_view(src);
    vec_push(out, v);
}
""",
        "MIR error [5]",
    )

    # 6. Local owner escape rejected
    expect_err(
        "escape_local_owner",
        """
fn bad() -> read []u8 {
    owner<u8> tmp = own(16);
    read []u8 v = read_view(tmp);
    return v;
}
""",
        "MIR error [4]",
    )

    # 7. Double move rejected
    expect_err(
        "double_move",
        """
fn bad(take owner<u8> x) -> void {
    owner<u8> y = move(x);
    owner<u8> z = move(x);
}
""",
        "MIR error [2]",
    )

    # 8. Self-invalidating vec_push rejected
    expect_err(
        "self_push",
        """
fn bad() -> void {
    Vec<read []u8> v = vec_new();
    read []u8 elem = read_view(v[0]);
    vec_push(v, elem);
}
""",
        "MIR error [5]",
    )

    # 9. if (i != j) disjointness enables swap(mut arr[i], mut arr[j])
    expect_ok(
        "swap_with_ne_ok",
        """
fn swap_elem(mut u8 a, mut u8 b) -> void {}
fn good(mut Vec<u8> arr, i32 i, i32 j) -> void {
    if (i != j) {
        swap_elem(arr[i], arr[j]);
    }
}
""",
    )
    expect_err(
        "swap_without_ne_bad",
        """
fn swap_elem(mut u8 a, mut u8 b) -> void {}
fn bad(mut Vec<u8> arr, i32 i, i32 j) -> void {
    swap_elem(arr[i], arr[j]);
}
""",
        "MIR error [3]",
    )

    # 10. Canonical for-loop induction enables Vec<mut []u8> push
    expect_ok(
        "for_loop_vec_mut_ok",
        """
fn good(mut Vec<u8> buf, i32 n) -> void {
    Vec<mut []u8> out = vec_new();
    for (i32 i = 0; i < n; i = i + 1) {
        mut []u8 el = mut_view(buf[i]);
        vec_push(out, el);
    }
}
""",
    )

    # 11. Per-field slot(0) / slot(1) in view struct literal + extraction
    slot_ok = expect_ok(
        "slot_pair_view",
        """
view struct PairView {
    read []u8 first slot(0);
    read []u8 second slot(1);
}
fn make_pair(read []u8 a, read []u8 b) -> PairView from(a:slot(0), b:slot(1)) {
    PairView p = PairView { first: a, second: b };
    return p;
}
""",
        emit=True,
    )
    assert "slot(0)" in slot_ok.stdout and "slot(1)" in slot_ok.stdout, slot_ok.stdout

    # 12. Sending a view across a channel rejected
    expect_err(
        "send_view_rejected",
        """
fn bad(chan<read []u8> ch, read []u8 src) -> void {
    read []u8 v = read_view(src);
    ch <- v;
}
""",
        "MIR error [9]",
    )

    # 13. Package manifest validation CLI checks
    p_ok = run_pkg(
        '[package]\nname = "buf-spec"\nversion = "0.1.0"\nkind = "spec"\nentry = "src/spec.wky"\n'
    )
    assert p_ok.returncode == 0, p_ok.stderr
    meta = json.loads(p_ok.stdout)
    assert meta["name"] == "buf-spec" and len(meta["hash"]) == 64
    p_bad = run_pkg(
        '[package]\nname = "buf-spec"\nversion = "0.1.0"\nkind = "spec"\nentry = "src/spec.wky"\n'
        '[dependencies]\nbuf-impl = "../buf-impl"\n'
    )
    assert p_bad.returncode != 0
    assert "only on other *-spec" in p_bad.stderr, p_bad.stderr

    print("PASS: mir-frontend (13 end-to-end parser -> wky_mir -> verifier & package tests)")


if __name__ == "__main__":
    main()
