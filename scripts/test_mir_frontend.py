#!/usr/bin/env python3
"""Migrated frontend -> wky_mir -> silent-read / two-slot origin / unique struct tests."""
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
    expect_err(
        "non_void_fallthrough",
        "enum Door { Open, Locked } fn Door door(bool locked) { if (locked) { return Door.Locked; } }",
        "may reach its end without a return value",
    )
    expect_err("bare_return", "fn i32 value() { return; }", "non-void function must return a value")
    expect_ok("unreachable_end", "fn i32 value() { while (true) { } }")
    save = "fn result<i32, i32> save() { return err(1); }"
    expect_err("ignored_result", save + "fn main() { save(); return 0; }", "unused result")
    expect_ok("explicit_result_discard", save + "fn main() { _ = save(); return 0; }")
    for label, declaration in [
        ("record", "struct Record { i32 field; } fn main() { Record x = {};"),
        ("option", "fn main() { option<i32> x = some(1);"),
        ("vec", "fn main() { vec<i32> x = vec_new();"),
    ]:
        expect_err("print_" + label, declaration + "println(x); return 0; }", "no built-in print format")
    expect_err("unknown_module", "import std.missing; fn main() { return 0; }", "unknown module 'std.missing'")

    # 1. view struct (silent read-only!) + vec<TokenView> + single-input inferred from(src)
    lex_src = """
view struct TokenView {
    []u8 text;
    u32 line;
}

pub fn lex([]u8 src) -> vec<TokenView> {
    vec<TokenView> out = vec_new();
    []u8 tok = read_view(src);
    vec_push(out, TokenView{text: tok, line: 1});
    return out;
}
"""
    r1 = expect_ok("lex_single_from", lex_src, emit=True)
    r2 = expect_ok("lex_single_from_repeat", lex_src, emit=True)
    assert "view struct TokenView" in r1.stdout, r1.stdout
    assert HASH_RE.search(r1.stdout).group(1) == HASH_RE.search(r2.stdout).group(1)

    # 2. Multi-input from(src) pass vs wrong param vs missing from()
    expect_ok("multi_from_ok", "fn pick([]u8 a, []u8 b) -> []u8 from(a) { return a; }\n")
    expect_err("multi_from_wrong", "fn pick([]u8 a, []u8 b) -> []u8 from(a) { return b; }\n", "MIR error [6]")
    expect_err("multi_from_missing", "fn pick([]u8 a, []u8 b) -> []u8 { return a; }\n", "MIR error [6]")

    expect_ok(
        "conformance_uses_effective_receiver_mode",
        """
interface Inspect { fn i32 read(self*); }
struct Cell { i32 number; }
impl Cell : Inspect { fn i32 read(mut self*) { return self.number; } }
""",
    )
    expect_err(
        "conformance_cannot_consume_borrowed_argument",
        """
interface Inspect { fn void read(self, owner<i32> value); }
struct Cell { i32 number; }
impl Cell : Inspect { fn void read(self, take owner<i32> value) { release(value); } }
""",
        "impl of 'Inspect' requires one matching method 'read'",
    )
    expect_err(
        "conforming_method_cannot_return_stack_view",
        """
interface Inspect { fn []i32 read(self*); }
struct Cell { i32 number; }
impl Cell : Inspect {
    fn []i32 read(self*) {
        [1]i32 storage = {7};
        return storage[0..1];
    }
}
""",
        "returned view borrows from local `storage`",
    )
    expect_err(
        "specialization_cannot_consume_borrowed_argument",
        """
interface Mark {}
struct Token { i32 id; }
impl Token : Mark {}
struct Wrap<T> { T value; }
impl Wrap<T> { fn void accept(self*, owner<i32> value) {} }
impl Wrap<T> specialize where T: Mark {
    fn void accept(self*, take owner<i32> value) { release(value); }
}
fn main() {
    Wrap<Token> wrapped = {};
    owner<i32> value = own(1);
    wrapped.accept(value);
    return 0;
}
""",
        "specialized method must preserve parameter access modes",
    )

    # 3. Hash sensitivity to from(...) changes
    ha = HASH_RE.search(expect_ok("hash_a", "fn pick([]u8 a, []u8 b) -> []u8 from(a) { return a; }\n", emit=True).stdout).group(1)
    hab = HASH_RE.search(expect_ok("hash_ab", "fn pick([]u8 a, []u8 b) -> []u8 from(a, b) { return a; }\n", emit=True).stdout).group(1)
    assert ha != hab

    # 4. Inline holds(src) and clause holds(out <- src) + missing holds rejected
    expect_ok(
        "inline_holds_ok",
        """
view struct TokenView { []u8 text; }
fn collect([]u8 src, mut vec<TokenView> out holds(src)) -> void {
    []u8 v = read_view(src);
    vec_push(out, TokenView{text: v});
}
""",
    )
    expect_ok(
        "clause_holds_ok",
        """
view struct TokenView { []u8 text; }
fn collect([]u8 src, mut vec<TokenView> out) -> void holds(out <- src) {
    []u8 v = read_view(src);
    vec_push(out, TokenView{text: v});
}
""",
    )
    expect_err(
        "missing_holds_bad",
        """
view struct TokenView { []u8 text; }
fn collect([]u8 src, mut vec<TokenView> out) -> void {
    []u8 v = read_view(src);
    vec_push(out, TokenView{text: v});
}
""",
        "MIR error [6]",
    )

    # 5. Forward call resolution: caller declared BEFORE callee still locks src!
    expect_err(
        "forward_transitive_holds_lock",
        """
view struct TokenView { []u8 text; }
fn caller(take heap<u8> src) -> void {
    vec<TokenView> out = vec_new();
    collect(src, mut out);
    release(src);
    TokenView popped = vec_pop(out);
}
fn collect(heap<u8> src, mut vec<TokenView> out holds(src)) -> void {
    []u8 v = read_view(src);
    vec_push(out, TokenView{text: v});
}
""",
        "MIR error [5]",
    )

    # 6. Local Heap escape & double move rejected
    expect_err(
        "escape_local_heap",
        "fn bad() -> []u8 { heap<u8> tmp = heap(16); []u8 v = read_view(tmp); return v; }\n",
        "MIR error [4]",
    )
    expect_err(
        "borrow_of_copy_local_outlives_scope",
        """
fn bad() -> i32 {
    []i32 view;
    {
        [1]i32 storage = {7};
        view = storage[0..1];
    }
    return view[0];
}
""",
        "MIR error [5]",
    )
    expect_err(
        "mutable_borrow_through_readonly_slice",
        "fn bad([]i32 view) -> void { auto element = &view[0]; }\n",
        "cannot create a mutable borrow of an immutable binding or view",
    )
    expect_err(
        "double_move",
        "fn bad(take heap<u8> x) -> void { heap<u8> y = move(x); heap<u8> z = move(x); }\n",
        "MIR error [2]",
    )

    # 7. unique struct / resource struct declaration-level ownership (no implicit copy)
    expect_err(
        "unique_double_move",
        """
unique struct Handle { i32 fd; }
fn bad(take Handle h) -> void {
    Handle a = move(h);
    Handle b = move(h);
}
""",
        "MIR error [2]",
    )
    expect_ok(
        "unique_struct_printed",
        """
resource struct Fd { i32 raw; }
pub fn pass(take Fd f) -> Fd { return f; }
""",
        emit=True,
    )

    # 8. heap<T> restricted to copyable inner types
    expect_err(
        "heap_non_copy_rejected",
        """
unique struct Token { i32 id; }
fn bad(heap<Token> h) -> void {}
""",
        "heap<T> is strictly for boxing plain copyable values",
    )

    # 9. Sending a view across a thread boundary rejected
    expect_err(
        "send_view_rejected",
        """
fn bad([]u8 src) -> void {
    []u8 v = read_view(src);
    thread_send(v);
}
""",
        "MIR error [9]",
    )

    # 10. Package manifest validation CLI checks
    p_ok = run_pkg('[package]\nname = "buf-spec"\nversion = "0.1.0"\nkind = "spec"\nentry = "src/spec.wky"\n')
    assert p_ok.returncode == 0 and json.loads(p_ok.stdout)["name"] == "buf-spec", p_ok.stderr
    p_bad = run_pkg('[package]\nname = "buf-spec"\nversion = "0.1.0"\nkind = "spec"\nentry = "src/spec.wky"\n[dependencies]\nbuf-impl = "../buf-impl"\n')
    assert p_bad.returncode != 0 and "only on other *-spec" in p_bad.stderr, p_bad.stderr

    print("PASS: mir-frontend (silent-read, view struct, two-slot holds, unique/resource struct, heap<T>, packages)")


if __name__ == "__main__":
    main()
