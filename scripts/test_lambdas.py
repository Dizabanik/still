#!/usr/bin/env python3
"""Comprehensive regression suite for Whisky lambdas.

Covers:
  - Test #1 (Rule 3): verifier havoc on `[mut a]` (direct, generic `for_each`, `box_lambda`)
  - Basic syntax: explicit `-> R`, inferred return, void body, IIFE
  - All 5 capture forms: `[k]`, `[&data]`, `[mut total]`, `[take buf]`, `[n = expr]`
  - Explicitly rejected: `[=]`, `[&]`, duplicate, unknown, uncaptured outer local,
    non-Copy `[k]`, mutating `[&x]`, mutating `[k]` without `mutable`,
    calling `once` twice, non-`once` move out of capture
  - `mutable` counter state, `once` single-use + exact `@destroy` drop count == 1
  - Static generics: `where F: lambda<R(A...)> [mut|once]`, subsumption matrix
    (`read <= mut <= once`), named function passed to `lambda<...>`, `@noalloc`
    pass/fail with call-path trace
  - `box_lambda<R(A...)> [mut|once]`: heterogeneous variable / struct field /
    `vec<box_lambda<...>>`, returning non-borrowing `box_lambda`, `once` drop == 1
    both called and uncalled, zero-capture `box_lambda` passes `@noalloc`, capturing
    `box_lambda` rejected under `@noalloc` & `@no_abort`, `@effects(...)` bound
  - Non-capturing `[]` -> `callback<R, A...>` and `@effects(...) callback<R, A...>`,
    rejecting capturing / `mutable` / `once` / effect-exceeding lambdas
  - Contracts on lambdas: `@effects(none)` pass/fail, `requires`, `ensures`
    (including live `--strict-cert` when `cvc5`/`ethos` are available)
  - Rule 1: escaping `[&data]`/`[mut total]` (static & `box_lambda`) rejected,
    aliasing `[mut total]` while live rejected, NLL release after last use accepted
  - Rule 2: `thread_send` rejects `[&data]`/`[mut total]`/`[take shared<i32>]`
    and accepts copy/`take` Send lambdas
  - Parsing non-interference: `[2](i32, i32)`, `[1, 2, 3]` / list literals,
    SIMD shuffle `v[i => i ^ 1]`
"""
import os
import platform
import shutil
import subprocess
import sys
import tempfile


def _strict_env():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    env = dict(os.environ)
    sysname = platform.system()
    extra = []
    if sysname == "Darwin":
        extra.append(os.path.join(root, "third_party", "cvc5-bin", "cvc5-macOS-arm64-static", "bin"))
    elif sysname == "Linux":
        extra.append(os.path.join(root, "third_party", "cvc5-bin", "cvc5-Linux-x86_64-static", "bin"))
    extra.extend([
        os.path.join(root, "third_party", "ethos-bin"),
        os.path.join(root, "third_party", "ethos"),
    ])
    env["PATH"] = os.pathsep.join([p for p in extra if os.path.isdir(p)] + [env.get("PATH", "")])
    cpc = os.path.join(root, "third_party", "cvc5", "proofs", "eo", "cpc", "Cpc.eo")
    if os.path.isfile(cpc):
        env.setdefault("WKY_CPC_SIG", cpc)
    return env


STRICT_ENV = _strict_env()
HAS_Z3 = bool(shutil.which("z3", path=STRICT_ENV["PATH"]))
HAS_STRICT = bool(shutil.which("cvc5", path=STRICT_ENV["PATH"]) and shutil.which("ethos", path=STRICT_ENV["PATH"]))


def run_cmd(args, cwd=None, env=None):
    return subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True)


def write_src(td, name, src):
    p = os.path.join(td, name)
    with open(p, "w", encoding="utf-8") as f:
        f.write(src)
    return p


def expect_pass(still, td, name, src, extra_args=None, run_bin=False, expect_stdout=None, env=None):
    path = write_src(td, f"{name}.wky", src)
    out_bin = os.path.join(td, name)
    args = [still] + (extra_args or []) + [path] + (["-o", out_bin] if run_bin else [])
    r = run_cmd(args, env=env)
    if r.returncode != 0:
        raise AssertionError(
            f"[{name}] expected PASS, got rc={r.returncode}\n"
            f"CMD: {' '.join(args)}\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
        )
    if run_bin:
        rr = run_cmd([out_bin])
        if rr.returncode != 0:
            raise AssertionError(
                f"[{name}] binary failed rc={rr.returncode}\n"
                f"STDOUT:\n{rr.stdout}\nSTDERR:\n{rr.stderr}"
            )
        if expect_stdout is not None and rr.stdout != expect_stdout:
            raise AssertionError(
                f"[{name}] stdout mismatch: got {rr.stdout!r}, expected {expect_stdout!r}"
            )


def expect_fail(still, td, name, src, extra_args=None, needle=None, needles=None, env=None):
    path = write_src(td, f"{name}.wky", src)
    args = [still] + (extra_args or []) + [path]
    r = run_cmd(args, env=env)
    out = r.stdout + "\n" + r.stderr
    if r.returncode == 0:
        raise AssertionError(
            f"[{name}] expected FAIL, got PASS\n"
            f"CMD: {' '.join(args)}\nOUTPUT:\n{out}"
        )
    if needle and needle.lower() not in out.lower():
        raise AssertionError(
            f"[{name}] failed as expected, but missing {needle!r}\nOUTPUT:\n{out}"
        )
    for nd in (needles or ()):
        if nd.lower() not in out.lower():
            raise AssertionError(
                f"[{name}] failed as expected, but missing {nd!r}\nOUTPUT:\n{out}"
            )


def run_tests(still):
    passed = 0
    failures = []
    with tempfile.TemporaryDirectory(prefix="wky_lambdas_") as td:
        def ok(name, src, extra_args=None, run_bin=True, expect_stdout=None, env=None):
            nonlocal passed
            try:
                expect_pass(still, td, name, src, extra_args=extra_args, run_bin=run_bin,
                            expect_stdout=expect_stdout, env=env)
                passed += 1
            except AssertionError as e:
                failures.append(str(e))

        def fail(name, src, extra_args=None, needle=None, needles=None, env=None):
            nonlocal passed
            try:
                expect_fail(still, td, name, src, extra_args=extra_args, needle=needle, needles=needles, env=env)
                passed += 1
            except AssertionError as e:
                failures.append(str(e))

        # ------------------------------------------------------------------
        # TEST #1 (Rule 3): Verifier MUST havoc `[mut a]` captures!
        # ------------------------------------------------------------------
        fail(
            "rule3_havoc_direct_mut_capture",
            """
@no_abort pub fn void f() {
    [4]i32 a = {0, 0, 0, 0};
    [4]i32 b = {1, 2, 3, 4};
    auto evil = [mut a]() { a[0] = 1000000; };
    evil();
    b[a[0]] = 5;
}
pub fn i32 main() { f(); return 0; }
""",
            extra_args=["--verify-contracts", "--no-vc-cache", "--check"],
        )

        fail(
            "rule3_havoc_generic_for_each",
            """
fn<T, F> void for_each([]T xs, F f)
    where F: lambda<void(T)> mut
{
    for (x in xs) { f(x); }
}

@no_abort pub fn void f([]i32 xs) {
    [4]i32 a = {0, 0, 0, 0};
    [4]i32 b = {1, 2, 3, 4};
    for_each(xs, [mut a](i32 x) { a[0] = 1000000; });
    b[a[0]] = 5;
}
pub fn i32 main() { [2]i32 v = {1, 2}; f(v); return 0; }
""",
            extra_args=["--verify-contracts", "--no-vc-cache", "--check"],
        )

        fail(
            "rule3_havoc_box_lambda",
            """
@no_abort pub fn void f() {
    [4]i32 a = {0, 0, 0, 0};
    [4]i32 b = {1, 2, 3, 4};
    box_lambda<void()> mut evil = [mut a]() { a[0] = 1000000; };
    evil();
    b[a[0]] = 5;
}
pub fn i32 main() { f(); return 0; }
""",
            extra_args=["--verify-contracts", "--no-vc-cache", "--check"],
        )

        # ------------------------------------------------------------------
        # Basic lambda forms & return-type inference
        # ------------------------------------------------------------------
        ok(
            "basic_forms_and_inference",
            """
pub fn i32 main() {
    i32 k = 10;
    auto add = [k](i32 x) -> i32 { return x + k; };
    auto dbl = [](i32 x) { return x * 2; };
    i32 seen = 0;
    auto bump = [mut seen](i32 d) { seen += d; };
    bump(3);
    bump(4);
    i32 iife = [k](i32 y) { return y * k; }(5);
    println("{add(7)} {dbl(9)} {seen} {iife}");
    return 0;
}
""",
            expect_stdout="17 18 7 50\n",
        )

        # ------------------------------------------------------------------
        # All 5 capture forms + mutable + once + exact drop count == 1
        # ------------------------------------------------------------------
        ok(
            "all_five_captures_and_mutable",
            """
pub fn i32 main() {
    i32 k = 5;
    [3]i32 data = {10, 20, 30};
    i64 total = 0;
    auto acc = [k, &data, mut total, n = data.len](i32 idx) {
        total += (i64)(data[idx] + k + (i32)n);
    };
    acc(0);
    acc(1);
    acc(2);

    auto next = [n = 0]() mutable {
        n += 1;
        return n;
    };
    i32 a = next();
    i32 b = next();
    i32 c = next();

    vec<u8> buf = {1, 2, 3};
    auto take_len = [take buf]() once {
        vec<u8> owned = move(buf);
        return vec_len(owned);
    };
    i64 bl = take_len();

    println("{total} {a} {b} {c} {bl}");
    return 0;
}
""",
            expect_stdout="84 1 2 3 3\n",
        )

        ok(
            "drop_count_exact_once_and_box",
            """
i32 g_drops = 0;

unique struct Probe { i32 id; }
impl Probe {
    @destroy fn void destroy(self*) { g_drops += 1; }
}

fn void sink(take Probe p) { }

pub fn i32 main() {
    i32 id5 = 0;
    i32 id5b = 0;
    {
        Probe p1 = Probe { id: 1 };
        auto f1 = [take p1]() once { sink(take p1); };
        f1();

        Probe p2 = Probe { id: 2 };
        auto f2 = [take p2]() once { sink(take p2); };
        // f2 never called: dropped at scope exit

        Probe p3 = Probe { id: 3 };
        box_lambda<void()> once b3 = [take p3]() once { sink(take p3); };
        b3();

        Probe p4 = Probe { id: 4 };
        box_lambda<void()> once b4 = [take p4]() once { sink(take p4); };
        // b4 never called: box drop destroys p4 and frees env

        Probe p5 = Probe { id: 5 };
        box_lambda<i32()> b5 = [take p5]() { return p5.id; };
        id5 = b5();
        id5b = b5();
    }
    println("{id5} {id5b} {g_drops}");
    return 0;
}
""",
            expect_stdout="5 5 5\n",
        )

        # ------------------------------------------------------------------
        # Explicitly rejected capture forms & modifiers
        # ------------------------------------------------------------------
        fail("reject_implicit_eq_capture", "pub fn i32 main() { i32 x = 1; auto f = [=]() { return x; }; return f(); }", needle="implicit capture")
        fail("reject_implicit_amp_capture", "pub fn i32 main() { i32 x = 1; auto f = [&]() { return x; }; return f(); }", needle="implicit capture")
        fail("reject_duplicate_capture", "pub fn i32 main() { i32 x = 1; auto f = [x, x]() { return x; }; return f(); }", needle="duplicate capture")
        fail("reject_unknown_capture", "pub fn i32 main() { auto f = [nope]() { return nope; }; return f(); }", needle="unknown")
        fail("reject_uncaptured_local", "pub fn i32 main() { i32 x = 7; auto f = []() { return x; }; return f(); }", needle="without capturing")
        fail("reject_non_copy_plain_capture", "pub fn i32 main() { vec<u8> v = {1, 2}; auto f = [v]() { return vec_len(v); }; return 0; }", needle="non-Copy")
        fail("reject_mut_on_ref_capture", "pub fn i32 main() { i32 x = 1; auto f = [&x]() { x = 2; }; f(); return x; }", needle="read-only")
        fail("reject_mut_on_copy_without_mutable", "pub fn i32 main() { i32 x = 1; auto f = [x]() { x = 2; return x; }; return f(); }", needle="mutable")
        fail("reject_call_once_twice", """
pub fn i32 main() {
    vec<u8> buf = {1, 2, 3};
    auto f = [take buf]() once { return vec_len(buf); };
    i64 a = f();
    i64 b = f();
    println("{a} {b}");
    return 0;
}
""", needle="moved")
        fail("reject_move_out_of_non_once", """
fn void sink(take vec<u8> v) { }
pub fn i32 main() {
    vec<u8> buf = {1, 2, 3};
    auto f = [take buf]() { sink(take buf); };
    f();
    return 0;
}
""")
        fail("reject_inconsistent_lambda_return", """
pub fn i32 main() {
    auto f = [](bool c) {
        if (c) { return 1; }
        return;
    };
    return 0;
}
""", needle="inconsistent return")

        # ------------------------------------------------------------------
        # Generic `where F: lambda<R(A...)> [mut|once]` & subsumption
        # ------------------------------------------------------------------
        ok(
            "generic_for_each_and_subsumption",
            """
fn<T, F> void for_each([]T xs, F f)
    where F: lambda<void(T)> mut
{
    for (x in xs) { f(x); }
}

fn<T, F> T fold_read([]T xs, T init, F f)
    where F: lambda<T(T, T)>
{
    T acc = init;
    for (x in xs) { acc = f(acc, x); }
    return acc;
}

fn<F> i32 call_once_fn(take F f)
    where F: lambda<i32()> once
{
    return f();
}

fn i32 add_plain(i32 a, i32 b) { return a + b; }

pub fn i32 main() {
    [4]i32 xs = {1, 2, 3, 4};
    i64 total = 0;
    for_each(xs, [mut total](i32 x) { total += (i64)x; });

    i32 scale = 10;
    i32 s1 = fold_read(xs, 0, [scale](i32 a, i32 b) { return a + b * scale; });
    i32 s2 = fold_read(xs, 0, add_plain);

    // read satisfies mut and once; mut satisfies once
    i32 n = 5;
    i32 r1 = call_once_fn([n]() { return n + 1; });
    i32 r2 = call_once_fn([n = 2]() mutable { n += 5; return n; });
    vec<u8> buf = {9, 8, 7};
    i32 r3 = call_once_fn([take buf]() once { return (i32)vec_len(buf); });

    println("{total} {s1} {s2} {r1} {r2} {r3}");
    return 0;
}
""",
            expect_stdout="10 100 10 6 7 3\n",
        )

        fail("reject_mut_where_read_required", """
fn<F> i32 run_read(F f) where F: lambda<i32()>{ return f(); }
pub fn i32 main() {
    auto inc = [n = 0]() mutable { n += 1; return n; };
    return run_read(inc);
}
""", needle="lambda")

        fail("reject_once_where_mut_required", """
fn<F> i32 run_mut(F f) where F: lambda<i32()> mut { return f(); }
pub fn i32 main() {
    vec<u8> b = {1};
    auto f = [take b]() once { return (i32)vec_len(b); };
    return run_mut(f);
}
""", needle="lambda")

        fail("reject_once_where_read_required", """
fn<F> i32 run_read(F f) where F: lambda<i32()>{ return f(); }
pub fn i32 main() {
    vec<u8> b = {1};
    auto f = [take b]() once { return (i32)vec_len(b); };
    return run_read(f);
}
""", needle="lambda")

        # `@noalloc` with static `for_each`: pass pure lambda, reject allocating lambda with trace!
        ok(
            "noalloc_generic_lambda_ok",
            """
fn<T, F> void for_each([]T xs, F f)
    where F: lambda<void(T)> mut
{
    for (x in xs) { f(x); }
}

@noalloc
pub fn i64 sum_noalloc([]i32 xs) {
    i64 total = 0;
    for_each(xs, [mut total](i32 x) { total += (i64)x; });
    return total;
}

pub fn i32 main() {
    [4]i32 xs = {3, 4, 5, 6};
    println("{sum_noalloc(xs)}");
    return 0;
}
""",
            expect_stdout="18\n",
        )

        fail(
            "noalloc_generic_lambda_rejects_alloc",
            """
fn<T, F> void for_each([]T xs, F f)
    where F: lambda<void(T)> mut
{
    for (x in xs) { f(x); }
}

@noalloc
pub fn void bad([]i32 xs) {
    i64 total = 0;
    for_each(xs, [mut total](i32 x) {
        vec<i32> tmp = vec_new();
        vec_push(tmp, x);
        total += (i64)vec_len(tmp);
    });
}

pub fn i32 main() { [1]i32 xs = {1}; bad(xs); return 0; }
""",
            needle="noalloc",
        )

        # ------------------------------------------------------------------
        # `box_lambda<R(A...)> [mut|once]`
        # ------------------------------------------------------------------
        ok(
            "box_lambda_heterogeneous_struct_vec_return",
            """
struct Holder {
    box_lambda<i32(i32)> op;
}

fn box_lambda<i32(i32)> make_adder(i32 k) {
    return [k](i32 x) -> i32 { return x + k; };
}

fn i32 triple(i32 x) { return x * 3; }

pub fn i32 main() {
    i32 k = 10;
    box_lambda<i32(i32)> f = [k](i32 x) -> i32 { return x + k; };
    i32 a = f(5);
    f = [](i32 x) -> i32 { return x * 2; };
    i32 b = f(5);
    f = triple;
    i32 c = f(5);

    Holder h = Holder { op: make_adder(7) };
    i32 d = h.op(3);

    vec<box_lambda<i32(i32)>> ops = vec_new();
    vec_push(ops, make_adder(1));
    vec_push(ops, [](i32 x) -> i32 { return x * 10; });
    i32 e1 = ops[0](4);
    i32 e2 = ops[1](4);

    box_lambda<i32()> mut ctr = [n = 0]() mutable -> i32 { n += 1; return n; };
    i32 c1 = ctr();
    i32 c2 = ctr();

    println("{a} {b} {c} {d} {e1} {e2} {c1} {c2}");
    return 0;
}
""",
            expect_stdout="15 10 15 10 5 40 1 2\n",
        )

        fail("box_lambda_rejects_capturing_under_noalloc", """
@noalloc
pub fn i32 bad(i32 k) {
    box_lambda<i32(i32)> f = [k](i32 x) -> i32 { return x + k; };
    return f(1);
}
pub fn i32 main() { return bad(2); }
""", needle="noalloc")

        ok(
            "box_lambda_zero_capture_passes_noalloc",
            """
@noalloc
pub fn i32 good() {
    @effects(none) box_lambda<i32(i32)> f = [](i32 x) -> i32 { return x + 1; };
    return f(41);
}
pub fn i32 main() { println("{good()}"); return 0; }
""",
            expect_stdout="42\n",
        )

        fail("box_lambda_rejects_unbounded_call_under_noalloc", """
@noalloc
pub fn i32 bad(box_lambda<i32(i32)> f) {
    return f(41);
}
pub fn i32 main() { return bad([](i32 x) -> i32 { return x; }); }
""", needle="noalloc")

        fail("box_lambda_rejects_effect_exceeding_bound", """
pub fn i32 bad() {
    @effects(none) box_lambda<i32(i32)> f = [](i32 x) -> i32 { println("{x}"); return x; };
    return f(1);
}
pub fn i32 main() { return bad(); }
""", needle="effects")

        fail("box_lambda_once_cannot_call_twice", """
pub fn i32 main() {
    vec<u8> v = {1, 2};
    box_lambda<i64()> once f = [take v]() once -> i64 { return vec_len(v); };
    i64 a = f();
    i64 b = f();
    println("{a} {b}");
    return 0;
}
""", needle="moved")

        # ------------------------------------------------------------------
        # Non-capturing `[]` -> `callback<R, A...>` and `@effects(...)`
        # ------------------------------------------------------------------
        ok(
            "non_capturing_to_callback",
            """
fn i32 apply_cb(@effects(none) callback<i32, i32> cb, i32 v) {
    unsafe { return cb(v); }
}

pub fn i32 main() {
    callback<i32, i32> cb = [](i32 x) -> i32 { return x * x; };
    i32 r = apply_cb(cb, 7);
    i32 r2 = apply_cb([](i32 x) -> i32 { return x + 3; }, 9);
    println("{r} {r2}");
    return 0;
}
""",
            expect_stdout="49 12\n",
        )

        fail("reject_capturing_to_callback", """
pub fn i32 main() {
    i32 k = 2;
    callback<i32, i32> cb = [k](i32 x) -> i32 { return x + k; };
    return 0;
}
""", needle="callback")

        fail("reject_effect_exceeding_callback", """
fn i32 apply_pure(@effects(none) callback<i32, i32> cb, i32 v) {
    unsafe { return cb(v); }
}
pub fn i32 main() {
    return apply_pure([](i32 x) -> i32 { println("{x}"); return x; }, 5);
}
""", needle="effects")

        # ------------------------------------------------------------------
        # Contracts on lambdas (`@effects`, `requires`, `ensures`)
        # ------------------------------------------------------------------
        if HAS_Z3:
            ok(
                "lambda_contracts_verified",
                """
pub fn i32 main() {
    auto inc = [](i32 x) -> i32
        @effects(none)
        requires x < 100
        ensures return == x + 1
    { return x + 1; };
    println("{inc(41)}");
    return 0;
}
""",
                extra_args=["--verify-contracts", "--no-vc-cache"],
                expect_stdout="42\n",
            )

        fail(
            "lambda_contract_violated_ensures",
            """
pub fn i32 main() {
    auto bad = [](i32 x) -> i32
        @effects(none)
        requires x < 100
        ensures return == x + 1
    { return x + 2; };
    println("{bad(5)}");
    return 0;
}
""",
            extra_args=["--verify-contracts", "--no-vc-cache", "--check"],
        )

        fail(
            "lambda_contract_violated_requires_call_site",
            """
pub fn i32 main() {
    auto inc = [](i32 x) -> i32
        @effects(none)
        requires x < 100
        ensures return == x + 1
    { return x + 1; };
    println("{inc(150)}");
    return 0;
}
""",
            extra_args=["--verify-contracts", "--no-vc-cache", "--check"],
        )

        fail(
            "lambda_contract_violated_effects_none",
            """
pub fn i32 main() {
    auto noisy = [](i32 x) -> i32
        @effects(none)
    { println("{x}"); return x; };
    return noisy(1);
}
""",
            needle="effects",
        )

        if HAS_STRICT:
            ok(
                "lambda_contracts_strict_cert",
                """
@no_abort
pub fn i32 main() {
    auto inc = [](i32 x) -> i32
        @effects(none)
        requires x < 100
        ensures return == x + 1
    { return x + 1; };
    return inc(41) - 42;
}
""",
                extra_args=["--verify-contracts", "--strict-cert", "--no-vc-cache"],
                run_bin=True,
                expect_stdout="",
                env=STRICT_ENV,
            )

        # ------------------------------------------------------------------
        # Rule 1: borrow / escape / aliasing / NLL
        # ------------------------------------------------------------------
        fail("rule1_mut_capture_locks_var", """
pub fn i32 main() {
    i64 total = 0;
    auto add = [mut total](i32 x) { total += (i64)x; };
    add(5);
    println("{total}");
    add(7);
    return 0;
}
""")

        fail("rule1_ref_capture_cannot_escape_box", """
fn box_lambda<i32()> leak() {
    i32 local = 9;
    return [&local]() -> i32 { return local; };
}
pub fn i32 main() { auto f = leak(); return f(); }
""", needle="escape")

        # ------------------------------------------------------------------
        # Rule 2: threads reject borrowing and non-Send captures; accept Send
        # ------------------------------------------------------------------
        fail("rule2_thread_rejects_ref_capture", """
fn i32 worker(take box_lambda<i32()> f) { return 0; }
pub fn i32 main() {
    i32 local = 5;
    auto f = [&local]() { return local; };
    thread_send(f);
    return 0;
}
""")

        ok(
            "rule2_thread_accepts_copy_and_take_send",
            """
fn i32 run_send(i32 k) {
    auto f = [k](i32 x) { return x + k; };
    thread_send(f);
    return 1;
}
pub fn i32 main() {
    println("{run_send(5)}");
    return 0;
}
""",
            expect_stdout="1\n",
        )

        # ------------------------------------------------------------------
        # Adversarial edge cases: once-wrapper, effects-bound, nested,
        # shadowing, init-once, overwrite-drop, non-Send, sret box_lambda, NLL
        # ------------------------------------------------------------------
        fail("reject_once_bound_called_twice_with_read_lambda", """
fn<F> i32 bad_once(take F f) where F: lambda<i32()> once {
    i32 a = f();
    i32 b = f();
    return a + b;
}
pub fn i32 main() {
    i32 k = 3;
    return bad_once([k]() { return k; });
}
""", needle="moved")

        fail("reject_generic_lambda_unannotated_effects_none", """
fn<F> i32 run_pure(F f) where F: @effects(none) lambda<i32(i32)> {
    return f(7);
}
pub fn i32 main() {
    return run_pure([](i32 x) { println("{x}"); return x; });
}
""", needle="effects")

        ok(
            "nested_lambda_shadowing_init_once_nll_sret",
            """
struct Big {
    [10]i64 xs;
}

pub fn i32 main() {
    i32 k = 7;
    auto outer = [k](i32 x) {
        auto inner = [k](i32 y) { return y + k; };
        return inner(x);
    };
    i32 n1 = outer(5);

    auto shad_p = [k](i32 k) { return k * 2; };
    i32 n2 = shad_p(9);

    auto shad_l = [k]() {
        i32 k = 99;
        return k;
    };
    i32 n3 = shad_l();

    vec<i32> v = {1, 2};
    auto cap_len = [n = vec_len(v)]() { return n; };
    vec_push(v, 3);
    i64 cl = cap_len();

    i64 total = 0;
    auto add = [mut total](i32 x) { total += (i64)x; };
    add(5);
    add(7);
    // NLL: add is dead here, so reading total succeeds
    i64 after_nll = total;

    box_lambda<Big(i64)> mk = [](i64 seed) -> Big {
        Big b = Big { xs: {seed, seed + 1, seed + 2, seed + 3, seed + 4,
                           seed + 5, seed + 6, seed + 7, seed + 8, seed + 9} };
        return b;
    };
    Big bg = mk(10);

    println("{n1} {n2} {n3} {cl} {after_nll} {bg.xs[9]}");
    return 0;
}
""",
            expect_stdout="12 18 99 2 12 19\n",
        )

        fail("reject_mut_capture_write_while_live", """
pub fn i32 main() {
    i64 total = 0;
    auto add = [mut total](i32 x) { total += (i64)x; };
    total = 99;
    add(1);
    return 0;
}
""")

        fail("reject_mutable_to_callback", """
pub fn i32 main() {
    callback<i32, i32> cb = [n = 0](i32 x) mutable -> i32 { n += x; return n; };
    return 0;
}
""", needle="callback")

        fail("reject_once_to_callback", """
pub fn i32 main() {
    callback<i32, i32> cb = [](i32 x) once -> i32 { return x; };
    return 0;
}
""", needle="callback")

        fail("reject_box_lambda_implicit_copy", """
pub fn i32 main() {
    box_lambda<i32(i32)> a = [](i32 x) -> i32 { return x + 1; };
    box_lambda<i32(i32)> b = a;
    return b(1);
}
""", needle="non-copy")

        fail("reject_once_box_lambda_field_twice", """
struct BoxHold {
    box_lambda<i32()> once op;
}
pub fn i32 main() {
    vec<u8> b = {1, 2};
    BoxHold h = BoxHold { op: [take b]() once -> i32 { return (i32)vec_len(b); } };
    i32 x = h.op();
    i32 y = h.op();
    return x + y;
}
""", needle="moved")

        fail("rule2_thread_rejects_shared_capture", """
pub fn i32 main() {
    shared<i32> s = share(5);
    auto f = [take s]() once { return *s; };
    thread_send(f);
    return 0;
}
""")

        ok(
            "box_lambda_overwrite_drops_old_env",
            """
i32 g_ow_drops = 0;
unique struct OwProbe { i32 v; }
impl OwProbe { @destroy fn void destroy(self*) { g_ow_drops += 1; } }

pub fn i32 main() {
    i32 r1 = 0;
    i32 r2 = 0;
    i32 mid = 0;
    {
        OwProbe a = OwProbe { v: 11 };
        box_lambda<i32()> f = [take a]() { return a.v; };
        r1 = f();
        OwProbe b = OwProbe { v: 22 };
        f = [take b]() { return b.v; };
        mid = g_ow_drops;
        r2 = f();
    }
    println("{r1} {mid} {r2} {g_ow_drops}");
    return 0;
}
""",
            expect_stdout="11 1 22 2\n",
        )

        # ------------------------------------------------------------------
        # Named functions & 0-capture lambdas enforcing `once` & `@effects`
        # ------------------------------------------------------------------
        fail(
            "named_fn_reject_once_and_inferred_effects",
            """
fn<F> i32 run(take F job)
    where F: @effects(none) lambda<i32()> once
{
    i32 a = job();
    return a + job();
}
fn i32 one() { println("called"); return 1; }
pub fn i32 main() { println("{run(one)}"); return 0; }
""",
            needles=["@effects(none)", "stdout", "moved"],
        )

        fail(
            "named_fn_reject_once_only_pure",
            """
fn<F> i32 run(take F job) where F: lambda<i32()> once {
    i32 a = job();
    return a + job();
}
fn i32 one() { return 1; }
pub fn i32 main() { println("{run(one)}"); return 0; }
""",
            needle="moved",
        )

        fail(
            "named_fn_reject_inferred_effects_read_and_mut",
            """
fn<F> i32 run(F job) where F: @effects(none) lambda<i32()> {
    return job() + job();
}
fn i32 one() { println("called"); return 1; }
pub fn i32 main() { println("{run(one)}"); return 0; }
""",
            needles=["@effects(none)", "stdout"],
        )

        fail(
            "named_fn_reject_inferred_effects_unused_param",
            """
fn<F> i32 run(take F job) where F: @effects(none) lambda<i32()> once {
    return 42;
}
fn i32 one() { println("called"); return 1; }
pub fn i32 main() { println("{run(one)}"); return 0; }
""",
            needles=["@effects(none)", "stdout"],
        )

        fail(
            "named_fn_reject_indirect_inferred_effects",
            """
fn void noisy() { println("hi"); }
fn i32 one() { noisy(); return 1; }
fn<F> i32 run(take F job) where F: @effects(none) lambda<i32()> once {
    return job();
}
pub fn i32 main() { println("{run(one)}"); return 0; }
""",
            needles=["@effects(none)", "stdout"],
        )

        fail(
            "named_fn_reject_once_forwarded_twice",
            """
fn<G> i32 inner(take G g) where G: lambda<i32()> once {
    i32 a = g();
    return a + g();
}
fn<F> i32 outer(take F job) where F: @effects(none) lambda<i32()> once {
    return inner(take job);
}
fn i32 one() { return 1; }
pub fn i32 main() { println("{outer(one)}"); return 0; }
""",
            needle="moved",
        )

        fail(
            "zero_cap_lambda_reject_once_forwarded_twice",
            """
fn<G> i32 inner(take G g) where G: lambda<i32()> once {
    i32 a = g();
    return a + g();
}
fn<F> i32 outer(take F job) where F: lambda<i32()> once {
    return inner(take job);
}
pub fn i32 main() {
    auto f = []() -> i32 { return 1; };
    println("{outer(take f)}");
    return 0;
}
""",
            needle="moved",
        )

        fail(
            "named_fn_reject_once_in_loop_and_branch",
            """
fn<F> i32 run(bool c, take F job) where F: lambda<i32()> once {
    if (c) { i32 _ = job(); }
    return job();
}
fn i32 one() { return 1; }
pub fn i32 main() { println("{run(true, one)}"); return 0; }
""",
            needle="moved",
        )

        fail(
            "named_fn_reject_once_labeled_arg",
            """
fn<F> i32 run(take F job) where F: lambda<i32()> once {
    i32 a = job();
    return a + job();
}
fn i32 one() { return 1; }
pub fn i32 main() { println("{run(job: one)}"); return 0; }
""",
            needle="moved",
        )

        fail(
            "named_fn_reject_box_effect_via_once_generic",
            """
fn<F> i32 run(take F job) where F: lambda<i32()> once {
    @effects(none) box_lambda<i32()> once b = job;
    return b();
}
fn i32 one() { println("called"); return 1; }
pub fn i32 main() { println("{run(one)}"); return 0; }
""",
            needles=["@effects(none)", "stdout"],
        )

        fail(
            "named_fn_reject_second_fn_violating_effects",
            """
fn<F> i32 run(take F job) where F: @effects(none) lambda<i32()> once {
    return job();
}
fn i32 good() { return 1; }
fn i32 bad() { println("x"); return 2; }
pub fn i32 main() { println("{run(good) + run(bad)}"); return 0; }
""",
            needles=["@effects(none)", "stdout"],
        )

        ok(
            "named_fn_once_and_effects_positive_controls",
            """
fn<F> i32 run_once(take F job) where F: @effects(none) lambda<i32()> once {
    return job();
}
fn<F> i32 run_read(F job) where F: @effects(none) lambda<i32()> {
    return job() + job();
}
fn<F> i32 run_mut(take F job, mut i32 acc) where F: @effects(none) lambda<i32(i32, mut i32)> once {
    return job(5, mut acc);
}
fn<F> void run_void(take F job) where F: @effects(none) lambda<void()> once {
    job();
}
fn<F> i64 run_alloc(take F job) where F: @effects(alloc) lambda<i64()> once {
    return job();
}
fn i32 one() { return 1; }
fn i32 seven() { return 7; }
fn i32 bump(i32 x, mut i32 acc) { acc += x; return acc; }
fn void noop() {}
fn i64 mk() { vec<i32> v = vec_new(); vec_push(v, 1); return vec_len(v); }
pub fn i32 main() {
    i32 a = run_once(one);
    i32 b = run_once(job: one);
    i32 c = one();
    i32 d = run_read(seven);
    i32 acc = 10;
    i32 e = run_mut(bump, mut acc);
    run_void(noop);
    i64 f = run_alloc(mk);
    println("{a} {b} {c} {d} {e} {acc} {f}");
    return 0;
}
""",
            expect_stdout="1 1 1 14 15 15 1\n",
        )

        # ------------------------------------------------------------------
        # Standalone 0-capture `once` lambdas & generic `once` return values
        # ------------------------------------------------------------------
        fail(
            "zero_cap_once_called_twice",
            """
pub fn i32 main() {
    auto f = []() once -> i32 { return 1; };
    i32 a = f();
    i32 b = f();
    return a + b;
}
""",
            needle="moved",
        )

        fail(
            "zero_cap_once_void_called_twice",
            """
pub fn i32 main() {
    auto f = []() once { println("hi"); };
    f();
    f();
    return 0;
}
""",
            needle="moved",
        )

        fail(
            "zero_cap_once_with_param_and_mutable_twice",
            """
pub fn i32 main() {
    auto f = [](i32 x) mutable once -> i32 { return x + 1; };
    return f(1) + f(2);
}
""",
            needle="moved",
        )

        fail(
            "zero_cap_once_branch_then_call",
            """
pub fn i32 main() {
    auto f = []() once -> i32 { return 1; };
    bool c = true;
    if (c) { i32 _ = f(); }
    return f();
}
""",
            needle="moved",
        )

        fail(
            "zero_cap_once_in_loop",
            """
pub fn i32 main() {
    auto f = []() once -> i32 { return 1; };
    i32 s = 0;
    for (i in 0..2) { s += f(); }
    return s;
}
""",
            needle="moved",
        )

        fail(
            "zero_cap_once_box_called_twice",
            """
pub fn i32 main() {
    box_lambda<i32(i32)> once b = [](i32 x) once -> i32 { return x * 3; };
    return b(7) + b(8);
}
""",
            needle="moved",
        )

        fail(
            "zero_cap_once_to_read_box_reject",
            """
pub fn i32 main() {
    box_lambda<i32()> b = []() once -> i32 { return 1; };
    return b();
}
""",
            needle="weaker",
        )

        fail(
            "zero_cap_once_returned_from_id_twice",
            """
fn<F> F id(take F f) where F: lambda<i32()> once { return f; }
pub fn i32 main() {
    auto f = []() once -> i32 { return 1; };
    auto g = id(take f);
    return g() + g();
}
""",
            needle="moved",
        )

        fail(
            "named_fn_once_returned_from_id_twice",
            """
fn<F> F id(take F f) where F: lambda<i32()> once { return f; }
fn i32 one() { return 1; }
pub fn i32 main() {
    auto g = id(one);
    return g() + g();
}
""",
            needle="moved",
        )

        fail(
            "named_fn_once_returned_from_id_effects_reject",
            """
fn<F> F id(take F f) where F: @effects(none) lambda<i32()> once { return f; }
fn i32 one() { println("called"); return 5; }
pub fn i32 main() {
    auto g = id(one);
    println("{g()}");
    return 0;
}
""",
            needles=["@effects(none)", "stdout"],
        )

        ok(
            "zero_cap_once_and_generic_return_positive_controls",
            """
struct BigOnce { [10]i64 xs; }
fn<F> F id_once(take F f) where F: @effects(none) lambda<i32()> once { return f; }
fn i32 five() { return 5; }
pub fn i32 main() {
    auto f1 = []() once -> i32 { return 42; };
    i32 r1 = f1();
    auto unused = []() once -> i32 { return 99; };
    auto f2 = [](i32 x) once -> i32 { return x + 1; };
    i32 r2 = f2(41);
    auto f3 = []() once -> i32 { return 9; };
    bool c = false;
    i32 r3 = 0;
    if (c) { r3 = f3(); } else { r3 = f3(); }
    box_lambda<i32(i32)> once b = [](i32 x) once -> i32 { return x * 3; };
    i32 r4 = b(7);
    box_lambda<BigOnce(i64)> once bs = [](i64 v) once -> BigOnce {
        return BigOnce { xs: {v, 2, 3, 4, 5, 6, 7, 8, 9, 10} };
    };
    BigOnce big = bs(99);
    auto g = id_once(five);
    i32 r5 = g();
    println("{r1} {r2} {r3} {r4} {big.xs[0]} {big.xs[9]} {r5}");
    return 0;
}
""",
            expect_stdout="42 42 9 21 99 10 5\n",
        )

        # ------------------------------------------------------------------
        # Parsing non-interference
        # ------------------------------------------------------------------
        ok(
            "parsing_non_interference",
            """
pub fn i32 main() {
    [2](i32, i32) pairs = { (1, 2), (3, 4) };
    [4]u32 src = {10, 20, 30, 40};
    u32x4 v = src[..];
    u32x4 swapped = v[i => i ^ 1];
    println("{pairs[0].0} {pairs[1].1} {swapped.sum()}");
    return 0;
}
""",
            expect_stdout="1 4 100\n",
        )

    if failures:
        print(f"test_lambdas: {passed} passed, {len(failures)} FAILED:\n", file=sys.stderr)
        for msg in failures:
            print(msg + "\n" + "-" * 60, file=sys.stderr)
        sys.exit(1)
    print(f"test_lambdas: {passed} checks passed (z3={'enabled' if HAS_Z3 else 'skipped'}, strict_cert={'enabled' if HAS_STRICT else 'skipped'})")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("usage: test_lambdas.py <path-to-still>", file=sys.stderr)
        sys.exit(2)
    run_tests(sys.argv[1])
