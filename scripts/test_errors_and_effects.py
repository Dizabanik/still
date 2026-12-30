#!/usr/bin/env python3
import os
import shutil
import subprocess
import sys
import tempfile


def _strict_env():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    env = dict(os.environ)
    extra = [
        os.path.join(root, "third_party", "cvc5-bin", "cvc5-macOS-arm64-static", "bin"),
        os.path.join(root, "third_party", "cvc5-bin", "cvc5-Linux-x86_64-static", "bin"),
        os.path.join(root, "third_party", "ethos-bin"),
        os.path.join(root, "third_party", "ethos"),
    ]
    env["PATH"] = os.pathsep.join([p for p in extra if os.path.isdir(p)] + [env.get("PATH", "")])
    cpc = os.path.join(root, "third_party", "cvc5", "proofs", "eo", "cpc", "Cpc.eo")
    if os.path.isfile(cpc):
        env.setdefault("WKY_CPC_SIG", cpc)
    return env


STRICT_ENV = _strict_env()
HAS_STRICT = bool(shutil.which("cvc5", path=STRICT_ENV["PATH"]) and shutil.which("ethos", path=STRICT_ENV["PATH"]))


def run_cmd(args, cwd=None, env=None):
    return subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True)


def write_src(td, name, src):
    path = os.path.join(td, name)
    with open(path, "w", encoding="utf-8") as f:
        f.write(src)
    return path


def expect_pass(still, td, name, src, extra_args=None, run_bin=False, expect_stdout=None, env=None):
    path = write_src(td, f"{name}.wky", src)
    args = [still] + (extra_args or []) + [path]
    if run_bin:
        out_bin = os.path.join(td, name)
        args = [still] + (extra_args or []) + [path, "-o", out_bin]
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
                f"[{name}] binary exited rc={rr.returncode}\nSTDOUT:\n{rr.stdout}\nSTDERR:\n{rr.stderr}"
            )
        if expect_stdout is not None and rr.stdout != expect_stdout:
            raise AssertionError(
                f"[{name}] stdout mismatch: got {rr.stdout!r}, expected {expect_stdout!r}"
            )
    print(f"PASS: {name}")


def expect_fail(still, td, name, src, extra_args=None, must_contain=None, must_not_contain=None):
    path = write_src(td, f"{name}.wky", src)
    args = [still] + (extra_args or []) + [path]
    r = run_cmd(args)
    combined = r.stdout + "\n" + r.stderr
    if r.returncode == 0:
        raise AssertionError(
            f"[{name}] expected FAIL, got PASS\nCMD: {' '.join(args)}\nOUTPUT:\n{combined}"
        )
    for needle in (must_contain or []):
        if needle not in combined:
            raise AssertionError(
                f"[{name}] expected {needle!r} in output:\n{combined}"
            )
    # The runner's temporary directory can itself contain "0x".
    diagnostic = combined.replace(os.path.realpath(td), "").replace(str(td), "")
    for banned in (must_not_contain or []):
        if banned in diagnostic:
            raise AssertionError(
                f"[{name}] unexpected {banned!r} in output:\n{combined}"
            )
    print(f"PASS (rejected): {name}")


def main():
    def run_all():
        failures = []
        still_path = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "build-cmake/still")
        def check(fn, *args, **kwargs):
            try:
                fn(*args, **kwargs)
            except AssertionError as e:
                failures.append(str(e))
                print(f"FAIL: {e.args[0].splitlines()[0]}")
        return still_path, failures, check

    still, failures, check = run_all()
    with tempfile.TemporaryDirectory(prefix="still_err_eff_") as td:
        # --- Issues 1 & 2: contract casts & canonical slice loops ---
        expect_pass(
            still, td, "contract_cast_u128_u64",
            """
@no_abort
pub fn u128 widen128(u32 x)
    ensures result == (u128)x
{
    return (u128)x;
}

@no_abort
pub fn u64 widen64(u32 x)
    ensures result == (u64)x
{
    return (u64)x;
}
""",
            ["--verify-contracts", "--check", "--no-vc-cache"],
        )
        expect_pass(
            still, td, "canonical_slice_loops",
            """
@no_abort
pub fn void clear_slice(mut []u8 buf) {
    for (i in 0..buf.len) {
        buf[i] = 0;
    }
}

@no_abort
pub fn void clear_slice_step1(mut []u8 buf) {
    for (i in 0..buf.len step 1) {
        buf[i] = 0;
    }
}

pub fn void grayscale([]u8 rgb, mut []u8 gray)
    requires rgb.len == 3 * gray.len && gray.len % 16 == 0
{
    for (u64 i = 0; i < gray.len; i += 16) {
        auto (r, g, b) = unzip3<u8x16>(rgb[3*i..]);
        u16x16 y = wide(r)*77 + wide(g)*150 + wide(b)*29;
        gray[i..] = narrow<u8>(y >> 8);
    }
}
""",
            ["--verify-contracts", "--check", "--no-vc-cache"],
        )

        # --- Stage 0: effects & error fixes ---
        expect_fail(
            still, td, "s0_effects_none_prints_plain",
            """
@effects(none)
pub fn void f() {
    println("hi");
}
""",
            ["--check"],
            must_contain=["@effects(none)", "stdout"],
            must_not_contain=["0x"],
        )
        expect_fail(
            still, td, "s0_effects_none_prints_boundary",
            """
@boundary
@effects(none)
pub fn void f() {
    println("hi");
}
""",
            ["--check"],
            must_contain=["@effects(none)", "stdout"],
            must_not_contain=["0x"],
        )
        expect_fail(
            still, td, "s0_effects_typo",
            """
@effects(allco)
pub fn void f() {}
""",
            ["--check"],
            must_contain=["allco"],
        )
        expect_pass(
            still, td, "s0_effects_io_allows_stdout",
            """
@effects(io)
pub fn void f() {
    println("ok");
}
""",
            ["--check"],
        )
        expect_fail(
            still, td, "s0_effects_io_rejects_alloc",
            """
@effects(io)
pub fn void f() {
    owner<i32> p = own(1);
}
""",
            ["--check"],
            must_contain=["@effects(", "alloc"],
            must_not_contain=["0x"],
        )
        expect_fail(
            still, td, "s0_pure_reads_mut_global",
            """
i32 g = 0;
pure fn i32 f() {
    return g;
}
""",
            ["--check"],
            must_contain=["pure", "global"],
        )
        expect_fail(
            still, td, "s0_pure_writes_mut_global",
            """
i32 g = 0;
pure fn void f() {
    g = 5;
}
""",
            ["--check"],
            must_contain=["pure", "global"],
        )
        expect_pass(
            still, td, "s0_pure_allows_const_and_alloc",
            """
const i32 C = 41;
pure fn i32 f() {
    owner<i32> p = own(1);
    *p = C + 1;
    return *p;
}
pub fn i32 main() {
    println("{f()}");
    return 0;
}
""",
            run_bin=True,
            expect_stdout="42\n",
        )
        expect_fail(
            still, td, "s0_unannotated_extern_is_all_effects",
            """
extern "c" fn void ext_mystery();
@effects(none)
pub fn void f() {
    unsafe { ext_mystery(); }
}
""",
            ["--check"],
            must_contain=["@effects(none)", "all", "ext_mystery"],
        )
        expect_pass(
            still, td, "s0_annotated_extern_allowed",
            """
@effects(none)
extern "c" fn i32 ext_pure(i32 x);
@effects(none)
pub fn i32 f(i32 x) {
    i32 r = 0;
    unsafe { r = ext_pure(x); }
    return r;
}
""",
            ["--check"],
        )
        expect_fail(
            still, td, "s0_ignored_result",
            """
enum MyErr { Bad }
fn result<i32, MyErr> save() { return ok(1); }
pub fn i32 main() {
    save();
    return 0;
}
""",
            ["--check"],
            must_contain=["unused result", "_ = expression;"],
        )
        expect_pass(
            still, td, "s0_discard_result_ok",
            """
enum MyErr { Bad }
fn result<i32, MyErr> save() { return ok(1); }
pub fn i32 main() {
    _ = save();
    return 0;
}
""",
            ["--check"],
        )
        expect_pass(
            still, td, "s0_no_abort_returns_err_variant",
            """
enum E { A, B }
@no_abort
pub fn result<i32, E> fail_b() {
    return err(E.B);
}
""",
            ["--verify-contracts", "--check", "--no-vc-cache"],
        )

        # Anchor check: enum drift & named effects
        base_enum = write_src(td, "base_enum.wky", """
pub enum ApiErr { A, B }
pub fn result<i32, ApiErr> op(i32 x) { return ok(x); }
""")
        expect_fail(
            still, td, "s0_anchor_added_variant",
            """
pub enum ApiErr { A, B, C }
pub fn result<i32, ApiErr> op(i32 x) { return ok(x); }
""",
            ["--check", "--anchor-base", base_enum],
            must_contain=["added variant 'C'"],
        )
        expect_fail(
            still, td, "s0_anchor_removed_variant",
            """
pub enum ApiErr { A }
pub fn result<i32, ApiErr> op(i32 x) { return ok(x); }
""",
            ["--check", "--anchor-base", base_enum],
            must_contain=["removed or renamed variant 'B'"],
        )
        base_eff = write_src(td, "base_eff.wky", """
@boundary
@effects(none)
pub fn void ping() {}
""")
        expect_fail(
            still, td, "s0_anchor_effect_names",
            """
@effects(stdout)
@no_abort
@total
extern "c" fn void ext_log();
@boundary
@effects(stdout)
pub fn void ping() { unsafe { ext_log(); } }
""",
            ["--check", "--anchor-base", base_eff],
            must_contain=["none", "stdout"],
            must_not_contain=["0x"],
        )

        # --- Stage 1: @from & else (NO bare `try x`!) ---
        expect_fail(
            still, td, "s1_no_bare_try",
            """
enum E { A }
fn result<i32, E> f() { return ok(1); }
fn result<i32, E> g() {
    auto x = try f();
    return ok(x);
}
""",
            ["--check"],
        )
        expect_pass(
            still, td, "s1_from_and_else_owned_single_drop",
            """
i32 g_drops = 0;
i32 g_evals = 0;

struct OwnedIo {
    i32 code;
}
impl OwnedIo {
    @destroy
    fn void destroy(self*) {
        g_drops = g_drops + 1;
    }
}

struct OwnedParse {
    i32 pos;
}
impl OwnedParse {
    @destroy
    fn void destroy(self*) {
        g_drops = g_drops + 1;
    }
}

enum AppError {
    @from Io(OwnedIo),
    @from Parse(OwnedParse),
    BadUser(OwnedParse),
}

fn result<i32, OwnedIo> step_io(bool fail) {
    if (fail) { return err(OwnedIo { code: 7 }); }
    return ok(10);
}

fn result<i32, OwnedParse> step_parse(bool fail) {
    g_evals = g_evals + 1;
    if (fail) { return err(OwnedParse { pos: 3 }); }
    return ok(32);
}

fn result<i32, AppError> run_try(bool fi, bool fp) {
    auto a = try(step_io(fi));
    auto b = try(step_parse(fp));
    return ok(a + b);
}

fn result<i32, AppError> run_else(bool fp) {
    auto b = step_parse(fp) else (e) {
        return err(AppError.BadUser(take e));
    };
    return ok(b);
}

fn option<i32> maybe_val(bool okv) {
    if (okv) { return some(9); }
    return none();
}

fn i32 test_opt(bool okv) {
    auto v = maybe_val(okv) else { return -1; };
    return v;
}

pub fn i32 main() {
    auto r1 = run_try(false, false);
    auto r2 = run_try(true, false);
    auto r3 = run_try(false, true);
    auto r4 = run_else(true);
    i32 o1 = test_opt(true);
    i32 o2 = test_opt(false);
    i32 s = 0;
    match (move(r1)) { ok(v) => { s = s + v; } err(e) => {} }
    match (move(r2)) { ok(v) => {} err(e) => { match (move(e)) { Io(x) => { s = s + x.code; } Parse(x) => {} BadUser(x) => {} } } }
    match (move(r3)) { ok(v) => {} err(e) => { match (move(e)) { Io(x) => {} Parse(x) => { s = s + x.pos; } BadUser(x) => {} } } }
    match (move(r4)) { ok(v) => {} err(e) => { match (move(e)) { Io(x) => {} Parse(x) => {} BadUser(x) => { s = s + x.pos * 10; } } } }
    println("{s} {o1} {o2} {g_evals} {g_drops}");
    return 0;
}
""",
            run_bin=True,
            expect_stdout="82 9 -1 3 3\n",
        )
        # Verify destructor count on @from + else == exactly 3 (r2, r3, r4 each dropped once)!
        expect_pass(
            still, td, "s1_from_drop_count_exact",
            """
i32 g_drops = 0;
struct OwnedErr { i32 id; }
impl OwnedErr {
    @destroy
    fn void destroy(self*) { g_drops = g_drops + 1; }
}
enum OuterErr {
    @from Inner(OwnedErr),
    Ctx(OwnedErr),
}
fn result<i32, OwnedErr> fail_inner() { return err(OwnedErr { id: 1 }); }
fn result<i32, OuterErr> via_try() {
    auto x = try(fail_inner());
    return ok(x);
}
fn result<i32, OuterErr> via_else() {
    auto x = fail_inner() else (e) {
        return err(OuterErr.Ctx(take e));
    };
    return ok(x);
}
fn void run_once() {
    auto a = via_try();
    auto b = via_else();
    _ = a;
    _ = b;
}
pub fn i32 main() {
    run_once();
    println("{g_drops}");
    return 0;
}
""",
            run_bin=True,
            expect_stdout="2\n",
        )
        expect_fail(
            still, td, "s1_from_bad_arity_zero",
            """
enum E { @from Empty }
""",
            ["--check"],
            must_contain=["exactly one payload field"],
        )
        expect_fail(
            still, td, "s1_from_bad_arity_two",
            """
enum E { @from Pair(i32, i32) }
""",
            ["--check"],
            must_contain=["exactly one payload field"],
        )
        expect_fail(
            still, td, "s1_from_duplicate_type",
            """
enum E {
    @from A(i32),
    @from B(i32),
}
""",
            ["--check"],
            must_contain=["duplicate @from"],
        )
        expect_fail(
            still, td, "s1_from_duplicate_alias_type",
            """
type Code = i32;
enum E {
    @from A(i32),
    @from B(Code),
}
""",
            ["--check"],
            must_contain=["duplicate @from"],
        )
        expect_fail(
            still, td, "s1_from_no_chaining",
            """
struct A { i32 x; }
enum B { @from FromA(A) }
enum C { @from FromB(B) }
fn result<i32, A> fa() { return err(A { x: 1 }); }
fn result<i32, C> fc() {
    auto v = try(fa());
    return ok(v);
}
""",
            ["--check"],
            must_contain=["do not chain"],
        )
        expect_fail(
            still, td, "s1_else_fallthrough",
            """
enum E { Bad }
fn result<i32, E> f() { return ok(1); }
pub fn i32 main() {
    auto x = f() else (e) {
        println("fallthrough");
    };
    return x;
}
""",
            ["--check"],
            must_contain=["must diverge"],
        )
        expect_fail(
            still, td, "s1_else_partial_if_fallthrough",
            """
enum E { Bad }
fn result<i32, E> f() { return ok(1); }
pub fn i32 g(bool c) {
    auto x = f() else (e) {
        if (c) { return 0; }
    };
    return x;
}
""",
            ["--check"],
            must_contain=["must diverge"],
        )
        expect_pass(
            still, td, "s1_else_both_if_diverge_and_loop",
            """
enum E { Bad }
fn result<i32, E> f(i32 i) {
    if (i == 2) { return err(E.Bad); }
    return ok(i);
}
pub fn i32 main() {
    i32 sum = 0;
    for (i in 0..5) {
        auto x = f(i) else (e) { continue; };
        sum = sum + x;
    }
    i32 first = f(2) else (e) {
        if (sum > 0) { return 0; } else { return 1; }
    };
    return first;
}
""",
            run_bin=True,
            expect_stdout="",
        )
        expect_fail(
            still, td, "s1_else_binding_on_option",
            """
fn option<i32> f() { return none(); }
pub fn i32 g() {
    auto x = f() else (e) { return 0; };
    return x;
}
""",
            ["--check"],
            must_contain=["option<T>"],
        )

        # --- Stage 2: call paths, interface bounds, blocking under lock ---
        expect_fail(
            still, td, "s2_call_path_trace_noalloc",
            """
fn void record() {
    owner<i32> p = own(1);
}
@noalloc
pub fn void log_all() {
    record();
}
""",
            ["--check"],
            must_contain=["log_all", "allocates", "log_all calls record", "record calls"],
        )
        expect_fail(
            still, td, "s2_interface_bound_declared_exceeded",
            """
interface Writer {
    @effects(none)
    fn void write(self);
}
struct Bad {}
impl Bad : Writer {
    @effects(stdout)
    fn void write(self) { println("x"); }
}
""",
            ["--check"],
            must_contain=["requires one matching method 'write'"],
        )
        expect_fail(
            still, td, "s2_interface_bound_inferred_exceeded",
            """
interface Writer {
    @effects(none)
    fn void write(self);
}
struct Bad {}
impl Bad : Writer {
    fn void write(self) { println("x"); }
}
""",
            ["--check"],
            must_contain=["@effects(none)", "stdout"],
        )
        expect_pass(
            still, td, "s2_interface_bound_allows_less",
            """
interface Writer {
    @effects(io)
    fn i32 write(self);
}
struct Quiet {}
impl Quiet : Writer {
    fn i32 write(self) { return 1; }
}
pub fn i32 main() {
    Quiet q = Quiet {};
    return q.write() - 1;
}
""",
            run_bin=True,
        )
        expect_fail(
            still, td, "s2_blocking_under_lock_transitive",
            """
@effects(blocking, syscall)
extern "c" fn u32 sleep(u32 sec);
@effects(blocking, syscall)
fn void helper() {
    unsafe { _ = sleep(0); }
}
@effects(sync, blocking, syscall)
pub fn void f() {
    lock_acquire(1);
    helper();
    lock_release(1);
}
""",
            ["--check-concurrency"],
            must_contain=["blocking", "helper", "sleep"],
        )

        # --- Stage 3: effect polymorphism (compile-time Fn & bounded callback) ---
        expect_pass(
            still, td, "s3_for_each_noalloc_pass",
            """
i32 g_total = 0;
fn void record(i32 x) {
    g_total = g_total + x;
}
fn<T, F> void for_each([]T items, F f)
    where F: Fn(T)
{
    for (x in items) { f(x); }
}
@noalloc
pub fn void log_all([]i32 xs) {
    for_each(xs, record);
}
pub fn i32 main() {
    [4]i32 data = {1, 2, 3, 4};
    log_all(data[..]);
    println("{g_total}");
    return 0;
}
""",
            run_bin=True,
            expect_stdout="10\n",
        )
        expect_fail(
            still, td, "s3_for_each_noalloc_reject_alloc",
            """
fn void bad_record(i32 x) {
    owner<i32> p = own(1);
}
fn<T, F> void for_each([]T items, F f)
    where F: Fn(T)
{
    for (x in items) { f(x); }
}
@noalloc
pub fn void log_all([]i32 xs) {
    for_each(xs, bad_record);
}
""",
            ["--check"],
            must_contain=["log_all", "allocates", "log_all calls for_each", "bad_record"],
        )
        expect_pass(
            still, td, "s3_fn_return_and_mut_param",
            """
fn i32 inc(i32 x) { return x + 1; }
fn void bump(mut i32 x) { x = x + 10; }
fn<T, R, F> R apply_one(T v, F f)
    where F: Fn(T) -> R
{
    return f(v);
}
fn<T, F> void apply_mut(mut T v, F f)
    where F: Fn(mut T)
{
    f(mut v);
}
pub fn i32 main() {
    i32 a = apply_one(5, inc);
    apply_mut(mut a, bump);
    println("{a}");
    return 0;
}
""",
            run_bin=True,
            expect_stdout="16\n",
        )
        expect_pass(
            still, td, "s3_bounded_callback_accepts_subset",
            """
@c_abi
pub fn void pure_cb(i32 x) {}
@effects(sync)
fn void subscribe(@effects(sync) callback<void, i32> on_item) {
    unsafe { on_item(7); }
}
pub fn i32 main() {
    subscribe(pure_cb);
    return 0;
}
""",
            run_bin=True,
        )
        expect_fail(
            still, td, "s3_bounded_callback_rejects_alloc",
            """
@c_abi
pub fn void alloc_cb(i32 x) {
    owner<i32> p = own(1);
}
fn void subscribe(@effects(sync) callback<void, i32> on_item) {}
pub fn void main_bad() {
    subscribe(alloc_cb);
}
""",
            ["--check"],
            must_contain=["callback expects @effects(sync)", "alloc", "alloc_cb"],
        )
        expect_fail(
            still, td, "s3_bounded_callback_rejects_unbounded_cb",
            """
fn void subscribe(@effects(sync) callback<void, i32> on_item) {}
pub fn void fwd(callback<void, i32> cb) {
    subscribe(cb);
}
""",
            ["--check"],
            must_contain=["callback expects @effects(sync)", "all"],
        )
        expect_pass(
            still, td, "s3_bounded_callback_subtypes_to_unbounded",
            """
fn void take_any(callback<void, i32> cb) {}
pub fn void fwd(@effects(none) callback<void, i32> cb) {
    take_any(cb);
}
""",
            ["--check"],
        )
        expect_fail(
            still, td, "s3_bounded_callback_branch_merge",
            """
@c_abi
pub fn void ok_cb(i32 x) {}
@c_abi
pub fn void alloc_cb(i32 x) {
    owner<i32> p = own(1);
}
fn void subscribe(@effects(sync) callback<void, i32> on_item) {}
pub fn void pick(bool c) {
    callback<void, i32> cb = c ? ok_cb : alloc_cb;
    subscribe(cb);
}
""",
            ["--check"],
            must_contain=["callback expects @effects(sync)", "alloc"],
        )
        # Adversarial edge cases
        expect_pass(
            still, td, "adv_no_abort_from_and_else",
            """
enum IoErr { Eof }
enum ParseErr { Syntax }
enum AppErr {
    @from Io(IoErr),
    @from Parse(ParseErr),
    Bad(ParseErr),
}
@no_abort
fn result<i32, IoErr> read_i(bool bad) {
    if (bad) { return err(IoErr.Eof); }
    return ok(10);
}
@no_abort
fn result<i32, ParseErr> parse_p(bool bad) {
    if (bad) { return err(ParseErr.Syntax); }
    return ok(32);
}
@no_abort
pub fn result<i32, AppErr> load(bool a, bool b) {
    auto x = try(read_i(a));
    auto y = parse_p(b) else (e) { return err(AppErr.Bad(e)); };
    return ok(x +% y);
}
""",
            ["--verify-contracts", "--check", "--no-vc-cache"],
        )
        expect_fail(
            still, td, "adv_pure_transitive_mut_global",
            """
i32 g = 0;
fn i32 read_g() { return g; }
pure fn i32 bad_pure() { return read_g(); }
""",
            ["--check"],
            must_contain=["global", "bad_pure calls read_g"],
        )
        expect_pass(
            still, td, "adv_for_each_nested_and_multi",
            """
i32 g_sum = 0;
fn void add1(i32 x) { g_sum = g_sum + x; }
fn void add2(i32 x) { g_sum = g_sum + x * 2; }
fn<T, F> void inner([]T items, F f) where F: Fn(T) {
    for (x in items) { f(x); }
}
fn<T, F> void outer([]T items, F f) where F: Fn(T) {
    inner(items, f);
}
pub fn i32 main() {
    [3]i32 xs = {1, 2, 3};
    outer(xs[..], add1);
    outer(xs[..], add2);
    println("{g_sum}");
    return 0;
}
""",
            run_bin=True,
            expect_stdout="18\n",
        )
        expect_pass(
            still, td, "adv_owner_from_and_else_asan",
            """
enum E {
    @from Own(owner<i64>),
    Wrap(owner<i64>),
}
fn result<i32, owner<i64>> mk(bool bad) {
    if (bad) {
        owner<i64> p = own(1);
        *p = 77;
        return err(move(p));
    }
    return ok(1);
}
fn result<i32, E> via_try() {
    auto x = try(mk(true));
    return ok(x);
}
fn result<i32, E> via_else() {
    auto x = mk(true) else (e) {
        return err(E.Wrap(take e));
    };
    return ok(x);
}
pub fn i32 main() {
    auto a = via_try();
    auto b = via_else();
    i64 sum = 0;
    match (move(a)) { ok(v) => {} err(e) => { match (move(e)) { Own(p) => { sum = sum + *p; } Wrap(p) => {} } } }
    match (move(b)) { ok(v) => {} err(e) => { match (move(e)) { Own(p) => {} Wrap(p) => { sum = sum + *p; } } } }
    println("{sum}");
    return 0;
}
""",
            [],
            run_bin=True,
            expect_stdout="154\n",
        )
        base_priv_enum = write_src(td, "base_priv_enum.wky", """
enum PrivApiErr { A, B }
pub fn result<i32, PrivApiErr> op(i32 x) { return ok(x); }
""")
        expect_fail(
            still, td, "adv_anchor_nonpub_enum_in_pub_api",
            """
enum PrivApiErr { A, B, C }
pub fn result<i32, PrivApiErr> op(i32 x) { return ok(x); }
""",
            ["--check", "--anchor-base", base_priv_enum],
            must_contain=["added variant 'C'"],
        )
        expect_pass(
            still, td, "adv_local_unbounded_cb_inferred_pure",
            """
@c_abi
pub fn void pure_cb(i32 x) {}
@effects(sync)
fn void subscribe(@effects(sync) callback<void, i32> on_item) {
    unsafe { on_item(7); }
}
pub fn i32 main() {
    callback<void, i32> cb = pure_cb;
    subscribe(cb);
    return 0;
}
""",
            run_bin=True,
        )
        # math_int cast verification (unsigned, signed, requires, int2bv, negative controls)
        expect_pass(
            still, td, "contract_cast_math_int_z3",
            """
@no_abort
pub fn u32 same_u(u32 x)
    ensures (math_int)result == (math_int)x
{
    return x;
}

@no_abort
pub fn i32 same_i(i32 x)
    ensures (math_int)result == (math_int)x
{
    return x;
}

@no_abort
pub fn u32 req_math_int(u32 x)
    requires (math_int)x >= 0 && (math_int)x < 100
    ensures result == (u32)((math_int)x + 1)
{
    return x + 1;
}
""",
            ["--verify-contracts", "--check", "--no-vc-cache"],
        )
        if HAS_STRICT:
            expect_pass(
                still, td, "contract_cast_math_int_strict",
                """
@no_abort
pub fn u32 same_u(u32 x)
    ensures (math_int)result == (math_int)x
{
    return x;
}

@no_abort
pub fn i32 same_i(i32 x)
    ensures (math_int)result == (math_int)x
{
    return x;
}
""",
                ["--verify-contracts", "--strict-cert", "--check", "--no-vc-cache"],
                env=STRICT_ENV,
            )
        else:
            print("SKIP: contract_cast_math_int_strict (cvc5/ethos unavailable)")
        expect_fail(
            still, td, "contract_cast_math_int_signed_negative",
            """
@no_abort
pub fn i32 sign_bad(i32 x)
    ensures (math_int)x >= 0
{
    return x;
}
""",
            ["--verify-contracts", "--check", "--no-vc-cache"],
        )
        expect_fail(
            still, td, "contract_cast_math_int_false_ensures",
            """
@no_abort
pub fn i32 bad(i32 x)
    ensures (math_int)result > (math_int)x
{
    return x;
}
""",
            ["--verify-contracts", "--check", "--no-vc-cache"],
        )
        if failures:
            print(f"\n=== {len(failures)} FAILURE(S) ===")
            for f in failures:
                print(f)
                print("---")
            sys.exit(1)
        print("ALL ERRORS AND EFFECTS TESTS PASSED")


if __name__ == "__main__":
    main()
