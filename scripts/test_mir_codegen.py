#!/usr/bin/env python3
"""End-to-end wky_mir -> LLVM 21 IR -> native execution tests (descriptor-free)."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

STILL = Path(sys.argv[1]).resolve()


def compile_and_run(name: str, source: str, opt: str = "-O2", expect_exit: int = 0):
    with tempfile.TemporaryDirectory(prefix="wky-mir-cg-") as tmp:
        src = Path(tmp) / "prog.wky"
        ll = Path(tmp) / "prog.ll"
        exe = Path(tmp) / "prog"
        src.write_text(source)
        r = subprocess.run(
            [str(STILL), "--build-mir", "--emit-mir-ir", str(ll), opt, "-o", str(exe), str(src)],
            capture_output=True,
            text=True,
        )
        assert r.returncode == 0, f"{name} build failed:\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
        ir = ll.read_text()
        assert "__wky_mem_" not in ir, f"{name} unexpectedly referenced WkyDescriptor runtime:\n{ir}"
        run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert run.returncode == expect_exit, (
            f"{name} exit={run.returncode} expected={expect_exit}\nIR:\n{ir}"
        )
        return ir


def main():
    # 1. Recursion + arithmetic + loops (fib(10) == 55)
    compile_and_run(
        "fib",
        """
fn fib(i32 n) -> i32 {
    if (n <= 1) { return n; }
    return fib(n - 1) + fib(n - 2);
}
pub fn main() -> i32 {
    return fib(10);
}
""",
        opt="-O2",
        expect_exit=55,
    )

    # 2. Vec<i32> push past initial cap (8 -> 16 -> 32) + pop + sum
    # Push 0..19 (sum = 190), pop last (19), remaining sum = 171
    compile_and_run(
        "vec_grow_and_pop",
        """
pub fn main() -> i32 {
    Vec<i32> v = vec_new();
    for (i32 i = 0; i < 20; i = i + 1) {
        vec_push(v, i);
    }
    i32 last = vec_pop(v);
    i32 sum = 0;
    for (i32 j = 0; j < 19; j = j + 1) {
        sum = sum + v[j];
    }
    release(v);
    if (last != 19) { return 99; }
    return sum;
}
""",
        opt="-O2",
        expect_exit=171,
    )

    # 3. `mut` params emit `noalias` and `read` params emit `readonly` (not `noalias`)
    with tempfile.TemporaryDirectory(prefix="wky-mir-ir-") as tmp:
        src = Path(tmp) / "attrs.wky"
        ll = Path(tmp) / "attrs.ll"
        obj = Path(tmp) / "attrs.o"
        src.write_text(
            """
pub fn swap_elem(mut i32 a, mut i32 b) -> void {
    i32 tmp = a;
    a = b;
    b = tmp;
}
pub fn read_two(read ref<i32> x, read ref<i32> y) -> i32 {
    return *x + *y;
}
"""
        )
        r = subprocess.run(
            [str(STILL), "--emit-mir-ir", str(ll), "--emit-mir-obj", str(obj), "-O0", str(src)],
            capture_output=True,
            text=True,
        )
        assert r.returncode == 0, f"attrs build failed:\n{r.stderr}"
        ir = ll.read_text()
        assert "__wky_mem_" not in ir, ir
        assert obj.exists() and obj.stat().st_size > 0
        swap_line = [ln for ln in ir.splitlines() if "define " in ln and "@swap_elem(" in ln][0]
        assert swap_line.count("noalias") >= 2, f"expected noalias on both mut params: {swap_line}"
        read_line = [ln for ln in ir.splitlines() if "define " in ln and "@read_two(" in ln][0]
        assert read_line.count("readonly") >= 2, f"expected readonly on both read params: {read_line}"
        assert "noalias" not in read_line, f"read params must NOT be marked noalias: {read_line}"

    # 4. In-place swap(mut v[i], mut v[j]) inside `if (i != j)` executes natively!
    compile_and_run(
        "swap_in_place",
        """
fn swap_elem(mut i32 a, mut i32 b) -> void {
    i32 t = a;
    a = b;
    b = t;
}
pub fn main() -> i32 {
    Vec<i32> v = vec_new();
    vec_push(v, 10);
    vec_push(v, 42);
    i32 i = 0;
    i32 j = 1;
    if (i != j) {
        swap_elem(v[i], v[j]);
    }
    i32 out = v[0];
    release(v);
    return out;
}
""",
        opt="-O2",
        expect_exit=42,
    )

    # 5. Deterministic owner<i32> calloc + release
    compile_and_run(
        "owner_alloc_free",
        """
pub fn main() -> i32 {
    owner<i32> buf = own(4);
    buf[0] = 7;
    buf[3] = 35;
    i32 res = buf[0] + buf[3];
    release(buf);
    return res;
}
""",
        opt="-O2",
        expect_exit=42,
    )

    # 6. Verification gate blocks codegen on unsafe/invalid MIR
    with tempfile.TemporaryDirectory(prefix="wky-mir-gate-") as tmp:
        src = Path(tmp) / "bad.wky"
        exe = Path(tmp) / "bad"
        src.write_text(
            """
fn bad(take owner<u8> x) -> void {
    owner<u8> y = move(x);
    owner<u8> z = move(x);
}
"""
        )
        r = subprocess.run(
            [str(STILL), "--build-mir", "-o", str(exe), str(src)],
            capture_output=True,
            text=True,
        )
        assert r.returncode != 0
        assert "MIR error [2]" in r.stderr
        assert not exe.exists()

    # 7. Checked arithmetic overflow traps at runtime (non-zero/signal exit)
    with tempfile.TemporaryDirectory(prefix="wky-mir-ov-") as tmp:
        src = Path(tmp) / "ov.wky"
        exe = Path(tmp) / "ov"
        src.write_text(
            """
fn add(i32 a, i32 b) -> i32 { return a + b; }
pub fn main() -> i32 {
    return add(2147483647, 1);
}
"""
        )
        r = subprocess.run(
            [str(STILL), "--build-mir", "-O2", "-o", str(exe), str(src)],
            capture_output=True,
            text=True,
        )
        assert r.returncode == 0, r.stderr
        run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert run.returncode != 0, "expected checked i32 overflow to abort"

    # 8. Deterministic auto-drop (zero leaks, zero double-frees) verified via
    # exact calloc/realloc/free instrumentation around `pub fn entry()`!
    run_leak_check(
        "autodrop_loop_1000",
        """
pub fn entry() -> i32 {
    i32 acc = 0;
    for (i32 i = 0; i < 1000; i = i + 1) {
        owner<i32> tmp = own(4);
        tmp[0] = 1;
        acc = acc + tmp[0];
    }
    return acc - 990;
}
""",
        expect_exit=10,
        expect_min_allocs=1000,
    )

    run_leak_check(
        "autodrop_returned_vec",
        """
fn make_vec() -> Vec<i32> {
    Vec<i32> v = vec_new();
    for (i32 i = 0; i < 12; i = i + 1) {
        vec_push(v, i);
    }
    return v;
}
pub fn entry() -> i32 {
    Vec<i32> v = make_vec();
    return v[11];
}
""",
        expect_exit=11,
        expect_min_allocs=1,
    )

    run_leak_check(
        "autodrop_conditional_move",
        """
fn run_case(i32 flag) -> i32 {
    owner<i32> buf = own(4);
    buf[0] = 7;
    if (flag != 0) {
        release(buf);
    }
    return flag;
}
pub fn entry() -> i32 {
    return run_case(0) + run_case(1);
}
""",
        expect_exit=1,
        expect_min_allocs=2,
    )

    run_leak_check(
        "autodrop_overwrite",
        """
pub fn entry() -> i32 {
    owner<i32> b = own(4);
    b[0] = 1;
    b = own(8);
    b[0] = 25;
    return b[0];
}
""",
        expect_exit=25,
        expect_min_allocs=2,
    )

    run_leak_check(
        "autodrop_partial_struct",
        """
struct Pair {
    owner<i32> a;
    owner<i32> b;
}
pub fn entry() -> i32 {
    owner<i32> x = own(2);
    owner<i32> y = own(2);
    x[0] = 12;
    y[0] = 30;
    Pair p = Pair { a: x, b: y };
    owner<i32> taken = move(p.a);
    return taken[0] + p.b[0];
}
""",
        expect_exit=42,
        expect_min_allocs=2,
    )

    run_leak_check(
        "autodrop_return_field_from_struct",
        """
struct Pair {
    owner<i32> a;
    owner<i32> b;
}
fn take_first() -> owner<i32> {
    owner<i32> x = own(2);
    owner<i32> y = own(2);
    x[0] = 42;
    y[0] = 99;
    Pair p = Pair { a: x, b: y };
    return p.a;
}
pub fn entry() -> i32 {
    owner<i32> v = take_first();
    return v[0];
}
""",
        expect_exit=42,
        expect_min_allocs=2,
    )

    # 9. Dynamic own(n) and negative-size trap
    run_leak_check(
        "dynamic_own_ok",
        """
fn sum_dyn(i32 n) -> i32 {
    owner<i32> buf = own(n);
    i32 acc = 0;
    for (i32 i = 0; i < n; i = i + 1) {
        buf[i] = i + 1;
        acc = acc + buf[i];
    }
    return acc;
}
pub fn entry() -> i32 {
    return sum_dyn(10);
}
""",
        expect_exit=55,
        expect_min_allocs=1,
    )

    with tempfile.TemporaryDirectory(prefix="wky-mir-neg-") as tmp:
        src = Path(tmp) / "neg.wky"
        exe = Path(tmp) / "neg"
        src.write_text(
            """
fn alloc_n(i32 n) -> i32 {
    owner<i32> buf = own(n);
    return buf[0];
}
pub fn main() -> i32 { return alloc_n(0 - 1); }
"""
        )
        r = subprocess.run([str(STILL), "--build-mir", "-O2", "-o", str(exe), str(src)],
                           capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert run.returncode != 0, "expected negative dynamic own(n) to abort"

    # 10. Optional wky.toml: directory auto-detect, sibling *-spec verification,
    # and invalid *-spec blocking *-impl build
    with tempfile.TemporaryDirectory(prefix="wky-pkg-") as tmp:
        root = Path(tmp)
        spec_dir = root / "calc-spec"
        impl_dir = root / "calc-impl"
        (spec_dir / "src").mkdir(parents=True)
        (impl_dir / "src").mkdir(parents=True)
        (spec_dir / "wky.toml").write_text(
            '[package]\nname = "calc-spec"\nversion = "0.1.0"\nkind = "spec"\nentry = "src/spec.wky"\n'
        )
        (spec_dir / "src" / "spec.wky").write_text(
            'pub fn add(i32 a, i32 b) -> i32 { return a + b; }\n'
        )
        (impl_dir / "wky.toml").write_text(
            '[package]\nname = "calc-impl"\nversion = "0.1.0"\nkind = "impl"\n'
            'entry = "src/main.wky"\nspec = "../calc-spec/wky.toml"\n'
        )
        (impl_dir / "src" / "main.wky").write_text(
            'pub fn main() -> i32 { return 21 + 21; }\n'
        )
        exe = root / "calc"
        r = subprocess.run(
            [str(STILL), "--emit-mir", "--build-mir", "-O2", "-o", str(exe), str(impl_dir)],
            capture_output=True, text=True,
        )
        assert r.returncode == 0, f"pkg build failed:\n{r.stderr}"
        assert "wky_spec_mir_sha256:" in r.stdout, r.stdout
        assert "pkg=calc-impl" in r.stdout, r.stdout
        run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert run.returncode == 42, f"pkg exit={run.returncode}"

        # Break spec with escaping local view -> impl build must fail!
        (spec_dir / "src" / "spec.wky").write_text(
            'pub fn bad() -> read []u8 { owner<u8> t = own(4); read []u8 v = read_view(t); return v; }\n'
        )
        exe2 = root / "calc2"
        r2 = subprocess.run(
            [str(STILL), "--build-mir", "-o", str(exe2), str(impl_dir)],
            capture_output=True, text=True,
        )
        assert r2.returncode != 0 and "SPEC MIR error [4]" in r2.stderr, r2.stderr
        assert not exe2.exists()

    print("PASS: mir-codegen (fib, vec growth+pop, noalias/readonly IR, in-place swap, owner calloc/free, gate, overflow trap, autodrop leak checks, dynamic own, optional wky.toml)")


ALLOC_SPY_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

#define MAX_SLOTS 8192
static int g_active = 0;
static void *g_live_ptrs[MAX_SLOTS];
static long long g_allocs = 0;
static long long g_frees = 0;
static long long g_live = 0;

void spy_set_active(int on) {
    g_active = on;
    if (!on) {
        fprintf(stderr, "ALLOC_STATS allocs=%lld frees=%lld live=%lld\n",
                g_allocs, g_frees, g_live);
    }
}

static void track_add(void *p) {
    if (!g_active || !p) return;
    g_allocs++;
    g_live++;
    for (int i = 0; i < MAX_SLOTS; ++i) {
        if (!g_live_ptrs[i]) { g_live_ptrs[i] = p; return; }
    }
    fprintf(stderr, "SPY_TABLE_FULL\n");
    abort();
}
static void track_remove(void *p) {
    if (!g_active || !p) return;
    for (int i = 0; i < MAX_SLOTS; ++i) {
        if (g_live_ptrs[i] == p) { g_live_ptrs[i] = NULL; g_frees++; g_live--; return; }
    }
    fprintf(stderr, "DOUBLE_FREE\n");
    abort();
}

static void *spy_calloc(size_t n, size_t sz) {
    void *p = calloc(n, sz);
    track_add(p);
    return p;
}
static void *spy_realloc(void *ptr, size_t sz) {
    if (ptr) track_remove(ptr);
    void *p = realloc(ptr, sz);
    track_add(p);
    return p;
}
static void spy_free(void *ptr) {
    if (ptr) track_remove(ptr);
    free(ptr);
}

#if defined(__APPLE__)
typedef struct { const void *replacement; const void *replacee; } Interpose;
__attribute__((used, section("__DATA,__interpose")))
static const Interpose interposers[] = {
    { (const void *)spy_calloc,  (const void *)calloc },
    { (const void *)spy_realloc, (const void *)realloc },
    { (const void *)spy_free,    (const void *)free },
};
#endif
"""

ALLOC_DRV_C = r"""
extern int entry(void);
extern void spy_set_active(int on);
int main(void) {
    spy_set_active(1);
    int rc = entry();
    spy_set_active(0);
    return rc;
}
"""


def run_leak_check(name: str, source: str, expect_exit: int, expect_min_allocs: int):
    with tempfile.TemporaryDirectory(prefix="wky-mir-leak-") as tmp:
        src = Path(tmp) / "prog.wky"
        obj = Path(tmp) / "prog.o"
        spy_c = Path(tmp) / "spy.c"
        drv_c = Path(tmp) / "drv.c"
        spy_dylib = Path(tmp) / "libspy.dylib"
        exe = Path(tmp) / "prog"
        src.write_text(source)
        spy_c.write_text(ALLOC_SPY_C)
        drv_c.write_text(ALLOC_DRV_C)
        # Compile at -O0 so LLVM does not elide dead calloc/free pairs,
        # exercising every emitted auto-drop instruction at runtime.
        r = subprocess.run(
            [str(STILL), "--emit-mir-obj", str(obj), "-O0", str(src)],
            capture_output=True, text=True, timeout=30,
        )
        assert r.returncode == 0, f"{name} compile failed:\n{r.stderr}"
        # Also verify -O2 compiles cleanly.
        obj_o2 = Path(tmp) / "prog_o2.o"
        r_o2 = subprocess.run(
            [str(STILL), "--emit-mir-obj", str(obj_o2), "-O2", str(src)],
            capture_output=True, text=True, timeout=30,
        )
        assert r_o2.returncode == 0, f"{name} -O2 compile failed:\n{r_o2.stderr}"
        if sys.platform == "darwin":
            subprocess.run(["clang", "-shared", "-fPIC", str(spy_c), "-o", str(spy_dylib)], check=True, timeout=30)
            subprocess.run(["clang", str(obj), str(drv_c), str(spy_dylib), "-Wl,-rpath," + str(tmp), "-o", str(exe)], check=True, timeout=30)
            env = dict(os.environ)
            env["DYLD_INSERT_LIBRARIES"] = str(spy_dylib)
            run = subprocess.run([str(exe)], capture_output=True, text=True, env=env, timeout=10)
        else:
            subprocess.run(["clang", str(obj), str(spy_c), str(drv_c), "-o", str(exe)], check=True, timeout=30)
            run = subprocess.run([str(exe)], capture_output=True, text=True, timeout=10)
        assert run.returncode == expect_exit, (
            f"{name} exit={run.returncode} expected={expect_exit}\nSTDERR:\n{run.stderr}"
        )
        assert "DOUBLE_FREE" not in run.stderr, f"{name} double free!\n{run.stderr}"
        if sys.platform == "darwin":
            m = [ln for ln in run.stderr.splitlines() if ln.startswith("ALLOC_STATS ")]
            assert m, f"{name} missing ALLOC_STATS:\n{run.stderr}"
            parts = dict(kv.split("=") for kv in m[-1].split()[1:])
            allocs, frees, live = int(parts["allocs"]), int(parts["frees"]), int(parts["live"])
            assert live == 0, f"{name} leaked memory: {m[-1]}"
            assert allocs >= expect_min_allocs, f"{name} too few allocs: {m[-1]}"
            assert frees == allocs, f"{name} mismatched frees: {m[-1]}"


if __name__ == "__main__":
    main()
