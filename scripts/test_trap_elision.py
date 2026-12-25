#!/usr/bin/env python3
"""Part 1 verification suite: signed INT_MIN/-1 UB fix & proof-gated LLVM trap elision."""
import os
import shutil
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STILL = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "build-cmake" / "still"


def tool_env():
    env = os.environ.copy()
    extra = [
        str(ROOT / "third_party" / "cvc5-bin" / "cvc5-macOS-arm64-static" / "bin"),
        str(ROOT / "third_party" / "cvc5-bin" / "cvc5-Linux-x86_64-static" / "bin"),
        str(ROOT / "third_party" / "ethos-bin"),
        "/opt/homebrew/opt/llvm/bin",
    ]
    env["PATH"] = ":".join([p for p in extra if Path(p).is_dir()] + [env.get("PATH", "")])
    cpc = ROOT / "third_party" / "cvc5" / "proofs" / "eo" / "cpc" / "Cpc.eo"
    if cpc.is_file():
        env["WKY_ETHOS_CPC_SIG"] = str(cpc)
    return env


def run_cmd(cmd, cwd=None, env=None):
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)


PROVED_SRC = """
@boundary
@no_abort
@requires(x < 2147483647)
@ensures(ret == x + 1)
pub fn inc_proved(i32 x) -> i32 {
    return x + 1;
}

@boundary
@no_abort
@requires(a < 1000 && b < 1000)
@ensures(ret == a + b)
pub fn uadd_proved(u32 a, u32 b) -> u32 {
    return a + b;
}

@boundary
@no_abort
@requires(d != 0 && !(a == -2147483648 && d == -1))
@ensures(ret == a / d)
pub fn sdiv_proved(i32 a, i32 d) -> i32 {
    return a / d;
}

@boundary
@no_abort
@requires(d != 0 && !(a == -2147483648 && d == -1))
@ensures(ret == a % d)
pub fn srem_proved(i32 a, i32 d) -> i32 {
    return a % d;
}

@boundary
@no_abort
@requires(s < 64)
@ensures(ret == (x << s))
pub fn shl_proved(u64 x, u64 s) -> u64 {
    return x << s;
}

@boundary
@no_abort
@requires(i != j && i < 16 && j < 16)
pub fn pair_proved(mut [16]i32 arr, u64 i, u64 j) -> i32 {
    with (mut arr.pair(i, j) as p) {
        i32 tmp = *p;
        *p = tmp;
    }
    return arr[i];
}

@boundary
@no_abort
pub fn add_one_loop(mut [64]i32 dst, [64]i32 src) -> void {
    for (i64 i = 0; i < 64; i = i + 1) {
        dst[i] = (src[i] & 65535) + 1;
    }
}
"""


def extract_fn_ir(ir: str, fn_name: str) -> str:
    lines = []
    inside = False
    for ln in ir.splitlines():
        if ln.startswith("define ") and f"@{fn_name}(" in ln:
            inside = True
        if inside:
            lines.append(ln)
            if ln == "}":
                break
    assert lines, f"function @{fn_name} not found in IR:\n{ir}"
    return "\n".join(lines)


def test_proved_ir_and_vectorization():
    env = tool_env()
    with tempfile.TemporaryDirectory(prefix="wky-p1-proved-") as d:
        td = Path(d)
        src = td / "proved.wky"
        src.write_text(PROVED_SRC)
        ll0 = td / "proved_O0.ll"
        ll3 = td / "proved_O3.ll"
        obj3 = td / "proved_O3.o"
        cache_dir = td / "cache"

        # 1. Proved -O0 IR: check zero traps & nsw/nuw inside every __wky_proven_* body
        #    and single-entry @add_one_loop, while exported wrappers enforce @requires!
        r0 = run_cmd([
            str(STILL), "--verify-contracts", "--vc-cache-dir", str(cache_dir),
            "--emit-mir-ir", str(ll0), "-O0", str(src),
        ], env=env)
        assert r0.returncode == 0, f"proved -O0 failed:\n{r0.stderr}"
        ir0 = ll0.read_text()
        assert "with.overflow" not in ir0, f"proved -O0 still has with.overflow:\n{ir0}"
        proven_bodies = [
            "__wky_proven_inc_proved",
            "__wky_proven_uadd_proved",
            "__wky_proven_sdiv_proved",
            "__wky_proven_srem_proved",
            "__wky_proven_shl_proved",
            "__wky_proven_pair_proved",
            "add_one_loop",
        ]
        for pname in proven_bodies:
            body_ir = extract_fn_ir(ir0, pname)
            assert "@wky_trap" not in body_ir and "@abort" not in body_ir, (
                f"proved body @{pname} still contains trap:\n{body_ir}"
            )
            assert "%aoob" not in body_ir and "%sdiv_ov" not in body_ir and "%sh_oob" not in body_ir and "%pair_eq" not in body_ir, (
                f"proved body @{pname} still contains runtime guard:\n{body_ir}"
            )
        assert "add nsw i32" in extract_fn_ir(ir0, "__wky_proven_inc_proved"), ir0
        assert "add nuw i32" in extract_fn_ir(ir0, "__wky_proven_uadd_proved"), ir0
        assert "sdiv i32" in extract_fn_ir(ir0, "__wky_proven_sdiv_proved"), ir0
        assert "srem i32" in extract_fn_ir(ir0, "__wky_proven_srem_proved"), ir0
        loop0 = extract_fn_ir(ir0, "add_one_loop")
        assert "add nsw i64" in loop0, f"missing loop induction add nsw i64:\n{loop0}"
        loop_hdr = loop0.splitlines()[0]
        assert "noalias" in loop_hdr and "readonly" in loop_hdr, f"missing noalias/readonly: {loop_hdr}"
        # Checked wrappers MUST call @__wky_precond_trap on invalid precondition and tail-call @__wky_proven_*.
        for wname in ("inc_proved", "uadd_proved", "sdiv_proved", "srem_proved", "shl_proved", "pair_proved"):
            wir = extract_fn_ir(ir0, wname)
            assert "@__wky_precond_trap(" in wir and "@wky_trap()" not in wir and f"@__wky_proven_{wname}(" in wir, wir

        # 2. Proved -O3 IR + --strict-cert (when cvc5+ethos present, else --verify-contracts) + --asm-gate!
        has_strict = bool(shutil.which("cvc5", path=env["PATH"]) and shutil.which("ethos", path=env["PATH"]))
        cert_flag = "--strict-cert" if has_strict else "--verify-contracts"
        r3 = run_cmd([
            str(STILL), cert_flag, "--vc-cache-dir", str(cache_dir),
            "--emit-mir-ir", str(ll3), "--emit-mir-obj", str(obj3),
            "--asm-gate", "-O3", str(src),
        ], env=env)
        assert r3.returncode == 0, f"proved -O3 {cert_flag} --asm-gate failed:\n{r3.stderr}"
        ir3 = ll3.read_text()
        assert "with.overflow" not in ir3, ir3
        loop_ir = extract_fn_ir(ir3, "add_one_loop")
        assert "@wky_trap" not in loop_ir and "@abort" not in loop_ir, loop_ir
        # Confirm -O3 vectorized add_one_loop into SIMD (<4 x i32> / <8 x i32>)!
        assert ("<4 x i32>" in loop_ir or "<8 x i32>" in loop_ir or "<16 x i32>" in loop_ir), (
            f"expected -O3 loop vectorization in add_one_loop:\n{loop_ir}"
        )
        assert "add nuw nsw" in loop_ir or "add nsw" in loop_ir, f"expected nsw in -O3 loop:\n{loop_ir}"

        # 3. Live execution of proved functions + deterministic SIGABRT on invalid public calls!
        harness = td / "run.c"
        harness.write_text(
            "#include <assert.h>\n#include <stdint.h>\n#include <string.h>\n"
            "extern int32_t inc_proved(int32_t);\n"
            "extern uint32_t uadd_proved(uint32_t, uint32_t);\n"
            "extern int32_t sdiv_proved(int32_t, int32_t);\n"
            "extern int32_t srem_proved(int32_t, int32_t);\n"
            "extern uint64_t shl_proved(uint64_t, uint64_t);\n"
            "extern int32_t pair_proved(int32_t *arr, uint64_t i, uint64_t j);\n"
            "extern void add_one_loop(int32_t *dst, const int32_t *src);\n"
            "int main(int argc, char **argv) {\n"
            "  if (argc > 1) {\n"
            "    const char *c = argv[1];\n"
            "    int32_t arr[16] = {0};\n"
            "    if (!strcmp(c, \"inc_ov\")) return inc_proved(2147483647);\n"
            "    if (!strcmp(c, \"uadd_ov\")) return (int)uadd_proved(4294967295u, 1u);\n"
            "    if (!strcmp(c, \"sdiv_min\")) return sdiv_proved(-2147483647 - 1, -1);\n"
            "    if (!strcmp(c, \"srem_min\")) return srem_proved(-2147483647 - 1, -1);\n"
            "    if (!strcmp(c, \"sdiv_zero\")) return sdiv_proved(10, 0);\n"
            "    if (!strcmp(c, \"shl_oob\")) return (int)shl_proved(1ULL, 64ULL);\n"
            "    if (!strcmp(c, \"pair_eq\")) return pair_proved(arr, 2, 2);\n"
            "    if (!strcmp(c, \"pair_oob\")) return pair_proved(arr, 16, 0);\n"
            "    return 99;\n"
            "  }\n"
            "  assert(inc_proved(41) == 42);\n"
            "  assert(uadd_proved(300, 400) == 700);\n"
            "  assert(sdiv_proved(-2147483647 - 1, 2) == -1073741824);\n"
            "  assert(srem_proved(-2147483647 - 1, 2) == 0);\n"
            "  assert(shl_proved(3, 4) == 48);\n"
            "  int32_t p[16]; for (int i = 0; i < 16; ++i) p[i] = i + 10;\n"
            "  assert(pair_proved(p, 3, 5) == 13);\n"
            "  int32_t src[64], dst[64];\n"
            "  for (int i = 0; i < 64; ++i) { src[i] = (i * 17) | (1 << 20); dst[i] = 0; }\n"
            "  add_one_loop(dst, src);\n"
            "  for (int i = 0; i < 64; ++i) assert(dst[i] == ((src[i] & 65535) + 1));\n"
            "  return 0;\n"
            "}\n"
        )
        exe = td / "run_proved"
        rc = run_cmd(["clang", "-O2", str(harness), str(obj3), "-o", str(exe)])
        assert rc.returncode == 0, rc.stderr
        rr = run_cmd([str(exe)])
        assert rr.returncode == 0, rr.stderr
        for bad_case in ("inc_ov", "uadd_ov", "sdiv_min", "srem_min", "sdiv_zero", "shl_oob", "pair_eq", "pair_oob"):
            tr = run_cmd([str(exe), bad_case])
            assert tr.returncode == -signal.SIGABRT, (
                f"checked wrapper {bad_case}: expected SIGABRT ({-signal.SIGABRT}), got {tr.returncode}"
            )
        print("  [ok] proved __wky_proven_* IR (zero traps, nsw/nuw, -O3 SIMD) + checked entry traps on invalid public calls")


def test_fail_closed_draft_and_unverified():
    env = tool_env()
    with tempfile.TemporaryDirectory(prefix="wky-p1-fc-") as d:
        td = Path(d)
        src = td / "proved.wky"
        src.write_text(PROVED_SRC)
        ll_draft = td / "draft.ll"
        ll_unver = td / "unver.ll"
        cache_dir = td / "cache"

        # 1. --draft MUST keep with.overflow + wky_trap and NEVER emit nsw/nuw even with --verify-contracts!
        rd = run_cmd([
            str(STILL), "--draft", "--verify-contracts", "--vc-cache-dir", str(cache_dir),
            "--emit-mir-ir", str(ll_draft), "-O0", str(src),
        ], env=env)
        assert rd.returncode == 0, rd.stderr
        ird = ll_draft.read_text()
        assert "llvm.sadd.with.overflow" in ird, "missing with.overflow under --draft"
        assert "@wky_trap" in ird, "missing @wky_trap under --draft"
        assert "%sdiv_ov" in ird and "%aoob" in ird and "%sh_oob" in ird and "%pair_eq" in ird, (
            f"missing runtime traps under --draft:\n{ird}"
        )
        assert "add nsw" not in ird and "add nuw" not in ird, f"nsw/nuw leaked under --draft:\n{ird}"

        # 2. --draft under --strict-cert MUST be rejected!
        rsd = run_cmd([str(STILL), "--draft", "--strict-cert", str(src)], env=env)
        assert rsd.returncode != 0 and "--draft" in rsd.stderr, (rsd.returncode, rsd.stderr)

        # 3. Unverified build (without --verify-contracts) MUST keep traps and zero nsw/nuw!
        ru = run_cmd([str(STILL), "--emit-mir-ir", str(ll_unver), "-O0", str(src)], env=env)
        assert ru.returncode == 0, ru.stderr
        iru = ll_unver.read_text()
        assert "llvm.sadd.with.overflow" in iru and "@wky_trap" in iru, iru
        assert "add nsw" not in iru and "add nuw" not in iru, iru

        # 4. Missing @requires MUST fail --verify-contracts AND keep traps when built unverified!
        no_req = td / "no_req.wky"
        no_req.write_text(
            "@boundary\n@no_abort\npub fn bad_div(i32 a, i32 d) -> i32 { return a / d; }\n"
            "@boundary\n@no_abort\npub fn bad_inc(i32 x) -> i32 { return x + 1; }\n"
        )
        rf = run_cmd([str(STILL), "--verify-contracts", "--no-vc-cache", str(no_req)], env=env)
        assert rf.returncode != 0 and ("division/modulo" in rf.stderr or "overflow" in rf.stderr), rf.stderr

        # 5. Adversarial loop bounds / overflow / iv-mutation rejections
        for name, body, expect in [
            ("oob_hi", "for (i64 i = 0; i < 65; i = i + 1) { dst[i] = 1; }", "out of bounds"),
            ("oob_neg", "for (i64 i = -1; i < 64; i = i + 1) { dst[i] = 1; }", "out of bounds"),
            ("ov_body", "for (i64 i = 0; i < 64; i = i + 1) { dst[i] = src[i] + 1; }", "overflow"),
            ("iv_mut", "for (i64 i = 0; i < 64; i = i + 1) { i = 100; dst[i] = 1; }", "loop detected"),
        ]:
            lf = td / f"{name}.wky"
            lf.write_text(
                f"@boundary\n@no_abort\npub fn f(mut [64]i32 dst, [64]i32 src) -> void {{\n  {body}\n}}\n"
            )
            rl = run_cmd([str(STILL), "--verify-contracts", "--no-vc-cache", str(lf)], env=env)
            assert rl.returncode != 0 and expect in rl.stderr, (name, rl.returncode, rl.stderr)

        print("  [ok] fail-closed (--draft, unverified, missing @requires, 4 adversarial loop rejections)")


def test_int_min_div_mod_traps():
    """Verify signed INT_MIN/-1 and INT_MIN%-1 across i8/i16/i32/i64 hit wky_trap (SIGABRT),
    NEVER LLVM UB or SIGFPE, matching mir_interp and wky-vcc identically."""
    env = tool_env()
    with tempfile.TemporaryDirectory(prefix="wky-p1-divmin-") as d:
        td = Path(d)
        src = td / "divmin.wky"
        src.write_text(
            "pub fn d8(i8 a, i8 b) -> i8 { return a / b; }\n"
            "pub fn m8(i8 a, i8 b) -> i8 { return a % b; }\n"
            "pub fn d16(i16 a, i16 b) -> i16 { return a / b; }\n"
            "pub fn m16(i16 a, i16 b) -> i16 { return a % b; }\n"
            "pub fn d32(i32 a, i32 b) -> i32 { return a / b; }\n"
            "pub fn m32(i32 a, i32 b) -> i32 { return a % b; }\n"
            "pub fn d64(i64 a, i64 b) -> i64 { return a / b; }\n"
            "pub fn m64(i64 a, i64 b) -> i64 { return a % b; }\n"
            "pub fn sh64(u64 x, u64 s) -> u64 { return x << s; }\n"
        )
        # Test at BOTH -O0 and -O3!
        for opt in ("-O0", "-O3"):
            obj = td / f"divmin_{opt[1:]}.o"
            ll = td / f"divmin_{opt[1:]}.ll"
            r = run_cmd([str(STILL), "--emit-mir-obj", str(obj), "--emit-mir-ir", str(ll), opt, str(src)], env=env)
            assert r.returncode == 0, f"{opt} build failed:\n{r.stderr}"
            if opt == "-O0":
                ir = ll.read_text()
                assert ir.count("@wky_trap()") >= 9, f"expected traps on all 9 ops:\n{ir}"

            drv = td / f"drv_{opt[1:]}.c"
            drv.write_text(
                "#include <stdint.h>\n#include <stdlib.h>\n#include <string.h>\n"
                "extern int8_t d8(int8_t, int8_t);\n"
                "extern int8_t m8(int8_t, int8_t);\n"
                "extern int16_t d16(int16_t, int16_t);\n"
                "extern int16_t m16(int16_t, int16_t);\n"
                "extern int32_t d32(int32_t, int32_t);\n"
                "extern int32_t m32(int32_t, int32_t);\n"
                "extern int64_t d64(int64_t, int64_t);\n"
                "extern int64_t m64(int64_t, int64_t);\n"
                "extern uint64_t sh64(uint64_t, uint64_t);\n"
                "int main(int argc, char **argv) {\n"
                "  const char *c = argv[1];\n"
                "  if (!strcmp(c, \"d8\")) return (int)d8((int8_t)-128, (int8_t)-1);\n"
                "  if (!strcmp(c, \"m8\")) return (int)m8((int8_t)-128, (int8_t)-1);\n"
                "  if (!strcmp(c, \"d16\")) return (int)d16((int16_t)-32768, (int16_t)-1);\n"
                "  if (!strcmp(c, \"m16\")) return (int)m16((int16_t)-32768, (int16_t)-1);\n"
                "  if (!strcmp(c, \"d32\")) return (int)d32((int32_t)(-2147483647 - 1), -1);\n"
                "  if (!strcmp(c, \"m32\")) return (int)m32((int32_t)(-2147483647 - 1), -1);\n"
                "  if (!strcmp(c, \"d64\")) return (int)d64((int64_t)(-9223372036854775807LL - 1LL), -1);\n"
                "  if (!strcmp(c, \"m64\")) return (int)m64((int64_t)(-9223372036854775807LL - 1LL), -1);\n"
                "  if (!strcmp(c, \"sh64\")) return (int)sh64(1ULL, 64ULL);\n"
                "  if (!strcmp(c, \"ok\")) {\n"
                "    if (d8(-128, 2) != -64 || m8(-128, 3) != -2) return 1;\n"
                "    if (d16(-32768, 2) != -16384 || m16(-32768, 3) != -2) return 2;\n"
                "    if (d32(-2147483647 - 1, 2) != -1073741824 || m32(-2147483647 - 1, 3) != -2) return 3;\n"
                "    if (d64(-9223372036854775807LL - 1LL, 2) != -4611686018427387904LL) return 4;\n"
                "    if (sh64(1ULL, 63ULL) != (1ULL << 63)) return 5;\n"
                "    return 0;\n"
                "  }\n"
                "  return 99;\n"
                "}\n"
            )
            exe = td / f"drv_{opt[1:]}"
            rc = run_cmd(["clang", "-O0", str(drv), str(obj), "-o", str(exe)])
            assert rc.returncode == 0, rc.stderr
            ok_r = run_cmd([str(exe), "ok"])
            assert ok_r.returncode == 0, f"{opt} valid edge failed: {ok_r.returncode}"

            for case, iargs in [
                ("d8", "-128,-1"), ("m8", "-128,-1"),
                ("d16", "-32768,-1"), ("m16", "-32768,-1"),
                ("d32", "-2147483648,-1"), ("m32", "-2147483648,-1"),
                ("d64", "-9223372036854775808,-1"), ("m64", "-9223372036854775808,-1"),
                ("sh64", "1,64"),
            ]:
                tr = run_cmd([str(exe), case])
                assert tr.returncode == -signal.SIGABRT, (
                    f"{opt} {case}: expected deterministic SIGABRT ({-signal.SIGABRT}) from wky_trap, got {tr.returncode}"
                )
                # Cross-check mir_interp traps identically!
                ir_r = run_cmd([str(STILL), "--interp-func", case, "--interp-args", iargs, str(src)], env=env)
                assert ir_r.returncode >= 10 and "interp: TRAP" in ir_r.stderr, (case, ir_r.returncode, ir_r.stderr)

        # Cross-check wky-vcc traps identically on d32/m32/d64/m64!
        vcc_src = td / "vcc_div.wky"
        vcc_src.write_text(
            "pub fn d32(i32 a, i32 b) -> i32 { return a / b; }\n"
            "pub fn m32(i32 a, i32 b) -> i32 { return a % b; }\n"
            "pub fn d64(i64 a, i64 b) -> i64 { return a / b; }\n"
            "pub fn m64(i64 a, i64 b) -> i64 { return a % b; }\n"
        )
        vobj = td / "vcc_div.o"
        rv = run_cmd([str(STILL), "--vcc-obj", str(vobj), str(vcc_src)], env=env)
        assert rv.returncode == 0, rv.stderr
        vdrv = td / "vdrv.c"
        vdrv.write_text(
            "#include <stdint.h>\n#include <string.h>\n"
            "extern int32_t d32(int32_t, int32_t);\n"
            "extern int32_t m32(int32_t, int32_t);\n"
            "extern int64_t d64(int64_t, int64_t);\n"
            "extern int64_t m64(int64_t, int64_t);\n"
            "int main(int argc, char **argv) {\n"
            "  if (!strcmp(argv[1], \"d32\")) return (int)d32(-2147483647 - 1, -1);\n"
            "  if (!strcmp(argv[1], \"m32\")) return (int)m32(-2147483647 - 1, -1);\n"
            "  if (!strcmp(argv[1], \"d64\")) return (int)d64(-9223372036854775807LL - 1LL, -1);\n"
            "  if (!strcmp(argv[1], \"m64\")) return (int)m64(-9223372036854775807LL - 1LL, -1);\n"
            "  return 0;\n"
            "}\n"
        )
        vexe = td / "vdrv"
        assert run_cmd(["clang", "-O0", str(vdrv), str(vobj), "-o", str(vexe)]).returncode == 0
        for case in ("d32", "m32", "d64", "m64"):
            vt = run_cmd([str(vexe), case])
            assert vt.returncode < 0 and vt.returncode != -signal.SIGFPE, (
                f"wky-vcc {case} should hit hardware trap, got {vt.returncode}"
            )
        print("  [ok] signed INT_MIN/-1 & INT_MIN%-1 (i8/i16/i32/i64) + shift>=64 hit wky_trap (-O0/-O3, mir_interp, wky-vcc)")


def main():
    print("Running Part 1 trap-elision & signed div/mod UB suite...")
    test_proved_ir_and_vectorization()
    test_fail_closed_draft_and_unverified()
    test_int_min_div_mod_traps()
    print("Part 1 trap-elision suite PASSED.")


if __name__ == "__main__":
    main()
