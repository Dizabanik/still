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
    NEVER LLVM UB or SIGFPE, matching mir_interp identically."""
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

        print("  [ok] signed INT_MIN/-1 & INT_MIN%-1 (i8/i16/i32/i64) + shift>=64 hit wky_trap (-O0/-O3, mir_interp)")
        # Confirm retired legacy --vcc-* flags are rejected clearly with exit code 2.
        for legacy_flag in (
            ["--vcc-obj", str(td / "no.o")],
            ["--vcc-arch", "arm64"],
            ["--vcc-format", "elf"],
            ["--vcc-emit-lean", str(td / "no.lean")],
            ["--vcc-only-certified"],
            ["--vcc-verify-obj", str(td / "no.o")],
            ["--vcc-verify-cert", str(td / "no.lean")],
        ):
            rr = run_cmd([str(STILL)] + legacy_flag + [str(src)], env=env)
            assert rr.returncode == 2 and "retired" in rr.stderr, (legacy_flag, rr.returncode, rr.stderr)
        print("  [ok] legacy --vcc-* flags rejected cleanly (rc=2)")


def test_vec_pop_range_opt_and_soundness():
    env = tool_env()
    with tempfile.TemporaryDirectory(prefix="wky-vec-range-") as d:
        td = Path(d)
        # Positive: bounded vec<Record> push/pop emits llvm.assume and removes checksum overflow traps.
        pos = td / "pos_rec.wky"
        pos.write_text(
            "import std.vec;\n"
            "@c_layout struct Record { i64 a; i64 b; i64 c; i64 d; }\n"
            "fn Record encode(i64 v) { return Record{a: v, b: v ^ 43690, c: (v * 3) & 65535, d: 65535 - v}; }\n"
            "fn i64 checksum(Record r) { return r.a + 3 * r.b + 5 * r.c + 7 * r.d; }\n"
            "pub fn i32 main() {\n"
            "  vec<Record> xs = std.vec.new();\n"
            "  for (i64 i = 0; i < 64; i += 1) { xs.push(encode(i & 65535)); }\n"
            "  i64 acc = 0;\n"
            "  for (i64 i = 0; i < 64; i += 1) {\n"
            "    match xs.pop() { some(r) => { acc = (acc + checksum(r)) & 2147483647; }, none => { return 1; } }\n"
            "  }\n"
            "  println(\"{acc}\");\n"
            "  return 0;\n"
            "}\n"
        )
        ll = td / "pos_rec.ll"
        exe = td / "pos_rec"
        rb = run_cmd([str(STILL), "-O3", "--emit-ir", str(ll), "-o", str(exe), str(pos)], env=env)
        assert rb.returncode == 0, rb.stderr
        assert "call void @llvm.assume(" in ll.read_text(), "expected llvm.assume for bounded vec<Record>.pop()"
        rr = run_cmd([str(exe)], env=env)
        assert rr.returncode == 0 and int(rr.stdout.strip()) > 0, (rr.returncode, rr.stdout, rr.stderr)

        # Negative soundness controls: every escape/unbounded/fake-pop/overwrite case MUST trap at -O3!
        neg_cases = [
            ("unbounded_push",
             "import std.vec;\n"
             "fn i64 arg_i64(i32 id) { str t = std.process.arg_at(id); i64 v = 0; "
             "for (i64 i = 0; i < t.len; i += 1) { v = v * 10 + (i64)t[i] - 48; } return v; }\n"
             "pub fn i32 main() { vec<i64> xs = std.vec.new(); xs.push(1); xs.push(arg_i64(1)); "
             "i64 v = match xs.pop() { some(x) => x, none => 0 }; i64 r = v + 1; println(\"{r}\"); return 0; }\n",
             ["9223372036854775807"]),
            ("mut_escape",
             "import std.vec;\n"
             "fn void sneak(mut vec<i64> xs) { xs.push(9223372036854775807); }\n"
             "pub fn i32 main() { vec<i64> xs = std.vec.new(); xs.push(1); sneak(mut xs); "
             "i64 v = match xs.pop() { some(x) => x, none => 0 }; i64 r = v + 1; println(\"{r}\"); return 0; }\n",
             []),
            ("fake_pop",
             "import std.vec;\n"
             "fn option<i64> fake_pop(mut vec<i64> xs) { return some(9223372036854775807); }\n"
             "pub fn i32 main() { vec<i64> xs = std.vec.new(); xs.push(1); "
             "i64 v = match fake_pop(mut xs) { some(x) => x, none => 0 }; i64 r = v + 1; println(\"{r}\"); return 0; }\n",
             []),
            ("array_elem_push",
             "import std.vec;\n"
             "pub fn i32 main() { [2]i64 arr = {1, 9223372036854775807}; vec<i64> xs = std.vec.new(); "
             "xs.push(1); xs.push(arr[1]); i64 v = match xs.pop() { some(x) => x, none => 0 }; "
             "i64 r = v + 1; println(\"{r}\"); return 0; }\n",
             []),
            ("record_escape",
             "import std.vec;\n"
             "@c_layout struct Rec { i64 a; i64 b; i64 c; i64 d; }\n"
             "fn void corrupt(mut vec<Rec> xs) { xs.push(Rec{a: 9223372036854775807, b: 0, c: 0, d: 0}); }\n"
             "pub fn i32 main() { vec<Rec> xs = std.vec.new(); xs.push(Rec{a: 1, b: 2, c: 3, d: 4}); "
             "corrupt(mut xs); Rec r = match xs.pop() { some(x) => x, none => Rec{a: 0, b: 0, c: 0, d: 0} }; "
             "i64 s = r.a + 1; println(\"{s}\"); return 0; }\n",
             []),
        ]
        for name, src_text, args in neg_cases:
            nf = td / f"{name}.wky"
            ne = td / name
            nf.write_text(src_text)
            nb = run_cmd([str(STILL), "-O3", "-o", str(ne), str(nf)], env=env)
            assert nb.returncode == 0, f"{name} compile failed:\n{nb.stderr}"
            nr = run_cmd([str(ne)] + args, env=env)
            assert nr.returncode == -signal.SIGABRT, (
                f"{name}: expected SIGABRT (-6), got rc={nr.returncode}, out={nr.stdout!r}, err={nr.stderr!r}"
            )
        print("  [ok] bounded vec<Record>.pop() range propagation + 5 negative soundness controls")


def _find_fast_grow_loop_overflows(ir_text):
    """Return (has_guard_grow, list of (grow_bb, overflow_calls_in_component))."""
    import re
    m = re.search(r"define .*@main\(.*?\n\}\n", ir_text, re.S)
    if not m:
        return (False, [])
    body = m.group(0)
    has_guard_grow = "lv_guard_grow" in body
    blocks = {}
    succs = {}
    cur = None
    for line in body.splitlines():
        lm = re.match(r"^([A-Za-z0-9_.]+):", line)
        if lm:
            cur = lm.group(1)
            blocks[cur] = []
            succs[cur] = set()
        elif cur is not None:
            blocks[cur].append(line)
            if line.strip().startswith("br "):
                for tgt in re.findall(r"label %([A-Za-z0-9_.]+)", line):
                    succs[cur].add(tgt)
    results = []
    for name, lines in blocks.items():
        if not name.startswith("lv_fast"):
            continue
        if not any("@__wky_vec_grow_" in ln for ln in lines):
            continue
        # Walk backwards/forwards strictly within contiguous lv_fast blocks connected to this grow bb
        rev = {k: set() for k in blocks}
        for src, dsts in succs.items():
            for d in dsts:
                if d in rev:
                    rev[d].add(src)
        seen = {name}
        stack = [name]
        while stack:
            u = stack.pop()
            for nb in (succs.get(u, set()) | rev.get(u, set())):
                if nb.startswith("lv_fast") and nb not in seen:
                    seen.add(nb)
                    stack.append(nb)
        ovs = []
        for bname in sorted(seen):
            for ln in blocks[bname]:
                if "with.overflow" in ln:
                    ovs.append((bname, ln.strip()))
        results.append((name, ovs))
    return (has_guard_grow, results)


def test_decoupled_overflow_and_grow_versioning():
    env = tool_env()
    with tempfile.TemporaryDirectory() as td_str:
        td = Path(td_str)
        src = td / "decoupled_grow.wky"
        src.write_text(
            "import std.vec;\n"
            "@c_layout struct Rec { i64 a; i64 b; i64 c; i64 d; }\n"
            "fn i64 arg_i64(i32 id) {\n"
            "  str t = std.process.arg_at(id);\n"
            "  i64 v = 0;\n"
            "  for (i64 i = 0; i < t.len; i += 1) { v = v * 10 + ((i64)t[i] - 48); }\n"
            "  return v;\n"
            "}\n"
            "pub fn i32 main() {\n"
            "  i64 n = arg_i64(1);\n"
            "  i64 seed = arg_i64(2);\n"
            "  i64 mode = arg_i64(3);\n"
            "  i64 kind = arg_i64(4);\n"
            "  i64 acc = 0;\n"
            "  if (kind == 0) {\n"
            "    vec<i64> xs = std.vec.new();\n"
            "    if (mode == 1) { xs.reserve(n); } else if (mode == 2) { xs.reserve(4); }\n"
            "    for (i64 i = 0; i < n; i += 1) { xs.push((i * 17 + seed) & 65535); }\n"
            "    for (i64 i = 0; i < n; i += 1) {\n"
            "      match xs.pop() { some(v) => { acc = (acc + v) & 2147483647; }, none => { return 2; } }\n"
            "    }\n"
            "  } else {\n"
            "    vec<Rec> rs = std.vec.new();\n"
            "    if (mode == 1) { rs.reserve(n); } else if (mode == 2) { rs.reserve(4); }\n"
            "    for (i64 i = 0; i < n; i += 1) {\n"
            "      i64 x = (i * 17 + seed) & 65535;\n"
            "      rs.push(Rec{a: x, b: x ^ 43690, c: (x * 3) & 65535, d: 65535 - x});\n"
            "    }\n"
            "    for (i64 i = 0; i < n; i += 1) {\n"
            "      match rs.pop() { some(r) => { acc = (acc + r.a + 3 * r.b + 5 * r.c + 7 * r.d) & 2147483647; }, none => { return 2; } }\n"
            "    }\n"
            "  }\n"
            "  println(\"{acc}\");\n"
            "  return 0;\n"
            "}\n"
        )
        ll_o3 = td / "decoupled_o3.ll"
        exe_o3 = td / "decoupled_o3"
        rb = run_cmd([str(STILL), "-O3", "--emit-ir", str(ll_o3), "-o", str(exe_o3), str(src)], env=env)
        assert rb.returncode == 0, rb.stderr
        has_gg, grow_info = _find_fast_grow_loop_overflows(ll_o3.read_text())
        assert has_gg, "expected lv_guard_grow 2-tier dispatch in -O3 IR"
        assert len(grow_info) >= 2, f"expected >=2 fast_ov grow loops (i64 + Rec), got {grow_info}"
        for gbb, ovs in grow_info:
            assert not ovs, f"fast_ov loop containing {gbb} still has with.overflow: {ovs}"

        # --draft must never apply loop versioning
        ll_draft = td / "decoupled_draft.ll"
        exe_draft = td / "decoupled_draft"
        rd = run_cmd([str(STILL), "-O3", "--draft", "--emit-ir", str(ll_draft), "-o", str(exe_draft), str(src)], env=env)
        assert rd.returncode == 0, rd.stderr
        assert "lv_guard_grow" not in ll_draft.read_text(), "--draft must not emit lv_guard_grow"

        # -O0 binary for parity checks
        exe_o0 = td / "decoupled_o0"
        r0 = run_cmd([str(STILL), "-O0", "-o", str(exe_o0), str(src)], env=env)
        assert r0.returncode == 0, r0.stderr

        def expected_sum(n, seed, kind):
            acc = 0
            for i in range(n):
                x = (i * 17 + seed) & 65535
                if kind == 0:
                    acc = (acc + x) & 2147483647
                else:
                    acc = (acc + x + 3 * (x ^ 43690) + 5 * ((x * 3) & 65535) + 7 * (65535 - x)) & 2147483647
            return acc

        I64_MAX = (1 << 63) - 1
        pos_cases = [
            (0, 0, 0, 0),
            (0, 0, 0, 1),
            (1, I64_MAX, 0, 0),
            (1, I64_MAX, 0, 1),
            (10, I64_MAX - 9 * 17, 0, 0),
            (10, I64_MAX - 9 * 17, 1, 0),
            (10, I64_MAX - 9 * 17, 2, 0),
            (10, I64_MAX - 9 * 17, 0, 1),
            (10, I64_MAX - 9 * 17, 1, 1),
            (10, I64_MAX - 9 * 17, 2, 1),
            (4096, 12345, 0, 0),
            (4096, 12345, 1, 0),
            (4096, 12345, 2, 0),
            (4096, 12345, 0, 1),
            (4096, 12345, 1, 1),
            (4096, 12345, 2, 1),
        ]
        for n, seed, mode, kind in pos_cases:
            rr = run_cmd([str(exe_o3), str(n), str(seed), str(mode), str(kind)], env=env)
            assert rr.returncode == 0, f"pos {(n, seed, mode, kind)} failed: {rr.returncode} {rr.stderr}"
            exp = expected_sum(n, seed, kind)
            assert int(rr.stdout.strip()) == exp, f"pos {(n, seed, mode, kind)}: got {rr.stdout.strip()}, want {exp}"

        neg_cases = [
            (2, I64_MAX - 16, 0, 0),
            (10, I64_MAX - 10, 0, 0),
            (10, I64_MAX - 10, 1, 0),
            (10, I64_MAX - 10, 2, 0),
            (10, I64_MAX - 9 * 17 + 1, 0, 0),
            (10, I64_MAX - 9 * 17 + 1, 1, 0),
            (10, I64_MAX - 9 * 17 + 1, 2, 0),
            (10, I64_MAX - 9 * 17 + 1, 0, 1),
            (10, I64_MAX - 9 * 17 + 1, 1, 1),
            (10, I64_MAX - 9 * 17 + 1, 2, 1),
        ]
        for n, seed, mode, kind in neg_cases:
            for label, binp in [("O3", exe_o3), ("O0", exe_o0)]:
                nr = run_cmd([str(binp), str(n), str(seed), str(mode), str(kind)], env=env)
                assert nr.returncode == -signal.SIGABRT, (
                    f"{label} neg {(n, seed, mode, kind)}: expected SIGABRT (-6), got rc={nr.returncode}, out={nr.stdout!r}, err={nr.stderr!r}"
                )
        print("  [ok] 2-tier decoupled overflow/grow versioning (IR + 16 pos + 20 O3/O0 SIGABRT neg + --draft)")


def main():
    print("Running Part 1 trap-elision & signed div/mod UB suite...")
    test_proved_ir_and_vectorization()
    test_fail_closed_draft_and_unverified()
    test_int_min_div_mod_traps()
    test_vec_pop_range_opt_and_soundness()
    test_decoupled_overflow_and_grow_versioning()
    print("Part 1 trap-elision suite PASSED.")


if __name__ == "__main__":
    main()
