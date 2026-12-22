#!/usr/bin/env python3
"""
Phase 5 (`wky-vcc` Verified Backend + `@certified_binary` + `@asm_verified`) End-to-End Suite.

Verifies:
  1. Zero-LLVM TCB purity of `src/backend/wky_vcc.c` & `include/still/wky_vcc.h`.
  2. Live native Apple Silicon Mach-O execution of `wky-vcc` binaries (0 linker warnings)
     with 120+ differential fuzz & boundary inputs compared against `still --interp-func`,
     LLVM `-O3` native binaries, and independent Python reference formulas (including
     Kogge-Stone ChaCha20 `add32`, `rotl16/12/8/7`, `ct_xor`, `ct_tag_eq128`, signed/unsigned
     comparisons, loops `sum_to`/`fib`, `mut`/`out` params, intra-module `bl` calls,
     sign/zero casts, and live hardware `brk #1` overflow trap verification).
  3. Multi-target object generation + post-emit `wky-asm-gate --check-dit` across
     ARM64 Mach-O, ARM64 ELF64, and x86-64 ELF64 (verifying `msr DIT, #1; isb` / `lfence`,
     full stack & GPR scrubbing, `--vcc-only-certified`, and fail-closed non-`@secret` reject).
  4. `@asm_verified(arm64, "<hex>")` native execution + 5 adversarial rejections (missing
     `@ensures`, invalid arch/hex/alignment, hidden `brk #1` trap, secret branch / missing DIT,
     target arch mismatch).
  5. `@certified_binary` & `@asm_verified` anti-gaming in `wky-spec-binder` & `wky-delta-check`.
  6. Live Lean 4.37.0 build of `lean/WkyVcc/{Mir,Arm64,X86_64,Verify}.lean` (`-DwarningAsError=true`)
     + unmodified per-binary translation certificates (`CertArm`, `CertX86`, `CertAsm`, ZERO
     `set_option`) verified through `scripts/wky_lean_env_audit.lean`, `con-leche`, and `con-ron`,
     plus adversarial 1-bit cert tamper rejection and Lean `._unsafe_rec` / forged `ctorIdx._impl`
     hijack rejections.
"""

import os
import platform
import random
import re
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STILL = sys.argv[1] if len(sys.argv) > 1 else str(ROOT / "build-cmake" / "still")
AUDIT_SCRIPT = str(ROOT / "scripts" / "wky_lean_env_audit.lean")
LEAN_VCC_ROOT = ROOT / "lean"

CON_LECHE_CAND = ROOT / "third_party/con-leche/.lake/build/bin/con-leche"
CON_RON_CAND = ROOT / "third_party/con-ron/target/release/con-ron"
_CVC5_MAC = ROOT / "third_party/cvc5-bin/cvc5-macOS-arm64-static/bin/cvc5"
_CVC5_LIN = ROOT / "third_party/cvc5-bin/cvc5-Linux-x86_64-static/bin/cvc5"
CVC5_CAND = _CVC5_MAC if _CVC5_MAC.exists() else _CVC5_LIN
ETHOS_CAND = ROOT / "third_party/ethos-bin/ethos"
CPC_SIG_CAND = ROOT / "third_party/cvc5/proofs/eo/cpc/Cpc.eo"
ELAN_BIN = Path.home() / ".elan" / "bin"


def tool_env():
    env = os.environ.copy()
    extras = []
    for p in (CVC5_CAND.parent, ETHOS_CAND.parent, CON_LECHE_CAND.parent, CON_RON_CAND.parent, ELAN_BIN):
        if p.exists():
            extras.append(str(p))
    if extras:
        env["PATH"] = os.pathsep.join(extras + [env.get("PATH", "")])
    if CPC_SIG_CAND.exists():
        env["WKY_ETHOS_CPC_SIG"] = str(CPC_SIG_CAND)
    return env


def run(cmd, env=None, cwd=None, check=False):
    r = subprocess.run(cmd, env=env, cwd=cwd, text=True, capture_output=True)
    if check and r.returncode != 0:
        raise AssertionError(
            f"Command failed (rc={r.returncode}): {cmd}\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
        )
    return r


def u32(x):
    return x & 0xFFFFFFFF


def u64(x):
    return x & 0xFFFFFFFFFFFFFFFF


def s64(x):
    x &= 0xFFFFFFFFFFFFFFFF
    return x - (1 << 64) if (x & (1 << 63)) else x


def test_zero_llvm_purity():
    for rel in ("src/backend/wky_vcc.c", "include/still/wky_vcc.h"):
        src = (ROOT / rel).read_text()
        assert "llvm-c/" not in src.lower(), f"LLVM header leaked into {rel}"
        assert "LLVMBuild" not in src and "LLVMModule" not in src, f"LLVM symbol leaked into {rel}"
    print("  [ok] wky_vcc zero-LLVM TCB purity verified")


def test_native_execution_and_diff_fuzz():
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        print("  [skip] native Mach-O ARM64 execution (host is not Apple Silicon)")
        return

    env = tool_env()
    with tempfile.TemporaryDirectory(prefix="wky_p5_native_") as td:
        td_p = Path(td)
        wky_src = td_p / "suite.wky"
        wky_src.write_text("""\
@certified_binary
@secret
@noalloc
@no_abort
@max_stack(512)
@ensures(ret == (a ^ b))
pub fn ct_xor(u32 a, u32 b) -> u32 {
    return a ^ b;
}

@certified_binary
@secret
@noalloc
@no_abort
@max_stack(512)
@ensures(ret == ((v << 16) | (v >> 16)))
pub fn rotl16(u32 v) -> u32 {
    return (v << 16) | (v >> 16);
}

@certified_binary
@secret
@noalloc
@no_abort
@max_stack(512)
@ensures(ret == ((v << 12) | (v >> 20)))
pub fn rotl12(u32 v) -> u32 {
    return (v << 12) | (v >> 20);
}

@certified_binary
@secret
@noalloc
@no_abort
@max_stack(512)
@ensures(ret == ((v << 8) | (v >> 24)))
pub fn rotl8(u32 v) -> u32 {
    return (v << 8) | (v >> 24);
}

@certified_binary
@secret
@noalloc
@no_abort
@max_stack(512)
@ensures(ret == ((v << 7) | (v >> 25)))
pub fn rotl7(u32 v) -> u32 {
    return (v << 7) | (v >> 25);
}

@certified_binary
@secret
@noalloc
@no_abort
@max_stack(1024)
@ensures(ret == (a + b))
pub fn chacha_add32(u32 a, u32 b) -> u32 {
    u32 p0 = a ^ b;
    u32 g0 = a & b;
    u32 g1 = g0 | (p0 & (g0 << 1));
    u32 p1 = p0 & (p0 << 1);
    u32 g2 = g1 | (p1 & (g1 << 2));
    u32 p2 = p1 & (p1 << 2);
    u32 g3 = g2 | (p2 & (g2 << 4));
    u32 p3 = p2 & (p2 << 4);
    u32 g4 = g3 | (p3 & (g3 << 8));
    u32 p4 = p3 & (p3 << 8);
    u32 g5 = g4 | (p4 & (g4 << 16));
    return p0 ^ (g5 << 1);
}

@certified_binary
@secret
@noalloc
@no_abort
@max_stack(1024)
@ensures((ret == 1) == ((a0 == b0) && (a1 == b1)))
pub fn ct_tag_eq128(u64 a0, u64 a1, u64 b0, u64 b1) -> u64 {
    u64 d = (a0 ^ b0) | (a1 ^ b1);
    u64 d1 = d | (d >> 32);
    u64 d2 = d1 | (d1 >> 16);
    u64 d3 = d2 | (d2 >> 8);
    u64 d4 = d3 | (d3 >> 4);
    u64 d5 = d4 | (d4 >> 2);
    u64 d6 = d5 | (d5 >> 1);
    return (d6 & 1) ^ 1;
}

@certified_binary
@secret
@noalloc
@no_abort
@max_stack(256)
@ensures(ret == (a < b))
pub fn cmp_slt64(i64 a, i64 b) -> bool {
    return a < b;
}

@certified_binary
@secret
@noalloc
@no_abort
@max_stack(256)
@ensures(ret == (a < b))
pub fn cmp_ult64(u64 a, u64 b) -> bool {
    return a < b;
}

@certified_binary
@noalloc
@no_abort
@max_stack(256)
@requires(cap > 0)
@requires(idx < cap)
@ensures(ret < cap)
pub fn ring_next(u64 cap, u64 idx) -> u64 {
    u64 nxt = idx + 1;
    if (nxt == cap) {
        return 0;
    }
    return nxt;
}

@certified_binary
@noalloc
@max_stack(256)
pub fn sum_to(u64 n) -> u64 {
    u64 acc = 0;
    u64 i = 1;
    while (i <= n) {
        acc = acc + i;
        i = i + 1;
    }
    return acc;
}

@certified_binary
@noalloc
@max_stack(256)
pub fn fib_iter(u64 n) -> u64 {
    u64 a = 0;
    u64 b = 1;
    u64 i = 0;
    while (i < n) {
        u64 t = a + b;
        a = b;
        b = t;
        i = i + 1;
    }
    return a;
}

@certified_binary
@noalloc
@max_stack(256)
pub fn rotl_mix(u32 a, u32 b) -> u32 {
    u32 x = ct_xor(a, b);
    return rotl16(x);
}

@certified_binary
@noalloc
@max_stack(256)
pub fn inc_and_pair(mut u64 acc, out u64 prev, u64 delta) -> u64 {
    prev = acc;
    acc = acc + delta;
    return acc;
}

@certified_binary
@noalloc
@max_stack(256)
pub fn sext32_to_64(i32 x) -> i64 {
    return (i64)x;
}

@certified_binary
@noalloc
@max_stack(256)
pub fn zext32_to_64(u32 x) -> u64 {
    return (u64)x;
}
""")
        vcc_obj = td_p / "suite_vcc.o"
        r = run([
            STILL, "--verify-contracts", "--asm-gate",
            "--vcc-obj", str(vcc_obj), "--vcc-arch", "arm64", "--vcc-format", "macho",
            str(wky_src),
        ], env=env, check=True)
        assert "wky-vcc: PASS" in r.stdout, r.stdout

        # Also compile a separate trapping checked-add function WITHOUT --verify-contracts
        trap_wky = td_p / "trap_add.wky"
        trap_wky.write_text("""\
@certified_binary
@noalloc
pub fn checked_add32_trap(u32 a, u32 b) -> u32 {
    return a + b;
}
""")
        trap_obj = td_p / "trap_vcc.o"
        run([STILL, "--vcc-obj", str(trap_obj), "--vcc-arch", "arm64", "--vcc-format", "macho", str(trap_wky)],
            env=env, check=True)

        # Compile the same suite via LLVM -O3 (`--emit-mir-obj`) to compare native wky-vcc vs LLVM -O3 directly!
        llvm_obj = td_p / "suite_llvm.o"
        run([STILL, "--emit-mir-obj", str(llvm_obj), "-O3", str(wky_src)],
            env=env, check=True)

        # Build deterministic fuzz vectors
        rng = random.Random(0x574B5935)
        u32_edges = [0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFE, 0xFFFFFFFF, 0xDEADBEEF, 0x12345678]
        u64_edges = [
            0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF,
            0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF,
        ]
        pairs32 = [(a, b) for a in u32_edges[:5] for b in u32_edges[:5]]
        pairs32 += [(rng.getrandbits(32), rng.getrandbits(32)) for _ in range(100)]
        pairs64 = [(a, b) for a in u64_edges[:6] for b in u64_edges[:6]]
        pairs64 += [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(80)]

        # Write C driver that runs all functions and prints deterministic checksum + exact checks
        c_lines = [
            "#include <stdint.h>",
            "#include <stdbool.h>",
            "#include <stdio.h>",
            "#include <stdlib.h>",
            "extern uint32_t ct_xor(uint32_t, uint32_t);",
            "extern uint32_t rotl16(uint32_t);",
            "extern uint32_t rotl12(uint32_t);",
            "extern uint32_t rotl8(uint32_t);",
            "extern uint32_t rotl7(uint32_t);",
            "extern uint32_t chacha_add32(uint32_t, uint32_t);",
            "extern uint64_t ct_tag_eq128(uint64_t, uint64_t, uint64_t, uint64_t);",
            "extern bool cmp_slt64(int64_t, int64_t);",
            "extern bool cmp_ult64(uint64_t, uint64_t);",
            "extern uint64_t ring_next(uint64_t, uint64_t);",
            "extern uint64_t sum_to(uint64_t);",
            "extern uint64_t fib_iter(uint64_t);",
            "extern uint32_t rotl_mix(uint32_t, uint32_t);",
            "extern uint64_t inc_and_pair(uint64_t *acc, uint64_t *prev, uint64_t delta);",
            "extern int64_t sext32_to_64(int32_t x);",
            "extern uint64_t zext32_to_64(uint32_t x);",
            "int main(void) {",
        ]
        # Emit all 125 32-bit tests
        for idx, (a, b) in enumerate(pairs32):
            exp_add = u32(a + b)
            exp_xor = u32(a ^ b)
            exp_r16 = u32((a << 16) | (a >> 16))
            exp_r12 = u32((a << 12) | (a >> 20))
            exp_r8 = u32((a << 8) | (a >> 24))
            exp_r7 = u32((a << 7) | (a >> 25))
            exp_mix = u32(((exp_xor) << 16) | ((exp_xor) >> 16))
            c_lines.append(
                f"  if (chacha_add32({a}u, {b}u) != {exp_add}u) {{ fprintf(stderr, \"add32 fail {idx}\\n\"); return 1; }}"
            )
            c_lines.append(
                f"  if (ct_xor({a}u, {b}u) != {exp_xor}u) {{ fprintf(stderr, \"xor fail {idx}\\n\"); return 2; }}"
            )
            c_lines.append(
                f"  if (rotl16({a}u) != {exp_r16}u || rotl12({a}u) != {exp_r12}u || "
                f"rotl8({a}u) != {exp_r8}u || rotl7({a}u) != {exp_r7}u) {{ fprintf(stderr, \"rotl fail {idx}\\n\"); return 3; }}"
            )
            c_lines.append(
                f"  if (rotl_mix({a}u, {b}u) != {exp_mix}u) {{ fprintf(stderr, \"mix fail {idx}\\n\"); return 4; }}"
            )
        # Emit all 116 64-bit tests
        for idx, (a, b) in enumerate(pairs64):
            exp_slt = 1 if s64(a) < s64(b) else 0
            exp_ult = 1 if u64(a) < u64(b) else 0
            c_lines.append(
                f"  if ((cmp_slt64((int64_t){a}ULL, (int64_t){b}ULL) ? 1 : 0) != {exp_slt}) return 5;"
            )
            c_lines.append(
                f"  if ((cmp_ult64({a}ULL, {b}ULL) ? 1 : 0) != {exp_ult}) return 6;"
            )
            c_lines.append(
                f"  if (ct_tag_eq128({a}ULL, {b}ULL, {a}ULL, {b}ULL) != 1ULL) return 7;"
            )
            c_lines.append(
                f"  if (ct_tag_eq128({a}ULL, {b}ULL, {a}ULL, {b ^ 1}ULL) != 0ULL) return 8;"
            )
        # Ring next, loops, mut/out, casts
        c_lines += [
            "  if (ring_next(7ULL, 6ULL) != 0ULL || ring_next(7ULL, 5ULL) != 6ULL) return 9;",
            "  if (sum_to(0ULL) != 0ULL || sum_to(100ULL) != 5050ULL) return 10;",
            "  if (fib_iter(0ULL) != 0ULL || fib_iter(1ULL) != 1ULL || fib_iter(20ULL) != 6765ULL) return 11;",
            "  uint64_t acc = 40ULL, prev = 999ULL;",
            "  uint64_t r = inc_and_pair(&acc, &prev, 2ULL);",
            "  if (r != 42ULL || acc != 42ULL || prev != 40ULL) return 12;",
            "  if (sext32_to_64(-1) != -1LL || sext32_to_64((int32_t)0x80000000u) != -2147483648LL) return 13;",
            "  if (zext32_to_64(0xffffffffu) != 0xffffffffULL) return 14;",
            "  printf(\"DIFF_FUZZ_OK_241_VECTORS\\n\");",
            "  return 0;",
            "}",
        ]
        harness_c = td_p / "harness.c"
        harness_c.write_text("\n".join(c_lines) + "\n")

        # Link against wky-vcc Mach-O .o with -Wall -Wextra -Werror (0 warnings!)
        vcc_exe = td_p / "run_vcc"
        r_link = run(["/usr/bin/cc", "-Wall", "-Wextra", "-Werror", str(harness_c), str(vcc_obj), "-o", str(vcc_exe)],
                     env=env, check=True)
        assert r_link.stderr.strip() == "", f"Unexpected linker warnings: {r_link.stderr}"

        # Link against LLVM -O3 .o
        llvm_exe = td_p / "run_llvm"
        run(["/usr/bin/cc", "-Wall", "-Wextra", "-Werror", str(harness_c), str(llvm_obj), "-o", str(llvm_exe)],
            env=env, check=True)

        rv = run([str(vcc_exe)], env=env, check=True)
        rl = run([str(llvm_exe)], env=env, check=True)
        assert rv.stdout == rl.stdout == "DIFF_FUZZ_OK_241_VECTORS\n", (rv.stdout, rl.stdout)

        # Cross-check against still --interp-func (MIR reference interpreter)
        interp_cases = [
            ("chacha_add32", "4294967295,1", "0"),
            ("chacha_add32", "305419896,2654435769", str(u32(305419896 + 2654435769))),
            ("rotl16", "305419896", str(u32((305419896 << 16) | (305419896 >> 16)))),
            ("ct_tag_eq128", "123,456,123,456", "1"),
            ("ct_tag_eq128", "123,456,123,457", "0"),
            ("ring_next", "7,6", "0"),
            ("sum_to", "100", "5050"),
            ("fib_iter", "20", "6765"),
        ]
        for fn_name, args_s, exp_s in interp_cases:
            ri = run([STILL, "--interp-func", fn_name, "--interp-args", args_s, str(wky_src)],
                     env=env, check=True)
            assert ri.stdout.strip() == f"interp: {exp_s}", f"MIR interp mismatch for {fn_name}({args_s}): {ri.stdout}"

        # Verify live hardware overflow trap (`brk #1`) on unproved checked_add32_trap
        trap_c = td_p / "trap_harness.c"
        trap_c.write_text("""\
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
extern uint32_t checked_add32_trap(uint32_t, uint32_t);
int main(int argc, char **argv) {
    (void)argc;
    uint32_t a = (uint32_t)strtoul(argv[1], NULL, 0);
    uint32_t b = (uint32_t)strtoul(argv[2], NULL, 0);
    printf("%u\\n", checked_add32_trap(a, b));
    return 0;
}
""")
        trap_exe = td_p / "run_trap"
        run(["/usr/bin/cc", "-Wall", "-Wextra", "-Werror", str(trap_c), str(trap_obj), "-o", str(trap_exe)],
            env=env, check=True)
        r_ok = run([str(trap_exe), "100", "200"], env=env, check=True)
        assert r_ok.stdout.strip() == "300", r_ok.stdout
        r_tr = run([str(trap_exe), "0xffffffff", "1"], env=env)
        assert r_tr.returncode < 0 and (-r_tr.returncode) in (signal.SIGTRAP, signal.SIGILL, signal.SIGABRT), (
            f"Expected hardware trap signal on u32 overflow, got rc={r_tr.returncode}"
        )

    print("  [ok] native Apple Silicon Mach-O execution + 241-vector diff-fuzz (vcc == LLVM -O3 == MIR interp) + live brk #1 trap")


def test_multitarget_and_asm_gate():
    env = tool_env()
    with tempfile.TemporaryDirectory(prefix="wky_p5_targets_") as td:
        td_p = Path(td)
        wky = td_p / "ct_mod.wky"
        wky.write_text("""\
@certified_binary
@secret
@noalloc
@no_abort
@max_stack(256)
@ensures(ret == (a ^ b))
pub fn ct_xor(u32 a, u32 b) -> u32 {
    return a ^ b;
}

@certified_binary
@secret
@noalloc
@no_abort
@max_stack(256)
@ensures(ret == ((v << 16) | (v >> 16)))
pub fn rotl16(u32 v) -> u32 {
    return (v << 16) | (v >> 16);
}

@noalloc
pub fn helper_plain(u32 x) -> u32 {
    return x ^ 1;
}
""")
        # 1. ARM64 Mach-O (--vcc-only-certified omits helper_plain so --check-dit passes!)
        o_macho = td_p / "ct_arm64_macho.o"
        run([
            STILL, "--verify-contracts", "--asm-gate", "--check-dit", "--vcc-only-certified",
            "--vcc-obj", str(o_macho), "--vcc-arch", "arm64", "--vcc-format", "macho", str(wky),
        ], env=env, check=True)
        b_macho = o_macho.read_bytes()
        assert b_macho[:4] == b"\xcf\xfa\xed\xfe", "Invalid Mach-O 64 magic"

        # 2. ARM64 ELF64
        o_a64_elf = td_p / "ct_arm64_elf.o"
        run([
            STILL, "--verify-contracts", "--asm-gate", "--check-dit", "--vcc-only-certified",
            "--vcc-obj", str(o_a64_elf), "--vcc-arch", "arm64", "--vcc-format", "elf", str(wky),
        ], env=env, check=True)
        b_a64 = o_a64_elf.read_bytes()
        assert b_a64[:4] == b"\x7fELF" and struct.unpack("<H", b_a64[18:20])[0] == 183, "Invalid ELF64 AArch64 header"

        # 3. x86-64 ELF64
        o_x86_elf = td_p / "ct_x86_elf.o"
        run([
            STILL, "--verify-contracts", "--asm-gate", "--check-dit", "--vcc-only-certified",
            "--vcc-obj", str(o_x86_elf), "--vcc-arch", "x86_64", "--vcc-format", "elf", str(wky),
        ], env=env, check=True)
        b_x86 = o_x86_elf.read_bytes()
        assert b_x86[:4] == b"\x7fELF" and struct.unpack("<H", b_x86[18:20])[0] == 62, "Invalid ELF64 x86-64 header"

        # Verify llvm-objdump sees real hardware DIT/lfence + scrubbing
        objdump = shutil.which("llvm-objdump") or shutil.which("objdump")
        if objdump:
            d_arm = run([objdump, "-d", str(o_macho)], env=env, check=True).stdout.lower()
            assert "msr" in d_arm and "dit" in d_arm and "isb" in d_arm, d_arm
            assert "xzr" in d_arm, d_arm
            assert "helper_plain" not in d_arm, "--vcc-only-certified failed to exclude non-certified helper"

        # Negative: without --vcc-only-certified, non-@secret helper_plain MUST fail --check-dit!
        r_fail = run([
            STILL, "--verify-contracts", "--asm-gate", "--check-dit",
            "--vcc-obj", str(td_p / "should_fail.o"), "--vcc-arch", "arm64", "--vcc-format", "macho", str(wky),
        ], env=env)
        assert r_fail.returncode != 0 and "violates ARM64 DIT" in r_fail.stderr, (r_fail.stdout, r_fail.stderr)

    print("  [ok] multi-target ARM64 Mach-O / ARM64 ELF64 / x86-64 ELF64 + --check-dit + --vcc-only-certified")


def test_asm_verified_positive_and_negative():
    env = tool_env()
    # Valid constant-time ARM64 `asm_ct_xor64`: msr DIT,#1; isb; eor x0,x0,x1; mov x1..x15,xzr; ret
    GOOD_HEX = (
        "5f4103d5df3f03d5000001ca"
        "e1031faae2031faae3031faae4031faae5031faae6031faae7031faa"
        "e8031faae9031faaea031faaeb031faaec031faaed031faaee031faaef031faa"
        "c0035fd6"
    )
    with tempfile.TemporaryDirectory(prefix="wky_p5_asm_") as td:
        td_p = Path(td)
        # Positive: compiles, passes asm-gate --check-dit, links & executes natively on Apple Silicon
        good_wky = td_p / "good_asm.wky"
        good_wky.write_text(f"""\
@asm_verified(arm64, "{GOOD_HEX}")
@secret
@noalloc
@no_abort
@max_stack(64)
@ensures(ret == (a ^ b))
pub fn asm_ct_xor64(u64 a, u64 b) -> u64 {{
    return a ^ b;
}}
""")
        good_obj = td_p / "good_asm.o"
        run([
            STILL, "--verify-contracts", "--asm-gate", "--check-dit",
            "--vcc-obj", str(good_obj), "--vcc-arch", "arm64", "--vcc-format", "macho", str(good_wky),
        ], env=env, check=True)

        if platform.system() == "Darwin" and platform.machine() == "arm64":
            hc = td_p / "asm_harness.c"
            hc.write_text("""\
#include <stdint.h>
#include <stdio.h>
extern uint64_t asm_ct_xor64(uint64_t, uint64_t);
int main(void) {
    uint64_t a = 0xdeadbeefcafebabeULL, b = 0x0123456789abcdefULL;
    if (asm_ct_xor64(a, b) != (a ^ b)) return 1;
    if (asm_ct_xor64(0ULL, ~0ULL) != ~0ULL) return 2;
    printf("ASM_VERIFIED_EXEC_OK\\n");
    return 0;
}
""")
            exe = td_p / "run_asm"
            run(["/usr/bin/cc", "-Wall", "-Wextra", "-Werror", str(hc), str(good_obj), "-o", str(exe)],
                env=env, check=True)
            rexe = run([str(exe)], env=env, check=True)
            assert rexe.stdout.strip() == "ASM_VERIFIED_EXEC_OK", rexe.stdout

        # Neg 4a: missing @ensures -> rejected by MIR verifier
        no_ens = td_p / "no_ens.wky"
        no_ens.write_text(f"""\
@asm_verified(arm64, "{GOOD_HEX}")
@noalloc
pub fn bad_no_ens(u64 a, u64 b) -> u64 {{
    return a ^ b;
}}
""")
        r4a = run([STILL, "--vcc-obj", str(td_p / "n4a.o"), str(no_ens)], env=env)
        assert r4a.returncode != 0 and "@ensures" in r4a.stderr, (r4a.stdout, r4a.stderr)

        # Neg 4b: invalid arch & non-4-byte-aligned ARM64 hex -> rejected by parser
        for name, attr in [
            ("bad_arch.wky", '@asm_verified(mips, "c0035fd6")'),
            ("bad_align.wky", '@asm_verified(arm64, "c0035f")'),
            ("bad_hex.wky", '@asm_verified(arm64, "zzzzzzzz")'),
        ]:
            p = td_p / name
            p.write_text(f'{attr}\n@ensures(ret == a)\npub fn f(u64 a) -> u64 {{ return a; }}\n')
            rb = run([STILL, "--vcc-obj", str(td_p / f"{name}.o"), str(p)], env=env)
            assert rb.returncode != 0, f"Parser failed to reject {name}"

        # Neg 4c: hidden `brk #1` (200020d4) trap inside @asm_verified -> rejected by asm-gate
        trap_asm = td_p / "trap_asm.wky"
        trap_asm.write_text("""\
@asm_verified(arm64, "200020d4c0035fd6")
@noalloc
@no_abort
@ensures(ret == a)
pub fn bad_trap_asm(u64 a) -> u64 {
    return a;
}
""")
        r4c = run([STILL, "--asm-gate", "--vcc-obj", str(td_p / "n4c.o"), str(trap_asm)], env=env)
        assert r4c.returncode != 0 and ("brk" in r4c.stderr.lower() or "trap" in r4c.stderr.lower()), (r4c.stdout, r4c.stderr)

        # Neg 4d: secret-dependent branch `cbz x0, +4` (200000b4) or missing DIT -> rejected by --check-dit
        br_asm = td_p / "br_asm.wky"
        br_asm.write_text("""\
@asm_verified(arm64, "5f4103d5df3f03d5200000b4000001cac0035fd6")
@secret
@noalloc
@no_abort
@ensures(ret == (a ^ b))
pub fn bad_br_asm(u64 a, u64 b) -> u64 {
    return a ^ b;
}
""")
        r4d = run([STILL, "--asm-gate", "--check-dit", "--vcc-obj", str(td_p / "n4d.o"), str(br_asm)], env=env)
        assert r4d.returncode != 0 and ("branch" in r4d.stderr.lower() or "unscrubbed" in r4d.stderr.lower()), (r4d.stdout, r4d.stderr)

        # Neg 4e: target architecture mismatch (arm64 asm compiled with --vcc-arch x86_64)
        r4e = run([STILL, "--vcc-obj", str(td_p / "n4e.o"), "--vcc-arch", "x86_64", "--vcc-format", "elf", str(good_wky)],
                  env=env)
        assert r4e.returncode != 0 and "targets" in r4e.stderr.lower(), (r4e.stdout, r4e.stderr)

    print("  [ok] @asm_verified native execution + 5 adversarial rejections")


def test_certified_binary_anti_gaming():
    env = tool_env()
    GOOD_HEX = "5f4103d5df3f03d5000001cac0035fd6"
    ALT_HEX = "5f4103d5df3f03d50000018ac0035fd6"  # `and` instead of `eor`!
    with tempfile.TemporaryDirectory(prefix="wky_p5_gaming_") as td:
        td_p = Path(td)
        spec1 = td_p / "spec1.wspec"
        spec1.write_text("""\
@boundary
@certified_binary
@noalloc
@no_abort
@ensures(ret == (a ^ b))
pub fn f_cert(u64 a, u64 b) -> u64 {
    return a ^ b;
}
""")
        # Good impl matches @certified_binary
        good1 = td_p / "good1.wky"
        good1.write_text("""\
@boundary
@certified_binary
@noalloc
@no_abort
@ensures(ret == (a ^ b))
pub fn f_cert(u64 a, u64 b) -> u64 {
    return a ^ b;
}
""")
        run([STILL, "--spec-bind", str(spec1), str(good1)], env=env, check=True)

        # Attack 5a: Drop @certified_binary -> MUST fail --spec-bind AND --delta-check
        drop1 = td_p / "drop1.wky"
        drop1.write_text("""\
@boundary
@noalloc
@no_abort
@ensures(ret == (a ^ b))
pub fn f_cert(u64 a, u64 b) -> u64 {
    return a ^ b;
}
""")
        r5a = run([STILL, "--spec-bind", str(spec1), str(drop1)], env=env)
        assert r5a.returncode != 0 and ("certified_binary" in r5a.stderr or "Assurance Tuple" in r5a.stderr), (r5a.stdout, r5a.stderr)
        r5a_d = run([STILL, "--anchor-base", str(spec1), str(drop1)], env=env)
        assert r5a_d.returncode != 0 and "certified_binary" in (r5a_d.stdout + r5a_d.stderr), (r5a_d.stdout, r5a_d.stderr)

        # Attack 5b: Sneak unapproved @asm_verified into impl whose spec doesn't allow it
        sneak = td_p / "sneak_asm.wky"
        sneak.write_text(f"""\
@boundary
@certified_binary
@asm_verified(arm64, "{GOOD_HEX}")
@noalloc
@no_abort
@ensures(ret == (a ^ b))
pub fn f_cert(u64 a, u64 b) -> u64 {{
    return a ^ b;
}}
""")
        r5b = run([STILL, "--spec-bind", str(spec1), str(sneak)], env=env)
        assert r5b.returncode != 0 and ("asm_verified" in r5b.stderr or "Assurance Tuple" in r5b.stderr), (r5b.stdout, r5b.stderr)

        # Attack 5c: Mutate @asm_verified hex bytes in impl vs locked spec
        spec_asm = td_p / "spec_asm.wspec"
        spec_asm.write_text(f"""\
@boundary
@asm_verified(arm64, "{GOOD_HEX}")
@noalloc
@no_abort
@ensures(ret == (a ^ b))
pub fn f_asm(u64 a, u64 b) -> u64 {{
    return a ^ b;
}}
""")
        mut_asm = td_p / "mut_asm.wky"
        mut_asm.write_text(f"""\
@boundary
@asm_verified(arm64, "{ALT_HEX}")
@noalloc
@no_abort
@ensures(ret == (a ^ b))
pub fn f_asm(u64 a, u64 b) -> u64 {{
    return a ^ b;
}}
""")
        r5c = run([STILL, "--spec-bind", str(spec_asm), str(mut_asm)], env=env)
        assert r5c.returncode != 0 and ("asm_verified" in r5c.stderr or "Assurance Tuple" in r5c.stderr), (r5c.stdout, r5c.stderr)
        r5c_d = run([STILL, "--anchor-base", str(spec_asm), str(mut_asm)], env=env)
        assert r5c_d.returncode != 0 and "asm_verified" in (r5c_d.stdout + r5c_d.stderr), (r5c_d.stdout, r5c_d.stderr)

    print("  [ok] @certified_binary & @asm_verified spec-binder + delta-check anti-gaming verified")


def test_lean_vcc_and_certificates():
    env = tool_env()
    lean_bin = shutil.which("lean", path=env["PATH"])
    if not lean_bin:
        print("  [skip] Lean 4 not installed on PATH")
        return

    sys_lp = run([lean_bin, "--print-libdir"], env=env, check=True).stdout.strip()
    with tempfile.TemporaryDirectory(prefix="wky_p5_lean_") as td:
        td_p = Path(td)
        vcc_out = td_p / "vcc_lib"
        (vcc_out / "WkyVcc").mkdir(parents=True)
        cert_out = td_p / "certs"
        cert_out.mkdir()

        lp = f"{cert_out}:{vcc_out}:{sys_lp}"
        lenv = env.copy()
        lenv["LEAN_PATH"] = lp

        # 1. Compile all 4 WkyVcc formal compiler/proof modules with -DwarningAsError=true
        for mod in ("Mir", "Arm64", "X86_64", "Verify"):
            run([
                lean_bin, "-DwarningAsError=true", f"--root={LEAN_VCC_ROOT}",
                str(LEAN_VCC_ROOT / "WkyVcc" / f"{mod}.lean"),
                "-o", str(vcc_out / "WkyVcc" / f"{mod}.olean"),
            ], env=lenv, check=True)

        # Audit WkyVcc.Verify with QED_LEAF env auditor (strict 3 axioms, zero partial/unsafe escapes)
        ra = run([lean_bin, "--run", AUDIT_SCRIPT, "WkyVcc.Verify"], env=lenv, check=True)
        assert "AUDIT_OK" in ra.stdout and "axioms=3" in ra.stdout, (ra.stdout, ra.stderr)

        # 2. Emit UNMODIFIED ARM64, x86-64, and @asm_verified Lean certificates (ZERO set_option!)
        crypto_wky = td_p / "crypto_cert.wky"
        crypto_wky.write_text("""\
@certified_binary
@secret
@noalloc
@no_abort
@max_stack(256)
@ensures(ret == (a ^ b))
pub fn ct_xor(u32 a, u32 b) -> u32 {
    return a ^ b;
}

@certified_binary
@secret
@noalloc
@no_abort
@max_stack(256)
@ensures(ret == ((v << 16) | (v >> 16)))
pub fn rotl16(u32 v) -> u32 {
    return (v << 16) | (v >> 16);
}

@certified_binary
@secret
@noalloc
@no_abort
@max_stack(512)
@ensures((ret == 1) == ((a0 == b0) && (a1 == b1)))
pub fn ct_tag_eq128(u64 a0, u64 a1, u64 b0, u64 b1) -> u64 {
    u64 d = (a0 ^ b0) | (a1 ^ b1);
    u64 d1 = d | (d >> 32);
    u64 d2 = d1 | (d1 >> 16);
    u64 d3 = d2 | (d2 >> 8);
    u64 d4 = d3 | (d3 >> 4);
    u64 d5 = d4 | (d4 >> 2);
    u64 d6 = d5 | (d5 >> 1);
    return (d6 & 1) ^ 1;
}

@certified_binary
@secret
@noalloc
@no_abort
@max_stack(256)
@ensures(ret == (a < b))
pub fn cmp_lt64(i64 a, i64 b) -> bool {
    return a < b;
}
""")
        GOOD_HEX = (
            "5f4103d5df3f03d5000001ca"
            "e1031faae2031faae3031faae4031faae5031faae6031faae7031faa"
            "e8031faae9031faaea031faaeb031faaec031faaed031faaee031faaef031faa"
            "c0035fd6"
        )
        asm_wky = td_p / "asm_cert.wky"
        asm_wky.write_text(f"""\
@asm_verified(arm64, "{GOOD_HEX}")
@secret
@noalloc
@no_abort
@max_stack(64)
@ensures(ret == (a ^ b))
pub fn asm_ct_xor64(u64 a, u64 b) -> u64 {{
    return a ^ b;
}}
""")
        cert_arm = cert_out / "CertArm.lean"
        cert_x86 = cert_out / "CertX86.lean"
        cert_asm = cert_out / "CertAsm.lean"
        cert_asm_x86 = cert_out / "CertAsmX86.lean"
        arm_o = td_p / "arm.o"
        x86_o = td_p / "x86.o"
        asm_o = td_p / "asm.o"
        asm_x86_o = td_p / "asm_x86.o"

        asm_x86_wky = td_p / "asm_x86_cert.wky"
        asm_x86_wky.write_text("""\
@asm_verified(x86_64, "0faee84889f84831f04831c94831d24831f64831ff4d31c04d31c94d31d24d31dbc3")
@secret
@noalloc
@no_abort
@max_stack(64)
@ensures(ret == (a ^ b))
pub fn asm_x86_xor64(u64 a, u64 b) -> u64 {
    return a ^ b;
}
""")

        run([
            STILL, "--verify-contracts", "--asm-gate", "--check-dit",
            "--vcc-obj", str(arm_o), "--vcc-arch", "arm64", "--vcc-format", "macho",
            "--vcc-emit-lean", str(cert_arm), str(crypto_wky),
        ], env=env, check=True)
        run([
            STILL, "--verify-contracts", "--asm-gate", "--check-dit",
            "--vcc-obj", str(x86_o), "--vcc-arch", "x86_64", "--vcc-format", "elf",
            "--vcc-emit-lean", str(cert_x86), str(crypto_wky),
        ], env=env, check=True)
        run([
            STILL, "--verify-contracts", "--asm-gate", "--check-dit",
            "--vcc-obj", str(asm_o), "--vcc-arch", "arm64", "--vcc-format", "macho",
            "--vcc-emit-lean", str(cert_asm), str(asm_wky),
        ], env=env, check=True)
        run([
            STILL, "--verify-contracts", "--asm-gate", "--check-dit",
            "--vcc-obj", str(asm_x86_o), "--vcc-arch", "x86_64", "--vcc-format", "elf",
            "--vcc-emit-lean", str(cert_asm_x86), str(asm_x86_wky),
        ], env=env, check=True)

        # Verify standalone `--vcc-verify-obj` passes on Mach-O ARM64 & ELF64 x86-64
        for op, cp in ((arm_o, cert_arm), (x86_o, cert_x86), (asm_o, cert_asm), (asm_x86_o, cert_asm_x86)):
            rv = run([STILL, "--vcc-verify-obj", str(op), "--vcc-verify-cert", str(cp)], env=env, check=True)
            assert "vcc-verify-obj: PASS" in rv.stdout, rv.stdout

        # Negative .o <-> Cert binding tamper test: flip 1 byte inside Mach-O & ELF64 `.text`!
        for orig_o, orig_c in ((arm_o, cert_arm), (x86_o, cert_x86)):
            raw_o = bytearray(orig_o.read_bytes())
            # Find the emitted `msr DIT, #1` (5f 41 03 d5) or `lfence` (0f ae e8) inside .o and flip 1 bit
            needle = bytes([0x5f, 0x41, 0x03, 0xd5]) if orig_o == arm_o else bytes([0x0f, 0xae, 0xe8])
            idx = raw_o.find(needle)
            assert idx > 0
            raw_o[idx] ^= 0x01
            bad_o = td_p / f"tampered_{orig_o.name}"
            bad_o.write_bytes(bytes(raw_o))
            rv_bad = run([STILL, "--vcc-verify-obj", str(bad_o), "--vcc-verify-cert", str(orig_c)], env=env)
            assert rv_bad.returncode != 0 and "SHA-256 mismatch" in rv_bad.stderr, (rv_bad.stdout, rv_bad.stderr)

        # Verify ZERO `set_option` commands in all 4 emitted certificates & functional proofs present
        for p in (cert_arm, cert_x86, cert_asm, cert_asm_x86):
            assert not re.search(r"(?m)^\s*set_option\b", p.read_text()), f"Unexpected set_option in {p.name}"
        assert "asm_ct_xor64_functional_spec" in cert_asm.read_text()
        assert "asm_x86_xor64_functional_spec" in cert_asm_x86.read_text()

        # Typecheck + QED_LEAF audit + con-leche + con-ron on all 4 UNMODIFIED certificates!
        for name in ("CertArm", "CertX86", "CertAsm", "CertAsmX86"):
            run([
                lean_bin, "-DwarningAsError=true", f"--root={cert_out}",
                str(cert_out / f"{name}.lean"), "-o", str(cert_out / f"{name}.olean"),
            ], env=lenv, check=True)
            ra_c = run([lean_bin, "--run", AUDIT_SCRIPT, name], env=lenv, check=True)
            assert "AUDIT_OK" in ra_c.stdout and "axioms=3" in ra_c.stdout, (ra_c.stdout, ra_c.stderr)
            leche_bin = str(CON_LECHE_CAND) if CON_LECHE_CAND.exists() else shutil.which("con-leche", path=lenv["PATH"])
            if leche_bin:
                rcl = run([leche_bin, "--olean", f"--search-path={lp}", name], env=lenv, check=True)
                assert "accepted" in rcl.stdout, (rcl.stdout, rcl.stderr)
            ron_bin = str(CON_RON_CAND) if CON_RON_CAND.exists() else shutil.which("con-ron", path=lenv["PATH"])
            if ron_bin:
                rcr = run([ron_bin, "--olean", f"--search-path={lp}", name], env=lenv, check=True)
                assert "accepted" in rcr.stdout, (rcr.stdout, rcr.stderr)

        # 3a. Adversarial @asm_verified wrong-answer cheat: valid CT ARM64 bytes returning 0 (`mov x0, xzr`)
        #     passes decodability & asm-gate --check-dit, MUST FAIL Lean functional contract proof!
        WRONG_CT_HEX = (
            "5f4103d5df3f03d5e0031faa"
            "e1031faae2031faae3031faae4031faae5031faae6031faae7031faa"
            "e8031faae9031faaea031faaeb031faaec031faaed031faaee031faaef031faa"
            "c0035fd6"
        )
        wrong_asm_wky = td_p / "wrong_asm.wky"
        wrong_asm_wky.write_text(f"""\
@asm_verified(arm64, "{WRONG_CT_HEX}")
@secret
@noalloc
@no_abort
@max_stack(64)
@ensures(ret == (a ^ b))
pub fn asm_zero_cheat(u64 a, u64 b) -> u64 {{
    return a ^ b;
}}
""")
        cert_wrong_asm = cert_out / "CertWrongAsm.lean"
        run([
            STILL, "--verify-contracts", "--asm-gate", "--check-dit",
            "--vcc-obj", str(td_p / "wrong_asm.o"), "--vcc-arch", "arm64", "--vcc-format", "macho",
            "--vcc-emit-lean", str(cert_wrong_asm), str(wrong_asm_wky),
        ], env=env, check=True)
        rw_lean = run([
            lean_bin, "-DwarningAsError=true", f"--root={cert_out}",
            str(cert_wrong_asm), "-o", str(cert_out / "CertWrongAsm.olean"),
        ], env=lenv)
        assert rw_lean.returncode != 0 and "0#64 = a ^^^ b" in (rw_lean.stdout + rw_lean.stderr), (
            rw_lean.stdout, rw_lean.stderr
        )

        # 3b. Adversarial tamper test: flip 1 bit in CertArm's emitted ARM64 word -> Lean MUST reject!
        tampered = cert_out / "TamperedArm.lean"
        arm_txt = cert_arm.read_text()
        arm_bad = arm_txt.replace("0xd503415f", "0xd503415e", 1)
        assert arm_bad != arm_txt
        tampered.write_text(arm_bad)
        rt = run([lean_bin, f"--root={cert_out}", str(tampered), "-o", str(cert_out / "TamperedArm.olean")],
                 env=lenv)
        assert rt.returncode != 0, "Tampered ARM64 certificate unexpectedly typechecked!"

        # 4. Adversarial QED_LEAF anti-hijack & fresh-sandbox negative tests:
        #    (a) All Lean compiler-internal suffix hijacks (`_unsafe_rec`, `_redArg`, `_cstage1`,
        #        `_cstage2`, `_sunfold`, `_boxed`) MUST be rejected by wky_lean_env_audit.lean!
        for suf, tag in [
            ("_unsafe_rec", "unsafe_rec_hijack"),
            ("_boxed", "boxed_hijack"),
            ("_redArg", "redarg_hijack"),
            ("_cstage1", "cstage1_hijack"),
            ("_cstage2", "cstage2_hijack"),
            ("_sunfold", "sunfold_hijack"),
        ]:
            mod_nm = f"Hijack{suf.lstrip('_').capitalize()}"
            hp = cert_out / f"{mod_nm}.lean"
            hp.write_text(f"def honest (n : Nat) : Nat := n + 1\ndef honest.{suf} (_ : Nat) : Nat := 999\n")
            run([lean_bin, f"--root={cert_out}", str(hp), "-o", str(cert_out / f"{mod_nm}.olean")],
                env=lenv, check=True)
            rh = run([lean_bin, "--run", AUDIT_SCRIPT, mod_nm], env=lenv)
            assert rh.returncode != 0 and tag in rh.stderr, (suf, rh.stdout, rh.stderr)

        #    (b) Forged `unsafe def MyInd.ctorIdx._impl` returning bogus constant MUST be caught!
        hijack_ctor = cert_out / "HijackCtorIdx.lean"
        hijack_ctor.write_text("""\
inductive MyEnum where | a | b
unsafe def MyEnum.fake_impl (_ : MyEnum) : Nat := 999
@[implemented_by MyEnum.fake_impl]
def MyEnum.pick (x : MyEnum) : Nat := match x with | .a => 0 | .b => 1
""")
        run([lean_bin, f"--root={cert_out}", str(hijack_ctor), "-o", str(cert_out / "HijackCtorIdx.olean")],
            env=lenv, check=True)
        rh2 = run([lean_bin, "--run", AUDIT_SCRIPT, "HijackCtorIdx"], env=lenv)
        assert rh2.returncode != 0 and "implemented_by:MyEnum.pick" in rh2.stderr, (rh2.stdout, rh2.stderr)

        #    (c) Fresh sandbox isolation test: pre-build a GOOD `PrebuiltSol.olean` in search path,
        #        then overwrite `PrebuiltSol.lean` with a broken proof (using `sorry`-free type error).
        #        L1 QED_LEAF MUST compile fresh inside an isolated sandbox and REJECT the tampered `.lean`
        #        (proving pre-built `.olean` files in `--qed-search-path` are NEVER trusted!).
        sb_dir = td_p / "sb_test"
        sb_dir.mkdir()
        sb_spec = sb_dir / "spec.wky"
        sb_spec.write_text("""\
@boundary
@proof_shard(lean)
@noalloc
@ensures(ret == a)
pub fn id_fn(u64 a) -> u64 { return a; }
""")
        sb_ch = sb_dir / "Challenge.lean"
        r_ch = run([STILL, "--emit-lean-challenge", str(sb_ch), "--only-lean-shards", str(sb_spec)],
                   env=env, check=True)
        ch_digest = r_ch.stdout.strip().split()[-1]
        sb_sol = sb_dir / "PrebuiltSol.lean"
        sb_sol.write_text(f"""\
-- ChallengeSHA256: {ch_digest}
import Challenge
def id_impl (a : BitVec 64) : BitVec 64 := a
theorem id_ok : Whisky.Challenge.id_fn_spec_ok id_impl := by
  intro a _
  rfl
""")
        sb_lp = f"{sb_dir}:{sys_lp}"
        sb_env = env.copy()
        sb_env["LEAN_PATH"] = sb_lp
        # Pre-build VALID Challenge.olean + PrebuiltSol.olean
        run([lean_bin, f"--root={sb_dir}", str(sb_ch), "-o", str(sb_dir / "Challenge.olean")],
            env=sb_env, check=True)
        run([lean_bin, f"--root={sb_dir}", str(sb_sol), "-o", str(sb_dir / "PrebuiltSol.olean")],
            env=sb_env, check=True)
        # Now swap PrebuiltSol.lean with a BROKEN proof while leaving the valid PrebuiltSol.olean on disk!
        sb_sol.write_text(f"""\
-- ChallengeSHA256: {ch_digest}
import Challenge
def id_impl (_ : BitVec 64) : BitVec 64 := 0#64
theorem id_ok : Whisky.Challenge.id_fn_spec_ok id_impl := by
  intro a _
  rfl
""")
        r_sb = run([
            STILL, "--qed-leaf",
            "--qed-challenge", str(sb_ch),
            "--qed-candidate", str(sb_sol),
            "--qed-candidate-module", "PrebuiltSol",
            "--qed-search-path", sb_lp,
            "--qed-env-audit", AUDIT_SCRIPT,
            "--qed-tier", "L1",
        ], env=sb_env)
        assert r_sb.returncode != 0 and "fresh sandbox Lean compile FAILED" in r_sb.stderr, (r_sb.stdout, r_sb.stderr)

    print("  [ok] Lean 4.37 WkyVcc + unmodified ARM64/x86-64/@asm_verified functional proofs + .o-cert binding + QED_LEAF fresh sandbox + suffix blocks")


def test_strict_proved_subset_enforcement():
    """Verify `--vcc-only-certified` / `--strict-cert` hard-reject ANY `@certified_binary`
    function using a wky_mir construct outside `compileFunc*_correct` (no silent unproved lowering)."""
    env = tool_env()
    unproved_cases = [
        ("loop", "@certified_binary\n@noalloc\npub fn f(u64 n) -> u64 { u64 i = 0; while (i < n) { i = i + 1; } return i; }\n", "multi-block"),
        ("mut_ptr", "@certified_binary\n@noalloc\npub fn f(mut u64 a) -> u64 { a = a ^ 1; return a; }\n", "mut/out"),
        ("call", "@noalloc\nfn h(u64 x) -> u64 { return x ^ 1; }\n@certified_binary\n@noalloc\npub fn f(u64 a) -> u64 { return h(a); }\n", "direct function call"),
        ("cast", "@certified_binary\n@noalloc\npub fn f(u32 a) -> u64 { return (u64)a; }\n", "MIR_OP_CAST"),
        ("div", "@certified_binary\n@noalloc\npub fn f(u64 a, u64 b) -> u64 { return a / b; }\n", "division/modulo"),
        ("unproved_checked", "@certified_binary\n@noalloc\npub fn f(u64 a, u64 b) -> u64 { return a + b; }\n", "unproved checked arithmetic"),
    ]
    with tempfile.TemporaryDirectory(prefix="wky_p55_subset_") as td:
        td_p = Path(td)
        for name, code, expect in unproved_cases:
            p = td_p / f"{name}.wky"
            p.write_text(code)
            r = run([STILL, "--vcc-only-certified", "--vcc-obj", str(td_p / f"{name}.o"), str(p)], env=env)
            assert r.returncode != 0 and "outside Lean-proved subset" in r.stderr and expect in r.stderr, (
                name, r.stdout, r.stderr
            )
    print("  [ok] --vcc-only-certified hard-rejects all 6 unproved @certified_binary constructs (loop/mut/call/cast/div/checked)")


def main():
    print("Running Phase 5 wky-vcc verified backend suite...")
    test_zero_llvm_purity()
    test_native_execution_and_diff_fuzz()
    test_multitarget_and_asm_gate()
    test_asm_verified_positive_and_negative()
    test_certified_binary_anti_gaming()
    test_strict_proved_subset_enforcement()
    test_lean_vcc_and_certificates()
    print("Phase 5 wky-vcc suite PASSED (all 7 test groups).")


if __name__ == "__main__":
    main()
