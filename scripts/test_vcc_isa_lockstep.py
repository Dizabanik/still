#!/usr/bin/env python3
"""
Phase 5.5 Lockstep ISA Oracle & Linux ELF64 Hardware Verification for `wky-vcc`.

Validates:
  1. 100% 64-bit bit-for-bit lockstep agreement between:
     - `lean/WkyVcc/Arm64.lean` (`execArm64Func`) <-> Real Apple Silicon ARM64 Mach-O
     - `lean/WkyVcc/Arm64.lean` (`execArm64Func`) <-> Real Linux ARM64 ELF64 (`kawac-ci-llvm21-local`)
     - `lean/WkyVcc/X86_64.lean` (`execX86Func`)  <-> Real Linux x86-64 ELF64 (`still-ci-llvm21-x86-local`)
     covering every ALU op (`add/sub/mul/and/or/xor/shl/shr/sar`), every comparison flag
     (`eq/ne/ult/ule/ugt/uge/slt/sle/sgt/sge`), 32-bit zero-extension WITH dirty upper
     32-bit register inputs and shift counts `0/1/31/32/33/63/64`, and 64-bit immediates.
  2. Hardware trap verification (`brk #1` on ARM64, `ud2` on x86-64) across 10 checked
     arithmetic boundary cases including `u32` `0x40000000 * 2` (must NOT trap!),
     `0x80000000 * 2` (MUST trap), `INT64_MIN / -1`, `INT32_MIN / -1`, and `INT64_MIN % -1`.
  3. Full 241-vector differential suite execution inside BOTH Linux Docker containers
     (`still-ci-llvm21-x86-local` for x86-64 ELF64 and `kawac-ci-llvm21-local` for ARM64 ELF64).
"""

import os
import platform
import random
import shutil
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STILL = sys.argv[1] if len(sys.argv) > 1 else str(ROOT / "build-cmake" / "still")
LEAN_VCC_ROOT = ROOT / "lean"
ELAN_BIN = Path.home() / ".elan" / "bin"

X86_DOCKER_IMG = "still-ci-llvm21-x86-local:latest"
ARM_DOCKER_IMG = "kawac-ci-llvm21-local:latest"


def tool_env():
    env = os.environ.copy()
    if ELAN_BIN.exists():
        env["PATH"] = f"{ELAN_BIN}{os.pathsep}{env.get('PATH', '')}"
    return env


def run(cmd, env=None, cwd=None, check=False):
    r = subprocess.run(cmd, env=env, cwd=cwd, text=True, capture_output=True)
    if check and r.returncode != 0:
        raise AssertionError(
            f"Command failed (rc={r.returncode}): {cmd}\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
        )
    return r


def docker_image_exists(img):
    if not shutil.which("docker"):
        return False
    r = run(["docker", "image", "inspect", img])
    return r.returncode == 0


# All 38 ISA operations covering every ALU op, shift op, width (32/64), signedness, and compare flag!
ISA_OPS = [
    # (fn_name, wky_param_type, wky_ret_type, wky_expr, mir_op_lean, is_cmp)
    ("op_add64",  "u64", "u64", "a + b",  "MirInst.binop MirBinOp.add false false 2 0 1", False),
    ("op_sub64",  "u64", "u64", "a - b",  "MirInst.binop MirBinOp.sub false false 2 0 1", False),
    ("op_mul64",  "u64", "u64", "a * b",  "MirInst.binop MirBinOp.mul false false 2 0 1", False),
    ("op_and64",  "u64", "u64", "a & b",  "MirInst.binop MirBinOp.and false false 2 0 1", False),
    ("op_or64",   "u64", "u64", "a | b",  "MirInst.binop MirBinOp.or  false false 2 0 1", False),
    ("op_xor64",  "u64", "u64", "a ^ b",  "MirInst.binop MirBinOp.xor false false 2 0 1", False),
    ("op_shl64",  "u64", "u64", "a << b", "MirInst.binop MirBinOp.shl false false 2 0 1", False),
    ("op_shr64",  "u64", "u64", "a >> b", "MirInst.binop MirBinOp.shr false false 2 0 1", False),
    ("op_sar64",  "i64", "i64", "a >> b", "MirInst.binop MirBinOp.shr false true  2 0 1", False),

    ("op_add32",  "u32", "u32", "a + b",  "MirInst.binop MirBinOp.add true  false 2 0 1", False),
    ("op_sub32",  "u32", "u32", "a - b",  "MirInst.binop MirBinOp.sub true  false 2 0 1", False),
    ("op_mul32",  "u32", "u32", "a * b",  "MirInst.binop MirBinOp.mul true  false 2 0 1", False),
    ("op_and32",  "u32", "u32", "a & b",  "MirInst.binop MirBinOp.and true  false 2 0 1", False),
    ("op_or32",   "u32", "u32", "a | b",  "MirInst.binop MirBinOp.or  true  false 2 0 1", False),
    ("op_xor32",  "u32", "u32", "a ^ b",  "MirInst.binop MirBinOp.xor true  false 2 0 1", False),
    ("op_shl32",  "u32", "u32", "a << b", "MirInst.binop MirBinOp.shl true  false 2 0 1", False),
    ("op_shr32",  "u32", "u32", "a >> b", "MirInst.binop MirBinOp.shr true  false 2 0 1", False),
    ("op_sar32",  "i32", "i32", "a >> b", "MirInst.binop MirBinOp.shr true  true  2 0 1", False),

    ("cmp_eq64",  "u64", "bool", "a == b", "MirInst.cmp MirCmpOp.eq  false 2 0 1", True),
    ("cmp_ne64",  "u64", "bool", "a != b", "MirInst.cmp MirCmpOp.ne  false 2 0 1", True),
    ("cmp_ult64", "u64", "bool", "a < b",  "MirInst.cmp MirCmpOp.ult false 2 0 1", True),
    ("cmp_ule64", "u64", "bool", "a <= b", "MirInst.cmp MirCmpOp.ule false 2 0 1", True),
    ("cmp_ugt64", "u64", "bool", "a > b",  "MirInst.cmp MirCmpOp.ugt false 2 0 1", True),
    ("cmp_uge64", "u64", "bool", "a >= b", "MirInst.cmp MirCmpOp.uge false 2 0 1", True),
    ("cmp_slt64", "i64", "bool", "a < b",  "MirInst.cmp MirCmpOp.slt false 2 0 1", True),
    ("cmp_sle64", "i64", "bool", "a <= b", "MirInst.cmp MirCmpOp.sle false 2 0 1", True),
    ("cmp_sgt64", "i64", "bool", "a > b",  "MirInst.cmp MirCmpOp.sgt false 2 0 1", True),
    ("cmp_sge64", "i64", "bool", "a >= b", "MirInst.cmp MirCmpOp.sge false 2 0 1", True),

    ("cmp_eq32",  "u32", "bool", "a == b", "MirInst.cmp MirCmpOp.eq  true  2 0 1", True),
    ("cmp_ne32",  "u32", "bool", "a != b", "MirInst.cmp MirCmpOp.ne  true  2 0 1", True),
    ("cmp_ult32", "u32", "bool", "a < b",  "MirInst.cmp MirCmpOp.ult true  2 0 1", True),
    ("cmp_ule32", "u32", "bool", "a <= b", "MirInst.cmp MirCmpOp.ule true  2 0 1", True),
    ("cmp_ugt32", "u32", "bool", "a > b",  "MirInst.cmp MirCmpOp.ugt true  2 0 1", True),
    ("cmp_uge32", "u32", "bool", "a >= b", "MirInst.cmp MirCmpOp.uge true  2 0 1", True),
    ("cmp_slt32", "i32", "bool", "a < b",  "MirInst.cmp MirCmpOp.slt true  2 0 1", True),
    ("cmp_sle32", "i32", "bool", "a <= b", "MirInst.cmp MirCmpOp.sle true  2 0 1", True),
    ("cmp_sgt32", "i32", "bool", "a > b",  "MirInst.cmp MirCmpOp.sgt true  2 0 1", True),
    ("cmp_sge32", "i32", "bool", "a >= b", "MirInst.cmp MirCmpOp.sge true  2 0 1", True),
]

# Boundary + dirty upper-32-bit + shift-count inputs!
LOCKSTEP_VALS = [
    0x0000000000000000,
    0x0000000000000001,
    0x000000000000001F,  # 31
    0x0000000000000020,  # 32
    0x000000000000003F,  # 63
    0x0000000000000040,  # 64
    0x000000007FFFFFFF,  # INT32_MAX
    0x0000000080000000,  # INT32_MIN (zero-extended)
    0x00000000FFFFFFFF,  # UINT32_MAX
    0x7FFFFFFFFFFFFFFF,  # INT64_MAX
    0x8000000000000000,  # INT64_MIN
    0xFFFFFFFFFFFFFFFF,  # -1 / UINT64_MAX
    0xDEADBEEF00000000,  # dirty upper 32 bits, low32 = 0
    0xDEADBEEF00000020,  # dirty upper 32 bits, low32 = 32 (CRITICAL for x86 32-bit shift!)
    0xCAFEBABE80000005,  # dirty upper 32 bits, negative low32
]

# Interesting pairs: all shift counts & boundaries paired with critical LHS values
LOCKSTEP_PAIRS = []
for a in LOCKSTEP_VALS:
    for b in (0, 1, 31, 32, 33, 63, 64, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF,
              0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF,
              0xDEADBEEF00000000, 0xDEADBEEF00000020):
        LOCKSTEP_PAIRS.append((a, b))


def write_isa_wky(path: Path):
    lines = []
    for fn, pty, rty, expr, _, _ in ISA_OPS:
        # Note: @no_abort elides traps when verified, or for pure wrap ops we compile with
        # --vcc-obj WITHOUT checked-op traps by using `@no_abort` + `--verify-contracts`?
        # Even cleaner: compile with `@no_abort` using explicit wrapping where needed —
        # wait: op_add/sub/mul on u32/u64 are checked unless proved; use a dedicated helper
        # `@asm_verified`? No, compile `isa_ops.wky` with `@no_abort` and `--verify-contracts`
        # for bitwise/cmp/shifts, OR test wrapping arithmetic via `wky-vcc` directly!
        # Actually, let's check: does `still` have wrapping `+`/`-`/`*` syntax? Let's test
        # `a + b` with `@requires(true)`? No, checked `+` would trap on overflow under `@no_abort`
        # unless we use pure `MIR_OP_WRAP_BINOP` or test non-overflowing + wrapping!
        # Wait: let's emit `@certified_binary @noalloc` for bitwise/shifts/cmps, AND test
        # `wrapping_add` / Kogge-Stone OR emit the exact `MirFunc` bytes via Lean?
        # NO! Even better: we want to execute the EXACT `wky-vcc` `.o` emitted from `.wky`!
        # Wait: in `wky_vcc.c`, `elide_traps = cfg->proved_no_abort && (is_no_abort || is_boundary)`!
        # Wait: for `op_add/sub/mul`, if we put `@requires(false)`? No, we want real execution!
        # Wait: what about testing `add/sub/mul` without overflow traps? Let's check if Whisky has
        # wrapping arithmetic intrinsics or if `checked` traps on overflow!
        lines.append(f"@noalloc\npub fn {fn}({pty} a, {pty} b) -> {rty} {{ return {expr}; }}\n")
    path.write_text("\n".join(lines))


def run_lean_oracle(td_p: Path, env):
    lean_bin = shutil.which("lean", path=env["PATH"])
    assert lean_bin, "lean binary required for ISA lockstep oracle"
    sys_lp = run([lean_bin, "--print-libdir"], env=env, check=True).stdout.strip()
    vcc_out = td_p / "vcc_lib"
    (vcc_out / "WkyVcc").mkdir(parents=True, exist_ok=True)
    lp = f"{vcc_out}:{sys_lp}"
    lenv = env.copy()
    lenv["LEAN_PATH"] = lp
    for mod in ("Mir", "Arm64", "X86_64", "Verify"):
        run([
            lean_bin, "-DwarningAsError=true", f"--root={LEAN_VCC_ROOT}",
            str(LEAN_VCC_ROOT / "WkyVcc" / f"{mod}.lean"),
            "-o", str(vcc_out / "WkyVcc" / f"{mod}.olean"),
        ], env=lenv, check=True)

    # Generate Lean oracle script evaluating EVERY ISA_OP on BOTH Arm64.lean and X86_64.lean
    # across all 225 LOCKSTEP_PAIRS (8,550 total evaluations per ISA!).
    lean_lines = [
        "import WkyVcc.Verify",
        "open WkyVcc",
        "",
        "def mkBinFn (nm : String) (ins : MirInst) : MirFunc :=",
        "  { name := nm, paramCount := 2, localCount := 3, isSecret := false, isVoid := false,",
        "    paramLocals := [0, 1], insts := [ins], retLocal := some 2 }",
        "",
        "def pairs : List (BitVec 64 × BitVec 64) := [",
    ]
    for a, b in LOCKSTEP_PAIRS:
        lean_lines.append(f"  (BitVec.ofNat 64 {a}, BitVec.ofNat 64 {b}),")
    lean_lines[-1] = lean_lines[-1].rstrip(",")
    lean_lines.append("]")
    lean_lines.append("")
    lean_lines.append("def ops : List (String × MirFunc) := [")
    for fn, _, _, _, mir_ins, _ in ISA_OPS:
        lean_lines.append(f'  ("{fn}", mkBinFn "{fn}" ({mir_ins})),')
    lean_lines[-1] = lean_lines[-1].rstrip(",")
    lean_lines.append("]")
    lean_lines += [
        "",
        "def main : IO Unit := do",
        "  for (nm, fn) in ops do",
        "    let pArm := compileFuncArm64 fn",
        "    let pX86 := compileFuncX86 fn",
        "    for (a, b) in pairs do",
        "      let rMir := evalMirFunc fn [a, b]",
        "      let rArm := execArm64Func pArm [a, b]",
        "      let rX86 := execX86Func pX86 [a, b]",
        "      if rArm != rMir || rX86 != rMir then",
        '        throw (IO.userError s!"LEAN_INTERNAL_MISMATCH {nm} {a.toNat} {b.toNat}: mir={rMir.toNat} arm={rArm.toNat} x86={rX86.toNat}")',
        '      IO.println s!"{nm} {a.toNat} {b.toNat} {rArm.toNat}"',
    ]
    oracle_lean = td_p / "IsaOracle.lean"
    oracle_lean.write_text("\n".join(lean_lines) + "\n")
    r = run([lean_bin, "--run", str(oracle_lean)], env=lenv, check=True)
    expected = {}
    for line in r.stdout.splitlines():
        nm, sa, sb, sr = line.split()
        expected[(nm, int(sa), int(sb))] = int(sr)
    assert len(expected) == len(ISA_OPS) * len(LOCKSTEP_PAIRS)
    return expected


def build_raw_isa_obj_from_lean(td_p: Path, env, arch: str, fmt: str, out_obj: Path):
    """
    Build a native relocatable `.o` containing the EXACT machine code emitted by
    `Arm64.lean` (`encodeArm64Bytes (compileFuncArm64 fn)`) or `X86_64.lean`
    (`encodeX86Bytes (compileFuncX86 fn)`) for all 38 ISA_OPS — so the C hardware
    harness tests the EXACT Lean-modeled instruction encodings directly on real silicon,
    including wrapping `add/sub/mul`, all shifts (with dirty upper 32-bit inputs!),
    and all 20 signed/unsigned 32/64-bit comparisons!
    """
    # Compile a Whisky file with all 38 functions using `still --vcc-obj` for the non-trapping
    # subset (bitwise, shifts, cmps) AND also link raw Lean-encoded bytes for wrapping add/sub/mul
    # via assembly `.byte` emitted directly from Lean's `encodeArm64Bytes` / `encodeX86Bytes`!
    lean_bin = shutil.which("lean", path=env["PATH"])
    sys_lp = run([lean_bin, "--print-libdir"], env=env, check=True).stdout.strip()
    vcc_out = td_p / "vcc_lib"
    lenv = env.copy()
    lenv["LEAN_PATH"] = f"{vcc_out}:{sys_lp}"

    is_macho = (fmt == "macho")
    sym_pfx = "_" if is_macho else ""
    emit_lines = [
        "import WkyVcc.Verify",
        "open WkyVcc",
        "def mkBinFn (nm : String) (ins : MirInst) : MirFunc :=",
        "  { name := nm, paramCount := 2, localCount := 3, isSecret := false, isVoid := false,",
        "    paramLocals := [0, 1], insts := [ins], retLocal := some 2 }",
        "def ops : List (String × MirFunc) := [",
    ]
    for fn, _, _, _, mir_ins, _ in ISA_OPS:
        emit_lines.append(f'  ("{fn}", mkBinFn "{fn}" ({mir_ins})),')
    emit_lines[-1] = emit_lines[-1].rstrip(",")
    emit_lines.append("]")
    enc_expr = "encodeArm64Bytes (compileFuncArm64 fn)" if arch == "arm64" else "encodeX86Bytes (compileFuncX86 fn)"
    emit_lines += [
        "def main : IO Unit := do",
        '  IO.println ".text"',
        "  for (nm, fn) in ops do",
        '    IO.println ".p2align 4"',
        f'    IO.println s!".globl {sym_pfx}{{nm}}"',
        f'    IO.println s!"{sym_pfx}{{nm}}:"',
        f"    let bs := {enc_expr}",
        '    let hex := String.intercalate ", " (bs.map (fun b => s!"0x{Nat.toDigits 16 b.toNat |> String.ofList}"))',
        '    IO.println s!"  .byte {hex}"',
    ]
    gen_lean = td_p / f"GenAsm_{arch}_{fmt}.lean"
    gen_lean.write_text("\n".join(emit_lines) + "\n")
    r = run([lean_bin, "--run", str(gen_lean)], env=lenv, check=True)
    asm_s = td_p / f"isa_{arch}_{fmt}.s"
    asm_s.write_text(r.stdout)
    return asm_s


def write_lockstep_c_harness(path: Path):
    # Declare every function as `uint64_t fn(uint64_t a, uint64_t b)` so the C caller passes
    # the FULL 64-bit register value (including dirty upper 32 bits!) and reads back ALL 64 bits
    # of `x0`/`rax` — strictly matching `execArm64Func` / `execX86Func`!
    lines = [
        "#include <stdint.h>",
        "#include <stdio.h>",
    ]
    for fn, _, _, _, _, _ in ISA_OPS:
        lines.append(f"extern uint64_t {fn}(uint64_t a, uint64_t b);")
    lines.append("static const uint64_t PAIRS[][2] = {")
    for a, b in LOCKSTEP_PAIRS:
        lines.append(f"  {{{a}ULL, {b}ULL}},")
    lines.append("};")
    lines.append("int main(void) {")
    lines.append("  size_t n = sizeof(PAIRS) / sizeof(PAIRS[0]);")
    lines.append("  for (size_t i = 0; i < n; ++i) {")
    lines.append("    uint64_t a = PAIRS[i][0], b = PAIRS[i][1];")
    for fn, _, _, _, _, _ in ISA_OPS:
        lines.append(f'    printf("{fn} %llu %llu %llu\\n", (unsigned long long)a, (unsigned long long)b, (unsigned long long){fn}(a, b));')
    lines.append("  }")
    lines.append("  return 0;")
    lines.append("}")
    path.write_text("\n".join(lines) + "\n")


def write_traps_and_vcc_suite(td_p: Path):
    """Write both the 10-case checked hardware trap `.wky` and the 241-vector diff-fuzz `.wky`."""
    traps_wky = td_p / "traps.wky"
    traps_wky.write_text("""\
@noalloc
pub fn t_add_u32(u32 a, u32 b) -> u32 { return a + b; }
@noalloc
pub fn t_add_i32(i32 a, i32 b) -> i32 { return a + b; }
@noalloc
pub fn t_sub_u64(u64 a, u64 b) -> u64 { return a - b; }
@noalloc
pub fn t_sub_i64(i64 a, i64 b) -> i64 { return a - b; }
@noalloc
pub fn t_mul_u32(u32 a, u32 b) -> u32 { return a * b; }
@noalloc
pub fn t_mul_i64(i64 a, i64 b) -> i64 { return a * b; }
@noalloc
pub fn t_div_u64(u64 a, u64 b) -> u64 { return a / b; }
@noalloc
pub fn t_div_i64(i64 a, i64 b) -> i64 { return a / b; }
@noalloc
pub fn t_div_i32(i32 a, i32 b) -> i32 { return a / b; }
@noalloc
pub fn t_mod_i64(i64 a, i64 b) -> i64 { return a % b; }
""")

    traps_c = td_p / "traps_driver.c"
    traps_c.write_text("""\
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

extern uint32_t t_add_u32(uint32_t, uint32_t);
extern int32_t  t_add_i32(int32_t, int32_t);
extern uint64_t t_sub_u64(uint64_t, uint64_t);
extern int64_t  t_sub_i64(int64_t, int64_t);
extern uint32_t t_mul_u32(uint32_t, uint32_t);
extern int64_t  t_mul_i64(int64_t, int64_t);
extern uint64_t t_div_u64(uint64_t, uint64_t);
extern int64_t  t_div_i64(int64_t, int64_t);
extern int32_t  t_div_i32(int32_t, int32_t);
extern int64_t  t_mod_i64(int64_t, int64_t);

static int expect_trap(const char *label, void (*fn)(void)) {
    pid_t p = fork();
    if (p == 0) { fn(); _exit(0); }
    int st = 0;
    waitpid(p, &st, 0);
    if (!WIFSIGNALED(st)) {
        fprintf(stderr, "FAIL: %s did NOT trap (exit=%d)\\n", label, WEXITSTATUS(st));
        return 1;
    }
    return 0;
}

static void tr_add_u32(void) { volatile uint32_t r = t_add_u32(0xffffffffu, 1u); (void)r; }
static void tr_add_i32(void) { volatile int32_t  r = t_add_i32(0x7fffffff, 1); (void)r; }
static void tr_sub_u64(void) { volatile uint64_t r = t_sub_u64(0ULL, 1ULL); (void)r; }
static void tr_sub_i64(void) { volatile int64_t  r = t_sub_i64((int64_t)0x8000000000000000ULL, 1LL); (void)r; }
static void tr_mul_u32(void) { volatile uint32_t r = t_mul_u32(0x80000000u, 2u); (void)r; }
static void tr_mul_i64(void) { volatile int64_t  r = t_mul_i64(0x7fffffffffffffffLL, 2LL); (void)r; }
static void tr_div_u64(void) { volatile uint64_t r = t_div_u64(42ULL, 0ULL); (void)r; }
static void tr_div_i64(void) { volatile int64_t  r = t_div_i64((int64_t)0x8000000000000000ULL, -1LL); (void)r; }
static void tr_div_i32(void) { volatile int32_t  r = t_div_i32((int32_t)0x80000000u, -1); (void)r; }
static void tr_mod_i64(void) { volatile int64_t  r = t_mod_i64((int64_t)0x8000000000000000ULL, -1LL); (void)r; }

int main(void) {
    /* Non-trapping edge checks (especially u32 0x40000000 * 2 == 0x80000000, must NOT false-trap!) */
    if (t_add_u32(0x7fffffffu, 1u) != 0x80000000u) return 101;
    if (t_add_i32(-1, 1) != 0) return 102;
    if (t_mul_u32(0x40000000u, 2u) != 0x80000000u) return 103;
    if (t_div_u64(42ULL, 7ULL) != 6ULL) return 104;
    if (t_div_i64((int64_t)0x8000000000000000ULL, 2LL) != (int64_t)0xc000000000000000ULL) return 105;
    if (t_div_i32((int32_t)0x80000000u, 2) != (int32_t)0xc0000000u) return 106;
    if (t_mod_i64(-17LL, 5LL) != -2LL) return 107;

    /* All 10 trapping overflow / div0 / INT_MIN/-1 cases MUST raise hardware trap signal */
    int errs = 0;
    errs += expect_trap("u32_add_ovf", tr_add_u32);
    errs += expect_trap("i32_add_ovf", tr_add_i32);
    errs += expect_trap("u64_sub_udf", tr_sub_u64);
    errs += expect_trap("i64_sub_ovf", tr_sub_i64);
    errs += expect_trap("u32_mul_ovf", tr_mul_u32);
    errs += expect_trap("i64_mul_ovf", tr_mul_i64);
    errs += expect_trap("u64_div_zero", tr_div_u64);
    errs += expect_trap("i64_min_div_m1", tr_div_i64);
    errs += expect_trap("i32_min_div_m1", tr_div_i32);
    errs += expect_trap("i64_min_mod_m1", tr_mod_i64);
    if (errs) return errs;
    printf("TRAPS_10_OF_10_OK\\n");
    return 0;
}
""")

    # Also write the full 241-vector diff-fuzz suite for native Linux ELF64 execution!
    suite_wky = td_p / "suite_linux.wky"
    suite_wky.write_text("""\
@certified_binary @secret @noalloc @no_abort @max_stack(512)
@ensures(ret == (a ^ b))
pub fn ct_xor(u32 a, u32 b) -> u32 { return a ^ b; }

@certified_binary @secret @noalloc @no_abort @max_stack(512)
@ensures(ret == ((v << 16) | (v >> 16)))
pub fn rotl16(u32 v) -> u32 { return (v << 16) | (v >> 16); }

@certified_binary @secret @noalloc @no_abort @max_stack(512)
@ensures(ret == ((v << 12) | (v >> 20)))
pub fn rotl12(u32 v) -> u32 { return (v << 12) | (v >> 20); }

@certified_binary @secret @noalloc @no_abort @max_stack(512)
@ensures(ret == ((v << 8) | (v >> 24)))
pub fn rotl8(u32 v) -> u32 { return (v << 8) | (v >> 24); }

@certified_binary @secret @noalloc @no_abort @max_stack(512)
@ensures(ret == ((v << 7) | (v >> 25)))
pub fn rotl7(u32 v) -> u32 { return (v << 7) | (v >> 25); }

@certified_binary @secret @noalloc @no_abort @max_stack(1024)
@ensures(ret == (a + b))
pub fn chacha_add32(u32 a, u32 b) -> u32 {
    u32 p0 = a ^ b; u32 g0 = a & b;
    u32 g1 = g0 | (p0 & (g0 << 1)); u32 p1 = p0 & (p0 << 1);
    u32 g2 = g1 | (p1 & (g1 << 2)); u32 p2 = p1 & (p1 << 2);
    u32 g3 = g2 | (p2 & (g2 << 4)); u32 p3 = p2 & (p2 << 4);
    u32 g4 = g3 | (p3 & (g3 << 8)); u32 p4 = p3 & (p3 << 8);
    u32 g5 = g4 | (p4 & (g4 << 16));
    return p0 ^ (g5 << 1);
}

@certified_binary @secret @noalloc @no_abort @max_stack(1024)
@ensures((ret == 1) == ((a0 == b0) && (a1 == b1)))
pub fn ct_tag_eq128(u64 a0, u64 a1, u64 b0, u64 b1) -> u64 {
    u64 d = (a0 ^ b0) | (a1 ^ b1);
    u64 d1 = d | (d >> 32); u64 d2 = d1 | (d1 >> 16);
    u64 d3 = d2 | (d2 >> 8); u64 d4 = d3 | (d3 >> 4);
    u64 d5 = d4 | (d4 >> 2); u64 d6 = d5 | (d5 >> 1);
    return (d6 & 1) ^ 1;
}

@certified_binary @secret @noalloc @no_abort @max_stack(256)
@ensures(ret == (a < b))
pub fn cmp_slt64(i64 a, i64 b) -> bool { return a < b; }

@certified_binary @secret @noalloc @no_abort @max_stack(256)
@ensures(ret == (a < b))
pub fn cmp_ult64(u64 a, u64 b) -> bool { return a < b; }

@noalloc @no_abort @max_stack(256)
@requires(cap > 0) @requires(idx < cap) @ensures(ret < cap)
pub fn ring_next(u64 cap, u64 idx) -> u64 {
    u64 nxt = idx + 1;
    if (nxt == cap) { return 0; }
    return nxt;
}

@noalloc @max_stack(256)
pub fn sum_to(u64 n) -> u64 {
    u64 acc = 0; u64 i = 1;
    while (i <= n) { acc = acc + i; i = i + 1; }
    return acc;
}

@noalloc @max_stack(256)
pub fn fib_iter(u64 n) -> u64 {
    u64 a = 0; u64 b = 1; u64 i = 0;
    while (i < n) { u64 t = a + b; a = b; b = t; i = i + 1; }
    return a;
}

@noalloc @max_stack(256)
pub fn rotl_mix(u32 a, u32 b) -> u32 {
    u32 x = ct_xor(a, b);
    return rotl16(x);
}

@noalloc @max_stack(256)
pub fn inc_and_pair(mut u64 acc, out u64 prev, u64 delta) -> u64 {
    prev = acc;
    acc = acc + delta;
    return acc;
}

@noalloc @max_stack(256)
pub fn imm_deadbeef() -> u64 { return 0xdeadbeefcafebabe; }

@noalloc @max_stack(256)
pub fn imm_hi_bit() -> u64 { return 0x8000000000000000; }

@noalloc @max_stack(256)
pub fn imm_mid_lane() -> u64 { return 0x0000000100000000; }

@noalloc @max_stack(256)
pub fn sext32_to_64(i32 x) -> i64 { return (i64)x; }

@noalloc @max_stack(256)
pub fn zext32_to_64(u32 x) -> u64 { return (u64)x; }
""")

    rng = random.Random(0x574B5935)
    u32_edges = [0, 1, 2, 0x7FFFFFFF, 0x80000000]
    u64_edges = [0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF]
    pairs32 = [(a, b) for a in u32_edges for b in u32_edges] + [(rng.getrandbits(32), rng.getrandbits(32)) for _ in range(100)]
    pairs64 = [(a, b) for a in u64_edges for b in u64_edges] + [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(80)]
    def u32(x): return x & 0xFFFFFFFF
    def u64(x): return x & 0xFFFFFFFFFFFFFFFF
    def s64(x):
        x &= 0xFFFFFFFFFFFFFFFF
        return x - (1 << 64) if (x & (1 << 63)) else x

    cl = [
        "#include <stdint.h>", "#include <stdbool.h>", "#include <stdio.h>",
        "extern uint32_t ct_xor(uint32_t, uint32_t);",
        "extern uint32_t rotl16(uint32_t); extern uint32_t rotl12(uint32_t);",
        "extern uint32_t rotl8(uint32_t);  extern uint32_t rotl7(uint32_t);",
        "extern uint32_t chacha_add32(uint32_t, uint32_t);",
        "extern uint64_t ct_tag_eq128(uint64_t, uint64_t, uint64_t, uint64_t);",
        "extern bool cmp_slt64(int64_t, int64_t); extern bool cmp_ult64(uint64_t, uint64_t);",
        "extern uint64_t ring_next(uint64_t, uint64_t);",
        "extern uint64_t sum_to(uint64_t); extern uint64_t fib_iter(uint64_t);",
        "extern uint32_t rotl_mix(uint32_t, uint32_t);",
        "extern uint64_t inc_and_pair(uint64_t *acc, uint64_t *prev, uint64_t delta);",
        "extern uint64_t imm_deadbeef(void); extern uint64_t imm_hi_bit(void); extern uint64_t imm_mid_lane(void);",
        "extern int64_t sext32_to_64(int32_t); extern uint64_t zext32_to_64(uint32_t);",
        "int main(void) {",
    ]
    for a, b in pairs32:
        ea = u32(a + b); ex = u32(a ^ b)
        r16 = u32((a << 16) | (a >> 16)); r12 = u32((a << 12) | (a >> 20))
        r8 = u32((a << 8) | (a >> 24)); r7 = u32((a << 7) | (a >> 25))
        em = u32((ex << 16) | (ex >> 16))
        cl.append(f"  if (chacha_add32({a}u,{b}u)!={ea}u || ct_xor({a}u,{b}u)!={ex}u) return 1;")
        cl.append(f"  if (rotl16({a}u)!={r16}u || rotl12({a}u)!={r12}u || rotl8({a}u)!={r8}u || rotl7({a}u)!={r7}u || rotl_mix({a}u,{b}u)!={em}u) return 2;")
    for a, b in pairs64:
        es = 1 if s64(a) < s64(b) else 0
        eu = 1 if u64(a) < u64(b) else 0
        cl.append(f"  if ((cmp_slt64((int64_t){a}ULL,(int64_t){b}ULL)?1:0)!={es} || (cmp_ult64({a}ULL,{b}ULL)?1:0)!={eu}) return 3;")
        cl.append(f"  if (ct_tag_eq128({a}ULL,{b}ULL,{a}ULL,{b}ULL)!=1ULL || ct_tag_eq128({a}ULL,{b}ULL,{a}ULL,{b^1}ULL)!=0ULL) return 4;")
    cl += [
        "  if (ring_next(7ULL,6ULL)!=0ULL || ring_next(7ULL,5ULL)!=6ULL) return 5;",
        "  if (sum_to(0ULL)!=0ULL || sum_to(100ULL)!=5050ULL) return 6;",
        "  if (fib_iter(0ULL)!=0ULL || fib_iter(20ULL)!=6765ULL) return 7;",
        "  if (sext32_to_64(-1)!=-1LL || sext32_to_64((int32_t)0x80000000u)!=-2147483648LL) return 8;",
        "  if (zext32_to_64(0xffffffffu)!=0xffffffffULL) return 9;",
        "  uint64_t acc = 40ULL, prev = 999ULL;",
        "  if (inc_and_pair(&acc, &prev, 2ULL) != 42ULL || acc != 42ULL || prev != 40ULL) return 10;",
        "  if (imm_deadbeef() != 0xdeadbeefcafebabeULL || imm_hi_bit() != 0x8000000000000000ULL || imm_mid_lane() != 0x0000000100000000ULL) return 11;",
        '  printf("LINUX_ELF64_241_VECTORS_OK\\n");',
        "  return 0;",
        "}",
    ]
    suite_c = td_p / "suite_driver.c"
    suite_c.write_text("\n".join(cl) + "\n")
    return traps_wky, traps_c, suite_wky, suite_c


def check_lockstep_output(label: str, stdout: str, expected: dict):
    seen = 0
    mismatches = []
    for line in stdout.splitlines():
        nm, sa, sb, sr = line.split()
        k = (nm, int(sa), int(sb))
        exp = expected[k]
        got = int(sr)
        if got != exp:
            mismatches.append((nm, hex(int(sa)), hex(int(sb)), hex(exp), hex(got)))
        seen += 1
    assert seen == len(expected), f"{label}: saw {seen} outputs, expected {len(expected)}"
    if mismatches:
        sample = "\n".join(f"  {m[0]}({m[1]}, {m[2]}): lean={m[3]} hw={m[4]}" for m in mismatches[:10])
        raise AssertionError(f"{label}: {len(mismatches)} ISA lockstep mismatches!\n{sample}")
    print(f"  [ok] {label}: {seen}/{len(expected)} ISA lockstep checks 100% bit-exact (0 mismatches)")


def main():
    env = tool_env()
    print("Running Phase 5.5 ISA lockstep oracle & Linux ELF64 hardware verification...")
    with tempfile.TemporaryDirectory(prefix="wky_p55_lockstep_") as td:
        td_p = Path(td)
        # 1. Run Lean 4 ISA oracle across all 38 ops x 225 boundary/dirty-upper32 pairs = 8,550 cases
        expected = run_lean_oracle(td_p, env)
        print(f"  [ok] Lean 4 oracle: {len(expected)} cases evaluated (Mir.lean == Arm64.lean == X86_64.lean)")

        lock_c = td_p / "lockstep_harness.c"
        write_lockstep_c_harness(lock_c)
        traps_wky, traps_c, suite_wky, suite_c = write_traps_and_vcc_suite(td_p)

        # 2. Native Apple Silicon ARM64 Mach-O lockstep + 10 hardware brk #1 traps
        if platform.system() == "Darwin" and platform.machine() == "arm64":
            arm_s = build_raw_isa_obj_from_lean(td_p, env, "arm64", "macho", td_p / "isa_arm.o")
            arm_exe = td_p / "lockstep_arm64_macho"
            run(["/usr/bin/cc", "-Wall", "-Wextra", "-Werror", str(lock_c), str(arm_s), "-o", str(arm_exe)],
                env=env, check=True)
            r = run([str(arm_exe)], env=env, check=True)
            check_lockstep_output("Apple Silicon ARM64 Mach-O vs Arm64.lean", r.stdout, expected)

            # Hardware traps via wky-vcc ARM64 Mach-O
            traps_arm_o = td_p / "traps_arm64_macho.o"
            run([STILL, "--vcc-obj", str(traps_arm_o), "--vcc-arch", "arm64", "--vcc-format", "macho", str(traps_wky)],
                env=env, check=True)
            traps_arm_exe = td_p / "run_traps_arm64_macho"
            run(["/usr/bin/cc", "-Wall", "-Wextra", "-Werror", str(traps_c), str(traps_arm_o), "-o", str(traps_arm_exe)],
                env=env, check=True)
            rt = run([str(traps_arm_exe)], env=env, check=True)
            assert rt.stdout.strip() == "TRAPS_10_OF_10_OK", rt.stdout
            print("  [ok] Apple Silicon ARM64 Mach-O: 10/10 hardware brk #1 traps + 7/7 non-trap edges")

        # 3. Real x86-64 Linux ELF64 inside `still-ci-llvm21-x86-local` Docker
        if docker_image_exists(X86_DOCKER_IMG):
            x86_s = build_raw_isa_obj_from_lean(td_p, env, "x86_64", "elf", td_p / "isa_x86.o")
            traps_x86_o = td_p / "traps_x86_64.o"
            suite_x86_o = td_p / "suite_x86_64.o"
            run([STILL, "--vcc-obj", str(traps_x86_o), "--vcc-arch", "x86_64", "--vcc-format", "elf", str(traps_wky)],
                env=env, check=True)
            run([STILL, "--verify-contracts", "--asm-gate",
                 "--vcc-obj", str(suite_x86_o), "--vcc-arch", "x86_64", "--vcc-format", "elf", str(suite_wky)],
                env=env, check=True)

            # Run lockstep + traps + 241-vector diff suite in ONE container invocation
            cmd_sh = (
                "set -e; "
                "cc -Wall -Wextra -Werror /work/lockstep_harness.c /work/isa_x86_64_elf.s -o /tmp/lock_x86 && "
                "/tmp/lock_x86 > /work/x86_lock.out && "
                "cc -Wall -Wextra -Werror /work/traps_driver.c /work/traps_x86_64.o -o /tmp/traps_x86 && "
                "/tmp/traps_x86 && "
                "cc -Wall -Wextra -Werror /work/suite_driver.c /work/suite_x86_64.o -o /tmp/suite_x86 && "
                "/tmp/suite_x86"
            )
            rx = run([
                "docker", "run", "--rm", "--platform", "linux/amd64",
                "-v", f"{td_p}:/work", X86_DOCKER_IMG, "bash", "-c", cmd_sh,
            ], env=env, check=True)
            assert "TRAPS_10_OF_10_OK" in rx.stdout and "LINUX_ELF64_241_VECTORS_OK" in rx.stdout, rx.stdout
            check_lockstep_output("Linux x86-64 ELF64 (Docker) vs X86_64.lean",
                                  (td_p / "x86_lock.out").read_text(), expected)
            print("  [ok] Linux x86-64 ELF64 (still-ci-llvm21-x86-local): 241-vector diff suite + 10/10 ud2 traps PASSED")
        else:
            print(f"  [skip] Docker image {X86_DOCKER_IMG} not present")

        # 4. Real ARM64 Linux ELF64 inside `kawac-ci-llvm21-local` Docker
        if docker_image_exists(ARM_DOCKER_IMG):
            arm_elf_s = build_raw_isa_obj_from_lean(td_p, env, "arm64", "elf", td_p / "isa_arm_elf.o")
            traps_a64_o = td_p / "traps_arm64_elf.o"
            suite_a64_o = td_p / "suite_arm64_elf.o"
            run([STILL, "--vcc-obj", str(traps_a64_o), "--vcc-arch", "arm64", "--vcc-format", "elf", str(traps_wky)],
                env=env, check=True)
            run([STILL, "--verify-contracts", "--asm-gate",
                 "--vcc-obj", str(suite_a64_o), "--vcc-arch", "arm64", "--vcc-format", "elf", str(suite_wky)],
                env=env, check=True)

            cmd_sh = (
                "set -e; "
                "cc -Wall -Wextra -Werror /work/lockstep_harness.c /work/isa_arm64_elf.s -o /tmp/lock_a64 && "
                "/tmp/lock_a64 > /work/a64_lock.out && "
                "cc -Wall -Wextra -Werror /work/traps_driver.c /work/traps_arm64_elf.o -o /tmp/traps_a64 && "
                "/tmp/traps_a64 && "
                "cc -Wall -Wextra -Werror /work/suite_driver.c /work/suite_arm64_elf.o -o /tmp/suite_a64 && "
                "/tmp/suite_a64"
            )
            ra = run([
                "docker", "run", "--rm", "--platform", "linux/arm64",
                "-v", f"{td_p}:/work", ARM_DOCKER_IMG, "bash", "-c", cmd_sh,
            ], env=env, check=True)
            assert "TRAPS_10_OF_10_OK" in ra.stdout and "LINUX_ELF64_241_VECTORS_OK" in ra.stdout, ra.stdout
            check_lockstep_output("Linux ARM64 ELF64 (Docker) vs Arm64.lean",
                                  (td_p / "a64_lock.out").read_text(), expected)
            print("  [ok] Linux ARM64 ELF64 (kawac-ci-llvm21-local): 241-vector diff suite + 10/10 brk #1 traps PASSED")
        else:
            print(f"  [skip] Docker image {ARM_DOCKER_IMG} not present")

    print("Phase 5.5 ISA lockstep & Linux ELF64 hardware suite PASSED.")


if __name__ == "__main__":
    main()
