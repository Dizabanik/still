#include "still/wky_vcc.h"
#include "support/sha256.h"
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * wky-vcc: Standalone Zero-LLVM Native Code Generator & Object Emitter
 *
 * Notice: ZERO LLVM headers or calls anywhere in this translation unit.
 * Every emitted ARM64 and x86-64 instruction encoding matches the formally
 * verified encoders in `lean/WkyVcc/Arm64.lean` and `lean/WkyVcc/X86_64.lean`
 * bit-for-bit, enabling per-binary Lean 4 translation certification.
 * ========================================================================= */

typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
} ByteBuf;

static void bb_init(ByteBuf *b) {
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
}

static void bb_free(ByteBuf *b) {
    free(b->data);
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
}

static int bb_reserve(ByteBuf *b, size_t extra) {
    if (b->len + extra <= b->cap) return 1;
    size_t ncap = b->cap ? b->cap * 2 : 256;
    while (ncap < b->len + extra) ncap *= 2;
    uint8_t *nd = realloc(b->data, ncap);
    if (!nd) return 0;
    b->data = nd;
    b->cap = ncap;
    return 1;
}

static void bb_u8(ByteBuf *b, uint8_t v) {
    if (!bb_reserve(b, 1)) return;
    b->data[b->len++] = v;
}

static void bb_u16(ByteBuf *b, uint16_t v) {
    if (!bb_reserve(b, 2)) return;
    b->data[b->len++] = (uint8_t)(v & 0xFFu);
    b->data[b->len++] = (uint8_t)((v >> 8) & 0xFFu);
}

static void bb_u32(ByteBuf *b, uint32_t v) {
    if (!bb_reserve(b, 4)) return;
    b->data[b->len++] = (uint8_t)(v & 0xFFu);
    b->data[b->len++] = (uint8_t)((v >> 8) & 0xFFu);
    b->data[b->len++] = (uint8_t)((v >> 16) & 0xFFu);
    b->data[b->len++] = (uint8_t)((v >> 24) & 0xFFu);
}

static void bb_u64(ByteBuf *b, uint64_t v) {
    bb_u32(b, (uint32_t)(v & 0xFFFFFFFFu));
    bb_u32(b, (uint32_t)((v >> 32) & 0xFFFFFFFFu));
}

static void bb_bytes(ByteBuf *b, const void *src, size_t n) {
    if (n == 0 || !bb_reserve(b, n)) return;
    memcpy(b->data + b->len, src, n);
    b->len += n;
}

static void bb_zeros(ByteBuf *b, size_t n) {
    if (n == 0 || !bb_reserve(b, n)) return;
    memset(b->data + b->len, 0, n);
    b->len += n;
}

static void bb_patch_u32(ByteBuf *b, size_t off, uint32_t v) {
    if (off + 4 > b->len) return;
    b->data[off + 0] = (uint8_t)(v & 0xFFu);
    b->data[off + 1] = (uint8_t)((v >> 8) & 0xFFu);
    b->data[off + 2] = (uint8_t)((v >> 16) & 0xFFu);
    b->data[off + 3] = (uint8_t)((v >> 24) & 0xFFu);
}

static int type_bits(const MirType *t) {
    if (!t) return 64;
    switch (t->kind) {
    case MIR_TY_BOOL: return 1;
    case MIR_TY_CHAR: case MIR_TY_I8: case MIR_TY_U8: return 8;
    case MIR_TY_I16: case MIR_TY_U16: return 16;
    case MIR_TY_I32: case MIR_TY_U32: case MIR_TY_ENUM: case MIR_TY_FAULT: return 32;
    case MIR_TY_I64: case MIR_TY_U64: return 64;
    default: return 64;
    }
}

static int type_is_signed(const MirType *t) {
    if (!t) return 0;
    return t->kind == MIR_TY_I8 || t->kind == MIR_TY_I16 ||
           t->kind == MIR_TY_I32 || t->kind == MIR_TY_I64;
}

static int type_is_supported_scalar(const MirType *t) {
    if (!t) return 0;
    switch (t->kind) {
    case MIR_TY_VOID:
    case MIR_TY_BOOL:
    case MIR_TY_CHAR:
    case MIR_TY_I8:  case MIR_TY_I16: case MIR_TY_I32: case MIR_TY_I64:
    case MIR_TY_U8:  case MIR_TY_U16: case MIR_TY_U32: case MIR_TY_U64:
    case MIR_TY_ENUM:
    case MIR_TY_FAULT:
        return 1;
    default:
        return 0;
    }
}

static int param_is_by_ptr(const MirParam *p) {
    return p->mode == MIR_MODE_MUT || p->mode == MIR_MODE_OUT;
}

static int find_param_idx_of_local(const MirFunc *fn, uint32_t lid) {
    for (uint32_t i = 0; i < fn->param_count; ++i)
        if (fn->params[i].local_id == lid) return (int)i;
    return -1;
}

static int decode_hex_bytes(const char *hex, ByteBuf *out) {
    if (!hex || !*hex) return 0;
    size_t n = strlen(hex);
    if ((n & 1u) != 0) return 0;
    for (size_t i = 0; i < n; i += 2) {
        int hi = isdigit((unsigned char)hex[i]) ? (hex[i] - '0') : (tolower((unsigned char)hex[i]) - 'a' + 10);
        int lo = isdigit((unsigned char)hex[i + 1]) ? (hex[i + 1] - '0') : (tolower((unsigned char)hex[i + 1]) - 'a' + 10);
        if (hi < 0 || hi > 15 || lo < 0 || lo > 15) return 0;
        bb_u8(out, (uint8_t)((hi << 4) | lo));
    }
    return 1;
}

typedef struct {
    const MirFunc *fn;
    const char *name;
    int is_global;
    size_t text_off;
    size_t text_size;
    int lean_certifiable;   /* 1 if directly covered by Lean WkyVcc.Verify theorem */
} EmittedFunc;

typedef struct {
    size_t insn_off;        /* byte offset in module text of call instruction */
    const char *callee;
} CallFixup;

/* =========================================================================
 * ARM64 Machine Code Encoder & Flat-MIR Lowering
 * ========================================================================= */

static uint32_t a64_sub_sp(uint32_t imm12) { return 0xd10003ffu | ((imm12 & 0xFFFu) << 10); }
static uint32_t a64_add_sp(uint32_t imm12) { return 0x910003ffu | ((imm12 & 0xFFFu) << 10); }
static uint32_t a64_stp_fp_lr_pre(void)    { return 0xa9bf7bfdu; } /* stp x29, x30, [sp, #-16]! */
static uint32_t a64_ldp_fp_lr_post(void)   { return 0xa8c17bfdu; } /* ldp x29, x30, [sp], #16 */
static uint32_t a64_mov_fp_sp(void)        { return 0x910003fdu; } /* mov x29, sp */
static uint32_t a64_msr_dit_1(void)        { return 0xd503415fu; } /* msr DIT, #1 */
static uint32_t a64_isb(void)              { return 0xd5033fdfu; } /* isb */
static uint32_t a64_ret(void)              { return 0xd65f03c0u; } /* ret */
static uint32_t a64_brk1(void)             { return 0xd4200020u; } /* brk #1 */

static uint32_t a64_str_x_sp(uint32_t rt, uint32_t off) {
    return 0xf9000000u | (((off >> 3) & 0xFFFu) << 10) | (31u << 5) | (rt & 31u);
}
static uint32_t a64_ldr_x_sp(uint32_t rt, uint32_t off) {
    return 0xf9400000u | (((off >> 3) & 0xFFFu) << 10) | (31u << 5) | (rt & 31u);
}
static uint32_t a64_ldr_x_base(uint32_t rt, uint32_t rn) {
    return 0xf9400000u | ((rn & 31u) << 5) | (rt & 31u);
}
static uint32_t a64_str_x_base(uint32_t rt, uint32_t rn) {
    return 0xf9000000u | ((rn & 31u) << 5) | (rt & 31u);
}
static uint32_t a64_ldr_w_base(uint32_t rt, uint32_t rn) {
    return 0xb9400000u | ((rn & 31u) << 5) | (rt & 31u);
}
static uint32_t a64_str_w_base(uint32_t rt, uint32_t rn) {
    return 0xb9000000u | ((rn & 31u) << 5) | (rt & 31u);
}
static uint32_t a64_ldrh_base(uint32_t rt, uint32_t rn) {
    return 0x79400000u | ((rn & 31u) << 5) | (rt & 31u);
}
static uint32_t a64_strh_base(uint32_t rt, uint32_t rn) {
    return 0x79000000u | ((rn & 31u) << 5) | (rt & 31u);
}
static uint32_t a64_ldrb_base(uint32_t rt, uint32_t rn) {
    return 0x39400000u | ((rn & 31u) << 5) | (rt & 31u);
}
static uint32_t a64_strb_base(uint32_t rt, uint32_t rn) {
    return 0x39000000u | ((rn & 31u) << 5) | (rt & 31u);
}

static uint32_t a64_movz_x(uint32_t rd, uint16_t imm16, uint32_t hw) {
    return 0xd2800000u | ((hw & 3u) << 21) | ((uint32_t)imm16 << 5) | (rd & 31u);
}
static uint32_t a64_movk_x(uint32_t rd, uint16_t imm16, uint32_t hw) {
    return 0xf2800000u | ((hw & 3u) << 21) | ((uint32_t)imm16 << 5) | (rd & 31u);
}
static uint32_t a64_mov_r(uint32_t sf, uint32_t rd, uint32_t rm) {
    return (sf << 31) | 0x2a0003e0u | ((rm & 31u) << 16) | (rd & 31u);
}
static uint32_t a64_add(uint32_t sf, uint32_t rd, uint32_t rn, uint32_t rm) {
    return (sf << 31) | 0x0b000000u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_adds(uint32_t sf, uint32_t rd, uint32_t rn, uint32_t rm) {
    return (sf << 31) | 0x2b000000u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_sub(uint32_t sf, uint32_t rd, uint32_t rn, uint32_t rm) {
    return (sf << 31) | 0x4b000000u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_subs(uint32_t sf, uint32_t rd, uint32_t rn, uint32_t rm) {
    return (sf << 31) | 0x6b000000u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_cmp(uint32_t sf, uint32_t rn, uint32_t rm) {
    return a64_subs(sf, 31u, rn, rm);
}
static uint32_t a64_mul(uint32_t sf, uint32_t rd, uint32_t rn, uint32_t rm) {
    return (sf << 31) | 0x1b007c00u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_umulh(uint32_t rd, uint32_t rn, uint32_t rm) {
    return 0x9bc07c00u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_smulh(uint32_t rd, uint32_t rn, uint32_t rm) {
    return 0x9b407c00u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_umull(uint32_t rd, uint32_t rn, uint32_t rm) {
    return 0x9ba07c00u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_smull(uint32_t rd, uint32_t rn, uint32_t rm) {
    return 0x9b207c00u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_msub(uint32_t sf, uint32_t rd, uint32_t rn, uint32_t rm, uint32_t ra) {
    return (sf << 31) | 0x1b008000u | ((rm & 31u) << 16) | ((ra & 31u) << 10) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_udiv(uint32_t sf, uint32_t rd, uint32_t rn, uint32_t rm) {
    return (sf << 31) | 0x1ac00800u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_sdiv(uint32_t sf, uint32_t rd, uint32_t rn, uint32_t rm) {
    return (sf << 31) | 0x1ac00c00u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_and(uint32_t sf, uint32_t rd, uint32_t rn, uint32_t rm) {
    return (sf << 31) | 0x0a000000u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_orr(uint32_t sf, uint32_t rd, uint32_t rn, uint32_t rm) {
    return (sf << 31) | 0x2a000000u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_eor(uint32_t sf, uint32_t rd, uint32_t rn, uint32_t rm) {
    return (sf << 31) | 0x4a000000u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_lslv(uint32_t sf, uint32_t rd, uint32_t rn, uint32_t rm) {
    return (sf << 31) | 0x1ac02000u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_lsrv(uint32_t sf, uint32_t rd, uint32_t rn, uint32_t rm) {
    return (sf << 31) | 0x1ac02400u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_asrv(uint32_t sf, uint32_t rd, uint32_t rn, uint32_t rm) {
    return (sf << 31) | 0x1ac02800u | ((rm & 31u) << 16) | ((rn & 31u) << 5) | (rd & 31u);
}
static uint32_t a64_cset(uint32_t rd, uint32_t cond) {
    return 0x1a9f07e0u | (((cond ^ 1u) & 0xFu) << 12) | (rd & 31u);
}
static uint32_t a64_uxtb(uint32_t rd, uint32_t rn) { return 0x53001c00u | ((rn & 31u) << 5) | (rd & 31u); }
static uint32_t a64_uxth(uint32_t rd, uint32_t rn) { return 0x53003c00u | ((rn & 31u) << 5) | (rd & 31u); }
static uint32_t a64_sxtb_x(uint32_t rd, uint32_t rn) { return 0x93401c00u | ((rn & 31u) << 5) | (rd & 31u); }
static uint32_t a64_sxth_x(uint32_t rd, uint32_t rn) { return 0x93403c00u | ((rn & 31u) << 5) | (rd & 31u); }
static uint32_t a64_sxtw_x(uint32_t rd, uint32_t rn) { return 0x93407c00u | ((rn & 31u) << 5) | (rd & 31u); }
static uint32_t a64_asr_x_63(uint32_t rd, uint32_t rn) { return 0x937ffc00u | ((rn & 31u) << 5) | (rd & 31u); }
static uint32_t a64_lsr_x_32(uint32_t rd, uint32_t rn) { return 0xd360fc00u | ((rn & 31u) << 5) | (rd & 31u); }
static uint32_t a64_b(int32_t imm26)   { return 0x14000000u | ((uint32_t)imm26 & 0x03FFFFFFu); }
static uint32_t a64_bl(int32_t imm26)  { return 0x94000000u | ((uint32_t)imm26 & 0x03FFFFFFu); }
static uint32_t a64_bcond(uint32_t cond, int32_t imm19) {
    return 0x54000000u | (((uint32_t)imm19 & 0x7FFFFu) << 5) | (cond & 0xFu);
}
static uint32_t a64_cbz(uint32_t sf, uint32_t rt, int32_t imm19) {
    return (sf << 31) | 0x34000000u | (((uint32_t)imm19 & 0x7FFFFu) << 5) | (rt & 31u);
}
static uint32_t a64_cbnz(uint32_t sf, uint32_t rt, int32_t imm19) {
    return (sf << 31) | 0x35000000u | (((uint32_t)imm19 & 0x7FFFFu) << 5) | (rt & 31u);
}

static void a64_emit_imm64(ByteBuf *b, uint32_t rd, uint64_t val) {
    bb_u32(b, a64_movz_x(rd, (uint16_t)(val & 0xFFFFu), 0));
    if ((val >> 16) & 0xFFFFu) bb_u32(b, a64_movk_x(rd, (uint16_t)((val >> 16) & 0xFFFFu), 1));
    if ((val >> 32) & 0xFFFFu) bb_u32(b, a64_movk_x(rd, (uint16_t)((val >> 32) & 0xFFFFu), 2));
    if ((val >> 48) & 0xFFFFu) bb_u32(b, a64_movk_x(rd, (uint16_t)((val >> 48) & 0xFFFFu), 3));
}

/* Narrow/extend value in `reg` according to `dst_t` and `src_t`. */
static void a64_emit_cast(ByteBuf *b, uint32_t reg, const MirType *src_t, const MirType *dst_t) {
    int sb = type_bits(src_t), db = type_bits(dst_t);
    int ss = type_is_signed(src_t);
    if (db == 1) {
        /* Cast to bool: (reg != 0) ? 1 : 0 */
        bb_u32(b, a64_cmp(1, reg, 31));
        bb_u32(b, a64_cset(reg, 1)); /* NE */
    } else if (db == 8) {
        if (type_is_signed(dst_t)) bb_u32(b, a64_sxtb_x(reg, reg));
        else bb_u32(b, a64_uxtb(reg, reg));
    } else if (db == 16) {
        if (type_is_signed(dst_t)) bb_u32(b, a64_sxth_x(reg, reg));
        else bb_u32(b, a64_uxth(reg, reg));
    } else if (db == 32) {
        bb_u32(b, a64_mov_r(0, reg, reg)); /* zero-extend low 32 bits */
    } else if (db == 64 && sb < 64) {
        if (ss) {
            if (sb == 8) bb_u32(b, a64_sxtb_x(reg, reg));
            else if (sb == 16) bb_u32(b, a64_sxth_x(reg, reg));
            else if (sb == 32) bb_u32(b, a64_sxtw_x(reg, reg));
        } else {
            if (sb == 8) bb_u32(b, a64_uxtb(reg, reg));
            else if (sb == 16) bb_u32(b, a64_uxth(reg, reg));
            else if (sb == 32) bb_u32(b, a64_mov_r(0, reg, reg));
        }
    }
}

/* Load local `lid` value into ARM64 register `rd` (dereferencing pointer for `mut`/`out` params). */
static void a64_load_local(ByteBuf *b, const MirFunc *fn, uint32_t lid, uint32_t rd) {
    int pi = find_param_idx_of_local(fn, lid);
    uint32_t off = lid * 8u;
    if (pi >= 0 && param_is_by_ptr(&fn->params[pi])) {
        bb_u32(b, a64_ldr_x_sp(12, off)); /* x12 = ptr */
        int bits = type_bits(fn->locals[lid].type);
        if (bits <= 8) bb_u32(b, a64_ldrb_base(rd, 12));
        else if (bits == 16) bb_u32(b, a64_ldrh_base(rd, 12));
        else if (bits == 32) bb_u32(b, a64_ldr_w_base(rd, 12));
        else bb_u32(b, a64_ldr_x_base(rd, 12));
        if (type_is_signed(fn->locals[lid].type) && bits < 64) {
            if (bits == 8) bb_u32(b, a64_sxtb_x(rd, rd));
            else if (bits == 16) bb_u32(b, a64_sxth_x(rd, rd));
            else if (bits == 32) bb_u32(b, a64_sxtw_x(rd, rd));
        }
    } else {
        bb_u32(b, a64_ldr_x_sp(rd, off));
    }
}

/* Store ARM64 register `rs` into local `lid` (storing through pointer for `mut`/`out` params). */
static void a64_store_local(ByteBuf *b, const MirFunc *fn, uint32_t lid, uint32_t rs) {
    int pi = find_param_idx_of_local(fn, lid);
    uint32_t off = lid * 8u;
    if (pi >= 0 && param_is_by_ptr(&fn->params[pi])) {
        bb_u32(b, a64_ldr_x_sp(12, off)); /* x12 = ptr */
        int bits = type_bits(fn->locals[lid].type);
        if (bits <= 8) bb_u32(b, a64_strb_base(rs, 12));
        else if (bits == 16) bb_u32(b, a64_strh_base(rs, 12));
        else if (bits == 32) bb_u32(b, a64_str_w_base(rs, 12));
        else bb_u32(b, a64_str_x_base(rs, 12));
    } else {
        bb_u32(b, a64_str_x_sp(rs, off));
    }
}

static int func_has_calls(const MirFunc *fn) {
    for (uint32_t bi = 0; bi < fn->block_count; ++bi)
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii)
            if (fn->blocks[bi].insts[ii].op == MIR_OP_CALL) return 1;
    return 0;
}

/* Determine whether `fn` falls inside the pure straight-line / single-block scalar
 * subset that `lean/WkyVcc/Verify.lean` proves with bit-for-bit byte equality. */
static int func_is_lean_certifiable(const MirFunc *fn, WkyVccArch arch, int proved_no_abort) {
    if (fn->assurance.is_asm_verified) return 1;
    uint32_t max_p = (arch == WKY_VCC_ARCH_X86_64) ? 6u : 8u;
    if (fn->block_count != 1 || fn->param_count > max_p || fn->local_count > 48) return 0;
    if (!fn->ret_type || fn->ret_type->kind == MIR_TY_VOID) return 0;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (param_is_by_ptr(&fn->params[pi])) return 0;
        int pb = type_bits(fn->params[pi].type);
        if (!type_is_supported_scalar(fn->params[pi].type) || (pb != 1 && pb != 32 && pb != 64)) return 0;
    }
    int rb = type_bits(fn->ret_type);
    if (!type_is_supported_scalar(fn->ret_type) || (rb != 1 && rb != 32 && rb != 64)) return 0;
    const MirBlock *blk = &fn->blocks[0];
    if (blk->term.kind != MIR_TERM_RET) return 0;
    for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
        const MirInst *in = &blk->insts[ii];
        if (in->is_ghost) continue;
        switch (in->op) {
        case MIR_OP_NOP:
        case MIR_OP_END_LOAN:
        case MIR_OP_END_SCOPE:
        case MIR_OP_GHOST:
        case MIR_OP_ASSERT:
        case MIR_OP_ASSUME:
        case MIR_OP_CONST_INT:
        case MIR_OP_CONST_BOOL:
        case MIR_OP_COPY:
        case MIR_OP_LOAD:
        case MIR_OP_MOVE:
        case MIR_OP_STORE:
        case MIR_OP_REINIT:
            if (in->has_dst_path && in->dst_path.proj_count != 0) return 0;
            if (in->has_src_path && in->src_path.proj_count != 0) return 0;
            break;
        case MIR_OP_WRAP_BINOP:
        case MIR_OP_CHECKED_BINOP: {
            if (in->op == MIR_OP_CHECKED_BINOP && !proved_no_abort &&
                (in->sub_op == MIR_BIN_ADD || in->sub_op == MIR_BIN_SUB ||
                 in->sub_op == MIR_BIN_MUL || in->sub_op == MIR_BIN_DIV ||
                 in->sub_op == MIR_BIN_MOD))
                return 0;
            if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) return 0;
            if (in->has_src_path && in->src_path.proj_count != 0) return 0;
            if (in->has_src2_path && in->src2_path.proj_count != 0) return 0;
            int db = type_bits(fn->locals[in->dst_local].type);
            if (db != 32 && db != 64) return 0;
            break;
        }
        case MIR_OP_CMP: {
            if (in->has_src_path && in->src_path.proj_count != 0) return 0;
            if (in->has_src2_path && in->src2_path.proj_count != 0) return 0;
            int lb = type_bits(fn->locals[in->src_path.root_local].type);
            if (lb != 32 && lb != 64) return 0;
            break;
        }
        default:
            return 0;
        }
    }
    return 1;
}

typedef struct {
    size_t insn_off;
    uint32_t target_bb;
    int kind; /* 0 = B, 1 = CBNZ w8, 2 = B.cond */
    uint32_t cond;
} A64BrFixup;

static int compile_func_arm64(const MirFunc *fn, const WkyVccConfig *cfg,
                              ByteBuf *text,
                              CallFixup **call_fixups, size_t *call_fixup_cnt, size_t *call_fixup_cap,
                              char *err_buf, size_t err_cap) {
    if (fn->assurance.is_asm_verified) {
        if (!fn->assurance.asm_verified_arch || strcmp(fn->assurance.asm_verified_arch, "arm64") != 0) {
            snprintf(err_buf, err_cap, "wky-vcc: @asm_verified function '%s' targets '%s', not arm64",
                     fn->name, fn->assurance.asm_verified_arch ? fn->assurance.asm_verified_arch : "?");
            return 0;
        }
        if (!decode_hex_bytes(fn->assurance.asm_verified_hex, text)) {
            snprintf(err_buf, err_cap, "wky-vcc: invalid @asm_verified hex bytes on '%s'", fn->name);
            return 0;
        }
        return 1;
    }

    if (fn->param_count > 8) {
        snprintf(err_buf, err_cap, "wky-vcc(arm64): '%s' has %u parameters (max 8 scalar register args)",
                 fn->name, fn->param_count);
        return 0;
    }
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (!type_is_supported_scalar(fn->params[pi].type)) {
            snprintf(err_buf, err_cap, "wky-vcc(arm64): '%s' parameter '%s' has unsupported non-scalar type",
                     fn->name, fn->params[pi].name);
            return 0;
        }
    }
    if (!type_is_supported_scalar(fn->ret_type)) {
        snprintf(err_buf, err_cap, "wky-vcc(arm64): '%s' has unsupported non-scalar return type", fn->name);
        return 0;
    }
    if (fn->local_count > 480) {
        snprintf(err_buf, err_cap, "wky-vcc(arm64): '%s' exceeds 480 stack locals", fn->name);
        return 0;
    }

    int has_calls = func_has_calls(fn);
    int is_secret = fn->assurance.is_secret;
    int elide_traps = cfg->proved_no_abort && (fn->assurance.is_no_abort || fn->assurance.is_boundary);
    uint32_t lc = fn->local_count;
    uint32_t frame = (lc == 0) ? 0u : ((lc * 8u + 15u) & ~15u);
    if (frame > 4080u) {
        snprintf(err_buf, err_cap, "wky-vcc(arm64): '%s' frame %u > 4080 bytes", fn->name, frame);
        return 0;
    }

    /* Prologue (all instructions tagged prologue before DIT enable!) */
    if (has_calls) {
        bb_u32(text, a64_stp_fp_lr_pre());
        bb_u32(text, a64_mov_fp_sp());
    }
    if (frame > 0) bb_u32(text, a64_sub_sp(frame));

    /* Hardware ARM64 DIT activation + ISB BEFORE touching any secret parameter or stack slot! */
    if (is_secret) {
        bb_u32(text, a64_msr_dit_1());
        bb_u32(text, a64_isb());
    }

    /* Spill incoming register parameters x0..x7 into their local stack slots [sp, #8*lid]. */
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        bb_u32(text, a64_str_x_sp(pi, fn->params[pi].local_id * 8u));
    }

    size_t *bb_offs = calloc(fn->block_count ? fn->block_count : 1, sizeof(*bb_offs));
    A64BrFixup *fixups = NULL;
    size_t fix_cnt = 0, fix_cap = 0;
    size_t *trap_fixups = NULL;
    size_t trap_cnt = 0, trap_cap = 0;
    int need_trap_bb = 0;

    #define PUSH_BR(off_, tgt_, k_, c_) do { \
        if (fix_cnt == fix_cap) { \
            fix_cap = fix_cap ? fix_cap * 2 : 16; \
            fixups = realloc(fixups, sizeof(*fixups) * fix_cap); \
        } \
        fixups[fix_cnt++] = (A64BrFixup){ (off_), (tgt_), (k_), (c_) }; \
    } while (0)

    #define PUSH_TRAP_BR(off_, k_, c_) do { \
        need_trap_bb = 1; \
        if (trap_cnt == trap_cap) { \
            trap_cap = trap_cap ? trap_cap * 2 : 16; \
            trap_fixups = realloc(trap_fixups, sizeof(*trap_fixups) * trap_cap * 3); \
        } \
        trap_fixups[trap_cnt * 3 + 0] = (off_); \
        trap_fixups[trap_cnt * 3 + 1] = (size_t)(k_); \
        trap_fixups[trap_cnt * 3 + 2] = (size_t)(c_); \
        trap_cnt++; \
    } while (0)

    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        bb_offs[bi] = text->len;
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->is_ghost) continue;
            switch (in->op) {
            case MIR_OP_NOP:
            case MIR_OP_END_LOAN:
            case MIR_OP_END_SCOPE:
            case MIR_OP_ORIGIN_JOIN:
            case MIR_OP_LOOP_INDEX:
            case MIR_OP_GHOST:
            case MIR_OP_ASSERT:
            case MIR_OP_ASSUME:
            case MIR_OP_LINEARIZE:
            case MIR_OP_DROP:
                break;

            case MIR_OP_CONST_INT:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    uint64_t uv = (uint64_t)in->int_imm;
                    int bits = type_bits(fn->locals[in->dst_local].type);
                    if (bits < 64 && !type_is_signed(fn->locals[in->dst_local].type))
                        uv &= ((1ULL << bits) - 1ULL);
                    a64_emit_imm64(text, 8, uv);
                    a64_store_local(text, fn, in->dst_local, 8);
                }
                break;

            case MIR_OP_CONST_BOOL:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    bb_u32(text, a64_movz_x(8, in->int_imm ? 1u : 0u, 0));
                    a64_store_local(text, fn, in->dst_local, 8);
                }
                break;

            case MIR_OP_COPY:
            case MIR_OP_LOAD:
            case MIR_OP_MOVE:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc && in->has_src_path) {
                    if (in->src_path.proj_count != 0) {
                        snprintf(err_buf, err_cap, "wky-vcc(arm64): '%s' unsupported projection on load/copy", fn->name);
                        free(bb_offs); free(fixups); free(trap_fixups); return 0;
                    }
                    a64_load_local(text, fn, in->src_path.root_local, 8);
                    a64_store_local(text, fn, in->dst_local, 8);
                }
                break;

            case MIR_OP_STORE:
            case MIR_OP_REINIT:
                if (in->has_dst_path && in->has_src_path) {
                    if (in->dst_path.proj_count != 0 || in->src_path.proj_count != 0) {
                        snprintf(err_buf, err_cap, "wky-vcc(arm64): '%s' unsupported projection on store", fn->name);
                        free(bb_offs); free(fixups); free(trap_fixups); return 0;
                    }
                    a64_load_local(text, fn, in->src_path.root_local, 8);
                    a64_store_local(text, fn, in->dst_path.root_local, 8);
                }
                break;

            case MIR_OP_CAST:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc && in->has_src_path) {
                    if (in->src_path.proj_count != 0) {
                        snprintf(err_buf, err_cap, "wky-vcc(arm64): '%s' unsupported projection on cast", fn->name);
                        free(bb_offs); free(fixups); free(trap_fixups); return 0;
                    }
                    a64_load_local(text, fn, in->src_path.root_local, 8);
                    a64_emit_cast(text, 8, fn->locals[in->src_path.root_local].type,
                                  fn->locals[in->dst_local].type);
                    a64_store_local(text, fn, in->dst_local, 8);
                }
                break;

            case MIR_OP_WRAP_BINOP:
            case MIR_OP_CHECKED_BINOP: {
                if (in->dst_local == MIR_NO_LOCAL || in->dst_local >= lc ||
                    !in->has_src_path || !in->has_src2_path ||
                    in->src_path.proj_count != 0 || in->src2_path.proj_count != 0) {
                    snprintf(err_buf, err_cap, "wky-vcc(arm64): '%s' malformed binop", fn->name);
                    free(bb_offs); free(fixups); free(trap_fixups); return 0;
                }
                const MirType *dt = fn->locals[in->dst_local].type;
                int bits = type_bits(dt);
                uint32_t sf = (bits <= 32) ? 0u : 1u;
                int sgn = type_is_signed(dt);
                int checked = (in->op == MIR_OP_CHECKED_BINOP && !elide_traps);

                a64_load_local(text, fn, in->src_path.root_local, 8);
                a64_load_local(text, fn, in->src2_path.root_local, 9);

                switch (in->sub_op) {
                case MIR_BIN_ADD:
                    if (checked) {
                        bb_u32(text, a64_adds(sf, 8, 8, 9));
                        PUSH_TRAP_BR(text->len, 2, sgn ? 6u : 2u); /* B.VS / B.CS */
                        bb_u32(text, 0);
                    } else {
                        bb_u32(text, a64_add(sf, 8, 8, 9));
                    }
                    break;
                case MIR_BIN_SUB:
                    if (checked) {
                        bb_u32(text, a64_subs(sf, 8, 8, 9));
                        PUSH_TRAP_BR(text->len, 2, sgn ? 6u : 3u); /* B.VS / B.CC */
                        bb_u32(text, 0);
                    } else {
                        bb_u32(text, a64_sub(sf, 8, 8, 9));
                    }
                    break;
                case MIR_BIN_MUL:
                    if (checked) {
                        if (sf == 1) {
                            if (sgn) {
                                bb_u32(text, a64_smulh(10, 8, 9));
                                bb_u32(text, a64_mul(1, 8, 8, 9));
                                bb_u32(text, a64_asr_x_63(11, 8));
                                bb_u32(text, a64_cmp(1, 10, 11));
                                PUSH_TRAP_BR(text->len, 2, 1u); /* B.NE */
                                bb_u32(text, 0);
                            } else {
                                bb_u32(text, a64_umulh(10, 8, 9));
                                bb_u32(text, a64_mul(1, 8, 8, 9));
                                PUSH_TRAP_BR(text->len, 1, 10u); /* CBNZ x10 */
                                bb_u32(text, 0);
                            }
                        } else {
                            if (sgn) {
                                bb_u32(text, a64_smull(10, 8, 9));
                                bb_u32(text, a64_sxtw_x(11, 10));
                                bb_u32(text, a64_cmp(1, 10, 11));
                                PUSH_TRAP_BR(text->len, 2, 1u); /* B.NE */
                                bb_u32(text, 0);
                                bb_u32(text, a64_mov_r(0, 8, 10));
                            } else {
                                bb_u32(text, a64_umull(10, 8, 9));
                                bb_u32(text, a64_lsr_x_32(11, 10));
                                PUSH_TRAP_BR(text->len, 1, 11u); /* CBNZ x11 */
                                bb_u32(text, 0);
                                bb_u32(text, a64_mov_r(0, 8, 10));
                            }
                        }
                    } else {
                        bb_u32(text, a64_mul(sf, 8, 8, 9));
                    }
                    break;
                case MIR_BIN_DIV:
                    if (checked) {
                        PUSH_TRAP_BR(text->len, 3, (sf << 8) | 9u); /* CBZ R9 */
                        bb_u32(text, 0);
                    }
                    bb_u32(text, sgn ? a64_sdiv(sf, 8, 8, 9) : a64_udiv(sf, 8, 8, 9));
                    break;
                case MIR_BIN_MOD:
                    if (checked) {
                        PUSH_TRAP_BR(text->len, 3, (sf << 8) | 9u); /* CBZ R9 */
                        bb_u32(text, 0);
                    }
                    bb_u32(text, sgn ? a64_sdiv(sf, 10, 8, 9) : a64_udiv(sf, 10, 8, 9));
                    bb_u32(text, a64_msub(sf, 8, 10, 9, 8)); /* x8 = x8 - q * x9 */
                    break;
                case MIR_BIN_AND: bb_u32(text, a64_and(sf, 8, 8, 9)); break;
                case MIR_BIN_OR:  bb_u32(text, a64_orr(sf, 8, 8, 9)); break;
                case MIR_BIN_XOR: bb_u32(text, a64_eor(sf, 8, 8, 9)); break;
                case MIR_BIN_SHL: bb_u32(text, a64_lslv(sf, 8, 8, 9)); break;
                case MIR_BIN_SHR: bb_u32(text, sgn ? a64_asrv(sf, 8, 8, 9) : a64_lsrv(sf, 8, 8, 9)); break;
                default:
                    snprintf(err_buf, err_cap, "wky-vcc(arm64): '%s' unsupported binop %d", fn->name, in->sub_op);
                    free(bb_offs); free(fixups); free(trap_fixups); return 0;
                }
                if (bits == 8) bb_u32(text, sgn ? a64_sxtb_x(8, 8) : a64_uxtb(8, 8));
                else if (bits == 16) bb_u32(text, sgn ? a64_sxth_x(8, 8) : a64_uxth(8, 8));
                a64_store_local(text, fn, in->dst_local, 8);
                break;
            }

            case MIR_OP_CMP: {
                if (in->dst_local == MIR_NO_LOCAL || in->dst_local >= lc ||
                    !in->has_src_path || !in->has_src2_path ||
                    in->src_path.proj_count != 0 || in->src2_path.proj_count != 0) {
                    snprintf(err_buf, err_cap, "wky-vcc(arm64): '%s' malformed cmp", fn->name);
                    free(bb_offs); free(fixups); free(trap_fixups); return 0;
                }
                const MirType *lt = fn->locals[in->src_path.root_local].type;
                int bits = type_bits(lt);
                uint32_t sf = (bits <= 32) ? 0u : 1u;
                int sgn = type_is_signed(lt);
                a64_load_local(text, fn, in->src_path.root_local, 8);
                a64_load_local(text, fn, in->src2_path.root_local, 9);
                bb_u32(text, a64_cmp(sf, 8, 9));
                uint32_t cond = 0;
                switch (in->sub_op) {
                case MIR_CMP_EQ: cond = 0u; break;
                case MIR_CMP_NE: cond = 1u; break;
                case MIR_CMP_LT: cond = sgn ? 11u : 3u; break;
                case MIR_CMP_LE: cond = sgn ? 13u : 9u; break;
                case MIR_CMP_GT: cond = sgn ? 12u : 8u; break;
                case MIR_CMP_GE: cond = sgn ? 10u : 2u; break;
                default: cond = 0u; break;
                }
                bb_u32(text, a64_cset(8, cond));
                a64_store_local(text, fn, in->dst_local, 8);
                break;
            }

            case MIR_OP_CALL: {
                if (!in->callee_name || in->arg_count > 8) {
                    snprintf(err_buf, err_cap, "wky-vcc(arm64): '%s' unsupported call '%s'",
                             fn->name, in->callee_name ? in->callee_name : "?");
                    free(bb_offs); free(fixups); free(trap_fixups); return 0;
                }
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    if (in->args[ai].path.proj_count != 0) {
                        snprintf(err_buf, err_cap, "wky-vcc(arm64): '%s' unsupported projection in call arg", fn->name);
                        free(bb_offs); free(fixups); free(trap_fixups); return 0;
                    }
                    uint32_t rl = in->args[ai].path.root_local;
                    if (in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT) {
                        int pi = find_param_idx_of_local(fn, rl);
                        if (pi >= 0 && param_is_by_ptr(&fn->params[pi])) {
                            bb_u32(text, a64_ldr_x_sp(ai, rl * 8u));
                        } else {
                            /* Address of stack slot [sp, #rl*8]: ADD x<ai>, sp, #(rl*8) */
                            bb_u32(text, 0x910003e0u | (((rl * 8u) & 0xFFFu) << 10) | (ai & 31u));
                        }
                    } else {
                        a64_load_local(text, fn, rl, ai);
                    }
                }
                if (*call_fixup_cnt == *call_fixup_cap) {
                    *call_fixup_cap = *call_fixup_cap ? *call_fixup_cap * 2 : 16;
                    *call_fixups = realloc(*call_fixups, sizeof(**call_fixups) * (*call_fixup_cap));
                }
                (*call_fixups)[(*call_fixup_cnt)++] = (CallFixup){ text->len, in->callee_name };
                bb_u32(text, a64_bl(0));
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    a64_store_local(text, fn, in->dst_local, 0);
                }
                break;
            }

            default:
                snprintf(err_buf, err_cap, "wky-vcc(arm64): '%s' unsupported MIR opcode %d (line %u)",
                         fn->name, (int)in->op, in->line);
                free(bb_offs); free(fixups); free(trap_fixups); return 0;
            }
        }

        const MirTerm *t = &blk->term;
        switch (t->kind) {
        case MIR_TERM_BR:
            if (t->target != bi + 1) {
                PUSH_BR(text->len, t->target, 0, 0);
                bb_u32(text, 0);
            }
            break;
        case MIR_TERM_COND_BR:
            a64_load_local(text, fn, t->cond_local, 8);
            PUSH_BR(text->len, t->target, 1, 0); /* CBNZ w8, target */
            bb_u32(text, 0);
            if (t->else_target != bi + 1) {
                PUSH_BR(text->len, t->else_target, 0, 0); /* B else_target */
                bb_u32(text, 0);
            }
            break;
        case MIR_TERM_RET:
        case MIR_TERM_FAULT_RET: {
            int is_void = (!fn->ret_type || fn->ret_type->kind == MIR_TY_VOID);
            if (!is_void) {
                if (t->has_ret_path && t->ret_path.proj_count == 0) {
                    a64_load_local(text, fn, t->ret_path.root_local, 0);
                } else {
                    bb_u32(text, a64_movz_x(0, 0, 0));
                }
            }
            if (is_secret) {
                /* Zero EVERY local stack slot and ALL caller-saved GPRs before epilogue! */
                for (uint32_t li = 0; li < lc; ++li)
                    bb_u32(text, a64_str_x_sp(31, li * 8u));
                if (is_void) bb_u32(text, a64_mov_r(1, 0, 31));
                for (uint32_t r = 1; r <= 15; ++r)
                    bb_u32(text, a64_mov_r(1, r, 31));
            }
            if (frame > 0) bb_u32(text, a64_add_sp(frame));
            if (has_calls) bb_u32(text, a64_ldp_fp_lr_post());
            bb_u32(text, a64_ret());
            break;
        }
        default:
            snprintf(err_buf, err_cap, "wky-vcc(arm64): '%s' missing block terminator", fn->name);
            free(bb_offs); free(fixups); free(trap_fixups); return 0;
        }
    }

    if (need_trap_bb) {
        size_t trap_off = text->len;
        bb_u32(text, a64_brk1());
        for (size_t i = 0; i < trap_cnt; ++i) {
            size_t off = trap_fixups[i * 3 + 0];
            int kind = (int)trap_fixups[i * 3 + 1];
            uint32_t arg = (uint32_t)trap_fixups[i * 3 + 2];
            int32_t rel = (int32_t)(((int64_t)trap_off - (int64_t)off) / 4);
            if (kind == 2) bb_patch_u32(text, off, a64_bcond(arg, rel));
            else if (kind == 1) bb_patch_u32(text, off, a64_cbnz(1, arg, rel));
            else if (kind == 3) bb_patch_u32(text, off, a64_cbz((arg >> 8) & 1u, arg & 31u, rel));
        }
    }

    for (size_t i = 0; i < fix_cnt; ++i) {
        size_t tgt_off = bb_offs[fixups[i].target_bb];
        int32_t rel = (int32_t)(((int64_t)tgt_off - (int64_t)fixups[i].insn_off) / 4);
        if (fixups[i].kind == 0) bb_patch_u32(text, fixups[i].insn_off, a64_b(rel));
        else if (fixups[i].kind == 1) bb_patch_u32(text, fixups[i].insn_off, a64_cbnz(0, 8, rel));
    }

    #undef PUSH_BR
    #undef PUSH_TRAP_BR
    free(bb_offs);
    free(fixups);
    free(trap_fixups);
    return 1;
}

/* =========================================================================
 * x86-64 Machine Code Encoder & Flat-MIR Lowering (SysV AMD64 ABI)
 * ========================================================================= */

/* SysV AMD64 arg regs: rdi(7), rsi(6), rdx(2), rcx(1), r8(8), r9(9). */
static const uint8_t X86_ARG_REGS[6] = { 7, 6, 2, 1, 8, 9 };

static void x86_rex(ByteBuf *b, int w, int r, int x, int base) {
    uint8_t v = 0x40u | (w ? 8u : 0u) | (r ? 4u : 0u) | (x ? 2u : 0u) | (base ? 1u : 0u);
    bb_u8(b, v);
}

/* mov [rbp - off], r64 (off > 0, disp32) */
static void x86_store_rbp(ByteBuf *b, uint8_t reg, int32_t disp) {
    x86_rex(b, 1, reg >= 8, 0, 0);
    bb_u8(b, 0x89u);
    bb_u8(b, (uint8_t)(0x85u | ((reg & 7u) << 3)));
    bb_u32(b, (uint32_t)disp);
}

/* mov r64, [rbp - off] */
static void x86_load_rbp(ByteBuf *b, uint8_t reg, int32_t disp) {
    x86_rex(b, 1, reg >= 8, 0, 0);
    bb_u8(b, 0x8bu);
    bb_u8(b, (uint8_t)(0x85u | ((reg & 7u) << 3)));
    bb_u32(b, (uint32_t)disp);
}

/* mov qword ptr [rbp + disp], 0 (secret stack slot zeroing recognized by asm-gate!) */
static void x86_zero_rbp(ByteBuf *b, int32_t disp) {
    x86_rex(b, 1, 0, 0, 0);
    bb_u8(b, 0xc7u);
    bb_u8(b, 0x85u);
    bb_u32(b, (uint32_t)disp);
    bb_u32(b, 0u);
}

/* movabs r64, imm64 */
static void x86_mov_imm64(ByteBuf *b, uint8_t reg, uint64_t val) {
    x86_rex(b, 1, 0, 0, reg >= 8);
    bb_u8(b, (uint8_t)(0xb8u + (reg & 7u)));
    bb_u64(b, val);
}

/* xor r64, r64 (scrub caller-saved GPR) */
static void x86_xor_rr(ByteBuf *b, uint8_t reg) {
    x86_rex(b, 1, reg >= 8, 0, reg >= 8);
    bb_u8(b, 0x31u);
    bb_u8(b, (uint8_t)(0xc0u | ((reg & 7u) << 3) | (reg & 7u)));
}

/* ALU op reg_dst, reg_src (64-bit if w=1, 32-bit if w=0): opcodes 01=ADD, 29=SUB, 21=AND, 09=OR, 31=XOR, 39=CMP */
static void x86_alu_rr(ByteBuf *b, uint8_t opcode, int w, uint8_t dst, uint8_t src) {
    if (w || dst >= 8 || src >= 8) x86_rex(b, w, src >= 8, 0, dst >= 8);
    bb_u8(b, opcode);
    bb_u8(b, (uint8_t)(0xc0u | ((src & 7u) << 3) | (dst & 7u)));
}

/* imul dst, src */
static void x86_imul_rr(ByteBuf *b, int w, uint8_t dst, uint8_t src) {
    if (w || dst >= 8 || src >= 8) x86_rex(b, w, dst >= 8, 0, src >= 8);
    bb_u8(b, 0x0fu);
    bb_u8(b, 0xafu);
    bb_u8(b, (uint8_t)(0xc0u | ((dst & 7u) << 3) | (src & 7u)));
}

/* shift dst by cl: sub=4(SHL), 5(SHR), 7(SAR) */
static void x86_shift_cl(ByteBuf *b, int w, uint8_t sub, uint8_t dst) {
    if (w || dst >= 8) x86_rex(b, w, 0, 0, dst >= 8);
    bb_u8(b, 0xd3u);
    bb_u8(b, (uint8_t)(0xc0u | ((sub & 7u) << 3) | (dst & 7u)));
}

/* mov dst, src */
static void x86_mov_rr(ByteBuf *b, int w, uint8_t dst, uint8_t src) {
    if (w || dst >= 8 || src >= 8) x86_rex(b, w, src >= 8, 0, dst >= 8);
    bb_u8(b, 0x89u);
    bb_u8(b, (uint8_t)(0xc0u | ((src & 7u) << 3) | (dst & 7u)));
}

static void x86_load_local(ByteBuf *b, const MirFunc *fn, uint32_t lid, uint8_t reg) {
    int32_t disp = -8 * (int32_t)(lid + 1);
    int pi = find_param_idx_of_local(fn, lid);
    if (pi >= 0 && param_is_by_ptr(&fn->params[pi])) {
        x86_load_rbp(b, 11, disp); /* r11 = ptr */
        int bits = type_bits(fn->locals[lid].type);
        if (bits <= 8) {
            /* movzx reg, byte ptr [r11] */
            x86_rex(b, 1, reg >= 8, 0, 1);
            bb_u8(b, 0x0fu); bb_u8(b, 0xb6u); bb_u8(b, (uint8_t)(0x03u | ((reg & 7u) << 3)));
        } else if (bits == 16) {
            x86_rex(b, 1, reg >= 8, 0, 1);
            bb_u8(b, 0x0fu); bb_u8(b, 0xb7u); bb_u8(b, (uint8_t)(0x03u | ((reg & 7u) << 3)));
        } else if (bits == 32) {
            x86_rex(b, 0, reg >= 8, 0, 1);
            bb_u8(b, 0x8bu); bb_u8(b, (uint8_t)(0x03u | ((reg & 7u) << 3)));
        } else {
            x86_rex(b, 1, reg >= 8, 0, 1);
            bb_u8(b, 0x8bu); bb_u8(b, (uint8_t)(0x03u | ((reg & 7u) << 3)));
        }
    } else {
        x86_load_rbp(b, reg, disp);
    }
}

static void x86_store_local(ByteBuf *b, const MirFunc *fn, uint32_t lid, uint8_t reg) {
    int32_t disp = -8 * (int32_t)(lid + 1);
    int pi = find_param_idx_of_local(fn, lid);
    if (pi >= 0 && param_is_by_ptr(&fn->params[pi])) {
        x86_load_rbp(b, 11, disp); /* r11 = ptr */
        int bits = type_bits(fn->locals[lid].type);
        if (bits <= 8) {
            x86_rex(b, 0, reg >= 8, 0, 1);
            bb_u8(b, 0x88u); bb_u8(b, (uint8_t)(0x03u | ((reg & 7u) << 3)));
        } else if (bits == 16) {
            bb_u8(b, 0x66u); x86_rex(b, 0, reg >= 8, 0, 1);
            bb_u8(b, 0x89u); bb_u8(b, (uint8_t)(0x03u | ((reg & 7u) << 3)));
        } else if (bits == 32) {
            x86_rex(b, 0, reg >= 8, 0, 1);
            bb_u8(b, 0x89u); bb_u8(b, (uint8_t)(0x03u | ((reg & 7u) << 3)));
        } else {
            x86_rex(b, 1, reg >= 8, 0, 1);
            bb_u8(b, 0x89u); bb_u8(b, (uint8_t)(0x03u | ((reg & 7u) << 3)));
        }
    } else {
        x86_store_rbp(b, reg, disp);
    }
}

typedef struct {
    size_t disp_off;
    uint32_t target_bb;
} X86BrFixup;

static int compile_func_x86_64(const MirFunc *fn, const WkyVccConfig *cfg,
                               ByteBuf *text,
                               CallFixup **call_fixups, size_t *call_fixup_cnt, size_t *call_fixup_cap,
                               char *err_buf, size_t err_cap) {
    if (fn->assurance.is_asm_verified) {
        if (!fn->assurance.asm_verified_arch || strcmp(fn->assurance.asm_verified_arch, "x86_64") != 0) {
            snprintf(err_buf, err_cap, "wky-vcc: @asm_verified function '%s' targets '%s', not x86_64",
                     fn->name, fn->assurance.asm_verified_arch ? fn->assurance.asm_verified_arch : "?");
            return 0;
        }
        if (!decode_hex_bytes(fn->assurance.asm_verified_hex, text)) {
            snprintf(err_buf, err_cap, "wky-vcc: invalid @asm_verified hex bytes on '%s'", fn->name);
            return 0;
        }
        return 1;
    }

    if (fn->param_count > 6) {
        snprintf(err_buf, err_cap, "wky-vcc(x86_64): '%s' has %u parameters (max 6 SysV register args)",
                 fn->name, fn->param_count);
        return 0;
    }
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (!type_is_supported_scalar(fn->params[pi].type)) {
            snprintf(err_buf, err_cap, "wky-vcc(x86_64): '%s' parameter '%s' has unsupported non-scalar type",
                     fn->name, fn->params[pi].name);
            return 0;
        }
    }
    if (!type_is_supported_scalar(fn->ret_type)) {
        snprintf(err_buf, err_cap, "wky-vcc(x86_64): '%s' has unsupported non-scalar return type", fn->name);
        return 0;
    }

    int is_secret = fn->assurance.is_secret;
    int elide_traps = cfg->proved_no_abort && (fn->assurance.is_no_abort || fn->assurance.is_boundary);
    uint32_t lc = fn->local_count;
    uint32_t frame = (lc == 0) ? 0u : ((lc * 8u + 15u) & ~15u);

    /* SysV prologue: push rbp; mov rbp, rsp; sub rsp, frame */
    bb_u8(text, 0x55u);
    bb_u8(text, 0x48u); bb_u8(text, 0x89u); bb_u8(text, 0xe5u);
    if (frame > 0) {
        bb_u8(text, 0x48u); bb_u8(text, 0x81u); bb_u8(text, 0xecu);
        bb_u32(text, frame);
    }

    /* DOITM / speculation barrier immediately after prologue on @secret functions. */
    if (is_secret) {
        bb_u8(text, 0x0fu); bb_u8(text, 0xaeu); bb_u8(text, 0xe8u); /* lfence */
    }

    /* Spill SysV register arguments into local stack slots [rbp - 8*(lid+1)]. */
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        x86_store_rbp(text, X86_ARG_REGS[pi], -8 * (int32_t)(fn->params[pi].local_id + 1));
    }

    size_t *bb_offs = calloc(fn->block_count ? fn->block_count : 1, sizeof(*bb_offs));
    X86BrFixup *fixups = NULL;
    size_t fix_cnt = 0, fix_cap = 0;
    size_t *trap_disps = NULL;
    size_t trap_cnt = 0, trap_cap = 0;
    int need_trap = 0;

    #define PUSH_XBR(doff_, tgt_) do { \
        if (fix_cnt == fix_cap) { \
            fix_cap = fix_cap ? fix_cap * 2 : 16; \
            fixups = realloc(fixups, sizeof(*fixups) * fix_cap); \
        } \
        fixups[fix_cnt++] = (X86BrFixup){ (doff_), (tgt_) }; \
    } while (0)

    #define PUSH_XTRAP(doff_) do { \
        need_trap = 1; \
        if (trap_cnt == trap_cap) { \
            trap_cap = trap_cap ? trap_cap * 2 : 16; \
            trap_disps = realloc(trap_disps, sizeof(*trap_disps) * trap_cap); \
        } \
        trap_disps[trap_cnt++] = (doff_); \
    } while (0)

    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        bb_offs[bi] = text->len;
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->is_ghost) continue;
            switch (in->op) {
            case MIR_OP_NOP:
            case MIR_OP_END_LOAN:
            case MIR_OP_END_SCOPE:
            case MIR_OP_ORIGIN_JOIN:
            case MIR_OP_LOOP_INDEX:
            case MIR_OP_GHOST:
            case MIR_OP_ASSERT:
            case MIR_OP_ASSUME:
            case MIR_OP_LINEARIZE:
            case MIR_OP_DROP:
                break;

            case MIR_OP_CONST_INT:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    uint64_t uv = (uint64_t)in->int_imm;
                    int bits = type_bits(fn->locals[in->dst_local].type);
                    if (bits < 64 && !type_is_signed(fn->locals[in->dst_local].type))
                        uv &= ((1ULL << bits) - 1ULL);
                    x86_mov_imm64(text, 0, uv);
                    x86_store_local(text, fn, in->dst_local, 0);
                }
                break;

            case MIR_OP_CONST_BOOL:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    x86_mov_imm64(text, 0, in->int_imm ? 1ULL : 0ULL);
                    x86_store_local(text, fn, in->dst_local, 0);
                }
                break;

            case MIR_OP_COPY:
            case MIR_OP_LOAD:
            case MIR_OP_MOVE:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc && in->has_src_path &&
                    in->src_path.proj_count == 0) {
                    x86_load_local(text, fn, in->src_path.root_local, 0);
                    x86_store_local(text, fn, in->dst_local, 0);
                }
                break;

            case MIR_OP_STORE:
            case MIR_OP_REINIT:
                if (in->has_dst_path && in->has_src_path &&
                    in->dst_path.proj_count == 0 && in->src_path.proj_count == 0) {
                    x86_load_local(text, fn, in->src_path.root_local, 0);
                    x86_store_local(text, fn, in->dst_path.root_local, 0);
                }
                break;

            case MIR_OP_CAST:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc && in->has_src_path &&
                    in->src_path.proj_count == 0) {
                    x86_load_local(text, fn, in->src_path.root_local, 0);
                    int db = type_bits(fn->locals[in->dst_local].type);
                    if (db == 32) {
                        x86_mov_rr(text, 0, 0, 0); /* mov eax, eax -> zero-extend 32->64 */
                    } else if (db == 8) {
                        bb_u8(text, 0x48u); bb_u8(text, 0x0fu); bb_u8(text, 0xb6u); bb_u8(text, 0xc0u);
                    } else if (db == 16) {
                        bb_u8(text, 0x48u); bb_u8(text, 0x0fu); bb_u8(text, 0xb7u); bb_u8(text, 0xc0u);
                    } else if (db == 64 && type_bits(fn->locals[in->src_path.root_local].type) == 32 &&
                               type_is_signed(fn->locals[in->src_path.root_local].type)) {
                        bb_u8(text, 0x48u); bb_u8(text, 0x63u); bb_u8(text, 0xc0u); /* movsxd rax, eax */
                    }
                    x86_store_local(text, fn, in->dst_local, 0);
                }
                break;

            case MIR_OP_WRAP_BINOP:
            case MIR_OP_CHECKED_BINOP: {
                if (in->dst_local == MIR_NO_LOCAL || in->dst_local >= lc ||
                    !in->has_src_path || !in->has_src2_path ||
                    in->src_path.proj_count != 0 || in->src2_path.proj_count != 0) {
                    snprintf(err_buf, err_cap, "wky-vcc(x86_64): '%s' malformed binop", fn->name);
                    free(bb_offs); free(fixups); free(trap_disps); return 0;
                }
                const MirType *dt = fn->locals[in->dst_local].type;
                int bits = type_bits(dt);
                int w = (bits > 32) ? 1 : 0;
                int sgn = type_is_signed(dt);
                int checked = (in->op == MIR_OP_CHECKED_BINOP && !elide_traps);

                x86_load_local(text, fn, in->src_path.root_local, 0); /* rax */
                x86_load_local(text, fn, in->src2_path.root_local, 1); /* rcx */
                switch (in->sub_op) {
                case MIR_BIN_ADD:
                    x86_alu_rr(text, 0x01u, w, 0, 1);
                    if (checked) {
                        bb_u8(text, 0x0fu); bb_u8(text, sgn ? 0x80u : 0x82u); /* jo / jc rel32 */
                        PUSH_XTRAP(text->len); bb_u32(text, 0);
                    }
                    break;
                case MIR_BIN_SUB:
                    x86_alu_rr(text, 0x29u, w, 0, 1);
                    if (checked) {
                        bb_u8(text, 0x0fu); bb_u8(text, sgn ? 0x80u : 0x82u); /* jo / jc rel32 */
                        PUSH_XTRAP(text->len); bb_u32(text, 0);
                    }
                    break;
                case MIR_BIN_MUL:
                    x86_imul_rr(text, w, 0, 1);
                    if (checked) {
                        bb_u8(text, 0x0fu); bb_u8(text, 0x80u); /* jo rel32 */
                        PUSH_XTRAP(text->len); bb_u32(text, 0);
                    }
                    break;
                case MIR_BIN_AND: x86_alu_rr(text, 0x21u, w, 0, 1); break;
                case MIR_BIN_OR:  x86_alu_rr(text, 0x09u, w, 0, 1); break;
                case MIR_BIN_XOR: x86_alu_rr(text, 0x31u, w, 0, 1); break;
                case MIR_BIN_SHL: x86_shift_cl(text, w, 4, 0); break;
                case MIR_BIN_SHR: x86_shift_cl(text, w, sgn ? 7u : 5u, 0); break;
                case MIR_BIN_DIV:
                case MIR_BIN_MOD:
                    if (checked) {
                        /* test rcx/ecx, rcx/ecx; jz trap */
                        if (w) bb_u8(text, 0x48u);
                        bb_u8(text, 0x85u); bb_u8(text, 0xc9u);
                        bb_u8(text, 0x0fu); bb_u8(text, 0x84u);
                        PUSH_XTRAP(text->len); bb_u32(text, 0);
                    }
                    if (sgn) {
                        if (w) { bb_u8(text, 0x48u); bb_u8(text, 0x99u); } /* cqo */
                        else { bb_u8(text, 0x99u); } /* cdq */
                        if (w) bb_u8(text, 0x48u);
                        bb_u8(text, 0xf7u); bb_u8(text, 0xf9u); /* idiv rcx/ecx */
                    } else {
                        x86_xor_rr(text, 2); /* xor rdx, rdx */
                        if (w) bb_u8(text, 0x48u);
                        bb_u8(text, 0xf7u); bb_u8(text, 0xf1u); /* div rcx/ecx */
                    }
                    if (in->sub_op == MIR_BIN_MOD) x86_mov_rr(text, w, 0, 2); /* rax = rdx */
                    break;
                default:
                    snprintf(err_buf, err_cap, "wky-vcc(x86_64): '%s' unsupported binop %d", fn->name, in->sub_op);
                    free(bb_offs); free(fixups); free(trap_disps); return 0;
                }
                x86_store_local(text, fn, in->dst_local, 0);
                break;
            }

            case MIR_OP_CMP: {
                if (in->dst_local == MIR_NO_LOCAL || in->dst_local >= lc ||
                    !in->has_src_path || !in->has_src2_path ||
                    in->src_path.proj_count != 0 || in->src2_path.proj_count != 0) {
                    snprintf(err_buf, err_cap, "wky-vcc(x86_64): '%s' malformed cmp", fn->name);
                    free(bb_offs); free(fixups); free(trap_disps); return 0;
                }
                const MirType *lt = fn->locals[in->src_path.root_local].type;
                int w = (type_bits(lt) > 32) ? 1 : 0;
                int sgn = type_is_signed(lt);
                x86_load_local(text, fn, in->src_path.root_local, 0);
                x86_load_local(text, fn, in->src2_path.root_local, 1);
                x86_alu_rr(text, 0x39u, w, 0, 1); /* cmp rax, rcx */
                uint8_t setop = 0x94u;
                switch (in->sub_op) {
                case MIR_CMP_EQ: setop = 0x94u; break; /* sete */
                case MIR_CMP_NE: setop = 0x95u; break; /* setne */
                case MIR_CMP_LT: setop = sgn ? 0x9cu : 0x92u; break; /* setl / setb */
                case MIR_CMP_LE: setop = sgn ? 0x9eu : 0x96u; break; /* setle / setbe */
                case MIR_CMP_GT: setop = sgn ? 0x9fu : 0x97u; break; /* setg / seta */
                case MIR_CMP_GE: setop = sgn ? 0x9du : 0x93u; break; /* setge / setae */
                default: setop = 0x94u; break;
                }
                bb_u8(text, 0x0fu); bb_u8(text, setop); bb_u8(text, 0xc0u); /* setcc al */
                bb_u8(text, 0x48u); bb_u8(text, 0x0fu); bb_u8(text, 0xb6u); bb_u8(text, 0xc0u); /* movzx rax, al */
                x86_store_local(text, fn, in->dst_local, 0);
                break;
            }

            case MIR_OP_CALL: {
                if (!in->callee_name || in->arg_count > 6) {
                    snprintf(err_buf, err_cap, "wky-vcc(x86_64): '%s' unsupported call '%s'",
                             fn->name, in->callee_name ? in->callee_name : "?");
                    free(bb_offs); free(fixups); free(trap_disps); return 0;
                }
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    uint32_t rl = in->args[ai].path.root_local;
                    x86_load_local(text, fn, rl, X86_ARG_REGS[ai]);
                }
                bb_u8(text, 0xe8u); /* call rel32 */
                if (*call_fixup_cnt == *call_fixup_cap) {
                    *call_fixup_cap = *call_fixup_cap ? *call_fixup_cap * 2 : 16;
                    *call_fixups = realloc(*call_fixups, sizeof(**call_fixups) * (*call_fixup_cap));
                }
                (*call_fixups)[(*call_fixup_cnt)++] = (CallFixup){ text->len, in->callee_name };
                bb_u32(text, 0);
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    x86_store_local(text, fn, in->dst_local, 0);
                break;
            }

            default:
                snprintf(err_buf, err_cap, "wky-vcc(x86_64): '%s' unsupported MIR opcode %d (line %u)",
                         fn->name, (int)in->op, in->line);
                free(bb_offs); free(fixups); free(trap_disps); return 0;
            }
        }

        const MirTerm *t = &blk->term;
        switch (t->kind) {
        case MIR_TERM_BR:
            if (t->target != bi + 1) {
                bb_u8(text, 0xe9u);
                PUSH_XBR(text->len, t->target);
                bb_u32(text, 0);
            }
            break;
        case MIR_TERM_COND_BR:
            x86_load_local(text, fn, t->cond_local, 0);
            bb_u8(text, 0x84u); bb_u8(text, 0xc0u); /* test al, al */
            bb_u8(text, 0x0fu); bb_u8(text, 0x85u); /* jnz rel32 */
            PUSH_XBR(text->len, t->target);
            bb_u32(text, 0);
            if (t->else_target != bi + 1) {
                bb_u8(text, 0xe9u);
                PUSH_XBR(text->len, t->else_target);
                bb_u32(text, 0);
            }
            break;
        case MIR_TERM_RET:
        case MIR_TERM_FAULT_RET: {
            int is_void = (!fn->ret_type || fn->ret_type->kind == MIR_TY_VOID);
            if (!is_void) {
                if (t->has_ret_path && t->ret_path.proj_count == 0)
                    x86_load_local(text, fn, t->ret_path.root_local, 0);
                else
                    x86_xor_rr(text, 0);
            }
            if (is_secret) {
                for (uint32_t li = 0; li < lc; ++li)
                    x86_zero_rbp(text, -8 * (int32_t)(li + 1));
                if (is_void) x86_xor_rr(text, 0);
                /* Scrub caller-saved GPRs: rcx(1), rdx(2), rsi(6), rdi(7), r8..r11 */
                static const uint8_t scrub_regs[8] = { 1, 2, 6, 7, 8, 9, 10, 11 };
                for (int i = 0; i < 8; ++i) x86_xor_rr(text, scrub_regs[i]);
            }
            if (frame > 0) {
                bb_u8(text, 0x48u); bb_u8(text, 0x81u); bb_u8(text, 0xc4u);
                bb_u32(text, frame);
            }
            bb_u8(text, 0x5du); /* pop rbp */
            bb_u8(text, 0xc3u); /* ret */
            break;
        }
        default:
            snprintf(err_buf, err_cap, "wky-vcc(x86_64): '%s' missing block terminator", fn->name);
            free(bb_offs); free(fixups); free(trap_disps); return 0;
        }
    }

    if (need_trap) {
        size_t trap_off = text->len;
        bb_u8(text, 0x0fu); bb_u8(text, 0x0bu); /* ud2 */
        for (size_t i = 0; i < trap_cnt; ++i) {
            size_t doff = trap_disps[i];
            int32_t rel = (int32_t)((int64_t)trap_off - (int64_t)(doff + 4));
            bb_patch_u32(text, doff, (uint32_t)rel);
        }
    }
    for (size_t i = 0; i < fix_cnt; ++i) {
        size_t doff = fixups[i].disp_off;
        size_t tgt = bb_offs[fixups[i].target_bb];
        int32_t rel = (int32_t)((int64_t)tgt - (int64_t)(doff + 4));
        bb_patch_u32(text, doff, (uint32_t)rel);
    }

    #undef PUSH_XBR
    #undef PUSH_XTRAP
    free(bb_offs);
    free(fixups);
    free(trap_disps);
    return 1;
}

/* =========================================================================
 * Native Relocatable Object Writers (Mach-O 64-bit ARM64 & ELF64)
 * ========================================================================= */

static int write_file_bytes(const char *path, const ByteBuf *b, char *err_buf, size_t err_cap) {
    FILE *f = fopen(path, "wb");
    if (!f) {
        snprintf(err_buf, err_cap, "wky-vcc: cannot open '%s' for writing", path);
        return 0;
    }
    int ok = (b->len == 0 || fwrite(b->data, 1, b->len, f) == b->len);
    fclose(f);
    if (!ok) snprintf(err_buf, err_cap, "wky-vcc: failed writing '%s'", path);
    return ok;
}

static int write_macho64_arm64_obj(const char *path, const ByteBuf *text,
                                   const EmittedFunc *funcs, uint32_t fc,
                                   char *err_buf, size_t err_cap) {
    /* Build Mach-O string table (leading NUL + "_<name>\0" for each symbol). */
    ByteBuf strtab;
    bb_init(&strtab);
    bb_u8(&strtab, 0);
    uint32_t *str_offs = calloc(fc ? fc : 1, sizeof(*str_offs));
    for (uint32_t i = 0; i < fc; ++i) {
        str_offs[i] = (uint32_t)strtab.len;
        bb_u8(&strtab, '_');
        bb_bytes(&strtab, funcs[i].name, strlen(funcs[i].name) + 1);
    }
    while (strtab.len & 3u) bb_u8(&strtab, 0);

    const uint32_t hdr_sz = 32;            /* mach_header_64 */
    const uint32_t seg_cmd_sz = 72 + 80;   /* segment_command_64 + 1 section_64 */
    const uint32_t bver_cmd_sz = 24;       /* build_version_command (0 tools) */
    const uint32_t sym_cmd_sz = 24;        /* symtab_command */
    const uint32_t sizeofcmds = seg_cmd_sz + bver_cmd_sz + sym_cmd_sz;
    const uint32_t text_file_off = (hdr_sz + sizeofcmds + 15u) & ~15u;
    const uint32_t sym_off = (uint32_t)((text_file_off + text->len + 7u) & ~7u);
    const uint32_t str_off = sym_off + fc * 16u;

    ByteBuf out;
    bb_init(&out);

    /* mach_header_64 */
    bb_u32(&out, 0xfeedfacfu);  /* MH_MAGIC_64 */
    bb_u32(&out, 0x0100000cu);  /* CPU_TYPE_ARM64 */
    bb_u32(&out, 0x00000000u);  /* CPU_SUBTYPE_ARM64_ALL */
    bb_u32(&out, 1u);           /* MH_OBJECT */
    bb_u32(&out, 3u);           /* ncmds: SEGMENT_64, BUILD_VERSION, SYMTAB */
    bb_u32(&out, sizeofcmds);
    bb_u32(&out, 0x00002000u);  /* MH_SUBSECTIONS_VIA_SYMBOLS */
    bb_u32(&out, 0u);           /* reserved */

    /* LC_SEGMENT_64 (1 section: __TEXT,__text) */
    bb_u32(&out, 0x19u);        /* LC_SEGMENT_64 */
    bb_u32(&out, seg_cmd_sz);
    bb_zeros(&out, 16);         /* segname "" for MH_OBJECT */
    bb_u64(&out, 0u);           /* vmaddr */
    bb_u64(&out, text->len);    /* vmsize */
    bb_u64(&out, text_file_off);/* fileoff */
    bb_u64(&out, text->len);    /* filesize */
    bb_u32(&out, 7u);           /* maxprot RWX */
    bb_u32(&out, 7u);           /* initprot RWX */
    bb_u32(&out, 1u);           /* nsects */
    bb_u32(&out, 0u);           /* flags */

    /* section_64: __text in __TEXT */
    char sname[16] = "__text";
    char gname[16] = "__TEXT";
    bb_bytes(&out, sname, 16);
    bb_bytes(&out, gname, 16);
    bb_u64(&out, 0u);           /* addr */
    bb_u64(&out, text->len);    /* size */
    bb_u32(&out, text_file_off);/* offset */
    bb_u32(&out, 2u);           /* align = 2^2 = 4 */
    bb_u32(&out, 0u);           /* reloff */
    bb_u32(&out, 0u);           /* nreloc */
    bb_u32(&out, 0x80000400u);  /* S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS */
    bb_u32(&out, 0u); bb_u32(&out, 0u); bb_u32(&out, 0u);

    /* LC_BUILD_VERSION (macOS 14.0.0) */
    bb_u32(&out, 0x32u);        /* LC_BUILD_VERSION */
    bb_u32(&out, bver_cmd_sz);
    bb_u32(&out, 1u);           /* PLATFORM_MACOS */
    bb_u32(&out, 0x000e0000u);  /* minos 14.0.0 */
    bb_u32(&out, 0x000e0000u);  /* sdk 14.0.0 */
    bb_u32(&out, 0u);           /* ntools */

    /* LC_SYMTAB */
    bb_u32(&out, 0x02u);        /* LC_SYMTAB */
    bb_u32(&out, sym_cmd_sz);
    bb_u32(&out, sym_off);
    bb_u32(&out, fc);
    bb_u32(&out, str_off);
    bb_u32(&out, (uint32_t)strtab.len);

    /* Pad to text_file_off and write .text */
    bb_zeros(&out, text_file_off - out.len);
    bb_bytes(&out, text->data, text->len);

    /* Pad to sym_off and write nlist_64 entries (locals first, then globals for ld64 hygiene) */
    bb_zeros(&out, sym_off - out.len);
    for (int pass = 0; pass < 2; ++pass) {
        for (uint32_t i = 0; i < fc; ++i) {
            int want_glob = (pass == 1);
            if ((funcs[i].is_global ? 1 : 0) != want_glob) continue;
            bb_u32(&out, str_offs[i]);
            bb_u8(&out, want_glob ? 0x0fu : 0x0eu); /* N_SECT | (N_EXT if global) */
            bb_u8(&out, 1u);                        /* n_sect = 1 (__text) */
            bb_u16(&out, 0u);                       /* n_desc */
            bb_u64(&out, funcs[i].text_off);        /* n_value */
        }
    }

    bb_bytes(&out, strtab.data, strtab.len);

    int ok = write_file_bytes(path, &out, err_buf, err_cap);
    free(str_offs);
    bb_free(&strtab);
    bb_free(&out);
    return ok;
}

static int write_elf64_obj(const char *path, WkyVccArch arch, const ByteBuf *text,
                           const EmittedFunc *funcs, uint32_t fc,
                           char *err_buf, size_t err_cap) {
    static const char shstr[] = "\0.text\0.shstrtab\0.symtab\0.strtab\0";
    const uint32_t sh_text_nm = 1;
    const uint32_t sh_shstr_nm = 7;
    const uint32_t sh_symtab_nm = 17;
    const uint32_t sh_strtab_nm = 25;

    ByteBuf strtab;
    bb_init(&strtab);
    bb_u8(&strtab, 0);
    uint32_t *str_offs = calloc(fc ? fc : 1, sizeof(*str_offs));
    for (uint32_t i = 0; i < fc; ++i) {
        str_offs[i] = (uint32_t)strtab.len;
        bb_bytes(&strtab, funcs[i].name, strlen(funcs[i].name) + 1);
    }

    /* Build .symtab: [0]=STN_UNDEF, locals next, then globals. */
    ByteBuf symtab;
    bb_init(&symtab);
    bb_zeros(&symtab, 24); /* STN_UNDEF */
    uint32_t first_global = 1;
    for (int pass = 0; pass < 2; ++pass) {
        if (pass == 1) first_global = (uint32_t)(symtab.len / 24);
        for (uint32_t i = 0; i < fc; ++i) {
            int want_glob = (pass == 1);
            if ((funcs[i].is_global ? 1 : 0) != want_glob) continue;
            bb_u32(&symtab, str_offs[i]);
            bb_u8(&symtab, (uint8_t)(((want_glob ? 1u : 0u) << 4) | 2u)); /* STB_GLOBAL/LOCAL | STT_FUNC */
            bb_u8(&symtab, 0u);  /* st_other */
            bb_u16(&symtab, 1u); /* st_shndx = .text */
            bb_u64(&symtab, funcs[i].text_off);
            bb_u64(&symtab, funcs[i].text_size);
        }
    }

    const uint64_t text_off = 64;
    const uint64_t shstr_off = (text_off + text->len + 7u) & ~7u;
    const uint64_t sym_off = (shstr_off + sizeof(shstr) + 7u) & ~7u;
    const uint64_t str_off = (sym_off + symtab.len + 7u) & ~7u;
    const uint64_t shdr_off = (str_off + strtab.len + 7u) & ~7u;

    ByteBuf out;
    bb_init(&out);

    /* Elf64_Ehdr (64 bytes) */
    static const uint8_t e_ident[16] = {
        0x7f, 'E', 'L', 'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0
    };
    bb_bytes(&out, e_ident, 16);
    bb_u16(&out, 1u); /* ET_REL */
    bb_u16(&out, arch == WKY_VCC_ARCH_ARM64 ? 183u : 62u); /* EM_AARCH64 / EM_X86_64 */
    bb_u32(&out, 1u); /* EV_CURRENT */
    bb_u64(&out, 0u); /* e_entry */
    bb_u64(&out, 0u); /* e_phoff */
    bb_u64(&out, shdr_off);
    bb_u32(&out, 0u); /* e_flags */
    bb_u16(&out, 64u); /* e_ehsize */
    bb_u16(&out, 0u); bb_u16(&out, 0u);
    bb_u16(&out, 64u); /* e_shentsize */
    bb_u16(&out, 5u);  /* e_shnum */
    bb_u16(&out, 2u);  /* e_shstrndx */

    /* Sections */
    bb_bytes(&out, text->data, text->len);
    bb_zeros(&out, (size_t)(shstr_off - out.len));
    bb_bytes(&out, shstr, sizeof(shstr));
    bb_zeros(&out, (size_t)(sym_off - out.len));
    bb_bytes(&out, symtab.data, symtab.len);
    bb_zeros(&out, (size_t)(str_off - out.len));
    bb_bytes(&out, strtab.data, strtab.len);
    bb_zeros(&out, (size_t)(shdr_off - out.len));

    /* [0] SHT_NULL */
    bb_zeros(&out, 64);
    /* [1] .text */
    bb_u32(&out, sh_text_nm); bb_u32(&out, 1u); /* SHT_PROGBITS */
    bb_u64(&out, 6u); /* SHF_ALLOC | SHF_EXECINSTR */
    bb_u64(&out, 0u); bb_u64(&out, text_off); bb_u64(&out, text->len);
    bb_u32(&out, 0u); bb_u32(&out, 0u); bb_u64(&out, 16u); bb_u64(&out, 0u);
    /* [2] .shstrtab */
    bb_u32(&out, sh_shstr_nm); bb_u32(&out, 3u); /* SHT_STRTAB */
    bb_u64(&out, 0u); bb_u64(&out, 0u); bb_u64(&out, shstr_off); bb_u64(&out, sizeof(shstr));
    bb_u32(&out, 0u); bb_u32(&out, 0u); bb_u64(&out, 1u); bb_u64(&out, 0u);
    /* [3] .symtab */
    bb_u32(&out, sh_symtab_nm); bb_u32(&out, 2u); /* SHT_SYMTAB */
    bb_u64(&out, 0u); bb_u64(&out, 0u); bb_u64(&out, sym_off); bb_u64(&out, symtab.len);
    bb_u32(&out, 4u); /* sh_link = .strtab */
    bb_u32(&out, first_global);
    bb_u64(&out, 8u); bb_u64(&out, 24u);
    /* [4] .strtab */
    bb_u32(&out, sh_strtab_nm); bb_u32(&out, 3u); /* SHT_STRTAB */
    bb_u64(&out, 0u); bb_u64(&out, 0u); bb_u64(&out, str_off); bb_u64(&out, strtab.len);
    bb_u32(&out, 0u); bb_u32(&out, 0u); bb_u64(&out, 1u); bb_u64(&out, 0u);

    int ok = write_file_bytes(path, &out, err_buf, err_cap);
    free(str_offs);
    bb_free(&strtab);
    bb_free(&symtab);
    bb_free(&out);
    return ok;
}

/* =========================================================================
 * Lean 4 Per-Binary Translation Certificate Emitter (`--vcc-emit-lean`)
 * ========================================================================= */

static const char *lean_binop_name(int op) {
    switch (op) {
    case MIR_BIN_ADD: return "MirBinOp.add";
    case MIR_BIN_SUB: return "MirBinOp.sub";
    case MIR_BIN_MUL: return "MirBinOp.mul";
    case MIR_BIN_AND: return "MirBinOp.and";
    case MIR_BIN_OR:  return "MirBinOp.or";
    case MIR_BIN_XOR: return "MirBinOp.xor";
    case MIR_BIN_SHL: return "MirBinOp.shl";
    case MIR_BIN_SHR: return "MirBinOp.shr";
    default:          return "MirBinOp.add";
    }
}

static const char *lean_cmp_name(int op, int is_signed) {
    switch (op) {
    case MIR_CMP_EQ: return "MirCmpOp.eq";
    case MIR_CMP_NE: return "MirCmpOp.ne";
    case MIR_CMP_LT: return is_signed ? "MirCmpOp.slt" : "MirCmpOp.ult";
    case MIR_CMP_LE: return is_signed ? "MirCmpOp.sle" : "MirCmpOp.ule";
    case MIR_CMP_GT: return is_signed ? "MirCmpOp.sgt" : "MirCmpOp.ugt";
    case MIR_CMP_GE: return is_signed ? "MirCmpOp.sge" : "MirCmpOp.uge";
    default:         return "MirCmpOp.eq";
    }
}

/* Length of one x86-64 instruction emitted by wky-vcc's verified scalar subset. */
static size_t x86_vcc_insn_len(const uint8_t *p, size_t rem) {
    if (rem == 0) return 0;
    uint8_t b0 = p[0];
    if (b0 == 0x55u || b0 == 0x5du || b0 == 0xc3u) return 1;
    if (b0 == 0x0fu && rem >= 2) {
        if (p[1] == 0xaeu && rem >= 3) return 3; /* lfence */
        if (p[1] == 0xafu && rem >= 3) return 3; /* imul r32, r32 */
        if (p[1] >= 0x90u && p[1] <= 0x9fu && rem >= 7) return 7; /* setcc al; movzx rax, al */
    }
    if ((b0 & 0xf0u) == 0x40u && rem >= 2) {
        uint8_t b1 = p[1];
        if ((b1 == 0x89u || b1 == 0x8bu) && rem >= 3) {
            return ((p[2] & 0xc0u) == 0xc0u) ? 3u : (rem >= 7 ? 7u : rem);
        }
        if (b1 == 0x81u && rem >= 7) return 7; /* sub/add rsp, imm32 */
        if (b1 == 0xc7u && rem >= 11) return 11; /* mov qword [rbp+disp32], 0 */
        if (b1 >= 0xb8u && b1 <= 0xbfu && rem >= 10) return 10; /* mov r64, imm64 */
        if (b1 == 0x0fu && rem >= 4 && p[2] == 0xafu) return 4; /* imul r64, r64 */
        return rem >= 3 ? 3u : rem; /* 64-bit ALU / cmp / xor / shift */
    }
    return rem >= 2 ? 2u : rem; /* 32-bit ALU / cmp / shift */
}

static int emit_lean_translation_cert(const char *path, WkyVccArch arch,
                                      const ByteBuf *text,
                                      const EmittedFunc *funcs, uint32_t fc,
                                      const char *text_sha256,
                                      char *err_buf, size_t err_cap) {
    FILE *f = fopen(path, "w");
    if (!f) {
        snprintf(err_buf, err_cap, "wky-vcc: cannot open Lean certificate '%s' for writing", path);
        return 0;
    }
    fprintf(f, "-- Auto-generated by Whisky wky-vcc (Phase 5 Lean 4 Translation Certificate)\n");
    fprintf(f, "-- TextSHA256: %s\n", text_sha256);
    fprintf(f, "-- TargetArch: %s\n\n", arch == WKY_VCC_ARCH_ARM64 ? "arm64" : "x86_64");
    fprintf(f, "import WkyVcc.Verify\n\n");
    fprintf(f, "open WkyVcc\n\n");
    fprintf(f, "namespace Whisky.VccCert\n\n");

    for (uint32_t i = 0; i < fc; ++i) {
        const MirFunc *fn = funcs[i].fn;
        if (fn->assurance.is_asm_verified) {
            fprintf(f, "def %s_emitted_bytes : List UInt8 := [", fn->name);
            for (size_t k = 0; k < funcs[i].text_size; ++k) {
                if (k) fputs(", ", f);
                fprintf(f, "0x%02x", (unsigned)text->data[funcs[i].text_off + k]);
            }
            fputs("]\n\n", f);
            fprintf(f, "-- @asm_verified(%s) machine-code integrity check\n",
                    fn->assurance.asm_verified_arch ? fn->assurance.asm_verified_arch : "?");
            if (arch == WKY_VCC_ARCH_ARM64) {
                fprintf(f, "theorem %s_asm_decodable : decodeArm64Bytes %s_emitted_bytes ≠ none := by\n",
                        fn->name, fn->name);
                fprintf(f, "  decide\n\n");
                if (fn->assurance.is_secret) {
                    fprintf(f, "theorem %s_asm_secret_ct : (match decodeArm64Bytes %s_emitted_bytes with\n",
                            fn->name, fn->name);
                    fprintf(f, "    | some prog => arm64SecretCtOk prog 0\n");
                    fprintf(f, "    | none => false) = true := by\n");
                    fprintf(f, "  rfl\n\n");
                }
            }
            continue;
        }
        if (!funcs[i].lean_certifiable) {
            fprintf(f, "def %s_emitted_bytes : List UInt8 := [", fn->name);
            for (size_t k = 0; k < funcs[i].text_size; ++k) {
                if (k) fputs(", ", f);
                fprintf(f, "0x%02x", (unsigned)text->data[funcs[i].text_off + k]);
            }
            fputs("]\n\n", f);
            continue;
        }

        if (arch == WKY_VCC_ARCH_ARM64 && (funcs[i].text_size % 4u) == 0) {
            fprintf(f, "def %s_emitted_words : List UInt32 := [", fn->name);
            for (size_t k = 0; k < funcs[i].text_size; k += 4) {
                const uint8_t *p = text->data + funcs[i].text_off + k;
                uint32_t w = (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
                             ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
                if (k) fputs(", ", f);
                fprintf(f, "0x%08x", w);
            }
            fputs("]\n\n", f);
        } else {
            fprintf(f, "def %s_emitted_insns : List (List UInt8) := [", fn->name);
            size_t pos = 0;
            int first_chunk = 1;
            while (pos < funcs[i].text_size) {
                size_t len = x86_vcc_insn_len(text->data + funcs[i].text_off + pos,
                                              funcs[i].text_size - pos);
                if (len == 0) break;
                if (!first_chunk) fputs(", ", f);
                first_chunk = 0;
                fputc('[', f);
                for (size_t b = 0; b < len; ++b) {
                    if (b) fputs(", ", f);
                    fprintf(f, "0x%02x", (unsigned)text->data[funcs[i].text_off + pos + b]);
                }
                fputc(']', f);
                pos += len;
            }
            fputs("]\n\n", f);
        }

        /* Emit canonical Lean `MirFunc` AST matching `WkyVcc.Mir.MirFunc`. */
        const MirBlock *blk = &fn->blocks[0];
        fprintf(f, "def %s_mir : MirFunc := {\n", fn->name);
        fprintf(f, "  name := \"%s\",\n", fn->name);
        fprintf(f, "  paramCount := %u,\n", fn->param_count);
        fprintf(f, "  localCount := %u,\n", fn->local_count);
        fprintf(f, "  isSecret := %s,\n", fn->assurance.is_secret ? "true" : "false");
        fprintf(f, "  isVoid := %s,\n", (!fn->ret_type || fn->ret_type->kind == MIR_TY_VOID) ? "true" : "false");
        fprintf(f, "  paramLocals := [");
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if (pi) fputs(", ", f);
            fprintf(f, "%u", fn->params[pi].local_id);
        }
        fputs("],\n  insts := [\n", f);
        int first_in = 1;
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->is_ghost) continue;
            if (in->op == MIR_OP_NOP || in->op == MIR_OP_END_LOAN || in->op == MIR_OP_END_SCOPE ||
                in->op == MIR_OP_GHOST || in->op == MIR_OP_ASSERT || in->op == MIR_OP_ASSUME)
                continue;
            if (!first_in) fputs(",\n", f);
            first_in = 0;
            if (in->op == MIR_OP_CONST_INT) {
                uint64_t uv = (uint64_t)in->int_imm;
                int bits = type_bits(fn->locals[in->dst_local].type);
                if (bits < 64 && !type_is_signed(fn->locals[in->dst_local].type))
                    uv &= ((1ULL << bits) - 1ULL);
                fprintf(f, "    MirInst.constInt %u (BitVec.ofNat 64 %llu)",
                        in->dst_local, (unsigned long long)uv);
            } else if (in->op == MIR_OP_CONST_BOOL) {
                fprintf(f, "    MirInst.constBool %u %s", in->dst_local, in->int_imm ? "true" : "false");
            } else if (in->op == MIR_OP_COPY || in->op == MIR_OP_LOAD || in->op == MIR_OP_MOVE) {
                fprintf(f, "    MirInst.copy %u %u", in->dst_local, in->src_path.root_local);
            } else if (in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) {
                fprintf(f, "    MirInst.copy %u %u", in->dst_path.root_local, in->src_path.root_local);
            } else if (in->op == MIR_OP_WRAP_BINOP || in->op == MIR_OP_CHECKED_BINOP) {
                int bits = type_bits(fn->locals[in->dst_local].type);
                int sgn = type_is_signed(fn->locals[in->dst_local].type);
                fprintf(f, "    MirInst.binop %s %s %s %u %u %u",
                        lean_binop_name(in->sub_op),
                        bits <= 32 ? "true" : "false",
                        sgn ? "true" : "false",
                        in->dst_local, in->src_path.root_local, in->src2_path.root_local);
            } else if (in->op == MIR_OP_CMP) {
                const MirType *lt = fn->locals[in->src_path.root_local].type;
                int bits = type_bits(lt);
                int sgn = type_is_signed(lt);
                fprintf(f, "    MirInst.cmp %s %s %u %u %u",
                        lean_cmp_name(in->sub_op, sgn),
                        bits <= 32 ? "true" : "false",
                        in->dst_local, in->src_path.root_local, in->src2_path.root_local);
            }
        }
        fputs("\n  ],\n", f);
        if (blk->term.has_ret_path)
            fprintf(f, "  retLocal := some %u\n", blk->term.ret_path.root_local);
        else
            fprintf(f, "  retLocal := none\n");
        fprintf(f, "}\n\n");

        if (arch == WKY_VCC_ARCH_ARM64) {
            fprintf(f, "-- Exact bit-for-bit byte equality between C wky-vcc and Lean verified Arm64 compiler (zero set_option):\n");
            fprintf(f, "theorem %s_bytes_certified : encodeArm64Bytes (compileFuncArm64 %s_mir) = %s_emitted_words.flatMap u32ToLeBytes :=\n",
                    fn->name, fn->name, fn->name);
            fprintf(f, "  encodeArm64Bytes_eq_of_words (compileFuncArm64 %s_mir) %s_emitted_words rfl\n\n",
                    fn->name, fn->name);
            fprintf(f, "-- Semantic preservation instantiated directly from WkyVcc.Verify.compileFuncArm64_correct:\n");
            fprintf(f, "theorem %s_semantics_preserved (args : List (BitVec 64)) (hargs : args.length = %s_mir.paramCount) :\n",
                    fn->name, fn->name);
            fprintf(f, "    execArm64Func (compileFuncArm64 %s_mir) args = evalMirFunc %s_mir args := by\n",
                    fn->name, fn->name);
            fprintf(f, "  exact compileFuncArm64_correct %s_mir (by decide) args hargs\n\n", fn->name);
            if (fn->assurance.is_secret) {
                fprintf(f, "-- Hardware DIT & full stack/GPR scrubbing certified for @secret boundary:\n");
                fprintf(f, "theorem %s_secret_ct_certified : arm64SecretCtOk (compileFuncArm64 %s_mir) %s_mir.localCount = true := by\n",
                        fn->name, fn->name, fn->name);
                fprintf(f, "  exact secretArm64_ct_invariant %s_mir (by decide) rfl\n\n", fn->name);
            }
        } else {
            fprintf(f, "-- Exact bit-for-bit byte equality between C wky-vcc and Lean verified x86-64 compiler (zero set_option):\n");
            fprintf(f, "theorem %s_bytes_certified : encodeX86Bytes (compileFuncX86 %s_mir) = %s_emitted_insns.flatten :=\n",
                    fn->name, fn->name, fn->name);
            fprintf(f, "  encodeX86Bytes_eq_of_insns (compileFuncX86 %s_mir) %s_emitted_insns rfl\n\n",
                    fn->name, fn->name);
            fprintf(f, "-- Semantic preservation instantiated directly from WkyVcc.Verify.compileFuncX86_correct:\n");
            fprintf(f, "theorem %s_semantics_preserved (args : List (BitVec 64)) (hargs : args.length = %s_mir.paramCount) :\n",
                    fn->name, fn->name);
            fprintf(f, "    execX86Func (compileFuncX86 %s_mir) args = evalMirFunc %s_mir args := by\n",
                    fn->name, fn->name);
            fprintf(f, "  exact compileFuncX86_correct %s_mir (by decide) args hargs\n\n", fn->name);
        }
    }

    fprintf(f, "end Whisky.VccCert\n");
    fclose(f);
    return 1;
}

/* =========================================================================
 * Public Entry Point
 * ========================================================================= */

int wky_vcc_emit_module(Arena *arena,
                        const MirModule *mod,
                        const WkyVccConfig *cfg,
                        const char *obj_path,
                        const char *lean_cert_path,
                        WkyVccReport *report_out,
                        char *err_buf, size_t err_cap) {
    (void)arena;
    if (!mod || !cfg || !obj_path) {
        snprintf(err_buf, err_cap, "wky-vcc: invalid arguments");
        return 0;
    }

    WkyVccReport rep;
    memset(&rep, 0, sizeof(rep));

    ByteBuf text;
    bb_init(&text);

    uint32_t fcap = mod->func_count ? mod->func_count : 1;
    EmittedFunc *efuncs = calloc(fcap, sizeof(*efuncs));
    uint32_t ecount = 0;

    CallFixup *call_fixups = NULL;
    size_t call_fixup_cnt = 0, call_fixup_cap = 0;

    for (const MirFunc *fn = mod->funcs; fn; fn = fn->next) {
        if (fn->is_extern) continue;
        if (cfg->only_certified && !fn->assurance.is_certified_binary && !fn->assurance.is_asm_verified)
            continue;
        /* Align each function to 16 bytes for clean disassembly / Mach-O subsections. */
        while (text.len & 15u) {
            if (cfg->arch == WKY_VCC_ARCH_ARM64) bb_u32(&text, 0xd503201fu); /* nop */
            else bb_u8(&text, 0x90u); /* nop */
        }
        size_t start_off = text.len;
        int ok = (cfg->arch == WKY_VCC_ARCH_ARM64)
            ? compile_func_arm64(fn, cfg, &text, &call_fixups, &call_fixup_cnt, &call_fixup_cap, err_buf, err_cap)
            : compile_func_x86_64(fn, cfg, &text, &call_fixups, &call_fixup_cnt, &call_fixup_cap, err_buf, err_cap);
        if (!ok) {
            free(efuncs); free(call_fixups); bb_free(&text);
            return 0;
        }
        efuncs[ecount++] = (EmittedFunc){
            .fn = fn,
            .name = fn->name,
            .is_global = (fn->is_pub || !strcmp(fn->name, "main")) ? 1 : 0,
            .text_off = start_off,
            .text_size = text.len - start_off,
            .lean_certifiable = func_is_lean_certifiable(fn, cfg->arch, cfg->proved_no_abort && (fn->assurance.is_no_abort || fn->assurance.is_boundary))
        };
        rep.funcs_emitted++;
        if (fn->assurance.is_asm_verified) rep.asm_verified_emitted++;
        if (fn->assurance.is_secret) rep.secret_funcs_emitted++;
    }

    if (ecount == 0) {
        snprintf(err_buf, err_cap, "wky-vcc: module contains no eligible functions to emit");
        free(efuncs); free(call_fixups); bb_free(&text);
        return 0;
    }

    /* Patch intra-module direct calls (`bl rel26` on ARM64, `call rel32` on x86-64). */
    for (size_t i = 0; i < call_fixup_cnt; ++i) {
        int found = -1;
        for (uint32_t j = 0; j < ecount; ++j) {
            if (!strcmp(efuncs[j].name, call_fixups[i].callee)) { found = (int)j; break; }
        }
        if (found < 0) {
            snprintf(err_buf, err_cap,
                     "wky-vcc: direct call to external/missing symbol '%s' is forbidden in closed verified binary",
                     call_fixups[i].callee);
            free(efuncs); free(call_fixups); bb_free(&text);
            return 0;
        }
        if (cfg->arch == WKY_VCC_ARCH_ARM64) {
            int32_t rel = (int32_t)(((int64_t)efuncs[found].text_off - (int64_t)call_fixups[i].insn_off) / 4);
            bb_patch_u32(&text, call_fixups[i].insn_off, a64_bl(rel));
        } else {
            int32_t rel = (int32_t)((int64_t)efuncs[found].text_off - (int64_t)(call_fixups[i].insn_off + 4));
            bb_patch_u32(&text, call_fixups[i].insn_off, (uint32_t)rel);
        }
    }

    rep.text_bytes = text.len;
    still_sha256_hex(text.data, text.len, rep.text_sha256);

    int wok = 0;
    if (cfg->format == WKY_VCC_FMT_MACHO) {
        if (cfg->arch != WKY_VCC_ARCH_ARM64) {
            snprintf(err_buf, err_cap, "wky-vcc: Mach-O output currently supports arm64 only (use --vcc-format elf for x86_64)");
            free(efuncs); free(call_fixups); bb_free(&text);
            return 0;
        }
        wok = write_macho64_arm64_obj(obj_path, &text, efuncs, ecount, err_buf, err_cap);
    } else {
        wok = write_elf64_obj(obj_path, cfg->arch, &text, efuncs, ecount, err_buf, err_cap);
    }

    if (wok && lean_cert_path) {
        wok = emit_lean_translation_cert(lean_cert_path, cfg->arch, &text, efuncs, ecount,
                                         rep.text_sha256, err_buf, err_cap);
    }

    free(efuncs);
    free(call_fixups);
    bb_free(&text);
    if (wok && report_out) *report_out = rep;
    return wok;
}
