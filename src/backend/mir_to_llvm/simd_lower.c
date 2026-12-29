#include "mir_to_llvm_internal.h"

static LLVMTypeRef simd_elem_ll_type(MirCodegen *cg, const MirType *et) {
    if (!et) return cg->i32_ty;
    return wky_cg_lower_type(cg, et);
}

static LLVMValueRef simd_splat_ll(MirCodegen *cg, LLVMValueRef scalar, unsigned lanes) {
    LLVMTypeRef et = LLVMTypeOf(scalar);
    LLVMTypeRef vt = LLVMVectorType(et, lanes);
    LLVMValueRef ins = LLVMBuildInsertElement(
        cg->builder, LLVMGetPoison(vt), scalar, LLVMConstInt(cg->i32_ty, 0, 0), "splat0");
    LLVMValueRef *zeros = calloc(lanes, sizeof(*zeros));
    for (unsigned i = 0; i < lanes; ++i) zeros[i] = LLVMConstInt(cg->i32_ty, 0, 0);
    LLVMValueRef mask = LLVMConstVector(zeros, lanes);
    free(zeros);
    return LLVMBuildShuffleVector(cg->builder, ins, LLVMGetPoison(vt), mask, "splat");
}

static LLVMValueRef simd_reduce_or_i1(MirCodegen *cg, LLVMValueRef mvec) {
    LLVMTypeRef tys[1] = { LLVMTypeOf(mvec) };
    unsigned id = LLVMLookupIntrinsicID("llvm.vector.reduce.or", sizeof("llvm.vector.reduce.or") - 1);
    LLVMValueRef fn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
    return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(fn), fn, &mvec, 1, "vredor");
}

static void simd_extract_base_len(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                                  const MirPath *base, LLVMValueRef ll_fn,
                                  LLVMValueRef *ptr_out, LLVMValueRef *len_out) {
    const MirType *bt = NULL;
    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, base, &bt, ll_fn);
    if (bt && bt->kind == MIR_TY_VIEW_REF && bt->inner) {
        addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "sref");
        bt = bt->inner;
    }
    if (bt && bt->kind == MIR_TY_ARRAY) {
        *ptr_out = addr;
        *len_out = LLVMConstInt(cg->i64_ty, bt->array_len, 0);
        return;
    }
    if (bt && (bt->kind == MIR_TY_VIEW_SLICE || bt->kind == MIR_TY_VEC)) {
        extract_slice_ptr_len(cg, addr, bt, ptr_out, len_out);
        return;
    }
    *ptr_out = addr;
    *len_out = LLVMConstInt(cg->i64_ty, 0, 0);
}

static void simd_check_slice_bounds(MirCodegen *cg, LLVMValueRef ll_fn,
                                    LLVMValueRef off, LLVMValueRef len, uint64_t needed) {
    LLVMValueRef z = LLVMConstInt(cg->i64_ty, 0, 0);
    LLVMValueRef neg = LLVMBuildICmp(cg->builder, LLVMIntSLT, off, z, "off_neg");
    LLVMValueRef gt = LLVMBuildICmp(cg->builder, LLVMIntSGT, off, len, "off_gt");
    LLVMValueRef rem = LLVMBuildSub(cg->builder, len, off, "rem");
    LLVMValueRef need_v = LLVMConstInt(cg->i64_ty, needed, 0);
    LLVMValueRef short_r = LLVMBuildICmp(cg->builder, LLVMIntSLT, rem, need_v, "short");
    LLVMValueRef oob = LLVMBuildOr(cg->builder, LLVMBuildOr(cg->builder, neg, gt, "o1"), short_r, "oob");
    emit_trap_if(cg, ll_fn, oob);
}

static LLVMValueRef simd_const_u128(LLVMTypeRef et, unsigned __int128 v, int is_signed) {
    unsigned bw = LLVMGetIntTypeWidth(et);
    if (bw > 64u) {
        uint64_t words[2] = { (uint64_t)v, (uint64_t)(v >> 64) };
        return LLVMConstIntOfArbitraryPrecision(et, 2, words);
    }
    return LLVMConstInt(et, (uint64_t)v, is_signed);
}

static LLVMValueRef simd_clamp_vec(MirCodegen *cg, LLVMValueRef v, int src_signed,
                                   unsigned __int128 lo_bits, unsigned __int128 hi_bits,
                                   int dst_signed) {
    LLVMTypeRef vt = LLVMTypeOf(v);
    LLVMTypeRef et = LLVMGetElementType(vt);
    unsigned lanes = LLVMGetVectorSize(vt);
    LLVMValueRef cur = v;
    if (!src_signed && dst_signed) {
        /* Unsigned source is always >= 0, so only clamp upper bound against hi_bits. */
        LLVMValueRef hi_v = simd_splat_ll(cg, simd_const_u128(et, hi_bits, 0), lanes);
        LLVMValueRef gt = LLVMBuildICmp(cg->builder, LLVMIntUGT, cur, hi_v, "cgt");
        return LLVMBuildSelect(cg->builder, gt, hi_v, cur, "clamp");
    }
    LLVMValueRef lo_s = simd_const_u128(et, lo_bits, src_signed);
    LLVMValueRef hi_s = simd_const_u128(et, hi_bits, src_signed);
    LLVMValueRef lo_v = simd_splat_ll(cg, lo_s, lanes);
    LLVMValueRef hi_v = simd_splat_ll(cg, hi_s, lanes);
    LLVMValueRef lt = LLVMBuildICmp(cg->builder, src_signed ? LLVMIntSLT : LLVMIntULT, cur, lo_v, "clt");
    LLVMValueRef c1 = LLVMBuildSelect(cg->builder, lt, lo_v, cur, "cmin");
    LLVMValueRef gt = LLVMBuildICmp(cg->builder, src_signed ? LLVMIntSGT : LLVMIntUGT, c1, hi_v, "cgt");
    return LLVMBuildSelect(cg->builder, gt, hi_v, c1, "clamp");
}

static void simd_type_minmax(const MirType *t, unsigned __int128 *lo_out,
                             unsigned __int128 *hi_out, int *is_signed_out) {
    switch (t->kind) {
    case MIR_TY_U8:   *lo_out = 0; *hi_out = 255ULL; *is_signed_out = 0; break;
    case MIR_TY_I8:   *lo_out = (unsigned __int128)(__int128)-128; *hi_out = 127ULL; *is_signed_out = 1; break;
    case MIR_TY_U16:  *lo_out = 0; *hi_out = 65535ULL; *is_signed_out = 0; break;
    case MIR_TY_I16:  *lo_out = (unsigned __int128)(__int128)-32768; *hi_out = 32767ULL; *is_signed_out = 1; break;
    case MIR_TY_U32:  *lo_out = 0; *hi_out = 4294967295ULL; *is_signed_out = 0; break;
    case MIR_TY_I32:  *lo_out = (unsigned __int128)(__int128)-2147483648LL; *hi_out = 2147483647ULL; *is_signed_out = 1; break;
    case MIR_TY_U64:  *lo_out = 0; *hi_out = 0xFFFFFFFFFFFFFFFFULL; *is_signed_out = 0; break;
    case MIR_TY_I64:  *lo_out = (unsigned __int128)(__int128)INT64_MIN; *hi_out = (unsigned __int128)INT64_MAX; *is_signed_out = 1; break;
    case MIR_TY_U128: *lo_out = 0; *hi_out = ~(unsigned __int128)0; *is_signed_out = 0; break;
    case MIR_TY_I128: *lo_out = ((unsigned __int128)1) << 127; *hi_out = (((unsigned __int128)1) << 127) - 1; *is_signed_out = 1; break;
    default:          *lo_out = (unsigned __int128)(__int128)INT64_MIN; *hi_out = (unsigned __int128)INT64_MAX; *is_signed_out = 1; break;
    }
}

static LLVMValueRef simd_emit_binop(MirCodegen *cg, LLVMValueRef ll_fn, const MirInst *in,
                                    const MirType *dst_ty, LLVMValueRef l, LLVMValueRef r) {
    LLVMTypeRef vt = LLVMTypeOf(l);
    unsigned lanes = LLVMGetVectorSize(vt);
    if (dst_ty->kind == MIR_TY_SIMD_MASK) {
        switch (in->sub_op) {
        case MIR_BIN_AND: return LLVMBuildAnd(cg->builder, l, r, "mand");
        case MIR_BIN_OR:  return LLVMBuildOr(cg->builder, l, r, "mor");
        case MIR_BIN_XOR: return LLVMBuildXor(cg->builder, l, r, "mxor");
        default: return l;
        }
    }
    const MirType *et = dst_ty->inner;
    int is_fp = is_float_mir_type(et);
    int is_sgn = is_signed_mir_type(et);
    int mode = (int)in->int_imm; /* 0=checked, 1=wrapping, 2=saturating */
    int proved_tf = (in->proof_flags & MIR_INSN_PROVED_TRAP_FREE) && !cg->mir->draft_mode && !cg->mir->reinstate_checks;

    if (is_fp) {
        /* Exact written order — no implicit fast-math or reassociation flags. */
        switch (in->sub_op) {
        case MIR_BIN_ADD: return LLVMBuildFAdd(cg->builder, l, r, "vfadd");
        case MIR_BIN_SUB: return LLVMBuildFSub(cg->builder, l, r, "vfsub");
        case MIR_BIN_MUL: return LLVMBuildFMul(cg->builder, l, r, "vfmul");
        case MIR_BIN_DIV: return LLVMBuildFDiv(cg->builder, l, r, "vfdiv");
        case MIR_BIN_MOD: return LLVMBuildFRem(cg->builder, l, r, "vfrem");
        default: return l;
        }
    }

    if (mode == 2) {
        if (in->sub_op == MIR_BIN_ADD || in->sub_op == MIR_BIN_SUB) {
            const char *iname = (in->sub_op == MIR_BIN_ADD)
                                    ? (is_sgn ? "llvm.sadd.sat" : "llvm.uadd.sat")
                                    : (is_sgn ? "llvm.ssub.sat" : "llvm.usub.sat");
            unsigned id = LLVMLookupIntrinsicID(iname, strlen(iname));
            LLVMTypeRef tys[1] = { vt };
            LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
            return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn,
                                  (LLVMValueRef[]){ l, r }, 2, "vsat");
        }
        /* Saturating vector multiply via doubled bit width + clamp */
        unsigned bw = LLVMGetIntTypeWidth(LLVMGetElementType(vt));
        LLVMTypeRef wide_et = LLVMIntTypeInContext(cg->ctx, bw * 2u);
        LLVMTypeRef wide_vt = LLVMVectorType(wide_et, lanes);
        LLVMValueRef lw = is_sgn ? LLVMBuildSExt(cg->builder, l, wide_vt, "sml")
                                 : LLVMBuildZExt(cg->builder, l, wide_vt, "sml");
        LLVMValueRef rw = is_sgn ? LLVMBuildSExt(cg->builder, r, wide_vt, "smr")
                                 : LLVMBuildZExt(cg->builder, r, wide_vt, "smr");
        LLVMValueRef pw = LLVMBuildMul(cg->builder, lw, rw, "smp");
        LLVMValueRef lo_s, hi_s;
        if (bw == 128) {
            if (is_sgn) {
                uint64_t lo_w[4] = { 0ULL, 0x8000000000000000ULL, 0xFFFFFFFFFFFFFFFFULL, 0xFFFFFFFFFFFFFFFFULL };
                uint64_t hi_w[4] = { 0xFFFFFFFFFFFFFFFFULL, 0x7FFFFFFFFFFFFFFFULL, 0ULL, 0ULL };
                lo_s = LLVMConstIntOfArbitraryPrecision(wide_et, 4, lo_w);
                hi_s = LLVMConstIntOfArbitraryPrecision(wide_et, 4, hi_w);
            } else {
                uint64_t lo_w[4] = { 0ULL, 0ULL, 0ULL, 0ULL };
                uint64_t hi_w[4] = { 0xFFFFFFFFFFFFFFFFULL, 0xFFFFFFFFFFFFFFFFULL, 0ULL, 0ULL };
                lo_s = LLVMConstIntOfArbitraryPrecision(wide_et, 4, lo_w);
                hi_s = LLVMConstIntOfArbitraryPrecision(wide_et, 4, hi_w);
            }
        } else if (is_sgn) {
            __int128 lo = -(((__int128)1) << (bw - 1u));
            __int128 hi = (((__int128)1) << (bw - 1u)) - 1;
            uint64_t lo_w[2] = { (uint64_t)lo, (uint64_t)(lo >> 64) };
            uint64_t hi_w[2] = { (uint64_t)hi, (uint64_t)(hi >> 64) };
            lo_s = LLVMConstIntOfArbitraryPrecision(wide_et, bw >= 64 ? 2 : 1, lo_w);
            hi_s = LLVMConstIntOfArbitraryPrecision(wide_et, bw >= 64 ? 2 : 1, hi_w);
        } else {
            unsigned __int128 hi = (bw >= 64) ? (((unsigned __int128)1) << 64) - 1
                                              : (((unsigned __int128)1) << bw) - 1;
            uint64_t lo_w[2] = { 0, 0 };
            uint64_t hi_w[2] = { (uint64_t)hi, (uint64_t)(hi >> 64) };
            lo_s = LLVMConstIntOfArbitraryPrecision(wide_et, bw >= 64 ? 2 : 1, lo_w);
            hi_s = LLVMConstIntOfArbitraryPrecision(wide_et, bw >= 64 ? 2 : 1, hi_w);
        }
        LLVMValueRef lo_v = simd_splat_ll(cg, lo_s, lanes);
        LLVMValueRef hi_v = simd_splat_ll(cg, hi_s, lanes);
        LLVMValueRef cl1 = LLVMBuildSelect(
            cg->builder, LLVMBuildICmp(cg->builder, is_sgn ? LLVMIntSLT : LLVMIntULT, pw, lo_v, "mlo"),
            lo_v, pw, "mcl1");
        LLVMValueRef cl2 = LLVMBuildSelect(
            cg->builder, LLVMBuildICmp(cg->builder, is_sgn ? LLVMIntSGT : LLVMIntUGT, cl1, hi_v, "mhi"),
            hi_v, cl1, "mcl2");
        return LLVMBuildTrunc(cg->builder, cl2, vt, "vsatmul");
    }

    switch (in->sub_op) {
    case MIR_BIN_AND: return LLVMBuildAnd(cg->builder, l, r, "vand");
    case MIR_BIN_OR:  return LLVMBuildOr(cg->builder, l, r, "vor");
    case MIR_BIN_XOR: return LLVMBuildXor(cg->builder, l, r, "vxor");
    case MIR_BIN_ADD:
        if (mode == 1) return LLVMBuildAdd(cg->builder, l, r, "vwadd");
        if (proved_tf) return is_sgn ? LLVMBuildNSWAdd(cg->builder, l, r, "vadd")
                                     : LLVMBuildNUWAdd(cg->builder, l, r, "vadd");
        {
            const char *nm = is_sgn ? "llvm.sadd.with.overflow" : "llvm.uadd.with.overflow";
            unsigned id = LLVMLookupIntrinsicID(nm, strlen(nm));
            LLVMTypeRef tys[1] = { vt };
            LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
            LLVMValueRef pair = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn,
                                               (LLVMValueRef[]){ l, r }, 2, "vaddov");
            emit_trap_if(cg, ll_fn, simd_reduce_or_i1(cg, LLVMBuildExtractValue(cg->builder, pair, 1, "ov")));
            return LLVMBuildExtractValue(cg->builder, pair, 0, "vres");
        }
    case MIR_BIN_SUB:
        if (mode == 1) return LLVMBuildSub(cg->builder, l, r, "vwsub");
        if (proved_tf) return is_sgn ? LLVMBuildNSWSub(cg->builder, l, r, "vsub")
                                     : LLVMBuildNUWSub(cg->builder, l, r, "vsub");
        {
            const char *nm = is_sgn ? "llvm.ssub.with.overflow" : "llvm.usub.with.overflow";
            unsigned id = LLVMLookupIntrinsicID(nm, strlen(nm));
            LLVMTypeRef tys[1] = { vt };
            LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
            LLVMValueRef pair = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn,
                                               (LLVMValueRef[]){ l, r }, 2, "vsubov");
            emit_trap_if(cg, ll_fn, simd_reduce_or_i1(cg, LLVMBuildExtractValue(cg->builder, pair, 1, "ov")));
            return LLVMBuildExtractValue(cg->builder, pair, 0, "vres");
        }
    case MIR_BIN_MUL:
        if (mode == 1) return LLVMBuildMul(cg->builder, l, r, "vwmul");
        if (proved_tf) return is_sgn ? LLVMBuildNSWMul(cg->builder, l, r, "vmul")
                                     : LLVMBuildNUWMul(cg->builder, l, r, "vmul");
        {
            const char *nm = is_sgn ? "llvm.smul.with.overflow" : "llvm.umul.with.overflow";
            unsigned id = LLVMLookupIntrinsicID(nm, strlen(nm));
            LLVMTypeRef tys[1] = { vt };
            LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
            LLVMValueRef pair = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn,
                                               (LLVMValueRef[]){ l, r }, 2, "vmulov");
            emit_trap_if(cg, ll_fn, simd_reduce_or_i1(cg, LLVMBuildExtractValue(cg->builder, pair, 1, "ov")));
            return LLVMBuildExtractValue(cg->builder, pair, 0, "vres");
        }
    case MIR_BIN_DIV:
    case MIR_BIN_MOD:
        if (!proved_tf) {
            LLVMValueRef zv = LLVMConstNull(vt);
            LLVMValueRef dz = LLVMBuildICmp(cg->builder, LLVMIntEQ, r, zv, "vdz");
            if (is_sgn) {
                LLVMTypeRef elem_ty = LLVMGetElementType(vt);
                unsigned bw = LLVMGetIntTypeWidth(elem_ty);
                LLVMValueRef min_sc;
                if (bw == 128) {
                    uint64_t min_w[2] = { 0ULL, 0x8000000000000000ULL };
                    min_sc = LLVMConstIntOfArbitraryPrecision(elem_ty, 2, min_w);
                } else {
                    min_sc = LLVMConstInt(elem_ty, 1ULL << (bw - 1u), 1);
                }
                LLVMValueRef minv = simd_splat_ll(cg, min_sc, lanes);
                LLVMValueRef neg1 = simd_splat_ll(cg, LLVMConstInt(elem_ty, (uint64_t)-1, 1), lanes);
                LLVMValueRef im = LLVMBuildAnd(
                    cg->builder,
                    LLVMBuildICmp(cg->builder, LLVMIntEQ, l, minv, "imin"),
                    LLVMBuildICmp(cg->builder, LLVMIntEQ, r, neg1, "neg1"), "sminov");
                dz = LLVMBuildOr(cg->builder, dz, im, "divbad");
            }
            emit_trap_if(cg, ll_fn, simd_reduce_or_i1(cg, dz));
        }
        if (in->sub_op == MIR_BIN_DIV)
            return is_sgn ? LLVMBuildSDiv(cg->builder, l, r, "vsdiv") : LLVMBuildUDiv(cg->builder, l, r, "vudiv");
        return is_sgn ? LLVMBuildSRem(cg->builder, l, r, "vsrem") : LLVMBuildURem(cg->builder, l, r, "vurem");
    case MIR_BIN_SHL:
    case MIR_BIN_SHR:
        if (!proved_tf) {
            unsigned bw = LLVMGetIntTypeWidth(LLVMGetElementType(vt));
            LLVMValueRef bwv = simd_splat_ll(cg, LLVMConstInt(LLVMGetElementType(vt), bw, 0), lanes);
            LLVMValueRef bad = LLVMBuildICmp(cg->builder, LLVMIntUGE, r, bwv, "shbad");
            emit_trap_if(cg, ll_fn, simd_reduce_or_i1(cg, bad));
        }
        if (in->sub_op == MIR_BIN_SHL) return LLVMBuildShl(cg->builder, l, r, "vshl");
        return is_sgn ? LLVMBuildAShr(cg->builder, l, r, "vashr") : LLVMBuildLShr(cg->builder, l, r, "vlshr");
    default:
        return l;
    }
}

static LLVMValueRef simd_emit_tbl(MirCodegen *cg, LLVMValueRef ll_fn, const MirInst *in,
                                  const MirType *tbl_ty, LLVMValueRef tbl,
                                  const MirType *idx_ty, LLVMValueRef idx) {
    unsigned tbl_n = (unsigned)tbl_ty->array_len;
    unsigned idx_n = (unsigned)idx_ty->array_len;
    LLVMTypeRef elem_ll = simd_elem_ll_type(cg, tbl_ty->inner);
    LLVMTypeRef dst_vt = LLVMVectorType(elem_ll, idx_n);
    LLVMTypeRef idx_et = LLVMGetElementType(LLVMTypeOf(idx));
    int proved_tf = (in->proof_flags & MIR_INSN_PROVED_TRAP_FREE) && !cg->mir->draft_mode && !cg->mir->reinstate_checks;

    if (!proved_tf) {
        LLVMValueRef lim = simd_splat_ll(cg, LLVMConstInt(idx_et, tbl_n, 0), idx_n);
        LLVMValueRef oob = LLVMBuildICmp(cg->builder, LLVMIntUGE, idx, lim, "tbl_oob");
        emit_trap_if(cg, ll_fn, simd_reduce_or_i1(cg, oob));
    }

    const char *triple = LLVMGetTarget(cg->mod);
    const char *feat = cg->mir->target_simd_feature;
    int is_u8_elem = (tbl_ty->inner && (tbl_ty->inner->kind == MIR_TY_U8 || tbl_ty->inner->kind == MIR_TY_I8));
    int is_u8_idx = (idx_ty->inner && (idx_ty->inner->kind == MIR_TY_U8 || idx_ty->inner->kind == MIR_TY_I8));

    if (is_u8_elem && is_u8_idx) {
        if (is_arm64_triple(triple) && tbl_n == 16 && idx_n == 16) {
            unsigned id = LLVMLookupIntrinsicID("llvm.aarch64.neon.tbl1", sizeof("llvm.aarch64.neon.tbl1") - 1);
            LLVMTypeRef tys[1] = { dst_vt };
            LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
            return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn,
                                  (LLVMValueRef[]){ tbl, idx }, 2, "vtbl1");
        }
        if (is_x86_64_triple(triple) && tbl_n == 16 && idx_n == 16) {
            unsigned id = LLVMLookupIntrinsicID("llvm.x86.ssse3.pshuf.b.128", sizeof("llvm.x86.ssse3.pshuf.b.128") - 1);
            LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, NULL, 0);
            return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn,
                                  (LLVMValueRef[]){ tbl, idx }, 2, "vpshufb128");
        }
        if (is_x86_64_triple(triple) && feat && strstr(feat, "avx2") && tbl_n == 16 && idx_n == 32) {
            LLVMValueRef m32[32];
            for (unsigned i = 0; i < 32; ++i) m32[i] = LLVMConstInt(cg->i32_ty, i % 16u, 0);
            LLVMValueRef btbl = LLVMBuildShuffleVector(cg->builder, tbl, LLVMGetUndef(LLVMTypeOf(tbl)),
                                                       LLVMConstVector(m32, 32), "btbl");
            unsigned id = LLVMLookupIntrinsicID("llvm.x86.avx2.pshuf.b", sizeof("llvm.x86.avx2.pshuf.b") - 1);
            LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, NULL, 0);
            return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn,
                                  (LLVMValueRef[]){ btbl, idx }, 2, "vpshufb256");
        }
        if (is_x86_64_triple(triple) && feat && strstr(feat, "avx2") && tbl_n == 32 && idx_n == 32) {
            /* Cross-lane safe 32-byte lookup using two vpshufb + bit-4 select. */
            LLVMValueRef mlo[32], mhi[32];
            for (unsigned i = 0; i < 32; ++i) {
                mlo[i] = LLVMConstInt(cg->i32_ty, i % 16u, 0);
                mhi[i] = LLVMConstInt(cg->i32_ty, 16u + (i % 16u), 0);
            }
            LLVMValueRef tlo = LLVMBuildShuffleVector(cg->builder, tbl, LLVMGetUndef(LLVMTypeOf(tbl)),
                                                      LLVMConstVector(mlo, 32), "tlo");
            LLVMValueRef thi = LLVMBuildShuffleVector(cg->builder, tbl, LLVMGetUndef(LLVMTypeOf(tbl)),
                                                      LLVMConstVector(mhi, 32), "thi");
            LLVMValueRef mask15 = simd_splat_ll(cg, LLVMConstInt(cg->i8_ty, 15, 0), 32);
            LLVMValueRef idx_lo = LLVMBuildAnd(cg->builder, idx, mask15, "idx15");
            unsigned id = LLVMLookupIntrinsicID("llvm.x86.avx2.pshuf.b", sizeof("llvm.x86.avx2.pshuf.b") - 1);
            LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, NULL, 0);
            LLVMValueRef rlo = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn,
                                              (LLVMValueRef[]){ tlo, idx_lo }, 2, "rlo");
            LLVMValueRef rhi = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn,
                                              (LLVMValueRef[]){ thi, idx_lo }, 2, "rhi");
            LLVMValueRef bit16 = simd_splat_ll(cg, LLVMConstInt(cg->i8_ty, 16, 0), 32);
            LLVMValueRef is_hi = LLVMBuildICmp(cg->builder, LLVMIntNE,
                                               LLVMBuildAnd(cg->builder, idx, bit16, "b16"),
                                               LLVMConstNull(dst_vt), "ishi");
            return LLVMBuildSelect(cg->builder, is_hi, rhi, rlo, "vtbl32");
        }
    }

    /* General portable fallback (any width/element type). */
    LLVMValueRef res = LLVMGetUndef(dst_vt);
    for (unsigned k = 0; k < idx_n; ++k) {
        LLVMValueRef ki = LLVMConstInt(cg->i32_ty, k, 0);
        LLVMValueRef ix = LLVMBuildExtractElement(cg->builder, idx, ki, "tix");
        LLVMValueRef elem = LLVMBuildExtractElement(cg->builder, tbl, ix, "tel");
        res = LLVMBuildInsertElement(cg->builder, res, elem, ki, "tres");
    }
    return res;
}

static LLVMValueRef simd_emit_target_intrin(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                                            const MirInst *in, LLVMValueRef ll_fn,
                                            char *err_buf, size_t err_cap) {
    const char *cn = in->callee_name ? in->callee_name : "";
    const char *triple = LLVMGetTarget(cg->mod);
    if ((!strncmp(cn, "std_simd_avx", sizeof("std_simd_avx") - 1) && !is_x86_64_triple(triple)) ||
        (!strncmp(cn, "std_simd_neon_", sizeof("std_simd_neon_") - 1) && !is_arm64_triple(triple))) {
        if (err_buf && err_cap)
            snprintf(err_buf, err_cap, "SIMD intrinsic %s is unavailable for target %s", cn, triple);
        return NULL;
    }
    if (!strcmp(cn, "std_simd_neon_tbl1") && in->arg_count == 2) {
        LLVMValueRef a0 = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
        LLVMValueRef a1 = load_path(cg, fn, slots, &in->args[1].path, ll_fn);
        LLVMTypeRef tys[1] = { LLVMTypeOf(a0) };
        unsigned id = LLVMLookupIntrinsicID("llvm.aarch64.neon.tbl1", sizeof("llvm.aarch64.neon.tbl1") - 1);
        LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
        return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn,
                              (LLVMValueRef[]){ a0, a1 }, 2, "neon_tbl1");
    }
    if (!strcmp(cn, "std_simd_neon_saddq") && in->arg_count == 2) {
        LLVMValueRef a0 = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
        LLVMValueRef a1 = load_path(cg, fn, slots, &in->args[1].path, ll_fn);
        LLVMTypeRef tys[1] = { LLVMTypeOf(a0) };
        unsigned id = LLVMLookupIntrinsicID("llvm.uadd.sat", sizeof("llvm.uadd.sat") - 1);
        LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
        return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn,
                              (LLVMValueRef[]){ a0, a1 }, 2, "neon_saddq");
    }
    if (!strcmp(cn, "std_simd_neon_addv_u8") && in->arg_count == 1) {
        LLVMValueRef a0 = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
        LLVMTypeRef tys[1] = { LLVMTypeOf(a0) };
        unsigned id = LLVMLookupIntrinsicID("llvm.vector.reduce.add", sizeof("llvm.vector.reduce.add") - 1);
        LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
        return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn, &a0, 1, "neon_addv");
    }
    if (!strcmp(cn, "std_simd_neon_zip1_u8") && in->arg_count == 2) {
        LLVMValueRef a0 = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
        LLVMValueRef a1 = load_path(cg, fn, slots, &in->args[1].path, ll_fn);
        LLVMValueRef idx[16];
        for (unsigned i = 0; i < 8; ++i) {
            idx[2 * i] = LLVMConstInt(cg->i32_ty, i, 0);
            idx[2 * i + 1] = LLVMConstInt(cg->i32_ty, 16 + i, 0);
        }
        return LLVMBuildShuffleVector(cg->builder, a0, a1, LLVMConstVector(idx, 16), "neon_zip1");
    }
    if (!strcmp(cn, "std_simd_avx2_pshufb") && in->arg_count == 2) {
        LLVMValueRef a0 = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
        LLVMValueRef a1 = load_path(cg, fn, slots, &in->args[1].path, ll_fn);
        unsigned id = LLVMLookupIntrinsicID("llvm.x86.avx2.pshuf.b", sizeof("llvm.x86.avx2.pshuf.b") - 1);
        LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, NULL, 0);
        return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn,
                              (LLVMValueRef[]){ a0, a1 }, 2, "avx2_pshufb");
    }
    if (!strcmp(cn, "std_simd_avx2_movemask_epi8") && in->arg_count == 1) {
        LLVMValueRef a0 = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
        unsigned id = LLVMLookupIntrinsicID("llvm.x86.avx2.pmovmskb", sizeof("llvm.x86.avx2.pmovmskb") - 1);
        LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, NULL, 0);
        return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn, &a0, 1, "avx2_mm");
    }
    if (!strcmp(cn, "std_simd_avx512_vpaddb") && in->arg_count == 2) {
        LLVMValueRef a0 = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
        LLVMValueRef a1 = load_path(cg, fn, slots, &in->args[1].path, ll_fn);
        return LLVMBuildAdd(cg->builder, a0, a1, "avx512_vpaddb");
    }
    if (!strcmp(cn, "std_simd_avx512_vpopcntq") && in->arg_count == 1) {
        LLVMValueRef a0 = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
        LLVMTypeRef tys[1] = { LLVMTypeOf(a0) };
        unsigned id = LLVMLookupIntrinsicID("llvm.ctpop", sizeof("llvm.ctpop") - 1);
        LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
        return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn, &a0, 1, "avx512_vpopcntq");
    }
    if (!strcmp(cn, "std_simd_avx512_movemask_epi8") && in->arg_count == 1) {
        LLVMValueRef a0 = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
        return LLVMBuildBitCast(cg->builder, a0, cg->i64_ty, "avx512_mm");
    }
    set_err(err_buf, err_cap, "unknown target SIMD intrinsic");
    return NULL;
}

int lower_simd_inst(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                    const MirInst *in, LLVMValueRef ll_fn,
                    char *err_buf, size_t err_cap) {
    int proved_tf = (in->proof_flags & MIR_INSN_PROVED_TRAP_FREE) && !cg->mir->draft_mode && !cg->mir->reinstate_checks;
    switch (in->op) {
    case MIR_OP_SIMD_SPLAT: {
        const MirType *dty = fn->locals[in->dst_local].type;
        LLVMValueRef sc = load_path(cg, fn, slots, &in->src_path, ll_fn);
        sc = coerce_val(cg, sc, simd_elem_ll_type(cg, dty->inner), is_signed_mir_type(dty->inner));
        LLVMBuildStore(cg->builder, simd_splat_ll(cg, sc, (unsigned)dty->array_len), slots[in->dst_local]);
        return 1;
    }
    case MIR_OP_SIMD_IOTA: {
        const MirType *dty = fn->locals[in->dst_local].type;
        unsigned lanes = (unsigned)dty->array_len;
        LLVMTypeRef et = simd_elem_ll_type(cg, dty->inner);
        int is_fp = is_float_mir_type(dty->inner);
        LLVMValueRef *vals = calloc(lanes, sizeof(*vals));
        unsigned __int128 base_v = in->has_int_imm_hi
            ? ((((unsigned __int128)in->int_imm_hi) << 64) | (unsigned __int128)(uint64_t)in->int_imm)
            : (is_signed_mir_type(dty->inner) ? (unsigned __int128)(__int128)in->int_imm
                                              : (unsigned __int128)(uint64_t)in->int_imm);
        for (unsigned k = 0; k < lanes; ++k) {
            if (is_fp) {
                vals[k] = LLVMConstReal(et, (double)(in->int_imm + (int64_t)k));
            } else {
                vals[k] = simd_const_u128(et, base_v + (unsigned __int128)k, is_signed_mir_type(dty->inner));
            }
        }
        LLVMBuildStore(cg->builder, LLVMConstVector(vals, lanes), slots[in->dst_local]);
        free(vals);
        return 1;
    }
    case MIR_OP_SIMD_LOAD: {
        const MirType *dty = fn->locals[in->dst_local].type;
        unsigned lanes = (unsigned)dty->array_len;
        LLVMTypeRef et = simd_elem_ll_type(cg, dty->inner);
        LLVMTypeRef vt = LLVMVectorType(et, lanes);
        LLVMValueRef ptr = NULL, len = NULL;
        simd_extract_base_len(cg, fn, slots, &in->src_path, ll_fn, &ptr, &len);
        LLVMValueRef off = coerce_val(cg, load_path(cg, fn, slots, &in->src2_path, ll_fn), cg->i64_ty, 1);
        if (!proved_tf) simd_check_slice_bounds(cg, ll_fn, off, len, lanes);
        LLVMValueRef gep = LLVMBuildGEP2(cg->builder, et, ptr, &off, 1, "sload_p");
        LLVMValueRef ld = LLVMBuildLoad2(cg->builder, vt, gep, "vload");
        LLVMSetAlignment(ld, 1);
        LLVMBuildStore(cg->builder, ld, slots[in->dst_local]);
        return 1;
    }
    case MIR_OP_SIMD_MASKED_LOAD: {
        const MirType *dty = fn->locals[in->dst_local].type;
        unsigned lanes = (unsigned)dty->array_len;
        LLVMTypeRef et = simd_elem_ll_type(cg, dty->inner);
        LLVMTypeRef vt = LLVMVectorType(et, lanes);
        LLVMValueRef ptr = NULL, len = NULL;
        simd_extract_base_len(cg, fn, slots, &in->src_path, ll_fn, &ptr, &len);
        LLVMValueRef off = coerce_val(cg, load_path(cg, fn, slots, &in->src2_path, ll_fn), cg->i64_ty, 1);
        LLVMValueRef mask = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
        LLVMValueRef gep = LLVMBuildGEP2(cg->builder, et, ptr, &off, 1, "mload_p");
        LLVMTypeRef tys[2] = { vt, cg->ptr_ty };
        unsigned id = LLVMLookupIntrinsicID("llvm.masked.load", sizeof("llvm.masked.load") - 1);
        LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 2);
        LLVMValueRef args[4] = { gep, LLVMConstInt(cg->i32_ty, 1, 0), mask, LLVMConstNull(vt) };
        LLVMValueRef ld = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn, args, 4, "vmload");
        LLVMBuildStore(cg->builder, ld, slots[in->dst_local]);
        return 1;
    }
    case MIR_OP_SIMD_STORE: {
        const MirType *vty = fn->locals[in->src_path.root_local].type;
        unsigned lanes = (unsigned)vty->array_len;
        LLVMTypeRef et = simd_elem_ll_type(cg, vty->inner);
        LLVMValueRef ptr = NULL, len = NULL;
        simd_extract_base_len(cg, fn, slots, &in->dst_path, ll_fn, &ptr, &len);
        LLVMValueRef val = load_path(cg, fn, slots, &in->src_path, ll_fn);
        LLVMValueRef off = coerce_val(cg, load_path(cg, fn, slots, &in->src2_path, ll_fn), cg->i64_ty, 1);
        if (!proved_tf) simd_check_slice_bounds(cg, ll_fn, off, len, lanes);
        LLVMValueRef gep = LLVMBuildGEP2(cg->builder, et, ptr, &off, 1, "sstore_p");
        LLVMValueRef st = LLVMBuildStore(cg->builder, val, gep);
        LLVMSetAlignment(st, 1);
        return 1;
    }
    case MIR_OP_SIMD_MASKED_STORE: {
        const MirType *vty = fn->locals[in->src_path.root_local].type;
        unsigned lanes = (unsigned)vty->array_len;
        LLVMTypeRef vt = LLVMVectorType(simd_elem_ll_type(cg, vty->inner), lanes);
        LLVMValueRef ptr = NULL, len = NULL;
        simd_extract_base_len(cg, fn, slots, &in->dst_path, ll_fn, &ptr, &len);
        LLVMValueRef val = load_path(cg, fn, slots, &in->src_path, ll_fn);
        LLVMValueRef mask = load_path(cg, fn, slots, &in->src2_path, ll_fn);
        if (!proved_tf) {
            /* Trap if any lane k with mask[k]==1 satisfies k >= len. */
            LLVMTypeRef i_bits = LLVMIntTypeInContext(cg->ctx, lanes);
            LLVMValueRef mbits = LLVMBuildBitCast(cg->builder, mask, i_bits, "mbits");
            LLVMValueRef m64 = LLVMBuildZExt(cg->builder, mbits, cg->i64_ty, "m64");
            LLVMValueRef short_len = LLVMBuildICmp(cg->builder, LLVMIntULT, len,
                                                   LLVMConstInt(cg->i64_ty, lanes, 0), "shlen");
            LLVMValueRef shl_len = LLVMBuildSelect(cg->builder, short_len, len,
                                                   LLVMConstInt(cg->i64_ty, 0, 0), "cllen");
            LLVMValueRef valid_mask = LLVMBuildSub(
                cg->builder,
                LLVMBuildShl(cg->builder, LLVMConstInt(cg->i64_ty, 1, 0), shl_len, "p2"),
                LLVMConstInt(cg->i64_ty, 1, 0), "vm");
            LLVMValueRef bad_hi = LLVMBuildAnd(
                cg->builder, m64, LLVMBuildNot(cg->builder, valid_mask, "nvm"), "badhi");
            LLVMValueRef oob = LLVMBuildAnd(
                cg->builder, short_len,
                LLVMBuildICmp(cg->builder, LLVMIntNE, bad_hi, LLVMConstInt(cg->i64_ty, 0, 0), "hasbad"), "moob");
            emit_trap_if(cg, ll_fn, oob);
        }
        LLVMTypeRef tys[2] = { vt, cg->ptr_ty };
        unsigned id = LLVMLookupIntrinsicID("llvm.masked.store", sizeof("llvm.masked.store") - 1);
        LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 2);
        LLVMValueRef args[4] = { val, ptr, LLVMConstInt(cg->i32_ty, 1, 0), mask };
        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn, args, 4, "");
        return 1;
    }
    case MIR_OP_SIMD_BINOP: {
        const MirType *dty = fn->locals[in->dst_local].type;
        LLVMValueRef l = load_path(cg, fn, slots, &in->src_path, ll_fn);
        LLVMValueRef r = load_path(cg, fn, slots, &in->src2_path, ll_fn);
        LLVMValueRef res = simd_emit_binop(cg, ll_fn, in, dty, l, r);
        LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
        return 1;
    }
    case MIR_OP_SIMD_CMP: {
        const MirType *lty = fn->locals[in->src_path.root_local].type;
        LLVMValueRef l = load_path(cg, fn, slots, &in->src_path, ll_fn);
        LLVMValueRef r = load_path(cg, fn, slots, &in->src2_path, ll_fn);
        LLVMValueRef res;
        if (lty->kind == MIR_TY_SIMD && is_float_mir_type(lty->inner)) {
            LLVMRealPredicate p = LLVMRealOEQ;
            switch (in->sub_op) {
            case MIR_CMP_EQ: p = LLVMRealOEQ; break;
            case MIR_CMP_NE: p = LLVMRealUNE; break;
            case MIR_CMP_LT: p = LLVMRealOLT; break;
            case MIR_CMP_LE: p = LLVMRealOLE; break;
            case MIR_CMP_GT: p = LLVMRealOGT; break;
            case MIR_CMP_GE: p = LLVMRealOGE; break;
            default: break;
            }
            res = LLVMBuildFCmp(cg->builder, p, l, r, "vfcmp");
        } else {
            int sgn = (lty->kind == MIR_TY_SIMD) ? is_signed_mir_type(lty->inner) : 0;
            LLVMIntPredicate p = LLVMIntEQ;
            switch (in->sub_op) {
            case MIR_CMP_EQ: p = LLVMIntEQ; break;
            case MIR_CMP_NE: p = LLVMIntNE; break;
            case MIR_CMP_LT: p = sgn ? LLVMIntSLT : LLVMIntULT; break;
            case MIR_CMP_LE: p = sgn ? LLVMIntSLE : LLVMIntULE; break;
            case MIR_CMP_GT: p = sgn ? LLVMIntSGT : LLVMIntUGT; break;
            case MIR_CMP_GE: p = sgn ? LLVMIntSGE : LLVMIntUGE; break;
            default: break;
            }
            res = LLVMBuildICmp(cg->builder, p, l, r, "vicmp");
        }
        LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
        return 1;
    }
    case MIR_OP_SIMD_UNOP: {
        LLVMValueRef v = load_path(cg, fn, slots, &in->src_path, ll_fn);
        LLVMValueRef res = v;
        const MirType *dty = fn->locals[in->dst_local].type;
        if (in->sub_op == MIR_UN_NEG)
            res = (dty->kind == MIR_TY_SIMD && is_float_mir_type(dty->inner))
                      ? LLVMBuildFNeg(cg->builder, v, "vfneg")
                      : LLVMBuildNeg(cg->builder, v, "vneg");
        else if (in->sub_op == MIR_UN_BNOT || in->sub_op == MIR_UN_NOT)
            res = LLVMBuildNot(cg->builder, v, "vnot");
        LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
        return 1;
    }
    case MIR_OP_SIMD_SELECT: {
        LLVMValueRef m = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
        LLVMValueRef a = load_path(cg, fn, slots, &in->src_path, ll_fn);
        LLVMValueRef b = load_path(cg, fn, slots, &in->src2_path, ll_fn);
        LLVMBuildStore(cg->builder, LLVMBuildSelect(cg->builder, m, a, b, "vsel"), slots[in->dst_local]);
        return 1;
    }
    case MIR_OP_SIMD_WIDE: {
        const MirType *sty = fn->locals[in->src_path.root_local].type;
        const MirType *dty = fn->locals[in->dst_local].type;
        LLVMTypeRef dt = LLVMVectorType(simd_elem_ll_type(cg, dty->inner), (unsigned)dty->array_len);
        LLVMValueRef v = load_path(cg, fn, slots, &in->src_path, ll_fn);
        LLVMValueRef res;
        if (is_float_mir_type(sty->inner))
            res = LLVMBuildFPExt(cg->builder, v, dt, "vfpext");
        else if (is_signed_mir_type(sty->inner))
            res = LLVMBuildSExt(cg->builder, v, dt, "vsext");
        else
            res = LLVMBuildZExt(cg->builder, v, dt, "vzext");
        LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
        return 1;
    }
    case MIR_OP_SIMD_NARROW: {
        const MirType *sty = fn->locals[in->src_path.root_local].type;
        const MirType *dty = fn->locals[in->dst_local].type;
        LLVMTypeRef dt = LLVMVectorType(simd_elem_ll_type(cg, dty->inner), (unsigned)dty->array_len);
        LLVMValueRef v = load_path(cg, fn, slots, &in->src_path, ll_fn);
        LLVMValueRef res;
        if (is_float_mir_type(dty->inner)) {
            res = LLVMBuildFPTrunc(cg->builder, v, dt, "vfptrunc");
        } else {
            unsigned __int128 lo = 0, hi = 0; int dsgn = 0;
            simd_type_minmax(dty->inner, &lo, &hi, &dsgn);
            int ssgn = is_signed_mir_type(sty->inner);
            unsigned lanes = (unsigned)dty->array_len;
            LLVMTypeRef src_et = LLVMGetElementType(LLVMTypeOf(v));
            if (in->int_imm == 1) {
                LLVMValueRef cl = simd_clamp_vec(cg, v, ssgn, lo, hi, dsgn);
                res = LLVMBuildTrunc(cg->builder, cl, dt, "vnarrow_sat");
            } else {
                if (!proved_tf) {
                    LLVMValueRef hi_v = simd_splat_ll(cg, simd_const_u128(src_et, hi, ssgn), lanes);
                    LLVMValueRef bad_hi = LLVMBuildICmp(cg->builder, ssgn ? LLVMIntSGT : LLVMIntUGT, v, hi_v, "nhi");
                    LLVMValueRef bad = bad_hi;
                    if (ssgn) {
                        LLVMValueRef lo_v = simd_splat_ll(cg, simd_const_u128(src_et, lo, 1), lanes);
                        LLVMValueRef bad_lo = LLVMBuildICmp(cg->builder, LLVMIntSLT, v, lo_v, "nlo");
                        bad = LLVMBuildOr(cg->builder, bad_lo, bad_hi, "nbad");
                    }
                    emit_trap_if(cg, ll_fn, simd_reduce_or_i1(cg, bad));
                }
                res = LLVMBuildTrunc(cg->builder, v, dt, "vnarrow");
            }
        }
        LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
        return 1;
    }
    case MIR_OP_SIMD_SHUFFLE: {
        LLVMValueRef v1 = load_path(cg, fn, slots, &in->src_path, ll_fn);
        LLVMValueRef v2 = in->has_src2_path ? load_path(cg, fn, slots, &in->src2_path, ll_fn)
                                            : LLVMGetUndef(LLVMTypeOf(v1));
        unsigned n = in->simd_lane_count;
        LLVMValueRef *mvals = calloc(n ? n : 1u, sizeof(*mvals));
        for (unsigned i = 0; i < n; ++i)
            mvals[i] = LLVMConstInt(cg->i32_ty, (uint64_t)in->simd_lanes[i], 0);
        LLVMValueRef mask = LLVMConstVector(mvals, n);
        free(mvals);
        LLVMBuildStore(cg->builder, LLVMBuildShuffleVector(cg->builder, v1, v2, mask, "vshuf"), slots[in->dst_local]);
        return 1;
    }
    case MIR_OP_SIMD_TBL: {
        const MirType *tbl_ty = fn->locals[in->src_path.root_local].type;
        const MirType *idx_ty = fn->locals[in->src2_path.root_local].type;
        LLVMValueRef tbl = load_path(cg, fn, slots, &in->src_path, ll_fn);
        LLVMValueRef idx = load_path(cg, fn, slots, &in->src2_path, ll_fn);
        LLVMBuildStore(cg->builder, simd_emit_tbl(cg, ll_fn, in, tbl_ty, tbl, idx_ty, idx), slots[in->dst_local]);
        return 1;
    }
    case MIR_OP_SIMD_GATHER: {
        const MirType *dty = fn->locals[in->dst_local].type;
        const MirType *ity = fn->locals[in->src2_path.root_local].type;
        unsigned lanes = (unsigned)dty->array_len;
        LLVMTypeRef et = simd_elem_ll_type(cg, dty->inner);
        LLVMTypeRef vt = LLVMVectorType(et, lanes);
        LLVMValueRef ptr = NULL, len = NULL;
        simd_extract_base_len(cg, fn, slots, &in->src_path, ll_fn, &ptr, &len);
        LLVMValueRef idx_v = load_path(cg, fn, slots, &in->src2_path, ll_fn);
        LLVMValueRef res = LLVMGetUndef(vt);
        int isgn = is_signed_mir_type(ity->inner);
        for (unsigned k = 0; k < lanes; ++k) {
            LLVMValueRef ki = LLVMConstInt(cg->i32_ty, k, 0);
            LLVMValueRef ix = coerce_val(cg, LLVMBuildExtractElement(cg->builder, idx_v, ki, "gix"), cg->i64_ty, isgn);
            if (!proved_tf) simd_check_slice_bounds(cg, ll_fn, ix, len, 1u);
            LLVMValueRef gep = LLVMBuildGEP2(cg->builder, et, ptr, &ix, 1, "g_p");
            LLVMValueRef el = LLVMBuildLoad2(cg->builder, et, gep, "g_el");
            res = LLVMBuildInsertElement(cg->builder, res, el, ki, "gres");
        }
        LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
        return 1;
    }
    case MIR_OP_SIMD_SCATTER: {
        const MirType *ity = fn->locals[in->src_path.root_local].type;
        const MirType *vty = fn->locals[in->src2_path.root_local].type;
        unsigned lanes = (unsigned)vty->array_len;
        LLVMTypeRef et = simd_elem_ll_type(cg, vty->inner);
        LLVMValueRef ptr = NULL, len = NULL;
        simd_extract_base_len(cg, fn, slots, &in->dst_path, ll_fn, &ptr, &len);
        LLVMValueRef idx_v = load_path(cg, fn, slots, &in->src_path, ll_fn);
        LLVMValueRef val_v = load_path(cg, fn, slots, &in->src2_path, ll_fn);
        int isgn = is_signed_mir_type(ity->inner);
        for (unsigned k = 0; k < lanes; ++k) {
            LLVMValueRef ki = LLVMConstInt(cg->i32_ty, k, 0);
            LLVMValueRef ix = coerce_val(cg, LLVMBuildExtractElement(cg->builder, idx_v, ki, "six"), cg->i64_ty, isgn);
            if (!proved_tf) simd_check_slice_bounds(cg, ll_fn, ix, len, 1u);
            LLVMValueRef gep = LLVMBuildGEP2(cg->builder, et, ptr, &ix, 1, "s_p");
            LLVMValueRef el = LLVMBuildExtractElement(cg->builder, val_v, ki, "s_el");
            LLVMBuildStore(cg->builder, el, gep);
        }
        return 1;
    }
    case MIR_OP_SIMD_REDUCE: {
        const MirType *sty = fn->locals[in->src_path.root_local].type;
        unsigned lanes = (unsigned)sty->array_len;
        LLVMValueRef v = load_path(cg, fn, slots, &in->src_path, ll_fn);
        LLVMTypeRef vt = LLVMTypeOf(v);
        LLVMValueRef res = NULL;
        switch ((MirSimdRedOp)in->sub_op) {
        case MIR_SIMD_RED_SUM:
            if (is_float_mir_type(sty->inner)) {
                /* Strict ordered float reduction: start = -0.0, NO reassoc flag! */
                LLVMTypeRef et = simd_elem_ll_type(cg, sty->inner);
                LLVMTypeRef tys[1] = { vt };
                unsigned id = LLVMLookupIntrinsicID("llvm.vector.reduce.fadd", sizeof("llvm.vector.reduce.fadd") - 1);
                LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
                LLVMValueRef neg0 = LLVMConstReal(et, -0.0);
                res = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn,
                                     (LLVMValueRef[]){ neg0, v }, 2, "vfsum");
            } else {
                LLVMTypeRef tys[1] = { vt };
                unsigned id = LLVMLookupIntrinsicID("llvm.vector.reduce.add", sizeof("llvm.vector.reduce.add") - 1);
                LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
                res = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn, &v, 1, "vsum");
            }
            break;
        case MIR_SIMD_RED_MAX: {
            const char *nm = is_float_mir_type(sty->inner) ? "llvm.vector.reduce.fmax"
                           : (is_signed_mir_type(sty->inner) ? "llvm.vector.reduce.smax" : "llvm.vector.reduce.umax");
            LLVMTypeRef tys[1] = { vt };
            unsigned id = LLVMLookupIntrinsicID(nm, strlen(nm));
            LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
            res = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn, &v, 1, "vmax");
            break;
        }
        case MIR_SIMD_RED_MIN: {
            const char *nm = is_float_mir_type(sty->inner) ? "llvm.vector.reduce.fmin"
                           : (is_signed_mir_type(sty->inner) ? "llvm.vector.reduce.smin" : "llvm.vector.reduce.umin");
            LLVMTypeRef tys[1] = { vt };
            unsigned id = LLVMLookupIntrinsicID(nm, strlen(nm));
            LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
            res = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn, &v, 1, "vmin");
            break;
        }
        case MIR_SIMD_RED_ANY:
            res = simd_reduce_or_i1(cg, v);
            break;
        case MIR_SIMD_RED_ALL: {
            LLVMTypeRef tys[1] = { vt };
            unsigned id = LLVMLookupIntrinsicID("llvm.vector.reduce.and", sizeof("llvm.vector.reduce.and") - 1);
            LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
            res = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn, &v, 1, "vall");
            break;
        }
        case MIR_SIMD_RED_BITS: {
            LLVMTypeRef it = LLVMIntTypeInContext(cg->ctx, lanes);
            res = LLVMBuildZExt(cg->builder, LLVMBuildBitCast(cg->builder, v, it, "mb"), cg->i64_ty, "mb64");
            break;
        }
        case MIR_SIMD_RED_COUNT: {
            LLVMTypeRef it = LLVMIntTypeInContext(cg->ctx, lanes);
            LLVMValueRef mb = LLVMBuildBitCast(cg->builder, v, it, "mb");
            LLVMTypeRef tys[1] = { it };
            unsigned id = LLVMLookupIntrinsicID("llvm.ctpop", sizeof("llvm.ctpop") - 1);
            LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
            LLVMValueRef pc = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn, &mb, 1, "mcnt");
            res = LLVMBuildZExt(cg->builder, pc, cg->i64_ty, "mcnt64");
            break;
        }
        case MIR_SIMD_RED_FIRST: {
            LLVMTypeRef it = LLVMIntTypeInContext(cg->ctx, lanes);
            LLVMValueRef mb = LLVMBuildBitCast(cg->builder, v, it, "mb");
            LLVMValueRef isz = LLVMBuildICmp(cg->builder, LLVMIntEQ, mb, LLVMConstInt(it, 0, 0), "misz");
            LLVMTypeRef tys[1] = { it };
            unsigned id = LLVMLookupIntrinsicID("llvm.cttz", sizeof("llvm.cttz") - 1);
            LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(cg->mod, id, tys, 1);
            LLVMValueRef tz = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ifn), ifn,
                                             (LLVMValueRef[]){ mb, LLVMConstInt(cg->i1_ty, 0, 0) }, 2, "mcttz");
            LLVMValueRef tz64 = LLVMBuildZExt(cg->builder, tz, cg->i64_ty, "mcttz64");
            res = LLVMBuildSelect(cg->builder, isz, LLVMConstInt(cg->i64_ty, (uint64_t)-1, 1), tz64, "mfirst");
            break;
        }
        }
        if (res && in->dst_local != MIR_NO_LOCAL) {
            LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
            if (LLVMTypeOf(res) != dt) res = coerce_val(cg, res, dt, 0);
            LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
        }
        return 1;
    }
    case MIR_OP_SIMD_UNZIP: {
        const MirType *dty = fn->locals[in->dst_local].type;
        unsigned lanes = (unsigned)dty->array_len;
        unsigned k = (in->int_imm == 3) ? 3u : 2u;
        unsigned comp = in->variant_index;
        LLVMTypeRef et = simd_elem_ll_type(cg, dty->inner);
        LLVMTypeRef big_vt = LLVMVectorType(et, lanes * k);
        LLVMValueRef ptr = NULL, len = NULL;
        simd_extract_base_len(cg, fn, slots, &in->src_path, ll_fn, &ptr, &len);
        LLVMValueRef off = coerce_val(cg, load_path(cg, fn, slots, &in->src2_path, ll_fn), cg->i64_ty, 1);
        if (!proved_tf) simd_check_slice_bounds(cg, ll_fn, off, len, (uint64_t)lanes * k);
        LLVMValueRef gep = LLVMBuildGEP2(cg->builder, et, ptr, &off, 1, "uz_p");
        LLVMValueRef ld = LLVMBuildLoad2(cg->builder, big_vt, gep, "uz_ld");
        LLVMSetAlignment(ld, 1);
        LLVMValueRef *mvals = calloc(lanes, sizeof(*mvals));
        for (unsigned i = 0; i < lanes; ++i)
            mvals[i] = LLVMConstInt(cg->i32_ty, comp + i * k, 0);
        LLVMValueRef sh = LLVMBuildShuffleVector(cg->builder, ld, LLVMGetUndef(big_vt),
                                                 LLVMConstVector(mvals, lanes), "uz_comp");
        free(mvals);
        LLVMBuildStore(cg->builder, sh, slots[in->dst_local]);
        return 1;
    }
    case MIR_OP_SIMD_TARGET_INTRIN: {
        LLVMValueRef res = simd_emit_target_intrin(cg, fn, slots, in, ll_fn, err_buf, err_cap);
        if (!res) return 0;
        if (in->dst_local != MIR_NO_LOCAL) LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
        return 1;
    }
    default:
        return 0;
    }
}
