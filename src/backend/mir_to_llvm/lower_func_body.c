#include "mir_to_llvm_internal.h"

static LLVMValueRef clamp_slice_bound(MirCodegen *cg, LLVMValueRef value, LLVMValueRef length, int unsigned_value) {
    LLVMValueRef zero = LLVMConstNull(cg->i64_ty);
    LLVMValueRef low = unsigned_value ? LLVMConstNull(cg->i1_ty) :
        LLVMBuildICmp(cg->builder, LLVMIntSLT, value, zero, "clamp_low");
    LLVMValueRef high = LLVMBuildICmp(cg->builder, unsigned_value ? LLVMIntUGT : LLVMIntSGT, value, length, "clamp_high");
    return LLVMBuildSelect(cg->builder, low, zero,
        LLVMBuildSelect(cg->builder, high, length, value, "clamp_max"), "clamp_min");
}

static LLVMValueRef slice_utf8_continuation(MirCodegen *cg, LLVMValueRef base, LLVMValueRef size,
                                           LLVMValueRef index) {
    LLVMValueRef interior = LLVMBuildAnd(cg->builder,
        LLVMBuildICmp(cg->builder, LLVMIntULT, index, size, "interior_lt_len"),
        LLVMBuildICmp(cg->builder, LLVMIntNE, index, LLVMConstNull(cg->i64_ty), "interior_nonzero"),
        "interior");
    LLVMValueRef address = LLVMBuildGEP2(cg->builder, cg->i8_ty, base, &index, 1, "boundary_byte");
    LLVMValueRef safe_address = LLVMBuildSelect(cg->builder, interior, address,
        make_const_cstr(cg, "", 0), "safe_boundary_byte");
    LLVMValueRef byte = LLVMBuildLoad2(cg->builder, cg->i8_ty, safe_address, "boundary");
    LLVMValueRef tag = LLVMBuildAnd(cg->builder, byte, LLVMConstInt(cg->i8_ty, 0xc0, 0), "utf8_tag");
    return LLVMBuildICmp(cg->builder, LLVMIntEQ, tag, LLVMConstInt(cg->i8_ty, 0x80, 0), "continuation");
}

static void emit_resolve_dyn_range(MirCodegen *cg, LLVMValueRef range_addr, const MirType *range_ty,
                                   LLVMValueRef length, int is_clamp, int is_vec,
                                   LLVMValueRef *lo_out, LLVMValueRef *hi_out,
                                   LLVMValueRef *step_out, LLVMValueRef *has_step_out,
                                   LLVMValueRef *invalid_out) {
    LLVMTypeRef rlt = wky_cg_lower_type(cg, range_ty);
    LLVMValueRef raw_s = LLVMBuildLoad2(cg->builder, cg->i64_ty,
        LLVMBuildStructGEP2(cg->builder, rlt, range_addr, 0, "rng_s_p"), "rng_s");
    LLVMValueRef raw_e = LLVMBuildLoad2(cg->builder, cg->i64_ty,
        LLVMBuildStructGEP2(cg->builder, rlt, range_addr, 1, "rng_e_p"), "rng_e");
    LLVMValueRef raw_step = LLVMBuildLoad2(cg->builder, cg->i64_ty,
        LLVMBuildStructGEP2(cg->builder, rlt, range_addr, 2, "rng_st_p"), "rng_st");
    LLVMValueRef flags = LLVMBuildLoad2(cg->builder, cg->i64_ty,
        LLVMBuildStructGEP2(cg->builder, rlt, range_addr, 3, "rng_f_p"), "rng_f");
    LLVMValueRef zero = LLVMConstNull(cg->i64_ty);
    LLVMValueRef one = LLVMConstInt(cg->i64_ty, 1, 0);
    LLVMValueRef has_s = LLVMBuildICmp(cg->builder, LLVMIntNE,
        LLVMBuildAnd(cg->builder, flags, LLVMConstInt(cg->i64_ty, MIR_SLICE_START, 0), ""), zero, "has_s");
    LLVMValueRef has_e = LLVMBuildICmp(cg->builder, LLVMIntNE,
        LLVMBuildAnd(cg->builder, flags, LLVMConstInt(cg->i64_ty, MIR_SLICE_END, 0), ""), zero, "has_e");
    LLVMValueRef s_rel = LLVMBuildAnd(cg->builder, has_s, LLVMBuildICmp(cg->builder, LLVMIntNE,
        LLVMBuildAnd(cg->builder, flags, LLVMConstInt(cg->i64_ty, MIR_SLICE_START_FROM_END, 0), ""), zero, ""), "s_rel");
    LLVMValueRef e_rel = LLVMBuildAnd(cg->builder, has_e, LLVMBuildICmp(cg->builder, LLVMIntNE,
        LLVMBuildAnd(cg->builder, flags, LLVMConstInt(cg->i64_ty, MIR_SLICE_END_FROM_END, 0), ""), zero, ""), "e_rel");
    LLVMValueRef is_inc = LLVMBuildAnd(cg->builder, has_e, LLVMBuildICmp(cg->builder, LLVMIntNE,
        LLVMBuildAnd(cg->builder, flags, LLVMConstInt(cg->i64_ty, MIR_SLICE_INCLUSIVE, 0), ""), zero, ""), "is_inc");
    LLVMValueRef is_cnt = LLVMBuildAnd(cg->builder, has_e, LLVMBuildICmp(cg->builder, LLVMIntNE,
        LLVMBuildAnd(cg->builder, flags, LLVMConstInt(cg->i64_ty, MIR_SLICE_COUNT, 0), ""), zero, ""), "is_cnt");
    LLVMValueRef has_step = LLVMBuildICmp(cg->builder, LLVMIntNE,
        LLVMBuildAnd(cg->builder, flags, LLVMConstInt(cg->i64_ty, MIR_SLICE_STEP, 0), ""), zero, "has_step");
    LLVMValueRef u_lo = LLVMBuildAnd(cg->builder, has_s, LLVMBuildICmp(cg->builder, LLVMIntNE,
        LLVMBuildAnd(cg->builder, flags, LLVMConstInt(cg->i64_ty, MIR_SLICE_UNSIGNED_START, 0), ""), zero, ""), "u_lo");
    LLVMValueRef u_hi = LLVMBuildAnd(cg->builder, has_e, LLVMBuildICmp(cg->builder, LLVMIntNE,
        LLVMBuildAnd(cg->builder, flags, LLVMConstInt(cg->i64_ty, MIR_SLICE_UNSIGNED_END, 0), ""), zero, ""), "u_hi");

    LLVMValueRef lo = LLVMBuildSelect(cg->builder, has_s, raw_s, zero, "lo0");
    LLVMValueRef hi = LLVMBuildSelect(cg->builder, has_e, raw_e, length, "hi0");
    LLVMValueRef invalid = LLVMConstNull(cg->i1_ty);

    LLVMValueRef s_rel_oob = LLVMBuildAnd(cg->builder, s_rel,
        LLVMBuildICmp(cg->builder, LLVMIntUGT, lo, length, ""), "s_rel_oob");
    LLVMValueRef s_cl_u = clamp_slice_bound(cg, lo, length, 1);
    LLVMValueRef s_cl_s = clamp_slice_bound(cg, lo, length, 0);
    LLVMValueRef s_off = is_clamp ? LLVMBuildSelect(cg->builder, u_lo, s_cl_u, s_cl_s, "s_off") : lo;
    lo = LLVMBuildSelect(cg->builder, s_rel, LLVMBuildSub(cg->builder, length, s_off, ""), lo, "lo_abs");
    u_lo = LLVMBuildAnd(cg->builder, u_lo, LLVMBuildNot(cg->builder, s_rel, ""), "u_lo_abs");

    LLVMValueRef e_rel_oob = LLVMBuildAnd(cg->builder, e_rel,
        LLVMBuildICmp(cg->builder, LLVMIntUGT, hi, length, ""), "e_rel_oob");
    invalid = LLVMBuildOr(cg->builder, s_rel_oob, e_rel_oob, "rel_oob");
    LLVMValueRef e_sub = LLVMBuildSub(cg->builder, length, hi, "e_sub");
    if (is_clamp) {
        LLVMValueRef e_neg = LLVMBuildAnd(cg->builder, LLVMBuildNot(cg->builder, u_hi, ""),
            LLVMBuildICmp(cg->builder, LLVMIntSLT, hi, zero, ""), "e_neg");
        LLVMValueRef e_abv = LLVMBuildSelect(cg->builder, u_hi,
            LLVMBuildICmp(cg->builder, LLVMIntUGT, hi, length, ""),
            LLVMBuildICmp(cg->builder, LLVMIntSGT, hi, length, ""), "e_abv");
        LLVMValueRef e_cl = LLVMBuildSelect(cg->builder, e_neg, length,
            LLVMBuildSelect(cg->builder, e_abv, LLVMConstAllOnes(cg->i64_ty), e_sub, ""), "e_cl");
        hi = LLVMBuildSelect(cg->builder, e_rel, e_cl, hi, "hi_abs");
    } else {
        hi = LLVMBuildSelect(cg->builder, e_rel, e_sub, hi, "hi_abs");
    }
    u_hi = LLVMBuildAnd(cg->builder, u_hi, LLVMBuildNot(cg->builder, e_rel, ""), "u_hi_abs");

    if (is_clamp) {
        LLVMValueRef lo_u = clamp_slice_bound(cg, lo, length, 1);
        LLVMValueRef lo_s = clamp_slice_bound(cg, lo, length, 0);
        lo = LLVMBuildSelect(cg->builder, u_lo, lo_u, lo_s, "lo_cl");
        LLVMValueRef avail = LLVMBuildSub(cg->builder, length, lo, "avail");
        LLVMValueRef c_u = clamp_slice_bound(cg, hi, avail, 1);
        LLVMValueRef c_s = clamp_slice_bound(cg, hi, avail, 0);
        LLVMValueRef hi_cnt = LLVMBuildAdd(cg->builder, lo,
            LLVMBuildSelect(cg->builder, u_hi, c_u, c_s, ""), "hi_cnt");
        LLVMValueRef below = LLVMBuildSelect(cg->builder, u_hi,
            LLVMBuildICmp(cg->builder, LLVMIntULT, hi, length, ""),
            LLVMBuildICmp(cg->builder, LLVMIntSLT, hi, length, ""), "below");
        LLVMValueRef hi_adj = LLVMBuildSelect(cg->builder,
            LLVMBuildAnd(cg->builder, is_inc, below, ""), LLVMBuildAdd(cg->builder, hi, one, ""), hi, "hi_adj");
        LLVMValueRef h_u = clamp_slice_bound(cg, hi_adj, length, 1);
        LLVMValueRef h_s = clamp_slice_bound(cg, hi_adj, length, 0);
        LLVMValueRef hi_rng = LLVMBuildSelect(cg->builder, u_hi, h_u, h_s, "hi_rng");
        hi_rng = LLVMBuildSelect(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntULT, hi_rng, lo, ""), lo, hi_rng, "hi_rng_m");
        hi = LLVMBuildSelect(cg->builder, is_cnt, hi_cnt, hi_rng, "hi_cl");
        invalid = LLVMConstNull(cg->i1_ty);
    } else {
        LLVMValueRef bad_s = LLVMBuildICmp(cg->builder, LLVMIntUGT, lo, length, "bad_s");
        LLVMValueRef avail = LLVMBuildSub(cg->builder, length, lo, "avail");
        LLVMValueRef cnt_bad = LLVMBuildICmp(cg->builder, LLVMIntUGT, hi, avail, "cnt_bad");
        LLVMValueRef inc_bad = LLVMBuildOr(cg->builder,
            LLVMBuildICmp(cg->builder, LLVMIntUGE, hi, length, ""),
            LLVMBuildICmp(cg->builder, LLVMIntUGT, lo, hi, ""), "inc_bad");
        LLVMValueRef exc_bad = LLVMBuildOr(cg->builder,
            LLVMBuildICmp(cg->builder, LLVMIntUGT, hi, length, ""),
            LLVMBuildICmp(cg->builder, LLVMIntUGT, lo, hi, ""), "exc_bad");
        LLVMValueRef hi_bad = LLVMBuildSelect(cg->builder, is_cnt, cnt_bad,
            LLVMBuildSelect(cg->builder, is_inc, inc_bad, exc_bad, ""), "hi_bad");
        LLVMValueRef hi_val = LLVMBuildSelect(cg->builder, is_cnt, LLVMBuildAdd(cg->builder, lo, hi, ""),
            LLVMBuildSelect(cg->builder, is_inc, LLVMBuildAdd(cg->builder, hi, one, ""), hi, ""), "hi_val");
        hi = hi_val;
        invalid = LLVMBuildOr(cg->builder, invalid, LLVMBuildOr(cg->builder, bad_s, hi_bad, ""), "bad_rng");
    }
    if (is_vec == 1) {
        LLVMValueRef bad_step = LLVMBuildAnd(cg->builder, has_step,
            LLVMBuildICmp(cg->builder, LLVMIntNE, raw_step, one, ""), "vec_step_bad");
        invalid = LLVMBuildOr(cg->builder, invalid, bad_step, "vec_step_inv");
    } else if (is_vec == 2) {
        LLVMValueRef zero_step = LLVMBuildAnd(cg->builder, has_step,
            LLVMBuildICmp(cg->builder, LLVMIntEQ, raw_step, zero, ""), "drain_step_zero");
        invalid = LLVMBuildOr(cg->builder, invalid, zero_step, "drain_step_inv");
    }
    *lo_out = lo;
    *hi_out = hi;
    *step_out = raw_step;
    *has_step_out = has_step;
    *invalid_out = invalid;
}

static void lower_slice_sub(MirCodegen *cg, const MirFunc *fn, LLVMValueRef ll_fn,
                            LLVMValueRef *slots, const MirInst *in, int proved, int unchecked) {
    const MirType *source = NULL;
    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &source, ll_fn);
    LLVMValueRef pointer = NULL, length = NULL;
    if (source && source->kind == MIR_TY_VIEW_REF && source->inner &&
        source->inner->kind == MIR_TY_RAW_PTR) {
        addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "slice_ref");
        source = source->inner;
    }
    if (source && source->kind == MIR_TY_RAW_PTR) {
        pointer = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "slice_raw");
        length = LLVMConstInt(cg->i64_ty, INT64_MAX, 0);
    } else {
        extract_slice_ptr_len(cg, addr, source, &pointer, &length);
    }

    unsigned flags = (unsigned)in->int_imm;
    LLVMValueRef zero = LLVMConstNull(cg->i64_ty);
    LLVMValueRef one = LLVMConstInt(cg->i64_ty, 1, 0);
    LLVMValueRef lo = NULL, hi = NULL, invalid = LLVMConstNull(cg->i1_ty);
    LLVMValueRef dyn_unexpected_step = LLVMConstNull(cg->i1_ty);
    if (flags & MIR_SLICE_DYN_RANGE) {
        const MirType *rty = NULL;
        LLVMValueRef raddr = resolve_path_addr(cg, fn, slots, &in->src2_path, &rty, ll_fn);
        LLVMValueRef dyn_step = NULL, has_dyn_step = NULL;
        emit_resolve_dyn_range(cg, raddr, rty, length, (flags & MIR_SLICE_CLAMP) != 0, 0,
                               &lo, &hi, &dyn_step, &has_dyn_step, &invalid);
        if (!(flags & MIR_SLICE_STEP)) {
            dyn_unexpected_step = LLVMBuildAnd(cg->builder, has_dyn_step,
                LLVMBuildICmp(cg->builder, LLVMIntNE, dyn_step, one, "dyn_step_ne1"), "dyn_unexpected_step");
            invalid = LLVMBuildOr(cg->builder, invalid, dyn_unexpected_step, "dyn_inv_step");
        }
    } else {
        int unsigned_lo = (flags & MIR_SLICE_UNSIGNED_START) != 0;
        int unsigned_hi = (flags & MIR_SLICE_UNSIGNED_END) != 0;
        lo = flags & MIR_SLICE_START ? load_path(cg, fn, slots, &in->src2_path, ll_fn) : zero;
        hi = flags & MIR_SLICE_END ? load_path(cg, fn, slots, &in->args[0].path, ll_fn) : length;
        if (flags & MIR_SLICE_START_FROM_END) {
            invalid = LLVMBuildICmp(cg->builder, LLVMIntUGT, lo, length, "start_offset_oob");
            LLVMValueRef offset = flags & MIR_SLICE_CLAMP ? clamp_slice_bound(cg, lo, length, unsigned_lo) : lo;
            lo = LLVMBuildSub(cg->builder, length, offset, "start_from_end");
            unsigned_lo = 0;
        }
        if (flags & MIR_SLICE_END_FROM_END) {
            invalid = LLVMBuildOr(cg->builder, invalid,
                LLVMBuildICmp(cg->builder, LLVMIntUGT, hi, length, "end_offset_oob"), "offset_oob");
            if (flags & MIR_SLICE_CLAMP) {
                LLVMValueRef negative = unsigned_hi ? LLVMConstNull(cg->i1_ty) :
                    LLVMBuildICmp(cg->builder, LLVMIntSLT, hi, zero, "negative_end_offset");
                LLVMValueRef above = LLVMBuildICmp(cg->builder, unsigned_hi ? LLVMIntUGT : LLVMIntSGT, hi, length, "large_end_offset");
                hi = LLVMBuildSelect(cg->builder, negative, length,
                    LLVMBuildSelect(cg->builder, above, LLVMConstAllOnes(cg->i64_ty),
                        LLVMBuildSub(cg->builder, length, hi, "end_from_end"), "end_above_clamp"),
                    "end_below_clamp");
            } else {
                hi = LLVMBuildSub(cg->builder, length, hi, "end_from_end");
            }
            unsigned_hi = 0;
        }

        if (flags & MIR_SLICE_CLAMP) {
            lo = clamp_slice_bound(cg, lo, length, unsigned_lo);
            if (flags & MIR_SLICE_COUNT) {
                LLVMValueRef available = LLVMBuildSub(cg->builder, length, lo, "available");
                hi = LLVMBuildAdd(cg->builder, lo, clamp_slice_bound(cg, hi, available, unsigned_hi), "end_clamp_count");
            } else {
                if ((flags & (MIR_SLICE_INCLUSIVE | MIR_SLICE_END)) == (MIR_SLICE_INCLUSIVE | MIR_SLICE_END)) {
                    LLVMValueRef below_limit = LLVMBuildICmp(cg->builder, unsigned_hi ? LLVMIntULT : LLVMIntSLT,
                                                             hi, length, "clamp_can_increment");
                    hi = LLVMBuildSelect(cg->builder, below_limit, LLVMBuildAdd(cg->builder, hi, one, "inclusive"), hi, "clamp_inclusive");
                }
                hi = clamp_slice_bound(cg, hi, length, unsigned_hi);
                hi = LLVMBuildSelect(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntULT, hi, lo, "reversed"),
                                     lo, hi, "clamped_end");
            }
            invalid = LLVMConstNull(cg->i1_ty);
        } else {
            LLVMValueRef bad_start = LLVMBuildICmp(cg->builder, LLVMIntUGT, lo, length, "start_oob");
            invalid = LLVMBuildOr(cg->builder, invalid, bad_start, "bad_start");
            if (flags & MIR_SLICE_COUNT) {
                LLVMValueRef available = LLVMBuildSub(cg->builder, length, lo, "available");
                LLVMValueRef bad_count = LLVMBuildICmp(cg->builder, LLVMIntUGT, hi, available, "count_oob");
                invalid = LLVMBuildOr(cg->builder, invalid, bad_count, "bad_count");
                hi = LLVMBuildAdd(cg->builder, lo, hi, "end_from_count");
            } else {
                int inclusive = (flags & (MIR_SLICE_INCLUSIVE | MIR_SLICE_END)) ==
                                (MIR_SLICE_INCLUSIVE | MIR_SLICE_END);
                LLVMValueRef bad_end = LLVMBuildICmp(cg->builder, inclusive ? LLVMIntUGE : LLVMIntUGT, hi, length, "end_oob");
                invalid = LLVMBuildOr(cg->builder, invalid, bad_end, "bad_end");
                invalid = LLVMBuildOr(cg->builder, invalid,
                    LLVMBuildICmp(cg->builder, LLVMIntUGT, lo, hi, "reversed"), "invalid_range");
                if (inclusive) hi = LLVMBuildAdd(cg->builder, hi, one, "inclusive_end");
            }
        }
    }
    LLVMValueRef size = LLVMBuildSub(cg->builder, hi, lo, "subslice_len");
    if (in->cast_type)
        invalid = LLVMBuildOr(cg->builder, invalid,
            LLVMBuildICmp(cg->builder, LLVMIntNE, size,
                LLVMConstInt(cg->i64_ty, in->cast_type->array_len, 0), "range_length_mismatch"),
            "invalid_exact_range");
    if (flags & MIR_SLICE_UTF8) {
        LLVMValueRef bad = slice_utf8_continuation(cg, pointer, length, lo);
        if (!(flags & MIR_SLICE_ELEMENT))
            bad = LLVMBuildOr(cg->builder, bad, slice_utf8_continuation(cg, pointer, length, hi), "bad_utf8_bounds");
        invalid = LLVMBuildOr(cg->builder, invalid, bad, "invalid_text_range");
    }

    LLVMValueRef step = NULL;
    if (flags & MIR_SLICE_STEP) {
        step = load_path(cg, fn, slots, &in->args[in->arg_count - 1].path, ll_fn);
        invalid = LLVMBuildOr(cg->builder, invalid,
            LLVMBuildICmp(cg->builder, LLVMIntEQ, step, zero, "zero_step"), "invalid_stride");
    }
    const MirType *dst = fn->locals[in->dst_local].type;
    int optional = (flags & MIR_SLICE_OPTION) != 0;
    const MirType *slice = optional ? dst->inner : dst;
    if (!optional && !proved && (in->cast_type || (flags & (MIR_SLICE_UTF8 | MIR_SLICE_WRITE_TARGET | MIR_SLICE_STEP)) ||
        (!unchecked && cg->mir->bounds_check_mode >= 0))) {
        if (flags & MIR_SLICE_DYN_RANGE && !(flags & MIR_SLICE_STEP))
            emit_trap_if_site_msg(cg, ll_fn, dyn_unexpected_step, NULL,
                "Whisky: trap: contiguous slice range requires step == 1; use s[r step k] for stride<T>\n");
        emit_trap_if_site_msg(cg, ll_fn, invalid, NULL, (flags & MIR_SLICE_UTF8)
            ? "Whisky: trap: str range must be in bounds and end at UTF-8 character boundaries\n"
            : step ? "Whisky: trap: invalid strided range or zero step\n"
            : in->cast_type ? "Whisky: trap: slice range out of bounds or wrong SIMD length\n"
                            : "Whisky: trap: slice range out of bounds\n");
    }
    if (step) {
        LLVMValueRef nonempty = LLVMBuildICmp(cg->builder, LLVMIntNE, size, zero, "stride_nonempty");
        LLVMValueRef negative = LLVMBuildICmp(cg->builder, LLVMIntSLT, step, zero, "negative_step");
        LLVMValueRef backward = LLVMBuildAnd(cg->builder, negative, nonempty, "stride_backward");
        lo = LLVMBuildSelect(cg->builder, backward, LLVMBuildSub(cg->builder, hi, one, "last"), lo, "stride_start");
        LLVMValueRef magnitude = LLVMBuildSelect(cg->builder, negative,
            LLVMBuildSub(cg->builder, zero, step, "negated_step"), step, "step_magnitude");
        if (optional)
            magnitude = LLVMBuildSelect(cg->builder, invalid, one, magnitude, "safe_step");
        LLVMValueRef count = LLVMBuildAdd(cg->builder, one, LLVMBuildUDiv(cg->builder,
            LLVMBuildSub(cg->builder, size, one, "span_minus_one"), magnitude, "whole_steps"), "stepped_length");
        size = LLVMBuildSelect(cg->builder, nonempty, count, zero, "stride_length");
    }
    LLVMTypeRef elem = wky_cg_lower_type(cg, slice->inner);
    LLVMValueRef start = (proved && !optional)
        ? LLVMBuildInBoundsGEP2(cg->builder, elem, pointer, &lo, 1, "subslice_start")
        : LLVMBuildGEP2(cg->builder, elem, pointer, &lo, 1, "subslice_start");
    LLVMValueRef view = start;
    if (!(flags & MIR_SLICE_ELEMENT)) {
        view = LLVMConstNull(step ? wky_cg_stride_type(cg) : wky_cg_slice_type(cg));
        view = LLVMBuildInsertValue(cg->builder, view, start, 0, "with_pointer");
        view = LLVMBuildInsertValue(cg->builder, view, size, 1, "with_length");
        if (step) view = LLVMBuildInsertValue(cg->builder, view, step, 2, "with_step");
    }
    if (optional) {
        LLVMTypeRef opt_ty = wky_cg_lower_type(cg, dst);
        LLVMValueRef payload = LLVMBuildSelect(cg->builder, invalid, LLVMConstNull(LLVMTypeOf(view)),
                                               view, "checked_slice");
        LLVMValueRef result = LLVMConstNull(opt_ty);
        result = LLVMBuildInsertValue(cg->builder, result, LLVMBuildNot(cg->builder, invalid, "present"), 0, "with_tag");
        view = LLVMBuildInsertValue(cg->builder, result, payload, 1, "with_payload");
    }
    LLVMBuildStore(cg->builder, view, slots[in->dst_local]);
}

static void emit_box_lambda_trampolines(MirCodegen *cg, const MirType *box_ty,
                                        const MirType *src_ty, const char *call_name,
                                        const char *drop_name, int is_plain_fn,
                                        LLVMValueRef *out_call_fn, LLVMValueRef *out_drop_fn) {
    LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(cg->builder);
    int consume_once = (box_ty->lambda_kind == 2);
    const MirStruct *ls = (!is_plain_fn && src_ty && src_ty->kind == MIR_TY_STRUCT)
                              ? mir_find_struct(cg->mir, src_ty->name) : NULL;
    int has_env = (ls && ls->field_count > 0);
    const MirFunc *target_fn = is_plain_fn
                                   ? mir_find_func(cg->mir, drop_name)
                                   : (ls ? mir_find_func(cg->mir, ls->lambda_call_fn) : NULL);
    const char *actual_call_name = call_name;
    char once_buf[192];
    if (consume_once && ls && ls->lambda_kind < 2 && has_env) {
        snprintf(once_buf, sizeof(once_buf), "%s_once", call_name);
        actual_call_name = arena_strdup(cg->arena, once_buf);
    }

    LLVMValueRef drop_fn = NULL;
    if (has_env && drop_name) {
        drop_fn = LLVMGetNamedFunction(cg->mod, drop_name);
        if (!drop_fn) {
            LLVMTypeRef dft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), &cg->ptr_ty, 1, 0);
            drop_fn = LLVMAddFunction(cg->mod, drop_name, dft);
            LLVMSetLinkage(drop_fn, LLVMInternalLinkage);
            LLVMBasicBlockRef dbb = LLVMAppendBasicBlockInContext(cg->ctx, drop_fn, "entry");
            LLVMPositionBuilderAtEnd(cg->builder, dbb);
            emit_drop_value(cg, drop_fn, LLVMGetParam(drop_fn, 0), src_ty, 0);
            LLVMBuildRetVoid(cg->builder);
        }
    }

    LLVMValueRef tramp = LLVMGetNamedFunction(cg->mod, actual_call_name);
    if (!tramp && target_fn) {
        int sret = wky_cg_return_via_sret_type(cg, box_ty->cb_ret, 0, 0, NULL);
        LLVMTypeRef ret_lt = sret ? LLVMVoidTypeInContext(cg->ctx) : wky_cg_lower_type(cg, box_ty->cb_ret);
        uint32_t pc = box_ty->cb_param_count;
        uint32_t tpc = pc + 1u + (sret ? 1u : 0u);
        LLVMTypeRef *pts = arena_alloc(cg->arena, sizeof(*pts) * tpc);
        uint32_t idx = 0;
        if (sret) pts[idx++] = cg->ptr_ty;
        pts[idx++] = cg->ptr_ty;
        for (uint32_t i = 0; i < pc; ++i) {
            pts[idx++] = wky_cg_pass_by_ptr(cg, box_ty->cb_params[i].type, box_ty->cb_params[i].mode)
                             ? cg->ptr_ty : wky_cg_lower_type(cg, box_ty->cb_params[i].type);
        }
        LLVMTypeRef tft = LLVMFunctionType(ret_lt, pts, tpc, 0);
        tramp = LLVMAddFunction(cg->mod, actual_call_name, tft);
        LLVMSetLinkage(tramp, LLVMInternalLinkage);
        LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(cg->ctx, tramp, "entry");
        LLVMPositionBuilderAtEnd(cg->builder, entry);
        LLVMValueRef sret_arg = sret ? LLVMGetParam(tramp, 0) : NULL;
        LLVMValueRef env_arg = LLVMGetParam(tramp, sret ? 1u : 0u);
        LLVMValueRef target_ll = LLVMGetNamedFunction(cg->mod, target_fn->name);
        uint32_t self_off = (has_env || (ls && ls->lambda_kind == 2)) ? 1u : 0u;
        uint32_t c_sret = wky_cg_return_via_sret(cg, target_fn);
        uint32_t call_ac = pc + self_off + (c_sret ? 1u : 0u);
        LLVMValueRef *cargs = call_ac ? arena_alloc(cg->arena, sizeof(*cargs) * call_ac) : NULL;
        uint32_t ci = 0;
        if (c_sret) cargs[ci++] = sret_arg;
        if (self_off) {
            LLVMTypeRef slt = wky_cg_lower_type(cg, src_ty);
            LLVMValueRef self_ptr = NULL;
            if (has_env) {
                self_ptr = env_arg;
                if (consume_once && ls->lambda_kind == 2) {
                    LLVMValueRef tmp_self = build_entry_alloca(cg, tramp, slt, src_ty, "once_self");
                    emit_copy_slot(cg, tmp_self, env_arg, slt);
                    self_ptr = tmp_self;
                }
            } else {
                self_ptr = build_entry_alloca(cg, tramp, slt, src_ty, "once_self");
                LLVMBuildStore(cg->builder, LLVMConstNull(slt), self_ptr);
            }
            if (wky_cg_pass_by_ptr(cg, target_fn->params[0].type, target_fn->params[0].mode))
                cargs[ci++] = self_ptr;
            else
                cargs[ci++] = LLVMBuildLoad2(cg->builder, slt, self_ptr, "self_val");
        }
        for (uint32_t i = 0; i < pc; ++i) {
            LLVMValueRef pv = LLVMGetParam(tramp, (sret ? 2u : 1u) + i);
            uint32_t tp_i = i + self_off;
            int tramp_ptr = wky_cg_pass_by_ptr(cg, box_ty->cb_params[i].type, box_ty->cb_params[i].mode);
            int callee_ptr = (tp_i < target_fn->param_count) &&
                             wky_cg_pass_by_ptr(cg, target_fn->params[tp_i].type, target_fn->params[tp_i].mode);
            if (tramp_ptr && !callee_ptr)
                pv = LLVMBuildLoad2(cg->builder, wky_cg_lower_type(cg, box_ty->cb_params[i].type), pv, "arg_v");
            cargs[ci++] = pv;
        }
        LLVMValueRef cr = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(target_ll),
                                         target_ll, cargs, call_ac, "");
        if (has_env && consume_once) {
            if (ls->lambda_kind < 2 && drop_fn) {
                LLVMTypeRef dft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), &cg->ptr_ty, 1, 0);
                LLVMBuildCall2(cg->builder, dft, drop_fn, &env_arg, 1, "");
            }
            LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->free_fn), cg->free_fn, &env_arg, 1, "");
        }
        if (sret || LLVMGetTypeKind(ret_lt) == LLVMVoidTypeKind) LLVMBuildRetVoid(cg->builder);
        else LLVMBuildRet(cg->builder, cr);
    }

    if (saved_bb) LLVMPositionBuilderAtEnd(cg->builder, saved_bb);
    *out_call_fn = tramp;
    *out_drop_fn = drop_fn;
}

static void emit_drop_range(MirCodegen *cg, LLVMValueRef ll_fn, LLVMValueRef base_ptr,
                            const MirType *elem_ty, LLVMValueRef lo, LLVMValueRef hi) {
    if (!elem_ty || !mir_type_has_heap_drop(cg->mir, elem_ty)) return;
    LLVMTypeRef et = wky_cg_lower_type(cg, elem_ty);
    LLVMValueRef idx_slot = build_entry_alloca(cg, ll_fn, cg->i64_ty, NULL, "rdrop_i");
    LLVMBuildStore(cg->builder, lo, idx_slot);
    LLVMBasicBlockRef hdr = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "rdrop_hdr");
    LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "rdrop_body");
    LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "rdrop_done");
    LLVMBuildBr(cg->builder, hdr);
    LLVMPositionBuilderAtEnd(cg->builder, hdr);
    LLVMValueRef iv = LLVMBuildLoad2(cg->builder, cg->i64_ty, idx_slot, "ri");
    LLVMBuildCondBr(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntULT, iv, hi, "rmore"), body, done);
    LLVMPositionBuilderAtEnd(cg->builder, body);
    LLVMValueRef ep = LLVMBuildGEP2(cg->builder, et, base_ptr, &iv, 1, "rdrop_el");
    emit_drop_value(cg, ll_fn, ep, elem_ty, 0);
    LLVMBuildStore(cg->builder, LLVMBuildAdd(cg->builder, iv, LLVMConstInt(cg->i64_ty, 1, 0), "ri1"), idx_slot);
    LLVMBuildBr(cg->builder, hdr);
    LLVMPositionBuilderAtEnd(cg->builder, done);
}

static void emit_consume_moved_seq(MirCodegen *cg, LLVMValueRef seq_addr, const MirType *seq_ty,
                                   int is_element) {
    if (!seq_ty) return;
    if (!is_element && seq_ty->kind == MIR_TY_VEC) {
        LLVMTypeRef vt = wky_cg_vec_type(cg);
        LLVMValueRef dp = LLVMBuildStructGEP2(cg->builder, vt, seq_addr, 0, "mv_vdp");
        LLVMValueRef data = LLVMBuildLoad2(cg->builder, cg->ptr_ty, dp, "mv_vdata");
        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->free_fn), cg->free_fn, &data, 1, "");
        emit_zero_slot(cg, seq_addr, vt);
    } else {
        emit_zero_slot(cg, seq_addr, wky_cg_lower_type(cg, seq_ty));
    }
}

static void lower_slice_write(MirCodegen *cg, const MirFunc *fn, LLVMValueRef ll_fn,
                              LLVMValueRef *slots, const MirInst *in, int proved_tf) {
    const MirType *dst_type = NULL;
    LLVMValueRef dst_addr = resolve_path_addr(cg, fn, slots, &in->dst_path, &dst_type, ll_fn);
    LLVMValueRef dst = NULL, length = NULL, dst_stride = NULL;
    extract_slice_ptr_len_stride(cg, dst_addr, dst_type, &dst, &length, &dst_stride);
    if (in->op == MIR_OP_SLICE_SORT) {
        const MirType *element = dst_type->inner;
        unsigned kind = is_float_mir_type(element) ? 2 : is_signed_mir_type(element) ? 1 :
                        element->kind == MIR_TY_BOOL ? 3 : 0;
        LLVMTypeRef params[] = {cg->ptr_ty, cg->i64_ty, cg->i32_ty, cg->i32_ty};
        LLVMValueRef args[] = {dst, length, LLVMConstInt(cg->i32_ty, wky_cg_type_size(cg, element), 0),
                              LLVMConstInt(cg->i32_ty, kind, 0)};
        LLVMTypeRef result = LLVMVoidTypeInContext(cg->ctx);
        LLVMValueRef sort = get_rt_conc_fn(cg, "__wky_slice_sort", result, params, 4);
        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(sort), sort, args, 4, "");
        return;
    }
    if (in->op == MIR_OP_SLICE_COPY) {
        const MirType *src_type = NULL;
        LLVMValueRef src_addr = resolve_path_addr(cg, fn, slots, &in->src_path, &src_type, ll_fn);
        LLVMValueRef src = NULL, src_length = NULL;
        extract_slice_ptr_len(cg, src_addr, src_type, &src, &src_length);
        int non_copy = dst_type && dst_type->inner && !mir_type_is_copy(cg->mir, dst_type->inner);
        LLVMValueRef unequal = LLVMBuildICmp(cg->builder, LLVMIntNE, length, src_length, "unequal");
        if (in->dst_local != MIR_NO_LOCAL) {
            LLVMTypeRef opt_ty = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
            LLVMBasicBlockRef do_copy = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "try_copy_ok");
            LLVMBasicBlockRef bad_copy = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "try_copy_none");
            LLVMBasicBlockRef done_copy = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "try_copy_done");
            LLVMBuildCondBr(cg->builder, unequal, bad_copy, do_copy);
            LLVMPositionBuilderAtEnd(cg->builder, do_copy);
            if (non_copy)
                emit_drop_range(cg, ll_fn, dst, dst_type->inner, LLVMConstNull(cg->i64_ty), length);
            LLVMValueRef bytes = LLVMBuildMul(cg->builder, length,
                LLVMConstInt(cg->i64_ty, wky_cg_type_size(cg, dst_type->inner), 0), "copy_bytes");
            LLVMBuildMemMove(cg->builder, dst, 1, src, 1, bytes);
            if (non_copy) emit_consume_moved_seq(cg, src_addr, src_type, 0);
            LLVMValueRef ok_opt = LLVMBuildInsertValue(cg->builder,
                LLVMBuildInsertValue(cg->builder, LLVMConstNull(opt_ty), LLVMConstInt(cg->i1_ty, 1, 0), 0, "tag"),
                length, 1, "copied_len");
            LLVMBuildStore(cg->builder, ok_opt, slots[in->dst_local]);
            LLVMBuildBr(cg->builder, done_copy);
            LLVMPositionBuilderAtEnd(cg->builder, bad_copy);
            if (non_copy && mir_type_has_heap_drop(cg->mir, src_type))
                emit_drop_value(cg, ll_fn, src_addr, src_type, 0);
            LLVMBuildStore(cg->builder, LLVMConstNull(opt_ty), slots[in->dst_local]);
            LLVMBuildBr(cg->builder, done_copy);
            LLVMPositionBuilderAtEnd(cg->builder, done_copy);
            return;
        }
        if (proved_tf) {
            (void)wky_mir_report_site(cg, fn->name, in->line, in->col, "bounds_check",
                                      "slice copy equal lengths", "discharged by MIR/SMT contract verification");
        } else {
            emit_trap_if_site_msg(cg, ll_fn, unequal, NULL, "Whisky: trap: slice copy requires equal lengths\n");
        }
        if (non_copy)
            emit_drop_range(cg, ll_fn, dst, dst_type->inner, LLVMConstNull(cg->i64_ty), length);
        LLVMValueRef bytes = LLVMBuildMul(cg->builder, length,
            LLVMConstInt(cg->i64_ty, wky_cg_type_size(cg, dst_type->inner), 0), "copy_bytes");
        LLVMBuildMemMove(cg->builder, dst, 1, src, 1, bytes);
        if (non_copy) emit_consume_moved_seq(cg, src_addr, src_type, 0);
        return;
    }

    LLVMTypeRef elem = wky_cg_lower_type(cg, dst_type->inner);
    LLVMValueRef value = load_path(cg, fn, slots, &in->src_path, ll_fn);
    if (dst_type->kind != MIR_TY_STRIDE) {
        uint64_t elem_bytes = wky_cg_type_size(cg, dst_type->inner);
        LLVMTypeKind ek = LLVMGetTypeKind(elem);
        if (elem_bytes == 1 && (ek == LLVMIntegerTypeKind)) {
            LLVMValueRef byte_v = (LLVMGetIntTypeWidth(elem) == 8)
                ? value : LLVMBuildZExt(cg->builder, value, cg->i8_ty, "fill_b");
            LLVMBuildMemSet(cg->builder, dst, byte_v, length, 1);
            return;
        }
        if (LLVMIsNull(value) && elem_bytes > 0) {
            LLVMValueRef nbytes = LLVMBuildMul(cg->builder, length,
                LLVMConstInt(cg->i64_ty, elem_bytes, 0), "fill_bytes");
            LLVMBuildMemSet(cg->builder, dst, LLVMConstNull(cg->i8_ty), nbytes, 1);
            return;
        }
        uint32_t vec_lanes = 0;
        if ((ek == LLVMIntegerTypeKind &&
             (LLVMGetIntTypeWidth(elem) == 16 || LLVMGetIntTypeWidth(elem) == 32 ||
              LLVMGetIntTypeWidth(elem) == 64)) ||
            ek == LLVMFloatTypeKind || ek == LLVMDoubleTypeKind) {
            if (elem_bytes > 0 && (16u % elem_bytes) == 0u)
                vec_lanes = (uint32_t)(16u / elem_bytes);
        }
        if (vec_lanes >= 2u) {
            LLVMTypeRef vec_ty = LLVMVectorType(elem, vec_lanes);
            LLVMValueRef splat = LLVMBuildInsertElement(cg->builder, LLVMGetUndef(vec_ty), value,
                                                        LLVMConstNull(cg->i32_ty), "fill_ins");
            LLVMValueRef zmask = LLVMConstNull(LLVMVectorType(cg->i32_ty, vec_lanes));
            splat = LLVMBuildShuffleVector(cg->builder, splat, LLVMGetUndef(vec_ty), zmask, "fill_splat");
            LLVMValueRef vec_len = LLVMBuildAnd(cg->builder, length,
                LLVMConstInt(cg->i64_ty, ~(uint64_t)(vec_lanes - 1u), 0), "fill_vlen");
            LLVMValueRef has_vec = LLVMBuildICmp(cg->builder, LLVMIntUGE, length,
                LLVMConstInt(cg->i64_ty, vec_lanes, 0), "fill_hasv");
            LLVMBasicBlockRef v_entry = LLVMGetInsertBlock(cg->builder);
            LLVMBasicBlockRef v_body = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "fill_vbody");
            LLVMBasicBlockRef t_head = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "fill_thead");
            LLVMBasicBlockRef t_body = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "fill_tbody");
            LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "fill_done");
            LLVMBuildCondBr(cg->builder, has_vec, v_body, t_head);

            LLVMPositionBuilderAtEnd(cg->builder, v_body);
            LLVMValueRef vi = LLVMBuildPhi(cg->builder, cg->i64_ty, "fill_vi");
            LLVMValueRef vptr = LLVMBuildGEP2(cg->builder, elem, dst, &vi, 1, "fill_vptr");
            LLVMValueRef vst = LLVMBuildStore(cg->builder, splat, vptr);
            LLVMSetAlignment(vst, 1);
            LLVMValueRef vnext = LLVMBuildAdd(cg->builder, vi,
                LLVMConstInt(cg->i64_ty, vec_lanes, 0), "fill_vnext");
            LLVMBuildCondBr(cg->builder,
                LLVMBuildICmp(cg->builder, LLVMIntULT, vnext, vec_len, "fill_vmore"), v_body, t_head);
            LLVMAddIncoming(vi, (LLVMValueRef[]){LLVMConstNull(cg->i64_ty), vnext},
                            (LLVMBasicBlockRef[]){v_entry, v_body}, 2);

            LLVMPositionBuilderAtEnd(cg->builder, t_head);
            LLVMValueRef ti_init = LLVMBuildPhi(cg->builder, cg->i64_ty, "fill_ti0");
            LLVMAddIncoming(ti_init, (LLVMValueRef[]){LLVMConstNull(cg->i64_ty), vec_len},
                            (LLVMBasicBlockRef[]){v_entry, v_body}, 2);
            LLVMBasicBlockRef t_cmp = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "fill_tcmp");
            LLVMBuildBr(cg->builder, t_cmp);
            LLVMPositionBuilderAtEnd(cg->builder, t_cmp);
            LLVMValueRef ti = LLVMBuildPhi(cg->builder, cg->i64_ty, "fill_ti");
            LLVMBuildCondBr(cg->builder,
                LLVMBuildICmp(cg->builder, LLVMIntULT, ti, length, "fill_tmore"), t_body, done);
            LLVMPositionBuilderAtEnd(cg->builder, t_body);
            LLVMValueRef tptr = LLVMBuildGEP2(cg->builder, elem, dst, &ti, 1, "fill_telem");
            LLVMBuildStore(cg->builder, value, tptr);
            LLVMValueRef tnext = LLVMBuildAdd(cg->builder, ti, LLVMConstInt(cg->i64_ty, 1, 0), "fill_tnext");
            LLVMBuildBr(cg->builder, t_cmp);
            LLVMAddIncoming(ti, (LLVMValueRef[]){ti_init, tnext},
                            (LLVMBasicBlockRef[]){t_head, t_body}, 2);
            LLVMPositionBuilderAtEnd(cg->builder, done);
            return;
        }
    }
    LLVMBasicBlockRef entry = LLVMGetInsertBlock(cg->builder);
    LLVMBasicBlockRef head = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "fill_head");
    LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "fill_body");
    LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "fill_done");
    LLVMBuildBr(cg->builder, head);
    LLVMPositionBuilderAtEnd(cg->builder, head);
    LLVMValueRef index = LLVMBuildPhi(cg->builder, cg->i64_ty, "fill_index");
    LLVMBuildCondBr(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntULT, index, length, "fill_more"), body, done);
    LLVMPositionBuilderAtEnd(cg->builder, body);
    LLVMValueRef off = (dst_type->kind == MIR_TY_STRIDE)
        ? LLVMBuildMul(cg->builder, index, dst_stride, "fill_off") : index;
    LLVMValueRef address = LLVMBuildGEP2(cg->builder, elem, dst, &off, 1, "fill_element");
    LLVMBuildStore(cg->builder, value, address);
    LLVMValueRef next = LLVMBuildAdd(cg->builder, index, LLVMConstInt(cg->i64_ty, 1, 0), "fill_next");
    LLVMBuildBr(cg->builder, head);
    LLVMAddIncoming(index, (LLVMValueRef[]){LLVMConstNull(cg->i64_ty), next}, (LLVMBasicBlockRef[]){entry, body}, 2);
    LLVMPositionBuilderAtEnd(cg->builder, done);
}

static void lower_slice_split(MirCodegen *cg, const MirFunc *fn, LLVMValueRef ll_fn,
                              LLVMValueRef *slots, const MirInst *in, int proved_tf) {
    const MirType *type = NULL;
    LLVMValueRef address = resolve_path_addr(cg, fn, slots, &in->src_path, &type, ll_fn);
    LLVMValueRef pointer = NULL, length = NULL;
    extract_slice_ptr_len(cg, address, type, &pointer, &length);
    LLVMValueRef point = load_path(cg, fn, slots, &in->src2_path, ll_fn);
    LLVMValueRef invalid = LLVMBuildICmp(cg->builder, LLVMIntUGT, point, length, "split_out_of_bounds");
    if (in->int_imm & MIR_SLICE_START_FROM_END)
        point = LLVMBuildSub(cg->builder, length, point, "split_from_end");
    if (in->int_imm & MIR_SLICE_UTF8)
        invalid = LLVMBuildOr(cg->builder, invalid,
            slice_utf8_continuation(cg, pointer, length, point), "invalid_split");
    int optional = (in->int_imm & MIR_SLICE_OPTION) != 0;
    int tuple_out = optional || (in->int_imm & MIR_SLICE_TUPLE) != 0;
    if (!optional) {
        if (proved_tf)
            (void)wky_mir_report_site(cg, fn->name, in->line, in->col, "bounds_check",
                                      "split_at index", "discharged by MIR/SMT contract verification");
        else
            emit_trap_if_site_msg(cg, ll_fn, invalid, NULL, "Whisky: trap: invalid split_at index\n");
    }
    const MirType *dst_ty = fn->locals[in->dst_local].type;
    const MirType *pair_ty = optional ? dst_ty->inner : dst_ty;
    const MirType *view_ty = tuple_out ? mir_find_struct(cg->mir, pair_ty->name)->fields[0].type : dst_ty;
    LLVMValueRef safe_point = optional
        ? LLVMBuildSelect(cg->builder, invalid, LLVMConstNull(cg->i64_ty), point, "safe_split_point") : point;
    LLVMTypeRef element = wky_cg_lower_type(cg, view_ty->inner);
    LLVMValueRef right = proved_tf
        ? LLVMBuildInBoundsGEP2(cg->builder, element, pointer, &safe_point, 1, "right_start")
        : LLVMBuildGEP2(cg->builder, element, pointer, &safe_point, 1, "right_start");
    LLVMValueRef rest = LLVMBuildSub(cg->builder, length, safe_point, "right_len");
    LLVMValueRef empty = LLVMConstNull(wky_cg_slice_type(cg));
    LLVMValueRef left_view = LLVMBuildInsertValue(cg->builder,
        LLVMBuildInsertValue(cg->builder, empty, pointer, 0, "left_pointer"), safe_point, 1, "left_view");
    LLVMValueRef right_view = LLVMBuildInsertValue(cg->builder,
        LLVMBuildInsertValue(cg->builder, empty, right, 0, "right_pointer"), rest, 1, "right_view");
    if (tuple_out) {
        LLVMTypeRef ll_pair = wky_cg_lower_type(cg, pair_ty);
        LLVMValueRef pair = LLVMBuildInsertValue(cg->builder,
            LLVMBuildInsertValue(cg->builder, LLVMConstNull(ll_pair), left_view, 0, "pair_l"),
            right_view, 1, "pair_r");
        if (optional) {
            LLVMTypeRef ll_opt = wky_cg_lower_type(cg, dst_ty);
            LLVMValueRef payload = LLVMBuildSelect(cg->builder, invalid, LLVMConstNull(ll_pair), pair, "opt_pair");
            LLVMValueRef result = LLVMBuildInsertValue(cg->builder,
                LLVMBuildInsertValue(cg->builder, LLVMConstNull(ll_opt),
                    LLVMBuildNot(cg->builder, invalid, "split_present"), 0, "tag"),
                payload, 1, "split_opt");
            LLVMBuildStore(cg->builder, result, slots[in->dst_local]);
        } else {
            LLVMBuildStore(cg->builder, pair, slots[in->dst_local]);
        }
        return;
    }
    LLVMBuildStore(cg->builder, left_view, slots[in->dst_local]);
    LLVMBuildStore(cg->builder, right_view, slots[in->dst_path.root_local]);
}

static void lower_slice_search_or_compare(MirCodegen *cg, const MirFunc *fn, LLVMValueRef ll_fn,
                                          LLVMValueRef *slots, const MirInst *in) {
    const MirType *left = NULL, *right = NULL;
    LLVMValueRef lhs = resolve_path_addr(cg, fn, slots, &in->src_path, &left, ll_fn);
    LLVMValueRef rhs = resolve_path_addr(cg, fn, slots, &in->src2_path, &right, ll_fn);
    LLVMValueRef data = NULL, len = NULL, stride0 = NULL;
    extract_slice_ptr_len_stride(cg, lhs, left, &data, &len, &stride0);
    LLVMValueRef other = rhs, other_len = LLVMConstInt(cg->i64_ty, 1, 0), stride1 = LLVMConstInt(cg->i64_ty, 1, 0);
    int rhs_seq = (right->kind == MIR_TY_VIEW_SLICE || right->kind == MIR_TY_ARRAY || right->kind == MIR_TY_STRIDE);
    if (rhs_seq)
        extract_slice_ptr_len_stride(cg, rhs, right, &other, &other_len, &stride1);
    const MirType *element = left->inner;
    unsigned category = is_float_mir_type(element) ? 2 : is_signed_mir_type(element) ? 1 :
                        element->kind == MIR_TY_BOOL ? 3 : 0;
    if (left->kind == MIR_TY_STRIDE || right->kind == MIR_TY_STRIDE) {
        LLVMTypeRef et = wky_cg_lower_type(cg, element);
        LLVMValueRef zero = LLVMConstNull(cg->i64_ty);
        LLVMValueRef one = LLVMConstInt(cg->i64_ty, 1, 0);
        LLVMValueRef idx_s = build_entry_alloca(cg, ll_fn, cg->i64_ty, NULL, "st_i");
        LLVMBuildStore(cg->builder, zero, idx_s);
        if (in->op == MIR_OP_SLICE_QUERY) {
            int is_count = (in->int_imm == MIR_SLICE_COUNT_MATCHES);
            LLVMValueRef needle = LLVMBuildLoad2(cg->builder, et, rhs, "st_needle");
            LLVMValueRef acc_s = build_entry_alloca(cg, ll_fn, cg->i64_ty, NULL, "st_acc");
            LLVMBuildStore(cg->builder, is_count ? zero : LLVMConstAllOnes(cg->i64_ty), acc_s);
            LLVMBasicBlockRef hdr = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "stq_hdr");
            LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "stq_body");
            LLVMBasicBlockRef hit = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "stq_hit");
            LLVMBasicBlockRef step = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "stq_step");
            LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "stq_done");
            LLVMBuildBr(cg->builder, hdr);
            LLVMPositionBuilderAtEnd(cg->builder, hdr);
            LLVMValueRef iv = LLVMBuildLoad2(cg->builder, cg->i64_ty, idx_s, "qi");
            LLVMBuildCondBr(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntULT, iv, len, "qm"), body, done);
            LLVMPositionBuilderAtEnd(cg->builder, body);
            LLVMValueRef off = LLVMBuildMul(cg->builder, iv, stride0, "qoff");
            LLVMValueRef ev = LLVMBuildLoad2(cg->builder, et, LLVMBuildGEP2(cg->builder, et, data, &off, 1, "qep"), "qv");
            LLVMValueRef eq = category == 2
                ? LLVMBuildFCmp(cg->builder, LLVMRealOEQ, ev, needle, "qeq")
                : LLVMBuildICmp(cg->builder, LLVMIntEQ, ev, needle, "qeq");
            LLVMBuildCondBr(cg->builder, eq, hit, step);
            LLVMPositionBuilderAtEnd(cg->builder, hit);
            if (is_count) {
                LLVMBuildStore(cg->builder, LLVMBuildAdd(cg->builder, LLVMBuildLoad2(cg->builder, cg->i64_ty, acc_s, "qc"), one, "qc1"), acc_s);
                LLVMBuildBr(cg->builder, step);
            } else {
                LLVMBuildStore(cg->builder, iv, acc_s);
                LLVMBuildBr(cg->builder, done);
            }
            LLVMPositionBuilderAtEnd(cg->builder, step);
            LLVMBuildStore(cg->builder, LLVMBuildAdd(cg->builder, iv, one, "qi1"), idx_s);
            LLVMBuildBr(cg->builder, hdr);
            LLVMPositionBuilderAtEnd(cg->builder, done);
            LLVMValueRef result = LLVMBuildLoad2(cg->builder, cg->i64_ty, acc_s, "stq_res");
            if (!is_count) {
                LLVMValueRef found = LLVMBuildICmp(cg->builder, LLVMIntNE, result, LLVMConstAllOnes(cg->i64_ty), "found");
                if (in->int_imm == MIR_SLICE_CONTAINS) {
                    result = found;
                } else {
                    LLVMTypeRef option = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    LLVMValueRef tagged = LLVMBuildInsertValue(cg->builder, LLVMConstNull(option), found, 0, "tag");
                    LLVMValueRef payload = LLVMBuildSelect(cg->builder, found, result, zero, "offset");
                    result = LLVMBuildInsertValue(cg->builder, tagged, payload, 1, "find_result");
                }
            }
            LLVMBuildStore(cg->builder, result, slots[in->dst_local]);
            return;
        }
        int constant_time = in->int_imm != 0;
        LLVMValueRef min_len = LLVMBuildSelect(cg->builder,
            LLVMBuildICmp(cg->builder, LLVMIntULT, len, other_len, "stclt"), len, other_len, "stc_min");
        LLVMValueRef ord_s = build_entry_alloca(cg, ll_fn, cg->i32_ty, NULL, "stc_ord");
        LLVMBuildStore(cg->builder, LLVMConstNull(cg->i32_ty), ord_s);
        LLVMBasicBlockRef hdr = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "stc_hdr");
        LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "stc_body");
        LLVMBasicBlockRef step = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "stc_step");
        LLVMBasicBlockRef tail = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "stc_tail");
        LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "stc_done");
        LLVMBuildBr(cg->builder, hdr);
        LLVMPositionBuilderAtEnd(cg->builder, hdr);
        LLVMValueRef iv = LLVMBuildLoad2(cg->builder, cg->i64_ty, idx_s, "ci");
        LLVMBuildCondBr(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntULT, iv, min_len, "cm"), body, tail);
        LLVMPositionBuilderAtEnd(cg->builder, body);
        LLVMValueRef off0 = LLVMBuildMul(cg->builder, iv, stride0, "co0");
        LLVMValueRef off1 = LLVMBuildMul(cg->builder, iv, stride1, "co1");
        LLVMValueRef a = LLVMBuildLoad2(cg->builder, et, LLVMBuildGEP2(cg->builder, et, data, &off0, 1, "ca"), "cav");
        LLVMValueRef b = LLVMBuildLoad2(cg->builder, et, LLVMBuildGEP2(cg->builder, et, other, &off1, 1, "cb"), "cbv");
        if (constant_time) {
            LLVMValueRef diff_b = LLVMBuildZExt(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntNE, a, b, "cdiff"), cg->i32_ty, "cdz");
            LLVMBuildStore(cg->builder, LLVMBuildOr(cg->builder, LLVMBuildLoad2(cg->builder, cg->i32_ty, ord_s, "co"), diff_b, "cor"), ord_s);
            LLVMBuildBr(cg->builder, step);
        } else {
            LLVMValueRef eq = category == 2
                ? LLVMBuildFCmp(cg->builder, LLVMRealOEQ, a, b, "ceq")
                : LLVMBuildICmp(cg->builder, LLVMIntEQ, a, b, "ceq");
            LLVMValueRef lt = category == 2
                ? LLVMBuildFCmp(cg->builder, LLVMRealOLT, a, b, "clt")
                : LLVMBuildICmp(cg->builder, category == 1 ? LLVMIntSLT : LLVMIntULT, a, b, "clt");
            LLVMValueRef gt = category == 2
                ? LLVMBuildFCmp(cg->builder, LLVMRealOGT, a, b, "cgt")
                : LLVMBuildICmp(cg->builder, category == 1 ? LLVMIntSGT : LLVMIntUGT, a, b, "cgt");
            LLVMValueRef d = LLVMBuildSelect(cg->builder, lt, LLVMConstInt(cg->i32_ty, (uint64_t)-1, 1),
                LLVMBuildSelect(cg->builder, gt, LLVMConstInt(cg->i32_ty, 1, 0),
                    LLVMConstInt(cg->i32_ty, 2, 0), "cge"), "cd");
            LLVMBasicBlockRef ne_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "stc_ne");
            LLVMBuildCondBr(cg->builder, eq, step, ne_bb);
            LLVMPositionBuilderAtEnd(cg->builder, ne_bb);
            LLVMBuildStore(cg->builder, d, ord_s);
            LLVMBuildBr(cg->builder, done);
        }
        LLVMPositionBuilderAtEnd(cg->builder, step);
        LLVMBuildStore(cg->builder, LLVMBuildAdd(cg->builder, iv, one, "ci1"), idx_s);
        LLVMBuildBr(cg->builder, hdr);
        LLVMPositionBuilderAtEnd(cg->builder, tail);
        if (constant_time) {
            LLVMValueRef ldiff = LLVMBuildZExt(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntNE, len, other_len, "cld"), cg->i32_ty, "cldz");
            LLVMBuildStore(cg->builder, LLVMBuildOr(cg->builder, LLVMBuildLoad2(cg->builder, cg->i32_ty, ord_s, "co"), ldiff, "corl"), ord_s);
        } else {
            LLVMValueRef lcmp = LLVMBuildSelect(cg->builder,
                LLVMBuildICmp(cg->builder, LLVMIntULT, len, other_len, "cllt"), LLVMConstInt(cg->i32_ty, (uint64_t)-1, 1),
                LLVMBuildSelect(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntUGT, len, other_len, "clgt"),
                    LLVMConstInt(cg->i32_ty, 1, 0), LLVMConstNull(cg->i32_ty), "clgtv"), "clord");
            LLVMBuildStore(cg->builder, lcmp, ord_s);
        }
        LLVMBuildBr(cg->builder, done);
        LLVMPositionBuilderAtEnd(cg->builder, done);
        LLVMValueRef order = LLVMBuildLoad2(cg->builder, cg->i32_ty, ord_s, "st_order");
        LLVMIntPredicate cmp = constant_time ? LLVMIntEQ : in->sub_op == MIR_CMP_EQ ? LLVMIntEQ :
            in->sub_op == MIR_CMP_NE ? LLVMIntNE : in->sub_op == MIR_CMP_LT ? LLVMIntSLT :
            in->sub_op == MIR_CMP_LE ? LLVMIntSLE : in->sub_op == MIR_CMP_GT ? LLVMIntSGT : LLVMIntSGE;
        LLVMValueRef result = LLVMBuildICmp(cg->builder, cmp, order, LLVMConstNull(cg->i32_ty), "st_cmp_res");
        if (!constant_time && category == 2 && in->sub_op >= MIR_CMP_LT)
            result = LLVMBuildAnd(cg->builder, result,
                LLVMBuildICmp(cg->builder, LLVMIntNE, order, LLVMConstInt(cg->i32_ty, 2, 0), "st_ord"), "st_ord_res");
        LLVMBuildStore(cg->builder, result, slots[in->dst_local]);
        return;
    }
    LLVMTypeRef params[] = {cg->ptr_ty, cg->i64_ty, cg->ptr_ty, cg->i64_ty, cg->i32_ty, cg->i32_ty, cg->i32_ty};
    LLVMValueRef args[] = {data, len, other, other_len,
        LLVMConstInt(cg->i32_ty, wky_cg_type_size(cg, element), 0),
        LLVMConstInt(cg->i32_ty, category, 0), LLVMConstInt(cg->i32_ty, in->int_imm == MIR_SLICE_COUNT_MATCHES, 0)};
    LLVMValueRef result;
    if (in->op == MIR_OP_SLICE_QUERY) {
        LLVMValueRef f = get_rt_conc_fn(cg, "__wky_slice_search", cg->i64_ty, params, 7);
        result = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(f), f, args, 7, "slice_search");
        if (in->int_imm != MIR_SLICE_COUNT_MATCHES) {
            LLVMValueRef found = LLVMBuildICmp(cg->builder, LLVMIntNE, result, LLVMConstAllOnes(cg->i64_ty), "found");
            if (in->int_imm == MIR_SLICE_CONTAINS) {
                result = found;
            } else {
                LLVMTypeRef option = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                LLVMValueRef tagged = LLVMBuildInsertValue(cg->builder, LLVMConstNull(option), found, 0, "tag");
                LLVMValueRef payload = LLVMBuildSelect(cg->builder, found, result, LLVMConstNull(cg->i64_ty), "offset");
                result = LLVMBuildInsertValue(cg->builder, tagged, payload, 1, "find_result");
            }
        }
    } else {
        int constant_time = in->int_imm != 0;
        LLVMValueRef f = get_rt_conc_fn(cg, constant_time ? "__wky_slice_ct_eq" : "__wky_slice_compare",
                                        cg->i32_ty, params, 6);
        LLVMValueRef order = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(f), f, args, 6, "slice_compare");
        LLVMIntPredicate cmp = constant_time ? LLVMIntNE : in->sub_op == MIR_CMP_EQ ? LLVMIntEQ :
            in->sub_op == MIR_CMP_NE ? LLVMIntNE : in->sub_op == MIR_CMP_LT ? LLVMIntSLT :
            in->sub_op == MIR_CMP_LE ? LLVMIntSLE : in->sub_op == MIR_CMP_GT ? LLVMIntSGT : LLVMIntSGE;
        result = LLVMBuildICmp(cg->builder, cmp, order, LLVMConstNull(cg->i32_ty), "compare_result");
        if (category == 2 && in->sub_op >= MIR_CMP_LT)
            result = LLVMBuildAnd(cg->builder, result,
                LLVMBuildICmp(cg->builder, LLVMIntNE, order, LLVMConstInt(cg->i32_ty, 2, 0), "ordered"),
                "ordered_result");
    }
    LLVMBuildStore(cg->builder, result, slots[in->dst_local]);
}

static void emit_vec_drain_strided(MirCodegen *cg, LLVMValueRef ll_fn, LLVMValueRef place,
                                   const MirType *vec_ty, LLVMValueRef lo, LLVMValueRef hi,
                                   LLVMValueRef dyn_step, uint64_t width) {
    LLVMTypeRef vt = wky_cg_vec_type(cg);
    LLVMValueRef data = NULL, len = NULL;
    extract_slice_ptr_len(cg, place, vec_ty, &data, &len);
    LLVMValueRef zero = LLVMConstNull(cg->i64_ty);
    LLVMValueRef one = LLVMConstInt(cg->i64_ty, 1, 0);
    LLVMValueRef neg = LLVMBuildICmp(cg->builder, LLVMIntSLT, dyn_step, zero, "ds_neg");
    LLVMValueRef mag = LLVMBuildSelect(cg->builder, neg,
        LLVMBuildSub(cg->builder, zero, dyn_step, "ds_nstep"), dyn_step, "ds_mag");
    LLVMValueRef anchor = LLVMBuildSelect(cg->builder, neg,
        LLVMBuildSub(cg->builder, hi, one, "ds_hi1"), lo, "ds_anchor");
    LLVMValueRef read_s = build_entry_alloca(cg, ll_fn, cg->i64_ty, NULL, "ds_r");
    LLVMValueRef write_s = build_entry_alloca(cg, ll_fn, cg->i64_ty, NULL, "ds_w");
    LLVMBuildStore(cg->builder, lo, read_s);
    LLVMBuildStore(cg->builder, lo, write_s);
    LLVMBasicBlockRef hdr = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "ds_hdr");
    LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "ds_body");
    LLVMBasicBlockRef drop_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "ds_drop");
    LLVMBasicBlockRef keep_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "ds_keep");
    LLVMBasicBlockRef copy_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "ds_copy");
    LLVMBasicBlockRef step_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "ds_step");
    LLVMBasicBlockRef tail_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "ds_tail");
    LLVMBasicBlockRef tail_mv = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "ds_tail_mv");
    LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "ds_done");
    LLVMValueRef w_val = LLVMConstInt(cg->i64_ty, width, 0);
    LLVMTypeRef et = wky_cg_lower_type(cg, vec_ty->inner);
    int has_drop = mir_type_has_heap_drop(cg->mir, vec_ty->inner);
    LLVMBuildBr(cg->builder, hdr);
    LLVMPositionBuilderAtEnd(cg->builder, hdr);
    LLVMValueRef iv = LLVMBuildLoad2(cg->builder, cg->i64_ty, read_s, "ds_i");
    LLVMBuildCondBr(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntULT, iv, hi, "ds_more"), body, tail_bb);
    LLVMPositionBuilderAtEnd(cg->builder, body);
    LLVMValueRef dist = LLVMBuildSelect(cg->builder, neg,
        LLVMBuildSub(cg->builder, anchor, iv, "ds_dn"),
        LLVMBuildSub(cg->builder, iv, anchor, "ds_dp"), "ds_dist");
    LLVMValueRef rem = LLVMBuildURem(cg->builder, dist, mag, "ds_rem");
    LLVMBuildCondBr(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntEQ, rem, zero, "ds_hit"), drop_bb, keep_bb);
    LLVMPositionBuilderAtEnd(cg->builder, drop_bb);
    if (has_drop) {
        LLVMValueRef ep = LLVMBuildGEP2(cg->builder, et, data, &iv, 1, "ds_dep");
        emit_drop_value(cg, ll_fn, ep, vec_ty->inner, 0);
    }
    LLVMBuildBr(cg->builder, step_bb);
    LLVMPositionBuilderAtEnd(cg->builder, keep_bb);
    LLVMValueRef wv = LLVMBuildLoad2(cg->builder, cg->i64_ty, write_s, "ds_wv");
    LLVMValueRef wnext = LLVMBuildAdd(cg->builder, wv, one, "ds_wnext");
    LLVMBuildStore(cg->builder, wnext, write_s);
    LLVMBuildCondBr(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntNE, wv, iv, "ds_shift"), copy_bb, step_bb);
    LLVMPositionBuilderAtEnd(cg->builder, copy_bb);
    LLVMValueRef src_b = LLVMBuildGEP2(cg->builder, cg->i8_ty, data,
        (LLVMValueRef[]){LLVMBuildMul(cg->builder, iv, w_val, "")}, 1, "ds_srcb");
    LLVMValueRef dst_b = LLVMBuildGEP2(cg->builder, cg->i8_ty, data,
        (LLVMValueRef[]){LLVMBuildMul(cg->builder, wv, w_val, "")}, 1, "ds_dstb");
    LLVMBuildMemMove(cg->builder, dst_b, 1, src_b, 1, w_val);
    LLVMBuildBr(cg->builder, step_bb);
    LLVMPositionBuilderAtEnd(cg->builder, step_bb);
    LLVMBuildStore(cg->builder, LLVMBuildAdd(cg->builder, iv, one, "ds_i1"), read_s);
    LLVMBuildBr(cg->builder, hdr);
    LLVMPositionBuilderAtEnd(cg->builder, tail_bb);
    LLVMValueRef final_w = LLVMBuildLoad2(cg->builder, cg->i64_ty, write_s, "ds_fw");
    LLVMValueRef tail_n = LLVMBuildSub(cg->builder, len, hi, "ds_tn");
    LLVMValueRef mv_tail = LLVMBuildAnd(cg->builder,
        LLVMBuildICmp(cg->builder, LLVMIntNE, tail_n, zero, "ds_ht"),
        LLVMBuildICmp(cg->builder, LLVMIntNE, final_w, hi, "ds_td"), "ds_mvt");
    LLVMBuildCondBr(cg->builder, mv_tail, tail_mv, done_bb);
    LLVMPositionBuilderAtEnd(cg->builder, tail_mv);
    LLVMValueRef tsrc = LLVMBuildGEP2(cg->builder, cg->i8_ty, data,
        (LLVMValueRef[]){LLVMBuildMul(cg->builder, hi, w_val, "")}, 1, "ds_tsrc");
    LLVMValueRef tdst = LLVMBuildGEP2(cg->builder, cg->i8_ty, data,
        (LLVMValueRef[]){LLVMBuildMul(cg->builder, final_w, w_val, "")}, 1, "ds_tdst");
    LLVMBuildMemMove(cg->builder, tdst, 1, tsrc, 1, LLVMBuildMul(cg->builder, tail_n, w_val, "ds_tb"));
    LLVMBuildBr(cg->builder, done_bb);
    LLVMPositionBuilderAtEnd(cg->builder, done_bb);
    LLVMValueRef lp = LLVMBuildStructGEP2(cg->builder, vt, place, 1, "ds_lp");
    LLVMBuildStore(cg->builder, LLVMBuildAdd(cg->builder, final_w, tail_n, "ds_nlen"), lp);
}

static void lower_vec_edit(MirCodegen *cg, const MirFunc *fn, LLVMValueRef ll_fn,
                           LLVMValueRef *slots, const MirInst *in, int proved_tf) {
    const MirType *vec = NULL;
    LLVMValueRef place = resolve_path_addr(cg, fn, slots, &in->dst_path, &vec, ll_fn);
    LLVMValueRef data = NULL, length = NULL;
    extract_slice_ptr_len(cg, place, vec, &data, &length);
    unsigned kind = (unsigned)in->int_imm & MIR_VEC_EDIT_KIND_MASK;
    unsigned flags = (unsigned)in->int_imm >> MIR_VEC_EDIT_RANGE_SHIFT;
    LLVMValueRef lo = NULL, hi = NULL, invalid = LLVMConstNull(cg->i1_ty);
    LLVMValueRef dyn_step = NULL, has_dyn_step = NULL;
    LLVMValueRef is_strided_drain = LLVMConstNull(cg->i1_ty);
    if (flags & MIR_SLICE_DYN_RANGE) {
        const MirType *rty = NULL;
        LLVMValueRef raddr = resolve_path_addr(cg, fn, slots, &in->args[0].path, &rty, ll_fn);
        emit_resolve_dyn_range(cg, raddr, rty, length, 0, kind == MIR_VEC_DRAIN ? 2 : 1,
                               &lo, &hi, &dyn_step, &has_dyn_step, &invalid);
        if (kind == MIR_VEC_DRAIN)
            is_strided_drain = LLVMBuildAnd(cg->builder, has_dyn_step,
                LLVMBuildICmp(cg->builder, LLVMIntNE, dyn_step, LLVMConstInt(cg->i64_ty, 1, 0), ""),
                "is_strided_drain");
    } else {
        unsigned next = 0;
        lo = flags & MIR_SLICE_START ? load_path(cg, fn, slots, &in->args[next++].path, ll_fn)
            : kind == MIR_VEC_EXTEND ? length : LLVMConstNull(cg->i64_ty);
        hi = flags & MIR_SLICE_END ? load_path(cg, fn, slots, &in->args[next++].path, ll_fn) : length;
        if (flags & MIR_SLICE_STEP) {
            dyn_step = load_path(cg, fn, slots, &in->args[next++].path, ll_fn);
            has_dyn_step = LLVMConstInt(cg->i1_ty, 1, 0);
            LLVMValueRef zero_s = LLVMConstNull(cg->i64_ty);
            LLVMValueRef one_s = LLVMConstInt(cg->i64_ty, 1, 0);
            LLVMValueRef bad_step = (kind == MIR_VEC_DRAIN)
                ? LLVMBuildICmp(cg->builder, LLVMIntEQ, dyn_step, zero_s, "lit_step_zero")
                : LLVMBuildICmp(cg->builder, LLVMIntNE, dyn_step, one_s, "lit_step_nonunit");
            invalid = LLVMBuildOr(cg->builder, invalid, bad_step, "lit_step_inv");
            if (kind == MIR_VEC_DRAIN)
                is_strided_drain = LLVMBuildAnd(cg->builder,
                    LLVMBuildICmp(cg->builder, LLVMIntNE, dyn_step, zero_s, ""),
                    LLVMBuildICmp(cg->builder, LLVMIntNE, dyn_step, one_s, ""),
                    "is_strided_drain");
        }
        if (flags & MIR_SLICE_START_FROM_END) {
            invalid = LLVMBuildICmp(cg->builder, LLVMIntUGT, lo, length, "start_offset_oob");
            lo = LLVMBuildSub(cg->builder, length, lo, "start_from_end");
        }
        if (flags & MIR_SLICE_END_FROM_END) {
            invalid = LLVMBuildOr(cg->builder, invalid,
                LLVMBuildICmp(cg->builder, LLVMIntUGT, hi, length, "end_offset_oob"), "span_oob");
            hi = LLVMBuildSub(cg->builder, length, hi, "end_from_end");
        }
        if (kind == MIR_VEC_INSERT) hi = lo;
        if (flags & MIR_SLICE_COUNT) {
            LLVMValueRef bad_start = LLVMBuildICmp(cg->builder, LLVMIntUGT, lo, length, "vec_start_oob");
            LLVMValueRef available = LLVMBuildSub(cg->builder, length, lo, "vec_available");
            invalid = LLVMBuildOr(cg->builder, invalid,
                LLVMBuildOr(cg->builder, bad_start,
                    LLVMBuildICmp(cg->builder, LLVMIntUGT, hi, available, "count_oob"), "bad_count"), "span_oob");
            hi = LLVMBuildAdd(cg->builder, lo, hi, "end_from_count");
        } else if ((flags & (MIR_SLICE_INCLUSIVE | MIR_SLICE_END)) == (MIR_SLICE_INCLUSIVE | MIR_SLICE_END)) {
            LLVMValueRef end_oob = LLVMBuildICmp(cg->builder, LLVMIntUGE, hi, length, "inclusive_oob");
            LLVMValueRef reversed = LLVMBuildICmp(cg->builder, LLVMIntUGT, lo, hi, "reversed");
            invalid = LLVMBuildOr(cg->builder, invalid, LLVMBuildOr(cg->builder, end_oob, reversed, "end_oob"), "span_oob");
            hi = LLVMBuildAdd(cg->builder, hi, LLVMConstInt(cg->i64_ty, 1, 0), "inclusive_end");
        }
    }
    int non_copy = vec && vec->inner && !mir_type_is_copy(cg->mir, vec->inner);
    uint64_t size = wky_cg_type_size(cg, vec->inner);
    uint64_t width = size ? size : 1;
    const MirType *source_type = NULL;
    LLVMValueRef src_addr = NULL, source = LLVMConstNull(cg->ptr_ty), count = LLVMConstNull(cg->i64_ty);
    if (in->has_src_path) {
        src_addr = resolve_path_addr(cg, fn, slots, &in->src_path, &source_type, ll_fn);
        if (kind == MIR_VEC_INSERT) {
            source = src_addr;
            count = LLVMConstInt(cg->i64_ty, 1, 0);
        } else {
            extract_slice_ptr_len(cg, src_addr, source_type, &source, &count);
        }
    }
    if (in->dst_local != MIR_NO_LOCAL) {
        LLVMTypeRef opt_ty = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
        LLVMBasicBlockRef run_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_edit_call");
        LLVMBasicBlockRef contig_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_edit_contig");
        LLVMBasicBlockRef ok_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_edit_ok");
        LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_edit_fail");
        LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_edit_done");
        LLVMBuildCondBr(cg->builder, invalid, fail_bb, run_bb);
        LLVMPositionBuilderAtEnd(cg->builder, run_bb);
        if (kind == MIR_VEC_DRAIN && (flags & (MIR_SLICE_DYN_RANGE | MIR_SLICE_STEP))) {
            LLVMBasicBlockRef sd_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_drain_strided");
            LLVMBuildCondBr(cg->builder, is_strided_drain, sd_bb, contig_bb);
            LLVMPositionBuilderAtEnd(cg->builder, sd_bb);
            emit_vec_drain_strided(cg, ll_fn, place, vec, lo, hi, dyn_step, width);
            LLVMBuildBr(cg->builder, ok_bb);
        } else {
            LLVMBuildBr(cg->builder, contig_bb);
        }
        LLVMPositionBuilderAtEnd(cg->builder, contig_bb);
        if (non_copy) {
            LLVMValueRef bad_span = LLVMBuildOr(cg->builder,
                LLVMBuildICmp(cg->builder, LLVMIntUGT, lo, hi, "nc_lo_gt_hi"),
                LLVMBuildICmp(cg->builder, LLVMIntUGT, hi, length, "nc_hi_gt_len"), "nc_bad_span");
            LLVMBasicBlockRef prep_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_edit_prep");
            LLVMBuildCondBr(cg->builder, bad_span, fail_bb, prep_bb);
            LLVMPositionBuilderAtEnd(cg->builder, prep_bb);
            if (kind != MIR_VEC_DRAIN) {
                LLVMValueRef max_elems = LLVMConstInt(cg->i64_ty, INT64_MAX / width, 0);
                LLVMValueRef rem = LLVMBuildSub(cg->builder, length, LLVMBuildSub(cg->builder, hi, lo, "nc_span"), "nc_rem");
                LLVMValueRef bad_ovf = LLVMBuildOr(cg->builder,
                    LLVMBuildICmp(cg->builder, LLVMIntUGT, rem, max_elems, "nc_rem_ovf"),
                    LLVMBuildICmp(cg->builder, LLVMIntUGT, count, LLVMBuildSub(cg->builder, max_elems, rem, "nc_avail"), "nc_cnt_ovf"),
                    "nc_ovf");
                LLVMBasicBlockRef res_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_edit_res");
                LLVMBuildCondBr(cg->builder, bad_ovf, fail_bb, res_bb);
                LLVMPositionBuilderAtEnd(cg->builder, res_bb);
                LLVMValueRef next_len = LLVMBuildAdd(cg->builder, rem, count, "nc_next_len");
                LLVMValueRef reserved = emit_vec_reserve(cg, ll_fn, place, vec->inner, next_len);
                LLVMBasicBlockRef drop_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_edit_drop");
                LLVMBuildCondBr(cg->builder, reserved, drop_bb, fail_bb);
                LLVMPositionBuilderAtEnd(cg->builder, drop_bb);
            }
            if ((kind == MIR_VEC_DRAIN || kind == MIR_VEC_SPLICE) &&
                mir_type_has_heap_drop(cg->mir, vec->inner)) {
                LLVMValueRef cur_data = NULL, cur_len = NULL;
                extract_slice_ptr_len(cg, place, vec, &cur_data, &cur_len);
                emit_drop_range(cg, ll_fn, cur_data, vec->inner, lo, hi);
            }
        }
        LLVMTypeRef params[] = {cg->ptr_ty, cg->i64_ty, cg->i64_ty, cg->ptr_ty, cg->i64_ty, cg->i64_ty};
        LLVMValueRef f = get_rt_conc_fn(cg, "__wky_vec_replace", cg->i32_ty, params, 6);
        LLVMValueRef args[] = {place, lo, hi, source, count, LLVMConstInt(cg->i64_ty, width, 0)};
        LLVMValueRef status = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(f), f, args, 6, "vec_edit");
        LLVMBuildCondBr(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntEQ, status, LLVMConstNull(cg->i32_ty), "ok"),
                        ok_bb, fail_bb);
        LLVMPositionBuilderAtEnd(cg->builder, ok_bb);
        if (non_copy && in->has_src_path)
            emit_consume_moved_seq(cg, src_addr, source_type, kind == MIR_VEC_INSERT);
        LLVMValueRef new_data = NULL, new_len = NULL;
        extract_slice_ptr_len(cg, place, vec, &new_data, &new_len);
        LLVMValueRef ok_opt = LLVMBuildInsertValue(cg->builder,
            LLVMBuildInsertValue(cg->builder, LLVMConstNull(opt_ty), LLVMConstInt(cg->i1_ty, 1, 0), 0, "tag"),
            new_len, 1, "new_len");
        LLVMBuildStore(cg->builder, ok_opt, slots[in->dst_local]);
        LLVMBuildBr(cg->builder, done_bb);
        LLVMPositionBuilderAtEnd(cg->builder, fail_bb);
        if (non_copy && in->has_src_path && mir_type_has_heap_drop(cg->mir, source_type))
            emit_drop_value(cg, ll_fn, src_addr, source_type, 0);
        LLVMBuildStore(cg->builder, LLVMConstNull(opt_ty), slots[in->dst_local]);
        LLVMBuildBr(cg->builder, done_bb);
        LLVMPositionBuilderAtEnd(cg->builder, done_bb);
        return;
    }
    if (!proved_tf)
        emit_trap_if_site_msg(cg, ll_fn, invalid, NULL, "Whisky: trap: vec edit range out of bounds\n");
    else
        (void)wky_mir_report_site(cg, fn->name, in->line, in->col, "bounds_check",
                                  "vec edit within bounds and capacity", "discharged by MIR/SMT contract verification");
    if (kind == MIR_VEC_DRAIN && (flags & (MIR_SLICE_DYN_RANGE | MIR_SLICE_STEP))) {
        LLVMBasicBlockRef sd_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_drain_strided");
        LLVMBasicBlockRef ct_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_drain_contig");
        LLVMBasicBlockRef dn_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_drain_done");
        LLVMBuildCondBr(cg->builder, is_strided_drain, sd_bb, ct_bb);
        LLVMPositionBuilderAtEnd(cg->builder, sd_bb);
        emit_vec_drain_strided(cg, ll_fn, place, vec, lo, hi, dyn_step, width);
        LLVMBuildBr(cg->builder, dn_bb);
        LLVMPositionBuilderAtEnd(cg->builder, ct_bb);
        if (non_copy && mir_type_has_heap_drop(cg->mir, vec->inner)) {
            LLVMValueRef cur_data = NULL, cur_len = NULL;
            extract_slice_ptr_len(cg, place, vec, &cur_data, &cur_len);
            emit_drop_range(cg, ll_fn, cur_data, vec->inner, lo, hi);
        }
        LLVMTypeRef params[] = {cg->ptr_ty, cg->i64_ty, cg->i64_ty, cg->ptr_ty, cg->i64_ty, cg->i64_ty};
        LLVMValueRef f = get_rt_conc_fn(cg, "__wky_vec_replace", cg->i32_ty, params, 6);
        LLVMValueRef args[] = {place, lo, hi, source, count, LLVMConstInt(cg->i64_ty, width, 0)};
        LLVMValueRef status = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(f), f, args, 6, "vec_edit");
        if (!proved_tf)
            emit_trap_if_site_msg(cg, ll_fn, LLVMBuildICmp(cg->builder, LLVMIntNE, status, LLVMConstNull(cg->i32_ty), "failed"),
                                  NULL, "Whisky: trap: vec edit failed (invalid range or capacity)\n");
        LLVMBuildBr(cg->builder, dn_bb);
        LLVMPositionBuilderAtEnd(cg->builder, dn_bb);
        return;
    }
    if (non_copy && !proved_tf) {
        LLVMValueRef bad_span = LLVMBuildOr(cg->builder,
            LLVMBuildICmp(cg->builder, LLVMIntUGT, lo, hi, "nc_lo_gt_hi"),
            LLVMBuildICmp(cg->builder, LLVMIntUGT, hi, length, "nc_hi_gt_len"), "nc_bad_span");
        emit_trap_if_site_msg(cg, ll_fn, bad_span, NULL, "Whisky: trap: vec edit range out of bounds\n");
        if (kind != MIR_VEC_DRAIN) {
            LLVMValueRef max_elems = LLVMConstInt(cg->i64_ty, INT64_MAX / width, 0);
            LLVMValueRef rem = LLVMBuildSub(cg->builder, length, LLVMBuildSub(cg->builder, hi, lo, "nc_span"), "nc_rem");
            LLVMValueRef bad_ovf = LLVMBuildOr(cg->builder,
                LLVMBuildICmp(cg->builder, LLVMIntUGT, rem, max_elems, "nc_rem_ovf"),
                LLVMBuildICmp(cg->builder, LLVMIntUGT, count, LLVMBuildSub(cg->builder, max_elems, rem, "nc_avail"), "nc_cnt_ovf"),
                "nc_ovf");
            emit_trap_if_site_msg(cg, ll_fn, bad_ovf, NULL, "Whisky: trap: vec edit length overflow\n");
            LLVMValueRef next_len = LLVMBuildAdd(cg->builder, rem, count, "nc_next_len");
            LLVMValueRef reserved = emit_vec_reserve(cg, ll_fn, place, vec->inner, next_len);
            emit_trap_if_site_msg(cg, ll_fn, LLVMBuildNot(cg->builder, reserved, "nc_oom"),
                                  NULL, "Whisky: trap: vec edit out of memory\n");
        }
        if ((kind == MIR_VEC_DRAIN || kind == MIR_VEC_SPLICE) &&
            mir_type_has_heap_drop(cg->mir, vec->inner)) {
            LLVMValueRef cur_data = NULL, cur_len = NULL;
            extract_slice_ptr_len(cg, place, vec, &cur_data, &cur_len);
            emit_drop_range(cg, ll_fn, cur_data, vec->inner, lo, hi);
        }
    } else if (non_copy && (kind == MIR_VEC_DRAIN || kind == MIR_VEC_SPLICE) &&
               mir_type_has_heap_drop(cg->mir, vec->inner)) {
        LLVMValueRef cur_data = NULL, cur_len = NULL;
        extract_slice_ptr_len(cg, place, vec, &cur_data, &cur_len);
        emit_drop_range(cg, ll_fn, cur_data, vec->inner, lo, hi);
    }
    LLVMTypeRef params[] = {cg->ptr_ty, cg->i64_ty, cg->i64_ty, cg->ptr_ty, cg->i64_ty, cg->i64_ty};
    LLVMValueRef f = get_rt_conc_fn(cg, "__wky_vec_replace", cg->i32_ty, params, 6);
    LLVMValueRef args[] = {place, lo, hi, source, count, LLVMConstInt(cg->i64_ty, width, 0)};
    LLVMValueRef status = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(f), f, args, 6, "vec_edit");
    emit_trap_if_site_msg(cg, ll_fn, LLVMBuildICmp(cg->builder, LLVMIntNE, status, LLVMConstNull(cg->i32_ty), "failed"),
                          NULL, "Whisky: trap: vec edit failed (invalid range or capacity)\n");
    if (non_copy && in->has_src_path)
        emit_consume_moved_seq(cg, src_addr, source_type, kind == MIR_VEC_INSERT);
}

int lower_func_body(MirCodegen *cg, const MirFunc *fn, LLVMValueRef ll_fn,
                           int capture_args, char *err_buf, size_t err_cap) {
    if (!ll_fn || fn->is_extern) return 1;
    int prev_secret = cg->in_secret_fn;
    cg->in_secret_fn = fn->assurance.is_secret ? 1 : 0;
    wky_mir_di_attach_func(cg, ll_fn, fn);
    LLVMBasicBlockRef *bbs = calloc(fn->block_count, sizeof(*bbs));
    for (uint32_t bi = 0; bi < fn->block_count; ++bi)
        bbs[bi] = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, fn->blocks[bi].label);
    LLVMPositionBuilderAtEnd(cg->builder, bbs[0]);
    wky_mir_di_set_loc(cg, ll_fn, fn->line, fn->col);

    /* If main() captures CLI args for std.process.arg_count/arg_at, store them first. */
    if (capture_args && !strcmp(fn->name, "main") && !main_needs_wrapper(fn) && LLVMCountParams(ll_fn) == 2)
        capture_process_arguments(cg, ll_fn);

    int use_sret = wky_cg_return_via_sret(cg, fn);
    unsigned p_off = use_sret ? 1u : 0u;
    LLVMValueRef sret_ptr = use_sret ? LLVMGetParam(ll_fn, 0) : NULL;

    LLVMValueRef *param_vals = fn->param_count ? calloc(fn->param_count, sizeof(*param_vals)) : NULL;
    if (fn->assurance.is_secret) {
        emit_secret_entry_barrier_with_params(cg, ll_fn, fn, param_vals);
    } else {
        for (uint32_t pi = 0; pi < fn->param_count; ++pi)
            param_vals[pi] = LLVMGetParam(ll_fn, pi + p_off);
    }
    LLVMValueRef *slots = fn->local_count ? calloc(fn->local_count, sizeof(*slots)) : NULL;
    for (uint32_t i = 0; i < fn->local_count; ++i) {
        const MirLocal *l = &fn->locals[i];
        if (l->is_ghost) continue;
        LLVMTypeRef lt = wky_cg_lower_type(cg, l->type);
        if (l->is_param) {
            for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                if (fn->params[pi].local_id == i) {
                    LLVMValueRef pv = param_vals[pi];
                    if (wky_cg_pass_by_ptr(cg, fn->params[pi].type, fn->params[pi].mode)) {
                        if (fn->params[pi].mode == MIR_MODE_COPY && fn->params[pi].type &&
                            fn->params[pi].type->kind == MIR_TY_STRUCT) {
                            slots[i] = build_entry_alloca(cg, ll_fn, lt, l->type, l->name);
                            emit_copy_slot(cg, slots[i], pv, lt);
                        } else {
                            slots[i] = pv;
                        }
                    } else {
                        slots[i] = build_entry_alloca(cg, ll_fn, lt, l->type, l->name);
                        if (LLVMGetTypeKind(lt) != LLVMVoidTypeKind) {
                            if (mir_type_is_torch_handle(l->type) && fn->params[pi].mode != MIR_MODE_TAKE &&
                                fn->params[pi].mode != MIR_MODE_MUT)
                                pv = emit_torch_retain(cg, pv, l->type);
                            LLVMBuildStore(cg->builder, pv, slots[i]);
                        }
                    }
                    wky_mir_di_declare_local(cg, ll_fn, slots[i], l, pi + 1u);
                    break;
                }
            }
        } else if (l->is_global) {
            LLVMValueRef gv = l->name ? LLVMGetNamedGlobal(cg->mod, l->name) : NULL;
            if (gv) {
                slots[i] = gv;
            } else {
                slots[i] = build_entry_alloca(cg, ll_fn, lt, l->type, l->name);
                emit_zero_slot(cg, slots[i], lt);
            }
        } else if (l->is_ref_slot) {
            slots[i] = build_entry_alloca(cg, ll_fn, cg->ptr_ty, NULL, l->name);
            LLVMBuildStore(cg->builder, LLVMConstNull(cg->ptr_ty), slots[i]);
            wky_mir_di_declare_local(cg, ll_fn, slots[i], l, 0);
        } else {
            slots[i] = build_entry_alloca(cg, ll_fn, lt, l->type, l->name);
            if (fn->assurance.is_secret) emit_secret_zero_slot(cg, slots[i], lt);
            else emit_zero_slot(cg, slots[i], lt);
            wky_mir_di_declare_local(cg, ll_fn, slots[i], l, 0);
        }
    }
    free(param_vals);

    /* Runtime refinement checks on non-out params for unverified, --draft, or public/C-ABI/address-taken entry points. */
    int skip_entry_ref = mir_func_can_skip_entry_ref(cg->mir, fn);
    if (!skip_entry_ref) {
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if (fn->params[pi].mode == MIR_MODE_OUT || !fn->params[pi].refinement_name) continue;
            uint32_t lid = fn->params[pi].local_id;
            if (lid >= fn->local_count || !slots[lid]) continue;
            LLVMTypeRef pt = wky_cg_lower_type(cg, fn->params[pi].type);
            if (LLVMGetTypeKind(pt) != LLVMVoidTypeKind) {
                LLVMValueRef pv = LLVMBuildLoad2(cg->builder, pt, slots[lid], "ref_arg");
                emit_refinement_check_llvm(cg, ll_fn, fn, fn->params[pi].refinement_name, pv);
            }
        }
    }

    /* Track locals whose address may escape into loans, slices, views, or raw pointers
     * so sret direct-slot calls cannot violate noalias. */
    uint8_t *local_addr_taken = fn->local_count ? calloc(fn->local_count, 1) : NULL;
    if (local_addr_taken) {
        for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
            const MirBlock *mb = &fn->blocks[bi];
            for (uint32_t ii = 0; ii < mb->inst_count; ++ii) {
                const MirInst *mi = &mb->insts[ii];
                if (!mi->has_src_path || mi->src_path.root_local >= fn->local_count) continue;
                if (mi->op == MIR_OP_LOAN_READ || mi->op == MIR_OP_LOAN_MUT ||
                    mi->op == MIR_OP_SUBVIEW || mi->op == MIR_OP_MUT_PAIR ||
                    mi->op == MIR_OP_SLICE_SUB ||
                    (mi->op == MIR_OP_CAST && mi->cast_type && mi->cast_type->kind == MIR_TY_RAW_PTR)) {
                    local_addr_taken[mi->src_path.root_local] = 1;
                }
            }
        }
    }

    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        /* Block 0 may have been split by entry refinement checks (req_ok / dx_merge);
         * continue emitting its body at the current insert block. */
        if (bi != 0) LLVMPositionBuilderAtEnd(cg->builder, bbs[bi]);
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->is_ghost) continue;
            wky_mir_di_set_loc(cg, ll_fn, in->line ? in->line : fn->line, in->col);
            int proved_tf = (!cg->mir->draft_mode && !cg->mir->reinstate_checks && !fn->assurance.is_draft &&
                             ((cg->mir->contracts_verified && (in->proof_flags & MIR_INSN_PROVED_TRAP_FREE)) ||
                              (cg->opts && cg->opts->opt_level >= 2 && (in->proof_flags & MIR_INSN_OPT_TRAP_FREE)))) ? 1 : 0;
            int allow_unchecked = (in->is_unchecked && !fn->assurance.is_no_abort &&
                                   !fn->assurance.is_boundary && !cg->mir->strict_cert) ? 1 : 0;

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
            case MIR_OP_COUNT:
                break;

            case MIR_OP_CONST_INT:
                if (in->dst_local != MIR_NO_LOCAL) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
                    if (LLVMGetTypeKind(dt) == LLVMIntegerTypeKind) {
                        LLVMValueRef cv;
                        if (LLVMGetIntTypeWidth(dt) == 128 && in->has_int_imm_hi) {
                            uint64_t words[2] = { (uint64_t)in->int_imm, in->int_imm_hi };
                            cv = LLVMConstIntOfArbitraryPrecision(dt, 2, words);
                        } else {
                            cv = LLVMConstInt(dt, (unsigned long long)in->int_imm,
                                              is_signed_mir_type(dmt));
                        }
                        LLVMBuildStore(cg->builder, cv, slots[in->dst_local]);
                    } else if (is_llvm_fp(LLVMGetTypeKind(dt)))
                        LLVMBuildStore(cg->builder, LLVMConstReal(dt, (double)in->int_imm), slots[in->dst_local]);
                    else if (LLVMGetTypeKind(dt) == LLVMPointerTypeKind && in->int_imm == 0)
                        LLVMBuildStore(cg->builder, LLVMConstNull(dt), slots[in->dst_local]);
                }
                break;

            case MIR_OP_CONST_BOOL:
                if (in->dst_local != MIR_NO_LOCAL)
                    LLVMBuildStore(cg->builder, LLVMConstInt(cg->i1_ty, in->int_imm ? 1 : 0, 0), slots[in->dst_local]);
                break;

            case MIR_OP_CONST_FLOAT:
                if (in->dst_local != MIR_NO_LOCAL) {
                    LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    if (is_llvm_fp(LLVMGetTypeKind(dt)))
                        LLVMBuildStore(cg->builder, LLVMConstReal(dt, in->float_imm), slots[in->dst_local]);
                }
                break;

            case MIR_OP_CONST_STR:
                if (in->dst_local != MIR_NO_LOCAL) {
                    LLVMValueRef gs = make_const_cstr(cg, in->str_imm ? in->str_imm : "", in->str_len);
                    if (fn->locals[in->dst_local].type->kind == MIR_TY_RAW_PTR) {
                        LLVMBuildStore(cg->builder, gs, slots[in->dst_local]);
                        break;
                    }
                    LLVMTypeRef st = wky_cg_slice_type(cg);
                    LLVMValueRef sl = LLVMConstNull(st);
                    sl = LLVMBuildInsertValue(cg->builder, sl, gs, 0, "str_p");
                    sl = LLVMBuildInsertValue(cg->builder, sl, LLVMConstInt(cg->i64_ty, in->str_len, 0), 1, "str_l");
                    LLVMBuildStore(cg->builder, sl, slots[in->dst_local]);
                }
                break;

            case MIR_OP_CONST_NULL:
            case MIR_OP_VEC_NEW:
                if (in->dst_local != MIR_NO_LOCAL) {
                    LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    emit_zero_slot(cg, slots[in->dst_local], dt);
                }
                break;

            case MIR_OP_FAULT_CREATE:
                if (in->dst_local != MIR_NO_LOCAL)
                    LLVMBuildStore(cg->builder, LLVMConstInt(cg->i32_ty, (unsigned long long)(in->int_imm ? in->int_imm : 1), 0),
                                   slots[in->dst_local]);
                break;

            case MIR_OP_FINISH_STRUCT: {
                const MirType *type = NULL;
                LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &type, ll_fn);
                MirStructLayout *lay = (type && type->name) ? wky_cg_struct_layout(cg, type->name) : NULL;
                if (lay && lay->ms && lay->ms->destructor) {
                    LLVMValueRef flag = LLVMBuildStructGEP2(cg->builder, lay->llvm_ty, addr,
                                                            lay->destructor_flag_index, "cleanup_flag");
                    LLVMBuildStore(cg->builder, LLVMConstInt(cg->i8_ty, 1, 0), flag);
                }
                break;
            }

            case MIR_OP_FUNC_ADDR:
                if (in->dst_local != MIR_NO_LOCAL && in->callee_name) {
                    const MirFunc *tf = mir_find_func(cg->mir, in->callee_name);
                    LLVMValueRef fa = tf ? wky_mir_cb_func_addr(cg, tf) : LLVMGetNamedFunction(cg->mod, in->callee_name);
                    if (fa) LLVMBuildStore(cg->builder, fa, slots[in->dst_local]);
                }
                break;

            case MIR_OP_SIZEOF:
                if (in->dst_local != MIR_NO_LOCAL) {
                    uint64_t val = 0;
                    if (in->int_imm == 0) {
                        val = wky_cg_type_size(cg, in->cast_type);
                    } else if (in->int_imm == 1) {
                        val = wky_cg_type_align(cg, in->cast_type);
                    } else if (in->int_imm == 2 && in->cast_type && in->cast_type->kind == MIR_TY_STRUCT && in->callee_name) {
                        MirStructLayout *lay = wky_cg_struct_layout(cg, in->cast_type->name);
                        if (lay) {
                            for (uint32_t fi = 0; fi < lay->ms->field_count; ++fi)
                                if (!strcmp(lay->ms->fields[fi].name, in->callee_name)) { val = lay->field_offsets[fi]; break; }
                        }
                    }
                    LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    LLVMBuildStore(cg->builder, LLVMConstInt(dt, val, 0), slots[in->dst_local]);
                }
                break;

            case MIR_OP_ENUM_CONSTRUCT:
                if (in->dst_local != MIR_NO_LOCAL) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
                    if (dmt && dmt->kind == MIR_TY_OPTION) {
                        emit_zero_slot(cg, slots[in->dst_local], dt);
                        LLVMValueRef tag_p = LLVMBuildStructGEP2(cg->builder, dt, slots[in->dst_local], 0, "ot_p");
                        LLVMBuildStore(cg->builder, LLVMConstInt(cg->i1_ty, in->int_imm ? 1 : 0, 0), tag_p);
                        if (in->int_imm && in->arg_count >= 1) {
                            const MirType *source_ty = NULL;
                            LLVMValueRef source = resolve_path_addr(cg, fn, slots, &in->args[0].path, &source_ty, ll_fn);
                            LLVMTypeRef slt = wky_cg_lower_type(cg, source_ty);
                            LLVMTypeRef it = LLVMStructGetTypeAtIndex(dt, 1);
                            LLVMValueRef fp = LLVMBuildStructGEP2(cg->builder, dt, slots[in->dst_local], 1, "ov_p");
                            LLVMTypeKind ik = LLVMGetTypeKind(it);
                            if (slt == it && (ik == LLVMStructTypeKind || ik == LLVMArrayTypeKind) &&
                                type_byte_size(cg, it) > 64) {
                                emit_copy_slot(cg, fp, source, it);
                            } else {
                                LLVMValueRef pv = LLVMBuildLoad2(cg->builder, slt, source, "payload");
                                LLVMBuildStore(cg->builder, coerce_val(cg, pv, it, is_signed_mir_type(dmt->inner)), fp);
                            }
                            zero_if_owning(cg, source, source_ty);
                        }
                    } else if (dmt && dmt->kind == MIR_TY_RESULT) {
                        emit_zero_slot(cg, slots[in->dst_local], dt);
                        LLVMValueRef tag_p = LLVMBuildStructGEP2(cg->builder, dt, slots[in->dst_local], 0, "rt_p");
                        LLVMBuildStore(cg->builder, LLVMConstInt(cg->i1_ty, in->int_imm ? 1 : 0, 0), tag_p);
                        if (in->arg_count >= 1) {
                            unsigned fi = in->int_imm ? 1u : 2u;
                            const MirType *pmt = in->int_imm ? dmt->inner : dmt->error;
                            const MirType *source_ty = NULL;
                            LLVMValueRef source = resolve_path_addr(cg, fn, slots, &in->args[0].path, &source_ty, ll_fn);
                            LLVMTypeRef slt = wky_cg_lower_type(cg, source_ty);
                            LLVMTypeRef it = LLVMStructGetTypeAtIndex(dt, fi);
                            LLVMValueRef fp = LLVMBuildStructGEP2(cg->builder, dt, slots[in->dst_local], fi, "rv_p");
                            LLVMTypeKind ik = LLVMGetTypeKind(it);
                            if (slt == it && (ik == LLVMStructTypeKind || ik == LLVMArrayTypeKind) &&
                                type_byte_size(cg, it) > 64) {
                                emit_copy_slot(cg, fp, source, it);
                            } else {
                                LLVMValueRef pv = LLVMBuildLoad2(cg->builder, slt, source, "payload");
                                LLVMBuildStore(cg->builder, coerce_val(cg, pv, it, is_signed_mir_type(pmt)), fp);
                            }
                            zero_if_owning(cg, source, source_ty);
                        }
                    } else if (dmt && dmt->kind == MIR_TY_ENUM) {
                        const MirEnum *en = mir_find_enum(cg->mir, dmt->name);
                        if (!en || !en->has_payload) {
                            LLVMBuildStore(cg->builder, LLVMConstInt(cg->i32_ty, (unsigned long long)in->int_imm, 1),
                                           slots[in->dst_local]);
                        } else {
                            emit_zero_slot(cg, slots[in->dst_local], dt);
                            LLVMValueRef tp = LLVMBuildStructGEP2(cg->builder, dt, slots[in->dst_local], 0, "etag_p");
                            LLVMBuildStore(cg->builder, LLVMConstInt(cg->i64_ty, (unsigned long long)in->int_imm, 1), tp);
                            if (in->variant_index < en->variant_count && in->arg_count > 0) {
                                const MirEnumVariant *ev = &en->variants[in->variant_index];
                                LLVMTypeRef pst = enum_payload_type(cg, ev);
                                LLVMValueRef pp = LLVMBuildStructGEP2(cg->builder, dt, slots[in->dst_local], 1, "epay");
                                for (uint32_t j = 0; j < ev->payload_count && j < in->arg_count; ++j) {
                                    const MirType *aty = NULL;
                                    LLVMValueRef aslot = resolve_path_addr(cg, fn, slots, &in->args[j].path, &aty, ll_fn);
                                    LLVMTypeRef ft = LLVMStructGetTypeAtIndex(pst, j);
                                    LLVMValueRef fp = LLVMBuildStructGEP2(cg->builder, pst, pp, j, "efld");
                                    LLVMTypeRef alt = wky_cg_lower_type(cg, aty);
                                    LLVMTypeKind fk = LLVMGetTypeKind(ft);
                                    if (alt == ft && (fk == LLVMStructTypeKind || fk == LLVMArrayTypeKind) &&
                                        type_byte_size(cg, ft) > 64) {
                                        emit_copy_slot(cg, fp, aslot, ft);
                                    } else {
                                        LLVMValueRef av = load_path(cg, fn, slots, &in->args[j].path, ll_fn);
                                        LLVMBuildStore(cg->builder, coerce_val(cg, av, ft,
                                                                            is_signed_mir_type(ev->payload_types[j])), fp);
                                    }
                                    zero_if_owning(cg, aslot, aty);
                                }
                            }
                        }
                    }
                }
                break;

            case MIR_OP_ENUM_TAG:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *sty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &sty, ll_fn);
                    LLVMValueRef tag = LLVMConstNull(cg->i64_ty);
                    if (sty && (sty->kind == MIR_TY_OPTION || sty->kind == MIR_TY_RESULT)) {
                        LLVMTypeRef st = wky_cg_lower_type(cg, sty);
                        LLVMValueRef b = LLVMBuildLoad2(cg->builder, cg->i1_ty,
                                                        LLVMBuildStructGEP2(cg->builder, st, addr, 0, "tp"), "tb");
                        tag = LLVMBuildZExt(cg->builder, b, cg->i64_ty, "t64");
                    } else if (sty && sty->kind == MIR_TY_ENUM) {
                        const MirEnum *en = mir_find_enum(cg->mir, sty->name);
                        if (!en || !en->has_payload) {
                            LLVMValueRef t32 = LLVMBuildLoad2(cg->builder, cg->i32_ty, addr, "t32");
                            tag = LLVMBuildSExt(cg->builder, t32, cg->i64_ty, "t64");
                        } else {
                            LLVMTypeRef st = wky_cg_lower_type(cg, sty);
                            tag = LLVMBuildLoad2(cg->builder, cg->i64_ty,
                                                 LLVMBuildStructGEP2(cg->builder, st, addr, 0, "tp"), "t64");
                        }
                    }
                    LLVMBuildStore(cg->builder, tag, slots[in->dst_local]);
                }
                break;

            case MIR_OP_ENUM_PAYLOAD:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *sty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &sty, ll_fn);
                    LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    if (sty && sty->kind == MIR_TY_OPTION) {
                        LLVMTypeRef st = wky_cg_lower_type(cg, sty);
                        LLVMTypeRef ft = LLVMStructGetTypeAtIndex(st, 1);
                        LLVMValueRef fp = LLVMBuildStructGEP2(cg->builder, st, addr, 1, "op");
                        LLVMTypeKind dk = LLVMGetTypeKind(dt);
                        if (ft == dt && (dk == LLVMStructTypeKind || dk == LLVMArrayTypeKind) &&
                            type_byte_size(cg, dt) > 64) {
                            emit_copy_slot(cg, slots[in->dst_local], fp, dt);
                        } else {
                            LLVMValueRef v = LLVMBuildLoad2(cg->builder, ft, fp, "ov");
                            v = coerce_val(cg, v, dt, is_signed_mir_type(sty->inner));
                            LLVMBuildStore(cg->builder, v, slots[in->dst_local]);
                            if (cg->opts && cg->opts->opt_level >= 2 && (!cg->mir || !cg->mir->draft_mode)) {
                                const MirLocal *dloc = &fn->locals[in->dst_local];
                                LLVMValueRef assume_fn = LLVMGetIntrinsicDeclaration(
                                    cg->mod, LLVMLookupIntrinsicID("llvm.assume", 11), NULL, 0);
                                if (dloc->has_opt_elem_range && LLVMGetTypeKind(dt) == LLVMIntegerTypeKind &&
                                    dloc->opt_elem_lo <= dloc->opt_elem_hi) {
                                    uint64_t span = (uint64_t)dloc->opt_elem_hi - (uint64_t)dloc->opt_elem_lo;
                                    LLVMValueRef adj = (dloc->opt_elem_lo == 0) ? v
                                        : LLVMBuildSub(cg->builder, v, LLVMConstInt(dt, (uint64_t)dloc->opt_elem_lo, 1), "ar_sh");
                                    LLVMValueRef cond = LLVMBuildICmp(cg->builder, LLVMIntULE, adj,
                                                                      LLVMConstInt(dt, span, 0), "ar_ule");
                                    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(assume_fn), assume_fn, &cond, 1, "");
                                } else if (dloc->opt_field_range_mask && LLVMGetTypeKind(dt) == LLVMStructTypeKind) {
                                    unsigned nf = LLVMCountStructElementTypes(dt);
                                    for (unsigned f = 0; f < nf && f < 4; ++f) {
                                        if (!(dloc->opt_field_range_mask & (uint8_t)(1u << f))) continue;
                                        if (dloc->opt_field_lo[f] > dloc->opt_field_hi[f]) continue;
                                        LLVMTypeRef fty = LLVMStructGetTypeAtIndex(dt, f);
                                        if (LLVMGetTypeKind(fty) != LLVMIntegerTypeKind) continue;
                                        LLVMValueRef fv = LLVMBuildExtractValue(cg->builder, v, f, "ar_fv");
                                        uint64_t span = (uint64_t)dloc->opt_field_hi[f] - (uint64_t)dloc->opt_field_lo[f];
                                        LLVMValueRef adj = (dloc->opt_field_lo[f] == 0) ? fv
                                            : LLVMBuildSub(cg->builder, fv, LLVMConstInt(fty, (uint64_t)dloc->opt_field_lo[f], 1), "ar_sh");
                                        LLVMValueRef cond = LLVMBuildICmp(cg->builder, LLVMIntULE, adj,
                                                                          LLVMConstInt(fty, span, 0), "ar_ule");
                                        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(assume_fn), assume_fn, &cond, 1, "");
                                    }
                                }
                            }
                        }
                        zero_if_owning(cg, fp, sty->inner);
                    } else if (sty && sty->kind == MIR_TY_RESULT) {
                        LLVMTypeRef st = wky_cg_lower_type(cg, sty);
                        unsigned fi = in->variant_index ? 1u : 2u;
                        LLVMTypeRef ft = LLVMStructGetTypeAtIndex(st, fi);
                        LLVMValueRef fp = LLVMBuildStructGEP2(cg->builder, st, addr, fi, "rp");
                        const MirType *payload_ty = fi == 1 ? sty->inner : sty->error;
                        LLVMTypeKind dk = LLVMGetTypeKind(dt);
                        if (ft == dt && (dk == LLVMStructTypeKind || dk == LLVMArrayTypeKind) &&
                            type_byte_size(cg, dt) > 64) {
                            emit_copy_slot(cg, slots[in->dst_local], fp, dt);
                        } else {
                            LLVMValueRef v = LLVMBuildLoad2(cg->builder, ft, fp, "rv");
                            LLVMBuildStore(cg->builder, coerce_val(cg, v, dt, is_signed_mir_type(payload_ty)), slots[in->dst_local]);
                        }
                        zero_if_owning(cg, fp, payload_ty);
                    } else if (sty && sty->kind == MIR_TY_ENUM) {
                        const MirEnum *en = mir_find_enum(cg->mir, sty->name);
                        if (en && en->has_payload && in->variant_index < en->variant_count) {
                            const MirEnumVariant *ev = &en->variants[in->variant_index];
                            LLVMTypeRef pst = enum_payload_type(cg, ev);
                            LLVMTypeRef st = wky_cg_lower_type(cg, sty);
                            LLVMValueRef pp = LLVMBuildStructGEP2(cg->builder, st, addr, 1, "ep");
                            LLVMTypeRef ft = LLVMStructGetTypeAtIndex(pst, in->field_index);
                            LLVMValueRef fp = LLVMBuildStructGEP2(cg->builder, pst, pp, in->field_index, "ef");
                            LLVMTypeKind dk = LLVMGetTypeKind(dt);
                            if (ft == dt && (dk == LLVMStructTypeKind || dk == LLVMArrayTypeKind) &&
                                type_byte_size(cg, dt) > 64) {
                                emit_copy_slot(cg, slots[in->dst_local], fp, dt);
                            } else {
                                LLVMValueRef v = LLVMBuildLoad2(cg->builder, ft, fp, "ev");
                                LLVMBuildStore(cg->builder, coerce_val(cg, v, dt, is_signed_mir_type(ev->payload_types[in->field_index])), slots[in->dst_local]);
                            }
                            zero_if_owning(cg, fp, ev->payload_types[in->field_index]);
                        }
                    }
                }
                break;

            case MIR_OP_SLICE_LEN:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *sty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &sty, ll_fn);
                    LLVMValueRef dp = NULL, ln = NULL;
                    extract_slice_ptr_len(cg, addr, sty, &dp, &ln);
                    LLVMBuildStore(cg->builder, ln, slots[in->dst_local]);
                }
                break;

            case MIR_OP_SLICE_SUB:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path)
                    lower_slice_sub(cg, fn, ll_fn, slots, in, proved_tf, allow_unchecked);
                break;
            case MIR_OP_SLICE_COPY:
            case MIR_OP_SLICE_FILL:
            case MIR_OP_SLICE_SORT:
                lower_slice_write(cg, fn, ll_fn, slots, in, proved_tf);
                break;
            case MIR_OP_SLICE_SPLIT:
                lower_slice_split(cg, fn, ll_fn, slots, in, proved_tf);
                break;
            case MIR_OP_SLICE_COMPARE:
            case MIR_OP_SLICE_QUERY:
                lower_slice_search_or_compare(cg, fn, ll_fn, slots, in);
                break;
            case MIR_OP_VEC_EDIT:
                lower_vec_edit(cg, fn, ll_fn, slots, in, proved_tf);
                break;
            case MIR_OP_RANGE_GUARD: {
                if (proved_tf) {
                    (void)wky_mir_report_site(cg, fn->name, in->line, in->col, "bounds_check",
                                              "valid iteration range", "discharged by MIR/SMT contract verification");
                    break;
                }
                LLVMValueRef invalid;
                if (in->int_imm & MIR_SLICE_UTF8) {
                    const MirType *type = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &type, ll_fn);
                    LLVMValueRef data = NULL, length = NULL;
                    extract_slice_ptr_len(cg, addr, type, &data, &length);
                    LLVMValueRef offset = load_path(cg, fn, slots, &in->src2_path, ll_fn);
                    invalid = slice_utf8_continuation(cg, data, length, offset);
                } else {
                    invalid = LLVMBuildNot(cg->builder, load_path(cg, fn, slots, &in->src_path, ll_fn), "invalid_range");
                }
                emit_trap_if_site_msg(cg, ll_fn, invalid, NULL, in->str_imm);
                break;
            }

            case MIR_OP_INTRINSIC:
                if (in->callee_name) {
                    if (!strcmp(in->callee_name, "__wky_forget")) break;
                    if (!strcmp(in->callee_name, "wky_chan_create_owned") && in->cast_type &&
                        in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                        const MirType *element = in->cast_type;
                        LLVMValueRef drop = LLVMConstNull(cg->ptr_ty);
                        if (mir_type_has_heap_drop(cg->mir, element)) {
                            LLVMBasicBlockRef resume = LLVMGetInsertBlock(cg->builder);
                            LLVMTypeRef signature = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), &cg->ptr_ty, 1, 0);
                            drop = LLVMAddFunction(cg->mod, "__wky_channel_drop", signature);
                            LLVMSetLinkage(drop, LLVMInternalLinkage);
                            LLVMPositionBuilderAtEnd(cg->builder, LLVMAppendBasicBlockInContext(cg->ctx, drop, "entry"));
                            emit_drop_value(cg, drop, LLVMGetParam(drop, 0), element, 0);
                            LLVMBuildRetVoid(cg->builder);
                            LLVMPositionBuilderAtEnd(cg->builder, resume);
                        }
                        LLVMTypeRef params[] = { cg->i64_ty, cg->i64_ty, cg->i64_ty, cg->ptr_ty };
                        LLVMValueRef runtime = get_rt_conc_fn(cg, in->callee_name, cg->ptr_ty, params, 4);
                        LLVMValueRef capacity = load_path(cg, fn, slots, &in->src_path, ll_fn);
                        LLVMValueRef args[] = {
                            coerce_val(cg, capacity, cg->i64_ty, 0),
                            LLVMConstInt(cg->i64_ty, wky_cg_type_size(cg, element), 0),
                            LLVMConstInt(cg->i64_ty, wky_cg_type_align(cg, element), 0),
                            drop
                        };
                        LLVMValueRef value = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(runtime), runtime, args, 4, "channel");
                        LLVMBuildStore(cg->builder, value, slots[in->dst_local]);
                    } else if (!strcmp(in->callee_name, "__wky_word64_bits") && in->arg_count == 1 &&
                               in->dst_local != MIR_NO_LOCAL) {
                        LLVMValueRef v = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
                        if (LLVMGetTypeKind(LLVMTypeOf(v)) != LLVMIntegerTypeKind)
                            v = LLVMBuildBitCast(cg->builder, v, cg->i64_ty, "w64_bits");
                        else if (LLVMGetIntTypeWidth(LLVMTypeOf(v)) != 64)
                            v = LLVMBuildZExt(cg->builder, v, cg->i64_ty, "w64_zext");
                        LLVMBuildStore(cg->builder, v, slots[in->dst_local]);
                    } else if (!strcmp(in->callee_name, "__wky_word64_some") && in->arg_count == 1 &&
                               in->cast_type && in->dst_local != MIR_NO_LOCAL) {
                        LLVMValueRef bits = coerce_val(cg, load_path(cg, fn, slots, &in->args[0].path, ll_fn), cg->i64_ty, 0);
                        LLVMTypeRef vt = wky_cg_lower_type(cg, in->cast_type);
                        LLVMValueRef val = (LLVMGetTypeKind(vt) == LLVMIntegerTypeKind)
                            ? bits : LLVMBuildBitCast(cg->builder, bits, vt, "w64_val");
                        LLVMTypeRef opt_ty = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                        LLVMValueRef res = LLVMConstNull(opt_ty);
                        res = LLVMBuildInsertValue(cg->builder, res, LLVMConstInt(cg->i1_ty, 1, 0), 0, "opt_tag");
                        res = LLVMBuildInsertValue(cg->builder, res, val, 1, "opt_val");
                        LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
                    } else if (!strcmp(in->callee_name, "__wky_slice_data") && in->arg_count >= 1 && in->dst_local != MIR_NO_LOCAL) {
                        const MirType *sty = NULL;
                        LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->args[0].path, &sty, ll_fn);
                        LLVMValueRef dp = NULL, ln = NULL;
                        extract_slice_ptr_len(cg, addr, sty, &dp, &ln);
                        LLVMBuildStore(cg->builder, dp, slots[in->dst_local]);
                    } else if (!strcmp(in->callee_name, "__wky_make_slice") && in->arg_count == 2 && in->dst_local != MIR_NO_LOCAL) {
                        LLVMValueRef dp = coerce_val(cg, load_path(cg, fn, slots, &in->args[0].path, ll_fn), cg->ptr_ty, 0);
                        LLVMValueRef ln = coerce_val(cg, load_path(cg, fn, slots, &in->args[1].path, ll_fn), cg->i64_ty, 1);
                        LLVMTypeRef st = wky_cg_slice_type(cg);
                        LLVMValueRef sl = LLVMConstNull(st);
                        sl = LLVMBuildInsertValue(cg->builder, sl, dp, 0, "ms_p");
                        sl = LLVMBuildInsertValue(cg->builder, sl, ln, 1, "ms_l");
                        LLVMBuildStore(cg->builder, sl, slots[in->dst_local]);
                    } else if (!strcmp(in->callee_name, "__wky_print_view") && in->arg_count >= 1) {
                        const MirType *sty = NULL;
                        LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->args[0].path, &sty, ll_fn);
                        LLVMValueRef dp = NULL, ln = NULL;
                        extract_slice_ptr_len(cg, addr, sty, &dp, &ln);
                        LLVMValueRef psfn = LLVMGetNamedFunction(cg->mod, "__wky_print_str");
                        if (!psfn) {
                            LLVMTypeRef ps[2] = { cg->ptr_ty, cg->i64_ty };
                            psfn = LLVMAddFunction(cg->mod, "__wky_print_str", LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), ps, 2, 0));
                        }
                        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(psfn), psfn, (LLVMValueRef[]){ dp, ln }, 2, "");
                    } else if (!strcmp(in->callee_name, "__wky_str_cmp") && in->arg_count == 2 && in->dst_local != MIR_NO_LOCAL) {
                        const MirType *s0 = NULL, *s1 = NULL;
                        LLVMValueRef a0 = resolve_path_addr(cg, fn, slots, &in->args[0].path, &s0, ll_fn);
                        LLVMValueRef a1 = resolve_path_addr(cg, fn, slots, &in->args[1].path, &s1, ll_fn);
                        LLVMValueRef p0, l0, p1, l1;
                        extract_slice_ptr_len(cg, a0, s0, &p0, &l0);
                        extract_slice_ptr_len(cg, a1, s1, &p1, &l1);
                        LLVMValueRef shorter = LLVMBuildICmp(cg->builder, LLVMIntULT, l0, l1, "shorter");
                        LLVMValueRef prefix_len = LLVMBuildSelect(cg->builder, shorter, l0, l1, "prefix_len");
                        LLVMValueRef lengths_equal = LLVMBuildICmp(cg->builder, LLVMIntEQ, l0, l1, "same_length");
                        LLVMValueRef zero = LLVMConstNull(cg->i32_ty);
                        LLVMValueRef len_cmp = LLVMBuildSelect(cg->builder, shorter,
                            LLVMConstAllOnes(cg->i32_ty), LLVMConstInt(cg->i32_ty, 1, 0), "len_order");
                        len_cmp = LLVMBuildSelect(cg->builder, lengths_equal, zero, len_cmp, "len_cmp");
                        LLVMValueRef empty = LLVMBuildIsNull(cg->builder, prefix_len, "empty_prefix");
                        LLVMBasicBlockRef start_bb = LLVMGetInsertBlock(cg->builder);
                        LLVMBasicBlockRef cmp_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "str_cmp_prefix");
                        LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "str_cmp_done");
                        LLVMBuildCondBr(cg->builder, empty, done_bb, cmp_bb);
                        LLVMPositionBuilderAtEnd(cg->builder, cmp_bb);
                        LLVMValueRef mcfn = LLVMGetNamedFunction(cg->mod, "memcmp");
                        if (!mcfn) {
                            LLVMTypeRef params[3] = { cg->ptr_ty, cg->ptr_ty, cg->i64_ty };
                            mcfn = LLVMAddFunction(cg->mod, "memcmp", LLVMFunctionType(cg->i32_ty, params, 3, 0));
                        }
                        LLVMValueRef cmp = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(mcfn), mcfn,
                            (LLVMValueRef[]){ p0, p1, prefix_len }, 3, "prefix_cmp");
                        LLVMValueRef prefix_equal = LLVMBuildIsNull(cg->builder, cmp, "prefix_equal");
                        LLVMValueRef order = LLVMBuildSelect(cg->builder, prefix_equal, len_cmp, cmp, "str_order");
                        LLVMBuildBr(cg->builder, done_bb);
                        LLVMPositionBuilderAtEnd(cg->builder, done_bb);
                        LLVMValueRef result = LLVMBuildPhi(cg->builder, cg->i32_ty, "str_cmp");
                        LLVMAddIncoming(result, (LLVMValueRef[]){ len_cmp, order },
                                        (LLVMBasicBlockRef[]){ start_bb, cmp_bb }, 2);
                        LLVMBuildStore(cg->builder, result, slots[in->dst_local]);
                    } else if (!strcmp(in->callee_name, "__wky_ptr_diff") && in->arg_count == 2 &&
                               in->dst_local != MIR_NO_LOCAL) {
                        const MirType *pointer_ty = fn->locals[in->args[0].path.root_local].type;
                        LLVMTypeRef elem = wky_cg_lower_type(cg, pointer_ty->inner);
                        if (LLVMGetTypeKind(elem) == LLVMVoidTypeKind) elem = cg->i8_ty;
                        LLVMValueRef lhs = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
                        LLVMValueRef rhs = load_path(cg, fn, slots, &in->args[1].path, ll_fn);
                        LLVMBuildStore(cg->builder, LLVMBuildPtrDiff2(cg->builder, elem, lhs, rhs, "ptrdiff"),
                                       slots[in->dst_local]);
                    } else if ((!strcmp(in->callee_name, "__wky_ptr_add") || !strcmp(in->callee_name, "__wky_ptr_sub")) &&
                               in->arg_count == 2 && in->dst_local != MIR_NO_LOCAL) {
                        const MirType *dmt = fn->locals[in->dst_local].type;
                        LLVMTypeRef et = (dmt && dmt->inner) ? wky_cg_lower_type(cg, dmt->inner) : cg->i8_ty;
                        if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
                        LLVMValueRef p = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
                        LLVMValueRef off = coerce_val(cg, load_path(cg, fn, slots, &in->args[1].path, ll_fn), cg->i64_ty, 1);
                        if (!strcmp(in->callee_name, "__wky_ptr_sub"))
                            off = LLVMBuildNeg(cg->builder, off, "noff");
                        LLVMValueRef res = LLVMBuildGEP2(cg->builder, et, p, &off, 1, "pgep");
                        LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
                    } else if ((!strcmp(in->callee_name, "qadd") || !strcmp(in->callee_name, "qsub") || !strcmp(in->callee_name, "qmul") ||
                                !strcmp(in->callee_name, "sat_add") || !strcmp(in->callee_name, "sat_sub") || !strcmp(in->callee_name, "sat_mul")) &&
                               in->arg_count == 2 && in->dst_local != MIR_NO_LOCAL) {
                        const MirType *dmt = fn->locals[in->dst_local].type;
                        LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
                        LLVMValueRef l = coerce_val(cg, load_path(cg, fn, slots, &in->args[0].path, ll_fn), dt, is_signed_mir_type(dmt));
                        LLVMValueRef r = coerce_val(cg, load_path(cg, fn, slots, &in->args[1].path, ll_fn), dt, is_signed_mir_type(dmt));
                        LLVMBuildStore(cg->builder, emit_sat_op(cg, in->callee_name, dmt, l, r), slots[in->dst_local]);
                    } else if ((!strcmp(in->callee_name, "sum") || !strcmp(in->callee_name, "max") ||
                                !strcmp(in->callee_name, "min") || !strcmp(in->callee_name, "dot")) &&
                               in->arg_count >= 1 && in->dst_local != MIR_NO_LOCAL) {
                        const MirType *s0 = NULL, *s1 = NULL;
                        LLVMValueRef a0 = resolve_path_addr(cg, fn, slots, &in->args[0].path, &s0, ll_fn);
                        LLVMValueRef p0 = NULL, l0 = NULL, st0 = NULL, p1 = NULL, l1 = NULL, st1 = NULL;
                        extract_slice_ptr_len_stride(cg, a0, s0, &p0, &l0, &st0);
                        if (in->arg_count >= 2) {
                            LLVMValueRef a1 = resolve_path_addr(cg, fn, slots, &in->args[1].path, &s1, ll_fn);
                            extract_slice_ptr_len_stride(cg, a1, s1, &p1, &l1, &st1);
                        }
                        const MirType *unw = (s0 && s0->kind == MIR_TY_VIEW_REF && s0->inner) ? s0->inner : s0;
                        const MirType *et = unw ? unw->inner : NULL;
                        LLVMValueRef r = emit_reduction_intrinsic(cg, ll_fn, in->callee_name, et, p0, l0, st0, p1, l1, st1,
                                                                  fn->locals[in->dst_local].type);
                        LLVMBuildStore(cg->builder, r, slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_ALLOC:
                if (in->dst_local != MIR_NO_LOCAL) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    if (dmt && (dmt->kind == MIR_TY_SHARED || dmt->kind == MIR_TY_ATOMIC_SHARED)) {
                        LLVMTypeRef it = dmt->inner ? wky_cg_lower_type(cg, dmt->inner) : cg->i8_ty;
                        if (LLVMGetTypeKind(it) == LLVMVoidTypeKind) it = cg->i8_ty;
                        LLVMTypeRef rc_fields[2] = { cg->i64_ty, it };
                        LLVMTypeRef rc_ty = LLVMStructTypeInContext(cg->ctx, rc_fields, 2, 0);
                        uint64_t rsz = type_byte_size(cg, rc_ty);
                        LLVMValueRef mem = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->calloc_fn),
                            cg->calloc_fn, (LLVMValueRef[]){ LLVMConstInt(cg->i64_ty, 1, 0), LLVMConstInt(cg->i64_ty, rsz, 0) }, 2, "rc_alloc");
                        emit_trap_if(cg, ll_fn, LLVMBuildIsNull(cg->builder, mem, "oom"));
                        LLVMBuildStore(cg->builder, LLVMConstInt(cg->i64_ty, 1, 0), mem);
                        if (in->has_src_path) {
                            LLVMValueRef iv = coerce_val(cg, load_path(cg, fn, slots, &in->src_path, ll_fn), it, 0);
                            LLVMBuildStore(cg->builder, iv, LLVMBuildStructGEP2(cg->builder, rc_ty, mem, 1, "rc_val"));
                        }
                        LLVMBuildStore(cg->builder, mem, slots[in->dst_local]);
                        break;
                    }
                    LLVMTypeRef et = (dmt && dmt->inner) ? wky_cg_lower_type(cg, dmt->inner) : cg->i8_ty;
                    uint64_t esz = type_byte_size(cg, et);
                    LLVMValueRef count;
                    LLVMValueRef negative = LLVMConstNull(cg->i1_ty);
                    int fallible = in->callee_name &&
                        (!strcmp(in->callee_name, "try_own") || !strcmp(in->callee_name, "try_heap"));
                    if (in->has_src_path) {
                        LLVMValueRef raw = load_path(cg, fn, slots, &in->src_path, ll_fn);
                        const MirType *cmt = fn->locals[in->src_path.root_local].type;
                        if (is_signed_mir_type(cmt))
                            negative = LLVMBuildICmp(cg->builder, LLVMIntSLT, raw, LLVMConstNull(LLVMTypeOf(raw)), "neg_sz");
                        count = coerce_val(cg, raw, cg->i64_ty, is_signed_mir_type(cmt));
                    } else {
                        negative = LLVMConstInt(cg->i1_ty, in->int_imm < 0, 0);
                        count = LLVMConstInt(cg->i64_ty, (uint64_t)(in->int_imm > 0 ? in->int_imm : 1), 0);
                    }
                    LLVMValueRef mul_fn = LLVMGetIntrinsicDeclaration(
                        cg->mod, LLVMLookupIntrinsicID("llvm.umul.with.overflow", 23), &cg->i64_ty, 1);
                    LLVMValueRef ovp = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(mul_fn), mul_fn,
                        (LLVMValueRef[]){ count, LLVMConstInt(cg->i64_ty, esz, 0) }, 2, "aovp");
                    LLVMValueRef invalid = LLVMBuildOr(cg->builder, negative,
                        LLVMBuildExtractValue(cg->builder, ovp, 1, "aov"), "alloc_bad_size");
                    LLVMBasicBlockRef done = NULL;
                    if (fallible) {
                        LLVMBasicBlockRef alloc_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "try_alloc");
                        done = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "try_alloc_done");
                        LLVMBuildStore(cg->builder, LLVMConstNull(cg->ptr_ty), slots[in->dst_local]);
                        LLVMBuildCondBr(cg->builder, invalid, done, alloc_bb);
                        LLVMPositionBuilderAtEnd(cg->builder, alloc_bb);
                    } else {
                        emit_trap_if_site_msg(cg, ll_fn, invalid, NULL, "Whisky: trap: allocation size out of range\n");
                    }
                    LLVMValueRef mem = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->calloc_fn),
                        cg->calloc_fn, (LLVMValueRef[]){ count, LLVMConstInt(cg->i64_ty, esz, 0) }, 2, "alloc");
                    if (!fallible)
                        emit_trap_if_site_msg(cg, ll_fn, LLVMBuildIsNull(cg->builder, mem, "oom"),
                                              NULL, "Whisky: trap: allocation failed\n");
                    LLVMBuildStore(cg->builder, mem, slots[in->dst_local]);
                    if (done) {
                        LLVMBuildBr(cg->builder, done);
                        LLVMPositionBuilderAtEnd(cg->builder, done);
                    }
                }
                break;

            case MIR_OP_FREE:
            case MIR_OP_DROP:
                if (in->has_src_path) {
                    const MirType *st = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &st, ll_fn);
                    emit_drop_value(cg, ll_fn, addr, st, 0);
                }
                break;

            case MIR_OP_COPY:
            case MIR_OP_LOAD:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
                    if (LLVMGetTypeKind(dt) != LLVMVoidTypeKind) {
                        LLVMTypeKind dk = LLVMGetTypeKind(dt);
                        if ((dk == LLVMArrayTypeKind || dk == LLVMStructTypeKind) && type_byte_size(cg, dt) > 64) {
                            const MirType *sty = NULL;
                            LLVMValueRef src_addr = resolve_path_addr_ex(cg, fn, slots, &in->src_path, &sty, ll_fn, proved_tf || allow_unchecked, in->line, in->col);
                            LLVMTypeRef slt = wky_cg_lower_type(cg, sty);
                            if (slt == dt) {
                                emit_copy_slot(cg, slots[in->dst_local], src_addr, dt);
                                break;
                            }
                        }
                        LLVMValueRef v = load_path_ex(cg, fn, slots, &in->src_path, ll_fn, proved_tf || allow_unchecked, in->line, in->col);
                        v = coerce_val(cg, v, dt, is_signed_mir_type(dmt));
                        if (mir_type_is_torch_handle(dmt)) {
                            v = emit_torch_retain(cg, v, dmt);
                            emit_drop_value(cg, ll_fn, slots[in->dst_local], dmt, 0);
                        }
                        LLVMBuildStore(cg->builder, v, slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_MOVE:
            case MIR_OP_FIELD_MOVE:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *sty = NULL;
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    LLVMValueRef src_addr = resolve_path_addr_ex(cg, fn, slots, &in->src_path, &sty, ll_fn, proved_tf || allow_unchecked, in->line, in->col);
                    LLVMTypeRef slt = wky_cg_lower_type(cg, sty);
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
                    LLVMTypeKind dk = LLVMGetTypeKind(dt);
                    if (slt == dt && (dk == LLVMArrayTypeKind || dk == LLVMStructTypeKind) && type_byte_size(cg, dt) > 64) {
                        emit_copy_slot(cg, slots[in->dst_local], src_addr, dt);
                        zero_if_owning(cg, src_addr, sty);
                        break;
                    }
                    LLVMValueRef v = (LLVMGetTypeKind(slt) == LLVMVoidTypeKind) ? LLVMConstNull(cg->i8_ty)
                                     : LLVMBuildLoad2(cg->builder, slt, src_addr, "mv");
                    zero_if_owning(cg, src_addr, sty);
                    if (mir_type_is_torch_handle(sty))
                        LLVMBuildStore(cg->builder, LLVMConstNull(cg->ptr_ty), src_addr);
                    if (dk != LLVMVoidTypeKind) {
                        v = coerce_val(cg, v, dt, is_signed_mir_type(dmt));
                        if (mir_type_is_torch_handle(dmt))
                            emit_drop_value(cg, ll_fn, slots[in->dst_local], dmt, 0);
                        LLVMBuildStore(cg->builder, v, slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_REINIT:
            case MIR_OP_STORE:
            case MIR_OP_GLOBAL_STORE:
                if (in->has_dst_path && in->has_src_path) {
                    const MirType *dty = NULL, *sty = NULL;
                    LLVMValueRef src_addr = resolve_path_addr_ex(cg, fn, slots, &in->src_path, &sty, ll_fn, proved_tf || allow_unchecked, in->line, in->col);
                    LLVMTypeRef slt = wky_cg_lower_type(cg, sty);
                    LLVMValueRef dst_addr = resolve_path_addr_ex(cg, fn, slots, &in->dst_path, &dty, ll_fn, proved_tf || allow_unchecked, in->line, in->col);
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dty);
                    LLVMTypeKind dk = LLVMGetTypeKind(dt);
                    if (slt == dt && (dk == LLVMArrayTypeKind || dk == LLVMStructTypeKind) && type_byte_size(cg, dt) > 64) {
                        if (!mir_path_equal(&in->src_path, &in->dst_path)) {
                            if ((in->op == MIR_OP_REINIT || in->op == MIR_OP_GLOBAL_STORE) &&
                                mir_type_has_heap_drop(cg->mir, dty)) {
                                LLVMValueRef tmp = build_entry_alloca(cg, ll_fn, dt, dty, "agg_reinit_tmp");
                                emit_copy_slot(cg, tmp, src_addr, dt);
                                zero_if_owning(cg, src_addr, sty);
                                emit_drop_value(cg, ll_fn, dst_addr, dty, 0);
                                emit_copy_slot(cg, dst_addr, tmp, dt);
                            } else {
                                emit_copy_slot(cg, dst_addr, src_addr, dt);
                                zero_if_owning(cg, src_addr, sty);
                            }
                        }
                        break;
                    }
                    LLVMValueRef v = (LLVMGetTypeKind(slt) == LLVMVoidTypeKind) ? LLVMConstNull(cg->i8_ty)
                                     : LLVMBuildLoad2(cg->builder, slt, src_addr, "sv");
                    if (mir_type_is_torch_handle(dty)) {
                        v = emit_torch_retain(cg, v, dty);
                        emit_drop_value(cg, ll_fn, dst_addr, dty, 0);
                    } else if (!mir_path_equal(&in->src_path, &in->dst_path)) {
                        zero_if_owning(cg, src_addr, sty);
                        if ((in->op == MIR_OP_REINIT || in->op == MIR_OP_GLOBAL_STORE) &&
                            mir_type_has_heap_drop(cg->mir, dty))
                            emit_drop_value(cg, ll_fn, dst_addr, dty, 0);
                    }
                    if (dk != LLVMVoidTypeKind) {
                        v = coerce_val(cg, v, dt, is_signed_mir_type(dty));
                        LLVMBuildStore(cg->builder, v, dst_addr);
                    }
                }
                break;

            case MIR_OP_LOAN_READ:
            case MIR_OP_LOAN_MUT:
            case MIR_OP_SUBVIEW:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *sty = NULL;
                    LLVMValueRef src_addr = resolve_path_addr_ex(cg, fn, slots, &in->src_path, &sty, ll_fn, proved_tf || allow_unchecked, in->line, in->col);
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    if (in->op == MIR_OP_LOAN_READ && in->has_src2_path &&
                        dmt && dmt->kind == MIR_TY_OPTION) {
                        LLVMTypeRef opt_ty = wky_cg_lower_type(cg, dmt);
                        LLVMValueRef raw_p = load_path(cg, fn, slots, &in->src2_path, ll_fn);
                        LLVMValueRef tag = LLVMBuildIsNotNull(cg->builder, raw_p, "map_wp_nn");
                        LLVMValueRef result = LLVMConstNull(opt_ty);
                        result = LLVMBuildInsertValue(cg->builder, result, tag, 0, "with_tag");
                        result = LLVMBuildInsertValue(cg->builder, result, raw_p, 1, "with_borrow");
                        LLVMBuildStore(cg->builder, result, slots[in->dst_local]);
                    } else if (in->op == MIR_OP_LOAN_READ && sty && sty->kind == MIR_TY_OPTION &&
                        dmt && dmt->kind == MIR_TY_OPTION) {
                        LLVMTypeRef src_ty = wky_cg_lower_type(cg, sty);
                        LLVMTypeRef opt_ty = wky_cg_lower_type(cg, dmt);
                        LLVMValueRef tag_ptr = LLVMBuildStructGEP2(cg->builder, src_ty, src_addr, 0, "opt_tag");
                        LLVMValueRef tag = LLVMBuildLoad2(cg->builder, cg->i1_ty, tag_ptr, "opt_present");
                        LLVMValueRef payload = LLVMBuildStructGEP2(cg->builder, src_ty, src_addr, 1, "opt_payload");
                        LLVMValueRef borrowed = LLVMBuildSelect(cg->builder, tag, payload,
                                                                LLVMConstNull(cg->ptr_ty), "opt_borrow");
                        LLVMValueRef result = LLVMConstNull(opt_ty);
                        result = LLVMBuildInsertValue(cg->builder, result, tag, 0, "with_tag");
                        result = LLVMBuildInsertValue(cg->builder, result, borrowed, 1, "with_borrow");
                        LLVMBuildStore(cg->builder, result, slots[in->dst_local]);
                    } else if (in->op == MIR_OP_LOAN_READ && sty && sty->kind == MIR_TY_VIEW_SLICE &&
                               dmt && dmt->kind == MIR_TY_OPTION) {
                        LLVMTypeRef slice_ty = wky_cg_slice_type(cg);
                        LLVMTypeRef opt_ty = wky_cg_lower_type(cg, dmt);
                        LLVMValueRef slice = LLVMBuildLoad2(cg->builder, slice_ty, src_addr, "prefix_slice");
                        LLVMValueRef pointer = LLVMBuildExtractValue(cg->builder, slice, 0, "prefix_data");
                        LLVMValueRef length = LLVMBuildExtractValue(cg->builder, slice, 1, "prefix_len");
                        const MirType *array = dmt->inner->inner;
                        LLVMValueRef tag = LLVMBuildICmp(cg->builder, LLVMIntUGE, length,
                            LLVMConstInt(cg->i64_ty, array->array_len, 0), "prefix_present");
                        LLVMValueRef fallback = LLVMConstNull(cg->ptr_ty);
                        if (!array->array_len) {
                            LLVMTypeRef zero = wky_cg_lower_type(cg, array);
                            LLVMValueRef storage = LLVMAddGlobal(cg->mod, zero, "wky_empty_prefix");
                            LLVMSetLinkage(storage, LLVMPrivateLinkage);
                            LLVMSetGlobalConstant(storage, 1);
                            LLVMSetInitializer(storage, LLVMConstNull(zero));
                            pointer = LLVMBuildSelect(cg->builder,
                                LLVMBuildIsNull(cg->builder, pointer, "prefix_empty"), storage, pointer, "prefix_nonnull");
                        }
                        LLVMValueRef borrowed = LLVMBuildSelect(cg->builder, tag, pointer, fallback, "prefix_borrow");
                        LLVMValueRef result = LLVMConstNull(opt_ty);
                        result = LLVMBuildInsertValue(cg->builder, result, tag, 0, "with_tag");
                        result = LLVMBuildInsertValue(cg->builder, result, borrowed, 1, "with_borrow");
                        LLVMBuildStore(cg->builder, result, slots[in->dst_local]);
                    } else if (fn->locals[in->dst_local].is_ref_slot) {
                        if (sty && sty->kind == MIR_TY_RAW_PTR && (!dmt || dmt->kind != MIR_TY_RAW_PTR)) {
                            LLVMValueRef p = LLVMBuildLoad2(cg->builder, cg->ptr_ty, src_addr, "entry_p");
                            emit_trap_if(cg, ll_fn, LLVMBuildIsNull(cg->builder, p, "entry_null"));
                            LLVMBuildStore(cg->builder, p, slots[in->dst_local]);
                        } else {
                            LLVMBuildStore(cg->builder, src_addr, slots[in->dst_local]);
                        }
                    } else if (dmt && (dmt->kind == MIR_TY_VIEW_REF || dmt->kind == MIR_TY_RAW_PTR)) {
                        if (!in->address_of_storage && sty && (sty->kind == MIR_TY_VIEW_REF || sty->kind == MIR_TY_RAW_PTR))
                            src_addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, src_addr, "ref_fwd");
                        LLVMBuildStore(cg->builder, src_addr, slots[in->dst_local]);
                    } else if (dmt && dmt->kind == MIR_TY_VIEW_SLICE) {
                        LLVMTypeRef st = wky_cg_slice_type(cg);
                        LLVMValueRef sl = LLVMConstNull(st);
                        if (sty && sty->kind == MIR_TY_VIEW_SLICE) {
                            sl = LLVMBuildLoad2(cg->builder, st, src_addr, "sdup");
                        } else if (sty && sty->kind == MIR_TY_VEC) {
                            LLVMTypeRef vt = wky_cg_vec_type(cg);
                            LLVMValueRef dp = LLVMBuildLoad2(cg->builder, cg->ptr_ty, LLVMBuildStructGEP2(cg->builder, vt, src_addr, 0, "vdp"), "vd");
                            LLVMValueRef ln = LLVMBuildLoad2(cg->builder, cg->i64_ty, LLVMBuildStructGEP2(cg->builder, vt, src_addr, 1, "vlp"), "vl");
                            sl = LLVMBuildInsertValue(cg->builder, sl, dp, 0, "s0");
                            sl = LLVMBuildInsertValue(cg->builder, sl, ln, 1, "s1");
                        } else if (sty && sty->kind == MIR_TY_ARRAY) {
                            sl = LLVMBuildInsertValue(cg->builder, sl, src_addr, 0, "s0");
                            sl = LLVMBuildInsertValue(cg->builder, sl, LLVMConstInt(cg->i64_ty, sty->array_len, 0), 1, "s1");
                        } else if (sty && (sty->kind == MIR_TY_OWNER || sty->kind == MIR_TY_HEAP)) {
                            LLVMValueRef p = LLVMBuildLoad2(cg->builder, cg->ptr_ty, src_addr, "op");
                            sl = LLVMBuildInsertValue(cg->builder, sl, p, 0, "s0");
                            sl = LLVMBuildInsertValue(cg->builder, sl, LLVMConstInt(cg->i64_ty, 1, 0), 1, "s1");
                        } else {
                            sl = LLVMBuildInsertValue(cg->builder, sl, src_addr, 0, "s0");
                            sl = LLVMBuildInsertValue(cg->builder, sl, LLVMConstInt(cg->i64_ty, 1, 0), 1, "s1");
                        }
                        LLVMBuildStore(cg->builder, sl, slots[in->dst_local]);
                    } else if (sty && dmt && mir_types_equal(sty, dmt)) {
                        LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
                        LLVMBuildStore(cg->builder, LLVMBuildLoad2(cg->builder, dt, src_addr, "sv"), slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_VEC_RESERVE: {
                const MirType *vt = NULL;
                LLVMValueRef slot = resolve_path_addr(cg, fn, slots, &in->dst_path, &vt, ll_fn);
                LLVMValueRef requested = load_path(cg, fn, slots, &in->src_path, ll_fn);
                LLVMValueRef ok = emit_vec_reserve(cg, ll_fn, slot, vt->inner, requested);
                if (in->dst_local != MIR_NO_LOCAL)
                    LLVMBuildStore(cg->builder, ok, slots[in->dst_local]);
                else
                    emit_trap_if(cg, ll_fn, LLVMBuildNot(cg->builder, ok, "reserve_failed"));
                break;
            }

            case MIR_OP_VEC_CAPACITY: {
                LLVMValueRef slot = resolve_path_addr(cg, fn, slots, &in->src_path, NULL, ll_fn);
                LLVMValueRef field = LLVMBuildStructGEP2(cg->builder, wky_cg_vec_type(cg), slot, 2, "capacity_slot");
                LLVMBuildStore(cg->builder, LLVMBuildLoad2(cg->builder, cg->i64_ty, field, "capacity"),
                               slots[in->dst_local]);
                break;
            }

            case MIR_OP_VEC_PUSH:
                if (in->has_dst_path && in->has_src_path) {
                    const MirType *vty = NULL, *esty = NULL;
                    LLVMValueRef vslot = resolve_path_addr(cg, fn, slots, &in->dst_path, &vty, ll_fn);
                    LLVMValueRef eslot = resolve_path_addr(cg, fn, slots, &in->src_path, &esty, ll_fn);
                    LLVMValueRef ev = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    zero_if_owning(cg, eslot, esty);
                    const MirType *et = (vty && vty->inner) ? vty->inner : fn->locals[in->src_path.root_local].type;
                    emit_vec_push(cg, ll_fn, vslot, et, ev, proved_tf);
                }
                break;

            case MIR_OP_VEC_POP:
                if (in->has_src_path) {
                    const MirType *vty = NULL;
                    LLVMValueRef vslot = resolve_path_addr(cg, fn, slots, &in->src_path, &vty, ll_fn);
                    const MirType *et = (vty && vty->inner) ? vty->inner :
                        (in->dst_local != MIR_NO_LOCAL ? fn->locals[in->dst_local].type : NULL);
                    LLVMValueRef val = emit_vec_pop(cg, ll_fn, vslot, et, proved_tf);
                    if (in->dst_local != MIR_NO_LOCAL) {
                        LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                        if (LLVMGetTypeKind(dt) != LLVMVoidTypeKind)
                            LLVMBuildStore(cg->builder, coerce_val(cg, val, dt, 0), slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_UNOP:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
                    LLVMValueRef sv = coerce_val(cg, load_path(cg, fn, slots, &in->src_path, ll_fn), dt, is_signed_mir_type(dmt));
                    LLVMValueRef res = sv;
                    if (in->sub_op == MIR_UN_NOT) res = LLVMBuildXor(cg->builder, sv, LLVMConstInt(cg->i1_ty, 1, 0), "lnot");
                    else if (in->sub_op == MIR_UN_BNOT) res = LLVMBuildNot(cg->builder, sv, "bnot");
                    else if (in->sub_op == MIR_UN_NEG)
                        res = is_float_mir_type(dmt) ? LLVMBuildFNeg(cg->builder, sv, "fneg")
                                                     : LLVMBuildNeg(cg->builder, sv, "neg");
                    LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
                }
                break;

            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path && in->has_src2_path) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
                    LLVMValueRef lhs = coerce_val(cg, load_path_ex(cg, fn, slots, &in->src_path, ll_fn, proved_tf || allow_unchecked, in->line, in->col), dt, is_signed_mir_type(dmt));
                    LLVMValueRef rhs = coerce_val(cg, load_path_ex(cg, fn, slots, &in->src2_path, ll_fn, proved_tf || allow_unchecked, in->line, in->col), dt, is_signed_mir_type(dmt));
                    LLVMValueRef res = NULL;
                    int sgn = is_signed_mir_type(dmt);
                    if (is_float_mir_type(dmt)) {
                        switch (in->sub_op) {
                        case MIR_BIN_ADD: res = LLVMBuildFAdd(cg->builder, lhs, rhs, "fadd"); break;
                        case MIR_BIN_SUB: res = LLVMBuildFSub(cg->builder, lhs, rhs, "fsub"); break;
                        case MIR_BIN_MUL: res = LLVMBuildFMul(cg->builder, lhs, rhs, "fmul"); break;
                        case MIR_BIN_DIV: res = LLVMBuildFDiv(cg->builder, lhs, rhs, "fdiv"); break;
                        case MIR_BIN_MOD: res = LLVMBuildFRem(cg->builder, lhs, rhs, "frem"); break;
                        default: res = lhs; break;
                        }
                        apply_fast_math(fn, res);
                    } else if (in->op == MIR_OP_CHECKED_BINOP && !allow_unchecked &&
                               (in->sub_op == MIR_BIN_ADD || in->sub_op == MIR_BIN_SUB || in->sub_op == MIR_BIN_MUL)) {
                        if (proved_tf) {
                            (void)wky_mir_report_site(cg, fn->name, in->line, in->col, "overflow_check",
                                                      "arithmetic overflow", "discharged by MIR/SMT contract verification");
                            if (in->sub_op == MIR_BIN_ADD)
                                res = sgn ? LLVMBuildNSWAdd(cg->builder, lhs, rhs, "add_nsw")
                                          : LLVMBuildNUWAdd(cg->builder, lhs, rhs, "add_nuw");
                            else if (in->sub_op == MIR_BIN_SUB)
                                res = sgn ? LLVMBuildNSWSub(cg->builder, lhs, rhs, "sub_nsw")
                                          : LLVMBuildNUWSub(cg->builder, lhs, rhs, "sub_nuw");
                            else
                                res = sgn ? LLVMBuildNSWMul(cg->builder, lhs, rhs, "mul_nsw")
                                          : LLVMBuildNUWMul(cg->builder, lhs, rhs, "mul_nuw");
                        } else {
                            LLVMMetadataRef site = wky_mir_report_site(cg, fn->name, in->line, in->col,
                                                                       "overflow_check", "arithmetic overflow", NULL);
                            const char *iname =
                                in->sub_op == MIR_BIN_ADD ? (sgn ? "llvm.sadd.with.overflow" : "llvm.uadd.with.overflow") :
                                in->sub_op == MIR_BIN_SUB ? (sgn ? "llvm.ssub.with.overflow" : "llvm.usub.with.overflow") :
                                                            (sgn ? "llvm.smul.with.overflow" : "llvm.umul.with.overflow");
                            LLVMValueRef ovfn = LLVMGetIntrinsicDeclaration(cg->mod, LLVMLookupIntrinsicID(iname, strlen(iname)), &dt, 1);
                            LLVMValueRef pair = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ovfn), ovfn, (LLVMValueRef[]){ lhs, rhs }, 2, "ovp");
                            wky_mir_report_attach(cg, pair, site);
                            res = LLVMBuildExtractValue(cg->builder, pair, 0, "res");
                            LLVMValueRef ov = LLVMBuildExtractValue(cg->builder, pair, 1, "ov");
                            emit_trap_if_site_msg(cg, ll_fn, ov, site, "Whisky: trap: arithmetic overflow\n");
                        }
                    } else {
                        switch (in->sub_op) {
                        case MIR_BIN_ADD: res = LLVMBuildAdd(cg->builder, lhs, rhs, "add"); break;
                        case MIR_BIN_SUB: res = LLVMBuildSub(cg->builder, lhs, rhs, "sub"); break;
                        case MIR_BIN_MUL: res = LLVMBuildMul(cg->builder, lhs, rhs, "mul"); break;
                        case MIR_BIN_DIV:
                        case MIR_BIN_MOD: {
                            int is_div = (in->sub_op == MIR_BIN_DIV);
                            if (in->op == MIR_OP_CHECKED_BINOP && !proved_tf && !allow_unchecked) {
                                LLVMMetadataRef site = wky_mir_report_site(cg, fn->name, in->line, in->col,
                                                                           "div_check", is_div ? "division trap" : "modulo trap", NULL);
                                LLVMValueRef div0 = LLVMBuildICmp(cg->builder, LLVMIntEQ, rhs, LLVMConstNull(dt), is_div ? "div0" : "mod0");
                                LLVMValueRef trap_cond = div0;
                                if (sgn && LLVMGetTypeKind(dt) == LLVMIntegerTypeKind) {
                                    unsigned bw = LLVMGetIntTypeWidth(dt);
                                    LLVMValueRef min_v;
                                    if (bw == 128) {
                                        uint64_t min_w[2] = { 0ULL, UINT64_C(1) << 63 };
                                        min_v = LLVMConstIntOfArbitraryPrecision(dt, 2, min_w);
                                    } else {
                                        uint64_t min_u = (bw >= 64) ? (1ULL << 63) : (1ULL << (bw - 1));
                                        min_v = LLVMConstInt(dt, min_u, 0);
                                    }
                                    LLVMValueRef is_min = LLVMBuildICmp(cg->builder, LLVMIntEQ, lhs, min_v, "is_min");
                                    LLVMValueRef is_m1 = LLVMBuildICmp(cg->builder, LLVMIntEQ, rhs, LLVMConstAllOnes(dt), "is_m1");
                                    trap_cond = LLVMBuildOr(cg->builder, div0, LLVMBuildAnd(cg->builder, is_min, is_m1, "sdiv_ov"), "div_trap");
                                }
                                wky_mir_report_attach(cg, trap_cond, site);
                                char div_msg[512] = "";
                                if (cg->opts) {
                                    const char *tf = fn->file ? fn->file : (cg->mir->source_file ? cg->mir->source_file : "<wky>");
                                    snprintf(div_msg, sizeof(div_msg), "invalid integer division at %s:%u\n", tf, in->line);
                                }
                                emit_trap_if_site_msg(cg, ll_fn, trap_cond, site, div_msg[0] ? div_msg : NULL);
                            } else if (proved_tf) {
                                (void)wky_mir_report_site(cg, fn->name, in->line, in->col, "div_check",
                                                          is_div ? "division trap" : "modulo trap",
                                                          "discharged by MIR/SMT contract verification");
                            }
                            if (LLVMGetTypeKind(dt) == LLVMIntegerTypeKind &&
                                LLVMGetIntTypeWidth(dt) == 128 &&
                                !LLVMIsAConstantInt(rhs)) {
                                LLVMTypeRef ps[2] = { dt, dt };
                                LLVMValueRef dfn = LLVMGetNamedFunction(cg->mod, "__wky_udiv128");
                                if (!dfn) {
                                    dfn = LLVMAddFunction(cg->mod, "__wky_udiv128",
                                                          LLVMFunctionType(dt, ps, 2, 0));
                                    unsigned nw = LLVMGetEnumAttributeKindForName("nounwind", 8);
                                    unsigned wr = LLVMGetEnumAttributeKindForName("willreturn", 10);
                                    unsigned mem = LLVMGetEnumAttributeKindForName("memory", 6);
                                    if (nw) LLVMAddAttributeAtIndex(dfn, LLVMAttributeFunctionIndex,
                                                                    LLVMCreateEnumAttribute(cg->ctx, nw, 0));
                                    if (wr) LLVMAddAttributeAtIndex(dfn, LLVMAttributeFunctionIndex,
                                                                    LLVMCreateEnumAttribute(cg->ctx, wr, 0));
                                    if (mem) LLVMAddAttributeAtIndex(dfn, LLVMAttributeFunctionIndex,
                                                                     LLVMCreateEnumAttribute(cg->ctx, mem, 0));
                                }
                                if (sgn) {
                                    LLVMValueRef zero128 = LLVMConstNull(dt);
                                    LLVMValueRef lneg = LLVMBuildICmp(cg->builder, LLVMIntSLT, lhs, zero128, "lneg");
                                    LLVMValueRef rneg = LLVMBuildICmp(cg->builder, LLVMIntSLT, rhs, zero128, "rneg");
                                    LLVMValueRef al = LLVMBuildSelect(cg->builder, lneg, LLVMBuildNeg(cg->builder, lhs, "al"), lhs, "al");
                                    LLVMValueRef ar = LLVMBuildSelect(cg->builder, rneg, LLVMBuildNeg(cg->builder, rhs, "ar"), rhs, "ar");
                                    LLVMValueRef uq = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(dfn), dfn,
                                                                     (LLVMValueRef[]){ al, ar }, 2, "uq128");
                                    if (is_div) {
                                        LLVMValueRef qneg = LLVMBuildXor(cg->builder, lneg, rneg, "qneg");
                                        res = LLVMBuildSelect(cg->builder, qneg, LLVMBuildNeg(cg->builder, uq, "nq"), uq, "sdiv128");
                                    } else {
                                        LLVMValueRef urem = LLVMBuildSub(cg->builder, al, LLVMBuildMul(cg->builder, uq, ar, "qdr"), "ur128");
                                        res = LLVMBuildSelect(cg->builder, lneg, LLVMBuildNeg(cg->builder, urem, "nr"), urem, "srem128");
                                    }
                                } else {
                                    LLVMValueRef uq = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(dfn), dfn,
                                                                     (LLVMValueRef[]){ lhs, rhs }, 2, "uq128");
                                    if (is_div) res = uq;
                                    else res = LLVMBuildSub(cg->builder, lhs, LLVMBuildMul(cg->builder, uq, rhs, "qdr"), "urem128");
                                }
                            } else {
                                if (is_div) res = sgn ? LLVMBuildSDiv(cg->builder, lhs, rhs, "sdiv") : LLVMBuildUDiv(cg->builder, lhs, rhs, "udiv");
                                else res = sgn ? LLVMBuildSRem(cg->builder, lhs, rhs, "srem") : LLVMBuildURem(cg->builder, lhs, rhs, "urem");
                            }
                            break;
                        }
                        case MIR_BIN_AND: res = LLVMBuildAnd(cg->builder, lhs, rhs, "and"); break;
                        case MIR_BIN_OR:  res = LLVMBuildOr(cg->builder, lhs, rhs, "or"); break;
                        case MIR_BIN_XOR: res = LLVMBuildXor(cg->builder, lhs, rhs, "xor"); break;
                        case MIR_BIN_SHL:
                        case MIR_BIN_SHR: {
                            if (!proved_tf && !allow_unchecked && LLVMGetTypeKind(dt) == LLVMIntegerTypeKind) {
                                unsigned bw = LLVMGetIntTypeWidth(dt);
                                int64_t cval = 0;
                                int static_ok = (bw <= 64 && LLVMIsAConstantInt(rhs) && LLVMConstIntGetZExtValue(rhs) < bw) ||
                                    (in->src2_path.proj_count == 0 &&
                                     mir_local_const_in_block(blk, ii, in->src2_path.root_local, &cval) &&
                                     cval >= 0 && (uint64_t)cval < bw);
                                if (!static_ok) {
                                    LLVMValueRef sh_oob = LLVMBuildICmp(cg->builder, LLVMIntUGE, rhs, LLVMConstInt(dt, bw, 0), "sh_oob");
                                    emit_trap_if_site_msg(cg, ll_fn, sh_oob, NULL,
                                                          "Whisky: trap: shift count out of range\n");
                                }
                            }
                            if (in->sub_op == MIR_BIN_SHL) res = LLVMBuildShl(cg->builder, lhs, rhs, "shl");
                            else res = sgn ? LLVMBuildAShr(cg->builder, lhs, rhs, "ashr") : LLVMBuildLShr(cg->builder, lhs, rhs, "lshr");
                            break;
                        }
                        default: res = lhs; break;
                        }
                    }
                    LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
                }
                break;

            case MIR_OP_CMP:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path && in->has_src2_path) {
                    const MirType *ltm = NULL;
                    const MirType *rtm = NULL;
                    LLVMValueRef laddr = resolve_path_addr(cg, fn, slots, &in->src_path, &ltm, ll_fn);
                    LLVMValueRef raddr = resolve_path_addr(cg, fn, slots, &in->src2_path, &rtm, ll_fn);
                    LLVMTypeRef lhs_ty = wky_cg_lower_type(cg, ltm);
                    LLVMTypeRef rhs_ty = wky_cg_lower_type(cg, rtm);
                    LLVMValueRef lhs = LLVMBuildLoad2(cg->builder, lhs_ty, laddr, "cmp_l");
                    LLVMValueRef raw_rhs = LLVMBuildLoad2(cg->builder, rhs_ty, raddr, "cmp_r");
                    LLVMValueRef cmp = NULL;
                    if (ltm && ltm->kind == MIR_TY_OPTION && rtm && rtm->kind == MIR_TY_OPTION &&
                        LLVMGetTypeKind(lhs_ty) == LLVMStructTypeKind &&
                        LLVMCountStructElementTypes(lhs_ty) == 2 &&
                        (in->sub_op == MIR_CMP_EQ || in->sub_op == MIR_CMP_NE) &&
                        rhs_ty == lhs_ty) {
                        LLVMValueRef t1 = LLVMBuildExtractValue(cg->builder, lhs, 0, "opt_t1");
                        LLVMValueRef t2 = LLVMBuildExtractValue(cg->builder, raw_rhs, 0, "opt_t2");
                        LLVMValueRef tag_eq = LLVMBuildICmp(cg->builder, LLVMIntEQ, t1, t2, "opt_teq");
                        LLVMValueRef p1 = LLVMBuildExtractValue(cg->builder, lhs, 1, "opt_p1");
                        LLVMValueRef p2 = LLVMBuildExtractValue(cg->builder, raw_rhs, 1, "opt_p2");
                        LLVMTypeKind ptk = LLVMGetTypeKind(LLVMTypeOf(p1));
                        LLVMValueRef peq = NULL;
                        if (ptk == LLVMIntegerTypeKind || ptk == LLVMPointerTypeKind) {
                            peq = LLVMBuildICmp(cg->builder, LLVMIntEQ, p1, p2, "opt_peq");
                        } else if (ptk == LLVMHalfTypeKind || ptk == LLVMBFloatTypeKind ||
                                   ptk == LLVMFloatTypeKind || ptk == LLVMDoubleTypeKind) {
                            peq = LLVMBuildFCmp(cg->builder, LLVMRealOEQ, p1, p2, "opt_fpeq");
                        } else {
                            set_err(err_buf, err_cap, "equality comparison on non-scalar option payload is unsupported; use 'match'");
                            cg->in_secret_fn = prev_secret;
                            free(local_addr_taken); free(bbs); free(slots);
                            return 0;
                        }
                        LLVMValueRef payload_ok = LLVMBuildSelect(
                            cg->builder, t1, peq, LLVMConstInt(cg->i1_ty, 1, 0), "opt_psel");
                        LLVMValueRef eq = LLVMBuildAnd(cg->builder, tag_eq, payload_ok, "opt_eq");
                        cmp = (in->sub_op == MIR_CMP_NE) ? LLVMBuildNot(cg->builder, eq, "opt_ne") : eq;
                    } else if (LLVMGetTypeKind(lhs_ty) == LLVMStructTypeKind ||
                               LLVMGetTypeKind(lhs_ty) == LLVMArrayTypeKind) {
                        set_err(err_buf, err_cap, "equality comparison on aggregate value is unsupported; use 'match' or compare fields");
                        cg->in_secret_fn = prev_secret;
                        free(local_addr_taken); free(bbs); free(slots);
                        return 0;
                    } else {
                        LLVMValueRef rhs = coerce_val(cg, raw_rhs, lhs_ty, is_signed_mir_type(ltm));
                        if (is_float_mir_type(ltm)) {
                            LLVMRealPredicate pred =
                                in->sub_op == MIR_CMP_EQ ? LLVMRealOEQ :
                                in->sub_op == MIR_CMP_NE ? LLVMRealUNE :
                                in->sub_op == MIR_CMP_LT ? LLVMRealOLT :
                                in->sub_op == MIR_CMP_LE ? LLVMRealOLE :
                                in->sub_op == MIR_CMP_GT ? LLVMRealOGT : LLVMRealOGE;
                            cmp = LLVMBuildFCmp(cg->builder, pred, lhs, rhs, "fcmp");
                        } else {
                            int sgn = is_signed_mir_type(ltm);
                            LLVMIntPredicate pred =
                                in->sub_op == MIR_CMP_EQ ? LLVMIntEQ :
                                in->sub_op == MIR_CMP_NE ? LLVMIntNE :
                                in->sub_op == MIR_CMP_LT ? (sgn ? LLVMIntSLT : LLVMIntULT) :
                                in->sub_op == MIR_CMP_LE ? (sgn ? LLVMIntSLE : LLVMIntULE) :
                                in->sub_op == MIR_CMP_GT ? (sgn ? LLVMIntSGT : LLVMIntUGT) :
                                                           (sgn ? LLVMIntSGE : LLVMIntUGE);
                            cmp = LLVMBuildICmp(cg->builder, pred, lhs, rhs, "icmp");
                        }
                    }
                    LLVMBuildStore(cg->builder, cmp, slots[in->dst_local]);
                }
                break;

            case MIR_OP_CAST:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    const MirType *smt = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &smt, ll_fn);
                    LLVMTypeRef src_ty = wky_cg_lower_type(cg, smt);
                    LLVMValueRef v = LLVMGetTypeKind(src_ty) == LLVMVoidTypeKind ? LLVMConstNull(cg->i8_ty) :
                        LLVMBuildLoad2(cg->builder, src_ty, addr, "cast_source");
                    int cast_policy = proved_tf ? MIR_CAST_PLAIN : (int)in->int_imm;
                    LLVMBuildStore(cg->builder, emit_numeric_conversion(cg, ll_fn, v, smt, dmt, cast_policy),
                                   slots[in->dst_local]);
                }
                break;

            case MIR_OP_BOX_LAMBDA_NEW: {
                if (in->dst_local == MIR_NO_LOCAL) break;
                const MirType *box_ty = fn->locals[in->dst_local].type;
                const MirType *src_ty = NULL;
                LLVMValueRef src_addr = in->has_src_path
                    ? resolve_path_addr(cg, fn, slots, &in->src_path, &src_ty, ll_fn) : NULL;
                int is_plain_fn = (in->int_imm == 0 && in->aux_name &&
                                   mir_find_func(cg->mir, in->aux_name) != NULL);
                LLVMValueRef tramp = NULL, drop_fn = NULL;
                emit_box_lambda_trampolines(cg, box_ty, src_ty, in->callee_name,
                                            in->aux_name, is_plain_fn, &tramp, &drop_fn);
                LLVMValueRef env_ptr = LLVMConstNull(cg->ptr_ty);
                if (in->int_imm > 0 && src_addr && src_ty) {
                    LLVMTypeRef slt = wky_cg_lower_type(cg, src_ty);
                    uint64_t env_sz = wky_cg_type_size(cg, src_ty);
                    if (env_sz == 0) env_sz = 1;
                    LLVMValueRef malloc_fn = LLVMGetNamedFunction(cg->mod, "malloc");
                    if (!malloc_fn) {
                        LLVMTypeRef mps[1] = { cg->i64_ty };
                        malloc_fn = LLVMAddFunction(cg->mod, "malloc",
                            LLVMFunctionType(cg->ptr_ty, mps, 1, 0));
                    }
                    LLVMValueRef sz_v = LLVMConstInt(cg->i64_ty, env_sz, 0);
                    env_ptr = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(malloc_fn),
                                             malloc_fn, &sz_v, 1, "bl_env");
                    emit_trap_if_site_msg(cg, ll_fn, LLVMBuildIsNull(cg->builder, env_ptr, "bl_oom"),
                                          NULL, "Whisky: trap: out of memory allocating box_lambda\n");
                    emit_copy_slot(cg, env_ptr, src_addr, slt);
                    zero_if_owning(cg, src_addr, src_ty);
                }
                LLVMTypeRef bt = wky_cg_box_lambda_type(cg);
                LLVMValueRef bv = LLVMConstNull(bt);
                bv = LLVMBuildInsertValue(cg->builder, bv, tramp ? tramp : LLVMConstNull(cg->ptr_ty), 0, "bl_f");
                bv = LLVMBuildInsertValue(cg->builder, bv,
                    (in->int_imm > 0 && drop_fn) ? drop_fn : LLVMConstNull(cg->ptr_ty), 1, "bl_d");
                bv = LLVMBuildInsertValue(cg->builder, bv, env_ptr, 2, "bl_e");
                LLVMBuildStore(cg->builder, bv, slots[in->dst_local]);
                break;
            }

            case MIR_OP_BOX_LAMBDA_CALL: {
                if (!in->has_src_path) break;
                const MirType *box_ty = NULL;
                LLVMValueRef box_addr = resolve_path_addr(cg, fn, slots, &in->src_path, &box_ty, ll_fn);
                LLVMTypeRef bt = wky_cg_box_lambda_type(cg);
                LLVMValueRef bv = LLVMBuildLoad2(cg->builder, bt, box_addr, "bl_val");
                LLVMValueRef fp = LLVMBuildExtractValue(cg->builder, bv, 0, "bl_fp");
                LLVMValueRef ep = LLVMBuildExtractValue(cg->builder, bv, 2, "bl_ep");
                if (box_ty && box_ty->kind == MIR_TY_BOX_LAMBDA && box_ty->lambda_kind == 2)
                    LLVMBuildStore(cg->builder, LLVMConstNull(bt), box_addr);
                LLVMValueRef is_null = LLVMBuildIsNull(cg->builder, fp, "bl_null");
                LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "bl_null_trap");
                LLVMBasicBlockRef ok_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "bl_ok");
                LLVMBuildCondBr(cg->builder, is_null, fail_bb, ok_bb);
                LLVMPositionBuilderAtEnd(cg->builder, fail_bb);
                LLVMValueRef nct = get_null_cb_trap_fn(cg);
                LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(nct), nct, NULL, 0, "");
                LLVMBuildUnreachable(cg->builder);
                LLVMPositionBuilderAtEnd(cg->builder, ok_bb);

                const MirType *ret_mty = (box_ty && box_ty->cb_ret) ? box_ty->cb_ret
                    : (in->dst_local != MIR_NO_LOCAL ? fn->locals[in->dst_local].type : NULL);
                int sret = wky_cg_return_via_sret_type(cg, ret_mty, 0, 0, NULL);
                LLVMTypeRef ret_lt = sret ? LLVMVoidTypeInContext(cg->ctx) : wky_cg_lower_type(cg, ret_mty);
                LLVMValueRef sret_dst = NULL;
                LLVMTypeRef sret_ct = NULL;
                if (sret && ret_mty) {
                    sret_ct = wky_cg_lower_type(cg, ret_mty);
                    sret_dst = (in->dst_local != MIR_NO_LOCAL && slots[in->dst_local] &&
                                wky_cg_lower_type(cg, fn->locals[in->dst_local].type) == sret_ct)
                                   ? slots[in->dst_local]
                                   : build_entry_alloca(cg, ll_fn, sret_ct, ret_mty, "bl_sret");
                }
                uint32_t total_ac = in->arg_count + 1u + (sret ? 1u : 0u);
                LLVMValueRef *argv = calloc(total_ac, sizeof(*argv));
                LLVMTypeRef *arg_tys = calloc(total_ac, sizeof(*arg_tys));
                uint32_t oi = 0;
                if (sret) { argv[oi] = sret_dst; arg_tys[oi] = cg->ptr_ty; oi++; }
                argv[oi] = ep; arg_tys[oi] = cg->ptr_ty; oi++;
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    const MirType *pm = (box_ty && ai < box_ty->cb_param_count) ? box_ty->cb_params[ai].type : NULL;
                    MirAccessMode pmode = (box_ty && ai < box_ty->cb_param_count) ? box_ty->cb_params[ai].mode : MIR_MODE_COPY;
                    const MirType *aty = NULL;
                    LLVMValueRef aslot = resolve_path_addr(cg, fn, slots, &in->args[ai].path, &aty, ll_fn);
                    if (pm && wky_cg_pass_by_ptr(cg, pm, pmode)) {
                        argv[oi] = aslot;
                        arg_tys[oi] = cg->ptr_ty;
                    } else {
                        LLVMTypeRef alt = wky_cg_lower_type(cg, aty);
                        LLVMValueRef av = (LLVMGetTypeKind(alt) == LLVMVoidTypeKind)
                            ? LLVMConstNull(cg->i8_ty) : LLVMBuildLoad2(cg->builder, alt, aslot, "bl_arg");
                        if (pmode == MIR_MODE_TAKE) zero_if_owning(cg, aslot, aty);
                        if (pm) {
                            LLVMTypeRef pt = wky_cg_lower_type(cg, pm);
                            av = coerce_val(cg, av, pt, is_float_mir_type(aty) ? is_signed_mir_type(pm) : is_signed_mir_type(aty));
                        }
                        argv[oi] = av;
                        arg_tys[oi] = LLVMTypeOf(av);
                    }
                    oi++;
                }
                LLVMTypeRef tft = LLVMFunctionType(ret_lt, arg_tys, total_ac, 0);
                LLVMValueRef res = LLVMBuildCall2(cg->builder, tft, fp, argv, total_ac, "");
                free(arg_tys); free(argv);
                if (sret) {
                    if (in->dst_local != MIR_NO_LOCAL && slots[in->dst_local] &&
                        sret_dst != slots[in->dst_local] &&
                        wky_cg_lower_type(cg, fn->locals[in->dst_local].type) == sret_ct)
                        emit_copy_slot(cg, slots[in->dst_local], sret_dst, sret_ct);
                } else if (in->dst_local != MIR_NO_LOCAL && res && LLVMGetTypeKind(LLVMTypeOf(res)) != LLVMVoidTypeKind) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
                    if (LLVMGetTypeKind(dt) != LLVMVoidTypeKind)
                        LLVMBuildStore(cg->builder, coerce_val(cg, res, dt, is_signed_mir_type(dmt)),
                                       slots[in->dst_local]);
                }
                break;
            }

            case MIR_OP_CALL:
            case MIR_OP_CALL_INDIRECT: {
                const MirFunc *callee = (in->op == MIR_OP_CALL) ? mir_find_func(cg->mir, in->callee_name) : NULL;
                if (in->op == MIR_OP_CALL && !callee) {
                    char msg[256];
                    snprintf(msg, sizeof(msg), "undefined call target `%s`", in->callee_name ? in->callee_name : "?");
                    set_err(err_buf, err_cap, msg);
                    cg->in_secret_fn = prev_secret;
                    free(local_addr_taken); free(bbs); free(slots);
                    return 0;
                }
                const MirType *cb_ty = NULL;
                LLVMValueRef fn_val = NULL;
                if (callee) {
                    LLVMValueRef proven_val = NULL;
                    if (cg->mir->contracts_verified && !cg->mir->draft_mode && !cg->mir->reinstate_checks &&
                        !fn->assurance.is_draft && (in->proof_flags & MIR_INSN_PROVED_REQUIRES)) {
                        char *pname = make_proven_func_name(cg->arena, callee->name);
                        proven_val = LLVMGetNamedFunction(cg->mod, pname);
                    }
                    fn_val = proven_val ? proven_val : LLVMGetNamedFunction(cg->mod, callee->name);
                } else {
                    cb_ty = (in->has_src_path && in->src_path.root_local < fn->local_count)
                                ? fn->locals[in->src_path.root_local].type : NULL;
                    fn_val = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    /* Null callback runtime check! */
                    LLVMValueRef is_null = LLVMBuildIsNull(cg->builder, fn_val, "cb_null");
                    LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "cb_null_trap");
                    LLVMBasicBlockRef ok_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "cb_ok");
                    LLVMBuildCondBr(cg->builder, is_null, fail_bb, ok_bb);
                    LLVMPositionBuilderAtEnd(cg->builder, fail_bb);
                    LLVMValueRef nct = get_null_cb_trap_fn(cg);
                    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(nct), nct, NULL, 0, "");
                    LLVMBuildUnreachable(cg->builder);
                    LLVMPositionBuilderAtEnd(cg->builder, ok_bb);
                }
                LLVMValueRef *argv = in->arg_count ? calloc(in->arg_count, sizeof(*argv)) : NULL;
                LLVMTypeRef *arg_tys = in->arg_count ? calloc(in->arg_count, sizeof(*arg_tys)) : NULL;
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    const MirType *param_mty = NULL;
                    MirAccessMode param_mode = MIR_MODE_COPY;
                    if (callee && ai < callee->param_count) {
                        param_mty = callee->params[ai].type;
                        param_mode = callee->params[ai].mode;
                    } else if (cb_ty && cb_ty->kind == MIR_TY_CALLBACK && ai < cb_ty->cb_param_count) {
                        param_mty = cb_ty->cb_params[ai].type;
                        param_mode = cb_ty->cb_params[ai].mode;
                    }
                    const MirType *aty = NULL;
                    LLVMValueRef aslot = resolve_path_addr(cg, fn, slots, &in->args[ai].path, &aty, ll_fn);
                    if (param_mty && wky_cg_pass_by_ptr(cg, param_mty, param_mode)) {
                        argv[ai] = aslot;
                    } else if (param_mty && param_mty->kind == MIR_TY_RAW_PTR && aty && aty->kind == MIR_TY_ARRAY) {
                        /* Array-to-pointer decay: [N]T -> T* */
                        argv[ai] = aslot;
                    } else {
                        LLVMTypeRef alt = wky_cg_lower_type(cg, aty);
                        LLVMValueRef av = (LLVMGetTypeKind(alt) == LLVMVoidTypeKind)
                            ? LLVMConstNull(cg->i8_ty) : LLVMBuildLoad2(cg->builder, alt, aslot, "arg");
                        if (in->args[ai].mode == MIR_MODE_TAKE) zero_if_owning(cg, aslot, aty);
                        if (param_mty) {
                            LLVMTypeRef pt = wky_cg_lower_type(cg, param_mty);
                            /* Fixed param coercion (including slice->ptr, int widen/trunc, float widen/trunc!) */
                            int sgn = is_float_mir_type(aty) ? is_signed_mir_type(param_mty) : is_signed_mir_type(aty);
                            av = coerce_val(cg, av, pt, sgn);
                        } else if (callee && callee->is_variadic) {
                            /* C variadic default argument promotions! */
                            LLVMTypeRef avt = LLVMTypeOf(av);
                            LLVMTypeKind avk = LLVMGetTypeKind(avt);
                            if (avk == LLVMStructTypeKind && LLVMCountStructElementTypes(avt) >= 1 &&
                                LLVMGetTypeKind(LLVMStructGetTypeAtIndex(avt, 0)) == LLVMPointerTypeKind) {
                                av = LLVMBuildExtractValue(cg->builder, av, 0, "va_ptr");
                            } else if (avk == LLVMFloatTypeKind || avk == LLVMHalfTypeKind || avk == LLVMBFloatTypeKind) {
                                av = LLVMBuildFPExt(cg->builder, av, LLVMDoubleTypeInContext(cg->ctx), "va_fp");
                            } else if (avk == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(avt) < 32) {
                                av = is_signed_mir_type(aty)
                                         ? LLVMBuildSExt(cg->builder, av, cg->i32_ty, "va_si")
                                         : LLVMBuildZExt(cg->builder, av, cg->i32_ty, "va_ui");
                            }
                        }
                        argv[ai] = av;
                    }
                    arg_tys[ai] = LLVMTypeOf(argv[ai]);
                }
                int call_sret = callee
                                    ? wky_cg_return_via_sret(cg, callee)
                                    : (cb_ty && cb_ty->kind == MIR_TY_CALLBACK &&
                                       wky_cg_return_via_sret_type(cg, cb_ty->cb_ret, 0, 0, NULL));
                const MirType *sret_mty = callee ? callee->ret_type : (call_sret ? cb_ty->cb_ret : NULL);
                LLVMValueRef sret_dst = NULL;
                LLVMTypeRef sret_ct = NULL;
                if (call_sret && sret_mty) {
                    sret_ct = wky_cg_lower_type(cg, sret_mty);
                    int can_direct = 0;
                    if (in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count && slots[in->dst_local]) {
                        const MirLocal *dl = &fn->locals[in->dst_local];
                        LLVMTypeRef dt = wky_cg_lower_type(cg, dl->type);
                        if (dt == sret_ct && !dl->is_global && !dl->is_param && !dl->is_ref_slot &&
                            !(local_addr_taken && local_addr_taken[in->dst_local])) {
                            can_direct = 1;
                            for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                                if (in->args[ai].path.root_local == in->dst_local) {
                                    can_direct = 0;
                                    break;
                                }
                            }
                        }
                    }
                    sret_dst = can_direct ? slots[in->dst_local]
                                          : build_entry_alloca(cg, ll_fn, sret_ct, sret_mty, "sret_tmp");
                }
                LLVMValueRef res = NULL;
                if (callee) {
                    if (call_sret) {
                        uint32_t total_ac = in->arg_count + 1u;
                        LLVMValueRef *sargv = calloc(total_ac, sizeof(*sargv));
                        sargv[0] = sret_dst;
                        for (uint32_t ai = 0; ai < in->arg_count; ++ai) sargv[ai + 1u] = argv[ai];
                        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(fn_val), fn_val, sargv, total_ac, "");
                        free(sargv);
                    } else {
                        res = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(fn_val), fn_val, argv, in->arg_count, "");
                    }
                } else if (cb_ty && cb_ty->kind == MIR_TY_CALLBACK) {
                    res = wky_mir_cb_emit_call_ex(cg, ll_fn, cb_ty, fn_val, argv, in->arg_count, sret_dst);
                } else {
                    LLVMTypeRef ft = LLVMFunctionType(
                        wky_cg_lower_type(cg, in->dst_local != MIR_NO_LOCAL ? fn->locals[in->dst_local].type : NULL),
                        arg_tys, in->arg_count, 0);
                    res = LLVMBuildCall2(cg->builder, ft, fn_val, argv, in->arg_count, "");
                }
                free(arg_tys);
                free(argv);
                if (call_sret) {
                    if (in->dst_local != MIR_NO_LOCAL && slots[in->dst_local] &&
                        sret_dst != slots[in->dst_local]) {
                        LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                        if (dt == sret_ct)
                            emit_copy_slot(cg, slots[in->dst_local], sret_dst, sret_ct);
                    }
                } else if (in->dst_local != MIR_NO_LOCAL && res && LLVMGetTypeKind(LLVMTypeOf(res)) != LLVMVoidTypeKind) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
                    if (LLVMGetTypeKind(dt) != LLVMVoidTypeKind) {
                        if (mir_type_is_torch_handle(dmt))
                            emit_drop_value(cg, ll_fn, slots[in->dst_local], dmt, 0);
                        LLVMBuildStore(cg->builder, coerce_val(cg, res, dt, is_signed_mir_type(dmt)),
                                       slots[in->dst_local]);
                    }
                }
                break;
            }

            case MIR_OP_MUT_PAIR:
                if (in->has_src_path && in->has_src2_path) {
                    LLVMValueRef iv = load_path(cg, fn, slots, &in->src2_path, ll_fn);
                    MirPath jp = mir_path_local((uint32_t)in->int_imm);
                    LLVMValueRef jv = load_path(cg, fn, slots, &jp, ll_fn);
                    iv = coerce_val(cg, iv, LLVMTypeOf(jv), 0);
                    if (!proved_tf)
                        emit_trap_if(cg, ll_fn, LLVMBuildICmp(cg->builder, LLVMIntEQ, iv, jv, "pair_eq"));
                    if (in->dst_local != MIR_NO_LOCAL) {
                        LLVMValueRef base = resolve_path_addr_ex(cg, fn, slots, &in->src_path, NULL, ll_fn, proved_tf, in->line, in->col);
                        LLVMBuildStore(cg->builder, base, slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_LOCK_ACQUIRE:
            case MIR_OP_LOCK_RELEASE: {
                LLVMValueRef rfn = get_rt_lock_fn(cg, in->op == MIR_OP_LOCK_ACQUIRE);
                LLVMValueRef lvl_v = LLVMConstInt(cg->i32_ty, in->lock_level, 0);
                LLVMValueRef sh_v = LLVMConstNull(cg->i64_ty);
                LLVMValueRef is_sh = LLVMConstInt(cg->i32_ty, in->has_src_path ? 1u : 0u, 0);
                if (in->has_src_path)
                    sh_v = coerce_val(cg, load_path(cg, fn, slots, &in->src_path, ll_fn), cg->i64_ty, 0);
                LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(rfn), rfn,
                               (LLVMValueRef[]){ lvl_v, sh_v, is_sh }, 3, "");
                break;
            }

            case MIR_OP_ATOMIC_LOAD:
                if (in->has_src_path && in->dst_local != MIR_NO_LOCAL) {
                    const MirType *sty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &sty, ll_fn);
                    const MirType *val_ty = (sty && sty->kind == MIR_TY_ATOMIC && sty->inner) ? sty->inner : sty;
                    LLVMTypeRef lt = wky_cg_lower_type(cg, sty ? sty : fn->locals[in->dst_local].type);
                    if (LLVMGetTypeKind(lt) == LLVMVoidTypeKind) lt = cg->i64_ty;
                    if (LLVMGetTypeKind(lt) == LLVMPointerTypeKind) {
                        /* Atomic pointer: load as i64 then inttoptr for strict LLVM atomic IR compatibility. */
                        LLVMValueRef ld = LLVMBuildLoad2(cg->builder, cg->i64_ty, addr, "at_ldp");
                        LLVMSetOrdering(ld, map_llvm_atomic_order(in->mem_order));
                        LLVMSetAlignment(ld, 8);
                        LLVMBuildStore(cg->builder, LLVMBuildIntToPtr(cg->builder, ld, cg->ptr_ty, "at_i2p"),
                                       slots[in->dst_local]);
                    } else {
                        LLVMValueRef ld = LLVMBuildLoad2(cg->builder, lt, addr, "at_ld");
                        LLVMSetOrdering(ld, map_llvm_atomic_order(in->mem_order));
                        LLVMSetAlignment(ld, (unsigned)type_byte_size(cg, lt));
                        LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                        LLVMBuildStore(cg->builder, coerce_val(cg, ld, dt, is_signed_mir_type(val_ty)), slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_ATOMIC_STORE:
                if (in->has_dst_path && in->has_src_path) {
                    const MirType *dty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->dst_path, &dty, ll_fn);
                    const MirType *val_ty = (dty && dty->kind == MIR_TY_ATOMIC && dty->inner) ? dty->inner : dty;
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dty);
                    if (LLVMGetTypeKind(dt) == LLVMVoidTypeKind) dt = cg->i64_ty;
                    LLVMValueRef raw = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    if (LLVMGetTypeKind(dt) == LLVMPointerTypeKind) {
                        LLVMValueRef iv = (LLVMGetTypeKind(LLVMTypeOf(raw)) == LLVMPointerTypeKind)
                                              ? LLVMBuildPtrToInt(cg->builder, raw, cg->i64_ty, "at_p2i")
                                              : coerce_val(cg, raw, cg->i64_ty, 0);
                        LLVMValueRef st = LLVMBuildStore(cg->builder, iv, addr);
                        LLVMSetOrdering(st, map_llvm_atomic_order(in->mem_order));
                        LLVMSetAlignment(st, 8);
                    } else {
                        LLVMValueRef val = coerce_val(cg, raw, dt, is_signed_mir_type(val_ty));
                        LLVMValueRef st = LLVMBuildStore(cg->builder, val, addr);
                        LLVMSetOrdering(st, map_llvm_atomic_order(in->mem_order));
                        LLVMSetAlignment(st, (unsigned)type_byte_size(cg, dt));
                    }
                }
                break;

            case MIR_OP_ATOMIC_CAS:
                if (in->has_dst_path && in->has_src_path && in->has_src2_path) {
                    const MirType *dty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->dst_path, &dty, ll_fn);
                    const MirType *val_ty = (dty && dty->kind == MIR_TY_ATOMIC && dty->inner) ? dty->inner : dty;
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dty);
                    if (LLVMGetTypeKind(dt) == LLVMVoidTypeKind) dt = cg->i64_ty;
                    int is_ptr = (LLVMGetTypeKind(dt) == LLVMPointerTypeKind);
                    LLVMTypeRef op_ty = is_ptr ? cg->i64_ty : dt;
                    LLVMValueRef exp_addr = NULL;
                    LLVMValueRef exp_raw;
                    if (in->cas_has_expected_out) {
                        const MirType *ety = NULL;
                        exp_addr = resolve_path_addr(cg, fn, slots, &in->src_path, &ety, ll_fn);
                        LLVMTypeRef elt = wky_cg_lower_type(cg, ety ? ety : val_ty);
                        exp_raw = LLVMBuildLoad2(cg->builder, elt, exp_addr, "cas_exp");
                    } else {
                        exp_raw = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    }
                    LLVMValueRef des_raw = load_path(cg, fn, slots, &in->src2_path, ll_fn);
                    LLVMValueRef exp = is_ptr
                        ? (LLVMGetTypeKind(LLVMTypeOf(exp_raw)) == LLVMPointerTypeKind
                               ? LLVMBuildPtrToInt(cg->builder, exp_raw, cg->i64_ty, "cexp_p2i")
                               : coerce_val(cg, exp_raw, cg->i64_ty, 0))
                        : coerce_val(cg, exp_raw, op_ty, is_signed_mir_type(val_ty));
                    LLVMValueRef des = is_ptr
                        ? (LLVMGetTypeKind(LLVMTypeOf(des_raw)) == LLVMPointerTypeKind
                               ? LLVMBuildPtrToInt(cg->builder, des_raw, cg->i64_ty, "cdes_p2i")
                               : coerce_val(cg, des_raw, cg->i64_ty, 0))
                        : coerce_val(cg, des_raw, op_ty, is_signed_mir_type(val_ty));
                    LLVMAtomicOrdering fail_ord = in->atomic_from_typed
                        ? map_llvm_atomic_order(in->fail_order)
                        : map_llvm_cmpxchg_fail_order(in->mem_order);
                    LLVMValueRef pair = LLVMBuildAtomicCmpXchg(
                        cg->builder, addr, exp, des,
                        map_llvm_atomic_order(in->mem_order), fail_ord, 0);
                    if (in->is_weak_cas) LLVMSetWeak(pair, 1);
                    LLVMSetAlignment(pair, (unsigned)type_byte_size(cg, op_ty));
                    LLVMValueRef ok = LLVMBuildExtractValue(cg->builder, pair, 1, "cas_ok");
                    if (in->cas_has_expected_out && exp_addr) {
                        LLVMValueRef obs = LLVMBuildExtractValue(cg->builder, pair, 0, "cas_obs");
                        LLVMTypeRef vt_ll = wky_cg_lower_type(cg, val_ty);
                        LLVMValueRef wb = is_ptr ? LLVMBuildIntToPtr(cg->builder, obs, cg->ptr_ty, "cas_i2p")
                                                 : coerce_val(cg, obs, vt_ll, is_signed_mir_type(val_ty));
                        LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "cas_fail");
                        LLVMBasicBlockRef cont_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "cas_cont");
                        LLVMBuildCondBr(cg->builder, ok, cont_bb, fail_bb);
                        LLVMPositionBuilderAtEnd(cg->builder, fail_bb);
                        LLVMBuildStore(cg->builder, wb, exp_addr);
                        LLVMBuildBr(cg->builder, cont_bb);
                        LLVMPositionBuilderAtEnd(cg->builder, cont_bb);
                    }
                    if (in->dst_local != MIR_NO_LOCAL)
                        LLVMBuildStore(cg->builder, ok, slots[in->dst_local]);
                }
                break;

            case MIR_OP_ATOMIC_RMW:
                if (in->has_dst_path && in->has_src_path) {
                    const MirType *dty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->dst_path, &dty, ll_fn);
                    const MirType *val_ty = (dty && dty->kind == MIR_TY_ATOMIC && dty->inner) ? dty->inner : dty;
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dty);
                    if (LLVMGetTypeKind(dt) == LLVMVoidTypeKind) dt = cg->i64_ty;
                    int is_ptr = (LLVMGetTypeKind(dt) == LLVMPointerTypeKind);
                    LLVMTypeRef op_ty = is_ptr ? cg->i64_ty : dt;
                    LLVMValueRef raw = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    LLVMValueRef val = is_ptr
                        ? (LLVMGetTypeKind(LLVMTypeOf(raw)) == LLVMPointerTypeKind
                               ? LLVMBuildPtrToInt(cg->builder, raw, cg->i64_ty, "rmw_p2i")
                               : coerce_val(cg, raw, cg->i64_ty, 0))
                        : coerce_val(cg, raw, op_ty, is_signed_mir_type(val_ty));
                    int is_sgn = is_signed_mir_type(val_ty);
                    LLVMAtomicRMWBinOp rop = LLVMAtomicRMWBinOpXchg;
                    switch (in->rmw_op) {
                    case MIR_RMW_ADD:  rop = LLVMAtomicRMWBinOpAdd; break;
                    case MIR_RMW_SUB:  rop = LLVMAtomicRMWBinOpSub; break;
                    case MIR_RMW_AND:  rop = LLVMAtomicRMWBinOpAnd; break;
                    case MIR_RMW_OR:   rop = LLVMAtomicRMWBinOpOr; break;
                    case MIR_RMW_XOR:  rop = LLVMAtomicRMWBinOpXor; break;
                    case MIR_RMW_XCHG: rop = LLVMAtomicRMWBinOpXchg; break;
                    case MIR_RMW_MIN:  rop = is_sgn ? LLVMAtomicRMWBinOpMin : LLVMAtomicRMWBinOpUMin; break;
                    case MIR_RMW_MAX:  rop = is_sgn ? LLVMAtomicRMWBinOpMax : LLVMAtomicRMWBinOpUMax; break;
                    }
                    LLVMValueRef rmw = LLVMBuildAtomicRMW(
                        cg->builder, rop, addr, val, map_llvm_atomic_order(in->mem_order), 0);
                    LLVMSetAlignment(rmw, (unsigned)type_byte_size(cg, op_ty));
                    if (in->dst_local != MIR_NO_LOCAL) {
                        LLVMTypeRef res_ty = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                        LLVMValueRef rv = is_ptr ? LLVMBuildIntToPtr(cg->builder, rmw, cg->ptr_ty, "rmw_i2p")
                                                 : coerce_val(cg, rmw, res_ty, is_sgn);
                        LLVMBuildStore(cg->builder, rv, slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_ATOMIC_FENCE:
                LLVMBuildFence(cg->builder, map_llvm_atomic_order(in->mem_order), 0, "");
                break;

            case MIR_OP_ATOMIC_WAIT:
                if (in->has_src_path && in->has_src2_path) {
                    const MirType *sty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &sty, ll_fn);
                    const MirType *val_ty = (sty && sty->kind == MIR_TY_ATOMIC && sty->inner) ? sty->inner : sty;
                    LLVMTypeRef vt = wky_cg_lower_type(cg, sty ? sty : val_ty);
                    uint32_t bw = (uint32_t)type_byte_size(cg, vt);
                    LLVMValueRef raw = load_path(cg, fn, slots, &in->src2_path, ll_fn);
                    if (bw == 16) {
                        LLVMTypeRef i128_ty = LLVMInt128TypeInContext(cg->ctx);
                        LLVMValueRef exp128 = coerce_val(cg, raw, i128_ty, 0);
                        LLVMTypeRef ps[3] = { cg->ptr_ty, i128_ty, cg->i32_ty };
                        LLVMValueRef wfn = get_rt_conc_fn(cg, "wky_atomic_wait_bits128",
                                                          LLVMVoidTypeInContext(cg->ctx), ps, 3);
                        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(wfn), wfn,
                                       (LLVMValueRef[]){ addr, exp128,
                                                         LLVMConstInt(cg->i32_ty, (uint64_t)in->mem_order, 0) },
                                       3, "");
                    } else {
                        LLVMValueRef exp64 = (LLVMGetTypeKind(LLVMTypeOf(raw)) == LLVMPointerTypeKind)
                            ? LLVMBuildPtrToInt(cg->builder, raw, cg->i64_ty, "wexp_p2i")
                            : coerce_val(cg, raw, cg->i64_ty, 0);
                        LLVMTypeRef ps[4] = { cg->ptr_ty, cg->i64_ty, cg->i32_ty, cg->i32_ty };
                        LLVMValueRef wfn = get_rt_conc_fn(cg, "wky_atomic_wait_bits",
                                                          LLVMVoidTypeInContext(cg->ctx), ps, 4);
                        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(wfn), wfn,
                                       (LLVMValueRef[]){ addr, exp64,
                                                         LLVMConstInt(cg->i32_ty, bw, 0),
                                                         LLVMConstInt(cg->i32_ty, (uint64_t)in->mem_order, 0) },
                                       4, "");
                    }
                }
                break;

            case MIR_OP_ATOMIC_NOTIFY:
                if (in->has_src_path) {
                    const MirType *sty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &sty, ll_fn);
                    LLVMTypeRef ps[1] = { cg->ptr_ty };
                    const char *nm = in->int_imm ? "wky_atomic_notify_all" : "wky_atomic_notify_one";
                    LLVMValueRef nfn = get_rt_conc_fn(cg, nm, LLVMVoidTypeInContext(cg->ctx), ps, 1);
                    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(nfn), nfn, &addr, 1, "");
                }
                break;

            case MIR_OP_SEND: {
                LLVMValueRef sfn = get_rt_send_u64_fn(cg);
                LLVMValueRef sv = LLVMConstNull(cg->i64_ty);
                if (in->has_src_path) {
                    sv = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    LLVMTypeKind k = LLVMGetTypeKind(LLVMTypeOf(sv));
                    if (k == LLVMIntegerTypeKind) sv = coerce_val(cg, sv, cg->i64_ty, 0);
                    else if (k == LLVMPointerTypeKind) sv = LLVMBuildPtrToInt(cg->builder, sv, cg->i64_ty, "send_p2i");
                    else sv = LLVMConstNull(cg->i64_ty);
                }
                LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(sfn), sfn, &sv, 1, "");
                break;
            }
            case MIR_OP_TASK_SCOPE_BEGIN: {
                LLVMTypeRef ps[1] = { cg->i64_ty };
                LLVMValueRef bfn = get_rt_conc_fn(cg, "wky_rt_task_scope_begin", cg->ptr_ty, ps, 1);
                LLVMValueRef sc = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(bfn), bfn,
                                                 (LLVMValueRef[]){ LLVMConstInt(cg->i64_ty, (uint64_t)in->int_imm, 0) }, 1, "task_sc");
                if (in->dst_local != MIR_NO_LOCAL) LLVMBuildStore(cg->builder, sc, slots[in->dst_local]);
                break;
            }
            case MIR_OP_TASK_SCOPE_JOIN: {
                LLVMTypeRef ps[1] = { cg->ptr_ty };
                LLVMValueRef jfn = get_rt_conc_fn(cg, "wky_rt_task_scope_join", cg->i32_ty, ps, 1);
                LLVMValueRef sc = in->has_src_path ? load_path(cg, fn, slots, &in->src_path, ll_fn)
                                                   : LLVMConstPointerNull(cg->ptr_ty);
                LLVMValueRef rc = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(jfn), jfn, &sc, 1, "task_rc");
                if (in->dst_local != MIR_NO_LOCAL) {
                    LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    LLVMBuildStore(cg->builder, coerce_val(cg, rc, dt, 1), slots[in->dst_local]);
                }
                break;
            }
            case MIR_OP_CANCEL_CHECK: {
                LLVMValueRef cfn = get_rt_conc_fn(cg, "wky_rt_cancel_check", cg->i32_ty, NULL, 0);
                LLVMValueRef cv = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cfn), cfn, NULL, 0, "cchk");
                if (in->dst_local != MIR_NO_LOCAL)
                    LLVMBuildStore(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntNE, cv, LLVMConstNull(cg->i32_ty), "cflag"),
                                   slots[in->dst_local]);
                break;
            }
            case MIR_OP_REQUEST_CANCEL: {
                LLVMTypeRef ps[1] = { cg->i32_ty };
                LLVMValueRef rfn = get_rt_conc_fn(cg, "wky_rt_request_cancel", LLVMVoidTypeInContext(cg->ctx), ps, 1);
                LLVMValueRef code = in->has_src_path
                    ? coerce_val(cg, load_path(cg, fn, slots, &in->src_path, ll_fn), cg->i32_ty, 1)
                    : LLVMConstInt(cg->i32_ty, 1, 0);
                LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(rfn), rfn, &code, 1, "");
                break;
            }
            case MIR_OP_CHAN_RECV: {
                LLVMValueRef rfn = get_rt_conc_fn(cg, "wky_rt_recv_u64", cg->i64_ty, NULL, 0);
                LLVMValueRef rv = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(rfn), rfn, NULL, 0, "crecv");
                if (in->dst_local != MIR_NO_LOCAL) {
                    LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    LLVMBuildStore(cg->builder, coerce_val(cg, rv, dt, 0), slots[in->dst_local]);
                }
                break;
            }
            case MIR_OP_FREEZE: {
                LLVMTypeRef ps[2] = { cg->ptr_ty, cg->i64_ty };
                LLVMValueRef ffn = get_rt_conc_fn(cg, "wky_rt_freeze_bytes", cg->ptr_ty, ps, 2);
                const MirType *sty = NULL;
                LLVMValueRef saddr = resolve_path_addr(cg, fn, slots, &in->src_path, &sty, ll_fn);
                uint64_t sz = wky_cg_type_size(cg, sty ? sty : fn->locals[in->src_path.root_local].type);
                LLVMValueRef arc = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ffn), ffn,
                                                  (LLVMValueRef[]){ saddr, LLVMConstInt(cg->i64_ty, sz ? sz : 1u, 0) },
                                                  2, "frozen");
                if (in->dst_local != MIR_NO_LOCAL) LLVMBuildStore(cg->builder, arc, slots[in->dst_local]);
                break;
            }
            case MIR_OP_SIMD_SPLAT:
            case MIR_OP_SIMD_IOTA:
            case MIR_OP_SIMD_LOAD:
            case MIR_OP_SIMD_MASKED_LOAD:
            case MIR_OP_SIMD_STORE:
            case MIR_OP_SIMD_MASKED_STORE:
            case MIR_OP_SIMD_BINOP:
            case MIR_OP_SIMD_CMP:
            case MIR_OP_SIMD_UNOP:
            case MIR_OP_SIMD_SELECT:
            case MIR_OP_SIMD_WIDE:
            case MIR_OP_SIMD_NARROW:
            case MIR_OP_SIMD_SHUFFLE:
            case MIR_OP_SIMD_TBL:
            case MIR_OP_SIMD_GATHER:
            case MIR_OP_SIMD_SCATTER:
            case MIR_OP_SIMD_REDUCE:
            case MIR_OP_SIMD_UNZIP:
            case MIR_OP_SIMD_TARGET_INTRIN:
                if (!lower_simd_inst(cg, fn, slots, in, ll_fn, err_buf, err_cap)) {
                    free(slots);
                    return 0;
                }
                break;
            case MIR_OP_TASK_SPAWN: {
                const MirFunc *callee = in->callee_name ? mir_find_func(cg->mir, in->callee_name) : NULL;
                LLVMValueRef target_ll = (callee && callee->name) ? LLVMGetNamedFunction(cg->mod, callee->name) : NULL;
                if (!callee || !target_ll) break;
                unsigned argc = in->arg_count;
                LLVMTypeRef *ftys = argc ? calloc(argc, sizeof(*ftys)) : NULL;
                for (unsigned ai = 0; ai < argc; ++ai) {
                    const MirType *pt = (ai < callee->param_count) ? callee->params[ai].type : fn->locals[in->args[ai].path.root_local].type;
                    MirAccessMode pm = (ai < callee->param_count) ? callee->params[ai].mode : in->args[ai].mode;
                    ftys[ai] = is_ptr_like_param(pt, pm) ? cg->ptr_ty : wky_cg_lower_type(cg, pt);
                    if (LLVMGetTypeKind(ftys[ai]) == LLVMVoidTypeKind) ftys[ai] = cg->i8_ty;
                }
                LLVMTypeRef pack_ty = argc ? LLVMStructTypeInContext(cg->ctx, ftys, argc, 0) : cg->i8_ty;
                uint64_t pack_sz = argc ? (uint64_t)LLVMABISizeOfType(cg->target_data, pack_ty) : 0u;
                LLVMValueRef pack_slot = argc ? build_entry_alloca(cg, ll_fn, pack_ty, NULL, "task_pack")
                                              : LLVMConstPointerNull(cg->ptr_ty);
                for (unsigned ai = 0; ai < argc; ++ai) {
                    const MirType *pt = (ai < callee->param_count) ? callee->params[ai].type : fn->locals[in->args[ai].path.root_local].type;
                    MirAccessMode pm = (ai < callee->param_count) ? callee->params[ai].mode : in->args[ai].mode;
                    LLVMValueRef aval;
                    if (is_ptr_like_param(pt, pm)) {
                        const MirType *sty = NULL;
                        aval = resolve_path_addr(cg, fn, slots, &in->args[ai].path, &sty, ll_fn);
                    } else {
                        aval = coerce_val(cg, load_path(cg, fn, slots, &in->args[ai].path, ll_fn),
                                          ftys[ai], is_signed_mir_type(pt));
                    }
                    LLVMValueRef gep = LLVMBuildStructGEP2(cg->builder, pack_ty, pack_slot, ai, "tpf");
                    LLVMBuildStore(cg->builder, aval, gep);
                }
                char tname[128];
                snprintf(tname, sizeof(tname), "__wky_task_thunk_%u", cg->str_seq++);
                LLVMTypeRef tps[1] = { cg->ptr_ty };
                LLVMValueRef thunk = LLVMAddFunction(cg->mod, tname, LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), tps, 1, 0));
                LLVMSetLinkage(thunk, LLVMInternalLinkage);
                if (cg->mir && cg->mir->sanitize_thread) {
                    unsigned tsan_k = LLVMGetEnumAttributeKindForName("sanitize_thread", 15);
                    if (tsan_k)
                        LLVMAddAttributeAtIndex(thunk, LLVMAttributeFunctionIndex,
                                                LLVMCreateEnumAttribute(cg->ctx, tsan_k, 0));
                }
                LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(cg->builder);
                LLVMBasicBlockRef tbb = LLVMAppendBasicBlockInContext(cg->ctx, thunk, "entry");
                LLVMPositionBuilderAtEnd(cg->builder, tbb);
                LLVMValueRef tptr = LLVMGetParam(thunk, 0);
                LLVMValueRef *cargs = argc ? calloc(argc, sizeof(*cargs)) : NULL;
                for (unsigned ai = 0; ai < argc; ++ai) {
                    LLVMValueRef gep = LLVMBuildStructGEP2(cg->builder, pack_ty, tptr, ai, "tuf");
                    cargs[ai] = LLVMBuildLoad2(cg->builder, ftys[ai], gep, "targ");
                }
                LLVMValueRef cres = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(target_ll), target_ll, cargs, argc, "");
                if (callee->ret_type && callee->ret_type->kind == MIR_TY_I32) {
                    LLVMTypeRef rps[1] = { cg->i32_ty };
                    LLVMValueRef rcfn = get_rt_conc_fn(cg, "wky_rt_request_cancel", LLVMVoidTypeInContext(cg->ctx), rps, 1);
                    LLVMValueRef fail = LLVMBuildICmp(cg->builder, LLVMIntNE, cres, LLVMConstNull(cg->i32_ty), "tfail");
                    LLVMBasicBlockRef fbb = LLVMAppendBasicBlockInContext(cg->ctx, thunk, "cancel");
                    LLVMBasicBlockRef obb = LLVMAppendBasicBlockInContext(cg->ctx, thunk, "done");
                    LLVMBuildCondBr(cg->builder, fail, fbb, obb);
                    LLVMPositionBuilderAtEnd(cg->builder, fbb);
                    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(rcfn), rcfn, &cres, 1, "");
                    LLVMBuildBr(cg->builder, obb);
                    LLVMPositionBuilderAtEnd(cg->builder, obb);
                }
                LLVMBuildRetVoid(cg->builder);
                LLVMPositionBuilderAtEnd(cg->builder, saved_bb);
                free(cargs);
                free(ftys);

                LLVMTypeRef sps[4] = { cg->ptr_ty, cg->ptr_ty, cg->ptr_ty, cg->i64_ty };
                LLVMValueRef sfn = get_rt_conc_fn(cg, "wky_rt_task_spawn", cg->i32_ty, sps, 4);
                LLVMValueRef sc = in->has_src_path ? load_path(cg, fn, slots, &in->src_path, ll_fn)
                                                   : LLVMConstPointerNull(cg->ptr_ty);
                LLVMValueRef src = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(sfn), sfn,
                                                  (LLVMValueRef[]){ sc, thunk, pack_slot, LLVMConstInt(cg->i64_ty, pack_sz, 0) },
                                                  4, "spawn_rc");
                (void)src;
                break;
            }
            }
            /* Emit runtime refinement check on writes to refined locals unless proved & not --draft. */
            int proved_ref = (!cg->mir->draft_mode && !cg->mir->reinstate_checks && !fn->assurance.is_draft &&
                              cg->mir->contracts_verified &&
                              (in->proof_flags & MIR_INSN_PROVED_REFINEMENT)) ? 1 : 0;
            if (!proved_ref && in->op != MIR_OP_NOP && in->op != MIR_OP_END_SCOPE &&
                in->op != MIR_OP_END_LOAN && in->op != MIR_OP_ORIGIN_JOIN &&
                in->op != MIR_OP_LOOP_INDEX && in->op != MIR_OP_GHOST &&
                in->op != MIR_OP_ASSERT && in->op != MIR_OP_ASSUME &&
                in->op != MIR_OP_LINEARIZE && in->op != MIR_OP_COUNT) {
                uint32_t rdst = MIR_NO_LOCAL;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count)
                    rdst = in->dst_local;
                else if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT || in->op == MIR_OP_GLOBAL_STORE) &&
                         in->has_dst_path && in->dst_path.proj_count == 0 &&
                         in->dst_path.root_local < fn->local_count)
                    rdst = in->dst_path.root_local;
                if (rdst != MIR_NO_LOCAL && fn->locals[rdst].refinement_name && slots[rdst]) {
                    LLVMTypeRef rt = wky_cg_lower_type(cg, fn->locals[rdst].type);
                    if (LLVMGetTypeKind(rt) != LLVMVoidTypeKind) {
                        LLVMValueRef rv_check = LLVMBuildLoad2(cg->builder, rt, slots[rdst], "ref_chk");
                        emit_refinement_check_llvm(cg, ll_fn, fn, fn->locals[rdst].refinement_name, rv_check);
                    }
                }
                if ((in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT) && in->args) {
                    for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                        if (in->args[ai].mode != MIR_MODE_MUT && in->args[ai].mode != MIR_MODE_OUT) continue;
                        if (in->args[ai].path.proj_count != 0) continue;
                        uint32_t alid = in->args[ai].path.root_local;
                        if (alid >= fn->local_count || !fn->locals[alid].refinement_name || !slots[alid]) continue;
                        LLVMTypeRef art = wky_cg_lower_type(cg, fn->locals[alid].type);
                        if (LLVMGetTypeKind(art) != LLVMVoidTypeKind) {
                            LLVMValueRef av_check = LLVMBuildLoad2(cg->builder, art, slots[alid], "ref_arg_post");
                            emit_refinement_check_llvm(cg, ll_fn, fn, fn->locals[alid].refinement_name, av_check);
                        }
                    }
                }
            }
        }

        const MirTerm *t = &blk->term;
        wky_mir_di_set_loc(cg, ll_fn, t->line ? t->line : fn->line, t->col);
        switch (t->kind) {
        case MIR_TERM_BR:
            LLVMBuildBr(cg->builder, bbs[t->target]);
            break;
        case MIR_TERM_COND_BR: {
            LLVMValueRef cond = LLVMBuildLoad2(cg->builder, cg->i1_ty, slots[t->cond_local], "cond");
            LLVMBuildCondBr(cg->builder, cond, bbs[t->target], bbs[t->else_target]);
            break;
        }
        case MIR_TERM_RET:
        case MIR_TERM_FAULT_RET: {
            LLVMTypeRef rt = wky_cg_lower_type(cg, fn->ret_type);
            LLVMValueRef rv = NULL;
            if (use_sret) {
                if (t->has_ret_path) {
                    const MirType *src_ty = NULL;
                    LLVMValueRef src_addr = resolve_path_addr(cg, fn, slots, &t->ret_path, &src_ty, ll_fn);
                    LLVMTypeRef src_lt = wky_cg_lower_type(cg, src_ty);
                    if (src_lt == rt) {
                        if (src_addr != sret_ptr) {
                            if (fn->assurance.is_secret) emit_secret_copy_slot(cg, sret_ptr, src_addr, rt);
                            else emit_copy_slot(cg, sret_ptr, src_addr, rt);
                        }
                    } else {
                        LLVMValueRef lv = load_path(cg, fn, slots, &t->ret_path, ll_fn);
                        lv = coerce_val(cg, lv, rt, is_signed_mir_type(fn->ret_type));
                        LLVMBuildStore(cg->builder, lv, sret_ptr);
                    }
                } else {
                    if (fn->assurance.is_secret) emit_secret_zero_slot(cg, sret_ptr, rt);
                    else emit_zero_slot(cg, sret_ptr, rt);
                }
                if (t->kind == MIR_TERM_RET && fn->ret_refinement &&
                    !(!cg->mir->draft_mode && !fn->assurance.is_draft &&
                      cg->mir->contracts_verified && fn->ret_refinement_proved)) {
                    LLVMValueRef rv_check = LLVMBuildLoad2(cg->builder, rt, sret_ptr, "ret_ref_ld");
                    emit_refinement_check_llvm(cg, ll_fn, fn, fn->ret_refinement, rv_check);
                }
            } else if (LLVMGetTypeKind(rt) != LLVMVoidTypeKind) {
                if (t->has_ret_path) {
                    rv = load_path(cg, fn, slots, &t->ret_path, ll_fn);
                    rv = coerce_val(cg, rv, rt, is_signed_mir_type(fn->ret_type));
                    if (mir_type_is_torch_handle(fn->ret_type)) {
                        uint32_t rroot = t->ret_path.root_local;
                        int unowned = (t->ret_path.proj_count > 0) ||
                                      (rroot < fn->local_count &&
                                       (fn->locals[rroot].is_global || fn->locals[rroot].is_ref_slot ||
                                        (fn->locals[rroot].is_param && fn->locals[rroot].param_mode == MIR_MODE_MUT)));
                        if (unowned)
                            rv = emit_torch_retain(cg, rv, fn->ret_type);
                    }
                } else {
                    rv = LLVMConstNull(rt);
                }
                if (t->kind == MIR_TERM_RET && fn->ret_refinement &&
                    !(!cg->mir->draft_mode && !fn->assurance.is_draft &&
                      cg->mir->contracts_verified && fn->ret_refinement_proved)) {
                    emit_refinement_check_llvm(cg, ll_fn, fn, fn->ret_refinement, rv);
                }
            }
            if (fn->assurance.is_secret) {
                for (uint32_t si = 0; si < fn->local_count; ++si) {
                    if (!slots[si] || fn->locals[si].is_ghost || fn->locals[si].is_global) continue;
                    if (fn->locals[si].is_param && pass_by_ptr(fn->locals[si].type, fn->locals[si].param_mode)) continue;
                    LLVMTypeRef lt = wky_cg_lower_type(cg, fn->locals[si].type);
                    if (LLVMGetTypeKind(lt) == LLVMVoidTypeKind) continue;
                    emit_secret_zero_slot(cg, slots[si], lt);
                }
                if (use_sret) emit_secret_reg_scrub(cg, LLVMVoidTypeInContext(cg->ctx), NULL);
                else rv = emit_secret_reg_scrub(cg, rt, rv);
            }
            if (use_sret || LLVMGetTypeKind(rt) == LLVMVoidTypeKind) LLVMBuildRetVoid(cg->builder);
            else LLVMBuildRet(cg->builder, rv);
            break;
        }
        case MIR_TERM_UNREACHABLE:
        case MIR_TERM_NONE:
            LLVMBuildUnreachable(cg->builder);
            break;
        }
    }

    cg->in_secret_fn = prev_secret;
    free(local_addr_taken);
    free(bbs);
    free(slots);
    return 1;
}

