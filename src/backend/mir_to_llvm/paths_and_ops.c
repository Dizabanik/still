#include "mir_to_llvm_internal.h"

LLVMValueRef resolve_path_addr_ex(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                                         const MirPath *p, const MirType **out_type,
                                         LLVMValueRef ll_fn, int proved_bounds,
                                         uint32_t line, uint32_t col) {
    const MirType *ty = fn->locals[p->root_local].type;
    LLVMValueRef addr = slots[p->root_local];
    if (fn->locals[p->root_local].is_ref_slot)
        addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "ref_slot");
    for (uint32_t i = 0; i < p->proj_count; ++i) {
        const MirProj *pr = &p->projs[i];
        if (pr->kind == MIR_PROJ_FIELD) {
            while (ty && (ty->kind == MIR_TY_VIEW_REF || ty->kind == MIR_TY_OWNER ||
                          ty->kind == MIR_TY_HEAP || ty->kind == MIR_TY_RAW_PTR)) {
                addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "ptr_fld");
                ty = ty->inner;
            }
            const MirStruct *ms = (ty && ty->kind == MIR_TY_STRUCT) ? mir_find_struct(cg->mir, ty->name) : NULL;
            MirStructLayout *lay = ms ? wky_cg_struct_layout(cg, ms->name) : NULL;
            if (ms && ms->is_c_union) {
                /* Union members all reside at byte offset 0! */
            } else if (lay && pr->field_index < ms->field_count) {
                addr = LLVMBuildStructGEP2(cg->builder, lay->llvm_ty, addr,
                                           lay->llvm_field_indices[pr->field_index], "fld");
            } else {
                LLVMTypeRef st = wky_cg_lower_type(cg, ty);
                addr = LLVMBuildStructGEP2(cg->builder, st, addr, pr->field_index, "fld");
            }
            ty = (ms && pr->field_index < ms->field_count) ? ms->fields[pr->field_index].type : NULL;
        } else if (pr->kind == MIR_PROJ_INDEX) {
            LLVMValueRef idx = eval_sym(cg, &pr->index_expr, slots, fn);
            if (ty && ty->kind == MIR_TY_VIEW_REF && ty->inner) {
                addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "ref_arr");
                ty = ty->inner;
            }
            if (ty && ty->kind == MIR_TY_ARRAY) {
                int static_ok = (LLVMIsAConstantInt(idx) && LLVMConstIntGetZExtValue(idx) < ty->array_len);
                if (static_ok) {
                    (void)wky_mir_report_site(cg, fn->name, line, col, "bounds_check",
                                              "index out of bounds", "constant index proved within fixed array length");
                } else if (proved_bounds || cg->mir->bounds_check_mode < 0) {
                    (void)wky_mir_report_site(cg, fn->name, line, col, "bounds_check",
                                              "index out of bounds",
                                              proved_bounds ? "discharged by MIR/SMT contract verification" : "disabled by --bounds-check=never");
                } else {
                    LLVMMetadataRef site = wky_mir_report_site(cg, fn->name, line, col, "bounds_check",
                                                               "index out of bounds", NULL);
                    LLVMValueRef len_val = LLVMConstInt(cg->i64_ty, ty->array_len, 0);
                    LLVMValueRef oob = LLVMBuildICmp(cg->builder, LLVMIntUGE, idx, len_val, "aoob");
                    wky_mir_report_attach(cg, oob, site);
                    emit_trap_if_site_msg(cg, ll_fn, oob, site, "Whisky: trap: index out of bounds\n");
                }
                LLVMTypeRef at = wky_cg_lower_type(cg, ty);
                LLVMValueRef zero = LLVMConstNull(cg->i64_ty);
                LLVMValueRef idxs[2] = { zero, idx };
                addr = (static_ok || proved_bounds)
                    ? LLVMBuildInBoundsGEP2(cg->builder, at, addr, idxs, 2, "aelem")
                    : LLVMBuildGEP2(cg->builder, at, addr, idxs, 2, "aelem");
                ty = ty->inner;
            } else if (ty && ty->kind == MIR_TY_SIMD) {
                int static_ok = LLVMIsAConstantInt(idx) && LLVMConstIntGetZExtValue(idx) < ty->array_len;
                if (!static_ok && !proved_bounds && cg->mir->bounds_check_mode >= 0) {
                    LLVMValueRef limit = LLVMConstInt(cg->i64_ty, ty->array_len, 0);
                    emit_trap_if_site_msg(cg, ll_fn,
                        LLVMBuildICmp(cg->builder, LLVMIntUGE, idx, limit, "lane_oob"),
                        NULL, "Whisky: trap: SIMD lane index out of bounds\n");
                }
                LLVMTypeRef element = wky_cg_lower_type(cg, ty->inner);
                addr = (static_ok || proved_bounds)
                    ? LLVMBuildInBoundsGEP2(cg->builder, element, addr, &idx, 1, "lane")
                    : LLVMBuildGEP2(cg->builder, element, addr, &idx, 1, "lane");
                ty = ty->inner;
            } else if (ty && ty->kind == MIR_TY_VEC) {
                LLVMTypeRef vt = wky_cg_vec_type(cg);
                LLVMValueRef data_ptr = LLVMBuildLoad2(cg->builder, cg->ptr_ty,
                    LLVMBuildStructGEP2(cg->builder, vt, addr, 0, "vdata_p"), "vdata");
                if (!proved_bounds && cg->mir->bounds_check_mode >= 0) {
                    LLVMMetadataRef site = wky_mir_report_site(cg, fn->name, line, col, "bounds_check",
                                                               "index out of bounds", NULL);
                    LLVMValueRef len_val = LLVMBuildLoad2(cg->builder, cg->i64_ty,
                        LLVMBuildStructGEP2(cg->builder, vt, addr, 1, "vlen_p"), "vlen");
                    LLVMValueRef oob = LLVMBuildICmp(cg->builder, LLVMIntUGE, idx, len_val, "voob");
                    wky_mir_report_attach(cg, oob, site);
                    emit_trap_if_site_msg(cg, ll_fn, oob, site, "Whisky: trap: index out of bounds\n");
                }
                LLVMTypeRef et = wky_cg_lower_type(cg, ty->inner);
                if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
                addr = proved_bounds
                    ? LLVMBuildInBoundsGEP2(cg->builder, et, data_ptr, &idx, 1, "velem")
                    : LLVMBuildGEP2(cg->builder, et, data_ptr, &idx, 1, "velem");
                ty = ty->inner;
            } else if (ty && (ty->kind == MIR_TY_VIEW_SLICE || ty->kind == MIR_TY_STRIDE)) {
                LLVMTypeRef st = ty->kind == MIR_TY_STRIDE ? wky_cg_stride_type(cg) : wky_cg_slice_type(cg);
                LLVMValueRef data_ptr = LLVMBuildLoad2(cg->builder, cg->ptr_ty,
                    LLVMBuildStructGEP2(cg->builder, st, addr, 0, "sdata_p"), "sdata");
                if (!proved_bounds && cg->mir->bounds_check_mode >= 0) {
                    LLVMMetadataRef site = wky_mir_report_site(cg, fn->name, line, col, "bounds_check",
                                                               "index out of bounds", NULL);
                    LLVMValueRef len_val = LLVMBuildLoad2(cg->builder, cg->i64_ty,
                        LLVMBuildStructGEP2(cg->builder, st, addr, 1, "slen_p"), "slen");
                    LLVMValueRef oob = LLVMBuildICmp(cg->builder, LLVMIntUGE, idx, len_val, "soob");
                    wky_mir_report_attach(cg, oob, site);
                    emit_trap_if_site_msg(cg, ll_fn, oob, site, "Whisky: trap: slice index out of bounds\n");
                }
                LLVMTypeRef et = wky_cg_lower_type(cg, ty->inner);
                if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
                if (ty->kind == MIR_TY_STRIDE) {
                    LLVMValueRef step = LLVMBuildLoad2(cg->builder, cg->i64_ty,
                        LLVMBuildStructGEP2(cg->builder, st, addr, 2, "step_pointer"), "stride_step");
                    idx = LLVMBuildMul(cg->builder, idx, step, "strided_index");
                }
                addr = proved_bounds
                    ? LLVMBuildInBoundsGEP2(cg->builder, et, data_ptr, &idx, 1, "selem")
                    : LLVMBuildGEP2(cg->builder, et, data_ptr, &idx, 1, "selem");
                ty = ty->inner;
            } else if (ty && (ty->kind == MIR_TY_OWNER || ty->kind == MIR_TY_HEAP || ty->kind == MIR_TY_RAW_PTR)) {
                LLVMValueRef data_ptr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "optr");
                LLVMTypeRef et = wky_cg_lower_type(cg, ty->inner);
                if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
                addr = LLVMBuildGEP2(cg->builder, et, data_ptr, &idx, 1, "oelem");
                ty = ty->inner;
            }
        } else if (pr->kind == MIR_PROJ_DEREF) {
            addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "deref");
            if (ty) ty = ty->inner;
        }
    }
    if (out_type) *out_type = ty;
    return addr;
}

LLVMValueRef resolve_path_addr(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                                      const MirPath *p, const MirType **out_type, LLVMValueRef ll_fn) {
    return resolve_path_addr_ex(cg, fn, slots, p, out_type, ll_fn, 0, 0, 0);
}

LLVMValueRef load_path_ex(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                                 const MirPath *p, LLVMValueRef ll_fn, int proved_bounds,
                                 uint32_t line, uint32_t col) {
    const MirType *ty = NULL;
    LLVMValueRef addr = resolve_path_addr_ex(cg, fn, slots, p, &ty, ll_fn, proved_bounds, line, col);
    LLVMTypeRef lt = wky_cg_lower_type(cg, ty);
    if (LLVMGetTypeKind(lt) == LLVMVoidTypeKind) return LLVMConstNull(cg->i8_ty);
    LLVMValueRef ld = LLVMBuildLoad2(cg->builder, lt, addr, "ld");
    if (cg->opts && cg->opts->opt_level >= 2 && (!cg->mir || !cg->mir->draft_mode) &&
        LLVMGetTypeKind(lt) == LLVMIntegerTypeKind && p && p->root_local < fn->local_count) {
        const MirLocal *loc = &fn->locals[p->root_local];
        int has_rng = 0;
        int64_t lo = 0, hi = 0;
        if (p->proj_count == 1 && p->projs && p->projs[0].kind == MIR_PROJ_INDEX &&
            loc->has_opt_elem_range) {
            has_rng = 1; lo = loc->opt_elem_lo; hi = loc->opt_elem_hi;
        } else if (p->proj_count == 2 && p->projs &&
                   p->projs[0].kind == MIR_PROJ_INDEX && p->projs[1].kind == MIR_PROJ_FIELD &&
                   p->projs[1].field_index < 4 &&
                   (loc->opt_field_range_mask & (uint8_t)(1u << p->projs[1].field_index))) {
            uint32_t fi = p->projs[1].field_index;
            has_rng = 1; lo = loc->opt_field_lo[fi]; hi = loc->opt_field_hi[fi];
        }
        if (has_rng && lo <= hi && hi < INT64_MAX) {
            unsigned bw = LLVMGetIntTypeWidth(lt);
            uint64_t hi_ex = (uint64_t)hi + 1ULL;
            int valid_w = (bw == 64) ||
                          (bw < 64 && lo >= -(int64_t)(1ULL << (bw - 1)) && hi_ex < (1ULL << bw));
            if (valid_w && (uint64_t)lo != hi_ex) {
                LLVMValueRef md_vals[2] = {
                    LLVMConstInt(lt, (uint64_t)lo, 1),
                    LLVMConstInt(lt, hi_ex, 0)
                };
                LLVMMetadataRef mds[2] = {
                    LLVMValueAsMetadata(md_vals[0]),
                    LLVMValueAsMetadata(md_vals[1])
                };
                LLVMMetadataRef rng = LLVMMDNodeInContext2(cg->ctx, mds, 2);
                unsigned kind = LLVMGetMDKindIDInContext(cg->ctx, "range", 5);
                LLVMSetMetadata(ld, kind, LLVMMetadataAsValue(cg->ctx, rng));
            }
        }
    }
    return ld;
}

LLVMValueRef load_path(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                              const MirPath *p, LLVMValueRef ll_fn) {
    return load_path_ex(cg, fn, slots, p, ll_fn, 0, 0, 0);
}

LLVMValueRef coerce_val(MirCodegen *cg, LLVMValueRef val, LLVMTypeRef dst_ty, int is_signed) {
    LLVMTypeRef src_ty = LLVMTypeOf(val);
    if (src_ty == dst_ty) return val;
    LLVMTypeKind sk = LLVMGetTypeKind(src_ty), dk = LLVMGetTypeKind(dst_ty);
    if (sk == LLVMIntegerTypeKind && dk == LLVMIntegerTypeKind) {
        unsigned sw = LLVMGetIntTypeWidth(src_ty), dw = LLVMGetIntTypeWidth(dst_ty);
        if (dw == 1) return LLVMBuildICmp(cg->builder, LLVMIntNE, val, LLVMConstNull(src_ty), "tobool");
        if (dw > sw) return is_signed ? LLVMBuildSExt(cg->builder, val, dst_ty, "sext")
                                      : LLVMBuildZExt(cg->builder, val, dst_ty, "zext");
        return LLVMBuildTrunc(cg->builder, val, dst_ty, "trunc");
    }
    if (sk == LLVMIntegerTypeKind && is_llvm_fp(dk))
        return is_signed ? LLVMBuildSIToFP(cg->builder, val, dst_ty, "sitofp")
                         : LLVMBuildUIToFP(cg->builder, val, dst_ty, "uitofp");
    if (is_llvm_fp(sk) && dk == LLVMIntegerTypeKind) {
        if (LLVMGetIntTypeWidth(dst_ty) == 1)
            return LLVMBuildFCmp(cg->builder, LLVMRealUNE, val, LLVMConstNull(src_ty), "fptobool");
        return is_signed ? LLVMBuildFPToSI(cg->builder, val, dst_ty, "fptosi")
                         : LLVMBuildFPToUI(cg->builder, val, dst_ty, "fptoui");
    }
    if (is_llvm_fp(sk) && is_llvm_fp(dk)) {
        unsigned sb = LLVMSizeOfTypeInBits(cg->target_data, src_ty);
        unsigned db = LLVMSizeOfTypeInBits(cg->target_data, dst_ty);
        if (db > sb) return LLVMBuildFPExt(cg->builder, val, dst_ty, "fpext");
        if (db < sb) return LLVMBuildFPTrunc(cg->builder, val, dst_ty, "fptrunc");
        /* f16 <-> bf16 via f32 */
        LLVMValueRef mid = LLVMBuildFPExt(cg->builder, val, LLVMFloatTypeInContext(cg->ctx), "fpmid");
        return LLVMBuildFPTrunc(cg->builder, mid, dst_ty, "fptr");
    }
    if (sk == LLVMPointerTypeKind && dk == LLVMIntegerTypeKind) {
        if (LLVMGetIntTypeWidth(dst_ty) == 1)
            return LLVMBuildIsNotNull(cg->builder, val, "pbool");
        return LLVMBuildPtrToInt(cg->builder, val, dst_ty, "p2i");
    }
    if (sk == LLVMIntegerTypeKind && dk == LLVMPointerTypeKind)
        return LLVMBuildIntToPtr(cg->builder, val, dst_ty, "i2p");
    /* String / slice `{ ptr, i64 }` coerced to raw `ptr` for C FFI or print runtime */
    if (sk == LLVMStructTypeKind && dk == LLVMPointerTypeKind &&
        LLVMCountStructElementTypes(src_ty) >= 1 &&
        LLVMGetTypeKind(LLVMStructGetTypeAtIndex(src_ty, 0)) == LLVMPointerTypeKind) {
        return LLVMBuildExtractValue(cg->builder, val, 0, "sl_ptr");
    }
    return val;
}

LLVMValueRef emit_numeric_conversion(MirCodegen *cg, LLVMValueRef fn, LLVMValueRef value,
                                             const MirType *from, const MirType *to, int policy) {
    LLVMTypeRef src = LLVMTypeOf(value);
    LLVMTypeRef dst = wky_cg_lower_type(cg, to);
    int from_signed = is_signed_mir_type(from), to_signed = is_signed_mir_type(to);
    if (policy == MIR_CAST_CHECKED) {
        LLVMValueRef invalid;
        if (is_float_mir_type(from)) {
            unsigned bits = LLVMGetIntTypeWidth(dst) - (unsigned)to_signed;
            double limit = bits == 64 ? 0x1p64 : bits == 127 ? 0x1p127 : bits == 128 ? 0x1p128 : (double)(UINT64_C(1) << bits);
            LLVMTypeRef cmp_ty = LLVMDoubleTypeInContext(cg->ctx);
            LLVMValueRef v = coerce_val(cg, value, cmp_ty, 0);
            LLVMValueRef lower = LLVMConstReal(cmp_ty, to_signed ? -limit : 0.0);
            LLVMValueRef upper = LLVMConstReal(cmp_ty, limit);
            LLVMValueRef too_low = LLVMBuildFCmp(cg->builder, LLVMRealULT, v, lower, "conv_lt");
            LLVMValueRef too_high = LLVMBuildFCmp(cg->builder, LLVMRealOGE, v, upper, "conv_ge");
            invalid = LLVMBuildOr(cg->builder, too_low, too_high, "conv_outside");
        } else {
            /* An extra sign bit allows signed and unsigned values of the
             * widest operand to be compared in the same mathematical range. */
            unsigned sw = LLVMGetIntTypeWidth(src);
            unsigned dw = LLVMGetIntTypeWidth(dst);
            unsigned wide_w = (sw > dw ? sw : dw) + 1u;
            if (wide_w < 65u) wide_w = 65u;
            LLVMTypeRef wide = LLVMIntTypeInContext(cg->ctx, wide_w);
            LLVMValueRef wsrc = coerce_val(cg, value, wide, from_signed);
            LLVMValueRef converted = coerce_val(cg, value, dst, from_signed);
            LLVMValueRef wdst = coerce_val(cg, converted, wide, to_signed);
            invalid = LLVMBuildICmp(cg->builder, LLVMIntNE, wsrc, wdst, "conv_outside");
        }
        emit_trap_if_site_msg(cg, fn, invalid, NULL, "Whisky: trap: numeric conversion out of range\n");
    } else if (policy == MIR_CAST_LOSSY && is_float_mir_type(from)) {
        const char *name = to_signed ? "llvm.fptosi.sat" : "llvm.fptoui.sat";
        LLVMTypeRef types[] = { dst, src };
        LLVMValueRef intrinsic = LLVMGetIntrinsicDeclaration(cg->mod,
            LLVMLookupIntrinsicID(name, strlen(name)), types, 2);
        return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(intrinsic), intrinsic, &value, 1, "lossy_float");
    }
    return coerce_val(cg, value, dst, is_float_mir_type(from) ? to_signed : from_signed);
}

/* Grow only on success. A zero-sized element still needs a non-null
 * allocation, and all byte offsets must fit the signed address range. */
LLVMValueRef emit_vec_reserve(MirCodegen *cg, LLVMValueRef ll_fn,
                                    LLVMValueRef vec_slot, const MirType *elem_type,
                                    LLVMValueRef requested) {
    LLVMTypeRef vt = wky_cg_vec_type(cg);
    uint64_t size = type_byte_size(cg, wky_cg_lower_type(cg, elem_type));
    if (!size) size = 1;
    LLVMValueRef data_p = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 0, "data_slot");
    LLVMValueRef cap_p = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 2, "capacity_slot");
    LLVMValueRef capacity = LLVMBuildLoad2(cg->builder, cg->i64_ty, cap_p, "capacity");
    LLVMBasicBlockRef start = LLVMGetInsertBlock(cg->builder);
    LLVMBasicBlockRef check = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "reserve_check");
    LLVMBasicBlockRef alloc = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "reserve_alloc");
    LLVMBasicBlockRef store = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "reserve_store");
    LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "reserve_done");
    LLVMBuildCondBr(cg->builder,
        LLVMBuildICmp(cg->builder, LLVMIntUGT, requested, capacity, "reserve_grow"), check, done);
    LLVMPositionBuilderAtEnd(cg->builder, check);
    LLVMValueRef limit = LLVMConstInt(cg->i64_ty, INT64_MAX / size, 0);
    LLVMBuildCondBr(cg->builder,
        LLVMBuildICmp(cg->builder, LLVMIntULE, requested, limit, "reserve_fits"), alloc, done);
    LLVMPositionBuilderAtEnd(cg->builder, alloc);
    LLVMValueRef bytes = LLVMBuildMul(cg->builder, requested, LLVMConstInt(cg->i64_ty, size, 0), "reserve_bytes");
    LLVMValueRef old_data = LLVMBuildLoad2(cg->builder, cg->ptr_ty, data_p, "old_data");
    LLVMValueRef data = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->realloc_fn),
                                      cg->realloc_fn, (LLVMValueRef[]){old_data, bytes}, 2, "reserved_data");
    LLVMBuildCondBr(cg->builder, LLVMBuildIsNull(cg->builder, data, "reserve_oom"), done, store);
    LLVMPositionBuilderAtEnd(cg->builder, store);
    LLVMBuildStore(cg->builder, data, data_p);
    LLVMBuildStore(cg->builder, requested, cap_p);
    LLVMBuildBr(cg->builder, done);
    LLVMPositionBuilderAtEnd(cg->builder, done);
    LLVMValueRef result = LLVMBuildPhi(cg->builder, cg->i1_ty, "reserved");
    LLVMValueRef yes = LLVMConstInt(cg->i1_ty, 1, 0);
    LLVMValueRef no = LLVMConstNull(cg->i1_ty);
    LLVMAddIncoming(result, (LLVMValueRef[]){yes, no, no, yes},
                    (LLVMBasicBlockRef[]){start, check, alloc, store}, 4);
    return result;
}

static LLVMValueRef get_vec_grow_fn(MirCodegen *cg, uint64_t esize) {
    char nm[64];
    snprintf(nm, sizeof(nm), "__wky_vec_grow_%llu", (unsigned long long)esize);
    LLVMValueRef existing = LLVMGetNamedFunction(cg->mod, nm);
    if (existing) return existing;
    LLVMTypeRef ret_fields[2] = { cg->ptr_ty, cg->i64_ty };
    LLVMTypeRef ret_ty = LLVMStructTypeInContext(cg->ctx, ret_fields, 2, 0);
    LLVMTypeRef ps[2] = { cg->ptr_ty, cg->i64_ty };
    LLVMTypeRef ft = LLVMFunctionType(ret_ty, ps, 2, 0);
    LLVMValueRef gfn = LLVMAddFunction(cg->mod, nm, ft);
    LLVMSetLinkage(gfn, LLVMInternalLinkage);
    unsigned ni = LLVMGetEnumAttributeKindForName("noinline", 8);
    unsigned cold = LLVMGetEnumAttributeKindForName("cold", 4);
    unsigned nw = LLVMGetEnumAttributeKindForName("nounwind", 8);
    LLVMAddAttributeAtIndex(gfn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, ni, 0));
    if (cold) LLVMAddAttributeAtIndex(gfn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, cold, 0));
    LLVMAddAttributeAtIndex(gfn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, nw, 0));
    LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(cg->builder);
    LLVMMetadataRef saved_dl = LLVMGetCurrentDebugLocation2(cg->builder);
    LLVMSetCurrentDebugLocation2(cg->builder, NULL);
    LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(cg->ctx, gfn, "entry");
    LLVMPositionBuilderAtEnd(cg->builder, entry);
    LLVMValueRef old_ptr = LLVMGetParam(gfn, 0);
    LLVMValueRef cap = LLVMGetParam(gfn, 1);
    LLVMValueRef is_zero = LLVMBuildICmp(cg->builder, LLVMIntEQ, cap, LLVMConstNull(cg->i64_ty), "is0");
    LLVMValueRef doubled = LLVMBuildMul(cg->builder, cap, LLVMConstInt(cg->i64_ty, 2, 0), "cap2");
    LLVMValueRef new_cap = LLVMBuildSelect(cg->builder, is_zero, LLVMConstInt(cg->i64_ty, 8, 0), doubled, "new_cap");
    LLVMValueRef ov_cap = LLVMBuildICmp(cg->builder, LLVMIntULE, new_cap, cap, "cap_ov");
    LLVMValueRef cap_check = LLVMBuildAnd(cg->builder, LLVMBuildNot(cg->builder, is_zero, "nz"), ov_cap, "bad_cap");
    emit_trap_if(cg, gfn, cap_check);
    LLVMValueRef fits = LLVMConstInt(cg->i64_ty, INT64_MAX / esize, 0);
    emit_trap_if(cg, gfn, LLVMBuildICmp(cg->builder, LLVMIntUGT, new_cap, fits, "vec_capacity_overflow"));
    LLVMValueRef bytes = LLVMBuildMul(cg->builder, new_cap, LLVMConstInt(cg->i64_ty, esize, 0), "vec_bytes");
    LLVMValueRef malloc_fn = LLVMGetNamedFunction(cg->mod, "malloc");
    if (!malloc_fn) {
        LLVMTypeRef mps[1] = { cg->i64_ty };
        malloc_fn = LLVMAddFunction(cg->mod, "malloc", LLVMFunctionType(cg->ptr_ty, mps, 1, 0));
    }
    /* For buffers >= 16 KiB, malloc+memcpy+free avoids severe macOS realloc vm_copy overhead
     * (matching libc++ std::vector) while keeping in-place realloc fast for small buffers. */
    LLVMValueRef has_old = LLVMBuildIsNotNull(cg->builder, old_ptr, "has_old");
    LLVMValueRef is_large = LLVMBuildICmp(cg->builder, LLVMIntUGE, bytes,
                                          LLVMConstInt(cg->i64_ty, 16384, 0), "is_large");
    LLVMValueRef use_copy = LLVMBuildAnd(cg->builder, has_old, is_large, "use_copy");
    LLVMBasicBlockRef bb_copy = LLVMAppendBasicBlockInContext(cg->ctx, gfn, "grow_copy");
    LLVMBasicBlockRef bb_real = LLVMAppendBasicBlockInContext(cg->ctx, gfn, "grow_realloc");
    LLVMBasicBlockRef bb_done = LLVMAppendBasicBlockInContext(cg->ctx, gfn, "grow_done");
    LLVMBuildCondBr(cg->builder, use_copy, bb_copy, bb_real);

    LLVMPositionBuilderAtEnd(cg->builder, bb_copy);
    LLVMValueRef cp_ptr = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(malloc_fn),
        malloc_fn, (LLVMValueRef[]){ bytes }, 1, "cp_ptr");
    emit_trap_if(cg, gfn, LLVMBuildIsNull(cg->builder, cp_ptr, "oom_copy"));
    LLVMValueRef old_bytes = LLVMBuildMul(cg->builder, cap, LLVMConstInt(cg->i64_ty, esize, 0), "old_bytes");
    LLVMBuildMemCpy(cg->builder, cp_ptr, 1, old_ptr, 1, old_bytes);
    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->free_fn), cg->free_fn,
                   (LLVMValueRef[]){ old_ptr }, 1, "");
    LLVMBasicBlockRef bb_copy_ok = LLVMGetInsertBlock(cg->builder);
    LLVMBuildBr(cg->builder, bb_done);

    LLVMPositionBuilderAtEnd(cg->builder, bb_real);
    LLVMValueRef rl_ptr = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->realloc_fn),
        cg->realloc_fn, (LLVMValueRef[]){ old_ptr, bytes }, 2, "rl_ptr");
    emit_trap_if(cg, gfn, LLVMBuildIsNull(cg->builder, rl_ptr, "oom"));
    LLVMBasicBlockRef bb_real_ok = LLVMGetInsertBlock(cg->builder);
    LLVMBuildBr(cg->builder, bb_done);

    LLVMPositionBuilderAtEnd(cg->builder, bb_done);
    LLVMValueRef new_ptr = LLVMBuildPhi(cg->builder, cg->ptr_ty, "new_ptr");
    LLVMAddIncoming(new_ptr, (LLVMValueRef[]){ cp_ptr, rl_ptr },
                    (LLVMBasicBlockRef[]){ bb_copy_ok, bb_real_ok }, 2);
    LLVMValueRef agg = LLVMGetUndef(ret_ty);
    agg = LLVMBuildInsertValue(cg->builder, agg, new_ptr, 0, "g_ptr");
    agg = LLVMBuildInsertValue(cg->builder, agg, new_cap, 1, "g_cap");
    LLVMBuildRet(cg->builder, agg);
    if (saved_bb) LLVMPositionBuilderAtEnd(cg->builder, saved_bb);
    if (saved_dl) LLVMSetCurrentDebugLocation2(cg->builder, saved_dl);
    return gfn;
}

void emit_vec_push(MirCodegen *cg, LLVMValueRef ll_fn, LLVMValueRef vec_slot,
                          const MirType *elem_mir_ty, LLVMValueRef elem_val, int proved_no_grow) {
    LLVMTypeRef vt = wky_cg_vec_type(cg);
    LLVMTypeRef et = wky_cg_lower_type(cg, elem_mir_ty);
    if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
    uint64_t esize = type_byte_size(cg, et);
    if (!esize) esize = 1;

    LLVMValueRef data_p = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 0, "vdp");
    LLVMValueRef len_p  = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 1, "vlp");
    LLVMValueRef cap_p  = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 2, "vcp");

    LLVMValueRef len = LLVMBuildLoad2(cg->builder, cg->i64_ty, len_p, "len");
    if (!proved_no_grow) {
        LLVMValueRef cap = LLVMBuildLoad2(cg->builder, cg->i64_ty, cap_p, "cap");
        LLVMValueRef need_grow = LLVMBuildICmp(cg->builder, LLVMIntEQ, len, cap, "need_grow");

        LLVMBasicBlockRef grow_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_grow");
        LLVMBasicBlockRef store_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_store");
        LLVMValueRef br = LLVMBuildCondBr(cg->builder, need_grow, grow_bb, store_bb);
        wky_cg_set_branch_weights(cg, br, 1, 10000);

        LLVMPositionBuilderAtEnd(cg->builder, grow_bb);
        LLVMValueRef old_ptr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, data_p, "old_ptr");
        LLVMValueRef gfn = get_vec_grow_fn(cg, esize);
        LLVMValueRef grew = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(gfn), gfn,
                                           (LLVMValueRef[]){ old_ptr, cap }, 2, "grew");
        LLVMValueRef new_ptr = LLVMBuildExtractValue(cg->builder, grew, 0, "new_ptr");
        LLVMValueRef new_cap = LLVMBuildExtractValue(cg->builder, grew, 1, "new_cap");
        LLVMBuildStore(cg->builder, new_ptr, data_p);
        LLVMBuildStore(cg->builder, new_cap, cap_p);
        LLVMBuildBr(cg->builder, store_bb);

        LLVMPositionBuilderAtEnd(cg->builder, store_bb);
    }
    LLVMValueRef data = LLVMBuildLoad2(cg->builder, cg->ptr_ty, data_p, "data");
    LLVMValueRef slot = LLVMBuildInBoundsGEP2(cg->builder, et, data, &len, 1, "elem_slot");
    LLVMBuildStore(cg->builder, coerce_val(cg, elem_val, et, is_signed_mir_type(elem_mir_ty)), slot);
    LLVMBuildStore(cg->builder, LLVMBuildNUWAdd(cg->builder, len, LLVMConstInt(cg->i64_ty, 1, 0), "nlen"), len_p);
}

LLVMTypeRef enum_payload_type(MirCodegen *cg, const MirEnumVariant *variant) {
    LLVMTypeRef fields[16];
    for (uint32_t i = 0; i < variant->payload_count; ++i)
        fields[i] = wky_cg_lower_type(cg, variant->payload_types[i]);
    return LLVMStructTypeInContext(cg->ctx, fields, variant->payload_count, 0);
}

LLVMValueRef emit_torch_retain(MirCodegen *cg, LLVMValueRef ptr_val, const MirType *ty) {
    if (!ty || !mir_type_is_torch_handle(ty)) return ptr_val;
    const char *nm = (ty->kind == MIR_TY_TENSOR) ? "wky_tensor_retain"
                   : (ty->kind == MIR_TY_NN_MODULE) ? "wky_module_retain"
                   : (ty->kind == MIR_TY_OPTIM) ? "wky_optim_retain"
                   : (ty->kind == MIR_TY_LR_SCHEDULER) ? "wky_sched_retain"
                   : (ty->kind == MIR_TY_GRAD_SCALER) ? "wky_scaler_retain"
                   : "wky_dataloader_retain";
    LLVMValueRef fn = LLVMGetNamedFunction(cg->mod, nm);
    if (!fn) {
        LLVMTypeRef ft = LLVMFunctionType(cg->ptr_ty, &cg->ptr_ty, 1, 0);
        fn = LLVMAddFunction(cg->mod, nm, ft);
    }
    return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(fn), fn, &ptr_val, 1, "tret");
}

void emit_torch_free(MirCodegen *cg, LLVMValueRef ptr_val, const MirType *ty) {
    if (!ty || !mir_type_is_torch_handle(ty)) return;
    const char *nm = (ty->kind == MIR_TY_TENSOR) ? "wky_tensor_free"
                   : (ty->kind == MIR_TY_NN_MODULE) ? "wky_module_free"
                   : (ty->kind == MIR_TY_OPTIM) ? "wky_optim_free"
                   : (ty->kind == MIR_TY_LR_SCHEDULER) ? "wky_sched_free"
                   : (ty->kind == MIR_TY_GRAD_SCALER) ? "wky_scaler_free"
                   : "wky_dataloader_free";
    LLVMValueRef fn = LLVMGetNamedFunction(cg->mod, nm);
    if (!fn) {
        LLVMTypeRef ft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), &cg->ptr_ty, 1, 0);
        fn = LLVMAddFunction(cg->mod, nm, ft);
    }
    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(fn), fn, &ptr_val, 1, "");
}

void emit_drop_value(MirCodegen *cg, LLVMValueRef ll_fn,
                            LLVMValueRef addr, const MirType *ty, unsigned depth) {
    if (!ty || depth > 32) return;
    switch (ty->kind) {
    case MIR_TY_TENSOR:
    case MIR_TY_NN_MODULE:
    case MIR_TY_OPTIM:
    case MIR_TY_DATALOADER:
    case MIR_TY_LR_SCHEDULER:
    case MIR_TY_GRAD_SCALER: {
        LLVMValueRef p = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "tdrop_p");
        emit_torch_free(cg, p, ty);
        LLVMBuildStore(cg->builder, LLVMConstNull(cg->ptr_ty), addr);
        break;
    }
    case MIR_TY_OWNER:
    case MIR_TY_HEAP: {
        LLVMValueRef p = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "drop_p");
        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->free_fn), cg->free_fn, &p, 1, "");
        LLVMBuildStore(cg->builder, LLVMConstNull(cg->ptr_ty), addr);
        break;
    }
    case MIR_TY_BOX_LAMBDA: {
        LLVMTypeRef bt = wky_cg_box_lambda_type(cg);
        LLVMValueRef dp = LLVMBuildLoad2(cg->builder, cg->ptr_ty,
            LLVMBuildStructGEP2(cg->builder, bt, addr, 1, "bl_dp"), "bl_dr");
        LLVMValueRef ep = LLVMBuildLoad2(cg->builder, cg->ptr_ty,
            LLVMBuildStructGEP2(cg->builder, bt, addr, 2, "bl_ep"), "bl_ev");
        LLVMValueRef has_env = LLVMBuildIsNotNull(cg->builder, ep, "bl_has_env");
        LLVMBasicBlockRef drop_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "bl_drop");
        LLVMBasicBlockRef call_dp = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "bl_call_dp");
        LLVMBasicBlockRef free_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "bl_free");
        LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "bl_done");
        LLVMBuildCondBr(cg->builder, has_env, drop_bb, done_bb);
        LLVMPositionBuilderAtEnd(cg->builder, drop_bb);
        LLVMBuildCondBr(cg->builder, LLVMBuildIsNotNull(cg->builder, dp, "bl_has_dp"), call_dp, free_bb);
        LLVMPositionBuilderAtEnd(cg->builder, call_dp);
        LLVMTypeRef dft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), &cg->ptr_ty, 1, 0);
        LLVMBuildCall2(cg->builder, dft, dp, &ep, 1, "");
        LLVMBuildBr(cg->builder, free_bb);
        LLVMPositionBuilderAtEnd(cg->builder, free_bb);
        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->free_fn), cg->free_fn, &ep, 1, "");
        LLVMBuildBr(cg->builder, done_bb);
        LLVMPositionBuilderAtEnd(cg->builder, done_bb);
        LLVMBuildStore(cg->builder, LLVMConstNull(bt), addr);
        break;
    }
    case MIR_TY_SHARED:
    case MIR_TY_ATOMIC_SHARED: {
        LLVMValueRef p = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "rc_p");
        LLVMValueRef is_null = LLVMBuildIsNull(cg->builder, p, "rc_null");
        LLVMBasicBlockRef dec_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "rc_dec");
        LLVMBasicBlockRef free_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "rc_free");
        LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "rc_done");
        LLVMBuildCondBr(cg->builder, is_null, done_bb, dec_bb);
        LLVMPositionBuilderAtEnd(cg->builder, dec_bb);
        LLVMValueRef next_rc;
        if (ty->kind == MIR_TY_ATOMIC_SHARED) {
            LLVMValueRef old = LLVMBuildAtomicRMW(cg->builder, LLVMAtomicRMWBinOpSub, p,
                LLVMConstInt(cg->i64_ty, 1, 0), LLVMAtomicOrderingAcquireRelease, 0);
            next_rc = LLVMBuildSub(cg->builder, old, LLVMConstInt(cg->i64_ty, 1, 0), "arc_rem");
        } else {
            LLVMValueRef cur = LLVMBuildLoad2(cg->builder, cg->i64_ty, p, "rc_cur");
            next_rc = LLVMBuildSub(cg->builder, cur, LLVMConstInt(cg->i64_ty, 1, 0), "rc_rem");
            LLVMBuildStore(cg->builder, next_rc, p);
        }
        LLVMBuildCondBr(cg->builder,
            LLVMBuildICmp(cg->builder, LLVMIntEQ, next_rc, LLVMConstNull(cg->i64_ty), "rc_zero"),
            free_bb, done_bb);
        LLVMPositionBuilderAtEnd(cg->builder, free_bb);
        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->free_fn), cg->free_fn, &p, 1, "");
        LLVMBuildBr(cg->builder, done_bb);
        LLVMPositionBuilderAtEnd(cg->builder, done_bb);
        LLVMBuildStore(cg->builder, LLVMConstNull(cg->ptr_ty), addr);
        break;
    }
    case MIR_TY_VEC: {
        LLVMTypeRef vt = wky_cg_vec_type(cg);
        LLVMValueRef dp = LLVMBuildStructGEP2(cg->builder, vt, addr, 0, "vdp");
        LLVMValueRef lp = LLVMBuildStructGEP2(cg->builder, vt, addr, 1, "vlp");
        LLVMValueRef data = LLVMBuildLoad2(cg->builder, cg->ptr_ty, dp, "vdrop_p");
        if (ty->inner && mir_type_contains_owner(cg->mir, ty->inner)) {
            LLVMValueRef len = LLVMBuildLoad2(cg->builder, cg->i64_ty, lp, "vdrop_len");
            LLVMTypeRef et = wky_cg_lower_type(cg, ty->inner);
            LLVMValueRef idx_slot = build_entry_alloca(cg, ll_fn, cg->i64_ty, NULL, "vdrop_i");
            LLVMBuildStore(cg->builder, LLVMConstNull(cg->i64_ty), idx_slot);
            LLVMBasicBlockRef hdr = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vdrop_hdr");
            LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vdrop_body");
            LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vdrop_done");
            LLVMBuildBr(cg->builder, hdr);
            LLVMPositionBuilderAtEnd(cg->builder, hdr);
            LLVMValueRef iv = LLVMBuildLoad2(cg->builder, cg->i64_ty, idx_slot, "vi");
            LLVMBuildCondBr(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntULT, iv, len, "vmore"), body, done);
            LLVMPositionBuilderAtEnd(cg->builder, body);
            LLVMValueRef elem_addr = LLVMBuildGEP2(cg->builder, et, data, &iv, 1, "vdrop_el");
            emit_drop_value(cg, ll_fn, elem_addr, ty->inner, depth + 1);
            LLVMBuildStore(cg->builder, LLVMBuildAdd(cg->builder, iv, LLVMConstInt(cg->i64_ty, 1, 0), "vi1"), idx_slot);
            LLVMBuildBr(cg->builder, hdr);
            LLVMPositionBuilderAtEnd(cg->builder, done);
        }
        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->free_fn), cg->free_fn, &data, 1, "");
        LLVMBuildStore(cg->builder, LLVMConstNull(vt), addr);
        break;
    }
    case MIR_TY_STRUCT: {
        const MirStruct *st = mir_find_struct(cg->mir, ty->name);
        if (!st || st->is_c_union) break;
        MirStructLayout *lay = wky_cg_struct_layout(cg, st->name);
        LLVMTypeRef lt = lay ? lay->llvm_ty : wky_cg_lower_type(cg, ty);
        if (st->destructor) {
            LLVMValueRef flag = LLVMBuildStructGEP2(cg->builder, lt, addr, lay->destructor_flag_index, "cleanup_flag");
            LLVMValueRef active = LLVMBuildLoad2(cg->builder, cg->i8_ty, flag, "cleanup_active");
            LLVMBasicBlockRef run = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "cleanup_run");
            LLVMBasicBlockRef fields = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "cleanup_fields");
            LLVMBuildCondBr(cg->builder, LLVMBuildIsNotNull(cg->builder, active, "cleanup_needed"), run, fields);
            LLVMPositionBuilderAtEnd(cg->builder, run);
            LLVMBuildStore(cg->builder, LLVMConstNull(cg->i8_ty), flag);
            LLVMValueRef hook = LLVMGetNamedFunction(cg->mod, st->destructor->name);
            LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(hook), hook, &addr, 1, "");
            LLVMBuildBr(cg->builder, fields);
            LLVMPositionBuilderAtEnd(cg->builder, fields);
        }
        for (uint32_t i = st->field_count; i; --i) {
            uint32_t fi = i - 1;
            if (!mir_type_has_heap_drop(cg->mir, st->fields[fi].type)) continue;
            uint32_t lfi = lay ? lay->llvm_field_indices[fi] : fi;
            LLVMValueRef fa = LLVMBuildStructGEP2(cg->builder, lt, addr, lfi, "fdrop");
            emit_drop_value(cg, ll_fn, fa, st->fields[fi].type, depth + 1);
        }
        break;
    }
    case MIR_TY_ARRAY: {
        if (!ty->inner || !mir_type_contains_owner(cg->mir, ty->inner)) break;
        LLVMTypeRef at = wky_cg_lower_type(cg, ty);
        LLVMValueRef zero = LLVMConstNull(cg->i64_ty);
        for (uint64_t i = 0; i < ty->array_len; ++i) {
            LLVMValueRef idxs[2] = { zero, LLVMConstInt(cg->i64_ty, i, 0) };
            LLVMValueRef ea = LLVMBuildGEP2(cg->builder, at, addr, idxs, 2, "adrop");
            emit_drop_value(cg, ll_fn, ea, ty->inner, depth + 1);
        }
        break;
    }
    case MIR_TY_OPTION:
    case MIR_TY_RESULT:
    case MIR_TY_ENUM: {
        if (!mir_type_has_heap_drop(cg->mir, ty)) break;
        const MirEnum *en = ty->kind == MIR_TY_ENUM ? mir_find_enum(cg->mir, ty->name) : NULL;
        LLVMTypeRef layout = wky_cg_lower_type(cg, ty);
        LLVMTypeRef tag_ty = LLVMStructGetTypeAtIndex(layout, 0);
        LLVMValueRef tag_addr = LLVMBuildStructGEP2(cg->builder, layout, addr, 0, "drop_tag_p");
        LLVMValueRef tag = LLVMBuildLoad2(cg->builder, tag_ty, tag_addr, "drop_tag");
        LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "drop_done");
        uint32_t count = en ? en->variant_count : (ty->kind == MIR_TY_OPTION ? 1 : 2);
        LLVMValueRef dispatch = LLVMBuildSwitch(cg->builder, tag, done, count);
        for (uint32_t i = 0; i < count; ++i) {
            MirType *const *fields;
            LLVMValueRef payload_addr = addr;
            LLVMTypeRef payload_layout = layout;
            uint32_t first = 0, field_count = 1;
            int64_t variant_tag = i == 0 ? 1 : 0;
            MirType *payload = i == 0 ? ty->inner : ty->error;
            if (en) {
                const MirEnumVariant *variant = &en->variants[i];
                fields = variant->payload_types;
                variant_tag = variant->tag;
                field_count = variant->payload_count;
            } else {
                fields = &payload;
                first = i + 1;
            }
            int needs_drop = 0;
            for (uint32_t j = 0; j < field_count; ++j)
                needs_drop |= mir_type_has_heap_drop(cg->mir, fields[j]);
            if (!needs_drop) continue;
            LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "drop_payload");
            LLVMAddCase(dispatch, LLVMConstInt(tag_ty, (uint64_t)variant_tag, 1), body);
            LLVMPositionBuilderAtEnd(cg->builder, body);
            if (en) {
                payload_addr = LLVMBuildStructGEP2(cg->builder, layout, addr, 1, "drop_payload_p");
                payload_layout = enum_payload_type(cg, &en->variants[i]);
            }
            for (uint32_t j = 0; j < field_count; ++j) {
                if (!mir_type_has_heap_drop(cg->mir, fields[j])) continue;
                LLVMValueRef field = LLVMBuildStructGEP2(cg->builder, payload_layout, payload_addr,
                                                          first + j, "drop_field");
                emit_drop_value(cg, ll_fn, field, fields[j], depth + 1);
            }
            LLVMBuildBr(cg->builder, done);
        }
        LLVMPositionBuilderAtEnd(cg->builder, done);
        emit_zero_slot(cg, addr, layout);
        break;
    }
    default:
        break;
    }
}

void emit_zero_slot(MirCodegen *cg, LLVMValueRef dst, LLVMTypeRef lt) {
    if (cg->in_secret_fn) { emit_secret_zero_slot(cg, dst, lt); return; }
    LLVMTypeKind k = LLVMGetTypeKind(lt);
    if (k == LLVMVoidTypeKind) return;
    if (k == LLVMArrayTypeKind || k == LLVMStructTypeKind) {
        uint64_t sz = type_byte_size(cg, lt);
        if (sz > 64) {
            LLVMBuildMemSet(cg->builder, dst, LLVMConstNull(cg->i8_ty),
                            LLVMConstInt(cg->i64_ty, sz, 0), 1);
            return;
        }
    }
    LLVMBuildStore(cg->builder, LLVMConstNull(lt), dst);
}

void emit_copy_slot(MirCodegen *cg, LLVMValueRef dst, LLVMValueRef src, LLVMTypeRef lt) {
    if (cg->in_secret_fn) { emit_secret_copy_slot(cg, dst, src, lt); return; }
    LLVMTypeKind k = LLVMGetTypeKind(lt);
    if (k == LLVMVoidTypeKind) return;
    if (k == LLVMArrayTypeKind || k == LLVMStructTypeKind) {
        uint64_t sz = type_byte_size(cg, lt);
        if (sz > 64) {
            LLVMBuildMemMove(cg->builder, dst, 1, src, 1,
                             LLVMConstInt(cg->i64_ty, sz, 0));
            return;
        }
    }
    LLVMBuildStore(cg->builder, LLVMBuildLoad2(cg->builder, lt, src, "agg_ld"), dst);
}

void emit_secret_zero_slot(MirCodegen *cg, LLVMValueRef dst, LLVMTypeRef lt) {
    LLVMTypeKind k = LLVMGetTypeKind(lt);
    if (k == LLVMVoidTypeKind) return;
    if (k == LLVMArrayTypeKind || k == LLVMStructTypeKind) {
        uint64_t sz = type_byte_size(cg, lt);
        uint64_t off = 0;
        while (off + 8 <= sz) {
            LLVMValueRef idx = LLVMConstInt(cg->i64_ty, off, 0);
            LLVMValueRef p = LLVMBuildGEP2(cg->builder, cg->i8_ty, dst, &idx, 1, "sz_p");
            LLVMValueRef st = LLVMBuildStore(cg->builder, LLVMConstNull(cg->i64_ty), p);
            LLVMSetVolatile(st, 1);
            off += 8;
        }
        while (off < sz) {
            LLVMValueRef idx = LLVMConstInt(cg->i64_ty, off, 0);
            LLVMValueRef p = LLVMBuildGEP2(cg->builder, cg->i8_ty, dst, &idx, 1, "sz_bp");
            LLVMValueRef st = LLVMBuildStore(cg->builder, LLVMConstNull(cg->i8_ty), p);
            LLVMSetVolatile(st, 1);
            off += 1;
        }
        return;
    }
    LLVMValueRef st = LLVMBuildStore(cg->builder, LLVMConstNull(lt), dst);
    LLVMSetVolatile(st, 1);
}

void emit_secret_copy_slot(MirCodegen *cg, LLVMValueRef dst, LLVMValueRef src, LLVMTypeRef lt) {
    LLVMTypeKind k = LLVMGetTypeKind(lt);
    if (k == LLVMVoidTypeKind) return;
    if (k == LLVMArrayTypeKind || k == LLVMStructTypeKind) {
        uint64_t sz = type_byte_size(cg, lt);
        uint64_t off = 0;
        while (off + 8 <= sz) {
            LLVMValueRef idx = LLVMConstInt(cg->i64_ty, off, 0);
            LLVMValueRef sp = LLVMBuildGEP2(cg->builder, cg->i8_ty, src, &idx, 1, "sc_sp");
            LLVMValueRef dp = LLVMBuildGEP2(cg->builder, cg->i8_ty, dst, &idx, 1, "sc_dp");
            LLVMValueRef lv = LLVMBuildLoad2(cg->builder, cg->i64_ty, sp, "sc_v");
            LLVMSetVolatile(lv, 1);
            LLVMValueRef st = LLVMBuildStore(cg->builder, lv, dp);
            LLVMSetVolatile(st, 1);
            off += 8;
        }
        while (off < sz) {
            LLVMValueRef idx = LLVMConstInt(cg->i64_ty, off, 0);
            LLVMValueRef sp = LLVMBuildGEP2(cg->builder, cg->i8_ty, src, &idx, 1, "sc_bsp");
            LLVMValueRef dp = LLVMBuildGEP2(cg->builder, cg->i8_ty, dst, &idx, 1, "sc_bdp");
            LLVMValueRef lv = LLVMBuildLoad2(cg->builder, cg->i8_ty, sp, "sc_bv");
            LLVMSetVolatile(lv, 1);
            LLVMValueRef st = LLVMBuildStore(cg->builder, lv, dp);
            LLVMSetVolatile(st, 1);
            off += 1;
        }
        return;
    }
    LLVMValueRef lv = LLVMBuildLoad2(cg->builder, lt, src, "sc_ld");
    LLVMSetVolatile(lv, 1);
    LLVMValueRef st = LLVMBuildStore(cg->builder, lv, dst);
    LLVMSetVolatile(st, 1);
}

void zero_if_owning(MirCodegen *cg, LLVMValueRef addr, const MirType *ty) {
    if (!ty || !mir_type_contains_owner(cg->mir, ty)) return;
    LLVMTypeRef lt = wky_cg_lower_type(cg, ty);
    emit_zero_slot(cg, addr, lt);
}

LLVMValueRef emit_vec_pop(MirCodegen *cg, LLVMValueRef ll_fn, LLVMValueRef vec_slot,
                                 const MirType *elem_mir_ty, int proved_nonempty) {
    LLVMTypeRef vt = wky_cg_vec_type(cg);
    LLVMTypeRef et = wky_cg_lower_type(cg, elem_mir_ty);
    if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
    LLVMValueRef data_p = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 0, "vdp");
    LLVMValueRef len_p  = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 1, "vlp");
    LLVMValueRef len = LLVMBuildLoad2(cg->builder, cg->i64_ty, len_p, "len");
    if (!proved_nonempty)
        emit_trap_if(cg, ll_fn, LLVMBuildICmp(cg->builder, LLVMIntEQ, len, LLVMConstNull(cg->i64_ty), "empty"));
    LLVMValueRef nlen = LLVMBuildNUWSub(cg->builder, len, LLVMConstInt(cg->i64_ty, 1, 0), "nlen");
    LLVMBuildStore(cg->builder, nlen, len_p);
    LLVMValueRef data = LLVMBuildLoad2(cg->builder, cg->ptr_ty, data_p, "data");
    LLVMValueRef slot = proved_nonempty
        ? LLVMBuildInBoundsGEP2(cg->builder, et, data, &nlen, 1, "pop_slot")
        : LLVMBuildGEP2(cg->builder, et, data, &nlen, 1, "pop_slot");
    return LLVMBuildLoad2(cg->builder, et, slot, "popped");
}

void extract_slice_ptr_len_stride(MirCodegen *cg, LLVMValueRef addr, const MirType *sty,
                                  LLVMValueRef *ptr_out, LLVMValueRef *len_out,
                                  LLVMValueRef *stride_out) {
    if (sty && sty->kind == MIR_TY_VIEW_REF && sty->inner) {
        addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "ref_sl");
        sty = sty->inner;
    }
    if (stride_out) *stride_out = LLVMConstInt(cg->i64_ty, 1, 0);
    if (sty && (sty->kind == MIR_TY_VIEW_SLICE || sty->kind == MIR_TY_STRIDE)) {
        LLVMTypeRef st = sty->kind == MIR_TY_STRIDE ? wky_cg_stride_type(cg) : wky_cg_slice_type(cg);
        *ptr_out = LLVMBuildLoad2(cg->builder, cg->ptr_ty, LLVMBuildStructGEP2(cg->builder, st, addr, 0, "sp"), "sptr");
        *len_out = LLVMBuildLoad2(cg->builder, cg->i64_ty, LLVMBuildStructGEP2(cg->builder, st, addr, 1, "sl"), "slen");
        if (stride_out && sty->kind == MIR_TY_STRIDE)
            *stride_out = LLVMBuildLoad2(cg->builder, cg->i64_ty,
                                         LLVMBuildStructGEP2(cg->builder, st, addr, 2, "ss"), "sstep");
    } else if (sty && sty->kind == MIR_TY_VEC) {
        LLVMTypeRef vt = wky_cg_vec_type(cg);
        *ptr_out = LLVMBuildLoad2(cg->builder, cg->ptr_ty, LLVMBuildStructGEP2(cg->builder, vt, addr, 0, "vp"), "vptr");
        *len_out = LLVMBuildLoad2(cg->builder, cg->i64_ty, LLVMBuildStructGEP2(cg->builder, vt, addr, 1, "vl"), "vlen");
    } else if (sty && sty->kind == MIR_TY_ARRAY) {
        *ptr_out = addr;
        *len_out = LLVMConstInt(cg->i64_ty, sty->array_len, 0);
    } else {
        *ptr_out = addr;
        *len_out = LLVMConstInt(cg->i64_ty, 0, 0);
    }
}

void extract_slice_ptr_len(MirCodegen *cg, LLVMValueRef addr, const MirType *sty,
                           LLVMValueRef *ptr_out, LLVMValueRef *len_out) {
    extract_slice_ptr_len_stride(cg, addr, sty, ptr_out, len_out, NULL);
}

LLVMValueRef emit_reduction_intrinsic(MirCodegen *cg, LLVMValueRef ll_fn,
                                             const char *op, const MirType *elem_ty,
                                             LLVMValueRef ptr0, LLVMValueRef len0, LLVMValueRef stride0,
                                             LLVMValueRef ptr1, LLVMValueRef len1, LLVMValueRef stride1,
                                             const MirType *ret_ty) {
    LLVMTypeRef et = wky_cg_lower_type(cg, elem_ty ? elem_ty : ret_ty);
    LLVMTypeRef rt = wky_cg_lower_type(cg, ret_ty);
    int is_fp = is_float_mir_type(elem_ty ? elem_ty : ret_ty);
    int is_sgn = is_signed_mir_type(elem_ty ? elem_ty : ret_ty);
    int is_dot = !strcmp(op, "dot");
    int keep_elem = !strcmp(op, "max") || !strcmp(op, "min");
    if (!stride0) stride0 = LLVMConstInt(cg->i64_ty, 1, 0);
    if (!stride1) stride1 = LLVMConstInt(cg->i64_ty, 1, 0);

    LLVMValueRef trip = len0;
    if (is_dot) {
        LLVMValueRef lt = LLVMBuildICmp(cg->builder, LLVMIntULT, len0, len1, "dlt");
        trip = LLVMBuildSelect(cg->builder, lt, len0, len1, "trip");
    }
    LLVMValueRef has_any = LLVMBuildICmp(cg->builder, LLVMIntUGT, trip, LLVMConstNull(cg->i64_ty), "has_any");
    if (keep_elem) {
        emit_trap_if_site_msg(cg, ll_fn, LLVMBuildNot(cg->builder, has_any, "empty_red"),
                              NULL, "Whisky: trap: min/max of empty slice\n");
    }
    LLVMValueRef acc_slot = build_entry_alloca(cg, ll_fn, rt, NULL, "red_acc");
    LLVMValueRef idx_slot = build_entry_alloca(cg, ll_fn, cg->i64_ty, NULL, "red_i");
    LLVMBuildStore(cg->builder, LLVMConstNull(cg->i64_ty), idx_slot);

    LLVMBasicBlockRef hdr = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "red_hdr");
    LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "red_body");
    LLVMBasicBlockRef exit_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "red_exit");

    if (keep_elem) {
        LLVMValueRef e0 = LLVMBuildLoad2(cg->builder, et, ptr0, "e0");
        LLVMBuildStore(cg->builder, coerce_val(cg, e0, rt, is_sgn), acc_slot);
        LLVMBuildStore(cg->builder, LLVMConstInt(cg->i64_ty, 1, 0), idx_slot);
        LLVMBuildBr(cg->builder, hdr);
    } else {
        LLVMBuildStore(cg->builder, LLVMConstNull(rt), acc_slot);
        LLVMBuildCondBr(cg->builder, has_any, hdr, exit_bb);
    }

    LLVMPositionBuilderAtEnd(cg->builder, hdr);
    LLVMValueRef iv = LLVMBuildLoad2(cg->builder, cg->i64_ty, idx_slot, "ri");
    LLVMBuildCondBr(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntULT, iv, trip, "rc"), body, exit_bb);

    LLVMPositionBuilderAtEnd(cg->builder, body);
    LLVMValueRef acc = LLVMBuildLoad2(cg->builder, rt, acc_slot, "acc");
    LLVMValueRef off0 = LLVMBuildMul(cg->builder, iv, stride0, "roff0");
    LLVMValueRef ev = LLVMBuildLoad2(cg->builder, et, LLVMBuildGEP2(cg->builder, et, ptr0, &off0, 1, "ep"), "ev");
    LLVMValueRef ev_w = coerce_val(cg, ev, rt, is_sgn);
    LLVMValueRef next_acc = acc;
    if (is_dot) {
        LLVMValueRef off1 = LLVMBuildMul(cg->builder, iv, stride1, "roff1");
        LLVMValueRef fv = LLVMBuildLoad2(cg->builder, et, LLVMBuildGEP2(cg->builder, et, ptr1, &off1, 1, "fp"), "fv");
        LLVMValueRef fv_w = coerce_val(cg, fv, rt, is_sgn);
        if (is_fp) next_acc = LLVMBuildFAdd(cg->builder, acc, LLVMBuildFMul(cg->builder, ev_w, fv_w, "pr"), "da");
        else next_acc = LLVMBuildAdd(cg->builder, acc, LLVMBuildMul(cg->builder, ev_w, fv_w, "pr"), "da");
    } else if (!strcmp(op, "sum")) {
        next_acc = is_fp ? LLVMBuildFAdd(cg->builder, acc, ev_w, "sa") : LLVMBuildAdd(cg->builder, acc, ev_w, "sa");
    } else {
        int is_max = (op[1] == 'a');
        LLVMValueRef cmp = is_fp
            ? LLVMBuildFCmp(cg->builder, is_max ? LLVMRealOGT : LLVMRealOLT, ev_w, acc, "mc")
            : LLVMBuildICmp(cg->builder, is_sgn ? (is_max ? LLVMIntSGT : LLVMIntSLT)
                                                : (is_max ? LLVMIntUGT : LLVMIntULT), ev_w, acc, "mc");
        next_acc = LLVMBuildSelect(cg->builder, cmp, ev_w, acc, "mb");
    }
    LLVMBuildStore(cg->builder, next_acc, acc_slot);
    LLVMBuildStore(cg->builder, LLVMBuildAdd(cg->builder, iv, LLVMConstInt(cg->i64_ty, 1, 0), "ri1"), idx_slot);
    LLVMBuildBr(cg->builder, hdr);

    LLVMPositionBuilderAtEnd(cg->builder, exit_bb);
    return LLVMBuildLoad2(cg->builder, rt, acc_slot, "red_res");
}

LLVMValueRef emit_sat_op(MirCodegen *cg, const char *op, const MirType *dmt,
                                LLVMValueRef l, LLVMValueRef r) {
    LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
    int sgn = is_signed_mir_type(dmt);
    unsigned bw = LLVMGetIntTypeWidth(dt);
    const char *kind = (op[0] == 'q') ? op + 1 : op + 4; /* "add"/"sub"/"mul" */
    if (!strcmp(kind, "add") || !strcmp(kind, "sub")) {
        char iname[32];
        snprintf(iname, sizeof(iname), "llvm.%c%s.sat", sgn ? 's' : 'u', kind);
        LLVMValueRef fn = LLVMGetIntrinsicDeclaration(cg->mod, LLVMLookupIntrinsicID(iname, strlen(iname)), &dt, 1);
        return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(fn), fn, (LLVMValueRef[]){ l, r }, 2, "sat");
    }
    /* Saturating mul via overflow intrinsic + clamp! */
    const char *ovnm = sgn ? "llvm.smul.with.overflow" : "llvm.umul.with.overflow";
    LLVMValueRef ovfn = LLVMGetIntrinsicDeclaration(cg->mod, LLVMLookupIntrinsicID(ovnm, strlen(ovnm)), &dt, 1);
    LLVMValueRef pair = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ovfn), ovfn, (LLVMValueRef[]){ l, r }, 2, "smov");
    LLVMValueRef raw = LLVMBuildExtractValue(cg->builder, pair, 0, "smv");
    LLVMValueRef ov = LLVMBuildExtractValue(cg->builder, pair, 1, "smo");
    if (!sgn) return LLVMBuildSelect(cg->builder, ov, LLVMConstAllOnes(dt), raw, "usm");
    LLVMValueRef smax_v, smin_v;
    if (bw == 128) {
        uint64_t smax_w[2] = { UINT64_MAX, (UINT64_C(1) << 63) - 1ULL };
        uint64_t smin_w[2] = { 0ULL, UINT64_C(1) << 63 };
        smax_v = LLVMConstIntOfArbitraryPrecision(dt, 2, smax_w);
        smin_v = LLVMConstIntOfArbitraryPrecision(dt, 2, smin_w);
    } else {
        uint64_t smax_u = (bw >= 64) ? ((1ULL << 63) - 1ULL) : ((1ULL << (bw - 1)) - 1ULL);
        uint64_t smin_u = (bw >= 64) ? (1ULL << 63) : (1ULL << (bw - 1));
        smax_v = LLVMConstInt(dt, smax_u, 0);
        smin_v = LLVMConstInt(dt, smin_u, 0);
    }
    LLVMValueRef diff_sgn = LLVMBuildICmp(cg->builder, LLVMIntSLT, LLVMBuildXor(cg->builder, l, r, "sx"), LLVMConstNull(dt), "neg");
    LLVMValueRef clamped = LLVMBuildSelect(cg->builder, diff_sgn, smin_v, smax_v, "scl");
    return LLVMBuildSelect(cg->builder, ov, clamped, raw, "ssm");
}

LLVMTypeRef function_llvm_type(MirCodegen *cg, const MirFunc *fn) {
    int use_sret = wky_cg_return_via_sret(cg, fn);
    unsigned p_off = use_sret ? 1u : 0u;
    LLVMTypeRef ret = use_sret ? LLVMVoidTypeInContext(cg->ctx) : wky_cg_lower_type(cg, fn->ret_type);
    uint32_t total = fn->param_count + p_off;
    LLVMTypeRef *params = total ? calloc(total, sizeof(*params)) : NULL;
    if (use_sret) params[0] = cg->ptr_ty;
    for (uint32_t i = 0; i < fn->param_count; ++i) {
        params[i + p_off] = wky_cg_pass_by_ptr(cg, fn->params[i].type, fn->params[i].mode)
                                ? cg->ptr_ty
                                : wky_cg_lower_type(cg, fn->params[i].type);
    }
    LLVMTypeRef ft = LLVMFunctionType(ret, params, total, fn->is_variadic ? 1 : 0);
    free(params);
    return ft;
}

void attach_param_attrs(MirCodegen *cg, LLVMValueRef ll_fn, const MirFunc *fn, int is_proven_body) {
    unsigned nw = LLVMGetEnumAttributeKindForName("nounwind", 8);
    LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, nw, 0));
    if (!fn->is_extern && !fn->assurance.is_secret && !fn->is_c_abi &&
        !fn->is_inline && !fn->is_cold &&
        strcmp(fn->name, "main") != 0 && strcmp(fn->name, "__wky_globals_init") != 0 &&
        cg->opts && cg->opts->opt_level >= 2 && fn->block_count > 0) {
        uint32_t icnt = 0;
        int self_rec = 0;
        for (uint32_t bi = 0; bi < fn->block_count && icnt <= 96 && !self_rec; ++bi) {
            const MirBlock *blk = &fn->blocks[bi];
            icnt += blk->inst_count;
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                if (blk->insts[ii].op == MIR_OP_CALL && blk->insts[ii].callee_name &&
                    !strcmp(blk->insts[ii].callee_name, fn->name)) {
                    self_rec = 1;
                    break;
                }
            }
        }
        if (!self_rec && icnt <= 96) {
            unsigned ih = LLVMGetEnumAttributeKindForName("inlinehint", 10);
            if (ih)
                LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex,
                                        LLVMCreateEnumAttribute(cg->ctx, ih, 0));
        }
    }
    if (!fn->is_extern && strcmp(fn->name, "__wky_globals_init") != 0)
        LLVMAddTargetDependentFunctionAttr(ll_fn, "wky.source", "true");
    if (fn->assurance.is_secret)
        LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex,
                                LLVMCreateStringAttribute(cg->ctx, "wky-secret", 10, "true", 4));
    if (fn->assurance.is_draft || cg->mir->draft_mode)
        LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex,
                                LLVMCreateStringAttribute(cg->ctx, "wky-draft", 9, "true", 4));
    if (cg->mir->sanitize_thread) {
        unsigned tsan_k = LLVMGetEnumAttributeKindForName("sanitize_thread", 15);
        if (tsan_k)
            LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, tsan_k, 0));
    }
    unsigned noalias_k = LLVMGetEnumAttributeKindForName("noalias", 7);
    unsigned readonly_k = LLVMGetEnumAttributeKindForName("readonly", 8);
    unsigned noundef_k = LLVMGetEnumAttributeKindForName("noundef", 7);
    unsigned signext_k = LLVMGetEnumAttributeKindForName("signext", 7);
    unsigned zeroext_k = LLVMGetEnumAttributeKindForName("zeroext", 7);
    int use_sret = wky_cg_return_via_sret(cg, fn);
    unsigned p_off = use_sret ? 1u : 0u;
    if (use_sret) {
        unsigned sret_k = LLVMGetEnumAttributeKindForName("sret", 4);
        LLVMTypeRef ret_ll = wky_cg_lower_type(cg, fn->ret_type);
        LLVMAddAttributeAtIndex(ll_fn, 1, LLVMCreateTypeAttribute(cg->ctx, sret_k, ret_ll));
        LLVMAddAttributeAtIndex(ll_fn, 1, LLVMCreateEnumAttribute(cg->ctx, noalias_k, 0));
    } else if (fn->ret_type) {
        if (signext_k && (fn->ret_type->kind == MIR_TY_I8 || fn->ret_type->kind == MIR_TY_I16))
            LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeReturnIndex, LLVMCreateEnumAttribute(cg->ctx, signext_k, 0));
        else if (zeroext_k && (fn->ret_type->kind == MIR_TY_U8 || fn->ret_type->kind == MIR_TY_U16 ||
                               fn->ret_type->kind == MIR_TY_BOOL))
            LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeReturnIndex, LLVMCreateEnumAttribute(cg->ctx, zeroext_k, 0));
    }
    int is_sync_fn = (fn->assurance.effect_mask & WKY_EFF_SYNC) != 0;
    for (uint32_t i = 0; i < fn->param_count; ++i) {
        unsigned idx = i + 1u + p_off;
        const MirParam *p = &fn->params[i];
        int is_ptr = wky_cg_pass_by_ptr(cg, p->type, p->mode) || is_ptr_like_param(p->type, p->mode);
        if (!is_ptr) {
            LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, noundef_k, 0));
            if (p->type && signext_k && (p->type->kind == MIR_TY_I8 || p->type->kind == MIR_TY_I16))
                LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, signext_k, 0));
            else if (p->type && zeroext_k && (p->type->kind == MIR_TY_U8 || p->type->kind == MIR_TY_U16 ||
                                              p->type->kind == MIR_TY_BOOL))
                LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, zeroext_k, 0));
            continue;
        }
        LLVMTypeRef pt = LLVMTypeOf(LLVMGetParam(ll_fn, i + p_off));
        if (LLVMGetTypeKind(pt) != LLVMPointerTypeKind) continue;
        unsigned nonnull_k = LLVMGetEnumAttributeKindForName("nonnull", 7);
        if (nonnull_k && p->type && p->type->kind != MIR_TY_RAW_PTR && !fn->is_c_abi)
            LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, nonnull_k, 0));
        if ((p->mode == MIR_MODE_MUT || p->mode == MIR_MODE_TAKE || p->mode == MIR_MODE_OUT) && !is_sync_fn && !fn->is_c_abi) {
            LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, noalias_k, 0));
        } else if ((p->mode == MIR_MODE_READ ||
                    (p->mode == MIR_MODE_COPY && p->type &&
                     (p->type->kind == MIR_TY_ARRAY || p->type->kind == MIR_TY_STRUCT))) &&
                   !mir_type_contains_atomic(cg->mir, p->type)) {
            LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, readonly_k, 0));
        }
    }
    if (is_proven_body && !fn->is_extern && !fn->assurance.is_secret && !fn->is_c_abi &&
        !fn->assurance.is_draft && !cg->mir->draft_mode &&
        cg->mir->contracts_verified &&
        !fn->assurance.has_unsafe && !fn->assurance.has_inline_asm &&
        !fn->assurance.has_unverified_ffi && fn->block_count > 0) {
        if (fn->evidence.total == WKY_PROP_VERIFIED &&
            fn->evidence.no_abort == WKY_PROP_VERIFIED) {
            unsigned wr_k = LLVMGetEnumAttributeKindForName("willreturn", 10);
            if (wr_k)
                LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex,
                                        LLVMCreateEnumAttribute(cg->ctx, wr_k, 0));
        }
        int has_mut_or_global = 0;
        int has_ptr_read = 0;
        int has_impure_op = 0;
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            const MirParam *p = &fn->params[pi];
            if (p->mode == MIR_MODE_MUT || p->mode == MIR_MODE_OUT || p->mode == MIR_MODE_TAKE)
                has_mut_or_global = 1;
            if (mir_type_contains_atomic(cg->mir, p->type))
                has_mut_or_global = 1;
            if (wky_cg_pass_by_ptr(cg, p->type, p->mode) || is_ptr_like_param(p->type, p->mode) ||
                (p->type && (p->type->kind == MIR_TY_VIEW_SLICE || p->type->kind == MIR_TY_STRIDE ||
                             p->type->kind == MIR_TY_VIEW_REF || p->type->kind == MIR_TY_VEC ||
                             p->type->kind == MIR_TY_RAW_PTR)))
                has_ptr_read = 1;
        }
        for (uint32_t li = 0; li < fn->local_count; ++li)
            if (fn->locals[li].is_global) has_mut_or_global = 1;
        for (uint32_t bi = 0; bi < fn->block_count && !has_impure_op; ++bi) {
            const MirBlock *mb = &fn->blocks[bi];
            for (uint32_t ii = 0; ii < mb->inst_count; ++ii) {
                MirOpcode op = mb->insts[ii].op;
                if (op == MIR_OP_ALLOC || op == MIR_OP_FREE || op == MIR_OP_GLOBAL_STORE ||
                    op == MIR_OP_CALL_INDIRECT || op == MIR_OP_BOX_LAMBDA_CALL ||
                    op == MIR_OP_SEND || op == MIR_OP_LOCK_ACQUIRE || op == MIR_OP_LOCK_RELEASE ||
                    op == MIR_OP_ATOMIC_LOAD || op == MIR_OP_ATOMIC_STORE ||
                    op == MIR_OP_ATOMIC_CAS || op == MIR_OP_ATOMIC_RMW ||
                    op == MIR_OP_ATOMIC_FENCE || op == MIR_OP_ATOMIC_WAIT ||
                    op == MIR_OP_ATOMIC_NOTIFY || op == MIR_OP_TASK_SCOPE_BEGIN ||
                    op == MIR_OP_TASK_SPAWN || op == MIR_OP_TASK_SCOPE_JOIN ||
                    op == MIR_OP_VEC_NEW || op == MIR_OP_VEC_PUSH || op == MIR_OP_VEC_RESERVE ||
                    op == MIR_OP_VEC_EDIT || op == MIR_OP_INTRINSIC) {
                    has_impure_op = 1;
                    break;
                }
                if (op == MIR_OP_CALL) {
                    const MirFunc *ce = mb->insts[ii].callee_name
                        ? mir_find_func(cg->mir, mb->insts[ii].callee_name) : NULL;
                    if (!ce || ce->is_extern || !ce->assurance.is_pure ||
                        !ce->assurance.has_explicit_effects ||
                        ce->assurance.effect_mask != 0u) {
                        has_impure_op = 1;
                        break;
                    }
                }
            }
        }
        if (fn->assurance.is_pure && fn->assurance.has_explicit_effects &&
            fn->assurance.effect_mask == 0u &&
            fn->evidence.no_abort == WKY_PROP_VERIFIED &&
            !has_mut_or_global && !has_impure_op && !use_sret) {
            unsigned mem_k = LLVMGetEnumAttributeKindForName("memory", 6);
            if (mem_k) {
                /* LLVM 21 MemoryEffects encoding: None = 0, ArgMem:Read = (1 << 2) = 4.
                 * Check no pointer-like read params before emitting memory(none). */
                uint64_t me_bits = has_ptr_read ? 4u : 0u;
                LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex,
                                        LLVMCreateEnumAttribute(cg->ctx, mem_k, me_bits));
            }
            if (!has_ptr_read && fn->evidence.total == WKY_PROP_VERIFIED &&
                fn->evidence.no_abort == WKY_PROP_VERIFIED) {
                unsigned spec_k = LLVMGetEnumAttributeKindForName("speculatable", 12);
                if (spec_k)
                    LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex,
                                            LLVMCreateEnumAttribute(cg->ctx, spec_k, 0));
            }
        }
    }
    int skip_lambda_inline_o0 = (cg->opts && cg->opts->opt_level == 0 &&
                                 fn->name && !strncmp(fn->name, "$$lambda_", 9));
    if (!fn->is_extern && fn->is_inline && !skip_lambda_inline_o0 &&
        !fn->assurance.is_secret && !fn->is_cold) {
        unsigned ai = LLVMGetEnumAttributeKindForName("alwaysinline", 12);
        if (ai)
            LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex,
                                    LLVMCreateEnumAttribute(cg->ctx, ai, 0));
    }
    if (fn->is_cold) {
        unsigned ck = LLVMGetEnumAttributeKindForName("cold", 4);
        if (ck)
            LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex,
                                    LLVMCreateEnumAttribute(cg->ctx, ck, 0));
        if (!fn->is_extern && !fn->is_inline && !fn->assurance.is_secret) {
            unsigned ni = LLVMGetEnumAttributeKindForName("noinline", 8);
            if (ni)
                LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex,
                                        LLVMCreateEnumAttribute(cg->ctx, ni, 0));
        }
    }
    if (fn->assurance.is_secret) {
        unsigned ni = LLVMGetEnumAttributeKindForName("noinline", 8);
        LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, ni, 0));
        LLVMAddTargetDependentFunctionAttr(ll_fn, "no-stack-coloring", "true");
        LLVMAddTargetDependentFunctionAttr(ll_fn, "disable-tail-calls", "true");
        const char *triple = LLVMGetTarget(cg->mod);
        if (triple && (!strncmp(triple, "arm64", 5) || !strncmp(triple, "aarch64", 7)))
            LLVMAddTargetDependentFunctionAttr(ll_fn, "target-features", "+dit");
        else if (triple && (!strncmp(triple, "x86_64", 6) || !strncmp(triple, "amd64", 5)))
            LLVMAddTargetDependentFunctionAttr(ll_fn, "target-features",
                                               "-avx512f,-avx512bw,-avx512cd,-avx512dq,-avx512vl");
    } else {
        const char *feat = (fn->target_feature && fn->target_feature[0])
                               ? fn->target_feature : cg->mir->target_simd_feature;
        const char *ll_feat = wky_llvm_features_for_simd(LLVMGetTarget(cg->mod), feat);
        if (ll_feat && ll_feat[0])
            LLVMAddTargetDependentFunctionAttr(ll_fn, "target-features", ll_feat);
    }
}

int is_arm64_triple(const char *triple) {
    return triple && (!strncmp(triple, "arm64", 5) || !strncmp(triple, "aarch64", 7));
}

int is_x86_64_triple(const char *triple) {
    return triple && (!strncmp(triple, "x86_64", 6) || !strncmp(triple, "amd64", 5));
}

void emit_secret_entry_barrier_with_params(MirCodegen *cg, LLVMValueRef ll_fn,
                                                  const MirFunc *fn, LLVMValueRef *param_vals) {
    int use_sret = wky_cg_return_via_sret(cg, fn);
    unsigned p_off = use_sret ? 1u : 0u;
    const char *triple = LLVMGetTarget(cg->mod);
    const char *asm_s = NULL;
    if (is_arm64_triple(triple)) asm_s = "msr DIT, #1\nisb";
    else if (is_x86_64_triple(triple)) asm_s = "lfence";
    else {
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) param_vals[pi] = LLVMGetParam(ll_fn, pi + p_off);
        return;
    }

    uint32_t idx_map[8];
    LLVMTypeRef arg_tys[8];
    LLVMValueRef arg_vals[8];
    uint32_t k = 0;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) param_vals[pi] = LLVMGetParam(ll_fn, pi + p_off);
    if (use_sret) {
        LLVMTypeRef void_fn = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
        const char *cons = "~{memory}";
        LLVMValueRef ia = LLVMGetInlineAsm(void_fn, (char *)asm_s, strlen(asm_s),
                                           (char *)cons, strlen(cons), 1, 0, LLVMInlineAsmDialectATT, 0);
        LLVMBuildCall2(cg->builder, void_fn, ia, NULL, 0, "");
        return;
    }
    for (uint32_t pi = 0; pi < fn->param_count && k < 8; ++pi) {
        LLVMValueRef pv = param_vals[pi];
        LLVMTypeRef pt = LLVMTypeOf(pv);
        LLVMTypeKind tk = LLVMGetTypeKind(pt);
        if (tk != LLVMIntegerTypeKind && tk != LLVMPointerTypeKind) continue;
        if (tk == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(pt) < 32) continue;
        idx_map[k] = pi;
        arg_tys[k] = pt;
        arg_vals[k] = pv;
        k++;
    }
    int is_arm64 = is_arm64_triple(triple);
    static const char *const x86_regs64[6] = { "rdi", "rsi", "rdx", "rcx", "r8", "r9" };
    static const char *const x86_regs32[6] = { "edi", "esi", "edx", "ecx", "r8d", "r9d" };
    uint32_t max_abi = is_arm64 ? 8u : 6u;
    if (k > max_abi) k = max_abi;
    uint32_t pin_k = 0;
    for (uint32_t i = 0; i < k; ++i) {
        if (idx_map[i] != i) break;
        pin_k++;
    }
    k = pin_k;
    if (k == 0) {
        LLVMTypeRef void_fn = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
        const char *cons = "~{memory}";
        LLVMValueRef ia = LLVMGetInlineAsm(void_fn, (char *)asm_s, strlen(asm_s),
                                           (char *)cons, strlen(cons), 1, 0, LLVMInlineAsmDialectATT, 0);
        LLVMBuildCall2(cg->builder, void_fn, ia, NULL, 0, "");
        return;
    }
    char cons[384];
    size_t pos = 0;
    for (uint32_t i = 0; i < k; ++i) {
        int is32 = (LLVMGetTypeKind(arg_tys[i]) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(arg_tys[i]) == 32);
        if (is_arm64) pos += (size_t)snprintf(cons + pos, sizeof(cons) - pos, "%s={%c%u}", i ? "," : "", is32 ? 'w' : 'x', i);
        else pos += (size_t)snprintf(cons + pos, sizeof(cons) - pos, "%s={%s}", i ? "," : "", is32 ? x86_regs32[i] : x86_regs64[i]);
    }
    for (uint32_t i = 0; i < k; ++i) pos += (size_t)snprintf(cons + pos, sizeof(cons) - pos, ",%u", i);
    snprintf(cons + pos, sizeof(cons) - pos, ",~{memory}");

    LLVMTypeRef ret_ty = (k == 1) ? arg_tys[0] : LLVMStructTypeInContext(cg->ctx, arg_tys, k, 0);
    LLVMTypeRef ft = LLVMFunctionType(ret_ty, arg_tys, k, 0);
    LLVMValueRef ia = LLVMGetInlineAsm(ft, (char *)asm_s, strlen(asm_s), cons, strlen(cons), 1, 0, LLVMInlineAsmDialectATT, 0);
    LLVMValueRef res = LLVMBuildCall2(cg->builder, ft, ia, arg_vals, k, "sec_dit");
    if (k == 1) param_vals[idx_map[0]] = res;
    else for (uint32_t i = 0; i < k; ++i) param_vals[idx_map[i]] = LLVMBuildExtractValue(cg->builder, res, i, "sec_p");
}

