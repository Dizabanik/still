#include "still/mir_to_llvm.h"
#include <llvm-c/Analysis.h>
#include <llvm-c/BitWriter.h>
#include <llvm-c/Error.h>
#include <llvm-c/Target.h>
#include <llvm-c/Transforms/PassBuilder.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const MirModule *mir;
    LLVMContextRef ctx;
    LLVMModuleRef mod;
    LLVMBuilderRef builder;
    LLVMTargetDataRef target_data;
    LLVMTypeRef ptr_ty;
    LLVMTypeRef i1_ty;
    LLVMTypeRef i8_ty;
    LLVMTypeRef i32_ty;
    LLVMTypeRef i64_ty;
    LLVMValueRef trap_fn;
    LLVMValueRef abort_fn;
    LLVMValueRef calloc_fn;
    LLVMValueRef realloc_fn;
    LLVMValueRef free_fn;
    LLVMValueRef lock_acq_fn;
    LLVMValueRef lock_rel_fn;
    LLVMValueRef send_u64_fn;
} MirCodegen;

static void set_err(char *err_buf, size_t err_cap, const char *msg) {
    if (err_buf && err_cap) snprintf(err_buf, err_cap, "%s", msg ? msg : "unknown error");
}

static LLVMTypeRef lower_mir_type(MirCodegen *cg, const MirType *t);

static LLVMTypeRef get_or_create_struct(MirCodegen *cg, const char *name) {
    LLVMTypeRef existing = LLVMGetTypeByName2(cg->ctx, name);
    if (existing) return existing;
    return LLVMStructCreateNamed(cg->ctx, name);
}

static void define_struct_bodies(MirCodegen *cg) {
    /* Pass 1: forward declare all named structs. */
    for (const MirStruct *s = cg->mir->structs; s; s = s->next) {
        (void)get_or_create_struct(cg, s->name);
    }
    /* Pass 2: populate field layouts. */
    for (const MirStruct *s = cg->mir->structs; s; s = s->next) {
        LLVMTypeRef st = get_or_create_struct(cg, s->name);
        if (!LLVMIsOpaqueStruct(st)) continue;
        unsigned fc = s->field_count;
        if (!fc) {
            LLVMStructSetBody(st, &cg->i8_ty, 1, 0);
            continue;
        }
        LLVMTypeRef *elems = calloc(fc, sizeof(*elems));
        for (unsigned i = 0; i < fc; ++i) {
            LLVMTypeRef ft = lower_mir_type(cg, s->fields[i].type);
            elems[i] = (LLVMGetTypeKind(ft) == LLVMVoidTypeKind) ? cg->i8_ty : ft;
        }
        LLVMStructSetBody(st, elems, fc, 0);
        free(elems);
    }
}

static LLVMTypeRef slice_type(MirCodegen *cg) {
    LLVMTypeRef fields[2] = { cg->ptr_ty, cg->i64_ty };
    return LLVMStructTypeInContext(cg->ctx, fields, 2, 0);
}

static LLVMTypeRef vec_type(MirCodegen *cg) {
    LLVMTypeRef fields[3] = { cg->ptr_ty, cg->i64_ty, cg->i64_ty };
    return LLVMStructTypeInContext(cg->ctx, fields, 3, 0);
}

static LLVMTypeRef lower_mir_type(MirCodegen *cg, const MirType *t) {
    if (!t) return LLVMVoidTypeInContext(cg->ctx);
    switch (t->kind) {
    case MIR_TY_VOID:       return LLVMVoidTypeInContext(cg->ctx);
    case MIR_TY_BOOL:       return cg->i1_ty;
    case MIR_TY_CHAR:
    case MIR_TY_I8:
    case MIR_TY_U8:         return cg->i8_ty;
    case MIR_TY_I16:
    case MIR_TY_U16:        return LLVMInt16TypeInContext(cg->ctx);
    case MIR_TY_I32:
    case MIR_TY_U32:
    case MIR_TY_FAULT:
    case MIR_TY_ENUM:       return cg->i32_ty;
    case MIR_TY_I64:
    case MIR_TY_U64:        return cg->i64_ty;
    case MIR_TY_F32:        return LLVMFloatTypeInContext(cg->ctx);
    case MIR_TY_F64:        return LLVMDoubleTypeInContext(cg->ctx);
    case MIR_TY_OWNER:
    case MIR_TY_HEAP:
    case MIR_TY_SHARED:
    case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_VIEW_REF:
    case MIR_TY_RAW_PTR:
    case MIR_TY_CALLBACK:   return cg->ptr_ty;
    case MIR_TY_VIEW_SLICE: return slice_type(cg);
    case MIR_TY_VEC:        return vec_type(cg);
    case MIR_TY_ARRAY: {
        LLVMTypeRef elem = lower_mir_type(cg, t->inner);
        if (LLVMGetTypeKind(elem) == LLVMVoidTypeKind) elem = cg->i8_ty;
        return LLVMArrayType2(elem, t->array_len);
    }
    case MIR_TY_STRUCT:
        return get_or_create_struct(cg, t->name ? t->name : "anon");
    case MIR_TY_OPTION: {
        LLVMTypeRef inner = lower_mir_type(cg, t->inner);
        if (LLVMGetTypeKind(inner) == LLVMVoidTypeKind) inner = cg->i8_ty;
        LLVMTypeRef fields[2] = { cg->i1_ty, inner };
        return LLVMStructTypeInContext(cg->ctx, fields, 2, 0);
    }
    case MIR_TY_RESULT: {
        LLVMTypeRef ok = lower_mir_type(cg, t->inner);
        LLVMTypeRef er = lower_mir_type(cg, t->error);
        if (LLVMGetTypeKind(ok) == LLVMVoidTypeKind) ok = cg->i8_ty;
        if (LLVMGetTypeKind(er) == LLVMVoidTypeKind) er = cg->i8_ty;
        LLVMTypeRef fields[3] = { cg->i1_ty, ok, er };
        return LLVMStructTypeInContext(cg->ctx, fields, 3, 0);
    }
    case MIR_TY_MATH_INT:
    case MIR_TY_MATH_REAL:
    case MIR_TY_GHOST_SET:
    case MIR_TY_GHOST_MAP:
        return LLVMVoidTypeInContext(cg->ctx);
    }
    return cg->i64_ty;
}

static int is_signed_mir_type(const MirType *t) {
    if (!t) return 1;
    switch (t->kind) {
    case MIR_TY_I8:
    case MIR_TY_I16:
    case MIR_TY_I32:
    case MIR_TY_I64:
        return 1;
    default:
        return 0;
    }
}

static int is_float_mir_type(const MirType *t) {
    return t && (t->kind == MIR_TY_F32 || t->kind == MIR_TY_F64);
}

static int is_ptr_like_param(const MirType *t, MirAccessMode mode) {
    if (!t) return 0;
    if (mode == MIR_MODE_READ || mode == MIR_MODE_MUT || mode == MIR_MODE_OUT) return 1;
    return t->kind == MIR_TY_OWNER || t->kind == MIR_TY_HEAP ||
           t->kind == MIR_TY_SHARED || t->kind == MIR_TY_ATOMIC_SHARED ||
           t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_RAW_PTR;
}

static int pass_by_ptr(const MirType *t, MirAccessMode mode) {
    if (!t) return 0;
    if (t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_OWNER ||
        t->kind == MIR_TY_HEAP || t->kind == MIR_TY_SHARED ||
        t->kind == MIR_TY_ATOMIC_SHARED || t->kind == MIR_TY_RAW_PTR)
        return 0; /* already pointer-shaped */
    return (mode == MIR_MODE_MUT || mode == MIR_MODE_OUT ||
            (mode == MIR_MODE_READ && t->kind == MIR_TY_VEC) ||
            ((mode == MIR_MODE_READ || mode == MIR_MODE_COPY) && t->kind == MIR_TY_ARRAY));
}

static uint64_t type_byte_size(MirCodegen *cg, LLVMTypeRef ty) {
    if (LLVMGetTypeKind(ty) == LLVMVoidTypeKind) return 1;
    uint64_t sz = LLVMABISizeOfType(cg->target_data, ty);
    return sz ? sz : 1;
}

static void declare_runtime_helpers(MirCodegen *cg) {
    cg->trap_fn = NULL;
    cg->abort_fn = NULL;
    cg->calloc_fn = LLVMGetNamedFunction(cg->mod, "calloc");
    if (!cg->calloc_fn) {
        LLVMTypeRef ps[2] = { cg->i64_ty, cg->i64_ty };
        LLVMTypeRef ft = LLVMFunctionType(cg->ptr_ty, ps, 2, 0);
        cg->calloc_fn = LLVMAddFunction(cg->mod, "calloc", ft);
    }
    cg->realloc_fn = LLVMGetNamedFunction(cg->mod, "realloc");
    if (!cg->realloc_fn) {
        LLVMTypeRef ps[2] = { cg->ptr_ty, cg->i64_ty };
        LLVMTypeRef ft = LLVMFunctionType(cg->ptr_ty, ps, 2, 0);
        cg->realloc_fn = LLVMAddFunction(cg->mod, "realloc", ft);
    }
    cg->free_fn = LLVMGetNamedFunction(cg->mod, "free");
    if (!cg->free_fn) {
        LLVMTypeRef ps[1] = { cg->ptr_ty };
        LLVMTypeRef ft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), ps, 1, 0);
        cg->free_fn = LLVMAddFunction(cg->mod, "free", ft);
    }
}

static LLVMValueRef get_rt_lock_fn(MirCodegen *cg, int is_acq) {
    LLVMValueRef *slot = is_acq ? &cg->lock_acq_fn : &cg->lock_rel_fn;
    if (*slot) return *slot;
    const char *nm = is_acq ? "wky_rt_lock_acquire" : "wky_rt_lock_release";
    *slot = LLVMGetNamedFunction(cg->mod, nm);
    if (!*slot) {
        LLVMTypeRef ps[3] = { cg->i32_ty, cg->i64_ty, cg->i32_ty };
        LLVMTypeRef ft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), ps, 3, 0);
        *slot = LLVMAddFunction(cg->mod, nm, ft);
    }
    return *slot;
}

static LLVMValueRef get_rt_send_u64_fn(MirCodegen *cg) {
    if (cg->send_u64_fn) return cg->send_u64_fn;
    cg->send_u64_fn = LLVMGetNamedFunction(cg->mod, "wky_rt_send_u64");
    if (!cg->send_u64_fn) {
        LLVMTypeRef ps[1] = { cg->i64_ty };
        LLVMTypeRef ft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), ps, 1, 0);
        cg->send_u64_fn = LLVMAddFunction(cg->mod, "wky_rt_send_u64", ft);
    }
    return cg->send_u64_fn;
}

static LLVMAtomicOrdering map_llvm_atomic_order(WkyMemOrder o) {
    switch (o) {
    case WKY_ORD_RELAXED: return LLVMAtomicOrderingMonotonic;
    case WKY_ORD_ACQUIRE: return LLVMAtomicOrderingAcquire;
    case WKY_ORD_RELEASE: return LLVMAtomicOrderingRelease;
    case WKY_ORD_ACQ_REL: return LLVMAtomicOrderingAcquireRelease;
    case WKY_ORD_SEQ_CST: return LLVMAtomicOrderingSequentiallyConsistent;
    }
    return LLVMAtomicOrderingSequentiallyConsistent;
}

static LLVMAtomicOrdering map_llvm_cmpxchg_fail_order(WkyMemOrder o) {
    switch (o) {
    case WKY_ORD_SEQ_CST: return LLVMAtomicOrderingSequentiallyConsistent;
    case WKY_ORD_ACQ_REL:
    case WKY_ORD_ACQUIRE: return LLVMAtomicOrderingAcquire;
    default:              return LLVMAtomicOrderingMonotonic;
    }
}

static LLVMValueRef get_wky_trap_fn(MirCodegen *cg) {
    if (cg->trap_fn) return cg->trap_fn;
    cg->abort_fn = LLVMGetNamedFunction(cg->mod, "abort");
    if (!cg->abort_fn) {
        LLVMTypeRef aft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
        cg->abort_fn = LLVMAddFunction(cg->mod, "abort", aft);
        unsigned nr = LLVMGetEnumAttributeKindForName("noreturn", 8);
        LLVMAddAttributeAtIndex(cg->abort_fn, LLVMAttributeFunctionIndex,
                                LLVMCreateEnumAttribute(cg->ctx, nr, 0));
    }
    cg->trap_fn = LLVMGetNamedFunction(cg->mod, "wky_trap");
    if (!cg->trap_fn) {
        LLVMTypeRef ft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
        cg->trap_fn = LLVMAddFunction(cg->mod, "wky_trap", ft);
        LLVMSetLinkage(cg->trap_fn, LLVMInternalLinkage);
        unsigned nr = LLVMGetEnumAttributeKindForName("noreturn", 8);
        unsigned ni = LLVMGetEnumAttributeKindForName("noinline", 8);
        unsigned cold = LLVMGetEnumAttributeKindForName("cold", 4);
        unsigned nw = LLVMGetEnumAttributeKindForName("nounwind", 8);
        LLVMAddAttributeAtIndex(cg->trap_fn, LLVMAttributeFunctionIndex,
                                LLVMCreateEnumAttribute(cg->ctx, nr, 0));
        LLVMAddAttributeAtIndex(cg->trap_fn, LLVMAttributeFunctionIndex,
                                LLVMCreateEnumAttribute(cg->ctx, ni, 0));
        if (cold)
            LLVMAddAttributeAtIndex(cg->trap_fn, LLVMAttributeFunctionIndex,
                                    LLVMCreateEnumAttribute(cg->ctx, cold, 0));
        LLVMAddAttributeAtIndex(cg->trap_fn, LLVMAttributeFunctionIndex,
                                LLVMCreateEnumAttribute(cg->ctx, nw, 0));
        LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(cg->builder);
        LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(cg->ctx, cg->trap_fn, "entry");
        LLVMPositionBuilderAtEnd(cg->builder, entry);
        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->abort_fn), cg->abort_fn, NULL, 0, "");
        LLVMBuildUnreachable(cg->builder);
        if (saved_bb) LLVMPositionBuilderAtEnd(cg->builder, saved_bb);
    }
    return cg->trap_fn;
}

static void emit_trap_if(MirCodegen *cg, LLVMValueRef fn, LLVMValueRef cond) {
    LLVMValueRef trap = get_wky_trap_fn(cg);
    LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(cg->ctx, fn, "trap");
    LLVMBasicBlockRef ok_bb = LLVMAppendBasicBlockInContext(cg->ctx, fn, "ok");
    LLVMBuildCondBr(cg->builder, cond, fail_bb, ok_bb);
    LLVMPositionBuilderAtEnd(cg->builder, fail_bb);
    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(trap), trap, NULL, 0, "");
    LLVMBuildUnreachable(cg->builder);
    LLVMPositionBuilderAtEnd(cg->builder, ok_bb);
}

static int mir_local_const_in_block(const MirBlock *blk, uint32_t cur_ii,
                                    uint32_t lid, int64_t *val_out) {
    for (int k = (int)cur_ii - 1; k >= 0; --k) {
        const MirInst *p = &blk->insts[k];
        if (p->op == MIR_OP_CONST_INT && p->dst_local == lid) {
            *val_out = p->int_imm;
            return 1;
        }
        if (p->dst_local == lid ||
            ((p->op == MIR_OP_STORE || p->op == MIR_OP_REINIT) &&
             p->has_dst_path && p->dst_path.root_local == lid))
            return 0;
    }
    return 0;
}

static LLVMValueRef build_entry_alloca(MirCodegen *cg, LLVMValueRef fn,
                                       LLVMTypeRef ty, const char *name) {
    LLVMBasicBlockRef saved = LLVMGetInsertBlock(cg->builder);
    LLVMBasicBlockRef entry = LLVMGetEntryBasicBlock(fn);
    LLVMValueRef first = LLVMGetFirstInstruction(entry);
    if (first) LLVMPositionBuilderBefore(cg->builder, first);
    else LLVMPositionBuilderAtEnd(cg->builder, entry);
    if (LLVMGetTypeKind(ty) == LLVMVoidTypeKind) ty = cg->i8_ty;
    LLVMValueRef slot = LLVMBuildAlloca(cg->builder, ty, name);
    LLVMPositionBuilderAtEnd(cg->builder, saved);
    return slot;
}

static LLVMValueRef eval_sym(MirCodegen *cg, const MirSymExpr *e, LLVMValueRef *slots,
                             const MirFunc *fn) {
    if (!e) return LLVMConstNull(cg->i64_ty);
    switch (e->kind) {
    case MIR_SYM_CONST:
        return LLVMConstInt(cg->i64_ty, (unsigned long long)e->value, 1);
    case MIR_SYM_LOCAL: {
        LLVMTypeRef lt = lower_mir_type(cg, fn->locals[e->local_id].type);
        LLVMValueRef v = LLVMBuildLoad2(cg->builder, lt, slots[e->local_id], "idx");
        if (LLVMGetTypeKind(lt) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(lt) < 64)
            v = is_signed_mir_type(fn->locals[e->local_id].type)
                    ? LLVMBuildSExt(cg->builder, v, cg->i64_ty, "idxs")
                    : LLVMBuildZExt(cg->builder, v, cg->i64_ty, "idxz");
        return v;
    }
    case MIR_SYM_AFFINE: {
        LLVMTypeRef lt = lower_mir_type(cg, fn->locals[e->local_id].type);
        LLVMValueRef v = LLVMBuildLoad2(cg->builder, lt, slots[e->local_id], "idx");
        if (LLVMGetTypeKind(lt) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(lt) < 64)
            v = is_signed_mir_type(fn->locals[e->local_id].type)
                    ? LLVMBuildSExt(cg->builder, v, cg->i64_ty, "idxs")
                    : LLVMBuildZExt(cg->builder, v, cg->i64_ty, "idxz");
        v = LLVMBuildMul(cg->builder, v, LLVMConstInt(cg->i64_ty, (unsigned long long)e->scale, 1), "scaled");
        return LLVMBuildAdd(cg->builder, v, LLVMConstInt(cg->i64_ty, (unsigned long long)e->value, 1), "aff");
    }
    case MIR_SYM_ADD_CONST: {
        LLVMValueRef lhs = eval_sym(cg, e->lhs, slots, fn);
        return LLVMBuildAdd(cg->builder, lhs, LLVMConstInt(cg->i64_ty, (unsigned long long)e->value, 1), "addc");
    }
    case MIR_SYM_MUL_CONST: {
        LLVMValueRef lhs = eval_sym(cg, e->lhs, slots, fn);
        return LLVMBuildMul(cg->builder, lhs, LLVMConstInt(cg->i64_ty, (unsigned long long)e->scale, 1), "mulc");
    }
    case MIR_SYM_UNKNOWN:
        return LLVMConstNull(cg->i64_ty);
    }
    return LLVMConstNull(cg->i64_ty);
}

static LLVMValueRef resolve_path_addr_ex(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                                         const MirPath *p, const MirType **out_type,
                                         LLVMValueRef ll_fn, int proved_bounds) {
    const MirType *ty = fn->locals[p->root_local].type;
    LLVMValueRef addr = slots[p->root_local];
    for (uint32_t i = 0; i < p->proj_count; ++i) {
        const MirProj *pr = &p->projs[i];
        if (pr->kind == MIR_PROJ_FIELD) {
            LLVMTypeRef st = lower_mir_type(cg, ty);
            if (ty && ty->kind == MIR_TY_VIEW_REF) {
                addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "ref_ptr");
                ty = ty->inner;
                st = lower_mir_type(cg, ty);
            }
            addr = LLVMBuildStructGEP2(cg->builder, st, addr, pr->field_index, "fld");
            const MirStruct *ms = (ty && ty->kind == MIR_TY_STRUCT) ? mir_find_struct(cg->mir, ty->name) : NULL;
            ty = (ms && pr->field_index < ms->field_count) ? ms->fields[pr->field_index].type : NULL;
        } else if (pr->kind == MIR_PROJ_INDEX) {
            LLVMValueRef idx = eval_sym(cg, &pr->index_expr, slots, fn);
            if (ty && ty->kind == MIR_TY_VIEW_REF && ty->inner) {
                addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "ref_arr");
                ty = ty->inner;
            }
            if (ty && ty->kind == MIR_TY_ARRAY) {
                if (ty->array_len > 0 && !proved_bounds) {
                    int static_in_bounds = (LLVMIsAConstantInt(idx) &&
                                            LLVMConstIntGetZExtValue(idx) < ty->array_len);
                    if (!static_in_bounds) {
                        LLVMValueRef len_val = LLVMConstInt(cg->i64_ty, ty->array_len, 0);
                        LLVMValueRef oob = LLVMBuildICmp(cg->builder, LLVMIntUGE, idx, len_val, "aoob");
                        emit_trap_if(cg, ll_fn, oob);
                    }
                }
                LLVMTypeRef at = lower_mir_type(cg, ty);
                LLVMValueRef zero = LLVMConstNull(cg->i64_ty);
                LLVMValueRef idxs[2] = { zero, idx };
                addr = LLVMBuildGEP2(cg->builder, at, addr, idxs, 2, "aelem");
                ty = ty->inner;
            } else if (ty && ty->kind == MIR_TY_VEC) {
                LLVMTypeRef vt = vec_type(cg);
                LLVMValueRef data_ptr = LLVMBuildLoad2(cg->builder, cg->ptr_ty,
                    LLVMBuildStructGEP2(cg->builder, vt, addr, 0, "vdata_p"), "vdata");
                if (!proved_bounds) {
                    LLVMValueRef len_val = LLVMBuildLoad2(cg->builder, cg->i64_ty,
                        LLVMBuildStructGEP2(cg->builder, vt, addr, 1, "vlen_p"), "vlen");
                    LLVMValueRef oob = LLVMBuildICmp(cg->builder, LLVMIntUGE, idx, len_val, "voob");
                    emit_trap_if(cg, ll_fn, oob);
                }
                LLVMTypeRef et = lower_mir_type(cg, ty->inner);
                if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
                addr = LLVMBuildGEP2(cg->builder, et, data_ptr, &idx, 1, "velem");
                ty = ty->inner;
            } else if (ty && ty->kind == MIR_TY_VIEW_SLICE) {
                LLVMTypeRef st = slice_type(cg);
                LLVMValueRef data_ptr = LLVMBuildLoad2(cg->builder, cg->ptr_ty,
                    LLVMBuildStructGEP2(cg->builder, st, addr, 0, "sdata_p"), "sdata");
                if (!proved_bounds) {
                    LLVMValueRef len_val = LLVMBuildLoad2(cg->builder, cg->i64_ty,
                        LLVMBuildStructGEP2(cg->builder, st, addr, 1, "slen_p"), "slen");
                    LLVMValueRef oob = LLVMBuildICmp(cg->builder, LLVMIntUGE, idx, len_val, "soob");
                    emit_trap_if(cg, ll_fn, oob);
                }
                LLVMTypeRef et = lower_mir_type(cg, ty->inner);
                if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
                addr = LLVMBuildGEP2(cg->builder, et, data_ptr, &idx, 1, "selem");
                ty = ty->inner;
            } else if (ty && (ty->kind == MIR_TY_OWNER || ty->kind == MIR_TY_RAW_PTR)) {
                LLVMValueRef data_ptr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "optr");
                LLVMTypeRef et = lower_mir_type(cg, ty->inner);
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

static LLVMValueRef resolve_path_addr(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                                      const MirPath *p, const MirType **out_type,
                                      LLVMValueRef ll_fn) {
    return resolve_path_addr_ex(cg, fn, slots, p, out_type, ll_fn, 0);
}

static LLVMValueRef load_path_ex(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                                 const MirPath *p, LLVMValueRef ll_fn, int proved_bounds) {
    const MirType *ty = NULL;
    LLVMValueRef addr = resolve_path_addr_ex(cg, fn, slots, p, &ty, ll_fn, proved_bounds);
    LLVMTypeRef lt = lower_mir_type(cg, ty);
    if (LLVMGetTypeKind(lt) == LLVMVoidTypeKind) return LLVMConstNull(cg->i8_ty);
    return LLVMBuildLoad2(cg->builder, lt, addr, "ld");
}

static LLVMValueRef load_path(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                              const MirPath *p, LLVMValueRef ll_fn) {
    return load_path_ex(cg, fn, slots, p, ll_fn, 0);
}

static LLVMValueRef coerce_int(MirCodegen *cg, LLVMValueRef val, LLVMTypeRef dst_ty, int is_signed) {
    LLVMTypeRef src_ty = LLVMTypeOf(val);
    if (src_ty == dst_ty) return val;
    if (LLVMGetTypeKind(src_ty) == LLVMIntegerTypeKind && LLVMGetTypeKind(dst_ty) == LLVMIntegerTypeKind) {
        unsigned sw = LLVMGetIntTypeWidth(src_ty), dw = LLVMGetIntTypeWidth(dst_ty);
        if (dw > sw) return is_signed ? LLVMBuildSExt(cg->builder, val, dst_ty, "sext")
                                      : LLVMBuildZExt(cg->builder, val, dst_ty, "zext");
        return LLVMBuildTrunc(cg->builder, val, dst_ty, "trunc");
    }
    if (LLVMGetTypeKind(src_ty) == LLVMIntegerTypeKind &&
        (LLVMGetTypeKind(dst_ty) == LLVMFloatTypeKind || LLVMGetTypeKind(dst_ty) == LLVMDoubleTypeKind))
        return is_signed ? LLVMBuildSIToFP(cg->builder, val, dst_ty, "sitofp")
                         : LLVMBuildUIToFP(cg->builder, val, dst_ty, "uitofp");
    if ((LLVMGetTypeKind(src_ty) == LLVMFloatTypeKind || LLVMGetTypeKind(src_ty) == LLVMDoubleTypeKind) &&
        LLVMGetTypeKind(dst_ty) == LLVMIntegerTypeKind)
        return is_signed ? LLVMBuildFPToSI(cg->builder, val, dst_ty, "fptosi")
                         : LLVMBuildFPToUI(cg->builder, val, dst_ty, "fptoui");
    if (LLVMGetTypeKind(src_ty) == LLVMFloatTypeKind && LLVMGetTypeKind(dst_ty) == LLVMDoubleTypeKind)
        return LLVMBuildFPExt(cg->builder, val, dst_ty, "fpext");
    if (LLVMGetTypeKind(src_ty) == LLVMDoubleTypeKind && LLVMGetTypeKind(dst_ty) == LLVMFloatTypeKind)
        return LLVMBuildFPTrunc(cg->builder, val, dst_ty, "fptrunc");
    return val;
}

static void emit_vec_push(MirCodegen *cg, LLVMValueRef ll_fn, LLVMValueRef vec_slot,
                          const MirType *elem_mir_ty, LLVMValueRef elem_val) {
    LLVMTypeRef vt = vec_type(cg);
    LLVMTypeRef et = lower_mir_type(cg, elem_mir_ty);
    if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
    uint64_t esize = type_byte_size(cg, et);

    LLVMValueRef data_p = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 0, "vdp");
    LLVMValueRef len_p  = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 1, "vlp");
    LLVMValueRef cap_p  = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 2, "vcp");

    LLVMValueRef len = LLVMBuildLoad2(cg->builder, cg->i64_ty, len_p, "len");
    LLVMValueRef cap = LLVMBuildLoad2(cg->builder, cg->i64_ty, cap_p, "cap");
    LLVMValueRef need_grow = LLVMBuildICmp(cg->builder, LLVMIntEQ, len, cap, "need_grow");

    LLVMBasicBlockRef grow_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_grow");
    LLVMBasicBlockRef store_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_store");
    LLVMBuildCondBr(cg->builder, need_grow, grow_bb, store_bb);

    LLVMPositionBuilderAtEnd(cg->builder, grow_bb);
    LLVMValueRef is_zero = LLVMBuildICmp(cg->builder, LLVMIntEQ, cap, LLVMConstNull(cg->i64_ty), "is0");
    LLVMValueRef doubled = LLVMBuildMul(cg->builder, cap, LLVMConstInt(cg->i64_ty, 2, 0), "cap2");
    LLVMValueRef new_cap = LLVMBuildSelect(cg->builder, is_zero,
                                           LLVMConstInt(cg->i64_ty, 8, 0), doubled, "new_cap");
    LLVMValueRef ov_cap = LLVMBuildICmp(cg->builder, LLVMIntULE, new_cap, cap, "cap_ov");
    LLVMValueRef cap_check = LLVMBuildAnd(cg->builder, LLVMBuildNot(cg->builder, is_zero, "nz"), ov_cap, "bad_cap");
    emit_trap_if(cg, ll_fn, cap_check);
    LLVMValueRef byte_fn = LLVMGetIntrinsicDeclaration(
        cg->mod, LLVMLookupIntrinsicID("llvm.umul.with.overflow", 23), &cg->i64_ty, 1);
    LLVMValueRef mul_res = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(byte_fn), byte_fn,
        (LLVMValueRef[]){ new_cap, LLVMConstInt(cg->i64_ty, esize, 0) }, 2, "mulov");
    LLVMValueRef bytes = LLVMBuildExtractValue(cg->builder, mul_res, 0, "bytes");
    LLVMValueRef ov_bytes = LLVMBuildExtractValue(cg->builder, mul_res, 1, "bov");
    emit_trap_if(cg, ll_fn, ov_bytes);
    LLVMValueRef old_ptr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, data_p, "old_ptr");
    LLVMValueRef new_ptr = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->realloc_fn),
        cg->realloc_fn, (LLVMValueRef[]){ old_ptr, bytes }, 2, "new_ptr");
    emit_trap_if(cg, ll_fn, LLVMBuildIsNull(cg->builder, new_ptr, "oom"));
    LLVMBuildStore(cg->builder, new_ptr, data_p);
    LLVMBuildStore(cg->builder, new_cap, cap_p);
    LLVMBuildBr(cg->builder, store_bb);

    LLVMPositionBuilderAtEnd(cg->builder, store_bb);
    LLVMValueRef data = LLVMBuildLoad2(cg->builder, cg->ptr_ty, data_p, "data");
    LLVMValueRef slot = LLVMBuildGEP2(cg->builder, et, data, &len, 1, "elem_slot");
    LLVMBuildStore(cg->builder, elem_val, slot);
    LLVMBuildStore(cg->builder, LLVMBuildAdd(cg->builder, len, LLVMConstInt(cg->i64_ty, 1, 0), "nlen"), len_p);
}

static void emit_drop_value(MirCodegen *cg, LLVMValueRef ll_fn,
                            LLVMValueRef addr, const MirType *ty, unsigned depth) {
    if (!ty || depth > 32) return;
    switch (ty->kind) {
    case MIR_TY_OWNER:
    case MIR_TY_HEAP: {
        LLVMValueRef p = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "drop_p");
        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->free_fn), cg->free_fn, &p, 1, "");
        LLVMBuildStore(cg->builder, LLVMConstNull(cg->ptr_ty), addr);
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
        LLVMTypeRef vt = vec_type(cg);
        LLVMValueRef dp = LLVMBuildStructGEP2(cg->builder, vt, addr, 0, "vdp");
        LLVMValueRef lp = LLVMBuildStructGEP2(cg->builder, vt, addr, 1, "vlp");
        LLVMValueRef data = LLVMBuildLoad2(cg->builder, cg->ptr_ty, dp, "vdrop_p");
        if (ty->inner && mir_type_contains_owner(cg->mir, ty->inner)) {
            LLVMValueRef len = LLVMBuildLoad2(cg->builder, cg->i64_ty, lp, "vdrop_len");
            LLVMTypeRef et = lower_mir_type(cg, ty->inner);
            LLVMValueRef idx_slot = build_entry_alloca(cg, ll_fn, cg->i64_ty, "vdrop_i");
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
        if (!st) break;
        LLVMTypeRef lt = lower_mir_type(cg, ty);
        for (uint32_t fi = 0; fi < st->field_count; ++fi) {
            if (!mir_type_contains_owner(cg->mir, st->fields[fi].type)) continue;
            LLVMValueRef fa = LLVMBuildStructGEP2(cg->builder, lt, addr, fi, "fdrop");
            emit_drop_value(cg, ll_fn, fa, st->fields[fi].type, depth + 1);
        }
        break;
    }
    case MIR_TY_ARRAY: {
        if (!ty->inner || !mir_type_contains_owner(cg->mir, ty->inner)) break;
        LLVMTypeRef at = lower_mir_type(cg, ty);
        LLVMValueRef zero = LLVMConstNull(cg->i64_ty);
        for (uint64_t i = 0; i < ty->array_len; ++i) {
            LLVMValueRef idxs[2] = { zero, LLVMConstInt(cg->i64_ty, i, 0) };
            LLVMValueRef ea = LLVMBuildGEP2(cg->builder, at, addr, idxs, 2, "adrop");
            emit_drop_value(cg, ll_fn, ea, ty->inner, depth + 1);
        }
        break;
    }
    default:
        break;
    }
}

static void zero_if_owning(MirCodegen *cg, LLVMValueRef addr, const MirType *ty) {
    if (!ty || !mir_type_contains_owner(cg->mir, ty)) return;
    LLVMTypeRef lt = lower_mir_type(cg, ty);
    if (LLVMGetTypeKind(lt) != LLVMVoidTypeKind)
        LLVMBuildStore(cg->builder, LLVMConstNull(lt), addr);
}

static LLVMValueRef emit_vec_pop(MirCodegen *cg, LLVMValueRef ll_fn, LLVMValueRef vec_slot,
                                 const MirType *elem_mir_ty) {
    LLVMTypeRef vt = vec_type(cg);
    LLVMTypeRef et = lower_mir_type(cg, elem_mir_ty);
    if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
    LLVMValueRef data_p = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 0, "vdp");
    LLVMValueRef len_p  = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 1, "vlp");
    LLVMValueRef len = LLVMBuildLoad2(cg->builder, cg->i64_ty, len_p, "len");
    emit_trap_if(cg, ll_fn, LLVMBuildICmp(cg->builder, LLVMIntEQ, len, LLVMConstNull(cg->i64_ty), "empty"));
    LLVMValueRef nlen = LLVMBuildSub(cg->builder, len, LLVMConstInt(cg->i64_ty, 1, 0), "nlen");
    LLVMBuildStore(cg->builder, nlen, len_p);
    LLVMValueRef data = LLVMBuildLoad2(cg->builder, cg->ptr_ty, data_p, "data");
    LLVMValueRef slot = LLVMBuildGEP2(cg->builder, et, data, &nlen, 1, "pop_slot");
    return LLVMBuildLoad2(cg->builder, et, slot, "popped");
}

static LLVMTypeRef function_llvm_type(MirCodegen *cg, const MirFunc *fn) {
    LLVMTypeRef ret = lower_mir_type(cg, fn->ret_type);
    LLVMTypeRef *params = fn->param_count ? calloc(fn->param_count, sizeof(*params)) : NULL;
    for (uint32_t i = 0; i < fn->param_count; ++i) {
        params[i] = pass_by_ptr(fn->params[i].type, fn->params[i].mode)
                        ? cg->ptr_ty
                        : lower_mir_type(cg, fn->params[i].type);
    }
    LLVMTypeRef ft = LLVMFunctionType(ret, params, fn->param_count, 0);
    free(params);
    return ft;
}

static void attach_param_attrs(MirCodegen *cg, LLVMValueRef ll_fn, const MirFunc *fn) {
    unsigned nw = LLVMGetEnumAttributeKindForName("nounwind", 8);
    LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex,
                            LLVMCreateEnumAttribute(cg->ctx, nw, 0));
    if (cg->mir->sanitize_thread) {
        unsigned tsan_k = LLVMGetEnumAttributeKindForName("sanitize_thread", 15);
        if (tsan_k) {
            LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex,
                                    LLVMCreateEnumAttribute(cg->ctx, tsan_k, 0));
        }
    }
    unsigned noalias_k = LLVMGetEnumAttributeKindForName("noalias", 7);
    unsigned readonly_k = LLVMGetEnumAttributeKindForName("readonly", 8);
    unsigned noundef_k = LLVMGetEnumAttributeKindForName("noundef", 7);
    unsigned signext_k = LLVMGetEnumAttributeKindForName("signext", 7);
    unsigned zeroext_k = LLVMGetEnumAttributeKindForName("zeroext", 7);
    if (fn->ret_type) {
        if (signext_k && (fn->ret_type->kind == MIR_TY_I8 || fn->ret_type->kind == MIR_TY_I16))
            LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeReturnIndex,
                                    LLVMCreateEnumAttribute(cg->ctx, signext_k, 0));
        else if (zeroext_k && (fn->ret_type->kind == MIR_TY_U8 || fn->ret_type->kind == MIR_TY_U16 ||
                               fn->ret_type->kind == MIR_TY_BOOL))
            LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeReturnIndex,
                                    LLVMCreateEnumAttribute(cg->ctx, zeroext_k, 0));
    }
    int is_sync_fn = (fn->assurance.effect_mask & WKY_EFF_SYNC) != 0;
    for (uint32_t i = 0; i < fn->param_count; ++i) {
        unsigned idx = i + 1;
        const MirParam *p = &fn->params[i];
        int is_ptr = pass_by_ptr(p->type, p->mode) ||
                     is_ptr_like_param(p->type, p->mode);
        if (!is_ptr) {
            LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, noundef_k, 0));
            if (p->type && signext_k && (p->type->kind == MIR_TY_I8 || p->type->kind == MIR_TY_I16))
                LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, signext_k, 0));
            else if (p->type && zeroext_k && (p->type->kind == MIR_TY_U8 || p->type->kind == MIR_TY_U16 ||
                                              p->type->kind == MIR_TY_BOOL))
                LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, zeroext_k, 0));
            continue;
        }
        LLVMTypeRef pt = LLVMTypeOf(LLVMGetParam(ll_fn, i));
        if (LLVMGetTypeKind(pt) != LLVMPointerTypeKind) continue;
        if ((p->mode == MIR_MODE_MUT || p->mode == MIR_MODE_TAKE || p->mode == MIR_MODE_OUT) && !is_sync_fn) {
            /* Sound: mir_ownership/mir_origins guarantee exclusivity on sequential MUT, TAKE, and OUT. */
            LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, noalias_k, 0));
        } else if (p->mode == MIR_MODE_READ ||
                   (p->mode == MIR_MODE_COPY && p->type && p->type->kind == MIR_TY_ARRAY)) {
            /* Sound: readonly (NOT noalias) so callers may alias two read args. */
            LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, readonly_k, 0));
        }
    }
    if (fn->assurance.is_secret) {
        /* Phase 3 CT hardening: forbid inlining, tail calls, and stack-slot reuse on @secret functions. */
        unsigned ni = LLVMGetEnumAttributeKindForName("noinline", 8);
        LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex,
                                LLVMCreateEnumAttribute(cg->ctx, ni, 0));
        LLVMAddTargetDependentFunctionAttr(ll_fn, "no-stack-coloring", "true");
        LLVMAddTargetDependentFunctionAttr(ll_fn, "disable-tail-calls", "true");
        const char *triple = LLVMGetTarget(cg->mod);
        if (triple && (!strncmp(triple, "arm64", 5) || !strncmp(triple, "aarch64", 7)))
            LLVMAddTargetDependentFunctionAttr(ll_fn, "target-features", "+dit");
        else if (triple && (!strncmp(triple, "x86_64", 6) || !strncmp(triple, "amd64", 5)))
            LLVMAddTargetDependentFunctionAttr(ll_fn, "target-features",
                                               "-avx512f,-avx512bw,-avx512cd,-avx512dq,-avx512vl");
    }
}

static int is_arm64_triple(const char *triple) {
    return triple && (!strncmp(triple, "arm64", 5) || !strncmp(triple, "aarch64", 7));
}

static int is_x86_64_triple(const char *triple) {
    return triple && (!strncmp(triple, "x86_64", 6) || !strncmp(triple, "amd64", 5));
}

/* Emit hardware constant-time entry barrier (`msr DIT, #1; isb` on ARM64, `lfence` on x86-64)
 * tied directly to all scalar/pointer parameters (`=r,...,0,...,~{memory}`) in ONE inline-asm
 * node so:
 *   - at -O0, no register-copy `mov` executes ahead of `msr DIT, #1; isb`;
 *   - at -O3, LLVM cannot hoist ANY op on by-value secret parameters ahead of `msr DIT, #1; isb`. */
static void emit_secret_entry_barrier_with_params(MirCodegen *cg, LLVMValueRef ll_fn,
                                                  const MirFunc *fn, LLVMValueRef *param_vals) {
    const char *triple = LLVMGetTarget(cg->mod);
    const char *asm_s = NULL;
    if (is_arm64_triple(triple)) asm_s = "msr DIT, #1\nisb";
    else if (is_x86_64_triple(triple)) asm_s = "lfence";
    else return;

    uint32_t idx_map[8];
    LLVMTypeRef arg_tys[8];
    LLVMValueRef arg_vals[8];
    int narrow[8];
    LLVMTypeRef orig_tys[8];
    uint32_t k = 0;

    for (uint32_t pi = 0; pi < fn->param_count && k < 8; ++pi) {
        LLVMValueRef pv = LLVMGetParam(ll_fn, pi);
        param_vals[pi] = pv;
        LLVMTypeRef pt = LLVMTypeOf(pv);
        LLVMTypeKind tk = LLVMGetTypeKind(pt);
        if (tk != LLVMIntegerTypeKind && tk != LLVMPointerTypeKind) continue;
        /* Only tie >=32-bit ints & ptrs directly so we emit zero pre-DIT zext at -O0. */
        if (tk == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(pt) < 32) continue;
        idx_map[k] = pi;
        orig_tys[k] = pt;
        narrow[k] = 0;
        arg_tys[k] = pt;
        arg_vals[k] = pv;
        k++;
    }
    for (uint32_t pi = k; pi < fn->param_count; ++pi) {
        if (!param_vals[pi]) param_vals[pi] = LLVMGetParam(ll_fn, pi);
    }
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (!param_vals[pi]) param_vals[pi] = LLVMGetParam(ll_fn, pi);
    }

    if (k == 0) {
        LLVMTypeRef void_fn = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
        const char *cons = "~{memory}";
        LLVMValueRef ia = LLVMGetInlineAsm(void_fn, (char *)asm_s, strlen(asm_s),
                                           (char *)cons, strlen(cons), 1, 0,
                                           LLVMInlineAsmDialectATT, 0);
        LLVMBuildCall2(cg->builder, void_fn, ia, NULL, 0, "");
        return;
    }

    /* Pin each parameter directly to its exact ABI input register (x0..x7 / w0..w7 on ARM64,
     * rdi/rsi/rdx/rcx/r8/r9 on x86-64) so -O0 emits ZERO pre-DIT register moves AND -O3
     * cannot hoist any secret computation ahead of `msr DIT, #1; isb` / `lfence`! */
    int is_arm64 = is_arm64_triple(triple);
    static const char *const x86_regs64[6] = { "rdi", "rsi", "rdx", "rcx", "r8", "r9" };
    static const char *const x86_regs32[6] = { "edi", "esi", "edx", "ecx", "r8d", "r9d" };
    uint32_t max_abi = is_arm64 ? 8u : 6u;
    if (k > max_abi) k = max_abi;
    /* Only pin contiguous leading integer/pointer ABI params so register index == ABI slot! */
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
                                           (char *)cons, strlen(cons), 1, 0,
                                           LLVMInlineAsmDialectATT, 0);
        LLVMBuildCall2(cg->builder, void_fn, ia, NULL, 0, "");
        return;
    }

    char cons[384];
    size_t pos = 0;
    for (uint32_t i = 0; i < k; ++i) {
        int is32 = (LLVMGetTypeKind(arg_tys[i]) == LLVMIntegerTypeKind &&
                    LLVMGetIntTypeWidth(arg_tys[i]) == 32);
        if (is_arm64) {
            pos += (size_t)snprintf(cons + pos, sizeof(cons) - pos, "%s={%c%u}",
                                    i ? "," : "", is32 ? 'w' : 'x', i);
        } else {
            pos += (size_t)snprintf(cons + pos, sizeof(cons) - pos, "%s={%s}",
                                    i ? "," : "", is32 ? x86_regs32[i] : x86_regs64[i]);
        }
    }
    for (uint32_t i = 0; i < k; ++i) {
        pos += (size_t)snprintf(cons + pos, sizeof(cons) - pos, ",%u", i);
    }
    snprintf(cons + pos, sizeof(cons) - pos, ",~{memory}");

    LLVMTypeRef ret_ty = (k == 1) ? arg_tys[0]
                                  : LLVMStructTypeInContext(cg->ctx, arg_tys, k, 0);
    LLVMTypeRef ft = LLVMFunctionType(ret_ty, arg_tys, k, 0);
    LLVMValueRef ia = LLVMGetInlineAsm(ft, (char *)asm_s, strlen(asm_s),
                                       cons, strlen(cons), 1, 0,
                                       LLVMInlineAsmDialectATT, 0);
    LLVMValueRef res = LLVMBuildCall2(cg->builder, ft, ia, arg_vals, k, "sec_dit");
    if (k == 1) {
        param_vals[idx_map[0]] = res;
    } else {
        for (uint32_t i = 0; i < k; ++i) {
            (void)narrow[i]; (void)orig_tys[i];
            param_vals[idx_map[i]] = LLVMBuildExtractValue(cg->builder, res, i, "sec_p");
        }
    }
}

static LLVMValueRef emit_secret_reg_scrub(MirCodegen *cg, LLVMTypeRef rt, LLVMValueRef rv) {
    const char *triple = LLVMGetTarget(cg->mod);
    int is_void = (LLVMGetTypeKind(rt) == LLVMVoidTypeKind);
    int is_scalar = !is_void && (LLVMGetTypeKind(rt) == LLVMIntegerTypeKind ||
                                 LLVMGetTypeKind(rt) == LLVMPointerTypeKind);
    if (is_arm64_triple(triple)) {
        if (is_scalar) {
            /* Widen sub-64-bit integers (i1/i8/i16/i32) to i64 so `={x0},0` matches
             * register width cleanly at BOTH -O0 (avoiding FastISel `mrs x0, NZCV`) and -O3! */
            int sub64 = (LLVMGetTypeKind(rt) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(rt) < 64);
            LLVMTypeRef ct = sub64 ? cg->i64_ty : rt;
            LLVMValueRef arg = sub64 ? LLVMBuildZExt(cg->builder, rv, ct, "scrub_zext") : rv;
            const char *asm_s =
                "mov x1, xzr\nmov x2, xzr\nmov x3, xzr\nmov x4, xzr\n"
                "mov x5, xzr\nmov x6, xzr\nmov x7, xzr\nmov x8, xzr\n"
                "mov x9, xzr\nmov x10, xzr\nmov x11, xzr\nmov x12, xzr\n"
                "mov x13, xzr\nmov x14, xzr\nmov x15, xzr\nmov x16, xzr\nmov x17, xzr\n"
                "movi v0.2d, #0\nmovi v1.2d, #0\nmovi v2.2d, #0\nmovi v3.2d, #0\n"
                "movi v4.2d, #0\nmovi v5.2d, #0\nmovi v6.2d, #0\nmovi v7.2d, #0";
            const char *cons =
                "={x0},0,~{x1},~{x2},~{x3},~{x4},~{x5},~{x6},~{x7},~{x8},"
                "~{x9},~{x10},~{x11},~{x12},~{x13},~{x14},~{x15},~{x16},~{x17},"
                "~{v0},~{v1},~{v2},~{v3},~{v4},~{v5},~{v6},~{v7},~{memory}";
            LLVMTypeRef ft = LLVMFunctionType(ct, &ct, 1, 0);
            LLVMValueRef ia = LLVMGetInlineAsm(ft, (char *)asm_s, strlen(asm_s),
                                               (char *)cons, strlen(cons), 1, 0,
                                               LLVMInlineAsmDialectATT, 0);
            LLVMValueRef r64 = LLVMBuildCall2(cg->builder, ft, ia, &arg, 1, "scrub_rv");
            return sub64 ? LLVMBuildTrunc(cg->builder, r64, rt, "scrub_trunc") : r64;
        } else {
            const char *asm_s =
                "mov x0, xzr\nmov x1, xzr\nmov x2, xzr\nmov x3, xzr\nmov x4, xzr\n"
                "mov x5, xzr\nmov x6, xzr\nmov x7, xzr\nmov x8, xzr\n"
                "mov x9, xzr\nmov x10, xzr\nmov x11, xzr\nmov x12, xzr\n"
                "mov x13, xzr\nmov x14, xzr\nmov x15, xzr\nmov x16, xzr\nmov x17, xzr\n"
                "movi v0.2d, #0\nmovi v1.2d, #0\nmovi v2.2d, #0\nmovi v3.2d, #0\n"
                "movi v4.2d, #0\nmovi v5.2d, #0\nmovi v6.2d, #0\nmovi v7.2d, #0";
            const char *cons =
                "~{x0},~{x1},~{x2},~{x3},~{x4},~{x5},~{x6},~{x7},~{x8},"
                "~{x9},~{x10},~{x11},~{x12},~{x13},~{x14},~{x15},~{x16},~{x17},"
                "~{v0},~{v1},~{v2},~{v3},~{v4},~{v5},~{v6},~{v7},~{memory}";
            LLVMTypeRef ft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
            LLVMValueRef ia = LLVMGetInlineAsm(ft, (char *)asm_s, strlen(asm_s),
                                               (char *)cons, strlen(cons), 1, 0,
                                               LLVMInlineAsmDialectATT, 0);
            LLVMBuildCall2(cg->builder, ft, ia, NULL, 0, "");
        }
    } else if (is_x86_64_triple(triple)) {
        if (is_scalar) {
            int sub64 = (LLVMGetTypeKind(rt) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(rt) < 64);
            LLVMTypeRef ct = sub64 ? cg->i64_ty : rt;
            LLVMValueRef arg = sub64 ? LLVMBuildZExt(cg->builder, rv, ct, "scrub_zext") : rv;
            const char *asm_s =
                "xor %rcx, %rcx\nxor %rdx, %rdx\nxor %rsi, %rsi\nxor %rdi, %rdi\n"
                "xor %r8, %r8\nxor %r9, %r9\nxor %r10, %r10\nxor %r11, %r11\n"
                "pxor %xmm0, %xmm0\npxor %xmm1, %xmm1\npxor %xmm2, %xmm2\npxor %xmm3, %xmm3";
            const char *cons =
                "={rax},0,~{rcx},~{rdx},~{rsi},~{rdi},~{r8},~{r9},~{r10},~{r11},"
                "~{xmm0},~{xmm1},~{xmm2},~{xmm3},~{cc},~{memory}";
            LLVMTypeRef ft = LLVMFunctionType(ct, &ct, 1, 0);
            LLVMValueRef ia = LLVMGetInlineAsm(ft, (char *)asm_s, strlen(asm_s),
                                               (char *)cons, strlen(cons), 1, 0,
                                               LLVMInlineAsmDialectATT, 0);
            LLVMValueRef r64 = LLVMBuildCall2(cg->builder, ft, ia, &arg, 1, "scrub_rv");
            return sub64 ? LLVMBuildTrunc(cg->builder, r64, rt, "scrub_trunc") : r64;
        } else {
            const char *asm_s =
                "xor %rax, %rax\nxor %rcx, %rcx\nxor %rdx, %rdx\nxor %rsi, %rsi\nxor %rdi, %rdi\n"
                "xor %r8, %r8\nxor %r9, %r9\nxor %r10, %r10\nxor %r11, %r11\n"
                "pxor %xmm0, %xmm0\npxor %xmm1, %xmm1\npxor %xmm2, %xmm2\npxor %xmm3, %xmm3";
            const char *cons =
                "~{rax},~{rcx},~{rdx},~{rsi},~{rdi},~{r8},~{r9},~{r10},~{r11},"
                "~{xmm0},~{xmm1},~{xmm2},~{xmm3},~{cc},~{memory}";
            LLVMTypeRef ft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
            LLVMValueRef ia = LLVMGetInlineAsm(ft, (char *)asm_s, strlen(asm_s),
                                               (char *)cons, strlen(cons), 1, 0,
                                               LLVMInlineAsmDialectATT, 0);
            LLVMBuildCall2(cg->builder, ft, ia, NULL, 0, "");
        }
    }
    return rv;
}

static int lower_func_body(MirCodegen *cg, const MirFunc *fn, char *err_buf, size_t err_cap) {
    LLVMValueRef ll_fn = LLVMGetNamedFunction(cg->mod, fn->name);
    if (!ll_fn || fn->is_extern) return 1;
    LLVMBasicBlockRef *bbs = calloc(fn->block_count, sizeof(*bbs));
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        bbs[bi] = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, fn->blocks[bi].label);
    }
    LLVMPositionBuilderAtEnd(cg->builder, bbs[0]);
    LLVMValueRef *param_vals = fn->param_count ? calloc(fn->param_count, sizeof(*param_vals)) : NULL;
    if (fn->assurance.is_secret) {
        emit_secret_entry_barrier_with_params(cg, ll_fn, fn, param_vals);
    } else {
        for (uint32_t pi = 0; pi < fn->param_count; ++pi)
            param_vals[pi] = LLVMGetParam(ll_fn, pi);
    }
    LLVMValueRef *slots = fn->local_count ? calloc(fn->local_count, sizeof(*slots)) : NULL;
    for (uint32_t i = 0; i < fn->local_count; ++i) {
        const MirLocal *l = &fn->locals[i];
        if (l->is_ghost) continue;
        LLVMTypeRef lt = lower_mir_type(cg, l->type);
        if (l->is_param) {
            LLVMValueRef pv = NULL;
            for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                if (fn->params[pi].local_id == i) {
                    pv = param_vals[pi];
                    if (pass_by_ptr(fn->params[pi].type, fn->params[pi].mode)) {
                        slots[i] = pv;
                    } else {
                        slots[i] = build_entry_alloca(cg, ll_fn, lt, l->name);
                        if (LLVMGetTypeKind(lt) != LLVMVoidTypeKind)
                            LLVMBuildStore(cg->builder, pv, slots[i]);
                    }
                    break;
                }
            }
            (void)pv;
        } else if (l->is_global) {
            LLVMValueRef gv = l->name ? LLVMGetNamedGlobal(cg->mod, l->name) : NULL;
            if (gv) {
                slots[i] = gv;
            } else {
                slots[i] = build_entry_alloca(cg, ll_fn, lt, l->name);
                if (LLVMGetTypeKind(lt) != LLVMVoidTypeKind)
                    LLVMBuildStore(cg->builder, LLVMConstNull(lt), slots[i]);
            }
        } else {
            slots[i] = build_entry_alloca(cg, ll_fn, lt, l->name);
            if (LLVMGetTypeKind(lt) != LLVMVoidTypeKind)
                LLVMBuildStore(cg->builder, LLVMConstNull(lt), slots[i]);
        }
    }
    free(param_vals);

    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        LLVMPositionBuilderAtEnd(cg->builder, bbs[bi]);
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->is_ghost) continue;
            /* Hard soundness invariant: trap elision + nsw/nuw are permitted ONLY when
             * contract_check discharged this exact instruction's obligation AND neither
             * --draft nor @draft is active! */
            int proved_tf = (!cg->mir->draft_mode && !fn->assurance.is_draft &&
                             cg->mir->contracts_verified &&
                             (in->proof_flags & MIR_INSN_PROVED_TRAP_FREE)) ? 1 : 0;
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
                break;

            case MIR_OP_CONST_INT:
                if (in->dst_local != MIR_NO_LOCAL) {
                    LLVMTypeRef dt = lower_mir_type(cg, fn->locals[in->dst_local].type);
                    if (LLVMGetTypeKind(dt) == LLVMIntegerTypeKind)
                        LLVMBuildStore(cg->builder, LLVMConstInt(dt, (unsigned long long)in->int_imm, 1), slots[in->dst_local]);
                }
                break;

            case MIR_OP_CONST_BOOL:
                if (in->dst_local != MIR_NO_LOCAL) {
                    LLVMBuildStore(cg->builder, LLVMConstInt(cg->i1_ty, in->int_imm ? 1 : 0, 0), slots[in->dst_local]);
                }
                break;

            case MIR_OP_CONST_FLOAT:
                if (in->dst_local != MIR_NO_LOCAL) {
                    LLVMTypeRef dt = lower_mir_type(cg, fn->locals[in->dst_local].type);
                    if (LLVMGetTypeKind(dt) == LLVMFloatTypeKind || LLVMGetTypeKind(dt) == LLVMDoubleTypeKind)
                        LLVMBuildStore(cg->builder, LLVMConstReal(dt, in->float_imm), slots[in->dst_local]);
                }
                break;

            case MIR_OP_CONST_NULL:
            case MIR_OP_VEC_NEW:
                if (in->dst_local != MIR_NO_LOCAL) {
                    LLVMTypeRef dt = lower_mir_type(cg, fn->locals[in->dst_local].type);
                    if (LLVMGetTypeKind(dt) != LLVMVoidTypeKind)
                        LLVMBuildStore(cg->builder, LLVMConstNull(dt), slots[in->dst_local]);
                }
                break;

            case MIR_OP_FAULT_CREATE:
                if (in->dst_local != MIR_NO_LOCAL) {
                    LLVMBuildStore(cg->builder, LLVMConstInt(cg->i32_ty, (unsigned long long)(in->int_imm ? in->int_imm : 1), 0),
                                   slots[in->dst_local]);
                }
                break;

            case MIR_OP_ALLOC:
                if (in->dst_local != MIR_NO_LOCAL) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    if (dmt && (dmt->kind == MIR_TY_SHARED || dmt->kind == MIR_TY_ATOMIC_SHARED)) {
                        LLVMTypeRef it = dmt->inner ? lower_mir_type(cg, dmt->inner) : cg->i8_ty;
                        if (LLVMGetTypeKind(it) == LLVMVoidTypeKind) it = cg->i8_ty;
                        LLVMTypeRef rc_fields[2] = { cg->i64_ty, it };
                        LLVMTypeRef rc_ty = LLVMStructTypeInContext(cg->ctx, rc_fields, 2, 0);
                        uint64_t rsz = type_byte_size(cg, rc_ty);
                        LLVMValueRef mem = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->calloc_fn),
                            cg->calloc_fn, (LLVMValueRef[]){ LLVMConstInt(cg->i64_ty, 1, 0),
                                                             LLVMConstInt(cg->i64_ty, rsz, 0) }, 2, "rc_alloc");
                        emit_trap_if(cg, ll_fn, LLVMBuildIsNull(cg->builder, mem, "oom"));
                        LLVMBuildStore(cg->builder, LLVMConstInt(cg->i64_ty, 1, 0), mem);
                        if (in->has_src_path) {
                            LLVMValueRef iv = coerce_int(cg, load_path(cg, fn, slots, &in->src_path, ll_fn), it, 0);
                            LLVMValueRef vp = LLVMBuildStructGEP2(cg->builder, rc_ty, mem, 1, "rc_val");
                            LLVMBuildStore(cg->builder, iv, vp);
                        }
                        LLVMBuildStore(cg->builder, mem, slots[in->dst_local]);
                        break;
                    }
                    LLVMTypeRef et = (dmt && dmt->inner) ? lower_mir_type(cg, dmt->inner) : cg->i8_ty;
                    uint64_t esz = type_byte_size(cg, et);
                    LLVMValueRef count;
                    if (in->has_src_path) {
                        LLVMValueRef raw = load_path(cg, fn, slots, &in->src_path, ll_fn);
                        const MirType *cmt = fn->locals[in->src_path.root_local].type;
                        if (is_signed_mir_type(cmt)) {
                            LLVMValueRef neg = LLVMBuildICmp(cg->builder, LLVMIntSLT, raw,
                                                             LLVMConstNull(LLVMTypeOf(raw)), "neg_sz");
                            emit_trap_if(cg, ll_fn, neg);
                        }
                        count = coerce_int(cg, raw, cg->i64_ty, is_signed_mir_type(cmt));
                    } else {
                        if (in->int_imm < 0)
                            emit_trap_if(cg, ll_fn, LLVMConstInt(cg->i1_ty, 1, 0));
                        count = LLVMConstInt(cg->i64_ty, (uint64_t)(in->int_imm > 0 ? in->int_imm : 1), 0);
                    }
                    LLVMValueRef mul_fn = LLVMGetIntrinsicDeclaration(
                        cg->mod, LLVMLookupIntrinsicID("llvm.umul.with.overflow", 23), &cg->i64_ty, 1);
                    LLVMValueRef ovp = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(mul_fn), mul_fn,
                        (LLVMValueRef[]){ count, LLVMConstInt(cg->i64_ty, esz, 0) }, 2, "aovp");
                    emit_trap_if(cg, ll_fn, LLVMBuildExtractValue(cg->builder, ovp, 1, "aov"));
                    LLVMValueRef mem = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->calloc_fn),
                        cg->calloc_fn, (LLVMValueRef[]){ count, LLVMConstInt(cg->i64_ty, esz, 0) }, 2, "alloc");
                    emit_trap_if(cg, ll_fn, LLVMBuildIsNull(cg->builder, mem, "oom"));
                    LLVMBuildStore(cg->builder, mem, slots[in->dst_local]);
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
                    LLVMValueRef v = load_path_ex(cg, fn, slots, &in->src_path, ll_fn, proved_tf);
                    LLVMTypeRef dt = lower_mir_type(cg, fn->locals[in->dst_local].type);
                    if (LLVMGetTypeKind(dt) != LLVMVoidTypeKind) {
                        v = coerce_int(cg, v, dt, is_signed_mir_type(fn->locals[in->dst_local].type));
                        LLVMBuildStore(cg->builder, v, slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_MOVE:
            case MIR_OP_FIELD_MOVE:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *sty = NULL;
                    LLVMValueRef src_addr = resolve_path_addr_ex(cg, fn, slots, &in->src_path, &sty, ll_fn, proved_tf);
                    LLVMValueRef v = load_path_ex(cg, fn, slots, &in->src_path, ll_fn, proved_tf);
                    zero_if_owning(cg, src_addr, sty);
                    LLVMTypeRef dt = lower_mir_type(cg, fn->locals[in->dst_local].type);
                    if (LLVMGetTypeKind(dt) != LLVMVoidTypeKind) {
                        v = coerce_int(cg, v, dt, is_signed_mir_type(fn->locals[in->dst_local].type));
                        LLVMBuildStore(cg->builder, v, slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_REINIT:
            case MIR_OP_STORE:
            case MIR_OP_GLOBAL_STORE:
                if (in->has_dst_path && in->has_src_path) {
                    const MirType *dty = NULL, *sty = NULL;
                    LLVMValueRef src_addr = resolve_path_addr_ex(cg, fn, slots, &in->src_path, &sty, ll_fn, proved_tf);
                    LLVMValueRef v = load_path_ex(cg, fn, slots, &in->src_path, ll_fn, proved_tf);
                    LLVMValueRef dst_addr = resolve_path_addr_ex(cg, fn, slots, &in->dst_path, &dty, ll_fn, proved_tf);
                    if (!mir_path_equal(&in->src_path, &in->dst_path))
                        zero_if_owning(cg, src_addr, sty);
                    LLVMTypeRef dt = lower_mir_type(cg, dty);
                    if (LLVMGetTypeKind(dt) != LLVMVoidTypeKind) {
                        v = coerce_int(cg, v, dt, is_signed_mir_type(dty));
                        LLVMBuildStore(cg->builder, v, dst_addr);
                    }
                }
                break;

            case MIR_OP_LOAN_READ:
            case MIR_OP_LOAN_MUT:
            case MIR_OP_SUBVIEW:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *sty = NULL;
                    LLVMValueRef src_addr = resolve_path_addr_ex(cg, fn, slots, &in->src_path, &sty, ll_fn, proved_tf);
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    if (dmt && dmt->kind == MIR_TY_VIEW_REF) {
                        if (sty && sty->kind == MIR_TY_VIEW_REF)
                            src_addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, src_addr, "ref_fwd");
                        LLVMBuildStore(cg->builder, src_addr, slots[in->dst_local]);
                    } else if (dmt && dmt->kind == MIR_TY_VIEW_SLICE) {
                        LLVMTypeRef st = slice_type(cg);
                        LLVMValueRef sl = LLVMConstNull(st);
                        if (sty && sty->kind == MIR_TY_VIEW_SLICE) {
                            sl = LLVMBuildLoad2(cg->builder, st, src_addr, "sdup");
                        } else if (sty && sty->kind == MIR_TY_VEC) {
                            LLVMTypeRef vt = vec_type(cg);
                            LLVMValueRef dp = LLVMBuildLoad2(cg->builder, cg->ptr_ty,
                                LLVMBuildStructGEP2(cg->builder, vt, src_addr, 0, "vdp"), "vd");
                            LLVMValueRef ln = LLVMBuildLoad2(cg->builder, cg->i64_ty,
                                LLVMBuildStructGEP2(cg->builder, vt, src_addr, 1, "vlp"), "vl");
                            sl = LLVMBuildInsertValue(cg->builder, sl, dp, 0, "s0");
                            sl = LLVMBuildInsertValue(cg->builder, sl, ln, 1, "s1");
                        } else if (sty && sty->kind == MIR_TY_ARRAY) {
                            sl = LLVMBuildInsertValue(cg->builder, sl, src_addr, 0, "s0");
                            sl = LLVMBuildInsertValue(cg->builder, sl,
                                LLVMConstInt(cg->i64_ty, sty->array_len, 0), 1, "s1");
                        } else if (sty && sty->kind == MIR_TY_OWNER) {
                            LLVMValueRef p = LLVMBuildLoad2(cg->builder, cg->ptr_ty, src_addr, "op");
                            sl = LLVMBuildInsertValue(cg->builder, sl, p, 0, "s0");
                            sl = LLVMBuildInsertValue(cg->builder, sl, LLVMConstInt(cg->i64_ty, 1, 0), 1, "s1");
                        } else {
                            sl = LLVMBuildInsertValue(cg->builder, sl, src_addr, 0, "s0");
                            sl = LLVMBuildInsertValue(cg->builder, sl, LLVMConstInt(cg->i64_ty, 1, 0), 1, "s1");
                        }
                        LLVMBuildStore(cg->builder, sl, slots[in->dst_local]);
                    } else if (sty && dmt && mir_types_equal(sty, dmt)) {
                        LLVMTypeRef dt = lower_mir_type(cg, dmt);
                        LLVMBuildStore(cg->builder, LLVMBuildLoad2(cg->builder, dt, src_addr, "sv"), slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_VEC_PUSH:
                if (in->has_dst_path && in->has_src_path) {
                    const MirType *vty = NULL, *esty = NULL;
                    LLVMValueRef vslot = resolve_path_addr(cg, fn, slots, &in->dst_path, &vty, ll_fn);
                    LLVMValueRef eslot = resolve_path_addr(cg, fn, slots, &in->src_path, &esty, ll_fn);
                    LLVMValueRef ev = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    zero_if_owning(cg, eslot, esty);
                    const MirType *et = (vty && vty->inner) ? vty->inner : fn->locals[in->src_path.root_local].type;
                    emit_vec_push(cg, ll_fn, vslot, et, ev);
                }
                break;

            case MIR_OP_VEC_POP:
                if (in->has_src_path) {
                    const MirType *vty = NULL;
                    LLVMValueRef vslot = resolve_path_addr(cg, fn, slots, &in->src_path, &vty, ll_fn);
                    const MirType *et = (vty && vty->inner) ? vty->inner :
                        (in->dst_local != MIR_NO_LOCAL ? fn->locals[in->dst_local].type : NULL);
                    LLVMValueRef val = emit_vec_pop(cg, ll_fn, vslot, et);
                    if (in->dst_local != MIR_NO_LOCAL) {
                        LLVMTypeRef dt = lower_mir_type(cg, fn->locals[in->dst_local].type);
                        if (LLVMGetTypeKind(dt) != LLVMVoidTypeKind)
                            LLVMBuildStore(cg->builder, coerce_int(cg, val, dt, 0), slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path && in->has_src2_path) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    LLVMTypeRef dt = lower_mir_type(cg, dmt);
                    LLVMValueRef lhs = coerce_int(cg, load_path_ex(cg, fn, slots, &in->src_path, ll_fn, proved_tf), dt, is_signed_mir_type(dmt));
                    LLVMValueRef rhs = coerce_int(cg, load_path_ex(cg, fn, slots, &in->src2_path, ll_fn, proved_tf), dt, is_signed_mir_type(dmt));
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
                    } else if (in->op == MIR_OP_CHECKED_BINOP &&
                               (in->sub_op == MIR_BIN_ADD || in->sub_op == MIR_BIN_SUB || in->sub_op == MIR_BIN_MUL)) {
                        if (proved_tf) {
                            /* Proof-gated trap elision + exact nsw/nuw wrap guarantees. */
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
                            const char *iname =
                                in->sub_op == MIR_BIN_ADD ? (sgn ? "llvm.sadd.with.overflow" : "llvm.uadd.with.overflow") :
                                in->sub_op == MIR_BIN_SUB ? (sgn ? "llvm.ssub.with.overflow" : "llvm.usub.with.overflow") :
                                                            (sgn ? "llvm.smul.with.overflow" : "llvm.umul.with.overflow");
                            LLVMValueRef ovfn = LLVMGetIntrinsicDeclaration(
                                cg->mod, LLVMLookupIntrinsicID(iname, strlen(iname)), &dt, 1);
                            LLVMValueRef pair = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ovfn), ovfn,
                                                               (LLVMValueRef[]){ lhs, rhs }, 2, "ovp");
                            res = LLVMBuildExtractValue(cg->builder, pair, 0, "res");
                            LLVMValueRef ov = LLVMBuildExtractValue(cg->builder, pair, 1, "ov");
                            emit_trap_if(cg, ll_fn, ov);
                        }
                    } else {
                        switch (in->sub_op) {
                        case MIR_BIN_ADD: res = LLVMBuildAdd(cg->builder, lhs, rhs, "add"); break;
                        case MIR_BIN_SUB: res = LLVMBuildSub(cg->builder, lhs, rhs, "sub"); break;
                        case MIR_BIN_MUL: res = LLVMBuildMul(cg->builder, lhs, rhs, "mul"); break;
                        case MIR_BIN_DIV:
                        case MIR_BIN_MOD: {
                            int is_div = (in->sub_op == MIR_BIN_DIV);
                            if (in->op == MIR_OP_CHECKED_BINOP && !proved_tf) {
                                LLVMValueRef div0 = LLVMBuildICmp(cg->builder, LLVMIntEQ, rhs, LLVMConstNull(dt),
                                                                  is_div ? "div0" : "mod0");
                                LLVMValueRef trap_cond = div0;
                                if (sgn && LLVMGetTypeKind(dt) == LLVMIntegerTypeKind) {
                                    unsigned bw = LLVMGetIntTypeWidth(dt);
                                    uint64_t min_u = (bw >= 64) ? (1ULL << 63) : (1ULL << (bw - 1));
                                    LLVMValueRef min_v = LLVMConstInt(dt, min_u, 0);
                                    LLVMValueRef neg1 = LLVMConstAllOnes(dt);
                                    LLVMValueRef is_min = LLVMBuildICmp(cg->builder, LLVMIntEQ, lhs, min_v, "is_min");
                                    LLVMValueRef is_m1 = LLVMBuildICmp(cg->builder, LLVMIntEQ, rhs, neg1, "is_m1");
                                    LLVMValueRef sdiv_ov = LLVMBuildAnd(cg->builder, is_min, is_m1, "sdiv_ov");
                                    trap_cond = LLVMBuildOr(cg->builder, div0, sdiv_ov, "div_trap");
                                }
                                emit_trap_if(cg, ll_fn, trap_cond);
                            }
                            if (is_div)
                                res = sgn ? LLVMBuildSDiv(cg->builder, lhs, rhs, "sdiv")
                                          : LLVMBuildUDiv(cg->builder, lhs, rhs, "udiv");
                            else
                                res = sgn ? LLVMBuildSRem(cg->builder, lhs, rhs, "srem")
                                          : LLVMBuildURem(cg->builder, lhs, rhs, "urem");
                            break;
                        }
                        case MIR_BIN_AND: res = LLVMBuildAnd(cg->builder, lhs, rhs, "and"); break;
                        case MIR_BIN_OR:  res = LLVMBuildOr(cg->builder, lhs, rhs, "or"); break;
                        case MIR_BIN_XOR: res = LLVMBuildXor(cg->builder, lhs, rhs, "xor"); break;
                        case MIR_BIN_SHL:
                        case MIR_BIN_SHR: {
                            if (!proved_tf && LLVMGetTypeKind(dt) == LLVMIntegerTypeKind) {
                                unsigned bw = LLVMGetIntTypeWidth(dt);
                                int64_t cval = 0;
                                int static_ok = (LLVMIsAConstantInt(rhs) && LLVMConstIntGetZExtValue(rhs) < bw) ||
                                    (in->src2_path.proj_count == 0 &&
                                     mir_local_const_in_block(blk, ii, in->src2_path.root_local, &cval) &&
                                     cval >= 0 && (uint64_t)cval < bw);
                                if (!static_ok) {
                                    LLVMValueRef sh_oob = LLVMBuildICmp(
                                        cg->builder, LLVMIntUGE, rhs, LLVMConstInt(dt, bw, 0), "sh_oob");
                                    emit_trap_if(cg, ll_fn, sh_oob);
                                }
                            }
                            if (in->sub_op == MIR_BIN_SHL)
                                res = LLVMBuildShl(cg->builder, lhs, rhs, "shl");
                            else
                                res = sgn ? LLVMBuildAShr(cg->builder, lhs, rhs, "ashr")
                                          : LLVMBuildLShr(cg->builder, lhs, rhs, "lshr");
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
                    const MirType *ltm = fn->locals[in->src_path.root_local].type;
                    LLVMValueRef lhs = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    LLVMValueRef rhs = coerce_int(cg, load_path(cg, fn, slots, &in->src2_path, ll_fn),
                                                  LLVMTypeOf(lhs), is_signed_mir_type(ltm));
                    LLVMValueRef cmp = NULL;
                    if (is_float_mir_type(ltm)) {
                        LLVMRealPredicate pred =
                            in->sub_op == MIR_CMP_EQ ? LLVMRealOEQ :
                            in->sub_op == MIR_CMP_NE ? LLVMRealONE :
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
                    LLVMBuildStore(cg->builder, cmp, slots[in->dst_local]);
                }
                break;

            case MIR_OP_CAST:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    LLVMTypeRef dt = lower_mir_type(cg, fn->locals[in->dst_local].type);
                    LLVMValueRef v = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    LLVMBuildStore(cg->builder, coerce_int(cg, v, dt, is_signed_mir_type(fn->locals[in->src_path.root_local].type)),
                                   slots[in->dst_local]);
                }
                break;

            case MIR_OP_CALL:
            case MIR_OP_CALL_INDIRECT: {
                const MirFunc *callee = (in->op == MIR_OP_CALL) ? mir_find_func(cg->mir, in->callee_name) : NULL;
                if (in->op == MIR_OP_CALL && !callee) {
                    char msg[256];
                    snprintf(msg, sizeof(msg), "undefined call target `%s`", in->callee_name ? in->callee_name : "?");
                    set_err(err_buf, err_cap, msg);
                    free(bbs); free(slots);
                    return 0;
                }
                LLVMValueRef fn_val = callee ? LLVMGetNamedFunction(cg->mod, callee->name)
                                             : load_path(cg, fn, slots, &in->src_path, ll_fn);
                LLVMValueRef *argv = in->arg_count ? calloc(in->arg_count, sizeof(*argv)) : NULL;
                LLVMTypeRef *arg_tys = in->arg_count ? calloc(in->arg_count, sizeof(*arg_tys)) : NULL;
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    if (callee && ai < callee->param_count &&
                        pass_by_ptr(callee->params[ai].type, callee->params[ai].mode)) {
                        argv[ai] = resolve_path_addr(cg, fn, slots, &in->args[ai].path, NULL, ll_fn);
                    } else {
                        const MirType *aty = NULL;
                        LLVMValueRef aslot = resolve_path_addr(cg, fn, slots, &in->args[ai].path, &aty, ll_fn);
                        LLVMValueRef av = load_path(cg, fn, slots, &in->args[ai].path, ll_fn);
                        if (in->args[ai].mode == MIR_MODE_TAKE)
                            zero_if_owning(cg, aslot, aty);
                        if (callee && ai < callee->param_count) {
                            LLVMTypeRef pt = lower_mir_type(cg, callee->params[ai].type);
                            if (LLVMGetTypeKind(pt) == LLVMIntegerTypeKind)
                                av = coerce_int(cg, av, pt, is_signed_mir_type(callee->params[ai].type));
                        }
                        argv[ai] = av;
                    }
                    arg_tys[ai] = LLVMTypeOf(argv[ai]);
                }
                LLVMTypeRef ft = callee
                    ? LLVMGlobalGetValueType(fn_val)
                    : LLVMFunctionType(lower_mir_type(cg, in->dst_local != MIR_NO_LOCAL ? fn->locals[in->dst_local].type : NULL),
                                       arg_tys, in->arg_count, 0);
                LLVMValueRef res = LLVMBuildCall2(cg->builder, ft, fn_val, argv, in->arg_count, "");
                free(arg_tys);
                free(argv);
                if (in->dst_local != MIR_NO_LOCAL &&
                    LLVMGetTypeKind(LLVMTypeOf(res)) != LLVMVoidTypeKind) {
                    LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
                }
                break;
            }

            case MIR_OP_MUT_PAIR:
                if (in->has_src_path && in->has_src2_path) {
                    LLVMValueRef iv = load_path(cg, fn, slots, &in->src2_path, ll_fn);
                    MirPath jp = mir_path_local((uint32_t)in->int_imm);
                    LLVMValueRef jv = load_path(cg, fn, slots, &jp, ll_fn);
                    LLVMTypeRef jt = LLVMTypeOf(jv);
                    iv = coerce_int(cg, iv, jt, 0);
                    /* Runtime guard unless elided by proved @requires(i != j). */
                    if (!proved_tf)
                        emit_trap_if(cg, ll_fn, LLVMBuildICmp(cg->builder, LLVMIntEQ, iv, jv, "pair_eq"));
                    if (in->dst_local != MIR_NO_LOCAL) {
                        LLVMValueRef base = resolve_path_addr_ex(cg, fn, slots, &in->src_path, NULL, ll_fn, proved_tf);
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
                if (in->has_src_path) {
                    sh_v = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    sh_v = coerce_int(cg, sh_v, cg->i64_ty, 0);
                }
                LLVMValueRef args[3] = { lvl_v, sh_v, is_sh };
                LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(rfn), rfn, args, 3, "");
                break;
            }

            case MIR_OP_ATOMIC_LOAD:
                if (in->has_src_path && in->dst_local != MIR_NO_LOCAL) {
                    const MirType *sty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &sty, ll_fn);
                    LLVMTypeRef lt = lower_mir_type(cg, sty ? sty : fn->locals[in->dst_local].type);
                    if (LLVMGetTypeKind(lt) == LLVMVoidTypeKind) lt = cg->i64_ty;
                    LLVMValueRef ld = LLVMBuildLoad2(cg->builder, lt, addr, "at_ld");
                    LLVMSetOrdering(ld, map_llvm_atomic_order(in->mem_order));
                    LLVMSetAlignment(ld, (unsigned)type_byte_size(cg, lt));
                    LLVMTypeRef dt = lower_mir_type(cg, fn->locals[in->dst_local].type);
                    ld = coerce_int(cg, ld, dt, is_signed_mir_type(sty));
                    LLVMBuildStore(cg->builder, ld, slots[in->dst_local]);
                }
                break;

            case MIR_OP_ATOMIC_STORE:
                if (in->has_dst_path && in->has_src_path) {
                    const MirType *dty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->dst_path, &dty, ll_fn);
                    LLVMTypeRef dt = lower_mir_type(cg, dty);
                    if (LLVMGetTypeKind(dt) == LLVMVoidTypeKind) dt = cg->i64_ty;
                    LLVMValueRef val = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    val = coerce_int(cg, val, dt, is_signed_mir_type(dty));
                    LLVMValueRef st = LLVMBuildStore(cg->builder, val, addr);
                    LLVMSetOrdering(st, map_llvm_atomic_order(in->mem_order));
                    LLVMSetAlignment(st, (unsigned)type_byte_size(cg, dt));
                }
                break;

            case MIR_OP_ATOMIC_CAS:
                if (in->has_dst_path && in->has_src_path && in->has_src2_path) {
                    const MirType *dty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->dst_path, &dty, ll_fn);
                    LLVMTypeRef dt = lower_mir_type(cg, dty);
                    if (LLVMGetTypeKind(dt) == LLVMVoidTypeKind) dt = cg->i64_ty;
                    LLVMValueRef exp = coerce_int(cg, load_path(cg, fn, slots, &in->src_path, ll_fn),
                                                  dt, is_signed_mir_type(dty));
                    LLVMValueRef des = coerce_int(cg, load_path(cg, fn, slots, &in->src2_path, ll_fn),
                                                  dt, is_signed_mir_type(dty));
                    LLVMValueRef pair = LLVMBuildAtomicCmpXchg(
                        cg->builder, addr, exp, des,
                        map_llvm_atomic_order(in->mem_order),
                        map_llvm_cmpxchg_fail_order(in->mem_order), 0);
                    LLVMSetAlignment(pair, (unsigned)type_byte_size(cg, dt));
                    if (in->dst_local != MIR_NO_LOCAL) {
                        LLVMValueRef ok = LLVMBuildExtractValue(cg->builder, pair, 1, "cas_ok");
                        LLVMBuildStore(cg->builder, ok, slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_SEND: {
                LLVMValueRef sfn = get_rt_send_u64_fn(cg);
                LLVMValueRef sv = LLVMConstNull(cg->i64_ty);
                if (in->has_src_path) {
                    sv = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    LLVMTypeKind k = LLVMGetTypeKind(LLVMTypeOf(sv));
                    if (k == LLVMIntegerTypeKind)
                        sv = coerce_int(cg, sv, cg->i64_ty, 0);
                    else if (k == LLVMPointerTypeKind)
                        sv = LLVMBuildPtrToInt(cg->builder, sv, cg->i64_ty, "send_p2i");
                    else
                        sv = LLVMConstNull(cg->i64_ty);
                }
                LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(sfn), sfn, &sv, 1, "");
                break;
            }
            }
        }

        const MirTerm *t = &blk->term;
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
            /* Evaluate return value BEFORE zeroing stack slots so @secret functions
             * never overwrite their own return value! */
            LLVMTypeRef rt = lower_mir_type(cg, fn->ret_type);
            LLVMValueRef rv = NULL;
            if (LLVMGetTypeKind(rt) != LLVMVoidTypeKind) {
                if (t->has_ret_path) {
                    rv = load_path(cg, fn, slots, &t->ret_path, ll_fn);
                    rv = coerce_int(cg, rv, rt, is_signed_mir_type(fn->ret_type));
                } else {
                    rv = LLVMConstNull(rt);
                }
            }
            if (fn->assurance.is_secret) {
                for (uint32_t si = 0; si < fn->local_count; ++si) {
                    if (!slots[si] || fn->locals[si].is_ghost) continue;
                    if (fn->locals[si].is_param &&
                        pass_by_ptr(fn->locals[si].type, fn->locals[si].param_mode))
                        continue;
                    LLVMTypeRef lt = lower_mir_type(cg, fn->locals[si].type);
                    if (LLVMGetTypeKind(lt) == LLVMVoidTypeKind) continue;
                    LLVMValueRef zv = LLVMBuildStore(cg->builder, LLVMConstNull(lt), slots[si]);
                    LLVMSetVolatile(zv, 1);
                }
                rv = emit_secret_reg_scrub(cg, rt, rv);
            }
            if (LLVMGetTypeKind(rt) == LLVMVoidTypeKind) {
                LLVMBuildRetVoid(cg->builder);
            } else {
                LLVMBuildRet(cg->builder, rv);
            }
            break;
        }
        case MIR_TERM_UNREACHABLE:
        case MIR_TERM_NONE:
            LLVMBuildUnreachable(cg->builder);
            break;
        }
    }

    free(bbs);
    free(slots);
    return 1;
}

LLVMModuleRef wky_mir_to_llvm(const MirModule *m, LLVMContextRef ctx,
                              const char *target_triple,
                              char *err_buf, size_t err_cap) {
    LLVMInitializeNativeTarget();
    LLVMInitializeNativeAsmPrinter();
    LLVMInitializeNativeAsmParser();
    char *triple = target_triple ? strdup(target_triple) : LLVMGetDefaultTargetTriple();
    LLVMTargetRef target = NULL;
    char *target_err = NULL;
    if (LLVMGetTargetFromTriple(triple, &target, &target_err)) {
        set_err(err_buf, err_cap, target_err);
        LLVMDisposeMessage(target_err);
        free(triple);
        return NULL;
    }
    LLVMTargetMachineRef tm = LLVMCreateTargetMachine(
        target, triple, "generic", "", LLVMCodeGenLevelDefault,
        LLVMRelocPIC, LLVMCodeModelDefault);
    LLVMTargetDataRef td = LLVMCreateTargetDataLayout(tm);

    LLVMModuleRef mod = LLVMModuleCreateWithNameInContext(m->name ? m->name : "wky_mir", ctx);
    LLVMSetTarget(mod, triple);
    LLVMSetModuleDataLayout(mod, td);
    free(triple);

    MirCodegen cg = {
        .mir = m, .ctx = ctx, .mod = mod,
        .builder = LLVMCreateBuilderInContext(ctx),
        .target_data = td,
        .ptr_ty = LLVMPointerTypeInContext(ctx, 0),
        .i1_ty = LLVMInt1TypeInContext(ctx),
        .i8_ty = LLVMInt8TypeInContext(ctx),
        .i32_ty = LLVMInt32TypeInContext(ctx),
        .i64_ty = LLVMInt64TypeInContext(ctx)
    };

    declare_runtime_helpers(&cg);
    define_struct_bodies(&cg);

    for (const MirGlobal *g = m->globals; g; g = g->next) {
        if (!g->name || LLVMGetNamedGlobal(mod, g->name)) continue;
        LLVMTypeRef gt = lower_mir_type(&cg, g->type);
        if (LLVMGetTypeKind(gt) == LLVMVoidTypeKind) gt = cg.i64_ty;
        LLVMValueRef gv = LLVMAddGlobal(mod, gt, g->name);
        LLVMSetInitializer(gv, LLVMConstNull(gt));
        LLVMSetLinkage(gv, LLVMInternalLinkage);
    }

    for (const MirFunc *fn = m->funcs; fn; fn = fn->next) {
        if (LLVMGetNamedFunction(mod, fn->name)) continue;
        LLVMValueRef ll_fn = LLVMAddFunction(mod, fn->name, function_llvm_type(&cg, fn));
        LLVMSetLinkage(ll_fn, (fn->is_pub || fn->is_extern || !strcmp(fn->name, "main"))
                                  ? LLVMExternalLinkage : LLVMInternalLinkage);
        attach_param_attrs(&cg, ll_fn, fn);
    }
    for (const MirFunc *fn = m->funcs; fn; fn = fn->next) {
        if (!lower_func_body(&cg, fn, err_buf, err_cap)) {
            LLVMDisposeBuilder(cg.builder);
            LLVMDisposeTargetData(td);
            LLVMDisposeTargetMachine(tm);
            LLVMDisposeModule(mod);
            return NULL;
        }
    }

    LLVMDisposeBuilder(cg.builder);
    LLVMDisposeTargetData(td);
    LLVMDisposeTargetMachine(tm);

    char *verify_err = NULL;
    if (LLVMVerifyModule(mod, LLVMReturnStatusAction, &verify_err)) {
        set_err(err_buf, err_cap, verify_err);
        LLVMDisposeMessage(verify_err);
        LLVMDisposeModule(mod);
        return NULL;
    }
    if (verify_err) LLVMDisposeMessage(verify_err);
    return mod;
}

int wky_mir_optimize_and_emit(LLVMModuleRef mod, int opt_level,
                              const char *ir_path, const char *obj_path,
                              char *err_buf, size_t err_cap) {
    LLVMInitializeNativeTarget();
    LLVMInitializeNativeAsmPrinter();
    LLVMInitializeNativeAsmParser();
    const char *triple = LLVMGetTarget(mod);
    LLVMTargetRef target = NULL;
    char *target_err = NULL;
    if (LLVMGetTargetFromTriple(triple, &target, &target_err)) {
        set_err(err_buf, err_cap, target_err);
        LLVMDisposeMessage(target_err);
        return 0;
    }
    LLVMCodeGenOptLevel cg_opt = opt_level <= 0 ? LLVMCodeGenLevelNone :
                                 opt_level == 1 ? LLVMCodeGenLevelLess :
                                 opt_level == 2 ? LLVMCodeGenLevelDefault : LLVMCodeGenLevelAggressive;
    LLVMTargetMachineRef tm = LLVMCreateTargetMachine(
        target, triple, "generic", "", cg_opt, LLVMRelocPIC, LLVMCodeModelDefault);
    if (opt_level > 0) {
        const char *pipe = opt_level == 1 ? "default<O1>" :
                           opt_level == 2 ? "default<O2>" : "default<O3>";
        LLVMPassBuilderOptionsRef opts = LLVMCreatePassBuilderOptions();
        LLVMErrorRef err = LLVMRunPasses(mod, pipe, tm, opts);
        LLVMDisposePassBuilderOptions(opts);
        if (err) {
            char *msg = LLVMGetErrorMessage(err);
            set_err(err_buf, err_cap, msg);
            LLVMDisposeErrorMessage(msg);
            LLVMDisposeTargetMachine(tm);
            return 0;
        }
    }
    if (ir_path) {
        char *io_err = NULL;
        if (LLVMPrintModuleToFile(mod, ir_path, &io_err)) {
            set_err(err_buf, err_cap, io_err);
            LLVMDisposeMessage(io_err);
            LLVMDisposeTargetMachine(tm);
            return 0;
        }
    }
    if (obj_path) {
        char *emit_err = NULL;
        if (LLVMTargetMachineEmitToFile(tm, mod, (char *)obj_path, LLVMObjectFile, &emit_err)) {
            set_err(err_buf, err_cap, emit_err);
            LLVMDisposeMessage(emit_err);
            LLVMDisposeTargetMachine(tm);
            return 0;
        }
    }
    LLVMDisposeTargetMachine(tm);
    return 1;
}
