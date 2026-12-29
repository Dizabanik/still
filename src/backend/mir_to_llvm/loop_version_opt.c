// SPDX-License-Identifier: Apache-2.0
/* Sound preheader loop-versioning optimization over post-O2 LLVM IR.
 *
 * Eliminates runtime checked-arithmetic traps (llvm.{sadd,ssub,smul}.with.overflow)
 * and vec.push capacity checks (need_grow: len == cap) from counted loops whose
 * operands are affine/bounded expressions of induction variables, loop-invariants,
 * bitwise masks, and integer extensions.
 *
 * Soundness contract:
 *   - NEVER weakens or drops trap semantics: emits an exact overflow-free O(1)
 *     guard in a new preheader block. If the guard fails for any corner value,
 *     execution enters the unmodified original trapping loop identically.
 *   - Skipped entirely in --draft mode, at -O0/-O1, and on @secret / TSan functions
 *     (never introduces secret-dependent branches). */

#include "mir_to_llvm_internal.h"
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define LV_MAX_BLOCKS    512u
#define LV_DOM_WORDS     8u
#define LV_MAX_LOOP_BLKS 32u
#define LV_MAX_LOOPS     32u
#define LV_MAX_CHECKS    32u
#define LV_MAX_MEMO      128u
#define LV_MAX_VMAP      512u

typedef struct ValMapEntry {
    LLVMValueRef orig;
    LLVMValueRef mapped;
} ValMapEntry;

typedef struct ValMap {
    ValMapEntry entries[LV_MAX_VMAP];
    uint32_t count;
} ValMap;

static void vmap_put(ValMap *vm, LLVMValueRef orig, LLVMValueRef mapped) {
    for (uint32_t i = 0; i < vm->count; ++i) {
        if (vm->entries[i].orig == orig) {
            vm->entries[i].mapped = mapped;
            return;
        }
    }
    if (vm->count < LV_MAX_VMAP) {
        vm->entries[vm->count++] = (ValMapEntry){ orig, mapped };
    }
}

static LLVMValueRef vmap_get(const ValMap *vm, LLVMValueRef orig) {
    for (uint32_t i = 0; i < vm->count; ++i) {
        if (vm->entries[i].orig == orig) return vm->entries[i].mapped;
    }
    return orig;
}

typedef struct BBMapEntry {
    LLVMBasicBlockRef orig;
    LLVMBasicBlockRef mapped;
} BBMapEntry;

typedef struct BBMap {
    BBMapEntry entries[LV_MAX_LOOP_BLKS];
    uint32_t count;
} BBMap;

static LLVMBasicBlockRef bbmap_find(const BBMap *bm, LLVMBasicBlockRef bb) {
    for (uint32_t i = 0; i < bm->count; ++i) {
        if (bm->entries[i].orig == bb) return bm->entries[i].mapped;
    }
    return NULL;
}

static int bb_index(LLVMBasicBlockRef *bbs, uint32_t n, LLVMBasicBlockRef target) {
    for (uint32_t i = 0; i < n; ++i) {
        if (bbs[i] == target) return (int)i;
    }
    return -1;
}

static int bb_in_list(LLVMBasicBlockRef *list, uint32_t n, LLVMBasicBlockRef target) {
    return bb_index(list, n, target) >= 0;
}

static int fn_has_str_attr(LLVMValueRef fn, const char *attr_name) {
    LLVMAttributeRef a = LLVMGetStringAttributeAtIndex(
        fn, LLVMAttributeFunctionIndex, attr_name, (unsigned)strlen(attr_name));
    return a != NULL;
}

static int fn_is_excluded(LLVMValueRef fn) {
    if (!fn || !LLVMCountBasicBlocks(fn)) return 1;
    if (fn_has_str_attr(fn, "wky-secret") || fn_has_str_attr(fn, "wky-draft")) return 1;
    unsigned st = LLVMGetEnumAttributeKindForName("sanitize_thread", 15);
    if (st && LLVMGetEnumAttributeAtIndex(fn, LLVMAttributeFunctionIndex, st)) return 1;
    unsigned nb = LLVMCountBasicBlocks(fn);
    if (nb == 0 || nb > LV_MAX_BLOCKS) return 1;
    return 0;
}

static int is_wky_trap_call(LLVMValueRef inst) {
    if (LLVMGetInstructionOpcode(inst) != LLVMCall) return 0;
    LLVMValueRef callee = LLVMGetCalledValue(inst);
    if (!callee || !LLVMIsAFunction(callee)) return 0;
    const char *nm = LLVMGetValueName(callee);
    return nm && strcmp(nm, "wky_trap") == 0;
}

static int is_trap_block(LLVMBasicBlockRef bb) {
    if (!bb) return 0;
    LLVMValueRef term = LLVMGetBasicBlockTerminator(bb);
    if (!term || LLVMGetInstructionOpcode(term) != LLVMUnreachable) return 0;
    for (LLVMValueRef it = LLVMGetFirstInstruction(bb); it && it != term; it = LLVMGetNextInstruction(it)) {
        if (is_wky_trap_call(it)) return 1;
    }
    return 0;
}

static int is_vec_grow_block(LLVMBasicBlockRef bb) {
    if (!bb) return 0;
    for (LLVMValueRef it = LLVMGetFirstInstruction(bb); it; it = LLVMGetNextInstruction(it)) {
        if (LLVMGetInstructionOpcode(it) == LLVMCall) {
            LLVMValueRef callee = LLVMGetCalledValue(it);
            if (callee && LLVMIsAFunction(callee)) {
                const char *nm = LLVMGetValueName(callee);
                if (nm && strncmp(nm, "__wky_vec_grow_", 15) == 0) return 1;
            }
        }
    }
    return 0;
}

typedef enum {
    OV_NONE = 0,
    OV_SADD = 1,
    OV_SSUB = 2,
    OV_SMUL = 3
} OvKind;

static OvKind classify_ov_intrinsic(LLVMValueRef inst) {
    if (LLVMGetInstructionOpcode(inst) != LLVMCall) return OV_NONE;
    LLVMValueRef callee = LLVMGetCalledValue(inst);
    if (!callee || !LLVMIsAFunction(callee)) return OV_NONE;
    const char *nm = LLVMGetValueName(callee);
    if (!nm) return OV_NONE;
    if (strcmp(nm, "llvm.sadd.with.overflow.i64") == 0) return OV_SADD;
    if (strcmp(nm, "llvm.ssub.with.overflow.i64") == 0) return OV_SSUB;
    if (strcmp(nm, "llvm.smul.with.overflow.i64") == 0) return OV_SMUL;
    return OV_NONE;
}

static int is_value_defined_in_loop(LLVMValueRef v, LLVMBasicBlockRef *loop_bbs, uint32_t lb_count) {
    if (!v || !LLVMIsAInstruction(v)) return 0;
    LLVMBasicBlockRef parent = LLVMGetInstructionParent(v);
    return bb_in_list(loop_bbs, lb_count, parent);
}

static int is_cloneable_inst(LLVMValueRef inst) {
    LLVMOpcode op = LLVMGetInstructionOpcode(inst);
    switch (op) {
    case LLVMPHI:
    case LLVMAdd: case LLVMSub: case LLVMMul:
    case LLVMUDiv: case LLVMSDiv: case LLVMURem: case LLVMSRem:
    case LLVMShl: case LLVMLShr: case LLVMAShr:
    case LLVMAnd: case LLVMOr: case LLVMXor:
    case LLVMFAdd: case LLVMFSub: case LLVMFMul: case LLVMFDiv: case LLVMFRem:
    case LLVMFNeg:
    case LLVMICmp: case LLVMFCmp: case LLVMSelect:
    case LLVMLoad: case LLVMStore: case LLVMGetElementPtr:
    case LLVMTrunc: case LLVMZExt: case LLVMSExt:
    case LLVMBitCast: case LLVMPtrToInt: case LLVMIntToPtr:
    case LLVMFPToSI: case LLVMFPToUI: case LLVMSIToFP: case LLVMUIToFP:
    case LLVMFPTrunc: case LLVMFPExt:
    case LLVMExtractValue: case LLVMInsertValue:
    case LLVMExtractElement: case LLVMInsertElement: case LLVMShuffleVector:
    case LLVMBr: case LLVMUnreachable: case LLVMRet:
        return 1;
    case LLVMCall: {
        if (LLVMGetNumOperandBundles(inst) != 0) return 0;
        if (LLVMGetTypeKind(LLVMTypeOf(inst)) == LLVMTokenTypeKind) return 0;
        LLVMValueRef callee = LLVMGetCalledValue(inst);
        if (!callee || !LLVMIsAFunction(callee)) return 0;
        return 1;
    }
    default:
        return 0;
    }
}

typedef struct CheckItem {
    int is_grow; /* 0 = overflow intrinsic, 1 = vec_grow icmp, 2 = iv icmp trap */
    LLVMValueRef inst;
    OvKind ov_kind;
    LLVMValueRef ev_val;  /* extractvalue(ov, 0) */
    LLVMValueRef ev_flag; /* extractvalue(ov, 1) */
    LLVMValueRef br_inst; /* br i1 flag, trap/grow, cont */
    LLVMBasicBlockRef cont_bb;
    LLVMValueRef grow_len_phi;
    LLVMValueRef grow_cap_inv;
    LLVMValueRef trap_val;
    LLVMIntPredicate trap_pred;
    LLVMValueRef trap_rhs;
} CheckItem;

typedef struct RangeMemo {
    LLVMValueRef val;
    LLVMValueRef lo;
    LLVMValueRef hi;
} RangeMemo;

typedef struct LoopCtx {
    LLVMContextRef ctx;
    LLVMModuleRef mod;
    LLVMValueRef fn;
    LLVMBuilderRef gb;
    LLVMTypeRef i1_ty;
    LLVMTypeRef i64_ty;
    LLVMBasicBlockRef preheader;
    LLVMBasicBlockRef header;
    LLVMBasicBlockRef latch;
    LLVMBasicBlockRef *loop_bbs;
    uint32_t lb_count;
    LLVMValueRef iv_phi;
    int64_t iv_step;
    LLVMValueRef max_iters; /* exact (last_iv - init) / step, i.e., trips - 1 (>= 0) */
    LLVMValueRef guard_ok;
    RangeMemo memo[LV_MAX_MEMO];
    uint32_t memo_count;
} LoopCtx;

static LLVMValueRef call_ov64(LoopCtx *lc, const char *name, LLVMValueRef a, LLVMValueRef b) {
    LLVMValueRef ifn = LLVMGetIntrinsicDeclaration(
        lc->mod, LLVMLookupIntrinsicID(name, strlen(name)), &lc->i64_ty, 1);
    return LLVMBuildCall2(lc->gb, LLVMGlobalGetValueType(ifn), ifn,
                          (LLVMValueRef[]){ a, b }, 2, "lv_ov");
}

static void guard_and(LoopCtx *lc, LLVMValueRef cond) {
    lc->guard_ok = LLVMBuildAnd(lc->gb, lc->guard_ok, cond, "lv_ok");
}

/* Match phi [init, preheader], [next, latch] where next = add phi, const_step. */
static int match_affine_phi(LLVMValueRef phi, LLVMBasicBlockRef preheader,
                            LLVMBasicBlockRef latch, LLVMValueRef *init_out,
                            LLVMValueRef *next_out, int64_t *step_out) {
    if (LLVMGetInstructionOpcode(phi) != LLVMPHI) return 0;
    if (LLVMCountIncoming(phi) != 2) return 0;
    if (LLVMGetTypeKind(LLVMTypeOf(phi)) != LLVMIntegerTypeKind ||
        LLVMGetIntTypeWidth(LLVMTypeOf(phi)) != 64)
        return 0;
    LLVMValueRef init = NULL, next = NULL;
    for (unsigned i = 0; i < 2; ++i) {
        LLVMBasicBlockRef ib = LLVMGetIncomingBlock(phi, i);
        LLVMValueRef iv = LLVMGetIncomingValue(phi, i);
        if (ib == preheader) init = iv;
        else if (ib == latch) next = iv;
        else return 0;
    }
    if (!init || !next || !LLVMIsAInstruction(next)) return 0;
    LLVMOpcode op = LLVMGetInstructionOpcode(next);
    if (op != LLVMAdd) return 0;
    LLVMValueRef o0 = LLVMGetOperand(next, 0);
    LLVMValueRef o1 = LLVMGetOperand(next, 1);
    LLVMValueRef cval = NULL;
    if (o0 == phi && LLVMIsAConstantInt(o1)) cval = o1;
    else if (o1 == phi && LLVMIsAConstantInt(o0)) cval = o0;
    else return 0;
    if (init_out) *init_out = init;
    if (next_out) *next_out = next;
    if (step_out) *step_out = LLVMConstIntGetSExtValue(cval);
    return 1;
}

static int find_counted_iv(LoopCtx *lc, LLVMValueRef *iv_out, LLVMValueRef *init_out,
                           int64_t *step_out, LLVMValueRef *limit_out,
                           int *is_unsigned_out, int *is_inclusive_out) {
    /* Inspect latch branch first (post-O2 rotated loops). */
    LLVMValueRef lterm = LLVMGetBasicBlockTerminator(lc->latch);
    if (lterm && LLVMGetInstructionOpcode(lterm) == LLVMBr && LLVMIsConditional(lterm)) {
        LLVMValueRef cond = LLVMGetCondition(lterm);
        LLVMBasicBlockRef tb = (LLVMBasicBlockRef)LLVMGetOperand(lterm, 2);
        LLVMBasicBlockRef fb = (LLVMBasicBlockRef)LLVMGetOperand(lterm, 1);
        int loop_on_true = (tb == lc->header && !bb_in_list(lc->loop_bbs, lc->lb_count, fb));
        int loop_on_false = (fb == lc->header && !bb_in_list(lc->loop_bbs, lc->lb_count, tb));
        if ((loop_on_true || loop_on_false) && LLVMIsAInstruction(cond) &&
            LLVMGetInstructionOpcode(cond) == LLVMICmp) {
            LLVMIntPredicate pred = LLVMGetICmpPredicate(cond);
            if (loop_on_false) {
                switch (pred) {
                case LLVMIntEQ:  pred = LLVMIntNE; break;
                case LLVMIntNE:  pred = LLVMIntEQ; break;
                case LLVMIntSLT: pred = LLVMIntSGE; break;
                case LLVMIntSLE: pred = LLVMIntSGT; break;
                case LLVMIntSGT: pred = LLVMIntSLE; break;
                case LLVMIntSGE: pred = LLVMIntSLT; break;
                case LLVMIntULT: pred = LLVMIntUGE; break;
                case LLVMIntULE: pred = LLVMIntUGT; break;
                case LLVMIntUGT: pred = LLVMIntULE; break;
                case LLVMIntUGE: pred = LLVMIntULT; break;
                default: pred = LLVMIntEQ; break;
                }
            }
            LLVMValueRef lhs = LLVMGetOperand(cond, 0);
            LLVMValueRef rhs = LLVMGetOperand(cond, 1);
            for (LLVMValueRef phi = LLVMGetFirstInstruction(lc->header);
                 phi && LLVMGetInstructionOpcode(phi) == LLVMPHI;
                 phi = LLVMGetNextInstruction(phi)) {
                LLVMValueRef init = NULL, next = NULL;
                int64_t step = 0;
                if (!match_affine_phi(phi, lc->preheader, lc->latch, &init, &next, &step)) continue;
                if (step != 1 && step != -1) continue;
                LLVMValueRef lim = NULL;
                LLVMIntPredicate p = pred;
                if (lhs == next && !is_value_defined_in_loop(rhs, lc->loop_bbs, lc->lb_count)) lim = rhs;
                else if (rhs == next && !is_value_defined_in_loop(lhs, lc->loop_bbs, lc->lb_count)) {
                    lim = lhs;
                    switch (p) {
                    case LLVMIntSLT: p = LLVMIntSGT; break;
                    case LLVMIntSLE: p = LLVMIntSGE; break;
                    case LLVMIntSGT: p = LLVMIntSLT; break;
                    case LLVMIntSGE: p = LLVMIntSLE; break;
                    case LLVMIntULT: p = LLVMIntUGT; break;
                    case LLVMIntULE: p = LLVMIntUGE; break;
                    case LLVMIntUGT: p = LLVMIntULT; break;
                    case LLVMIntUGE: p = LLVMIntULE; break;
                    default: break;
                    }
                } else if (lhs == phi && !is_value_defined_in_loop(rhs, lc->loop_bbs, lc->lb_count)) {
                    /* Pre-step latch test (e.g. `i > 1` with step -1, or `i < limit` with step +1):
                     * looping while `phi > rhs` means last executed iteration has `phi == rhs`! */
                    lim = rhs;
                    if (step == -1 && (p == LLVMIntSGT || p == LLVMIntUGT)) {
                        *iv_out = phi; *init_out = init; *step_out = -1; *limit_out = lim;
                        *is_unsigned_out = (p == LLVMIntUGT); *is_inclusive_out = 1;
                        return 1;
                    }
                    if (step == 1 && (p == LLVMIntSLT || p == LLVMIntULT)) {
                        *iv_out = phi; *init_out = init; *step_out = 1; *limit_out = lim;
                        *is_unsigned_out = (p == LLVMIntULT); *is_inclusive_out = 1;
                        return 1;
                    }
                    continue;
                }
                if (!lim || LLVMGetTypeKind(LLVMTypeOf(lim)) != LLVMIntegerTypeKind ||
                    LLVMGetIntTypeWidth(LLVMTypeOf(lim)) != 64)
                    continue;
                if (step == 1 && (p == LLVMIntNE || p == LLVMIntSLT || p == LLVMIntULT)) {
                    *iv_out = phi; *init_out = init; *step_out = 1; *limit_out = lim;
                    *is_unsigned_out = (p == LLVMIntULT); *is_inclusive_out = 0;
                    return 1;
                }
                if (step == 1 && (p == LLVMIntSLE || p == LLVMIntULE)) {
                    *iv_out = phi; *init_out = init; *step_out = 1; *limit_out = lim;
                    *is_unsigned_out = (p == LLVMIntULE); *is_inclusive_out = 1;
                    return 1;
                }
                if (step == -1 && (p == LLVMIntNE || p == LLVMIntSGT || p == LLVMIntUGT)) {
                    *iv_out = phi; *init_out = init; *step_out = -1; *limit_out = lim;
                    *is_unsigned_out = (p == LLVMIntUGT); *is_inclusive_out = 0;
                    return 1;
                }
                if (step == -1 && (p == LLVMIntSGE || p == LLVMIntUGE)) {
                    *iv_out = phi; *init_out = init; *step_out = -1; *limit_out = lim;
                    *is_unsigned_out = (p == LLVMIntUGE); *is_inclusive_out = 1;
                    return 1;
                }
            }
        }
    }

    /* Also inspect header guard (unrotated loops). */
    LLVMValueRef hterm = LLVMGetBasicBlockTerminator(lc->header);
    if (hterm && LLVMGetInstructionOpcode(hterm) == LLVMBr && LLVMIsConditional(hterm)) {
        LLVMValueRef cond = LLVMGetCondition(hterm);
        LLVMBasicBlockRef tb = (LLVMBasicBlockRef)LLVMGetOperand(hterm, 2);
        LLVMBasicBlockRef fb = (LLVMBasicBlockRef)LLVMGetOperand(hterm, 1);
        int enter_on_true = (bb_in_list(lc->loop_bbs, lc->lb_count, tb) && !bb_in_list(lc->loop_bbs, lc->lb_count, fb));
        int enter_on_false = (bb_in_list(lc->loop_bbs, lc->lb_count, fb) && !bb_in_list(lc->loop_bbs, lc->lb_count, tb));
        if ((enter_on_true || enter_on_false) && LLVMIsAInstruction(cond) &&
            LLVMGetInstructionOpcode(cond) == LLVMICmp) {
            LLVMIntPredicate pred = LLVMGetICmpPredicate(cond);
            if (enter_on_false) {
                switch (pred) {
                case LLVMIntSLT: pred = LLVMIntSGE; break;
                case LLVMIntSLE: pred = LLVMIntSGT; break;
                case LLVMIntSGT: pred = LLVMIntSLE; break;
                case LLVMIntSGE: pred = LLVMIntSLT; break;
                case LLVMIntULT: pred = LLVMIntUGE; break;
                case LLVMIntULE: pred = LLVMIntUGT; break;
                default: pred = LLVMIntEQ; break;
                }
            }
            LLVMValueRef lhs = LLVMGetOperand(cond, 0);
            LLVMValueRef rhs = LLVMGetOperand(cond, 1);
            for (LLVMValueRef phi = LLVMGetFirstInstruction(lc->header);
                 phi && LLVMGetInstructionOpcode(phi) == LLVMPHI;
                 phi = LLVMGetNextInstruction(phi)) {
                LLVMValueRef init = NULL, next = NULL;
                int64_t step = 0;
                if (!match_affine_phi(phi, lc->preheader, lc->latch, &init, &next, &step)) continue;
                if (step != 1 && step != -1) continue;
                LLVMValueRef lim = NULL;
                if (lhs == phi && !is_value_defined_in_loop(rhs, lc->loop_bbs, lc->lb_count)) lim = rhs;
                else continue;
                if (LLVMGetTypeKind(LLVMTypeOf(lim)) != LLVMIntegerTypeKind ||
                    LLVMGetIntTypeWidth(LLVMTypeOf(lim)) != 64)
                    continue;
                if (step == 1 && (pred == LLVMIntSLT || pred == LLVMIntULT)) {
                    *iv_out = phi; *init_out = init; *step_out = 1; *limit_out = lim;
                    *is_unsigned_out = (pred == LLVMIntULT); *is_inclusive_out = 0;
                    return 1;
                }
                if (step == -1 && (pred == LLVMIntSGT || pred == LLVMIntUGT)) {
                    *iv_out = phi; *init_out = init; *step_out = -1; *limit_out = lim;
                    *is_unsigned_out = (pred == LLVMIntUGT); *is_inclusive_out = 0;
                    return 1;
                }
            }
        }
    }
    return 0;
}

static int compute_val_range(LoopCtx *lc, LLVMValueRef v, int depth,
                             LLVMValueRef *lo_out, LLVMValueRef *hi_out) {
    if (!v || depth > 12) return 0;
    if (LLVMGetTypeKind(LLVMTypeOf(v)) != LLVMIntegerTypeKind ||
        LLVMGetIntTypeWidth(LLVMTypeOf(v)) != 64)
        return 0;

    for (uint32_t i = 0; i < lc->memo_count; ++i) {
        if (lc->memo[i].val == v) {
            *lo_out = lc->memo[i].lo;
            *hi_out = lc->memo[i].hi;
            return 1;
        }
    }

    LLVMValueRef lo = NULL, hi = NULL;
    if (LLVMIsAConstantInt(v)) {
        lo = v;
        hi = v;
    } else if (!is_value_defined_in_loop(v, lc->loop_bbs, lc->lb_count)) {
        /* Safe non-negative masks and small-width casts on loop invariants. */
        if (LLVMIsAInstruction(v) && LLVMGetInstructionOpcode(v) == LLVMAnd &&
            LLVMIsAConstantInt(LLVMGetOperand(v, 1))) {
            int64_t m = LLVMConstIntGetSExtValue(LLVMGetOperand(v, 1));
            if (m >= 0) {
                lo = LLVMConstInt(lc->i64_ty, 0, 0);
                hi = LLVMConstInt(lc->i64_ty, (uint64_t)m, 0);
            }
        } else if (LLVMIsAInstruction(v) && LLVMGetInstructionOpcode(v) == LLVMZExt) {
            LLVMTypeRef st = LLVMTypeOf(LLVMGetOperand(v, 0));
            unsigned bw = LLVMGetTypeKind(st) == LLVMIntegerTypeKind ? LLVMGetIntTypeWidth(st) : 64;
            if (bw > 0 && bw <= 32) {
                lo = LLVMConstInt(lc->i64_ty, 0, 0);
                hi = LLVMConstInt(lc->i64_ty, (1ULL << bw) - 1ULL, 0);
            }
        }
        if (!lo) { lo = v; hi = v; }
    } else {
        /* Also check unconditional llvm.assume(icmp ule/ult v, hi) or
         * llvm.assume(icmp ule/ult (sub/add v, off), span) in the same basic block as v. */
        if (LLVMIsAInstruction(v)) {
            LLVMBasicBlockRef vbb = LLVMGetInstructionParent(v);
            for (LLVMUseRef u = LLVMGetFirstUse(v); u; u = LLVMGetNextUse(u)) {
                LLVMValueRef usr = LLVMGetUser(u);
                if (!LLVMIsAInstruction(usr) || LLVMGetInstructionParent(usr) != vbb) continue;
                LLVMValueRef cmp = NULL;
                int64_t base_lo = 0;
                int is_ult = 0;
                LLVMOpcode uop = LLVMGetInstructionOpcode(usr);
                if (uop == LLVMICmp && LLVMGetOperand(usr, 0) == v &&
                    LLVMIsAConstantInt(LLVMGetOperand(usr, 1))) {
                    LLVMIntPredicate pr = LLVMGetICmpPredicate(usr);
                    if (pr == LLVMIntULE || pr == LLVMIntULT) {
                        cmp = usr;
                        is_ult = (pr == LLVMIntULT);
                    }
                } else if ((uop == LLVMSub || uop == LLVMAdd) &&
                           LLVMGetOperand(usr, 0) == v &&
                           LLVMIsAConstantInt(LLVMGetOperand(usr, 1))) {
                    int64_t off = LLVMConstIntGetSExtValue(LLVMGetOperand(usr, 1));
                    base_lo = (uop == LLVMSub) ? off : -off;
                    for (LLVMUseRef su = LLVMGetFirstUse(usr); su; su = LLVMGetNextUse(su)) {
                        LLVMValueRef susr = LLVMGetUser(su);
                        if (LLVMIsAInstruction(susr) && LLVMGetInstructionParent(susr) == vbb &&
                            LLVMGetInstructionOpcode(susr) == LLVMICmp &&
                            LLVMGetOperand(susr, 0) == usr &&
                            LLVMIsAConstantInt(LLVMGetOperand(susr, 1))) {
                            LLVMIntPredicate pr = LLVMGetICmpPredicate(susr);
                            if (pr == LLVMIntULE || pr == LLVMIntULT) {
                                cmp = susr;
                                is_ult = (pr == LLVMIntULT);
                                break;
                            }
                        }
                    }
                }
                if (!cmp) continue;
                for (LLVMUseRef cu = LLVMGetFirstUse(cmp); cu; cu = LLVMGetNextUse(cu)) {
                    LLVMValueRef call = LLVMGetUser(cu);
                    if (LLVMIsAInstruction(call) && LLVMGetInstructionParent(call) == vbb &&
                        LLVMGetInstructionOpcode(call) == LLVMCall) {
                        LLVMValueRef callee = LLVMGetCalledValue(call);
                        const char *nm = (callee && LLVMIsAFunction(callee)) ? LLVMGetValueName(callee) : NULL;
                        if (nm && strcmp(nm, "llvm.assume") == 0) {
                            uint64_t raw_span = LLVMConstIntGetZExtValue(LLVMGetOperand(cmp, 1));
                            if (is_ult && raw_span == 0) continue;
                            uint64_t span = is_ult ? (raw_span - 1u) : raw_span;
                            __int128 hi128 = (__int128)base_lo + (__int128)span;
                            if (hi128 >= INT64_MIN && hi128 <= INT64_MAX) {
                                lo = LLVMConstInt(lc->i64_ty, (uint64_t)base_lo, 1);
                                hi = LLVMConstInt(lc->i64_ty, (uint64_t)(int64_t)hi128, 1);
                                break;
                            }
                        }
                    }
                }
                if (lo) break;
            }
        }
        LLVMOpcode op = LLVMGetInstructionOpcode(v);
        if (lo) {
            /* Resolved via unconditional same-block llvm.assume above. */
        } else if (op == LLVMPHI && LLVMGetInstructionParent(v) == lc->header) {
            LLVMValueRef init = NULL, next = NULL;
            int64_t step = 0;
            if (match_affine_phi(v, lc->preheader, lc->latch, &init, &next, &step)) {
                if (step == 0) {
                    lo = init; hi = init;
                } else {
                    LLVMValueRef sp_pair = call_ov64(lc, "llvm.smul.with.overflow.i64",
                                                     lc->max_iters, LLVMConstInt(lc->i64_ty, (uint64_t)step, 1));
                    LLVMValueRef span = LLVMBuildExtractValue(lc->gb, sp_pair, 0, "lv_sp");
                    guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, sp_pair, 1, "lv_spov"), "lv_spok"));
                    LLVMValueRef end_pair = call_ov64(lc, "llvm.sadd.with.overflow.i64", init, span);
                    LLVMValueRef endv = LLVMBuildExtractValue(lc->gb, end_pair, 0, "lv_end");
                    guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, end_pair, 1, "lv_endov"), "lv_endok"));
                    if (step > 0) { lo = init; hi = endv; }
                    else          { lo = endv; hi = init; }
                }
            } else if (LLVMCountIncoming(v) == 2) {
                /* Masked accumulator PHI: phi [init, preheader], [and(x, C), latch] with C >= 0. */
                LLVMValueRef p_init = NULL, phi_back = NULL;
                for (unsigned k = 0; k < 2; ++k) {
                    LLVMBasicBlockRef ib = LLVMGetIncomingBlock(v, k);
                    if (ib == lc->preheader) p_init = LLVMGetIncomingValue(v, k);
                    else if (ib == lc->latch) phi_back = LLVMGetIncomingValue(v, k);
                }
                if (p_init && phi_back && LLVMIsAInstruction(phi_back) &&
                    LLVMGetInstructionOpcode(phi_back) == LLVMAnd &&
                    LLVMIsAConstantInt(LLVMGetOperand(phi_back, 1))) {
                    int64_t m = LLVMConstIntGetSExtValue(LLVMGetOperand(phi_back, 1));
                    if (m < 0) return 0;
                    LLVMValueRef mv = LLVMConstInt(lc->i64_ty, (uint64_t)m, 0);
                    LLVMValueRef ilo = NULL, ihi = NULL;
                    if (!compute_val_range(lc, p_init, depth + 1, &ilo, &ihi)) return 0;
                    LLVMValueRef z = LLVMConstNull(lc->i64_ty);
                    lo = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSLT, ilo, z, ""), ilo, z, "");
                    hi = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSGT, ihi, mv, ""), ihi, mv, "");
                } else {
                    return 0;
                }
            } else {
                return 0;
            }
        } else if (op == LLVMLoad) {
            unsigned rk = LLVMGetMDKindIDInContext(lc->ctx, "range", 5);
            LLVMValueRef md = LLVMGetMetadata(v, rk);
            if (md && LLVMIsAMDNode(md) && LLVMGetMDNodeNumOperands(md) == 2) {
                LLVMValueRef ops[2] = { NULL, NULL };
                LLVMGetMDNodeOperands(md, ops);
                if (ops[0] && ops[1] && LLVMIsAConstantInt(ops[0]) && LLVMIsAConstantInt(ops[1])) {
                    int64_t rlo = LLVMConstIntGetSExtValue(ops[0]);
                    int64_t rhi_ex = LLVMConstIntGetSExtValue(ops[1]);
                    if (rhi_ex > rlo && rhi_ex > INT64_MIN) {
                        lo = LLVMConstInt(lc->i64_ty, (uint64_t)rlo, 1);
                        hi = LLVMConstInt(lc->i64_ty, (uint64_t)(rhi_ex - 1), 1);
                    } else {
                        return 0;
                    }
                } else {
                    return 0;
                }
            } else {
                return 0;
            }
        } else if (op == LLVMSelect) {
            LLVMValueRef tlo = NULL, thi = NULL, flo = NULL, fhi = NULL;
            if (!compute_val_range(lc, LLVMGetOperand(v, 1), depth + 1, &tlo, &thi)) return 0;
            if (!compute_val_range(lc, LLVMGetOperand(v, 2), depth + 1, &flo, &fhi)) return 0;
            lo = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSLT, tlo, flo, ""), tlo, flo, "lv_mlo");
            hi = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSGT, thi, fhi, ""), thi, fhi, "lv_mhi");
        } else if (op == LLVMAnd && LLVMIsAConstantInt(LLVMGetOperand(v, 1))) {
            int64_t m = LLVMConstIntGetSExtValue(LLVMGetOperand(v, 1));
            if (m < 0) return 0;
            lo = LLVMConstInt(lc->i64_ty, 0, 0);
            hi = LLVMConstInt(lc->i64_ty, (uint64_t)m, 0);
        } else if (op == LLVMZExt) {
            LLVMTypeRef st = LLVMTypeOf(LLVMGetOperand(v, 0));
            unsigned bw = LLVMGetTypeKind(st) == LLVMIntegerTypeKind ? LLVMGetIntTypeWidth(st) : 64;
            if (bw == 0 || bw > 32) return 0;
            lo = LLVMConstInt(lc->i64_ty, 0, 0);
            hi = LLVMConstInt(lc->i64_ty, (1ULL << bw) - 1ULL, 0);
        } else if (op == LLVMSExt) {
            LLVMTypeRef st = LLVMTypeOf(LLVMGetOperand(v, 0));
            unsigned bw = LLVMGetTypeKind(st) == LLVMIntegerTypeKind ? LLVMGetIntTypeWidth(st) : 64;
            if (bw == 0 || bw > 32) return 0;
            int64_t mn = -(int64_t)(1ULL << (bw - 1));
            int64_t mx = (int64_t)((1ULL << (bw - 1)) - 1ULL);
            lo = LLVMConstInt(lc->i64_ty, (uint64_t)mn, 1);
            hi = LLVMConstInt(lc->i64_ty, (uint64_t)mx, 1);
        } else if (op == LLVMAdd || op == LLVMSub || op == LLVMMul) {
            /* Two's-complement add/sub/mul equals exact signed arithmetic whenever
             * all signed interval corners fit in i64 (checked in guard_bb below),
             * regardless of whether InstCombine preserved nsw/nuw flags. */
            LLVMValueRef alo = NULL, ahi = NULL, blo = NULL, bhi = NULL;
            if (!compute_val_range(lc, LLVMGetOperand(v, 0), depth + 1, &alo, &ahi)) return 0;
            if (!compute_val_range(lc, LLVMGetOperand(v, 1), depth + 1, &blo, &bhi)) return 0;
            if (op == LLVMAdd) {
                LLVMValueRef p1 = call_ov64(lc, "llvm.sadd.with.overflow.i64", alo, blo);
                LLVMValueRef p2 = call_ov64(lc, "llvm.sadd.with.overflow.i64", ahi, bhi);
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p1, 1, ""), ""));
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p2, 1, ""), ""));
                lo = LLVMBuildExtractValue(lc->gb, p1, 0, "lv_alo");
                hi = LLVMBuildExtractValue(lc->gb, p2, 0, "lv_ahi");
            } else if (op == LLVMSub) {
                LLVMValueRef p1 = call_ov64(lc, "llvm.ssub.with.overflow.i64", alo, bhi);
                LLVMValueRef p2 = call_ov64(lc, "llvm.ssub.with.overflow.i64", ahi, blo);
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p1, 1, ""), ""));
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p2, 1, ""), ""));
                lo = LLVMBuildExtractValue(lc->gb, p1, 0, "lv_slo");
                hi = LLVMBuildExtractValue(lc->gb, p2, 0, "lv_shi");
            } else {
                LLVMValueRef p0 = call_ov64(lc, "llvm.smul.with.overflow.i64", alo, blo);
                LLVMValueRef p1 = call_ov64(lc, "llvm.smul.with.overflow.i64", alo, bhi);
                LLVMValueRef p2 = call_ov64(lc, "llvm.smul.with.overflow.i64", ahi, blo);
                LLVMValueRef p3 = call_ov64(lc, "llvm.smul.with.overflow.i64", ahi, bhi);
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p0, 1, ""), ""));
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p1, 1, ""), ""));
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p2, 1, ""), ""));
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p3, 1, ""), ""));
                LLVMValueRef v0 = LLVMBuildExtractValue(lc->gb, p0, 0, "");
                LLVMValueRef v1 = LLVMBuildExtractValue(lc->gb, p1, 0, "");
                LLVMValueRef v2 = LLVMBuildExtractValue(lc->gb, p2, 0, "");
                LLVMValueRef v3 = LLVMBuildExtractValue(lc->gb, p3, 0, "");
                lo = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSLT, v0, v1, ""), v0, v1, "");
                lo = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSLT, lo, v2, ""), lo, v2, "");
                lo = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSLT, lo, v3, ""), lo, v3, "");
                hi = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSGT, v0, v1, ""), v0, v1, "");
                hi = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSGT, hi, v2, ""), hi, v2, "");
                hi = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSGT, hi, v3, ""), hi, v3, "");
            }
        } else if (op == LLVMExtractValue && LLVMGetNumIndices(v) == 1 && LLVMGetIndices(v)[0] == 0) {
            LLVMValueRef agg = LLVMGetOperand(v, 0);
            OvKind ok = classify_ov_intrinsic(agg);
            if (ok == OV_NONE) return 0;
            LLVMValueRef alo = NULL, ahi = NULL, blo = NULL, bhi = NULL;
            if (!compute_val_range(lc, LLVMGetOperand(agg, 0), depth + 1, &alo, &ahi)) return 0;
            if (!compute_val_range(lc, LLVMGetOperand(agg, 1), depth + 1, &blo, &bhi)) return 0;
            if (ok == OV_SADD) {
                LLVMValueRef p1 = call_ov64(lc, "llvm.sadd.with.overflow.i64", alo, blo);
                LLVMValueRef p2 = call_ov64(lc, "llvm.sadd.with.overflow.i64", ahi, bhi);
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p1, 1, ""), ""));
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p2, 1, ""), ""));
                lo = LLVMBuildExtractValue(lc->gb, p1, 0, "lv_alo");
                hi = LLVMBuildExtractValue(lc->gb, p2, 0, "lv_ahi");
            } else if (ok == OV_SSUB) {
                LLVMValueRef p1 = call_ov64(lc, "llvm.ssub.with.overflow.i64", alo, bhi);
                LLVMValueRef p2 = call_ov64(lc, "llvm.ssub.with.overflow.i64", ahi, blo);
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p1, 1, ""), ""));
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p2, 1, ""), ""));
                lo = LLVMBuildExtractValue(lc->gb, p1, 0, "lv_slo");
                hi = LLVMBuildExtractValue(lc->gb, p2, 0, "lv_shi");
            } else { /* OV_SMUL */
                LLVMValueRef p0 = call_ov64(lc, "llvm.smul.with.overflow.i64", alo, blo);
                LLVMValueRef p1 = call_ov64(lc, "llvm.smul.with.overflow.i64", alo, bhi);
                LLVMValueRef p2 = call_ov64(lc, "llvm.smul.with.overflow.i64", ahi, blo);
                LLVMValueRef p3 = call_ov64(lc, "llvm.smul.with.overflow.i64", ahi, bhi);
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p0, 1, ""), ""));
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p1, 1, ""), ""));
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p2, 1, ""), ""));
                guard_and(lc, LLVMBuildNot(lc->gb, LLVMBuildExtractValue(lc->gb, p3, 1, ""), ""));
                LLVMValueRef v0 = LLVMBuildExtractValue(lc->gb, p0, 0, "");
                LLVMValueRef v1 = LLVMBuildExtractValue(lc->gb, p1, 0, "");
                LLVMValueRef v2 = LLVMBuildExtractValue(lc->gb, p2, 0, "");
                LLVMValueRef v3 = LLVMBuildExtractValue(lc->gb, p3, 0, "");
                lo = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSLT, v0, v1, ""), v0, v1, "");
                lo = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSLT, lo, v2, ""), lo, v2, "");
                lo = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSLT, lo, v3, ""), lo, v3, "");
                hi = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSGT, v0, v1, ""), v0, v1, "");
                hi = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSGT, hi, v2, ""), hi, v2, "");
                hi = LLVMBuildSelect(lc->gb, LLVMBuildICmp(lc->gb, LLVMIntSGT, hi, v3, ""), hi, v3, "");
            }
        } else {
            return 0;
        }
    }

    if (lc->memo_count < LV_MAX_MEMO) {
        lc->memo[lc->memo_count++] = (RangeMemo){ v, lo, hi };
    }
    *lo_out = lo;
    *hi_out = hi;
    return 1;
}

static int find_ov_users(LLVMValueRef ov_inst, LLVMValueRef *ev_val_out,
                         LLVMValueRef *ev_flag_out, LLVMValueRef *br_out,
                         LLVMBasicBlockRef *cont_out) {
    LLVMValueRef ev0 = NULL, ev1 = NULL;
    for (LLVMUseRef u = LLVMGetFirstUse(ov_inst); u; u = LLVMGetNextUse(u)) {
        LLVMValueRef usr = LLVMGetUser(u);
        if (!LLVMIsAInstruction(usr) || LLVMGetInstructionOpcode(usr) != LLVMExtractValue ||
            LLVMGetNumIndices(usr) != 1)
            return 0;
        unsigned idx = LLVMGetIndices(usr)[0];
        if (idx == 0 && !ev0) ev0 = usr;
        else if (idx == 1 && !ev1) ev1 = usr;
        else return 0;
    }
    if (!ev0 || !ev1) return 0;
    LLVMUseRef fu = LLVMGetFirstUse(ev1);
    if (!fu || LLVMGetNextUse(fu) != NULL) return 0;
    LLVMValueRef br = LLVMGetUser(fu);
    if (!LLVMIsAInstruction(br) || LLVMGetInstructionOpcode(br) != LLVMBr || !LLVMIsConditional(br))
        return 0;
    if (LLVMGetCondition(br) != ev1) return 0;
    LLVMBasicBlockRef tb = (LLVMBasicBlockRef)LLVMGetOperand(br, 2);
    LLVMBasicBlockRef fb = (LLVMBasicBlockRef)LLVMGetOperand(br, 1);
    if (!is_trap_block(tb) || is_trap_block(fb)) return 0;
    *ev_val_out = ev0;
    *ev_flag_out = ev1;
    *br_out = br;
    *cont_out = fb;
    return 1;
}

static int cap_phi_invariant_without_grow(LLVMValueRef cap_phi, LLVMBasicBlockRef preheader,
                                          LLVMBasicBlockRef latch, LLVMBasicBlockRef grow_bb,
                                          LLVMValueRef *cap_init_out) {
    if (!LLVMIsAInstruction(cap_phi) || LLVMGetInstructionOpcode(cap_phi) != LLVMPHI) return 0;
    if (LLVMCountIncoming(cap_phi) != 2) return 0;
    LLVMValueRef init = NULL, back = NULL;
    for (unsigned i = 0; i < 2; ++i) {
        LLVMBasicBlockRef ib = LLVMGetIncomingBlock(cap_phi, i);
        LLVMValueRef iv = LLVMGetIncomingValue(cap_phi, i);
        if (ib == preheader) init = iv;
        else if (ib == latch) back = iv;
        else return 0;
    }
    if (!init || !back || !LLVMIsAInstruction(back) || LLVMGetInstructionOpcode(back) != LLVMPHI)
        return 0;
    if (LLVMCountIncoming(back) != 2) return 0;
    int saw_grow = 0, saw_same = 0;
    for (unsigned i = 0; i < 2; ++i) {
        LLVMBasicBlockRef ib = LLVMGetIncomingBlock(back, i);
        LLVMValueRef iv = LLVMGetIncomingValue(back, i);
        if (ib == grow_bb) saw_grow = 1;
        else if (iv == cap_phi) saw_same = 1;
        else return 0;
    }
    if (saw_grow && saw_same) {
        *cap_init_out = init;
        return 1;
    }
    return 0;
}

static int match_vec_grow_check(LLVMValueRef inst, LLVMBasicBlockRef preheader,
                                LLVMBasicBlockRef latch, LLVMBasicBlockRef *loop_bbs,
                                uint32_t lb_count, LLVMValueRef *len_phi_out,
                                LLVMValueRef *cap_inv_out, LLVMValueRef *br_out,
                                LLVMBasicBlockRef *cont_out) {
    if (LLVMGetInstructionOpcode(inst) != LLVMICmp || LLVMGetICmpPredicate(inst) != LLVMIntEQ)
        return 0;
    LLVMUseRef u = LLVMGetFirstUse(inst);
    if (!u || LLVMGetNextUse(u) != NULL) return 0;
    LLVMValueRef br = LLVMGetUser(u);
    if (!LLVMIsAInstruction(br) || LLVMGetInstructionOpcode(br) != LLVMBr || !LLVMIsConditional(br))
        return 0;
    if (LLVMGetCondition(br) != inst) return 0;
    LLVMBasicBlockRef tb = (LLVMBasicBlockRef)LLVMGetOperand(br, 2);
    LLVMBasicBlockRef fb = (LLVMBasicBlockRef)LLVMGetOperand(br, 1);
    if (!is_vec_grow_block(tb) || !bb_in_list(loop_bbs, lb_count, fb)) return 0;

    LLVMValueRef lhs = LLVMGetOperand(inst, 0);
    LLVMValueRef rhs = LLVMGetOperand(inst, 1);
    LLVMValueRef cand_len = NULL, cand_cap = NULL, cap_init = NULL;
    LLVMValueRef init = NULL, next = NULL;
    int64_t step = 0;
    if (LLVMIsAInstruction(lhs) && match_affine_phi(lhs, preheader, latch, &init, &next, &step) &&
        step == 1) {
        if (!is_value_defined_in_loop(rhs, loop_bbs, lb_count)) { cand_len = lhs; cand_cap = rhs; }
        else if (cap_phi_invariant_without_grow(rhs, preheader, latch, tb, &cap_init)) { cand_len = lhs; cand_cap = cap_init; }
    } else if (LLVMIsAInstruction(rhs) && match_affine_phi(rhs, preheader, latch, &init, &next, &step) &&
               step == 1) {
        if (!is_value_defined_in_loop(lhs, loop_bbs, lb_count)) { cand_len = rhs; cand_cap = lhs; }
        else if (cap_phi_invariant_without_grow(lhs, preheader, latch, tb, &cap_init)) { cand_len = rhs; cand_cap = cap_init; }
    }
    if (!cand_len || !cand_cap) return 0;
    *len_phi_out = cand_len;
    *cap_inv_out = cand_cap;
    *br_out = br;
    *cont_out = fb;
    return 1;
}

static int find_check_by_inst(CheckItem *checks, uint32_t n, LLVMValueRef inst) {
    for (uint32_t i = 0; i < n; ++i) {
        if (checks[i].inst == inst) return (int)i;
    }
    return -1;
}

static int match_iv_icmp_trap(LLVMValueRef inst, LLVMBasicBlockRef preheader,
                              LLVMBasicBlockRef latch, LLVMBasicBlockRef *loop_bbs,
                              uint32_t lb_count, LLVMValueRef *val_out,
                              LLVMIntPredicate *pred_out, LLVMValueRef *rhs_out,
                              LLVMValueRef *br_out, LLVMBasicBlockRef *cont_out) {
    if (LLVMGetInstructionOpcode(inst) != LLVMICmp) return 0;
    LLVMIntPredicate pred = LLVMGetICmpPredicate(inst);
    if (pred != LLVMIntEQ && pred != LLVMIntUGT && pred != LLVMIntUGE &&
        pred != LLVMIntSGT && pred != LLVMIntSGE && pred != LLVMIntSLT && pred != LLVMIntSLE)
        return 0;
    LLVMUseRef u = LLVMGetFirstUse(inst);
    if (!u || LLVMGetNextUse(u) != NULL) return 0;
    LLVMValueRef br = LLVMGetUser(u);
    if (!LLVMIsAInstruction(br) || LLVMGetInstructionOpcode(br) != LLVMBr || !LLVMIsConditional(br))
        return 0;
    if (LLVMGetCondition(br) != inst) return 0;
    LLVMBasicBlockRef tb = (LLVMBasicBlockRef)LLVMGetOperand(br, 2);
    LLVMBasicBlockRef fb = (LLVMBasicBlockRef)LLVMGetOperand(br, 1);
    if (!is_trap_block(tb) || is_trap_block(fb) || !bb_in_list(loop_bbs, lb_count, fb)) return 0;
    LLVMValueRef lhs = LLVMGetOperand(inst, 0);
    LLVMValueRef rhs = LLVMGetOperand(inst, 1);
    LLVMValueRef init = NULL, next = NULL;
    int64_t step = 0;
    if (LLVMIsAInstruction(lhs) && match_affine_phi(lhs, preheader, latch, &init, &next, &step) &&
        !is_value_defined_in_loop(rhs, loop_bbs, lb_count)) {
        *val_out = lhs; *pred_out = pred; *rhs_out = rhs;
        *br_out = br; *cont_out = fb;
        return 1;
    }
    return 0;
}

static int find_check_by_ev_val(CheckItem *checks, uint32_t n, LLVMValueRef ev) {
    for (uint32_t i = 0; i < n; ++i) {
        if (checks[i].is_grow == 0 && checks[i].ev_val == ev) return (int)i;
    }
    return -1;
}

static int find_check_by_br(CheckItem *checks, uint32_t n, LLVMValueRef br) {
    for (uint32_t i = 0; i < n; ++i) {
        if (checks[i].br_inst == br) return (int)i;
    }
    return -1;
}

static LLVMValueRef clone_single_inst(LLVMBuilderRef b, LLVMValueRef inst, ValMap *vm, BBMap *bm) {
    LLVMOpcode op = LLVMGetInstructionOpcode(inst);
    if (op == LLVMPHI) {
        return LLVMBuildPhi(b, LLVMTypeOf(inst), "");
    }
    if (op == LLVMBr) {
        if (!LLVMIsConditional(inst)) {
            LLVMBasicBlockRef tgt = (LLVMBasicBlockRef)LLVMGetOperand(inst, 0);
            LLVMBasicBlockRef mt = bbmap_find(bm, tgt);
            return LLVMBuildBr(b, mt ? mt : tgt);
        }
        LLVMValueRef cond = vmap_get(vm, LLVMGetCondition(inst));
        LLVMBasicBlockRef fb = (LLVMBasicBlockRef)LLVMGetOperand(inst, 1);
        LLVMBasicBlockRef tb = (LLVMBasicBlockRef)LLVMGetOperand(inst, 2);
        LLVMBasicBlockRef mfb = bbmap_find(bm, fb);
        LLVMBasicBlockRef mtb = bbmap_find(bm, tb);
        return LLVMBuildCondBr(b, cond, mtb ? mtb : tb, mfb ? mfb : fb);
    }
    if (op == LLVMUnreachable) return LLVMBuildUnreachable(b);
    if (op == LLVMRet) {
        if (LLVMGetNumOperands(inst) == 0) return LLVMBuildRetVoid(b);
        return LLVMBuildRet(b, vmap_get(vm, LLVMGetOperand(inst, 0)));
    }
    if (op == LLVMSelect) {
        return LLVMBuildSelect(b, vmap_get(vm, LLVMGetOperand(inst, 0)),
                               vmap_get(vm, LLVMGetOperand(inst, 1)),
                               vmap_get(vm, LLVMGetOperand(inst, 2)), "");
    }
    if (op == LLVMICmp) {
        return LLVMBuildICmp(b, LLVMGetICmpPredicate(inst),
                             vmap_get(vm, LLVMGetOperand(inst, 0)),
                             vmap_get(vm, LLVMGetOperand(inst, 1)), "");
    }
    if (op == LLVMFCmp) {
        LLVMValueRef r = LLVMBuildFCmp(b, LLVMGetFCmpPredicate(inst),
                                       vmap_get(vm, LLVMGetOperand(inst, 0)),
                                       vmap_get(vm, LLVMGetOperand(inst, 1)), "");
        LLVMSetFastMathFlags(r, LLVMGetFastMathFlags(inst));
        return r;
    }
    if (op == LLVMLoad) {
        LLVMValueRef r = LLVMBuildLoad2(b, LLVMTypeOf(inst), vmap_get(vm, LLVMGetOperand(inst, 0)), "");
        LLVMSetAlignment(r, LLVMGetAlignment(inst));
        LLVMSetVolatile(r, LLVMGetVolatile(inst));
        if (LLVMGetOrdering(inst) != LLVMAtomicOrderingNotAtomic) {
            LLVMSetOrdering(r, LLVMGetOrdering(inst));
            LLVMSetAtomicSyncScopeID(r, LLVMGetAtomicSyncScopeID(inst));
        }
        return r;
    }
    if (op == LLVMStore) {
        LLVMValueRef r = LLVMBuildStore(b, vmap_get(vm, LLVMGetOperand(inst, 0)),
                                        vmap_get(vm, LLVMGetOperand(inst, 1)));
        LLVMSetAlignment(r, LLVMGetAlignment(inst));
        LLVMSetVolatile(r, LLVMGetVolatile(inst));
        if (LLVMGetOrdering(inst) != LLVMAtomicOrderingNotAtomic) {
            LLVMSetOrdering(r, LLVMGetOrdering(inst));
            LLVMSetAtomicSyncScopeID(r, LLVMGetAtomicSyncScopeID(inst));
        }
        return r;
    }
    if (op == LLVMGetElementPtr) {
        unsigned n = LLVMGetNumOperands(inst);
        LLVMValueRef idxs[16];
        for (unsigned i = 1; i < n && i < 17; ++i)
            idxs[i - 1] = vmap_get(vm, LLVMGetOperand(inst, i));
        LLVMTypeRef sty = LLVMGetGEPSourceElementType(inst);
        LLVMValueRef ptr = vmap_get(vm, LLVMGetOperand(inst, 0));
        return LLVMIsInBounds(inst)
            ? LLVMBuildInBoundsGEP2(b, sty, ptr, idxs, n - 1, "")
            : LLVMBuildGEP2(b, sty, ptr, idxs, n - 1, "");
    }
    if (op == LLVMCall) {
        unsigned nargs = LLVMGetNumArgOperands(inst);
        LLVMValueRef args[32];
        for (unsigned i = 0; i < nargs && i < 32; ++i)
            args[i] = vmap_get(vm, LLVMGetOperand(inst, i));
        LLVMValueRef callee = LLVMGetCalledValue(inst);
        LLVMValueRef r = LLVMBuildCall2(b, LLVMGetCalledFunctionType(inst), callee, args, nargs, "");
        LLVMSetInstructionCallConv(r, LLVMGetInstructionCallConv(inst));
        LLVMSetTailCallKind(r, LLVMGetTailCallKind(inst));
        return r;
    }
    if (op == LLVMExtractValue) {
        unsigned ni = LLVMGetNumIndices(inst);
        const unsigned *idxs = LLVMGetIndices(inst);
        LLVMValueRef cur = vmap_get(vm, LLVMGetOperand(inst, 0));
        for (unsigned k = 0; k < ni; ++k)
            cur = LLVMBuildExtractValue(b, cur, idxs[k], "");
        return cur;
    }
    if (op == LLVMInsertValue) {
        unsigned ni = LLVMGetNumIndices(inst);
        const unsigned *idxs = LLVMGetIndices(inst);
        LLVMValueRef agg = vmap_get(vm, LLVMGetOperand(inst, 0));
        LLVMValueRef val = vmap_get(vm, LLVMGetOperand(inst, 1));
        if (ni == 1) return LLVMBuildInsertValue(b, agg, val, idxs[0], "");
        LLVMValueRef chain[8];
        chain[0] = agg;
        for (unsigned k = 0; k + 1 < ni; ++k)
            chain[k + 1] = LLVMBuildExtractValue(b, chain[k], idxs[k], "");
        LLVMValueRef cur = val;
        for (unsigned k = ni; k > 0; --k)
            cur = LLVMBuildInsertValue(b, chain[k - 1], cur, idxs[k - 1], "");
        return cur;
    }
    if (op == LLVMExtractElement) {
        return LLVMBuildExtractElement(b, vmap_get(vm, LLVMGetOperand(inst, 0)),
                                       vmap_get(vm, LLVMGetOperand(inst, 1)), "");
    }
    if (op == LLVMInsertElement) {
        return LLVMBuildInsertElement(b, vmap_get(vm, LLVMGetOperand(inst, 0)),
                                      vmap_get(vm, LLVMGetOperand(inst, 1)),
                                      vmap_get(vm, LLVMGetOperand(inst, 2)), "");
    }
    if (op == LLVMShuffleVector) {
        return LLVMBuildShuffleVector(b, vmap_get(vm, LLVMGetOperand(inst, 0)),
                                      vmap_get(vm, LLVMGetOperand(inst, 1)),
                                      LLVMGetOperand(inst, 2), "");
    }
    if (op == LLVMFNeg) {
        LLVMValueRef r = LLVMBuildFNeg(b, vmap_get(vm, LLVMGetOperand(inst, 0)), "");
        LLVMSetFastMathFlags(r, LLVMGetFastMathFlags(inst));
        return r;
    }
    /* Casts */
    if (op >= LLVMTrunc && op <= LLVMBitCast) {
        return LLVMBuildCast(b, op, vmap_get(vm, LLVMGetOperand(inst, 0)), LLVMTypeOf(inst), "");
    }
    /* Binary ops */
    LLVMValueRef a = vmap_get(vm, LLVMGetOperand(inst, 0));
    LLVMValueRef c = vmap_get(vm, LLVMGetOperand(inst, 1));
    LLVMValueRef r = LLVMBuildBinOp(b, op, a, c, "");
    if (op == LLVMAdd || op == LLVMSub || op == LLVMMul || op == LLVMShl) {
        if (LLVMGetNSW(inst)) LLVMSetNSW(r, 1);
        if (LLVMGetNUW(inst)) LLVMSetNUW(r, 1);
    } else if (op == LLVMUDiv || op == LLVMSDiv || op == LLVMLShr || op == LLVMAShr) {
        if (LLVMGetExact(inst)) LLVMSetExact(r, 1);
    } else if (op == LLVMFAdd || op == LLVMFSub || op == LLVMFMul || op == LLVMFDiv || op == LLVMFRem) {
        LLVMSetFastMathFlags(r, LLVMGetFastMathFlags(inst));
    }
    return r;
}

static LLVMBasicBlockRef clone_fast_loop(LLVMContextRef ctx, LLVMTypeRef i1_ty,
                                         LLVMBasicBlockRef preheader, LLVMBasicBlockRef header,
                                         LLVMBasicBlockRef entry_pred_bb,
                                         LLVMBasicBlockRef *loop_bbs, uint32_t lb_count,
                                         CheckItem *checks, uint32_t check_count) {
    BBMap bm = { .count = 0 };
    for (uint32_t bi = 0; bi < lb_count; ++bi) {
        LLVMBasicBlockRef fbb = LLVMInsertBasicBlockInContext(ctx, header, "lv_fast");
        bm.entries[bm.count++] = (BBMapEntry){ loop_bbs[bi], fbb };
    }
    LLVMBasicBlockRef fast_header = bbmap_find(&bm, header);

    /* Pass 1: clone instructions (skipping proved overflow intrinsics and folding their branches).
     * Keep original header PHIs intact through Passes 1-3 so every vmap lookup matches! */
    ValMap vm = { .count = 0 };
    LLVMBuilderRef cb = LLVMCreateBuilderInContext(ctx);
    for (uint32_t bi = 0; bi < lb_count; ++bi) {
        LLVMBasicBlockRef obb = loop_bbs[bi];
        LLVMBasicBlockRef fbb = bm.entries[bi].mapped;
        LLVMPositionBuilderAtEnd(cb, fbb);
        for (LLVMValueRef it = LLVMGetFirstInstruction(obb); it; it = LLVMGetNextInstruction(it)) {
            int chk_i = find_check_by_inst(checks, check_count, it);
            if (chk_i >= 0) {
                if (checks[chk_i].is_grow == 0) {
                    /* Replace overflow intrinsic directly with nsw binop. */
                    LLVMValueRef lhs = vmap_get(&vm, LLVMGetOperand(it, 0));
                    LLVMValueRef rhs = vmap_get(&vm, LLVMGetOperand(it, 1));
                    LLVMValueRef r = NULL;
                    if (checks[chk_i].ov_kind == OV_SADD) r = LLVMBuildNSWAdd(cb, lhs, rhs, "lv_add");
                    else if (checks[chk_i].ov_kind == OV_SSUB) r = LLVMBuildNSWSub(cb, lhs, rhs, "lv_sub");
                    else r = LLVMBuildNSWMul(cb, lhs, rhs, "lv_mul");
                    vmap_put(&vm, checks[chk_i].ev_val, r);
                    vmap_put(&vm, checks[chk_i].ev_flag, LLVMConstInt(i1_ty, 0, 0));
                    continue;
                } else {
                    vmap_put(&vm, it, LLVMConstInt(i1_ty, 0, 0));
                    continue;
                }
            }
            if (find_check_by_ev_val(checks, check_count, it) >= 0) continue;
            int skip_flag = 0;
            for (uint32_t ci = 0; ci < check_count; ++ci) {
                if (checks[ci].is_grow == 0 && checks[ci].ev_flag == it) { skip_flag = 1; break; }
            }
            if (skip_flag) continue;

            int br_i = find_check_by_br(checks, check_count, it);
            if (br_i >= 0) {
                LLVMBasicBlockRef mcont = bbmap_find(&bm, checks[br_i].cont_bb);
                LLVMBuildBr(cb, mcont ? mcont : checks[br_i].cont_bb);
                continue;
            }
            LLVMValueRef cloned = clone_single_inst(cb, it, &vm, &bm);
            vmap_put(&vm, it, cloned);
        }
    }
    LLVMDisposeBuilder(cb);

    /* Pass 2: wire incoming edges of all cloned PHIs (fixing backedges and preheader -> entry_pred_bb). */
    for (uint32_t bi = 0; bi < lb_count; ++bi) {
        LLVMBasicBlockRef obb = loop_bbs[bi];
        for (LLVMValueRef it = LLVMGetFirstInstruction(obb);
             it && LLVMGetInstructionOpcode(it) == LLVMPHI;
             it = LLVMGetNextInstruction(it)) {
            LLVMValueRef mphi = vmap_get(&vm, it);
            if (!mphi || mphi == it) continue;
            unsigned inc = LLVMCountIncoming(it);
            for (unsigned k = 0; k < inc; ++k) {
                LLVMValueRef ov = LLVMGetIncomingValue(it, k);
                LLVMBasicBlockRef ib = LLVMGetIncomingBlock(it, k);
                LLVMValueRef mv = vmap_get(&vm, ov);
                LLVMBasicBlockRef mb = (ib == preheader) ? entry_pred_bb : bbmap_find(&bm, ib);
                if (!mb) mb = ib;
                LLVMAddIncoming(mphi, &mv, &mb, 1);
            }
        }
    }

    /* Pass 3: add fast-loop outgoing edges to any exit block PHIs outside loop_bbs. */
    for (uint32_t bi = 0; bi < lb_count; ++bi) {
        LLVMBasicBlockRef obb = loop_bbs[bi];
        LLVMBasicBlockRef fbb = bm.entries[bi].mapped;
        LLVMValueRef oterm = LLVMGetBasicBlockTerminator(obb);
        if (!oterm || LLVMGetInstructionOpcode(oterm) != LLVMBr) continue;
        unsigned nsucc = LLVMIsConditional(oterm) ? 2u : 1u;
        for (unsigned s = 0; s < nsucc; ++s) {
            LLVMBasicBlockRef succ = LLVMIsConditional(oterm)
                ? (LLVMBasicBlockRef)LLVMGetOperand(oterm, s == 0 ? 2 : 1)
                : (LLVMBasicBlockRef)LLVMGetOperand(oterm, 0);
            if (bb_in_list(loop_bbs, lb_count, succ)) continue;
            LLVMValueRef fterm = LLVMGetBasicBlockTerminator(fbb);
            int fast_edges_to_succ = 0;
            if (fterm && LLVMGetInstructionOpcode(fterm) == LLVMBr) {
                unsigned fns = LLVMIsConditional(fterm) ? 2u : 1u;
                for (unsigned fs = 0; fs < fns; ++fs) {
                    LLVMBasicBlockRef fsucc = LLVMIsConditional(fterm)
                        ? (LLVMBasicBlockRef)LLVMGetOperand(fterm, fs == 0 ? 2 : 1)
                        : (LLVMBasicBlockRef)LLVMGetOperand(fterm, 0);
                    if (fsucc == succ) fast_edges_to_succ = 1;
                }
            }
            if (!fast_edges_to_succ) continue;
            for (LLVMValueRef phi = LLVMGetFirstInstruction(succ);
                 phi && LLVMGetInstructionOpcode(phi) == LLVMPHI;
                 phi = LLVMGetNextInstruction(phi)) {
                unsigned inc = LLVMCountIncoming(phi);
                for (unsigned k = 0; k < inc; ++k) {
                    if (LLVMGetIncomingBlock(phi, k) == obb) {
                        LLVMValueRef mv = vmap_get(&vm, LLVMGetIncomingValue(phi, k));
                        LLVMAddIncoming(phi, &mv, &fbb, 1);
                    }
                }
            }
        }
    }
    return fast_header;
}

static int try_version_loop(LLVMContextRef ctx, LLVMModuleRef mod, LLVMValueRef fn,
                            LLVMBasicBlockRef preheader, LLVMBasicBlockRef header,
                            LLVMBasicBlockRef latch, LLVMBasicBlockRef *loop_bbs,
                            uint32_t lb_count) {
    /* Sanity checks: preheader ends with uncond br to header; all instructions cloneable;
     * no phis in loop_bbs\{header} reference preheader; no calls with > 32 args or > 16 GEP indices. */
    LLVMValueRef pterm = LLVMGetBasicBlockTerminator(preheader);
    if (!pterm || LLVMGetInstructionOpcode(pterm) != LLVMBr || LLVMIsConditional(pterm)) return 0;
    if ((LLVMBasicBlockRef)LLVMGetOperand(pterm, 0) != header) return 0;

    for (uint32_t bi = 0; bi < lb_count; ++bi) {
        LLVMBasicBlockRef bb = loop_bbs[bi];
        for (LLVMValueRef it = LLVMGetFirstInstruction(bb); it; it = LLVMGetNextInstruction(it)) {
            if (!is_cloneable_inst(it)) return 0;
            LLVMOpcode op = LLVMGetInstructionOpcode(it);
            if (op == LLVMCall && LLVMGetNumArgOperands(it) > 32) return 0;
            if (op == LLVMGetElementPtr && LLVMGetNumOperands(it) > 17) return 0;
            if (op == LLVMExtractValue && (LLVMGetNumIndices(it) == 0 || LLVMGetNumIndices(it) > 8)) return 0;
            if (op == LLVMInsertValue && (LLVMGetNumIndices(it) == 0 || LLVMGetNumIndices(it) > 8)) return 0;
            if (op == LLVMPHI && bb != header) {
                unsigned inc = LLVMCountIncoming(it);
                for (unsigned k = 0; k < inc; ++k) {
                    if (LLVMGetIncomingBlock(it, k) == preheader) return 0;
                }
            }
            /* Require strict LCSSA: every use outside loop_bbs MUST be a PHI in an immediate exit block. */
            if (LLVMGetTypeKind(LLVMTypeOf(it)) != LLVMVoidTypeKind) {
                for (LLVMUseRef u = LLVMGetFirstUse(it); u; u = LLVMGetNextUse(u)) {
                    LLVMValueRef usr = LLVMGetUser(u);
                    if (!LLVMIsAInstruction(usr)) continue;
                    LLVMBasicBlockRef ubb = LLVMGetInstructionParent(usr);
                    if (bb_in_list(loop_bbs, lb_count, ubb)) continue;
                    if (LLVMGetInstructionOpcode(usr) != LLVMPHI) return 0;
                    int ok_edge = 0;
                    unsigned uinc = LLVMCountIncoming(usr);
                    for (unsigned k = 0; k < uinc; ++k) {
                        if (LLVMGetIncomingValue(usr, k) == it &&
                            bb_in_list(loop_bbs, lb_count, LLVMGetIncomingBlock(usr, k))) {
                            ok_edge = 1;
                            break;
                        }
                    }
                    if (!ok_edge) return 0;
                }
            }
        }
    }

    LoopCtx lc;
    memset(&lc, 0, sizeof(lc));
    lc.ctx = ctx;
    lc.mod = mod;
    lc.fn = fn;
    lc.i1_ty = LLVMInt1TypeInContext(ctx);
    lc.i64_ty = LLVMInt64TypeInContext(ctx);
    lc.preheader = preheader;
    lc.header = header;
    lc.latch = latch;
    lc.loop_bbs = loop_bbs;
    lc.lb_count = lb_count;

    LLVMValueRef iv = NULL, init = NULL, limit = NULL;
    int64_t step = 0;
    int is_unsigned = 0, is_inclusive = 0;
    if (!find_counted_iv(&lc, &iv, &init, &step, &limit, &is_unsigned, &is_inclusive))
        return 0;

    /* Collect candidate overflow checks and vec_grow checks inside loop. */
    CheckItem cand[LV_MAX_CHECKS];
    uint32_t cand_count = 0;
    for (uint32_t bi = 0; bi < lb_count && cand_count < LV_MAX_CHECKS; ++bi) {
        LLVMBasicBlockRef bb = loop_bbs[bi];
        for (LLVMValueRef it = LLVMGetFirstInstruction(bb); it && cand_count < LV_MAX_CHECKS;
             it = LLVMGetNextInstruction(it)) {
            OvKind ok = classify_ov_intrinsic(it);
            if (ok != OV_NONE) {
                LLVMValueRef ev0 = NULL, ev1 = NULL, br = NULL;
                LLVMBasicBlockRef cont = NULL;
                if (find_ov_users(it, &ev0, &ev1, &br, &cont)) {
                    cand[cand_count++] = (CheckItem){
                        .is_grow = 0, .inst = it, .ov_kind = ok,
                        .ev_val = ev0, .ev_flag = ev1, .br_inst = br, .cont_bb = cont
                    };
                }
                continue;
            }
            LLVMValueRef glp = NULL, gci = NULL, gbr = NULL;
            LLVMBasicBlockRef gcont = NULL;
            if (match_vec_grow_check(it, preheader, latch, loop_bbs, lb_count,
                                     &glp, &gci, &gbr, &gcont)) {
                cand[cand_count++] = (CheckItem){
                    .is_grow = 1, .inst = it, .br_inst = gbr, .cont_bb = gcont,
                    .grow_len_phi = glp, .grow_cap_inv = gci
                };
                continue;
            }
            LLVMValueRef tv = NULL, trhs = NULL, tbr = NULL;
            LLVMIntPredicate tpred = LLVMIntEQ;
            LLVMBasicBlockRef tcont = NULL;
            if (match_iv_icmp_trap(it, preheader, latch, loop_bbs, lb_count,
                                   &tv, &tpred, &trhs, &tbr, &tcont)) {
                cand[cand_count++] = (CheckItem){
                    .is_grow = 2, .inst = it, .br_inst = tbr, .cont_bb = tcont,
                    .trap_val = tv, .trap_pred = tpred, .trap_rhs = trhs
                };
            }
        }
    }
    if (cand_count == 0) return 0;

    /* Build temporary guard block before preheader's branch. */
    LLVMBasicBlockRef guard_bb = LLVMInsertBasicBlockInContext(ctx, header, "lv_guard");
    lc.gb = LLVMCreateBuilderInContext(ctx);
    LLVMPositionBuilderAtEnd(lc.gb, guard_bb);
    lc.guard_ok = LLVMConstInt(lc.i1_ty, 1, 0);
    lc.iv_phi = iv;
    lc.iv_step = step;

    /* Compute exact max_iters = trips - 1 >= 0 under guard_ok. */
    if (step == 1) {
        LLVMIntPredicate cmp_p = is_inclusive
            ? (is_unsigned ? LLVMIntULE : LLVMIntSLE)
            : (is_unsigned ? LLVMIntULT : LLVMIntSLT);
        guard_and(&lc, LLVMBuildICmp(lc.gb, cmp_p, init, limit, "lv_ord"));
        LLVMValueRef diff = LLVMBuildSub(lc.gb, limit, init, "lv_diff");
        LLVMValueRef max_diff = is_inclusive
            ? LLVMConstInt(lc.i64_ty, (uint64_t)INT64_MAX - 1ULL, 0)
            : LLVMConstInt(lc.i64_ty, (uint64_t)INT64_MAX, 0);
        guard_and(&lc, LLVMBuildICmp(lc.gb, LLVMIntULE, diff, max_diff, "lv_dfit"));
        lc.max_iters = is_inclusive
            ? diff
            : LLVMBuildSub(lc.gb, diff, LLVMConstInt(lc.i64_ty, 1, 0), "lv_mi");
    } else { /* step == -1 */
        LLVMIntPredicate cmp_p = is_inclusive
            ? (is_unsigned ? LLVMIntUGE : LLVMIntSGE)
            : (is_unsigned ? LLVMIntUGT : LLVMIntSGT);
        guard_and(&lc, LLVMBuildICmp(lc.gb, cmp_p, init, limit, "lv_ord"));
        LLVMValueRef diff = LLVMBuildSub(lc.gb, init, limit, "lv_diff");
        LLVMValueRef max_diff = is_inclusive
            ? LLVMConstInt(lc.i64_ty, (uint64_t)INT64_MAX - 1ULL, 0)
            : LLVMConstInt(lc.i64_ty, (uint64_t)INT64_MAX, 0);
        guard_and(&lc, LLVMBuildICmp(lc.gb, LLVMIntULE, diff, max_diff, "lv_dfit"));
        lc.max_iters = is_inclusive
            ? diff
            : LLVMBuildSub(lc.gb, diff, LLVMConstInt(lc.i64_ty, 1, 0), "lv_mi");
    }

    /* Pass A: prove overflow and IV-trap checks independently of vec capacity. */
    CheckItem ov_checks[LV_MAX_CHECKS];
    uint32_t ov_count = 0;
    for (uint32_t ci = 0; ci < cand_count; ++ci) {
        if (cand[ci].is_grow == 0) {
            LLVMValueRef saved_ok = lc.guard_ok;
            uint32_t saved_memo = lc.memo_count;
            LLVMValueRef lo = NULL, hi = NULL;
            if (compute_val_range(&lc, cand[ci].ev_val, 0, &lo, &hi)) {
                ov_checks[ov_count++] = cand[ci];
            } else {
                lc.guard_ok = saved_ok;
                lc.memo_count = saved_memo;
            }
        } else if (cand[ci].is_grow == 2) {
            LLVMValueRef saved_ok = lc.guard_ok;
            uint32_t saved_memo = lc.memo_count;
            LLVMValueRef lo = NULL, hi = NULL;
            if (compute_val_range(&lc, cand[ci].trap_val, 0, &lo, &hi)) {
                LLVMValueRef c = cand[ci].trap_rhs;
                LLVMValueRef safe = NULL;
                switch (cand[ci].trap_pred) {
                case LLVMIntEQ:
                    safe = LLVMBuildOr(lc.gb,
                        LLVMBuildICmp(lc.gb, LLVMIntSLT, c, lo, ""),
                        LLVMBuildICmp(lc.gb, LLVMIntSGT, c, hi, ""), "lv_ne");
                    break;
                case LLVMIntSGT: safe = LLVMBuildICmp(lc.gb, LLVMIntSLE, hi, c, "lv_sle"); break;
                case LLVMIntSGE: safe = LLVMBuildICmp(lc.gb, LLVMIntSLT, hi, c, "lv_slt"); break;
                case LLVMIntSLT: safe = LLVMBuildICmp(lc.gb, LLVMIntSGE, lo, c, "lv_sge"); break;
                case LLVMIntSLE: safe = LLVMBuildICmp(lc.gb, LLVMIntSGT, lo, c, "lv_sgt"); break;
                case LLVMIntUGT:
                    safe = LLVMBuildAnd(lc.gb,
                        LLVMBuildICmp(lc.gb, LLVMIntSGE, lo, LLVMConstNull(lc.i64_ty), ""),
                        LLVMBuildICmp(lc.gb, LLVMIntULE, hi, c, ""), "lv_ule");
                    break;
                case LLVMIntUGE:
                    safe = LLVMBuildAnd(lc.gb,
                        LLVMBuildICmp(lc.gb, LLVMIntSGE, lo, LLVMConstNull(lc.i64_ty), ""),
                        LLVMBuildICmp(lc.gb, LLVMIntULT, hi, c, ""), "lv_ult");
                    break;
                default: break;
                }
                if (safe) {
                    guard_and(&lc, safe);
                    ov_checks[ov_count++] = cand[ci];
                } else {
                    lc.guard_ok = saved_ok;
                    lc.memo_count = saved_memo;
                }
            } else {
                lc.guard_ok = saved_ok;
                lc.memo_count = saved_memo;
            }
        }
    }
    LLVMValueRef ov_guard_ok = lc.guard_ok;

    /* Pass B: check vec_grow capacity predicates separately so unreserved growing loops
     * still enter an overflow-check-free loop (keeping vec_grow intact). */
    CheckItem grow_checks[LV_MAX_CHECKS];
    uint32_t grow_count = 0;
    LLVMBasicBlockRef guard_grow_bb = NULL;
    LLVMValueRef grow_guard_ok = LLVMConstInt(lc.i1_ty, 1, 0);
    for (uint32_t ci = 0; ci < cand_count; ++ci) {
        if (cand[ci].is_grow != 1) continue;
        LLVMValueRef len0 = NULL, next_len = NULL;
        int64_t lstep = 0;
        if (match_affine_phi(cand[ci].grow_len_phi, preheader, latch, &len0, &next_len, &lstep) &&
            lstep == 1) {
            if (ov_count > 0 && !guard_grow_bb) {
                guard_grow_bb = LLVMInsertBasicBlockInContext(ctx, header, "lv_guard_grow");
                LLVMPositionBuilderAtEnd(lc.gb, guard_grow_bb);
                lc.guard_ok = LLVMConstInt(lc.i1_ty, 1, 0);
            }
            LLVMValueRef cap = cand[ci].grow_cap_inv;
            LLVMValueRef has_room = LLVMBuildICmp(lc.gb, LLVMIntULT, len0, cap, "lv_room");
            LLVMValueRef avail = LLVMBuildSub(lc.gb, cap, len0, "lv_avail");
            LLVMValueRef fits = LLVMBuildICmp(lc.gb, LLVMIntULT, lc.max_iters, avail, "lv_gfit");
            guard_and(&lc, has_room);
            guard_and(&lc, fits);
            grow_checks[grow_count++] = cand[ci];
        }
    }
    if (grow_count > 0) grow_guard_ok = lc.guard_ok;

    if (ov_count == 0 && grow_count == 0) {
        LLVMDisposeBuilder(lc.gb);
        if (guard_grow_bb) LLVMDeleteBasicBlock(guard_grow_bb);
        LLVMDeleteBasicBlock(guard_bb);
        return 0;
    }

    /* Redirect preheader -> guard_bb. */
    LLVMSetOperand(pterm, 0, (LLVMValueRef)guard_bb);

    if (ov_count > 0 && grow_count > 0) {
        /* 2-tier dispatch:
         *   guard_bb:      if (ov_guard_ok)   -> guard_grow_bb else -> header (ov + grow)
         *   guard_grow_bb: if (grow_guard_ok) -> fast_all      else -> fast_ov (grow only) */
        CheckItem all_checks[LV_MAX_CHECKS];
        uint32_t all_count = 0;
        for (uint32_t i = 0; i < ov_count && all_count < LV_MAX_CHECKS; ++i)
            all_checks[all_count++] = ov_checks[i];
        for (uint32_t i = 0; i < grow_count && all_count < LV_MAX_CHECKS; ++i)
            all_checks[all_count++] = grow_checks[i];
        LLVMPositionBuilderAtEnd(lc.gb, guard_bb);
        LLVMBuildCondBr(lc.gb, ov_guard_ok, guard_grow_bb, header);
        LLVMBasicBlockRef fast_all = clone_fast_loop(
            ctx, lc.i1_ty, preheader, header, guard_grow_bb, loop_bbs, lb_count, all_checks, all_count);
        LLVMBasicBlockRef fast_ov = clone_fast_loop(
            ctx, lc.i1_ty, preheader, header, guard_grow_bb, loop_bbs, lb_count, ov_checks, ov_count);
        LLVMPositionBuilderAtEnd(lc.gb, guard_grow_bb);
        LLVMBuildCondBr(lc.gb, grow_guard_ok, fast_all, fast_ov);
    } else if (ov_count > 0) {
        LLVMBasicBlockRef fast_ov = clone_fast_loop(
            ctx, lc.i1_ty, preheader, header, guard_bb, loop_bbs, lb_count, ov_checks, ov_count);
        LLVMPositionBuilderAtEnd(lc.gb, guard_bb);
        LLVMBuildCondBr(lc.gb, ov_guard_ok, fast_ov, header);
    } else {
        LLVMBasicBlockRef fast_grow = clone_fast_loop(
            ctx, lc.i1_ty, preheader, header, guard_bb, loop_bbs, lb_count, grow_checks, grow_count);
        LLVMPositionBuilderAtEnd(lc.gb, guard_bb);
        LLVMBuildCondBr(lc.gb, grow_guard_ok, fast_grow, header);
    }
    LLVMDisposeBuilder(lc.gb);

    /* Pass 4: rebuild original header PHIs so their entry edge names guard_bb instead of preheader.
     * Note: fast-loop blocks never reference original header PHIs (Pass 1 mapped them all via vm). */
    {
        LLVMValueRef phis[128];
        uint32_t phi_cnt = 0;
        for (LLVMValueRef phi = LLVMGetFirstInstruction(header);
             phi && LLVMGetInstructionOpcode(phi) == LLVMPHI && phi_cnt < 128;
             phi = LLVMGetNextInstruction(phi)) {
            phis[phi_cnt++] = phi;
        }
        LLVMBuilderRef pb = LLVMCreateBuilderInContext(ctx);
        for (uint32_t pi = 0; pi < phi_cnt; ++pi) {
            LLVMValueRef old_p = phis[pi];
            LLVMPositionBuilderBefore(pb, old_p);
            LLVMValueRef new_p = LLVMBuildPhi(pb, LLVMTypeOf(old_p), "lv_sp");
            unsigned inc = LLVMCountIncoming(old_p);
            for (unsigned k = 0; k < inc; ++k) {
                LLVMValueRef iv_k = LLVMGetIncomingValue(old_p, k);
                LLVMBasicBlockRef ib_k = LLVMGetIncomingBlock(old_p, k);
                if (ib_k == preheader) ib_k = guard_bb;
                LLVMAddIncoming(new_p, &iv_k, &ib_k, 1);
            }
            LLVMReplaceAllUsesWith(old_p, new_p);
            LLVMInstructionEraseFromParent(old_p);
        }
        LLVMDisposeBuilder(pb);
    }
    return 1;
}

static int version_function_loops_once(LLVMContextRef ctx, LLVMModuleRef mod, LLVMValueRef fn,
                                       LLVMBasicBlockRef *skip_headers, uint32_t *skip_cnt) {
    if (fn_is_excluded(fn)) return 0;
    uint32_t nb = LLVMCountBasicBlocks(fn);
    LLVMBasicBlockRef *bbs = calloc(nb, sizeof(LLVMBasicBlockRef));
    if (!bbs) return 0;
    LLVMGetBasicBlocks(fn, bbs);

    /* Build predecessor lists. */
    uint32_t *pred_cnt = calloc(nb, sizeof(uint32_t));
    uint32_t **preds = calloc(nb, sizeof(uint32_t *));
    if (!pred_cnt || !preds) { free(bbs); free(pred_cnt); free(preds); return 0; }
    for (uint32_t i = 0; i < nb; ++i) {
        LLVMValueRef term = LLVMGetBasicBlockTerminator(bbs[i]);
        if (!term) continue;
        unsigned ns = LLVMGetNumSuccessors(term);
        for (unsigned s = 0; s < ns; ++s) {
            int si = bb_index(bbs, nb, LLVMGetSuccessor(term, s));
            if (si >= 0) pred_cnt[si]++;
        }
    }
    for (uint32_t i = 0; i < nb; ++i) {
        if (pred_cnt[i]) preds[i] = calloc(pred_cnt[i], sizeof(uint32_t));
        pred_cnt[i] = 0;
    }
    for (uint32_t i = 0; i < nb; ++i) {
        LLVMValueRef term = LLVMGetBasicBlockTerminator(bbs[i]);
        if (!term) continue;
        unsigned ns = LLVMGetNumSuccessors(term);
        for (unsigned s = 0; s < ns; ++s) {
            int si = bb_index(bbs, nb, LLVMGetSuccessor(term, s));
            if (si >= 0) preds[si][pred_cnt[si]++] = i;
        }
    }

    /* Simple bitset dominators (nb <= 512 -> 8 x uint64_t). */
    uint64_t dom[LV_MAX_BLOCKS][LV_DOM_WORDS];
    for (uint32_t i = 0; i < nb; ++i) {
        for (int w = 0; w < (int)LV_DOM_WORDS; ++w) dom[i][w] = (i == 0) ? 0ULL : ~0ULL;
        dom[i][i >> 6] |= (1ULL << (i & 63));
    }
    for (int iter = 0; iter < 64; ++iter) {
        int changed = 0;
        for (uint32_t i = 1; i < nb; ++i) {
            if (pred_cnt[i] == 0) continue;
            uint64_t nd[LV_DOM_WORDS];
            for (int w = 0; w < (int)LV_DOM_WORDS; ++w) nd[w] = ~0ULL;
            for (uint32_t p = 0; p < pred_cnt[i]; ++p) {
                uint32_t pi = preds[i][p];
                for (int w = 0; w < (int)LV_DOM_WORDS; ++w) nd[w] &= dom[pi][w];
            }
            nd[i >> 6] |= (1ULL << (i & 63));
            for (int w = 0; w < (int)LV_DOM_WORDS; ++w) {
                if (nd[w] != dom[i][w]) { dom[i][w] = nd[w]; changed = 1; }
            }
        }
        if (!changed) break;
    }

    int did_change = 0;
    for (uint32_t hi = 0; hi < nb; ++hi) {
        if (bb_in_list(skip_headers, *skip_cnt, bbs[hi])) continue;
        const char *hname = LLVMGetBasicBlockName(bbs[hi]);
        if (hname && strncmp(hname, "lv_", 3) == 0) continue;
        uint32_t latches = 0, pre_cnt = 0;
        uint32_t latch_i = 0, pre_i = 0;
        for (uint32_t p = 0; p < pred_cnt[hi]; ++p) {
            uint32_t pi = preds[hi][p];
            if ((dom[pi][hi >> 6] >> (hi & 63)) & 1ULL) { latches++; latch_i = pi; }
            else { pre_cnt++; pre_i = pi; }
        }
        if (latches != 1 || pre_cnt != 1) continue;
        uint8_t in_loop[LV_MAX_BLOCKS];
        memset(in_loop, 0, nb);
        uint32_t stack[LV_MAX_LOOP_BLKS];
        uint32_t sp = 0;
        in_loop[hi] = 1;
        LLVMBasicBlockRef lblks[LV_MAX_LOOP_BLKS];
        uint32_t lcnt = 0;
        lblks[lcnt++] = bbs[hi];
        if (latch_i != hi) {
            in_loop[latch_i] = 1;
            stack[sp++] = latch_i;
            lblks[lcnt++] = bbs[latch_i];
        }
        int overflow = 0;
        while (sp > 0 && !overflow) {
            uint32_t cur = stack[--sp];
            for (uint32_t p = 0; p < pred_cnt[cur]; ++p) {
                uint32_t pi = preds[cur][p];
                if (!in_loop[pi]) {
                    if (lcnt >= LV_MAX_LOOP_BLKS) { overflow = 1; break; }
                    in_loop[pi] = 1;
                    stack[sp++] = pi;
                    lblks[lcnt++] = bbs[pi];
                }
            }
        }
        if (overflow) continue;
        int bad = 0;
        for (uint32_t k = 0; k < lcnt; ++k) {
            int bi = bb_index(bbs, nb, lblks[k]);
            if (bi < 0 || !((dom[bi][hi >> 6] >> (hi & 63)) & 1ULL)) { bad = 1; break; }
            if ((uint32_t)bi != hi) {
                LLVMValueRef t = LLVMGetBasicBlockTerminator(bbs[bi]);
                if (t) {
                    unsigned ns = LLVMGetNumSuccessors(t);
                    for (unsigned s = 0; s < ns; ++s) {
                        int si = bb_index(bbs, nb, LLVMGetSuccessor(t, s));
                        if (si >= 0 && in_loop[si] && (uint32_t)si != hi &&
                            ((dom[bi][si >> 6] >> (si & 63)) & 1ULL)) {
                            bad = 1;
                            break;
                        }
                    }
                }
            }
            if (bad) break;
        }
        if (bad) continue;
        /* Order loop blocks in RPO from header so every defining block precedes its uses
         * (for acyclic intra-loop edges; PHIs are wired in Pass 2). */
        LLVMBasicBlockRef rpo_blks[LV_MAX_LOOP_BLKS];
        uint8_t vis[LV_MAX_BLOCKS];
        memset(vis, 0, nb);
        uint32_t post_stack[LV_MAX_LOOP_BLKS];
        uint32_t post_succ[LV_MAX_LOOP_BLKS];
        uint32_t post_out[LV_MAX_LOOP_BLKS];
        uint32_t po_cnt = 0;
        int dfs_sp = 0;
        post_stack[0] = hi;
        post_succ[0] = 0;
        vis[hi] = 1;
        while (dfs_sp >= 0) {
            uint32_t u = post_stack[dfs_sp];
            LLVMValueRef ut = LLVMGetBasicBlockTerminator(bbs[u]);
            unsigned ns = ut ? LLVMGetNumSuccessors(ut) : 0;
            int pushed = 0;
            while (post_succ[dfs_sp] < ns) {
                int v = bb_index(bbs, nb, LLVMGetSuccessor(ut, post_succ[dfs_sp]++));
                if (v >= 0 && in_loop[v] && !vis[v]) {
                    vis[v] = 1;
                    dfs_sp++;
                    post_stack[dfs_sp] = (uint32_t)v;
                    post_succ[dfs_sp] = 0;
                    pushed = 1;
                    break;
                }
            }
            if (!pushed) {
                post_out[po_cnt++] = u;
                dfs_sp--;
            }
        }
        uint32_t rpo_cnt = 0;
        for (int k = (int)po_cnt - 1; k >= 0; --k) rpo_blks[rpo_cnt++] = bbs[post_out[k]];
        if (rpo_cnt != lcnt) continue;
        memcpy(lblks, rpo_blks, sizeof(LLVMBasicBlockRef) * lcnt);

        if (*skip_cnt < LV_MAX_LOOPS * 2) skip_headers[(*skip_cnt)++] = bbs[hi];
        if (try_version_loop(ctx, mod, fn, bbs[pre_i], bbs[hi], bbs[latch_i], lblks, lcnt)) {
            did_change = 1;
            break; /* Recompute CFG/dominators fresh before touching another loop. */
        }
    }

    for (uint32_t i = 0; i < nb; ++i) free(preds[i]);
    free(preds);
    free(pred_cnt);
    free(bbs);
    return did_change;
}

static void version_function_loops(LLVMContextRef ctx, LLVMModuleRef mod, LLVMValueRef fn) {
    LLVMBasicBlockRef skip_headers[LV_MAX_LOOPS * 2];
    uint32_t skip_cnt = 0;
    for (unsigned pass = 0; pass < LV_MAX_LOOPS; ++pass) {
        if (!version_function_loops_once(ctx, mod, fn, skip_headers, &skip_cnt)) break;
    }
}

static int annotate_periodic_unroll_loops(LLVMContextRef ctx, LLVMValueRef fn) {
    unsigned loop_md_kind = LLVMGetMDKindIDInContext(ctx, "llvm.loop", 9);
    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx);
    int changed = 0;
    for (LLVMBasicBlockRef hdr = LLVMGetFirstBasicBlock(fn); hdr; hdr = LLVMGetNextBasicBlock(hdr)) {
        LLVMValueRef hterm = LLVMGetBasicBlockTerminator(hdr);
        if (!hterm || LLVMGetInstructionOpcode(hterm) != LLVMSwitch) continue;
        LLVMValueRef sw_cond = LLVMGetOperand(hterm, 0);
        if (!sw_cond || !LLVMIsAInstruction(sw_cond) ||
            LLVMGetInstructionOpcode(sw_cond) != LLVMAnd) continue;
        LLVMValueRef op0 = LLVMGetOperand(sw_cond, 0), op1 = LLVMGetOperand(sw_cond, 1);
        LLVMValueRef phi = NULL, cv = NULL;
        if (LLVMIsAInstruction(op0) && LLVMGetInstructionOpcode(op0) == LLVMPHI && LLVMIsAConstantInt(op1)) {
            phi = op0; cv = op1;
        } else if (LLVMIsAInstruction(op1) && LLVMGetInstructionOpcode(op1) == LLVMPHI && LLVMIsAConstantInt(op0)) {
            phi = op1; cv = op0;
        }
        if (!phi || LLVMGetInstructionParent(phi) != hdr || LLVMCountIncoming(phi) != 2) continue;
        uint64_t mask = LLVMConstIntGetZExtValue(cv);
        if (mask != 1 && mask != 3 && mask != 7) continue;
        unsigned period = (unsigned)(mask + 1u);

        LLVMBasicBlockRef b0 = LLVMGetIncomingBlock(phi, 0);
        LLVMBasicBlockRef b1 = LLVMGetIncomingBlock(phi, 1);
        LLVMBasicBlockRef pre = NULL, latch = NULL;
        LLVMValueRef init = NULL, next = NULL;
        int64_t step = 0;
        if (match_affine_phi(phi, b0, b1, &init, &next, &step) && (step == 1 || step == -1)) {
            pre = b0; latch = b1;
        } else if (match_affine_phi(phi, b1, b0, &init, &next, &step) && (step == 1 || step == -1)) {
            pre = b1; latch = b0;
        }
        if (!pre || !latch) continue;
        LLVMValueRef lterm = LLVMGetBasicBlockTerminator(latch);
        if (!lterm || LLVMGetInstructionOpcode(lterm) != LLVMBr) continue;
        if (LLVMGetMetadata(lterm, loop_md_kind)) continue;
        int goes_to_hdr = 0;
        for (unsigned s = 0; s < LLVMGetNumSuccessors(lterm); ++s)
            if (LLVMGetSuccessor(lterm, s) == hdr) goes_to_hdr = 1;
        if (!goes_to_hdr) continue;

        unsigned total_insts = 0;
        int ok = 1;
        unsigned nsucc = LLVMGetNumSuccessors(hterm);
        if (nsucc > 16) continue;
        for (LLVMValueRef in = LLVMGetFirstInstruction(hdr); in; in = LLVMGetNextInstruction(in)) total_insts++;
        for (LLVMValueRef in = LLVMGetFirstInstruction(latch); in; in = LLVMGetNextInstruction(in)) total_insts++;
        for (unsigned s = 0; s < nsucc && ok; ++s) {
            LLVMBasicBlockRef arm = LLVMGetSuccessor(hterm, s);
            if (arm == latch) continue;
            LLVMValueRef at = LLVMGetBasicBlockTerminator(arm);
            if (s == 0 && at && LLVMGetInstructionOpcode(at) == LLVMUnreachable) continue;
            if (!at || LLVMGetInstructionOpcode(at) != LLVMBr || LLVMGetNumSuccessors(at) != 1 ||
                LLVMGetSuccessor(at, 0) != latch) {
                ok = 0; break;
            }
            for (LLVMValueRef in = LLVMGetFirstInstruction(arm); in; in = LLVMGetNextInstruction(in)) {
                total_insts++;
                if (LLVMGetInstructionOpcode(in) == LLVMCall) { ok = 0; break; }
            }
        }
        if (!ok || total_insts > 64) continue;

        LLVMMetadataRef name_md = LLVMMDStringInContext2(ctx, "llvm.loop.unroll.count", 22);
        LLVMValueRef cnt_val = LLVMConstInt(i32_ty, period, 0);
        LLVMMetadataRef cnt_md = LLVMValueAsMetadata(cnt_val);
        LLVMMetadataRef pair[2] = { name_md, cnt_md };
        LLVMMetadataRef opt_node = LLVMMDNodeInContext2(ctx, pair, 2);
        LLVMMetadataRef tmp = LLVMTemporaryMDNode(ctx, NULL, 0);
        LLVMMetadataRef loop_items[2] = { tmp, opt_node };
        LLVMMetadataRef loop_node = LLVMMDNodeInContext2(ctx, loop_items, 2);
        LLVMMetadataReplaceAllUsesWith(tmp, loop_node);
        LLVMSetMetadata(lterm, loop_md_kind, LLVMMetadataAsValue(ctx, loop_node));
        changed = 1;
    }
    return changed;
}

static int is_value_from_elem_base(LLVMValueRef ptr, LLVMValueRef base, uint64_t elem_bytes, LLVMValueRef idx) {
    if (!ptr || LLVMGetInstructionOpcode(ptr) != LLVMGetElementPtr) return 0;
    if (LLVMGetNumOperands(ptr) != 2) return 0;
    if (LLVMGetOperand(ptr, 1) != idx) return 0;
    LLVMValueRef op0 = LLVMGetOperand(ptr, 0);
    if (elem_bytes == 0) return op0 == base;
    if (!LLVMIsAInstruction(op0) || LLVMGetInstructionOpcode(op0) != LLVMGetElementPtr) return 0;
    if (LLVMGetNumOperands(op0) != 2) return 0;
    if (LLVMGetOperand(op0, 0) != base) return 0;
    LLVMValueRef off = LLVMGetOperand(op0, 1);
    if (!LLVMIsAConstantInt(off)) return 0;
    LLVMTypeRef src_ty = LLVMGetGEPSourceElementType(op0);
    if (LLVMGetTypeKind(src_ty) != LLVMIntegerTypeKind) return 0;
    uint64_t stride = LLVMGetIntTypeWidth(src_ty) / 8u;
    return stride * (uint64_t)LLVMConstIntGetZExtValue(off) == elem_bytes;
}

static int match_zext_load_from_idx(LLVMValueRef zval, LLVMValueRef *base_out,
                                    uint64_t *ebytes_out, LLVMTypeRef *elem_ty_out,
                                    LLVMValueRef idx, int is_lane1,
                                    LLVMValueRef expected_base,
                                    LLVMTypeRef expected_elem_ty) {
    if (!zval || !LLVMIsAInstruction(zval) || LLVMGetInstructionOpcode(zval) != LLVMZExt) return 0;
    if (LLVMGetTypeKind(LLVMTypeOf(zval)) != LLVMIntegerTypeKind ||
        LLVMGetIntTypeWidth(LLVMTypeOf(zval)) != 64) return 0;
    LLVMValueRef ld = LLVMGetOperand(zval, 0);
    if (!ld || !LLVMIsAInstruction(ld) || LLVMGetInstructionOpcode(ld) != LLVMLoad) return 0;
    if (LLVMGetVolatile(ld) || LLVMGetOrdering(ld) != LLVMAtomicOrderingNotAtomic) return 0;
    LLVMTypeRef ety = LLVMTypeOf(ld);
    if (LLVMGetTypeKind(ety) != LLVMIntegerTypeKind) return 0;
    unsigned ew = LLVMGetIntTypeWidth(ety);
    if (ew != 8 && ew != 16) return 0;
    if (expected_elem_ty && ety != expected_elem_ty) return 0;
    uint64_t eb = ew / 8u;
    LLVMValueRef ptr = LLVMGetOperand(ld, 0);
    if (!ptr || !LLVMIsAInstruction(ptr) || LLVMGetInstructionOpcode(ptr) != LLVMGetElementPtr) return 0;
    if (LLVMGetNumOperands(ptr) != 2) return 0;
    LLVMTypeRef gty = LLVMGetGEPSourceElementType(ptr);
    if (gty != ety) return 0;
    if (!is_lane1) {
        if (LLVMGetOperand(ptr, 1) != idx) return 0;
        LLVMValueRef b = LLVMGetOperand(ptr, 0);
        if (expected_base && b != expected_base) return 0;
        *base_out = b;
        *ebytes_out = eb;
        *elem_ty_out = ety;
        return 1;
    }
    if (is_value_from_elem_base(ptr, expected_base, eb, idx)) {
        *base_out = expected_base;
        *ebytes_out = eb;
        *elem_ty_out = ety;
        return 1;
    }
    /* Also allow gep elem_ty, base, (idx | 1) or (idx + 1). */
    LLVMValueRef op0 = LLVMGetOperand(ptr, 0);
    LLVMValueRef op1 = LLVMGetOperand(ptr, 1);
    if (op0 == expected_base && LLVMIsAInstruction(op1)) {
        LLVMOpcode opc = LLVMGetInstructionOpcode(op1);
        if ((opc == LLVMAdd || opc == LLVMOr) &&
            ((LLVMGetOperand(op1, 0) == idx && LLVMIsAConstantInt(LLVMGetOperand(op1, 1)) &&
              LLVMConstIntGetZExtValue(LLVMGetOperand(op1, 1)) == 1) ||
             (LLVMGetOperand(op1, 1) == idx && LLVMIsAConstantInt(LLVMGetOperand(op1, 0)) &&
              LLVMConstIntGetZExtValue(LLVMGetOperand(op1, 0)) == 1))) {
            *base_out = expected_base;
            *ebytes_out = eb;
            *elem_ty_out = ety;
            return 1;
        }
    }
    return 0;
}

static int bb_unique_pred(LLVMBasicBlockRef target, LLVMBasicBlockRef expected) {
    int saw = 0;
    LLVMValueRef fn = LLVMGetBasicBlockParent(target);
    for (LLVMBasicBlockRef b = LLVMGetFirstBasicBlock(fn); b; b = LLVMGetNextBasicBlock(b)) {
        LLVMValueRef t = LLVMGetBasicBlockTerminator(b);
        if (!t) continue;
        unsigned ns = LLVMGetNumSuccessors(t);
        for (unsigned i = 0; i < ns; ++i) {
            if (LLVMGetSuccessor(t, i) == target) {
                if (b != expected) return 0;
                saw = 1;
            }
        }
    }
    return saw;
}

static int bb_find_two_preds(LLVMBasicBlockRef target, LLVMBasicBlockRef self,
                             LLVMBasicBlockRef *pre_out) {
    LLVMBasicBlockRef pre = NULL;
    int saw_self = 0;
    LLVMValueRef fn = LLVMGetBasicBlockParent(target);
    for (LLVMBasicBlockRef b = LLVMGetFirstBasicBlock(fn); b; b = LLVMGetNextBasicBlock(b)) {
        LLVMValueRef t = LLVMGetBasicBlockTerminator(b);
        if (!t) continue;
        unsigned ns = LLVMGetNumSuccessors(t);
        for (unsigned i = 0; i < ns; ++i) {
            if (LLVMGetSuccessor(t, i) != target) continue;
            if (b == self) saw_self = 1;
            else if (!pre) pre = b;
            else if (pre != b) return 0;
        }
    }
    if (!pre || !saw_self) return 0;
    *pre_out = pre;
    return 1;
}

static int vals_only_used_in_blocks(LLVMValueRef v, LLVMBasicBlockRef b0, LLVMBasicBlockRef b1) {
    for (LLVMUseRef u = LLVMGetFirstUse(v); u; u = LLVMGetNextUse(u)) {
        LLVMValueRef usr = LLVMGetUser(u);
        if (!LLVMIsAInstruction(usr)) return 0;
        LLVMBasicBlockRef ub = LLVMGetInstructionParent(usr);
        if (ub != b0 && ub != b1) return 0;
    }
    return 1;
}

static LLVMValueRef build_widen_u16_mul_acc(LLVMBuilderRef b, LLVMModuleRef mod,
                                            LLVMContextRef ctx, int is_aarch64,
                                            LLVMValueRef a, LLVMValueRef c,
                                            LLVMValueRef acc2) {
    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx);
    LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx);
    LLVMTypeRef v4i32 = LLVMVectorType(i32_ty, 4);
    LLVMTypeRef v2i64 = LLVMVectorType(i64_ty, 2);
    LLVMValueRef az = LLVMBuildZExt(b, a, v4i32, "wz_a");
    LLVMValueRef cz = (a == c) ? az : LLVMBuildZExt(b, c, v4i32, "wz_c");
    LLVMValueRef p = LLVMBuildMul(b, az, cz, "wmul");
    if (is_aarch64) {
        const char *iname = "llvm.aarch64.neon.uaddlp.v2i64.v4i32";
        LLVMValueRef fn = LLVMGetNamedFunction(mod, iname);
        if (!fn) {
            LLVMTypeRef ft = LLVMFunctionType(v2i64, &v4i32, 1, 0);
            fn = LLVMAddFunction(mod, iname, ft);
        }
        LLVMValueRef pw = LLVMBuildCall2(b, LLVMGlobalGetValueType(fn), fn, &p, 1, "uaddlp");
        return LLVMBuildAdd(b, acc2, pw, "wacc");
    }
    LLVMTypeRef v4i64 = LLVMVectorType(i64_ty, 4);
    LLVMValueRef pw4 = LLVMBuildZExt(b, p, v4i64, "wz_p");
    LLVMValueRef m_lo[2] = { LLVMConstInt(i32_ty, 0, 0), LLVMConstInt(i32_ty, 2, 0) };
    LLVMValueRef m_hi[2] = { LLVMConstInt(i32_ty, 1, 0), LLVMConstInt(i32_ty, 3, 0) };
    LLVMValueRef p_lo = LLVMBuildShuffleVector(b, pw4, LLVMGetUndef(v4i64), LLVMConstVector(m_lo, 2), "plo");
    LLVMValueRef p_hi = LLVMBuildShuffleVector(b, pw4, LLVMGetUndef(v4i64), LLVMConstVector(m_hi, 2), "phi");
    return LLVMBuildAdd(b, LLVMBuildAdd(b, acc2, p_lo, "wacc0"), p_hi, "wacc1");
}

static int exit_phis_only_use_two(LLVMBasicBlockRef exit_bb, LLVMValueRef v0, LLVMValueRef v1) {
    for (LLVMValueRef it = LLVMGetFirstInstruction(exit_bb); it; it = LLVMGetNextInstruction(it)) {
        if (LLVMGetInstructionOpcode(it) != LLVMPHI) break;
        if (LLVMCountIncoming(it) != 1) return 0;
        LLVMValueRef iv = LLVMGetIncomingValue(it, 0);
        if (iv != v0 && iv != v1) return 0;
    }
    return 1;
}

static void patch_exit_merge_values(LLVMBuilderRef b, LLVMBasicBlockRef exit_bb,
                                    LLVMBasicBlockRef loop_bb, LLVMBasicBlockRef alt_bb,
                                    LLVMValueRef v0, LLVMValueRef alt0,
                                    LLVMValueRef v1, LLVMValueRef alt1,
                                    LLVMTypeRef ty) {
    int need0 = 0, need1 = 0;
    for (LLVMValueRef it = LLVMGetFirstInstruction(exit_bb); it; it = LLVMGetNextInstruction(it)) {
        if (LLVMGetInstructionOpcode(it) == LLVMPHI) {
            LLVMValueRef iv = LLVMGetIncomingValue(it, 0);
            if (iv == v0) LLVMAddIncoming(it, &alt0, &alt_bb, 1);
            else if (iv == v1) LLVMAddIncoming(it, &alt1, &alt_bb, 1);
            continue;
        }
        unsigned nops = LLVMGetNumOperands(it);
        for (unsigned oi = 0; oi < nops; ++oi) {
            LLVMValueRef op = LLVMGetOperand(it, oi);
            if (op == v0) need0 = 1;
            else if (op == v1) need1 = 1;
        }
    }
    LLVMValueRef first = LLVMGetFirstInstruction(exit_bb);
    if (need0) {
        LLVMPositionBuilderBefore(b, first);
        LLVMValueRef p0 = LLVMBuildPhi(b, ty, "ex_m0");
        for (LLVMValueRef usr = LLVMGetFirstInstruction(exit_bb); usr; usr = LLVMGetNextInstruction(usr)) {
            if (LLVMGetInstructionOpcode(usr) == LLVMPHI) continue;
            for (unsigned oi = 0; oi < LLVMGetNumOperands(usr); ++oi)
                if (LLVMGetOperand(usr, oi) == v0) LLVMSetOperand(usr, oi, p0);
        }
        LLVMAddIncoming(p0, (LLVMValueRef[]){ alt0, v0 }, (LLVMBasicBlockRef[]){ alt_bb, loop_bb }, 2);
    }
    if (need1) {
        LLVMPositionBuilderBefore(b, LLVMGetFirstInstruction(exit_bb));
        LLVMValueRef p1 = LLVMBuildPhi(b, ty, "ex_m1");
        for (LLVMValueRef usr = LLVMGetFirstInstruction(exit_bb); usr; usr = LLVMGetNextInstruction(usr)) {
            if (LLVMGetInstructionOpcode(usr) == LLVMPHI) continue;
            for (unsigned oi = 0; oi < LLVMGetNumOperands(usr); ++oi)
                if (LLVMGetOperand(usr, oi) == v1) LLVMSetOperand(usr, oi, p1);
        }
        LLVMAddIncoming(p1, (LLVMValueRef[]){ alt1, v1 }, (LLVMBasicBlockRef[]){ alt_bb, loop_bb }, 2);
    }
}

static int try_widen_u16_u8_dot_loop(LLVMContextRef ctx, LLVMModuleRef mod,
                                     LLVMValueRef fn, LLVMBasicBlockRef bb,
                                     int is_aarch64) {
    LLVMValueRef term = LLVMGetBasicBlockTerminator(bb);
    if (!term || LLVMGetInstructionOpcode(term) != LLVMBr || LLVMGetNumSuccessors(term) != 2)
        return 0;
    LLVMBasicBlockRef s0 = LLVMGetSuccessor(term, 0);
    LLVMBasicBlockRef s1 = LLVMGetSuccessor(term, 1);
    LLVMBasicBlockRef exit_bb = NULL;
    int exit_on_true = 0;
    if (s0 == bb && s1 != bb) { exit_bb = s1; exit_on_true = 0; }
    else if (s1 == bb && s0 != bb) { exit_bb = s0; exit_on_true = 1; }
    else return 0;

    LLVMBasicBlockRef pre_bb = NULL;
    if (!bb_find_two_preds(bb, bb, &pre_bb)) return 0;
    if (!bb_unique_pred(exit_bb, bb)) return 0;

    /* Exactly 3 PHIs of i64: idx, acc0, acc1. */
    LLVMValueRef phis[3];
    unsigned nphi = 0;
    for (LLVMValueRef it = LLVMGetFirstInstruction(bb); it; it = LLVMGetNextInstruction(it)) {
        if (LLVMGetInstructionOpcode(it) != LLVMPHI) break;
        if (nphi >= 3) return 0;
        if (LLVMTypeOf(it) != LLVMInt64TypeInContext(ctx)) return 0;
        if (LLVMCountIncoming(it) != 2) return 0;
        phis[nphi++] = it;
    }
    if (nphi != 3) return 0;

    /* Reject side effects, calls, stores, or nested values escaping outside bb/exit_bb. */
    for (LLVMValueRef it = LLVMGetFirstInstruction(bb); it && it != term; it = LLVMGetNextInstruction(it)) {
        LLVMOpcode opc = LLVMGetInstructionOpcode(it);
        if (opc == LLVMStore || opc == LLVMCall || opc == LLVMInvoke ||
            opc == LLVMAtomicRMW || opc == LLVMAtomicCmpXchg || opc == LLVMFence)
            return 0;
        if (!vals_only_used_in_blocks(it, bb, exit_bb)) return 0;
    }

    /* Identify induction PHI (idx_next = idx + 2, start == 0, cond compares idx_next to n_vec). */
    LLVMValueRef cond = LLVMGetCondition(term);
    if (!cond || !LLVMIsAInstruction(cond) || LLVMGetInstructionOpcode(cond) != LLVMICmp) return 0;
    LLVMIntPredicate pred = LLVMGetICmpPredicate(cond);
    if (!((exit_on_true && pred == LLVMIntEQ) || (!exit_on_true && pred == LLVMIntNE))) return 0;
    int idx_i = -1;
    LLVMValueRef idx_next = NULL, n_vec = NULL;
    for (int i = 0; i < 3; ++i) {
        LLVMValueRef init_v = (LLVMGetIncomingBlock(phis[i], 0) == pre_bb)
            ? LLVMGetIncomingValue(phis[i], 0) : LLVMGetIncomingValue(phis[i], 1);
        LLVMValueRef back_v = (LLVMGetIncomingBlock(phis[i], 0) == bb)
            ? LLVMGetIncomingValue(phis[i], 0) : LLVMGetIncomingValue(phis[i], 1);
        if (!LLVMIsAConstantInt(init_v) || LLVMConstIntGetZExtValue(init_v) != 0) continue;
        if (!LLVMIsAInstruction(back_v) || LLVMGetInstructionOpcode(back_v) != LLVMAdd) continue;
        LLVMValueRef a0 = LLVMGetOperand(back_v, 0), a1 = LLVMGetOperand(back_v, 1);
        int step2 = ((a0 == phis[i] && LLVMIsAConstantInt(a1) && LLVMConstIntGetZExtValue(a1) == 2) ||
                     (a1 == phis[i] && LLVMIsAConstantInt(a0) && LLVMConstIntGetZExtValue(a0) == 2));
        if (!step2) continue;
        LLVMValueRef c0 = LLVMGetOperand(cond, 0), c1 = LLVMGetOperand(cond, 1);
        if (c0 == back_v) { idx_i = i; idx_next = back_v; n_vec = c1; break; }
        if (c1 == back_v) { idx_i = i; idx_next = back_v; n_vec = c0; break; }
    }
    if (idx_i < 0 || !n_vec) return 0;
    if (LLVMIsAInstruction(n_vec) && LLVMGetInstructionParent(n_vec) == bb) return 0;

    LLVMValueRef idx_phi = phis[idx_i];
    LLVMValueRef acc_phi[2], acc_init[2], acc_next[2], prod[2];
    int ai = 0;
    for (int i = 0; i < 3; ++i) {
        if (i == idx_i) continue;
        acc_phi[ai] = phis[i];
        acc_init[ai] = (LLVMGetIncomingBlock(phis[i], 0) == pre_bb)
            ? LLVMGetIncomingValue(phis[i], 0) : LLVMGetIncomingValue(phis[i], 1);
        acc_next[ai] = (LLVMGetIncomingBlock(phis[i], 0) == bb)
            ? LLVMGetIncomingValue(phis[i], 0) : LLVMGetIncomingValue(phis[i], 1);
        if (!LLVMIsAInstruction(acc_next[ai]) || LLVMGetInstructionOpcode(acc_next[ai]) != LLVMAdd) return 0;
        LLVMValueRef o0 = LLVMGetOperand(acc_next[ai], 0), o1 = LLVMGetOperand(acc_next[ai], 1);
        if (o0 == acc_phi[ai]) prod[ai] = o1;
        else if (o1 == acc_phi[ai]) prod[ai] = o0;
        else return 0;
        ai++;
    }
    if (!exit_phis_only_use_two(exit_bb, acc_next[0], acc_next[1])) return 0;
    /* Ensure only acc_next[0] and acc_next[1] escape into exit_bb. */
    for (LLVMValueRef it = LLVMGetFirstInstruction(bb); it && it != term; it = LLVMGetNextInstruction(it)) {
        if (it == acc_next[0] || it == acc_next[1]) continue;
        if (!vals_only_used_in_blocks(it, bb, bb)) return 0;
    }

    /* Match prod[0] = zext(A[i]) * zext(B[i]), prod[1] = zext(A[i+1]) * zext(B[i+1]). */
    if (!LLVMIsAInstruction(prod[0]) || LLVMGetInstructionOpcode(prod[0]) != LLVMMul ||
        !LLVMIsAInstruction(prod[1]) || LLVMGetInstructionOpcode(prod[1]) != LLVMMul)
        return 0;
    LLVMValueRef baseA = NULL, baseB = NULL;
    uint64_t eb = 0;
    LLVMTypeRef elem_ty = NULL;
    if (!match_zext_load_from_idx(LLVMGetOperand(prod[0], 0), &baseA, &eb, &elem_ty, idx_phi, 0, NULL, NULL))
        return 0;
    if (!match_zext_load_from_idx(LLVMGetOperand(prod[0], 1), &baseB, &eb, &elem_ty, idx_phi, 0, NULL, elem_ty))
        return 0;
    LLVMValueRef bA1 = NULL, bB1 = NULL;
    uint64_t eb1 = 0;
    LLVMTypeRef et1 = NULL;
    if (!(match_zext_load_from_idx(LLVMGetOperand(prod[1], 0), &bA1, &eb1, &et1, idx_phi, 1, baseA, elem_ty) &&
          match_zext_load_from_idx(LLVMGetOperand(prod[1], 1), &bB1, &eb1, &et1, idx_phi, 1, baseB, elem_ty)) &&
        !(match_zext_load_from_idx(LLVMGetOperand(prod[1], 1), &bA1, &eb1, &et1, idx_phi, 1, baseA, elem_ty) &&
          match_zext_load_from_idx(LLVMGetOperand(prod[1], 0), &bB1, &eb1, &et1, idx_phi, 1, baseB, elem_ty)))
        return 0;
    if (LLVMIsAInstruction(baseA) && LLVMGetInstructionParent(baseA) == bb) return 0;
    if (LLVMIsAInstruction(baseB) && LLVMGetInstructionParent(baseB) == bb) return 0;
    int is_sq = (baseA == baseB);

    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx);
    LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx);
    LLVMTypeRef v8e = LLVMVectorType(elem_ty, 8);
    LLVMTypeRef v2i64 = LLVMVectorType(i64_ty, 2);
    unsigned align_v = (unsigned)eb;

    LLVMBasicBlockRef check_bb = LLVMInsertBasicBlockInContext(ctx, bb, "wdot16_chk");
    LLVMBasicBlockRef vbody_bb = LLVMInsertBasicBlockInContext(ctx, bb, "wdot16_body");
    LLVMBasicBlockRef vdone_bb = LLVMInsertBasicBlockInContext(ctx, bb, "wdot16_done");

    /* Redirect pre_bb -> check_bb (replacing edge to bb). */
    LLVMValueRef pterm = LLVMGetBasicBlockTerminator(pre_bb);
    for (unsigned s = 0; s < LLVMGetNumSuccessors(pterm); ++s) {
        if (LLVMGetSuccessor(pterm, s) == bb) LLVMSetSuccessor(pterm, s, check_bb);
    }

    LLVMBuilderRef b = LLVMCreateBuilderInContext(ctx);
    LLVMPositionBuilderAtEnd(b, check_bb);
    LLVMValueRef n16 = LLVMBuildAnd(b, n_vec, LLVMConstInt(i64_ty, ~(uint64_t)15u, 0), "wdot_n16");
    LLVMValueRef has16 = LLVMBuildICmp(b, LLVMIntUGE, n_vec, LLVMConstInt(i64_ty, 16, 0), "wdot_has16");
    LLVMBuildCondBr(b, has16, vbody_bb, bb);

    LLVMPositionBuilderAtEnd(b, vbody_bb);
    LLVMValueRef vidx = LLVMBuildPhi(b, i64_ty, "wdot_i");
    LLVMValueRef a0 = LLVMBuildPhi(b, v2i64, "wdot_a0");
    LLVMValueRef a1 = LLVMBuildPhi(b, v2i64, "wdot_a1");
    LLVMValueRef a2 = LLVMBuildPhi(b, v2i64, "wdot_a2");
    LLVMValueRef a3 = LLVMBuildPhi(b, v2i64, "wdot_a3");

    LLVMValueRef pA0 = LLVMBuildGEP2(b, elem_ty, baseA, &vidx, 1, "wA0_p");
    LLVMValueRef vidx8 = LLVMBuildAdd(b, vidx, LLVMConstInt(i64_ty, 8, 0), "widx8");
    LLVMValueRef pA1 = LLVMBuildGEP2(b, elem_ty, baseA, &vidx8, 1, "wA1_p");
    LLVMValueRef lA0 = LLVMBuildLoad2(b, v8e, pA0, "wA0"); LLVMSetAlignment(lA0, align_v);
    LLVMValueRef lA1 = LLVMBuildLoad2(b, v8e, pA1, "wA1"); LLVMSetAlignment(lA1, align_v);
    LLVMValueRef lB0 = lA0, lB1 = lA1;
    if (!is_sq) {
        LLVMValueRef pB0 = LLVMBuildGEP2(b, elem_ty, baseB, &vidx, 1, "wB0_p");
        LLVMValueRef pB1 = LLVMBuildGEP2(b, elem_ty, baseB, &vidx8, 1, "wB1_p");
        lB0 = LLVMBuildLoad2(b, v8e, pB0, "wB0"); LLVMSetAlignment(lB0, align_v);
        lB1 = LLVMBuildLoad2(b, v8e, pB1, "wB1"); LLVMSetAlignment(lB1, align_v);
    }
    LLVMValueRef mlo[4] = { LLVMConstInt(i32_ty, 0, 0), LLVMConstInt(i32_ty, 1, 0),
                            LLVMConstInt(i32_ty, 2, 0), LLVMConstInt(i32_ty, 3, 0) };
    LLVMValueRef mhi[4] = { LLVMConstInt(i32_ty, 4, 0), LLVMConstInt(i32_ty, 5, 0),
                            LLVMConstInt(i32_ty, 6, 0), LLVMConstInt(i32_ty, 7, 0) };
    LLVMValueRef mask_lo = LLVMConstVector(mlo, 4);
    LLVMValueRef mask_hi = LLVMConstVector(mhi, 4);

    LLVMValueRef A0_lo = LLVMBuildShuffleVector(b, lA0, LLVMGetUndef(v8e), mask_lo, "A0_lo");
    LLVMValueRef A0_hi = LLVMBuildShuffleVector(b, lA0, LLVMGetUndef(v8e), mask_hi, "A0_hi");
    LLVMValueRef A1_lo = LLVMBuildShuffleVector(b, lA1, LLVMGetUndef(v8e), mask_lo, "A1_lo");
    LLVMValueRef A1_hi = LLVMBuildShuffleVector(b, lA1, LLVMGetUndef(v8e), mask_hi, "A1_hi");
    LLVMValueRef B0_lo = is_sq ? A0_lo : LLVMBuildShuffleVector(b, lB0, LLVMGetUndef(v8e), mask_lo, "B0_lo");
    LLVMValueRef B0_hi = is_sq ? A0_hi : LLVMBuildShuffleVector(b, lB0, LLVMGetUndef(v8e), mask_hi, "B0_hi");
    LLVMValueRef B1_lo = is_sq ? A1_lo : LLVMBuildShuffleVector(b, lB1, LLVMGetUndef(v8e), mask_lo, "B1_lo");
    LLVMValueRef B1_hi = is_sq ? A1_hi : LLVMBuildShuffleVector(b, lB1, LLVMGetUndef(v8e), mask_hi, "B1_hi");

    LLVMValueRef na0 = build_widen_u16_mul_acc(b, mod, ctx, is_aarch64, A0_lo, B0_lo, a0);
    LLVMValueRef na1 = build_widen_u16_mul_acc(b, mod, ctx, is_aarch64, A0_hi, B0_hi, a1);
    LLVMValueRef na2 = build_widen_u16_mul_acc(b, mod, ctx, is_aarch64, A1_lo, B1_lo, a2);
    LLVMValueRef na3 = build_widen_u16_mul_acc(b, mod, ctx, is_aarch64, A1_hi, B1_hi, a3);

    LLVMValueRef vnext = LLVMBuildAdd(b, vidx, LLVMConstInt(i64_ty, 16, 0), "wdot_next");
    LLVMValueRef vdone = LLVMBuildICmp(b, LLVMIntEQ, vnext, n16, "wdot_done");
    LLVMBuildCondBr(b, vdone, vdone_bb, vbody_bb);

    LLVMValueRef z2 = LLVMConstNull(v2i64);
    LLVMAddIncoming(vidx, (LLVMValueRef[]){ LLVMConstNull(i64_ty), vnext },
                    (LLVMBasicBlockRef[]){ check_bb, vbody_bb }, 2);
    LLVMAddIncoming(a0, (LLVMValueRef[]){ z2, na0 }, (LLVMBasicBlockRef[]){ check_bb, vbody_bb }, 2);
    LLVMAddIncoming(a1, (LLVMValueRef[]){ z2, na1 }, (LLVMBasicBlockRef[]){ check_bb, vbody_bb }, 2);
    LLVMAddIncoming(a2, (LLVMValueRef[]){ z2, na2 }, (LLVMBasicBlockRef[]){ check_bb, vbody_bb }, 2);
    LLVMAddIncoming(a3, (LLVMValueRef[]){ z2, na3 }, (LLVMBasicBlockRef[]){ check_bb, vbody_bb }, 2);

    LLVMPositionBuilderAtEnd(b, vdone_bb);
    LLVMValueRef s01 = LLVMBuildAdd(b, na0, na1, "ws01");
    LLVMValueRef s23 = LLVMBuildAdd(b, na2, na3, "ws23");
    LLVMValueRef sall = LLVMBuildAdd(b, s01, s23, "wsall");
    LLVMValueRef e0 = LLVMBuildExtractElement(b, sall, LLVMConstInt(i32_ty, 0, 0), "we0");
    LLVMValueRef e1 = LLVMBuildExtractElement(b, sall, LLVMConstInt(i32_ty, 1, 0), "we1");
    LLVMValueRef wsum = LLVMBuildAdd(b, e0, e1, "wsum");
    LLVMValueRef wacc0 = LLVMBuildAdd(b, acc_init[0], wsum, "wacc0_fin");
    LLVMValueRef more2 = LLVMBuildICmp(b, LLVMIntULT, n16, n_vec, "wdot_more2");
    LLVMBuildCondBr(b, more2, bb, exit_bb);

    /* Update bb PHIs: replace pre_bb incoming with check_bb and add vdone_bb. */
    LLVMPositionBuilderBefore(b, idx_phi);
    LLVMValueRef n_idx_phi = LLVMBuildPhi(b, i64_ty, "idx_r");
    LLVMAddIncoming(n_idx_phi, (LLVMValueRef[]){ LLVMConstNull(i64_ty), n16, idx_next },
                    (LLVMBasicBlockRef[]){ check_bb, vdone_bb, bb }, 3);
    LLVMReplaceAllUsesWith(idx_phi, n_idx_phi);
    LLVMInstructionEraseFromParent(idx_phi);

    LLVMPositionBuilderBefore(b, acc_phi[0]);
    LLVMValueRef n_a0_phi = LLVMBuildPhi(b, i64_ty, "acc0_r");
    LLVMAddIncoming(n_a0_phi, (LLVMValueRef[]){ acc_init[0], wacc0, acc_next[0] },
                    (LLVMBasicBlockRef[]){ check_bb, vdone_bb, bb }, 3);
    LLVMReplaceAllUsesWith(acc_phi[0], n_a0_phi);
    LLVMInstructionEraseFromParent(acc_phi[0]);

    LLVMPositionBuilderBefore(b, acc_phi[1]);
    LLVMValueRef n_a1_phi = LLVMBuildPhi(b, i64_ty, "acc1_r");
    LLVMAddIncoming(n_a1_phi, (LLVMValueRef[]){ acc_init[1], acc_init[1], acc_next[1] },
                    (LLVMBasicBlockRef[]){ check_bb, vdone_bb, bb }, 3);
    LLVMReplaceAllUsesWith(acc_phi[1], n_a1_phi);
    LLVMInstructionEraseFromParent(acc_phi[1]);

    /* Update exit_bb LCSSA PHIs / direct uses for acc_next[0] and acc_next[1]. */
    patch_exit_merge_values(b, exit_bb, bb, vdone_bb,
                            acc_next[0], wacc0, acc_next[1], acc_init[1], i64_ty);
    LLVMDisposeBuilder(b);
    return 1;
}

static int vectorize_widening_sq_dot_loops(LLVMContextRef ctx, LLVMModuleRef mod, LLVMValueRef fn) {
    if (!fn || fn_is_excluded(fn)) return 0;
    const char *triple = LLVMGetTarget(mod);
    int is_aarch64 = triple && (!strncmp(triple, "aarch64", 7) || !strncmp(triple, "arm64", 5));
    int changed = 0;
    LLVMBasicBlockRef bbs[LV_MAX_BLOCKS];
    uint32_t nb = 0;
    for (LLVMBasicBlockRef bb = LLVMGetFirstBasicBlock(fn); bb && nb < LV_MAX_BLOCKS; bb = LLVMGetNextBasicBlock(bb))
        bbs[nb++] = bb;
    for (uint32_t i = 0; i < nb; ++i) {
        if (try_widen_u16_u8_dot_loop(ctx, mod, fn, bbs[i], is_aarch64))
            changed = 1;
    }
    return changed;
}

static int try_double_interleave_pure_vec_loop(LLVMContextRef ctx, LLVMValueRef fn,
                                               LLVMBasicBlockRef bb) {
    (void)fn;
    LLVMValueRef term = LLVMGetBasicBlockTerminator(bb);
    if (!term || LLVMGetInstructionOpcode(term) != LLVMBr || LLVMGetNumSuccessors(term) != 2)
        return 0;
    LLVMBasicBlockRef s0 = LLVMGetSuccessor(term, 0);
    LLVMBasicBlockRef s1 = LLVMGetSuccessor(term, 1);
    LLVMBasicBlockRef exit_bb = NULL;
    int exit_on_true = 0;
    if (s0 == bb && s1 != bb) { exit_bb = s1; exit_on_true = 0; }
    else if (s1 == bb && s0 != bb) { exit_bb = s0; exit_on_true = 1; }
    else return 0;
    LLVMBasicBlockRef pre_bb = NULL;
    if (!bb_find_two_preds(bb, bb, &pre_bb)) return 0;
    if (!bb_unique_pred(exit_bb, bb)) return 0;

    LLVMValueRef cond = LLVMGetCondition(term);
    if (!cond || !LLVMIsAInstruction(cond) || LLVMGetInstructionOpcode(cond) != LLVMICmp) return 0;
    LLVMIntPredicate pred = LLVMGetICmpPredicate(cond);
    if (!((exit_on_true && pred == LLVMIntEQ) || (!exit_on_true && pred == LLVMIntNE))) return 0;

    /* Recognize tiny pure 2-accumulator vector loop (e.g. UF=2 -> UF=4 on generic AArch64):
     * 1 scalar i64 countdown/countup phi, 1 vector iv phi (add const step), 2 vector acc phis (add). */
    LLVMValueRef phis[8];
    unsigned nphi = 0;
    for (LLVMValueRef it = LLVMGetFirstInstruction(bb); it; it = LLVMGetNextInstruction(it)) {
        if (LLVMGetInstructionOpcode(it) != LLVMPHI) break;
        if (nphi >= 8 || LLVMCountIncoming(it) != 2) return 0;
        phis[nphi++] = it;
    }
    if (nphi != 4) return 0;
    unsigned ninst = 0;
    for (LLVMValueRef it = LLVMGetFirstInstruction(bb); it && it != term; it = LLVMGetNextInstruction(it)) {
        LLVMOpcode opc = LLVMGetInstructionOpcode(it);
        if (opc == LLVMPHI) continue;
        ninst++;
        if (ninst > 16) return 0;
        if (it == cond && opc == LLVMICmp) continue;
        if (opc != LLVMAdd && opc != LLVMSub && opc != LLVMMul && opc != LLVMAnd &&
            opc != LLVMOr && opc != LLVMXor && opc != LLVMShl && opc != LLVMLShr &&
            opc != LLVMAShr)
            return 0;
    }
    LLVMValueRef idx_phi = NULL, idx_next = NULL, n_vec = NULL, idx_init = NULL;
    uint64_t step = 0;
    LLVMValueRef iv_phi = NULL, iv_next = NULL, iv_init = NULL, iv_step = NULL;
    LLVMValueRef acc_phi[2], acc_next[2], acc_init[2];
    int acc_cnt = 0;
    for (unsigned i = 0; i < nphi; ++i) {
        LLVMValueRef init_v = (LLVMGetIncomingBlock(phis[i], 0) == pre_bb)
            ? LLVMGetIncomingValue(phis[i], 0) : LLVMGetIncomingValue(phis[i], 1);
        LLVMValueRef back_v = (LLVMGetIncomingBlock(phis[i], 0) == bb)
            ? LLVMGetIncomingValue(phis[i], 0) : LLVMGetIncomingValue(phis[i], 1);
        LLVMTypeRef ty = LLVMTypeOf(phis[i]);
        if (ty == LLVMInt64TypeInContext(ctx) && !idx_phi) {
            if (!LLVMIsAConstantInt(init_v) || LLVMConstIntGetZExtValue(init_v) != 0) return 0;
            if (!LLVMIsAInstruction(back_v) || LLVMGetInstructionOpcode(back_v) != LLVMAdd) return 0;
            LLVMValueRef a0 = LLVMGetOperand(back_v, 0), a1 = LLVMGetOperand(back_v, 1);
            if (a0 == phis[i] && LLVMIsAConstantInt(a1)) step = LLVMConstIntGetZExtValue(a1);
            else if (a1 == phis[i] && LLVMIsAConstantInt(a0)) step = LLVMConstIntGetZExtValue(a0);
            else return 0;
            if (step == 0 || (step & (step - 1u)) != 0 || step > 16) return 0;
            LLVMValueRef c0 = LLVMGetOperand(cond, 0), c1 = LLVMGetOperand(cond, 1);
            if (c0 == back_v) n_vec = c1;
            else if (c1 == back_v) n_vec = c0;
            else return 0;
            idx_phi = phis[i]; idx_next = back_v; idx_init = init_v;
        } else if (LLVMGetTypeKind(ty) == LLVMVectorTypeKind &&
                   LLVMIsAInstruction(back_v) && LLVMGetInstructionOpcode(back_v) == LLVMAdd) {
            LLVMValueRef o0 = LLVMGetOperand(back_v, 0), o1 = LLVMGetOperand(back_v, 1);
            LLVMValueRef other = (o0 == phis[i]) ? o1 : (o1 == phis[i] ? o0 : NULL);
            if (!other) return 0;
            int other_inv = (!LLVMIsAInstruction(other) || LLVMGetInstructionParent(other) != bb);
            if (other_inv && !iv_phi) {
                iv_phi = phis[i]; iv_next = back_v; iv_init = init_v; iv_step = other;
            } else if (!other_inv && acc_cnt < 2) {
                acc_phi[acc_cnt] = phis[i]; acc_next[acc_cnt] = back_v; acc_init[acc_cnt] = init_v;
                acc_cnt++;
            } else return 0;
        } else return 0;
    }
    if (!idx_phi || !iv_phi || acc_cnt != 2 || !n_vec) return 0;
    if (LLVMIsAInstruction(n_vec) && LLVMGetInstructionParent(n_vec) == bb) return 0;
    if (LLVMTypeOf(acc_phi[0]) != LLVMTypeOf(iv_phi) || LLVMTypeOf(acc_phi[1]) != LLVMTypeOf(iv_phi)) return 0;
    if (!exit_phis_only_use_two(exit_bb, acc_next[0], acc_next[1])) return 0;
    /* Only acc_next[0..1] may be used in exit_bb. */
    for (LLVMValueRef it = LLVMGetFirstInstruction(bb); it && it != term; it = LLVMGetNextInstruction(it)) {
        if (it == acc_next[0] || it == acc_next[1]) continue;
        if (!vals_only_used_in_blocks(it, bb, bb)) return 0;
    }
    LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx);
    LLVMTypeRef vty = LLVMTypeOf(iv_phi);
    uint64_t step2 = step * 2u;

    /* Collect non-phi, non-cond, non-iv_next instructions in topological order. */
    LLVMValueRef body_insts[16];
    unsigned body_cnt = 0;
    for (LLVMValueRef it = LLVMGetFirstInstruction(bb); it && it != term; it = LLVMGetNextInstruction(it)) {
        LLVMOpcode opc = LLVMGetInstructionOpcode(it);
        if (opc == LLVMPHI || it == cond || it == idx_next || it == iv_next) continue;
        body_insts[body_cnt++] = it;
    }

    LLVMBasicBlockRef check_bb = LLVMInsertBasicBlockInContext(ctx, bb, "pv4_chk");
    LLVMBasicBlockRef vbody_bb = LLVMInsertBasicBlockInContext(ctx, bb, "pv4_body");
    LLVMBasicBlockRef vdone_bb = LLVMInsertBasicBlockInContext(ctx, bb, "pv4_done");

    LLVMValueRef pterm = LLVMGetBasicBlockTerminator(pre_bb);
    for (unsigned s = 0; s < LLVMGetNumSuccessors(pterm); ++s)
        if (LLVMGetSuccessor(pterm, s) == bb) LLVMSetSuccessor(pterm, s, check_bb);

    LLVMBuilderRef b = LLVMCreateBuilderInContext(ctx);
    LLVMPositionBuilderAtEnd(b, check_bb);
    LLVMValueRef n2 = LLVMBuildAnd(b, n_vec, LLVMConstInt(i64_ty, ~(step2 - 1u), 0), "pv4_n2");
    LLVMValueRef has2 = LLVMBuildICmp(b, LLVMIntUGE, n_vec, LLVMConstInt(i64_ty, step2, 0), "pv4_has2");
    LLVMBuildCondBr(b, has2, vbody_bb, bb);

    LLVMPositionBuilderAtEnd(b, vbody_bb);
    LLVMValueRef vi = LLVMBuildPhi(b, i64_ty, "pv4_i");
    LLVMValueRef viv = LLVMBuildPhi(b, vty, "pv4_iv");
    LLVMValueRef va0 = LLVMBuildPhi(b, vty, "pv4_a0");
    LLVMValueRef va1 = LLVMBuildPhi(b, vty, "pv4_a1");
    LLVMValueRef vb0 = LLVMBuildPhi(b, vty, "pv4_b0");
    LLVMValueRef vb1 = LLVMBuildPhi(b, vty, "pv4_b1");

    /* Clone body twice: pass 0 uses (viv, va0, va1); pass 1 uses (viv+iv_step, vb0, vb1). */
    LLVMValueRef viv2 = LLVMBuildAdd(b, viv, iv_step, "pv4_iv2");
    LLVMValueRef nviv = LLVMBuildAdd(b, viv2, iv_step, "pv4_iv_next");
    ValMap m0 = {0}, m1 = {0};
    vmap_put(&m0, iv_phi, viv); vmap_put(&m0, acc_phi[0], va0); vmap_put(&m0, acc_phi[1], va1);
    vmap_put(&m1, iv_phi, viv2); vmap_put(&m1, acc_phi[0], vb0); vmap_put(&m1, acc_phi[1], vb1);
    for (unsigned k = 0; k < body_cnt; ++k) {
        LLVMValueRef orig = body_insts[k];
        LLVMOpcode opc = LLVMGetInstructionOpcode(orig);
        LLVMValueRef l0 = vmap_get(&m0, LLVMGetOperand(orig, 0));
        LLVMValueRef r0 = vmap_get(&m0, LLVMGetOperand(orig, 1));
        LLVMValueRef l1 = vmap_get(&m1, LLVMGetOperand(orig, 0));
        LLVMValueRef r1 = vmap_get(&m1, LLVMGetOperand(orig, 1));
        LLVMValueRef c0 = LLVMBuildBinOp(b, opc, l0, r0, "pv4_c0");
        LLVMValueRef c1 = LLVMBuildBinOp(b, opc, l1, r1, "pv4_c1");
        vmap_put(&m0, orig, c0);
        vmap_put(&m1, orig, c1);
    }
    LLVMValueRef nva0 = vmap_get(&m0, acc_next[0]);
    LLVMValueRef nva1 = vmap_get(&m0, acc_next[1]);
    LLVMValueRef nvb0 = vmap_get(&m1, acc_next[0]);
    LLVMValueRef nvb1 = vmap_get(&m1, acc_next[1]);
    LLVMValueRef vnext = LLVMBuildAdd(b, vi, LLVMConstInt(i64_ty, step2, 0), "pv4_next");
    LLVMValueRef vdone = LLVMBuildICmp(b, LLVMIntEQ, vnext, n2, "pv4_done");
    LLVMBuildCondBr(b, vdone, vdone_bb, vbody_bb);

    LLVMAddIncoming(vi, (LLVMValueRef[]){ idx_init, vnext }, (LLVMBasicBlockRef[]){ check_bb, vbody_bb }, 2);
    LLVMAddIncoming(viv, (LLVMValueRef[]){ iv_init, nviv }, (LLVMBasicBlockRef[]){ check_bb, vbody_bb }, 2);
    LLVMAddIncoming(va0, (LLVMValueRef[]){ acc_init[0], nva0 }, (LLVMBasicBlockRef[]){ check_bb, vbody_bb }, 2);
    LLVMAddIncoming(va1, (LLVMValueRef[]){ acc_init[1], nva1 }, (LLVMBasicBlockRef[]){ check_bb, vbody_bb }, 2);
    LLVMAddIncoming(vb0, (LLVMValueRef[]){ LLVMConstNull(vty), nvb0 }, (LLVMBasicBlockRef[]){ check_bb, vbody_bb }, 2);
    LLVMAddIncoming(vb1, (LLVMValueRef[]){ LLVMConstNull(vty), nvb1 }, (LLVMBasicBlockRef[]){ check_bb, vbody_bb }, 2);

    LLVMPositionBuilderAtEnd(b, vdone_bb);
    LLVMValueRef ma0 = LLVMBuildAdd(b, nva0, nvb0, "pv4_ma0");
    LLVMValueRef ma1 = LLVMBuildAdd(b, nva1, nvb1, "pv4_ma1");
    LLVMValueRef more = LLVMBuildICmp(b, LLVMIntULT, n2, n_vec, "pv4_more");
    LLVMBuildCondBr(b, more, bb, exit_bb);

    LLVMPositionBuilderBefore(b, idx_phi);
    LLVMValueRef ridx = LLVMBuildPhi(b, i64_ty, "pv4_ridx");
    LLVMAddIncoming(ridx, (LLVMValueRef[]){ idx_init, n2, idx_next }, (LLVMBasicBlockRef[]){ check_bb, vdone_bb, bb }, 3);
    LLVMReplaceAllUsesWith(idx_phi, ridx); LLVMInstructionEraseFromParent(idx_phi);

    LLVMPositionBuilderBefore(b, iv_phi);
    LLVMValueRef riv = LLVMBuildPhi(b, vty, "pv4_riv");
    LLVMAddIncoming(riv, (LLVMValueRef[]){ iv_init, nviv, iv_next }, (LLVMBasicBlockRef[]){ check_bb, vdone_bb, bb }, 3);
    LLVMReplaceAllUsesWith(iv_phi, riv); LLVMInstructionEraseFromParent(iv_phi);

    LLVMPositionBuilderBefore(b, acc_phi[0]);
    LLVMValueRef ra0 = LLVMBuildPhi(b, vty, "pv4_ra0");
    LLVMAddIncoming(ra0, (LLVMValueRef[]){ acc_init[0], ma0, acc_next[0] }, (LLVMBasicBlockRef[]){ check_bb, vdone_bb, bb }, 3);
    LLVMReplaceAllUsesWith(acc_phi[0], ra0); LLVMInstructionEraseFromParent(acc_phi[0]);

    LLVMPositionBuilderBefore(b, acc_phi[1]);
    LLVMValueRef ra1 = LLVMBuildPhi(b, vty, "pv4_ra1");
    LLVMAddIncoming(ra1, (LLVMValueRef[]){ acc_init[1], ma1, acc_next[1] }, (LLVMBasicBlockRef[]){ check_bb, vdone_bb, bb }, 3);
    LLVMReplaceAllUsesWith(acc_phi[1], ra1); LLVMInstructionEraseFromParent(acc_phi[1]);

    patch_exit_merge_values(b, exit_bb, bb, vdone_bb,
                            acc_next[0], ma0, acc_next[1], ma1, vty);
    LLVMDisposeBuilder(b);
    return 1;
}

static int interleave_pure_vec_loops(LLVMContextRef ctx, LLVMValueRef fn) {
    if (!fn || fn_is_excluded(fn)) return 0;
    int changed = 0;
    LLVMBasicBlockRef bbs[LV_MAX_BLOCKS];
    uint32_t nb = 0;
    for (LLVMBasicBlockRef bb = LLVMGetFirstBasicBlock(fn); bb && nb < LV_MAX_BLOCKS; bb = LLVMGetNextBasicBlock(bb))
        bbs[nb++] = bb;
    for (uint32_t i = 0; i < nb; ++i) {
        if (try_double_interleave_pure_vec_loop(ctx, fn, bbs[i]))
            changed = 1;
    }
    return changed;
}

int wky_llvm_loop_version_module(LLVMModuleRef mod) {
    if (!mod) return 0;
    int periodic_unroll = 0;
    LLVMContextRef ctx = LLVMGetModuleContext(mod);
    for (LLVMValueRef fn = LLVMGetFirstFunction(mod); fn; fn = LLVMGetNextFunction(fn)) {
        version_function_loops(ctx, mod, fn);
        periodic_unroll |= annotate_periodic_unroll_loops(ctx, fn);
        (void)vectorize_widening_sq_dot_loops(ctx, mod, fn);
        (void)interleave_pure_vec_loops(ctx, fn);
    }
    return periodic_unroll;
}
