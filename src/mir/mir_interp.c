#include "still/mir_interp.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t type_bits(const MirType *t) {
    if (!t) return 64;
    switch (t->kind) {
    case MIR_TY_BOOL: return 1;
    case MIR_TY_CHAR:
    case MIR_TY_I8:
    case MIR_TY_U8:   return 8;
    case MIR_TY_I16:
    case MIR_TY_U16:  return 16;
    case MIR_TY_I32:
    case MIR_TY_U32:  return 32;
    case MIR_TY_I64:
    case MIR_TY_U64:  return 64;
    case MIR_TY_I128:
    case MIR_TY_U128: return 128;
    default:          return 64;
    }
}

static int type_signed(const MirType *t) {
    if (!t) return 0;
    return t->kind == MIR_TY_I8 || t->kind == MIR_TY_I16 ||
           t->kind == MIR_TY_I32 || t->kind == MIR_TY_I64 ||
           t->kind == MIR_TY_I128;
}

static unsigned __int128 mask_bits(unsigned __int128 v, uint32_t w) {
    return (w >= 128u) ? v : (v & ((((unsigned __int128)1) << w) - 1u));
}

static __int128 sext_bits(unsigned __int128 v, uint32_t w) {
    if (w >= 128u) return (__int128)v;
    uint32_t shift = 128u - w;
    return (__int128)(v << shift) >> shift;
}

static __int128 as_signed(unsigned __int128 v, const MirType *t) {
    return sext_bits(v, type_bits(t));
}

static WkyInterpStatus exec_func(const MirModule *mod, const MirFunc *fn,
                                 const unsigned __int128 *args, uint32_t arg_count,
                                 uint64_t *steps_left, uint32_t depth,
                                 unsigned __int128 *result_out,
                                 char *err_buf, size_t err_cap) {
    if (depth > 256) {
        snprintf(err_buf, err_cap, "interpreter recursion depth exceeded in '%s'", fn->name);
        return WKY_INTERP_STEP_LIMIT;
    }
    if (fn->is_extern || !fn->block_count) {
        snprintf(err_buf, err_cap, "cannot interpret extern/empty function '%s'", fn->name);
        return WKY_INTERP_ERROR;
    }
    if (arg_count != fn->param_count) {
        snprintf(err_buf, err_cap, "arity mismatch calling '%s' (%u vs %u)",
                 fn->name, arg_count, fn->param_count);
        return WKY_INTERP_ERROR;
    }
    unsigned __int128 *locals = fn->local_count ? calloc(fn->local_count, sizeof(*locals)) : NULL;
    if (fn->local_count && !locals) return WKY_INTERP_ERROR;
    for (uint32_t i = 0; i < arg_count; ++i) {
        locals[fn->params[i].local_id] = mask_bits(args[i], type_bits(fn->params[i].type));
    }

    uint32_t cur_bb = 0;
    WkyInterpStatus status = WKY_INTERP_OK;
    while (1) {
        if (*steps_left == 0) {
            snprintf(err_buf, err_cap, "interpreter step limit exceeded in '%s'", fn->name);
            status = WKY_INTERP_STEP_LIMIT;
            break;
        }
        (*steps_left)--;
        const MirBlock *blk = &fn->blocks[cur_bb];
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
            case MIR_OP_LOCK_ACQUIRE:
            case MIR_OP_LOCK_RELEASE:
            case MIR_OP_FREE:
            case MIR_OP_DROP:
                break;

            case MIR_OP_ATOMIC_LOAD:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    uint32_t w = type_bits(fn->locals[in->dst_local].type);
                    locals[in->dst_local] = mask_bits(locals[in->src_path.root_local], w);
                }
                break;

            case MIR_OP_ATOMIC_STORE:
                if (in->has_dst_path && in->has_src_path) {
                    uint32_t dl = in->dst_path.root_local;
                    uint32_t w = type_bits(fn->locals[dl].type);
                    locals[dl] = mask_bits(locals[in->src_path.root_local], w);
                }
                break;

            case MIR_OP_ATOMIC_CAS:
                if (in->has_dst_path && in->has_src_path && in->has_src2_path) {
                    uint32_t dl = in->dst_path.root_local;
                    uint32_t w = type_bits(fn->locals[dl].type);
                    unsigned __int128 cur = mask_bits(locals[dl], w);
                    unsigned __int128 exp = mask_bits(locals[in->src_path.root_local], w);
                    unsigned __int128 des = mask_bits(locals[in->src2_path.root_local], w);
                    int ok = (cur == exp);
                    if (ok) locals[dl] = des;
                    else if (in->cas_has_expected_out) locals[in->src_path.root_local] = cur;
                    if (in->dst_local != MIR_NO_LOCAL) locals[in->dst_local] = ok ? 1u : 0u;
                }
                break;

            case MIR_OP_ATOMIC_RMW:
                if (in->has_dst_path && in->has_src_path) {
                    uint32_t dl = in->dst_path.root_local;
                    uint32_t w = type_bits(fn->locals[dl].type);
                    unsigned __int128 cur = mask_bits(locals[dl], w);
                    unsigned __int128 rhs = mask_bits(locals[in->src_path.root_local], w);
                    unsigned __int128 nv = cur;
                    switch (in->rmw_op) {
                    case MIR_RMW_ADD:  nv = cur + rhs; break;
                    case MIR_RMW_SUB:  nv = cur - rhs; break;
                    case MIR_RMW_AND:  nv = cur & rhs; break;
                    case MIR_RMW_OR:   nv = cur | rhs; break;
                    case MIR_RMW_XOR:  nv = cur ^ rhs; break;
                    case MIR_RMW_XCHG: nv = rhs; break;
                    case MIR_RMW_MIN:
                        nv = type_signed(fn->locals[dl].type)
                                 ? (as_signed(cur, fn->locals[dl].type) < as_signed(rhs, fn->locals[dl].type) ? cur : rhs)
                                 : ((cur < rhs) ? cur : rhs);
                        break;
                    case MIR_RMW_MAX:
                        nv = type_signed(fn->locals[dl].type)
                                 ? (as_signed(cur, fn->locals[dl].type) > as_signed(rhs, fn->locals[dl].type) ? cur : rhs)
                                 : ((cur > rhs) ? cur : rhs);
                        break;
                    }
                    locals[dl] = mask_bits(nv, w);
                    if (in->dst_local != MIR_NO_LOCAL) locals[in->dst_local] = cur;
                }
                break;

            case MIR_OP_ATOMIC_FENCE:
                break;

            case MIR_OP_ATOMIC_WAIT:
            case MIR_OP_ATOMIC_NOTIFY:
            case MIR_OP_TASK_SCOPE_BEGIN:
            case MIR_OP_TASK_SPAWN:
            case MIR_OP_TASK_SCOPE_JOIN:
            case MIR_OP_CANCEL_CHECK:
            case MIR_OP_REQUEST_CANCEL:
            case MIR_OP_CHAN_RECV:
            case MIR_OP_FREEZE:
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
                free(locals);
                return WKY_INTERP_ERROR; /* Multi-threaded / OS-sync / SIMD ops unsupported in scalar mir_interp. */

            case MIR_OP_CONST_INT:
            case MIR_OP_CONST_BOOL:
                if (in->dst_local != MIR_NO_LOCAL) {
                    const MirType *dt = fn->locals[in->dst_local].type;
                    uint32_t w = type_bits(dt);
                    unsigned __int128 raw;
                    if (in->op == MIR_OP_CONST_INT && in->has_int_imm_hi) {
                        raw = (((unsigned __int128)in->int_imm_hi) << 64) |
                              (unsigned __int128)(uint64_t)in->int_imm;
                    } else if (type_signed(dt)) {
                        raw = (unsigned __int128)(__int128)in->int_imm;
                    } else {
                        raw = (unsigned __int128)(uint64_t)in->int_imm;
                    }
                    locals[in->dst_local] = mask_bits(raw, w);
                }
                break;

            case MIR_OP_COPY:
            case MIR_OP_MOVE:
            case MIR_OP_LOAD:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    if (in->src_path.proj_count != 0) {
                        snprintf(err_buf, err_cap, "interpreter does not support projected source path");
                        status = WKY_INTERP_ERROR;
                        goto done;
                    }
                    uint32_t w = type_bits(fn->locals[in->dst_local].type);
                    locals[in->dst_local] = mask_bits(locals[in->src_path.root_local], w);
                }
                break;

            case MIR_OP_STORE:
            case MIR_OP_REINIT:
                if (in->has_dst_path && in->has_src_path) {
                    if (in->dst_path.proj_count != 0 || in->src_path.proj_count != 0) {
                        snprintf(err_buf, err_cap, "interpreter does not support projected store path");
                        status = WKY_INTERP_ERROR;
                        goto done;
                    }
                    uint32_t dl = in->dst_path.root_local;
                    uint32_t w = type_bits(fn->locals[dl].type);
                    locals[dl] = mask_bits(locals[in->src_path.root_local], w);
                }
                break;

            case MIR_OP_CAST:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    if (in->src_path.proj_count != 0) {
                        snprintf(err_buf, err_cap, "interpreter does not support projected cast path");
                        status = WKY_INTERP_ERROR;
                        goto done;
                    }
                    const MirType *st = fn->locals[in->src_path.root_local].type;
                    const MirType *dt = fn->locals[in->dst_local].type;
                    if (st->kind == MIR_TY_F16 || st->kind == MIR_TY_BF16 ||
                        st->kind == MIR_TY_F32 || st->kind == MIR_TY_F64) {
                        snprintf(err_buf, err_cap, "interpreter does not support floating-point casts");
                        status = WKY_INTERP_ERROR;
                        goto done;
                    }
                    unsigned __int128 sv = locals[in->src_path.root_local];
                    int s_sgn = type_signed(st), d_sgn = type_signed(dt);
                    unsigned __int128 ext = s_sgn ? (unsigned __int128)as_signed(sv, st) : sv;
                    unsigned __int128 converted = mask_bits(ext, type_bits(dt));
                    if (in->int_imm == MIR_CAST_CHECKED) {
                        int s_neg = s_sgn && (as_signed(sv, st) < 0);
                        int d_neg = d_sgn && (as_signed(converted, dt) < 0);
                        unsigned __int128 s_mag = s_neg ? (((unsigned __int128)0) - (unsigned __int128)as_signed(sv, st))
                                                        : (s_sgn ? (unsigned __int128)as_signed(sv, st) : sv);
                        unsigned __int128 d_mag = d_neg ? (((unsigned __int128)0) - (unsigned __int128)as_signed(converted, dt))
                                                        : (d_sgn ? (unsigned __int128)as_signed(converted, dt) : converted);
                        if (s_neg != d_neg || s_mag != d_mag) {
                            status = WKY_INTERP_TRAP_OVERFLOW;
                            goto done;
                        }
                    }
                    locals[in->dst_local] = converted;
                }
                break;

            case MIR_OP_UNOP:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *dt = fn->locals[in->dst_local].type;
                    uint32_t w = type_bits(dt);
                    unsigned __int128 sv = mask_bits(locals[in->src_path.root_local], w);
                    unsigned __int128 out = sv;
                    if (in->sub_op == MIR_UN_NOT) out = sv ? 0u : 1u;
                    else if (in->sub_op == MIR_UN_BNOT) out = mask_bits(~sv, w);
                    else if (in->sub_op == MIR_UN_NEG) out = mask_bits(((unsigned __int128)0) - sv, w);
                    locals[in->dst_local] = out;
                }
                break;

            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP: {
                if (in->dst_local == MIR_NO_LOCAL || !in->has_src_path || !in->has_src2_path) break;
                const MirType *dt = fn->locals[in->dst_local].type;
                uint32_t w = type_bits(dt);
                int sgn = type_signed(dt);
                unsigned __int128 lu = mask_bits(locals[in->src_path.root_local], w);
                unsigned __int128 ru = mask_bits(locals[in->src2_path.root_local], w);
                __int128 ls = sext_bits(lu, w);
                __int128 rs = sext_bits(ru, w);
                unsigned __int128 out = 0;
                int checked = (in->op == MIR_OP_CHECKED_BINOP);
                __int128 smin = (w == 128u) ? (__int128)(((unsigned __int128)1) << 127)
                                            : -((__int128)1 << (w - 1u));
                __int128 smax = (w == 128u) ? (__int128)((((unsigned __int128)1) << 127) - 1u)
                                            : (((__int128)1 << (w - 1u)) - 1);
                unsigned __int128 umax = (w == 128u) ? ~((unsigned __int128)0)
                                                     : ((((unsigned __int128)1) << w) - 1u);
                switch (in->sub_op) {
                case MIR_BIN_ADD:
                    if (checked) {
                        if (sgn) {
                            __int128 res_s = 0;
                            if (__builtin_add_overflow(ls, rs, &res_s) || res_s < smin || res_s > smax) {
                                status = WKY_INTERP_TRAP_OVERFLOW; goto done;
                            }
                            out = mask_bits((unsigned __int128)res_s, w);
                        } else {
                            unsigned __int128 res_u = 0;
                            if (__builtin_add_overflow(lu, ru, &res_u) || res_u > umax) {
                                status = WKY_INTERP_TRAP_OVERFLOW; goto done;
                            }
                            out = res_u;
                        }
                    } else out = mask_bits(lu + ru, w);
                    break;
                case MIR_BIN_SUB:
                    if (checked) {
                        if (sgn) {
                            __int128 res_s = 0;
                            if (__builtin_sub_overflow(ls, rs, &res_s) || res_s < smin || res_s > smax) {
                                status = WKY_INTERP_TRAP_OVERFLOW; goto done;
                            }
                            out = mask_bits((unsigned __int128)res_s, w);
                        } else {
                            if (lu < ru) { status = WKY_INTERP_TRAP_OVERFLOW; goto done; }
                            out = mask_bits(lu - ru, w);
                        }
                    } else out = mask_bits(lu - ru, w);
                    break;
                case MIR_BIN_MUL:
                    if (checked) {
                        if (sgn) {
                            __int128 res_s = 0;
                            if (__builtin_mul_overflow(ls, rs, &res_s) || res_s < smin || res_s > smax) {
                                status = WKY_INTERP_TRAP_OVERFLOW; goto done;
                            }
                            out = mask_bits((unsigned __int128)res_s, w);
                        } else {
                            unsigned __int128 res_u = 0;
                            if (__builtin_mul_overflow(lu, ru, &res_u) || res_u > umax) {
                                status = WKY_INTERP_TRAP_OVERFLOW; goto done;
                            }
                            out = res_u;
                        }
                    } else out = mask_bits(lu * ru, w);
                    break;
                case MIR_BIN_DIV:
                    if (ru == 0) { status = WKY_INTERP_TRAP_DIV0; goto done; }
                    if (sgn && ls == smin && rs == -1) { status = WKY_INTERP_TRAP_OVERFLOW; goto done; }
                    out = sgn ? mask_bits((unsigned __int128)(ls / rs), w) : (lu / ru);
                    break;
                case MIR_BIN_MOD:
                    if (ru == 0) { status = WKY_INTERP_TRAP_DIV0; goto done; }
                    if (sgn && ls == smin && rs == -1) { status = WKY_INTERP_TRAP_OVERFLOW; goto done; }
                    out = sgn ? mask_bits((unsigned __int128)(ls % rs), w) : (lu % ru);
                    break;
                case MIR_BIN_AND: out = mask_bits(lu & ru, w); break;
                case MIR_BIN_OR:  out = mask_bits(lu | ru, w); break;
                case MIR_BIN_XOR: out = mask_bits(lu ^ ru, w); break;
                case MIR_BIN_SHL:
                    if (ru >= w) { status = WKY_INTERP_TRAP_SHIFT; goto done; }
                    out = mask_bits(lu << (unsigned)ru, w);
                    break;
                case MIR_BIN_SHR:
                    if (ru >= w) { status = WKY_INTERP_TRAP_SHIFT; goto done; }
                    out = sgn ? mask_bits((unsigned __int128)(ls >> (unsigned)ru), w) : (lu >> (unsigned)ru);
                    break;
                default: break;
                }
                locals[in->dst_local] = out;
                break;
            }

            case MIR_OP_CMP: {
                if (in->dst_local == MIR_NO_LOCAL || !in->has_src_path || !in->has_src2_path) break;
                const MirType *lt = fn->locals[in->src_path.root_local].type;
                uint32_t w = type_bits(lt);
                int sgn = type_signed(lt);
                unsigned __int128 lu = mask_bits(locals[in->src_path.root_local], w);
                unsigned __int128 ru = mask_bits(locals[in->src2_path.root_local], w);
                __int128 ls = sext_bits(lu, w);
                __int128 rs = sext_bits(ru, w);
                int c = 0;
                switch (in->sub_op) {
                case MIR_CMP_EQ: c = (lu == ru); break;
                case MIR_CMP_NE: c = (lu != ru); break;
                case MIR_CMP_LT: c = sgn ? (ls < rs) : (lu < ru); break;
                case MIR_CMP_LE: c = sgn ? (ls <= rs) : (lu <= ru); break;
                case MIR_CMP_GT: c = sgn ? (ls > rs) : (lu > ru); break;
                case MIR_CMP_GE: c = sgn ? (ls >= rs) : (lu >= ru); break;
                default: break;
                }
                locals[in->dst_local] = c ? 1u : 0u;
                break;
            }

            case MIR_OP_INTRINSIC: {
                if (in->dst_local == MIR_NO_LOCAL || !in->callee_name || in->arg_count != 2u ||
                    (strcmp(in->callee_name, "sat_add") != 0 &&
                     strcmp(in->callee_name, "sat_sub") != 0 &&
                     strcmp(in->callee_name, "sat_mul") != 0)) {
                    snprintf(err_buf, err_cap, "unsupported MIR intrinsic '%s' in interpreter",
                             in->callee_name ? in->callee_name : "?");
                    status = WKY_INTERP_ERROR;
                    goto done;
                }
                const MirType *dt = fn->locals[in->dst_local].type;
                uint32_t w = type_bits(dt);
                int sgn = type_signed(dt);
                unsigned __int128 lu = mask_bits(locals[in->args[0].path.root_local], w);
                unsigned __int128 ru = mask_bits(locals[in->args[1].path.root_local], w);
                __int128 ls = sext_bits(lu, w);
                __int128 rs = sext_bits(ru, w);
                __int128 smin = (w == 128u) ? (__int128)(((unsigned __int128)1) << 127)
                                            : -((__int128)1 << (w - 1u));
                __int128 smax = (w == 128u) ? (__int128)((((unsigned __int128)1) << 127) - 1u)
                                            : (((__int128)1 << (w - 1u)) - 1);
                unsigned __int128 umax = (w == 128u) ? ~((unsigned __int128)0)
                                                     : ((((unsigned __int128)1) << w) - 1u);
                unsigned __int128 out = 0;
                if (!strcmp(in->callee_name, "sat_add")) {
                    if (sgn) {
                        __int128 res_s = 0;
                        if (__builtin_add_overflow(ls, rs, &res_s) || res_s > smax) out = mask_bits((unsigned __int128)smax, w);
                        else if (res_s < smin) out = mask_bits((unsigned __int128)smin, w);
                        else out = mask_bits((unsigned __int128)res_s, w);
                    } else {
                        unsigned __int128 res_u = 0;
                        out = (__builtin_add_overflow(lu, ru, &res_u) || res_u > umax) ? umax : res_u;
                    }
                } else if (!strcmp(in->callee_name, "sat_sub")) {
                    if (sgn) {
                        __int128 res_s = 0;
                        if (__builtin_sub_overflow(ls, rs, &res_s) || res_s > smax) out = mask_bits((unsigned __int128)smax, w);
                        else if (res_s < smin) out = mask_bits((unsigned __int128)smin, w);
                        else out = mask_bits((unsigned __int128)res_s, w);
                    } else {
                        out = (lu < ru) ? 0u : (lu - ru);
                    }
                } else {
                    if (sgn) {
                        __int128 res_s = 0;
                        if (__builtin_mul_overflow(ls, rs, &res_s) || res_s > smax || res_s < smin) {
                            int neg = ((ls < 0) != (rs < 0));
                            out = mask_bits((unsigned __int128)(neg ? smin : smax), w);
                        } else {
                            out = mask_bits((unsigned __int128)res_s, w);
                        }
                    } else {
                        unsigned __int128 res_u = 0;
                        out = (__builtin_mul_overflow(lu, ru, &res_u) || res_u > umax) ? umax : res_u;
                    }
                }
                locals[in->dst_local] = out;
                break;
            }

            case MIR_OP_CALL: {
                const MirFunc *callee = in->callee_name ? mir_find_func(mod, in->callee_name) : NULL;
                if (!callee) {
                    snprintf(err_buf, err_cap, "unknown callee '%s'", in->callee_name ? in->callee_name : "?");
                    status = WKY_INTERP_ERROR;
                    goto done;
                }
                unsigned __int128 cargs[16];
                if (in->arg_count > 16) { status = WKY_INTERP_ERROR; goto done; }
                for (uint32_t ai = 0; ai < in->arg_count; ++ai)
                    cargs[ai] = locals[in->args[ai].path.root_local];
                unsigned __int128 rval = 0;
                status = exec_func(mod, callee, cargs, in->arg_count, steps_left, depth + 1,
                                   &rval, err_buf, err_cap);
                if (status != WKY_INTERP_OK) goto done;
                if (in->dst_local != MIR_NO_LOCAL)
                    locals[in->dst_local] = mask_bits(rval, type_bits(fn->locals[in->dst_local].type));
                break;
            }

            default:
                snprintf(err_buf, err_cap, "unsupported MIR opcode %d in interpreter", (int)in->op);
                status = WKY_INTERP_ERROR;
                goto done;
            }
        }
        const MirTerm *t = &blk->term;
        if (t->kind == MIR_TERM_BR && t->target < fn->block_count) {
            cur_bb = t->target;
        } else if (t->kind == MIR_TERM_COND_BR) {
            cur_bb = (locals[t->cond_local] != 0) ? t->target : t->else_target;
        } else if (t->kind == MIR_TERM_RET || t->kind == MIR_TERM_FAULT_RET) {
            if (result_out) {
                *result_out = t->has_ret_path ? locals[t->ret_path.root_local] : 0;
            }
            break;
        } else {
            snprintf(err_buf, err_cap, "invalid terminator in '%s'", fn->name);
            status = WKY_INTERP_ERROR;
            break;
        }
    }
done:
    free(locals);
    return status;
}

WkyInterpStatus mir_interp_call_u128(const MirModule *mod,
                                     const char *func_name,
                                     const unsigned __int128 *args,
                                     uint32_t arg_count,
                                     uint64_t max_steps,
                                     unsigned __int128 *result_out,
                                     char *err_buf, size_t err_cap) {
    const MirFunc *fn = mir_find_func(mod, func_name);
    if (!fn) {
        snprintf(err_buf, err_cap, "function '%s' not found in MIR module", func_name);
        return WKY_INTERP_ERROR;
    }
    if (arg_count > 16) {
        snprintf(err_buf, err_cap, "too many arguments calling '%s'", func_name);
        return WKY_INTERP_ERROR;
    }
    unsigned __int128 wargs[16];
    for (uint32_t i = 0; i < arg_count; ++i) wargs[i] = args ? args[i] : 0;
    unsigned __int128 wres = 0;
    uint64_t steps = max_steps ? max_steps : 1000000u;
    WkyInterpStatus st = exec_func(mod, fn, wargs, arg_count, &steps, 0, &wres, err_buf, err_cap);
    if (result_out) *result_out = wres;
    return st;
}

WkyInterpStatus mir_interp_call(const MirModule *mod,
                                const char *func_name,
                                const uint64_t *args,
                                uint32_t arg_count,
                                uint64_t max_steps,
                                uint64_t *result_out,
                                char *err_buf, size_t err_cap) {
    const MirFunc *fn = mir_find_func(mod, func_name);
    if (!fn) {
        snprintf(err_buf, err_cap, "function '%s' not found in MIR module", func_name);
        return WKY_INTERP_ERROR;
    }
    if (arg_count > 16) {
        snprintf(err_buf, err_cap, "too many arguments calling '%s'", func_name);
        return WKY_INTERP_ERROR;
    }
    unsigned __int128 wargs[16];
    for (uint32_t i = 0; i < arg_count; ++i) {
        const MirType *pt = (i < fn->param_count) ? fn->params[i].type : NULL;
        wargs[i] = type_signed(pt) ? (unsigned __int128)(__int128)(int64_t)args[i]
                                   : (unsigned __int128)args[i];
    }
    unsigned __int128 wres = 0;
    uint64_t steps = max_steps ? max_steps : 1000000u;
    WkyInterpStatus st = exec_func(mod, fn, wargs, arg_count, &steps, 0, &wres, err_buf, err_cap);
    if (result_out) *result_out = (uint64_t)wres;
    return st;
}
