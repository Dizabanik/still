#include "mir_build_internal.h"

uint32_t simd_elem_bytes(const MirType *t) {
    if (!t) return 4u;
    switch (t->kind) {
    case MIR_TY_I8:
    case MIR_TY_U8:
    case MIR_TY_BOOL:
    case MIR_TY_CHAR:
        return 1u;
    case MIR_TY_I16:
    case MIR_TY_U16:
    case MIR_TY_F16:
    case MIR_TY_BF16:
        return 2u;
    case MIR_TY_I32:
    case MIR_TY_U32:
    case MIR_TY_F32:
        return 4u;
    case MIR_TY_I64:
    case MIR_TY_U64:
    case MIR_TY_F64:
        return 8u;
    case MIR_TY_I128:
    case MIR_TY_U128:
        return 16u;
    default:
        return 4u;
    }
}

uint32_t simd_resolve_lanes(const MirModule *m, const MirFunc *fn, const MirType *elem,
                            uint64_t lanes, int is_native) {
    if (!is_native && lanes > 0) return (uint32_t)lanes;
    const char *feat = (fn && fn->target_feature && fn->target_feature[0])
                           ? fn->target_feature
                           : (m ? m->target_simd_feature : NULL);
    uint32_t nb = wky_simd_native_bytes(feat, m ? m->target_abi : NULL);
    uint32_t eb = elem ? simd_elem_bytes(elem) : 1u;
    uint32_t res = nb / (eb ? eb : 1u);
    if (res < 2u) res = 2u;
    if (res > 64u) res = 64u;
    return res;
}

static MirType *simd_make_resolved(BuildCtx *ctx, MirType *elem, uint64_t lanes, int is_native, int is_mask) {
    uint32_t rl = simd_resolve_lanes(ctx->mod, ctx->fn, is_mask ? NULL : elem, lanes, is_native);
    return is_mask ? mir_type_simd_mask(ctx->mod, rl, is_native)
                   : mir_type_simd(ctx->mod, elem, rl, is_native);
}

MirType *simd_lower_type_bm(BuildMod *bm, const Type *t, uint32_t line, const char *fn_name) {
    MirModule *m = bm->mod;
    if (t->kind == TYPE_SIMD_MASK) {
        uint64_t l = t->is_native_simd ? wky_simd_native_bytes(m->target_simd_feature, m->target_abi)
                                       : (uint64_t)(t->array_len > 0 ? t->array_len : 16);
        return mir_type_simd_mask(m, l, t->is_native_simd);
    }
    MirType *elem = lower_type_bm(bm, t->inner, line, fn_name);
    if (!elem) elem = mir_type_prim(m, MIR_TY_U8);
    uint64_t l = (uint64_t)(t->array_len > 0 ? t->array_len : 0);
    if (t->is_native_simd || l == 0) {
        uint32_t nb = wky_simd_native_bytes(m->target_simd_feature, m->target_abi);
        uint32_t eb = simd_elem_bytes(elem);
        l = nb / (eb ? eb : 1u);
        if (l < 2) l = 2;
        if (l > 64) l = 64;
    }
    return mir_type_simd(m, elem, l, t->is_native_simd);
}

MirType *simd_lower_type(BuildCtx *ctx, const Type *t, uint32_t line) {
    if (t->kind == TYPE_SIMD_MASK)
        return simd_make_resolved(ctx, NULL, (uint64_t)(t->array_len > 0 ? t->array_len : 0),
                                  t->is_native_simd, 1);
    MirType *elem = lower_type(ctx, t->inner, line);
    if (!elem) elem = mir_type_prim(ctx->mod, MIR_TY_U8);
    return simd_make_resolved(ctx, elem, (uint64_t)(t->array_len > 0 ? t->array_len : 0),
                              t->is_native_simd, 0);
}

static uint32_t ensure_i64_local(BuildCtx *ctx, uint32_t val, uint32_t line) {
    MirType *i64 = mir_type_prim(ctx->mod, MIR_TY_I64);
    if (val == MIR_NO_LOCAL) {
        uint32_t z = new_temp(ctx, i64, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_INT, .line = line, .dst_local = z, .int_imm = 0
        });
        return z;
    }
    MirType *vt = ctx->fn->locals[val].type;
    if (vt && vt->kind == MIR_TY_I64) return val;
    uint32_t c = new_temp(ctx, i64, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CAST, .line = line, .dst_local = c, .cast_type = i64,
        .has_src_path = 1, .src_path = mir_path_local(val)
    });
    return c;
}

uint32_t simd_splat_value(BuildCtx *ctx, uint32_t scalar_id, MirType *vec_ty, uint32_t line) {
    if (scalar_id == MIR_NO_LOCAL || !vec_ty || vec_ty->kind != MIR_TY_SIMD) return scalar_id;
    MirType *st = ctx->fn->locals[scalar_id].type;
    if (st && st->kind == MIR_TY_SIMD) return scalar_id;
    uint32_t elem_id = scalar_id;
    if (vec_ty->inner && st && st->kind != vec_ty->inner->kind) {
        uint32_t c = new_temp(ctx, vec_ty->inner, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CAST, .line = line, .dst_local = c, .cast_type = vec_ty->inner,
            .has_src_path = 1, .src_path = mir_path_local(scalar_id)
        });
        elem_id = c;
    }
    uint32_t dst = new_temp(ctx, vec_ty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SIMD_SPLAT, .line = line, .dst_local = dst,
        .has_src_path = 1, .src_path = mir_path_local(elem_id)
    });
    return dst;
}

static MirType *widen_elem_type(MirModule *m, const MirType *et) {
    if (!et) return NULL;
    switch (et->kind) {
    case MIR_TY_U8:  return mir_type_prim(m, MIR_TY_U16);
    case MIR_TY_I8:  return mir_type_prim(m, MIR_TY_I16);
    case MIR_TY_U16: return mir_type_prim(m, MIR_TY_U32);
    case MIR_TY_I16: return mir_type_prim(m, MIR_TY_I32);
    case MIR_TY_U32: return mir_type_prim(m, MIR_TY_U64);
    case MIR_TY_I32: return mir_type_prim(m, MIR_TY_I64);
    case MIR_TY_U64: return mir_type_prim(m, MIR_TY_U128);
    case MIR_TY_I64: return mir_type_prim(m, MIR_TY_I128);
    case MIR_TY_F32: return mir_type_prim(m, MIR_TY_F64);
    default: return NULL;
    }
}

static int eval_shuffle_lambda(ASTNode *expr, const char *param, int64_t val, int64_t *out) {
    if (!expr) return 0;
    switch (expr->type) {
    case NODE_LITERAL:
        *out = expr->data.literal.i64_val;
        return 1;
    case NODE_VAR_REF:
        if (expr->data.var_ref.name && !strcmp(expr->data.var_ref.name, param)) {
            *out = val;
            return 1;
        }
        return 0;
    case NODE_BINARY_OP: {
        int64_t l = 0, r = 0;
        if (!eval_shuffle_lambda(expr->data.bin_op.left, param, val, &l)) return 0;
        if (!eval_shuffle_lambda(expr->data.bin_op.right, param, val, &r)) return 0;
        switch (expr->data.bin_op.op) {
        case TOK_PLUS:    *out = l + r; return 1;
        case TOK_MINUS:   *out = l - r; return 1;
        case TOK_STAR:    *out = l * r; return 1;
        case TOK_SLASH:   if (r == 0) return 0; *out = l / r; return 1;
        case TOK_PERCENT: if (r == 0) return 0; *out = l % r; return 1;
        case TOK_AMP:     *out = l & r; return 1;
        case TOK_PIPE:    *out = l | r; return 1;
        case TOK_CARET:   *out = l ^ r; return 1;
        case TOK_SHL:     if (r < 0 || r >= 63) return 0; *out = l << r; return 1;
        case TOK_SHR:     if (r < 0 || r >= 63) return 0; *out = l >> r; return 1;
        default: return 0;
        }
    }
    default:
        return 0;
    }
}

static int lower_simd_slice_target(BuildCtx *ctx, ASTNode *slice_node, uint32_t line,
                                   uint64_t lanes, int writable, MirPath *out_base, uint32_t *out_offset) {
    if (slice_node->data.slice_index.step) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "SIMD memory operations require a contiguous range");
        return 0;
    }
    if (slice_node->data.slice_index.end || slice_node->data.slice_index.range_value) {
        ASTNode slice = *slice_node;
        slice.arg_mode = writable ? 2 : 0;
        uint32_t sub = lower_slice_value(ctx, &slice, lanes, 0);
        if (sub == MIR_NO_LOCAL) return 0;
        *out_base = mir_path_local(sub);
        *out_offset = ensure_i64_local(ctx, MIR_NO_LOCAL, line);
        return 1;
    }
    ASTNode *obj = slice_node->data.slice_index.object;
    MirPath base;
    if (!lower_path(ctx, obj, &base)) {
        uint32_t oid = lower_expr(ctx, obj);
        if (oid == MIR_NO_LOCAL) return 0;
        base = mir_path_local(oid);
    }
    uint32_t off = MIR_NO_LOCAL;
    ASTNode *start = slice_node->data.slice_index.start;
    if (start) {
        off = start->type == NODE_FROM_END
            ? lower_from_end_index(ctx, &base, obj, start->data.deref.expr, line)
            : lower_expr_as(ctx, start, mir_type_prim(ctx->mod, MIR_TY_I64));
        if (off == MIR_NO_LOCAL) return 0;
    }
    off = ensure_i64_local(ctx, off, line);
    *out_base = base;
    *out_offset = off;
    return 1;
}

int simd_try_lower_expr_as(BuildCtx *ctx, ASTNode *n, MirType *expected_ty, uint32_t *out_id) {
    if (!n || !expected_ty || expected_ty->kind != MIR_TY_SIMD) return 0;
    uint32_t line = resolve_src_line(n->line);
    MirType *vec_ty = expected_ty;

    /* `f32x8 a = prices[i..];` */
    if (n->type == NODE_SLICE_INDEX) {
        MirPath base;
        uint32_t off = MIR_NO_LOCAL;
        if (!lower_simd_slice_target(ctx, n, line, vec_ty->array_len, 0, &base, &off)) {
            *out_id = MIR_NO_LOCAL;
            return 1;
        }
        MirType *bt = mir_path_type(ctx, &base);
        MirType *unw = (bt && bt->kind == MIR_TY_VIEW_REF && bt->inner) ? bt->inner : bt;
        if (unw && unw->inner && vec_ty->inner && unw->inner->kind != vec_ty->inner->kind) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "SIMD slice load element type does not match destination vector type");
            *out_id = MIR_NO_LOCAL;
            return 1;
        }
        uint32_t dst = new_temp(ctx, vec_ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_SIMD_LOAD, .line = line, .dst_local = dst,
            .has_src_path = 1, .src_path = base,
            .has_src2_path = 1, .src2_path = mir_path_local(off)
        });
        *out_id = dst;
        return 1;
    }

    /* `u32x8 idx = 0..8;` */
    if (n->type == NODE_RANGE) {
        int64_t start_v = 0;
        if (n->data.range.left) {
            if (n->data.range.left->type != NODE_LITERAL) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "SIMD iota range bounds must be constant integers");
                *out_id = MIR_NO_LOCAL;
                return 1;
            }
            start_v = n->data.range.left->data.literal.i64_val;
        }
        if (n->data.range.right && n->data.range.right->type == NODE_LITERAL) {
            int64_t end_v = n->data.range.right->data.literal.i64_val;
            int64_t span = end_v - start_v + (n->data.range.is_inclusive ? 1 : 0);
            if (span != (int64_t)vec_ty->array_len) {
                char msg[160];
                snprintf(msg, sizeof(msg),
                         "SIMD iota range has %lld element(s), expected %llu lane(s)",
                         (long long)span, (unsigned long long)vec_ty->array_len);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                *out_id = MIR_NO_LOCAL;
                return 1;
            }
        }
        uint32_t dst = new_temp(ctx, vec_ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_SIMD_IOTA, .line = line, .dst_local = dst,
            .int_imm = start_v
        });
        *out_id = dst;
        return 1;
    }

    /* `u8x16 digits = "0123456789abcdef";` */
    if (n->type == NODE_STRING_LIT && vec_ty->inner && vec_ty->inner->kind == MIR_TY_U8) {
        size_t slen = n->data.str_lit.len;
        if (slen < vec_ty->array_len) {
            char msg[160];
            snprintf(msg, sizeof(msg),
                     "string literal has %zu byte(s), fewer than %llu SIMD lane(s)",
                     slen, (unsigned long long)vec_ty->array_len);
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
            *out_id = MIR_NO_LOCAL;
            return 1;
        }
        MirType *st = mir_type_view_slice(ctx->mod, MIR_ORIGIN_READ, mir_type_prim(ctx->mod, MIR_TY_U8));
        uint32_t s_id = new_temp(ctx, st, line);
        char *copy = arena_alloc(ctx->arena, slen + 1);
        if (slen && n->data.str_lit.s_val) memcpy(copy, n->data.str_lit.s_val, slen);
        copy[slen] = '\0';
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_STR, .line = line, .dst_local = s_id,
            .str_imm = copy, .str_len = slen, .is_static_origin = 1
        });
        uint32_t z = ensure_i64_local(ctx, MIR_NO_LOCAL, line);
        uint32_t dst = new_temp(ctx, vec_ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_SIMD_LOAD, .line = line, .dst_local = dst,
            .has_src_path = 1, .src_path = mir_path_local(s_id),
            .has_src2_path = 1, .src2_path = mir_path_local(z),
            .proof_flags = MIR_INSN_PROVED_TRAP_FREE,
            .int_imm = (int64_t)slen
        });
        *out_id = dst;
        return 1;
    }

    /* `u32x4 k = 7;` or broadcast from scalar expression */
    if (n->type == NODE_LITERAL) {
        uint32_t sc = lower_expr_as(ctx, n, vec_ty->inner);
        *out_id = simd_splat_value(ctx, sc, vec_ty, line);
        return 1;
    }
    return 0;
}

int simd_try_lower_binop(BuildCtx *ctx, ASTNode *n, int op, uint32_t l, MirType *lt,
                         uint32_t r, MirType *rt, uint32_t line, uint32_t *out_id) {
    (void)n;
    int l_vec = lt && lt->kind == MIR_TY_SIMD;
    int r_vec = rt && rt->kind == MIR_TY_SIMD;
    int l_mask = lt && lt->kind == MIR_TY_SIMD_MASK;
    int r_mask = rt && rt->kind == MIR_TY_SIMD_MASK;
    if (!l_vec && !r_vec && !l_mask && !r_mask) return 0;

    if (l_mask || r_mask) {
        if (!l_mask || !r_mask || lt->array_len != rt->array_len) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "SIMD mask binary operations require matching mask lane counts");
            *out_id = MIR_NO_LOCAL;
            return 1;
        }
        int is_cmp = 0, is_wrap = 0;
        int sub = tok_to_subop(op, &is_cmp, &is_wrap);
        if (op == TOK_ANDAND) sub = MIR_BIN_AND;
        else if (op == TOK_OROR) sub = MIR_BIN_OR;
        else if (sub != MIR_BIN_AND && sub != MIR_BIN_OR && sub != MIR_BIN_XOR &&
                 sub != MIR_CMP_EQ && sub != MIR_CMP_NE) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "unsupported operator on SIMD mask (use &, |, ^, ==, !=)");
            *out_id = MIR_NO_LOCAL;
            return 1;
        }
        uint32_t dst = new_temp(ctx, lt, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = is_cmp ? MIR_OP_SIMD_CMP : MIR_OP_SIMD_BINOP,
            .sub_op = (MirSubOp)sub, .line = line, .dst_local = dst,
            .has_src_path = 1, .src_path = mir_path_local(l),
            .has_src2_path = 1, .src2_path = mir_path_local(r),
            .int_imm = 1, .proof_flags = MIR_INSN_PROVED_TRAP_FREE
        });
        *out_id = dst;
        return 1;
    }

    MirType *vec_ty = l_vec ? lt : rt;
    if (l_vec && r_vec && !mir_types_equal(lt, rt)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "SIMD operands must have identical element type and lane count");
        *out_id = MIR_NO_LOCAL;
        return 1;
    }
    if (!l_vec) l = simd_splat_value(ctx, l, vec_ty, line);
    if (!r_vec) r = simd_splat_value(ctx, r, vec_ty, line);

    int mode = 0; /* 0=checked, 1=wrapping, 2=saturating */
    int sub = -1;
    int is_cmp = 0;
    if (op == TOK_PLUS_PCT)       { sub = MIR_BIN_ADD; mode = 1; }
    else if (op == TOK_MINUS_PCT) { sub = MIR_BIN_SUB; mode = 1; }
    else if (op == TOK_STAR_PCT)  { sub = MIR_BIN_MUL; mode = 1; }
    else if (op == TOK_PLUS_PIPE) { sub = MIR_BIN_ADD; mode = 2; }
    else if (op == TOK_MINUS_PIPE){ sub = MIR_BIN_SUB; mode = 2; }
    else if (op == TOK_STAR_PIPE) { sub = MIR_BIN_MUL; mode = 2; }
    else {
        int is_wrap = 0;
        sub = tok_to_subop(op, &is_cmp, &is_wrap);
        if (is_wrap && (sub == MIR_BIN_AND || sub == MIR_BIN_OR || sub == MIR_BIN_XOR))
            mode = 1;
    }
    if (sub < 0) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "unsupported binary operator on SIMD vector");
        *out_id = MIR_NO_LOCAL;
        return 1;
    }
    if (is_cmp) {
        MirType *mty = mir_type_simd_mask(ctx->mod, vec_ty->array_len, vec_ty->is_native_simd);
        uint32_t dst = new_temp(ctx, mty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_SIMD_CMP, .sub_op = (MirSubOp)sub, .line = line, .dst_local = dst,
            .has_src_path = 1, .src_path = mir_path_local(l),
            .has_src2_path = 1, .src2_path = mir_path_local(r),
            .proof_flags = MIR_INSN_PROVED_TRAP_FREE
        });
        *out_id = dst;
        return 1;
    }
    if (mode == 2 && !is_int_type(vec_ty->inner)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "saturating SIMD operators (+|, -|, *|) require integer lane types");
        *out_id = MIR_NO_LOCAL;
        return 1;
    }
    uint32_t dst = new_temp(ctx, vec_ty, line);
    int always_safe = (mode != 0) || is_float_type(vec_ty->inner);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SIMD_BINOP, .sub_op = (MirSubOp)sub, .line = line, .dst_local = dst,
        .has_src_path = 1, .src_path = mir_path_local(l),
        .has_src2_path = 1, .src2_path = mir_path_local(r),
        .int_imm = mode,
        .proof_flags = always_safe ? MIR_INSN_PROVED_TRAP_FREE : 0u,
        .is_unchecked = ctx->in_unchecked
    });
    *out_id = dst;
    return 1;
}

int simd_try_lower_assign(BuildCtx *ctx, ASTNode *target, ASTNode *value, uint32_t line) {
    if (!target) return 0;
    /* `out[i..] = a;` */
    if (target->type == NODE_SLICE_INDEX) {
        MirPath base;
        uint32_t off = MIR_NO_LOCAL;
        uint32_t rhs = lower_expr(ctx, value);
        if (rhs == MIR_NO_LOCAL) return 1;
        MirType *rt = ctx->fn->locals[rhs].type;
        if (!rt || rt->kind != MIR_TY_SIMD) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "slice assignment requires a SIMD vector on the right-hand side");
            return 1;
        }
        if (!lower_simd_slice_target(ctx, target, line, rt->array_len, 1, &base, &off)) return 1;
        MirType *bt = mir_path_type(ctx, &base);
        MirType *unw = (bt && bt->kind == MIR_TY_VIEW_REF && bt->inner) ? bt->inner : bt;
        if (unw && unw->kind == MIR_TY_VIEW_SLICE && unw->access == MIR_ORIGIN_READ) {
            mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name,
                                   "cannot SIMD-store through a read-only slice; declare parameter `mut []T`");
            return 1;
        }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_SIMD_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1, .dst_path = base,
            .has_src_path = 1, .src_path = mir_path_local(rhs),
            .has_src2_path = 1, .src2_path = mir_path_local(off)
        });
        return 1;
    }

    /* `bytes[m] = '_';` (masked store) or `out[idx] = g;` (scatter) */
    if (target->type == NODE_INDEX) {
        ASTNode *idx_node = target->data.index.index;
        MirType *idx_ast_ty = idx_node ? deduce_ast_type(ctx, idx_node, line) : NULL;
        if (!idx_ast_ty || (idx_ast_ty->kind != MIR_TY_SIMD && idx_ast_ty->kind != MIR_TY_SIMD_MASK))
            return 0;
        MirPath base;
        if (!lower_path(ctx, target->data.index.object, &base)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "SIMD masked store/scatter target must be addressable");
            return 1;
        }
        MirType *bt = mir_path_type(ctx, &base);
        MirType *unw = (bt && bt->kind == MIR_TY_VIEW_REF && bt->inner) ? bt->inner : bt;
        if (unw && unw->kind == MIR_TY_VIEW_SLICE && unw->access == MIR_ORIGIN_READ) {
            mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name,
                                   "cannot write through a read-only slice; declare parameter `mut []T`");
            return 1;
        }
        MirType *elem_ty = (unw && unw->inner) ? unw->inner : mir_type_prim(ctx->mod, MIR_TY_U8);
        uint32_t idx_id = lower_expr(ctx, idx_node);
        if (idx_id == MIR_NO_LOCAL) return 1;
        MirType *it = ctx->fn->locals[idx_id].type;
        MirType *vec_ty = mir_type_simd(ctx->mod, elem_ty, it->array_len, it->is_native_simd);
        uint32_t val_id = lower_expr_as(ctx, value, elem_ty);
        if (val_id == MIR_NO_LOCAL) return 1;
        MirType *vt = ctx->fn->locals[val_id].type;
        if (!vt || vt->kind != MIR_TY_SIMD)
            val_id = simd_splat_value(ctx, val_id, vec_ty, line);
        if (it->kind == MIR_TY_SIMD_MASK) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_SIMD_MASKED_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = base,
                .has_src_path = 1, .src_path = mir_path_local(val_id),
                .has_src2_path = 1, .src2_path = mir_path_local(idx_id)
            });
        } else {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_SIMD_SCATTER, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = base,
                .has_src_path = 1, .src_path = mir_path_local(idx_id),
                .has_src2_path = 1, .src2_path = mir_path_local(val_id)
            });
        }
        return 1;
    }
    return 0;
}

void simd_lower_for(BuildCtx *ctx, ASTNode *n, uint32_t line) {
    MirType *vec_ty = simd_lower_type(ctx, n->data.for_simd.vec_type, line);
    uint32_t lanes = (uint32_t)vec_ty->array_len;
    MirType *mask_ty = mir_type_simd_mask(ctx->mod, lanes, vec_ty->is_native_simd);
    MirType *i64_ty = mir_type_prim(ctx->mod, MIR_TY_I64);
    MirType *i64v_ty = mir_type_simd(ctx->mod, i64_ty, lanes, vec_ty->is_native_simd);

    MirPath src_path;
    if (!lower_path(ctx, n->data.for_simd.src_expr, &src_path)) {
        uint32_t sid = lower_expr(ctx, n->data.for_simd.src_expr);
        if (sid == MIR_NO_LOCAL) return;
        src_path = mir_path_local(sid);
    }
    uint32_t len_id = new_temp(ctx, i64_ty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SLICE_LEN, .line = line, .dst_local = len_id,
        .has_src_path = 1, .src_path = src_path
    });
    uint32_t idx_id = new_temp(ctx, i64_ty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_INT, .line = line, .dst_local = idx_id, .int_imm = 0
    });
    uint32_t step_const = new_temp(ctx, i64_ty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_INT, .line = line, .dst_local = step_const, .int_imm = (int64_t)lanes
    });
    uint32_t iota_id = new_temp(ctx, i64v_ty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SIMD_IOTA, .line = line, .dst_local = iota_id, .int_imm = 0
    });

    uint32_t hdr_bb = mir_add_block(ctx->mod, ctx->fn, "simd_hdr");
    uint32_t disp_bb = mir_add_block(ctx->mod, ctx->fn, "simd_disp");
    uint32_t full_bb = mir_add_block(ctx->mod, ctx->fn, "simd_full");
    uint32_t tail_bb = mir_add_block(ctx->mod, ctx->fn, "simd_tail");
    uint32_t body_bb = mir_add_block(ctx->mod, ctx->fn, "simd_body");
    uint32_t step_bb = mir_add_block(ctx->mod, ctx->fn, "simd_step");
    uint32_t exit_bb = mir_add_block(ctx->mod, ctx->fn, "simd_exit");
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr_bb };

    ctx->cur_bb = hdr_bb;
    uint32_t cond_id = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CMP, .sub_op = MIR_CMP_LT, .line = line, .dst_local = cond_id,
        .has_src_path = 1, .src_path = mir_path_local(idx_id),
        .has_src2_path = 1, .src2_path = mir_path_local(len_id)
    });
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
        .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond_id,
        .target = disp_bb, .else_target = exit_bb
    };

    uint32_t live_id = mir_add_local(ctx->mod, ctx->fn, n->data.for_simd.live_name, mask_ty, 0, MIR_MODE_COPY, (int)line);
    uint32_t chunk_id = mir_add_local(ctx->mod, ctx->fn, n->data.for_simd.chunk_name, vec_ty, 0, MIR_MODE_COPY, (int)line);

    /* Dispatch: unmasked full-width load when rem >= L (avoids scalarized masked loads on NEON/SSE),
     * masked zero-passthru load ONLY for the final partial tail chunk. */
    ctx->cur_bb = disp_bb;
    uint32_t rem_id = new_temp(ctx, i64_ty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_WRAP_BINOP, .sub_op = MIR_BIN_SUB, .line = line, .dst_local = rem_id,
        .has_src_path = 1, .src_path = mir_path_local(len_id),
        .has_src2_path = 1, .src2_path = mir_path_local(idx_id),
        .proof_flags = MIR_INSN_PROVED_TRAP_FREE
    });
    uint32_t is_full = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CMP, .sub_op = MIR_CMP_GE, .line = line, .dst_local = is_full,
        .has_src_path = 1, .src_path = mir_path_local(rem_id),
        .has_src2_path = 1, .src2_path = mir_path_local(step_const)
    });
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
        .kind = MIR_TERM_COND_BR, .line = line, .cond_local = is_full,
        .target = full_bb, .else_target = tail_bb
    };

    ctx->cur_bb = full_bb;
    uint32_t full_live = new_temp(ctx, mask_ty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SIMD_CMP, .sub_op = MIR_CMP_EQ, .line = line, .dst_local = full_live,
        .has_src_path = 1, .src_path = mir_path_local(iota_id),
        .has_src2_path = 1, .src2_path = mir_path_local(iota_id),
        .proof_flags = MIR_INSN_PROVED_TRAP_FREE
    });
    uint32_t full_chunk = new_temp(ctx, vec_ty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SIMD_LOAD, .line = line, .dst_local = full_chunk,
        .has_src_path = 1, .src_path = src_path,
        .has_src2_path = 1, .src2_path = mir_path_local(idx_id),
        .proof_flags = MIR_INSN_PROVED_TRAP_FREE
    });
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
        .has_dst_path = 1, .dst_path = mir_path_local(live_id),
        .has_src_path = 1, .src_path = mir_path_local(full_live), .has_dst_overwrite = 1
    });
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
        .has_dst_path = 1, .dst_path = mir_path_local(chunk_id),
        .has_src_path = 1, .src_path = mir_path_local(full_chunk), .has_dst_overwrite = 1
    });
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = body_bb };

    ctx->cur_bb = tail_bb;
    uint32_t rem_vec = simd_splat_value(ctx, rem_id, i64v_ty, line);
    uint32_t tail_live = new_temp(ctx, mask_ty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SIMD_CMP, .sub_op = MIR_CMP_LT, .line = line, .dst_local = tail_live,
        .has_src_path = 1, .src_path = mir_path_local(iota_id),
        .has_src2_path = 1, .src2_path = mir_path_local(rem_vec),
        .proof_flags = MIR_INSN_PROVED_TRAP_FREE
    });
    uint32_t tail_chunk = new_temp(ctx, vec_ty, line);
    MirCallArg *ma = arena_alloc(ctx->arena, sizeof(*ma));
    memset(ma, 0, sizeof(*ma));
    ma->path = mir_path_local(tail_live);
    ma->mode = MIR_MODE_COPY;
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SIMD_MASKED_LOAD, .line = line, .dst_local = tail_chunk,
        .has_src_path = 1, .src_path = src_path,
        .has_src2_path = 1, .src2_path = mir_path_local(idx_id),
        .args = ma, .arg_count = 1,
        .proof_flags = MIR_INSN_PROVED_TRAP_FREE
    });
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
        .has_dst_path = 1, .dst_path = mir_path_local(live_id),
        .has_src_path = 1, .src_path = mir_path_local(tail_live), .has_dst_overwrite = 1
    });
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
        .has_dst_path = 1, .dst_path = mir_path_local(chunk_id),
        .has_src_path = 1, .src_path = mir_path_local(tail_chunk), .has_dst_overwrite = 1
    });
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = body_bb };

    ctx->cur_bb = body_bb;

    LocalBind *saved_binds = ctx->binds;
    uint32_t saved_brk = ctx->break_bb, saved_cont = ctx->continue_bb;
    uint32_t saved_ld = ctx->loop_scope_depth;
    int saved_hl = ctx->has_loop;
    ctx->has_loop = 1;
    ctx->break_bb = exit_bb;
    ctx->continue_bb = step_bb;
    ctx->loop_scope_depth = ctx->scope_depth + 1;
    bind_local(ctx, n->data.for_simd.chunk_name, chunk_id);
    bind_local(ctx, n->data.for_simd.live_name, live_id);
    lower_stmt(ctx, n->data.for_simd.body);
    ctx->binds = saved_binds;
    ctx->break_bb = saved_brk;
    ctx->continue_bb = saved_cont;
    ctx->loop_scope_depth = saved_ld;
    ctx->has_loop = saved_hl;

    if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = step_bb };

    ctx->cur_bb = step_bb;
    uint32_t has_more = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CMP, .sub_op = MIR_CMP_GT, .line = line, .dst_local = has_more,
        .has_src_path = 1, .src_path = mir_path_local(rem_id),
        .has_src2_path = 1, .src2_path = mir_path_local(step_const)
    });
    uint32_t adv_bb = mir_add_block(ctx->mod, ctx->fn, "simd_adv");
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
        .kind = MIR_TERM_COND_BR, .line = line, .cond_local = has_more,
        .target = adv_bb, .else_target = exit_bb
    };
    ctx->cur_bb = adv_bb;
    uint32_t next_idx = new_temp(ctx, i64_ty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_WRAP_BINOP, .sub_op = MIR_BIN_ADD, .line = line, .dst_local = next_idx,
        .has_src_path = 1, .src_path = mir_path_local(idx_id),
        .has_src2_path = 1, .src2_path = mir_path_local(step_const),
        .proof_flags = MIR_INSN_PROVED_TRAP_FREE
    });
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
        .has_dst_path = 1, .dst_path = mir_path_local(idx_id),
        .has_src_path = 1, .src_path = mir_path_local(next_idx),
        .has_dst_overwrite = 1
    });
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr_bb };

    ctx->cur_bb = exit_bb;
}

int simd_try_lower_call(BuildCtx *ctx, const char *cname, ASTNode *n, MirType *expected_ty,
                        uint32_t line, uint32_t *out_id) {
    if (!cname) return 0;
    /* Reductions & mask queries */
    if (!strcmp(cname, "simd_sum") || !strcmp(cname, "simd_max") || !strcmp(cname, "simd_min") ||
        !strcmp(cname, "simd_mask_any") || !strcmp(cname, "simd_mask_all") ||
        !strcmp(cname, "simd_mask_first") || !strcmp(cname, "simd_mask_count") ||
        !strcmp(cname, "simd_mask_bits")) {
        if (!n->data.call.args || n->data.call.args->next) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "SIMD reduction expects exactly one argument");
            *out_id = MIR_NO_LOCAL;
            return 1;
        }
        uint32_t v = lower_expr(ctx, n->data.call.args);
        if (v == MIR_NO_LOCAL) { *out_id = MIR_NO_LOCAL; return 1; }
        MirType *vt = ctx->fn->locals[v].type;
        MirSimdRedOp rop = MIR_SIMD_RED_SUM;
        MirType *rty = NULL;
        if (!strcmp(cname, "simd_sum")) { rop = MIR_SIMD_RED_SUM; rty = vt->inner; }
        else if (!strcmp(cname, "simd_max")) { rop = MIR_SIMD_RED_MAX; rty = vt->inner; }
        else if (!strcmp(cname, "simd_min")) { rop = MIR_SIMD_RED_MIN; rty = vt->inner; }
        else if (!strcmp(cname, "simd_mask_any")) { rop = MIR_SIMD_RED_ANY; rty = mir_type_prim(ctx->mod, MIR_TY_BOOL); }
        else if (!strcmp(cname, "simd_mask_all")) { rop = MIR_SIMD_RED_ALL; rty = mir_type_prim(ctx->mod, MIR_TY_BOOL); }
        else if (!strcmp(cname, "simd_mask_first")) { rop = MIR_SIMD_RED_FIRST; rty = mir_type_prim(ctx->mod, MIR_TY_I64); }
        else if (!strcmp(cname, "simd_mask_count")) { rop = MIR_SIMD_RED_COUNT; rty = mir_type_prim(ctx->mod, MIR_TY_U64); }
        else { rop = MIR_SIMD_RED_BITS; rty = mir_type_prim(ctx->mod, MIR_TY_U64); }
        uint32_t dst = new_temp(ctx, rty ? rty : mir_type_prim(ctx->mod, MIR_TY_I64), line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_SIMD_REDUCE, .sub_op = (MirSubOp)rop, .line = line, .dst_local = dst,
            .has_src_path = 1, .src_path = mir_path_local(v),
            .proof_flags = MIR_INSN_PROVED_TRAP_FREE
        });
        *out_id = dst;
        return 1;
    }

    /* `wide(x)` */
    if (!strcmp(cname, "wide") && n->data.call.args && !n->data.call.args->next) {
        uint32_t v = lower_expr(ctx, n->data.call.args);
        if (v == MIR_NO_LOCAL) { *out_id = MIR_NO_LOCAL; return 1; }
        MirType *vt = ctx->fn->locals[v].type;
        if (!vt || vt->kind != MIR_TY_SIMD) return 0;
        MirType *we = widen_elem_type(ctx->mod, vt->inner);
        if (!we) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "wide() cannot widen 128-bit or non-numeric SIMD lane type");
            *out_id = MIR_NO_LOCAL;
            return 1;
        }
        MirType *wty = mir_type_simd(ctx->mod, we, vt->array_len, vt->is_native_simd);
        uint32_t dst = new_temp(ctx, wty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_SIMD_WIDE, .line = line, .dst_local = dst,
            .has_src_path = 1, .src_path = mir_path_local(v),
            .proof_flags = MIR_INSN_PROVED_TRAP_FREE
        });
        *out_id = dst;
        return 1;
    }

    /* `narrow<T>(w)` / `narrow_sat<T>(w)` — do not shadow user functions without `<T>` on non-SIMD args. */
    if ((!strcmp(cname, "narrow") || !strcmp(cname, "narrow_sat")) &&
        n->data.call.args && !n->data.call.args->next) {
        int has_targ = (n->data.call.callee && n->data.call.callee->data_type != NULL);
        if (!has_targ && mir_find_func(ctx->mod, cname)) return 0;
        int is_sat = !strcmp(cname, "narrow_sat");
        uint32_t v = lower_expr(ctx, n->data.call.args);
        if (v == MIR_NO_LOCAL) { *out_id = MIR_NO_LOCAL; return 1; }
        MirType *vt = ctx->fn->locals[v].type;
        if (!vt || vt->kind != MIR_TY_SIMD) {
            if (!has_targ) return 0;
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "narrow/narrow_sat requires a SIMD vector argument");
            *out_id = MIR_NO_LOCAL;
            return 1;
        }
        MirType *target_elem = (n->data.call.callee && n->data.call.callee->data_type)
                                   ? lower_type(ctx, n->data.call.callee->data_type, line)
                                   : ((expected_ty && expected_ty->kind == MIR_TY_SIMD) ? expected_ty->inner : NULL);
        if (!target_elem) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "narrow/narrow_sat requires an explicit element type (e.g. narrow<u8>(v))");
            *out_id = MIR_NO_LOCAL;
            return 1;
        }
        MirType *nty = mir_type_simd(ctx->mod, target_elem, vt->array_len, vt->is_native_simd);
        uint32_t dst = new_temp(ctx, nty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_SIMD_NARROW, .line = line, .dst_local = dst,
            .has_src_path = 1, .src_path = mir_path_local(v),
            .int_imm = is_sat ? 1 : 0,
            .proof_flags = is_sat ? MIR_INSN_PROVED_TRAP_FREE : 0u
        });
        *out_id = dst;
        return 1;
    }

    /* `unzip2<V>(s)` / `unzip3<V>(s)` */
    if ((!strcmp(cname, "unzip2") || !strcmp(cname, "unzip3")) &&
        n->data.call.args && !n->data.call.args->next) {
        uint32_t k = !strcmp(cname, "unzip3") ? 3u : 2u;
        MirType *vty = (n->data.call.callee && n->data.call.callee->data_type)
                           ? simd_lower_type(ctx, n->data.call.callee->data_type, line)
                           : NULL;
        if (!vty || vty->kind != MIR_TY_SIMD) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "unzip2/unzip3 requires a SIMD vector type argument (e.g. unzip3<u8x16>(s))");
            *out_id = MIR_NO_LOCAL;
            return 1;
        }
        MirPath base;
        uint32_t off = MIR_NO_LOCAL;
        ASTNode *arg0 = n->data.call.args;
        if (arg0->type == NODE_SLICE_INDEX) {
            if (!lower_simd_slice_target(ctx, arg0, line, k * vty->array_len, 0, &base, &off)) {
                *out_id = MIR_NO_LOCAL;
                return 1;
            }
        } else {
            if (!lower_path(ctx, arg0, &base)) {
                uint32_t aid = lower_expr(ctx, arg0);
                if (aid == MIR_NO_LOCAL) { *out_id = MIR_NO_LOCAL; return 1; }
                base = mir_path_local(aid);
            }
            off = ensure_i64_local(ctx, MIR_NO_LOCAL, line);
        }
        MirType *tup_ty = expected_ty;
        if (!tup_ty || tup_ty->kind != MIR_TY_STRUCT) {
            MirType *nt = n->data_type ? lower_type(ctx, n->data_type, line) : NULL;
            tup_ty = nt;
        }
        if (!tup_ty || tup_ty->kind != MIR_TY_STRUCT) {
            /* Synthesize tuple struct on demand if parser didn't stamp one */
            char tname[96];
            snprintf(tname, sizeof(tname), "__tuple_simd_%u_%s_%llu", k,
                     mir_type_kind_name(vty->inner->kind), (unsigned long long)vty->array_len);
            MirStruct *ms = mir_find_struct(ctx->mod, tname);
            if (!ms) {
                MirField *fs = arena_alloc(ctx->arena, sizeof(*fs) * k);
                for (uint32_t ci = 0; ci < k; ++ci) {
                    char fnm[8];
                    snprintf(fnm, sizeof(fnm), "_%u", ci);
                    fs[ci] = (MirField){ .name = arena_strdup(ctx->arena, fnm), .type = vty, .is_pub = 1 };
                }
                mir_add_struct(ctx->mod, tname, 0, 0, fs, k);
            }
            tup_ty = mir_type_struct(ctx->mod, tname, 0);
        }
        uint32_t dst = new_temp(ctx, tup_ty, line);
        for (uint32_t ci = 0; ci < k; ++ci) {
            uint32_t comp = new_temp(ctx, vty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_SIMD_UNZIP, .line = line, .dst_local = comp,
                .has_src_path = 1, .src_path = base,
                .has_src2_path = 1, .src2_path = mir_path_local(off),
                .int_imm = (int64_t)k, .variant_index = ci
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_field(ctx->arena, mir_path_local(dst), ci),
                .has_src_path = 1, .src_path = mir_path_local(comp)
            });
        }
        *out_id = dst;
        return 1;
    }

    /* Target-gated intrinsics: `std.simd.neon.*`, `std.simd.avx2.*`, `std.simd.avx512.*` */
    if (!strncmp(cname, "std_simd_neon_", 14) ||
        !strncmp(cname, "std_simd_avx2_", 14) ||
        !strncmp(cname, "std_simd_avx512_", 16)) {
        uint32_t argc = 0;
        for (ASTNode *a = n->data.call.args; a; a = a->next) argc++;
        MirCallArg *margs = argc ? arena_alloc(ctx->arena, sizeof(*margs) * argc) : NULL;
        uint32_t i = 0;
        for (ASTNode *a = n->data.call.args; a; a = a->next, ++i) {
            uint32_t aid = lower_expr(ctx, a);
            margs[i].path = mir_path_local(aid != MIR_NO_LOCAL ? aid : 0);
            margs[i].mode = MIR_MODE_COPY;
        }
        MirType *rty = n->data_type ? lower_type(ctx, n->data_type, line)
                                    : (expected_ty ? expected_ty : mir_type_prim(ctx->mod, MIR_TY_I64));
        if (!n->data_type && !expected_ty && argc > 0 &&
            ctx->fn->locals[margs[0].path.root_local].type &&
            ctx->fn->locals[margs[0].path.root_local].type->kind == MIR_TY_SIMD)
            rty = ctx->fn->locals[margs[0].path.root_local].type;
        uint32_t dst = (rty->kind == MIR_TY_VOID) ? MIR_NO_LOCAL : new_temp(ctx, rty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_SIMD_TARGET_INTRIN, .line = line, .dst_local = dst,
            .callee_name = arena_strdup(ctx->arena, cname),
            .args = margs, .arg_count = argc,
            .proof_flags = MIR_INSN_PROVED_TRAP_FREE
        });
        *out_id = dst;
        return 1;
    }

    return 0;
}

int simd_try_lower_member(BuildCtx *ctx, ASTNode *n, uint32_t line, uint32_t *out_id) {
    const char *mem = n->data.member_access.member;
    if (!mem || (strcmp(mem, "lo") != 0 && strcmp(mem, "hi") != 0)) return 0;
    MirType *ot = deduce_ast_type(ctx, n->data.member_access.object, line);
    if (!ot || ot->kind != MIR_TY_SIMD) return 0;
    uint32_t obj = lower_expr(ctx, n->data.member_access.object);
    if (obj == MIR_NO_LOCAL) { *out_id = MIR_NO_LOCAL; return 1; }
    MirType *vt = ctx->fn->locals[obj].type;
    uint32_t half = (uint32_t)(vt->array_len / 2);
    if (half < 1) half = 1;
    uint32_t start = !strcmp(mem, "hi") ? half : 0u;
    int32_t *lanes = arena_alloc(ctx->arena, sizeof(*lanes) * half);
    for (uint32_t i = 0; i < half; ++i) lanes[i] = (int32_t)(start + i);
    MirType *rty = mir_type_simd(ctx->mod, vt->inner, half, 0);
    uint32_t dst = new_temp(ctx, rty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SIMD_SHUFFLE, .line = line, .dst_local = dst,
        .has_src_path = 1, .src_path = mir_path_local(obj),
        .simd_lanes = lanes, .simd_lane_count = half,
        .proof_flags = MIR_INSN_PROVED_TRAP_FREE
    });
    *out_id = dst;
    return 1;
}

int simd_try_lower_index(BuildCtx *ctx, ASTNode *n, uint32_t line, uint32_t *out_id) {
    if (!n || n->type != NODE_INDEX) return 0;
    MirType *it = n->data.index.index ? deduce_ast_type(ctx, n->data.index.index, line) : NULL;
    if (!it || it->kind != MIR_TY_SIMD) return 0;
    uint32_t idx_id = lower_expr(ctx, n->data.index.index);
    if (idx_id == MIR_NO_LOCAL) { *out_id = MIR_NO_LOCAL; return 1; }
    MirType *idx_ty = ctx->fn->locals[idx_id].type;
    if (!is_int_type(idx_ty->inner)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "SIMD index vector must have integer lane type");
        *out_id = MIR_NO_LOCAL;
        return 1;
    }
    MirType *ot = deduce_ast_type(ctx, n->data.index.object, line);
    if (ot && ot->kind == MIR_TY_SIMD) {
        /* Table lookup: `digits[v >> 4]` */
        uint32_t tbl_id = lower_expr(ctx, n->data.index.object);
        if (tbl_id == MIR_NO_LOCAL) { *out_id = MIR_NO_LOCAL; return 1; }
        MirType *tbl_ty = ctx->fn->locals[tbl_id].type;
        MirType *rty = mir_type_simd(ctx->mod, tbl_ty->inner, idx_ty->array_len, idx_ty->is_native_simd);
        uint32_t dst = new_temp(ctx, rty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_SIMD_TBL, .line = line, .dst_local = dst,
            .has_src_path = 1, .src_path = mir_path_local(tbl_id),
            .has_src2_path = 1, .src2_path = mir_path_local(idx_id)
        });
        *out_id = dst;
        return 1;
    }
    /* Gather: `data[idx]` */
    MirPath base;
    if (!lower_path(ctx, n->data.index.object, &base)) {
        uint32_t oid = lower_expr(ctx, n->data.index.object);
        if (oid == MIR_NO_LOCAL) { *out_id = MIR_NO_LOCAL; return 1; }
        base = mir_path_local(oid);
    }
    MirType *bt = mir_path_type(ctx, &base);
    MirType *unw = (bt && bt->kind == MIR_TY_VIEW_REF && bt->inner) ? bt->inner : bt;
    MirType *elem_ty = (unw && unw->inner) ? unw->inner : mir_type_prim(ctx->mod, MIR_TY_I32);
    MirType *rty = mir_type_simd(ctx->mod, elem_ty, idx_ty->array_len, idx_ty->is_native_simd);
    uint32_t dst = new_temp(ctx, rty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SIMD_GATHER, .line = line, .dst_local = dst,
        .has_src_path = 1, .src_path = base,
        .has_src2_path = 1, .src2_path = mir_path_local(idx_id)
    });
    *out_id = dst;
    return 1;
}

int simd_try_lower_shuffle(BuildCtx *ctx, ASTNode *n, uint32_t line, uint32_t *out_id) {
    if (!n || n->type != NODE_SIMD_SHUFFLE) return 0;
    uint32_t v1 = lower_expr(ctx, n->data.simd_shuffle.target);
    if (v1 == MIR_NO_LOCAL) { *out_id = MIR_NO_LOCAL; return 1; }
    MirType *vt1 = ctx->fn->locals[v1].type;
    if (!vt1 || vt1->kind != MIR_TY_SIMD) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "SIMD shuffle requires a SIMD vector operand");
        *out_id = MIR_NO_LOCAL;
        return 1;
    }
    uint32_t v2 = MIR_NO_LOCAL;
    int64_t total_src = (int64_t)vt1->array_len;
    if (n->data.simd_shuffle.target2) {
        v2 = lower_expr(ctx, n->data.simd_shuffle.target2);
        if (v2 == MIR_NO_LOCAL) { *out_id = MIR_NO_LOCAL; return 1; }
        MirType *vt2 = ctx->fn->locals[v2].type;
        if (!vt2 || !mir_types_equal(vt1, vt2)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "two-vector SIMD shuffle requires matching vector types");
            *out_id = MIR_NO_LOCAL;
            return 1;
        }
        total_src *= 2;
    }

    uint32_t out_n = 0;
    int32_t tmp_lanes[64];
    if (n->data.simd_shuffle.is_slice) {
        uint32_t src_n = (uint32_t)vt1->array_len;
        if (n->data.simd_shuffle.slice_step == -1) {
            out_n = src_n;
            for (uint32_t i = 0; i < out_n; ++i) tmp_lanes[i] = (int32_t)(src_n - 1u - i);
        } else {
            out_n = src_n / 2u;
            uint32_t st = (uint32_t)n->data.simd_shuffle.slice_start;
            for (uint32_t i = 0; i < out_n; ++i) tmp_lanes[i] = (int32_t)(st + i * 2u);
        }
    } else if (n->data.simd_shuffle.is_lambda) {
        out_n = (uint32_t)vt1->array_len;
        for (uint32_t i = 0; i < out_n; ++i) {
            int64_t res = 0;
            if (!eval_shuffle_lambda(n->data.simd_shuffle.lambda_body,
                                     n->data.simd_shuffle.lambda_param, (int64_t)i, &res)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "SIMD shuffle lambda must be a pure constant integer expression of its index parameter");
                *out_id = MIR_NO_LOCAL;
                return 1;
            }
            if (res < 0 || res >= total_src) {
                char msg[160];
                snprintf(msg, sizeof(msg),
                         "SIMD shuffle lambda produced out-of-range lane index %lld (valid 0..%lld)",
                         (long long)res, (long long)(total_src - 1));
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                *out_id = MIR_NO_LOCAL;
                return 1;
            }
            tmp_lanes[i] = (int32_t)res;
        }
    } else {
        out_n = (uint32_t)n->data.simd_shuffle.index_count;
        for (uint32_t i = 0; i < out_n; ++i) {
            int32_t idx = n->data.simd_shuffle.indices[i];
            if (idx < 0 || idx >= total_src) {
                char msg[160];
                snprintf(msg, sizeof(msg),
                         "SIMD shuffle lane index %d out of bounds (valid 0..%lld)",
                         idx, (long long)(total_src - 1));
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                *out_id = MIR_NO_LOCAL;
                return 1;
            }
            tmp_lanes[i] = idx;
        }
    }
    int32_t *lanes = arena_alloc(ctx->arena, sizeof(*lanes) * (out_n ? out_n : 1u));
    memcpy(lanes, tmp_lanes, sizeof(*lanes) * out_n);
    MirType *rty = mir_type_simd(ctx->mod, vt1->inner, out_n, 0);
    uint32_t dst = new_temp(ctx, rty, line);
    MirInst inst = {
        .op = MIR_OP_SIMD_SHUFFLE, .line = line, .dst_local = dst,
        .has_src_path = 1, .src_path = mir_path_local(v1),
        .simd_lanes = lanes, .simd_lane_count = out_n,
        .proof_flags = MIR_INSN_PROVED_TRAP_FREE
    };
    if (v2 != MIR_NO_LOCAL) {
        inst.has_src2_path = 1;
        inst.src2_path = mir_path_local(v2);
    }
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, inst);
    *out_id = dst;
    return 1;
}

int simd_try_lower_ternary(BuildCtx *ctx, ASTNode *n, uint32_t line, uint32_t *out_id) {
    MirType *ct = deduce_ast_type(ctx, n->data.ternary.cond, line);
    if (!ct || ct->kind != MIR_TY_SIMD_MASK) return 0;
    uint32_t m_id = lower_expr(ctx, n->data.ternary.cond);
    uint32_t a_id = lower_expr(ctx, n->data.ternary.then_expr);
    uint32_t b_id = lower_expr(ctx, n->data.ternary.else_expr);
    if (m_id == MIR_NO_LOCAL || a_id == MIR_NO_LOCAL || b_id == MIR_NO_LOCAL) {
        *out_id = MIR_NO_LOCAL;
        return 1;
    }
    MirType *mt = ctx->fn->locals[m_id].type;
    MirType *at = ctx->fn->locals[a_id].type;
    MirType *bt = ctx->fn->locals[b_id].type;
    MirType *vec_ty = (at && at->kind == MIR_TY_SIMD) ? at
                    : ((bt && bt->kind == MIR_TY_SIMD) ? bt : NULL);
    if (!vec_ty) {
        MirType *elem = at ? at : (bt ? bt : mir_type_prim(ctx->mod, MIR_TY_I32));
        vec_ty = mir_type_simd(ctx->mod, elem, mt->array_len, mt->is_native_simd);
    }
    a_id = simd_splat_value(ctx, a_id, vec_ty, line);
    b_id = simd_splat_value(ctx, b_id, vec_ty, line);
    MirCallArg *ma = arena_alloc(ctx->arena, sizeof(*ma));
    memset(ma, 0, sizeof(*ma));
    ma->path = mir_path_local(m_id);
    ma->mode = MIR_MODE_COPY;
    uint32_t dst = new_temp(ctx, vec_ty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SIMD_SELECT, .line = line, .dst_local = dst,
        .has_src_path = 1, .src_path = mir_path_local(a_id),
        .has_src2_path = 1, .src2_path = mir_path_local(b_id),
        .args = ma, .arg_count = 1,
        .proof_flags = MIR_INSN_PROVED_TRAP_FREE
    });
    *out_id = dst;
    return 1;
}
