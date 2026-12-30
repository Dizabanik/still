#include "mir_build_internal.h"

static uint32_t lower_mixed_sign_cmp(BuildCtx *ctx, MirSubOp cmp, uint32_t lhs,
                                     uint32_t rhs, int signed_left, uint32_t line) {
    uint32_t signed_id = signed_left ? lhs : rhs;
    uint32_t unsigned_id = signed_left ? rhs : lhs;
    MirType *signed_type = ctx->fn->locals[signed_id].type;
    MirType *unsigned_type = ctx->fn->locals[unsigned_id].type;
    MirType *bool_type = mir_type_prim(ctx->mod, MIR_TY_BOOL);
    uint32_t zero = new_temp(ctx, signed_type, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_INT, .line = line, .dst_local = zero
    });

    /* A negative signed operand is always below an unsigned operand. */
    int true_when_negative = cmp == MIR_CMP_NE ||
        (signed_left ? (cmp == MIR_CMP_LT || cmp == MIR_CMP_LE)
                     : (cmp == MIR_CMP_GT || cmp == MIR_CMP_GE));
    uint32_t sign_test = new_temp(ctx, bool_type, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CMP, .sub_op = true_when_negative ? MIR_CMP_LT : MIR_CMP_GE,
        .line = line, .dst_local = sign_test,
        .has_src_path = 1, .src_path = mir_path_local(signed_id),
        .has_src2_path = 1, .src2_path = mir_path_local(zero)
    });
    uint32_t magnitude = new_temp(ctx, unsigned_type, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CAST, .line = line, .dst_local = magnitude, .cast_type = unsigned_type,
        .int_imm = MIR_CAST_LOSSY, .has_src_path = 1, .src_path = mir_path_local(signed_id)
    });
    uint32_t magnitude_test = new_temp(ctx, bool_type, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CMP, .sub_op = cmp, .line = line, .dst_local = magnitude_test,
        .has_src_path = 1, .src_path = mir_path_local(signed_left ? magnitude : unsigned_id),
        .has_src2_path = 1, .src2_path = mir_path_local(signed_left ? unsigned_id : magnitude)
    });
    uint32_t dst = new_temp(ctx, bool_type, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_WRAP_BINOP, .sub_op = true_when_negative ? MIR_BIN_OR : MIR_BIN_AND,
        .line = line, .dst_local = dst,
        .has_src_path = 1, .src_path = mir_path_local(sign_test),
        .has_src2_path = 1, .src2_path = mir_path_local(magnitude_test)
    });
    return dst;
}

static int ast_definitely_diverges(const ASTNode *s) {
    if (!s) return 0;
    switch (s->type) {
    case NODE_RETURN:
    case NODE_BREAK:
    case NODE_CONTINUE:
        return 1;
    case NODE_BLOCK:
        for (const ASTNode *st = s->data.block.stmts; st; st = st->next)
            if (ast_definitely_diverges(st)) return 1;
        return 0;
    case NODE_IF:
        return s->data.if_stmt.else_block &&
               ast_definitely_diverges(s->data.if_stmt.then_block) &&
               ast_definitely_diverges(s->data.if_stmt.else_block);
    case NODE_MATCH:
        if (!s->data.match_stmt.arms) return 0;
        for (const ASTNode *a = s->data.match_stmt.arms; a; a = a->next)
            if (!ast_definitely_diverges(a->data.match_arm.body)) return 0;
        return 1;
    default:
        return 0;
    }
}

static int find_from_variant(const MirModule *m, const MirType *enum_ty, const MirType *src_ty,
                             const MirEnum **enum_out, uint32_t *vidx_out, int *ambig_out) {
    *enum_out = NULL;
    *vidx_out = 0;
    *ambig_out = 0;
    if (!m || !enum_ty || enum_ty->kind != MIR_TY_ENUM || !enum_ty->name || !src_ty) return 0;
    const MirEnum *e = mir_find_enum(m, enum_ty->name);
    if (!e) return 0;
    int found = 0;
    for (uint32_t i = 0; i < e->variant_count; ++i) {
        if (!e->variants[i].is_from || e->variants[i].payload_count != 1) continue;
        if (mir_types_equal(e->variants[i].payload_types[0], src_ty)) {
            if (found) { *ambig_out = 1; return 0; }
            *enum_out = e;
            *vidx_out = i;
            found = 1;
        }
    }
    return found;
}

static int sequence_type(const MirType *type) {
    return type && (type->kind == MIR_TY_VIEW_SLICE || type->kind == MIR_TY_ARRAY ||
                    type->kind == MIR_TY_STRIDE);
}

static int comparable_element(const MirType *type) {
    return type && (is_int_type(type) || type->kind == MIR_TY_BOOL ||
                    type->kind == MIR_TY_F32 || type->kind == MIR_TY_F64);
}

static uint32_t lower_slice_compare(BuildCtx *ctx, MirSubOp cmp, uint32_t a, uint32_t b,
                                    int constant_time, uint32_t line) {
    const MirType *left = ctx->fn->locals[a].type, *right = ctx->fn->locals[b].type;
    if (!sequence_type(left) || !sequence_type(right) || !comparable_element(left->inner) ||
        !mir_types_equal(left->inner, right->inner) ||
        (constant_time && is_float_type(left->inner))) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "slice comparison needs matching comparable scalar element types");
        return MIR_NO_LOCAL;
    }
    if (!constant_time && (left->is_secret || right->is_secret || ctx->fn->assurance.is_secret)) {
        mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                               "data-dependent comparison is forbidden for secret slices; use ct_eq");
        return MIR_NO_LOCAL;
    }
    uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SLICE_COMPARE, .sub_op = cmp, .line = line, .dst_local = dst,
        .has_src_path = 1, .src_path = mir_path_local(a), .has_src2_path = 1, .src2_path = mir_path_local(b),
        .int_imm = constant_time
    });
    return dst;
}

static uint32_t lower_slice_query(BuildCtx *ctx, uint32_t haystack, uint32_t needle,
                                  unsigned query, uint32_t line) {
    if (haystack == MIR_NO_LOCAL || needle == MIR_NO_LOCAL) return MIR_NO_LOCAL;
    const MirType *type = ctx->fn->locals[haystack].type, *value = ctx->fn->locals[needle].type;
    int substring = type && type->kind != MIR_TY_STRIDE && value && value->kind != MIR_TY_STRIDE &&
        is_byte_slice_type(type) && is_byte_slice_type(value) &&
        mir_types_equal(type->inner, value->inner);
    if (!sequence_type(type) || !comparable_element(type->inner) ||
        (!substring && !mir_types_equal(type->inner, value))) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "slice search needs a matching scalar element or a byte substring");
        return MIR_NO_LOCAL;
    }
    if (type->is_secret || value->is_secret || ctx->fn->assurance.is_secret) {
        mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                               "data-dependent search is forbidden for secret slices");
        return MIR_NO_LOCAL;
    }
    MirType *result = query == MIR_SLICE_CONTAINS ? mir_type_prim(ctx->mod, MIR_TY_BOOL) :
        query == MIR_SLICE_COUNT_MATCHES ? mir_type_prim(ctx->mod, MIR_TY_U64) :
        mir_type_option(ctx->mod, mir_type_prim(ctx->mod, MIR_TY_I64));
    uint32_t dst = new_temp(ctx, result, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SLICE_QUERY, .line = line, .dst_local = dst, .int_imm = query,
        .has_src_path = 1, .src_path = mir_path_local(haystack),
        .has_src2_path = 1, .src2_path = mir_path_local(needle)
    });
    return dst;
}

uint32_t lower_comparison(BuildCtx *ctx, MirSubOp cmp, uint32_t l, uint32_t r, uint32_t line) {
    if (is_byte_slice_type(ctx->fn->locals[l].type) && is_byte_slice_type(ctx->fn->locals[r].type)) {
        if (ctx->fn->assurance.is_secret || ctx->fn->locals[l].type->is_secret || ctx->fn->locals[r].type->is_secret)
            return lower_slice_compare(ctx, cmp, l, r, 0, line);
        MirType *cmp_type = mir_type_prim(ctx->mod, MIR_TY_I32);
        uint32_t order = new_temp(ctx, cmp_type, line);
        MirCallArg *args = arena_alloc(ctx->arena, sizeof(*args) * 2);
        memset(args, 0, sizeof(*args) * 2);
        args[0].path = mir_path_local(l); args[0].mode = MIR_MODE_READ;
        args[1].path = mir_path_local(r); args[1].mode = MIR_MODE_READ;
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_INTRINSIC, .line = line, .dst_local = order,
            .callee_name = "__wky_str_cmp", .args = args, .arg_count = 2
        });
        uint32_t zero = new_temp(ctx, cmp_type, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_INT, .line = line, .dst_local = zero, .int_imm = 0
        });
        l = order;
        r = zero;
    } else if (sequence_type(ctx->fn->locals[l].type) || sequence_type(ctx->fn->locals[r].type)) {
        return lower_slice_compare(ctx, cmp, l, r, 0, line);
    }
    uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CMP, .sub_op = cmp, .line = line, .dst_local = dst,
        .has_src_path = 1, .src_path = mir_path_local(l),
        .has_src2_path = 1, .src2_path = mir_path_local(r)
    });
    return dst;
}

static int is_reduction(const char *name) {
    return name && (!strcmp(name, "sum") || !strcmp(name, "min") ||
                    !strcmp(name, "max") || !strcmp(name, "dot"));
}

static uint32_t lower_reduction(BuildCtx *ctx, const char *name, ASTNode *first, ASTNode *second,
                                uint32_t line) {
    uint32_t count = second ? 2 : 1;
    MirCallArg *args = arena_alloc(ctx->arena, sizeof(*args) * count);
    ASTNode *operands[] = {first, second};
    MirType *element = NULL;
    for (uint32_t i = 0; i < count; ++i) {
        args[i] = (MirCallArg){.mode = MIR_MODE_READ};
        if (!lower_path(ctx, operands[i], &args[i].path)) {
            uint32_t local = lower_expr(ctx, operands[i]);
            if (local == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            args[i].path = mir_path_local(local);
        }
        MirType *type = mir_path_type(ctx, &args[i].path);
        if (type && type->kind == MIR_TY_VIEW_REF) type = type->inner;
        if (!type || (type->kind != MIR_TY_VIEW_SLICE && type->kind != MIR_TY_ARRAY &&
                      type->kind != MIR_TY_STRIDE) ||
            (!is_int_type(type->inner) && !is_float_type(type->inner)) ||
            (element && !mir_types_equal(element, type->inner))) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "reduction needs numeric arrays, slices or strides with matching element types");
            return MIR_NO_LOCAL;
        }
        element = type->inner;
    }
    MirType *result = element;
    if ((!strcmp(name, "sum") || !strcmp(name, "dot")) &&
        element->kind != MIR_TY_I128 && element->kind != MIR_TY_U128) {
        MirTypeKind rk = is_float_type(element) ? MIR_TY_F64 :
            (element->kind == MIR_TY_U8 || element->kind == MIR_TY_U16 ||
             element->kind == MIR_TY_U32 || element->kind == MIR_TY_U64) ? MIR_TY_U64 : MIR_TY_I64;
        result = mir_type_prim(ctx->mod, rk);
    }
    uint32_t dst = new_temp(ctx, result, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_INTRINSIC, .line = line, .dst_local = dst,
        .callee_name = name, .args = args, .arg_count = count
    });
    return dst;
}

static int slice_constant(const ASTNode *expr, int64_t *value) {
    if (!expr) return 0;
    if (expr->type == NODE_LITERAL && expr->data_type &&
        expr->data_type->kind >= TYPE_I8 && expr->data_type->kind <= TYPE_U64) {
        *value = expr->data.literal.i64_val;
        return 1;
    }
    if (expr->type == NODE_BINARY_OP) {
        int64_t left, right;
        if (!slice_constant(expr->data.bin_op.left, &left) ||
            !slice_constant(expr->data.bin_op.right, &right)) return 0;
        switch (expr->data.bin_op.op) {
        case TOK_PLUS: return !__builtin_add_overflow(left, right, value);
        case TOK_MINUS: return !__builtin_sub_overflow(left, right, value);
        case TOK_STAR: return !__builtin_mul_overflow(left, right, value);
        case TOK_SLASH:
        case TOK_PERCENT:
            if (!right || (left == INT64_MIN && right == -1)) return 0;
            *value = expr->data.bin_op.op == TOK_SLASH ? left / right : left % right;
            return 1;
        default: break;
        }
    }
    return 0;
}

static int fixed_slice_count(const ASTNode *range, uint64_t *length) {
    const ASTNode *start = range->data.slice_index.start, *end = range->data.slice_index.end;
    int64_t lo = 0, hi = 0;
    if (range->data.slice_index.step || range->data.slice_index.get_range || range->data.slice_index.get_element ||
        range->data.slice_index.clamp_range) return 0;
    if (range->data.slice_index.has_length && slice_constant(end, &hi) && hi >= 0) {
        *length = (uint64_t)hi;
        return 1;
    }
    if (start && start->type == NODE_FROM_END) {
        if (!slice_constant(start->data.deref.expr, &lo) || lo < 0 ||
            (end && (end->type != NODE_FROM_END || !slice_constant(end->data.deref.expr, &hi) || hi < 0)) ||
            lo < hi) return 0;
        *length = (uint64_t)(lo - hi) + (unsigned)(end && range->data.slice_index.is_inclusive);
        return 1;
    }
    if ((start && !slice_constant(start, &lo)) || !slice_constant(end, &hi) || lo < 0 || hi < lo)
        return 0;
    *length = (uint64_t)(hi - lo) + (unsigned)range->data.slice_index.is_inclusive;
    return 1;
}

static void emit_slice_copy(BuildCtx *ctx, MirPath destination, MirPath source,
                            const MirPath *backing, uint32_t line) {
    MirInst copy = {.op = MIR_OP_SLICE_COPY, .line = line, .dst_local = MIR_NO_LOCAL,
        .has_dst_path = 1, .dst_path = destination, .has_src_path = 1, .src_path = source};
    if (backing) {
        copy.args = arena_alloc(ctx->arena, sizeof(*copy.args));
        copy.args[0] = (MirCallArg){.mode = MIR_MODE_MUT, .path = *backing};
        copy.arg_count = 1;
    }
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, copy);
}

static uint32_t slice_i64(BuildCtx *ctx, int64_t value, uint32_t line) {
    uint32_t local = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_INT, .line = line, .dst_local = local, .int_imm = value
    });
    return local;
}

static int range_storage(BuildCtx *ctx, const MirType *type) {
    const MirStruct *st = type && type->kind == MIR_TY_STRUCT && type->name &&
        !strcmp(type->name, "$$range") ? mir_find_struct(ctx->mod, type->name) : NULL;
    return st && st->field_count == 4 &&
           st->fields[0].type->kind == MIR_TY_I64 &&
           st->fields[1].type->kind == MIR_TY_I64 &&
           st->fields[2].type->kind == MIR_TY_I64 &&
           st->fields[3].type->kind == MIR_TY_U64;
}

static uint32_t lower_range_bound(BuildCtx *ctx, ASTNode *expr, unsigned *flags,
                                   unsigned unsigned_bit, uint32_t line);

static uint32_t lower_range_pair(BuildCtx *ctx, ASTNode *range, MirType *storage, uint32_t line) {
    if (!range_storage(ctx, storage)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "range expression requires an expected `range` type");
        return MIR_NO_LOCAL;
    }
    ASTNode *lo = range->data.range.left, *hi = range->data.range.right, *step = range->data.range.step;
    unsigned flags = (range->data.range.is_inclusive ? MIR_SLICE_INCLUSIVE : 0) |
                     (range->data.range.has_length ? MIR_SLICE_COUNT : 0);
    if (lo) {
        flags |= MIR_SLICE_START;
        if (lo->type == NODE_FROM_END) {
            flags |= MIR_SLICE_START_FROM_END;
            lo = lo->data.deref.expr;
        }
    }
    if (hi) {
        flags |= MIR_SLICE_END;
        if (hi->type == NODE_FROM_END) {
            if (range->data.range.has_length) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "the length after '..+' is a count");
                return MIR_NO_LOCAL;
            }
            flags |= MIR_SLICE_END_FROM_END;
            hi = hi->data.deref.expr;
        }
    }
    if (step) flags |= MIR_SLICE_STEP;
    unsigned bound_flags = flags | MIR_SLICE_OPTION;
    uint32_t begin = lo ? lower_range_bound(ctx, lo, &bound_flags, MIR_SLICE_UNSIGNED_START, line) : slice_i64(ctx, 0, line);
    uint32_t end = hi ? lower_range_bound(ctx, hi, &bound_flags, MIR_SLICE_UNSIGNED_END, line) : slice_i64(ctx, 0, line);
    flags |= bound_flags & (MIR_SLICE_UNSIGNED_START | MIR_SLICE_UNSIGNED_END);
    if (begin != MIR_NO_LOCAL && ctx->fn->locals[begin].type->kind == MIR_TY_U64) {
        uint32_t bits = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CAST, .line = line, .dst_local = bits,
            .cast_type = mir_type_prim(ctx->mod, MIR_TY_I64), .int_imm = MIR_CAST_LOSSY,
            .has_src_path = 1, .src_path = mir_path_local(begin)
        });
        begin = bits;
    }
    if (end != MIR_NO_LOCAL && ctx->fn->locals[end].type->kind == MIR_TY_U64) {
        uint32_t bits = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CAST, .line = line, .dst_local = bits,
            .cast_type = mir_type_prim(ctx->mod, MIR_TY_I64), .int_imm = MIR_CAST_LOSSY,
            .has_src_path = 1, .src_path = mir_path_local(end)
        });
        end = bits;
    }
    uint32_t stride = step ? lower_slice_endpoint(ctx, step, line) : slice_i64(ctx, 0, line);
    if (begin == MIR_NO_LOCAL || end == MIR_NO_LOCAL || stride == MIR_NO_LOCAL) return MIR_NO_LOCAL;
    uint32_t flag_val = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_U64), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_INT, .line = line, .dst_local = flag_val, .int_imm = (int64_t)flags
    });
    uint32_t result = new_temp(ctx, storage, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_NULL, .line = line, .dst_local = result, .is_static_origin = 1
    });
    uint32_t values[] = {begin, end, stride, flag_val};
    for (uint32_t i = 0; i < 4; ++i)
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1, .dst_path = mir_path_field(ctx->arena, mir_path_local(result), i),
            .has_src_path = 1, .src_path = mir_path_local(values[i])
        });
    return result;
}

static void emit_fixed_spread(BuildCtx *ctx, uint32_t array, uint64_t start, uint64_t length,
                              uint32_t source, MirType *element, uint32_t line) {
    MirPath backing = mir_path_local(array);
    uint32_t lo = slice_i64(ctx, (int64_t)start, line), hi = slice_i64(ctx, (int64_t)(start + length), line);
    uint32_t target = new_temp(ctx, mir_type_view_slice(ctx->mod, MIR_ORIGIN_READ, element), line);
    MirCallArg *end = arena_alloc(ctx->arena, sizeof(*end));
    *end = (MirCallArg){.mode = MIR_MODE_COPY, .path = mir_path_local(hi)};
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SLICE_SUB, .line = line, .dst_local = target,
        .has_src_path = 1, .src_path = backing,
        .has_src2_path = 1, .src2_path = mir_path_local(lo),
        .arg_count = 1, .args = end, .int_imm = MIR_SLICE_START | MIR_SLICE_END | MIR_SLICE_WRITE_TARGET
    });
    emit_slice_copy(ctx, mir_path_local(target), mir_path_local(source), &backing, line);
}

void lower_slice_copy_assignment(BuildCtx *ctx, ASTNode *target, ASTNode *source, uint32_t line) {
    uint64_t destination_length, source_length;
    if (source->type == NODE_SLICE_INDEX && fixed_slice_count(target, &destination_length) &&
        fixed_slice_count(source, &source_length) && destination_length != source_length) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "slice copy requires equal range lengths");
        return;
    }
    MirPath src;
    if (!lower_path(ctx, source, &src)) {
        uint32_t val = lower_expr(ctx, source);
        if (val == MIR_NO_LOCAL) return;
        src = mir_path_local(val);
    }
    ASTNode range = *target;
    range.arg_mode = 0;
    uint32_t dst = lower_slice_value(ctx, &range, 0, MIR_SLICE_WRITE_TARGET);
    if (dst == MIR_NO_LOCAL) return;
    const MirBlock *block = &ctx->fn->blocks[ctx->cur_bb];
    MirPath backing = block->insts[block->inst_count - 1].src_path;
    emit_slice_copy(ctx, mir_path_local(dst), src, &backing, line);
}

uint32_t lower_slice_endpoint(BuildCtx *ctx, ASTNode *expr, uint32_t line) {
    MirType *type = deduce_ast_type(ctx, expr, line);
    if (type && !is_int_type(type)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "slice bounds must be integers");
        return MIR_NO_LOCAL;
    }
    uint32_t local = lower_expr_as(ctx, expr, mir_type_prim(ctx->mod, MIR_TY_I64));
    if (local != MIR_NO_LOCAL && ctx->fn->locals[local].type->kind != MIR_TY_I64) {
        if (is_int_type(ctx->fn->locals[local].type))
            return checked_conversion(ctx, mir_path_local(local), mir_type_prim(ctx->mod, MIR_TY_I64), line);
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "slice bounds must be integers");
        return MIR_NO_LOCAL;
    }
    return local;
}

static uint32_t lower_range_bound(BuildCtx *ctx, ASTNode *expr, unsigned *flags,
                                   unsigned unsigned_bit, uint32_t line) {
    if (!expr) return MIR_NO_LOCAL;
    if (*flags & (MIR_SLICE_OPTION | MIR_SLICE_CLAMP)) {
        MirType *type = deduce_ast_type(ctx, expr, line);
        if (type && type->kind == MIR_TY_U64) {
            *flags |= unsigned_bit;
            return lower_expr(ctx, expr);
        }
    }
    return lower_slice_endpoint(ctx, expr, line);
}

static int lower_vec_edit_method(BuildCtx *ctx, const char *name, ASTNode *receiver,
                                 ASTNode *arg, uint32_t line, uint32_t *out_id) {
    int is_try = !strncmp(name, "try_", 4);
    const char *base_name = is_try ? name + 4 : name;
    int kind = !strcmp(base_name, "drain") ? MIR_VEC_DRAIN : !strcmp(base_name, "splice") ? MIR_VEC_SPLICE :
               !strcmp(base_name, "insert") ? MIR_VEC_INSERT : !strcmp(base_name, "extend") ? MIR_VEC_EXTEND : -1;
    if (kind < 0) return 0;
    *out_id = MIR_NO_LOCAL;
    int needs_two = kind == MIR_VEC_SPLICE || kind == MIR_VEC_INSERT;
    int needs_range = kind == MIR_VEC_SPLICE || kind == MIR_VEC_DRAIN;
    MirType *arg_ty = (needs_range && arg && arg->type != NODE_RANGE) ? deduce_ast_type(ctx, arg, line) : NULL;
    int dyn_range = needs_range && arg && arg->type != NODE_RANGE && range_storage(ctx, arg_ty);
    if (!arg || (needs_two ? !arg->next || arg->next->next : arg->next != NULL) ||
        (needs_range && arg->type != NODE_RANGE && !dyn_range)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "vec edit needs the expected range, index or source sequence");
        return 1;
    }
    MirPath destination;
    if (!lower_path(ctx, receiver, &destination)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "vec edit needs a writable vec binding");
        return 1;
    }
    MirType *vec = mir_path_type(ctx, &destination);
    ASTNode *value = kind == MIR_VEC_DRAIN ? NULL : needs_two ? arg->next : arg;
    uint32_t src = value ? lower_expr_as(ctx, value, kind == MIR_VEC_INSERT ? vec->inner : NULL) : MIR_NO_LOCAL;
    if (value && src == MIR_NO_LOCAL) return 1;
    if (dyn_range) {
        uint32_t rlocal = lower_expr(ctx, arg);
        if (rlocal == MIR_NO_LOCAL) return 1;
        unsigned flags = MIR_SLICE_DYN_RANGE | (is_try ? MIR_SLICE_OPTION : 0);
        MirCallArg *rarg = arena_alloc(ctx->arena, sizeof(*rarg));
        *rarg = (MirCallArg){.mode = MIR_MODE_COPY, .path = mir_path_local(rlocal)};
        uint32_t dst = is_try ? new_temp(ctx, mir_type_option(ctx->mod, mir_type_prim(ctx->mod, MIR_TY_I64)), line)
                              : MIR_NO_LOCAL;
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_VEC_EDIT, .line = line, .dst_local = dst,
            .has_dst_path = 1, .dst_path = destination,
            .has_src_path = src != MIR_NO_LOCAL, .src_path = mir_path_local(src),
            .args = rarg, .arg_count = 1, .int_imm = (unsigned)kind | (flags << MIR_VEC_EDIT_RANGE_SHIFT)
        });
        *out_id = dst;
        return 1;
    }
    ASTNode *lo = needs_range ? arg->data.range.left : kind == MIR_VEC_INSERT ? arg : NULL;
    ASTNode *hi = needs_range ? arg->data.range.right : NULL;
    ASTNode *step = needs_range ? arg->data.range.step : NULL;
    unsigned flags = needs_range ? (arg->data.range.is_inclusive ? MIR_SLICE_INCLUSIVE : 0) |
                                   (arg->data.range.has_length ? MIR_SLICE_COUNT : 0) |
                                   (step ? MIR_SLICE_STEP : 0) : 0;
    if (is_try) flags |= MIR_SLICE_OPTION;
    if (step) {
        int64_t step_const = 0;
        if (!is_try && slice_constant(step, &step_const)) {
            if (step_const == 0) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "vec edit step cannot be zero");
                return 1;
            }
            if (kind == MIR_VEC_SPLICE && step_const != 1) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "splice requires a contiguous range (unit step)");
                return 1;
            }
        }
    }
    MirCallArg *bounds = (lo || hi || step) ? arena_alloc(ctx->arena, 3 * sizeof(*bounds)) : NULL;
    uint32_t count = 0;
    ASTNode *ends[] = {lo, hi};
    unsigned present[] = {MIR_SLICE_START, MIR_SLICE_END};
    unsigned from_end[] = {MIR_SLICE_START_FROM_END, MIR_SLICE_END_FROM_END};
    unsigned uns_bits[] = {MIR_SLICE_UNSIGNED_START, MIR_SLICE_UNSIGNED_END};
    for (unsigned i = 0; i < 2; ++i) {
        ASTNode *bound = ends[i];
        if (!bound) continue;
        flags |= present[i];
        if (bound->type == NODE_FROM_END) {
            if (i == 1 && (flags & MIR_SLICE_COUNT)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "the length after '..+' is a count");
                return 1;
            }
            flags |= from_end[i];
            bound = bound->data.deref.expr;
        }
        int64_t constant;
        if (!is_try && slice_constant(bound, &constant) && constant < 0) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "constant vec edit bound is negative");
            return 1;
        }
        uint32_t local = lower_range_bound(ctx, bound, &flags, uns_bits[i], line);
        if (local == MIR_NO_LOCAL) return 1;
        bounds[count++] = (MirCallArg){.mode = MIR_MODE_COPY, .path = mir_path_local(local)};
    }
    if (step) {
        uint32_t step_local = lower_slice_endpoint(ctx, step, line);
        if (step_local == MIR_NO_LOCAL) return 1;
        bounds[count++] = (MirCallArg){.mode = MIR_MODE_COPY, .path = mir_path_local(step_local)};
    }
    uint32_t dst = is_try ? new_temp(ctx, mir_type_option(ctx->mod, mir_type_prim(ctx->mod, MIR_TY_I64)), line)
                          : MIR_NO_LOCAL;
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_VEC_EDIT, .line = line, .dst_local = dst,
        .has_dst_path = 1, .dst_path = destination,
        .has_src_path = src != MIR_NO_LOCAL, .src_path = mir_path_local(src),
        .args = bounds, .arg_count = count, .int_imm = (unsigned)kind | (flags << MIR_VEC_EDIT_RANGE_SHIFT)
    });
    *out_id = dst;
    return 1;
}

void lower_slice_split(BuildCtx *ctx, ASTNode *split, uint32_t line) {
    ASTNode *object = split->data.slice_split.object, *index = split->data.slice_split.index;
    MirPath base;
    if (!lower_path(ctx, object, &base)) {
        uint32_t local = lower_expr(ctx, object);
        if (local == MIR_NO_LOCAL) return;
        base = mir_path_local(local);
    }
    MirType *storage = mir_path_type(ctx, &base);
    if (storage && storage->kind == MIR_TY_VIEW_REF) storage = storage->inner;
    if (!storage || (storage->kind != MIR_TY_VIEW_SLICE && storage->kind != MIR_TY_ARRAY)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "split_at requires a contiguous array or slice");
        return;
    }
    int from_end = index->type == NODE_FROM_END;
    if (from_end) index = index->data.deref.expr;
    int64_t constant;
    if (slice_constant(index, &constant) && (constant < 0 ||
        (storage->kind == MIR_TY_ARRAY && (uint64_t)constant > storage->array_len))) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "constant split index is out of bounds");
        return;
    }
    MirOriginAccess access = split->arg_mode == 2 ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ;
    int text = split->data.slice_split.view_type ? split->data.slice_split.view_type->is_text
                                                 : (split->data_type && split->data_type->is_text);
    if (text && access == MIR_ORIGIN_MUT) {
        mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name,
                               "str cannot split into writable views");
        return;
    }
    uint32_t point = lower_slice_endpoint(ctx, index, line);
    if (point == MIR_NO_LOCAL) return;
    MirType *view = mir_type_view_slice(ctx->mod, access, storage->inner);
    const char *left = split->data.slice_split.left->data.var_decl.name;
    const char *right = split->data.slice_split.right->data.var_decl.name;
    uint32_t first = mir_add_local(ctx->mod, ctx->fn, left, view, 0, MIR_MODE_COPY, (int)line);
    uint32_t second = mir_add_local(ctx->mod, ctx->fn, right, view, 0, MIR_MODE_COPY, (int)line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SLICE_SPLIT, .line = line, .dst_local = first,
        .has_dst_path = 1, .dst_path = mir_path_local(second),
        .has_src_path = 1, .src_path = base, .has_src2_path = 1, .src2_path = mir_path_local(point),
        .int_imm = (from_end ? MIR_SLICE_START_FROM_END : 0) | (text ? MIR_SLICE_UTF8 : 0)
    });
    bind_local(ctx, left, first);
    bind_local(ctx, right, second);
}

uint32_t lower_slice_split_value(BuildCtx *ctx, ASTNode *split, uint32_t line) {
    ASTNode *object = split->data.slice_split.object, *index = split->data.slice_split.index;
    int fallible = split->data.slice_split.is_fallible;
    MirPath base;
    if (!lower_path(ctx, object, &base)) {
        uint32_t local = lower_expr(ctx, object);
        if (local == MIR_NO_LOCAL) return MIR_NO_LOCAL;
        base = mir_path_local(local);
    }
    MirType *storage = mir_path_type(ctx, &base);
    if (storage && storage->kind == MIR_TY_VIEW_REF) storage = storage->inner;
    if (!storage || (storage->kind != MIR_TY_VIEW_SLICE && storage->kind != MIR_TY_ARRAY)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               fallible ? "try_split_at requires a contiguous array or slice"
                                        : "split_at requires a contiguous array or slice");
        return MIR_NO_LOCAL;
    }
    int from_end = index->type == NODE_FROM_END;
    if (from_end) index = index->data.deref.expr;
    int64_t constant;
    if (!fallible && slice_constant(index, &constant) && (constant < 0 ||
        (storage->kind == MIR_TY_ARRAY && (uint64_t)constant > storage->array_len))) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "constant split index is out of bounds");
        return MIR_NO_LOCAL;
    }
    MirOriginAccess access = split->arg_mode == 2 ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ;
    int text = split->data.slice_split.view_type && split->data.slice_split.view_type->is_text;
    if (text && access == MIR_ORIGIN_MUT) {
        mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name,
                               "str cannot split into writable views");
        return MIR_NO_LOCAL;
    }
    unsigned flags = (fallible ? MIR_SLICE_OPTION : MIR_SLICE_TUPLE) |
                     (from_end ? MIR_SLICE_START_FROM_END : 0) |
                     (text ? MIR_SLICE_UTF8 : 0);
    uint32_t point = lower_range_bound(ctx, index, &flags, MIR_SLICE_UNSIGNED_START, line);
    if (point == MIR_NO_LOCAL) return MIR_NO_LOCAL;
    MirType *result_ty = lower_type(ctx, split->data_type, line);
    uint32_t dst = new_temp(ctx, result_ty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SLICE_SPLIT, .line = line, .dst_local = dst,
        .has_src_path = 1, .src_path = base, .has_src2_path = 1, .src2_path = mir_path_local(point),
        .int_imm = flags
    });
    return dst;
}

static int ast_is_text(const ASTNode *object) {
    const Type *type = object->data_type;
    if (type && (type->kind == TYPE_REF || type->kind == TYPE_AMP)) type = type->inner;
    return type && type->is_text;
}

uint32_t lower_from_end_index(BuildCtx *ctx, const MirPath *base, ASTNode *object, ASTNode *offset, uint32_t line) {
    MirType *type = mir_path_type(ctx, base);
    if (type && type->kind == MIR_TY_VIEW_REF) type = type->inner;
    if (!type || (type->kind != MIR_TY_ARRAY && type->kind != MIR_TY_VIEW_SLICE &&
                  type->kind != MIR_TY_STRIDE && type->kind != MIR_TY_VEC)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "from-end indexing requires a length-bearing array, slice or vec");
        return MIR_NO_LOCAL;
    }
    int64_t constant;
    int from_literal = object->type == NODE_STRING_LIT;
    uint64_t size = from_literal ? object->data.str_lit.len : type->array_len;
    int known = (type->kind == MIR_TY_ARRAY || from_literal) && slice_constant(offset, &constant);
    if (known && (constant <= 0 || (uint64_t)constant > size)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "constant from-end index is out of bounds");
        return MIR_NO_LOCAL;
    }
    uint32_t right = lower_slice_endpoint(ctx, offset, line);
    if (right == MIR_NO_LOCAL) return MIR_NO_LOCAL;
    MirType *i64 = mir_type_prim(ctx->mod, MIR_TY_I64);
    uint32_t length = new_temp(ctx, i64, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SLICE_LEN, .line = line, .dst_local = length, .has_src_path = 1, .src_path = *base
    });
    uint32_t index = new_temp(ctx, i64, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CHECKED_BINOP, .sub_op = MIR_BIN_SUB, .line = line, .dst_local = index,
        .has_src_path = 1, .src_path = mir_path_local(length),
        .has_src2_path = 1, .src2_path = mir_path_local(right)
    });
    if (ast_is_text(object)) {
        if (from_literal && known) {
            unsigned char byte = (unsigned char)object->data.str_lit.s_val[size - (uint64_t)constant];
            if ((byte & 0xc0) == 0x80) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "constant from-end str index splits a UTF-8 character");
                return MIR_NO_LOCAL;
            }
        } else {
            static const char message[] = "Whisky: trap: from-end str index splits a UTF-8 character\n";
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_RANGE_GUARD, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_src_path = 1, .src_path = *base, .has_src2_path = 1, .src2_path = mir_path_local(index),
                .int_imm = MIR_SLICE_UTF8, .str_imm = message, .str_len = sizeof(message) - 1
            });
        }
    }
    return index;
}

uint32_t lower_slice_value(BuildCtx *ctx, ASTNode *n, uint64_t exact_length, unsigned flags) {
    uint32_t line = resolve_src_line(n->line);
    ASTNode *object = n->data.slice_index.object;
    ASTNode *start = n->data.slice_index.start;
    ASTNode *end = n->data.slice_index.end;
    ASTNode *step = n->data.slice_index.step;
    ASTNode one = {.type = NODE_LITERAL};
    Type integer = {.kind = TYPE_I64};
    if (n->data.slice_index.get_element) {
        one.data_type = &integer;
        one.data.literal.i64_val = 1;
        end = &one;
        flags |= MIR_SLICE_OPTION | MIR_SLICE_ELEMENT | MIR_SLICE_COUNT;
        if (start && start->type == NODE_FROM_END && ast_is_text(object)) flags |= MIR_SLICE_UTF8;
    }
    if (n->data.slice_index.get_range) flags |= MIR_SLICE_OPTION;
    if (n->data.slice_index.clamp_range) flags |= MIR_SLICE_CLAMP;
    MirPath path;
    if (!lower_path(ctx, object, &path)) {
        uint32_t obj = lower_expr(ctx, object);
        if (obj == MIR_NO_LOCAL) return MIR_NO_LOCAL;
        path = mir_path_local(obj);
    }
    MirType *base = mir_path_type(ctx, &path);
    MirType *container = base && base->kind == MIR_TY_VIEW_REF ? base->inner : base;
    MirOriginAccess access = n->arg_mode == 2 ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ;
    if (!container || (container->kind != MIR_TY_ARRAY && container->kind != MIR_TY_VIEW_SLICE &&
        container->kind != MIR_TY_VEC && container->kind != MIR_TY_RAW_PTR)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "slice range requires an array, slice, vec or raw pointer");
        return MIR_NO_LOCAL;
    }
    if (container->kind == MIR_TY_RAW_PTR) {
        if (!ctx->in_unsafe && !ctx->fn->is_unsafe) {
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                   "slicing a raw pointer requires an unsafe block");
            return MIR_NO_LOCAL;
        }
        if (!end || (start && start->type == NODE_FROM_END) || end->type == NODE_FROM_END ||
            (flags & MIR_SLICE_CLAMP)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "slicing a raw pointer requires an explicit upper bound and has no end origin");
            return MIR_NO_LOCAL;
        }
    }
    if (start && start->type == NODE_FROM_END) {
        flags |= MIR_SLICE_START_FROM_END;
        start = start->data.deref.expr;
    }
    if (end && end->type == NODE_FROM_END) {
        if (n->data.slice_index.has_length) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "the length after '..+' is a count");
            return MIR_NO_LOCAL;
        }
        flags |= MIR_SLICE_END_FROM_END;
        end = end->data.deref.expr;
    }
    if (n->data.slice_index.has_length) flags |= MIR_SLICE_COUNT;
    if (n->data.slice_index.is_inclusive) flags |= MIR_SLICE_INCLUSIVE;
    const Type *view_type = n->data_type && n->data_type->kind == TYPE_OPTION ? n->data_type->inner : n->data_type;
    if (view_type && view_type->is_text) flags |= MIR_SLICE_UTF8;
    if (step) {
        int64_t constant;
        if (exact_length || (flags & (MIR_SLICE_UTF8 | MIR_SLICE_WRITE_TARGET)) ||
            container->kind == MIR_TY_RAW_PTR) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "step needs a contiguous array, slice or vec and produces a stride view");
            return MIR_NO_LOCAL;
        }
        if (slice_constant(step, &constant) && !constant && !(flags & MIR_SLICE_OPTION)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, "slice step cannot be zero");
            return MIR_NO_LOCAL;
        }
        flags |= MIR_SLICE_STEP;
    }
    if ((flags & MIR_SLICE_UTF8) && (access == MIR_ORIGIN_MUT || (flags & MIR_SLICE_WRITE_TARGET))) {
        mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name,
                               "a str range cannot produce a writable view");
        return MIR_NO_LOCAL;
    }

    int64_t lo = 0, hi = 0;
    int64_t known_length = container->kind == MIR_TY_ARRAY ? (int64_t)container->array_len :
                           object->type == NODE_STRING_LIT ? (int64_t)object->data.str_lit.len : -1;
    ASTNode *range_value = n->data.slice_index.range_value;
    int lo_known = !range_value && (!start || slice_constant(start, &lo));
    int hi_known = !range_value && (end ? slice_constant(end, &hi) : known_length >= 0);
    if (!end) hi = known_length;
    int invalid = 0;
    if ((flags & MIR_SLICE_START_FROM_END) && lo_known) {
        invalid |= lo < 0;
        lo_known = known_length >= 0 && !__builtin_sub_overflow(known_length, lo, &lo);
    }
    if ((flags & MIR_SLICE_END_FROM_END) && hi_known) {
        invalid |= hi < 0;
        hi_known = known_length >= 0 && !__builtin_sub_overflow(known_length, hi, &hi);
    }
    invalid |= (lo_known && (lo < 0 || (known_length >= 0 && lo > known_length))) || (hi_known && hi < 0);
    if (end && hi_known && (flags & MIR_SLICE_INCLUSIVE)) {
        invalid |= lo_known && hi < lo;
        invalid |= __builtin_add_overflow(hi, (int64_t)1, &hi);
    }
    if ((flags & MIR_SLICE_COUNT) && hi_known) {
        hi_known = lo_known;
        if (lo_known) invalid |= __builtin_add_overflow(lo, hi, &hi);
    }
    invalid |= (lo_known && hi_known && hi < lo) || (hi_known && known_length >= 0 && hi > known_length);
    if (invalid && !(flags & (MIR_SLICE_OPTION | MIR_SLICE_CLAMP))) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "constant slice range is out of bounds");
        return MIR_NO_LOCAL;
    }
    if (exact_length && lo_known && hi_known && (uint64_t)(hi - lo) != exact_length) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "slice range length must equal the number of SIMD lanes");
        return MIR_NO_LOCAL;
    }
    if ((flags & MIR_SLICE_UTF8) && object->type == NODE_STRING_LIT && lo_known && hi_known && !invalid &&
        !(flags & (MIR_SLICE_OPTION | MIR_SLICE_CLAMP))) {
        const unsigned char *bytes = (const unsigned char *)object->data.str_lit.s_val;
        if ((lo < known_length && (bytes[lo] & 0xc0) == 0x80) ||
            (hi < known_length && (bytes[hi] & 0xc0) == 0x80)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "constant str range splits a UTF-8 character");
            return MIR_NO_LOCAL;
        }
        flags &= ~MIR_SLICE_UTF8;
    }

    uint32_t start_local = MIR_NO_LOCAL, end_local = MIR_NO_LOCAL, range_local = MIR_NO_LOCAL;
    if (range_value) {
        range_local = lower_expr(ctx, range_value);
        if (range_local == MIR_NO_LOCAL) return MIR_NO_LOCAL;
        if (!range_storage(ctx, ctx->fn->locals[range_local].type)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "subscript range has an invalid type");
            return MIR_NO_LOCAL;
        }
        flags |= MIR_SLICE_DYN_RANGE;
    } else {
        start_local = lower_range_bound(ctx, start, &flags, MIR_SLICE_UNSIGNED_START, line);
        end_local = lower_range_bound(ctx, end, &flags, MIR_SLICE_UNSIGNED_END, line);
    }
    uint32_t step_local = step ? lower_slice_endpoint(ctx, step, line) : MIR_NO_LOCAL;
    if ((!range_value && ((start && start_local == MIR_NO_LOCAL) || (end && end_local == MIR_NO_LOCAL))) ||
        (step && step_local == MIR_NO_LOCAL)) return MIR_NO_LOCAL;
    MirType *elem = container->inner;
    MirType *type = flags & MIR_SLICE_ELEMENT ? mir_type_view_ref(ctx->mod, access, elem)
        : step ? mir_type_stride(ctx->mod, access, elem) : mir_type_view_slice(ctx->mod, access, elem);
    if (flags & MIR_SLICE_OPTION) type = mir_type_option(ctx->mod, type);
    uint32_t dst = new_temp(ctx, type, line);
    MirInst inst = {
        .op = MIR_OP_SLICE_SUB, .line = line, .dst_local = dst,
        .has_src_path = 1, .src_path = path,
        .int_imm = flags | (range_value ? 0 :
                           ((start_local != MIR_NO_LOCAL ? MIR_SLICE_START : 0) |
                            (end_local != MIR_NO_LOCAL ? MIR_SLICE_END : 0))),
        .cast_type = exact_length ? mir_type_array(ctx->mod, elem, exact_length) : NULL,
        .is_unchecked = ctx->in_unchecked
    };
    if (range_value) {
        inst.has_src2_path = 1;
        inst.src2_path = mir_path_local(range_local);
        if (step) {
            inst.args = arena_alloc(ctx->arena, sizeof(*inst.args));
            inst.args[inst.arg_count++] = (MirCallArg){.path = mir_path_local(step_local), .mode = MIR_MODE_COPY};
        }
    } else {
        if (start_local != MIR_NO_LOCAL) {
            inst.has_src2_path = 1;
            inst.src2_path = mir_path_local(start_local);
        }
        if (end_local != MIR_NO_LOCAL || step) {
            inst.args = arena_alloc(ctx->arena, sizeof(*inst.args) * ((end_local != MIR_NO_LOCAL) + (step != NULL)));
            if (end_local != MIR_NO_LOCAL)
                inst.args[inst.arg_count++] = (MirCallArg){.path = mir_path_local(end_local), .mode = MIR_MODE_COPY};
            if (step) inst.args[inst.arg_count++] = (MirCallArg){.path = mir_path_local(step_local), .mode = MIR_MODE_COPY};
        }
    }
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, inst);
    return dst;
}

uint32_t lower_expr_as_impl(BuildCtx *ctx, ASTNode *n, MirType *expected_ty) {
    if (!n) return MIR_NO_LOCAL;
    uint32_t line = resolve_src_line(n->line);
    MirType *ty = n->data_type ? lower_type(ctx, n->data_type, line)
                               : (expected_ty ? expected_ty : mir_type_prim(ctx->mod, MIR_TY_I32));
    uint32_t simd_id = MIR_NO_LOCAL;
    if (simd_try_lower_expr_as(ctx, n, expected_ty, &simd_id)) return simd_id;
    uint32_t torch_id = MIR_NO_LOCAL;
    if (torch_try_lower_expr(ctx, n, expected_ty, &torch_id)) return torch_id;

    switch (n->type) {
    case NODE_LITERAL: {
        int lit_is_u128 = n->data.literal.is_u128;
        unsigned __int128 lit_u128 = n->data.literal.u128_val;
        int64_t lit_i64 = (int64_t)n->data.literal.i64_val;
        int lit_is_neg = 0;
        unsigned __int128 lit_mag = 0;
        if (lit_is_u128) {
            if (signed_integer_type(ty) && (lit_u128 >> 127)) {
                lit_is_neg = 1;
                lit_mag = ((unsigned __int128)0) - lit_u128;
            } else {
                lit_mag = lit_u128;
            }
        } else if (signed_integer_type(ty) && lit_i64 < 0) {
            lit_is_neg = 1;
            lit_mag = ((unsigned __int128)0) - (unsigned __int128)(__int128)lit_i64;
        } else {
            lit_mag = (unsigned __int128)(uint64_t)lit_i64;
        }
        if (expected_ty && (expected_ty->kind == MIR_TY_RAW_PTR || expected_ty->kind == MIR_TY_CALLBACK) &&
            is_int_type(ty) && lit_mag == 0) {
            uint32_t dst = new_temp(ctx, expected_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_NULL, .line = line, .dst_local = dst, .is_static_origin = 1
            });
            return dst;
        }
        MirType *lt = ty;
        /* Respect expected integer/float type on integer/float literals for exact width! */
        if (expected_ty &&
            ((is_int_type(expected_ty) && is_int_type(ty) &&
              integer_fits_u128(expected_ty, lit_mag, lit_is_neg)) ||
             (is_float_type(expected_ty) && (is_float_type(ty) || is_int_type(ty))))) {
            lt = expected_ty;
        }
        uint32_t dst = new_temp(ctx, lt, line);
        MirInst in = { .op = MIR_OP_CONST_INT, .line = line, .dst_local = dst,
                       .int_imm = lit_is_u128 ? (int64_t)(uint64_t)lit_u128 : lit_i64 };
        if (is_float_type(lt)) {
            in.op = MIR_OP_CONST_FLOAT;
            in.float_imm = (n->data_type &&
                            (n->data_type->kind == TYPE_F16 || n->data_type->kind == TYPE_BF16 ||
                             n->data_type->kind == TYPE_F32 || n->data_type->kind == TYPE_F64))
                               ? n->data.literal.f_val
                               : (lit_is_u128
                                      ? (lit_is_neg ? -((double)lit_mag) : (double)lit_mag)
                                      : (signed_integer_type(ty) ? (double)lit_i64 : (double)(uint64_t)lit_i64));
        } else if (lt->kind == MIR_TY_BOOL) {
            in.op = MIR_OP_CONST_BOOL;
            in.int_imm = (lit_mag != 0) ? 1 : 0;
        } else if (lt->kind == MIR_TY_I128 || lt->kind == MIR_TY_U128) {
            if (lit_is_u128) {
                in.int_imm = (int64_t)(uint64_t)lit_u128;
                in.int_imm_hi = (uint64_t)(lit_u128 >> 64);
                in.has_int_imm_hi = 1;
            } else if (!lit_is_neg && (uint64_t)lit_i64 > (uint64_t)INT64_MAX) {
                in.int_imm = lit_i64;
                in.int_imm_hi = 0;
                in.has_int_imm_hi = 1;
            } else if (lit_is_neg) {
                in.int_imm = lit_i64;
                in.int_imm_hi = UINT64_MAX;
                in.has_int_imm_hi = 1;
            }
        }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, in);
        return dst;
    }
    case NODE_STRING_LIT: {
        MirType *st = mir_type_view_slice(ctx->mod, MIR_ORIGIN_READ,
                                          mir_type_prim(ctx->mod, MIR_TY_U8));
        uint32_t dst = new_temp(ctx, st, line);
        size_t slen = n->data.str_lit.len;
        char *copy = arena_alloc(ctx->arena, slen + 1);
        if (slen && n->data.str_lit.s_val) memcpy(copy, n->data.str_lit.s_val, slen);
        copy[slen] = '\0';
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_STR, .line = line, .dst_local = dst,
            .str_imm = copy, .str_len = slen, .is_static_origin = 1
        });
        return dst;
    }
    case NODE_VAR_REF: {
        const char *import_module = n->data.var_ref.import_module;
        LocalBind *orbit = import_module ? NULL : lookup_orbit(ctx, n->data.var_ref.name);
        if (orbit) return lower_orbit(ctx, orbit, line);
        const char *name = n->data.var_ref.name;
        /* Check local bindings first (shadowing globals/consts/enums). */
        uint32_t id = import_module ? MIR_NO_LOCAL : lookup_local(ctx, name);
        if (id != MIR_NO_LOCAL) return id;
        uint32_t mv_id = MIR_NO_LOCAL;
        if (!import_module && torch_try_lower_model_var(ctx, name, line, &mv_id)) return mv_id;
        /* Check const globals — inline their constant value directly so consts work in @pure/@secret! */
        const MirGlobal *g = mir_find_global(ctx->mod, name);
        if (g) {
            if (g->is_const && g->init_kind != 0) {
                uint32_t dst = new_temp(ctx, g->type, line);
                if (g->init_kind == 1) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = (g->type && g->type->kind == MIR_TY_BOOL) ? MIR_OP_CONST_BOOL : MIR_OP_CONST_INT,
                        .line = line, .dst_local = dst, .int_imm = g->init_int,
                        .int_imm_hi = g->init_int_hi, .has_int_imm_hi = g->has_init_int_hi
                    });
                } else if (g->init_kind == 2) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_CONST_FLOAT, .line = line, .dst_local = dst, .float_imm = g->init_float
                    });
                } else if (g->init_kind == 3) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_CONST_STR, .line = line, .dst_local = dst,
                        .str_imm = g->init_str, .str_len = g->init_str_len, .is_static_origin = 1
                    });
                }
                return dst;
            }
            return lookup_or_bind_global(ctx, name, line);
        }
        /* Option `None` bare identifier */
        if (name && !strcmp(name, "none")) {
            MirType *ot = (expected_ty && expected_ty->kind == MIR_TY_OPTION)
                              ? expected_ty : mir_type_option(ctx->mod, mir_type_prim(ctx->mod, MIR_TY_I64));
            uint32_t dst = new_temp(ctx, ot, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                .int_imm = 0, .variant_index = 0
            });
            return dst;
        }
        /* Payload-less enum variant */
        const MirEnum *en = NULL;
        uint32_t vidx = 0;
        if (find_enum_ctor(ctx->mod, name, expected_ty ? expected_ty : ty, &en, &vidx) &&
            en->variants[vidx].payload_count == 0) {
            MirType *et = mir_type_prim(ctx->mod, MIR_TY_ENUM);
            et->name = en->name;
            uint32_t dst = new_temp(ctx, et, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                .int_imm = en->variants[vidx].tag, .variant_index = vidx
            });
            return dst;
        }
        /* Bare function reference as value */
        const MirFunc *fn_ref = name ? mir_find_func(ctx->mod, name) : NULL;
        if (fn_ref) {
            uint32_t pc = fn_ref->param_count;
            MirCallbackParam *ps = pc ? arena_alloc(ctx->arena, sizeof(*ps) * pc) : NULL;
            for (uint32_t i = 0; i < pc; ++i) {
                ps[i].type = fn_ref->params[i].type;
                ps[i].mode = fn_ref->params[i].mode;
            }
            MirType *cbt = mir_type_callback(ctx->mod, ps, pc, fn_ref->ret_type, NULL, 0);
            uint32_t dst = new_temp(ctx, cbt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_FUNC_ADDR, .line = line, .dst_local = dst,
                .callee_name = fn_ref->name
            });
            return dst;
        }
        /* Hard Rule #1: FAIL CLOSED on undefined identifier (never synthesize fake globals!). */
        char msg[256];
        snprintf(msg, sizeof(msg), "undefined identifier '%s'", name ? name : "?");
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
        return MIR_NO_LOCAL;
    }
    case NODE_STRUCT_LITERAL: {
        MirType *lit_ty = (n->data_type) ? lower_type(ctx, n->data_type, line)
                                         : (expected_ty ? expected_ty : ty);
        uint32_t dst = new_temp(ctx, lit_ty, line);
        if (lit_ty->kind == MIR_TY_VEC && !n->data.struct_lit.repeat_count) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_VEC_NEW, .line = line, .dst_local = dst
            });
            for (StructInitItem *item = n->data.struct_lit.items; item; item = item->next) {
                if (item->is_sequence_spread) {
                    uint32_t source = lower_expr(ctx, item->spread_from);
                    if (source == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_VEC_EDIT, .line = line, .dst_local = MIR_NO_LOCAL,
                        .has_dst_path = 1, .dst_path = mir_path_local(dst),
                        .has_src_path = 1, .src_path = mir_path_local(source),
                        .int_imm = MIR_VEC_EXTEND
                    });
                } else {
                    if (item->spread_from || (item->field_name && !item->is_shorthand)) {
                        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                               "vec literal items must be positional or sequence spreads");
                        return MIR_NO_LOCAL;
                    }
                    uint32_t value = lower_expr_as(ctx, item->value, lit_ty->inner);
                    if (value == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_VEC_PUSH, .line = line, .dst_local = MIR_NO_LOCAL,
                        .has_dst_path = 1, .dst_path = mir_path_local(dst),
                        .has_src_path = 1, .src_path = mir_path_local(value)
                    });
                }
            }
            return dst;
        }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_NULL, .line = line, .dst_local = dst, .is_static_origin = 1
        });
        if (lit_ty->kind == MIR_TY_ARRAY) {
            if (n->data.struct_lit.repeat_count) {
                int64_t repeat;
                if (!slice_constant(n->data.struct_lit.repeat_count, &repeat) ||
                    repeat < 0 || (uint64_t)repeat != lit_ty->array_len || !n->data.struct_lit.items) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "array repeat count must be a constant equal to the array length");
                    return MIR_NO_LOCAL;
                }
                uint32_t value = lower_expr_as(ctx, n->data.struct_lit.items->value, lit_ty->inner);
                if (value == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                MirType *view = mir_type_view_slice(ctx->mod, MIR_ORIGIN_MUT, lit_ty->inner);
                uint32_t target = new_temp(ctx, view, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_SLICE_SUB, .line = line, .dst_local = target,
                    .has_src_path = 1, .src_path = mir_path_local(dst)
                });
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_SLICE_FILL, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_src_path = 1, .src_path = mir_path_local(value),
                    .has_dst_path = 1, .dst_path = mir_path_local(target)
                });
                return dst;
            }
            uint64_t pos = 0;
            for (StructInitItem *it = n->data.struct_lit.items; it; it = it->next) {
                if (it->is_sequence_spread) {
                    uint32_t source = lower_expr(ctx, it->spread_from);
                    if (source == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                    MirType *sequence = ctx->fn->locals[source].type;
                    uint64_t count = 0;
                    if (sequence->kind == MIR_TY_ARRAY) count = sequence->array_len;
                    else if (it->spread_from->type != NODE_SLICE_INDEX ||
                             !fixed_slice_count(it->spread_from, &count)) {
                        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                               "array spread needs a statically sized range or array");
                        return MIR_NO_LOCAL;
                    }
                    if (count > lit_ty->array_len - pos) {
                        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                               "spread exceeds the fixed array length");
                        return MIR_NO_LOCAL;
                    }
                    emit_fixed_spread(ctx, dst, pos, count, source, lit_ty->inner, line);
                    pos += count;
                    continue;
                }
                if (it->spread_from || (it->field_name && !it->is_shorthand)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "array initializer items must be positional");
                    return MIR_NO_LOCAL;
                }
                if (pos >= lit_ty->array_len) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "too many elements in array initializer");
                    return MIR_NO_LOCAL;
                }
                uint32_t val = lower_expr_as(ctx, it->value, lit_ty->inner);
                if (val != MIR_NO_LOCAL) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                        .int_imm = (lit_ty->inner && lit_ty->inner->kind == MIR_TY_ATOMIC) ? 1 : 0,
                        .has_dst_path = 1,
                        .dst_path = mir_path_index(ctx->arena, mir_path_local(dst), mir_sym_const((int64_t)pos)),
                        .has_src_path = 1, .src_path = mir_path_local(val)
                    });
                }
                pos++;
            }
            return dst;
        }
        /* Struct literal: first apply `..base` spread if present, then defaults, then explicit fields. */
        if (n->data.struct_lit.repeat_count) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "repeat literals need a fixed array type");
            return MIR_NO_LOCAL;
        }
        const MirStruct *ms = (lit_ty->kind == MIR_TY_STRUCT) ? mir_find_struct(ctx->mod, lit_ty->name) : NULL;
        if (!ms) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "aggregate initializer requires a struct or array type");
            return MIR_NO_LOCAL;
        }
        if (!strncmp(ms->name, "wky_mutex$$", 11)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "construct mutex<T> with mutex_new(...)");
            return MIR_NO_LOCAL;
        }
        int has_spread = 0;
        for (StructInitItem *it = n->data.struct_lit.items; it; it = it->next) {
            if (it->spread_from) {
                if (has_spread) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "duplicate spread base in struct initializer");
                    return MIR_NO_LOCAL;
                }
                has_spread = 1;
                uint32_t sp = lower_expr_as(ctx, it->spread_from, lit_ty);
                if (sp != MIR_NO_LOCAL) {
                    if (!mir_types_equal(ctx->fn->locals[sp].type, lit_ty)) {
                        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                               "spread base must have the same struct type");
                        return MIR_NO_LOCAL;
                    }
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = mir_type_is_copy(ctx->mod, lit_ty) ? MIR_OP_COPY : MIR_OP_MOVE,
                        .line = line, .dst_local = dst,
                        .has_src_path = 1, .src_path = mir_path_local(sp)
                    });
                }
            }
        }
        unsigned char *set_fields = arena_alloc(ctx->arena, ms->field_count ? ms->field_count : 1);
        memset(set_fields, 0, ms->field_count);
        uint32_t pos_idx = 0;
        for (StructInitItem *it = n->data.struct_lit.items; it; it = it->next) {
            if (it->spread_from) continue;
            while (pos_idx < ms->field_count && set_fields[pos_idx]) pos_idx++;
            int fi = it->field_name ? field_index_of(ctx->mod, lit_ty, it->field_name) : (int)pos_idx;
            if (fi < 0) {
                char msg[256];
                snprintf(msg, sizeof(msg), "struct '%s' has no field '%s'",
                         lit_ty->name ? lit_ty->name : "?", it->field_name ? it->field_name : "?");
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                continue;
            }
            if ((uint32_t)fi >= ms->field_count) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "too many fields in struct initializer");
                return MIR_NO_LOCAL;
            }
            if (set_fields[fi]) {
                char msg[256];
                snprintf(msg, sizeof(msg), "duplicate field '%s' in struct initializer", ms->fields[fi].name);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            set_fields[fi] = 1;
            ASTNode *sdecl = find_struct_ast(ctx->bm, ms->name);
            ASTNode *decl = sdecl ? sdecl->data.struct_decl.fields : NULL;
            for (int i = 0; decl && i < fi; ++i) decl = decl->next;
            if (!wky_member_visible(decl, ctx->module_name)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "initializer cannot name a private field from another module");
                return MIR_NO_LOCAL;
            }
            MirType *fty = ms->fields[fi].type;
            /* The zeroed aggregate already initializes an inline array in `{0}`. */
            if (fty->kind == MIR_TY_ARRAY && !it->field_name && !it->next && !has_spread &&
                it == n->data.struct_lit.items && it->value->type == NODE_LITERAL &&
                it->value->data_type && is_int_type(lower_type(ctx, it->value->data_type, line)) &&
                it->value->data.literal.i64_val == 0)
                continue;
            uint32_t val = lower_expr_as(ctx, it->value, fty);
            if (val == MIR_NO_LOCAL) continue;
            MirPath field = mir_path_field(ctx->arena, mir_path_local(dst), (uint32_t)fi);
            if (has_spread && mir_type_has_heap_drop(ctx->mod, fty)) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_DROP, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_src_path = 1, .src_path = field
                });
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .int_imm = (fty->kind == MIR_TY_ATOMIC) ? 1 : 0,
                .has_dst_path = 1, .dst_path = field,
                .has_src_path = 1, .src_path = mir_path_local(val)
            });
        }
        /* Evaluate struct field defaults for any omitted fields when no spread was given. */
        if (!has_spread) {
            ASTNode *sdecl = find_struct_ast(ctx->bm, ms->name);
            if (sdecl) {
                uint32_t fi = 0;
                for (ASTNode *f = sdecl->data.struct_decl.fields; f && fi < ms->field_count; f = f->next, ++fi) {
                    if (set_fields[fi]) continue;
                    if (!f->data.var_decl.field_default) continue;
                    uint32_t dv = lower_expr_as(ctx, f->data.var_decl.field_default, ms->fields[fi].type);
                    if (dv != MIR_NO_LOCAL) {
                        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                            .int_imm = (ms->fields[fi].type && ms->fields[fi].type->kind == MIR_TY_ATOMIC) ? 1 : 0,
                            .has_dst_path = 1, .dst_path = mir_path_field(ctx->arena, mir_path_local(dst), fi),
                            .has_src_path = 1, .src_path = mir_path_local(dv)
                        });
                    }
                }
            }
        }
        if (ms->destructor || mir_struct_has_inv(ctx->mod, ms)) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_FINISH_STRUCT, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_src_path = 1, .src_path = mir_path_local(dst)
            });
        }
        return dst;
    }
    case NODE_MEMBER_ACCESS: {
        uint32_t simd_mem = MIR_NO_LOCAL;
        if (simd_try_lower_member(ctx, n, line, &simd_mem)) return simd_mem;
        uint32_t torch_mem = MIR_NO_LOCAL;
        if (torch_try_lower_member(ctx, n, line, &torch_mem)) return torch_mem;
        /* Handle `.len` and `.data` on slices / arrays / Vecs */
        const char *mem = n->data.member_access.member;
        if (mem && (!strcmp(mem, "len") || !strcmp(mem, "data"))) {
            MirPath op;
            int has_p = lower_path(ctx, n->data.member_access.object, &op);
            uint32_t obj_tmp = MIR_NO_LOCAL;
            if (!has_p) {
                obj_tmp = lower_expr(ctx, n->data.member_access.object);
                if (obj_tmp != MIR_NO_LOCAL) {
                    op = mir_path_local(obj_tmp);
                    has_p = 1;
                }
            }
            if (has_p) {
                MirType *bt = mir_path_type(ctx, &op);
                MirType *unw = (bt && bt->kind == MIR_TY_VIEW_REF && bt->inner) ? bt->inner : bt;
                if (unw && (unw->kind == MIR_TY_VIEW_SLICE || unw->kind == MIR_TY_STRIDE || unw->kind == MIR_TY_VEC ||
                            unw->kind == MIR_TY_ARRAY)) {
                    if (!strcmp(mem, "len")) {
                        uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
                        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                            .op = MIR_OP_SLICE_LEN, .line = line, .dst_local = dst,
                            .has_src_path = 1, .src_path = op
                        });
                        return dst;
                    } else {
                        if (!ctx->in_unsafe && !ctx->fn->is_unsafe) {
                            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                                   "cannot decay checked storage to a raw pointer outside `unsafe`");
                            return MIR_NO_LOCAL;
                        }
                        MirType *rp = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
                        rp->inner = unw->inner ? unw->inner : mir_type_prim(ctx->mod, MIR_TY_U8);
                        uint32_t dst = new_temp(ctx, rp, line);
                        MirCallArg *arg = arena_alloc(ctx->arena, sizeof(*arg));
                        memset(arg, 0, sizeof(*arg));
                        arg->path = op;
                        arg->mode = MIR_MODE_READ;
                        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                            .op = MIR_OP_INTRINSIC, .line = line, .dst_local = dst,
                            .callee_name = "__wky_slice_data",
                            .args = arg, .arg_count = 1
                        });
                        return dst;
                    }
                }
            }
        }
        MirPath p;
        if (!lower_path(ctx, n, &p)) {
            uint32_t obj = lower_expr(ctx, n->data.member_access.object);
            if (obj == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            p = mir_path_local(obj);
            MirType *ot = ctx->fn->locals[obj].type;
            if (ot && ot->kind == MIR_TY_ATOMIC) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "atomic<T> storage is opaque; use .load()/.store()/.exchange()/.compare_exchange_strong()/.fetch_*()");
                return MIR_NO_LOCAL;
            }
            if (!append_struct_field_path(ctx, ot, mem, &p, 0)) {
                char msg[256];
                snprintf(msg, sizeof(msg), "no member '%s' on expression", mem ? mem : "?");
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
        }
        MirType *res_ty = mir_path_type(ctx, &p);
        if (!res_ty) res_ty = ty;
        check_union_access(ctx, &p, line);
        uint32_t dst = new_temp(ctx, res_ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = mir_type_is_view(ctx->mod, res_ty) ? MIR_OP_SUBVIEW : MIR_OP_LOAD,
            .line = line, .dst_local = dst, .has_src_path = 1, .src_path = p,
            .is_unchecked = ctx->in_unchecked
        });
        return dst;
    }
    case NODE_INDEX:
    case NODE_DEREF: {
        uint32_t simd_idx = MIR_NO_LOCAL;
        if (n->type == NODE_INDEX && simd_try_lower_index(ctx, n, line, &simd_idx)) return simd_idx;
        uint32_t torch_idx = MIR_NO_LOCAL;
        if (n->type == NODE_INDEX && torch_try_lower_index(ctx, n, line, &torch_idx)) return torch_idx;
        if (n->type == NODE_INDEX && n->data.index.overload_name) {
            ASTNode object = *n->data.index.object;
            ASTNode key = *n->data.index.index;
            ASTNode name = { .type = NODE_VAR_REF, .line = n->line, .column = n->column };
            name.data.var_ref.name = n->data.index.overload_name;
            object.next = &key;
            key.next = NULL;
            ASTNode call = { .type = NODE_CALL, .data_type = n->data_type,
                             .line = n->line, .column = n->column };
            call.data.call.callee = &name;
            call.data.call.args = &object;
            return lower_expr_as(ctx, &call, expected_ty);
        }
        MirPath p;
        if (!lower_path(ctx, n, &p)) {
            uint32_t obj = lower_expr(ctx, n->type == NODE_INDEX ? n->data.index.object : n->data.deref.expr);
            if (obj == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            p = mir_path_local(obj);
            if (n->type == NODE_INDEX) {
                MirType *bt = mir_path_type(ctx, &p);
                if (!bt ||
                    (bt->kind != MIR_TY_ARRAY && bt->kind != MIR_TY_VIEW_SLICE &&
                     bt->kind != MIR_TY_STRIDE && bt->kind != MIR_TY_VEC &&
                     bt->kind != MIR_TY_SIMD && bt->kind != MIR_TY_SIMD_MASK &&
                     bt->kind != MIR_TY_RAW_PTR && bt->kind != MIR_TY_VIEW_REF &&
                     bt->kind != MIR_TY_OWNER && bt->kind != MIR_TY_HEAP)) {
                    char msg[160];
                    snprintf(msg, sizeof(msg), "cannot index non-sequence value of type '%s'",
                             bt ? mir_type_kind_name(bt->kind) : "unknown");
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                    return MIR_NO_LOCAL;
                }
                ASTNode *index = n->data.index.index;
                MirSymExpr sym;
                if (index && index->type == NODE_FROM_END) {
                    uint32_t id = lower_from_end_index(ctx, &p, n->data.index.object, index->data.deref.expr, line);
                    if (id == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                    sym = mir_sym_local(id);
                } else {
                    sym = lower_sym_index(ctx, index);
                }
                p = mir_path_index(ctx->arena, p, sym);
            } else {
                p = mir_path_deref(ctx->arena, p);
            }
        }
        MirType *res_ty = mir_path_type(ctx, &p);
        if (!res_ty) res_ty = ty;
        if (n->type == NODE_DEREF && p.root_local < ctx->fn->local_count) {
            MirType *bt = ctx->fn->locals[p.root_local].type;
            if (bt && bt->kind == MIR_TY_CALLBACK) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "callback value cannot be dereferenced");
                return MIR_NO_LOCAL;
            }
        }
        check_opaque_value_type(ctx, res_ty, line);
        uint32_t dst = new_temp(ctx, res_ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = mir_type_is_view(ctx->mod, res_ty) ? MIR_OP_SUBVIEW : MIR_OP_LOAD,
            .line = line, .dst_local = dst, .has_src_path = 1, .src_path = p,
            .is_unchecked = ctx->in_unchecked
        });
        return dst;
    }
    case NODE_SLICE_INDEX:
        if (expected_ty && expected_ty->kind == MIR_TY_ARRAY) {
            uint64_t length;
            if (!fixed_slice_count(n, &length) || length != expected_ty->array_len) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "fixed array length and element type must match a statically sized slice range");
                return MIR_NO_LOCAL;
            }
            uint32_t source = lower_slice_value(ctx, n, 0, 0);
            if (source == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            uint32_t dst = new_temp(ctx, expected_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_NULL, .line = line, .dst_local = dst, .is_static_origin = 1
            });
            emit_slice_copy(ctx, mir_path_local(dst), mir_path_local(source), NULL, line);
            return dst;
        }
        return lower_slice_value(ctx, n, 0, 0);
    case NODE_RANGE:
        return lower_range_pair(ctx, n, expected_ty, line);
    case NODE_FROM_END:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "from-end bounds are only allowed in an index or slice range");
        return MIR_NO_LOCAL;
    case NODE_SLICE_SPLIT:
        return lower_slice_split_value(ctx, n, line);
    case NODE_AMP: {
        ASTNode *target = n->data.deref.expr;
        /* Function address `&fn` for callbacks */
        if (target && target->type == NODE_VAR_REF &&
            lookup_local(ctx, target->data.var_ref.name) == MIR_NO_LOCAL &&
            !mir_find_global(ctx->mod, target->data.var_ref.name)) {
            const MirFunc *f = mir_find_func(ctx->mod, target->data.var_ref.name);
            if (!f) {
                char msg[256];
                snprintf(msg, sizeof(msg), "undefined function '%s' in '&%s'",
                         target->data.var_ref.name, target->data.var_ref.name);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            uint32_t pc = f->param_count;
            MirCallbackParam *ps = pc ? arena_alloc(ctx->arena, sizeof(*ps) * pc) : NULL;
            for (uint32_t i = 0; i < pc; ++i) {
                ps[i].type = f->params[i].type;
                ps[i].mode = f->params[i].mode;
            }
            MirType *cbt = mir_type_callback(ctx->mod, ps, pc, f->ret_type, NULL, 0);
            uint32_t dst = new_temp(ctx, cbt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_FUNC_ADDR, .line = line, .dst_local = dst,
                .callee_name = f->name
            });
            return dst;
        }
        MirPath p;
        if (!lower_path(ctx, target, &p)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "cannot take address of non-lvalue expression");
            return MIR_NO_LOCAL;
        }
        /* Reject borrowing through a raw pointer */
        MirType *root_t = ctx->fn->locals[p.root_local].type;
        if (root_t && root_t->kind == MIR_TY_RAW_PTR && p.proj_count > 0 && !ctx->in_unsafe && !ctx->fn->is_unsafe) {
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                   "cannot borrow through a raw pointer outside `unsafe`");
            return MIR_NO_LOCAL;
        }
        MirType *pt = mir_path_type(ctx, &p);
        if (pt && pt->kind == MIR_TY_VIEW_REF) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "cannot take the address of a borrowed pointer binding");
            return MIR_NO_LOCAL;
        }
        if (ctx->fn->locals[p.root_local].is_const) {
            mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name,
                                   "cannot take a mutable address of an immutable binding");
            return MIR_NO_LOCAL;
        }
        if (expected_ty && expected_ty->kind == MIR_TY_RAW_PTR &&
            root_t && root_t->kind == MIR_TY_VIEW_REF) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "a borrowed pointer must keep its borrow when taking an address");
            return MIR_NO_LOCAL;
        }
        MirType *res_t = (expected_ty && expected_ty->kind == MIR_TY_RAW_PTR)
                             ? expected_ty
                             : mir_type_view_ref(ctx->mod, MIR_ORIGIN_MUT, pt ? pt : ty);
        uint32_t dst = new_temp(ctx, res_t, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = dst, .has_src_path = 1, .src_path = p,
            .address_of_storage = 1
        });
        return dst;
    }
    case NODE_SIZEOF: {
        MirType *qt = NULL;
        if (n->data.size_of.type_val)
            qt = lower_type(ctx, n->data.size_of.type_val, line);
        else if (n->data.size_of.value)
            qt = deduce_ast_type(ctx, n->data.size_of.value, line);
        else
            qt = mir_type_prim(ctx->mod, MIR_TY_I32);
        check_opaque_value_type(ctx, qt, line);
        int64_t mode = n->data.size_of.layout_field ? 2 : (n->data.size_of.measure_alignment ? 1 : 0);
        MirType *rt = expected_ty && is_int_type(expected_ty) ? expected_ty : ty;
        uint32_t dst = new_temp(ctx, rt, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_SIZEOF, .line = line, .dst_local = dst,
            .cast_type = qt, .int_imm = mode,
            .callee_name = n->data.size_of.layout_field ? arena_strdup(ctx->arena, n->data.size_of.layout_field) : NULL
        });
        return dst;
    }
    case NODE_BINARY_OP: {
        int op = n->data.bin_op.op;
        if (op == TOK_ANDAND || op == TOK_OROR) {
            MirType *bool_ty = mir_type_prim(ctx->mod, MIR_TY_BOOL);
            uint32_t dst = new_temp(ctx, bool_ty, line);
            uint32_t lhs_raw = lower_expr(ctx, n->data.bin_op.left);
            uint32_t lhs = ensure_bool(ctx, lhs_raw, line);
            uint32_t rhs_bb = mir_add_block(ctx->mod, ctx->fn, op == TOK_ANDAND ? "and_rhs" : "or_rhs");
            uint32_t short_bb = mir_add_block(ctx->mod, ctx->fn, op == TOK_ANDAND ? "and_false" : "or_true");
            uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "logic_merge");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line,
                .cond_local = lhs,
                .target = (op == TOK_ANDAND) ? rhs_bb : short_bb,
                .else_target = (op == TOK_ANDAND) ? short_bb : rhs_bb
            };
            ctx->cur_bb = short_bb;
            uint32_t cval = new_temp(ctx, bool_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_BOOL, .line = line, .dst_local = cval,
                .int_imm = (op == TOK_OROR) ? 1 : 0
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = 1, .src_path = mir_path_local(cval), .has_dst_overwrite = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
            ctx->cur_bb = rhs_bb;
            uint32_t rhs_raw = lower_expr(ctx, n->data.bin_op.right);
            uint32_t rhs = ensure_bool(ctx, rhs_raw, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = 1, .src_path = mir_path_local(rhs), .has_dst_overwrite = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
            ctx->cur_bb = merge_bb;
            return dst;
        }
        /* Handle parser-desugared `!x` (0 == x) cleanly as MIR_OP_UNOP(MIR_UN_NOT) when bool,
         * and `~x` (x ^ -1) cleanly with operand's exact type! */
        ASTNode *lhs_n = n->data.bin_op.left;
        ASTNode *rhs = n->data.bin_op.right;
        if (op == TOK_IN) {
            MirType *sequence = deduce_ast_type(ctx, rhs, line);
            uint32_t value = lower_expr_as(ctx, lhs_n, sequence_type(sequence) ? sequence->inner : NULL);
            uint32_t haystack = lower_expr(ctx, rhs);
            return lower_slice_query(ctx, haystack, value, MIR_SLICE_CONTAINS, line);
        }
        uint32_t l = MIR_NO_LOCAL, r = MIR_NO_LOCAL;
        MirType *lt = NULL, *rt = NULL;
        int used_literal_hint = 0;
        if (lhs_n && lhs_n->type == NODE_LITERAL && rhs && rhs->type != NODE_LITERAL &&
            is_int_type(lower_type(ctx, lhs_n->data_type, line))) {
            r = lower_expr(ctx, rhs);
            rt = (r != MIR_NO_LOCAL && r < ctx->fn->local_count) ? ctx->fn->locals[r].type : NULL;
            MirType *lhint = NULL;
            if (rt && rt->kind == MIR_TY_SIMD && rt->inner) lhint = rt->inner;
            else if (is_int_type(rt)) lhint = rt;
            if (lhint) used_literal_hint = 1;
            l = lower_expr_as(ctx, lhs_n, lhint);
            lt = (l != MIR_NO_LOCAL && l < ctx->fn->local_count) ? ctx->fn->locals[l].type : NULL;
        } else {
            l = lower_expr(ctx, lhs_n);
            lt = (l != MIR_NO_LOCAL && l < ctx->fn->local_count) ? ctx->fn->locals[l].type : NULL;
            MirType *literal_hint = NULL;
            if (rhs && rhs->type == NODE_LITERAL && lt && lt->kind == MIR_TY_SIMD && lt->inner)
                literal_hint = lt->inner;
            else if (rhs && rhs->type == NODE_LITERAL && is_int_type(lt) &&
                     is_int_type(lower_type(ctx, rhs->data_type, line)))
                literal_hint = lt;
            if (literal_hint) used_literal_hint = 1;
            r = lower_expr_as(ctx, rhs, literal_hint);
            rt = (r != MIR_NO_LOCAL && r < ctx->fn->local_count) ? ctx->fn->locals[r].type : NULL;
        }
        uint32_t simd_bin = MIR_NO_LOCAL;
        if (simd_try_lower_binop(ctx, n, op, l, lt, r, rt, line, &simd_bin)) return simd_bin;
        if (n->data.bin_op.unary_negation && rt && rt->kind == MIR_TY_TENSOR) {
            MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
            MirType *ats[1] = { tt }; uint32_t ls[1] = { r };
            return torch_emit_call(ctx, "wky_tensor_neg", tt, 1, ats, NULL, ls, line);
        }
        uint32_t torch_bin = MIR_NO_LOCAL;
        if (torch_try_lower_binop(ctx, n, op, l, lt, r, rt, line, &torch_bin)) return torch_bin;
        if (op == TOK_PLUS_PIPE || op == TOK_MINUS_PIPE || op == TOK_STAR_PIPE) {
            MirType *common = promote_numeric(ctx->mod, lt, rt);
            if (!common || !is_int_type(common)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "saturating operators (+|, -|, *|) require integer operands");
                return MIR_NO_LOCAL;
            }
            if (l != MIR_NO_LOCAL && lt && lt->kind != common->kind) {
                uint32_t lc = new_temp(ctx, common, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CAST, .line = line, .dst_local = lc, .cast_type = common,
                    .has_src_path = 1, .src_path = mir_path_local(l)
                });
                l = lc;
            }
            if (r != MIR_NO_LOCAL && rt && rt->kind != common->kind) {
                uint32_t rc = new_temp(ctx, common, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CAST, .line = line, .dst_local = rc, .cast_type = common,
                    .has_src_path = 1, .src_path = mir_path_local(r)
                });
                r = rc;
            }
            uint32_t dst = new_temp(ctx, common, line);
            MirCallArg *iargs = arena_alloc(ctx->arena, sizeof(*iargs) * 2);
            memset(iargs, 0, sizeof(*iargs) * 2);
            iargs[0].path = mir_path_local(l != MIR_NO_LOCAL ? l : 0); iargs[0].mode = MIR_MODE_COPY;
            iargs[1].path = mir_path_local(r != MIR_NO_LOCAL ? r : 0); iargs[1].mode = MIR_MODE_COPY;
            const char *sname = (op == TOK_PLUS_PIPE) ? "sat_add"
                              : ((op == TOK_MINUS_PIPE) ? "sat_sub" : "sat_mul");
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_INTRINSIC, .line = line, .dst_local = dst,
                .callee_name = sname, .args = iargs, .arg_count = 2
            });
            return dst;
        }
        if (n->data.bin_op.unary_negation && is_float_type(rt)) {
            uint32_t dst = new_temp(ctx, rt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_UNOP, .sub_op = MIR_UN_NEG, .line = line, .dst_local = dst,
                .has_src_path = 1, .src_path = mir_path_local(r)
            });
            return dst;
        }
        /* If LHS was a literal (e.g. parser's synthetic `0` in `-x` or `!x`) and RHS has a wider/different type,
         * promote LHS to match RHS! */
        int is_cmp = 0, is_wrap = 0;
        MirSubOp sub = (MirSubOp)tok_to_subop(op, &is_cmp, &is_wrap);
        if (is_cmp && is_int_type(lt) && is_int_type(rt)) {
            int signed_left = signed_integer_type(lt);
            if (signed_left != signed_integer_type(rt) &&
                int_rank(signed_left ? lt : rt) <= int_rank(signed_left ? rt : lt))
                return lower_mixed_sign_cmp(ctx, sub, l, r, signed_left, line);
        }
        if (is_cmp && l != MIR_NO_LOCAL && r != MIR_NO_LOCAL && (sequence_type(lt) || sequence_type(rt)))
            return lower_comparison(ctx, sub, l, r, line);
        if (sequence_type(lt) || sequence_type(rt) || (lt && lt->kind == MIR_TY_STRIDE) ||
            (rt && rt->kind == MIR_TY_STRIDE)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "operator is not defined for these slice operands");
            return MIR_NO_LOCAL;
        }
        /* Handle pointer/callback comparisons (ptr == 0, ptr != ptr, cb == cb) & pointer arithmetic (ptr + n). */
        if (lt && (lt->kind == MIR_TY_RAW_PTR || lt->kind == MIR_TY_CALLBACK)) {
            if (lt->kind == MIR_TY_CALLBACK && op != TOK_ISEQ && op != TOK_NOTEQ) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "callback values support only equality comparisons");
                return MIR_NO_LOCAL;
            }
            if (lt->kind == MIR_TY_RAW_PTR && (op == TOK_PLUS || op == TOK_MINUS)) {
                if (!ctx->in_unsafe && !ctx->fn->is_unsafe) {
                    mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                           "raw pointer arithmetic requires an unsafe block");
                    return MIR_NO_LOCAL;
                }
                check_opaque_value_type(ctx, lt->inner, line);
                int pointer_diff = op == TOK_MINUS && rt && rt->kind == MIR_TY_RAW_PTR &&
                    mir_types_equal(lt, rt);
                if (!pointer_diff && !is_int_type(rt)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "unsupported raw pointer operation");
                    return MIR_NO_LOCAL;
                }
                uint32_t dst = new_temp(ctx, pointer_diff ? mir_type_prim(ctx->mod, MIR_TY_I64) : lt, line);
                MirCallArg *pargs = arena_alloc(ctx->arena, sizeof(*pargs) * 2);
                memset(pargs, 0, sizeof(*pargs) * 2);
                pargs[0].path = mir_path_local(l); pargs[0].mode = MIR_MODE_COPY;
                pargs[1].path = mir_path_local(r != MIR_NO_LOCAL ? r : 0); pargs[1].mode = MIR_MODE_COPY;
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_INTRINSIC, .line = line, .dst_local = dst,
                    .callee_name = pointer_diff ? "__wky_ptr_diff" :
                        op == TOK_PLUS ? "__wky_ptr_add" : "__wky_ptr_sub",
                    .args = pargs, .arg_count = 2
                });
                return dst;
            }
            if (op == TOK_ISEQ || op == TOK_NOTEQ) {
                if (lt->kind == MIR_TY_RAW_PTR && rt && rt->kind != MIR_TY_RAW_PTR &&
                    !(is_int_type(rt) && n->data.bin_op.right->type == NODE_LITERAL &&
                      n->data.bin_op.right->data.literal.i64_val == 0)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "unsupported raw pointer operation: comparison requires a pointer or zero");
                    return MIR_NO_LOCAL;
                }
                if (lt->kind == MIR_TY_RAW_PTR && rt && rt->kind == MIR_TY_RAW_PTR &&
                    lt->inner && rt->inner &&
                    lt->inner->kind != MIR_TY_VOID && rt->inner->kind != MIR_TY_VOID &&
                    !mir_types_equal(lt->inner, rt->inner)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "unsupported raw pointer operation: incompatible pointer types");
                    return MIR_NO_LOCAL;
                }
                uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CMP, .sub_op = (op == TOK_ISEQ) ? MIR_CMP_EQ : MIR_CMP_NE,
                    .line = line, .dst_local = dst,
                    .has_src_path = 1, .src_path = mir_path_local(l),
                    .has_src2_path = (r != MIR_NO_LOCAL), .src2_path = mir_path_local(r != MIR_NO_LOCAL ? r : 0)
                });
                return dst;
            }
        }
        MirType *common = promote_numeric(ctx->mod, lt, rt);
        int is_wrap_or_sat = (op == TOK_PLUS_PCT || op == TOK_MINUS_PCT || op == TOK_STAR_PCT ||
                              op == TOK_PLUS_PIPE || op == TOK_MINUS_PIPE || op == TOK_STAR_PIPE);
        if (n->data_type && !is_cmp && !(is_wrap_or_sat && used_literal_hint && lt && rt && lt->kind == rt->kind)) {
            MirType *ast_t = lower_type(ctx, n->data_type, line);
            if (int_rank(ast_t) > int_rank(common)) common = ast_t;
        }
        /* For shifts, result type is LHS type (not RHS shift amount type!). */
        if ((sub == MIR_BIN_SHL || sub == MIR_BIN_SHR) && lt) common = lt;
        /* Cast operands to common type if needed (keeps SMT & LLVM strictly well-typed!). */
        if (l != MIR_NO_LOCAL && lt && common && lt->kind != common->kind &&
            (is_int_type(lt) || is_float_type(lt) || lt->kind == MIR_TY_BOOL || lt->kind == MIR_TY_ENUM) &&
            (is_int_type(common) || is_float_type(common) || common->kind == MIR_TY_BOOL)) {
            uint32_t lc = new_temp(ctx, common, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CAST, .line = line, .dst_local = lc, .cast_type = common,
                .has_src_path = 1, .src_path = mir_path_local(l)
            });
            l = lc;
        }
        if (r != MIR_NO_LOCAL && rt && common && rt->kind != common->kind &&
            (is_int_type(rt) || is_float_type(rt) || rt->kind == MIR_TY_BOOL || rt->kind == MIR_TY_ENUM) &&
            (is_int_type(common) || is_float_type(common) || common->kind == MIR_TY_BOOL)) {
            uint32_t rc = new_temp(ctx, common, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CAST, .line = line, .dst_local = rc, .cast_type = common,
                .has_src_path = 1, .src_path = mir_path_local(r)
            });
            r = rc;
        }
        MirType *res_ty = is_cmp ? mir_type_prim(ctx->mod, MIR_TY_BOOL) : common;
        uint32_t dst = new_temp(ctx, res_ty, line);
        MirInst in = {
            .op = is_cmp ? MIR_OP_CMP : (is_wrap ? MIR_OP_WRAP_BINOP : MIR_OP_CHECKED_BINOP),
            .sub_op = sub, .line = line, .dst_local = dst,
            .is_unchecked = ctx->in_unchecked
        };
        if (l != MIR_NO_LOCAL) { in.has_src_path = 1; in.src_path = mir_path_local(l); }
        if (r != MIR_NO_LOCAL) { in.has_src2_path = 1; in.src2_path = mir_path_local(r); }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, in);
        return dst;
    }
    case NODE_ELSE_UNWRAP: {
        uint32_t v = lower_expr(ctx, n->data.else_unwrap.expr);
        if (v == MIR_NO_LOCAL) return MIR_NO_LOCAL;
        MirType *vt = ctx->fn->locals[v].type;
        if (!vt || (vt->kind != MIR_TY_RESULT && vt->kind != MIR_TY_OPTION)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "`else` expects a result<T, E> or option<T> expression");
            return MIR_NO_LOCAL;
        }
        if (vt->kind == MIR_TY_OPTION && n->data.else_unwrap.has_binding) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "`else (e)` cannot bind an error value for option<T>; use `else { ... }`");
            return MIR_NO_LOCAL;
        }
        if (!ctx->fn->locals[v].is_temp && mir_type_has_heap_drop(ctx->mod, vt)) {
            mir_record_build_error(ctx->mod, MIR_ERR_OWNERSHIP, line, ctx->fn->name,
                                   "use move(...) to unwrap an owning result or option");
            return MIR_NO_LOCAL;
        }
        MirType *ok_ty = vt->inner ? vt->inner : mir_type_prim(ctx->mod, MIR_TY_VOID);
        uint32_t tag_l = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_ENUM_TAG, .line = line, .dst_local = tag_l,
            .has_src_path = 1, .src_path = mir_path_local(v)
        });
        uint32_t zero = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_INT, .line = line, .dst_local = zero, .int_imm = 0
        });
        uint32_t is_err = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CMP, .sub_op = MIR_CMP_EQ, .line = line, .dst_local = is_err,
            .has_src_path = 1, .src_path = mir_path_local(tag_l),
            .has_src2_path = 1, .src2_path = mir_path_local(zero)
        });
        uint32_t err_bb = mir_add_block(ctx->mod, ctx->fn, "else_err");
        uint32_t ok_bb = mir_add_block(ctx->mod, ctx->fn, "else_ok");
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line, .cond_local = is_err,
            .target = err_bb, .else_target = ok_bb
        };
        ctx->cur_bb = err_bb;
        LocalBind *saved_b = ctx->binds;
        ErrDeferEntry *saved_ed = ctx->errdefers;
        DeferEntry *saved_d = ctx->defers;
        HookGuardEntry *saved_hg = ctx->hook_guards;
        ctx->scope_depth++;
        if (n->data.else_unwrap.has_binding && vt->kind == MIR_TY_RESULT &&
            vt->error && vt->error->kind != MIR_TY_VOID) {
            uint32_t el = mir_add_local(ctx->mod, ctx->fn, n->data.else_unwrap.bind_name,
                                        vt->error, 0, MIR_MODE_COPY, (int)line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_PAYLOAD, .line = line, .dst_local = el,
                .variant_index = 0, .field_index = 0,
                .has_src_path = 1, .src_path = mir_path_local(v)
            });
            if (mir_type_has_heap_drop(ctx->mod, vt)) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_INTRINSIC, .line = line, .dst_local = MIR_NO_LOCAL,
                    .callee_name = "__wky_forget",
                    .has_src_path = 1, .src_path = mir_path_local(v)
                });
            }
            bind_local(ctx, n->data.else_unwrap.bind_name, el);
        }
        ASTNode *eb = n->data.else_unwrap.else_body;
        if (eb && eb->type == NODE_BLOCK) {
            for (ASTNode *s = eb->data.block.stmts; s; s = s->next) {
                lower_stmt(ctx, s);
                if (ctx->fn->blocks[ctx->cur_bb].term.kind != MIR_TERM_NONE) break;
            }
        } else {
            lower_stmt(ctx, eb);
        }
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            if (ast_definitely_diverges(eb)) {
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                    .kind = MIR_TERM_UNREACHABLE, .line = line
                };
            } else {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "`else` block must diverge (return, break, or continue)");
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                    .kind = MIR_TERM_UNREACHABLE, .line = line
                };
            }
        }
        ctx->scope_depth--;
        ctx->binds = saved_b;
        ctx->errdefers = saved_ed;
        ctx->defers = saved_d;
        ctx->hook_guards = saved_hg;
        ctx->cur_bb = ok_bb;
        if (ok_ty->kind == MIR_TY_VOID) {
            if (mir_type_has_heap_drop(ctx->mod, vt)) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_INTRINSIC, .line = line, .dst_local = MIR_NO_LOCAL,
                    .callee_name = "__wky_forget",
                    .has_src_path = 1, .src_path = mir_path_local(v)
                });
            }
            return MIR_NO_LOCAL;
        }
        uint32_t dst = new_temp(ctx, ok_ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_ENUM_PAYLOAD, .line = line, .dst_local = dst,
            .variant_index = 1, .field_index = 0,
            .has_src_path = 1, .src_path = mir_path_local(v)
        });
        if (mir_type_has_heap_drop(ctx->mod, vt)) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_INTRINSIC, .line = line, .dst_local = MIR_NO_LOCAL,
                .callee_name = "__wky_forget",
                .has_src_path = 1, .src_path = mir_path_local(v)
            });
        }
        return dst;
    }
    case NODE_TERNARY: {
        uint32_t simd_sel = MIR_NO_LOCAL;
        if (simd_try_lower_ternary(ctx, n, line, &simd_sel)) return simd_sel;
        uint32_t cond_raw = lower_expr(ctx, n->data.ternary.cond);
        uint32_t cond = ensure_bool(ctx, cond_raw, line);
        MirType *res_ty = n->data_type ? lower_type(ctx, n->data_type, line)
                                       : (expected_ty ? expected_ty : mir_type_prim(ctx->mod, MIR_TY_I32));
        uint32_t dst = new_temp(ctx, res_ty, line);
        uint32_t then_bb = mir_add_block(ctx->mod, ctx->fn, "tern_then");
        uint32_t else_bb = mir_add_block(ctx->mod, ctx->fn, "tern_else");
        uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "tern_merge");
        int neg = 0;
        MirFact *fact = extract_cond_fact(ctx, n->data.ternary.cond, &neg);
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line,
            .cond_local = cond,
            .target = then_bb, .else_target = else_bb, .then_fact = fact
        };
        ctx->cur_bb = then_bb;
        uint32_t tv = lower_expr_as(ctx, n->data.ternary.then_expr, res_ty);
        if (tv != MIR_NO_LOCAL) {
            if (!n->data_type && !expected_ty && tv < ctx->fn->local_count && ctx->fn->locals[tv].type)
                ctx->fn->locals[dst].type = ctx->fn->locals[tv].type;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = 1, .src_path = mir_path_local(tv), .has_dst_overwrite = 1
            });
        }
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        ctx->cur_bb = else_bb;
        uint32_t ev = lower_expr_as(ctx, n->data.ternary.else_expr, ctx->fn->locals[dst].type);
        if (ev != MIR_NO_LOCAL) {
            MirType *tt = ctx->fn->locals[dst].type;
            MirType *et = (ev < ctx->fn->local_count) ? ctx->fn->locals[ev].type : NULL;
            if (tt && et && tt->kind == MIR_TY_CALLBACK && et->kind == MIR_TY_CALLBACK &&
                !mir_callback_sig_equal(tt, et)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "callback branches require matching signatures");
                return MIR_NO_LOCAL;
            }
            if (tt && et && tt->kind == MIR_TY_CALLBACK && et->kind == MIR_TY_CALLBACK) {
                if (!tt->has_effect_bound || !et->has_effect_bound) {
                    ctx->fn->locals[dst].type->has_effect_bound = 0;
                    ctx->fn->locals[dst].type->effect_bound = 0;
                } else {
                    ctx->fn->locals[dst].type->effect_bound = tt->effect_bound | et->effect_bound;
                }
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = 1, .src_path = mir_path_local(ev), .has_dst_overwrite = 1
            });
        }
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        ctx->cur_bb = merge_bb;
        return dst;
    }
    case NODE_CAST: {
        ASTNode *operand = n->data.cast.val;
        /* Within unsafe code, casting a freshly taken address is a raw
         * address operation. A previously formed borrow keeps its type. */
        MirType *address_hint = NULL;
        if (operand && operand->type == NODE_AMP && (ctx->in_unsafe || ctx->fn->is_unsafe) &&
            (ty->kind == MIR_TY_RAW_PTR || is_int_type(ty)))
            address_hint = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
        uint32_t src = lower_expr_as(ctx, operand, address_hint);
        if (src == MIR_NO_LOCAL) return MIR_NO_LOCAL;
        if (ty->kind == MIR_TY_BOOL && src != MIR_NO_LOCAL)
            return ensure_bool(ctx, src, line);
        if (ty->kind == MIR_TY_SIMD && ctx->fn->locals[src].type &&
            ctx->fn->locals[src].type->kind != MIR_TY_SIMD &&
            (is_int_type(ctx->fn->locals[src].type) || is_float_type(ctx->fn->locals[src].type)))
            return simd_splat_value(ctx, src, ty, line);
        if (requires_checked_conversion(ctx->fn->locals[src].type, ty))
            return checked_conversion(ctx, mir_path_local(src), ty, line);
        uint32_t dst = new_temp(ctx, ty, line);
        MirInst in = { .op = MIR_OP_CAST, .line = line, .dst_local = dst, .cast_type = ty };
        if (src != MIR_NO_LOCAL) { in.has_src_path = 1; in.src_path = mir_path_local(src); }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, in);
        return dst;
    }
    case NODE_CALL: {
        ASTNode *callee = n->data.call.callee;
        uint32_t torch_call = MIR_NO_LOCAL;
        if (torch_try_lower_call(ctx, n, expected_ty, line, &torch_call)) return torch_call;
        uint32_t pipe_call = MIR_NO_LOCAL;
        if (pipeline_try_lower_call(ctx, n, expected_ty, line, &pipe_call)) return pipe_call;
        /* Check qualified `stdc.*` and `std.*` member-chain calls first! */
        char qual[256] = "";
        const MirFunc *resolved_builtin_fn = NULL;
        if (callee && callee->type == NODE_MEMBER_ACCESS && extract_member_chain(callee, qual, sizeof(qual))) {
            if (!strncmp(qual, "stdc.", 5)) {
                resolved_builtin_fn = ensure_stdc_fn(ctx->mod, qual + 5);
            } else if (!strncmp(qual, "std.simd.", 9)) {
                char *flat = arena_strdup(ctx->arena, qual);
                for (char *q = flat; *q; ++q) if (*q == '.') *q = '_';
                uint32_t simd_call = MIR_NO_LOCAL;
                if (simd_try_lower_call(ctx, flat, n, expected_ty, line, &simd_call)) return simd_call;
            } else if (!strncmp(qual, "std.", 4)) {
                resolved_builtin_fn = ensure_std_fn(ctx->mod, qual);
                if (!resolved_builtin_fn) {
                    char msg[256];
                    snprintf(msg, sizeof(msg), "unknown std builtin '%s'", qual);
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                    return MIR_NO_LOCAL;
                }
            }
        }
        const char *import_module = callee && callee->type == NODE_VAR_REF ? callee->data.var_ref.import_module : NULL;
        const char *cname = resolved_builtin_fn ? resolved_builtin_fn->name
                            : ((callee && callee->type == NODE_VAR_REF) ? callee->data.var_ref.name : NULL);

        if (!cname && callee && callee->type == NODE_MEMBER_ACCESS) {
            ASTNode *receiver = callee->data.member_access.object;
            MirType *receiver_type = deduce_ast_type(ctx, receiver, line);
            if (receiver_type && receiver_type->kind == MIR_TY_VIEW_REF) receiver_type = receiver_type->inner;
            const char *name = callee->data.member_access.member;
            uint32_t vec_res = MIR_NO_LOCAL;
            if (receiver_type && receiver_type->kind == MIR_TY_VEC &&
                lower_vec_edit_method(ctx, name, receiver, n->data.call.args, line, &vec_res))
                return vec_res;
            if (receiver_type && (receiver_type->kind == MIR_TY_VIEW_SLICE ||
                                  receiver_type->kind == MIR_TY_ARRAY ||
                                  receiver_type->kind == MIR_TY_STRIDE)) {
                ASTNode *other = n->data.call.args;
                if (other && !other->next && !strcmp(name, "try_copy_from")) {
                    if (receiver_type->kind == MIR_TY_STRIDE) {
                        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                               "try_copy_from requires a contiguous slice or array");
                        return MIR_NO_LOCAL;
                    }
                    MirPath src;
                    if (!lower_path(ctx, other, &src)) {
                        uint32_t sv = lower_expr(ctx, other);
                        if (sv == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                        src = mir_path_local(sv);
                    }
                    ASTNode full = {.type = NODE_SLICE_INDEX, .line = receiver->line,
                                    .arg_mode = 0, .data_type = receiver->data_type};
                    full.data.slice_index.object = receiver;
                    if (receiver->type == NODE_SLICE_INDEX) {
                        full = *receiver;
                        full.arg_mode = 0;
                    }
                    uint32_t dst_view = lower_slice_value(ctx, &full, 0, MIR_SLICE_WRITE_TARGET);
                    if (dst_view == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                    const MirBlock *blk = &ctx->fn->blocks[ctx->cur_bb];
                    MirPath backing = blk->insts[blk->inst_count - 1].src_path;
                    uint32_t opt = new_temp(ctx, mir_type_option(ctx->mod, mir_type_prim(ctx->mod, MIR_TY_I64)), line);
                    MirCallArg *bk = arena_alloc(ctx->arena, sizeof(*bk));
                    *bk = (MirCallArg){.mode = MIR_MODE_MUT, .path = backing};
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_SLICE_COPY, .line = line, .dst_local = opt,
                        .has_dst_path = 1, .dst_path = mir_path_local(dst_view),
                        .has_src_path = 1, .src_path = src,
                        .args = bk, .arg_count = 1
                    });
                    return opt;
                }
                if (other && !other->next && (!strcmp(name, "find") || !strcmp(name, "count") || !strcmp(name, "ct_eq"))) {
                    uint32_t base = lower_expr(ctx, receiver);
                    if (base == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                    if (!strcmp(name, "ct_eq")) {
                        uint32_t second = lower_expr(ctx, other);
                        return second == MIR_NO_LOCAL ? MIR_NO_LOCAL :
                            lower_slice_compare(ctx, MIR_CMP_EQ, base, second, 1, line);
                    }
                    uint32_t value = lower_expr_as(ctx, other, receiver_type->inner);
                    return lower_slice_query(ctx, base, value,
                        !strcmp(name, "count") ? MIR_SLICE_COUNT_MATCHES : MIR_SLICE_FIND, line);
                }
                int sorting = !strcmp(name, "sort") && !other;
                if (sorting || (!strcmp(name, "fill") && other && !other->next)) {
                    ASTNode full = {.type = NODE_SLICE_INDEX, .line = receiver->line,
                                    .arg_mode = 2, .data_type = receiver->data_type};
                    full.data.slice_index.object = receiver;
                    if (receiver->type == NODE_SLICE_INDEX) {
                        full = *receiver;
                        full.arg_mode = 2;
                    }
                    if (sorting && (receiver_type->kind == MIR_TY_STRIDE ||
                                    !comparable_element(receiver_type->inner) || receiver_type->is_secret ||
                                    ctx->fn->assurance.is_secret)) {
                        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                               receiver_type->kind == MIR_TY_STRIDE
                                                   ? "slice sort requires a contiguous slice or array"
                                                   : "slice sort needs non-secret comparable scalar elements");
                        return MIR_NO_LOCAL;
                    }
                    uint32_t value = sorting ? MIR_NO_LOCAL : lower_expr_as(ctx, other, receiver_type->inner);
                    if (!sorting && value == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                    uint32_t dst = receiver_type->kind == MIR_TY_STRIDE && !sorting
                        ? lower_expr(ctx, receiver)
                        : lower_slice_value(ctx, &full, 0, 0);
                    if (dst == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                    if (receiver_type->kind == MIR_TY_STRIDE &&
                        ctx->fn->locals[dst].type &&
                        ctx->fn->locals[dst].type->access != MIR_ORIGIN_MUT) {
                        mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name,
                                               "fill requires a writable mut stride view");
                        return MIR_NO_LOCAL;
                    }
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = sorting ? MIR_OP_SLICE_SORT : MIR_OP_SLICE_FILL, .line = line, .dst_local = MIR_NO_LOCAL,
                        .has_src_path = !sorting, .src_path = mir_path_local(value),
                        .has_dst_path = 1, .dst_path = mir_path_local(dst)
                    });
                    return MIR_NO_LOCAL;
                }
                if (is_reduction(name) && (!strcmp(name, "dot") ? other && !other->next : !other))
                    return lower_reduction(ctx, name, receiver, other, line);
                char message[160];
                snprintf(message, sizeof(message), "unknown or incorrectly called slice method '%s'", name);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, message);
                return MIR_NO_LOCAL;
            }
        }

        if (cname && !resolved_builtin_fn && !n->data.call.compiler_generated &&
            !strncmp(cname, "__wky_mem_", 10)) {
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                   "managed runtime entry points are reserved for the compiler");
            return MIR_NO_LOCAL;
        }
        if (cname && !resolved_builtin_fn && !ctx->in_unsafe && !ctx->fn->is_unsafe) {
            if (!n->data.call.compiler_generated && !strncmp(cname, "__wky_", 6) &&
                strncmp(cname, "__wky_runtime_", 14)) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "calling a private runtime helper requires an unsafe block");
                return MIR_NO_LOCAL;
            }
            if (n->data.call.compiler_generated && !strcmp(cname, "__wky_print_cstr") &&
                n->data.call.args && n->data.call.args->type != NODE_STRING_LIT) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "printing a raw C string requires an unsafe block");
                return MIR_NO_LOCAL;
            }
        }

        if (cname && !import_module && !strcmp(cname, "try_zip")) {
            ASTNode *a0 = n->data.call.args, *a1 = a0 ? a0->next : NULL;
            if (!a0 || !a1 || a1->next || (!n->data_type && !expected_ty)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "try_zip expects two arrays, slices, vecs or strides");
                return MIR_NO_LOCAL;
            }
            MirType *opt_ty = n->data_type ? lower_type(ctx, n->data_type, line) : expected_ty;
            MirType *pair_ty = opt_ty && opt_ty->kind == MIR_TY_OPTION ? opt_ty->inner : NULL;
            const MirStruct *tuple = pair_ty && pair_ty->kind == MIR_TY_STRUCT ? mir_find_struct(ctx->mod, pair_ty->name) : NULL;
            if (!opt_ty || !tuple || tuple->field_count != 2) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "try_zip expects two arrays, slices, vecs or strides");
                return MIR_NO_LOCAL;
            }
            uint32_t views[2];
            uint32_t lens[2];
            ASTNode *inputs[2] = {a0, a1};
            for (int k = 0; k < 2; ++k) {
                MirPath p;
                if (!lower_path(ctx, inputs[k], &p)) {
                    uint32_t lv = lower_expr(ctx, inputs[k]);
                    if (lv == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                    p = mir_path_local(lv);
                }
                const MirType *st = mir_path_type(ctx, &p);
                if (st && st->kind == MIR_TY_VIEW_REF) st = st->inner;
                if (st && st->kind == MIR_TY_STRIDE) {
                    views[k] = p.proj_count ? lower_expr(ctx, inputs[k]) : p.root_local;
                } else {
                    views[k] = new_temp(ctx, tuple->fields[k].type, line);
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_SLICE_SUB, .line = line, .dst_local = views[k],
                        .has_src_path = 1, .src_path = p
                    });
                }
                lens[k] = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_SLICE_LEN, .line = line, .dst_local = lens[k],
                    .has_src_path = 1, .src_path = mir_path_local(views[k])
                });
            }
            uint32_t eq = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_EQ, .line = line, .dst_local = eq,
                .has_src_path = 1, .src_path = mir_path_local(lens[0]),
                .has_src2_path = 1, .src2_path = mir_path_local(lens[1])
            });
            uint32_t dst = new_temp(ctx, opt_ty, line);
            uint32_t yes = mir_add_block(ctx->mod, ctx->fn, "try_zip_some");
            uint32_t no = mir_add_block(ctx->mod, ctx->fn, "try_zip_none");
            uint32_t done = mir_add_block(ctx->mod, ctx->fn, "try_zip_done");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = eq, .target = yes, .else_target = no
            };
            ctx->cur_bb = yes;
            uint32_t pair = new_temp(ctx, pair_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_NULL, .line = line, .dst_local = pair, .is_static_origin = 1
            });
            for (uint32_t k = 0; k < 2; ++k)
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = mir_path_field(ctx->arena, mir_path_local(pair), k),
                    .has_src_path = 1, .src_path = mir_path_local(views[k])
                });
            MirCallArg *pa = arena_alloc(ctx->arena, sizeof(*pa));
            *pa = (MirCallArg){.mode = MIR_MODE_COPY, .path = mir_path_local(pair)};
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                .variant_index = 1, .int_imm = 1, .args = pa, .arg_count = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){.kind = MIR_TERM_BR, .line = line, .target = done};
            ctx->cur_bb = no;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                .variant_index = 0, .int_imm = 0
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){.kind = MIR_TERM_BR, .line = line, .target = done};
            ctx->cur_bb = done;
            return dst;
        }
        /* Reject removed legacy descriptor/coroutine/interface builtins cleanly. */
        if (cname && (!strcmp(cname, "ref_of") || !strcmp(cname, "ref_slice") ||
                      !strcmp(cname, "arena") || !strcmp(cname, "mem_metric") ||
                      !strcmp(cname, "mem_len") || !strcmp(cname, "mem_capacity") ||
                      !strcmp(cname, "ref_overlaps") ||
                      !strcmp(cname, "adopt_resource") || !strcmp(cname, "resource_address") ||
                      !strcmp(cname, "borrow_interface") || !strcmp(cname, "box_interface"))) {
            char msg[256];
            snprintf(msg, sizeof(msg),
                     "legacy builtin '%s' has been removed in wky_mir; use static `unique struct`, slices/views, or `vec<T>`",
                     cname);
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
            return MIR_NO_LOCAL;
        }

        /* Compiler-generated print runtime calls (`__wky_print_*`, `__wky_flush`, `printf`) */
        if (cname && !strcmp(cname, "__wky_print_view") && n->data.call.args && !n->data.call.args->next) {
            (void)ensure_runtime_print_fn(ctx->mod, "__wky_print_str");
            MirPath vp;
            if (!lower_path(ctx, n->data.call.args, &vp)) {
                uint32_t tmp = lower_expr(ctx, n->data.call.args);
                if (tmp == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                vp = mir_path_local(tmp);
            }
            const MirType *print_type = mir_path_type(ctx, &vp);
            int byte_array = print_type && print_type->kind == MIR_TY_ARRAY && print_type->inner &&
                (print_type->inner->kind == MIR_TY_U8 || print_type->inner->kind == MIR_TY_CHAR);
            if (!is_byte_slice_type(print_type) && !byte_array) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "value has no built-in print format; print its elements or format it explicitly");
                return MIR_NO_LOCAL;
            }
            MirCallArg *pa = arena_alloc(ctx->arena, sizeof(*pa));
            memset(pa, 0, sizeof(*pa));
            pa[0].path = vp; pa[0].mode = MIR_MODE_READ;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_INTRINSIC, .line = line, .dst_local = MIR_NO_LOCAL,
                .callee_name = "__wky_print_view", .args = pa, .arg_count = 1
            });
            return MIR_NO_LOCAL;
        }
        if (cname && !strncmp(cname, "__wky_", 6) && !resolved_builtin_fn) {
            resolved_builtin_fn = ensure_runtime_print_fn(ctx->mod, cname);
        }
        {
            uint32_t simd_call = MIR_NO_LOCAL;
            if (simd_try_lower_call(ctx, cname, n, expected_ty, line, &simd_call)) return simd_call;
        }
        if (cname && !strcmp(cname, "printf") && !mir_find_func(ctx->mod, "printf")) {
            resolved_builtin_fn = ensure_stdc_fn(ctx->mod, "printf");
        }

        if (cname && (!strcmp(cname, "move") || !strcmp(cname, "release") || !strcmp(cname, "drop")) &&
            n->data.call.args && !n->data.call.args->next) {
            MirPath p;
            if (lower_path(ctx, n->data.call.args, &p)) {
                MirType *pt = mir_path_type(ctx, &p);
                if (ctx->fn->locals[p.root_local].is_const && !mir_type_is_copy(ctx->mod, pt)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name,
                                           "cannot consume an immutable binding");
                    return MIR_NO_LOCAL;
                }
                uint32_t dst = MIR_NO_LOCAL;
                if (!strcmp(cname, "move")) {
                    dst = new_temp(ctx, pt ? pt : ctx->fn->locals[p.root_local].type, line);
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = (p.proj_count > 0) ? MIR_OP_FIELD_MOVE : MIR_OP_MOVE,
                        .line = line, .dst_local = dst, .has_src_path = 1, .src_path = p
                    });
                } else {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_DROP, .line = line, .dst_local = MIR_NO_LOCAL,
                        .has_src_path = 1, .src_path = p
                    });
                }
                return dst;
            }
        }
        if (cname && (!strcmp(cname, "read_ref") || !strcmp(cname, "read_view") || !strcmp(cname, "mut_view"))) {
            MirPath p;
            if (!n->data.call.args || n->data.call.args->next) {
                char message[128];
                snprintf(message, sizeof(message), "%s expects one argument", cname);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, message);
                return MIR_NO_LOCAL;
            }
            if (!lower_path(ctx, n->data.call.args, &p)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "a view requires an addressable argument");
                return MIR_NO_LOCAL;
            }
            int is_mut = !strcmp(cname, "mut_view");
            int is_ref = !strcmp(cname, "read_ref");
            MirType *source = mir_path_type(ctx, &p);
            if (source && source->kind == MIR_TY_VIEW_REF) {
                if (!is_ref) p = mir_path_deref(ctx->arena, p);
                source = source->inner;
            }
            if (!source || source->kind == MIR_TY_RAW_PTR) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "a view requires checked storage with a known element type");
                return MIR_NO_LOCAL;
            }
            MirType *elem = source;
            if (!is_ref && (source->kind == MIR_TY_ARRAY || source->kind == MIR_TY_VEC ||
                source->kind == MIR_TY_VIEW_SLICE || source->kind == MIR_TY_HEAP ||
                source->kind == MIR_TY_OWNER))
                elem = source->inner;
            MirType *vt = is_ref ? mir_type_view_ref(ctx->mod, MIR_ORIGIN_READ, elem)
                : mir_type_view_slice(ctx->mod, is_mut ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ, elem);
            uint32_t dst = new_temp(ctx, vt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = is_ref ? MIR_OP_LOAN_READ : is_mut ? MIR_OP_LOAN_MUT : MIR_OP_SUBVIEW,
                .line = line, .dst_local = dst, .has_src_path = 1, .src_path = p
            });
            return dst;
        }
        if (cname && !strcmp(cname, "std_option_payload_ref")) {
            MirPath path;
            MirType *type = NULL;
            if (n->data.call.args && !n->data.call.args->next && lower_path(ctx, n->data.call.args, &path))
                type = mir_path_type(ctx, &path);
            if (!type || type->kind != MIR_TY_OPTION || !type->inner || type->inner->kind == MIR_TY_VOID) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "std_option_payload_ref requires an addressable option with a payload");
                return MIR_NO_LOCAL;
            }
            MirType *ref = mir_type_view_ref(ctx->mod, MIR_ORIGIN_READ, type->inner);
            uint32_t dst = new_temp(ctx, mir_type_option(ctx->mod, ref), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LOAN_READ, .line = line, .dst_local = dst,
                .has_src_path = 1, .src_path = path
            });
            return dst;
        }
        if (cname && !strcmp(cname, "std_require_copyable_elements")) {
            MirPath path;
            const MirType *type = NULL;
            if (n->data.call.args && !n->data.call.args->next && lower_path(ctx, n->data.call.args, &path))
                type = mir_path_type(ctx, &path);
            if (!type || type->kind != MIR_TY_VIEW_SLICE || !mir_type_is_copy(ctx->mod, type->inner))
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "sorting requires copyable element types");
            return MIR_NO_LOCAL;
        }
        if (cname && !strcmp(cname, "std_map_inline_word64")) {
            int ok = 0;
            MirPath path;
            const MirType *mt = NULL;
            if (n->data.call.args && !n->data.call.args->next && lower_path(ctx, n->data.call.args, &path))
                mt = mir_path_type(ctx, &path);
            if (mt && mt->kind == MIR_TY_VIEW_REF) mt = mt->inner;
            if (mt && mt->kind == MIR_TY_STRUCT && mt->name) {
                const MirStruct *sd = mir_find_struct(ctx->mod, mt->name);
                if (sd && sd->field_count >= 1 && sd->fields[0].type &&
                    sd->fields[0].type->kind == MIR_TY_VEC && sd->fields[0].type->inner &&
                    sd->fields[0].type->inner->kind == MIR_TY_STRUCT && sd->fields[0].type->inner->name) {
                    const MirStruct *slot_sd = mir_find_struct(ctx->mod, sd->fields[0].type->inner->name);
                    if (slot_sd && slot_sd->field_count >= 1 && slot_sd->fields[0].type &&
                        slot_sd->fields[0].type->kind == MIR_TY_OPTION && slot_sd->fields[0].type->inner) {
                        MirTypeKind vk = slot_sd->fields[0].type->inner->kind;
                        ok = (vk == MIR_TY_I64 || vk == MIR_TY_U64 || vk == MIR_TY_F64);
                    }
                }
            }
            uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_BOOL, .line = line, .dst_local = dst, .int_imm = ok ? 1 : 0
            });
            return dst;
        }
        if (cname && (!strcmp(cname, "std_map_word_to_bits") || !strcmp(cname, "std_map_word_bits_to_opt"))) {
            int to_bits = !strcmp(cname, "std_map_word_to_bits");
            ASTNode *vals_arg = n->data.call.args;
            ASTNode *src_arg = vals_arg ? vals_arg->next : NULL;
            MirPath vals_path;
            if (!vals_arg || !src_arg || src_arg->next || !lower_path(ctx, vals_arg, &vals_path)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "std_map word64 conversion requires (values, value_or_bits)");
                return MIR_NO_LOCAL;
            }
            const MirType *mt = mir_path_type(ctx, &vals_path);
            if (mt && mt->kind == MIR_TY_VIEW_REF) mt = mt->inner;
            MirType *vt = NULL;
            int is_w64 = 0;
            if (mt && mt->kind == MIR_TY_STRUCT && mt->name) {
                const MirStruct *sd = mir_find_struct(ctx->mod, mt->name);
                if (sd && sd->field_count >= 1 && sd->fields[0].type &&
                    sd->fields[0].type->kind == MIR_TY_VEC && sd->fields[0].type->inner &&
                    sd->fields[0].type->inner->kind == MIR_TY_STRUCT && sd->fields[0].type->inner->name) {
                    const MirStruct *slot_sd = mir_find_struct(ctx->mod, sd->fields[0].type->inner->name);
                    if (slot_sd && slot_sd->field_count >= 1 && slot_sd->fields[0].type &&
                        slot_sd->fields[0].type->kind == MIR_TY_OPTION && slot_sd->fields[0].type->inner) {
                        vt = slot_sd->fields[0].type->inner;
                        is_w64 = (vt->kind == MIR_TY_I64 || vt->kind == MIR_TY_U64 || vt->kind == MIR_TY_F64);
                    }
                }
            }
            if (to_bits) {
                uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_U64), line);
                if (!is_w64) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_CONST_INT, .line = line, .dst_local = dst, .int_imm = 0
                    });
                    return dst;
                }
                uint32_t src_l = lower_expr_as(ctx, src_arg, vt);
                if (src_l == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                MirCallArg *arg = arena_alloc(ctx->arena, sizeof(*arg));
                memset(arg, 0, sizeof(*arg));
                arg->path = mir_path_local(src_l);
                arg->mode = MIR_MODE_READ;
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_INTRINSIC, .line = line, .dst_local = dst,
                    .callee_name = "__wky_word64_bits", .args = arg, .arg_count = 1
                });
                return dst;
            }
            MirType *opt_ty = (expected_ty && expected_ty->kind == MIR_TY_OPTION)
                ? expected_ty : (vt ? mir_type_option(ctx->mod, vt) : NULL);
            if (!opt_ty) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "std_map_word_bits_to_opt could not determine option<V> type");
                return MIR_NO_LOCAL;
            }
            uint32_t dst = new_temp(ctx, opt_ty, line);
            if (!is_w64) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                    .int_imm = 0, .has_src_path = 0
                });
                return dst;
            }
            uint32_t bits_l = lower_expr_as(ctx, src_arg, mir_type_prim(ctx->mod, MIR_TY_U64));
            if (bits_l == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            MirCallArg *arg = arena_alloc(ctx->arena, sizeof(*arg));
            memset(arg, 0, sizeof(*arg));
            arg->path = mir_path_local(bits_l);
            arg->mode = MIR_MODE_READ;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_INTRINSIC, .line = line, .dst_local = dst,
                .callee_name = "__wky_word64_some", .cast_type = vt,
                .args = arg, .arg_count = 1
            });
            return dst;
        }
        if (cname && !strcmp(cname, "std_map_word_ptr_opt_ref")) {
            ASTNode *owner_arg = n->data.call.args;
            ASTNode *ptr_arg = owner_arg ? owner_arg->next : NULL;
            MirPath owner_path, ptr_path;
            if ((!ctx->in_unsafe && !ctx->fn->is_unsafe) ||
                !owner_arg || !ptr_arg || ptr_arg->next ||
                !lower_path(ctx, owner_arg, &owner_path) || !lower_path(ctx, ptr_arg, &ptr_path)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "std_map_word_ptr_opt_ref requires unsafe and (self, raw_ptr)");
                return MIR_NO_LOCAL;
            }
            MirType *opt_ty = expected_ty;
            if (!opt_ty || opt_ty->kind != MIR_TY_OPTION || !opt_ty->inner ||
                opt_ty->inner->kind != MIR_TY_VIEW_REF) {
                /* Extract V from map<K, V> -> values (field 2) -> slots (field 0) -> option<V> (field 0). */
                const MirType *mt = mir_path_type(ctx, &owner_path);
                if (mt && mt->kind == MIR_TY_VIEW_REF) mt = mt->inner;
                MirType *vt = NULL;
                if (mt && mt->kind == MIR_TY_STRUCT && mt->name) {
                    const MirStruct *msd = mir_find_struct(ctx->mod, mt->name);
                    if (msd && msd->field_count >= 3 && msd->fields[2].type &&
                        msd->fields[2].type->kind == MIR_TY_STRUCT && msd->fields[2].type->name) {
                        const MirStruct *vsd = mir_find_struct(ctx->mod, msd->fields[2].type->name);
                        if (vsd && vsd->field_count >= 1 && vsd->fields[0].type &&
                            vsd->fields[0].type->kind == MIR_TY_VEC && vsd->fields[0].type->inner &&
                            vsd->fields[0].type->inner->kind == MIR_TY_STRUCT && vsd->fields[0].type->inner->name) {
                            const MirStruct *ssd = mir_find_struct(ctx->mod, vsd->fields[0].type->inner->name);
                            if (ssd && ssd->field_count >= 1 && ssd->fields[0].type &&
                                ssd->fields[0].type->kind == MIR_TY_OPTION)
                                vt = ssd->fields[0].type->inner;
                        }
                    }
                }
                if (!vt) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "std_map_word_ptr_opt_ref could not determine map value type");
                    return MIR_NO_LOCAL;
                }
                opt_ty = mir_type_option(ctx->mod, mir_type_view_ref(ctx->mod, MIR_ORIGIN_READ, vt));
            }
            uint32_t dst = new_temp(ctx, opt_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LOAN_READ, .line = line, .dst_local = dst,
                .has_src_path = 1, .src_path = owner_path,
                .has_src2_path = 1, .src2_path = ptr_path
            });
            return dst;
        }
        if (cname && (!strcmp(cname, "vec_new") || !strcmp(cname, "vec_with_capacity"))) {
            ASTNode *capacity = n->data.call.args;
            int sized = !strcmp(cname, "vec_with_capacity");
            if ((sized && (!capacity || capacity->next)) || (!sized && capacity)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "vec.new takes no arguments and vec.with_capacity takes one capacity");
                return MIR_NO_LOCAL;
            }
            MirType *vt = (expected_ty && expected_ty->kind == MIR_TY_VEC) ? expected_ty
                          : ((ty->kind == MIR_TY_VEC) ? ty : mir_type_vec(ctx->mod, mir_type_prim(ctx->mod, MIR_TY_U8)));
            if (sized && (!expected_ty || expected_ty->kind != MIR_TY_VEC) && ty->kind != MIR_TY_VEC) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "vec.with_capacity needs an expected vec<element> type");
                return MIR_NO_LOCAL;
            }
            uint32_t dst = new_temp(ctx, vt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_VEC_NEW, .line = line, .dst_local = dst
            });
            if (sized) {
                MirType *i64 = mir_type_prim(ctx->mod, MIR_TY_I64);
                uint32_t count = lower_expr_as(ctx, capacity, i64);
                if (count == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                if (!is_int_type(ctx->fn->locals[count].type)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "vec capacity must be an integer");
                    return MIR_NO_LOCAL;
                }
                if (!mir_types_equal(ctx->fn->locals[count].type, i64))
                    count = checked_conversion(ctx, mir_path_local(count), i64, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_VEC_RESERVE, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = mir_path_local(dst),
                    .has_src_path = 1, .src_path = mir_path_local(count)
                });
            }
            return dst;
        }
        if (cname && (!strcmp(cname, "vec_push") || !strcmp(cname, "vec_pop") ||
                      !strcmp(cname, "vec_len") || !strcmp(cname, "vec_capacity") ||
                      !strcmp(cname, "vec_empty") || !strcmp(cname, "vec_reserve") ||
                      !strcmp(cname, "vec_try_reserve"))) {
            int push = !strcmp(cname, "vec_push");
            int pop = !strcmp(cname, "vec_pop");
            int fallible = !strcmp(cname, "vec_try_reserve");
            int reserve = fallible || !strcmp(cname, "vec_reserve");
            ASTNode *receiver = n->data.call.args;
            ASTNode *argument = receiver ? receiver->next : NULL;
            MirPath vp;
            if ((push || reserve) != !!argument || (argument && argument->next) ||
                !lower_path(ctx, receiver, &vp)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "vec operation requires an addressable receiver and the correct number of arguments");
                return MIR_NO_LOCAL;
            }
            MirType *vt = mir_path_type(ctx, &vp);
            if (vt && vt->kind == MIR_TY_VIEW_REF) {
                vp = mir_path_deref(ctx->arena, vp);
                vt = vt->inner;
            }
            if (!vt || vt->kind != MIR_TY_VEC || !vt->inner || vt->inner->kind == MIR_TY_VOID) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "vec operation requires a vec with a concrete element type");
                return MIR_NO_LOCAL;
            }
            if (push || reserve) {
                MirPath operand;
                if (reserve || !lower_path(ctx, argument, &operand)) {
                    MirType *type = reserve ? mir_type_prim(ctx->mod, MIR_TY_I64) : vt->inner;
                    uint32_t value = lower_expr_as(ctx, argument, type);
                    if (value == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                    if (reserve) {
                        if (!is_int_type(ctx->fn->locals[value].type)) {
                            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                                   "vec capacity must be an integer");
                            return MIR_NO_LOCAL;
                        }
                        if (!mir_types_equal(ctx->fn->locals[value].type, type))
                            value = checked_conversion(ctx, mir_path_local(value), type, line);
                    }
                    operand = mir_path_local(value);
                }
                if (push) {
                    const MirType *source = mir_path_type(ctx, &operand);
                    if (source && !mir_types_equal(source, vt->inner) &&
                        (is_int_type(source) || is_float_type(source)) &&
                        (is_int_type(vt->inner) || is_float_type(vt->inner))) {
                        operand = mir_path_local(checked_conversion(ctx, operand, vt->inner, line));
                    }
                }
                uint32_t dst = fallible ? new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line) : MIR_NO_LOCAL;
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = reserve ? MIR_OP_VEC_RESERVE : MIR_OP_VEC_PUSH, .line = line, .dst_local = dst,
                    .has_dst_path = 1, .dst_path = vp, .has_src_path = 1, .src_path = operand
                });
                return dst;
            }
            MirType *i64 = mir_type_prim(ctx->mod, MIR_TY_I64);
            uint32_t dst = new_temp(ctx, pop ? vt->inner : i64, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = pop ? MIR_OP_VEC_POP : !strcmp(cname, "vec_capacity") ? MIR_OP_VEC_CAPACITY : MIR_OP_SLICE_LEN,
                .line = line, .dst_local = dst, .has_src_path = 1, .src_path = vp
            });
            if (!strcmp(cname, "vec_empty")) {
                uint32_t zero = new_temp(ctx, i64, line);
                uint32_t empty = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CONST_INT, .line = line, .dst_local = zero
                });
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CMP, .sub_op = MIR_CMP_EQ, .line = line, .dst_local = empty,
                    .has_src_path = 1, .src_path = mir_path_local(dst),
                    .has_src2_path = 1, .src2_path = mir_path_local(zero)
                });
                return empty;
            }
            return dst;
        }
        if (cname && (!strcmp(cname, "lock_acquire") || !strcmp(cname, "lock_release")) &&
            n->data.call.args) {
            int is_acq = !strcmp(cname, "lock_acquire");
            uint32_t lvl = 1;
            if (n->data.call.args->type == NODE_LITERAL)
                lvl = (uint32_t)n->data.call.args->data.literal.i64_val;
            MirInst in = {
                .op = is_acq ? MIR_OP_LOCK_ACQUIRE : MIR_OP_LOCK_RELEASE,
                .line = line, .dst_local = MIR_NO_LOCAL, .lock_level = lvl
            };
            if (n->data.call.args->next) {
                uint32_t sh = lower_expr(ctx, n->data.call.args->next);
                if (sh != MIR_NO_LOCAL) {
                    in.has_src_path = 1;
                    in.src_path = mir_path_local(sh);
                }
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, in);
            return MIR_NO_LOCAL;
        }
        if (cname && !strcmp(cname, "__wky_channel_empty_payload")) {
            if ((!ctx->in_unsafe && !ctx->fn->is_unsafe) || !expected_ty || n->data.call.args ||
                !mir_type_is_send(ctx->mod, expected_ty)) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "channel payload storage requires an unsafe block and a sendable type");
                return MIR_NO_LOCAL;
            }
            uint32_t dst = new_temp(ctx, expected_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_NULL, .line = line, .dst_local = dst, .is_static_origin = 1
            });
            return dst;
        }
        if (cname && !strcmp(cname, "__wky_channel_new")) {
            ASTNode *capacity = n->data.call.args;
            ASTNode *witness = capacity ? capacity->next : NULL;
            MirType *pointer = witness ? lower_type(ctx, witness->data_type, line) : NULL;
            MirType *element = pointer && pointer->kind == MIR_TY_RAW_PTR ? pointer->inner : NULL;
            if ((!ctx->in_unsafe && !ctx->fn->is_unsafe) || !witness || witness->next || !element ||
                element->kind == MIR_TY_VOID || element->kind == MIR_TY_MATH_INT ||
                element->kind == MIR_TY_MATH_REAL || !mir_type_is_send(ctx->mod, element)) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "channel<T> requires a sendable runtime payload with no borrowed origins");
                return MIR_NO_LOCAL;
            }
            MirType *u64t = mir_type_prim(ctx->mod, MIR_TY_U64);
            MirType *ptr = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
            uint32_t count = lower_expr_as(ctx, capacity, u64t);
            if (count == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            MirType *params[] = { u64t, u64t, u64t, ptr };
            ensure_runtime_extern(ctx, "wky_chan_create_owned", ptr, 4, params, line);
            uint32_t dst = new_temp(ctx, ptr, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_INTRINSIC, .line = line, .dst_local = dst,
                .callee_name = "wky_chan_create_owned", .cast_type = element,
                .has_src_path = 1, .src_path = mir_path_local(count)
            });
            return dst;
        }
        if (cname && !strcmp(cname, "mutex_new") && n->data.call.args && !n->data.call.args->next) {
            MirType *mutex_ty = expected_ty ? expected_ty : ty;
            MirStruct *ms = mutex_ty->kind == MIR_TY_STRUCT && mutex_ty->name
                ? mir_find_struct(ctx->mod, mutex_ty->name) : NULL;
            if (!ms || strncmp(ms->name, "wky_mutex$$", 11) || ms->field_count != 2) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "mutex_new requires a mutex<T> destination");
                return MIR_NO_LOCAL;
            }
            uint32_t iv = lower_expr_as(ctx, n->data.call.args, ms->fields[1].type);
            if (iv == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            MirType *vp = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
            ensure_runtime_extern(ctx, "wky_mutex_new", vp, 0, NULL, line);
            uint32_t mp = new_temp(ctx, vp, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CALL, .line = line, .dst_local = mp,
                .callee_name = "wky_mutex_new", .args = NULL, .arg_count = 0
            });
            uint32_t dst = new_temp(ctx, mutex_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_NULL, .line = line, .dst_local = dst, .is_static_origin = 1
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_field(ctx->arena, mir_path_local(dst), 0),
                .has_src_path = 1, .src_path = mir_path_local(mp)
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_field(ctx->arena, mir_path_local(dst), 1),
                .has_src_path = 1, .src_path = mir_path_local(iv)
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_FINISH_STRUCT, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_src_path = 1, .src_path = mir_path_local(dst)
            });
            return dst;
        }
        if (cname && !strcmp(cname, "mutex_destroy") && n->data.call.args && !n->data.call.args->next) {
            MirPath mp;
            if (!lower_path(ctx, n->data.call.args, &mp)) {
                uint32_t mo = lower_expr(ctx, n->data.call.args);
                if (mo == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                mp = mir_path_local(mo);
            }
            const MirType *mt = mir_path_type(ctx, &mp);
            if (!mt || mt->kind != MIR_TY_STRUCT || !mt->name || strncmp(mt->name, "wky_mutex$$", 11)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "mutex_destroy requires a mutex<T> value");
                return MIR_NO_LOCAL;
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_DROP, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_src_path = 1, .src_path = mp
            });
            return MIR_NO_LOCAL;
        }
        if (cname && !strcmp(cname, "__wky_forget") &&
            n->data.call.args && !n->data.call.args->next) {
            if (!ctx->in_unsafe && !ctx->fn->is_unsafe) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "__wky_forget requires an unsafe block");
                return MIR_NO_LOCAL;
            }
            MirPath fp;
            if (!lower_path(ctx, n->data.call.args, &fp)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "__wky_forget requires an addressable value");
                return MIR_NO_LOCAL;
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_INTRINSIC, .line = line, .dst_local = MIR_NO_LOCAL,
                .callee_name = "__wky_forget",
                .has_src_path = 1, .src_path = fp
            });
            return MIR_NO_LOCAL;
        }
        if (cname && !strcmp(cname, "atomic_new") && n->data.call.args && !n->data.call.args->next) {
            MirType *val_ty = NULL;
            if (expected_ty && expected_ty->kind == MIR_TY_ATOMIC) {
                val_ty = expected_ty->inner;
            } else if (expected_ty && expected_ty->kind == MIR_TY_STRUCT && expected_ty->name) {
                MirStruct *ms = mir_find_struct(ctx->mod, expected_ty->name);
                if (ms && ms->field_count >= 1) val_ty = ms->fields[0].type;
            }
            uint32_t iv = lower_expr_as(ctx, n->data.call.args, val_ty);
            if (!val_ty && iv != MIR_NO_LOCAL) val_ty = ctx->fn->locals[iv].type;
            if (!val_ty || !mir_type_is_atomic_value(val_ty)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "atomic<T> only supports bool, i8..i128, u8..u128, and raw pointer types");
                return MIR_NO_LOCAL;
            }
            MirType *at_ty = (expected_ty && expected_ty->kind == MIR_TY_ATOMIC)
                                 ? expected_ty : mir_type_atomic(ctx->mod, val_ty);
            uint32_t dst = new_temp(ctx, at_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .int_imm = 1, /* atomic_init marker (allowed only on fresh temp inside atomic_new) */
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = (iv != MIR_NO_LOCAL),
                .src_path = mir_path_local(iv != MIR_NO_LOCAL ? iv : 0)
            });
            return dst;
        }
        if (cname && !strcmp(cname, "atomic_fence")) {
            WkyMemOrder ord = WKY_ORD_SEQ_CST;
            if (n->data.call.args) {
                if (n->data.call.args->next ||
                    !(n->data.call.args->type == NODE_LITERAL &&
                      n->data.call.args->data_type &&
                      n->data.call.args->data_type->kind == TYPE_ENUM &&
                      n->data.call.args->data_type->name &&
                      !strcmp(n->data.call.args->data_type->name, "memory_order") &&
                      n->data.call.args->data.literal.i64_val >= 0 &&
                      n->data.call.args->data.literal.i64_val <= 4)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "atomic_fence expects optional constant memory_order argument");
                    return MIR_NO_LOCAL;
                }
                ord = (WkyMemOrder)n->data.call.args->data.literal.i64_val;
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ATOMIC_FENCE, .line = line, .dst_local = MIR_NO_LOCAL,
                .mem_order = ord, .atomic_from_typed = 1
            });
            return MIR_NO_LOCAL;
        }
        if (cname && (!strcmp(cname, "atomic_is_lock_free") ||
                      !strcmp(cname, "atomic_always_lock_free")) &&
            n->data.call.args && !n->data.call.args->next) {
            MirPath ap;
            MirType *lt = NULL;
            if (lower_path(ctx, n->data.call.args, &ap)) lt = mir_path_type(ctx, &ap);
            if (!lt) lt = deduce_ast_type(ctx, n->data.call.args, line);
            int lf = mir_type_size_lock_free(lt);
            uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_BOOL, .line = line, .dst_local = dst, .int_imm = lf ? 1 : 0
            });
            return dst;
        }
        if (cname && !strncmp(cname, "__wky_atomic_", 13) && n->data.call.args) {
            const char *op = cname + 13;
            MirPath ap;
            if (!lower_path(ctx, n->data.call.args, &ap)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "atomic method receiver must be an addressable atomic<T> place");
                return MIR_NO_LOCAL;
            }
            MirType *at = mir_path_type(ctx, &ap);
            if (at && at->kind == MIR_TY_VIEW_REF && at->inner && at->inner->kind == MIR_TY_ATOMIC)
                at = at->inner;
            if (!at || at->kind != MIR_TY_ATOMIC || !at->inner) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "atomic method requires receiver of type atomic<T>");
                return MIR_NO_LOCAL;
            }
            MirType *vt = at->inner;
            ASTNode *a1 = n->data.call.args->next;
            ASTNode *a2 = a1 ? a1->next : NULL;
            ASTNode *a3 = a2 ? a2->next : NULL;
            ASTNode *a4 = a3 ? a3->next : NULL;
            #define PARSE_ORD(node_ptr, dst_ord) do { \
                if (!(node_ptr)) { (dst_ord) = WKY_ORD_SEQ_CST; } \
                else if ((node_ptr)->type == NODE_LITERAL && (node_ptr)->data_type && \
                         (node_ptr)->data_type->kind == TYPE_ENUM && (node_ptr)->data_type->name && \
                         !strcmp((node_ptr)->data_type->name, "memory_order") && \
                         (node_ptr)->data.literal.i64_val >= 0 && (node_ptr)->data.literal.i64_val <= 4) { \
                    (dst_ord) = (WkyMemOrder)(node_ptr)->data.literal.i64_val; \
                } else { \
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, \
                                           "atomic memory ordering argument must be a constant memory_order.{relaxed,acquire,release,acq_rel,seq_cst}"); \
                    return MIR_NO_LOCAL; \
                } \
            } while (0)
            if (!strcmp(op, "is_lock_free") || !strcmp(op, "is_always_lock_free")) {
                uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CONST_BOOL, .line = line, .dst_local = dst,
                    .int_imm = mir_type_size_lock_free(vt) ? 1 : 0
                });
                return dst;
            }
            if (!strcmp(op, "load")) {
                if (a2) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "atomic.load takes at most 1 memory_order argument");
                    return MIR_NO_LOCAL;
                }
                WkyMemOrder ord = WKY_ORD_SEQ_CST;
                PARSE_ORD(a1, ord);
                uint32_t dst = new_temp(ctx, vt, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_ATOMIC_LOAD, .line = line, .dst_local = dst,
                    .has_src_path = 1, .src_path = ap, .mem_order = ord, .atomic_from_typed = 1
                });
                return dst;
            }
            if (!strcmp(op, "store")) {
                if (!a1 || a3) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "atomic.store takes (value[, memory_order])");
                    return MIR_NO_LOCAL;
                }
                WkyMemOrder ord = WKY_ORD_SEQ_CST;
                PARSE_ORD(a2, ord);
                uint32_t val = lower_expr_as(ctx, a1, vt);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_ATOMIC_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = ap,
                    .has_src_path = (val != MIR_NO_LOCAL),
                    .src_path = mir_path_local(val != MIR_NO_LOCAL ? val : 0),
                    .mem_order = ord, .atomic_from_typed = 1
                });
                return MIR_NO_LOCAL;
            }
            if (!strcmp(op, "exchange") || !strncmp(op, "fetch_", 6)) {
                if (!a1 || a3) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "atomic RMW method takes (operand[, memory_order])");
                    return MIR_NO_LOCAL;
                }
                MirAtomicRmwOp rop = MIR_RMW_XCHG;
                if (!strcmp(op, "fetch_add")) rop = MIR_RMW_ADD;
                else if (!strcmp(op, "fetch_sub")) rop = MIR_RMW_SUB;
                else if (!strcmp(op, "fetch_and")) rop = MIR_RMW_AND;
                else if (!strcmp(op, "fetch_or")) rop = MIR_RMW_OR;
                else if (!strcmp(op, "fetch_xor")) rop = MIR_RMW_XOR;
                else if (!strcmp(op, "fetch_min")) rop = MIR_RMW_MIN;
                else if (!strcmp(op, "fetch_max")) rop = MIR_RMW_MAX;
                WkyMemOrder ord = WKY_ORD_SEQ_CST;
                PARSE_ORD(a2, ord);
                uint32_t val = lower_expr_as(ctx, a1, vt);
                uint32_t dst = new_temp(ctx, vt, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_ATOMIC_RMW, .line = line, .dst_local = dst,
                    .rmw_op = rop,
                    .has_dst_path = 1, .dst_path = ap,
                    .has_src_path = (val != MIR_NO_LOCAL),
                    .src_path = mir_path_local(val != MIR_NO_LOCAL ? val : 0),
                    .mem_order = ord, .atomic_from_typed = 1
                });
                return dst;
            }
            if (!strcmp(op, "cas") || !strcmp(op, "cas_strong") ||
                !strcmp(op, "cas_weak")) {
                int is_ce = strcmp(op, "cas") != 0;
                int is_weak = !strcmp(op, "cas_weak");
                if (!a1 || !a2 || (is_ce && a4 && a4->next) || (!is_ce && a3 && a3->next)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           is_ce ? "compare_exchange takes (mut expected, desired[, success[, failure]])"
                                                 : "atomic.cas takes (expected, desired[, memory_order])");
                    return MIR_NO_LOCAL;
                }
                WkyMemOrder succ = WKY_ORD_SEQ_CST;
                WkyMemOrder fail = WKY_ORD_SEQ_CST;
                if (is_ce) {
                    PARSE_ORD(a3, succ);
                    if (a4) {
                        PARSE_ORD(a4, fail);
                    } else {
                        if (succ == WKY_ORD_ACQ_REL) fail = WKY_ORD_ACQUIRE;
                        else if (succ == WKY_ORD_RELEASE) fail = WKY_ORD_RELAXED;
                        else fail = succ;
                    }
                } else {
                    PARSE_ORD(a3, succ);
                    if (succ == WKY_ORD_ACQ_REL) fail = WKY_ORD_ACQUIRE;
                    else if (succ == WKY_ORD_RELEASE) fail = WKY_ORD_RELAXED;
                    else fail = succ;
                }
                MirPath exp_p;
                if (is_ce) {
                    if (a1->arg_mode != 2 || !lower_path(ctx, a1, &exp_p)) {
                        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                               "compare_exchange_strong/weak requires `mut expected` addressable variable");
                        return MIR_NO_LOCAL;
                    }
                } else {
                    uint32_t exp_l = lower_expr_as(ctx, a1, vt);
                    exp_p = mir_path_local(exp_l != MIR_NO_LOCAL ? exp_l : 0);
                }
                uint32_t des_l = lower_expr_as(ctx, a2, vt);
                uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_ATOMIC_CAS, .line = line, .dst_local = dst,
                    .has_dst_path = 1, .dst_path = ap,
                    .has_src_path = 1, .src_path = exp_p,
                    .has_src2_path = (des_l != MIR_NO_LOCAL),
                    .src2_path = mir_path_local(des_l != MIR_NO_LOCAL ? des_l : 0),
                    .mem_order = succ, .fail_order = fail,
                    .is_weak_cas = is_weak, .cas_has_expected_out = is_ce,
                    .atomic_from_typed = 1
                });
                return dst;
            }
            if (!strcmp(op, "wait")) {
                if (!a1 || a3) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "atomic.wait takes (expected[, memory_order])");
                    return MIR_NO_LOCAL;
                }
                WkyMemOrder ord = WKY_ORD_SEQ_CST;
                PARSE_ORD(a2, ord);
                uint32_t exp_l = lower_expr_as(ctx, a1, vt);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_ATOMIC_WAIT, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_src_path = 1, .src_path = ap,
                    .has_src2_path = (exp_l != MIR_NO_LOCAL),
                    .src2_path = mir_path_local(exp_l != MIR_NO_LOCAL ? exp_l : 0),
                    .mem_order = ord, .atomic_from_typed = 1
                });
                return MIR_NO_LOCAL;
            }
            if (!strcmp(op, "notify_one") || !strcmp(op, "notify_all")) {
                if (a1) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "atomic.notify_one/all takes no arguments");
                    return MIR_NO_LOCAL;
                }
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_ATOMIC_NOTIFY, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_src_path = 1, .src_path = ap,
                    .int_imm = !strcmp(op, "notify_all") ? 1 : 0,
                    .atomic_from_typed = 1
                });
                return MIR_NO_LOCAL;
            }
            #undef PARSE_ORD
        }
        if (cname && (!strcmp(cname, "atomic_load_relaxed") ||
                      !strcmp(cname, "atomic_load_acq") ||
                      !strcmp(cname, "atomic_load_seqcst")) &&
            n->data.call.args && !n->data.call.args->next) {
            WkyMemOrder ord = !strcmp(cname, "atomic_load_relaxed") ? WKY_ORD_RELAXED :
                              (!strcmp(cname, "atomic_load_acq") ? WKY_ORD_ACQUIRE : WKY_ORD_SEQ_CST);
            MirPath lp;
            if (!lower_path(ctx, n->data.call.args, &lp)) {
                uint32_t tmp = lower_expr(ctx, n->data.call.args);
                lp = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
            }
            MirType *lt = mir_path_type(ctx, &lp);
            if (!lt) lt = ty;
            uint32_t dst = new_temp(ctx, lt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ATOMIC_LOAD, .line = line, .dst_local = dst,
                .has_src_path = 1, .src_path = lp, .mem_order = ord
            });
            return dst;
        }
        if (cname && (!strcmp(cname, "atomic_store_relaxed") ||
                      !strcmp(cname, "atomic_store_rel") ||
                      !strcmp(cname, "atomic_store_seqcst")) &&
            n->data.call.args && n->data.call.args->next && !n->data.call.args->next->next) {
            WkyMemOrder ord = !strcmp(cname, "atomic_store_relaxed") ? WKY_ORD_RELAXED :
                              (!strcmp(cname, "atomic_store_rel") ? WKY_ORD_RELEASE : WKY_ORD_SEQ_CST);
            MirPath lp;
            if (!lower_path(ctx, n->data.call.args, &lp)) {
                uint32_t tmp = lower_expr(ctx, n->data.call.args);
                lp = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
            }
            uint32_t val = lower_expr(ctx, n->data.call.args->next);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ATOMIC_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = lp,
                .has_src_path = (val != MIR_NO_LOCAL),
                .src_path = mir_path_local(val != MIR_NO_LOCAL ? val : 0),
                .mem_order = ord
            });
            return MIR_NO_LOCAL;
        }
        if (cname && (!strcmp(cname, "atomic_cas_relaxed") ||
                      !strcmp(cname, "atomic_cas_acqrel") ||
                      !strcmp(cname, "atomic_cas_seqcst")) &&
            n->data.call.args && n->data.call.args->next && n->data.call.args->next->next &&
            !n->data.call.args->next->next->next) {
            WkyMemOrder ord = !strcmp(cname, "atomic_cas_relaxed") ? WKY_ORD_RELAXED :
                              (!strcmp(cname, "atomic_cas_acqrel") ? WKY_ORD_ACQ_REL : WKY_ORD_SEQ_CST);
            MirPath lp;
            if (!lower_path(ctx, n->data.call.args, &lp)) {
                uint32_t tmp = lower_expr(ctx, n->data.call.args);
                lp = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
            }
            uint32_t exp_l = lower_expr(ctx, n->data.call.args->next);
            uint32_t des_l = lower_expr(ctx, n->data.call.args->next->next);
            uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ATOMIC_CAS, .line = line, .dst_local = dst,
                .has_dst_path = 1, .dst_path = lp,
                .has_src_path = (exp_l != MIR_NO_LOCAL),
                .src_path = mir_path_local(exp_l != MIR_NO_LOCAL ? exp_l : 0),
                .has_src2_path = (des_l != MIR_NO_LOCAL),
                .src2_path = mir_path_local(des_l != MIR_NO_LOCAL ? des_l : 0),
                .mem_order = ord
            });
            return dst;
        }
        if (cname && !strcmp(cname, "linearize")) {
            const char *step_nm = NULL;
            if (n->data.call.args && n->data.call.args->type == NODE_VAR_REF)
                step_nm = arena_strdup(ctx->arena, n->data.call.args->data.var_ref.name);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LINEARIZE, .line = line, .dst_local = MIR_NO_LOCAL,
                .callee_name = step_nm
            });
            return MIR_NO_LOCAL;
        }
        if (cname && !strcmp(cname, "thread_send") &&
            n->data.call.args && !n->data.call.args->next) {
            if (n->data.call.args->arg_mode == 2 || n->data.call.args->arg_mode == 4) {
                mir_record_build_error(ctx->mod, MIR_ERR_SEND_ORIGIN, line, ctx->fn->name,
                                       "thread_send(...) transfers a value across threads and forbids `mut`/`out` borrow mode");
            }
            MirPath sp;
            if (!lower_path(ctx, n->data.call.args, &sp)) {
                uint32_t tmp = lower_expr(ctx, n->data.call.args);
                sp = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_SEND, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_src_path = 1, .src_path = sp
            });
            return MIR_NO_LOCAL;
        }
        if (cname && (!strcmp(cname, "cancel_check") || !strcmp(cname, "task_cancelled")) &&
            !n->data.call.args) {
            uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CANCEL_CHECK, .line = line, .dst_local = dst
            });
            return dst;
        }
        if (cname && !strcmp(cname, "request_cancel") &&
            n->data.call.args && !n->data.call.args->next) {
            uint32_t code = lower_expr(ctx, n->data.call.args);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_REQUEST_CANCEL, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_src_path = (code != MIR_NO_LOCAL),
                .src_path = mir_path_local(code != MIR_NO_LOCAL ? code : 0)
            });
            return MIR_NO_LOCAL;
        }
        if (cname && !strcmp(cname, "chan_recv") && !n->data.call.args) {
            uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_U64), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CHAN_RECV, .line = line, .dst_local = dst
            });
            return dst;
        }
        if (cname && !strcmp(cname, "freeze") &&
            n->data.call.args && !n->data.call.args->next) {
            MirPath sp;
            if (!lower_path(ctx, n->data.call.args, &sp)) {
                uint32_t tmp = lower_expr(ctx, n->data.call.args);
                sp = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
            }
            MirType *inner = mir_path_type(ctx, &sp);
            if (!inner) inner = mir_type_prim(ctx->mod, MIR_TY_U64);
            MirType *arc_ty = mir_type_shared(ctx->mod, inner, 1);
            uint32_t dst = new_temp(ctx, arc_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_FREEZE, .line = line, .dst_local = dst,
                .has_src_path = 1, .src_path = sp
            });
            return dst;
        }
        /* Numeric builtins: checked_{add,sub,mul}, wrap_{add,sub,mul}, sat_{add,sub,mul}, qadd/qsub/qmul, lossy_* */
        if (cname && (!strcmp(cname, "checked_add") || !strcmp(cname, "checked_sub") || !strcmp(cname, "checked_mul") ||
                      !strcmp(cname, "wrap_add") || !strcmp(cname, "wrap_sub") || !strcmp(cname, "wrap_mul")) &&
            n->data.call.args && n->data.call.args->next && !n->data.call.args->next->next) {
            int is_wrap = (cname[0] == 'w');
            const char *op_s = is_wrap ? cname + 5 : cname + 8;
            MirSubOp sub = !strcmp(op_s, "add") ? MIR_BIN_ADD : (!strcmp(op_s, "sub") ? MIR_BIN_SUB : MIR_BIN_MUL);
            uint32_t l = lower_expr(ctx, n->data.call.args);
            MirType *lt = (l != MIR_NO_LOCAL) ? ctx->fn->locals[l].type : ty;
            uint32_t r = lower_expr_as(ctx, n->data.call.args->next, lt);
            uint32_t dst = new_temp(ctx, lt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = is_wrap ? MIR_OP_WRAP_BINOP : MIR_OP_CHECKED_BINOP,
                .sub_op = sub, .line = line, .dst_local = dst,
                .has_src_path = (l != MIR_NO_LOCAL), .src_path = mir_path_local(l != MIR_NO_LOCAL ? l : 0),
                .has_src2_path = (r != MIR_NO_LOCAL), .src2_path = mir_path_local(r != MIR_NO_LOCAL ? r : 0)
            });
            return dst;
        }
        if (cname && (!strcmp(cname, "sat_add") || !strcmp(cname, "sat_sub") || !strcmp(cname, "sat_mul") ||
                      !strcmp(cname, "qadd") || !strcmp(cname, "qsub") || !strcmp(cname, "qmul")) &&
            n->data.call.args && n->data.call.args->next && !n->data.call.args->next->next) {
            uint32_t l = lower_expr(ctx, n->data.call.args);
            MirType *lt = (l != MIR_NO_LOCAL) ? ctx->fn->locals[l].type : ty;
            uint32_t r = lower_expr_as(ctx, n->data.call.args->next, lt);
            uint32_t dst = new_temp(ctx, lt, line);
            MirCallArg *iargs = arena_alloc(ctx->arena, sizeof(*iargs) * 2);
            memset(iargs, 0, sizeof(*iargs) * 2);
            iargs[0].path = mir_path_local(l != MIR_NO_LOCAL ? l : 0); iargs[0].mode = MIR_MODE_COPY;
            iargs[1].path = mir_path_local(r != MIR_NO_LOCAL ? r : 0); iargs[1].mode = MIR_MODE_COPY;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_INTRINSIC, .line = line, .dst_local = dst,
                .callee_name = arena_strdup(ctx->arena, cname),
                .args = iargs, .arg_count = 2
            });
            return dst;
        }
        if (cname && !strncmp(cname, "lossy_", 6) && n->data.call.args && !n->data.call.args->next) {
            const char *ts = cname + 6;
            MirTypeKind dk = MIR_TY_I32;
            if (!strcmp(ts, "i8")) dk = MIR_TY_I8;
            else if (!strcmp(ts, "u8")) dk = MIR_TY_U8;
            else if (!strcmp(ts, "i16")) dk = MIR_TY_I16;
            else if (!strcmp(ts, "u16")) dk = MIR_TY_U16;
            else if (!strcmp(ts, "i32")) dk = MIR_TY_I32;
            else if (!strcmp(ts, "u32")) dk = MIR_TY_U32;
            else if (!strcmp(ts, "i64")) dk = MIR_TY_I64;
            else if (!strcmp(ts, "u64")) dk = MIR_TY_U64;
            else if (!strcmp(ts, "i128")) dk = MIR_TY_I128;
            else if (!strcmp(ts, "u128")) dk = MIR_TY_U128;
            MirType *dt = mir_type_prim(ctx->mod, dk);
            uint32_t src = lower_expr(ctx, n->data.call.args);
            uint32_t dst = new_temp(ctx, dt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CAST, .line = line, .dst_local = dst, .cast_type = dt,
                .int_imm = MIR_CAST_LOSSY,
                .has_src_path = (src != MIR_NO_LOCAL), .src_path = mir_path_local(src != MIR_NO_LOCAL ? src : 0)
            });
            return dst;
        }
        /* Null-check on fallible owner<T>/Heap<T>: allocated(buf) -> bool */
        if (cname && !strcmp(cname, "allocated") && n->data.call.args && !n->data.call.args->next) {
            MirPath p;
            if (!lower_path(ctx, n->data.call.args, &p)) {
                uint32_t tmp = lower_expr(ctx, n->data.call.args);
                p = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
            }
            MirType *pt = mir_path_type(ctx, &p);
            uint32_t nul = new_temp(ctx, pt ? pt : mir_type_prim(ctx->mod, MIR_TY_RAW_PTR), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_NULL, .line = line, .dst_local = nul, .is_static_origin = 1
            });
            uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_NE, .line = line, .dst_local = dst,
                .has_src_path = 1, .src_path = p,
                .has_src2_path = 1, .src2_path = mir_path_local(nul)
            });
            return dst;
        }
        if (cname && !strcmp(cname, "prefix") && !mir_find_func(ctx->mod, cname)) {
            ASTNode *argument = n->data.call.args;
            const MirType *ref = expected_ty && expected_ty->kind == MIR_TY_OPTION ? expected_ty->inner : NULL;
            const MirType *array = ref && ref->kind == MIR_TY_VIEW_REF && ref->access == MIR_ORIGIN_READ ? ref->inner : NULL;
            if (!argument || argument->next || !array || array->kind != MIR_TY_ARRAY) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "prefix(slice) needs the expected type option<ref<[N]T>>");
                return MIR_NO_LOCAL;
            }
            MirPath path;
            if (!lower_path(ctx, argument, &path)) {
                uint32_t source = lower_expr(ctx, argument);
                if (source == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                path = mir_path_local(source);
            }
            const MirType *source = mir_path_type(ctx, &path);
            if (!source || source->kind != MIR_TY_VIEW_SLICE || !mir_types_equal(source->inner, array->inner)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "prefix needs a slice with the fixed array's element type");
                return MIR_NO_LOCAL;
            }
            uint32_t dst = new_temp(ctx, expected_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LOAN_READ, .line = line, .dst_local = dst,
                .has_src_path = 1, .src_path = path
            });
            return dst;
        }
        /* try(expr): propagate Err/None to enclosing Result/Option function, else unwrap Ok/Some */
        if (cname && !strcmp(cname, "try") && n->data.call.args && !n->data.call.args->next) {
            ASTNode *argument = n->data.call.args;
            ASTNode *callee = argument->type == NODE_CALL ? argument->data.call.callee : NULL;
            MirType *hint = expected_ty && callee && callee->type == NODE_VAR_REF &&
                !strcmp(callee->data.var_ref.name, "prefix") && !mir_find_func(ctx->mod, "prefix")
                ? mir_type_option(ctx->mod, expected_ty) : NULL;
            uint32_t v = lower_expr_as(ctx, argument, hint);
            if (v == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            MirType *vt = ctx->fn->locals[v].type;
            if (!vt || (vt->kind != MIR_TY_RESULT && vt->kind != MIR_TY_OPTION)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "try(...) expects a result<T, E> or option<T> expression");
                return MIR_NO_LOCAL;
            }
            MirType *ret_ty = ctx->fn->ret_type;
            const MirEnum *from_enum = NULL;
            uint32_t from_vidx = 0;
            int need_from = 0;
            if (!ret_ty || ret_ty->kind != vt->kind) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "try propagation requires a matching fallible return type");
                return MIR_NO_LOCAL;
            }
            if (vt->kind == MIR_TY_RESULT && !mir_types_equal(ret_ty->error, vt->error)) {
                int ambig = 0;
                if (find_from_variant(ctx->mod, ret_ty->error, vt->error,
                                      &from_enum, &from_vidx, &ambig)) {
                    need_from = 1;
                } else if (ambig) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "ambiguous @from conversion for error type in try(...)");
                    return MIR_NO_LOCAL;
                } else if (ret_ty->error && ret_ty->error->kind == MIR_TY_ENUM) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "no @from variant converts this error type into the return error enum (conversions do not chain)");
                    return MIR_NO_LOCAL;
                } else {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "try propagation requires a matching fallible return type");
                    return MIR_NO_LOCAL;
                }
            }
            if (!ctx->fn->locals[v].is_temp && mir_type_has_heap_drop(ctx->mod, vt)) {
                mir_record_build_error(ctx->mod, MIR_ERR_OWNERSHIP, line, ctx->fn->name,
                                       "use move(...) to unwrap an owning result or option");
                return MIR_NO_LOCAL;
            }
            MirType *ok_ty = vt->inner ? vt->inner : mir_type_prim(ctx->mod, MIR_TY_VOID);
            uint32_t tag_l = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_TAG, .line = line, .dst_local = tag_l,
                .has_src_path = 1, .src_path = mir_path_local(v)
            });
            uint32_t zero = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_INT, .line = line, .dst_local = zero, .int_imm = 0
            });
            uint32_t is_err = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_EQ, .line = line, .dst_local = is_err,
                .has_src_path = 1, .src_path = mir_path_local(tag_l),
                .has_src2_path = 1, .src2_path = mir_path_local(zero)
            });
            uint32_t err_bb = mir_add_block(ctx->mod, ctx->fn, "try_err");
            uint32_t ok_bb = mir_add_block(ctx->mod, ctx->fn, "try_ok");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = is_err,
                .target = err_bb, .else_target = ok_bb
            };
            ctx->cur_bb = err_bb;
            uint32_t eret = new_temp(ctx, ret_ty, line);
            if (vt->kind == MIR_TY_RESULT && vt->error && vt->error->kind != MIR_TY_VOID) {
                uint32_t ev = new_temp(ctx, vt->error, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_ENUM_PAYLOAD, .line = line, .dst_local = ev,
                    .variant_index = 0, .field_index = 0,
                    .has_src_path = 1, .src_path = mir_path_local(v)
                });
                if (mir_type_has_heap_drop(ctx->mod, vt)) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_INTRINSIC, .line = line, .dst_local = MIR_NO_LOCAL,
                        .callee_name = "__wky_forget",
                        .has_src_path = 1, .src_path = mir_path_local(v)
                    });
                }
                uint32_t err_payload = ev;
                if (need_from && from_enum) {
                    uint32_t wrapped = new_temp(ctx, ret_ty->error, line);
                    MirCallArg *fa = arena_alloc(ctx->arena, sizeof(*fa));
                    memset(fa, 0, sizeof(*fa));
                    fa->path = mir_path_local(ev);
                    fa->mode = MIR_MODE_TAKE;
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = wrapped,
                        .int_imm = from_enum->variants[from_vidx].tag,
                        .variant_index = from_vidx,
                        .args = fa, .arg_count = 1
                    });
                    err_payload = wrapped;
                }
                MirCallArg *ea = arena_alloc(ctx->arena, sizeof(*ea));
                memset(ea, 0, sizeof(*ea));
                ea->path = mir_path_local(err_payload);
                ea->mode = MIR_MODE_TAKE;
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = eret,
                    .int_imm = 0, .variant_index = 0, .args = ea, .arg_count = 1
                });
            } else {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = eret,
                    .int_imm = 0, .variant_index = 0
                });
            }
            emit_errdefers_lifo(ctx);
            emit_defers_down_to(ctx, 0);
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = (ret_ty->kind == MIR_TY_RESULT || ret_ty->kind == MIR_TY_FAULT)
                            ? MIR_TERM_FAULT_RET
                            : MIR_TERM_RET,
                .line = line,
                .has_ret_path = 1, .ret_path = mir_path_local(eret)
            };
            ctx->cur_bb = ok_bb;
            if (ok_ty->kind == MIR_TY_VOID) {
                if (mir_type_has_heap_drop(ctx->mod, vt)) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_INTRINSIC, .line = line, .dst_local = MIR_NO_LOCAL,
                        .callee_name = "__wky_forget",
                        .has_src_path = 1, .src_path = mir_path_local(v)
                    });
                }
                return MIR_NO_LOCAL;
            }
            uint32_t dst = new_temp(ctx, ok_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_PAYLOAD, .line = line, .dst_local = dst,
                .variant_index = 1, .field_index = 0,
                .has_src_path = 1, .src_path = mir_path_local(v)
            });
            if (mir_type_has_heap_drop(ctx->mod, vt)) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_INTRINSIC, .line = line, .dst_local = MIR_NO_LOCAL,
                    .callee_name = "__wky_forget",
                    .has_src_path = 1, .src_path = mir_path_local(v)
                });
            }
            return dst;
        }
        /* Option / Result constructors: Some/some(x), None/none(), Ok/ok(x), Err/err(e) */
        if (cname && !strcmp(cname, "some") &&
            n->data.call.args && !n->data.call.args->next) {
            MirType *inner_hint = (expected_ty && expected_ty->kind == MIR_TY_OPTION) ? expected_ty->inner : NULL;
            uint32_t v = MIR_NO_LOCAL;
            if (n->data.call.args->arg_mode == 2 && inner_hint &&
                inner_hint->kind == MIR_TY_VIEW_REF && inner_hint->access == MIR_ORIGIN_MUT) {
                MirPath mp;
                if (lower_path(ctx, n->data.call.args, &mp)) {
                    MirType *pt = mir_path_type(ctx, &mp);
                    v = new_temp(ctx, mir_type_view_ref(ctx->mod, MIR_ORIGIN_MUT, pt ? pt : inner_hint->inner), line);
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = v,
                        .has_src_path = 1, .src_path = mp, .address_of_storage = 1
                    });
                }
            }
            if (v == MIR_NO_LOCAL) v = lower_expr_as(ctx, n->data.call.args, inner_hint);
            MirType *vt = (v != MIR_NO_LOCAL && ctx->fn->locals[v].type) ? ctx->fn->locals[v].type : mir_type_prim(ctx->mod, MIR_TY_I64);
            MirType *ot = (expected_ty && expected_ty->kind == MIR_TY_OPTION) ? expected_ty : mir_type_option(ctx->mod, vt);
            uint32_t dst = new_temp(ctx, ot, line);
            MirCallArg *a = arena_alloc(ctx->arena, sizeof(*a));
            memset(a, 0, sizeof(*a));
            a->path = mir_path_local(v != MIR_NO_LOCAL ? v : 0); a->mode = MIR_MODE_COPY;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                .int_imm = 1, .variant_index = 1, .args = a, .arg_count = 1
            });
            return dst;
        }
        if (cname && !strcmp(cname, "none") && !n->data.call.args) {
            MirType *ot = (expected_ty && expected_ty->kind == MIR_TY_OPTION)
                              ? expected_ty : mir_type_option(ctx->mod, mir_type_prim(ctx->mod, MIR_TY_I64));
            uint32_t dst = new_temp(ctx, ot, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                .int_imm = 0, .variant_index = 0
            });
            return dst;
        }
        if (cname && !strcmp(cname, "ok") &&
            (n->data.call.args || (expected_ty && expected_ty->kind == MIR_TY_RESULT) ||
             (ctx->fn->ret_type && ctx->fn->ret_type->kind == MIR_TY_RESULT))) {
            MirType *rty = (expected_ty && expected_ty->kind == MIR_TY_RESULT) ? expected_ty
                           : (ctx->fn->ret_type && ctx->fn->ret_type->kind == MIR_TY_RESULT ? ctx->fn->ret_type : NULL);
            MirType *ok_hint = rty ? rty->inner : NULL;
            ASTNode *arg = n->data.call.args;
            int void_payload = ok_hint && ok_hint->kind == MIR_TY_VOID;
            if (void_payload ? arg != NULL : (!arg || arg->next)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                    void_payload ? "ok with a void success type takes no arguments" : "ok requires a payload");
                return MIR_NO_LOCAL;
            }
            uint32_t v = MIR_NO_LOCAL;
            if (arg && arg->arg_mode == 2 && ok_hint &&
                ok_hint->kind == MIR_TY_VIEW_REF && ok_hint->access == MIR_ORIGIN_MUT) {
                MirPath mp;
                if (lower_path(ctx, arg, &mp)) {
                    MirType *pt = mir_path_type(ctx, &mp);
                    v = new_temp(ctx, mir_type_view_ref(ctx->mod, MIR_ORIGIN_MUT, pt ? pt : ok_hint->inner), line);
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = v,
                        .has_src_path = 1, .src_path = mp, .address_of_storage = 1
                    });
                }
            }
            if (v == MIR_NO_LOCAL) v = lower_expr_as(ctx, arg, ok_hint);
            if (arg && v == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            if (!rty) {
                MirType *vt = (v != MIR_NO_LOCAL && ctx->fn->locals[v].type) ? ctx->fn->locals[v].type : mir_type_prim(ctx->mod, MIR_TY_I64);
                rty = mir_type_result(ctx->mod, vt, mir_type_prim(ctx->mod, MIR_TY_I32));
            }
            uint32_t dst = new_temp(ctx, rty, line);
            MirCallArg *a = NULL;
            if (arg) {
                a = arena_alloc(ctx->arena, sizeof(*a));
                *a = (MirCallArg){ .path = mir_path_local(v), .mode = MIR_MODE_COPY };
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                .int_imm = 1, .variant_index = 1, .args = a, .arg_count = arg ? 1 : 0
            });
            return dst;
        }
        if (cname && !strcmp(cname, "err")) {
            MirType *rty = (expected_ty && expected_ty->kind == MIR_TY_RESULT) ? expected_ty
                           : ((ty && ty->kind == MIR_TY_RESULT) ? ty
                              : (ctx->fn->ret_type && ctx->fn->ret_type->kind == MIR_TY_RESULT ? ctx->fn->ret_type : NULL));
            if (rty && rty->kind == MIR_TY_RESULT) {
                ASTNode *arg = n->data.call.args;
                int void_payload = rty->error && rty->error->kind == MIR_TY_VOID;
                if (void_payload ? arg != NULL : (!arg || arg->next)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                        void_payload ? "err with a void error type takes no arguments" : "err requires a payload");
                    return MIR_NO_LOCAL;
                }
                uint32_t v = lower_expr_as(ctx, arg, rty->error);
                if (arg && v == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                uint32_t dst = new_temp(ctx, rty, line);
                MirCallArg *a = NULL;
                uint32_t ac = 0;
                if (v != MIR_NO_LOCAL) {
                    a = arena_alloc(ctx->arena, sizeof(*a));
                    memset(a, 0, sizeof(*a));
                    a->path = mir_path_local(v); a->mode = MIR_MODE_COPY;
                    ac = 1;
                }
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                    .int_imm = 0, .variant_index = 0, .args = a, .arg_count = ac
                });
                return dst;
            }
            /* Phase 1-4 i32 / Fault<K> non-zero error status contract */
            MirType *ety = expected_ty ? expected_ty : ty;
            if (!n->data.call.args || n->data.call.args->next) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "err(code) requires exactly 1 non-zero error code argument");
                return new_temp(ctx, ety, line);
            }
            ASTNode *arg = n->data.call.args;
            if (arg->type == NODE_LITERAL) {
                if (arg->data.literal.i64_val == 0) {
                    mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                           "err(0) is forbidden: fault/error code must be non-zero");
                }
                uint32_t dst = new_temp(ctx, ety, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CONST_INT, .line = line, .dst_local = dst,
                    .int_imm = arg->data.literal.i64_val ? (int64_t)arg->data.literal.i64_val : 1
                });
                return dst;
            }
            uint32_t v = lower_expr_as(ctx, arg, ety);
            uint32_t dst = new_temp(ctx, ety, line);
            uint32_t z = new_temp(ctx, ety, line);
            uint32_t one = new_temp(ctx, ety, line);
            uint32_t is_z = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_INT, .line = line, .dst_local = z, .int_imm = 0
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_INT, .line = line, .dst_local = one, .int_imm = 1
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_EQ, .line = line, .dst_local = is_z,
                .has_src_path = 1, .src_path = mir_path_local(v != MIR_NO_LOCAL ? v : z),
                .has_src2_path = 1, .src2_path = mir_path_local(z)
            });
            uint32_t fix_bb = mir_add_block(ctx->mod, ctx->fn, "err_fix_zero");
            uint32_t keep_bb = mir_add_block(ctx->mod, ctx->fn, "err_keep");
            uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "err_merge");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = is_z,
                .target = fix_bb, .else_target = keep_bb
            };
            ctx->cur_bb = fix_bb;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = 1, .src_path = mir_path_local(one), .has_dst_overwrite = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
            ctx->cur_bb = keep_bb;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = 1, .src_path = mir_path_local(v != MIR_NO_LOCAL ? v : one), .has_dst_overwrite = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
            ctx->cur_bb = merge_bb;
            return dst;
        }
        if (cname && !strcmp(cname, "fault")) {
            uint32_t dst = new_temp(ctx, expected_ty ? expected_ty : ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_FAULT_CREATE, .line = line, .dst_local = dst,
                .callee_name = arena_strdup(ctx->arena, cname)
            });
            return dst;
        }
        if (cname && (!strcmp(cname, "own") || !strcmp(cname, "try_own") ||
                      !strcmp(cname, "heap") || !strcmp(cname, "try_heap") ||
                      !strcmp(cname, "shared") || !strcmp(cname, "atomic_shared"))) {
            MirType *at = (expected_ty &&
                           (expected_ty->kind == MIR_TY_OWNER || expected_ty->kind == MIR_TY_HEAP ||
                            expected_ty->kind == MIR_TY_SHARED || expected_ty->kind == MIR_TY_ATOMIC_SHARED))
                              ? expected_ty : ty;
            uint32_t dst = new_temp(ctx, at, line);
            MirInst alloc = { .op = MIR_OP_ALLOC, .line = line, .dst_local = dst,
                              .int_imm = 1, .callee_name = arena_strdup(ctx->arena, cname) };
            if (n->data.call.args && n->data.call.args->type == NODE_LITERAL) {
                alloc.int_imm = (int64_t)n->data.call.args->data.literal.i64_val;
            } else if (n->data.call.args) {
                uint32_t cnt_id = lower_expr(ctx, n->data.call.args);
                if (cnt_id != MIR_NO_LOCAL) {
                    alloc.int_imm = 0;
                    alloc.has_src_path = 1;
                    alloc.src_path = mir_path_local(cnt_id);
                }
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, alloc);
            return dst;
        }

        /* Enum variant constructor (`Enum_Variant(...)` or bare `Variant(...)`) */
        const MirEnum *en_ctor = NULL;
        uint32_t en_vidx = 0;
        if (cname && !resolved_builtin_fn &&
            find_enum_ctor(ctx->mod, cname, expected_ty ? expected_ty : ty, &en_ctor, &en_vidx)) {
            const MirEnumVariant *ev = &en_ctor->variants[en_vidx];
            uint32_t argc = 0;
            for (ASTNode *a = n->data.call.args; a; a = a->next) argc++;
            if (argc != ev->payload_count) {
                char msg[256];
                snprintf(msg, sizeof(msg), "enum variant '%s.%s' expects %u payload argument(s), got %u",
                         en_ctor->name, ev->name, ev->payload_count, argc);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            MirCallArg *args = argc ? arena_alloc(ctx->arena, sizeof(*args) * argc) : NULL;
            uint32_t ai = 0;
            for (ASTNode *a = n->data.call.args; a; a = a->next, ++ai) {
                memset(&args[ai], 0, sizeof(*args));
                uint32_t v = lower_expr_as(ctx, a, ev->payload_types[ai]);
                args[ai].path = mir_path_local(v != MIR_NO_LOCAL ? v : 0);
                args[ai].mode = a->arg_mode == 3 ? MIR_MODE_TAKE : MIR_MODE_COPY;
            }
            MirType *et = mir_type_prim(ctx->mod, MIR_TY_ENUM);
            et->name = en_ctor->name;
            uint32_t dst = new_temp(ctx, et, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = dst,
                .int_imm = ev->tag, .variant_index = en_vidx,
                .args = args, .arg_count = argc
            });
            return dst;
        }

        /* Built-in slice/array reductions: sum(xs), max(xs), min(xs), dot(a, b)
         * (only when not shadowed by a user function of matching arity!) */
        if (!resolved_builtin_fn && is_reduction(cname)) {
            uint32_t argc = 0;
            for (ASTNode *a = n->data.call.args; a; a = a->next) argc++;
            uint32_t want = !strcmp(cname, "dot") ? 2u : 1u;
            int has_user = 0;
            for (const OverloadEntry *e = ctx->bm->overloads; e; e = e->next)
                if (!strcmp(e->source_name, cname) && e->fn->param_count == argc) { has_user = 1; break; }
            if (!has_user && argc == want)
                return lower_reduction(ctx, cname, n->data.call.args, n->data.call.args->next, line);
        }

        /* Regular direct call or indirect callback call! */
        uint32_t argc = 0;
        int has_named = 0;
        for (ASTNode *a = n->data.call.args; a; a = a->next) {
            argc++;
            if (a->has_arg_label) has_named = 1;
        }

        /* Check if `cname` (or `callee` place) actually refers to a local callback or box_lambda! */
        uint32_t cb_local = MIR_NO_LOCAL;
        int is_box_lambda_call = 0;
        MirPath box_call_path = {0};
        const MirType *box_call_ty = NULL;
        if (cname && !resolved_builtin_fn && !import_module) {
            uint32_t lid = lookup_or_bind_global(ctx, cname, line);
            if (lid != MIR_NO_LOCAL && ctx->fn->locals[lid].type) {
                if (ctx->fn->locals[lid].type->kind == MIR_TY_CALLBACK) {
                    cb_local = lid;
                    cname = NULL;
                } else if (ctx->fn->locals[lid].type->kind == MIR_TY_BOX_LAMBDA) {
                    is_box_lambda_call = 1;
                    box_call_path = mir_path_local(lid);
                    box_call_ty = ctx->fn->locals[lid].type;
                    cname = NULL;
                }
            }
        } else if (!cname && !resolved_builtin_fn && callee) {
            MirPath probe;
            if (lower_path(ctx, callee, &probe)) {
                const MirType *pt = mir_path_type(ctx, &probe);
                if (pt && pt->kind == MIR_TY_BOX_LAMBDA) {
                    is_box_lambda_call = 1;
                    box_call_path = probe;
                    box_call_ty = pt;
                }
            }
        }

        /* Collect raw AST argument array */
        ASTNode **raw_args = argc ? arena_alloc(ctx->arena, sizeof(*raw_args) * argc) : NULL;
        {
            uint32_t ai = 0;
            for (ASTNode *a = n->data.call.args; a; a = a->next, ++ai) raw_args[ai] = a;
        }

        /* First pass: deduce argument types for overload selection (without double-evaluating!)
         * If named args or single function, resolve target first; for overloaded functions,
         * lower args first then pick the best overload! */
        const MirFunc *target_fn = resolved_builtin_fn;
        int overload_count = 0;
        if (cname && !target_fn) {
            for (const OverloadEntry *e = ctx->bm->overloads; e; e = e->next) {
                if (!strcmp(e->source_name, cname) &&
                    (!import_module || (e->decl->module_name && !strcmp(e->decl->module_name, import_module)))) {
                    overload_count++;
                    target_fn = e->fn;
                }
            }
            if (!target_fn) {
                const MirFunc *direct = mir_find_func(ctx->mod, cname);
                if (!import_module || (direct && direct->is_extern && direct->file &&
                                       !strcmp(direct->file, import_module)))
                    target_fn = direct;
            }
        }

        uint32_t *named_order = has_named ? arena_alloc(ctx->arena, argc * sizeof(*named_order)) : NULL;
        uint32_t *hint_order = NULL;
        if (target_fn && overload_count <= 1) {
            if (!call_arity_matches(target_fn, argc)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "incorrect number of arguments in call");
                return MIR_NO_LOCAL;
            }
            if (has_named) {
                if (!map_named_arguments(target_fn, raw_args, argc, named_order)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "invalid, missing, or duplicate named argument");
                    return MIR_NO_LOCAL;
                }
                hint_order = arena_alloc(ctx->arena, argc * sizeof(*hint_order));
                for (uint32_t pi = 0; pi < argc; ++pi) hint_order[named_order[pi]] = pi;
            }
        }

        MirCallArg *args = argc ? arena_alloc(ctx->arena, sizeof(*args) * argc) : NULL;
        MirType **arg_tys = argc ? arena_alloc(ctx->arena, sizeof(*arg_tys) * argc) : NULL;
        uint32_t *temp_loans = argc ? arena_alloc(ctx->arena, sizeof(*temp_loans) * argc) : NULL;
        uint32_t temp_loan_cnt = 0;
        unsigned char *early_loans = argc ? arena_alloc(ctx->arena, argc) : NULL;
        if (argc) memset(early_loans, 0, argc);

        for (uint32_t ai = 0; ai < argc; ++ai) {
            ASTNode *a = raw_args[ai];
            memset(&args[ai], 0, sizeof(*args));
            uint32_t pi = hint_order ? hint_order[ai] : ai;
            MirType *param_hint = (target_fn && overload_count <= 1 && pi < target_fn->param_count)
                                      ? target_fn->params[pi].type : NULL;
            if (!lower_path(ctx, a, &args[ai].path)) {
                uint32_t tmp = lower_expr_as(ctx, a, param_hint);
                if (tmp == MIR_NO_LOCAL) return MIR_NO_LOCAL;
                args[ai].path = mir_path_local(tmp);
            } else {
                /* Const global passed as value -> materialize constant temp */
                uint32_t rl = args[ai].path.root_local;
                if (args[ai].path.proj_count == 0 && rl < ctx->fn->local_count &&
                    ctx->fn->locals[rl].is_global && ctx->fn->locals[rl].is_const) {
                    const MirGlobal *g = mir_find_global(ctx->mod, ctx->fn->locals[rl].name);
                    if (g && g->init_kind != 0) {
                        uint32_t ct = lower_expr_as(ctx, a, param_hint);
                        if (ct != MIR_NO_LOCAL) args[ai].path = mir_path_local(ct);
                    }
                }
            }
            arg_tys[ai] = mir_path_type(ctx, &args[ai].path);
            /* Establish a resolved argument's loan before evaluating the next argument. */
            uint32_t loan = borrow_call_argument(ctx, overload_count <= 1 ? target_fn : NULL,
                                                  pi, args[ai].path, arg_tys[ai], line);
            if (loan != MIR_NO_LOCAL) {
                temp_loans[temp_loan_cnt++] = loan;
                early_loans[pi] = 1;
                args[ai].path = mir_path_local(loan);
                arg_tys[ai] = ctx->fn->locals[loan].type;
            }
        }

        if (cname && overload_count > 1) {
            target_fn = resolve_overload(ctx, cname, argc, arg_tys, has_named ? raw_args : NULL, import_module);
        }

        if (cname && !target_fn) {
            char msg[256];
            snprintf(msg, sizeof(msg), "undefined function '%s'", cname);
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
            return MIR_NO_LOCAL;
        }

        if (target_fn && !call_arity_matches(target_fn, argc)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "incorrect number of arguments in call");
            return MIR_NO_LOCAL;
        }
        if (target_fn && target_fn == resolved_builtin_fn && argc &&
            (target_fn->assurance.effect_mask & WKY_EFF_STDOUT) &&
            (is_int_type(target_fn->params[0].type) || is_float_type(target_fn->params[0].type))) {
            const MirType *arg = arg_tys[0];
            if (arg && !is_int_type(arg) && !is_float_type(arg) &&
                arg->kind != MIR_TY_BOOL && arg->kind != MIR_TY_ENUM) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "value has no built-in print format; print its fields or format it explicitly");
                return MIR_NO_LOCAL;
            }
        }
        for (const OverloadEntry *entry = ctx->bm->overloads; target_fn && entry; entry = entry->next) {
            if (entry->fn != target_fn || entry->decl->type != NODE_FUNC_DECL ||
                wky_member_visible(entry->decl, ctx->module_name)) continue;
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   strstr(entry->source_name, "__self_index") ? "private index method" : "private function or method");
            return MIR_NO_LOCAL;
        }
        if (target_fn && (target_fn->is_unsafe || (target_fn->assurance.has_unverified_ffi && !target_fn->assurance.is_trusted_extern)) &&
            !ctx->in_unsafe && !ctx->fn->is_unsafe) {
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                   "calling an unsafe function requires an unsafe block");
            return MIR_NO_LOCAL;
        }
        if (has_named && target_fn) {
            if (!map_named_arguments(target_fn, raw_args, argc, named_order)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "invalid, missing, or duplicate named argument");
                return MIR_NO_LOCAL;
            }
            ASTNode **ordered_ast = arena_alloc(ctx->arena, argc * sizeof(*ordered_ast));
            MirCallArg *ordered_args = arena_alloc(ctx->arena, argc * sizeof(*ordered_args));
            MirType **ordered_types = arena_alloc(ctx->arena, argc * sizeof(*ordered_types));
            for (uint32_t pi = 0; pi < argc; ++pi) {
                uint32_t ai = named_order[pi];
                ordered_ast[pi] = raw_args[ai];
                ordered_args[pi] = args[ai];
                ordered_types[pi] = arg_tys[ai];
            }
            raw_args = ordered_ast;
            args = ordered_args;
            arg_tys = ordered_types;
        }

        for (uint32_t ai = 0; target_fn && ai < target_fn->param_count && ai < argc; ++ai) {
            MirType *param_type = target_fn->params[ai].type;
            if (target_fn->params[ai].mode == MIR_MODE_COPY &&
                requires_checked_conversion(arg_tys[ai], param_type)) {
                uint32_t cast = checked_conversion(ctx, args[ai].path, param_type, line);
                args[ai].path = mir_path_local(cast);
                arg_tys[ai] = param_type;
            }
        }

        /* Apply implicit receiver borrowing (`self*`), array-to-slice decay, and modes! */
        for (uint32_t ai = 0; ai < argc; ++ai) {
            ASTNode *a = raw_args[ai];
            MirType *at = arg_tys[ai];
            if (early_loans[ai]) {
                args[ai].mode = at->kind == MIR_TY_VIEW_SLICE ? MIR_MODE_READ : MIR_MODE_COPY;
                continue;
            }
            if (a->arg_mode == 2) args[ai].mode = MIR_MODE_MUT;
            else if (a->arg_mode == 3) args[ai].mode = MIR_MODE_TAKE;
            else if (a->arg_mode == 4) args[ai].mode = MIR_MODE_OUT;
            else if (target_fn && ai < target_fn->param_count) {
                args[ai].mode = target_fn->params[ai].mode;
            } else if (a->data_type && a->data_type->borrowed) {
                args[ai].mode = MIR_MODE_MUT;
            } else if (a->data_type &&
                       (a->data_type->kind == TYPE_OWNER || a->data_type->kind == TYPE_HEAP)) {
                args[ai].mode = MIR_MODE_TAKE;
            } else if (a->data_type && (a->data_type->kind == TYPE_REF || a->data_type->kind == TYPE_SLICE)) {
                args[ai].mode = (a->data_type->origin_access == 2) ? MIR_MODE_MUT : MIR_MODE_READ;
            } else {
                args[ai].mode = MIR_MODE_COPY;
            }
            /* Reject passing a `const` binding as `mut` or `out`. */
            if ((args[ai].mode == MIR_MODE_MUT || args[ai].mode == MIR_MODE_OUT) &&
                args[ai].path.root_local < ctx->fn->local_count &&
                ctx->fn->locals[args[ai].path.root_local].is_const) {
                char msg[256];
                snprintf(msg, sizeof(msg), "cannot pass immutable `const` binding '%s' as `mut`/`out`",
                         ctx->fn->locals[args[ai].path.root_local].name);
                mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name, msg);
            }
            if (target_fn && ai < target_fn->param_count) {
                uint32_t rt = borrow_call_argument(ctx, target_fn, ai, args[ai].path, at, line);
                if (rt != MIR_NO_LOCAL) {
                    temp_loans[temp_loan_cnt++] = rt;
                    args[ai].path = mir_path_local(rt);
                    args[ai].mode = ctx->fn->locals[rt].type->kind == MIR_TY_VIEW_SLICE ? MIR_MODE_READ : MIR_MODE_COPY;
                }
            }
        }

        MirType *call_ret_ty = ty;
        if (target_fn) {
            call_ret_ty = target_fn->ret_type;
        } else if (is_box_lambda_call && box_call_ty) {
            call_ret_ty = box_call_ty->cb_ret ? box_call_ty->cb_ret : mir_type_prim(ctx->mod, MIR_TY_VOID);
        } else if (cb_local != MIR_NO_LOCAL && ctx->fn->locals[cb_local].type &&
                   ctx->fn->locals[cb_local].type->kind == MIR_TY_CALLBACK &&
                   ctx->fn->locals[cb_local].type->cb_ret) {
            call_ret_ty = ctx->fn->locals[cb_local].type->cb_ret;
        } else if (callee && callee->data_type && callee->data_type->kind == TYPE_CALLBACK) {
            call_ret_ty = lower_type(ctx, callee->data_type->inner, line);
        }

        uint32_t dst = (!call_ret_ty || call_ret_ty->kind == MIR_TY_VOID)
                           ? MIR_NO_LOCAL : new_temp(ctx, call_ret_ty, line);
        uint32_t call_col = n->column > 0 ? (uint32_t)n->column : 0u;
        if (call_col == 0 && argc > 0 && raw_args[0]) {
            ASTNode *a0 = raw_args[0];
            if (a0->type == NODE_INDEX && a0->data.index.object && a0->data.index.object->column > 0)
                call_col = (uint32_t)a0->data.index.object->column;
            else if (a0->column > 0)
                call_col = (uint32_t)a0->column;
        }
        if (call_col == 0) call_col = ctx->mod->cur_build_col;
        MirInst call = {
            .op = target_fn ? MIR_OP_CALL
                            : (is_box_lambda_call ? MIR_OP_BOX_LAMBDA_CALL : MIR_OP_CALL_INDIRECT),
            .line = line, .col = call_col, .dst_local = dst,
            .callee_name = target_fn ? target_fn->name : NULL,
            .args = args, .arg_count = argc
        };
        if (is_box_lambda_call && box_call_ty) {
            if (has_named) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "box_lambda calls require positional arguments");
                return MIR_NO_LOCAL;
            }
            if (argc != box_call_ty->cb_param_count) {
                char msg[192];
                snprintf(msg, sizeof(msg), "box_lambda requires %u arguments", box_call_ty->cb_param_count);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            for (uint32_t ai = 0; ai < argc; ++ai) {
                args[ai].mode = box_call_ty->cb_params[ai].mode;
                MirType *pt = box_call_ty->cb_params[ai].type;
                if (pt && requires_checked_conversion(arg_tys[ai], pt)) {
                    uint32_t cast = checked_conversion(ctx, args[ai].path, pt, line);
                    args[ai].path = mir_path_local(cast);
                    arg_tys[ai] = pt;
                }
            }
            call.has_src_path = 1;
            call.src_path = box_call_path;
            call.int_imm = box_call_ty->lambda_kind;
        } else if (!target_fn) {
            if (callee && callee->type == NODE_MEMBER_ACCESS && callee->data.member_access.object) {
                MirType *rt = deduce_ast_type(ctx, callee->data.member_access.object, line);
                const char *mname = callee->data.member_access.member ? callee->data.member_access.member : "?";
                if (rt && rt->kind == MIR_TY_VOID) {
                    char msg[160];
                    snprintf(msg, sizeof(msg), "cannot call method '%s' on void value", mname);
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                    return MIR_NO_LOCAL;
                }
                int is_cb_field = 0;
                const MirType *st_ty = rt;
                while (st_ty && (st_ty->kind == MIR_TY_VIEW_REF || st_ty->kind == MIR_TY_OWNER ||
                                 st_ty->kind == MIR_TY_HEAP || st_ty->kind == MIR_TY_SHARED ||
                                 st_ty->kind == MIR_TY_ATOMIC_SHARED))
                    st_ty = st_ty->inner;
                if (st_ty && st_ty->kind == MIR_TY_STRUCT && st_ty->name) {
                    const MirStruct *ms = mir_find_struct(ctx->mod, st_ty->name);
                    if (ms) {
                        for (uint32_t fi = 0; fi < ms->field_count; ++fi) {
                            if (ms->fields[fi].name && !strcmp(ms->fields[fi].name, mname) &&
                                ms->fields[fi].type && ms->fields[fi].type->kind == MIR_TY_CALLBACK) {
                                is_cb_field = 1;
                                break;
                            }
                        }
                    }
                }
                if (!is_cb_field && !ctx->in_unsafe && rt) {
                    char msg[192];
                    snprintf(msg, sizeof(msg), "type '%s' has no method '%s'",
                             (rt->name && rt->name[0]) ? rt->name : mir_type_kind_name(rt->kind),
                             mname);
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                    return MIR_NO_LOCAL;
                }
                if (!is_cb_field && !rt) {
                    char msg[192];
                    snprintf(msg, sizeof(msg), "undefined method or callable '%s'", mname);
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                    return MIR_NO_LOCAL;
                }
            }
            if (!ctx->in_unsafe && !ctx->fn->is_unsafe) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "calling a native callback requires an unsafe block");
                return MIR_NO_LOCAL;
            }
            if (has_named) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "a callback requires positional arguments");
                return MIR_NO_LOCAL;
            }
            uint32_t cl = (cb_local != MIR_NO_LOCAL) ? cb_local : lower_expr(ctx, callee);
            if (cl != MIR_NO_LOCAL) {
                MirType *clt = ctx->fn->locals[cl].type;
                if (clt && clt->kind == MIR_TY_CALLBACK) {
                    if (argc != clt->cb_param_count) {
                        char msg[192];
                        snprintf(msg, sizeof(msg), "a callback requires %u arguments", clt->cb_param_count);
                        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                        return MIR_NO_LOCAL;
                    }
                    if (!validate_callback_type(ctx->mod, clt)) {
                        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                               "callback signatures require C scalars, C pointers, callbacks or complete @c_layout records");
                        return MIR_NO_LOCAL;
                    }
                    /* Reject stack-local address escaping through an indirect callback call. */
                    int cb_tramp = 0;
                    if (clt->cb_ret && (clt->cb_ret->kind == MIR_TY_STRUCT || clt->cb_ret->kind == MIR_TY_BOOL ||
                                        clt->cb_ret->kind == MIR_TY_I8 || clt->cb_ret->kind == MIR_TY_U8 ||
                                        clt->cb_ret->kind == MIR_TY_I16 || clt->cb_ret->kind == MIR_TY_U16))
                        cb_tramp = 1;
                    for (uint32_t pi = 0; pi < clt->cb_param_count && !cb_tramp; ++pi) {
                        MirType *pt = clt->cb_params[pi].type;
                        if (pt && (pt->kind == MIR_TY_STRUCT || pt->kind == MIR_TY_BOOL ||
                                   pt->kind == MIR_TY_I8 || pt->kind == MIR_TY_U8 ||
                                   pt->kind == MIR_TY_I16 || pt->kind == MIR_TY_U16))
                            cb_tramp = 1;
                    }
                    for (uint32_t ai = 0; ai < argc; ++ai) {
                        ASTNode *e = raw_args[ai];
                        while (e && e->type == NODE_CAST) e = e->data.cast.val;
                        if (e && e->type == NODE_AMP && e->data.deref.expr) {
                            MirPath ap;
                            if (lower_path(ctx, e->data.deref.expr, &ap) &&
                                ap.root_local < ctx->fn->local_count &&
                                !ctx->fn->locals[ap.root_local].is_global) {
                                mir_record_build_error(ctx->mod, MIR_ERR_ORIGIN_ESCAPE, line, ctx->fn->name,
                                                       cb_tramp ? "local address may escape through __wky_c_cb_tramp_"
                                                                : "local address may escape through <indirect call>");
                                return MIR_NO_LOCAL;
                            }
                        }
                    }
                }
                call.has_src_path = 1;
                call.src_path = mir_path_local(cl);
            }
        } else {
            for (uint32_t ai = 0; ai < argc && ai < target_fn->param_count; ++ai) {
                MirType *pt = target_fn->params[ai].type;
                MirType *at = arg_tys[ai];
                if (pt && pt->kind == MIR_TY_CALLBACK && at &&
                    (at->kind != MIR_TY_CALLBACK || !mir_callback_sig_equal(pt, at))) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "callback values require matching signatures");
                    return MIR_NO_LOCAL;
                }
            }
        }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, call);
        for (uint32_t li = 0; li < temp_loan_cnt; ++li) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_END_LOAN, .line = line, .dst_local = temp_loans[li]
            });
        }
        return dst;
    }
    case NODE_LAMBDA: {
        MirStruct *ls = mir_find_struct(ctx->mod, n->data.lambda.struct_name);
        if (!ls) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "internal error: missing closure struct for lambda");
            return MIR_NO_LOCAL;
        }
        /* Fast path: non-capturing lambda directly converted to callback<...>. */
        if (expected_ty && expected_ty->kind == MIR_TY_CALLBACK) {
            if (n->data.lambda.capture_count != 0 || n->data.lambda.is_mutable || n->data.lambda.is_once) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "capturing, mutable, or once lambda cannot convert to callback<...>");
                return MIR_NO_LOCAL;
            }
            const MirFunc *cfn = mir_find_func(ctx->mod, n->data.lambda.call_fn_name);
            if (!cfn || cfn->param_count != expected_ty->cb_param_count ||
                !mir_types_equal(cfn->ret_type, expected_ty->cb_ret)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "lambda signature does not match callback<...>");
                return MIR_NO_LOCAL;
            }
            for (uint32_t pi = 0; pi < cfn->param_count; ++pi) {
                if (!mir_types_equal(cfn->params[pi].type, expected_ty->cb_params[pi].type)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "lambda parameter type does not match callback<...>");
                    return MIR_NO_LOCAL;
                }
            }
            uint32_t dst = new_temp(ctx, expected_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_FUNC_ADDR, .line = line, .dst_local = dst,
                .callee_name = cfn->name
            });
            return dst;
        }
        MirType *ltype = mir_type_struct(ctx->mod, ls->name, ls->is_view);
        uint32_t dst = new_temp(ctx, ltype, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_NULL, .line = line, .dst_local = dst, .is_static_origin = 1
        });
        uint32_t fi = 0;
        for (LambdaCapture *c = n->data.lambda.captures; c && fi < ls->field_count; c = c->next, ++fi) {
            MirType *fty = ls->fields[fi].type;
            uint32_t fv = MIR_NO_LOCAL;
            if (c->kind == LAMBDA_CAP_REF || c->kind == LAMBDA_CAP_MUT) {
                MirPath cp;
                if (!lower_path(ctx, c->init_expr, &cp)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "borrowed lambda capture must name a valid place");
                    return MIR_NO_LOCAL;
                }
                if (c->kind == LAMBDA_CAP_MUT && cp.root_local < ctx->fn->local_count &&
                    ctx->fn->locals[cp.root_local].is_const) {
                    mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name,
                                           "cannot mutably capture immutable binding");
                    return MIR_NO_LOCAL;
                }
                fv = new_temp(ctx, fty, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = (c->kind == LAMBDA_CAP_MUT) ? MIR_OP_LOAN_MUT : MIR_OP_LOAN_READ,
                    .line = line, .dst_local = fv, .has_src_path = 1, .src_path = cp
                });
            } else if (c->kind == LAMBDA_CAP_TAKE) {
                MirPath cp;
                if (!lower_path(ctx, c->init_expr, &cp)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "take capture must name a valid place");
                    return MIR_NO_LOCAL;
                }
                fv = new_temp(ctx, fty, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = mir_type_is_copy(ctx->mod, fty) ? MIR_OP_COPY : MIR_OP_MOVE,
                    .line = line, .dst_local = fv, .has_src_path = 1, .src_path = cp
                });
            } else if (c->kind == LAMBDA_CAP_COPY) {
                MirPath cp;
                if (!lower_path(ctx, c->init_expr, &cp)) {
                    fv = lower_expr_as(ctx, c->init_expr, fty);
                } else {
                    if (!mir_type_is_copy(ctx->mod, fty)) {
                        mir_record_build_error(ctx->mod, MIR_ERR_OWNERSHIP, line, ctx->fn->name,
                                               "cannot copy non-Copy capture into lambda; use '[take x]', '[&x]', or '[mut x]'");
                        return MIR_NO_LOCAL;
                    }
                    fv = new_temp(ctx, fty, line);
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_COPY, .line = line, .dst_local = fv,
                        .has_src_path = 1, .src_path = cp
                    });
                }
            } else {
                /* LAMBDA_CAP_INIT: `[n = expr]` */
                if (c->init_expr && c->init_expr->arg_mode == 3) {
                    MirPath cp;
                    if (lower_path(ctx, c->init_expr, &cp)) {
                        fv = new_temp(ctx, fty, line);
                        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                            .op = mir_type_is_copy(ctx->mod, fty) ? MIR_OP_COPY : MIR_OP_MOVE,
                            .line = line, .dst_local = fv, .has_src_path = 1, .src_path = cp
                        });
                    } else {
                        fv = lower_expr_as(ctx, c->init_expr, fty);
                    }
                } else {
                    fv = lower_expr_as(ctx, c->init_expr, fty);
                }
            }
            if (fv == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_REINIT, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_field(ctx->arena, mir_path_local(dst), fi),
                .has_src_path = 1, .src_path = mir_path_local(fv)
            });
        }
        return dst;
    }
    case NODE_ASM: {
        ctx->fn->assurance.has_inline_asm = 1;
        ctx->fn->assurance.has_unsafe = 1;
        uint32_t dst = new_temp(ctx, ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_NOP, .line = line, .dst_local = dst
        });
        return dst;
    }
    case NODE_SIMD_SHUFFLE: {
        uint32_t simd_sh = MIR_NO_LOCAL;
        (void)simd_try_lower_shuffle(ctx, n, line, &simd_sh);
        return simd_sh;
    }
    case NODE_IF: {
        uint32_t cond_raw = lower_expr(ctx, n->data.if_stmt.cond);
        uint32_t cond = ensure_bool(ctx, cond_raw, line);
        MirType *res_ty = expected_ty ? expected_ty
                          : (n->data_type ? lower_type(ctx, n->data_type, line) : mir_type_prim(ctx->mod, MIR_TY_I64));
        if (!n->data.if_stmt.else_block || res_ty->kind == MIR_TY_VOID) {
            lower_stmt(ctx, n);
            return MIR_NO_LOCAL;
        }
        uint32_t res_dst = new_temp(ctx, res_ty, line);
        int neg = 0;
        MirFact *then_fact = extract_cond_fact(ctx, n->data.if_stmt.cond, &neg);
        uint32_t then_bb = mir_add_block(ctx->mod, ctx->fn, "ifexpr_then");
        uint32_t else_bb = mir_add_block(ctx->mod, ctx->fn, "ifexpr_else");
        uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "ifexpr_merge");
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line,
            .cond_local = cond, .target = then_bb, .else_target = else_bb,
            .then_fact = then_fact
        };
        ctx->cur_bb = then_bb;
        uint32_t tv = lower_expr_as(ctx, n->data.if_stmt.then_block, res_ty);
        if (tv != MIR_NO_LOCAL && ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            if (!expected_ty && !n->data_type && tv < ctx->fn->local_count && ctx->fn->locals[tv].type) {
                res_ty = ctx->fn->locals[tv].type;
                ctx->fn->locals[res_dst].type = res_ty;
            }
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(res_dst),
                .has_src_path = 1, .src_path = mir_path_local(tv), .has_dst_overwrite = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        } else if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        }
        ctx->cur_bb = else_bb;
        uint32_t ev = lower_expr_as(ctx, n->data.if_stmt.else_block, res_ty);
        if (ev != MIR_NO_LOCAL && ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(res_dst),
                .has_src_path = 1, .src_path = mir_path_local(ev), .has_dst_overwrite = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        } else if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        }
        ctx->cur_bb = merge_bb;
        return res_dst;
    }
    case NODE_MATCH:
        return lower_match_common(ctx, n, expected_ty, 1);
    case NODE_BLOCK: {
        ASTNode *last_s = n->data.block.stmts;
        while (last_s && last_s->next) last_s = last_s->next;
        int last_is_val = (last_s && (last_s->type == NODE_MATCH ||
                                      (last_s->type == NODE_IF && last_s->data.if_stmt.else_block)));
        int want_val = (n->data.block.tail_expr != NULL) ||
                       (expected_ty && expected_ty->kind != MIR_TY_VOID && last_is_val);
        if (!want_val) {
            lower_stmt(ctx, n);
            return MIR_NO_LOCAL;
        }
        LocalBind *saved = ctx->binds;
        ErrDeferEntry *saved_ed = ctx->errdefers;
        DeferEntry *saved_d = ctx->defers;
        HookGuardEntry *saved_hg = ctx->hook_guards;
        uint32_t depth = ++ctx->scope_depth;
        uint32_t res_id = MIR_NO_LOCAL;
        for (ASTNode *s = n->data.block.stmts; s; s = s->next) {
            int is_last_val = (!s->next && !n->data.block.tail_expr &&
                               expected_ty && expected_ty->kind != MIR_TY_VOID &&
                               (s->type == NODE_MATCH || (s->type == NODE_IF && s->data.if_stmt.else_block)));
            if (is_last_val) {
                res_id = lower_expr_as(ctx, s, expected_ty);
                break;
            }
            lower_stmt(ctx, s);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind != MIR_TERM_NONE) break;
        }
        if (n->data.block.tail_expr && ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            res_id = lower_expr_as(ctx, n->data.block.tail_expr, expected_ty);
        }
        uint32_t out_id = MIR_NO_LOCAL;
        if (res_id != MIR_NO_LOCAL && ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            MirType *rt = ctx->fn->locals[res_id].type;
            out_id = new_temp(ctx, rt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = mir_type_is_copy(ctx->mod, rt) ? MIR_OP_COPY : MIR_OP_MOVE,
                .line = line, .dst_local = out_id,
                .has_src_path = 1, .src_path = mir_path_local(res_id)
            });
        }
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            emit_defers_down_to(ctx, depth);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                emit_scope_drops_down_to(ctx, depth, line);
        }
        ctx->scope_depth--;
        ctx->binds = saved;
        ctx->errdefers = saved_ed;
        ctx->defers = saved_d;
        ctx->hook_guards = saved_hg;
        return out_id;
    }
    case NODE_SEND:
    case NODE_RECV:
    case NODE_BREW:
    case NODE_SIP:
    case NODE_DRIP:
    case NODE_SELECT:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "legacy coroutine/channel syntax (`drip`/`brew`/`sip`/`select`/`<-`) has been removed; use `thread_send` and structured OS-thread concurrency");
        return MIR_NO_LOCAL;
    case NODE_STABLE:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "legacy `stable` guard has been removed; use static `unique struct` / `view` / `with (mut ...)`");
        return MIR_NO_LOCAL;
    case NODE_FILTER:
    case NODE_PRESS:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "legacy `filter`/`press` error syntax has been removed; use `result<T, E>` with `match` and `errdefer`");
        return MIR_NO_LOCAL;
    default: {
        /* Hard Rule #1: NEVER silently lower unknown AST nodes to MIR_OP_NOP! */
        char msg[192];
        snprintf(msg, sizeof(msg), "unsupported AST expression node (%d) in wky_mir lowering", (int)n->type);
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
        return MIR_NO_LOCAL;
    }
    }
}

