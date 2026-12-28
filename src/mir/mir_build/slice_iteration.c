#include "mir_build_internal.h"

static void jump(BuildCtx *ctx, uint32_t target, uint32_t line) {
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){.kind = MIR_TERM_BR, .line = line, .target = target};
}

static void branch(BuildCtx *ctx, uint32_t cond, uint32_t yes, uint32_t no, uint32_t line) {
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
        .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond, .target = yes, .else_target = no
    };
}

static uint32_t number(BuildCtx *ctx, MirType *type, int64_t value, uint32_t line) {
    uint32_t local = new_temp(ctx, type, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_INT, .line = line, .dst_local = local, .int_imm = value
    });
    return local;
}

static uint32_t binary(BuildCtx *ctx, MirOpcode op, MirSubOp sub, uint32_t lhs,
                        uint32_t rhs, uint32_t line) {
    MirType *type = op == MIR_OP_CMP ? mir_type_prim(ctx->mod, MIR_TY_BOOL) : ctx->fn->locals[lhs].type;
    uint32_t dst = new_temp(ctx, type, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = op, .sub_op = sub, .line = line, .dst_local = dst,
        .has_src_path = 1, .src_path = mir_path_local(lhs),
        .has_src2_path = 1, .src2_path = mir_path_local(rhs)
    });
    return dst;
}

static uint32_t bits(BuildCtx *ctx, MirType *type, uint32_t local, uint32_t line) {
    uint32_t cast = new_temp(ctx, type, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CAST, .line = line, .dst_local = cast, .cast_type = type,
        .int_imm = MIR_CAST_LOSSY, .has_src_path = 1, .src_path = mir_path_local(local)
    });
    return cast;
}

static void write_local(BuildCtx *ctx, uint32_t dst, uint32_t value, uint32_t line) {
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
        .has_dst_path = 1, .dst_path = mir_path_local(dst), .has_dst_overwrite = 1,
        .has_src_path = 1, .src_path = mir_path_local(value)
    });
}

static uint32_t choose(BuildCtx *ctx, uint32_t cond, uint32_t lhs, uint32_t rhs, uint32_t line) {
    uint32_t dst = new_temp(ctx, ctx->fn->locals[lhs].type, line);
    uint32_t yes = mir_add_block(ctx->mod, ctx->fn, "range_select_yes");
    uint32_t no = mir_add_block(ctx->mod, ctx->fn, "range_select_no");
    uint32_t join = mir_add_block(ctx->mod, ctx->fn, "range_select_merge");
    branch(ctx, cond, yes, no, line);
    ctx->cur_bb = yes;
    write_local(ctx, dst, lhs, line);
    jump(ctx, join, line);
    ctx->cur_bb = no;
    write_local(ctx, dst, rhs, line);
    jump(ctx, join, line);
    ctx->cur_bb = join;
    return dst;
}

static void guard(BuildCtx *ctx, uint32_t cond, const char *message, uint32_t line) {
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_RANGE_GUARD, .line = line, .dst_local = MIR_NO_LOCAL,
        .has_src_path = 1, .src_path = mir_path_local(cond), .str_imm = message, .str_len = strlen(message)
    });
}

static uint32_t sequence_view(BuildCtx *ctx, ASTNode *expression, int contiguous, uint32_t line) {
    MirPath path;
    if (!lower_path(ctx, expression, &path)) {
        uint32_t value = lower_expr(ctx, expression);
        if (value == MIR_NO_LOCAL) return value;
        path = mir_path_local(value);
    }
    const MirType *source = mir_path_type(ctx, &path);
    if (source && source->kind == MIR_TY_VIEW_REF) source = source->inner;
    if (!source || (source->kind != MIR_TY_ARRAY && source->kind != MIR_TY_VIEW_SLICE &&
        source->kind != MIR_TY_VEC && (contiguous || source->kind != MIR_TY_STRIDE))) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "iteration adapter needs compatible sequence storage");
        return MIR_NO_LOCAL;
    }
    if (source->kind == MIR_TY_STRIDE) {
        if (!path.proj_count) return path.root_local;
        return lower_expr(ctx, expression);
    }
    uint32_t view = new_temp(ctx, mir_type_view_slice(ctx->mod, MIR_ORIGIN_READ, source->inner), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SLICE_SUB, .line = line, .dst_local = view, .has_src_path = 1, .src_path = path
    });
    return view;
}

static uint32_t sequence_length(BuildCtx *ctx, uint32_t view, uint32_t line) {
    uint32_t length = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SLICE_LEN, .line = line, .dst_local = length,
        .has_src_path = 1, .src_path = mir_path_local(view)
    });
    return length;
}

static uint32_t trip_count(BuildCtx *ctx, uint32_t span, uint32_t step, int inclusive, uint32_t line) {
    MirType *type = ctx->fn->locals[span].type;
    uint32_t one = number(ctx, type, 1, line);
    uint32_t quotient = binary(ctx, MIR_OP_CHECKED_BINOP, MIR_BIN_DIV, span, step, line);
    uint32_t extra = one;
    if (!inclusive) {
        uint32_t zero = number(ctx, type, 0, line);
        uint32_t remainder = binary(ctx, MIR_OP_CHECKED_BINOP, MIR_BIN_MOD, span, step, line);
        uint32_t nonzero = binary(ctx, MIR_OP_CMP, MIR_CMP_NE, remainder, zero, line);
        extra = choose(ctx, nonzero, one, zero, line);
    }
    return binary(ctx, MIR_OP_CHECKED_BINOP, MIR_BIN_ADD, quotient, extra, line);
}

static uint32_t stepped_range(BuildCtx *ctx, ASTNode *range, uint32_t *start, uint32_t *step, uint32_t line) {
    MirType *i64 = mir_type_prim(ctx->mod, MIR_TY_I64), *u64 = mir_type_prim(ctx->mod, MIR_TY_U64);
    uint32_t zero = number(ctx, i64, 0, line);
    ASTNode *stride = range->data.range.step;
    if (!range->data.range.right || (stride && stride->type == NODE_LITERAL && !stride->data.literal.i64_val)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "stepped integer range needs an upper bound and a nonzero step");
        return MIR_NO_LOCAL;
    }
    uint32_t lo = range->data.range.left ? lower_slice_endpoint(ctx, range->data.range.left, line) : zero;
    uint32_t hi = lower_slice_endpoint(ctx, range->data.range.right, line);
    *step = stride ? lower_slice_endpoint(ctx, stride, line) : number(ctx, i64, 1, line);
    if (lo == MIR_NO_LOCAL || hi == MIR_NO_LOCAL || *step == MIR_NO_LOCAL) return MIR_NO_LOCAL;
    if (range->data.range.has_length)
        hi = binary(ctx, MIR_OP_CHECKED_BINOP, MIR_BIN_ADD, lo, hi, line);
    guard(ctx, binary(ctx, MIR_OP_CMP, MIR_CMP_LE, lo, hi, line), "Whisky: trap: reversed integer range\n", line);
    guard(ctx, binary(ctx, MIR_OP_CMP, MIR_CMP_NE, *step, zero, line), "Whisky: trap: range step cannot be zero\n", line);
    int inclusive = range->data.range.is_inclusive;
    uint32_t one = number(ctx, i64, 1, line);
    uint32_t last = inclusive ? hi : binary(ctx, MIR_OP_WRAP_BINOP, MIR_BIN_SUB, hi, one, line);
    uint32_t negative = binary(ctx, MIR_OP_CMP, MIR_CMP_LT, *step, zero, line);
    *start = choose(ctx, negative, last, lo, line);
    uint32_t reversed = binary(ctx, MIR_OP_WRAP_BINOP, MIR_BIN_SUB, zero, *step, line);
    uint32_t magnitude = choose(ctx, negative, reversed, *step, line);
    uint32_t low_bits = bits(ctx, u64, lo, line), high_bits = bits(ctx, u64, hi, line);
    uint32_t span = binary(ctx, MIR_OP_WRAP_BINOP, MIR_BIN_SUB, high_bits, low_bits, line);
    return trip_count(ctx, span, bits(ctx, u64, magnitude, line), inclusive, line);
}

static void bind_value(BuildCtx *ctx, const char *name, MirType *type, MirPath source,
                        MirOpcode op, uint32_t line) {
    uint32_t local = mir_add_local(ctx->mod, ctx->fn, name, type, 0, MIR_MODE_COPY, (int)line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = op, .line = line, .dst_local = local, .has_src_path = 1, .src_path = source
    });
    bind_local(ctx, name, local);
}

static void bind_element(BuildCtx *ctx, const char *name, uint32_t view, uint32_t index, uint32_t line) {
    MirType *elem = ctx->fn->locals[view].type->inner;
    bind_value(ctx, name, elem, mir_path_index(ctx->arena, mir_path_local(view), mir_sym_local(index)),
               mir_type_is_view(ctx->mod, elem) ? MIR_OP_SUBVIEW : MIR_OP_LOAD, line);
}

static void bind_window(BuildCtx *ctx, ASTNode *loop, uint32_t view, uint32_t index,
                        uint32_t width, int chunks, uint32_t line) {
    uint32_t offset = chunks ? binary(ctx, MIR_OP_CHECKED_BINOP, MIR_BIN_MUL, index, width, line) : index;
    MirType *type = ctx->fn->locals[view].type;
    const char *name = loop->data.batch.iterator_var;
    uint32_t local = mir_add_local(ctx->mod, ctx->fn, name, type, 0, MIR_MODE_COPY, (int)line);
    MirCallArg *count = arena_alloc(ctx->arena, sizeof(*count));
    *count = (MirCallArg){.mode = MIR_MODE_COPY, .path = mir_path_local(width)};
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SLICE_SUB, .line = line, .dst_local = local,
        .has_src_path = 1, .src_path = mir_path_local(view),
        .has_src2_path = 1, .src2_path = mir_path_local(offset), .args = count, .arg_count = 1,
        .int_imm = MIR_SLICE_START | MIR_SLICE_END | MIR_SLICE_COUNT | (chunks ? MIR_SLICE_CLAMP : 0) |
            (loop->data.batch.iter_type->is_text ? MIR_SLICE_UTF8 : 0)
    });
    bind_local(ctx, name, local);
}

void lower_slice_iteration(BuildCtx *ctx, ASTNode *loop, uint32_t line) {
    int kind = loop->data.batch.sequence_kind;
    int windows = kind == WKY_ITER_WINDOWS, chunks = kind == WKY_ITER_CHUNKS;
    int numeric = kind == WKY_ITER_STEPPED_RANGE;
    MirType *i64 = mir_type_prim(ctx->mod, MIR_TY_I64);
    uint32_t start = MIR_NO_LOCAL, width = MIR_NO_LOCAL, left = MIR_NO_LOCAL, right = MIR_NO_LOCAL;
    uint32_t limit;
    if (numeric) {
        limit = stepped_range(ctx, loop->data.batch.collection, &start, &width, line);
    } else {
        left = sequence_view(ctx, loop->data.batch.collection, windows || chunks, line);
        if (left == MIR_NO_LOCAL) return;
        limit = sequence_length(ctx, left, line);
        if (kind == WKY_ITER_ZIP || kind == WKY_ITER_ZIP_SHORTEST) {
            right = sequence_view(ctx, loop->data.batch.second_collection, 0, line);
            if (right == MIR_NO_LOCAL) return;
            uint32_t other = sequence_length(ctx, right, line);
            if (kind == WKY_ITER_ZIP)
                guard(ctx, binary(ctx, MIR_OP_CMP, MIR_CMP_EQ, limit, other, line),
                      "Whisky: trap: zip requires equal lengths\n", line);
            else
                limit = choose(ctx, binary(ctx, MIR_OP_CMP, MIR_CMP_LT, limit, other, line), limit, other, line);
        } else if (windows || chunks) {
            ASTNode *arg = loop->data.batch.parameter;
            if (arg->type == NODE_LITERAL && arg->data.literal.i64_val <= 0) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "chunks and windows need a positive size");
                return;
            }
            width = lower_slice_endpoint(ctx, arg, line);
            if (width == MIR_NO_LOCAL) return;
            uint32_t zero = number(ctx, i64, 0, line);
            guard(ctx, binary(ctx, MIR_OP_CMP, MIR_CMP_GT, width, zero, line),
                  "Whisky: trap: chunks and windows need a positive size\n", line);
            if (windows) {
                limit = binary(ctx, MIR_OP_CHECKED_BINOP, MIR_BIN_SUB, limit, width, line);
                limit = binary(ctx, MIR_OP_CHECKED_BINOP, MIR_BIN_ADD, limit, number(ctx, i64, 1, line), line);
            } else {
                limit = trip_count(ctx, limit, width, 0, line);
            }
        }
    }
    if (limit == MIR_NO_LOCAL) return;
    MirType *counter = ctx->fn->locals[limit].type;
    uint32_t index = number(ctx, counter, 0, line);
    uint32_t header = mir_add_block(ctx->mod, ctx->fn, "sequence_header");
    uint32_t body = mir_add_block(ctx->mod, ctx->fn, "sequence_body");
    uint32_t advance = mir_add_block(ctx->mod, ctx->fn, "sequence_advance");
    uint32_t end = mir_add_block(ctx->mod, ctx->fn, "sequence_exit");
    jump(ctx, header, line);
    ctx->cur_bb = header;
    branch(ctx, binary(ctx, MIR_OP_CMP, MIR_CMP_LT, index, limit, line), body, end, line);

    int old_loop = ctx->has_loop;
    uint32_t old_break = ctx->break_bb, old_continue = ctx->continue_bb, old_depth = ctx->loop_scope_depth;
    LocalBind *saved = ctx->binds;
    DeferEntry *saved_defers = ctx->defers;
    ctx->has_loop = 1;
    ctx->break_bb = end;
    ctx->continue_bb = advance;
    uint32_t depth = ++ctx->scope_depth;
    ctx->loop_scope_depth = depth;
    ctx->cur_bb = body;
    const char *name = loop->data.batch.iterator_var;
    if (numeric) {
        uint32_t ordinal = bits(ctx, i64, index, line);
        uint32_t delta = binary(ctx, MIR_OP_WRAP_BINOP, MIR_BIN_MUL, width, ordinal, line);
        uint32_t value = binary(ctx, MIR_OP_WRAP_BINOP, MIR_BIN_ADD, start, delta, line);
        bind_value(ctx, name, i64, mir_path_local(value), MIR_OP_COPY, line);
    } else if (kind == WKY_ITER_ENUMERATE) {
        bind_value(ctx, name, i64, mir_path_local(index), MIR_OP_COPY, line);
        bind_element(ctx, loop->data.batch.second_var, left, index, line);
    } else if (windows || chunks) {
        bind_window(ctx, loop, left, index, width, chunks, line);
    } else {
        bind_element(ctx, name, left, index, line);
        bind_element(ctx, loop->data.batch.second_var, right, index, line);
    }
    lower_stmt(ctx, loop->data.batch.body);
    if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
        emit_defers_down_to(ctx, depth);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            emit_scope_drops_down_to(ctx, depth, line);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            jump(ctx, advance, line);
    }
    ctx->cur_bb = advance;
    uint32_t one = number(ctx, counter, 1, line);
    write_local(ctx, index, binary(ctx, MIR_OP_WRAP_BINOP, MIR_BIN_ADD, index, one, line), line);
    jump(ctx, header, line);
    ctx->cur_bb = end;
    --ctx->scope_depth;
    ctx->binds = saved;
    ctx->defers = saved_defers;
    ctx->has_loop = old_loop;
    ctx->break_bb = old_break;
    ctx->continue_bb = old_continue;
    ctx->loop_scope_depth = old_depth;
}
