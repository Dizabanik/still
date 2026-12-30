#include "mir_build_internal.h"

static int slice_pattern_coverage(BuildCtx *ctx, ASTNode *arms, const MirType *type, uint32_t line) {
    unsigned char exact[129] = {0};
    unsigned tail = 129;
    for (ASTNode *arm = arms; arm; arm = arm->next) {
        if (arm->data.match_arm.is_else) {
            tail = 0;
        } else if (arm->data.match_arm.is_slice_pattern) {
            unsigned count = arm->data.match_arm.slice_fixed_count;
            if (arm->data.match_arm.slice_has_rest) {
                if (count < tail) tail = count;
            } else {
                exact[count] = 1;
            }
        } else {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "slice match needs bracket patterns or a wildcard");
            return 0;
        }
    }
    if (type->kind == MIR_TY_ARRAY) {
        if (type->array_len >= tail && tail <= 128) return 1;
        if (type->array_len < 129 && exact[type->array_len]) return 1;
    } else if (tail <= 128) {
        unsigned count = 0;
        while (count < tail && exact[count]) ++count;
        if (count == tail) return 1;
    }
    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                           "non-exhaustive slice match: cover every possible length");
    return 0;
}

static uint32_t pattern_number(BuildCtx *ctx, int64_t number, uint32_t line) {
    uint32_t value = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_INT, .line = line, .dst_local = value, .int_imm = number
    });
    return value;
}

static void bind_slice_pattern(BuildCtx *ctx, ASTNode *arm, uint32_t target, uint32_t length, uint32_t line) {
    MirType *source = ctx->fn->locals[target].type;
    unsigned position = 0, fixed = arm->data.match_arm.slice_fixed_count;
    int after_rest = 0;
    for (ASTNode *binding = arm->data.match_arm.bindings; binding; binding = binding->next) {
        const char *name = binding->data.var_decl.name;
        int rest = binding->data.var_decl.is_slice_pattern_rest;
        if (!strcmp(name, "_")) {
            position += !rest;
            after_rest |= rest;
            continue;
        }
        MirType *type = rest ? mir_type_view_slice(ctx->mod, MIR_ORIGIN_READ, source->inner) : source->inner;
        uint32_t value = mir_add_local(ctx->mod, ctx->fn, name, type, 0, MIR_MODE_COPY, (int)line);
        if (rest) {
            uint32_t suffix = pattern_number(ctx, fixed - position, line);
            uint32_t begin = pattern_number(ctx, position, line);
            uint32_t end = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_WRAP_BINOP, .sub_op = MIR_BIN_SUB, .line = line, .dst_local = end,
                .has_src_path = 1, .src_path = mir_path_local(length),
                .has_src2_path = 1, .src2_path = mir_path_local(suffix)
            });
            MirCallArg *bound = arena_alloc(ctx->arena, sizeof(*bound));
            *bound = (MirCallArg){.mode = MIR_MODE_COPY, .path = mir_path_local(end)};
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_SLICE_SUB, .line = line, .dst_local = value,
                .has_src_path = 1, .src_path = mir_path_local(target),
                .has_src2_path = 1, .src2_path = mir_path_local(begin),
                .args = bound, .arg_count = 1, .int_imm = MIR_SLICE_START | MIR_SLICE_END
            });
            after_rest = 1;
        } else {
            MirSymExpr index = after_rest ? mir_sym_affine(length, 1, -(int64_t)(fixed - position))
                                         : mir_sym_const(position);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = mir_type_is_view(ctx->mod, type) ? MIR_OP_SUBVIEW : MIR_OP_LOAD,
                .line = line, .dst_local = value, .has_src_path = 1,
                .src_path = mir_path_index(ctx->arena, mir_path_local(target), index)
            });
            ++position;
        }
        bind_local(ctx, name, value);
    }
}

static uint32_t lower_slice_match(BuildCtx *ctx, ASTNode *n, uint32_t target, MirType *expected,
                                  int want_value, uint32_t line) {
    MirType *type = ctx->fn->locals[target].type;
    ASTNode *arms = n->data.match_stmt.arms;
    if (!slice_pattern_coverage(ctx, arms, type, line)) return MIR_NO_LOCAL;
    MirType *result_type = expected ? expected : n->data_type ? lower_type(ctx, n->data_type, line)
        : mir_type_prim(ctx->mod, MIR_TY_I32);
    uint32_t result = want_value && result_type->kind != MIR_TY_VOID ? new_temp(ctx, result_type, line) : MIR_NO_LOCAL;
    uint32_t length = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SLICE_LEN, .line = line, .dst_local = length,
        .has_src_path = 1, .src_path = mir_path_local(target)
    });
    uint32_t merge = mir_add_block(ctx->mod, ctx->fn, "slice_match_merge");
    for (ASTNode *arm = arms; arm; arm = arm->next) {
        unsigned count = arm->data.match_arm.slice_fixed_count;
        int rest = arm->data.match_arm.slice_has_rest, fallback = arm->data.match_arm.is_else;
        if (!fallback && type->kind == MIR_TY_ARRAY &&
            (rest ? type->array_len < count : type->array_len != count)) continue;
        uint32_t next = mir_add_block(ctx->mod, ctx->fn, "slice_match_next");
        if (!fallback) {
            uint32_t size = pattern_number(ctx, count, line);
            uint32_t condition = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = rest ? MIR_CMP_GE : MIR_CMP_EQ, .line = line, .dst_local = condition,
                .has_src_path = 1, .src_path = mir_path_local(length),
                .has_src2_path = 1, .src2_path = mir_path_local(size)
            });
            uint32_t body = mir_add_block(ctx->mod, ctx->fn, "slice_match_arm");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = condition, .target = body, .else_target = next
            };
            ctx->cur_bb = body;
        }

        LocalBind *saved = ctx->binds;
        uint32_t depth = ++ctx->scope_depth;
        bind_slice_pattern(ctx, arm, target, length, line);
        ASTNode *body = arm->data.match_arm.body;
        if (result != MIR_NO_LOCAL && body) {
            uint32_t value = lower_expr_as(ctx, body, result_type);
            if (value != MIR_NO_LOCAL && ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = mir_path_local(result), .has_dst_overwrite = 1,
                    .has_src_path = 1, .src_path = mir_path_local(value)
                });
        } else {
            lower_stmt(ctx, body);
        }
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            emit_scope_drops_down_to(ctx, depth, line);
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){.kind = MIR_TERM_BR, .line = line, .target = merge};
        }
        ctx->scope_depth--;
        ctx->binds = saved;
        ctx->cur_bb = next;
        if (fallback) break;
    }
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){.kind = MIR_TERM_UNREACHABLE, .line = line};
    ctx->cur_bb = merge;
    return result;
}

static int enum_name_matches_arm(const char *mir_name, const char *arm_name) {
    if (!mir_name || !arm_name) return 0;
    if (!strcmp(mir_name, arm_name)) return 1;
    size_t len = strlen(arm_name);
    return !strncmp(mir_name, arm_name, len) &&
           mir_name[len] == '$' && mir_name[len + 1] == '$';
}

/* Real `match` lowering for BOTH statements and expressions (MirEnum, Option, Result). */
uint32_t lower_match_common(BuildCtx *ctx, ASTNode *n, MirType *expected_ty, int want_value) {
    uint32_t line = resolve_src_line(n->line);
    uint32_t tgt = lower_expr(ctx, n->data.match_stmt.target);
    if (tgt == MIR_NO_LOCAL) return MIR_NO_LOCAL;
    MirType *tgt_ty = ctx->fn->locals[tgt].type;
    if (tgt_ty && (tgt_ty->kind == MIR_TY_ARRAY || tgt_ty->kind == MIR_TY_VIEW_SLICE))
        return lower_slice_match(ctx, n, tgt, expected_ty, want_value, line);

    int is_opt = (tgt_ty && tgt_ty->kind == MIR_TY_OPTION);
    int is_res = (tgt_ty && tgt_ty->kind == MIR_TY_RESULT);
    const MirEnum *en = (tgt_ty && tgt_ty->kind == MIR_TY_ENUM) ? mir_find_enum(ctx->mod, tgt_ty->name) : NULL;
    if (!is_opt && !is_res && !en) {
        /* Infer enum from first non-else arm if target type wasn't tagged */
        for (ASTNode *a = n->data.match_stmt.arms; a && !en; a = a->next) {
            if (a->data.match_arm.is_else) continue;
            if (a->data.match_arm.enum_name) en = mir_find_enum(ctx->mod, a->data.match_arm.enum_name);
            else if (a->data.match_arm.variant_name) {
                for (const MirEnum *cand = ctx->mod->enums; cand && !en; cand = cand->next) {
                    if (cand->type_param_count > 0) continue;
                    if (mir_find_enum_variant(cand, a->data.match_arm.variant_name)) en = cand;
                }
            }
        }
    }
    if (!is_opt && !is_res && !en) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "match target must be an enum, option<T>, or result<T, E>");
        return MIR_NO_LOCAL;
    }

    /* Validate arms: duplicate arms, unknown variants, binding arity, exhaustiveness. */
    int has_else = 0;
    int covered_opt[2] = {0, 0};
    unsigned char covered_en[256];
    memset(covered_en, 0, sizeof(covered_en));
    for (ASTNode *a = n->data.match_stmt.arms; a; a = a->next) {
        uint32_t aln = resolve_src_line(a->line);
        if (a->data.match_arm.is_else) {
            if (has_else) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name,
                                       "duplicate else/_ arm in match");
                return MIR_NO_LOCAL;
            }
            has_else = 1;
            continue;
        }
        const char *vn = a->data.match_arm.variant_name;
        uint32_t bcnt = 0;
        for (ASTNode *b = a->data.match_arm.bindings; b; b = b->next) bcnt++;
        if (is_opt) {
            int idx = (!strcmp(vn, "none")) ? 0 : (!strcmp(vn, "some") ? 1 : -1);
            if (idx < 0) {
                char msg[192];
                snprintf(msg, sizeof(msg), "invalid option match arm '%s' (expected some or none)", vn ? vn : "?");
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            uint32_t expect_b = (idx == 1 && tgt_ty->inner && tgt_ty->inner->kind != MIR_TY_VOID) ? 1u : 0u;
            if (bcnt != expect_b) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name,
                                       "option pattern binding count mismatch");
                return MIR_NO_LOCAL;
            }
            if (covered_opt[idx]) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name,
                                       "duplicate option match arm");
                return MIR_NO_LOCAL;
            }
            covered_opt[idx] = 1;
        } else if (is_res) {
            int idx = (!strcmp(vn, "err")) ? 0 : (!strcmp(vn, "ok") ? 1 : -1);
            if (idx < 0) {
                char msg[192];
                snprintf(msg, sizeof(msg), "invalid result match arm '%s' (expected ok or err)", vn ? vn : "?");
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            MirType *pt = (idx == 1) ? tgt_ty->inner : tgt_ty->error;
            uint32_t expect_b = (pt && pt->kind != MIR_TY_VOID) ? 1u : 0u;
            if (bcnt != expect_b) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name,
                                       "result pattern binding count mismatch");
                return MIR_NO_LOCAL;
            }
            if (covered_opt[idx]) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name,
                                       "duplicate result match arm");
                return MIR_NO_LOCAL;
            }
            covered_opt[idx] = 1;
        } else {
            if (a->data.match_arm.enum_name && !enum_name_matches_arm(en->name, a->data.match_arm.enum_name)) {
                char msg[256];
                snprintf(msg, sizeof(msg), "variant '%s.%s' does not belong to enum '%s'",
                         a->data.match_arm.enum_name, vn ? vn : "?", en->name);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            int vidx = -1;
            for (uint32_t i = 0; i < en->variant_count; ++i)
                if (!strcmp(en->variants[i].name, vn)) { vidx = (int)i; break; }
            if (vidx < 0) {
                char msg[256];
                snprintf(msg, sizeof(msg), "unknown variant '%s' on enum '%s'", vn ? vn : "?", en->name);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            if (bcnt != en->variants[vidx].payload_count) {
                char msg[256];
                snprintf(msg, sizeof(msg), "pattern '%s' expects %u bindings, got %u",
                         vn, en->variants[vidx].payload_count, bcnt);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            if (vidx < 256 && covered_en[vidx]) {
                char msg[256];
                snprintf(msg, sizeof(msg), "duplicate match arm '%s'", vn);
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, aln, ctx->fn->name, msg);
                return MIR_NO_LOCAL;
            }
            if (vidx < 256) covered_en[vidx] = 1;
        }
    }
    if (!has_else) {
        if (is_opt && (!covered_opt[0] || !covered_opt[1])) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "non-exhaustive match on option<T>: cover both some and none");
            return MIR_NO_LOCAL;
        }
        if (is_res && (!covered_opt[0] || !covered_opt[1])) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "non-exhaustive match on result<T, E>: cover both ok and err");
            return MIR_NO_LOCAL;
        }
        if (en) {
            for (uint32_t i = 0; i < en->variant_count && i < 256; ++i) {
                if (!covered_en[i]) {
                    char msg[256];
                    snprintf(msg, sizeof(msg), "non-exhaustive match: missing '%s.%s'",
                             en->name, en->variants[i].name);
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
                    return MIR_NO_LOCAL;
                }
            }
        }
    }

    MirType *res_ty = NULL;
    uint32_t res_dst = MIR_NO_LOCAL;
    if (want_value) {
        res_ty = expected_ty ? expected_ty
                 : (n->data_type ? lower_type(ctx, n->data_type, line) : mir_type_prim(ctx->mod, MIR_TY_I32));
        if (res_ty->kind != MIR_TY_VOID)
            res_dst = new_temp(ctx, res_ty, line);
    }

    /* A temporary scrutinee owns any payload the selected arm leaves behind.
     * Give it a scope so loop exits from an arm also clean it up. */
    LocalBind *before_match = ctx->binds;
    uint32_t match_depth = ++ctx->scope_depth;
    if (ctx->fn->locals[tgt].is_temp && mir_type_has_heap_drop(ctx->mod, tgt_ty))
        bind_local(ctx, "<match scrutinee>", tgt);

    uint32_t tag_l = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_ENUM_TAG, .line = line, .dst_local = tag_l,
        .has_src_path = 1, .src_path = mir_path_local(tgt)
    });

    uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "match_merge");
    uint32_t dispatch_bb = ctx->cur_bb;
    ASTNode *else_arm = NULL;

    for (ASTNode *arm = n->data.match_stmt.arms; arm; arm = arm->next) {
        if (arm->data.match_arm.is_else) {
            else_arm = arm;
            continue;
        }
        int64_t arm_tag = 0;
        uint32_t vidx = 0;
        if (is_opt) {
            arm_tag = !strcmp(arm->data.match_arm.variant_name, "some") ? 1 : 0;
            vidx = (uint32_t)arm_tag;
        } else if (is_res) {
            arm_tag = !strcmp(arm->data.match_arm.variant_name, "ok") ? 1 : 0;
            vidx = (uint32_t)arm_tag;
        } else {
            for (uint32_t i = 0; i < en->variant_count; ++i) {
                if (!strcmp(en->variants[i].name, arm->data.match_arm.variant_name)) {
                    arm_tag = en->variants[i].tag;
                    vidx = i;
                    break;
                }
            }
        }
        uint32_t arm_bb = mir_add_block(ctx->mod, ctx->fn, "match_arm");
        uint32_t next_bb = mir_add_block(ctx->mod, ctx->fn, "match_next");
        uint32_t tag_c = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
        uint32_t eq = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
        mir_emit(ctx->mod, ctx->fn, dispatch_bb, (MirInst){
            .op = MIR_OP_CONST_INT, .line = line, .dst_local = tag_c, .int_imm = arm_tag
        });
        mir_emit(ctx->mod, ctx->fn, dispatch_bb, (MirInst){
            .op = MIR_OP_CMP, .sub_op = MIR_CMP_EQ, .line = line, .dst_local = eq,
            .has_src_path = 1, .src_path = mir_path_local(tag_l),
            .has_src2_path = 1, .src2_path = mir_path_local(tag_c)
        });
        ctx->fn->blocks[dispatch_bb].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line, .cond_local = eq,
            .target = arm_bb, .else_target = next_bb
        };

        ctx->cur_bb = arm_bb;
        LocalBind *saved = ctx->binds;
        uint32_t depth = ++ctx->scope_depth;
        uint32_t pi = 0;
        for (ASTNode *b = arm->data.match_arm.bindings; b; b = b->next, ++pi) {
            MirType *bt = NULL;
            if (is_opt) bt = tgt_ty->inner;
            else if (is_res) bt = (vidx == 1) ? tgt_ty->inner : tgt_ty->error;
            else if (en && pi < en->variants[vidx].payload_count) bt = en->variants[vidx].payload_types[pi];
            if (!bt) bt = lower_type(ctx, b->data_type, line);
            if (!ctx->fn->locals[tgt].is_temp && mir_type_has_heap_drop(ctx->mod, bt)) {
                mir_record_build_error(ctx->mod, MIR_ERR_OWNERSHIP, line, ctx->fn->name,
                                       "use match move(...) to extract an owning payload");
            }
            uint32_t bid = mir_add_local(ctx->mod, ctx->fn, b->data.var_decl.name, bt, 0,
                                         MIR_MODE_COPY, (int)resolve_src_line(b->line));
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_PAYLOAD, .line = line, .dst_local = bid,
                .has_src_path = 1, .src_path = mir_path_local(tgt),
                .variant_index = vidx, .field_index = pi
            });
            bind_local(ctx, b->data.var_decl.name, bid);
        }
        if (want_value && res_dst != MIR_NO_LOCAL && arm->data.match_arm.body) {
            uint32_t av = lower_expr_as(ctx, arm->data.match_arm.body, res_ty);
            if (av != MIR_NO_LOCAL && ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
                if (!expected_ty && !n->data_type && av < ctx->fn->local_count && ctx->fn->locals[av].type)
                    ctx->fn->locals[res_dst].type = ctx->fn->locals[av].type;
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = mir_path_local(res_dst),
                    .has_src_path = 1, .src_path = mir_path_local(av), .has_dst_overwrite = 1
                });
            }
        } else {
            lower_stmt(ctx, arm->data.match_arm.body);
        }
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            emit_scope_drops_down_to(ctx, depth, line);
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        }
        ctx->scope_depth--;
        ctx->binds = saved;
        dispatch_bb = next_bb;
    }

    ctx->cur_bb = dispatch_bb;
    if (else_arm) {
        if (want_value && res_dst != MIR_NO_LOCAL && else_arm->data.match_arm.body) {
            uint32_t av = lower_expr_as(ctx, else_arm->data.match_arm.body, res_ty);
            if (av != MIR_NO_LOCAL && ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = mir_path_local(res_dst),
                    .has_src_path = 1, .src_path = mir_path_local(av), .has_dst_overwrite = 1
                });
            }
        } else {
            lower_stmt(ctx, else_arm->data.match_arm.body);
        }
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
    } else {
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_UNREACHABLE, .line = line };
    }
    ctx->cur_bb = merge_bb;
    emit_scope_drops_down_to(ctx, match_depth, line);
    ctx->scope_depth--;
    ctx->binds = before_match;
    return res_dst;
}

void lower_stmt(BuildCtx *ctx, ASTNode *n) {
    if (!n) return;
    uint32_t saved_col = ctx->mod->cur_build_col;
    if (n->column > 0) ctx->mod->cur_build_col = (uint32_t)n->column;
    lower_stmt_impl(ctx, n);
    ctx->mod->cur_build_col = saved_col;
}

void lower_scoped_stmt(BuildCtx *ctx, ASTNode *stmt) {
    if (!stmt || stmt->type == NODE_BLOCK) {
        lower_stmt(ctx, stmt);
        return;
    }
    ASTNode child = *stmt;
    child.next = NULL;
    ASTNode block = { .type = NODE_BLOCK, .line = stmt->line, .column = stmt->column };
    block.data.block.stmts = &child;
    lower_stmt(ctx, &block);
}

static ASTNode index_call(ASTNode *site, ASTNode *name, ASTNode *args) {
    ASTNode call = { .type = NODE_CALL, .line = site->line, .column = site->column };
    call.data.call.callee = name;
    call.data.call.args = args;
    return call;
}

void lower_index_assignment(BuildCtx *ctx, ASTNode *target, ASTNode *rhs, uint32_t line) {
    ASTNode receiver = *target->data.index.object;
    ASTNode key = *target->data.index.index;
    ASTNode value = *rhs;
    ASTNode setter_name = { .type = NODE_VAR_REF, .line = target->line, .column = target->column };
    setter_name.data.var_ref.name = target->data.index.setter_name;
    receiver.next = &key;
    key.next = &value;
    value.next = NULL;
    ASTNode setter = index_call(target, &setter_name, &receiver);

    if (rhs->type != NODE_BINARY_OP || rhs->data.bin_op.left != target) {
        (void)lower_expr(ctx, &setter);
        return;
    }
    const MirFunc *setter_sig = mir_find_func(ctx->mod, target->data.index.setter_name);
    const MirFunc *getter_sig = mir_find_func(ctx->mod, target->data.index.overload_name);
    MirPath place;
    if (!setter_sig || !getter_sig || !getter_sig->param_count ||
        !lower_path(ctx, target->data.index.object, &place)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "compound indexed assignment requires a receiver, getter, and setter");
        return;
    }
    uint32_t loan = borrow_call_argument(ctx, setter_sig, 0, place, mir_path_type(ctx, &place), line);
    if (loan == MIR_NO_LOCAL) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "compound indexed assignment requires a borrowed receiver");
        return;
    }
    uint32_t index = lower_expr(ctx, target->data.index.index);
    if (index == MIR_NO_LOCAL) return;
    LocalBind *saved = ctx->binds;
    bind_local(ctx, "$index_receiver", loan);
    bind_local(ctx, "$index_key", index);
    receiver.type = NODE_VAR_REF;
    receiver.data.var_ref.name = "$index_receiver";
    receiver.data.var_ref.import_module = NULL;
    key.type = NODE_VAR_REF;
    key.data.var_ref.name = "$index_key";
    key.data.var_ref.import_module = NULL;

    ASTNode getter_name = setter_name;
    getter_name.data.var_ref.name = target->data.index.overload_name;
    ASTNode get_key = key;
    get_key.next = NULL;
    ASTNode get_object = receiver;
    ASTNode get_receiver = receiver;
    get_receiver.next = &get_key;
    if (getter_sig->params[0].type->kind == MIR_TY_STRUCT) {
        get_receiver.type = NODE_DEREF;
        get_receiver.data.deref.expr = &get_object;
    }
    ASTNode getter = index_call(target, &getter_name, &get_receiver);
    value.data.bin_op.left = &getter;
    (void)lower_expr(ctx, &setter);
    ctx->binds = saved;
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_END_LOAN, .line = line, .dst_local = loan
    });
}

