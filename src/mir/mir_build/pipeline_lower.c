#include "mir_build_internal.h"
#include <ctype.h>

typedef struct {
    const char *kind; /* "map", "keep", "zip" */
    ASTNode *arg;     /* lambda for map/keep, other seq for zip */
} PipeStage;

static int is_pipe_consumer(const char *nm) {
    return nm && (!strcmp(nm, "fold") || !strcmp(nm, "all") ||
                  !strcmp(nm, "any") || !strcmp(nm, "scan") ||
                  !strcmp(nm, "par_fold"));
}

static int is_pipe_stage(const char *nm) {
    return nm && (!strcmp(nm, "map") || !strcmp(nm, "keep") || !strcmp(nm, "zip"));
}

static const char *call_callee_name(const ASTNode *n) {
    if (!n || n->type != NODE_CALL || !n->data.call.callee ||
        n->data.call.callee->type != NODE_VAR_REF)
        return NULL;
    return n->data.call.callee->data.var_ref.name;
}

static uint32_t count_ast_args(const ASTNode *a) {
    uint32_t c = 0;
    for (; a; a = a->next) c++;
    return c;
}

static const char *rewrite_pipeline_invariant(Arena *arena, const char *raw,
                                              const char *acc_nm, const char *seen_nm,
                                              const char *idx_nm, const char *src_nm) {
    if (!raw || !raw[0]) return NULL;
    size_t len = strlen(raw);
    size_t cap = len * 2u + 64u;
    char *out = malloc(cap);
    if (!out) return NULL;
    size_t oi = 0;
    for (size_t i = 0; i < len;) {
        if (isalpha((unsigned char)raw[i]) || raw[i] == '_') {
            size_t s = i;
            while (i < len && (isalnum((unsigned char)raw[i]) || raw[i] == '_')) i++;
            size_t wl = i - s;
            int is_member = (s > 0 && raw[s - 1] == '.');
            const char *rep = NULL;
            size_t advance_extra = 0;
            if (!is_member && seen_nm && wl == strlen(seen_nm) && !strncmp(raw + s, seen_nm, wl)) {
                /* seen.len -> __pipe_i */
                size_t p = i;
                while (p < len && (raw[p] == ' ' || raw[p] == '\t')) p++;
                if (p + 4 <= len && !strncmp(raw + p, ".len", 4) &&
                    (p + 4 == len || !(isalnum((unsigned char)raw[p + 4]) || raw[p + 4] == '_'))) {
                    rep = idx_nm;
                    advance_extra = (p + 4) - i;
                } else if (p < len && raw[p] == '[' && src_nm && src_nm[0]) {
                    rep = src_nm;
                }
            } else if (!is_member && acc_nm && wl == strlen(acc_nm) && !strncmp(raw + s, acc_nm, wl)) {
                rep = acc_nm;
            }
            if (rep) {
                size_t rl = strlen(rep);
                while (oi + rl + 2u >= cap) {
                    cap *= 2u;
                    char *g = realloc(out, cap);
                    if (!g) { free(out); return NULL; }
                    out = g;
                }
                memcpy(out + oi, rep, rl);
                oi += rl;
                i += advance_extra;
            } else {
                while (oi + wl + 2u >= cap) {
                    cap *= 2u;
                    char *g = realloc(out, cap);
                    if (!g) { free(out); return NULL; }
                    out = g;
                }
                memcpy(out + oi, raw + s, wl);
                oi += wl;
            }
        } else {
            if (oi + 2u >= cap) {
                cap *= 2u;
                char *g = realloc(out, cap);
                if (!g) { free(out); return NULL; }
                out = g;
            }
            out[oi++] = raw[i++];
        }
    }
    out[oi] = '\0';
    const char *res = arena_strdup(arena, out);
    free(out);
    return res;
}

static int check_pipeline_lambda_hygiene(BuildCtx *ctx, const ASTNode *lam, uint32_t line) {
    if (!lam || lam->type != NODE_LAMBDA) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "fused pipeline combinator requires an inline lambda literal");
        return 0;
    }
    if (ctx->fn->assurance.is_math_fn) {
        if (lam->data.lambda.is_mutable || lam->data.lambda.is_once) {
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                   "pipeline lambda inside `math fn` cannot be mutable or once");
            return 0;
        }
        for (const LambdaCapture *c = lam->data.lambda.captures; c; c = c->next) {
            if (c->kind == LAMBDA_CAP_MUT || c->kind == LAMBDA_CAP_TAKE) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "pipeline lambda inside `math fn` forbids mut/take captures");
                return 0;
            }
        }
    }
    return 1;
}

static uint32_t inline_pipeline_lambda(BuildCtx *ctx, ASTNode *lam,
                                       const uint32_t *arg_locals, uint32_t arg_cnt,
                                       MirType *hint_ret, uint32_t line) {
    uint32_t pcnt = count_ast_args(lam->data.lambda.args);
    if (pcnt != arg_cnt) {
        char msg[192];
        snprintf(msg, sizeof(msg),
                 "pipeline lambda expects %u parameter(s), got %u", pcnt, arg_cnt);
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
        return MIR_NO_LOCAL;
    }
    MirType *ret_ty = lam->data.lambda.ret_type
                          ? lower_type(ctx, lam->data.lambda.ret_type, line)
                          : (hint_ret ? hint_ret : mir_type_prim(ctx->mod, MIR_TY_I64));
    uint32_t res_dst = new_temp(ctx, ret_ty, line);
    uint32_t exit_bb = mir_add_block(ctx->mod, ctx->fn, "pipe_lam_exit");

    LocalBind *saved_binds = ctx->binds;
    int saved_hir = ctx->has_inline_ret;
    uint32_t saved_irl = ctx->inline_ret_local;
    uint32_t saved_irb = ctx->inline_ret_bb;
    uint32_t depth = ++ctx->scope_depth;

    /* Bind read-only / copy / init captures to enclosing locals or evaluated init exprs. */
    for (LambdaCapture *c = lam->data.lambda.captures; c; c = c->next) {
        if (!c->name) continue;
        if (c->kind == LAMBDA_CAP_INIT && c->init_expr) {
            uint32_t cv = lower_expr(ctx, c->init_expr);
            if (cv != MIR_NO_LOCAL) bind_local(ctx, c->name, cv);
        } else {
            uint32_t cap_l = lookup_or_bind_global(ctx, c->name, line);
            if (cap_l != MIR_NO_LOCAL) bind_local(ctx, c->name, cap_l);
        }
    }
    uint32_t pi = 0;
    for (ASTNode *p = lam->data.lambda.args; p && pi < arg_cnt; p = p->next, ++pi) {
        if (!p->data.var_decl.name) continue;
        uint32_t pl = new_temp(ctx, ctx->fn->locals[arg_locals[pi]].type, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_COPY, .line = line, .dst_local = pl,
            .has_src_path = 1, .src_path = mir_path_local(arg_locals[pi])
        });
        bind_local(ctx, p->data.var_decl.name, pl);
    }

    ctx->has_inline_ret = 1;
    ctx->inline_ret_local = res_dst;
    ctx->inline_ret_bb = exit_bb;

    ASTNode *body = lam->data.lambda.body;
    if (body && body->type == NODE_BLOCK) {
        if (body->data.block.tail_expr) {
            uint32_t tv = lower_expr_as(ctx, body, ret_ty);
            if (tv != MIR_NO_LOCAL && ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = mir_path_local(res_dst),
                    .has_src_path = 1, .src_path = mir_path_local(tv), .has_dst_overwrite = 1
                });
            }
        } else {
            lower_stmt(ctx, body);
        }
    } else if (body) {
        uint32_t ev = lower_expr_as(ctx, body, ret_ty);
        if (ev != MIR_NO_LOCAL && ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(res_dst),
                .has_src_path = 1, .src_path = mir_path_local(ev), .has_dst_overwrite = 1
            });
        }
    }
    if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
        emit_scope_drops_down_to(ctx, depth, line);
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
            .kind = MIR_TERM_BR, .line = line, .target = exit_bb
        };
    }

    ctx->scope_depth--;
    ctx->binds = saved_binds;
    ctx->has_inline_ret = saved_hir;
    ctx->inline_ret_local = saved_irl;
    ctx->inline_ret_bb = saved_irb;
    ctx->cur_bb = exit_bb;
    return res_dst;
}

static int eval_const_init_int(const ASTNode *e, int64_t *out) {
    if (!e) return 0;
    if (e->type == NODE_LITERAL && e->data_type &&
        e->data_type->kind != TYPE_F16 && e->data_type->kind != TYPE_BF16 &&
        e->data_type->kind != TYPE_F32 && e->data_type->kind != TYPE_F64) {
        *out = e->data.literal.i64_val;
        return 1;
    }
    if (e->type == NODE_CAST && e->data.cast.val)
        return eval_const_init_int(e->data.cast.val, out);
    return 0;
}

static int verify_par_fold_monoid(BuildCtx *ctx, const ASTNode *init_expr,
                                  const ASTNode *lam, const MirType *acc_ty,
                                  uint32_t line) {
    if (!acc_ty) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "par_fold requires a known element/accumulator type");
        return 0;
    }
    if (acc_ty->kind == MIR_TY_F16 || acc_ty->kind == MIR_TY_BF16 ||
        acc_ty->kind == MIR_TY_F32 || acc_ty->kind == MIR_TY_F64) {
        mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                               "par_fold rejects floating-point reduction (floating-point addition/multiplication is not associative)");
        return 0;
    }
    if (lam->data.lambda.is_mutable || lam->data.lambda.is_once ||
        lam->data.lambda.capture_count > 0) {
        mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                               "par_fold reducer lambda must be pure and capture-free");
        return 0;
    }
    ASTNode *p0 = lam->data.lambda.args;
    ASTNode *p1 = p0 ? p0->next : NULL;
    if (!p0 || !p1 || p1->next) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "par_fold reducer lambda must take exactly two parameters (a, b)");
        return 0;
    }
    ASTNode *body = lam->data.lambda.body;
    if (body && body->type == NODE_BLOCK) {
        if (body->data.block.tail_expr && !body->data.block.stmts)
            body = body->data.block.tail_expr;
        else if (body->data.block.stmts && !body->data.block.stmts->next &&
                 body->data.block.stmts->type == NODE_RETURN)
            body = body->data.block.stmts->data.ret_stmt.expr;
        else {
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                   "par_fold reducer must be a single associative binary expression");
            return 0;
        }
    }
    if (!body || body->type != NODE_BINARY_OP ||
        !body->data.bin_op.left || !body->data.bin_op.right ||
        body->data.bin_op.left->type != NODE_VAR_REF ||
        body->data.bin_op.right->type != NODE_VAR_REF) {
        mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                               "par_fold reducer must apply a proven associative operator directly to (a, b)");
        return 0;
    }
    const char *lnm = body->data.bin_op.left->data.var_ref.name;
    const char *rnm = body->data.bin_op.right->data.var_ref.name;
    int ops_match = (lnm && rnm &&
                     ((!strcmp(lnm, p0->data.var_decl.name) && !strcmp(rnm, p1->data.var_decl.name)) ||
                      (!strcmp(lnm, p1->data.var_decl.name) && !strcmp(rnm, p0->data.var_decl.name))));
    if (!ops_match) {
        mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                               "par_fold reducer must combine both parameters (a, b)");
        return 0;
    }
    int op = body->data.bin_op.op;
    int64_t iv = 0;
    int has_iv = eval_const_init_int(init_expr, &iv);
    if (acc_ty->kind == MIR_TY_BOOL) {
        if (op == TOK_ANDAND && has_iv && iv == 1) return 1;
        if (op == TOK_OROR && has_iv && iv == 0) return 1;
        mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                               "par_fold boolean monoid requires (&&, true) or (||, false)");
        return 0;
    }
    if (op == TOK_PLUS || op == TOK_STAR) {
        mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                               "par_fold rejects checked `+`/`*` because regrouping may overflow; use wrapping `+%`/`*%` or a proven monoid");
        return 0;
    }
    if (op == TOK_MINUS || op == TOK_SLASH || op == TOK_PERCENT) {
        mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                               "par_fold rejects non-associative operator (`-`, `/`, `%`)");
        return 0;
    }
    if ((op == TOK_PLUS_PCT || op == TOK_PIPE || op == TOK_CARET) && has_iv && iv == 0) return 1;
    if (op == TOK_STAR_PCT && has_iv && iv == 1) return 1;
    if (op == TOK_AMP && has_iv && iv == -1) return 1;
    mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                           "par_fold requires exact monoid identity (0 for +%/|/^, 1 for *%, -1 for &, true for &&, false for ||)");
    return 0;
}

static int try_lower_map_reuse(BuildCtx *ctx, ASTNode *n, uint32_t line, uint32_t *out_local) {
    if (ctx->fn->assurance.is_math_fn) {
        mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                               "map_reuse mutates backing storage in place and is forbidden inside `math fn`");
        *out_local = MIR_NO_LOCAL;
        return 1;
    }
    ASTNode *args = n->data.call.args;
    if (!args || !args->next) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "map_reuse expects (take vec, lambda)");
        *out_local = MIR_NO_LOCAL;
        return 1;
    }
    if (args->arg_mode != 3) {
        mir_record_build_error(ctx->mod, MIR_ERR_OWNERSHIP, line, ctx->fn->name,
                               "map_reuse requires exclusive consumed ownership via `take vec` (no live aliases)");
        *out_local = MIR_NO_LOCAL;
        return 1;
    }
    ASTNode *lam = args->next;
    if (!check_pipeline_lambda_hygiene(ctx, lam, line)) {
        *out_local = MIR_NO_LOCAL;
        return 1;
    }
    uint32_t src_v = lower_expr(ctx, args);
    if (src_v == MIR_NO_LOCAL) { *out_local = MIR_NO_LOCAL; return 1; }
    MirType *vt = ctx->fn->locals[src_v].type;
    if (!vt || vt->kind != MIR_TY_VEC || !vt->inner) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "map_reuse requires a uniquely owned `vec<T>`");
        *out_local = MIR_NO_LOCAL;
        return 1;
    }
    MirType *out_et = lam->data.lambda.ret_type
                          ? lower_type(ctx, lam->data.lambda.ret_type, line) : vt->inner;
    if (!mir_types_equal(vt->inner, out_et)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "map_reuse requires identical input and output element layout/type for safe in-place reuse");
        *out_local = MIR_NO_LOCAL;
        return 1;
    }
    /* Move unique backing vec into dst_v (consumes source so no alias survives). */
    uint32_t dst_v = new_temp(ctx, vt, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_MOVE, .line = line, .dst_local = dst_v,
        .has_src_path = 1, .src_path = mir_path_local(src_v)
    });
    MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
    MirType *boolt = mir_type_prim(ctx->mod, MIR_TY_BOOL);
    uint32_t len_l = new_temp(ctx, i64t, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SLICE_LEN, .line = line, .dst_local = len_l,
        .has_src_path = 1, .src_path = mir_path_local(dst_v)
    });
    uint32_t idx_l = mir_add_local(ctx->mod, ctx->fn, "__reuse_i", i64t, 0, MIR_MODE_COPY, (int)line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_INT, .line = line, .dst_local = idx_l, .int_imm = 0
    });
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_LOOP_INDEX, .line = line, .dst_local = idx_l
    });
    uint32_t hdr = mir_add_block(ctx->mod, ctx->fn, "reuse_hdr");
    uint32_t body = mir_add_block(ctx->mod, ctx->fn, "reuse_body");
    uint32_t step = mir_add_block(ctx->mod, ctx->fn, "reuse_step");
    uint32_t exit_bb = mir_add_block(ctx->mod, ctx->fn, "reuse_exit");
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
    ctx->cur_bb = hdr;
    uint32_t cond = new_temp(ctx, boolt, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CMP, .sub_op = MIR_CMP_LT, .line = line, .dst_local = cond,
        .has_src_path = 1, .src_path = mir_path_local(idx_l),
        .has_src2_path = 1, .src2_path = mir_path_local(len_l)
    });
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
        .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond, .target = body, .else_target = exit_bb
    };
    ctx->cur_bb = body;
    uint32_t elem = new_temp(ctx, vt->inner, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = mir_type_is_copy(ctx->mod, vt->inner) ? MIR_OP_LOAD : MIR_OP_MOVE,
        .line = line, .dst_local = elem,
        .has_src_path = 1, .src_path = mir_path_index(ctx->arena, mir_path_local(dst_v), mir_sym_local(idx_l))
    });
    uint32_t margs[1] = { elem };
    uint32_t mapped = inline_pipeline_lambda(ctx, lam, margs, 1, vt->inner, line);
    if (mapped == MIR_NO_LOCAL) { *out_local = MIR_NO_LOCAL; return 1; }
    if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1,
            .dst_path = mir_path_index(ctx->arena, mir_path_local(dst_v), mir_sym_local(idx_l)),
            .has_src_path = 1, .src_path = mir_path_local(mapped), .has_dst_overwrite = 1
        });
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = step };
    }
    ctx->cur_bb = step;
    uint32_t one = new_temp(ctx, i64t, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_INT, .line = line, .dst_local = one, .int_imm = 1
    });
    uint32_t nxt = new_temp(ctx, i64t, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CHECKED_BINOP, .sub_op = MIR_BIN_ADD, .line = line, .dst_local = nxt,
        .has_src_path = 1, .src_path = mir_path_local(idx_l),
        .has_src2_path = 1, .src2_path = mir_path_local(one)
    });
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
        .has_dst_path = 1, .dst_path = mir_path_local(idx_l),
        .has_src_path = 1, .src_path = mir_path_local(nxt), .has_dst_overwrite = 1
    });
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
    ctx->cur_bb = exit_bb;
    *out_local = dst_v;
    return 1;
}

int pipeline_try_lower_call(BuildCtx *ctx, ASTNode *n, MirType *expected_ty,
                            uint32_t line, uint32_t *out_local) {
    const char *cname = call_callee_name(n);
    if (cname && !strcmp(cname, "map_reuse"))
        return try_lower_map_reuse(ctx, n, line, out_local);
    if (!is_pipe_consumer(cname)) return 0;

    ASTNode *args = n->data.call.args;
    if (!args) return 0;

    /* Walk inward through fused map/keep/zip stages to find the single source sequence. */
    PipeStage stages[16];
    uint32_t stage_cnt = 0;
    ASTNode *cur_seq = args;
    while (cur_seq && cur_seq->type == NODE_CALL && is_pipe_stage(call_callee_name(cur_seq))) {
        const char *snm = call_callee_name(cur_seq);
        ASTNode *sargs = cur_seq->data.call.args;
        if (!sargs || !sargs->next || stage_cnt >= 16u) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "invalid or overly deep fused pipeline stage");
            *out_local = MIR_NO_LOCAL;
            return 1;
        }
        stages[stage_cnt++] = (PipeStage){ .kind = snm, .arg = sargs->next };
        if ((!strcmp(snm, "map") || !strcmp(snm, "keep")) &&
            !check_pipeline_lambda_hygiene(ctx, sargs->next, line)) {
            *out_local = MIR_NO_LOCAL;
            return 1;
        }
        cur_seq = sargs;
    }

    /* Evaluate source sequence exactly once. */
    uint32_t src_l = lower_expr(ctx, cur_seq);
    if (src_l == MIR_NO_LOCAL) { *out_local = MIR_NO_LOCAL; return 1; }
    MirType *src_ty = ctx->fn->locals[src_l].type;
    if (!src_ty || (src_ty->kind != MIR_TY_VIEW_SLICE && src_ty->kind != MIR_TY_ARRAY &&
                    src_ty->kind != MIR_TY_VEC)) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "fused pipeline source must be a slice, array, or vec");
        *out_local = MIR_NO_LOCAL;
        return 1;
    }
    const char *src_nm = (cur_seq->type == NODE_VAR_REF) ? cur_seq->data.var_ref.name : NULL;

    MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
    MirType *boolt = mir_type_prim(ctx->mod, MIR_TY_BOOL);
    uint32_t len_l = new_temp(ctx, i64t, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_SLICE_LEN, .line = line, .dst_local = len_l,
        .has_src_path = 1, .src_path = mir_path_local(src_l)
    });

    /* Lower any zipped secondary sequences once and assert equal length. */
    uint32_t zip_locals[16] = {0};
    for (int si = (int)stage_cnt - 1; si >= 0; --si) {
        if (!strcmp(stages[si].kind, "zip")) {
            uint32_t zl = lower_expr(ctx, stages[si].arg);
            if (zl == MIR_NO_LOCAL) { *out_local = MIR_NO_LOCAL; return 1; }
            MirType *zt = ctx->fn->locals[zl].type;
            if (!zt || (zt->kind != MIR_TY_VIEW_SLICE && zt->kind != MIR_TY_ARRAY && zt->kind != MIR_TY_VEC)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "zip requires a slice, array, or vec argument");
                *out_local = MIR_NO_LOCAL;
                return 1;
            }
            uint32_t zlen = new_temp(ctx, i64t, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_SLICE_LEN, .line = line, .dst_local = zlen,
                .has_src_path = 1, .src_path = mir_path_local(zl)
            });
            uint32_t eq_l = new_temp(ctx, boolt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_EQ, .line = line, .dst_local = eq_l,
                .has_src_path = 1, .src_path = mir_path_local(len_l),
                .has_src2_path = 1, .src2_path = mir_path_local(zlen)
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ASSERT, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_src_path = 1, .src_path = mir_path_local(eq_l)
            });
            zip_locals[si] = zl;
        }
    }

    int is_fold = !strcmp(cname, "fold") || !strcmp(cname, "par_fold");
    int is_par_fold = !strcmp(cname, "par_fold");
    int is_scan = !strcmp(cname, "scan");
    int is_all  = !strcmp(cname, "all");

    ASTNode *lam = NULL;
    uint32_t acc_l = MIR_NO_LOCAL;
    uint32_t scan_out_l = MIR_NO_LOCAL;
    MirType *acc_ty = boolt;

    if (is_fold || is_scan) {
        if (!args->next || !args->next->next) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   is_fold ? "fold expects (init, lambda)" : "scan expects (init, lambda, out_slice)");
            *out_local = MIR_NO_LOCAL;
            return 1;
        }
        lam = args->next->next;
        if (!check_pipeline_lambda_hygiene(ctx, lam, line)) { *out_local = MIR_NO_LOCAL; return 1; }
        MirType *init_hint = is_fold ? (expected_ty ? expected_ty :
                                        (lam->data.lambda.ret_type ? lower_type(ctx, lam->data.lambda.ret_type, line) : NULL))
                                     : (lam->data.lambda.ret_type ? lower_type(ctx, lam->data.lambda.ret_type, line) : NULL);
        uint32_t init_v = lower_expr_as(ctx, args->next, init_hint);
        if (init_v == MIR_NO_LOCAL) { *out_local = MIR_NO_LOCAL; return 1; }
        acc_ty = ctx->fn->locals[init_v].type;
        if (is_par_fold && !verify_par_fold_monoid(ctx, args->next, lam, acc_ty, line)) {
            *out_local = MIR_NO_LOCAL;
            return 1;
        }
        const char *acc_name = (n->data.call.pipe_inv_acc && n->data.call.pipe_inv_acc[0])
                                   ? n->data.call.pipe_inv_acc : "__pipe_acc";
        acc_l = mir_add_local(ctx->mod, ctx->fn, acc_name, acc_ty, 0, MIR_MODE_COPY, (int)line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_COPY, .line = line, .dst_local = acc_l,
            .has_src_path = 1, .src_path = mir_path_local(init_v)
        });
        if (is_scan) {
            if (!args->next->next->next) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "scan requires an output mut slice argument");
                *out_local = MIR_NO_LOCAL;
                return 1;
            }
            scan_out_l = lower_expr(ctx, args->next->next->next);
            if (scan_out_l == MIR_NO_LOCAL) { *out_local = MIR_NO_LOCAL; return 1; }
            uint32_t olen = new_temp(ctx, i64t, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_SLICE_LEN, .line = line, .dst_local = olen,
                .has_src_path = 1, .src_path = mir_path_local(scan_out_l)
            });
            uint32_t ok_len = new_temp(ctx, boolt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_GE, .line = line, .dst_local = ok_len,
                .has_src_path = 1, .src_path = mir_path_local(olen),
                .has_src2_path = 1, .src2_path = mir_path_local(len_l)
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ASSERT, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_src_path = 1, .src_path = mir_path_local(ok_len)
            });
        }
    } else {
        if (!args->next) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "all/any expects a predicate lambda");
            *out_local = MIR_NO_LOCAL;
            return 1;
        }
        lam = args->next;
        if (!check_pipeline_lambda_hygiene(ctx, lam, line)) { *out_local = MIR_NO_LOCAL; return 1; }
        acc_l = mir_add_local(ctx->mod, ctx->fn, "__pipe_res", boolt, 0, MIR_MODE_COPY, (int)line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_BOOL, .line = line, .dst_local = acc_l, .int_imm = is_all ? 1 : 0
        });
    }

    uint32_t idx_l = mir_add_local(ctx->mod, ctx->fn, "__pipe_i", i64t, 0, MIR_MODE_COPY, (int)line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_INT, .line = line, .dst_local = idx_l, .int_imm = 0
    });
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_LOOP_INDEX, .line = line, .dst_local = idx_l
    });

    uint32_t hdr = mir_add_block(ctx->mod, ctx->fn, "pipe_hdr");
    uint32_t body = mir_add_block(ctx->mod, ctx->fn, "pipe_body");
    uint32_t step = mir_add_block(ctx->mod, ctx->fn, "pipe_step");
    uint32_t exit_bb = mir_add_block(ctx->mod, ctx->fn, "pipe_exit");

    if (n->data.call.pipe_inv_expr) {
        const char *rew = rewrite_pipeline_invariant(ctx->arena, n->data.call.pipe_inv_expr,
                                                     n->data.call.pipe_inv_acc,
                                                     n->data.call.pipe_inv_seen,
                                                     "__pipe_i", src_nm);
        if (rew && rew[0]) ctx->fn->blocks[hdr].loop_invariant_expr = rew;
    }

    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
    ctx->cur_bb = hdr;
    uint32_t cond = new_temp(ctx, boolt, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CMP, .sub_op = MIR_CMP_LT, .line = line, .dst_local = cond,
        .has_src_path = 1, .src_path = mir_path_local(idx_l),
        .has_src2_path = 1, .src2_path = mir_path_local(len_l)
    });
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
        .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond, .target = body, .else_target = exit_bb
    };

    /* Single traversal loop body: load -> map/keep/zip -> consumer (zero allocation). */
    ctx->cur_bb = body;
    MirType *cur_elem_ty = src_ty->inner ? src_ty->inner : mir_type_prim(ctx->mod, MIR_TY_I64);
    uint32_t cur_val = new_temp(ctx, cur_elem_ty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = mir_type_is_view(ctx->mod, cur_elem_ty) ? MIR_OP_SUBVIEW : MIR_OP_LOAD,
        .line = line, .dst_local = cur_val,
        .has_src_path = 1, .src_path = mir_path_index(ctx->arena, mir_path_local(src_l), mir_sym_local(idx_l))
    });

    uint32_t zip_vals[4] = {0};
    uint32_t zip_cnt = 0;

    for (int si = (int)stage_cnt - 1; si >= 0; --si) {
        if (!strcmp(stages[si].kind, "map")) {
            uint32_t margs[1] = { cur_val };
            uint32_t mv = inline_pipeline_lambda(ctx, stages[si].arg, margs, 1, NULL, line);
            if (mv == MIR_NO_LOCAL) { *out_local = MIR_NO_LOCAL; return 1; }
            cur_val = mv;
        } else if (!strcmp(stages[si].kind, "keep")) {
            uint32_t kargs[1] = { cur_val };
            uint32_t kv = inline_pipeline_lambda(ctx, stages[si].arg, kargs, 1, boolt, line);
            if (kv == MIR_NO_LOCAL) { *out_local = MIR_NO_LOCAL; return 1; }
            uint32_t pass_bb = mir_add_block(ctx->mod, ctx->fn, "pipe_keep_ok");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = kv,
                .target = pass_bb, .else_target = step
            };
            ctx->cur_bb = pass_bb;
        } else if (!strcmp(stages[si].kind, "zip") && zip_cnt < 4u) {
            MirType *zt = ctx->fn->locals[zip_locals[si]].type;
            MirType *zet = (zt && zt->inner) ? zt->inner : mir_type_prim(ctx->mod, MIR_TY_I64);
            uint32_t zv = new_temp(ctx, zet, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = mir_type_is_view(ctx->mod, zet) ? MIR_OP_SUBVIEW : MIR_OP_LOAD,
                .line = line, .dst_local = zv,
                .has_src_path = 1, .src_path = mir_path_index(ctx->arena, mir_path_local(zip_locals[si]), mir_sym_local(idx_l))
            });
            zip_vals[zip_cnt++] = zv;
        }
    }

    if (is_fold || is_scan) {
        uint32_t fargs[6];
        uint32_t fc = 0;
        fargs[fc++] = acc_l;
        fargs[fc++] = cur_val;
        for (uint32_t z = 0; z < zip_cnt; ++z) fargs[fc++] = zip_vals[z];
        uint32_t next_acc = inline_pipeline_lambda(ctx, lam, fargs, fc, acc_ty, line);
        if (next_acc == MIR_NO_LOCAL) { *out_local = MIR_NO_LOCAL; return 1; }
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(acc_l),
                .has_src_path = 1, .src_path = mir_path_local(next_acc), .has_dst_overwrite = 1
            });
            if (is_scan) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1,
                    .dst_path = mir_path_index(ctx->arena, mir_path_local(scan_out_l), mir_sym_local(idx_l)),
                    .has_src_path = 1, .src_path = mir_path_local(acc_l)
                });
            }
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = step };
        }
    } else {
        uint32_t pargs[5];
        uint32_t pc = 0;
        pargs[pc++] = cur_val;
        for (uint32_t z = 0; z < zip_cnt; ++z) pargs[pc++] = zip_vals[z];
        uint32_t pv = inline_pipeline_lambda(ctx, lam, pargs, pc, boolt, line);
        if (pv == MIR_NO_LOCAL) { *out_local = MIR_NO_LOCAL; return 1; }
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            uint32_t short_bb = mir_add_block(ctx->mod, ctx->fn, "pipe_short");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = pv,
                .target = is_all ? step : short_bb,
                .else_target = is_all ? short_bb : step
            };
            ctx->cur_bb = short_bb;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_BOOL, .line = line, .dst_local = acc_l, .int_imm = is_all ? 0 : 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = exit_bb };
        }
    }

    ctx->cur_bb = step;
    uint32_t one = new_temp(ctx, i64t, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_INT, .line = line, .dst_local = one, .int_imm = 1
    });
    uint32_t nxt = new_temp(ctx, i64t, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CHECKED_BINOP, .sub_op = MIR_BIN_ADD, .line = line, .dst_local = nxt,
        .has_src_path = 1, .src_path = mir_path_local(idx_l),
        .has_src2_path = 1, .src2_path = mir_path_local(one)
    });
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
        .has_dst_path = 1, .dst_path = mir_path_local(idx_l),
        .has_src_path = 1, .src_path = mir_path_local(nxt), .has_dst_overwrite = 1
    });
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };

    ctx->cur_bb = exit_bb;
    *out_local = is_scan ? scan_out_l : acc_l;
    return 1;
}
