#include "mir_build_internal.h"

void lower_stmt_impl(BuildCtx *ctx, ASTNode *n) {
    if (!n) return;
    uint32_t line = resolve_src_line(n->line);
    switch (n->type) {
    case NODE_BLOCK: {
        LocalBind *saved = ctx->binds;
        ErrDeferEntry *saved_ed = ctx->errdefers;
        DeferEntry *saved_d = ctx->defers;
        uint32_t depth = ++ctx->scope_depth;
        for (ASTNode *s = n->data.block.stmts; s; s = s->next) {
            lower_stmt(ctx, s);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind != MIR_TERM_NONE) {
                if (s->next) {
                    still_diag_warn_node(STILL_W_UNREACHABLE, ctx->mod->source_file,
                                         s->next, "unreachable statement");
                }
                break;
            }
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
        break;
    }
    case NODE_DEFER: {
        DeferEntry *e = arena_alloc(ctx->arena, sizeof(*e));
        e->stmt = n->data.defer.stmt;
        e->scope_depth = ctx->scope_depth;
        e->captures = NULL;
        for (ASTNode *cap = n->data.defer.captures; cap; cap = cap->next) {
            const char *cname = (cap->type == NODE_VAR_DECL) ? cap->data.var_decl.name
                                : ((cap->type == NODE_VAR_REF) ? cap->data.var_ref.name : NULL);
            if (!cname) continue;
            uint32_t src_id = lookup_or_bind_global(ctx, cname, line);
            if (src_id == MIR_NO_LOCAL) continue;
            MirType *ct = ctx->fn->locals[src_id].type;
            uint32_t snap = new_temp(ctx, ct, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_COPY, .line = line, .dst_local = snap,
                .has_src_path = 1, .src_path = mir_path_local(src_id)
            });
            DeferCapture *dc = arena_alloc(ctx->arena, sizeof(*dc));
            dc->name = arena_strdup(ctx->arena, cname);
            dc->snap_local = snap;
            dc->next = e->captures;
            e->captures = dc;
        }
        e->next = ctx->defers;
        ctx->defers = e;
        break;
    }
    case NODE_ERRDEFER: {
        ErrDeferEntry *e = arena_alloc(ctx->arena, sizeof(*e));
        e->stmt = n->data.errdefer.stmt;
        e->scope_depth = ctx->scope_depth;
        e->next = ctx->errdefers;
        ctx->errdefers = e;
        break;
    }
    case NODE_WITH_MUT: {
        LocalBind *saved = ctx->binds;
        ErrDeferEntry *saved_ed = ctx->errdefers;
        DeferEntry *saved_d = ctx->defers;
        uint32_t depth = ++ctx->scope_depth;
        ASTNode *pe = n->data.with_mut.expr;
        int is_pair = 0;
        ASTNode *pair_arr = NULL, *pair_i = NULL, *pair_j = NULL;
        if (pe && pe->type == NODE_CALL && pe->data.call.callee) {
            if (pe->data.call.callee->type == NODE_MEMBER_ACCESS &&
                pe->data.call.callee->data.member_access.member &&
                !strcmp(pe->data.call.callee->data.member_access.member, "pair") &&
                pe->data.call.args && pe->data.call.args->next) {
                is_pair = 1;
                pair_arr = pe->data.call.callee->data.member_access.object;
                pair_i = pe->data.call.args;
                pair_j = pe->data.call.args->next;
            } else if (pe->data.call.callee->type == NODE_VAR_REF &&
                       pe->data.call.callee->data.var_ref.name &&
                       pe->data.call.args && pe->data.call.args->next &&
                       pe->data.call.args->next->next) {
                const char *mn = pe->data.call.callee->data.var_ref.name;
                size_t ml = strlen(mn);
                if (ml >= 5 && !strcmp(mn + ml - 5, "_pair")) {
                    is_pair = 1;
                    pair_arr = pe->data.call.args;
                    pair_i = pe->data.call.args->next;
                    pair_j = pe->data.call.args->next->next;
                }
            }
        }
        if (is_pair) {
            MirPath ap;
            if (!lower_path(ctx, pair_arr, &ap)) {
                uint32_t ao = lower_expr(ctx, pair_arr);
                ap = mir_path_local(ao != MIR_NO_LOCAL ? ao : 0);
            }
            uint32_t il = lower_expr(ctx, pair_i);
            uint32_t jl = lower_expr(ctx, pair_j);
            MirType *elem_ty = ap.root_local < ctx->fn->local_count && ctx->fn->locals[ap.root_local].type
                                   ? ctx->fn->locals[ap.root_local].type->inner
                                   : mir_type_prim(ctx->mod, MIR_TY_I32);
            MirType *bt = mir_type_view_ref(ctx->mod, MIR_ORIGIN_MUT, elem_ty ? elem_ty : mir_type_prim(ctx->mod, MIR_TY_I32));
            uint32_t bid = mir_add_local(ctx->mod, ctx->fn, n->data.with_mut.name, bt, 0, MIR_MODE_MUT, (int)line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_MUT_PAIR, .line = line, .dst_local = bid,
                .has_src_path = 1, .src_path = ap,
                .has_src2_path = (il != MIR_NO_LOCAL), .src2_path = mir_path_local(il != MIR_NO_LOCAL ? il : 0),
                .int_imm = (int64_t)(jl != MIR_NO_LOCAL ? jl : 0),
                .is_scoped_suspend = 1
            });
            bind_local(ctx, n->data.with_mut.name, bid);
        } else {
            MirPath mp;
            if (!lower_path(ctx, pe, &mp)) {
                uint32_t obj = lower_expr(ctx, pe);
                mp = mir_path_local(obj != MIR_NO_LOCAL ? obj : 0);
            }
            MirType *mt = mir_path_type(ctx, &mp);
            if (!mt) mt = mir_type_prim(ctx->mod, MIR_TY_I32);
            uint32_t bid = mir_add_local(ctx->mod, ctx->fn, n->data.with_mut.name, mt, 0, MIR_MODE_MUT, (int)line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = bid,
                .has_src_path = 1, .src_path = mp,
                .is_scoped_suspend = 1
            });
            bind_local(ctx, n->data.with_mut.name, bid);
        }
        lower_stmt(ctx, n->data.with_mut.body);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            emit_defers_down_to(ctx, depth);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                emit_scope_drops_down_to(ctx, depth, line);
        }
        ctx->scope_depth--;
        ctx->binds = saved;
        ctx->errdefers = saved_ed;
        ctx->defers = saved_d;
        break;
    }
    case NODE_TASKS: {
        LocalBind *saved = ctx->binds;
        ErrDeferEntry *saved_ed = ctx->errdefers;
        DeferEntry *saved_d = ctx->defers;
        TaskScopeEntry *saved_ts = ctx->task_scopes;
        uint32_t depth = ++ctx->scope_depth;
        uint32_t sc_id = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_RAW_PTR), line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_TASK_SCOPE_BEGIN, .line = line, .dst_local = sc_id,
            .int_imm = (int64_t)n->data.tasks.stack_bytes
        });
        TaskScopeEntry *te = arena_alloc(ctx->arena, sizeof(*te));
        te->scope_local = sc_id;
        te->scope_depth = depth;
        te->line = line;
        te->is_parallel = n->data.tasks.is_parallel;
        te->next = ctx->task_scopes;
        ctx->task_scopes = te;

        ASTNode *body = n->data.tasks.body;
        ASTNode *stmts = (body && body->type == NODE_BLOCK) ? body->data.block.stmts : body;
        for (ASTNode *s = stmts; s; s = s->next) {
            if (n->data.tasks.is_parallel && s->type == NODE_CALL) {
                ASTNode go_wrap = { .type = NODE_GO, .line = s->line, .column = s->column };
                go_wrap.data.go_stmt.call = s;
                lower_stmt(ctx, &go_wrap);
            } else {
                lower_stmt(ctx, s);
            }
            if (ctx->fn->blocks[ctx->cur_bb].term.kind != MIR_TERM_NONE) break;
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
        ctx->task_scopes = saved_ts;
        break;
    }
    case NODE_GO: {
        if (!ctx->task_scopes) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "detached `go` thread spawn is forbidden; wrap inside `tasks { ... }` or `parallel { ... }`");
            break;
        }
        ASTNode *ce = n->data.go_stmt.call;
        if (!ce || ce->type != NODE_CALL || !ce->data.call.callee ||
            ce->data.call.callee->type != NODE_VAR_REF ||
            !ce->data.call.callee->data.var_ref.name) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "`go` / `parallel` task spawn requires a direct function call");
            break;
        }
        const char *cname = ce->data.call.callee->data.var_ref.name;
        uint32_t argc = 0;
        for (ASTNode *a = ce->data.call.args; a; a = a->next) argc++;
        MirType **arg_tys = argc ? arena_alloc(ctx->arena, sizeof(*arg_tys) * argc) : NULL;
        ASTNode **arg_nodes = argc ? arena_alloc(ctx->arena, sizeof(*arg_nodes) * argc) : NULL;
        uint32_t ai = 0;
        for (ASTNode *a = ce->data.call.args; a; a = a->next, ++ai) {
            arg_nodes[ai] = a;
            arg_tys[ai] = deduce_ast_type(ctx, a, resolve_src_line(a->line ? a->line : n->line));
        }
        const MirFunc *target = resolve_overload(ctx, cname, argc, arg_tys, arg_nodes);
        if (!target) target = mir_find_func(ctx->mod, cname);
        if (!target || target->is_extern) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "task spawn target must be a known Whisky function (no extern/unknown targets)");
            break;
        }
        if (target->ret_type && target->ret_type->kind != MIR_TY_VOID &&
            target->ret_type->kind != MIR_TY_I32 && target->ret_type->kind != MIR_TY_RESULT) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "spawned task function must return void, i32, or result");
            break;
        }
        MirCallArg *margs = argc ? arena_alloc(ctx->arena, sizeof(*margs) * argc) : NULL;
        for (uint32_t i = 0; i < argc; ++i) {
            ASTNode *a = arg_nodes[i];
            MirAccessMode mode = (i < target->param_count) ? target->params[i].mode : MIR_MODE_READ;
            if (a->arg_mode == 2) mode = MIR_MODE_MUT;
            else if (a->arg_mode == 3) mode = MIR_MODE_TAKE;
            else if (a->arg_mode == 4) mode = MIR_MODE_OUT;
            MirPath ap;
            if (!lower_path(ctx, a, &ap)) {
                uint32_t tmp = lower_expr_as(ctx, a, (i < target->param_count) ? target->params[i].type : NULL);
                ap = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
            }
            margs[i] = (MirCallArg){ .mode = mode, .path = ap };
        }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_TASK_SPAWN, .line = line, .dst_local = MIR_NO_LOCAL,
            .callee_name = target->name,
            .has_src_path = 1, .src_path = mir_path_local(ctx->task_scopes->scope_local),
            .args = margs, .arg_count = argc
        });
        break;
    }
    case NODE_CONST_DECL:
    case NODE_VAR_DECL: {
        if (n->data.var_decl.is_orbit) {
            LocalBind *scope = ctx->binds;
            bind_local(ctx, n->data.var_decl.name, MIR_NO_LOCAL);
            ctx->binds->orbit = n;
            ctx->binds->orbit_scope = scope;
            check_orbit_declaration(ctx, ctx->binds, line);
            break;
        }
        int is_const = (n->type == NODE_CONST_DECL) || n->data.var_decl.is_const;
        int is_ghost = n->data.var_decl.is_ghost;
        int saved_ghost = ctx->mod->emitting_ghost;
        if (is_ghost) ctx->mod->emitting_ghost = 1;
        MirType *decl_ty = n->data_type ? lower_type(ctx, n->data_type, line) : NULL;
        uint32_t val = MIR_NO_LOCAL;
        if (n->data.var_decl.init) {
            val = lower_expr_as(ctx, n->data.var_decl.init, decl_ty);
            if (!decl_ty && val != MIR_NO_LOCAL && val < ctx->fn->local_count && ctx->fn->locals[val].type)
                decl_ty = ctx->fn->locals[val].type;
        }
        if (!decl_ty) decl_ty = mir_type_prim(ctx->mod, MIR_TY_I32);
        if (is_ghost && !mir_type_is_copy(ctx->mod, decl_ty)) {
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                   "`ghost` bindings must have a Copy value type so proof erasure cannot affect ownership or drops");
        }
        check_opaque_value_type(ctx, decl_ty, line);
        if (decl_ty->kind == MIR_TY_CALLBACK) {
            if (!validate_callback_type(ctx->mod, decl_ty)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "callback signatures require C scalars, C pointers, callbacks or complete @c_layout records");
            }
            if (val != MIR_NO_LOCAL && ctx->fn->locals[val].type &&
                ctx->fn->locals[val].type->kind == MIR_TY_CALLBACK &&
                !mir_types_equal(decl_ty, ctx->fn->locals[val].type)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "callback values require matching signatures");
            }
        }
        uint32_t id = mir_add_local(ctx->mod, ctx->fn, n->data.var_decl.name, decl_ty, 0,
                                    MIR_MODE_COPY, (int)line);
        if (n->data_type && n->data_type->refinement_name)
            ctx->fn->locals[id].refinement_name = arena_strdup(ctx->arena, n->data_type->refinement_name);
        ctx->fn->locals[id].is_const = is_const;
        ctx->fn->locals[id].is_ghost = is_ghost;
        if (val != MIR_NO_LOCAL) {
            MirType *vt = ctx->fn->locals[val].type;
            /* Reject implicit copy/move of non-Copy owned values from bare lvalues without `move(...)`. */
            if (n->data.var_decl.init &&
                (n->data.var_decl.init->type == NODE_VAR_REF ||
                 n->data.var_decl.init->type == NODE_MEMBER_ACCESS) &&
                !mir_type_is_copy(ctx->mod, decl_ty) &&
                !mir_type_is_view(ctx->mod, decl_ty) &&
                decl_ty->kind != MIR_TY_VIEW_SLICE) {
                mir_record_build_error(ctx->mod, MIR_ERR_OWNERSHIP, line, ctx->fn->name,
                                       "cannot copy non-Copy owned value; use explicit `move(...)` to transfer ownership");
            }
            /* Handle array/Vec -> slice coercion on `[]T s = arr;` */
            if (decl_ty->kind == MIR_TY_VIEW_SLICE && vt &&
                (vt->kind == MIR_TY_ARRAY || vt->kind == MIR_TY_VEC)) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_SUBVIEW, .line = line, .dst_local = id,
                    .has_src_path = 1, .src_path = mir_path_local(val)
                });
            } else {
                MirInst st = {
                    .op = mir_type_is_copy(ctx->mod, decl_ty) ? MIR_OP_COPY : MIR_OP_MOVE,
                    .line = line, .dst_local = id,
                    .has_src_path = 1, .src_path = mir_path_local(val)
                };
                if (val == id || n->data.var_decl.init->type == NODE_LITERAL)
                    st.op = MIR_OP_COPY;
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, st);
            }
        }
        bind_local(ctx, n->data.var_decl.name, id);
        ctx->mod->emitting_ghost = saved_ghost;
        break;
    }
    case NODE_ASSIGN: {
        ASTNode *target = n->data.assign.target;
        if (target->type == NODE_INDEX && target->data.index.setter_name) {
            lower_index_assignment(ctx, target, n->data.assign.value, line);
            break;
        }
        MirPath dst;
        int has_dst = lower_path(ctx, n->data.assign.target, &dst);
        if (!has_dst) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "invalid assignment target");
            break;
        }
        if (dst.root_local < ctx->fn->local_count && ctx->fn->locals[dst.root_local].is_const) {
            char msg[256];
            snprintf(msg, sizeof(msg), "cannot assign to immutable `const` binding '%s'",
                     ctx->fn->locals[dst.root_local].name);
            mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name, msg);
            break;
        }
        MirType *dst_ty = mir_path_type(ctx, &dst);
        check_union_access(ctx, &dst, line);
        const ASTNode *saved_place = ctx->evaluated_place;
        MirPath saved_path = ctx->evaluated_path;
        int saved_ghost_a = ctx->mod->emitting_ghost;
        if (dst.root_local < ctx->fn->local_count && ctx->fn->locals[dst.root_local].is_ghost)
            ctx->mod->emitting_ghost = 1;
        ctx->evaluated_place = n->data.assign.target;
        ctx->evaluated_path = dst;
        uint32_t val = lower_expr_as(ctx, n->data.assign.value, dst_ty);
        ctx->evaluated_place = saved_place;
        ctx->evaluated_path = saved_path;
        if (val != MIR_NO_LOCAL) {
            if (n->data.assign.value &&
                (n->data.assign.value->type == NODE_VAR_REF ||
                 n->data.assign.value->type == NODE_MEMBER_ACCESS) &&
                dst_ty && !mir_type_is_copy(ctx->mod, dst_ty) &&
                !mir_type_is_view(ctx->mod, dst_ty) &&
                dst_ty->kind != MIR_TY_VIEW_SLICE) {
                mir_record_build_error(ctx->mod, MIR_ERR_OWNERSHIP, line, ctx->fn->name,
                                       "cannot copy non-Copy owned value; use explicit `move(...)` to transfer ownership");
            }
            int is_glob_write = (dst.root_local < ctx->fn->local_count &&
                                 ctx->fn->locals[dst.root_local].is_global);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = is_glob_write ? MIR_OP_GLOBAL_STORE
                                    : ((dst.proj_count > 0) ? MIR_OP_REINIT : MIR_OP_STORE),
                .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = dst,
                .has_src_path = 1, .src_path = mir_path_local(val),
                .has_dst_overwrite = (dst.proj_count == 0),
                .is_unchecked = ctx->in_unchecked
            });
        }
        ctx->mod->emitting_ghost = saved_ghost_a;
        break;
    }
    case NODE_RETURN: {
        int is_err_ret = 0;
        if (n->data.ret_stmt.expr && n->data.ret_stmt.expr->type == NODE_CALL &&
            n->data.ret_stmt.expr->data.call.callee &&
            n->data.ret_stmt.expr->data.call.callee->type == NODE_VAR_REF) {
            const char *rn = n->data.ret_stmt.expr->data.call.callee->data.var_ref.name;
            if (rn && (!strcmp(rn, "Err") || !strcmp(rn, "fault") || !strcmp(rn, "Fault") ||
                       (!strcmp(rn, "err") && ctx->fn->ret_type->kind == MIR_TY_RESULT)))
                is_err_ret = 1;
        }
        /* Evaluate return value BEFORE running defers (matches C/Whisky return-then-defer order!),
         * EXCEPT errdefer runs BEFORE evaluating the Err(...) return so rollback happens before exit! */
        if (is_err_ret) emit_errdefers_lifo(ctx);
        MirTerm t = { .kind = is_err_ret ? MIR_TERM_FAULT_RET : MIR_TERM_RET,
                      .line = line, .col = ctx->mod->cur_build_col };
        if (n->data.ret_stmt.expr) {
            MirPath rp;
            if (!is_err_ret && !ctx->defers && lower_path(ctx, n->data.ret_stmt.expr, &rp) && rp.proj_count > 0 &&
                mir_type_contains_owner(ctx->mod, mir_path_type(ctx, &rp))) {
                t.has_ret_path = 1;
                t.ret_path = rp;
            } else {
                uint32_t v = lower_expr_as(ctx, n->data.ret_stmt.expr, ctx->fn->ret_type);
                if (v != MIR_NO_LOCAL) {
                    if (ctx->defers) {
                        /* Copy return value to a fresh temp so defers mutating locals cannot clobber it! */
                        MirType *rvt = ctx->fn->locals[v].type ? ctx->fn->locals[v].type : ctx->fn->ret_type;
                        uint32_t rtmp = new_temp(ctx, rvt, line);
                        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                            .op = mir_type_is_copy(ctx->mod, rvt) ? MIR_OP_COPY : MIR_OP_MOVE,
                            .line = line, .dst_local = rtmp,
                            .has_src_path = 1, .src_path = mir_path_local(v)
                        });
                        v = rtmp;
                    }
                    t.has_ret_path = 1;
                    t.ret_path = mir_path_local(v);
                }
            }
        }
        emit_defers_down_to(ctx, 0);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = t;
        break;
    }
    case NODE_IF: {
        uint32_t cond_raw = lower_expr(ctx, n->data.if_stmt.cond);
        uint32_t cond = ensure_bool(ctx, cond_raw, line);
        int neg = 0;
        MirFact *then_fact = extract_cond_fact(ctx, n->data.if_stmt.cond, &neg);
        uint32_t then_bb = mir_add_block(ctx->mod, ctx->fn, "if_then");
        uint32_t else_bb = n->data.if_stmt.else_block ? mir_add_block(ctx->mod, ctx->fn, "if_else") : 0;
        uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "if_merge");
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line,
            .cond_local = cond,
            .target = then_bb,
            .else_target = n->data.if_stmt.else_block ? else_bb : merge_bb,
            .then_fact = then_fact
        };
        ctx->cur_bb = then_bb;
        lower_scoped_stmt(ctx, n->data.if_stmt.then_block);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        if (n->data.if_stmt.else_block) {
            ctx->cur_bb = else_bb;
            lower_scoped_stmt(ctx, n->data.if_stmt.else_block);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
        }
        ctx->cur_bb = merge_bb;
        break;
    }
    case NODE_WHILE: {
        uint32_t hdr = mir_add_block(ctx->mod, ctx->fn, "while_hdr");
        uint32_t body = mir_add_block(ctx->mod, ctx->fn, "while_body");
        uint32_t exit_bb = mir_add_block(ctx->mod, ctx->fn, "while_exit");
        if (n->data.while_stmt.invariant_expr)
            ctx->fn->blocks[hdr].loop_invariant_expr =
                arena_strdup(ctx->arena, n->data.while_stmt.invariant_expr);
        if (n->data.while_stmt.decreases_expr)
            ctx->fn->blocks[hdr].loop_decreases_expr =
                arena_strdup(ctx->arena, n->data.while_stmt.decreases_expr);
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        ctx->cur_bb = hdr;
        uint32_t cond_raw = lower_expr(ctx, n->data.while_stmt.cond);
        uint32_t cond = ensure_bool(ctx, cond_raw, line);
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line,
            .cond_local = cond, .target = body, .else_target = exit_bb
        };
        int old_loop = ctx->has_loop;
        uint32_t old_b = ctx->break_bb, old_c = ctx->continue_bb, old_ld = ctx->loop_scope_depth;
        ctx->has_loop = 1; ctx->break_bb = exit_bb; ctx->continue_bb = hdr;
        ctx->loop_scope_depth = ctx->scope_depth + 1;
        ctx->cur_bb = body;
        lower_stmt(ctx, n->data.while_stmt.body);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        ctx->has_loop = old_loop; ctx->break_bb = old_b; ctx->continue_bb = old_c;
        ctx->loop_scope_depth = old_ld;
        ctx->cur_bb = exit_bb;
        break;
    }
    case NODE_FOR: {
        LocalBind *saved = ctx->binds;
        DeferEntry *saved_d = ctx->defers;
        uint32_t depth = ++ctx->scope_depth;
        for (ASTNode *init = n->data.for_stmt.init; init; init = init->next) lower_stmt(ctx, init);
        const char *ind_name = NULL;
        if (n->data.for_stmt.init && !n->data.for_stmt.init->next &&
            n->data.for_stmt.init->type == NODE_VAR_DECL &&
            n->data.for_stmt.cond && n->data.for_stmt.cond->type == NODE_BINARY_OP &&
            n->data.for_stmt.cond->data.bin_op.left &&
            n->data.for_stmt.cond->data.bin_op.left->type == NODE_VAR_REF &&
            n->data.for_stmt.step && n->data.for_stmt.step->type == NODE_ASSIGN &&
            n->data.for_stmt.step->data.assign.target &&
            n->data.for_stmt.step->data.assign.target->type == NODE_VAR_REF &&
            n->data.for_stmt.step->data.assign.value &&
            n->data.for_stmt.step->data.assign.value->type == NODE_BINARY_OP &&
            n->data.for_stmt.step->data.assign.value->data.bin_op.right &&
            n->data.for_stmt.step->data.assign.value->data.bin_op.right->type == NODE_LITERAL &&
            n->data.for_stmt.step->data.assign.value->data.bin_op.right->data.literal.i64_val > 0 &&
            (((n->data.for_stmt.cond->data.bin_op.op == TOK_LANGLE ||
               n->data.for_stmt.cond->data.bin_op.op == TOK_LEQ) &&
              n->data.for_stmt.step->data.assign.value->data.bin_op.op == TOK_PLUS) ||
             ((n->data.for_stmt.cond->data.bin_op.op == TOK_RANGLE ||
               n->data.for_stmt.cond->data.bin_op.op == TOK_REQ) &&
              n->data.for_stmt.step->data.assign.value->data.bin_op.op == TOK_MINUS))) {
            const char *cand = n->data.for_stmt.init->data.var_decl.name;
            if (!strcmp(cand, n->data.for_stmt.cond->data.bin_op.left->data.var_ref.name) &&
                !strcmp(cand, n->data.for_stmt.step->data.assign.target->data.var_ref.name) &&
                !node_writes_var(n->data.for_stmt.body, cand)) {
                ind_name = cand;
            }
        }
        uint32_t hdr = mir_add_block(ctx->mod, ctx->fn, "for_hdr");
        uint32_t body = mir_add_block(ctx->mod, ctx->fn, "for_body");
        uint32_t step = mir_add_block(ctx->mod, ctx->fn, "for_step");
        uint32_t exit_bb = mir_add_block(ctx->mod, ctx->fn, "for_exit");
        if (n->data.for_stmt.invariant_expr)
            ctx->fn->blocks[hdr].loop_invariant_expr =
                arena_strdup(ctx->arena, n->data.for_stmt.invariant_expr);
        if (n->data.for_stmt.decreases_expr)
            ctx->fn->blocks[hdr].loop_decreases_expr =
                arena_strdup(ctx->arena, n->data.for_stmt.decreases_expr);
        if (ind_name) {
            uint32_t ind_id = lookup_local(ctx, ind_name);
            if (ind_id != MIR_NO_LOCAL)
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_LOOP_INDEX, .line = line, .dst_local = ind_id
                });
        }
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        ctx->cur_bb = hdr;
        if (n->data.for_stmt.cond) {
            uint32_t cond_raw = lower_expr(ctx, n->data.for_stmt.cond);
            uint32_t cond = ensure_bool(ctx, cond_raw, line);
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line,
                .cond_local = cond, .target = body, .else_target = exit_bb
            };
        } else {
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = body };
        }
        int old_loop = ctx->has_loop;
        uint32_t old_b = ctx->break_bb, old_c = ctx->continue_bb, old_ld = ctx->loop_scope_depth;
        ctx->has_loop = 1; ctx->break_bb = exit_bb; ctx->continue_bb = step;
        ctx->loop_scope_depth = ctx->scope_depth + 1;
        ctx->cur_bb = body;
        lower_stmt(ctx, n->data.for_stmt.body);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = step };
        ctx->cur_bb = step;
        if (n->data.for_stmt.step) lower_stmt(ctx, n->data.for_stmt.step);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        ctx->has_loop = old_loop; ctx->break_bb = old_b; ctx->continue_bb = old_c;
        ctx->loop_scope_depth = old_ld;
        ctx->cur_bb = exit_bb;
        emit_defers_down_to(ctx, depth);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            emit_scope_drops_down_to(ctx, depth, line);
        ctx->scope_depth--;
        ctx->binds = saved;
        ctx->defers = saved_d;
        break;
    }
    case NODE_MATCH:
        (void)lower_match_common(ctx, n, NULL, 0);
        break;
    case NODE_SWITCH: {
        uint32_t sv = lower_expr(ctx, n->data.switch_stmt.value);
        MirType *sv_ty = (sv != MIR_NO_LOCAL && ctx->fn->locals[sv].type)
                             ? ctx->fn->locals[sv].type : mir_type_prim(ctx->mod, MIR_TY_I32);
        uint32_t merge_bb = mir_add_block(ctx->mod, ctx->fn, "sw_merge");
        uint32_t case_cnt = 0;
        for (ASTNode *cs = n->data.switch_stmt.cases; cs; cs = cs->next) case_cnt++;
        if (case_cnt == 0) {
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = merge_bb };
            ctx->cur_bb = merge_bb;
            break;
        }
        uint32_t *case_bbs = arena_alloc(ctx->arena, sizeof(*case_bbs) * case_cnt);
        ASTNode **case_nodes = arena_alloc(ctx->arena, sizeof(*case_nodes) * case_cnt);
        int default_idx = -1;
        {
            uint32_t ci = 0;
            for (ASTNode *cs = n->data.switch_stmt.cases; cs; cs = cs->next, ++ci) {
                case_bbs[ci] = mir_add_block(ctx->mod, ctx->fn, "sw_case");
                case_nodes[ci] = cs;
                if (!cs->data.case_stmt.expr) default_idx = (int)ci;
            }
        }
        /* Dispatch chain: test each non-default case against sv; fall back to default or merge_bb. */
        uint32_t dispatch_bb = ctx->cur_bb;
        for (uint32_t ci = 0; ci < case_cnt; ++ci) {
            if (!case_nodes[ci]->data.case_stmt.expr) continue;
            ctx->cur_bb = dispatch_bb;
            uint32_t cv = lower_expr_as(ctx, case_nodes[ci]->data.case_stmt.expr, sv_ty);
            uint32_t eq = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_EQ, .line = line, .dst_local = eq,
                .has_src_path = 1, .src_path = mir_path_local(sv != MIR_NO_LOCAL ? sv : 0),
                .has_src2_path = 1, .src2_path = mir_path_local(cv != MIR_NO_LOCAL ? cv : 0)
            });
            uint32_t next_bb = mir_add_block(ctx->mod, ctx->fn, "sw_next");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = eq,
                .target = case_bbs[ci], .else_target = next_bb
            };
            dispatch_bb = next_bb;
        }
        ctx->fn->blocks[dispatch_bb].term = (MirTerm){
            .kind = MIR_TERM_BR, .line = line,
            .target = (default_idx >= 0) ? case_bbs[default_idx] : merge_bb
        };
        /* Lower each case body (C-style fallthrough into next case if no break/return!). */
        int old_loop = ctx->has_loop;
        uint32_t old_b = ctx->break_bb, old_ld = ctx->loop_scope_depth;
        ctx->has_loop = 1; ctx->break_bb = merge_bb; ctx->loop_scope_depth = ctx->scope_depth + 1;
        for (uint32_t ci = 0; ci < case_cnt; ++ci) {
            ctx->cur_bb = case_bbs[ci];
            for (ASTNode *st = case_nodes[ci]->data.case_stmt.body; st; st = st->next) {
                lower_stmt(ctx, st);
                if (ctx->fn->blocks[ctx->cur_bb].term.kind != MIR_TERM_NONE) break;
            }
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
                uint32_t fall = (ci + 1 < case_cnt) ? case_bbs[ci + 1] : merge_bb;
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = fall };
            }
        }
        ctx->has_loop = old_loop; ctx->break_bb = old_b; ctx->loop_scope_depth = old_ld;
        ctx->cur_bb = merge_bb;
        break;
    }
    case NODE_BATCH: {
        ASTNode *col_ast = n->data.batch.collection;
        LocalBind *saved = ctx->binds;
        DeferEntry *saved_d = ctx->defers;
        uint32_t depth = ++ctx->scope_depth;
        if (col_ast && col_ast->type == NODE_RANGE) {
            /* `for (let x : lo..hi)` or `lo..=hi` */
            uint32_t lo = col_ast->data.range.left ? lower_expr(ctx, col_ast->data.range.left) : MIR_NO_LOCAL;
            MirType *rty = (lo != MIR_NO_LOCAL && ctx->fn->locals[lo].type)
                               ? ctx->fn->locals[lo].type : mir_type_prim(ctx->mod, MIR_TY_I32);
            uint32_t hi = col_ast->data.range.right ? lower_expr_as(ctx, col_ast->data.range.right, rty) : MIR_NO_LOCAL;
            if (lo == MIR_NO_LOCAL) {
                if (hi != MIR_NO_LOCAL && ctx->fn->locals[hi].type) rty = ctx->fn->locals[hi].type;
                lo = new_temp(ctx, rty, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CONST_INT, .line = line, .dst_local = lo, .int_imm = 0
                });
            }
            uint32_t it = mir_add_local(ctx->mod, ctx->fn, n->data.batch.iterator_var ? n->data.batch.iterator_var : "_it",
                                        rty, 0, MIR_MODE_COPY, (int)line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_COPY, .line = line, .dst_local = it,
                .has_src_path = 1, .src_path = mir_path_local(lo)
            });
            bind_local(ctx, ctx->fn->locals[it].name, it);
            uint32_t hdr = mir_add_block(ctx->mod, ctx->fn, "rng_hdr");
            uint32_t body = mir_add_block(ctx->mod, ctx->fn, "rng_body");
            uint32_t step = mir_add_block(ctx->mod, ctx->fn, "rng_step");
            uint32_t exit_bb = mir_add_block(ctx->mod, ctx->fn, "rng_exit");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
            ctx->cur_bb = hdr;
            uint32_t cond = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP,
                .sub_op = col_ast->data.range.is_inclusive ? MIR_CMP_LE : MIR_CMP_LT,
                .line = line, .dst_local = cond,
                .has_src_path = 1, .src_path = mir_path_local(it),
                .has_src2_path = 1, .src2_path = mir_path_local(hi != MIR_NO_LOCAL ? hi : it)
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond, .target = body, .else_target = exit_bb
            };
            int old_loop = ctx->has_loop;
            uint32_t old_b = ctx->break_bb, old_c = ctx->continue_bb, old_ld = ctx->loop_scope_depth;
            ctx->has_loop = 1; ctx->break_bb = exit_bb; ctx->continue_bb = step;
            ctx->loop_scope_depth = ctx->scope_depth + 1;
            ctx->cur_bb = body;
            lower_stmt(ctx, n->data.batch.body);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = step };
            ctx->cur_bb = step;
            uint32_t one = new_temp(ctx, rty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_INT, .line = line, .dst_local = one, .int_imm = 1
            });
            uint32_t nxt = new_temp(ctx, rty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_WRAP_BINOP, .sub_op = MIR_BIN_ADD, .line = line, .dst_local = nxt,
                .has_src_path = 1, .src_path = mir_path_local(it),
                .has_src2_path = 1, .src2_path = mir_path_local(one)
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(it),
                .has_src_path = 1, .src_path = mir_path_local(nxt), .has_dst_overwrite = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
            ctx->has_loop = old_loop; ctx->break_bb = old_b; ctx->continue_bb = old_c;
            ctx->loop_scope_depth = old_ld;
            ctx->cur_bb = exit_bb;
        } else {
            /* `for (let elem : arr_or_slice_or_vec)` */
            MirPath cp;
            if (!lower_path(ctx, col_ast, &cp)) {
                uint32_t cid = lower_expr(ctx, col_ast);
                cp = mir_path_local(cid != MIR_NO_LOCAL ? cid : 0);
            }
            MirType *cty = mir_path_type(ctx, &cp);
            MirType *unw = (cty && cty->kind == MIR_TY_VIEW_REF && cty->inner) ? cty->inner : cty;
            MirType *ety = (unw && unw->inner) ? unw->inner : mir_type_prim(ctx->mod, MIR_TY_I64);
            MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
            uint32_t len_l = new_temp(ctx, i64t, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_SLICE_LEN, .line = line, .dst_local = len_l,
                .has_src_path = 1, .src_path = cp
            });
            uint32_t idx_l = new_temp(ctx, i64t, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_INT, .line = line, .dst_local = idx_l, .int_imm = 0
            });
            uint32_t hdr = mir_add_block(ctx->mod, ctx->fn, "iter_hdr");
            uint32_t body = mir_add_block(ctx->mod, ctx->fn, "iter_body");
            uint32_t step = mir_add_block(ctx->mod, ctx->fn, "iter_step");
            uint32_t exit_bb = mir_add_block(ctx->mod, ctx->fn, "iter_exit");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
            ctx->cur_bb = hdr;
            uint32_t cond = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_LT, .line = line, .dst_local = cond,
                .has_src_path = 1, .src_path = mir_path_local(idx_l),
                .has_src2_path = 1, .src2_path = mir_path_local(len_l)
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond, .target = body, .else_target = exit_bb
            };
            int old_loop = ctx->has_loop;
            uint32_t old_b = ctx->break_bb, old_c = ctx->continue_bb, old_ld = ctx->loop_scope_depth;
            ctx->has_loop = 1; ctx->break_bb = exit_bb; ctx->continue_bb = step;
            ctx->loop_scope_depth = ctx->scope_depth + 1;
            ctx->cur_bb = body;
            if (n->data.batch.iterator_var) {
                uint32_t el = mir_add_local(ctx->mod, ctx->fn, n->data.batch.iterator_var, ety, 0,
                                            MIR_MODE_COPY, (int)line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = mir_type_is_view(ctx->mod, ety) ? MIR_OP_SUBVIEW : MIR_OP_LOAD,
                    .line = line, .dst_local = el,
                    .has_src_path = 1,
                    .src_path = mir_path_index(ctx->arena, cp, mir_sym_local(idx_l))
                });
                bind_local(ctx, n->data.batch.iterator_var, el);
            }
            lower_stmt(ctx, n->data.batch.body);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = step };
            ctx->cur_bb = step;
            uint32_t one = new_temp(ctx, i64t, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_INT, .line = line, .dst_local = one, .int_imm = 1
            });
            uint32_t nxt = new_temp(ctx, i64t, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_WRAP_BINOP, .sub_op = MIR_BIN_ADD, .line = line, .dst_local = nxt,
                .has_src_path = 1, .src_path = mir_path_local(idx_l),
                .has_src2_path = 1, .src2_path = mir_path_local(one)
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(idx_l),
                .has_src_path = 1, .src_path = mir_path_local(nxt), .has_dst_overwrite = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
            ctx->has_loop = old_loop; ctx->break_bb = old_b; ctx->continue_bb = old_c;
            ctx->loop_scope_depth = old_ld;
            ctx->cur_bb = exit_bb;
        }
        emit_defers_down_to(ctx, depth);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            emit_scope_drops_down_to(ctx, depth, line);
        ctx->scope_depth--;
        ctx->binds = saved;
        ctx->defers = saved_d;
        break;
    }
    case NODE_BREAK:
        if (ctx->has_loop) {
            emit_defers_down_to(ctx, ctx->loop_scope_depth);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
                emit_scope_drops_down_to(ctx, ctx->loop_scope_depth, line);
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = ctx->break_bb };
            }
        }
        break;
    case NODE_CONTINUE:
        if (ctx->has_loop) {
            emit_defers_down_to(ctx, ctx->loop_scope_depth);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
                emit_scope_drops_down_to(ctx, ctx->loop_scope_depth, line);
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = ctx->continue_bb };
            }
        }
        break;
    case NODE_DROP: {
        MirPath p;
        if (lower_path(ctx, n->data.drop.val, &p)) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_DROP, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_src_path = 1, .src_path = p
            });
        }
        break;
    }
    case NODE_ASM:
        ctx->fn->assurance.has_inline_asm = 1;
        ctx->fn->assurance.has_unsafe = 1;
        break;
    case NODE_UNSAFE_BLOCK:
    case NODE_UNCHECKED_BLOCK: {
        int unchecked = n->type == NODE_UNCHECKED_BLOCK;
        if (unchecked && !ctx->in_unsafe && !ctx->fn->is_unsafe) {
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                   "unchecked requires an unsafe block");
            break;
        }
        int prev_unsafe = ctx->in_unsafe, prev_unchecked = ctx->in_unchecked;
        ctx->in_unsafe = 1;
        if (unchecked) ctx->in_unchecked = 1;
        ctx->fn->assurance.has_unsafe = 1;
        ASTNode block = *n;
        block.type = NODE_BLOCK;
        lower_stmt(ctx, &block);
        ctx->in_unsafe = prev_unsafe;
        ctx->in_unchecked = prev_unchecked;
        break;
    }
    case NODE_ALIAS:
        /* Local type alias: register in bm->aliases */
        if (n->data.alias.name && n->data.alias.target_type) {
            AliasEntry *ae = arena_alloc(ctx->arena, sizeof(*ae));
            ae->name = arena_strdup(ctx->arena, n->data.alias.name);
            ae->target = n->data.alias.target_type;
            ae->next = ctx->bm->aliases;
            ctx->bm->aliases = ae;
        }
        break;
    case NODE_STABLE:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "legacy `stable` guard has been removed; use static `unique struct` / `view` / `with (mut ...)`");
        break;
    case NODE_FILTER:
    case NODE_PRESS:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "legacy `filter`/`press` error syntax has been removed; use `result<T, E>` with `match` and `errdefer`");
        break;
    case NODE_SELECT:
    case NODE_SEND:
    case NODE_RECV:
    case NODE_BREW:
    case NODE_SIP:
    case NODE_DRIP:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "legacy coroutine/channel syntax (`drip`/`brew`/`sip`/`select`/`<-`) has been removed; use `thread_send` and OS-thread concurrency");
        break;
    case NODE_SET_LITERAL:
    case NODE_SET_POUR:
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "legacy `set`/`pour` syntax has been removed; use `vec(T)`");
        break;
    default:
        if (n->type == NODE_CALL && n->data.call.is_ghost) {
            int sg = ctx->mod->emitting_ghost;
            ctx->mod->emitting_ghost = 1;
            lower_expr(ctx, n);
            ctx->mod->emitting_ghost = sg;
        } else {
            lower_expr(ctx, n);
        }
        break;
    }
}

