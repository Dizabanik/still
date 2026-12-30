#include "mir_build_internal.h"

void lower_stmt_impl(BuildCtx *ctx, ASTNode *n) {
    if (!n) return;
    uint32_t line = resolve_src_line(n->line);
    if (torch_try_lower_stmt(ctx, n)) return;
    switch (n->type) {
    case NODE_BLOCK: {
        LocalBind *saved = ctx->binds;
        ErrDeferEntry *saved_ed = ctx->errdefers;
        DeferEntry *saved_d = ctx->defers;
        HookGuardEntry *saved_hg = ctx->hook_guards;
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
        if (n->data.block.tail_expr && ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            (void)lower_expr(ctx, n->data.block.tail_expr);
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
        int is_pair = 0, is_entry = 0;
        ASTNode *pair_arr = NULL, *pair_i = NULL, *pair_j = NULL;
        ASTNode *entry_map = NULL, *entry_key = NULL, *entry_def = NULL;
        if (pe && pe->type == NODE_CALL && pe->data.call.callee) {
            if (pe->data.call.callee->type == NODE_MEMBER_ACCESS &&
                pe->data.call.callee->data.member_access.member &&
                !strcmp(pe->data.call.callee->data.member_access.member, "pair") &&
                pe->data.call.args && pe->data.call.args->next) {
                is_pair = 1;
                pair_arr = pe->data.call.callee->data.member_access.object;
                pair_i = pe->data.call.args;
                pair_j = pe->data.call.args->next;
            } else if (pe->data.call.callee->type == NODE_MEMBER_ACCESS &&
                       pe->data.call.callee->data.member_access.member &&
                       !strcmp(pe->data.call.callee->data.member_access.member, "entry") &&
                       pe->data.call.args && pe->data.call.args->next) {
                is_entry = 1;
                entry_map = pe->data.call.callee->data.member_access.object;
                entry_key = pe->data.call.args;
                entry_def = pe->data.call.args->next;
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
                } else if ((ml >= 7 && !strcmp(mn + ml - 7, "__entry")) ||
                           !strcmp(mn, "map_u64_entry_mut") ||
                           !strcmp(mn, "bytes_map_entry_mut") ||
                           !strcmp(mn, "ordered_map_entry_mut")) {
                    is_entry = 1;
                    entry_map = pe->data.call.args;
                    entry_key = pe->data.call.args->next;
                    entry_def = pe->data.call.args->next->next;
                }
            }
        }
        uint32_t entry_map_loan = MIR_NO_LOCAL;
        if (is_entry) {
            MirPath mp;
            if (!lower_path(ctx, entry_map, &mp)) {
                uint32_t mo = lower_expr(ctx, entry_map);
                mp = mir_path_local(mo != MIR_NO_LOCAL ? mo : 0);
            }
            MirType *mt = mir_path_type(ctx, &mp);
            const char *sname = (mt && mt->kind == MIR_TY_STRUCT && mt->name) ? mt->name : "";
            const char *entry_fn = NULL;
            if (!strcmp(sname, "map_u64")) entry_fn = "map_u64_entry_mut";
            else if (!strcmp(sname, "bytes_map")) entry_fn = "bytes_map_entry_mut";
            else if (!strcmp(sname, "ordered_map_u64")) entry_fn = "ordered_map_entry_mut";
            if (!entry_fn || !mir_find_func(ctx->mod, entry_fn)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "with (mut map.entry(key, default) as name) requires map_u64, bytes_map, or ordered_map_u64");
                ctx->scope_depth--;
                ctx->binds = saved;
                ctx->errdefers = saved_ed;
                ctx->defers = saved_d;
                break;
            }
            entry_map_loan = new_temp(ctx, mt, line);
            ctx->fn->locals[entry_map_loan].is_ref_slot = 1;
            ctx->fn->locals[entry_map_loan].param_mode = MIR_MODE_MUT;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = entry_map_loan,
                .has_src_path = 1, .src_path = mp, .is_scoped_suspend = 1
            });
            MirType *u64t = mir_type_prim(ctx->mod, MIR_TY_U64);
            MirType *u64p = arena_alloc(ctx->arena, sizeof(*u64p));
            memset(u64p, 0, sizeof(*u64p));
            u64p->kind = MIR_TY_RAW_PTR;
            u64p->inner = u64t;
            uint32_t k_loc = lower_expr_as(ctx, entry_key,
                                           !strcmp(sname, "bytes_map") ? mir_type_view_slice(ctx->mod, MIR_ORIGIN_READ, mir_type_prim(ctx->mod, MIR_TY_U8)) : u64t);
            uint32_t d_loc = lower_expr_as(ctx, entry_def, u64t);
            uint32_t p_loc = new_temp(ctx, u64p, line);
            MirCallArg *cargs = arena_alloc(ctx->arena, sizeof(*cargs) * 3);
            memset(cargs, 0, sizeof(*cargs) * 3);
            cargs[0].path = mir_path_local(entry_map_loan); cargs[0].mode = MIR_MODE_MUT;
            cargs[1].path = mir_path_local(k_loc != MIR_NO_LOCAL ? k_loc : 0); cargs[1].mode = MIR_MODE_COPY;
            cargs[2].path = mir_path_local(d_loc != MIR_NO_LOCAL ? d_loc : 0); cargs[2].mode = MIR_MODE_COPY;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CALL, .line = line, .dst_local = p_loc,
                .callee_name = entry_fn, .args = cargs, .arg_count = 3
            });
            uint32_t bid = mir_add_local(ctx->mod, ctx->fn, n->data.with_mut.name, u64t, 0, MIR_MODE_MUT, (int)line);
            ctx->fn->locals[bid].is_ref_slot = 1;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = bid,
                .has_src_path = 1, .src_path = mir_path_local(p_loc)
            });
            bind_local(ctx, "", entry_map_loan);
            bind_local(ctx, n->data.with_mut.name, bid);
        } else if (is_pair) {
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
            if (entry_map_loan != MIR_NO_LOCAL) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_END_LOAN, .line = line, .dst_local = entry_map_loan
                });
            }
        }
        ctx->scope_depth--;
        ctx->binds = saved;
        ctx->errdefers = saved_ed;
        ctx->defers = saved_d;
        break;
    }
    case NODE_LOCK: {
        LocalBind *saved = ctx->binds;
        ErrDeferEntry *saved_ed = ctx->errdefers;
        DeferEntry *saved_d = ctx->defers;
        LockGuardEntry *saved_lg = ctx->lock_guards;
        uint32_t depth = ++ctx->scope_depth;
        MirPath mpa;
        if (!lower_path(ctx, n->data.lock_stmt.mutex_a, &mpa)) {
            uint32_t oa = lower_expr(ctx, n->data.lock_stmt.mutex_a);
            mpa = mir_path_local(oa != MIR_NO_LOCAL ? oa : 0);
        }
        MirType *mta = mir_path_type(ctx, &mpa);
        MirStruct *msa = (mta && mta->kind == MIR_TY_STRUCT && mta->name) ? mir_find_struct(ctx->mod, mta->name) : NULL;
        if (!msa || strncmp(msa->name, "wky_mutex$$", 11) != 0 || msa->field_count < 2) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "`lock (...)` requires a mutex<T> value");
            ctx->scope_depth--;
            ctx->binds = saved; ctx->errdefers = saved_ed; ctx->defers = saved_d; ctx->lock_guards = saved_lg;
            break;
        }
        MirType *u64t = mir_type_prim(ctx->mod, MIR_TY_U64);
        MirType *vp = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
        MirType *vt = mir_type_prim(ctx->mod, MIR_TY_VOID);
        uint32_t pa = new_temp(ctx, vp, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_LOAD, .line = line, .dst_local = pa,
            .has_src_path = 1, .src_path = mir_path_field(ctx->arena, mpa, 0)
        });
        (void)u64t;
        uint32_t pb = MIR_NO_LOCAL;
        uint32_t loan_a = new_temp(ctx, mta, line);
        ctx->fn->locals[loan_a].is_ref_slot = 1;
        ctx->fn->locals[loan_a].param_mode = MIR_MODE_MUT;
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = loan_a,
            .has_src_path = 1, .src_path = mpa, .is_scoped_suspend = 1
        });
        uint32_t loan_b = MIR_NO_LOCAL;
        if (n->data.lock_stmt.mutex_b) {
            MirPath mpb;
            if (!lower_path(ctx, n->data.lock_stmt.mutex_b, &mpb)) {
                uint32_t ob = lower_expr(ctx, n->data.lock_stmt.mutex_b);
                mpb = mir_path_local(ob != MIR_NO_LOCAL ? ob : 0);
            }
            MirType *mtb = mir_path_type(ctx, &mpb);
            MirStruct *msb = (mtb && mtb->kind == MIR_TY_STRUCT && mtb->name) ? mir_find_struct(ctx->mod, mtb->name) : NULL;
            if (!msb || strncmp(msb->name, "wky_mutex$$", 11) != 0 || msb->field_count < 2) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "second argument to `lock (...)` requires a mutex<T> value");
                ctx->scope_depth--;
                ctx->binds = saved; ctx->errdefers = saved_ed; ctx->defers = saved_d; ctx->lock_guards = saved_lg;
                break;
            }
            pb = new_temp(ctx, vp, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LOAD, .line = line, .dst_local = pb,
                .has_src_path = 1, .src_path = mir_path_field(ctx->arena, mpb, 0)
            });
            MirType *ptys[2] = { vp, vp };
            ensure_runtime_extern(ctx, "wky_mutex_lock_pair", vt, 2, ptys, line);
            MirCallArg *la = arena_alloc(ctx->arena, sizeof(*la) * 2);
            la[0] = (MirCallArg){ .mode = MIR_MODE_COPY, .path = mir_path_local(pa) };
            la[1] = (MirCallArg){ .mode = MIR_MODE_COPY, .path = mir_path_local(pb) };
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CALL, .line = line, .dst_local = MIR_NO_LOCAL,
                .callee_name = "wky_mutex_lock_pair", .args = la, .arg_count = 2
            });
            loan_b = new_temp(ctx, mtb, line);
            ctx->fn->locals[loan_b].is_ref_slot = 1;
            ctx->fn->locals[loan_b].param_mode = MIR_MODE_MUT;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = loan_b,
                .has_src_path = 1, .src_path = mpb, .is_scoped_suspend = 1
            });
            uint32_t bind_b = mir_add_local(ctx->mod, ctx->fn, n->data.lock_stmt.bind_b,
                                            msb->fields[1].type, 0, MIR_MODE_MUT, (int)line);
            ctx->fn->locals[bind_b].is_ref_slot = 1;
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = bind_b,
                .has_src_path = 1, .src_path = mir_path_field(ctx->arena, mir_path_local(loan_b), 1)
            });
            bind_local(ctx, "", loan_b);
            bind_local(ctx, n->data.lock_stmt.bind_b, bind_b);
        } else {
            MirType *ptys[1] = { vp };
            ensure_runtime_extern(ctx, "wky_mutex_lock", vt, 1, ptys, line);
            MirCallArg *la = arena_alloc(ctx->arena, sizeof(*la));
            la[0] = (MirCallArg){ .mode = MIR_MODE_COPY, .path = mir_path_local(pa) };
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CALL, .line = line, .dst_local = MIR_NO_LOCAL,
                .callee_name = "wky_mutex_lock", .args = la, .arg_count = 1
            });
        }
        uint32_t bind_a = mir_add_local(ctx->mod, ctx->fn, n->data.lock_stmt.bind_a,
                                        msa->fields[1].type, 0, MIR_MODE_MUT, (int)line);
        ctx->fn->locals[bind_a].is_ref_slot = 1;
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = bind_a,
            .has_src_path = 1, .src_path = mir_path_field(ctx->arena, mir_path_local(loan_a), 1)
        });
        bind_local(ctx, "", loan_a);
        bind_local(ctx, n->data.lock_stmt.bind_a, bind_a);
        if (n->data.lock_stmt.when_cond) {
            if (loan_b != MIR_NO_LOCAL) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "`when (...)` guard is only supported on a single mutex lock");
            } else {
                MirType *ptys[1] = { vp };
                ensure_runtime_extern(ctx, "wky_mutex_wait", vt, 1, ptys, line);
                uint32_t whdr = mir_add_block(ctx->mod, ctx->fn, "lock_when");
                uint32_t wwait = mir_add_block(ctx->mod, ctx->fn, "lock_wait");
                uint32_t wbody = mir_add_block(ctx->mod, ctx->fn, "lock_body");
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = whdr };
                ctx->cur_bb = whdr;
                uint32_t wc = ensure_bool(ctx, lower_expr(ctx, n->data.lock_stmt.when_cond), line);
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                    .kind = MIR_TERM_COND_BR, .line = line, .cond_local = wc, .target = wbody, .else_target = wwait
                };
                ctx->cur_bb = wwait;
                MirCallArg *wa = arena_alloc(ctx->arena, sizeof(*wa));
                wa[0] = (MirCallArg){ .mode = MIR_MODE_COPY, .path = mir_path_local(pa) };
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CALL, .line = line, .dst_local = MIR_NO_LOCAL,
                    .callee_name = "wky_mutex_wait", .args = wa, .arg_count = 1
                });
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = whdr };
                ctx->cur_bb = wbody;
            }
        }
        LockGuardEntry *lg = arena_alloc(ctx->arena, sizeof(*lg));
        lg->mu_a_ptr = pa;
        lg->mu_b_ptr = pb;
        lg->scope_depth = depth;
        lg->line = line;
        lg->next = ctx->lock_guards;
        ctx->lock_guards = lg;
        lower_stmt(ctx, n->data.lock_stmt.body);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            emit_defers_down_to(ctx, depth);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                emit_scope_drops_down_to(ctx, depth, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_END_LOAN, .line = line, .dst_local = loan_a
            });
            if (loan_b != MIR_NO_LOCAL) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_END_LOAN, .line = line, .dst_local = loan_b
                });
            }
        }
        ctx->scope_depth--;
        ctx->binds = saved; ctx->errdefers = saved_ed; ctx->defers = saved_d; ctx->lock_guards = saved_lg;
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
            if (n->data.tasks.is_parallel) {
                if (s->type == NODE_CALL) {
                    ASTNode go_wrap = { .type = NODE_GO, .line = s->line, .column = s->column };
                    go_wrap.data.go_stmt.call = s;
                    lower_stmt(ctx, &go_wrap);
                } else if (s->type == NODE_GO) {
                    lower_stmt(ctx, s);
                } else {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL,
                                           resolve_src_line(s->line ? s->line : line), ctx->fn->name,
                                           "statements inside `parallel { ... }` must be direct function calls or `go` calls (move assignments/setup outside or pass `mut` out-parameters)");
                    break;
                }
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
        const char *import_module = ce->data.call.callee->data.var_ref.import_module;
        const MirFunc *target = resolve_overload(ctx, cname, argc, arg_tys, arg_nodes, import_module);
        if (!target && !import_module) target = mir_find_func(ctx->mod, cname);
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
    case NODE_SLICE_SPLIT:
        lower_slice_split(ctx, n, line);
        break;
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
            int had_err = ctx->mod->has_build_error;
            val = lower_expr_as(ctx, n->data.var_decl.init, decl_ty);
            if (val == MIR_NO_LOCAL && !had_err && !ctx->mod->has_build_error &&
                n->data_type && decl_ty && decl_ty->kind != MIR_TY_VOID) {
                char msg[192];
                snprintf(msg, sizeof(msg), "initializer for '%s' produces no value (void)",
                         n->data.var_decl.name ? n->data.var_decl.name : "?");
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
            }
            if (!decl_ty && val != MIR_NO_LOCAL && val < ctx->fn->local_count && ctx->fn->locals[val].type)
                decl_ty = ctx->fn->locals[val].type;
            if (decl_ty && decl_ty->kind == MIR_TY_TENSOR && !decl_ty->has_tensor_shape &&
                val != MIR_NO_LOCAL && val < ctx->fn->local_count &&
                ctx->fn->locals[val].type && ctx->fn->locals[val].type->has_tensor_shape)
                decl_ty = ctx->fn->locals[val].type;
            if (decl_ty && decl_ty->kind == MIR_TY_SIMD_MASK && decl_ty->is_native_simd &&
                val != MIR_NO_LOCAL && ctx->fn->locals[val].type &&
                ctx->fn->locals[val].type->kind == MIR_TY_SIMD_MASK)
                decl_ty = ctx->fn->locals[val].type;
            if (decl_ty && decl_ty->kind == MIR_TY_SIMD && val != MIR_NO_LOCAL &&
                ctx->fn->locals[val].type && ctx->fn->locals[val].type->kind != MIR_TY_SIMD)
                val = simd_splat_value(ctx, val, decl_ty, line);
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
                !mir_callback_sig_equal(decl_ty, ctx->fn->locals[val].type)) {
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
        ctx->fn->locals[id].is_local_stack_only = n->data.var_decl.is_local_stack_only;
        if (val != MIR_NO_LOCAL) {
            MirType *vt = ctx->fn->locals[val].type;
            /* Reject implicit copy/move of non-Copy owned values from bare lvalues without `move(...)`. */
            if (n->data.var_decl.init &&
                (n->data.var_decl.init->type == NODE_VAR_REF ||
                 n->data.var_decl.init->type == NODE_MEMBER_ACCESS) &&
                !mir_type_is_copy(ctx->mod, decl_ty) &&
                !mir_type_is_view(ctx->mod, decl_ty) &&
                decl_ty->kind != MIR_TY_VIEW_SLICE &&
                !(decl_ty->kind == MIR_TY_BOX_LAMBDA && ctx->fn->locals[val].is_temp)) {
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
        if (decl_ty && decl_ty->kind == MIR_TY_TENSOR && decl_ty->has_tensor_shape)
            torch_check_var_shape(ctx, id, decl_ty, n->data.var_decl.name, line);
        ctx->mod->emitting_ghost = saved_ghost;
        break;
    }
    case NODE_ASSIGN: {
        ASTNode *target = n->data.assign.target;
        if (target->type == NODE_VAR_REF && !strcmp(target->data.var_ref.name, "_")) {
            uint32_t value = lower_expr(ctx, n->data.assign.value);
            if (value != MIR_NO_LOCAL && !mir_type_is_copy(ctx->mod, ctx->fn->locals[value].type)) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_DROP, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_src_path = 1, .src_path = mir_path_local(value)
                });
            }
            break;
        }
        if (target->type == NODE_INDEX && target->data.index.setter_name) {
            lower_index_assignment(ctx, target, n->data.assign.value, line);
            break;
        }
        if (target->type == NODE_SLICE_INDEX) {
            const MirType *rhs = deduce_ast_type(ctx, n->data.assign.value, line);
            if (!rhs || rhs->kind != MIR_TY_SIMD) {
                lower_slice_copy_assignment(ctx, target, n->data.assign.value, line);
                break;
            }
        }
        if (simd_try_lower_assign(ctx, target, n->data.assign.value, line))
            break;
        if (torch_try_lower_model_assign(ctx, target, n->data.assign.value, line))
            break;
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
                dst_ty->kind != MIR_TY_VIEW_SLICE &&
                !(dst_ty->kind == MIR_TY_BOX_LAMBDA && ctx->fn->locals[val].is_temp)) {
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
        if (ctx->has_inline_ret) {
            if (n->data.ret_stmt.expr) {
                MirType *rt = ctx->inline_ret_local < ctx->fn->local_count
                                  ? ctx->fn->locals[ctx->inline_ret_local].type : NULL;
                uint32_t v = lower_expr_as(ctx, n->data.ret_stmt.expr, rt);
                if (v != MIR_NO_LOCAL && ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                        .has_dst_path = 1, .dst_path = mir_path_local(ctx->inline_ret_local),
                        .has_src_path = 1, .src_path = mir_path_local(v), .has_dst_overwrite = 1
                    });
                }
            }
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                    .kind = MIR_TERM_BR, .line = line, .target = ctx->inline_ret_bb
                };
            break;
        }
        int is_err_ret = 0;
        if (n->data.ret_stmt.expr && n->data.ret_stmt.expr->type == NODE_CALL &&
            n->data.ret_stmt.expr->data.call.callee &&
            n->data.ret_stmt.expr->data.call.callee->type == NODE_VAR_REF) {
            const char *rn = n->data.ret_stmt.expr->data.call.callee->data.var_ref.name;
            if (rn && (!strcmp(rn, "err") || !strcmp(rn, "fault")))
                is_err_ret = 1;
        }
        /* Evaluate return value BEFORE running defers (matches C/Whisky return-then-defer order!),
         * EXCEPT errdefer runs BEFORE evaluating the Err(...) return so rollback happens before exit! */
        if (is_err_ret) emit_errdefers_lifo(ctx);
        MirTerm t = { .kind = is_err_ret ? MIR_TERM_FAULT_RET : MIR_TERM_RET,
                      .line = line, .col = ctx->mod->cur_build_col };
        if (n->data.ret_stmt.expr) {
            MirPath rp;
            if (!is_err_ret && !ctx->defers &&
                (!ctx->fn->ret_type || ctx->fn->ret_type->kind != MIR_TY_RESULT) &&
                lower_path(ctx, n->data.ret_stmt.expr, &rp) && rp.proj_count > 0 &&
                mir_type_contains_owner(ctx->mod, mir_path_type(ctx, &rp))) {
                t.has_ret_path = 1;
                t.ret_path = rp;
            } else {
                uint32_t v = lower_expr_as(ctx, n->data.ret_stmt.expr, ctx->fn->ret_type);
                if (v != MIR_NO_LOCAL && !is_err_ret &&
                    ctx->fn->ret_type && ctx->fn->ret_type->kind == MIR_TY_RESULT &&
                    ctx->fn->locals[v].type && ctx->fn->locals[v].type->kind != MIR_TY_RESULT) {
                    MirType *ok_ty = ctx->fn->ret_type->inner;
                    MirType *vt = ctx->fn->locals[v].type;
                    if (ok_ty && ok_ty->kind != MIR_TY_VOID &&
                        (mir_types_equal(vt, ok_ty) ||
                         (is_int_type(vt) && is_int_type(ok_ty)))) {
                        uint32_t ok_res = new_temp(ctx, ctx->fn->ret_type, line);
                        MirCallArg *oa = arena_alloc(ctx->arena, sizeof(*oa));
                        memset(oa, 0, sizeof(*oa));
                        oa->path = mir_path_local(v);
                        oa->mode = mir_type_is_copy(ctx->mod, vt) ? MIR_MODE_COPY : MIR_MODE_TAKE;
                        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                            .op = MIR_OP_ENUM_CONSTRUCT, .line = line, .dst_local = ok_res,
                            .int_imm = 1, .variant_index = 1, .args = oa, .arg_count = 1
                        });
                        v = ok_res;
                    }
                }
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
        uint32_t hi_tmp = MIR_NO_LOCAL;
        if (n->data.for_stmt.is_inclusive_range && n->data.for_stmt.cond &&
            n->data.for_stmt.cond->type == NODE_BINARY_OP &&
            n->data.for_stmt.cond->data.bin_op.right &&
            n->data.for_stmt.init && !n->data.for_stmt.init->next &&
            n->data.for_stmt.init->type == NODE_VAR_DECL) {
            uint32_t it_id = lookup_local(ctx, n->data.for_stmt.init->data.var_decl.name);
            MirType *ity = (it_id != MIR_NO_LOCAL) ? ctx->fn->locals[it_id].type : NULL;
            if (it_id != MIR_NO_LOCAL && is_int_type(ity)) {
                hi_tmp = lower_expr_as(ctx, n->data.for_stmt.cond->data.bin_op.right, ity);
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
        if (hi_tmp != MIR_NO_LOCAL) {
            uint32_t it_id = lookup_local(ctx, n->data.for_stmt.init->data.var_decl.name);
            uint32_t cond = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_LE, .line = line, .dst_local = cond,
                .has_src_path = 1, .src_path = mir_path_local(it_id),
                .has_src2_path = 1, .src2_path = mir_path_local(hi_tmp)
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line,
                .cond_local = cond, .target = body, .else_target = exit_bb
            };
        } else if (n->data.for_stmt.cond) {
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
        if (hi_tmp != MIR_NO_LOCAL) {
            /* Guard `it < hi_tmp` before incrementing so inclusive ranges ending
             * at T::MAX (e.g. u8 hi = 255) terminate cleanly without overflow or wrap. */
            uint32_t it_id = lookup_local(ctx, n->data.for_stmt.init->data.var_decl.name);
            MirType *ity = ctx->fn->locals[it_id].type;
            uint32_t can_inc = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_LT, .line = line, .dst_local = can_inc,
                .has_src_path = 1, .src_path = mir_path_local(it_id),
                .has_src2_path = 1, .src2_path = mir_path_local(hi_tmp)
            });
            uint32_t inc_bb = mir_add_block(ctx->mod, ctx->fn, "for_inc");
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line,
                .cond_local = can_inc, .target = inc_bb, .else_target = exit_bb
            };
            ctx->cur_bb = inc_bb;
            uint32_t one = new_temp(ctx, ity, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_INT, .line = line, .dst_local = one, .int_imm = 1
            });
            uint32_t nxt = new_temp(ctx, ity, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_WRAP_BINOP, .sub_op = MIR_BIN_ADD, .line = line, .dst_local = nxt,
                .has_src_path = 1, .src_path = mir_path_local(it_id),
                .has_src2_path = 1, .src2_path = mir_path_local(one)
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(it_id),
                .has_src_path = 1, .src_path = mir_path_local(nxt), .has_dst_overwrite = 1
            });
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        } else {
            if (n->data.for_stmt.step) lower_stmt(ctx, n->data.for_stmt.step);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        }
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
        if (sv == MIR_NO_LOCAL) break;
        MirType *sv_ty = ctx->fn->locals[sv].type;
        if (!is_int_type(sv_ty) && !is_float_type(sv_ty) &&
            sv_ty->kind != MIR_TY_BOOL && sv_ty->kind != MIR_TY_ENUM &&
            sv_ty->kind != MIR_TY_RAW_PTR && !is_byte_slice_type(sv_ty)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "switch requires a scalar or string value");
            break;
        }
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
            if (cv != MIR_NO_LOCAL) {
                MirType *case_ty = ctx->fn->locals[cv].type;
                if (!mir_types_equal(case_ty, sv_ty) &&
                    !(is_byte_slice_type(case_ty) && is_byte_slice_type(sv_ty))) {
                    if ((is_int_type(case_ty) && is_int_type(sv_ty)) ||
                        (is_float_type(case_ty) && is_float_type(sv_ty))) {
                        uint32_t cast = new_temp(ctx, sv_ty, line);
                        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                            .op = MIR_OP_CAST, .line = line, .dst_local = cast, .cast_type = sv_ty,
                            .has_src_path = 1, .src_path = mir_path_local(cv)
                        });
                        cv = cast;
                    } else {
                        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                               "switch case type is incompatible with the switched value");
                        cv = MIR_NO_LOCAL;
                    }
                }
            }
            uint32_t eq = cv != MIR_NO_LOCAL
                ? lower_comparison(ctx, MIR_CMP_EQ, sv, cv, line)
                : ensure_bool(ctx, MIR_NO_LOCAL, line);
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
    case NODE_FOR_SIMD:
        simd_lower_for(ctx, n, line);
        break;
    case NODE_BATCH: {
        if (n->data.batch.sequence_kind) {
            lower_slice_iteration(ctx, n, line);
            break;
        }
        ASTNode *col_ast = n->data.batch.collection;
        LocalBind *saved = ctx->binds;
        DeferEntry *saved_d = ctx->defers;
        uint32_t depth = ++ctx->scope_depth;
        if (col_ast && col_ast->type == NODE_RANGE) {
            uint32_t par_scope = MIR_NO_LOCAL;
            TaskScopeEntry *saved_par_ts = ctx->task_scopes;
            if (n->data.batch.is_parallel) {
                par_scope = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_RAW_PTR), line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_TASK_SCOPE_BEGIN, .line = line, .dst_local = par_scope, .int_imm = 0
                });
                TaskScopeEntry *te = arena_alloc(ctx->arena, sizeof(*te));
                te->scope_local = par_scope;
                te->scope_depth = depth;
                te->line = line;
                te->is_parallel = 1;
                te->next = ctx->task_scopes;
                ctx->task_scopes = te;
            }
            /* `[par] for (auto x : lo..hi)` or `lo..=hi` */
            MirType *explicit_rty = n->data.batch.iter_type ? lower_type(ctx, n->data.batch.iter_type, line) : NULL;
            uint32_t lo = col_ast->data.range.left
                ? (explicit_rty ? lower_expr_as(ctx, col_ast->data.range.left, explicit_rty)
                                : lower_expr(ctx, col_ast->data.range.left))
                : MIR_NO_LOCAL;
            MirType *rty = explicit_rty ? explicit_rty
                                        : ((lo != MIR_NO_LOCAL && ctx->fn->locals[lo].type)
                                               ? ctx->fn->locals[lo].type : mir_type_prim(ctx->mod, MIR_TY_I32));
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
            if (n->data.batch.is_parallel) {
                ASTNode *pb = n->data.batch.body;
                ASTNode *ps = (pb && pb->type == NODE_BLOCK) ? pb->data.block.stmts : pb;
                if (!ps || ps->next || ps->type != NODE_CALL) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                           "`par for` body must be a single direct task call `worker(i, ...);`");
                } else {
                    LocalBind *saved_pb = ctx->binds;
                    uint32_t it_snap = new_temp(ctx, rty, line);
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_COPY, .line = line, .dst_local = it_snap,
                        .has_src_path = 1, .src_path = mir_path_local(it)
                    });
                    bind_local(ctx, ctx->fn->locals[it].name, it_snap);
                    ASTNode go_wrap = { .type = NODE_GO, .line = ps->line, .column = ps->column };
                    go_wrap.data.go_stmt.call = ps;
                    lower_stmt(ctx, &go_wrap);
                    ctx->binds = saved_pb;
                }
            } else {
                lower_stmt(ctx, n->data.batch.body);
            }
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = step };
            ctx->cur_bb = step;
            if (col_ast->data.range.is_inclusive && hi != MIR_NO_LOCAL) {
                uint32_t can_inc = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CMP, .sub_op = MIR_CMP_LT, .line = line, .dst_local = can_inc,
                    .has_src_path = 1, .src_path = mir_path_local(it),
                    .has_src2_path = 1, .src2_path = mir_path_local(hi)
                });
                uint32_t inc_bb = mir_add_block(ctx->mod, ctx->fn, "rng_inc");
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
                    .kind = MIR_TERM_COND_BR, .line = line,
                    .cond_local = can_inc, .target = inc_bb, .else_target = exit_bb
                };
                ctx->cur_bb = inc_bb;
            }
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
            if (par_scope != MIR_NO_LOCAL) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_TASK_SCOPE_JOIN, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_src_path = 1, .src_path = mir_path_local(par_scope)
                });
                ctx->task_scopes = saved_par_ts;
            }
        } else {
            /* `for (b in blocks)` on a model ModuleList */
            if (torch_try_lower_for_module_list(ctx, n, line)) {
                emit_defers_down_to(ctx, depth);
                if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                    emit_scope_drops_down_to(ctx, depth, line);
                ctx->scope_depth--;
                ctx->binds = saved;
                ctx->defers = saved_d;
                break;
            }
            /* `for ([mut|take] [Type] elem in [mut|take] arr_or_slice_or_vec)` */
            int iter_mode = n->data.batch.iter_mode;
            MirPath cp;
            if (!lower_path(ctx, col_ast, &cp)) {
                uint32_t cid = lower_expr(ctx, col_ast);
                cp = mir_path_local(cid != MIR_NO_LOCAL ? cid : 0);
            }
            MirType *cty = mir_path_type(ctx, &cp);
            MirType *unw = (cty && cty->kind == MIR_TY_VIEW_REF && cty->inner) ? cty->inner : cty;
            MirType *ety = (unw && unw->inner) ? unw->inner : mir_type_prim(ctx->mod, MIR_TY_I64);
            if (n->data.batch.iter_type)
                ety = lower_type(ctx, n->data.batch.iter_type, line);
            MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
            uint32_t iter_loan = MIR_NO_LOCAL;
            if (iter_mode == 3) {
                if (!unw || (unw->kind != MIR_TY_VEC && unw->kind != MIR_TY_ARRAY)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_OWNERSHIP, line, ctx->fn->name,
                                           "for (take x in take c) requires an owned vec or array");
                    ctx->scope_depth--;
                    ctx->binds = saved;
                    ctx->defers = saved_d;
                    break;
                }
                uint32_t moved_col = new_temp(ctx, unw, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_MOVE, .line = line, .dst_local = moved_col,
                    .has_src_path = 1, .src_path = cp
                });
                cp = mir_path_local(moved_col);
            } else if (iter_mode == 2) {
                iter_loan = new_temp(ctx, unw ? unw : mir_type_prim(ctx->mod, MIR_TY_I64), line);
                ctx->fn->locals[iter_loan].is_ref_slot = 1;
                ctx->fn->locals[iter_loan].param_mode = MIR_MODE_MUT;
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = iter_loan,
                    .has_src_path = 1, .src_path = cp, .is_scoped_suspend = 1
                });
                cp = mir_path_local(iter_loan);
            }
            uint32_t len_l = new_temp(ctx, i64t, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_SLICE_LEN, .line = line, .dst_local = len_l,
                .has_src_path = 1, .src_path = cp
            });
            uint32_t idx_l = new_temp(ctx, i64t, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_INT, .line = line, .dst_local = idx_l, .int_imm = 0
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LOOP_INDEX, .line = line, .dst_local = idx_l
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
            uint32_t body_depth = ++ctx->scope_depth;
            if (n->data.batch.iterator_var) {
                uint32_t el = mir_add_local(ctx->mod, ctx->fn, n->data.batch.iterator_var, ety, 0,
                                            iter_mode == 2 ? MIR_MODE_MUT : MIR_MODE_COPY, (int)line);
                if (iter_mode == 2) {
                    ctx->fn->locals[el].is_ref_slot = 1;
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = el,
                        .has_src_path = 1,
                        .src_path = mir_path_index(ctx->arena, cp, mir_sym_local(idx_l))
                    });
                } else if (iter_mode == 3) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_MOVE, .line = line, .dst_local = el,
                        .has_src_path = 1,
                        .src_path = mir_path_index(ctx->arena, cp, mir_sym_local(idx_l))
                    });
                } else {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = mir_type_is_view(ctx->mod, ety) ? MIR_OP_SUBVIEW : MIR_OP_LOAD,
                        .line = line, .dst_local = el,
                        .has_src_path = 1,
                        .src_path = mir_path_index(ctx->arena, cp, mir_sym_local(idx_l))
                    });
                }
                bind_local(ctx, n->data.batch.iterator_var, el);
            }
            lower_stmt(ctx, n->data.batch.body);
            if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
                emit_defers_down_to(ctx, body_depth);
                if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
                    emit_scope_drops_down_to(ctx, body_depth, line);
                ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = step };
            }
            ctx->scope_depth--;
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
            if (iter_loan != MIR_NO_LOCAL) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_END_LOAN, .line = line, .dst_local = iter_loan
                });
            }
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
    default:
        if (n->type == NODE_CALL && n->data.call.is_ghost) {
            int sg = ctx->mod->emitting_ghost;
            ctx->mod->emitting_ghost = 1;
            lower_expr(ctx, n);
            ctx->mod->emitting_ghost = sg;
        } else {
            uint32_t value = lower_expr(ctx, n);
            if (value != MIR_NO_LOCAL && ctx->fn->locals[value].type->kind == MIR_TY_RESULT) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "unused result; handle it or explicitly discard it with `_ = expression;`");
            }
        }
        break;
    }
}

