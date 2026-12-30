#include "mir_build_internal.h"

static MirAccessMode param_access_mode(MirModule *m, const ASTNode *arg, const MirType *pt) {
    if (arg->data.var_decl.access_mode == 2) return MIR_MODE_MUT;
    if (arg->data.var_decl.access_mode == 3) return MIR_MODE_TAKE;
    if (arg->data.var_decl.access_mode == 4) return MIR_MODE_OUT;
    if (arg->data_type && arg->data_type->borrowed) return MIR_MODE_MUT;
    if (mir_type_contains_owner(m, pt) || mir_type_is_unique(m, pt) || mir_type_contains_atomic(m, pt)) return MIR_MODE_READ;
    if (mir_type_is_view(m, pt)) return (pt->access == MIR_ORIGIN_MUT) ? MIR_MODE_MUT : MIR_MODE_READ;
    return MIR_MODE_COPY;
}

static int eval_const_global(BuildMod *bm, const ASTNode *expr, int *kind_out,
                             int64_t *i_out, uint64_t *hi_out, int *has_hi_out,
                             double *f_out, const char **s_out, size_t *slen_out) {
    if (hi_out) *hi_out = 0;
    if (has_hi_out) *has_hi_out = 0;
    if (!expr) return 0;
    if (expr->type == NODE_LITERAL) {
        if (expr->data_type &&
            (expr->data_type->kind == TYPE_F16 || expr->data_type->kind == TYPE_BF16 ||
             expr->data_type->kind == TYPE_F32 || expr->data_type->kind == TYPE_F64)) {
            *kind_out = 2; *f_out = expr->data.literal.f_val; return 1;
        }
        *kind_out = 1;
        if (expr->data.literal.is_u128) {
            *i_out = (int64_t)(uint64_t)expr->data.literal.u128_val;
            if (hi_out) *hi_out = (uint64_t)(expr->data.literal.u128_val >> 64);
            if (has_hi_out) *has_hi_out = 1;
        } else {
            *i_out = (int64_t)expr->data.literal.i64_val;
        }
        return 1;
    }
    if (expr->type == NODE_STRING_LIT) {
        size_t slen = expr->data.str_lit.len;
        char *cp = arena_alloc(bm->arena, slen + 1);
        if (slen && expr->data.str_lit.s_val) memcpy(cp, expr->data.str_lit.s_val, slen);
        cp[slen] = '\0';
        *kind_out = 3; *s_out = cp; *slen_out = slen; return 1;
    }
    if (expr->type == NODE_VAR_REF && expr->data.var_ref.name) {
        const MirGlobal *g = mir_find_global(bm->mod, expr->data.var_ref.name);
        if (g && g->is_const && g->init_kind != 0) {
            *kind_out = g->init_kind; *i_out = g->init_int;
            if (hi_out) *hi_out = g->init_int_hi;
            if (has_hi_out) *has_hi_out = g->has_init_int_hi;
            *f_out = g->init_float;
            *s_out = g->init_str; *slen_out = g->init_str_len; return 1;
        }
        return 0;
    }
    if (expr->type == NODE_BINARY_OP) {
        int lk = 0, rk = 0, lhh = 0, rhh = 0;
        int64_t li = 0, ri = 0;
        uint64_t lhi = 0, rhi = 0;
        double lf = 0.0, rf = 0.0;
        const char *ls = NULL, *rs = NULL;
        size_t lsl = 0, rsl = 0;
        if (!eval_const_global(bm, expr->data.bin_op.left, &lk, &li, &lhi, &lhh, &lf, &ls, &lsl))
            return 0;
        int op = expr->data.bin_op.op;
        if (lk == 1 && !lhh && ((op == TOK_ANDAND && !li) || (op == TOK_OROR && li))) {
            *kind_out = 1;
            *i_out = li != 0;
            return 1;
        }
        if (!eval_const_global(bm, expr->data.bin_op.right, &rk, &ri, &rhi, &rhh, &rf, &rs, &rsl))
            return 0;
        if (lk == 1 && rk == 1 && !lhh && !rhh) {
            *kind_out = 1;
            switch (expr->data.bin_op.op) {
            case TOK_PLUS:    if (!__builtin_add_overflow(li, ri, i_out)) return 1; break;
            case TOK_MINUS:   if (!__builtin_sub_overflow(li, ri, i_out)) return 1; break;
            case TOK_STAR:    if (!__builtin_mul_overflow(li, ri, i_out)) return 1; break;
            case TOK_SLASH:
                if (ri == 0 || (li == INT64_MIN && ri == -1)) break;
                *i_out = li / ri; return 1;
            case TOK_PERCENT:
                if (ri == 0 || (li == INT64_MIN && ri == -1)) break;
                *i_out = li % ri; return 1;
            case TOK_AMP:     *i_out = li & ri; return 1;
            case TOK_PIPE:    *i_out = li | ri; return 1;
            case TOK_CARET:   *i_out = li ^ ri; return 1;
            case TOK_ANDAND:  *i_out = li && ri; return 1;
            case TOK_OROR:    *i_out = li || ri; return 1;
            case TOK_SHL:
                if (ri < 0 || ri >= 64) break;
                *i_out = (int64_t)((uint64_t)li << (uint64_t)ri);
                return 1;
            case TOK_SHR:
                if (ri < 0 || ri >= 64) break;
                *i_out = li >> ri;
                return 1;
            default: return 0;
            }
            mir_record_build_error(bm->mod, MIR_ERR_STRUCTURAL, resolve_src_line(expr->line), "<global>",
                                   "integer expression is not a valid constant");
            return 0;
        }
        if ((lk == 1 || lk == 2) && (rk == 1 || rk == 2) && !lhh && !rhh) {
            double a = (lk == 2) ? lf : (double)li;
            double b = (rk == 2) ? rf : (double)ri;
            *kind_out = 2;
            switch (expr->data.bin_op.op) {
            case TOK_PLUS:  *f_out = a + b; return 1;
            case TOK_MINUS: *f_out = a - b; return 1;
            case TOK_STAR:  *f_out = a * b; return 1;
            case TOK_SLASH: *f_out = a / b; return 1;
            default: return 0;
            }
        }
        return 0;
    }
    if (expr->type == NODE_CAST && expr->data.cast.val) {
        int sk = 0, shh = 0; int64_t si = 0; uint64_t shi = 0; double sf = 0.0; const char *ss = NULL; size_t ssl = 0;
        if (!eval_const_global(bm, expr->data.cast.val, &sk, &si, &shi, &shh, &sf, &ss, &ssl)) return 0;
        if (shh) return 0;
        MirType *dt = lower_type_bm(bm, expr->data_type, 0, "<global>");
        if (is_float_type(dt)) { *kind_out = 2; *f_out = (sk == 2) ? sf : (double)si; return 1; }
        if (dt->kind == MIR_TY_BOOL) {
            *kind_out = 1; *i_out = sk == 2 ? sf != 0.0 : si != 0; return 1;
        }
        /* Retain the checked conversion in MIR when folding cannot preserve
         * the operand's type or represent the result without overflow. */
        if (is_int_type(dt)) return 0;
    }
    return 0;
}

static int register_global(BuildMod *bm, ASTNode *n) {
    MirModule *m = bm->mod;
    Arena *arena = bm->arena;
    if ((n->type != NODE_VAR_DECL && n->type != NODE_CONST_DECL) || !n->data.var_decl.name) return 0;
    if (mir_find_global(m, n->data.var_decl.name)) {
        char msg[192];
        snprintf(msg, sizeof(msg), "duplicate global variable '%s' in MIR module",
                 n->data.var_decl.name);
        mir_record_build_error(m, MIR_ERR_STRUCTURAL,
                               resolve_src_line(n->line),
                               n->data.var_decl.name, msg);
        return 0;
    }
    MirGlobal *g = arena_alloc(arena, sizeof(*g));
    memset(g, 0, sizeof(*g));
    g->name = arena_strdup(arena, n->data.var_decl.name);
    g->type = lower_type_bm(bm, n->data_type, resolve_src_line(n->line), g->name);
    g->line = resolve_src_line(n->line);
    g->is_const = (n->type == NODE_CONST_DECL) || n->data.var_decl.is_const;
    g->is_pub = n->is_pub;
    int folded = 0;
    if (n->data.var_decl.init) {
        folded = eval_const_global(bm, n->data.var_decl.init,
                                   &g->init_kind, &g->init_int, &g->init_int_hi, &g->has_init_int_hi,
                                   &g->init_float, &g->init_str, &g->init_str_len);
        ASTNode *init = n->data.var_decl.init;
        if (folded && g->init_kind == 1 && is_int_type(g->type)) {
            MirType *source = init->data_type ? lower_type_bm(bm, init->data_type, g->line, g->name)
                                              : g->type;
            if (is_int_type(source)) {
                unsigned __int128 mag = 0;
                int neg = 0;
                if (g->has_init_int_hi) {
                    unsigned __int128 raw = (((unsigned __int128)g->init_int_hi) << 64) |
                                            (unsigned __int128)(uint64_t)g->init_int;
                    if (signed_integer_type(source) && (raw >> 127)) {
                        neg = 1;
                        mag = ((unsigned __int128)0) - raw;
                    } else {
                        mag = raw;
                    }
                } else if (signed_integer_type(source) && g->init_int < 0) {
                    neg = 1;
                    mag = ((unsigned __int128)0) - (unsigned __int128)(__int128)g->init_int;
                } else {
                    mag = (unsigned __int128)(uint64_t)g->init_int;
                }
                if (!integer_fits_u128(g->type, mag, neg))
                    mir_record_build_error(m, MIR_ERR_STRUCTURAL, g->line, g->name,
                                           "constant numeric conversion out of range");
                else if (g->type->kind == MIR_TY_I128 || g->type->kind == MIR_TY_U128) {
                    if (!g->has_init_int_hi && neg) {
                        g->init_int_hi = UINT64_MAX;
                        g->has_init_int_hi = 1;
                    } else if (!g->has_init_int_hi && (uint64_t)g->init_int > (uint64_t)INT64_MAX) {
                        g->init_int_hi = 0;
                        g->has_init_int_hi = 1;
                    }
                }
            }
        }
    }
    if (!folded) g->init_kind = 0;
    g->next = m->globals;
    m->globals = g;
    m->global_count++;
    return n->data.var_decl.init && !folded;
}

static int func_sig_matches(const MirFunc *a, const MirType *const *p_types, uint32_t p_cnt) {
    if (a->param_count != p_cnt) return 0;
    for (uint32_t i = 0; i < p_cnt; ++i)
        if (!mir_types_equal(a->params[i].type, p_types[i])) return 0;
    return 1;
}

static OverloadEntry *register_function_signature(BuildMod *bm, ASTNode *node) {
    MirModule *m = bm->mod;
    Arena *arena = bm->arena;
    uint32_t ln = resolve_src_line(node->line);
    const char *fname = node->data.func.name;
    if (node->data.func.is_drip) {
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, ln, fname,
                               "legacy `drip` coroutine functions have been removed; use structured functions or OS-thread concurrency");
        return NULL;
    }
    if (fname && (!strcmp(fname, "err") || !strcmp(fname, "fault"))) {
        char msg[192];
        snprintf(msg, sizeof(msg),
                 "cannot define user function '%s': reserved built-in fault/error constructor", fname);
        mir_record_build_error(m, MIR_ERR_HYGIENE, ln, fname, msg);
        return NULL;
    }
    if (fname && ((!strncmp(fname, "__wky_", 6) && strncmp(fname, "__wky_runtime_", 14) != 0) ||
                  !strcmp(fname, "wky_main") || !strcmp(fname, "wky_globals_init") ||
                  !strcmp(fname, "wky_trap"))) {
        char msg[192];
        snprintf(msg, sizeof(msg), "cannot define '%s': reserved compiler/runtime symbol name", fname);
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, ln, fname, msg);
        return NULL;
    }
    /* Compute parameter types up front so we can distinguish legitimate overloads
     * from illegal duplicate definitions! */
    uint32_t pcnt = 0;
    for (ASTNode *a = node->data.func.args; a; a = a->next) pcnt++;
    MirType **ptypes = pcnt ? arena_alloc(arena, sizeof(*ptypes) * pcnt) : NULL;
    {
        uint32_t pi = 0;
        for (ASTNode *a = node->data.func.args; a; a = a->next, ++pi)
            ptypes[pi] = lower_type_bm(bm, a->data_type, resolve_src_line(a->line), fname);
    }

    MirType *ret_type = lower_type_bm(bm, node->data.func.ret_type, ln, fname);
    if (!strcmp(fname, "main")) {
        int valid_args = pcnt == 0;
        if (pcnt == 2 && ptypes[0]->kind == MIR_TY_I32 &&
            ptypes[1]->kind == MIR_TY_RAW_PTR && ptypes[1]->inner) {
            const MirType *item = ptypes[1]->inner;
            valid_args = is_byte_slice_type(item) ||
                (item->kind == MIR_TY_RAW_PTR && item->inner &&
                 (item->inner->kind == MIR_TY_CHAR || item->inner->kind == MIR_TY_I8 ||
                  item->inner->kind == MIR_TY_U8));
        }
        if (!valid_args || (!is_int_type(ret_type) && ret_type->kind != MIR_TY_VOID)) {
            mir_record_build_error(m, MIR_ERR_STRUCTURAL, ln, fname,
                                   "main must take no arguments or (i32 argc, char** argv) or (i32 argc, str* argv) and return an integer or void");
            return NULL;
        }
    }

    const char *mir_name = fname;
    int existing_count = 0;
    for (const OverloadEntry *e = bm->overloads; e; e = e->next) {
        if (strcmp(e->source_name, fname)) continue;
        existing_count++;
        if (e->fn->assurance.is_boundary || node->data.func.is_boundary ||
            e->fn->is_c_abi || node->data.func.is_c_abi ||
            !strcmp(fname, "main") ||
            func_sig_matches(e->fn, (const MirType *const *)ptypes, pcnt)) {
            char msg[192];
            snprintf(msg, sizeof(msg),
                     "duplicate function definition '%s' in MIR module (redefinition/symbol collision forbidden)",
                     fname);
            mir_record_build_error(m, MIR_ERR_STRUCTURAL, ln, fname, msg);
            return NULL;
        }
    }
    if (existing_count > 0 || mir_find_func(m, fname)) {
        char mbuf[256];
        snprintf(mbuf, sizeof(mbuf), "%s__ov%u", fname, ++bm->overload_seq);
        mir_name = arena_strdup(arena, mbuf);
    }

    MirFunc *fn = mir_add_func(m, mir_name, ret_type, ln);
    fn->file = resolve_src_file(arena, node->line, m->source_file);
    fn->col = node->column > 0 ? (uint32_t)node->column : 1u;
    fn->is_pub = node->is_pub;
    fn->is_c_abi = node->data.func.is_c_abi;
    fn->is_test = node->data.func.is_test;
    fn->is_ignored = node->data.func.is_ignored;
    fn->is_inline = node->data.func.is_inline;
    fn->is_cold = node->data.func.is_cold;
    fn->fp_permissions = node->data.func.fp_permissions;
    fn->is_unsafe = node->data.func.is_unsafe;
    fn->is_pure = node->data.func.is_pure;
    fn->is_nocapture = node->data.func.is_nocapture;
    fn->has_receiver = node->data.func.has_receiver;
    fn->is_noalloc = node->data.func.is_noalloc;
    fn->target_feature = node->data.func.target_feature
        ? arena_strdup(arena, node->data.func.target_feature) : NULL;
    fn->assurance.is_pure = node->data.func.is_pure;
    fn->assurance.is_partial = node->data.func.is_partial;
    fn->assurance.has_unsafe = node->data.func.is_unsafe;
    fn->assurance.is_draft = node->data.func.is_draft;
    fn->assurance.experiment_expires = node->data.func.experiment_expires
        ? arena_strdup(arena, node->data.func.experiment_expires) : NULL;
    fn->requires_expr = node->data.func.requires_expr
        ? arena_strdup(arena, node->data.func.requires_expr) : NULL;
    fn->ensures_expr = node->data.func.ensures_expr
        ? arena_strdup(arena, node->data.func.ensures_expr) : NULL;
    fn->ensures_ok_expr = node->data.func.ensures_ok_expr
        ? arena_strdup(arena, node->data.func.ensures_ok_expr) : NULL;
    fn->ensures_err_expr = node->data.func.ensures_err_expr
        ? arena_strdup(arena, node->data.func.ensures_err_expr) : NULL;
    fn->inv_expr = node->data.func.inv_expr
        ? arena_strdup(arena, node->data.func.inv_expr) : NULL;
    fn->decreases_expr = node->data.func.decreases_expr
        ? arena_strdup(arena, node->data.func.decreases_expr) : NULL;
    fn->spec_body_expr = node->data.func.spec_body_expr
        ? arena_strdup(arena, node->data.func.spec_body_expr) : NULL;
    fn->unique_mod_expr = node->data.func.unique_mod_expr
        ? arena_strdup(arena, node->data.func.unique_mod_expr) : NULL;
    fn->assurance.is_secret = node->data.func.is_secret;
    fn->assurance.is_lemma = node->data.func.is_lemma;
    fn->assurance.is_spec_fn = node->data.func.is_spec_fn;
    fn->assurance.is_proof_fn = node->data.func.is_proof_fn;
    fn->assurance.is_math_fn = node->data.func.is_math_fn;
    fn->assurance.is_pipeline_fused = node->data.func.is_pipeline_fused;
    fn->assurance.induction_param = node->data.func.induction_param
        ? arena_strdup(arena, node->data.func.induction_param) : NULL;
    fn->type_param_count = node->data.func.type_param_count > 0
        ? (uint32_t)node->data.func.type_param_count : 0u;
    for (uint32_t tpi = 0; tpi < fn->type_param_count && tpi < 8u; ++tpi)
        fn->type_params[tpi] = node->data.func.type_params[tpi]
            ? arena_strdup(arena, node->data.func.type_params[tpi]) : NULL;
    fn->assurance.has_lemma_version = node->data.func.has_lemma_version;
    fn->assurance.lemma_ver_major = node->data.func.lemma_ver_major;
    fn->assurance.lemma_ver_minor = node->data.func.lemma_ver_minor;
    fn->assurance.lemma_ver_patch = node->data.func.lemma_ver_patch;
    fn->assurance.is_contract_v2 = node->data.func.is_contract_v2;
    if (node->data.func.ret_type && node->data.func.ret_type->refinement_name)
        fn->ret_refinement = arena_strdup(arena, node->data.func.ret_type->refinement_name);
    fn->assurance.fuel = node->data.func.fuel;
    fn->assurance.has_explicit_total = node->data.func.is_total;
    if (fn->assurance.is_spec_fn || fn->assurance.is_proof_fn || fn->assurance.is_math_fn) {
        fn->is_pure = 1;
        fn->assurance.is_pure = 1;
        fn->assurance.is_total = 1;
        fn->assurance.is_noalloc = 1;
        if ((fn->assurance.is_spec_fn || fn->assurance.is_math_fn) && fn->assurance.fuel == 0)
            fn->assurance.fuel = 1;
    }
    fn->assurance.max_depth = node->data.func.max_depth;
    fn->assurance.max_stack_bytes = node->data.func.max_stack_bytes;
    fn->assurance.logical_size_fn = node->data.func.logical_size_fn
        ? arena_strdup(arena, node->data.func.logical_size_fn) : NULL;
    fn->assurance.proof_shard = node->data.func.proof_shard
        ? arena_strdup(arena, node->data.func.proof_shard) : NULL;
    fn->assurance.has_lock_level = node->data.func.has_lock_level;
    fn->assurance.lock_level = node->data.func.lock_level;
    fn->assurance.linearizable_state = node->data.func.linearizable_state
        ? arena_strdup(arena, node->data.func.linearizable_state) : NULL;
    fn->assurance.is_noalloc = node->data.func.is_noalloc;
    fn->assurance.has_space_bounds = node->data.func.has_space_bounds;
    fn->assurance.progress_class = (WkyProgressClass)node->data.func.progress_class;
    fn->assurance.progress_shards = node->data.func.progress_shards;
    fn->assurance.shard_struct_name = node->data.func.shard_struct_name
        ? arena_strdup(arena, node->data.func.shard_struct_name) : NULL;
    fn->assurance.is_no_blocking = node->data.func.is_no_blocking;
    fn->assurance.is_no_syscall = node->data.func.is_no_syscall;
    fn->assurance.has_bounded_steps = node->data.func.has_bounded_steps;
    fn->assurance.bounded_steps = (uint64_t)node->data.func.bounded_steps;
    fn->assurance.is_certified_binary = node->data.func.is_certified_binary;
    fn->assurance.is_asm_verified = node->data.func.is_asm_verified;
    fn->assurance.asm_verified_arch = node->data.func.asm_verified_arch
        ? arena_strdup(arena, node->data.func.asm_verified_arch) : NULL;
    fn->assurance.asm_verified_hex = node->data.func.asm_verified_hex
        ? arena_strdup(arena, node->data.func.asm_verified_hex) : NULL;
    fn->is_kernel = node->data.func.is_kernel;
    if (node->data.func.is_boundary) {
        fn->assurance.is_boundary = 1;
        fn->assurance.is_deterministic = !node->data.func.is_nondeterministic &&
                                         !node->data.func.linearizable_state;
        fn->assurance.is_nondeterministic = node->data.func.is_nondeterministic;
        fn->assurance.is_total = !node->data.func.is_partial;
        fn->assurance.is_no_abort = 1;
        fn->assurance.is_fallible_alloc = !node->data.func.is_abort_on_oom;
        fn->assurance.is_abort_on_oom = node->data.func.is_abort_on_oom;
        fn->assurance.is_strong_fault_rollback = 1;
        if (node->data.func.has_explicit_effects) {
            fn->assurance.has_explicit_effects = 1;
            fn->assurance.effect_mask = node->data.func.effect_mask;
            fn->assurance.is_pure = (node->data.func.effect_mask == WKY_EFF_PURE);
        } else {
            fn->assurance.effect_mask = WKY_EFF_PURE;
            fn->assurance.is_pure = 1;
        }
        fn->is_pure = fn->assurance.is_pure;
        if (node->data.func.has_space_bounds) {
            fn->assurance.space_c1 = node->data.func.space_c1;
            fn->assurance.space_c2 = node->data.func.space_c2;
            fn->assurance.space_c0 = node->data.func.space_c0;
        } else {
            fn->assurance.space_c1 = 1;
            fn->assurance.space_c2 = 0;
            fn->assurance.space_c0 = 64;
        }
    } else {
        fn->assurance.is_deterministic = node->data.func.is_deterministic;
        fn->assurance.is_nondeterministic = node->data.func.is_nondeterministic;
        fn->assurance.is_total = node->data.func.is_total;
        fn->assurance.is_no_abort = node->data.func.is_no_abort;
        fn->assurance.is_fallible_alloc = node->data.func.is_fallible_alloc;
        fn->assurance.is_abort_on_oom = node->data.func.is_abort_on_oom;
        fn->assurance.is_strong_fault_rollback = node->data.func.is_strong_fault_rollback;
        fn->assurance.has_explicit_effects = node->data.func.has_explicit_effects;
        fn->assurance.effect_mask = node->data.func.has_explicit_effects
            ? node->data.func.effect_mask
            : (node->data.func.is_pure ? WKY_EFF_PURE : WKY_EFF_ALLOC);
        fn->assurance.is_pure = (fn->assurance.effect_mask == WKY_EFF_PURE);
        if (node->data.func.has_space_bounds) {
            fn->assurance.space_c1 = node->data.func.space_c1;
            fn->assurance.space_c2 = node->data.func.space_c2;
            fn->assurance.space_c0 = node->data.func.space_c0;
        }
    }
    uint32_t pi = 0;
    for (ASTNode *arg = node->data.func.args; arg; arg = arg->next, ++pi) {
        MirType *pt = ptypes[pi];
        MirAccessMode mode = param_access_mode(m, arg, pt);
        if (mode == MIR_MODE_COPY && pt->kind == MIR_TY_STRUCT && !fn->is_c_abi &&
            node->data.func.has_explicit_from && mir_type_is_view(m, fn->ret_type)) {
            // A returned view may point into the record itself. Passing this
            // dependency by value would leave the view pointing into the callee.
            for (int i = 0; i < node->data.func.from_dep_count; ++i) {
                if ((uint32_t)node->data.func.from_deps[i].param_index == pi) {
                    mode = MIR_MODE_READ;
                    break;
                }
            }
        }
        m->cur_build_col = arg->column > 0 ? (uint32_t)arg->column : 1u;
        uint32_t plid = mir_add_local(m, fn, arg->data.var_decl.name, pt, 1, mode, (int)resolve_src_line(arg->line));
        if (arg->data_type && arg->data_type->refinement_name) {
            const char *rn = arena_strdup(arena, arg->data_type->refinement_name);
            fn->locals[plid].refinement_name = rn;
            if (fn->param_count > 0)
                fn->params[fn->param_count - 1u].refinement_name = rn;
        }
    }
    m->cur_build_col = 0;
    if (node->data.func.has_explicit_from) {
        uint32_t cnt = node->data.func.from_dep_count > 0 ? (uint32_t)node->data.func.from_dep_count : 0;
        MirFromDep *deps = cnt ? arena_alloc(arena, sizeof(*deps) * cnt) : NULL;
        for (uint32_t i = 0; i < cnt; ++i)
            deps[i].param_index = (uint32_t)node->data.func.from_deps[i].param_index;
        mir_set_from_deps(m, fn, deps, cnt);
    }
    if (node->data.func.holds_dep_count > 0) {
        uint32_t cnt = (uint32_t)node->data.func.holds_dep_count;
        MirHoldsDep *deps = arena_alloc(arena, sizeof(*deps) * cnt);
        for (uint32_t i = 0; i < cnt; ++i) {
            deps[i].dst_param = (uint32_t)node->data.func.holds_deps[i].dst_param;
            deps[i].src_param = (uint32_t)node->data.func.holds_deps[i].src_param;
        }
        mir_set_holds_deps(m, fn, deps, cnt);
    }
    OverloadEntry *oe = arena_alloc(arena, sizeof(*oe));
    oe->source_name = arena_strdup(arena, fname);
    oe->mir_name = fn->name;
    oe->fn = fn;
    oe->decl = node;
    oe->next = bm->overloads;
    bm->overloads = oe;
    return oe;
}

static int build_block_reachable(BuildCtx *ctx, uint32_t target) {
    uint32_t count = ctx->fn->block_count;
    unsigned char *seen = arena_alloc(ctx->arena, count);
    uint32_t *queue = arena_alloc(ctx->arena, count * sizeof(*queue));
    memset(seen, 0, count);
    uint32_t head = 0, tail = 0;
    queue[tail++] = 0;
    seen[0] = 1;
    while (head < tail) {
        uint32_t block = queue[head++];
        if (block == target) return 1;
        const MirBlock *bb = &ctx->fn->blocks[block];
        const MirTerm *term = &bb->term;
        uint32_t successors[2] = { term->target, term->else_target };
        uint32_t n = term->kind == MIR_TERM_COND_BR ? 2 : term->kind == MIR_TERM_BR ? 1 : 0;
        if (n == 2 && term->cond_local < ctx->fn->local_count &&
            ctx->fn->locals[term->cond_local].is_temp) {
            for (uint32_t j = bb->inst_count; j > 0; --j) {
                const MirInst *in = &bb->insts[j - 1];
                if (in->dst_local != term->cond_local) continue;
                if (in->op == MIR_OP_CONST_BOOL) {
                    if (!in->int_imm) successors[0] = successors[1];
                    n = 1;
                }
                break;
            }
        }
        for (uint32_t i = 0; i < n; ++i) {
            uint32_t next = successors[i];
            if (next >= count || seen[next]) continue;
            seen[next] = 1;
            queue[tail++] = next;
        }
    }
    return 0;
}

static void lower_function_body(BuildMod *bm, OverloadEntry *oe, MirDiagList *diags) {
    MirFunc *fn = oe->fn;
    ASTNode *node = oe->decl;
    if (!fn || fn->block_count > 0 || !node || !node->data.func.body) return;
    const char *prev_file = bm->mod->cur_build_file;
    bm->mod->cur_build_file = fn->file ? fn->file : bm->mod->source_file;
    TorchModelEntry *owner_model = NULL;
    if (fn->name) {
        const char *sep = strstr(fn->name, "__");
        if (sep) {
            size_t ml = (size_t)(sep - fn->name);
            char mn[128];
            if (ml > 0 && ml < sizeof(mn)) {
                memcpy(mn, fn->name, ml);
                mn[ml] = '\0';
                owner_model = torch_find_model(bm, mn);
            }
        }
    }
    BuildCtx ctx = { .arena = bm->arena, .bm = bm, .mod = bm->mod, .fn = fn, .diags = diags,
                     .module_name = node->module_name, .active_model = owner_model };
    for (uint32_t i = 0; i < fn->param_count; ++i)
        bind_local(&ctx, fn->params[i].name, fn->params[i].local_id);
    ctx.cur_bb = mir_add_block(bm->mod, fn, "entry");
    torch_check_param_shapes(&ctx);
    if (fn->name && !strcmp(fn->name, "main"))
        torch_emit_default_init(&ctx, fn->line);
    if (fn->ret_type->kind != MIR_TY_VOID && node->data.func.body->type == NODE_BLOCK &&
        (node->data.func.body->data.block.tail_expr != NULL || fn->assurance.is_math_fn)) {
        uint32_t rv = lower_expr_as(&ctx, node->data.func.body, fn->ret_type);
        if (fn->blocks[ctx.cur_bb].term.kind == MIR_TERM_NONE) {
            emit_defers_down_to(&ctx, 0);
            if (fn->blocks[ctx.cur_bb].term.kind == MIR_TERM_NONE && rv != MIR_NO_LOCAL) {
                fn->blocks[ctx.cur_bb].term = (MirTerm){
                    .kind = MIR_TERM_RET, .line = fn->line,
                    .has_ret_path = 1, .ret_path = mir_path_local(rv)
                };
            }
        }
    } else {
        lower_stmt(&ctx, node->data.func.body);
    }
    if (fn->blocks[ctx.cur_bb].term.kind == MIR_TERM_NONE) {
        emit_defers_down_to(&ctx, 0);
        if (fn->blocks[ctx.cur_bb].term.kind == MIR_TERM_NONE) {
            MirTermKind kind = MIR_TERM_RET;
            if (fn->ret_type->kind != MIR_TY_VOID) {
                if (build_block_reachable(&ctx, ctx.cur_bb))
                    mir_record_build_error(bm->mod, MIR_ERR_STRUCTURAL, fn->line, fn->name,
                                           fn->ret_type->kind == MIR_TY_RESULT || fn->ret_type->kind == MIR_TY_OPTION
                                               ? "fallible function may reach its end without a return value"
                                               : "non-void function may reach its end without a return value");
                kind = MIR_TERM_UNREACHABLE;
            }
            fn->blocks[ctx.cur_bb].term = (MirTerm){ .kind = kind, .line = fn->line };
        }
    }
    bm->mod->cur_build_file = prev_file;
}

static void synthesize_mutex_destructor(BuildMod *bm, MirStruct *s, MirDiagList *diags) {
    MirModule *m = bm->mod;
    Arena *arena = bm->arena;
    const char prefix[] = "__wky_drop_";
    size_t size = sizeof(prefix) + strlen(s->name);
    char *name = arena_alloc(arena, size);
    snprintf(name, size, "%s%s", prefix, s->name);
    MirType *void_type = mir_type_prim(m, MIR_TY_VOID);
    MirFunc *fn = mir_add_func(m, name, void_type, s->line);
    MirType *self_type = mir_type_struct(m, s->name, 0);
    uint32_t self = mir_add_local(m, fn, "self", self_type, 1, MIR_MODE_MUT, (int)s->line);
    BuildCtx ctx = { .arena = arena, .bm = bm, .mod = m, .fn = fn, .diags = diags };
    ctx.cur_bb = mir_add_block(m, fn, "entry");
    MirType *pointer_type = s->fields[0].type;
    uint32_t handle = new_temp(&ctx, pointer_type, s->line);
    mir_emit(m, fn, ctx.cur_bb, (MirInst){
        .op = MIR_OP_LOAD, .line = s->line, .dst_local = handle,
        .has_src_path = 1, .src_path = mir_path_field(arena, mir_path_local(self), 0)
    });
    ensure_runtime_extern(&ctx, "wky_mutex_destroy", void_type, 1, &pointer_type, s->line);
    MirCallArg *arg = arena_alloc(arena, sizeof(*arg));
    *arg = (MirCallArg){ .mode = MIR_MODE_COPY, .path = mir_path_local(handle) };
    mir_emit(m, fn, ctx.cur_bb, (MirInst){
        .op = MIR_OP_CALL, .line = s->line, .dst_local = MIR_NO_LOCAL,
        .callee_name = "wky_mutex_destroy", .args = arg, .arg_count = 1
    });
    fn->blocks[ctx.cur_bb].term = (MirTerm){ .kind = MIR_TERM_RET, .line = s->line };
    s->destructor = fn;
}

MirModule *mir_build_from_ast(Arena *arena, const char *module_name,
                              ASTNode *root, MirDiagList *diags) {
    MirModule *m = mir_module_new(arena, module_name);
    m->source_file = module_name ? arena_strdup(arena, module_name) : NULL;
    m->bounds_check_mode = 2; /* safe by default */
    m->target_simd_feature = wky_get_simd_target_feature()
        ? arena_strdup(arena, wky_get_simd_target_feature()) : NULL;
    m->target_simd_bytes = wky_simd_native_bytes(m->target_simd_feature, m->target_abi);
    if (!root) return m;
    m->is_proof_only = root->is_proof_only;
    m->uses_torch = root->uses_torch;

    BuildMod bm;
    memset(&bm, 0, sizeof(bm));
    bm.arena = arena;
    bm.mod = m;

    /* Pass 0: register type aliases (`alias Foo = Bar;`) and PyTorch imports/defaults/models */
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type == NODE_ALIAS && n->data.alias.name && n->data.alias.target_type) {
            AliasEntry *ae = arena_alloc(arena, sizeof(*ae));
            ae->name = arena_strdup(arena, n->data.alias.name);
            ae->target = n->data.alias.target_type;
            ae->next = bm.aliases;
            bm.aliases = ae;
        } else if (n->type == NODE_IMPORT) {
            torch_register_import(&bm, n);
        } else if (n->type == NODE_TORCH_DEFAULT) {
            torch_register_default(&bm, n);
        } else if (n->type == NODE_MODEL_DECL) {
            torch_register_model(&bm, n);
        }
    }

    /* Pass 1a: register enums (`enum Name { ... }`) */
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type != NODE_ENUM_DECL || !n->data.enum_decl.name) continue;
        uint32_t vc = 0;
        for (EnumVariant *ev = n->data.enum_decl.variants; ev; ev = ev->next) vc++;
        MirEnumVariant *vars = vc ? arena_alloc(arena, sizeof(*vars) * vc) : NULL;
        uint32_t vi = 0;
        for (EnumVariant *ev = n->data.enum_decl.variants; ev; ev = ev->next, ++vi) {
            memset(&vars[vi], 0, sizeof(vars[vi]));
            vars[vi].name = ev->name;
            vars[vi].tag = ev->tag;
            vars[vi].payload_count = ev->payload_count > 0 ? (uint32_t)ev->payload_count : 0;
            vars[vi].is_from = ev->is_from;
            for (uint32_t pi = 0; pi < vars[vi].payload_count && pi < 16; ++pi)
                vars[vi].payload_types[pi] = lower_type_bm(&bm, ev->payload_types[pi], resolve_src_line(n->line), n->data.enum_decl.name);
            if (vars[vi].is_from) {
                if (vars[vi].payload_count != 1) {
                    mir_record_build_error(m, MIR_ERR_STRUCTURAL, resolve_src_line(n->line),
                                           n->data.enum_decl.name,
                                           "@from enum variant must have exactly one payload field");
                } else {
                    for (uint32_t pj = 0; pj < vi; ++pj) {
                        if (vars[pj].is_from && vars[pj].payload_count == 1 &&
                            mir_types_equal(vars[pj].payload_types[0], vars[vi].payload_types[0])) {
                            mir_record_build_error(m, MIR_ERR_STRUCTURAL, resolve_src_line(n->line),
                                                   n->data.enum_decl.name,
                                                   "duplicate @from variant for the same source type in enum");
                        }
                    }
                }
            }
        }
        MirEnum *me = mir_add_enum(m, n->data.enum_decl.name, vars, vc, n->is_pub, resolve_src_line(n->line));
        if (me && n->data.enum_decl.type_param_count > 0) {
            me->type_param_count = (uint32_t)n->data.enum_decl.type_param_count;
            for (uint32_t tpi = 0; tpi < me->type_param_count && tpi < 8u; ++tpi)
                me->type_params[tpi] = n->data.enum_decl.type_params[tpi]
                    ? arena_strdup(arena, n->data.enum_decl.type_params[tpi]) : NULL;
        }
    }

    /* Pass 1b: register refinement aliases (`type Price = u64 where it > 0;`). */
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type == NODE_ALIAS && n->data.alias.refinement_expr && n->data_type) {
            MirType *bt = lower_type_bm(&bm, n->data_type, resolve_src_line(n->line), n->data.alias.name);
            mir_add_refinement(m, n->data.alias.name, bt, n->data.alias.refinement_expr,
                               resolve_src_line(n->line));
        }
    }

    /* Pass 1c: register structs (`view struct`, `unique struct`, `@c_layout`, `@packed`, `@c_union`, `@inv`). */
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type != NODE_STRUCT_DECL) continue;
        if (n->data.struct_decl.type_param_count > 0) continue; /* skip unspecialized generic templates */
        if (mir_find_struct(m, n->data.struct_decl.name)) {
            char msg[192];
            snprintf(msg, sizeof(msg), "duplicate struct declaration '%s' in MIR module",
                     n->data.struct_decl.name);
            mir_record_build_error(m, MIR_ERR_STRUCTURAL,
                                   resolve_src_line(n->line),
                                   n->data.struct_decl.name, msg);
            continue;
        }
        StructAstEntry *se = arena_alloc(arena, sizeof(*se));
        se->name = arena_strdup(arena, n->data.struct_decl.name);
        se->decl = n;
        se->next = bm.struct_asts;
        bm.struct_asts = se;

        uint32_t fc = 0;
        for (ASTNode *f = n->data.struct_decl.fields; f; f = f->next) fc++;
        MirField *fields = fc ? arena_alloc(arena, sizeof(*fields) * fc) : NULL;
        uint32_t i = 0;
        for (ASTNode *f = n->data.struct_decl.fields; f; f = f->next, ++i) {
            fields[i].name = f->data.var_decl.name;
            fields[i].type = lower_type_bm(&bm, f->data_type, resolve_src_line(f->line), n->data.struct_decl.name);
            fields[i].is_pub = f->is_pub;
            fields[i].line = resolve_src_line(f->line);
        }
        MirStruct *s = mir_add_struct(m, n->data.struct_decl.name,
                                      n->data.struct_decl.is_view,
                                      n->data.struct_decl.is_unique,
                                      fields, fc);
        s->is_opaque = n->data.struct_decl.is_opaque;
        s->is_c_layout = n->data.struct_decl.is_c_layout;
        s->is_packed = n->data.struct_decl.is_packed;
        s->is_c_union = n->data.struct_decl.is_c_union;
        s->is_lambda = n->data.struct_decl.is_lambda;
        s->lambda_kind = n->data.struct_decl.lambda_kind;
        s->lambda_has_mut_borrow = n->data.struct_decl.lambda_has_mut_borrow;
        s->lambda_call_fn = n->data.struct_decl.lambda_call_fn
            ? arena_strdup(arena, n->data.struct_decl.lambda_call_fn) : NULL;
        s->lambda_box_call = n->data.struct_decl.lambda_box_call
            ? arena_strdup(arena, n->data.struct_decl.lambda_box_call) : NULL;
        s->lambda_box_drop = n->data.struct_decl.lambda_box_drop
            ? arena_strdup(arena, n->data.struct_decl.lambda_box_drop) : NULL;
        s->lambda_cb_fn = n->data.struct_decl.lambda_cb_fn
            ? arena_strdup(arena, n->data.struct_decl.lambda_cb_fn) : NULL;
        s->is_pub = n->is_pub;
        s->line = resolve_src_line(n->line);
        s->align_bytes = (uint32_t)n->data.struct_decl.align_bytes;
        s->inv_expr = n->data.struct_decl.inv_expr
            ? arena_strdup(arena, n->data.struct_decl.inv_expr) : NULL;
    }
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type != NODE_IMPL_BLOCK || n->data.impl.type_param_count) continue;
        MirStruct *s = mir_find_struct(m, n->data.impl.struct_name);
        if (!s) continue;
        for (ASTNode *method = n->data.impl.methods; method; method = method->next)
            if (method->type == NODE_FUNC_DECL && method->data.func.is_destructor) s->is_unique = 1;
    }
    mir_compute_struct_flags(m);

    /* Pass 1c: register module globals and concrete associated constants. */
    ASTNode **runtime_init_globals = NULL;
    uint32_t runtime_init_cnt = 0, runtime_init_cap = 0;
    for (ASTNode *top = root->next; top; top = top->next) {
        int impl = top->type == NODE_IMPL_BLOCK;
        if (impl && top->data.impl.type_param_count) continue;
        for (ASTNode *n = impl ? top->data.impl.methods : top; n; n = impl ? n->next : NULL) {
            if ((n->type == NODE_VAR_DECL || n->type == NODE_CONST_DECL) && n->data.var_decl.is_orbit) {
                LocalBind *binding = arena_alloc(arena, sizeof(*binding));
                binding->name = n->data.var_decl.name;
                binding->local_id = MIR_NO_LOCAL;
                binding->orbit = n;
                binding->next = bm.global_orbits;
                bm.global_orbits = binding;
                continue;
            }
            if (!register_global(&bm, n)) continue;
            if (runtime_init_cnt == runtime_init_cap) {
                uint32_t nc = runtime_init_cap ? runtime_init_cap * 2 : 8;
                ASTNode **grown = arena_alloc(arena, sizeof(*grown) * nc);
                if (runtime_init_cnt) memcpy(grown, runtime_init_globals, sizeof(*grown) * runtime_init_cnt);
                runtime_init_globals = grown;
                runtime_init_cap = nc;
            }
            runtime_init_globals[runtime_init_cnt++] = n;
        }
    }

    /* Pass 2: pre-register all extern and user function signatures (preserving overload order). */
    OverloadEntry **bodies = NULL;
    uint32_t body_count = 0, body_cap = 0;
    for (ASTNode *n = root->next; n; n = n->next) {
        if (n->type == NODE_EXTERN_FN) {
            MirFunc *fn = mir_add_func(m, n->data.extern_fn.name,
                                       lower_type_bm(&bm, n->data.extern_fn.ret_type, resolve_src_line(n->line), n->data.extern_fn.name),
                                       resolve_src_line(n->line));
            fn->is_extern = 1;
            fn->is_variadic = n->data.extern_fn.is_variadic;
            fn->is_c_abi = n->data.extern_fn.is_c_abi;
            fn->is_pub = n->is_pub;
            fn->assurance.is_no_abort = n->data.extern_fn.is_no_abort;
            fn->assurance.is_total = n->data.extern_fn.is_total;
            fn->assurance.is_noalloc = n->data.extern_fn.is_noalloc;
            fn->assurance.is_fallible_alloc = n->data.extern_fn.is_fallible_alloc;
            fn->assurance.max_depth = n->data.extern_fn.max_depth;
            if (n->data.extern_fn.requires_expr)
                fn->requires_expr = arena_strdup(arena, n->data.extern_fn.requires_expr);
            if (n->data.extern_fn.ensures_expr)
                fn->ensures_expr = arena_strdup(arena, n->data.extern_fn.ensures_expr);
            if (n->data.extern_fn.ensures_ok_expr)
                fn->ensures_ok_expr = arena_strdup(arena, n->data.extern_fn.ensures_ok_expr);
            if (n->data.extern_fn.ensures_err_expr)
                fn->ensures_err_expr = arena_strdup(arena, n->data.extern_fn.ensures_err_expr);
            fn->assurance.has_unverified_ffi = 1;
            fn->assurance.is_trusted_extern = n->data.extern_fn.is_trusted;
            if (n->data.extern_fn.has_explicit_effects) {
                fn->assurance.has_explicit_effects = 1;
                fn->assurance.effect_mask = n->data.extern_fn.effect_mask;
            } else {
                fn->assurance.effect_mask = WKY_EFF_ALL;
            }
            for (ASTNode *arg = n->data.extern_fn.args; arg; arg = arg->next) {
                MirType *pt = lower_type_bm(&bm, arg->data_type, resolve_src_line(arg->line), fn->name);
                MirAccessMode mode = param_access_mode(m, arg, pt);
                mir_add_local(m, fn, arg->data.var_decl.name, pt, 1, mode, (int)resolve_src_line(arg->line));
            }
            OverloadEntry *oe = arena_alloc(arena, sizeof(*oe));
            oe->source_name = fn->name;
            oe->mir_name = fn->name;
            oe->fn = fn;
            oe->decl = n;
            oe->next = bm.overloads;
            bm.overloads = oe;
        } else if (n->type == NODE_FUNC_DECL &&
                   !n->data.func.is_pipeline_fused &&
                   (n->data.func.body || n->data.func.spec_body_expr) &&
                   (!n->data.func.type_param_count ||
                    n->data.func.is_spec_fn ||
                    (n->data.func.is_proof_fn && n->data.func.induction_param))) {
            OverloadEntry *oe = register_function_signature(&bm, n);
            if (oe && n->data.func.body && !n->data.func.type_param_count) {
                if (body_count == body_cap) {
                    uint32_t nc = body_cap ? body_cap * 2 : 32;
                    OverloadEntry **grown = arena_alloc(arena, sizeof(*grown) * nc);
                    if (body_count) memcpy(grown, bodies, sizeof(*grown) * body_count);
                    bodies = grown; body_cap = nc;
                }
                bodies[body_count++] = oe;
            }
        } else if (n->type == NODE_MODEL_DECL) {
            for (ASTNode *meth = n->data.model_decl.methods; meth; meth = meth->next) {
                if (meth->type == NODE_FUNC_DECL && meth->data.func.body) {
                    OverloadEntry *oe = register_function_signature(&bm, meth);
                    if (oe) {
                        if (body_count == body_cap) {
                            uint32_t nc = body_cap ? body_cap * 2 : 32;
                            OverloadEntry **grown = arena_alloc(arena, sizeof(*grown) * nc);
                            if (body_count) memcpy(grown, bodies, sizeof(*grown) * body_count);
                            bodies = grown; body_cap = nc;
                        }
                        bodies[body_count++] = oe;
                    }
                }
            }
        } else if (n->type == NODE_IMPL_BLOCK && !n->data.impl.type_param_count) {
            /* The frontend checks conformance and specializes generic impls.
             * Their concrete methods use the same direct-call lowering as inherent methods. */
            for (ASTNode *meth = n->data.impl.methods; meth; meth = meth->next) {
                if (meth->type == NODE_FUNC_DECL && meth->data.func.body) {
                    if (meth->data.func.is_constructor) {
                        MirType *ret = lower_type_bm(&bm, meth->data.func.ret_type,
                            resolve_src_line(meth->line), meth->data.func.name);
                        if (ret->kind != MIR_TY_STRUCT || !ret->name ||
                            strcmp(ret->name, n->data.impl.struct_name)) {
                            mir_record_build_error(m, MIR_ERR_STRUCTURAL, resolve_src_line(meth->line),
                                meth->data.func.name, "constructor must return its enclosing struct");
                            continue;
                        }
                    }
                    OverloadEntry *oe = register_function_signature(&bm, meth);
                    if (oe) {
                        if (meth->data.func.is_destructor) {
                            MirStruct *s = mir_find_struct(m, n->data.impl.struct_name);
                            if (!s || s->destructor) {
                                mir_record_build_error(m, MIR_ERR_STRUCTURAL, resolve_src_line(meth->line),
                                    meth->data.func.name, "a struct must have at most one destructor");
                            } else {
                                s->destructor = oe->fn;
                                s->is_unique = 1;
                            }
                        }
                        if (body_count == body_cap) {
                            uint32_t nc = body_cap ? body_cap * 2 : 32;
                            OverloadEntry **grown = arena_alloc(arena, sizeof(*grown) * nc);
                            if (body_count) memcpy(grown, bodies, sizeof(*grown) * body_count);
                            bodies = grown; body_cap = nc;
                        }
                        bodies[body_count++] = oe;
                    }
                }
            }
        }
    }

    /* Pass 2b: link model inheritance + validate overrides, synthesize constructors and @kernel autodiff loops. */
    for (MirStruct *s = m->structs; s; s = s->next)
        if (s->field_count == 2 && !strncmp(s->name, "wky_mutex$$", 11))
            synthesize_mutex_destructor(&bm, s, diags);
    torch_link_model_bases(&bm);
    for (TorchModelEntry *tm = bm.torch_models; tm; tm = tm->next)
        torch_synthesize_model_ctor(&bm, tm, diags);
    for (uint32_t i = 0; i < body_count; ++i) {
        if (bodies[i]->fn && bodies[i]->fn->is_kernel)
            torch_synthesize_kernel(&bm, bodies[i]->fn, bodies[i]->decl, diags);
    }

    /* Pass 3: lower concrete function, model-method, @kernel, and impl-method bodies. */
    for (uint32_t i = 0; i < body_count; ++i) {
        if (bodies[i]->fn && bodies[i]->fn->is_kernel)
            torch_lower_kernel_body(&bm, bodies[i]->fn, bodies[i]->decl, diags);
        else
            lower_function_body(&bm, bodies[i], diags);
    }

    /* Pass 4: synthesize __wky_globals_init() if any mutable globals have non-constant initializers. */
    if (!m->is_proof_only && (runtime_init_cnt > 0 || bm.global_orbits)) {
        MirFunc *ginit = mir_add_func(m, "__wky_globals_init", mir_type_prim(m, MIR_TY_VOID), 0);
        BuildCtx gctx = { .arena = arena, .bm = &bm, .mod = m, .fn = ginit, .diags = diags, .in_unsafe = 1 };
        gctx.cur_bb = mir_add_block(m, ginit, "entry");
        for (LocalBind *binding = bm.global_orbits; binding; binding = binding->next)
            check_orbit_declaration(&gctx, binding, resolve_src_line(binding->orbit->line));
        for (uint32_t i = 0; i < runtime_init_cnt; ++i) {
            ASTNode *gn = runtime_init_globals[i];
            gctx.module_name = gn->module_name;
            uint32_t gln = resolve_src_line(gn->line);
            uint32_t gid = lookup_or_bind_global(&gctx, gn->data.var_decl.name, gln);
            if (gid == MIR_NO_LOCAL) continue;
            MirType *gty = ginit->locals[gid].type;
            uint32_t val = lower_expr_as(&gctx, gn->data.var_decl.init, gty);
            if (val != MIR_NO_LOCAL) {
                mir_emit(m, ginit, gctx.cur_bb, (MirInst){
                    .op = MIR_OP_GLOBAL_STORE, .line = gln, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = mir_path_local(gid),
                    .has_src_path = 1, .src_path = mir_path_local(val),
                    .has_dst_overwrite = 1
                });
            }
        }
        if (ginit->blocks[gctx.cur_bb].term.kind == MIR_TERM_NONE)
            ginit->blocks[gctx.cur_bb].term = (MirTerm){ .kind = MIR_TERM_RET, .line = 0 };
    }
    return m;
}
