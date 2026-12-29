#include "mir_build_internal.h"

MirFunc *ensure_stdc_fn(MirModule *m, const char *name) {
    MirFunc *ex = mir_find_func(m, name);
    if (ex) return ex;
    MirType *v = mir_type_prim(m, MIR_TY_VOID);
    MirType *p = mir_type_prim(m, MIR_TY_RAW_PTR);
    MirType *i32 = mir_type_prim(m, MIR_TY_I32);
    MirType *i64 = mir_type_prim(m, MIR_TY_I64);
    MirType *f64 = mir_type_prim(m, MIR_TY_F64);
    MirFunc *fn = NULL;
    if (!strcmp(name, "printf") || !strcmp(name, "scanf")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "fmt", p, 1, MIR_MODE_COPY, 0);
        fn->is_variadic = 1;
    } else if (!strcmp(name, "fprintf") || !strcmp(name, "sprintf")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "dst", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "fmt", p, 1, MIR_MODE_COPY, 0);
        fn->is_variadic = 1;
    } else if (!strcmp(name, "snprintf")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "dst", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "sz", i64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "fmt", p, 1, MIR_MODE_COPY, 0);
        fn->is_variadic = 1;
    } else if (!strcmp(name, "puts") || !strcmp(name, "atoi") || !strcmp(name, "unlink") || !strcmp(name, "rmdir") || !strcmp(name, "system") || !strcmp(name, "remove")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "a0", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "putchar") || !strcmp(name, "abs") || !strcmp(name, "close")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "a0", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strlen") || !strcmp(name, "atol")) {
        fn = mir_add_func(m, name, i64, 0);
        mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strcmp")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "a", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "b", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strncmp") || !strcmp(name, "memcmp")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "a", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "b", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "n", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strcpy") || !strcmp(name, "strcat") || !strcmp(name, "strstr") || !strcmp(name, "fopen")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "a", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "b", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strncpy") || !strcmp(name, "memcpy") || !strcmp(name, "memmove")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "a", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "b", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "n", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "memset")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "a", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "c", i32, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "n", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strchr")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "c", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "malloc")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "n", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "calloc")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "nmemb", i64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "sz", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "realloc")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "ptr", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "sz", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "free")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "ptr", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "exit")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "code", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "abort")) {
        fn = mir_add_func(m, name, v, 0);
    } else if (!strcmp(name, "fclose") || !strcmp(name, "fflush")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "fp", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "fread") || !strcmp(name, "fwrite")) {
        fn = mir_add_func(m, name, i64, 0);
        mir_add_local(m, fn, "buf", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "sz", i64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "cnt", i64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "fp", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "fseek")) {
        fn = mir_add_func(m, name, i32, 0);
        mir_add_local(m, fn, "fp", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "off", i64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "whence", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "ftell")) {
        fn = mir_add_func(m, name, i64, 0);
        mir_add_local(m, fn, "fp", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "getenv")) {
        fn = mir_add_func(m, name, p, 0);
        mir_add_local(m, fn, "k", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "write") || !strcmp(name, "read")) {
        fn = mir_add_func(m, name, i64, 0);
        mir_add_local(m, fn, "fd", i32, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "buf", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "n", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "sqrt") || !strcmp(name, "sin") || !strcmp(name, "cos") ||
               !strcmp(name, "tan") || !strcmp(name, "fabs") || !strcmp(name, "floor") ||
               !strcmp(name, "ceil") || !strcmp(name, "round") || !strcmp(name, "log") ||
               !strcmp(name, "exp")) {
        fn = mir_add_func(m, name, f64, 0);
        mir_add_local(m, fn, "x", f64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "pow") || !strcmp(name, "fmin") || !strcmp(name, "fmax") || !strcmp(name, "fmod")) {
        fn = mir_add_func(m, name, f64, 0);
        mir_add_local(m, fn, "x", f64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "y", f64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strtod")) {
        fn = mir_add_func(m, name, f64, 0);
        mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "end", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "strtol")) {
        fn = mir_add_func(m, name, i64, 0);
        mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "end", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "base", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "labs")) {
        fn = mir_add_func(m, name, i64, 0);
        mir_add_local(m, fn, "x", i64, 1, MIR_MODE_COPY, 0);
    } else {
        /* Generic C extern fallback (variadic i32) for other stdc.* symbols */
        fn = mir_add_func(m, name, i32, 0);
        fn->is_variadic = 1;
    }
    fn->is_extern = 1;
    fn->is_stdc_builtin = 1;
    fn->assurance.has_unverified_ffi = 1;
    fn->assurance.has_explicit_effects = 1;
    if (!strcmp(name, "system")) {
        fn->assurance.effect_mask = WKY_EFF_ALL;
    } else if (!strcmp(name, "printf") || !strcmp(name, "puts") || !strcmp(name, "putchar")) {
        fn->assurance.effect_mask = WKY_EFF_STDOUT | WKY_EFF_SYSCALL | WKY_EFF_FFI;
    } else if (!strcmp(name, "malloc") || !strcmp(name, "calloc") || !strcmp(name, "realloc")) {
        fn->assurance.effect_mask = WKY_EFF_ALLOC | WKY_EFF_FFI;
    } else if (!strcmp(name, "fopen") || !strcmp(name, "fclose") || !strcmp(name, "fread") ||
               !strcmp(name, "fwrite") || !strcmp(name, "fseek") || !strcmp(name, "ftell") ||
               !strcmp(name, "read") || !strcmp(name, "write") || !strcmp(name, "close") ||
               !strcmp(name, "remove") || !strcmp(name, "unlink") || !strcmp(name, "rmdir")) {
        fn->assurance.effect_mask = WKY_EFF_FS | WKY_EFF_SYSCALL | WKY_EFF_FFI;
    } else if (!strcmp(name, "fprintf") || !strcmp(name, "fflush") || !strcmp(name, "scanf") ||
               !strcmp(name, "getenv") || !strcmp(name, "exit") || !strcmp(name, "abort")) {
        fn->assurance.effect_mask = WKY_EFF_SYSCALL | WKY_EFF_FFI;
    } else {
        fn->assurance.effect_mask = WKY_EFF_FFI;
    }
    return fn;
}

MirFunc *ensure_std_fn(MirModule *m, const char *qual) {
    MirType *v = mir_type_prim(m, MIR_TY_VOID);
    MirType *p = mir_type_prim(m, MIR_TY_RAW_PTR);
    MirType *i32 = mir_type_prim(m, MIR_TY_I32);
    MirType *i64 = mir_type_prim(m, MIR_TY_I64);
    MirType *u8s = mir_type_view_slice(m, MIR_ORIGIN_READ, mir_type_prim(m, MIR_TY_U8));
    if (!strcmp(qual, "std.process.exit")) {
        MirFunc *fn = mir_find_func(m, "exit");
        if (!fn) {
            fn = mir_add_func(m, "exit", v, 0);
            mir_add_local(m, fn, "code", i32, 1, MIR_MODE_COPY, 0);
            fn->is_extern = 1;
            fn->assurance.effect_mask |= WKY_EFF_FFI;
        }
        return fn;
    }
    if (!strcmp(qual, "std.io.puts")) {
        MirFunc *fn = mir_find_func(m, "puts");
        if (!fn) {
            fn = mir_add_func(m, "puts", i32, 0);
            mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
            fn->is_extern = 1;
            fn->assurance.effect_mask |= WKY_EFF_STDOUT;
        }
        return fn;
    }
    if (!strcmp(qual, "std.io.eputs")) {
        MirFunc *fn = mir_find_func(m, "__wky_std_eputs");
        if (!fn) {
            fn = mir_add_func(m, "__wky_std_eputs", i64, 0);
            mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
            fn->is_extern = 1;
            fn->assurance.effect_mask |= WKY_EFF_STDERR;
        }
        return fn;
    }
    if (!strcmp(qual, "std.process.arg_count")) {
        MirFunc *fn = mir_find_func(m, "__wky_arg_count");
        if (!fn) {
            fn = mir_add_func(m, "__wky_arg_count", i32, 0);
            fn->is_extern = 1;
            fn->is_runtime_builtin = 1;
            fn->assurance.has_explicit_effects = 1;
            fn->assurance.effect_mask = WKY_EFF_PURE;
        }
        return fn;
    }
    if (!strcmp(qual, "std.process.arg_at")) {
        MirFunc *fn = mir_find_func(m, "__wky_arg_at");
        if (!fn) {
            fn = mir_add_func(m, "__wky_arg_at", u8s, 0);
            mir_add_local(m, fn, "idx", i32, 1, MIR_MODE_COPY, 0);
            fn->is_extern = 1;
            fn->is_runtime_builtin = 1;
            fn->assurance.has_explicit_effects = 1;
            fn->assurance.effect_mask = WKY_EFF_PURE;
            /* The OS keeps argv storage alive for the process. */
            fn->has_explicit_from = 1;
        }
        return fn;
    }
    return NULL;
}

int extract_member_chain(const ASTNode *n, char *buf, size_t cap) {
    if (!n) return 0;
    if (n->type == NODE_VAR_REF && n->data.var_ref.name) {
        snprintf(buf, cap, "%s", n->data.var_ref.name);
        return 1;
    }
    if (n->type == NODE_MEMBER_ACCESS && n->data.member_access.member) {
        char pre[256];
        if (!extract_member_chain(n->data.member_access.object, pre, sizeof(pre))) return 0;
        snprintf(buf, cap, "%s.%s", pre, n->data.member_access.member);
        return 1;
    }
    return 0;
}

int call_arity_matches(const MirFunc *fn, uint32_t argc) {
    return fn->is_variadic ? argc >= fn->param_count : argc == fn->param_count;
}

/* Map parameter order to source order, leaving evaluation order to the caller. */
int map_named_arguments(const MirFunc *fn, ASTNode *const *args, uint32_t argc,
                               uint32_t *source_indices) {
    if (!call_arity_matches(fn, argc)) return 0;
    for (uint32_t i = 0; i < argc; ++i) source_indices[i] = UINT32_MAX;
    uint32_t pos = 0;
    for (uint32_t ai = 0; ai < argc; ++ai) {
        uint32_t pi = 0;
        if (args[ai]->has_arg_label) {
            for (; pi < fn->param_count; ++pi)
                if (!strcmp(fn->params[pi].name, args[ai]->arg_label)) break;
            if (pi == fn->param_count || source_indices[pi] != UINT32_MAX) return 0;
        } else {
            while (pos < argc && source_indices[pos] != UINT32_MAX) pos++;
            if (pos == argc) return 0;
            pi = pos++;
        }
        source_indices[pi] = ai;
    }
    return 1;
}

/* Match overloaded functions by source name, arity, and argument types. */
const MirFunc *resolve_overload(BuildCtx *ctx, const char *source_name,
                                       uint32_t argc, MirType **arg_types, ASTNode *const *named_args,
                                       const char *module) {
    const MirFunc *exact = NULL;
    const MirFunc *compat = NULL;
    const MirFunc *any_name = NULL;
    uint32_t *source_indices = named_args ? arena_alloc(ctx->arena, argc * sizeof(*source_indices)) : NULL;
    int compat_score_best = -1;
    for (const OverloadEntry *e = ctx->bm->overloads; e; e = e->next) {
        if (strcmp(e->source_name, source_name)) continue;
        if (module && (!e->decl->module_name || strcmp(e->decl->module_name, module))) continue;
        any_name = e->fn;
        const MirFunc *f = e->fn;
        if (!call_arity_matches(f, argc)) continue;
        if (named_args && !map_named_arguments(f, named_args, argc, source_indices)) continue;
        int all_exact = 1;
        int score = 0;
        for (uint32_t i = 0; i < f->param_count && i < argc; ++i) {
            const MirType *pt = f->params[i].type;
            const MirType *at = arg_types[named_args ? source_indices[i] : i];
            if (!pt || !at) { all_exact = 0; continue; }
            if (mir_types_equal(pt, at)) { score += 4; continue; }
            all_exact = 0;
            /* Unwrap view_ref receiver / slice decay / numeric widening */
            if (pt->kind == MIR_TY_VIEW_REF && pt->inner && mir_types_equal(pt->inner, at)) { score += 3; continue; }
            if (pt->kind == MIR_TY_VIEW_SLICE && at->kind == MIR_TY_ARRAY && pt->inner && mir_types_equal(pt->inner, at->inner)) { score += 2; continue; }
            if (is_int_type(pt) && is_int_type(at)) { score += 1; continue; }
            if (is_float_type(pt) && is_float_type(at)) { score += 1; continue; }
            score -= 10;
        }
        if (all_exact) { exact = f; break; }
        if (score > compat_score_best) { compat_score_best = score; compat = f; }
    }
    if (exact) return exact;
    if (compat) return compat;
    const MirFunc *direct = module ? NULL : mir_find_func(ctx->mod, source_name);
    return direct ? direct : any_name;
}

/* Try resolving an enum constructor name ("Enum_Variant" or bare "Variant"). */
int find_enum_ctor(const MirModule *m, const char *cname, const MirType *hint_ty,
                          const MirEnum **enum_out, uint32_t *var_idx_out) {
    if (!m || !cname) return 0;
    /* Priority 1: hint_ty names an enum */
    if (hint_ty && hint_ty->kind == MIR_TY_ENUM && hint_ty->name) {
        const MirEnum *e = mir_find_enum(m, hint_ty->name);
        if (e) {
            size_t elen = strlen(e->name);
            const char *vname = cname;
            if (!strncmp(cname, e->name, elen) && cname[elen] == '_')
                vname = cname + elen + 1;
            for (uint32_t i = 0; i < e->variant_count; ++i) {
                if (!strcmp(e->variants[i].name, vname)) {
                    *enum_out = e;
                    *var_idx_out = i;
                    return 1;
                }
            }
        }
    }
    /* Priority 2: qualified Enum_Variant */
    for (const MirEnum *e = m->enums; e; e = e->next) {
        if (e->type_param_count > 0) continue;
        size_t elen = strlen(e->name);
        if (!strncmp(cname, e->name, elen) && cname[elen] == '_') {
            const char *vname = cname + elen + 1;
            for (uint32_t i = 0; i < e->variant_count; ++i) {
                if (!strcmp(e->variants[i].name, vname)) {
                    *enum_out = e;
                    *var_idx_out = i;
                    return 1;
                }
            }
        }
    }
    /* Priority 3: bare Variant */
    for (const MirEnum *e = m->enums; e; e = e->next) {
        if (e->type_param_count > 0) continue;
        for (uint32_t i = 0; i < e->variant_count; ++i) {
            if (!strcmp(e->variants[i].name, cname)) {
                *enum_out = e;
                *var_idx_out = i;
                return 1;
            }
        }
    }
    return 0;
}



uint32_t borrow_call_argument(BuildCtx *ctx, const MirFunc *target, uint32_t param,
                                    MirPath path, const MirType *actual, uint32_t line) {
    if (!target || param >= target->param_count || !actual) return MIR_NO_LOCAL;
    MirType *type = target->params[param].type;
    if (!type || actual->kind == MIR_TY_VIEW_REF) return MIR_NO_LOCAL;
    int raw_receiver = type->kind == MIR_TY_RAW_PTR && param == 0 &&
                       target->has_receiver && actual->kind != MIR_TY_RAW_PTR;
    int slice = type->kind == MIR_TY_VIEW_SLICE && (actual->kind == MIR_TY_ARRAY || actual->kind == MIR_TY_VEC);
    if (type->kind != MIR_TY_VIEW_REF && !raw_receiver && !slice) return MIR_NO_LOCAL;
    uint32_t local = new_temp(ctx, type, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = slice ? MIR_OP_SUBVIEW :
              (!raw_receiver && type->access == MIR_ORIGIN_READ ? MIR_OP_LOAN_READ : MIR_OP_LOAN_MUT),
        .line = line, .dst_local = local, .has_src_path = 1, .src_path = path
    });
    return local;
}

uint32_t lower_expr_as(BuildCtx *ctx, ASTNode *n, MirType *expected_ty) {
    if (!n) return MIR_NO_LOCAL;
    uint32_t saved_col = ctx->mod->cur_build_col;
    if (n->column > 0) ctx->mod->cur_build_col = (uint32_t)n->column;
    uint32_t r = lower_expr_as_impl(ctx, n, expected_ty);
    if (r != MIR_NO_LOCAL && requires_checked_conversion(ctx->fn->locals[r].type, expected_ty))
        r = checked_conversion(ctx, mir_path_local(r), expected_ty, resolve_src_line(n->line));
    if (expected_ty && expected_ty->kind == MIR_TY_RAW_PTR && r != MIR_NO_LOCAL) {
        MirType *actual = ctx->fn->locals[r].type;
        MirTypeKind pointee = expected_ty->inner ? expected_ty->inner->kind : MIR_TY_VOID;
        if (n->type == NODE_STRING_LIT && (pointee == MIR_TY_VOID || pointee == MIR_TY_CHAR ||
                                          pointee == MIR_TY_U8 || pointee == MIR_TY_I8)) {
            uint32_t pointer = new_temp(ctx, expected_ty, resolve_src_line(n->line));
            MirCallArg *arg = arena_alloc(ctx->arena, sizeof(*arg));
            *arg = (MirCallArg){.mode = MIR_MODE_READ, .path = mir_path_local(r)};
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_INTRINSIC, .line = resolve_src_line(n->line), .dst_local = pointer,
                .callee_name = "__wky_slice_data", .args = arg, .arg_count = 1, .is_static_origin = 1
            });
            r = pointer;
        } else if (actual->kind == MIR_TY_ARRAY && mir_types_equal(expected_ty->inner, actual->inner)) {
            if (ctx->fn->locals[r].is_const) {
                mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, resolve_src_line(n->line),
                                       ctx->fn->name, "cannot decay an immutable binding to a raw pointer");
                return MIR_NO_LOCAL;
            }
            uint32_t pointer = new_temp(ctx, expected_ty, resolve_src_line(n->line));
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LOAN_READ, .line = resolve_src_line(n->line), .dst_local = pointer,
                .has_src_path = 1, .src_path = mir_path_local(r)
            });
            r = pointer;
        }
    }
    if (expected_ty && r != MIR_NO_LOCAL && r < ctx->fn->local_count) {
        MirType *actual = ctx->fn->locals[r].type;
        uint32_t lline = resolve_src_line(n->line);
        if (expected_ty->kind == MIR_TY_CALLBACK && actual && actual->kind == MIR_TY_STRUCT) {
            const MirStruct *ls = mir_find_struct(ctx->mod, actual->name);
            if (ls && ls->is_lambda) {
                if (ls->field_count != 0 || ls->lambda_kind != 0) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, lline, ctx->fn->name,
                                           "capturing, mutable, or once lambda cannot convert to callback<...>");
                    return MIR_NO_LOCAL;
                }
                const MirFunc *cfn = mir_find_func(ctx->mod, ls->lambda_call_fn);
                int sig_ok = cfn && cfn->param_count == expected_ty->cb_param_count &&
                             mir_types_equal(cfn->ret_type, expected_ty->cb_ret);
                for (uint32_t pi = 0; sig_ok && pi < cfn->param_count; ++pi)
                    if (!mir_types_equal(cfn->params[pi].type, expected_ty->cb_params[pi].type))
                        sig_ok = 0;
                if (!sig_ok) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, lline, ctx->fn->name,
                                           "lambda signature does not match callback<...>");
                    return MIR_NO_LOCAL;
                }
                uint32_t cb_dst = new_temp(ctx, expected_ty, lline);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_FUNC_ADDR, .line = lline, .dst_local = cb_dst,
                    .callee_name = cfn->name
                });
                r = cb_dst;
            }
        } else if (expected_ty->kind == MIR_TY_BOX_LAMBDA && actual && actual->kind == MIR_TY_STRUCT) {
            const MirStruct *ls = mir_find_struct(ctx->mod, actual->name);
            if (ls && ls->is_lambda) {
                if (ls->lambda_kind > expected_ty->lambda_kind) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, lline, ctx->fn->name,
                                           "cannot box mutable/once lambda into a weaker box_lambda kind");
                    return MIR_NO_LOCAL;
                }
                const MirFunc *cfn = mir_find_func(ctx->mod, ls->lambda_call_fn);
                uint32_t p_off = (ls->field_count > 0 || ls->lambda_kind == 2) ? 1u : 0u;
                int sig_ok = cfn && cfn->param_count == expected_ty->cb_param_count + p_off &&
                             mir_types_equal(cfn->ret_type, expected_ty->cb_ret);
                for (uint32_t pi = 0; sig_ok && pi < expected_ty->cb_param_count; ++pi) {
                    if (!mir_types_equal(cfn->params[pi + p_off].type, expected_ty->cb_params[pi].type) ||
                        cfn->params[pi + p_off].mode != expected_ty->cb_params[pi].mode)
                        sig_ok = 0;
                }
                if (!sig_ok) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, lline, ctx->fn->name,
                                           "lambda signature does not match box_lambda<...>");
                    return MIR_NO_LOCAL;
                }
                uint32_t bdst = new_temp(ctx, expected_ty, lline);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_BOX_LAMBDA_NEW, .line = lline, .dst_local = bdst,
                    .has_src_path = 1, .src_path = mir_path_local(r),
                    .callee_name = ls->lambda_box_call,
                    .aux_name = ls->field_count > 0 ? ls->lambda_box_drop : NULL,
                    .int_imm = ls->field_count > 0 ? 1 : 0
                });
                r = bdst;
            }
        } else if (expected_ty->kind == MIR_TY_STRUCT && actual && actual->kind == MIR_TY_CALLBACK) {
            const MirStruct *ls = mir_find_struct(ctx->mod, expected_ty->name);
            if (ls && ls->is_lambda && ls->field_count == 0) {
                const MirFunc *cfn = ls->lambda_call_fn ? mir_find_func(ctx->mod, ls->lambda_call_fn) : NULL;
                uint32_t p_off = (ls->lambda_kind == 2 || (cfn && cfn->param_count == actual->cb_param_count + 1u &&
                                  cfn->params[0].type && cfn->params[0].type->kind == MIR_TY_STRUCT &&
                                  cfn->params[0].type->name && !strcmp(cfn->params[0].type->name, ls->name))) ? 1u : 0u;
                int sig_ok = cfn && cfn->param_count == actual->cb_param_count + p_off &&
                             mir_types_equal(cfn->ret_type, actual->cb_ret);
                for (uint32_t pi = 0; sig_ok && pi < actual->cb_param_count; ++pi) {
                    if (!mir_types_equal(cfn->params[pi + p_off].type, actual->cb_params[pi].type) ||
                        cfn->params[pi + p_off].mode != actual->cb_params[pi].mode)
                        sig_ok = 0;
                }
                const char *fn_nm = NULL;
                const MirBlock *bb = &ctx->fn->blocks[ctx->cur_bb];
                for (uint32_t ii = bb->inst_count; ii > 0; --ii) {
                    if (bb->insts[ii - 1].dst_local == r && bb->insts[ii - 1].op == MIR_OP_FUNC_ADDR) {
                        fn_nm = bb->insts[ii - 1].callee_name;
                        break;
                    }
                }
                if (!sig_ok || !ls->lambda_cb_fn ||
                    (fn_nm && strcmp(fn_nm, ls->lambda_cb_fn) != 0)) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, lline, ctx->fn->name,
                                           "function does not match lambda bound wrapper");
                    return MIR_NO_LOCAL;
                }
                uint32_t ldst = new_temp(ctx, expected_ty, lline);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CONST_NULL, .line = lline, .dst_local = ldst, .is_static_origin = 1
                });
                r = ldst;
            }
        } else if (expected_ty->kind == MIR_TY_BOX_LAMBDA && actual && actual->kind == MIR_TY_CALLBACK) {
            /* Plain named function value -> zero-alloc box_lambda. */
            const char *fn_nm = NULL;
            const MirBlock *bb = &ctx->fn->blocks[ctx->cur_bb];
            for (uint32_t ii = bb->inst_count; ii > 0; --ii) {
                if (bb->insts[ii - 1].dst_local == r && bb->insts[ii - 1].op == MIR_OP_FUNC_ADDR) {
                    fn_nm = bb->insts[ii - 1].callee_name;
                    break;
                }
            }
            const MirFunc *cfn = fn_nm ? mir_find_func(ctx->mod, fn_nm) : NULL;
            if (!cfn || cfn->param_count != expected_ty->cb_param_count ||
                !mir_types_equal(cfn->ret_type, expected_ty->cb_ret)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, lline, ctx->fn->name,
                                       "function signature does not match box_lambda<...>");
                return MIR_NO_LOCAL;
            }
            for (uint32_t pi = 0; pi < cfn->param_count; ++pi) {
                if (!mir_types_equal(cfn->params[pi].type, expected_ty->cb_params[pi].type) ||
                    cfn->params[pi].mode != expected_ty->cb_params[pi].mode) {
                    mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, lline, ctx->fn->name,
                                           "function parameter signature does not match box_lambda<...>");
                    return MIR_NO_LOCAL;
                }
            }
            size_t tn_len = strlen(cfn->name) + 16;
            char *tname = arena_alloc(ctx->arena, tn_len);
            snprintf(tname, tn_len, "$$fnbox__%s", cfn->name);
            uint32_t bdst = new_temp(ctx, expected_ty, lline);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_BOX_LAMBDA_NEW, .line = lline, .dst_local = bdst,
                .has_src_path = 1, .src_path = mir_path_local(r),
                .callee_name = tname, .aux_name = cfn->name, .int_imm = 0
            });
            r = bdst;
        }
    }
    ctx->mod->cur_build_col = saved_col;
    return r;
}

uint32_t lower_expr(BuildCtx *ctx, ASTNode *n) {
    return lower_expr_as(ctx, n, NULL);
}

static int orbit_inst_is_pure(BuildCtx *ctx, const MirInst *in, uint32_t first_temp) {
    switch (in->op) {
    case MIR_OP_CONST_INT: case MIR_OP_CONST_FLOAT: case MIR_OP_CONST_BOOL:
    case MIR_OP_CONST_NULL: case MIR_OP_CONST_STR: case MIR_OP_COPY: case MIR_OP_LOAD:
    case MIR_OP_SIZEOF: case MIR_OP_CAST: case MIR_OP_UNOP: case MIR_OP_CMP:
    case MIR_OP_CHECKED_BINOP: case MIR_OP_WRAP_BINOP:
    case MIR_OP_ENUM_TAG: case MIR_OP_SLICE_LEN: case MIR_OP_SLICE_SUB: case MIR_OP_LOAN_READ:
        return 1;
    case MIR_OP_SUBVIEW:
        return in->dst_local < ctx->fn->local_count &&
               ctx->fn->locals[in->dst_local].type->access != MIR_ORIGIN_MUT;
    case MIR_OP_END_LOAN:
        return in->dst_local >= first_temp && in->dst_local < ctx->fn->local_count &&
               ctx->fn->locals[in->dst_local].type->access == MIR_ORIGIN_READ;
    case MIR_OP_STORE:
        return in->has_dst_path && in->dst_path.root_local >= first_temp &&
               ctx->fn->locals[in->dst_path.root_local].is_temp;
    case MIR_OP_CALL: {
        const MirFunc *target = mir_find_func(ctx->mod, in->callee_name);
        return target && !target->is_extern && !target->is_unsafe &&
               (target->is_pure || target->assurance.is_pure);
    }
    default:
        return 0;
    }
}

uint32_t lower_orbit(BuildCtx *ctx, LocalBind *binding, uint32_t line) {
    ASTNode *decl = binding->orbit;
    if (binding->evaluating) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "a derived binding cannot depend on itself");
        return MIR_NO_LOCAL;
    }
    binding->evaluating = 1;
    LocalBind *saved = ctx->binds;
    const char *module = ctx->module_name;
    ctx->binds = binding->orbit_scope;
    ctx->module_name = decl->module_name;
    uint32_t first_block = ctx->cur_bb;
    uint32_t first_inst = ctx->fn->blocks[first_block].inst_count;
    uint32_t new_blocks = ctx->fn->block_count;
    uint32_t first_temp = ctx->fn->local_count;
    MirType *type = lower_type(ctx, decl->data_type, line);
    uint32_t value = lower_expr_as(ctx, decl->data.var_decl.init, type);
    ctx->binds = saved;
    ctx->module_name = module;
    binding->evaluating = 0;
    for (uint32_t b = first_block; b < ctx->fn->block_count; b = b == first_block ? new_blocks : b + 1) {
        const MirBlock *block = &ctx->fn->blocks[b];
        for (uint32_t i = b == first_block ? first_inst : 0; i < block->inst_count; ++i) {
            if (!orbit_inst_is_pure(ctx, &block->insts[i], first_temp)) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "orbit requires a side-effect-free expression");
                return MIR_NO_LOCAL;
            }
        }
    }
    if (value != MIR_NO_LOCAL && !mir_type_is_copy(ctx->mod, ctx->fn->locals[value].type)) {
        mir_record_build_error(ctx->mod, MIR_ERR_OWNERSHIP, line, ctx->fn->name,
                               "a derived binding must produce a Copy value");
        return MIR_NO_LOCAL;
    }
    return value;
}

void check_orbit_declaration(BuildCtx *ctx, LocalBind *binding, uint32_t line) {
    uint32_t saved = ctx->cur_bb;
    ctx->cur_bb = mir_add_block(ctx->mod, ctx->fn, "orbit_check");
    (void)lower_orbit(ctx, binding, line);
    if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_UNREACHABLE, .line = line };
    ctx->cur_bb = saved;
}

MirType *deduce_ast_type(BuildCtx *ctx, ASTNode *n, uint32_t line) {
    if (!n) return mir_type_prim(ctx->mod, MIR_TY_I32);
    if (n->data_type) return lower_type(ctx, n->data_type, line);
    if (n->type == NODE_VAR_REF && n->data.var_ref.name) {
        uint32_t id = lookup_or_bind_global(ctx, n->data.var_ref.name, line);
        if (id != MIR_NO_LOCAL && ctx->fn->locals[id].type)
            return ctx->fn->locals[id].type;
    }
    if (n->type == NODE_MEMBER_ACCESS && n->data.member_access.object) {
        MirType *ot = deduce_ast_type(ctx, n->data.member_access.object, line);
        if (ot && ot->kind == MIR_TY_NN_MODULE)
            return torch_deduce_module_member_type(ctx, ot, n->data.member_access.member, line);
        if (ot && ot->kind == MIR_TY_TENSOR && n->data.member_access.member) {
            if (!strcmp(n->data.member_access.member, "grad"))
                return mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
            if (!strcmp(n->data.member_access.member, "ndim") || !strcmp(n->data.member_access.member, "numel"))
                return mir_type_prim(ctx->mod, MIR_TY_I64);
            return mir_type_prim(ctx->mod, MIR_TY_I32);
        }
    }
    if (n->type == NODE_INDEX && n->data.index.object) {
        MirType *ot = deduce_ast_type(ctx, n->data.index.object, line);
        if (ot && ot->kind == MIR_TY_NN_MODULE)
            return mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
        if (ot && ot->kind == MIR_TY_TENSOR)
            return mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
    }
    MirPath p;
    if (lower_path(ctx, n, &p)) {
        MirType *pt = mir_path_type(ctx, &p);
        if (pt) return pt;
    }
    return mir_type_prim(ctx->mod, MIR_TY_I32);
}

void check_opaque_value_type(BuildCtx *ctx, const MirType *t, uint32_t line) {
    if (!t || t->kind != MIR_TY_STRUCT || !t->name) return;
    const MirStruct *s = mir_find_struct(ctx->mod, t->name);
    if (s && s->is_opaque) {
        char msg[256];
        snprintf(msg, sizeof(msg), "opaque C struct '%s' requires a pointer", s->name);
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name, msg);
    }
}

void check_union_access(BuildCtx *ctx, const MirPath *p, uint32_t line) {
    if (ctx->in_unsafe || ctx->fn->is_unsafe || !p || p->root_local >= ctx->fn->local_count) return;
    const MirType *t = ctx->fn->locals[p->root_local].type;
    for (uint32_t i = 0; i < p->proj_count && t; ++i) {
        if (p->projs[i].kind == MIR_PROJ_FIELD) {
            while (t && (t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_OWNER ||
                         t->kind == MIR_TY_HEAP || t->kind == MIR_TY_RAW_PTR))
                t = t->inner;
            if (t && t->kind == MIR_TY_STRUCT && t->name) {
                const MirStruct *s = mir_find_struct(ctx->mod, t->name);
                if (s && s->is_c_union) {
                    mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                           "accessing a C union member requires an unsafe block");
                    return;
                }
                t = (s && p->projs[i].field_index < s->field_count) ? s->fields[p->projs[i].field_index].type : NULL;
            } else break;
        } else if (p->projs[i].kind == MIR_PROJ_INDEX || p->projs[i].kind == MIR_PROJ_DEREF) {
            t = t->inner;
        }
    }
}

int validate_callback_type(const MirModule *m, const MirType *t) {
    if (!t || t->kind != MIR_TY_CALLBACK) return 1;
    for (uint32_t pass = 0; pass <= t->cb_param_count; ++pass) {
        const MirType *pt = (pass == 0) ? t->cb_ret : t->cb_params[pass - 1].type;
        if (!pt) continue;
        if (pt->kind == MIR_TY_STRUCT) {
            const MirStruct *s = mir_find_struct(m, pt->name);
            if (!s || !s->is_c_layout || s->is_opaque) return 0;
        }
    }
    return 1;
}

