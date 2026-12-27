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

uint32_t lower_comparison(BuildCtx *ctx, MirSubOp cmp, uint32_t l, uint32_t r, uint32_t line) {
    if (is_byte_slice_type(ctx->fn->locals[l].type) && is_byte_slice_type(ctx->fn->locals[r].type)) {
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
    }
    uint32_t dst = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CMP, .sub_op = cmp, .line = line, .dst_local = dst,
        .has_src_path = 1, .src_path = mir_path_local(l),
        .has_src2_path = 1, .src2_path = mir_path_local(r)
    });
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
        MirType *lt = ty;
        /* Respect expected integer/float type on integer/float literals for exact width! */
        if (expected_ty &&
            ((is_int_type(expected_ty) && is_int_type(ty) &&
              integer_fits(expected_ty, literal_integer_value(ty, (int64_t)n->data.literal.i64_val))) ||
             (is_float_type(expected_ty) && (is_float_type(ty) || is_int_type(ty))))) {
            lt = expected_ty;
        }
        uint32_t dst = new_temp(ctx, lt, line);
        MirInst in = { .op = MIR_OP_CONST_INT, .line = line, .dst_local = dst,
                       .int_imm = (int64_t)n->data.literal.i64_val };
        if (is_float_type(lt)) {
            in.op = MIR_OP_CONST_FLOAT;
            in.float_imm = (n->data_type &&
                            (n->data_type->kind == TYPE_F16 || n->data_type->kind == TYPE_BF16 ||
                             n->data_type->kind == TYPE_F32 || n->data_type->kind == TYPE_F64))
                               ? n->data.literal.f_val
                               : (double)n->data.literal.i64_val;
        } else if (lt->kind == MIR_TY_BOOL) {
            in.op = MIR_OP_CONST_BOOL;
            in.int_imm = n->data.literal.i64_val ? 1 : 0;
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
                        .line = line, .dst_local = dst, .int_imm = g->init_int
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
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_NULL, .line = line, .dst_local = dst, .is_static_origin = 1
        });
        if (lit_ty->kind == MIR_TY_ARRAY) {
            uint64_t pos = 0;
            for (StructInitItem *it = n->data.struct_lit.items; it; it = it->next) {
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
                if (unw && (unw->kind == MIR_TY_VIEW_SLICE || unw->kind == MIR_TY_VEC ||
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
                MirSymExpr sym = lower_sym_index(ctx, n->data.index.index);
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
    case NODE_SLICE_INDEX: {
        MirPath p;
        if (!lower_path(ctx, n->data.slice_index.object, &p)) {
            uint32_t obj = lower_expr(ctx, n->data.slice_index.object);
            if (obj == MIR_NO_LOCAL) return MIR_NO_LOCAL;
            p = mir_path_local(obj);
        }
        MirType *bt = mir_path_type(ctx, &p);
        MirType *unw = (bt && bt->kind == MIR_TY_VIEW_REF && bt->inner) ? bt->inner : bt;
        if (unw && unw->kind == MIR_TY_RAW_PTR) {
            if (!ctx->in_unsafe && !ctx->fn->is_unsafe) {
                mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, line, ctx->fn->name,
                                       "slicing a raw pointer requires an unsafe block");
                return MIR_NO_LOCAL;
            }
            if (!n->data.slice_index.end) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "slicing a raw pointer requires an explicit upper bound");
                return MIR_NO_LOCAL;
            }
        }
        MirType *elem_ty = (unw && unw->inner) ? unw->inner : mir_type_prim(ctx->mod, MIR_TY_U8);
        MirType *sty = mir_type_view_slice(ctx->mod, MIR_ORIGIN_READ, elem_ty);
        int64_t flags = 0;
        uint32_t start_l = MIR_NO_LOCAL, end_l = MIR_NO_LOCAL;
        if (n->data.slice_index.start) {
            start_l = lower_expr_as(ctx, n->data.slice_index.start, mir_type_prim(ctx->mod, MIR_TY_I64));
            flags |= 1;
        }
        if (n->data.slice_index.end) {
            end_l = lower_expr_as(ctx, n->data.slice_index.end, mir_type_prim(ctx->mod, MIR_TY_I64));
            flags |= 2;
        }
        if (n->data.slice_index.is_inclusive) flags |= 4;
        uint32_t dst = new_temp(ctx, sty, line);
        MirInst in = {
            .op = MIR_OP_SLICE_SUB, .line = line, .dst_local = dst,
            .has_src_path = 1, .src_path = p,
            .int_imm = flags, .is_unchecked = ctx->in_unchecked
        };
        if (start_l != MIR_NO_LOCAL) {
            in.has_src2_path = 1;
            in.src2_path = mir_path_local(start_l);
        }
        if (end_l != MIR_NO_LOCAL) {
            MirCallArg *ea = arena_alloc(ctx->arena, sizeof(*ea));
            memset(ea, 0, sizeof(*ea));
            ea->path = mir_path_local(end_l);
            ea->mode = MIR_MODE_COPY;
            in.args = ea;
            in.arg_count = 1;
        }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, in);
        return dst;
    }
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
        if (is_cmp && is_byte_slice_type(lt) && is_byte_slice_type(rt))
            return lower_comparison(ctx, sub, l, r, line);
        if (is_byte_slice_type(lt) || is_byte_slice_type(rt)) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "byte slices support comparison; use std.text for concatenation");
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
                !mir_types_equal(tt, et)) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "callback branches require matching signatures");
                return MIR_NO_LOCAL;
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
                vp = mir_path_local(tmp != MIR_NO_LOCAL ? tmp : 0);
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
        if (cname && !strcmp(cname, "atomic_new") && n->data.call.args && !n->data.call.args->next) {
            MirType *val_ty = NULL;
            if (expected_ty && expected_ty->kind == MIR_TY_STRUCT && expected_ty->name) {
                MirStruct *ms = mir_find_struct(ctx->mod, expected_ty->name);
                if (ms && ms->field_count >= 1) val_ty = ms->fields[0].type;
            }
            uint32_t iv = lower_expr_as(ctx, n->data.call.args, val_ty);
            uint32_t dst = new_temp(ctx, expected_ty ? expected_ty : ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_NULL, .line = line, .dst_local = dst, .is_static_origin = 1
            });
            if (iv != MIR_NO_LOCAL) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = mir_path_field(ctx->arena, mir_path_local(dst), 0),
                    .has_src_path = 1, .src_path = mir_path_local(iv)
                });
            }
            return dst;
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
            if (!ret_ty || ret_ty->kind != vt->kind ||
                (vt->kind == MIR_TY_RESULT && !mir_types_equal(ret_ty->error, vt->error))) {
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                       "try propagation requires a matching fallible return type");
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
                MirCallArg *ea = arena_alloc(ctx->arena, sizeof(*ea));
                memset(ea, 0, sizeof(*ea));
                ea->path = mir_path_local(ev); ea->mode = MIR_MODE_COPY;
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
                .kind = MIR_TERM_RET, .line = line,
                .has_ret_path = 1, .ret_path = mir_path_local(eret)
            };
            ctx->cur_bb = ok_bb;
            if (ok_ty->kind == MIR_TY_VOID) return MIR_NO_LOCAL;
            uint32_t dst = new_temp(ctx, ok_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_ENUM_PAYLOAD, .line = line, .dst_local = dst,
                .variant_index = 1, .field_index = 0,
                .has_src_path = 1, .src_path = mir_path_local(v)
            });
            return dst;
        }
        /* Option / Result constructors: Some/some(x), None/none(), Ok/ok(x), Err/err(e) */
        if (cname && !strcmp(cname, "some") &&
            n->data.call.args && !n->data.call.args->next) {
            MirType *inner_hint = (expected_ty && expected_ty->kind == MIR_TY_OPTION) ? expected_ty->inner : NULL;
            uint32_t v = lower_expr_as(ctx, n->data.call.args, inner_hint);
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
            uint32_t v = lower_expr_as(ctx, arg, ok_hint);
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
                args[ai].mode = MIR_MODE_COPY;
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
        if (cname && !resolved_builtin_fn &&
            (!strcmp(cname, "sum") || !strcmp(cname, "max") || !strcmp(cname, "min") || !strcmp(cname, "dot"))) {
            uint32_t argc = 0;
            for (ASTNode *a = n->data.call.args; a; a = a->next) argc++;
            uint32_t want = !strcmp(cname, "dot") ? 2u : 1u;
            int has_user = 0;
            for (const OverloadEntry *e = ctx->bm->overloads; e; e = e->next)
                if (!strcmp(e->source_name, cname) && e->fn->param_count == argc) { has_user = 1; break; }
            if (!has_user && argc == want) {
                MirCallArg *iargs = arena_alloc(ctx->arena, sizeof(*iargs) * argc);
                MirType *elem_ty = NULL;
                uint32_t ai = 0;
                for (ASTNode *a = n->data.call.args; a; a = a->next, ++ai) {
                    memset(&iargs[ai], 0, sizeof(*iargs));
                    if (!lower_path(ctx, a, &iargs[ai].path)) {
                        uint32_t t = lower_expr(ctx, a);
                        iargs[ai].path = mir_path_local(t != MIR_NO_LOCAL ? t : 0);
                    }
                    iargs[ai].mode = MIR_MODE_READ;
                    MirType *at = mir_path_type(ctx, &iargs[ai].path);
                    if (at && at->kind == MIR_TY_VIEW_REF && at->inner) at = at->inner;
                    if (!elem_ty && at && at->inner) elem_ty = at->inner;
                }
                MirType *ret_ty = elem_ty;
                if (!strcmp(cname, "sum") || !strcmp(cname, "dot")) {
                    ret_ty = (elem_ty && is_float_type(elem_ty))
                                 ? mir_type_prim(ctx->mod, MIR_TY_F64)
                                 : mir_type_prim(ctx->mod, MIR_TY_I64);
                }
                if (!ret_ty) ret_ty = ty;
                uint32_t dst = new_temp(ctx, ret_ty, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_INTRINSIC, .line = line, .dst_local = dst,
                    .callee_name = arena_strdup(ctx->arena, cname),
                    .args = iargs, .arg_count = argc
                });
                return dst;
            }
        }

        /* Regular direct call or indirect callback call! */
        uint32_t argc = 0;
        int has_named = 0;
        for (ASTNode *a = n->data.call.args; a; a = a->next) {
            argc++;
            if (a->has_arg_label) has_named = 1;
        }

        /* Check if `cname` actually refers to a local callback variable! */
        uint32_t cb_local = MIR_NO_LOCAL;
        if (cname && !resolved_builtin_fn && !import_module) {
            uint32_t lid = lookup_or_bind_global(ctx, cname, line);
            if (lid != MIR_NO_LOCAL && ctx->fn->locals[lid].type &&
                ctx->fn->locals[lid].type->kind == MIR_TY_CALLBACK) {
                cb_local = lid;
                cname = NULL;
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
            .op = target_fn ? MIR_OP_CALL : MIR_OP_CALL_INDIRECT,
            .line = line, .col = call_col, .dst_local = dst,
            .callee_name = target_fn ? target_fn->name : NULL,
            .args = args, .arg_count = argc
        };
        if (!target_fn) {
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
                    (at->kind != MIR_TY_CALLBACK || !mir_types_equal(pt, at))) {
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
    case NODE_MATCH:
        return lower_match_common(ctx, n, expected_ty, 1);
    case NODE_BLOCK: {
        /* Expression block (e.g. from `print`/`println` desugaring) */
        lower_stmt(ctx, n);
        return MIR_NO_LOCAL;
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

