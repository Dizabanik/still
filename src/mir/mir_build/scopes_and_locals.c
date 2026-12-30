#include "mir_build_internal.h"


uint32_t resolve_src_line(int raw_line) {
    if (raw_line <= 0) return 0;
    const char *file = NULL;
    int mapped = raw_line;
    still_diag_location(raw_line, &file, &mapped);
    return mapped > 0 ? (uint32_t)mapped : (uint32_t)raw_line;
}

const char *resolve_src_file(Arena *a, int raw_line, const char *fallback) {
    const char *file = fallback;
    int mapped = raw_line;
    if (raw_line > 0) still_diag_location(raw_line, &file, &mapped);
    return file ? arena_strdup(a, file) : fallback;
}










void mir_record_build_error(MirModule *m, MirDiagCode code, uint32_t line,
                                   const char *fn_name, const char *msg) {
    if (!m || m->has_build_error) return;
    m->has_build_error = 1;
    m->build_err_code = code;
    m->build_err_line = line;
    m->build_err_col = m->cur_build_col ? m->cur_build_col : 1u;
    m->build_err_file = m->cur_build_file ? m->cur_build_file : m->source_file;
    m->build_err_fn = fn_name ? arena_strdup(m->arena, fn_name) : "<module>";
    m->build_err_msg = msg ? arena_strdup(m->arena, msg) : "MIR build error";
}

static const Type *resolve_alias_type(const BuildMod *bm, const Type *t) {
    uint32_t guard = 0;
    while (t && t->kind == TYPE_ALIAS && guard++ < 32) {
        if (t->inner) {
            t = t->inner;
            continue;
        }
        if (bm && t->name) {
            int found = 0;
            for (const AliasEntry *a = bm->aliases; a; a = a->next) {
                if (!strcmp(a->name, t->name)) {
                    t = a->target;
                    found = 1;
                    break;
                }
            }
            if (found) continue;
        }
        break;
    }
    return t;
}

ASTNode *find_struct_ast(const BuildMod *bm, const char *name) {
    if (!bm || !name) return NULL;
    for (const StructAstEntry *e = bm->struct_asts; e; e = e->next)
        if (!strcmp(e->name, name)) return e->decl;
    return NULL;
}

MirType *lower_type_bm(BuildMod *bm, const Type *t, uint32_t line, const char *fn_name) {
    MirModule *m = bm->mod;
    t = resolve_alias_type(bm, t);
    if (!t) return mir_type_prim(m, MIR_TY_I32);
    if (t->value_expr || t->is_const_param) {
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, line, fn_name,
                               "unresolved compile-time value in a storage type");
        return mir_type_prim(m, MIR_TY_I32);
    }
    if (t->is_math_int) return mir_type_prim(m, MIR_TY_MATH_INT);
    MirType *res = NULL;
    switch (t->kind) {
    case TYPE_VOID:   res = mir_type_prim(m, MIR_TY_VOID); break;
    case TYPE_BOOL:   res = mir_type_prim(m, MIR_TY_BOOL); break;
    case TYPE_CHAR:   res = mir_type_prim(m, MIR_TY_CHAR); break;
    case TYPE_I8:     res = mir_type_prim(m, MIR_TY_I8); break;
    case TYPE_I16:    res = mir_type_prim(m, MIR_TY_I16); break;
    case TYPE_I32:    res = mir_type_prim(m, MIR_TY_I32); break;
    case TYPE_I64:    res = mir_type_prim(m, MIR_TY_I64); break;
    case TYPE_U8:     res = mir_type_prim(m, MIR_TY_U8); break;
    case TYPE_U16:    res = mir_type_prim(m, MIR_TY_U16); break;
    case TYPE_U32:    res = mir_type_prim(m, MIR_TY_U32); break;
    case TYPE_U64:    res = mir_type_prim(m, MIR_TY_U64); break;
    case TYPE_I128:   res = mir_type_prim(m, MIR_TY_I128); break;
    case TYPE_U128:   res = mir_type_prim(m, MIR_TY_U128); break;
    case TYPE_F16:    res = mir_type_prim(m, MIR_TY_F16); break;
    case TYPE_BF16:   res = mir_type_prim(m, MIR_TY_BF16); break;
    case TYPE_F32:    res = mir_type_prim(m, MIR_TY_F32); break;
    case TYPE_F64:    res = mir_type_prim(m, MIR_TY_F64); break;
    case TYPE_OWNER:  res = mir_type_owner(m, lower_type_bm(bm, t->inner, line, fn_name)); break;
    case TYPE_HEAP:   res = mir_type_heap(m, lower_type_bm(bm, t->inner, line, fn_name)); break;
    case TYPE_SHARED: res = mir_type_shared(m, lower_type_bm(bm, t->inner, line, fn_name), 0); break;
    case TYPE_ATOMIC_SHARED: res = mir_type_shared(m, lower_type_bm(bm, t->inner, line, fn_name), 1); break;
    case TYPE_ATOMIC: res = mir_type_atomic(m, lower_type_bm(bm, t->inner, line, fn_name)); break;
    case TYPE_VEC:    res = mir_type_vec(m, lower_type_bm(bm, t->inner, line, fn_name)); break;
    case TYPE_REF:
        res = mir_type_view_ref(m, t->origin_access == 2 ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                                lower_type_bm(bm, t->inner, line, fn_name));
        break;
    case TYPE_STRIDE:
        res = mir_type_stride(m, t->origin_access == 2 ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                              lower_type_bm(bm, t->inner, line, fn_name));
        break;
    case TYPE_SLICE:
        res = mir_type_view_slice(m, t->origin_access == 2 ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                                  lower_type_bm(bm, t->inner, line, fn_name));
        break;
    case TYPE_ARRAY:
        res = mir_type_array(m, lower_type_bm(bm, t->inner, line, fn_name),
                             t->array_len > 0 ? (uint64_t)t->array_len : 0);
        break;
    case TYPE_OPTION: res = mir_type_option(m, lower_type_bm(bm, t->inner, line, fn_name)); break;
    case TYPE_SEQ: {
        MirType *sq = mir_type_prim(m, MIR_TY_SEQ);
        sq->inner = lower_type_bm(bm, t->inner, line, fn_name);
        res = sq;
        break;
    }
    case TYPE_SIMD:
    case TYPE_SIMD_MASK:
        res = simd_lower_type_bm(bm, t, line, fn_name);
        break;
    case TYPE_TENSOR:
    case TYPE_NN_MODULE:
    case TYPE_OPTIM:
    case TYPE_DATALOADER:
    case TYPE_LR_SCHEDULER:
    case TYPE_GRAD_SCALER:
        res = torch_lower_type_bm(bm, t);
        break;
    case TYPE_RESULT:
        res = mir_type_result(m, lower_type_bm(bm, t->inner, line, fn_name),
                              lower_type_bm(bm, t->error, line, fn_name));
        break;
    case TYPE_PTR:
    case TYPE_AMP:
        if (t->borrowed) {
            res = mir_type_view_ref(m, MIR_ORIGIN_MUT, lower_type_bm(bm, t->inner, line, fn_name));
        } else {
            res = mir_type_prim(m, MIR_TY_RAW_PTR);
            res->inner = t->inner ? lower_type_bm(bm, t->inner, line, fn_name) : mir_type_prim(m, MIR_TY_U8);
        }
        break;
    case TYPE_STRUCT: {
        if (t->name && torch_find_model(bm, t->name)) {
            res = mir_type_torch_handle(m, MIR_TY_NN_MODULE, t->name);
            break;
        }
        MirStruct *s = t->name ? mir_find_struct(m, t->name) : NULL;
        if (!s && t->name && mir_find_enum(m, t->name)) {
            res = mir_type_prim(m, MIR_TY_ENUM);
            res->name = arena_strdup(m->arena, t->name);
        } else {
            res = mir_type_struct(m, t->name ? t->name : "anon", s ? s->is_view : 0);
        }
        break;
    }
    case TYPE_ALIAS: {
        /* Fallback if unresolved alias names a struct or enum. */
        if (t->name && mir_find_enum(m, t->name)) {
            res = mir_type_prim(m, MIR_TY_ENUM);
            res->name = arena_strdup(m->arena, t->name);
        } else {
            MirStruct *s = t->name ? mir_find_struct(m, t->name) : NULL;
            res = mir_type_struct(m, t->name ? t->name : "anon", s ? s->is_view : 0);
        }
        break;
    }
    case TYPE_ENUM:
        if (t->name && !strcmp(t->name, "memory_order")) {
            res = mir_type_prim(m, MIR_TY_I32);
            break;
        }
        res = mir_type_prim(m, MIR_TY_ENUM);
        res->name = t->name ? arena_strdup(m->arena, t->name) : "enum";
        break;
    case TYPE_CALLBACK: {
        uint32_t cnt = (t->arguments && t->argument_count > 0) ? (uint32_t)t->argument_count : 0;
        MirCallbackParam *ps = cnt ? arena_alloc(m->arena, sizeof(*ps) * cnt) : NULL;
        for (uint32_t i = 0; i < cnt; ++i) {
            ps[i].type = lower_type_bm(bm, t->arguments[i], line, fn_name);
            ps[i].mode = (t->arguments[i] && t->arguments[i]->borrowed) ? MIR_MODE_MUT : MIR_MODE_COPY;
        }
        res = mir_type_callback(m, ps, cnt, lower_type_bm(bm, t->inner, line, fn_name), NULL, 0);
        res->has_effect_bound = t->has_effect_bound;
        res->effect_bound = t->effect_bound;
        break;
    }
    case TYPE_BOX_LAMBDA: {
        uint32_t cnt = (t->arguments && t->argument_count > 0) ? (uint32_t)t->argument_count : 0;
        MirCallbackParam *ps = cnt ? arena_alloc(m->arena, sizeof(*ps) * cnt) : NULL;
        for (uint32_t i = 0; i < cnt; ++i) {
            ps[i].type = lower_type_bm(bm, t->arguments[i], line, fn_name);
            int pm = t->fn_param_modes[i];
            ps[i].mode = (pm == 2) ? MIR_MODE_MUT : ((pm == 3) ? MIR_MODE_TAKE : ((pm == 4) ? MIR_MODE_OUT : MIR_MODE_COPY));
        }
        res = mir_type_box_lambda(m, ps, cnt, lower_type_bm(bm, t->inner, line, fn_name),
                                  t->lambda_kind, t->has_effect_bound, t->effect_bound);
        break;
    }
    case TYPE_CHAN:
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, line, fn_name,
                               "legacy `chan<T>` type has been removed; use verified OS-thread `thread_send` channels");
        res = mir_type_prim(m, MIR_TY_I64);
        break;
    case TYPE_ARENA:
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, line, fn_name,
                               "legacy `arena` type has been removed; use `unique struct` with deterministic drops");
        res = mir_type_prim(m, MIR_TY_I64);
        break;
    case TYPE_INTERFACE_BOX:
    case TYPE_INTERFACE_VIEW:
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, line, fn_name,
                               "legacy dynamic `dyn<I>`/`view<I>` interface types have been removed; use concrete generics or `callback<...>`");
        res = mir_type_prim(m, MIR_TY_I64);
        break;
    case TYPE_HANDLE:
    case TYPE_RESOURCE:
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, line, fn_name,
                               "legacy `handle`/`resource` descriptor types have been removed; use `unique struct`");
        res = mir_type_prim(m, MIR_TY_I64);
        break;
    }
    if (res && t->is_secret) res->is_secret = 1;
    return res;
}

MirType *lower_type(BuildCtx *ctx, const Type *t, uint32_t line) {
    if (t && (t->kind == TYPE_SIMD || t->kind == TYPE_SIMD_MASK))
        return simd_lower_type(ctx, t, line);
    return lower_type_bm(ctx->bm, t, line, ctx->fn ? ctx->fn->name : "<module>");
}

const MirGlobal *mir_find_global(const MirModule *m, const char *name) {
    if (!m || !name) return NULL;
    for (const MirGlobal *g = m->globals; g; g = g->next)
        if (!strcmp(g->name, name)) return g;
    return NULL;
}

static LocalBind *lookup_binding(BuildCtx *ctx, const char *name) {
    if (!name) return NULL;
    for (LocalBind *b = ctx->binds; b; b = b->next) {
        if (b->name && !strcmp(b->name, name)) return b;
    }
    return NULL;
}

uint32_t lookup_local(BuildCtx *ctx, const char *name) {
    const LocalBind *b = lookup_binding(ctx, name);
    return b ? b->local_id : MIR_NO_LOCAL;
}

LocalBind *lookup_orbit(BuildCtx *ctx, const char *name) {
    LocalBind *b = lookup_binding(ctx, name);
    if (b) return b->orbit ? b : NULL;
    for (b = ctx->bm->global_orbits; b; b = b->next)
        if (!strcmp(b->name, name)) return b;
    return NULL;
}

uint32_t lookup_or_bind_global(BuildCtx *ctx, const char *name, uint32_t line) {
    uint32_t id = lookup_local(ctx, name);
    if (id != MIR_NO_LOCAL) return id;
    const MirGlobal *g = mir_find_global(ctx->mod, name);
    if (!g) return MIR_NO_LOCAL;
    for (uint32_t i = 0; i < ctx->fn->local_count; ++i)
        if (ctx->fn->locals[i].is_global && !strcmp(ctx->fn->locals[i].name, g->name)) return i;
    id = mir_add_local(ctx->mod, ctx->fn, g->name, g->type, 0, MIR_MODE_COPY, (int)line);
    ctx->fn->locals[id].is_global = 1;
    ctx->fn->locals[id].is_const = g->is_const;
    LocalBind *b = arena_alloc(ctx->arena, sizeof(*b));
    b->name = arena_strdup(ctx->arena, g->name);
    b->local_id = id;
    b->scope_depth = 0;
    b->next = ctx->binds;
    ctx->binds = b;
    return id;
}

void bind_local(BuildCtx *ctx, const char *name, uint32_t id) {
    LocalBind *b = arena_alloc(ctx->arena, sizeof(*b));
    b->name = name ? arena_strdup(ctx->arena, name) : NULL;
    b->local_id = id;
    b->scope_depth = ctx->scope_depth;
    b->next = ctx->binds;
    ctx->binds = b;
}

uint32_t new_temp(BuildCtx *ctx, MirType *type, uint32_t line) {
    char name[32];
    snprintf(name, sizeof(name), "_t%u", ctx->temp_seq++);
    uint32_t id = mir_add_local(ctx->mod, ctx->fn, name, type, 0, MIR_MODE_COPY, (int)line);
    ctx->fn->locals[id].is_temp = 1;
    if (ctx->mod && ctx->mod->emitting_ghost) ctx->fn->locals[id].is_ghost = 1;
    if (mir_type_has_destructor(ctx->mod, type)) bind_local(ctx, NULL, id);
    return id;
}

int is_int_type(const MirType *t) {
    if (!t) return 0;
    return t->kind == MIR_TY_I8 || t->kind == MIR_TY_I16 || t->kind == MIR_TY_I32 ||
           t->kind == MIR_TY_I64 || t->kind == MIR_TY_I128 ||
           t->kind == MIR_TY_U8 || t->kind == MIR_TY_U16 || t->kind == MIR_TY_U32 ||
           t->kind == MIR_TY_U64 || t->kind == MIR_TY_U128 ||
           t->kind == MIR_TY_CHAR;
}

int is_float_type(const MirType *t) {
    if (!t) return 0;
    return t->kind == MIR_TY_F16 || t->kind == MIR_TY_BF16 ||
           t->kind == MIR_TY_F32 || t->kind == MIR_TY_F64;
}

int is_byte_slice_type(const MirType *t) {
    return t && t->kind == MIR_TY_VIEW_SLICE && t->inner &&
           (t->inner->kind == MIR_TY_U8 || t->inner->kind == MIR_TY_CHAR);
}

int int_rank(const MirType *t) {
    if (!t) return 0;
    switch (t->kind) {
    case MIR_TY_BOOL: return 1;
    case MIR_TY_I8: case MIR_TY_U8: case MIR_TY_CHAR: return 2;
    case MIR_TY_I16: case MIR_TY_U16: return 3;
    case MIR_TY_I32: case MIR_TY_U32: case MIR_TY_ENUM: return 4;
    case MIR_TY_I64: case MIR_TY_U64: return 5;
    case MIR_TY_I128: case MIR_TY_U128: return 6;
    case MIR_TY_F16: case MIR_TY_BF16: return 7;
    case MIR_TY_F32: return 8;
    case MIR_TY_F64: return 9;
    default: return 0;
    }
}

int signed_integer_type(const MirType *t) {
    return t->kind == MIR_TY_I8 || t->kind == MIR_TY_I16 ||
           t->kind == MIR_TY_I32 || t->kind == MIR_TY_I64 ||
           t->kind == MIR_TY_I128;
}

static unsigned integer_width(const MirType *t) {
    switch (t->kind) {
    case MIR_TY_I8: case MIR_TY_U8: case MIR_TY_CHAR: return 8u;
    case MIR_TY_I16: case MIR_TY_U16: return 16u;
    case MIR_TY_I32: case MIR_TY_U32: return 32u;
    case MIR_TY_I64: case MIR_TY_U64: return 64u;
    case MIR_TY_I128: case MIR_TY_U128: return 128u;
    default: return 8u << (int_rank(t) - 2);
    }
}

int integer_fits_u128(const MirType *t, unsigned __int128 mag, int is_neg) {
    if (!t || !is_int_type(t)) return 0;
    int is_signed = signed_integer_type(t);
    unsigned bw = integer_width(t);
    if (bw == 128u) {
        if (!is_signed) return !is_neg;
        unsigned __int128 i128_max = (((unsigned __int128)1) << 127) - 1u;
        return is_neg ? (mag <= (((unsigned __int128)1) << 127)) : (mag <= i128_max);
    }
    if (is_signed) {
        unsigned __int128 pos_lim = (((unsigned __int128)1) << (bw - 1u)) - 1u;
        unsigned __int128 neg_lim = ((unsigned __int128)1) << (bw - 1u);
        return is_neg ? (mag <= neg_lim) : (mag <= pos_lim);
    }
    if (is_neg) return mag == 0;
    unsigned __int128 umax = (((unsigned __int128)1) << bw) - 1u;
    return mag <= umax;
}

int integer_fits(const MirType *t, __int128 value) {
    if (value < 0)
        return integer_fits_u128(t, (unsigned __int128)0 - (unsigned __int128)value, 1);
    return integer_fits_u128(t, (unsigned __int128)value, 0);
}

__int128 literal_integer_value(const MirType *t, int64_t bits) {
    return signed_integer_type(t) ? (__int128)bits : (__int128)(uint64_t)bits;
}

int requires_checked_conversion(const MirType *src, const MirType *dst) {
    if (!src || !is_int_type(dst)) return 0;
    if (is_float_type(src)) return 1;
    if (!is_int_type(src)) return 0;
    int from_signed = signed_integer_type(src);
    int to_signed = signed_integer_type(dst);
    int from_rank = int_rank(src), to_rank = int_rank(dst);
    return to_rank < from_rank || (from_signed && !to_signed) ||
        (!from_signed && to_signed && to_rank == from_rank);
}

uint32_t checked_conversion(BuildCtx *ctx, MirPath source, MirType *dst, uint32_t line) {
    uint32_t local = new_temp(ctx, dst, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CAST, .line = line, .dst_local = local, .cast_type = dst,
        .int_imm = MIR_CAST_CHECKED, .has_src_path = 1, .src_path = source
    });
    return local;
}

MirType *promote_numeric(MirModule *m, MirType *a, MirType *b) {
    if (!a) return b ? b : mir_type_prim(m, MIR_TY_I32);
    if (!b) return a;
    if (a->kind == b->kind) return a;
    int ra = int_rank(a), rb = int_rank(b);
    if (ra > rb) return a;
    if (rb > ra) return b;
    /* Same rank: prefer unsigned if one is unsigned and one is signed? In C/Whisky,
     * unsigned wins at same width (e.g. u64 & 15 where 15 is i32 -> u64; u32 + i32 -> u32). */
    if (a->kind == MIR_TY_U128 || b->kind == MIR_TY_U128) return mir_type_prim(m, MIR_TY_U128);
    if (a->kind == MIR_TY_U64 || b->kind == MIR_TY_U64) return mir_type_prim(m, MIR_TY_U64);
    if (a->kind == MIR_TY_U32 || b->kind == MIR_TY_U32) return mir_type_prim(m, MIR_TY_U32);
    if (a->kind == MIR_TY_U16 || b->kind == MIR_TY_U16) return mir_type_prim(m, MIR_TY_U16);
    if (a->kind == MIR_TY_U8 || b->kind == MIR_TY_U8) return mir_type_prim(m, MIR_TY_U8);
    return a;
}

uint32_t ensure_bool(BuildCtx *ctx, uint32_t val_id, uint32_t line) {
    if (val_id == MIR_NO_LOCAL || val_id >= ctx->fn->local_count) {
        uint32_t f = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_BOOL, .line = line, .dst_local = f, .int_imm = 0
        });
        return f;
    }
    MirType *vt = ctx->fn->locals[val_id].type;
    if (vt && vt->kind == MIR_TY_BOOL) return val_id;
    MirType *zt = vt ? vt : mir_type_prim(ctx->mod, MIR_TY_I32);
    uint32_t z = new_temp(ctx, zt, line);
    if (is_float_type(zt)) {
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_FLOAT, .line = line, .dst_local = z, .float_imm = 0.0
        });
    } else if (zt->kind == MIR_TY_RAW_PTR || zt->kind == MIR_TY_CALLBACK) {
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_NULL, .line = line, .dst_local = z, .is_static_origin = 1
        });
    } else {
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_INT, .line = line, .dst_local = z, .int_imm = 0
        });
    }
    uint32_t b = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CMP, .sub_op = MIR_CMP_NE, .line = line, .dst_local = b,
        .has_src_path = 1, .src_path = mir_path_local(val_id),
        .has_src2_path = 1, .src2_path = mir_path_local(z)
    });
    return b;
}

void emit_scope_drops_down_to(BuildCtx *ctx, uint32_t min_depth, uint32_t line) {
    for (LocalBind *b = ctx->binds; b; b = b->next) {
        if (b->scope_depth < min_depth) continue;
        uint32_t id = b->local_id;
        if (id >= ctx->fn->local_count) continue;
        const MirLocal *l = &ctx->fn->locals[id];
        if (l->is_param || l->is_global || l->is_ghost) continue;
        /* Even a Copy local can be the backing storage of a live borrow. */
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_END_SCOPE, .line = line, .dst_local = id
        });
    }
}


void emit_errdefers_lifo(BuildCtx *ctx) {
    if (ctx->in_errdefer || !ctx->errdefers) return;
    ctx->in_errdefer = 1;
    for (ErrDeferEntry *e = ctx->errdefers; e; e = e->next) {
        lower_stmt(ctx, e->stmt);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind != MIR_TERM_NONE) break;
    }
    ctx->in_errdefer = 0;
}

void emit_defers_down_to(BuildCtx *ctx, uint32_t min_depth) {
    if (ctx->in_defer || (!ctx->defers && !ctx->task_scopes && !ctx->lock_guards && !ctx->infer_guards && !ctx->hook_guards)) return;
    ctx->in_defer = 1;
    DeferEntry *de = ctx->defers;
    TaskScopeEntry *te = ctx->task_scopes;
    LockGuardEntry *lg = ctx->lock_guards;
    InferGuardEntry *ig = ctx->infer_guards;
    HookGuardEntry *hg = ctx->hook_guards;
    while ((de && de->scope_depth >= min_depth) ||
           (te && te->scope_depth >= min_depth) ||
           (lg && lg->scope_depth >= min_depth) ||
           (ig && ig->scope_depth >= min_depth) ||
           (hg && hg->scope_depth >= min_depth)) {
        if (hg && hg->scope_depth >= min_depth &&
            (!de || hg->scope_depth >= de->scope_depth) &&
            (!te || hg->scope_depth >= te->scope_depth) &&
            (!lg || hg->scope_depth >= lg->scope_depth) &&
            (!ig || hg->scope_depth >= ig->scope_depth)) {
            torch_emit_hook_restore(ctx, hg);
            hg = hg->next;
            continue;
        }
        if (ig && ig->scope_depth >= min_depth &&
            (!de || ig->scope_depth >= de->scope_depth) &&
            (!te || ig->scope_depth >= te->scope_depth) &&
            (!lg || ig->scope_depth >= lg->scope_depth)) {
            torch_emit_infer_restore(ctx, ig);
            ig = ig->next;
            continue;
        }
        if (lg && lg->scope_depth >= min_depth &&
            (!de || lg->scope_depth > de->scope_depth) &&
            (!te || lg->scope_depth > te->scope_depth)) {
            MirType *vp = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
            MirType *vt = mir_type_prim(ctx->mod, MIR_TY_VOID);
            if (lg->mu_b_ptr != MIR_NO_LOCAL) {
                MirType *ptys[2] = { vp, vp };
                ensure_runtime_extern(ctx, "wky_mutex_notify_all", vt, 1, ptys, lg->line);
                ensure_runtime_extern(ctx, "wky_mutex_unlock_pair", vt, 2, ptys, lg->line);
                MirCallArg *na = arena_alloc(ctx->arena, sizeof(*na));
                na[0] = (MirCallArg){ .mode = MIR_MODE_COPY, .path = mir_path_local(lg->mu_a_ptr) };
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CALL, .line = lg->line, .dst_local = MIR_NO_LOCAL,
                    .callee_name = "wky_mutex_notify_all", .args = na, .arg_count = 1
                });
                MirCallArg *nb = arena_alloc(ctx->arena, sizeof(*nb));
                nb[0] = (MirCallArg){ .mode = MIR_MODE_COPY, .path = mir_path_local(lg->mu_b_ptr) };
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CALL, .line = lg->line, .dst_local = MIR_NO_LOCAL,
                    .callee_name = "wky_mutex_notify_all", .args = nb, .arg_count = 1
                });
                MirCallArg *ua = arena_alloc(ctx->arena, sizeof(*ua) * 2);
                ua[0] = (MirCallArg){ .mode = MIR_MODE_COPY, .path = mir_path_local(lg->mu_a_ptr) };
                ua[1] = (MirCallArg){ .mode = MIR_MODE_COPY, .path = mir_path_local(lg->mu_b_ptr) };
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CALL, .line = lg->line, .dst_local = MIR_NO_LOCAL,
                    .callee_name = "wky_mutex_unlock_pair", .args = ua, .arg_count = 2
                });
            } else {
                MirType *ptys[1] = { vp };
                ensure_runtime_extern(ctx, "wky_mutex_notify_all", vt, 1, ptys, lg->line);
                ensure_runtime_extern(ctx, "wky_mutex_unlock", vt, 1, ptys, lg->line);
                MirCallArg *na = arena_alloc(ctx->arena, sizeof(*na));
                na[0] = (MirCallArg){ .mode = MIR_MODE_COPY, .path = mir_path_local(lg->mu_a_ptr) };
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CALL, .line = lg->line, .dst_local = MIR_NO_LOCAL,
                    .callee_name = "wky_mutex_notify_all", .args = na, .arg_count = 1
                });
                MirCallArg *ua = arena_alloc(ctx->arena, sizeof(*ua));
                ua[0] = (MirCallArg){ .mode = MIR_MODE_COPY, .path = mir_path_local(lg->mu_a_ptr) };
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CALL, .line = lg->line, .dst_local = MIR_NO_LOCAL,
                    .callee_name = "wky_mutex_unlock", .args = ua, .arg_count = 1
                });
            }
            lg = lg->next;
            continue;
        }
        if (te && te->scope_depth >= min_depth && (!de || te->scope_depth < de->scope_depth)) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_TASK_SCOPE_JOIN, .line = te->line, .dst_local = MIR_NO_LOCAL,
                .has_src_path = 1, .src_path = mir_path_local(te->scope_local)
            });
            te = te->next;
            continue;
        }
        LocalBind *saved = ctx->binds;
        for (DeferCapture *cap = de->captures; cap; cap = cap->next) {
            LocalBind *cb = arena_alloc(ctx->arena, sizeof(*cb));
            cb->name = cap->name;
            cb->local_id = cap->snap_local;
            cb->scope_depth = ctx->scope_depth;
            cb->next = ctx->binds;
            ctx->binds = cb;
        }
        lower_stmt(ctx, de->stmt);
        ctx->binds = saved;
        de = de->next;
        if (ctx->fn->blocks[ctx->cur_bb].term.kind != MIR_TERM_NONE) break;
    }
    ctx->in_defer = 0;
}

int field_index_of(const MirModule *m, const MirType *base, const char *field) {
    if (!base || !field) return -1;
    while (base && (base->kind == MIR_TY_VIEW_REF || base->kind == MIR_TY_OWNER ||
                    base->kind == MIR_TY_HEAP || base->kind == MIR_TY_SHARED ||
                    base->kind == MIR_TY_ATOMIC_SHARED || base->kind == MIR_TY_ATOMIC ||
                    base->kind == MIR_TY_RAW_PTR))
        base = base->inner;
    if (!base || base->kind != MIR_TY_STRUCT) return -1;
    const MirStruct *s = mir_find_struct(m, base->name);
    if (!s) return -1;
    for (uint32_t i = 0; i < s->field_count; ++i) {
        if (!strcmp(s->fields[i].name, field)) return (int)i;
    }
    return -1;
}

/* Resolve direct or promoted embedded field path on a struct type. */
int append_struct_field_path(BuildCtx *ctx, const MirType *base, const char *field,
                                    MirPath *path_inout, uint32_t depth) {
    if (!base || !field || depth > 8) return 0;
    while (base && (base->kind == MIR_TY_VIEW_REF || base->kind == MIR_TY_OWNER ||
                    base->kind == MIR_TY_HEAP || base->kind == MIR_TY_SHARED ||
                    base->kind == MIR_TY_ATOMIC_SHARED || base->kind == MIR_TY_ATOMIC ||
                    base->kind == MIR_TY_RAW_PTR))
        base = base->inner;
    if (!base || base->kind != MIR_TY_STRUCT) return 0;
    const MirStruct *s = mir_find_struct(ctx->mod, base->name);
    if (!s) return 0;
    for (uint32_t i = 0; i < s->field_count; ++i) {
        if (!strcmp(s->fields[i].name, field)) {
            *path_inout = mir_path_field(ctx->arena, *path_inout, i);
            return 1;
        }
    }
    /* Check embedded struct fields. */
    ASTNode *sdecl = find_struct_ast(ctx->bm, s->name);
    if (!sdecl) return 0;
    uint32_t fi = 0;
    for (ASTNode *f = sdecl->data.struct_decl.fields; f && fi < s->field_count; f = f->next, ++fi) {
        if (!f->is_embedded) continue;
        MirPath trial = mir_path_field(ctx->arena, *path_inout, fi);
        if (append_struct_field_path(ctx, s->fields[fi].type, field, &trial, depth + 1)) {
            *path_inout = trial;
            return 1;
        }
    }
    return 0;
}

MirType *mir_path_type(const BuildCtx *ctx, const MirPath *p) {
    if (!p || p->root_local >= ctx->fn->local_count) return NULL;
    MirType *t = ctx->fn->locals[p->root_local].type;
    for (uint32_t i = 0; i < p->proj_count && t; ++i) {
        if (p->projs[i].kind == MIR_PROJ_FIELD) {
            while (t && (t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_OWNER ||
                         t->kind == MIR_TY_HEAP || t->kind == MIR_TY_SHARED ||
                         t->kind == MIR_TY_ATOMIC_SHARED || t->kind == MIR_TY_ATOMIC ||
                         t->kind == MIR_TY_RAW_PTR))
                t = t->inner;
            if (!t || t->kind != MIR_TY_STRUCT) return NULL;
            const MirStruct *s = mir_find_struct(ctx->mod, t->name);
            if (!s || p->projs[i].field_index >= s->field_count) return NULL;
            t = s->fields[p->projs[i].field_index].type;
        } else if (p->projs[i].kind == MIR_PROJ_INDEX) {
            if (t->kind == MIR_TY_VIEW_REF && t->inner) t = t->inner;
            if (t && (t->kind == MIR_TY_ARRAY || t->kind == MIR_TY_VEC ||
                      t->kind == MIR_TY_VIEW_SLICE || t->kind == MIR_TY_OWNER ||
                      t->kind == MIR_TY_RAW_PTR))
                t = t->inner;
            else return NULL;
        } else if (p->projs[i].kind == MIR_PROJ_DEREF) {
            t = t->inner;
        } else {
            return NULL;
        }
    }
    return t;
}

MirFunc *ensure_runtime_extern(BuildCtx *ctx, const char *name, MirType *ret,
                               uint32_t argc, MirType **arg_tys, uint32_t line) {
    MirFunc *ef = mir_find_func(ctx->mod, name);
    if (ef) return ef;
    ef = mir_add_func(ctx->mod, name, ret, line);
    ef->is_extern = 1;
    ef->is_pub = 0;
    ef->is_runtime_builtin = 1;
    if (!strcmp(name, "wky_mutex_new") || !strcmp(name, "wky_chan_create_owned")) {
        ef->assurance.has_explicit_effects = 1;
        ef->assurance.effect_mask = WKY_EFF_ALLOC | WKY_EFF_SYNC;
    } else if (!strcmp(name, "wky_mutex_destroy") || !strcmp(name, "wky_mutex_unlock") ||
               !strcmp(name, "wky_mutex_unlock_pair") || !strcmp(name, "wky_mutex_notify_all")) {
        ef->assurance.has_explicit_effects = 1;
        ef->assurance.effect_mask = WKY_EFF_SYNC;
    } else if (!strcmp(name, "wky_mutex_lock") || !strcmp(name, "wky_mutex_lock_pair") ||
               !strcmp(name, "wky_mutex_wait")) {
        ef->assurance.has_explicit_effects = 1;
        ef->assurance.effect_mask = WKY_EFF_SYNC | WKY_EFF_BLOCKING | WKY_EFF_SYSCALL;
    }
    for (uint32_t i = 0; i < argc; ++i) {
        char pn[16];
        snprintf(pn, sizeof(pn), "p%u", i);
        (void)mir_add_local(ctx->mod, ef, arena_strdup(ctx->arena, pn),
                            arg_tys[i], 1, MIR_MODE_COPY, (int)line);
    }
    return ef;
}

int tok_to_subop(int op, int *is_cmp, int *is_wrap) {
    *is_cmp = 0;
    *is_wrap = 0;
    switch (op) {
    case TOK_PLUS:    return MIR_BIN_ADD;
    case TOK_MINUS:   return MIR_BIN_SUB;
    case TOK_STAR:    return MIR_BIN_MUL;
    case TOK_PLUS_PCT:  *is_wrap = 1; return MIR_BIN_ADD;
    case TOK_MINUS_PCT: *is_wrap = 1; return MIR_BIN_SUB;
    case TOK_STAR_PCT:  *is_wrap = 1; return MIR_BIN_MUL;
    case TOK_SLASH:   return MIR_BIN_DIV;
    case TOK_PERCENT: return MIR_BIN_MOD;
    case TOK_AMP:     *is_wrap = 1; return MIR_BIN_AND;
    case TOK_PIPE:    *is_wrap = 1; return MIR_BIN_OR;
    case TOK_CARET:   *is_wrap = 1; return MIR_BIN_XOR;
    case TOK_SHL:     *is_wrap = 1; return MIR_BIN_SHL;
    case TOK_SHR:     *is_wrap = 1; return MIR_BIN_SHR;
    case TOK_ISEQ:    *is_cmp = 1; return MIR_CMP_EQ;
    case TOK_NOTEQ:   *is_cmp = 1; return MIR_CMP_NE;
    case TOK_LANGLE:  *is_cmp = 1; return MIR_CMP_LT;
    case TOK_LEQ:     *is_cmp = 1; return MIR_CMP_LE;
    case TOK_RANGLE:  *is_cmp = 1; return MIR_CMP_GT;
    case TOK_REQ:     *is_cmp = 1; return MIR_CMP_GE;
    default:          return MIR_BIN_ADD;
    }
}


MirSymExpr lower_sym_index(BuildCtx *ctx, ASTNode *idx) {
    if (!idx) return mir_sym_unknown();
    if (idx->type == NODE_LITERAL) return mir_sym_const((int64_t)idx->data.literal.i64_val);
    if (idx->type == NODE_VAR_REF) {
        const MirGlobal *g = mir_find_global(ctx->mod, idx->data.var_ref.name);
        if (g && g->is_const && g->init_kind == 1)
            return mir_sym_const(g->init_int);
        uint32_t id = lookup_local(ctx, idx->data.var_ref.name);
        if (id != MIR_NO_LOCAL) return mir_sym_local(id);
    }
    if (idx->type == NODE_BINARY_OP && idx->data.bin_op.op == TOK_PLUS &&
        idx->data.bin_op.left && idx->data.bin_op.right &&
        idx->data.bin_op.right->type == NODE_LITERAL) {
        MirSymExpr *lhs = arena_alloc(ctx->arena, sizeof(*lhs));
        *lhs = lower_sym_index(ctx, idx->data.bin_op.left);
        if (lhs->kind == MIR_SYM_LOCAL)
            return mir_sym_affine(lhs->local_id, 1, (int64_t)idx->data.bin_op.right->data.literal.i64_val);
        return (MirSymExpr){ .kind = MIR_SYM_ADD_CONST, .lhs = lhs,
                             .value = (int64_t)idx->data.bin_op.right->data.literal.i64_val };
    }
    uint32_t id = lower_expr(ctx, idx);
    return id != MIR_NO_LOCAL ? mir_sym_local(id) : mir_sym_unknown();
}

int lower_path(BuildCtx *ctx, ASTNode *n, MirPath *out_path) {
    if (!n) return 0;
    if (n == ctx->evaluated_place) {
        *out_path = ctx->evaluated_path;
        return 1;
    }
    if (n->type == NODE_VAR_REF) {
        if (n->data.var_ref.import_module) return 0;
        if (lookup_orbit(ctx, n->data.var_ref.name)) return 0;
        uint32_t line = resolve_src_line(n->line);
        uint32_t id = lookup_or_bind_global(ctx, n->data.var_ref.name, line);
        if (id == MIR_NO_LOCAL) return 0;
        *out_path = mir_path_local(id);
        return 1;
    }
    if (n->type == NODE_MEMBER_ACCESS) {
        if (n->data.member_access.member &&
            (!strcmp(n->data.member_access.member, "len") ||
             !strcmp(n->data.member_access.member, "data"))) {
            /* Check if the base is a slice/vec/array (virtual property, not a struct field). */
            MirPath probe;
            if (lower_path(ctx, n->data.member_access.object, &probe)) {
                MirType *bt = mir_path_type(ctx, &probe);
                MirType *unw = bt;
                if (unw && unw->kind == MIR_TY_VIEW_REF && unw->inner) unw = unw->inner;
                if (unw && (unw->kind == MIR_TY_VIEW_SLICE || unw->kind == MIR_TY_STRIDE || unw->kind == MIR_TY_VEC ||
                            unw->kind == MIR_TY_ARRAY))
                    return 0; /* Handled as MIR_OP_SLICE_LEN / __wky_slice_data in lower_expr */
            }
        }
        MirPath base;
        if (!lower_path(ctx, n->data.member_access.object, &base)) return 0;
        MirType *bt = mir_path_type(ctx, &base);
        MirPath next = base;
        if (append_struct_field_path(ctx, bt, n->data.member_access.member, &next, 0)) {
            *out_path = next;
            return 1;
        }
        return 0;
    }
    if (n->type == NODE_INDEX) {
        if (n->data.index.overload_name || n->data.index.setter_name) return 0;
        MirPath base;
        if (!lower_path(ctx, n->data.index.object, &base)) {
            uint32_t obj_l = lower_expr(ctx, n->data.index.object);
            if (obj_l == MIR_NO_LOCAL) return 0;
            base = mir_path_local(obj_l);
        }
        MirType *base_type = mir_path_type(ctx, &base);
        if (base_type && base_type->kind == MIR_TY_RAW_PTR && !ctx->in_unsafe && !ctx->fn->is_unsafe)
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, resolve_src_line(n->line), ctx->fn->name,
                                   "indexing a raw pointer requires an unsafe block");
        ASTNode *index = n->data.index.index;
        MirSymExpr sym;
        if (index && index->type == NODE_FROM_END) {
            uint32_t local = lower_from_end_index(ctx, &base, n->data.index.object,
                                                  index->data.deref.expr, resolve_src_line(n->line));
            if (local == MIR_NO_LOCAL) return 0;
            sym = mir_sym_local(local);
        } else {
            sym = lower_sym_index(ctx, index);
        }
        if (base_type && base_type->kind == MIR_TY_VIEW_REF && base_type->inner &&
            base_type->inner->kind != MIR_TY_ARRAY && base_type->inner->kind != MIR_TY_VEC &&
            base_type->inner->kind != MIR_TY_VIEW_SLICE && base_type->inner->kind != MIR_TY_STRIDE) {
            if (sym.kind != MIR_SYM_CONST || sym.value != 0)
                mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, resolve_src_line(n->line), ctx->fn->name,
                                       "borrowed pointer addresses one value; only index zero is allowed");
            *out_path = mir_path_deref(ctx->arena, base);
            return 1;
        }
        if (base_type && base_type->kind == MIR_TY_TENSOR)
            return 0; /* Handled by torch_try_lower_index. */
        if (!base_type ||
            (base_type->kind != MIR_TY_ARRAY && base_type->kind != MIR_TY_VIEW_SLICE &&
             base_type->kind != MIR_TY_STRIDE && base_type->kind != MIR_TY_VEC &&
             base_type->kind != MIR_TY_SIMD && base_type->kind != MIR_TY_SIMD_MASK &&
             base_type->kind != MIR_TY_RAW_PTR && base_type->kind != MIR_TY_VIEW_REF &&
             base_type->kind != MIR_TY_OWNER && base_type->kind != MIR_TY_HEAP)) {
            char msg[160];
            snprintf(msg, sizeof(msg), "cannot index non-sequence value of type '%s'",
                     base_type ? mir_type_kind_name(base_type->kind) : "unknown");
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, resolve_src_line(n->line), ctx->fn->name, msg);
            return 0;
        }
        *out_path = mir_path_index(ctx->arena, base, sym);
        return 1;
    }
    if (n->type == NODE_DEREF) {
        MirPath base;
        if (!lower_path(ctx, n->data.deref.expr, &base)) {
            uint32_t ptr_l = lower_expr(ctx, n->data.deref.expr);
            if (ptr_l == MIR_NO_LOCAL) return 0;
            base = mir_path_local(ptr_l);
        }
        MirType *base_type = mir_path_type(ctx, &base);
        if (base_type && base_type->kind == MIR_TY_RAW_PTR && !ctx->in_unsafe && !ctx->fn->is_unsafe)
            mir_record_build_error(ctx->mod, MIR_ERR_HYGIENE, resolve_src_line(n->line), ctx->fn->name,
                                   "dereferencing a raw pointer requires an unsafe block");
        *out_path = mir_path_deref(ctx->arena, base);
        return 1;
    }
    return 0;
}

MirFact *extract_cond_fact(BuildCtx *ctx, ASTNode *cond, int *negated) {
    *negated = 0;
    if (!cond || cond->type != NODE_BINARY_OP) return NULL;
    int op = cond->data.bin_op.op;
    MirFactKind fk;
    if (op == TOK_NOTEQ) fk = MIR_FACT_NE;
    else if (op == TOK_LANGLE) fk = MIR_FACT_LT;
    else if (op == TOK_LEQ) fk = MIR_FACT_LE;
    else return NULL;
    if (!cond->data.bin_op.left || !cond->data.bin_op.right) return NULL;
    if (cond->data.bin_op.left->type != NODE_VAR_REF ||
        (cond->data.bin_op.right->type != NODE_VAR_REF &&
         cond->data.bin_op.right->type != NODE_LITERAL)) return NULL;
    uint32_t lid = lookup_local(ctx, cond->data.bin_op.left->data.var_ref.name);
    if (lid == MIR_NO_LOCAL) return NULL;
    MirSymExpr rhs = (cond->data.bin_op.right->type == NODE_LITERAL)
                         ? mir_sym_const((int64_t)cond->data.bin_op.right->data.literal.i64_val)
                         : mir_sym_unknown();
    if (cond->data.bin_op.right->type == NODE_VAR_REF) {
        uint32_t rid = lookup_local(ctx, cond->data.bin_op.right->data.var_ref.name);
        if (rid == MIR_NO_LOCAL) return NULL;
        rhs = mir_sym_local(rid);
    }
    MirFact *f = arena_alloc(ctx->arena, sizeof(*f));
    *f = (MirFact){ .kind = fk, .lhs = mir_sym_local(lid), .rhs = rhs };
    return f;
}

int node_writes_var(const ASTNode *n, const char *name) {
    if (!n || !name) return 0;
    switch (n->type) {
    case NODE_ASSIGN:
        if (n->data.assign.target && n->data.assign.target->type == NODE_VAR_REF &&
            !strcmp(n->data.assign.target->data.var_ref.name, name)) return 1;
        return node_writes_var(n->data.assign.value, name);
    case NODE_BLOCK:
    case NODE_UNSAFE_BLOCK:
    case NODE_UNCHECKED_BLOCK:
        for (const ASTNode *s = n->data.block.stmts; s; s = s->next)
            if (node_writes_var(s, name)) return 1;
        return 0;
    case NODE_IF:
        return node_writes_var(n->data.if_stmt.then_block, name) ||
               node_writes_var(n->data.if_stmt.else_block, name);
    case NODE_WHILE:
        return node_writes_var(n->data.while_stmt.body, name);
    case NODE_FOR:
        return node_writes_var(n->data.for_stmt.body, name) ||
               node_writes_var(n->data.for_stmt.step, name);
    case NODE_MATCH:
        for (const ASTNode *a = n->data.match_stmt.arms; a; a = a->next)
            if (node_writes_var(a->data.match_arm.body, name)) return 1;
        return 0;
    default:
        return 0;
    }
}

/* --- Auto-declaration of __wky_print_*, stdc.*, and std.* runtime calls --- */
MirFunc *ensure_runtime_print_fn(MirModule *m, const char *name) {
    MirFunc *ex = mir_find_func(m, name);
    if (ex) return ex;
    MirType *v = mir_type_prim(m, MIR_TY_VOID);
    MirType *p = mir_type_prim(m, MIR_TY_RAW_PTR);
    MirType *i8 = mir_type_prim(m, MIR_TY_I8);
    MirType *i32 = mir_type_prim(m, MIR_TY_I32);
    MirType *i64 = mir_type_prim(m, MIR_TY_I64);
    MirType *u64 = mir_type_prim(m, MIR_TY_U64);
    MirType *i128 = mir_type_prim(m, MIR_TY_I128);
    MirType *u128 = mir_type_prim(m, MIR_TY_U128);
    MirType *f64 = mir_type_prim(m, MIR_TY_F64);
    MirFunc *fn = NULL;
    if (!strcmp(name, "__wky_flush") || !strcmp(name, "__wky_print_nl")) {
        fn = mir_add_func(m, name, v, 0);
    } else if (!strcmp(name, "__wky_print_str")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "len", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_cstr")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "s", p, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_char")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "c", i8, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_bool")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "b", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_i64")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "v", i64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_u64")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "v", u64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_i128")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "v", i128, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_u128")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "v", u128, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_f64")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "v", f64, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_f64_prec")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "v", f64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "prec", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_hex")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "u", u64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "up", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_hex128")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "u", u128, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "up", i32, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_pad_i64")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "v", i64, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "w", i32, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "pad", i8, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_pad_i128")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "v", i128, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "w", i32, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "pad", i8, 1, MIR_MODE_COPY, 0);
    } else if (!strcmp(name, "__wky_print_pad_u128")) {
        fn = mir_add_func(m, name, v, 0);
        mir_add_local(m, fn, "v", u128, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "w", i32, 1, MIR_MODE_COPY, 0);
        mir_add_local(m, fn, "pad", i8, 1, MIR_MODE_COPY, 0);
    } else {
        return NULL;
    }
    fn->is_extern = 1;
    fn->is_runtime_builtin = 1;
    fn->assurance.effect_mask |= WKY_EFF_STDOUT;
    m->uses_print = 1;
    return fn;
}

