#include "mir_build_internal.h"
#include <math.h>

static int is_torch_alias_name(const BuildMod *bm, const char *name, const char **full_out) {
    if (!bm || !name) return 0;
    for (const TorchAliasEntry *e = bm->torch_aliases; e; e = e->next) {
        if (!strcmp(e->alias, name)) {
            if (full_out) *full_out = e->full_path;
            return 1;
        }
    }
    return 0;
}

const char *torch_resolve_alias(const BuildMod *bm, const char *alias) {
    const char *full = NULL;
    return is_torch_alias_name(bm, alias, &full) ? full : NULL;
}

void torch_register_import(BuildMod *bm, ASTNode *n) {
    if (!n || n->type != NODE_IMPORT || !n->data.import.lib_name) return;
    const char *full = n->data.import.lib_name;
    if (strcmp(full, "torch") != 0 && strncmp(full, "torch.", 6) != 0) return;
    bm->mod->uses_torch = 1;
    const char *alias = n->data.import.import_alias;
    if (!alias) {
        const char *dot = strrchr(full, '.');
        alias = dot ? dot + 1 : full;
    }
    TorchAliasEntry *e = arena_alloc(bm->arena, sizeof(*e));
    e->alias = arena_strdup(bm->arena, alias);
    e->full_path = arena_strdup(bm->arena, full);
    e->next = bm->torch_aliases;
    bm->torch_aliases = e;
}

void torch_register_default(BuildMod *bm, ASTNode *n) {
    if (!n || n->type != NODE_TORCH_DEFAULT) return;
    bm->mod->uses_torch = 1;
    if (n->data.torch_default.device)
        bm->torch_default_device = arena_strdup(bm->arena, n->data.torch_default.device);
    if (n->data.torch_default.dtype)
        bm->torch_default_dtype = arena_strdup(bm->arena, n->data.torch_default.dtype);
    bm->torch_has_default = 1;
}

void torch_register_model(BuildMod *bm, ASTNode *n) {
    if (!n || n->type != NODE_MODEL_DECL || !n->data.model_decl.name) return;
    bm->mod->uses_torch = 1;
    TorchModelEntry *e = arena_alloc(bm->arena, sizeof(*e));
    e->name = arena_strdup(bm->arena, n->data.model_decl.name);
    e->decl = n;
    e->next = bm->torch_models;
    bm->torch_models = e;
}

TorchModelEntry *torch_find_model(const BuildMod *bm, const char *name) {
    if (!bm || !name) return NULL;
    for (TorchModelEntry *e = bm->torch_models; e; e = e->next)
        if (!strcmp(e->name, name)) return e;
    return NULL;
}

MirType *torch_lower_type_bm(BuildMod *bm, const Type *t) {
    MirModule *m = bm->mod;
    m->uses_torch = 1;
    MirTypeKind k = (t->kind == TYPE_TENSOR) ? MIR_TY_TENSOR
                  : (t->kind == TYPE_NN_MODULE) ? MIR_TY_NN_MODULE
                  : (t->kind == TYPE_OPTIM) ? MIR_TY_OPTIM
                  : (t->kind == TYPE_LR_SCHEDULER) ? MIR_TY_LR_SCHEDULER
                  : (t->kind == TYPE_GRAD_SCALER) ? MIR_TY_GRAD_SCALER
                  : MIR_TY_DATALOADER;
    MirType *res = mir_type_torch_handle(m, k, t->name);
    if (k == MIR_TY_TENSOR && t->has_tensor_shape) {
        res->has_tensor_shape = 1;
        res->shape_rank = t->shape_rank;
        for (int i = 0; i < t->shape_rank && i < 8; ++i) {
            res->shape_dims[i] = t->shape_dims[i];
            res->shape_syms[i] = t->shape_syms[i] ? arena_strdup(m->arena, t->shape_syms[i]) : NULL;
        }
        if (t->shape_tuple_var)
            res->shape_tuple_var = arena_strdup(m->arena, t->shape_tuple_var);
    }
    return res;
}

MirFunc *torch_ensure_extern(MirModule *m, const char *name, MirType *ret,
                             uint32_t argc, MirType **arg_tys, MirAccessMode *modes) {
    MirFunc *ex = mir_find_func(m, name);
    if (ex) return ex;
    m->uses_torch = 1;
    MirFunc *fn = mir_add_func(m, name, ret ? ret : mir_type_prim(m, MIR_TY_VOID), 0);
    fn->is_extern = 1;
    fn->is_runtime_builtin = 1;
    fn->assurance.has_unverified_ffi = 1;
    fn->assurance.is_trusted_extern = 1;
    fn->assurance.effect_mask |= WKY_EFF_FFI;
    for (uint32_t i = 0; i < argc; ++i) {
        char pn[16];
        snprintf(pn, sizeof(pn), "p%u", i);
        mir_add_local(m, fn, pn, arg_tys[i], 1, modes ? modes[i] : MIR_MODE_COPY, 0);
    }
    return fn;
}

uint32_t torch_emit_call(BuildCtx *ctx, const char *name, MirType *ret,
                         uint32_t argc, MirType **arg_tys, MirAccessMode *modes,
                         uint32_t *arg_locals, uint32_t line) {
    (void)torch_ensure_extern(ctx->mod, name, ret, argc, arg_tys, modes);
    uint32_t dst = (ret && ret->kind != MIR_TY_VOID) ? new_temp(ctx, ret, line) : MIR_NO_LOCAL;
    MirCallArg *cargs = argc ? arena_alloc(ctx->arena, sizeof(*cargs) * argc) : NULL;
    for (uint32_t i = 0; i < argc; ++i) {
        memset(&cargs[i], 0, sizeof(cargs[i]));
        cargs[i].path = mir_path_local(arg_locals[i]);
        cargs[i].mode = modes ? modes[i] : MIR_MODE_COPY;
    }
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CALL, .line = line, .dst_local = dst,
        .callee_name = arena_strdup(ctx->arena, name),
        .args = cargs, .arg_count = argc
    });
    return dst;
}

static uint32_t emit_i32(BuildCtx *ctx, int32_t v, uint32_t line) {
    uint32_t t = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I32), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_INT, .line = line, .dst_local = t, .int_imm = v
    });
    return t;
}

static uint32_t emit_i64(BuildCtx *ctx, int64_t v, uint32_t line) {
    uint32_t t = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_INT, .line = line, .dst_local = t, .int_imm = v
    });
    return t;
}

static uint32_t emit_f64(BuildCtx *ctx, double v, uint32_t line) {
    uint32_t t = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_F64), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_FLOAT, .line = line, .dst_local = t, .float_imm = v
    });
    return t;
}

static uint32_t emit_cstr(BuildCtx *ctx, const char *s, uint32_t line) {
    MirType *st = mir_type_view_slice(ctx->mod, MIR_ORIGIN_READ, mir_type_prim(ctx->mod, MIR_TY_U8));
    uint32_t t = new_temp(ctx, st, line);
    size_t slen = s ? strlen(s) : 0;
    char *cp = arena_alloc(ctx->arena, slen + 1);
    if (slen) memcpy(cp, s, slen);
    cp[slen] = '\0';
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_STR, .line = line, .dst_local = t,
        .str_imm = cp, .str_len = slen, .is_static_origin = 1
    });
    return t;
}

static const char *torch_callsite(BuildCtx *ctx, uint32_t line, const char *operation) {
    const char *entry = ctx->mod->source_file;
    const char *file = ctx->fn->file ? ctx->fn->file : entry;
    if (!file) {
        file = "<Whisky>";
    } else {
        // Keep source locations useful without embedding a checkout's absolute path.
        const char *entry_slash = entry ? strrchr(entry, '/') : NULL;
        size_t prefix = entry_slash ? (size_t)(entry_slash - entry) + 1 : 0;
        const char *file_slash = strrchr(file, '/');
        if (prefix && !strncmp(file, entry, prefix)) file += prefix;
        else if (file_slash) file = file_slash + 1;
    }
    size_t len = strlen(file) + strlen(ctx->fn->name) + strlen(operation) + 32;
    char *site = arena_alloc(ctx->arena, len);
    snprintf(site, len, "%s:%u: %s in %s", file, line, operation, ctx->fn->name);
    return site;
}

static uint32_t emit_tensor_op_at(BuildCtx *ctx, const char *name, const char *operation,
                                  uint32_t lhs, MirType *rhs_type, uint32_t rhs, uint32_t line) {
    MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
    MirType *ats[] = { tt, rhs_type, mir_type_prim(ctx->mod, MIR_TY_RAW_PTR) };
    uint32_t ls[] = { lhs, rhs, emit_cstr(ctx, torch_callsite(ctx, line, operation), line) };
    return torch_emit_call(ctx, name, tt, 3, ats, NULL, ls, line);
}

static uint32_t emit_null_ptr(BuildCtx *ctx, uint32_t line) {
    uint32_t t = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_RAW_PTR), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_NULL, .line = line, .dst_local = t, .is_static_origin = 1
    });
    return t;
}

static uint32_t emit_null_tensor(BuildCtx *ctx, uint32_t line) {
    uint32_t t = new_temp(ctx, mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_NULL, .line = line, .dst_local = t, .is_static_origin = 1
    });
    return t;
}

static int parse_device_str(const char *s) {
    if (!s) return -1;
    if (!strcmp(s, "cpu"))  return 0;
    if (!strcmp(s, "cuda")) return 1;
    if (!strcmp(s, "mps"))  return 2;
    return -1;
}

static int parse_dtype_str(const char *s) {
    if (!s) return -1;
    if (!strcmp(s, "f32") || !strcmp(s, "float") || !strcmp(s, "float32")) return 0;
    if (!strcmp(s, "f64") || !strcmp(s, "double") || !strcmp(s, "float64")) return 1;
    if (!strcmp(s, "f16") || !strcmp(s, "float16") || !strcmp(s, "half")) return 2;
    if (!strcmp(s, "bf16") || !strcmp(s, "bfloat16")) return 3;
    if (!strcmp(s, "i64") || !strcmp(s, "int64") || !strcmp(s, "long")) return 4;
    if (!strcmp(s, "i32") || !strcmp(s, "int") || !strcmp(s, "int32")) return 5;
    if (!strcmp(s, "i16") || !strcmp(s, "int16")) return 6;
    if (!strcmp(s, "i8") || !strcmp(s, "int8")) return 7;
    if (!strcmp(s, "u8") || !strcmp(s, "uint8")) return 8;
    if (!strcmp(s, "bool")) return 9;
    return -1;
}

static uint32_t eval_device_arg(BuildCtx *ctx, ASTNode *n, uint32_t line) {
    if (!n) return emit_i32(ctx, -1, line);
    if (n->type == NODE_STRING_LIT && n->data.str_lit.s_val) {
        int id = parse_device_str(n->data.str_lit.s_val);
        if (id >= 0) return emit_i32(ctx, id, line);
    }
    if (n->type == NODE_VAR_REF && n->data.var_ref.name) {
        int id = parse_device_str(n->data.var_ref.name);
        if (id >= 0 && lookup_local(ctx, n->data.var_ref.name) == MIR_NO_LOCAL)
            return emit_i32(ctx, id, line);
    }
    return lower_expr_as(ctx, n, mir_type_prim(ctx->mod, MIR_TY_I32));
}

static uint32_t eval_dtype_arg(BuildCtx *ctx, ASTNode *n, uint32_t line) {
    if (!n) return emit_i32(ctx, -1, line);
    if (n->type == NODE_STRING_LIT && n->data.str_lit.s_val) {
        int id = parse_dtype_str(n->data.str_lit.s_val);
        if (id >= 0) return emit_i32(ctx, id, line);
    }
    if (n->type == NODE_VAR_REF && n->data.var_ref.name) {
        int id = parse_dtype_str(n->data.var_ref.name);
        if (id >= 0 && lookup_local(ctx, n->data.var_ref.name) == MIR_NO_LOCAL)
            return emit_i32(ctx, id, line);
    }
    return lower_expr_as(ctx, n, mir_type_prim(ctx->mod, MIR_TY_I32));
}

static int eval_const_i64_node(ASTNode *n, int64_t *out) {
    if (!n) return 0;
    if (n->type == NODE_LITERAL) { *out = (int64_t)n->data.literal.i64_val; return 1; }
    if (n->type == NODE_BINARY_OP && n->data.bin_op.unary_negation &&
        n->data.bin_op.right && n->data.bin_op.right->type == NODE_LITERAL) {
        *out = -(int64_t)n->data.bin_op.right->data.literal.i64_val;
        return 1;
    }
    return 0;
}

static int eval_const_double_node(ASTNode *n, double *out, int *is_fp_out) {
    if (!n) return 0;
    if (n->type == NODE_LITERAL) {
        int is_fp = n->data_type &&
            (n->data_type->kind == TYPE_F16 || n->data_type->kind == TYPE_BF16 ||
             n->data_type->kind == TYPE_F32 || n->data_type->kind == TYPE_F64);
        if (is_fp_out && is_fp) *is_fp_out = 1;
        *out = is_fp ? n->data.literal.f_val : (double)n->data.literal.i64_val;
        return 1;
    }
    if (n->type == NODE_BINARY_OP && n->data.bin_op.unary_negation && n->data.bin_op.right) {
        if (eval_const_double_node(n->data.bin_op.right, out, is_fp_out)) {
            *out = -(*out);
            return 1;
        }
    }
    return 0;
}

static ASTNode *find_named_arg(ASTNode *args, const char *label) {
    for (ASTNode *a = args; a; a = a->next) {
        if (a->has_arg_label && a->arg_label && !strcmp(a->arg_label, label))
            return a;
    }
    return NULL;
}

static ASTNode *find_pos_arg(ASTNode *args, int idx) {
    int k = 0;
    for (ASTNode *a = args; a; a = a->next) {
        if (a->has_arg_label) continue;
        if (k == idx) return a;
        k++;
    }
    return NULL;
}

static int count_pos_args(ASTNode *args) {
    int k = 0;
    for (ASTNode *a = args; a; a = a->next) if (!a->has_arg_label) k++;
    return k;
}

void torch_emit_default_init(BuildCtx *ctx, uint32_t line) {
    if (!ctx->bm->torch_has_default) return;
    int dev = ctx->bm->torch_default_device ? parse_device_str(ctx->bm->torch_default_device) : -1;
    int dt  = ctx->bm->torch_default_dtype  ? parse_dtype_str(ctx->bm->torch_default_dtype)   : -1;
    if (ctx->bm->torch_default_device && dev < 0) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "unknown default device (expected cpu, cuda, or mps)");
        return;
    }
    if (ctx->bm->torch_default_dtype && dt < 0) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "unknown default dtype (expected f32, f64, f16, bf16, i64, i32, i16, i8, u8, bool)");
        return;
    }
    MirType *i32t = mir_type_prim(ctx->mod, MIR_TY_I32);
    MirType *ats[2] = { i32t, i32t };
    uint32_t ls[2] = { emit_i32(ctx, dev, line), emit_i32(ctx, dt, line) };
    torch_emit_call(ctx, "wky_torch_set_default", mir_type_prim(ctx->mod, MIR_TY_VOID), 2, ats, NULL, ls, line);
}

void torch_emit_infer_restore(BuildCtx *ctx, InferGuardEntry *ig) {
    if (!ig) return;
    MirType *i32t = mir_type_prim(ctx->mod, MIR_TY_I32);
    MirType *mt = mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
    MirType *vt = mir_type_prim(ctx->mod, MIR_TY_VOID);
    for (uint32_t i = 0; i < ig->model_count; ++i) {
        MirType *ats[2] = { mt, i32t };
        uint32_t ls[2] = { ig->model_locals[i], ig->prev_train_locals[i] };
        torch_emit_call(ctx, "wky_module_set_training", vt, 2, ats, NULL, ls, ig->line);
    }
    MirType *gats[1] = { i32t };
    uint32_t gls[1] = { ig->prev_grad_local };
    torch_emit_call(ctx, "wky_torch_set_grad_enabled", i32t, 1, gats, NULL, gls, ig->line);
}

/* Pack dimensions from tuple var `s`, tuple literal `(2,3)`, list `[2,3]`, or positional args `2, 3`. */
static int pack_dims_into_array(BuildCtx *ctx, ASTNode *args, int max_pos,
                                uint32_t *arr_out, uint32_t *ndim_out,
                                int *rank_out, int64_t static_dims[8], uint32_t line) {
    MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
    int pos_n = count_pos_args(args);
    if (pos_n == 0) {
        MirType *at = mir_type_array(ctx->mod, i64t, 1);
        *arr_out = new_temp(ctx, at, line);
        *ndim_out = emit_i64(ctx, 0, line);
        if (rank_out) *rank_out = 0;
        return 1;
    }
    ASTNode *first = find_pos_arg(args, 0);
    if (first && first->type == NODE_STRUCT_LITERAL && (pos_n == 1 || max_pos == 1)) {
        int r = 0;
        uint32_t dvals[8];
        for (StructInitItem *it = first->data.struct_lit.items; it && r < 8; it = it->next) {
            int64_t c = -1;
            if (eval_const_i64_node(it->value, &c)) static_dims[r] = c;
            else static_dims[r] = -1;
            dvals[r++] = lower_expr_as(ctx, it->value, i64t);
        }
        MirType *at = mir_type_array(ctx->mod, i64t, (uint64_t)(r > 0 ? r : 1));
        uint32_t arr = new_temp(ctx, at, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = arr, .is_static_origin = 1 });
        for (int i = 0; i < r; ++i) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_index(ctx->arena, mir_path_local(arr), mir_sym_const(i)),
                .has_src_path = 1, .src_path = mir_path_local(dvals[i]), .has_dst_overwrite = 1
            });
        }
        *arr_out = arr;
        *ndim_out = emit_i64(ctx, r, line);
        if (rank_out) *rank_out = r;
        return 1;
    }
    if ((pos_n == 1 || max_pos == 1) && first && first->type == NODE_VAR_REF) {
        uint32_t lid = lookup_local(ctx, first->data.var_ref.name);
        if (lid != MIR_NO_LOCAL) {
            MirType *lt = ctx->fn->locals[lid].type;
            if (lt && lt->kind == MIR_TY_STRUCT && lt->name && !strncmp(lt->name, "$$tuple", 7)) {
                const MirStruct *st = mir_find_struct(ctx->mod, lt->name);
                if (st && st->field_count <= 8) {
                    int r = (int)st->field_count;
                    MirType *at = mir_type_array(ctx->mod, i64t, (uint64_t)(r > 0 ? r : 1));
                    uint32_t arr = new_temp(ctx, at, line);
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = arr, .is_static_origin = 1 });
                    for (int i = 0; i < r; ++i) {
                        uint32_t fv = new_temp(ctx, st->fields[i].type, line);
                        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                            .op = MIR_OP_LOAD, .line = line, .dst_local = fv,
                            .has_src_path = 1, .src_path = mir_path_field(ctx->arena, mir_path_local(lid), (uint32_t)i)
                        });
                        uint32_t c64 = new_temp(ctx, i64t, line);
                        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                            .op = MIR_OP_CAST, .line = line, .dst_local = c64, .cast_type = i64t,
                            .has_src_path = 1, .src_path = mir_path_local(fv)
                        });
                        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                            .has_dst_path = 1, .dst_path = mir_path_index(ctx->arena, mir_path_local(arr), mir_sym_const(i)),
                            .has_src_path = 1, .src_path = mir_path_local(c64), .has_dst_overwrite = 1
                        });
                        static_dims[i] = -1;
                    }
                    *arr_out = arr;
                    *ndim_out = emit_i64(ctx, r, line);
                    if (rank_out) *rank_out = r;
                    return 1;
                }
            }
        }
    }
    int r = (max_pos > 0 && pos_n > max_pos) ? max_pos : pos_n;
    if (r > 8) r = 8;
    uint32_t dvals[8];
    for (int i = 0; i < r; ++i) {
        ASTNode *ai = find_pos_arg(args, i);
        int64_t c = -1;
        static_dims[i] = eval_const_i64_node(ai, &c) ? c : -1;
        dvals[i] = lower_expr_as(ctx, ai, i64t);
    }
    MirType *at = mir_type_array(ctx->mod, i64t, (uint64_t)(r > 0 ? r : 1));
    uint32_t arr = new_temp(ctx, at, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = arr, .is_static_origin = 1 });
    for (int i = 0; i < r; ++i) {
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1, .dst_path = mir_path_index(ctx->arena, mir_path_local(arr), mir_sym_const(i)),
            .has_src_path = 1, .src_path = mir_path_local(dvals[i]), .has_dst_overwrite = 1
        });
    }
    *arr_out = arr;
    *ndim_out = emit_i64(ctx, r, line);
    if (rank_out) *rank_out = r;
    return 1;
}

void torch_check_var_shape(BuildCtx *ctx, uint32_t var_id, const MirType *decl_ty,
                           const char *var_name, uint32_t line) {
    if (!decl_ty || decl_ty->kind != MIR_TY_TENSOR || !decl_ty->has_tensor_shape) return;
    MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
    MirType *pt = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
    MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
    if (decl_ty->shape_tuple_var) {
        uint32_t tid = lookup_local(ctx, decl_ty->shape_tuple_var);
        if (tid == MIR_NO_LOCAL) return;
        MirType *lt = ctx->fn->locals[tid].type;
        if (!lt || lt->kind != MIR_TY_STRUCT || !lt->name) return;
        const MirStruct *st = mir_find_struct(ctx->mod, lt->name);
        if (!st || st->field_count == 0 || st->field_count > 8) return;
        uint32_t r = st->field_count;
        MirType *at = mir_type_array(ctx->mod, i64t, r);
        uint32_t arr = new_temp(ctx, at, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = arr, .is_static_origin = 1 });
        for (uint32_t i = 0; i < r; ++i) {
            uint32_t fv = new_temp(ctx, st->fields[i].type, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LOAD, .line = line, .dst_local = fv,
                .has_src_path = 1, .src_path = mir_path_field(ctx->arena, mir_path_local(tid), i)
            });
            uint32_t c64 = new_temp(ctx, i64t, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CAST, .line = line, .dst_local = c64, .cast_type = i64t,
                .has_src_path = 1, .src_path = mir_path_local(fv)
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_index(ctx->arena, mir_path_local(arr), mir_sym_const((int64_t)i)),
                .has_src_path = 1, .src_path = mir_path_local(c64), .has_dst_overwrite = 1
            });
        }
        MirType *ats[4] = { tt, pt, i64t, pt };
        uint32_t ls[4] = { var_id, arr, emit_i64(ctx, (int64_t)r, line),
                           emit_cstr(ctx, torch_callsite(ctx, line, var_name), line) };
        torch_emit_call(ctx, "wky_tensor_check_shape", mir_type_prim(ctx->mod, MIR_TY_VOID), 4, ats, NULL, ls, line);
        return;
    }
    if (decl_ty->shape_rank <= 0) return;
    int r = decl_ty->shape_rank;
    MirType *at = mir_type_array(ctx->mod, i64t, (uint64_t)r);
    uint32_t arr = new_temp(ctx, at, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = arr, .is_static_origin = 1 });
    for (int i = 0; i < r; ++i) {
        uint32_t dv = emit_i64(ctx, decl_ty->shape_dims[i], line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1, .dst_path = mir_path_index(ctx->arena, mir_path_local(arr), mir_sym_const(i)),
            .has_src_path = 1, .src_path = mir_path_local(dv), .has_dst_overwrite = 1
        });
    }
    MirType *ats[4] = { tt, pt, i64t, pt };
    uint32_t ls[4] = { var_id, arr, emit_i64(ctx, r, line),
                       emit_cstr(ctx, torch_callsite(ctx, line, var_name), line) };
    torch_emit_call(ctx, "wky_tensor_check_shape", mir_type_prim(ctx->mod, MIR_TY_VOID), 4, ats, NULL, ls, line);
}

void torch_check_param_shapes(BuildCtx *ctx) {
    typedef struct {
        const char *name;
        uint32_t local;
        int axis;
    } ShapeBinding;
    ShapeBinding *bindings = NULL;
    size_t count = 0;
    for (uint32_t i = 0; i < ctx->fn->param_count; ++i) {
        const MirParam *param = &ctx->fn->params[i];
        const MirType *type = param->type;
        if (type->kind != MIR_TY_TENSOR || !type->has_tensor_shape || param->mode == MIR_MODE_OUT) continue;
        int decl_line = ctx->fn->locals[param->local_id].decl_line;
        uint32_t line = decl_line > 0 ? (uint32_t)decl_line : ctx->fn->line;
        torch_check_var_shape(ctx, param->local_id, type, param->name, line);
        for (int axis = 0; axis < type->shape_rank; ++axis) {
            const char *symbol = type->shape_syms[axis];
            if (!symbol) continue;
            if (!bindings)
                bindings = arena_alloc(ctx->arena, (size_t)ctx->fn->param_count * 8 * sizeof(*bindings));
            size_t j = 0;
            while (j < count && strcmp(bindings[j].name, symbol)) ++j;
            if (j == count) {
                bindings[count++] = (ShapeBinding){symbol, param->local_id, axis};
                continue;
            }
            // Both tensor ranks have already been checked before comparing axes.
            MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
            MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
            MirType *pt = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
            MirType *ats[] = { tt, i64t, tt, i64t, pt, pt };
            uint32_t ls[] = { bindings[j].local, emit_i64(ctx, bindings[j].axis, line),
                              param->local_id, emit_i64(ctx, axis, line),
                              emit_cstr(ctx, symbol, line),
                              emit_cstr(ctx, torch_callsite(ctx, line, param->name), line) };
            torch_emit_call(ctx, "wky_tensor_check_shared_dim", mir_type_prim(ctx->mod, MIR_TY_VOID),
                            6, ats, NULL, ls, line);
        }
    }
}

/* Flatten nested list/struct literals for `torch.tensor([[1.0, 2.0], [3.0, 4.0]])`. */
typedef struct {
    double vals[4096];
    int64_t ivals[4096];
    int count;
    int has_fp;
    int rank;
    int64_t dims[8];
} FlatLit;

static int flatten_tensor_lit(ASTNode *n, int depth, FlatLit *out, char *err, size_t err_cap) {
    if (!n || depth >= 8) {
        snprintf(err, err_cap, "torch.tensor nesting too deep or empty");
        return 0;
    }
    if (n->type == NODE_STRUCT_LITERAL) {
        int len = 0;
        for (StructInitItem *it = n->data.struct_lit.items; it; it = it->next) {
            if (len == 0) {
                if (!flatten_tensor_lit(it->value, depth + 1, out, err, err_cap)) return 0;
            } else {
                int prev_rank = out->rank;
                int64_t prev_dims[8];
                memcpy(prev_dims, out->dims, sizeof(prev_dims));
                out->rank = 0;
                if (!flatten_tensor_lit(it->value, depth + 1, out, err, err_cap)) return 0;
                if (out->rank != prev_rank) {
                    snprintf(err, err_cap, "torch.tensor literal has ragged nested dimensions");
                    return 0;
                }
                for (int k = 0; k < prev_rank; ++k) {
                    if (out->dims[k] != prev_dims[k]) {
                        snprintf(err, err_cap, "torch.tensor literal has ragged nested dimensions");
                        return 0;
                    }
                }
            }
            len++;
        }
        for (int k = out->rank; k > 0; --k) out->dims[k] = out->dims[k - 1];
        out->dims[0] = len;
        out->rank++;
        return 1;
    }
    double dv = 0.0;
    int is_fp = 0;
    if (!eval_const_double_node(n, &dv, &is_fp)) {
        snprintf(err, err_cap, "torch.tensor literal elements must be numeric constants");
        return 0;
    }
    if (out->count >= 4096) {
        snprintf(err, err_cap, "torch.tensor inline literal exceeds 4096 elements");
        return 0;
    }
    if (is_fp) out->has_fp = 1;
    out->vals[out->count] = dv;
    out->ivals[out->count] = (int64_t)dv;
    out->count++;
    out->rank = 0;
    return 1;
}

static uint32_t lower_torch_tensor_ctor(BuildCtx *ctx, ASTNode *args, uint32_t line) {
    ASTNode *data = find_pos_arg(args, 0);
    ASTNode *dev_n = find_named_arg(args, "device");
    ASTNode *dt_n = find_named_arg(args, "dtype");
    uint32_t dev = eval_device_arg(ctx, dev_n, line);
    uint32_t dt  = eval_dtype_arg(ctx, dt_n, line);
    FlatLit fl;
    memset(&fl, 0, sizeof(fl));
    char err[192] = "";
    if (!data || !flatten_tensor_lit(data, 0, &fl, err, sizeof(err))) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               err[0] ? err : "invalid argument to torch.tensor(...)");
        return MIR_NO_LOCAL;
    }
    MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
    MirType *i32t = mir_type_prim(ctx->mod, MIR_TY_I32);
    MirType *pt   = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
    MirType *dim_arr_ty = mir_type_array(ctx->mod, i64t, (uint64_t)(fl.rank > 0 ? fl.rank : 1));
    uint32_t dims_loc = new_temp(ctx, dim_arr_ty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = dims_loc, .is_static_origin = 1 });
    for (int i = 0; i < fl.rank; ++i) {
        uint32_t dv = emit_i64(ctx, fl.dims[i], line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1, .dst_path = mir_path_index(ctx->arena, mir_path_local(dims_loc), mir_sym_const(i)),
            .has_src_path = 1, .src_path = mir_path_local(dv), .has_dst_overwrite = 1
        });
    }
    int use_f64 = 0, use_i64 = !fl.has_fp;
    if (dt_n) {
        const char *ds = (dt_n->type == NODE_VAR_REF) ? dt_n->data.var_ref.name
                       : (dt_n->type == NODE_STRING_LIT ? dt_n->data.str_lit.s_val : NULL);
        int did = parse_dtype_str(ds);
        if (did == 1) { use_f64 = 1; use_i64 = 0; }
        else if (did >= 4 && did <= 8) { use_i64 = 1; use_f64 = 0; }
        else if (did == 0 || did == 2 || did == 3) { use_i64 = 0; use_f64 = 0; }
    }
    MirType *elem_ty = use_i64 ? i64t : mir_type_prim(ctx->mod, use_f64 ? MIR_TY_F64 : MIR_TY_F32);
    MirType *dat_arr_ty = mir_type_array(ctx->mod, elem_ty, (uint64_t)(fl.count > 0 ? fl.count : 1));
    uint32_t dat_loc = new_temp(ctx, dat_arr_ty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = dat_loc, .is_static_origin = 1 });
    for (int i = 0; i < fl.count; ++i) {
        uint32_t v;
        if (use_i64) {
            v = emit_i64(ctx, fl.ivals[i], line);
        } else {
            v = new_temp(ctx, elem_ty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CONST_FLOAT, .line = line, .dst_local = v, .float_imm = fl.vals[i]
            });
        }
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1, .dst_path = mir_path_index(ctx->arena, mir_path_local(dat_loc), mir_sym_const(i)),
            .has_src_path = 1, .src_path = mir_path_local(v), .has_dst_overwrite = 1
        });
    }
    MirType *ret_ty = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
    ret_ty->has_tensor_shape = 1;
    ret_ty->shape_rank = fl.rank;
    for (int i = 0; i < fl.rank && i < 8; ++i) ret_ty->shape_dims[i] = fl.dims[i];
    MirType *ats[5] = { pt, pt, i64t, i32t, i32t };
    uint32_t ls[5] = { dat_loc, dims_loc, emit_i64(ctx, fl.rank, line), dev, dt };
    const char *fnm = use_i64 ? "wky_tensor_from_i64" : (use_f64 ? "wky_tensor_from_f64" : "wky_tensor_from_f32");
    return torch_emit_call(ctx, fnm, ret_ty, 5, ats, NULL, ls, line);
}

static uint32_t lower_torch_ns_call(BuildCtx *ctx, const char *full_ns, const char *fnm,
                                    ASTNode *args, uint32_t line, int *handled);

static ASTNode *find_model_field_in_chain(const BuildMod *bm, const TorchModelEntry *tm,
                                          const char *name, const TorchModelEntry **owner_out) {
    const TorchModelEntry *cur = tm;
    int guard = 0;
    while (cur && cur->decl && guard++ < 16) {
        for (ASTNode *f = cur->decl->data.model_decl.fields; f; f = f->next) {
            if (f->data.var_decl.name && !strcmp(f->data.var_decl.name, name)) {
                if (owner_out) *owner_out = cur;
                return f;
            }
        }
        cur = cur->base;
    }
    (void)bm;
    return NULL;
}

static ASTNode *find_model_param_in_chain(const TorchModelEntry *tm, const char *name) {
    const TorchModelEntry *cur = tm;
    int guard = 0;
    while (cur && cur->decl && guard++ < 16) {
        for (ASTNode *pr = cur->decl->data.model_decl.params; pr; pr = pr->next) {
            if (pr->data.var_decl.name && !strcmp(pr->data.var_decl.name, name))
                return pr;
        }
        cur = cur->base;
    }
    return NULL;
}

static int model_chain_has_field(const BuildMod *bm, const TorchModelEntry *tm, const char *name) {
    if (!tm || !name) return 0;
    if (tm->decl && tm->decl->data.model_decl.base_is_builtin) {
        if (!strcmp(name, "weight") || !strcmp(name, "bias")) return 1;
    }
    return find_model_field_in_chain(bm, tm, name, NULL) != NULL;
}

static int base_has_field(const BuildMod *bm, const TorchModelEntry *tm, const char *name) {
    if (!tm || !tm->decl || !name) return 0;
    if (tm->decl->data.model_decl.base_is_builtin)
        return !strcmp(name, "weight") || !strcmp(name, "bias");
    if (tm->base) return model_chain_has_field(bm, tm->base, name);
    return 0;
}

static const TorchModelEntry *find_method_owner_in_chain(const BuildMod *bm,
                                                         const TorchModelEntry *tm,
                                                         const char *method_name) {
    const TorchModelEntry *cur = tm;
    int guard = 0;
    while (cur && cur->decl && guard++ < 16) {
        char mnm[256];
        snprintf(mnm, sizeof(mnm), "%s__%s", cur->name, method_name);
        if (mir_find_func(bm->mod, mnm)) return cur;
        cur = cur->base;
    }
    return NULL;
}

static uint32_t emit_model_forward(BuildCtx *ctx, const TorchModelEntry *model,
                                   uint32_t self, uint32_t input, uint32_t line) {
    MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
    MirType *mt = mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
    MirType *ats[] = { mt, tt };
    uint32_t ls[] = { self, input };
    uint32_t result = torch_emit_call(ctx, "wky_module_call_forward", tt, 2, ats, NULL, ls, line);
    const TorchModelEntry *owner = find_method_owner_in_chain(ctx->bm, model, "forward");
    if (owner) {
        char name[256];
        snprintf(name, sizeof(name), "%s__forward", owner->name);
        MirBlock *block = &ctx->fn->blocks[ctx->cur_bb];
        block->insts[block->inst_count - 1].tensor_signature = mir_find_func(ctx->mod, name);
    }
    return result;
}

static int base_has_method(const BuildMod *bm, const TorchModelEntry *tm, const char *mname) {
    if (!tm || !tm->decl || !mname) return 0;
    if (tm->decl->data.model_decl.base_is_builtin)
        return !strcmp(mname, "forward");
    if (tm->base) return find_method_owner_in_chain(bm, tm->base, mname) != NULL;
    return 0;
}

void torch_link_model_bases(BuildMod *bm) {
    for (TorchModelEntry *tm = bm->torch_models; tm; tm = tm->next) {
        ASTNode *md = tm->decl;
        if (!md || !md->data.model_decl.base_name || md->data.model_decl.base_is_builtin) continue;
        TorchModelEntry *b = torch_find_model(bm, md->data.model_decl.base_name);
        if (!b) {
            char msg[192];
            snprintf(msg, sizeof(msg), "model '%s' inherits from unknown base model '%s'",
                     tm->name, md->data.model_decl.base_name);
            mir_record_build_error(bm->mod, MIR_ERR_STRUCTURAL, resolve_src_line(md->line), tm->name, msg);
            continue;
        }
        tm->base = b;
    }
    for (TorchModelEntry *tm = bm->torch_models; tm; tm = tm->next) {
        ASTNode *md = tm->decl;
        if (!md) continue;
        /* Cycle detection */
        TorchModelEntry *slow = tm, *fast = tm;
        while (fast && fast->base && fast->base->base) {
            slow = slow->base;
            fast = fast->base->base;
            if (slow == fast) {
                mir_record_build_error(bm->mod, MIR_ERR_STRUCTURAL, resolve_src_line(md->line), tm->name,
                                       "cyclic model inheritance detected");
                tm->base = NULL;
                break;
            }
        }
        int has_base = (md->data.model_decl.base_name != NULL);
        for (ASTNode *f = md->data.model_decl.fields; f; f = f->next) {
            const char *fnm = f->data.var_decl.name;
            int exists = has_base && base_has_field(bm, tm, fnm);
            if (exists && !f->data.var_decl.is_override) {
                char msg[256];
                snprintf(msg, sizeof(msg), "model '%s' shadows base field '%s' without 'override'",
                         tm->name, fnm);
                mir_record_build_error(bm->mod, MIR_ERR_STRUCTURAL, resolve_src_line(f->line), tm->name, msg);
            } else if (!exists && f->data.var_decl.is_override) {
                char msg[256];
                snprintf(msg, sizeof(msg), "model '%s' marks field '%s' as 'override', but base has no such field",
                         tm->name, fnm);
                mir_record_build_error(bm->mod, MIR_ERR_STRUCTURAL, resolve_src_line(f->line), tm->name, msg);
            }
        }
        for (ASTNode *m = md->data.model_decl.methods; m; m = m->next) {
            if (m->type != NODE_FUNC_DECL || !m->data.func.name) continue;
            const char *d = strstr(m->data.func.name, "__");
            const char *mnm = d ? d + 2 : m->data.func.name;
            int exists = has_base && base_has_method(bm, tm, mnm);
            if (exists && !m->data.func.is_override) {
                char msg[256];
                snprintf(msg, sizeof(msg), "model '%s' shadows base method '%s' without 'override'",
                         tm->name, mnm);
                mir_record_build_error(bm->mod, MIR_ERR_STRUCTURAL, resolve_src_line(m->line), tm->name, msg);
            } else if (!exists && m->data.func.is_override) {
                char msg[256];
                snprintf(msg, sizeof(msg), "model '%s' marks method '%s' as 'override', but base has no such method",
                         tm->name, mnm);
                mir_record_build_error(bm->mod, MIR_ERR_STRUCTURAL, resolve_src_line(m->line), tm->name, msg);
            }
        }
    }
    /* Pre-declare all model constructor signatures so any model ctor can call any other regardless of list order! */
    for (TorchModelEntry *tm = bm->torch_models; tm; tm = tm->next) {
        ASTNode *md = tm->decl;
        if (!md) continue;
        uint32_t line = resolve_src_line(md->line);
        char ctor_name[192];
        snprintf(ctor_name, sizeof(ctor_name), "%s__new", tm->name);
        if (mir_find_func(bm->mod, ctor_name)) continue;
        MirType *mod_ty = mir_type_torch_handle(bm->mod, MIR_TY_NN_MODULE, tm->name);
        MirFunc *fn = mir_add_func(bm->mod, ctor_name, mod_ty, line);
        for (ASTNode *pr = md->data.model_decl.params; pr; pr = pr->next) {
            MirType *pty = lower_type_bm(bm, pr->data_type, line, ctor_name);
            (void)mir_add_local(bm->mod, fn, pr->data.var_decl.name, pty, 1, MIR_MODE_COPY, (int)line);
        }
    }
}

void torch_emit_hook_restore(BuildCtx *ctx, HookGuardEntry *hg) {
    if (!hg) return;
    MirType *pt = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
    MirType *vt = mir_type_prim(ctx->mod, MIR_TY_VOID);
    MirType *ats[1] = { pt };
    uint32_t ls[1] = { hg->group_local };
    torch_emit_call(ctx, "wky_hook_group_release", vt, 1, ats, NULL, ls, hg->line);
}

static void collect_hook_caps_rec(BuildCtx *ctx, ASTNode *n,
                                  const char **cap_names, uint32_t *cap_ids, MirType **cap_tys, int *cap_cnt,
                                  const char **excl, int *excl_cnt) {
    if (!n) return;
    switch (n->type) {
    case NODE_VAR_REF: {
        const char *nm = n->data.var_ref.name;
        if (!nm) return;
        for (int i = 0; i < *excl_cnt; ++i) if (!strcmp(excl[i], nm)) return;
        for (int i = 0; i < *cap_cnt; ++i) if (!strcmp(cap_names[i], nm)) return;
        uint32_t lid = lookup_local(ctx, nm);
        if (lid != MIR_NO_LOCAL && lid < ctx->fn->local_count && *cap_cnt < 32) {
            cap_names[*cap_cnt] = nm;
            cap_ids[*cap_cnt] = lid;
            cap_tys[*cap_cnt] = ctx->fn->locals[lid].type;
            (*cap_cnt)++;
        }
        return;
    }
    case NODE_VAR_DECL:
    case NODE_CONST_DECL:
        collect_hook_caps_rec(ctx, n->data.var_decl.init, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        if (n->data.var_decl.name && *excl_cnt < 64) excl[(*excl_cnt)++] = n->data.var_decl.name;
        return;
    case NODE_BLOCK:
    case NODE_UNSAFE_BLOCK:
    case NODE_UNCHECKED_BLOCK: {
        int saved_ex = *excl_cnt;
        for (ASTNode *s = n->data.block.stmts; s; s = s->next)
            collect_hook_caps_rec(ctx, s, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        *excl_cnt = saved_ex;
        return;
    }
    case NODE_ASSIGN:
        collect_hook_caps_rec(ctx, n->data.assign.target, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        collect_hook_caps_rec(ctx, n->data.assign.value, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        return;
    case NODE_BINARY_OP:
        collect_hook_caps_rec(ctx, n->data.bin_op.left, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        collect_hook_caps_rec(ctx, n->data.bin_op.right, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        return;
    case NODE_TERNARY:
        collect_hook_caps_rec(ctx, n->data.ternary.cond, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        collect_hook_caps_rec(ctx, n->data.ternary.then_expr, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        collect_hook_caps_rec(ctx, n->data.ternary.else_expr, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        return;
    case NODE_CALL:
        collect_hook_caps_rec(ctx, n->data.call.callee, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        for (ASTNode *a = n->data.call.args; a; a = a->next)
            collect_hook_caps_rec(ctx, a, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        return;
    case NODE_MEMBER_ACCESS:
        collect_hook_caps_rec(ctx, n->data.member_access.object, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        return;
    case NODE_INDEX:
        collect_hook_caps_rec(ctx, n->data.index.object, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        collect_hook_caps_rec(ctx, n->data.index.index, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        return;
    case NODE_DEREF:
    case NODE_AMP:
        collect_hook_caps_rec(ctx, n->data.deref.expr, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        return;
    case NODE_CAST:
        collect_hook_caps_rec(ctx, n->data.cast.val, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        return;
    case NODE_RETURN:
        collect_hook_caps_rec(ctx, n->data.ret_stmt.expr, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        return;
    case NODE_IF:
        collect_hook_caps_rec(ctx, n->data.if_stmt.cond, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        collect_hook_caps_rec(ctx, n->data.if_stmt.then_block, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        collect_hook_caps_rec(ctx, n->data.if_stmt.else_block, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        return;
    case NODE_WHILE:
        collect_hook_caps_rec(ctx, n->data.while_stmt.cond, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        collect_hook_caps_rec(ctx, n->data.while_stmt.body, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        return;
    case NODE_STRUCT_LITERAL:
        for (StructInitItem *it = n->data.struct_lit.items; it; it = it->next)
            collect_hook_caps_rec(ctx, it->value, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        return;
    case NODE_FOR: {
        int saved_ex = *excl_cnt;
        collect_hook_caps_rec(ctx, n->data.for_stmt.init, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        collect_hook_caps_rec(ctx, n->data.for_stmt.cond, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        collect_hook_caps_rec(ctx, n->data.for_stmt.step, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        collect_hook_caps_rec(ctx, n->data.for_stmt.body, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        *excl_cnt = saved_ex;
        return;
    }
    case NODE_EIN:
        collect_hook_caps_rec(ctx, n->data.ein_stmt.rhs1, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        collect_hook_caps_rec(ctx, n->data.ein_stmt.rhs2, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        return;
    case NODE_STEP_BLOCK:
        collect_hook_caps_rec(ctx, n->data.step_block.optim, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        collect_hook_caps_rec(ctx, n->data.step_block.body, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        return;
    case NODE_INFER:
        for (ASTNode *m = n->data.infer_stmt.models; m; m = m->next)
            collect_hook_caps_rec(ctx, m, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        collect_hook_caps_rec(ctx, n->data.infer_stmt.body, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        return;
    case NODE_BATCH: {
        int saved_ex = *excl_cnt;
        collect_hook_caps_rec(ctx, n->data.batch.collection, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        if (n->data.batch.iterator_var && *excl_cnt < 64) excl[(*excl_cnt)++] = n->data.batch.iterator_var;
        collect_hook_caps_rec(ctx, n->data.batch.body, cap_names, cap_ids, cap_tys, cap_cnt, excl, excl_cnt);
        *excl_cnt = saved_ex;
        return;
    }
    default:
        return;
    }
}

static void lower_hook_stmt(BuildCtx *ctx, ASTNode *n, uint32_t line) {
    MirType *tt   = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
    MirType *mt   = mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
    MirType *pt   = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
    MirType *i32t = mir_type_prim(ctx->mod, MIR_TY_I32);
    MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
    MirType *vt   = mir_type_prim(ctx->mod, MIR_TY_VOID);

    int hkind = n->data.hook_stmt.hook_kind;
    int is_wc = n->data.hook_stmt.is_wildcard;
    int pc    = n->data.hook_stmt.param_count;
    int tensor_arity = pc - (is_wc ? 1 : 0);
    if (tensor_arity < 1) tensor_arity = 1;
    if (tensor_arity > 2) tensor_arity = 2;

    MirType *target_ty = deduce_ast_type(ctx, n->data.hook_stmt.target, line);
    uint32_t target_loc = lower_expr(ctx, n->data.hook_stmt.target);
    if (target_loc == MIR_NO_LOCAL) return;

    const char *cap_names[32];
    uint32_t cap_ids[32];
    MirType *cap_tys[32];
    int cap_cnt = 0;
    const char *excl[64];
    int excl_cnt = 0;
    for (int i = 0; i < pc && excl_cnt < 64; ++i)
        if (n->data.hook_stmt.params[i]) excl[excl_cnt++] = n->data.hook_stmt.params[i];
    collect_hook_caps_rec(ctx, n->data.hook_stmt.body, cap_names, cap_ids, cap_tys, &cap_cnt, excl, &excl_cnt);

    uint32_t hid = ++ctx->bm->hook_seq;
    char env_sname[64];
    snprintf(env_sname, sizeof(env_sname), "$$hook_env_%u", hid);
    uint32_t env_ptr_loc = MIR_NO_LOCAL;
    MirType *env_struct_ty = NULL;
    if (cap_cnt > 0) {
        MirField *efields = arena_alloc(ctx->arena, sizeof(*efields) * (size_t)cap_cnt);
        for (int i = 0; i < cap_cnt; ++i) {
            char fn[16];
            snprintf(fn, sizeof(fn), "c%d", i);
            efields[i] = (MirField){ .name = arena_strdup(ctx->arena, fn), .type = pt, .line = line };
        }
        (void)mir_add_struct(ctx->mod, env_sname, 0, 0, efields, (uint32_t)cap_cnt);
        env_struct_ty = mir_type_struct(ctx->mod, env_sname, 0);
        uint32_t env_loc = new_temp(ctx, env_struct_ty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_CONST_NULL, .line = line, .dst_local = env_loc, .is_static_origin = 1
        });
        for (int i = 0; i < cap_cnt; ++i) {
            uint32_t addr_t = new_temp(ctx, pt, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = addr_t,
                .has_src_path = 1, .src_path = mir_path_local(cap_ids[i]),
                .address_of_storage = 1
            });
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_field(ctx->arena, mir_path_local(env_loc), (uint32_t)i),
                .has_src_path = 1, .src_path = mir_path_local(addr_t), .has_dst_overwrite = 1
            });
        }
        env_ptr_loc = new_temp(ctx, pt, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = env_ptr_loc,
            .has_src_path = 1, .src_path = mir_path_local(env_loc),
            .address_of_storage = 1
        });
    } else {
        env_ptr_loc = emit_null_ptr(ctx, line);
    }

    char hfname[64];
    snprintf(hfname, sizeof(hfname), "__wky_hook_%u", hid);
    MirFunc *hfn = mir_add_func(ctx->mod, hfname, tt, line);
    uint32_t p_env = mir_add_local(ctx->mod, hfn, "env", pt, 1, MIR_MODE_COPY, (int)line);
    uint32_t p_idx = mir_add_local(ctx->mod, hfn, "idx", i64t, 1, MIR_MODE_COPY, (int)line);
    uint32_t p_t0  = mir_add_local(ctx->mod, hfn, "t0", tt, 1, MIR_MODE_COPY, (int)line);
    uint32_t p_t1  = (tensor_arity == 2) ? mir_add_local(ctx->mod, hfn, "t1", tt, 1, MIR_MODE_COPY, (int)line) : MIR_NO_LOCAL;

    BuildCtx hctx = {
        .arena = ctx->arena, .bm = ctx->bm, .mod = ctx->mod, .fn = hfn,
        .diags = ctx->diags, .module_name = ctx->module_name,
        .active_model = ctx->active_model, .in_unsafe = 1
    };
    hctx.cur_bb = mir_add_block(ctx->mod, hfn, "entry");
    if (is_wc) {
        bind_local(&hctx, n->data.hook_stmt.params[0], p_idx);
        bind_local(&hctx, n->data.hook_stmt.params[1], p_t0);
        if (tensor_arity == 2 && p_t1 != MIR_NO_LOCAL) bind_local(&hctx, n->data.hook_stmt.params[2], p_t1);
    } else {
        bind_local(&hctx, n->data.hook_stmt.params[0], p_t0);
        if (tensor_arity == 2 && p_t1 != MIR_NO_LOCAL) bind_local(&hctx, n->data.hook_stmt.params[1], p_t1);
    }
    if (cap_cnt > 0 && env_struct_ty) {
        MirType *ep_ty = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
        ep_ty->inner = env_struct_ty;
        hfn->locals[p_env].type = ep_ty;
        for (int i = 0; i < cap_cnt; ++i) {
            uint32_t cp = new_temp(&hctx, pt, line);
            MirPath fp = mir_path_field(ctx->arena, mir_path_deref(ctx->arena, mir_path_local(p_env)), (uint32_t)i);
            mir_emit(ctx->mod, hfn, hctx.cur_bb, (MirInst){
                .op = MIR_OP_LOAD, .line = line, .dst_local = cp, .has_src_path = 1, .src_path = fp
            });
            uint32_t cap_l = mir_add_local(ctx->mod, hfn, cap_names[i], cap_tys[i], 0, MIR_MODE_MUT, (int)line);
            hfn->locals[cap_l].is_ref_slot = 1;
            mir_emit(ctx->mod, hfn, hctx.cur_bb, (MirInst){
                .op = MIR_OP_LOAN_MUT, .line = line, .dst_local = cap_l,
                .has_src_path = 1, .src_path = mir_path_local(cp)
            });
            bind_local(&hctx, cap_names[i], cap_l);
        }
    }
    lower_stmt(&hctx, n->data.hook_stmt.body);
    if (hfn->blocks[hctx.cur_bb].term.kind == MIR_TERM_NONE) {
        uint32_t nul = emit_null_tensor(&hctx, line);
        hfn->blocks[hctx.cur_bb].term = (MirTerm){
            .kind = MIR_TERM_RET, .line = line, .has_ret_path = 1, .ret_path = mir_path_local(nul)
        };
    }

    uint32_t fn_ptr_loc = new_temp(ctx, pt, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_FUNC_ADDR, .line = line, .dst_local = fn_ptr_loc, .callee_name = hfn->name
    });
    uint32_t hg_loc = torch_emit_call(ctx, "wky_hook_group_new", pt, 0, NULL, NULL, NULL, line);
    if (target_ty && target_ty->kind == MIR_TY_TENSOR) {
        if (hkind != 2 || is_wc || tensor_arity != 1) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "tensor hooks only support 'hook grad t (g) { ... }'");
            return;
        }
        MirType *ats[5] = { pt, tt, i64t, pt, pt };
        uint32_t ls[5] = { hg_loc, target_loc, emit_i64(ctx, 0, line), fn_ptr_loc, env_ptr_loc };
        torch_emit_call(ctx, "wky_hook_group_add_tensor_hook", vt, 5, ats, NULL, ls, line);
    } else if (is_wc) {
        MirType *cats[1] = { mt }; uint32_t cls[1] = { target_loc };
        uint32_t cnt_l = torch_emit_call(ctx, "wky_module_child_count", i64t, 1, cats, NULL, cls, line);
        uint32_t idx_l = emit_i64(ctx, 0, line);
        uint32_t hdr = mir_add_block(ctx->mod, ctx->fn, "hk_hdr");
        uint32_t body_bb = mir_add_block(ctx->mod, ctx->fn, "hk_body");
        uint32_t done_bb = mir_add_block(ctx->mod, ctx->fn, "hk_done");
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        ctx->cur_bb = hdr;
        uint32_t cond = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
        mir_emit(ctx->mod, ctx->fn, hdr, (MirInst){
            .op = MIR_OP_CMP, .sub_op = MIR_CMP_LT, .line = line, .dst_local = cond,
            .has_src_path = 1, .src_path = mir_path_local(idx_l),
            .has_src2_path = 1, .src2_path = mir_path_local(cnt_l)
        });
        ctx->fn->blocks[hdr].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond, .target = body_bb, .else_target = done_bb
        };
        ctx->cur_bb = body_bb;
        MirType *gats[2] = { mt, i64t }; uint32_t gls[2] = { target_loc, idx_l };
        uint32_t ch = torch_emit_call(ctx, "wky_module_get_child_at", mt, 2, gats, NULL, gls, line);
        MirType *ats[7] = { pt, mt, i32t, i32t, i64t, pt, pt };
        uint32_t ls[7] = { hg_loc, ch, emit_i32(ctx, hkind, line), emit_i32(ctx, tensor_arity, line), idx_l, fn_ptr_loc, env_ptr_loc };
        torch_emit_call(ctx, "wky_hook_group_add_module_hook", vt, 7, ats, NULL, ls, line);
        uint32_t one = emit_i64(ctx, 1, line);
        uint32_t nxt = new_temp(ctx, i64t, line);
        mir_emit(ctx->mod, ctx->fn, body_bb, (MirInst){
            .op = MIR_OP_WRAP_BINOP, .sub_op = MIR_BIN_ADD, .line = line, .dst_local = nxt,
            .has_src_path = 1, .src_path = mir_path_local(idx_l),
            .has_src2_path = 1, .src2_path = mir_path_local(one)
        });
        mir_emit(ctx->mod, ctx->fn, body_bb, (MirInst){
            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1, .dst_path = mir_path_local(idx_l),
            .has_src_path = 1, .src_path = mir_path_local(nxt), .has_dst_overwrite = 1
        });
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        ctx->cur_bb = done_bb;
    } else {
        MirType *ats[7] = { pt, mt, i32t, i32t, i64t, pt, pt };
        uint32_t ls[7] = { hg_loc, target_loc, emit_i32(ctx, hkind, line), emit_i32(ctx, tensor_arity, line),
                           emit_i64(ctx, 0, line), fn_ptr_loc, env_ptr_loc };
        torch_emit_call(ctx, "wky_hook_group_add_module_hook", vt, 7, ats, NULL, ls, line);
    }

    HookGuardEntry *hg = arena_alloc(ctx->arena, sizeof(*hg));
    hg->group_local = hg_loc;
    hg->scope_depth = ctx->scope_depth;
    hg->line = line;
    hg->next = ctx->hook_guards;
    ctx->hook_guards = hg;
}

int torch_try_lower_for_module_list(BuildCtx *ctx, ASTNode *n, uint32_t line) {
    if (!n || n->type != NODE_BATCH || !n->data.batch.collection) return 0;
    MirType *ct = deduce_ast_type(ctx, n->data.batch.collection, line);
    if (!ct || ct->kind != MIR_TY_NN_MODULE) return 0;
    MirType *mt = mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
    MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
    uint32_t col_l = lower_expr_as(ctx, n->data.batch.collection, mt);
    MirType *cats[1] = { mt }; uint32_t cls[1] = { col_l };
    uint32_t len_l = torch_emit_call(ctx, "wky_module_child_count", i64t, 1, cats, NULL, cls, line);
    uint32_t idx_l = emit_i64(ctx, 0, line);
    uint32_t hdr = mir_add_block(ctx->mod, ctx->fn, "ml_hdr");
    uint32_t body_bb = mir_add_block(ctx->mod, ctx->fn, "ml_body");
    uint32_t step_bb = mir_add_block(ctx->mod, ctx->fn, "ml_step");
    uint32_t done_bb = mir_add_block(ctx->mod, ctx->fn, "ml_done");
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
    ctx->cur_bb = hdr;
    uint32_t cond = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
    mir_emit(ctx->mod, ctx->fn, hdr, (MirInst){
        .op = MIR_OP_CMP, .sub_op = MIR_CMP_LT, .line = line, .dst_local = cond,
        .has_src_path = 1, .src_path = mir_path_local(idx_l),
        .has_src2_path = 1, .src2_path = mir_path_local(len_l)
    });
    ctx->fn->blocks[hdr].term = (MirTerm){
        .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond, .target = body_bb, .else_target = done_bb
    };
    int old_loop = ctx->has_loop;
    uint32_t old_b = ctx->break_bb, old_c = ctx->continue_bb, old_ld = ctx->loop_scope_depth;
    ctx->has_loop = 1; ctx->break_bb = done_bb; ctx->continue_bb = step_bb;
    ctx->loop_scope_depth = ctx->scope_depth + 1;
    ctx->cur_bb = body_bb;
    uint32_t body_depth = ++ctx->scope_depth;
    LocalBind *saved_b = ctx->binds;
    if (n->data.batch.iterator_var) {
        MirType *ety = n->data.batch.iter_type ? lower_type(ctx, n->data.batch.iter_type, line) : mt;
        MirType *gats[2] = { mt, i64t }; uint32_t gls[2] = { col_l, idx_l };
        uint32_t el = torch_emit_call(ctx, "wky_module_get_child_at", ety, 2, gats, NULL, gls, line);
        bind_local(ctx, n->data.batch.iterator_var, el);
    }
    lower_stmt(ctx, n->data.batch.body);
    if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
        emit_defers_down_to(ctx, body_depth);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            emit_scope_drops_down_to(ctx, body_depth, line);
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = step_bb };
    }
    ctx->binds = saved_b;
    ctx->scope_depth--;
    ctx->cur_bb = step_bb;
    uint32_t one = emit_i64(ctx, 1, line);
    uint32_t nxt = new_temp(ctx, i64t, line);
    mir_emit(ctx->mod, ctx->fn, step_bb, (MirInst){
        .op = MIR_OP_WRAP_BINOP, .sub_op = MIR_BIN_ADD, .line = line, .dst_local = nxt,
        .has_src_path = 1, .src_path = mir_path_local(idx_l),
        .has_src2_path = 1, .src2_path = mir_path_local(one)
    });
    mir_emit(ctx->mod, ctx->fn, step_bb, (MirInst){
        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
        .has_dst_path = 1, .dst_path = mir_path_local(idx_l),
        .has_src_path = 1, .src_path = mir_path_local(nxt), .has_dst_overwrite = 1
    });
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
    ctx->has_loop = old_loop; ctx->break_bb = old_b; ctx->continue_bb = old_c;
    ctx->loop_scope_depth = old_ld;
    ctx->cur_bb = done_bb;
    return 1;
}

static uint32_t emit_model_ctor_call(BuildCtx *ctx, const TorchModelEntry *tm,
                                     ASTNode *args, uint32_t line) {
    char ctor_name[192];
    snprintf(ctor_name, sizeof(ctor_name), "%s__new", tm->name);
    MirFunc *ctor = mir_find_func(ctx->mod, ctor_name);
    if (!ctor) return MIR_NO_LOCAL;
    uint32_t pc = ctor->param_count;
    uint32_t *arg_locs = pc ? arena_alloc(ctx->arena, sizeof(*arg_locs) * pc) : NULL;
    MirType **arg_tys = pc ? arena_alloc(ctx->arena, sizeof(*arg_tys) * pc) : NULL;
    uint32_t pi = 0;
    for (ASTNode *pr = tm->decl->data.model_decl.params; pr && pi < pc; pr = pr->next, ++pi) {
        ASTNode *supplied = find_named_arg(args, pr->data.var_decl.name);
        if (!supplied) supplied = find_pos_arg(args, (int)pi);
        if (!supplied) supplied = pr->data.var_decl.default_expr;
        if (!supplied) {
            mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                                   "missing required model constructor argument");
            return MIR_NO_LOCAL;
        }
        arg_tys[pi] = ctor->params[pi].type;
        arg_locs[pi] = lower_expr_as(ctx, supplied, arg_tys[pi]);
    }
    return torch_emit_call(ctx, ctor_name, ctor->ret_type, pc, arg_tys, NULL, arg_locs, line);
}

int torch_try_lower_model_var(BuildCtx *ctx, const char *name, uint32_t line, uint32_t *out_id) {
    if (!ctx->active_model || !name) return 0;
    uint32_t self_id = lookup_local(ctx, "self");
    if (self_id == MIR_NO_LOCAL) return 0;
    if (!strcmp(name, "super") && ctx->active_model->decl &&
        ctx->active_model->decl->data.model_decl.base_name) {
        *out_id = self_id;
        return 1;
    }
    MirType *mt = mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
    MirType *pt = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
    MirType *i32t = mir_type_prim(ctx->mod, MIR_TY_I32);
    MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
    MirType *f64t = mir_type_prim(ctx->mod, MIR_TY_F64);
    MirType *boolt = mir_type_prim(ctx->mod, MIR_TY_BOOL);
    ASTNode *f = find_model_field_in_chain(ctx->bm, ctx->active_model, name, NULL);
    if (f) {
        int fk = f->data.var_decl.model_field_kind;
        MirType *ft = f->data_type ? lower_type(ctx, f->data_type, line) : mt;
        MirType *ats[2] = { mt, pt };
        uint32_t ls[2] = { self_id, emit_cstr(ctx, name, line) };
        const char *fnm = (fk == 2) ? "wky_module_get_buffer"
                        : (fk == 3) ? "wky_module_get_cache"
                        : (fk == 1 || ft->kind == MIR_TY_TENSOR) ? "wky_module_get_param"
                        : "wky_module_get_submodule";
        *out_id = torch_emit_call(ctx, fnm, ft, 2, ats, NULL, ls, line);
        return 1;
    }
    ASTNode *pr = find_model_param_in_chain(ctx->active_model, name);
    if (pr) {
        MirType *ats[2] = { mt, pt };
        uint32_t ls[2] = { self_id, emit_cstr(ctx, name, line) };
        MirType *pty = lower_type(ctx, pr->data_type, line);
        if (pty->kind == MIR_TY_BOOL) {
            uint32_t raw = torch_emit_call(ctx, "wky_module_get_meta_bool", i32t, 2, ats, NULL, ls, line);
            *out_id = ensure_bool(ctx, raw, line);
            return 1;
        }
        if (is_float_type(pty)) {
            uint32_t raw = torch_emit_call(ctx, "wky_module_get_meta_f64", f64t, 2, ats, NULL, ls, line);
            if (pty->kind != MIR_TY_F64) {
                uint32_t c = new_temp(ctx, pty, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_CAST, .line = line, .dst_local = c, .cast_type = pty,
                    .has_src_path = 1, .src_path = mir_path_local(raw)
                });
                *out_id = c;
            } else {
                *out_id = raw;
            }
            return 1;
        }
        if (is_byte_slice_type(pty) ||
            (pty->kind == MIR_TY_RAW_PTR && pty->inner &&
             (pty->inner->kind == MIR_TY_U8 || pty->inner->kind == MIR_TY_I8 || pty->inner->kind == MIR_TY_CHAR))) {
            uint32_t sp = torch_emit_call(ctx, "wky_module_get_meta_str", pt, 2, ats, NULL, ls, line);
            if (pty->kind == MIR_TY_RAW_PTR) {
                *out_id = sp;
                return 1;
            }
            uint32_t sl = torch_emit_call(ctx, "wky_module_get_meta_str_len", i64t, 2, ats, NULL, ls, line);
            uint32_t out_s = new_temp(ctx, pty, line);
            MirCallArg *margs = arena_alloc(ctx->arena, sizeof(*margs) * 2);
            margs[0] = (MirCallArg){ .path = mir_path_local(sp), .mode = MIR_MODE_COPY };
            margs[1] = (MirCallArg){ .path = mir_path_local(sl), .mode = MIR_MODE_COPY };
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_INTRINSIC, .line = line, .dst_local = out_s,
                .callee_name = "__wky_make_slice", .args = margs, .arg_count = 2
            });
            *out_id = out_s;
            return 1;
        }
        uint32_t raw = torch_emit_call(ctx, "wky_module_get_meta_i64", i64t, 2, ats, NULL, ls, line);
        if (pty->kind != MIR_TY_I64) {
            uint32_t c = new_temp(ctx, pty, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CAST, .line = line, .dst_local = c, .cast_type = pty,
                .has_src_path = 1, .src_path = mir_path_local(raw)
            });
            *out_id = c;
        } else {
            *out_id = raw;
        }
        return 1;
    }
    if (!strcmp(name, "training")) {
        MirType *ats[1] = { mt };
        uint32_t ls[1] = { self_id };
        uint32_t raw = torch_emit_call(ctx, "wky_module_is_training", i32t, 1, ats, NULL, ls, line);
        *out_id = ensure_bool(ctx, raw, line);
        (void)boolt;
        return 1;
    }
    return 0;
}

int torch_try_lower_model_assign(BuildCtx *ctx, ASTNode *target, ASTNode *value, uint32_t line) {
    if (!ctx->active_model || !target || target->type != NODE_VAR_REF || !target->data.var_ref.name)
        return 0;
    const char *name = target->data.var_ref.name;
    if (lookup_local(ctx, name) != MIR_NO_LOCAL) return 0;
    ASTNode *f = find_model_field_in_chain(ctx->bm, ctx->active_model, name, NULL);
    if (!f) return 0;
    int fk = f->data.var_decl.model_field_kind;
    if (fk == 2 || fk == 3) {
        uint32_t self_id = lookup_local(ctx, "self");
        MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
        MirType *mt = mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
        MirType *pt = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
        MirType *vt = mir_type_prim(ctx->mod, MIR_TY_VOID);
        uint32_t val = lower_expr_as(ctx, value, tt);
        if (val == MIR_NO_LOCAL) return 1;
        MirType *ats[3] = { mt, pt, tt };
        uint32_t ls[3] = { self_id, emit_cstr(ctx, name, line), val };
        torch_emit_call(ctx, fk == 2 ? "wky_module_set_buffer" : "wky_module_set_cache",
                        vt, 3, ats, NULL, ls, line);
        return 1;
    }
    if (fk == 1 || (f->data_type && f->data_type->kind == TYPE_TENSOR)) {
        char msg[192];
        snprintf(msg, sizeof(msg),
                 "cannot assign to model param '%s' in method; only 'buffer' and 'cache' fields may be reassigned",
                 name);
        mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name, msg);
        return 1;
    }
    char msg[192];
    snprintf(msg, sizeof(msg), "cannot reassign model submodule field '%s' in method", name);
    mir_record_build_error(ctx->mod, MIR_ERR_EXCLUSIVITY, line, ctx->fn->name, msg);
    return 1;
}

void torch_synthesize_model_ctor(BuildMod *bm, TorchModelEntry *tm, MirDiagList *diags) {
    ASTNode *md = tm->decl;
    uint32_t line = resolve_src_line(md->line);
    char ctor_name[192];
    snprintf(ctor_name, sizeof(ctor_name), "%s__new", tm->name);
    MirType *mod_ty = mir_type_torch_handle(bm->mod, MIR_TY_NN_MODULE, tm->name);
    MirFunc *fn = mir_find_func(bm->mod, ctor_name);
    BuildCtx ctx = { .arena = bm->arena, .bm = bm, .mod = bm->mod, .fn = fn, .diags = diags,
                     .module_name = md->module_name };
    if (!fn) {
        fn = mir_add_func(bm->mod, ctor_name, mod_ty, line);
        ctx.fn = fn;
        for (ASTNode *pr = md->data.model_decl.params; pr; pr = pr->next) {
            MirType *pty = lower_type_bm(bm, pr->data_type, line, ctor_name);
            uint32_t pid = mir_add_local(bm->mod, fn, pr->data.var_decl.name, pty, 1, MIR_MODE_COPY, (int)line);
            bind_local(&ctx, pr->data.var_decl.name, pid);
        }
    } else {
        uint32_t pi = 0;
        for (ASTNode *pr = md->data.model_decl.params; pr && pi < fn->param_count; pr = pr->next, ++pi)
            bind_local(&ctx, pr->data.var_decl.name, pi);
    }
    ctx.cur_bb = mir_add_block(bm->mod, fn, "entry");
    MirType *pt = mir_type_prim(bm->mod, MIR_TY_RAW_PTR);
    MirType *i32t = mir_type_prim(bm->mod, MIR_TY_I32);
    MirType *i64t = mir_type_prim(bm->mod, MIR_TY_I64);
    MirType *f64t = mir_type_prim(bm->mod, MIR_TY_F64);
    MirType *vt = mir_type_prim(bm->mod, MIR_TY_VOID);
    uint32_t self_id = MIR_NO_LOCAL;
    if (md->data.model_decl.base_is_builtin) {
        const char *full_ns = torch_resolve_alias(bm, md->data.model_decl.base_builtin_alias);
        if (!full_ns) full_ns = "torch.nn";
        int handled = 0;
        self_id = lower_torch_ns_call(&ctx, full_ns, md->data.model_decl.base_builtin_fn,
                                      md->data.model_decl.base_args, line, &handled);
        if (!handled || self_id == MIR_NO_LOCAL) {
            mir_record_build_error(bm->mod, MIR_ERR_STRUCTURAL, line, ctor_name,
                                   "unknown built-in base model in inheritance clause");
            return;
        }
    } else if (tm->base) {
        self_id = emit_model_ctor_call(&ctx, tm->base, md->data.model_decl.base_args, line);
        if (self_id == MIR_NO_LOCAL) return;
    } else {
        self_id = torch_emit_call(&ctx, "wky_module_new", mod_ty, 0, NULL, NULL, NULL, line);
    }
    for (ASTNode *pr = md->data.model_decl.params; pr; pr = pr->next) {
        uint32_t pid = lookup_local(&ctx, pr->data.var_decl.name);
        MirType *pty = fn->locals[pid].type;
        if (pty->kind == MIR_TY_BOOL) {
            uint32_t b32 = new_temp(&ctx, i32t, line);
            mir_emit(bm->mod, fn, ctx.cur_bb, (MirInst){
                .op = MIR_OP_CAST, .line = line, .dst_local = b32, .cast_type = i32t,
                .has_src_path = 1, .src_path = mir_path_local(pid)
            });
            MirType *ats[3] = { mod_ty, pt, i32t };
            uint32_t ls[3] = { self_id, emit_cstr(&ctx, pr->data.var_decl.name, line), b32 };
            torch_emit_call(&ctx, "wky_module_set_meta_bool", vt, 3, ats, NULL, ls, line);
        } else if (is_float_type(pty)) {
            uint32_t d64 = pid;
            if (pty->kind != MIR_TY_F64) {
                d64 = new_temp(&ctx, f64t, line);
                mir_emit(bm->mod, fn, ctx.cur_bb, (MirInst){
                    .op = MIR_OP_CAST, .line = line, .dst_local = d64, .cast_type = f64t,
                    .has_src_path = 1, .src_path = mir_path_local(pid)
                });
            }
            MirType *ats[3] = { mod_ty, pt, f64t };
            uint32_t ls[3] = { self_id, emit_cstr(&ctx, pr->data.var_decl.name, line), d64 };
            torch_emit_call(&ctx, "wky_module_set_meta_f64", vt, 3, ats, NULL, ls, line);
        } else if (is_byte_slice_type(pty)) {
            uint32_t dp = new_temp(&ctx, pt, line);
            MirCallArg *da = arena_alloc(bm->arena, sizeof(*da));
            da[0] = (MirCallArg){ .path = mir_path_local(pid), .mode = MIR_MODE_COPY };
            mir_emit(bm->mod, fn, ctx.cur_bb, (MirInst){
                .op = MIR_OP_INTRINSIC, .line = line, .dst_local = dp,
                .callee_name = "__wky_slice_data", .args = da, .arg_count = 1
            });
            uint32_t ln = new_temp(&ctx, i64t, line);
            mir_emit(bm->mod, fn, ctx.cur_bb, (MirInst){
                .op = MIR_OP_SLICE_LEN, .line = line, .dst_local = ln,
                .has_src_path = 1, .src_path = mir_path_local(pid)
            });
            MirType *ats[4] = { mod_ty, pt, pt, i64t };
            uint32_t ls[4] = { self_id, emit_cstr(&ctx, pr->data.var_decl.name, line), dp, ln };
            torch_emit_call(&ctx, "wky_module_set_meta_str", vt, 4, ats, NULL, ls, line);
        } else if (pty->kind == MIR_TY_RAW_PTR && pty->inner &&
                   (pty->inner->kind == MIR_TY_U8 || pty->inner->kind == MIR_TY_I8 || pty->inner->kind == MIR_TY_CHAR)) {
            MirType *sl_ats[1] = { pt };
            uint32_t sl_ls[1] = { pid };
            uint32_t ln = torch_emit_call(&ctx, "strlen", i64t, 1, sl_ats, NULL, sl_ls, line);
            MirType *ats[4] = { mod_ty, pt, pt, i64t };
            uint32_t ls[4] = { self_id, emit_cstr(&ctx, pr->data.var_decl.name, line), pid, ln };
            torch_emit_call(&ctx, "wky_module_set_meta_str", vt, 4, ats, NULL, ls, line);
        } else if (is_int_type(pty)) {
            uint32_t c64 = pid;
            if (pty->kind != MIR_TY_I64) {
                c64 = new_temp(&ctx, i64t, line);
                mir_emit(bm->mod, fn, ctx.cur_bb, (MirInst){
                    .op = MIR_OP_CAST, .line = line, .dst_local = c64, .cast_type = i64t,
                    .has_src_path = 1, .src_path = mir_path_local(pid)
                });
            }
            MirType *ats[3] = { mod_ty, pt, i64t };
            uint32_t ls[3] = { self_id, emit_cstr(&ctx, pr->data.var_decl.name, line), c64 };
            torch_emit_call(&ctx, "wky_module_set_meta_i64", vt, 3, ats, NULL, ls, line);
        }
    }
    for (ASTNode *f = md->data.model_decl.fields; f; f = f->next) {
        int fk = f->data.var_decl.model_field_kind;
        if (f->data.var_decl.is_override) {
            MirType *oats[2] = { mod_ty, pt };
            uint32_t ols[2] = { self_id, emit_cstr(&ctx, f->data.var_decl.name, line) };
            torch_emit_call(&ctx, "wky_module_mark_overridden", vt, 2, oats, NULL, ols, line);
        }
        MirType *sub_mod_ty = mir_type_torch_handle(bm->mod, MIR_TY_NN_MODULE, NULL);
        if (fk == 4 && f->data.var_decl.init && f->data.var_decl.init->type == NODE_STRUCT_LITERAL) {
            uint32_t seq_m = torch_emit_call(&ctx, "wky_module_new", sub_mod_ty, 0, NULL, NULL, NULL, line);
            int64_t idx = 0;
            for (StructInitItem *it = f->data.var_decl.init->data.struct_lit.items; it; it = it->next, ++idx) {
                uint32_t ev = lower_expr_as(&ctx, it->value, sub_mod_ty);
                if (ev == MIR_NO_LOCAL) continue;
                MirType *ats[3] = { sub_mod_ty, i64t, sub_mod_ty };
                uint32_t ls[3] = { seq_m, emit_i64(&ctx, idx, line), ev };
                torch_emit_call(&ctx, "wky_module_register_submodule_idx", vt, 3, ats, NULL, ls, line);
            }
            MirType *ats[3] = { mod_ty, pt, sub_mod_ty };
            uint32_t ls[3] = { self_id, emit_cstr(&ctx, f->data.var_decl.name, line), seq_m };
            torch_emit_call(&ctx, "wky_module_register_submodule", vt, 3, ats, NULL, ls, line);
            continue;
        }
        if (fk == 5 && f->data.var_decl.init && f->data.var_decl.init->type == NODE_MODEL_LIST_COMP) {
            ASTNode *lc = f->data.var_decl.init;
            uint32_t list_m = torch_emit_call(&ctx, "wky_module_new", sub_mod_ty, 0, NULL, NULL, NULL, line);
            uint32_t lo_v = lc->data.model_list_comp.lo_expr
                                ? lower_expr_as(&ctx, lc->data.model_list_comp.lo_expr, i64t)
                                : emit_i64(&ctx, 0, line);
            uint32_t hi_v = lower_expr_as(&ctx, lc->data.model_list_comp.hi_expr, i64t);
            uint32_t i_loc = new_temp(&ctx, i64t, line);
            mir_emit(bm->mod, fn, ctx.cur_bb, (MirInst){
                .op = MIR_OP_COPY, .line = line, .dst_local = i_loc,
                .has_src_path = 1, .src_path = mir_path_local(lo_v)
            });
            uint32_t hdr = mir_add_block(bm->mod, fn, "lc_hdr");
            uint32_t body_bb = mir_add_block(bm->mod, fn, "lc_body");
            uint32_t done_bb = mir_add_block(bm->mod, fn, "lc_done");
            fn->blocks[ctx.cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
            ctx.cur_bb = hdr;
            uint32_t cond = new_temp(&ctx, mir_type_prim(bm->mod, MIR_TY_BOOL), line);
            mir_emit(bm->mod, fn, hdr, (MirInst){
                .op = MIR_OP_CMP, .sub_op = MIR_CMP_LT, .line = line, .dst_local = cond,
                .has_src_path = 1, .src_path = mir_path_local(i_loc),
                .has_src2_path = 1, .src2_path = mir_path_local(hi_v)
            });
            fn->blocks[hdr].term = (MirTerm){
                .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond, .target = body_bb, .else_target = done_bb
            };
            ctx.cur_bb = body_bb;
            LocalBind *saved_b = ctx.binds;
            bind_local(&ctx, lc->data.model_list_comp.var_name, i_loc);
            uint32_t ev = lower_expr_as(&ctx, lc->data.model_list_comp.elem_expr, sub_mod_ty);
            ctx.binds = saved_b;
            uint32_t rel = new_temp(&ctx, i64t, line);
            mir_emit(bm->mod, fn, ctx.cur_bb, (MirInst){
                .op = MIR_OP_WRAP_BINOP, .sub_op = MIR_BIN_SUB, .line = line, .dst_local = rel,
                .has_src_path = 1, .src_path = mir_path_local(i_loc),
                .has_src2_path = 1, .src2_path = mir_path_local(lo_v)
            });
            MirType *rats[3] = { sub_mod_ty, i64t, sub_mod_ty };
            uint32_t rls[3] = { list_m, rel, ev };
            torch_emit_call(&ctx, "wky_module_register_submodule_idx", vt, 3, rats, NULL, rls, line);
            uint32_t one = emit_i64(&ctx, 1, line);
            uint32_t nxt = new_temp(&ctx, i64t, line);
            mir_emit(bm->mod, fn, ctx.cur_bb, (MirInst){
                .op = MIR_OP_WRAP_BINOP, .sub_op = MIR_BIN_ADD, .line = line, .dst_local = nxt,
                .has_src_path = 1, .src_path = mir_path_local(i_loc),
                .has_src2_path = 1, .src2_path = mir_path_local(one)
            });
            mir_emit(bm->mod, fn, ctx.cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(i_loc),
                .has_src_path = 1, .src_path = mir_path_local(nxt), .has_dst_overwrite = 1
            });
            fn->blocks[ctx.cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
            ctx.cur_bb = done_bb;
            MirType *ats[3] = { mod_ty, pt, sub_mod_ty };
            uint32_t ls[3] = { self_id, emit_cstr(&ctx, f->data.var_decl.name, line), list_m };
            torch_emit_call(&ctx, "wky_module_register_submodule", vt, 3, ats, NULL, ls, line);
            continue;
        }
        if (fk == 6 && f->data.var_decl.init && f->data.var_decl.init->type == NODE_STRUCT_LITERAL) {
            uint32_t dict_m = torch_emit_call(&ctx, "wky_module_new", sub_mod_ty, 0, NULL, NULL, NULL, line);
            for (StructInitItem *it = f->data.var_decl.init->data.struct_lit.items; it; it = it->next) {
                uint32_t ev = lower_expr_as(&ctx, it->value, sub_mod_ty);
                if (ev == MIR_NO_LOCAL) continue;
                MirType *ats[3] = { sub_mod_ty, pt, sub_mod_ty };
                uint32_t ls[3] = { dict_m, emit_cstr(&ctx, it->field_name, line), ev };
                torch_emit_call(&ctx, "wky_module_register_submodule", vt, 3, ats, NULL, ls, line);
            }
            MirType *ats[3] = { mod_ty, pt, sub_mod_ty };
            uint32_t ls[3] = { self_id, emit_cstr(&ctx, f->data.var_decl.name, line), dict_m };
            torch_emit_call(&ctx, "wky_module_register_submodule", vt, 3, ats, NULL, ls, line);
            continue;
        }
        uint32_t fv = lower_expr(&ctx, f->data.var_decl.init);
        if (fv == MIR_NO_LOCAL) continue;
        MirType *ft = fn->locals[fv].type;
        if (fk != 0 && (!ft || ft->kind != MIR_TY_TENSOR)) {
            mir_record_build_error(bm->mod, MIR_ERR_STRUCTURAL, resolve_src_line(f->line), ctor_name,
                                   "model 'param'/'buffer'/'cache' field initializer must evaluate to a tensor");
            continue;
        }
        if (fk == 2 || fk == 3) {
            MirType *ats[3] = { mod_ty, pt, ft };
            uint32_t ls[3] = { self_id, emit_cstr(&ctx, f->data.var_decl.name, line), fv };
            torch_emit_call(&ctx, fk == 2 ? "wky_module_register_buffer" : "wky_module_register_cache",
                            vt, 3, ats, NULL, ls, line);
        } else if (fk == 1 || (ft && ft->kind == MIR_TY_TENSOR)) {
            MirType *ats[3] = { mod_ty, pt, ft };
            uint32_t ls[3] = { self_id, emit_cstr(&ctx, f->data.var_decl.name, line), fv };
            torch_emit_call(&ctx, "wky_module_register_param", vt, 3, ats, NULL, ls, line);
        } else {
            MirType *ats[3] = { mod_ty, pt, sub_mod_ty };
            uint32_t ls[3] = { self_id, emit_cstr(&ctx, f->data.var_decl.name, line), fv };
            torch_emit_call(&ctx, "wky_module_register_submodule", vt, 3, ats, NULL, ls, line);
        }
    }
    char fwd_name[192];
    snprintf(fwd_name, sizeof(fwd_name), "%s__forward", tm->name);
    MirFunc *fwd_fn = mir_find_func(bm->mod, fwd_name);
    if (fwd_fn && fwd_fn->param_count == 2) {
        uint32_t fp = new_temp(&ctx, pt, line);
        mir_emit(bm->mod, fn, ctx.cur_bb, (MirInst){
            .op = MIR_OP_FUNC_ADDR, .line = line, .dst_local = fp, .callee_name = fwd_fn->name
        });
        MirType *fats[2] = { mod_ty, pt };
        uint32_t fls[2] = { self_id, fp };
        torch_emit_call(&ctx, "wky_module_set_forward_fn", vt, 2, fats, NULL, fls, line);
    }
    fn->blocks[ctx.cur_bb].term = (MirTerm){
        .kind = MIR_TERM_RET, .line = line, .has_ret_path = 1, .ret_path = mir_path_local(self_id)
    };
}

static uint32_t lower_ein_stmt(BuildCtx *ctx, ASTNode *n) {
    uint32_t line = resolve_src_line(n->line);
    const char *lhs_spec = n->data.ein_stmt.lhs_spec ? n->data.ein_stmt.lhs_spec : "";
    const char *rhs1_spec = n->data.ein_stmt.rhs1_spec ? n->data.ein_stmt.rhs1_spec : "";
    const char *rhs2_spec = n->data.ein_stmt.rhs2_spec ? n->data.ein_stmt.rhs2_spec : NULL;
    char eq[512];
    if (n->data.ein_stmt.rhs2 && rhs2_spec)
        snprintf(eq, sizeof(eq), "%s=%s*%s", lhs_spec, rhs1_spec, rhs2_spec);
    else
        snprintf(eq, sizeof(eq), "%s=%s", lhs_spec, rhs1_spec);

    /* Collect split_dims for any merged axis `(h,d)` on the RHS. */
    uint32_t split_locals[16];
    int split_cnt = 0;
    const char *rhs_specs[2] = { rhs1_spec, rhs2_spec };
    MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
    for (int ri = 0; ri < 2; ++ri) {
        const char *sp = rhs_specs[ri];
        if (!sp) continue;
        const char *q = sp;
        while (*q) {
            if (*q == '(') {
                q++;
                while (*q && *q != ')') {
                    while (*q == ' ' || *q == ',') q++;
                    if (*q == ')') break;
                    const char *ns = q;
                    while (*q && *q != ',' && *q != ')' && *q != ' ') q++;
                    size_t nl = (size_t)(q - ns);
                    if (nl > 0 && nl < 64 && split_cnt < 16) {
                        char aname[64];
                        memcpy(aname, ns, nl);
                        aname[nl] = '\0';
                        uint32_t lid = lookup_local(ctx, aname);
                        if (lid != MIR_NO_LOCAL && is_int_type(ctx->fn->locals[lid].type)) {
                            uint32_t c64 = lid;
                            if (ctx->fn->locals[lid].type->kind != MIR_TY_I64) {
                                c64 = new_temp(ctx, i64t, line);
                                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                                    .op = MIR_OP_CAST, .line = line, .dst_local = c64, .cast_type = i64t,
                                    .has_src_path = 1, .src_path = mir_path_local(lid)
                                });
                            }
                            split_locals[split_cnt++] = c64;
                        } else {
                            split_locals[split_cnt++] = emit_i64(ctx, -1, line);
                        }
                    }
                }
                if (*q == ')') q++;
            } else {
                q++;
            }
        }
    }
    MirType *pt = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
    MirType *sat = mir_type_array(ctx->mod, i64t, (uint64_t)(split_cnt > 0 ? split_cnt : 1));
    uint32_t split_dims = new_temp(ctx, sat, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_NULL, .line = line, .dst_local = split_dims, .is_static_origin = 1
    });
    for (int i = 0; i < split_cnt; ++i) {
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1, .dst_path = mir_path_index(ctx->arena, mir_path_local(split_dims), mir_sym_const(i)),
            .has_src_path = 1, .src_path = mir_path_local(split_locals[i]), .has_dst_overwrite = 1
        });
    }
    MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
    uint32_t a = lower_expr_as(ctx, n->data.ein_stmt.rhs1, tt);
    uint32_t res = MIR_NO_LOCAL;
    if (n->data.ein_stmt.rhs2) {
        uint32_t b = lower_expr_as(ctx, n->data.ein_stmt.rhs2, tt);
        MirType *ats[5] = { pt, tt, tt, pt, i64t };
        uint32_t ls[5] = { emit_cstr(ctx, eq, line), a, b, split_dims, emit_i64(ctx, split_cnt, line) };
        res = torch_emit_call(ctx, "wky_tensor_ein2", tt, 5, ats, NULL, ls, line);
    } else {
        MirType *ats[4] = { pt, tt, pt, i64t };
        uint32_t ls[4] = { emit_cstr(ctx, eq, line), a, split_dims, emit_i64(ctx, split_cnt, line) };
        res = torch_emit_call(ctx, "wky_tensor_ein1", tt, 4, ats, NULL, ls, line);
    }
    if (n->data.ein_stmt.is_assign) {
        uint32_t dst = lookup_local(ctx, n->data.ein_stmt.lhs_name);
        if (dst != MIR_NO_LOCAL) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_local(dst),
                .has_src_path = 1, .src_path = mir_path_local(res), .has_dst_overwrite = 1
            });
            return dst;
        }
    }
    uint32_t lhs_id = mir_add_local(ctx->mod, ctx->fn, n->data.ein_stmt.lhs_name, tt, 0, MIR_MODE_COPY, (int)line);
    bind_local(ctx, n->data.ein_stmt.lhs_name, lhs_id);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
        .has_dst_path = 1, .dst_path = mir_path_local(lhs_id),
        .has_src_path = 1, .src_path = mir_path_local(res), .has_dst_overwrite = 1
    });
    return lhs_id;
}

int torch_try_lower_expr(BuildCtx *ctx, ASTNode *n, MirType *expected_ty, uint32_t *out_id) {
    (void)expected_ty;
    if (!n || n->type != NODE_STEP_BLOCK) return 0;
    uint32_t line = resolve_src_line(n->line);
    MirType *ot = mir_type_torch_handle(ctx->mod, MIR_TY_OPTIM, NULL);
    MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
    MirType *vt = mir_type_prim(ctx->mod, MIR_TY_VOID);
    uint32_t opt_l = lower_expr_as(ctx, n->data.step_block.optim, ot);
    MirType *oats[1] = { ot };
    uint32_t ols[1] = { opt_l };
    torch_emit_call(ctx, "wky_optim_zero_grad", vt, 1, oats, NULL, ols, line);

    ASTNode *body = n->data.step_block.body;
    uint32_t loss_l = MIR_NO_LOCAL;
    if (body && body->type == NODE_BLOCK) {
        LocalBind *saved = ctx->binds;
        uint32_t depth = ++ctx->scope_depth;
        for (ASTNode *s = body->data.block.stmts; s; s = s->next) {
            if (!s->next && s->type != NODE_VAR_DECL && s->type != NODE_ASSIGN &&
                s->type != NODE_IF && s->type != NODE_WHILE && s->type != NODE_FOR &&
                s->type != NODE_FOR_DATA && s->type != NODE_INFER) {
                if (s->type == NODE_RETURN)
                    loss_l = lower_expr_as(ctx, s->data.ret_stmt.expr, tt);
                else
                    loss_l = lower_expr_as(ctx, s, tt);
            } else {
                lower_stmt(ctx, s);
            }
        }
        emit_scope_drops_down_to(ctx, depth, line);
        ctx->scope_depth--;
        ctx->binds = saved;
    } else if (body) {
        loss_l = lower_expr_as(ctx, body, tt);
    }
    if (loss_l == MIR_NO_LOCAL) {
        mir_record_build_error(ctx->mod, MIR_ERR_STRUCTURAL, line, ctx->fn->name,
                               "opt.step { ... } must evaluate to a loss tensor");
        *out_id = MIR_NO_LOCAL;
        return 1;
    }
    MirType *tats[1] = { tt };
    uint32_t tls[1] = { loss_l };
    torch_emit_call(ctx, "wky_tensor_backward", vt, 1, tats, NULL, tls, line);
    torch_emit_call(ctx, "wky_optim_step", vt, 1, oats, NULL, ols, line);
    *out_id = torch_emit_call(ctx, "wky_tensor_detach", tt, 1, tats, NULL, tls, line);
    return 1;
}

int torch_try_lower_stmt(BuildCtx *ctx, ASTNode *n) {
    if (!n) return 0;
    uint32_t line = resolve_src_line(n->line);
    if (n->type == NODE_TORCH_DEFAULT) {
        int dev = n->data.torch_default.device ? parse_device_str(n->data.torch_default.device) : -1;
        int dt  = n->data.torch_default.dtype  ? parse_dtype_str(n->data.torch_default.dtype)   : -1;
        MirType *i32t = mir_type_prim(ctx->mod, MIR_TY_I32);
        MirType *ats[2] = { i32t, i32t };
        uint32_t ls[2] = { emit_i32(ctx, dev, line), emit_i32(ctx, dt, line) };
        torch_emit_call(ctx, "wky_torch_set_default", mir_type_prim(ctx->mod, MIR_TY_VOID), 2, ats, NULL, ls, line);
        return 1;
    }
    if (n->type == NODE_EIN) {
        (void)lower_ein_stmt(ctx, n);
        return 1;
    }
    if (n->type == NODE_HOOK_STMT) {
        lower_hook_stmt(ctx, n, line);
        return 1;
    }
    if (n->type == NODE_INFER) {
        MirType *i32t = mir_type_prim(ctx->mod, MIR_TY_I32);
        MirType *mt = mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
        MirType *vt = mir_type_prim(ctx->mod, MIR_TY_VOID);
        InferGuardEntry *ig = arena_alloc(ctx->arena, sizeof(*ig));
        memset(ig, 0, sizeof(*ig));
        ig->line = line;
        ig->scope_depth = ++ctx->scope_depth;
        for (ASTNode *me = n->data.infer_stmt.models; me && ig->model_count < 16; me = me->next) {
            uint32_t ml = lower_expr_as(ctx, me, mt);
            MirType *mats[1] = { mt };
            uint32_t mls[1] = { ml };
            uint32_t pt = torch_emit_call(ctx, "wky_module_is_training", i32t, 1, mats, NULL, mls, line);
            torch_emit_call(ctx, "wky_module_eval", vt, 1, mats, NULL, mls, line);
            ig->model_locals[ig->model_count] = ml;
            ig->prev_train_locals[ig->model_count] = pt;
            ig->model_count++;
        }
        uint32_t zero = emit_i32(ctx, 0, line);
        MirType *gats[1] = { i32t };
        uint32_t gls[1] = { zero };
        ig->prev_grad_local = torch_emit_call(ctx, "wky_torch_set_grad_enabled", i32t, 1, gats, NULL, gls, line);

        InferGuardEntry *saved_ig = ctx->infer_guards;
        ig->next = ctx->infer_guards;
        ctx->infer_guards = ig;

        LocalBind *saved_binds = ctx->binds;
        if (n->data.infer_stmt.body && n->data.infer_stmt.body->type == NODE_BLOCK) {
            for (ASTNode *s = n->data.infer_stmt.body->data.block.stmts; s; s = s->next) {
                lower_stmt(ctx, s);
                if (ctx->fn->blocks[ctx->cur_bb].term.kind != MIR_TERM_NONE) break;
            }
        } else {
            lower_stmt(ctx, n->data.infer_stmt.body);
        }
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE) {
            torch_emit_infer_restore(ctx, ig);
            emit_scope_drops_down_to(ctx, ig->scope_depth, line);
        }
        ctx->infer_guards = saved_ig;
        ctx->scope_depth--;
        ctx->binds = saved_binds;
        return 1;
    }
    if (n->type == NODE_FOR_DATA) {
        MirType *dlt = mir_type_torch_handle(ctx->mod, MIR_TY_DATALOADER, NULL);
        MirType *tt  = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
        MirType *i32t = mir_type_prim(ctx->mod, MIR_TY_I32);
        MirType *vt = mir_type_prim(ctx->mod, MIR_TY_VOID);
        uint32_t dl = lower_expr_as(ctx, n->data.for_data.loader, dlt);
        MirType *rats[1] = { dlt };
        uint32_t rls[1] = { dl };
        torch_emit_call(ctx, "wky_dataloader_reset", vt, 1, rats, NULL, rls, line);

        LocalBind *saved = ctx->binds;
        uint32_t depth = ++ctx->scope_depth;
        uint32_t x_loc = mir_add_local(ctx->mod, ctx->fn, n->data.for_data.var_x, tt, 0, MIR_MODE_COPY, (int)line);
        uint32_t y_loc = mir_add_local(ctx->mod, ctx->fn, n->data.for_data.var_y, tt, 0, MIR_MODE_COPY, (int)line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = x_loc, .is_static_origin = 1 });
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = y_loc, .is_static_origin = 1 });
        bind_local(ctx, n->data.for_data.var_x, x_loc);
        bind_local(ctx, n->data.for_data.var_y, y_loc);

        uint32_t hdr = mir_add_block(ctx->mod, ctx->fn, "dl_hdr");
        uint32_t body_bb = mir_add_block(ctx->mod, ctx->fn, "dl_body");
        uint32_t done = mir_add_block(ctx->mod, ctx->fn, "dl_done");
        ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };

        ctx->cur_bb = hdr;
        MirType *nats[3] = { dlt, tt, tt };
        MirAccessMode nms[3] = { MIR_MODE_COPY, MIR_MODE_MUT, MIR_MODE_MUT };
        uint32_t nls[3] = { dl, x_loc, y_loc };
        uint32_t has_next = torch_emit_call(ctx, "wky_dataloader_next", i32t, 3, nats, nms, nls, line);
        uint32_t cond = ensure_bool(ctx, has_next, line);
        ctx->fn->blocks[hdr].term = (MirTerm){
            .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond, .target = body_bb, .else_target = done
        };

        int prev_loop = ctx->has_loop;
        uint32_t prev_brk = ctx->break_bb, prev_cont = ctx->continue_bb, prev_ld = ctx->loop_scope_depth;
        ctx->has_loop = 1; ctx->break_bb = done; ctx->continue_bb = hdr; ctx->loop_scope_depth = depth;
        ctx->cur_bb = body_bb;
        lower_scoped_stmt(ctx, n->data.for_data.body);
        if (ctx->fn->blocks[ctx->cur_bb].term.kind == MIR_TERM_NONE)
            ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        ctx->has_loop = prev_loop; ctx->break_bb = prev_brk; ctx->continue_bb = prev_cont; ctx->loop_scope_depth = prev_ld;

        ctx->cur_bb = done;
        emit_scope_drops_down_to(ctx, depth, line);
        ctx->scope_depth--;
        ctx->binds = saved;
        return 1;
    }
    return 0;
}

int torch_try_lower_binop(BuildCtx *ctx, ASTNode *n, int op, uint32_t l, MirType *lt,
                          uint32_t r, MirType *rt, uint32_t line, uint32_t *out_id) {
    (void)n;
    int l_t = (lt && lt->kind == MIR_TY_TENSOR);
    int r_t = (rt && rt->kind == MIR_TY_TENSOR);
    if (op != TOK_AT && !l_t && !r_t) return 0;
    MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
    MirType *f64t = mir_type_prim(ctx->mod, MIR_TY_F64);
    if (op == TOK_AT) {
        *out_id = emit_tensor_op_at(ctx, "wky_tensor_matmul_at", "matmul", l, tt, r, line);
        return 1;
    }
    if (l_t && r_t) {
        const char *fnm = NULL;
        switch (op) {
        case TOK_PLUS:  fnm = "wky_tensor_add"; break;
        case TOK_MINUS: fnm = "wky_tensor_sub"; break;
        case TOK_STAR:  fnm = "wky_tensor_mul"; break;
        case TOK_SLASH: fnm = "wky_tensor_div"; break;
        case TOK_ISEQ:  fnm = "wky_tensor_eq";  break;
        case TOK_NOTEQ: fnm = "wky_tensor_ne";  break;
        case TOK_LANGLE:fnm = "wky_tensor_lt";  break;
        case TOK_LEQ:   fnm = "wky_tensor_le";  break;
        case TOK_RANGLE:fnm = "wky_tensor_gt";  break;
        case TOK_REQ:   fnm = "wky_tensor_ge";  break;
        default: break;
        }
        if (fnm) {
            MirType *ats[2] = { tt, tt };
            uint32_t ls[2] = { l, r };
            *out_id = torch_emit_call(ctx, fnm, tt, 2, ats, NULL, ls, line);
            return 1;
        }
    } else if (l_t && (is_int_type(rt) || is_float_type(rt))) {
        uint32_t sv = r;
        if (rt->kind != MIR_TY_F64) {
            sv = new_temp(ctx, f64t, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CAST, .line = line, .dst_local = sv, .cast_type = f64t,
                .has_src_path = 1, .src_path = mir_path_local(r)
            });
        }
        const char *fnm = (op == TOK_PLUS) ? "wky_tensor_add_scalar"
                        : (op == TOK_MINUS) ? "wky_tensor_sub_scalar"
                        : (op == TOK_STAR) ? "wky_tensor_mul_scalar"
                        : (op == TOK_SLASH) ? "wky_tensor_div_scalar" : NULL;
        if (fnm) {
            MirType *ats[2] = { tt, f64t };
            uint32_t ls[2] = { l, sv };
            *out_id = torch_emit_call(ctx, fnm, tt, 2, ats, NULL, ls, line);
            return 1;
        }
    } else if (r_t && (is_int_type(lt) || is_float_type(lt))) {
        uint32_t sv = l;
        if (lt->kind != MIR_TY_F64) {
            sv = new_temp(ctx, f64t, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_CAST, .line = line, .dst_local = sv, .cast_type = f64t,
                .has_src_path = 1, .src_path = mir_path_local(l)
            });
        }
        if (op == TOK_PLUS || op == TOK_STAR) {
            MirType *ats[2] = { tt, f64t };
            uint32_t ls[2] = { r, sv };
            *out_id = torch_emit_call(ctx, op == TOK_PLUS ? "wky_tensor_add_scalar" : "wky_tensor_mul_scalar",
                                      tt, 2, ats, NULL, ls, line);
            return 1;
        }
        if (op == TOK_MINUS || op == TOK_SLASH) {
            MirType *ats[2] = { f64t, tt };
            uint32_t ls[2] = { sv, r };
            *out_id = torch_emit_call(ctx, op == TOK_MINUS ? "wky_tensor_rsub_scalar" : "wky_tensor_rdiv_scalar",
                                      tt, 2, ats, NULL, ls, line);
            return 1;
        }
    }
    return 0;
}

MirType *torch_deduce_module_member_type(BuildCtx *ctx, const MirType *ot, const char *mem, uint32_t line) {
    if (!mem) return mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
    if (!strcmp(mem, "len")) return mir_type_prim(ctx->mod, MIR_TY_I64);
    if (ot && ot->name) {
        TorchModelEntry *tm = torch_find_model(ctx->bm, ot->name);
        if (tm) {
            ASTNode *fd = find_model_field_in_chain(ctx->bm, tm, mem, NULL);
            if (fd && fd->data_type) return lower_type(ctx, fd->data_type, line);
            if (fd && fd->data.var_decl.model_field_kind >= 1 && fd->data.var_decl.model_field_kind <= 3)
                return mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
        }
    }
    if (!strcmp(mem, "weight") || !strcmp(mem, "bias") ||
        !strcmp(mem, "running_mean") || !strcmp(mem, "running_var") ||
        !strcmp(mem, "num_batches_tracked"))
        return mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
    return mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
}

int torch_try_lower_member(BuildCtx *ctx, ASTNode *n, uint32_t line, uint32_t *out_id) {
    if (!n || n->type != NODE_MEMBER_ACCESS || !n->data.member_access.member) return 0;
    const char *mem = n->data.member_access.member;
    ASTNode *obj = n->data.member_access.object;
    MirType *ot = deduce_ast_type(ctx, obj, line);
    if (ot && ot->kind == MIR_TY_NN_MODULE) {
        MirType *mt = mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
        MirType *pt = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
        MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
        uint32_t ol = lower_expr(ctx, obj);
        if (!strcmp(mem, "len")) {
            MirType *ats[1] = { mt };
            uint32_t ls[1] = { ol };
            *out_id = torch_emit_call(ctx, "wky_module_child_count", i64t, 1, ats, NULL, ls, line);
            return 1;
        }
        MirType *ret_ty = mt;
        const char *fnm = "wky_module_get_submodule";
        int is_builtin_param = (!strcmp(mem, "weight") || !strcmp(mem, "bias"));
        int is_builtin_buf = (!strcmp(mem, "running_mean") || !strcmp(mem, "running_var") ||
                              !strcmp(mem, "num_batches_tracked"));
        int resolved_user_field = 0;
        if (ot->name && !strcmp(ot->name, "__builtin__") && is_builtin_param) {
            ret_ty = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
            fnm = "wky_module_get_param";
            resolved_user_field = 1;
        } else if (ot->name) {
            TorchModelEntry *tm = torch_find_model(ctx->bm, ot->name);
            if (tm) {
                ASTNode *fd = find_model_field_in_chain(ctx->bm, tm, mem, NULL);
                if (fd) {
                    int fk = fd->data.var_decl.model_field_kind;
                    ret_ty = fd->data_type ? lower_type(ctx, fd->data_type, line) : mt;
                    fnm = (fk == 2) ? "wky_module_get_buffer"
                        : (fk == 3) ? "wky_module_get_cache"
                        : (fk == 1 || ret_ty->kind == MIR_TY_TENSOR) ? "wky_module_get_param"
                        : "wky_module_get_submodule";
                    resolved_user_field = 1;
                }
            }
        }
        if (!resolved_user_field) {
            if (is_builtin_param) {
                ret_ty = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
                fnm = "wky_module_get_param";
            } else if (is_builtin_buf) {
                ret_ty = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
                fnm = "wky_module_get_buffer";
            }
        }
        MirType *ats[2] = { mt, pt };
        uint32_t ls[2] = { ol, emit_cstr(ctx, mem, line) };
        *out_id = torch_emit_call(ctx, fnm, ret_ty, 2, ats, NULL, ls, line);
        return 1;
    }
    if (!ot || ot->kind != MIR_TY_TENSOR) return 0;
    if (!strcmp(mem, "ndim") || !strcmp(mem, "numel") || !strcmp(mem, "device") ||
        !strcmp(mem, "dtype") || !strcmp(mem, "requires_grad")) {
        uint32_t ol = lower_expr(ctx, obj);
        MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
        MirType *rt = (!strcmp(mem, "ndim") || !strcmp(mem, "numel"))
                          ? mir_type_prim(ctx->mod, MIR_TY_I64) : mir_type_prim(ctx->mod, MIR_TY_I32);
        char fnm[64];
        snprintf(fnm, sizeof(fnm), "wky_tensor_%s", mem);
        MirType *ats[1] = { tt };
        uint32_t ls[1] = { ol };
        *out_id = torch_emit_call(ctx, fnm, rt, 1, ats, NULL, ls, line);
        return 1;
    }
    if (!strcmp(mem, "grad")) {
        uint32_t ol = lower_expr(ctx, obj);
        MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
        MirType *ats[1] = { tt };
        uint32_t ls[1] = { ol };
        *out_id = torch_emit_call(ctx, "wky_tensor_grad", tt, 1, ats, NULL, ls, line);
        return 1;
    }
    return 0;
}

int torch_try_lower_index(BuildCtx *ctx, ASTNode *n, uint32_t line, uint32_t *out_id) {
    if (!n || n->type != NODE_INDEX) return 0;
    MirType *ot = deduce_ast_type(ctx, n->data.index.object, line);
    if (ot && ot->kind == MIR_TY_NN_MODULE) {
        MirType *mt = mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
        MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
        uint32_t ol = lower_expr(ctx, n->data.index.object);
        uint32_t il = lower_expr_as(ctx, n->data.index.index, i64t);
        MirType *ats[2] = { mt, i64t };
        uint32_t ls[2] = { ol, il };
        MirType *ret_ty = mt;
        if (n->data.index.object->type == NODE_VAR_REF && ctx->active_model) {
            ASTNode *fd = find_model_field_in_chain(ctx->bm, ctx->active_model, n->data.index.object->data.var_ref.name, NULL);
            if (fd && fd->data.var_decl.model_elem_type) ret_ty = lower_type(ctx, fd->data.var_decl.model_elem_type, line);
        }
        *out_id = torch_emit_call(ctx, "wky_module_get_child_at", ret_ty, 2, ats, NULL, ls, line);
        return 1;
    }
    if (!ot || ot->kind != MIR_TY_TENSOR) return 0;
    MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
    uint32_t ol = lower_expr(ctx, n->data.index.object);
    uint32_t il = lower_expr_as(ctx, n->data.index.index, i64t);
    *out_id = emit_tensor_op_at(ctx, "wky_tensor_index_int_at", "tensor index", ol, i64t, il, line);
    return 1;
}

static uint32_t lower_torch_ns_call(BuildCtx *ctx, const char *full_ns, const char *fnm,
                                    ASTNode *args, uint32_t line, int *handled) {
    *handled = 1;
    MirType *tt   = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
    MirType *mt   = mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
    MirType *ot   = mir_type_torch_handle(ctx->mod, MIR_TY_OPTIM, NULL);
    MirType *dlt  = mir_type_torch_handle(ctx->mod, MIR_TY_DATALOADER, NULL);
    MirType *i32t = mir_type_prim(ctx->mod, MIR_TY_I32);
    MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
    MirType *f64t = mir_type_prim(ctx->mod, MIR_TY_F64);
    MirType *pt   = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
    MirType *vt   = mir_type_prim(ctx->mod, MIR_TY_VOID);

    if (!strcmp(full_ns, "torch")) {
        if (!strcmp(fnm, "tensor")) return lower_torch_tensor_ctor(ctx, args, line);
        if (!strcmp(fnm, "zeros") || !strcmp(fnm, "ones") || !strcmp(fnm, "randn") ||
            !strcmp(fnm, "rand") || !strcmp(fnm, "empty")) {
            uint32_t arr = 0, nd = 0; int rk = 0; int64_t sd[8] = {0};
            pack_dims_into_array(ctx, args, 8, &arr, &nd, &rk, sd, line);
            uint32_t dev = eval_device_arg(ctx, find_named_arg(args, "device"), line);
            uint32_t dt  = eval_dtype_arg(ctx, find_named_arg(args, "dtype"), line);
            MirType *ret = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
            if (rk > 0) {
                ret->has_tensor_shape = 1;
                ret->shape_rank = rk;
                for (int i = 0; i < rk; ++i) ret->shape_dims[i] = sd[i];
            }
            char sym[64];
            snprintf(sym, sizeof(sym), "wky_tensor_%s", fnm);
            MirType *ats[4] = { pt, i64t, i32t, i32t };
            uint32_t ls[4] = { arr, nd, dev, dt };
            return torch_emit_call(ctx, sym, ret, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "full")) {
            ASTNode *fill_n = find_named_arg(args, "fill_value");
            if (!fill_n) fill_n = find_pos_arg(args, count_pos_args(args) - 1);
            uint32_t arr = 0, nd = 0; int rk = 0; int64_t sd[8] = {0};
            pack_dims_into_array(ctx, args, find_named_arg(args, "fill_value") ? 8 : count_pos_args(args) - 1,
                                 &arr, &nd, &rk, sd, line);
            uint32_t fv = lower_expr_as(ctx, fill_n, f64t);
            uint32_t dev = eval_device_arg(ctx, find_named_arg(args, "device"), line);
            uint32_t dt  = eval_dtype_arg(ctx, find_named_arg(args, "dtype"), line);
            MirType *ats[5] = { pt, i64t, f64t, i32t, i32t };
            uint32_t ls[5] = { arr, nd, fv, dev, dt };
            return torch_emit_call(ctx, "wky_tensor_full", tt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "eye")) {
            uint32_t n = lower_expr_as(ctx, find_pos_arg(args, 0), i64t);
            uint32_t dev = eval_device_arg(ctx, find_named_arg(args, "device"), line);
            uint32_t dt  = eval_dtype_arg(ctx, find_named_arg(args, "dtype"), line);
            MirType *ats[3] = { i64t, i32t, i32t };
            uint32_t ls[3] = { n, dev, dt };
            return torch_emit_call(ctx, "wky_tensor_eye", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "arange")) {
            int np = count_pos_args(args);
            uint32_t s = (np >= 2) ? lower_expr_as(ctx, find_pos_arg(args, 0), f64t) : emit_f64(ctx, 0.0, line);
            uint32_t e = (np >= 2) ? lower_expr_as(ctx, find_pos_arg(args, 1), f64t) : lower_expr_as(ctx, find_pos_arg(args, 0), f64t);
            ASTNode *st_n = find_named_arg(args, "step");
            if (!st_n && np >= 3) st_n = find_pos_arg(args, 2);
            uint32_t st = st_n ? lower_expr_as(ctx, st_n, f64t) : emit_f64(ctx, 1.0, line);
            uint32_t dev = eval_device_arg(ctx, find_named_arg(args, "device"), line);
            uint32_t dt  = eval_dtype_arg(ctx, find_named_arg(args, "dtype"), line);
            MirType *ats[5] = { f64t, f64t, f64t, i32t, i32t };
            uint32_t ls[5] = { s, e, st, dev, dt };
            return torch_emit_call(ctx, "wky_tensor_arange", tt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "linspace")) {
            uint32_t s = lower_expr_as(ctx, find_pos_arg(args, 0), f64t);
            uint32_t e = lower_expr_as(ctx, find_pos_arg(args, 1), f64t);
            uint32_t n = lower_expr_as(ctx, find_pos_arg(args, 2), i64t);
            uint32_t dev = eval_device_arg(ctx, find_named_arg(args, "device"), line);
            uint32_t dt  = eval_dtype_arg(ctx, find_named_arg(args, "dtype"), line);
            MirType *ats[5] = { f64t, f64t, i64t, i32t, i32t };
            uint32_t ls[5] = { s, e, n, dev, dt };
            return torch_emit_call(ctx, "wky_tensor_linspace", tt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "zeros_like") || !strcmp(fnm, "ones_like") || !strcmp(fnm, "randn_like")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", fnm);
            uint32_t a = lower_expr_as(ctx, find_pos_arg(args, 0), tt);
            MirType *ats[1] = { tt }; uint32_t ls[1] = { a };
            return torch_emit_call(ctx, sym, tt, 1, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "matmul")) {
            uint32_t lhs = lower_expr_as(ctx, find_pos_arg(args, 0), tt);
            uint32_t rhs = lower_expr_as(ctx, find_pos_arg(args, 1), tt);
            return emit_tensor_op_at(ctx, "wky_tensor_matmul_at", "matmul", lhs, tt, rhs, line);
        }
        if (!strcmp(fnm, "sqrt") || !strcmp(fnm, "exp") || !strcmp(fnm, "log") ||
            !strcmp(fnm, "abs") || !strcmp(fnm, "sin") || !strcmp(fnm, "cos") || !strcmp(fnm, "tanh")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", fnm);
            MirType *ats[1] = { tt }; uint32_t ls[1] = { lower_expr_as(ctx, find_pos_arg(args, 0), tt) };
            return torch_emit_call(ctx, sym, tt, 1, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "load_data")) {
            ASTNode *sp = find_pos_arg(args, 0);
            ASTNode *bn = find_named_arg(args, "batch"); if (!bn) bn = find_pos_arg(args, 1);
            ASTNode *sn = find_named_arg(args, "shuffle"); if (!sn) sn = find_pos_arg(args, 2);
            uint32_t s_l = lower_expr(ctx, sp);
            uint32_t b_l = bn ? lower_expr_as(ctx, bn, i64t) : emit_i64(ctx, 32, line);
            uint32_t sh_l = sn ? lower_expr_as(ctx, sn, i32t) : emit_i32(ctx, 0, line);
            MirType *ats[3] = { pt, i64t, i32t }; uint32_t ls[3] = { s_l, b_l, sh_l };
            return torch_emit_call(ctx, "wky_load_data", dlt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "DataLoader")) {
            ASTNode *xn = find_pos_arg(args, 0), *yn = find_pos_arg(args, 1);
            ASTNode *bn = find_named_arg(args, "batch"); if (!bn) bn = find_pos_arg(args, 2);
            ASTNode *sn = find_named_arg(args, "shuffle"); if (!sn) sn = find_pos_arg(args, 3);
            uint32_t xl = lower_expr_as(ctx, xn, tt), yl = lower_expr_as(ctx, yn, tt);
            uint32_t bl = bn ? lower_expr_as(ctx, bn, i64t) : emit_i64(ctx, 32, line);
            uint32_t sl = sn ? lower_expr_as(ctx, sn, i32t) : emit_i32(ctx, 0, line);
            MirType *ats[4] = { tt, tt, i64t, i32t }; uint32_t ls[4] = { xl, yl, bl, sl };
            return torch_emit_call(ctx, "wky_dataloader_from_tensors", dlt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "manual_seed")) {
            MirType *ats[1] = { i64t }; uint32_t ls[1] = { lower_expr_as(ctx, find_pos_arg(args, 0), i64t) };
            return torch_emit_call(ctx, "wky_torch_manual_seed", vt, 1, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "is_grad_enabled")) {
            return torch_emit_call(ctx, "wky_torch_is_grad_enabled", i32t, 0, NULL, NULL, NULL, line);
        }
        if (!strcmp(fnm, "device_available")) {
            MirType *ats[1] = { i32t }; uint32_t ls[1] = { eval_device_arg(ctx, find_pos_arg(args, 0), line) };
            return torch_emit_call(ctx, "wky_torch_device_available", i32t, 1, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "allclose")) {
            ASTNode *rn = find_named_arg(args, "rtol"); ASTNode *an = find_named_arg(args, "atol");
            MirType *ats[4] = { tt, tt, f64t, f64t };
            uint32_t ls[4] = {
                lower_expr_as(ctx, find_pos_arg(args, 0), tt),
                lower_expr_as(ctx, find_pos_arg(args, 1), tt),
                rn ? lower_expr_as(ctx, rn, f64t) : emit_f64(ctx, 1e-5, line),
                an ? lower_expr_as(ctx, an, f64t) : emit_f64(ctx, 1e-5, line)
            };
            return torch_emit_call(ctx, "wky_tensor_allclose", i32t, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "cat") || !strcmp(fnm, "stack")) {
            ASTNode *lst = find_pos_arg(args, 0);
            ASTNode *dn = find_named_arg(args, "dim"); if (!dn) dn = find_pos_arg(args, 1);
            if (lst && lst->type == NODE_STRUCT_LITERAL) {
                uint32_t ts[16]; int cnt = 0;
                for (StructInitItem *it = lst->data.struct_lit.items; it && cnt < 16; it = it->next)
                    ts[cnt++] = lower_expr_as(ctx, it->value, tt);
                MirType *arr_ty = mir_type_array(ctx->mod, tt, (uint64_t)(cnt > 0 ? cnt : 1));
                uint32_t arr = new_temp(ctx, arr_ty, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = arr, .is_static_origin = 1 });
                for (int i = 0; i < cnt; ++i) {
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                        .has_dst_path = 1, .dst_path = mir_path_index(ctx->arena, mir_path_local(arr), mir_sym_const(i)),
                        .has_src_path = 1, .src_path = mir_path_local(ts[i]), .has_dst_overwrite = 1
                    });
                }
                char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", fnm);
                MirType *ats[3] = { pt, i64t, i64t };
                uint32_t ls[3] = { arr, emit_i64(ctx, cnt, line), dn ? lower_expr_as(ctx, dn, i64t) : emit_i64(ctx, 0, line) };
                return torch_emit_call(ctx, sym, tt, 3, ats, NULL, ls, line);
            }
        }
    }
    if (!strcmp(full_ns, "torch.nn")) {
        if (!strcmp(fnm, "Linear")) {
            ASTNode *bn = find_named_arg(args, "bias");
            uint32_t inf = lower_expr_as(ctx, find_pos_arg(args, 0), i64t);
            uint32_t outf = lower_expr_as(ctx, find_pos_arg(args, 1), i64t);
            uint32_t bias = bn ? lower_expr_as(ctx, bn, i32t) : emit_i32(ctx, 1, line);
            MirType *ats[3] = { i64t, i64t, i32t }; uint32_t ls[3] = { inf, outf, bias };
            return torch_emit_call(ctx, "wky_nn_linear", mt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Conv2d")) {
            ASTNode *sn = find_named_arg(args, "stride");
            ASTNode *pn = find_named_arg(args, "padding");
            ASTNode *dn = find_named_arg(args, "dilation");
            ASTNode *gn = find_named_arg(args, "groups");
            ASTNode *bn = find_named_arg(args, "bias");
            if (dn || gn) {
                MirType *ats[8] = { i64t, i64t, i64t, i64t, i64t, i64t, i64t, i32t };
                uint32_t ls[8] = {
                    lower_expr_as(ctx, find_pos_arg(args, 0), i64t),
                    lower_expr_as(ctx, find_pos_arg(args, 1), i64t),
                    lower_expr_as(ctx, find_pos_arg(args, 2), i64t),
                    sn ? lower_expr_as(ctx, sn, i64t) : emit_i64(ctx, 1, line),
                    pn ? lower_expr_as(ctx, pn, i64t) : emit_i64(ctx, 0, line),
                    dn ? lower_expr_as(ctx, dn, i64t) : emit_i64(ctx, 1, line),
                    gn ? lower_expr_as(ctx, gn, i64t) : emit_i64(ctx, 1, line),
                    bn ? lower_expr_as(ctx, bn, i32t) : emit_i32(ctx, 1, line)
                };
                return torch_emit_call(ctx, "wky_nn_conv2d_ex", mt, 8, ats, NULL, ls, line);
            }
            MirType *ats[6] = { i64t, i64t, i64t, i64t, i64t, i32t };
            uint32_t ls[6] = {
                lower_expr_as(ctx, find_pos_arg(args, 0), i64t),
                lower_expr_as(ctx, find_pos_arg(args, 1), i64t),
                lower_expr_as(ctx, find_pos_arg(args, 2), i64t),
                sn ? lower_expr_as(ctx, sn, i64t) : emit_i64(ctx, 1, line),
                pn ? lower_expr_as(ctx, pn, i64t) : emit_i64(ctx, 0, line),
                bn ? lower_expr_as(ctx, bn, i32t) : emit_i32(ctx, 1, line)
            };
            return torch_emit_call(ctx, "wky_nn_conv2d", mt, 6, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Embedding")) {
            MirType *ats[2] = { i64t, i64t };
            uint32_t ls[2] = { lower_expr_as(ctx, find_pos_arg(args, 0), i64t), lower_expr_as(ctx, find_pos_arg(args, 1), i64t) };
            return torch_emit_call(ctx, "wky_nn_embedding", mt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "LayerNorm") || !strcmp(fnm, "RMSNorm")) {
            ASTNode *en = find_named_arg(args, "eps");
            MirType *ats[2] = { i64t, f64t };
            uint32_t ls[2] = { lower_expr_as(ctx, find_pos_arg(args, 0), i64t), en ? lower_expr_as(ctx, en, f64t) : emit_f64(ctx, 1e-5, line) };
            return torch_emit_call(ctx, !strcmp(fnm, "LayerNorm") ? "wky_nn_layernorm" : "wky_nn_rmsnorm", mt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Dropout")) {
            ASTNode *pn = find_named_arg(args, "p"); if (!pn) pn = find_pos_arg(args, 0);
            MirType *ats[1] = { f64t }; uint32_t ls[1] = { pn ? lower_expr_as(ctx, pn, f64t) : emit_f64(ctx, 0.5, line) };
            return torch_emit_call(ctx, "wky_nn_dropout", mt, 1, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "ReLU"))     return torch_emit_call(ctx, "wky_nn_relu", mt, 0, NULL, NULL, NULL, line);
        if (!strcmp(fnm, "GELU"))     return torch_emit_call(ctx, "wky_nn_gelu", mt, 0, NULL, NULL, NULL, line);
        if (!strcmp(fnm, "SiLU"))     return torch_emit_call(ctx, "wky_nn_silu", mt, 0, NULL, NULL, NULL, line);
        if (!strcmp(fnm, "Tanh"))     return torch_emit_call(ctx, "wky_nn_tanh", mt, 0, NULL, NULL, NULL, line);
        if (!strcmp(fnm, "Sigmoid"))  return torch_emit_call(ctx, "wky_nn_sigmoid", mt, 0, NULL, NULL, NULL, line);
        if (!strcmp(fnm, "Identity")) return torch_emit_call(ctx, "wky_nn_identity", mt, 0, NULL, NULL, NULL, line);
    }
    if (!strcmp(full_ns, "torch.nn.functional")) {
        if (!strcmp(fnm, "relu") || !strcmp(fnm, "gelu") || !strcmp(fnm, "silu") ||
            !strcmp(fnm, "sigmoid") || !strcmp(fnm, "softplus") || !strcmp(fnm, "tanh")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_f_%s", fnm);
            MirType *ats[1] = { tt }; uint32_t ls[1] = { lower_expr_as(ctx, find_pos_arg(args, 0), tt) };
            return torch_emit_call(ctx, sym, tt, 1, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "leaky_relu")) {
            ASTNode *sn = find_named_arg(args, "negative_slope"); if (!sn) sn = find_pos_arg(args, 1);
            MirType *ats[2] = { tt, f64t };
            uint32_t ls[2] = { lower_expr_as(ctx, find_pos_arg(args, 0), tt), sn ? lower_expr_as(ctx, sn, f64t) : emit_f64(ctx, 0.01, line) };
            return torch_emit_call(ctx, "wky_f_leaky_relu", tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "softmax") || !strcmp(fnm, "log_softmax")) {
            ASTNode *dn = find_named_arg(args, "dim"); if (!dn) dn = find_pos_arg(args, 1);
            char sym[64]; snprintf(sym, sizeof(sym), "wky_f_%s", fnm);
            MirType *ats[2] = { tt, i64t };
            uint32_t ls[2] = { lower_expr_as(ctx, find_pos_arg(args, 0), tt), dn ? lower_expr_as(ctx, dn, i64t) : emit_i64(ctx, -1, line) };
            return torch_emit_call(ctx, sym, tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "cross_entropy") || !strcmp(fnm, "mse_loss") ||
            !strcmp(fnm, "l1_loss") || !strcmp(fnm, "bce_with_logits")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_f_%s", fnm);
            MirType *ats[2] = { tt, tt };
            uint32_t ls[2] = { lower_expr_as(ctx, find_pos_arg(args, 0), tt), lower_expr_as(ctx, find_pos_arg(args, 1), tt) };
            return torch_emit_call(ctx, sym, tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "dropout")) {
            ASTNode *pn = find_named_arg(args, "p"); if (!pn) pn = find_pos_arg(args, 1);
            ASTNode *tn = find_named_arg(args, "training"); if (!tn) tn = find_pos_arg(args, 2);
            MirType *ats[3] = { tt, f64t, i32t };
            uint32_t ls[3] = {
                lower_expr_as(ctx, find_pos_arg(args, 0), tt),
                pn ? lower_expr_as(ctx, pn, f64t) : emit_f64(ctx, 0.5, line),
                tn ? lower_expr_as(ctx, tn, i32t) : emit_i32(ctx, 1, line)
            };
            return torch_emit_call(ctx, "wky_f_dropout", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "linear")) {
            ASTNode *bn = find_pos_arg(args, 2);
            MirType *ats[3] = { tt, tt, tt };
            uint32_t ls[3] = {
                lower_expr_as(ctx, find_pos_arg(args, 0), tt),
                lower_expr_as(ctx, find_pos_arg(args, 1), tt),
                bn ? lower_expr_as(ctx, bn, tt) : emit_null_tensor(ctx, line)
            };
            return torch_emit_call(ctx, "wky_f_linear", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "embedding")) {
            MirType *ats[2] = { tt, tt };
            uint32_t ls[2] = { lower_expr_as(ctx, find_pos_arg(args, 0), tt), lower_expr_as(ctx, find_pos_arg(args, 1), tt) };
            return torch_emit_call(ctx, "wky_f_embedding", tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "scaled_dot_product_attention") || !strcmp(fnm, "sdpa")) {
            ASTNode *cn = find_named_arg(args, "is_causal");
            MirType *ats[4] = { tt, tt, tt, i32t };
            uint32_t ls[4] = {
                lower_expr_as(ctx, find_pos_arg(args, 0), tt),
                lower_expr_as(ctx, find_pos_arg(args, 1), tt),
                lower_expr_as(ctx, find_pos_arg(args, 2), tt),
                cn ? lower_expr_as(ctx, cn, i32t) : emit_i32(ctx, 0, line)
            };
            return torch_emit_call(ctx, "wky_f_sdpa", tt, 4, ats, NULL, ls, line);
        }
    }
    if (!strcmp(full_ns, "torch.optim")) {
        uint32_t mod_l = lower_expr_as(ctx, find_pos_arg(args, 0), mt);
        ASTNode *lrn = find_named_arg(args, "lr"); if (!lrn) lrn = find_pos_arg(args, 1);
        uint32_t lr = lrn ? lower_expr_as(ctx, lrn, f64t) : emit_f64(ctx, 1e-3, line);
        ASTNode *wdn = find_named_arg(args, "weight_decay");
        if (!strcmp(fnm, "SGD")) {
            ASTNode *mn = find_named_arg(args, "momentum");
            MirType *ats[4] = { mt, f64t, f64t, f64t };
            uint32_t ls[4] = { mod_l, lr, mn ? lower_expr_as(ctx, mn, f64t) : emit_f64(ctx, 0.0, line),
                               wdn ? lower_expr_as(ctx, wdn, f64t) : emit_f64(ctx, 0.0, line) };
            return torch_emit_call(ctx, "wky_optim_sgd", ot, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Adam") || !strcmp(fnm, "AdamW")) {
            ASTNode *b1n = find_named_arg(args, "beta1");
            ASTNode *b2n = find_named_arg(args, "beta2");
            ASTNode *en  = find_named_arg(args, "eps");
            int is_w = !strcmp(fnm, "AdamW");
            MirType *ats[6] = { mt, f64t, f64t, f64t, f64t, f64t };
            uint32_t ls[6] = {
                mod_l, lr,
                b1n ? lower_expr_as(ctx, b1n, f64t) : emit_f64(ctx, 0.9, line),
                b2n ? lower_expr_as(ctx, b2n, f64t) : emit_f64(ctx, 0.999, line),
                en  ? lower_expr_as(ctx, en,  f64t) : emit_f64(ctx, 1e-8, line),
                wdn ? lower_expr_as(ctx, wdn, f64t) : emit_f64(ctx, is_w ? 0.01 : 0.0, line)
            };
            return torch_emit_call(ctx, is_w ? "wky_optim_adamw" : "wky_optim_adam", ot, 6, ats, NULL, ls, line);
        }
    }
    *handled = 0;
    return torch_lower_ns_call_full(ctx, full_ns, fnm, args, line, handled);
}

int torch_try_lower_call(BuildCtx *ctx, ASTNode *n, MirType *expected_ty,
                         uint32_t line, uint32_t *out_id) {
    if (!n || n->type != NODE_CALL || !n->data.call.callee) return 0;
    ASTNode *callee = n->data.call.callee;
    ASTNode *args = n->data.call.args;

    /* 1. Qualified torch.* / torch.linalg.* / torch.fft.* / nn.* / nn.init.* / nn.utils.* / F.* / optim.* / optim.lr_scheduler.* / torch.amp.* */
    {
        char full_ns[256];
        const char *mem = NULL;
        if (torch_extract_ns_call(ctx->bm, callee, full_ns, sizeof(full_ns), &mem)) {
            int handled = 0;
            uint32_t res = lower_torch_ns_call(ctx, full_ns, mem, args, line, &handled);
            if (handled) { *out_id = res; return 1; }
        }
    }

    /* 2. Method calls on tensor / nn_module / optim / dataloader */
    if (callee->type == NODE_MEMBER_ACCESS && callee->data.member_access.member) {
        const char *mem = callee->data.member_access.member;
        MirType *ot = deduce_ast_type(ctx, callee->data.member_access.object, line);
        MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
        MirType *mt = mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
        MirType *opt_t = mir_type_torch_handle(ctx->mod, MIR_TY_OPTIM, NULL);
        MirType *i32t = mir_type_prim(ctx->mod, MIR_TY_I32);
        MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
        MirType *f64t = mir_type_prim(ctx->mod, MIR_TY_F64);
        MirType *pt = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
        MirType *vt = mir_type_prim(ctx->mod, MIR_TY_VOID);

        if (ot && ot->kind == MIR_TY_TENSOR) {
            uint32_t self = lower_expr(ctx, callee->data.member_access.object);
            if (!strcmp(mem, "backward") || !strcmp(mem, "zero_grad") || !strcmp(mem, "print")) {
                char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
                MirType *ats[1] = { tt }; uint32_t ls[1] = { self };
                *out_id = torch_emit_call(ctx, sym, vt, 1, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "item")) {
                MirType *ats[1] = { tt }; uint32_t ls[1] = { self };
                *out_id = torch_emit_call(ctx, "wky_tensor_item_f64", f64t, 1, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "item_i64") || !strcmp(mem, "numel") || !strcmp(mem, "ndim")) {
                char sym[64];
                snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
                MirType *ats[1] = { tt }; uint32_t ls[1] = { self };
                *out_id = torch_emit_call(ctx, sym, i64t, 1, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "device") || !strcmp(mem, "dtype") || !strcmp(mem, "requires_grad")) {
                char sym[64];
                snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
                MirType *ats[1] = { tt }; uint32_t ls[1] = { self };
                *out_id = torch_emit_call(ctx, sym, i32t, 1, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "size")) {
                ASTNode *dn = find_pos_arg(args, 0);
                MirType *ats[2] = { tt, i64t }; uint32_t ls[2] = { self, lower_expr_as(ctx, dn, i64t) };
                *out_id = torch_emit_call(ctx, "wky_tensor_shape_dim", i64t, 2, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "grad") || !strcmp(mem, "clone") || !strcmp(mem, "detach") ||
                !strcmp(mem, "contiguous") || !strcmp(mem, "sqrt") || !strcmp(mem, "exp") ||
                !strcmp(mem, "log") || !strcmp(mem, "abs") || !strcmp(mem, "sin") ||
                !strcmp(mem, "cos") || !strcmp(mem, "tanh")) {
                char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
                MirType *ats[1] = { tt }; uint32_t ls[1] = { self };
                *out_id = torch_emit_call(ctx, sym, tt, 1, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "argmax") || !strcmp(mem, "argmin")) {
                ASTNode *dn = find_named_arg(args, "dim"); if (!dn) dn = find_pos_arg(args, 0);
                char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
                MirType *ats[2] = { tt, i64t };
                uint32_t ls[2] = { self, dn ? lower_expr_as(ctx, dn, i64t) : emit_i64(ctx, -1, line) };
                *out_id = torch_emit_call(ctx, sym, tt, 2, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "tril") || !strcmp(mem, "triu")) {
                ASTNode *dn = find_named_arg(args, "diagonal"); if (!dn) dn = find_pos_arg(args, 0);
                char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
                MirType *ats[2] = { tt, i64t };
                uint32_t ls[2] = { self, dn ? lower_expr_as(ctx, dn, i64t) : emit_i64(ctx, 0, line) };
                *out_id = torch_emit_call(ctx, sym, tt, 2, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "std")) {
                ASTNode *dn = find_named_arg(args, "dim"); if (!dn) dn = find_pos_arg(args, 0);
                if (!dn) {
                    MirType *ats[1] = { tt }; uint32_t ls[1] = { self };
                    *out_id = torch_emit_call(ctx, "wky_tensor_std", tt, 1, ats, NULL, ls, line);
                } else {
                    ASTNode *kn = find_named_arg(args, "keepdim");
                    MirType *ats[3] = { tt, i64t, i32t };
                    uint32_t ls[3] = { self, lower_expr_as(ctx, dn, i64t), kn ? lower_expr_as(ctx, kn, i32t) : emit_i32(ctx, 0, line) };
                    *out_id = torch_emit_call(ctx, "wky_tensor_std_dim", tt, 3, ats, NULL, ls, line);
                }
                return 1;
            }
            if (!strcmp(mem, "sum") || !strcmp(mem, "mean") || !strcmp(mem, "max") || !strcmp(mem, "min")) {
                ASTNode *dn = find_named_arg(args, "dim"); if (!dn) dn = find_pos_arg(args, 0);
                if (!dn) {
                    char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
                    MirType *ats[1] = { tt }; uint32_t ls[1] = { self };
                    *out_id = torch_emit_call(ctx, sym, tt, 1, ats, NULL, ls, line);
                } else if (dn->type == NODE_STRUCT_LITERAL && (!strcmp(mem, "sum") || !strcmp(mem, "mean"))) {
                    uint32_t dvals[8]; int cnt = 0;
                    for (StructInitItem *it = dn->data.struct_lit.items; it && cnt < 8; it = it->next)
                        dvals[cnt++] = lower_expr_as(ctx, it->value, i64t);
                    MirType *at = mir_type_array(ctx->mod, i64t, (uint64_t)(cnt > 0 ? cnt : 1));
                    uint32_t arr = new_temp(ctx, at, line);
                    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = arr, .is_static_origin = 1 });
                    for (int i = 0; i < cnt; ++i) {
                        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                            .has_dst_path = 1, .dst_path = mir_path_index(ctx->arena, mir_path_local(arr), mir_sym_const(i)),
                            .has_src_path = 1, .src_path = mir_path_local(dvals[i]), .has_dst_overwrite = 1
                        });
                    }
                    ASTNode *kn = find_named_arg(args, "keepdim");
                    char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s_dims", mem);
                    MirType *ats[4] = { tt, pt, i64t, i32t };
                    uint32_t ls[4] = { self, arr, emit_i64(ctx, cnt, line), kn ? lower_expr_as(ctx, kn, i32t) : emit_i32(ctx, 0, line) };
                    *out_id = torch_emit_call(ctx, sym, tt, 4, ats, NULL, ls, line);
                } else {
                    ASTNode *kn = find_named_arg(args, "keepdim");
                    char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s_dim", mem);
                    MirType *ats[3] = { tt, i64t, i32t };
                    uint32_t ls[3] = { self, lower_expr_as(ctx, dn, i64t), kn ? lower_expr_as(ctx, kn, i32t) : emit_i32(ctx, 0, line) };
                    *out_id = torch_emit_call(ctx, sym, tt, 3, ats, NULL, ls, line);
                }
                return 1;
            }
            if (!strcmp(mem, "reshape") || !strcmp(mem, "view") || !strcmp(mem, "permute")) {
                uint32_t arr = 0, nd = 0; int rk = 0; int64_t sd[8] = {0};
                pack_dims_into_array(ctx, args, 8, &arr, &nd, &rk, sd, line);
                const char *sym = !strcmp(mem, "permute") ? "wky_tensor_permute" : "wky_tensor_reshape";
                MirType *ats[3] = { tt, pt, i64t }; uint32_t ls[3] = { self, arr, nd };
                *out_id = torch_emit_call(ctx, sym, tt, 3, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "transpose")) {
                MirType *ats[3] = { tt, i64t, i64t };
                uint32_t ls[3] = { self, lower_expr_as(ctx, find_pos_arg(args, 0), i64t), lower_expr_as(ctx, find_pos_arg(args, 1), i64t) };
                *out_id = torch_emit_call(ctx, "wky_tensor_transpose", tt, 3, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "squeeze") || !strcmp(mem, "unsqueeze")) {
                ASTNode *dn = find_named_arg(args, "dim"); if (!dn) dn = find_pos_arg(args, 0);
                char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
                MirType *ats[2] = { tt, i64t };
                uint32_t ls[2] = { self, dn ? lower_expr_as(ctx, dn, i64t) : emit_i64(ctx, -1, line) };
                *out_id = torch_emit_call(ctx, sym, tt, 2, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "flatten")) {
                ASTNode *s = find_pos_arg(args, 0), *e = find_pos_arg(args, 1);
                MirType *ats[3] = { tt, i64t, i64t };
                uint32_t ls[3] = { self, s ? lower_expr_as(ctx, s, i64t) : emit_i64(ctx, 0, line), e ? lower_expr_as(ctx, e, i64t) : emit_i64(ctx, -1, line) };
                *out_id = torch_emit_call(ctx, "wky_tensor_flatten", tt, 3, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "to")) {
                ASTNode *dev_n = find_named_arg(args, "device");
                ASTNode *dt_n = find_named_arg(args, "dtype");
                if (!dev_n && !dt_n) dev_n = find_pos_arg(args, 0);
                MirType *ats[3] = { tt, i32t, i32t };
                uint32_t ls[3] = { self, eval_device_arg(ctx, dev_n, line), eval_dtype_arg(ctx, dt_n, line) };
                *out_id = torch_emit_call(ctx, "wky_tensor_to", tt, 3, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "requires_grad_")) {
                ASTNode *bn = find_pos_arg(args, 0);
                MirType *ats[2] = { tt, i32t };
                uint32_t ls[2] = { self, bn ? lower_expr_as(ctx, bn, i32t) : emit_i32(ctx, 1, line) };
                *out_id = torch_emit_call(ctx, "wky_tensor_set_requires_grad", tt, 2, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "clamp")) {
                MirType *ats[3] = { tt, f64t, f64t };
                uint32_t ls[3] = { self, lower_expr_as(ctx, find_pos_arg(args, 0), f64t), lower_expr_as(ctx, find_pos_arg(args, 1), f64t) };
                *out_id = torch_emit_call(ctx, "wky_tensor_clamp", tt, 3, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "pow")) {
                MirType *ats[2] = { tt, f64t };
                uint32_t ls[2] = { self, lower_expr_as(ctx, find_pos_arg(args, 0), f64t) };
                *out_id = torch_emit_call(ctx, "wky_tensor_pow_scalar", tt, 2, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "allclose")) {
                ASTNode *rn = find_named_arg(args, "rtol"), *an = find_named_arg(args, "atol");
                MirType *ats[4] = { tt, tt, f64t, f64t };
                uint32_t ls[4] = { self, lower_expr_as(ctx, find_pos_arg(args, 0), tt),
                                   rn ? lower_expr_as(ctx, rn, f64t) : emit_f64(ctx, 1e-5, line),
                                   an ? lower_expr_as(ctx, an, f64t) : emit_f64(ctx, 1e-5, line) };
                *out_id = torch_emit_call(ctx, "wky_tensor_allclose", i32t, 4, ats, NULL, ls, line);
                return 1;
            }
        }
        if (ot && ot->kind == MIR_TY_NN_MODULE) {
            /* Handle `super.forward(x)` / `super.method(...)` directly against the base model! */
            if (ctx->active_model && callee->data.member_access.object->type == NODE_VAR_REF &&
                !strcmp(callee->data.member_access.object->data.var_ref.name, "super")) {
                uint32_t self_id = lookup_local(ctx, "self");
                if (ctx->active_model->decl->data.model_decl.base_is_builtin && !strcmp(mem, "forward")) {
                    MirType *ats[2] = { mt, tt };
                    uint32_t ls[2] = { self_id, lower_expr_as(ctx, find_pos_arg(args, 0), tt) };
                    *out_id = torch_emit_call(ctx, "wky_module_call_builtin_forward", tt, 2, ats, NULL, ls, line);
                    return 1;
                }
                if (ctx->active_model->base) {
                    const TorchModelEntry *owner = find_method_owner_in_chain(ctx->bm, ctx->active_model->base, mem);
                    if (owner) {
                        char mnm[256];
                        snprintf(mnm, sizeof(mnm), "%s__%s", owner->name, mem);
                        MirFunc *bf = mir_find_func(ctx->mod, mnm);
                        if (bf) {
                            uint32_t pc = bf->param_count;
                            MirType **ats = arena_alloc(ctx->arena, sizeof(*ats) * pc);
                            uint32_t *ls = arena_alloc(ctx->arena, sizeof(*ls) * pc);
                            ats[0] = bf->params[0].type;
                            ls[0] = self_id;
                            uint32_t pi = 1;
                            for (ASTNode *a = args; a && pi < pc; a = a->next, ++pi) {
                                ats[pi] = bf->params[pi].type;
                                ls[pi] = lower_expr_as(ctx, a, ats[pi]);
                            }
                            *out_id = torch_emit_call(ctx, bf->name, bf->ret_type, pc, ats, NULL, ls, line);
                            return 1;
                        }
                    }
                }
            }
            uint32_t self = lower_expr(ctx, callee->data.member_access.object);
            if (!strcmp(mem, "save") || !strcmp(mem, "load") || !strcmp(mem, "load_base")) {
                const char *sym = !strcmp(mem, "save") ? "wky_module_save_safetensors"
                                : (!strcmp(mem, "load") ? "wky_module_load_safetensors"
                                   : "wky_module_load_base_safetensors");
                MirType *ats[2] = { mt, pt };
                uint32_t ls[2] = { self, lower_expr(ctx, find_pos_arg(args, 0)) };
                *out_id = torch_emit_call(ctx, sym, vt, 2, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "train") || !strcmp(mem, "eval") || !strcmp(mem, "zero_grad")) {
                char sym[64]; snprintf(sym, sizeof(sym), "wky_module_%s", mem);
                MirType *ats[1] = { mt }; uint32_t ls[1] = { self };
                *out_id = torch_emit_call(ctx, sym, vt, 1, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "param_count") || !strcmp(mem, "child_count")) {
                char sym[64]; snprintf(sym, sizeof(sym), "wky_module_%s", mem);
                MirType *ats[1] = { mt }; uint32_t ls[1] = { self };
                *out_id = torch_emit_call(ctx, sym, i64t, 1, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "to")) {
                ASTNode *dev_n = find_named_arg(args, "device"), *dt_n = find_named_arg(args, "dtype");
                if (!dev_n && !dt_n) dev_n = find_pos_arg(args, 0);
                MirType *ats[3] = { mt, i32t, i32t };
                uint32_t ls[3] = { self, eval_device_arg(ctx, dev_n, line), eval_dtype_arg(ctx, dt_n, line) };
                *out_id = torch_emit_call(ctx, "wky_module_to", vt, 3, ats, NULL, ls, line);
                return 1;
            }
            if (!strcmp(mem, "forward")) {
                uint32_t input = lower_expr_as(ctx, find_pos_arg(args, 0), tt);
                *out_id = emit_model_forward(ctx, torch_find_model(ctx->bm, ot->name), self, input, line);
                return 1;
            }
        }
        if (ot && ot->kind == MIR_TY_OPTIM) {
            uint32_t self = lower_expr(ctx, callee->data.member_access.object);
            if (!strcmp(mem, "step") || !strcmp(mem, "zero_grad")) {
                char sym[64]; snprintf(sym, sizeof(sym), "wky_optim_%s", mem);
                MirType *ats[1] = { opt_t }; uint32_t ls[1] = { self };
                *out_id = torch_emit_call(ctx, sym, vt, 1, ats, NULL, ls, line);
                return 1;
            }
        }
        if (ot && (ot->kind == MIR_TY_TENSOR || ot->kind == MIR_TY_NN_MODULE ||
                   ot->kind == MIR_TY_OPTIM || ot->kind == MIR_TY_LR_SCHEDULER ||
                   ot->kind == MIR_TY_GRAD_SCALER)) {
            uint32_t self = lower_expr(ctx, callee->data.member_access.object);
            int handled = 0;
            uint32_t res = torch_lower_method_full(ctx, ot, self, mem, args, line, &handled);
            if (handled) { *out_id = res; return 1; }
        }
    }

    /* 3. Calling a builtin nn.Module or Sequential list field directly (`stem(x)` unrolled at compile time!). */
    if (callee->type == NODE_VAR_REF || callee->type == NODE_MEMBER_ACCESS) {
        MirType *ct = deduce_ast_type(ctx, callee, line);
        if (ct && ct->kind == MIR_TY_NN_MODULE && !(ct->name && torch_find_model(ctx->bm, ct->name))) {
            MirType *mt = mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
            MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
            MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
            uint32_t self = lower_expr(ctx, callee);
            uint32_t x = lower_expr_as(ctx, find_pos_arg(args, 0), tt);
            ASTNode *seq_decl = NULL;
            if (callee->type == NODE_VAR_REF && ctx->active_model) {
                seq_decl = find_model_field_in_chain(ctx->bm, ctx->active_model, callee->data.var_ref.name, NULL);
            } else if (callee->type == NODE_MEMBER_ACCESS && callee->data.member_access.object) {
                MirType *ot = deduce_ast_type(ctx, callee->data.member_access.object, line);
                if (ot && ot->kind == MIR_TY_NN_MODULE && ot->name) {
                    TorchModelEntry *tm = torch_find_model(ctx->bm, ot->name);
                    if (tm) seq_decl = find_model_field_in_chain(ctx->bm, tm, callee->data.member_access.member, NULL);
                }
            }
            if (seq_decl && seq_decl->data.var_decl.model_field_kind == 4 &&
                seq_decl->data.var_decl.init && seq_decl->data.var_decl.init->type == NODE_STRUCT_LITERAL) {
                uint32_t cur = x;
                int64_t idx = 0;
                for (StructInitItem *it = seq_decl->data.var_decl.init->data.struct_lit.items; it; it = it->next, ++idx) {
                    MirType *gats[2] = { mt, i64t };
                    uint32_t gls[2] = { self, emit_i64(ctx, idx, line) };
                    uint32_t ch = torch_emit_call(ctx, "wky_module_get_child_at", mt, 2, gats, NULL, gls, line);
                    MirType *fats[2] = { mt, tt };
                    uint32_t fls[2] = { ch, cur };
                    cur = torch_emit_call(ctx, "wky_module_call_forward", tt, 2, fats, NULL, fls, line);
                }
                *out_id = cur;
                return 1;
            }
            MirType *ats[2] = { mt, tt }; uint32_t ls[2] = { self, x };
            *out_id = torch_emit_call(ctx, "wky_module_call_forward", tt, 2, ats, NULL, ls, line);
            return 1;
        }
    }

    /* 3b. Route 1-arg custom `Model__forward(m, x)` calls through `wky_module_call_forward` so hooks run! */
    if (callee->type == NODE_VAR_REF && callee->data.var_ref.name) {
        const char *cn = callee->data.var_ref.name;
        size_t clen = strlen(cn);
        if (clen > 9 && !strcmp(cn + clen - 9, "__forward") && count_pos_args(args) == 2) {
            char mname[128];
            size_t ml = clen - 9;
            if (ml < sizeof(mname)) {
                memcpy(mname, cn, ml);
                mname[ml] = '\0';
                TorchModelEntry *model = torch_find_model(ctx->bm, mname);
                if (model) {
                    MirType *mt = mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
                    MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
                    uint32_t m_l = lower_expr_as(ctx, find_pos_arg(args, 0), mt);
                    uint32_t x_l = lower_expr_as(ctx, find_pos_arg(args, 1), tt);
                    *out_id = emit_model_forward(ctx, model, m_l, x_l, line);
                    return 1;
                }
            }
        }
    }

    /* 4. User model constructor `Net(...)` with default parameter values! */
    if (callee->type == NODE_VAR_REF && callee->data.var_ref.name) {
        const char *cn = callee->data.var_ref.name;
        size_t clen = strlen(cn);
        if (clen > 5 && !strcmp(cn + clen - 5, "__new")) {
            char mname[128];
            size_t ml = clen - 5;
            if (ml < sizeof(mname)) {
                memcpy(mname, cn, ml);
                mname[ml] = '\0';
                TorchModelEntry *tm = torch_find_model(ctx->bm, mname);
                if (tm) {
                    *out_id = emit_model_ctor_call(ctx, tm, args, line);
                    return 1;
                }
            }
        }
    }

    /* 5. `@kernel` function dispatch on tensors (and scalar math helper `sqrt(d)`!). */
    if (callee->type == NODE_VAR_REF && callee->data.var_ref.name) {
        const char *cn = callee->data.var_ref.name;
        if (torch_try_lower_kernel_scalar_call(ctx, cn, args, expected_ty, line, out_id))
            return 1;
        if (!strcmp(cn, "sqrt") && args && !args->next && ctx->mod->uses_torch) {
            MirType *at = deduce_ast_type(ctx, args, line);
            if (!at || at->kind != MIR_TY_TENSOR) {
                MirType *f64t = mir_type_prim(ctx->mod, MIR_TY_F64);
                MirType *ats[1] = { f64t };
                uint32_t ls[1] = { lower_expr_as(ctx, args, f64t) };
                *out_id = torch_emit_call(ctx, "sqrt", f64t, 1, ats, NULL, ls, line);
                return 1;
            }
        }
        TorchKernelEntry *ke = torch_find_kernel(ctx->bm, cn);
        if (ke && args) {
            int any_tensor = 0;
            for (ASTNode *a = args; a; a = a->next) {
                MirType *at = deduce_ast_type(ctx, a, line);
                if (at && at->kind == MIR_TY_TENSOR) { any_tensor = 1; break; }
            }
            if (any_tensor) {
                MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
                MirType *pt = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
                MirFunc *ff = mir_find_func(ctx->mod, ke->fwd_name);
                MirFunc *bf = mir_find_func(ctx->mod, ke->bwd_name);
                uint32_t fwd_p = new_temp(ctx, pt, line);
                uint32_t bwd_p = new_temp(ctx, pt, line);
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_FUNC_ADDR, .line = line, .dst_local = fwd_p, .callee_name = ff->name
                });
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_FUNC_ADDR, .line = line, .dst_local = bwd_p, .callee_name = bf->name
                });
                if (ke->arity == 1) {
                    uint32_t x = lower_expr_as(ctx, find_pos_arg(args, 0), tt);
                    MirType *ats[4] = { tt, pt, pt, pt };
                    uint32_t ls[4] = { x, fwd_p, bwd_p, emit_cstr(ctx, ke->name, line) };
                    *out_id = torch_emit_call(ctx, ke->is_f64 ? "wky_tensor_apply_kernel1_f64"
                                                              : "wky_tensor_apply_kernel1_f32",
                                              tt, 4, ats, NULL, ls, line);
                } else {
                    uint32_t a = lower_expr_as(ctx, find_pos_arg(args, 0), tt);
                    uint32_t b = lower_expr_as(ctx, find_pos_arg(args, 1), tt);
                    MirType *ats[5] = { tt, tt, pt, pt, pt };
                    uint32_t ls[5] = { a, b, fwd_p, bwd_p, emit_cstr(ctx, ke->name, line) };
                    *out_id = torch_emit_call(ctx, "wky_tensor_apply_kernel2_f32", tt, 5, ats, NULL, ls, line);
                }
                return 1;
            }
        }
    }
    return 0;
}
