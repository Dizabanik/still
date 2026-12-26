#include "mir_build_internal.h"
#include <limits.h>

/* Shared small helpers (kept static to this TU to stay pure C11 and avoid symbol churn). */
static uint32_t f_i32(BuildCtx *ctx, int32_t v, uint32_t line) {
    uint32_t t = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I32), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_INT, .line = line, .dst_local = t, .int_imm = v
    });
    return t;
}

static uint32_t f_i64(BuildCtx *ctx, int64_t v, uint32_t line) {
    uint32_t t = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_I64), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_INT, .line = line, .dst_local = t, .int_imm = v
    });
    return t;
}

static uint32_t f_f64(BuildCtx *ctx, double v, uint32_t line) {
    uint32_t t = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_F64), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_FLOAT, .line = line, .dst_local = t, .float_imm = v
    });
    return t;
}

static uint32_t f_null_t(BuildCtx *ctx, uint32_t line) {
    uint32_t t = new_temp(ctx, mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_NULL, .line = line, .dst_local = t, .is_static_origin = 1
    });
    return t;
}

static uint32_t f_cstr(BuildCtx *ctx, const char *s, uint32_t line) {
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

static ASTNode *f_named(ASTNode *args, const char *label) {
    for (ASTNode *a = args; a; a = a->next)
        if (a->has_arg_label && a->arg_label && !strcmp(a->arg_label, label)) return a;
    return NULL;
}

static ASTNode *f_pos(ASTNode *args, int idx) {
    int k = 0;
    for (ASTNode *a = args; a; a = a->next) {
        if (a->has_arg_label) continue;
        if (k == idx) return a;
        k++;
    }
    return NULL;
}

static int f_pos_count(ASTNode *args) {
    int k = 0;
    for (ASTNode *a = args; a; a = a->next) if (!a->has_arg_label) k++;
    return k;
}

static uint32_t f_arg_i64(BuildCtx *ctx, ASTNode *args, const char *name, int pos, int64_t def, uint32_t line) {
    ASTNode *n = name ? f_named(args, name) : NULL;
    if (!n && pos >= 0) n = f_pos(args, pos);
    return n ? lower_expr_as(ctx, n, mir_type_prim(ctx->mod, MIR_TY_I64)) : f_i64(ctx, def, line);
}

static uint32_t f_arg_i32(BuildCtx *ctx, ASTNode *args, const char *name, int pos, int32_t def, uint32_t line) {
    ASTNode *n = name ? f_named(args, name) : NULL;
    if (!n && pos >= 0) n = f_pos(args, pos);
    return n ? lower_expr_as(ctx, n, mir_type_prim(ctx->mod, MIR_TY_I32)) : f_i32(ctx, def, line);
}

static uint32_t f_arg_f64(BuildCtx *ctx, ASTNode *args, const char *name, int pos, double def, uint32_t line) {
    ASTNode *n = name ? f_named(args, name) : NULL;
    if (!n && pos >= 0) n = f_pos(args, pos);
    return n ? lower_expr_as(ctx, n, mir_type_prim(ctx->mod, MIR_TY_F64)) : f_f64(ctx, def, line);
}

static uint32_t f_arg_t_opt(BuildCtx *ctx, ASTNode *args, const char *name, int pos, uint32_t line) {
    ASTNode *n = name ? f_named(args, name) : NULL;
    if (!n && pos >= 0) n = f_pos(args, pos);
    if (!n) return f_null_t(ctx, line);
    return lower_expr_as(ctx, n, mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL));
}

static uint32_t f_arg_str(BuildCtx *ctx, ASTNode *args, const char *name, int pos, const char *def, uint32_t line) {
    ASTNode *n = name ? f_named(args, name) : NULL;
    if (!n && pos >= 0) n = f_pos(args, pos);
    return n ? lower_expr(ctx, n) : f_cstr(ctx, def, line);
}

static int f_pack_i64_list(BuildCtx *ctx, ASTNode *node, uint32_t *arr_out, uint32_t *cnt_out, uint32_t line) {
    MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
    if (!node) {
        *arr_out = f_i64(ctx, 0, line);
        *cnt_out = f_i64(ctx, 0, line);
        return 0;
    }
    if (node->type == NODE_STRUCT_LITERAL) {
        uint32_t vals[16];
        int cnt = 0;
        for (StructInitItem *it = node->data.struct_lit.items; it && cnt < 16; it = it->next)
            vals[cnt++] = lower_expr_as(ctx, it->value, i64t);
        MirType *at = mir_type_array(ctx->mod, i64t, (uint64_t)(cnt > 0 ? cnt : 1));
        uint32_t arr = new_temp(ctx, at, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = arr, .is_static_origin = 1 });
        for (int i = 0; i < cnt; ++i) {
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_index(ctx->arena, mir_path_local(arr), mir_sym_const(i)),
                .has_src_path = 1, .src_path = mir_path_local(vals[i]), .has_dst_overwrite = 1
            });
        }
        *arr_out = arr;
        *cnt_out = f_i64(ctx, cnt, line);
        return cnt;
    }
    uint32_t v = lower_expr_as(ctx, node, i64t);
    MirType *at = mir_type_array(ctx->mod, i64t, 1);
    uint32_t arr = new_temp(ctx, at, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = arr, .is_static_origin = 1 });
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
        .has_dst_path = 1, .dst_path = mir_path_index(ctx->arena, mir_path_local(arr), mir_sym_const(0)),
        .has_src_path = 1, .src_path = mir_path_local(v), .has_dst_overwrite = 1
    });
    *arr_out = arr;
    *cnt_out = f_i64(ctx, 1, line);
    return 1;
}

static int f_pack_dims_args(BuildCtx *ctx, ASTNode *args, uint32_t *arr_out, uint32_t *cnt_out, uint32_t line) {
    int np = f_pos_count(args);
    ASTNode *first = f_pos(args, 0);
    if (np == 1 && first && first->type == NODE_STRUCT_LITERAL)
        return f_pack_i64_list(ctx, first, arr_out, cnt_out, line);
    MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
    int cnt = np < 8 ? np : 8;
    uint32_t vals[8];
    for (int i = 0; i < cnt; ++i) vals[i] = lower_expr_as(ctx, f_pos(args, i), i64t);
    MirType *at = mir_type_array(ctx->mod, i64t, (uint64_t)(cnt > 0 ? cnt : 1));
    uint32_t arr = new_temp(ctx, at, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = arr, .is_static_origin = 1 });
    for (int i = 0; i < cnt; ++i) {
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1, .dst_path = mir_path_index(ctx->arena, mir_path_local(arr), mir_sym_const(i)),
            .has_src_path = 1, .src_path = mir_path_local(vals[i]), .has_dst_overwrite = 1
        });
    }
    *arr_out = arr;
    *cnt_out = f_i64(ctx, cnt, line);
    return cnt;
}

static uint32_t emit_u1(BuildCtx *ctx, const char *sym, uint32_t a, uint32_t line) {
    MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
    MirType *ats[1] = { tt }; uint32_t ls[1] = { a };
    return torch_emit_call(ctx, sym, tt, 1, ats, NULL, ls, line);
}

static uint32_t emit_b2(BuildCtx *ctx, const char *sym, uint32_t a, uint32_t b, uint32_t line) {
    MirType *tt = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
    MirType *ats[2] = { tt, tt }; uint32_t ls[2] = { a, b };
    return torch_emit_call(ctx, sym, tt, 2, ats, NULL, ls, line);
}

static const char *const kUnaryTensorOps[] = {
    "rsqrt", "reciprocal", "floor", "ceil", "round", "trunc", "frac", "sign",
    "log2", "log10", "log1p", "expm1", "exp2", "asin", "acos", "atan",
    "sinh", "cosh", "asinh", "acosh", "atanh", "erf", "erfc", "erfinv",
    "lgamma", "digamma", "isnan", "isinf", "isfinite", "logical_not",
    "bitwise_not", "nonzero", "trace", "real", "imag", "angle", "conj",
    "zero_", "relu_", "count_nonzero", NULL
};

static const char *const kBinaryTensorOps[] = {
    "minimum", "maximum", "atan2", "logical_and", "logical_or", "logical_xor",
    "bitwise_and", "bitwise_or", "bitwise_xor", "bmm", "mm", "mv", "dot",
    "outer", "inner", "kron", "searchsorted", "copy_", "add_", "sub_",
    "mul_", "div_", NULL
};

static int in_list(const char *s, const char *const *list) {
    for (int i = 0; list[i]; ++i) if (!strcmp(s, list[i])) return 1;
    return 0;
}

static int parse_dev_id(const char *s) {
    if (!s) return -1;
    if (!strcmp(s, "cpu")) return 0;
    if (!strcmp(s, "cuda")) return 1;
    if (!strcmp(s, "mps")) return 2;
    return -1;
}

static int parse_dt_id(const char *s) {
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

static uint32_t f_eval_dev(BuildCtx *ctx, ASTNode *n, uint32_t line) {
    if (!n) return f_i32(ctx, -1, line);
    if (n->type == NODE_STRING_LIT) { int id = parse_dev_id(n->data.str_lit.s_val); if (id >= 0) return f_i32(ctx, id, line); }
    if (n->type == NODE_VAR_REF) { int id = parse_dev_id(n->data.var_ref.name); if (id >= 0 && lookup_local(ctx, n->data.var_ref.name) == MIR_NO_LOCAL) return f_i32(ctx, id, line); }
    return lower_expr_as(ctx, n, mir_type_prim(ctx->mod, MIR_TY_I32));
}

static uint32_t f_eval_dt(BuildCtx *ctx, ASTNode *n, uint32_t line) {
    if (!n) return f_i32(ctx, -1, line);
    if (n->type == NODE_STRING_LIT) { int id = parse_dt_id(n->data.str_lit.s_val); if (id >= 0) return f_i32(ctx, id, line); }
    if (n->type == NODE_VAR_REF) { int id = parse_dt_id(n->data.var_ref.name); if (id >= 0 && lookup_local(ctx, n->data.var_ref.name) == MIR_NO_LOCAL) return f_i32(ctx, id, line); }
    return lower_expr_as(ctx, n, mir_type_prim(ctx->mod, MIR_TY_I32));
}

/* Extract arbitrarily nested torch namespace + function name (e.g., `optim.lr_scheduler.CosineAnnealingLR`). */
int torch_extract_ns_call(const BuildMod *bm, ASTNode *callee, char *ns_buf, size_t ns_cap, const char **fn_out) {
    if (!callee || callee->type != NODE_MEMBER_ACCESS || !callee->data.member_access.member) return 0;
    const char *segs[8];
    int n = 0;
    ASTNode *cur = callee->data.member_access.object;
    while (cur && cur->type == NODE_MEMBER_ACCESS && n < 7) {
        if (!cur->data.member_access.member) return 0;
        segs[n++] = cur->data.member_access.member;
        cur = cur->data.member_access.object;
    }
    if (!cur || cur->type != NODE_VAR_REF || !cur->data.var_ref.name) return 0;
    const char *root = torch_resolve_alias(bm, cur->data.var_ref.name);
    if (!root) return 0;
    snprintf(ns_buf, ns_cap, "%s", root);
    for (int i = n - 1; i >= 0; --i) {
        size_t l = strlen(ns_buf);
        snprintf(ns_buf + l, ns_cap - l, ".%s", segs[i]);
    }
    *fn_out = callee->data.member_access.member;
    return 1;
}

uint32_t torch_lower_ns_call_full(BuildCtx *ctx, const char *ns, const char *fnm,
                                  ASTNode *args, uint32_t line, int *handled) {
    *handled = 1;
    MirType *tt   = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
    MirType *mt   = mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
    MirType *ot   = mir_type_torch_handle(ctx->mod, MIR_TY_OPTIM, NULL);
    MirType *sct  = mir_type_torch_handle(ctx->mod, MIR_TY_LR_SCHEDULER, NULL);
    MirType *gst  = mir_type_torch_handle(ctx->mod, MIR_TY_GRAD_SCALER, NULL);
    MirType *i32t = mir_type_prim(ctx->mod, MIR_TY_I32);
    MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
    MirType *f64t = mir_type_prim(ctx->mod, MIR_TY_F64);
    MirType *pt   = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
    MirType *vt   = mir_type_prim(ctx->mod, MIR_TY_VOID);

    /* ---- torch.nn.* ---- */
    if (!strcmp(ns, "torch.nn")) {
        if (!strcmp(fnm, "BatchNorm1d") || !strcmp(fnm, "BatchNorm2d") || !strcmp(fnm, "BatchNorm3d") ||
            !strcmp(fnm, "InstanceNorm1d") || !strcmp(fnm, "InstanceNorm2d") || !strcmp(fnm, "InstanceNorm3d")) {
            char sym[64];
            if (!strncmp(fnm, "Batch", 5)) snprintf(sym, sizeof(sym), "wky_nn_batchnorm%s", fnm + 9);
            else snprintf(sym, sizeof(sym), "wky_nn_instancenorm%s", fnm + 12);
            MirType *ats[5] = { i64t, f64t, f64t, i32t, i32t };
            uint32_t ls[5] = {
                f_arg_i64(ctx, args, "num_features", 0, 1, line),
                f_arg_f64(ctx, args, "eps", -1, 1e-5, line),
                f_arg_f64(ctx, args, "momentum", -1, 0.1, line),
                f_arg_i32(ctx, args, "affine", -1, !strncmp(fnm, "Batch", 5) ? 1 : 0, line),
                f_arg_i32(ctx, args, "track_running_stats", -1, !strncmp(fnm, "Batch", 5) ? 1 : 0, line)
            };
            return torch_emit_call(ctx, sym, mt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "GroupNorm")) {
            MirType *ats[4] = { i64t, i64t, f64t, i32t };
            uint32_t ls[4] = {
                f_arg_i64(ctx, args, "num_groups", 0, 1, line),
                f_arg_i64(ctx, args, "num_channels", 1, 1, line),
                f_arg_f64(ctx, args, "eps", -1, 1e-5, line),
                f_arg_i32(ctx, args, "affine", -1, 1, line)
            };
            return torch_emit_call(ctx, "wky_nn_groupnorm", mt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Conv1d") || !strcmp(fnm, "Conv3d")) {
            const char *sym = !strcmp(fnm, "Conv1d") ? "wky_nn_conv1d" : "wky_nn_conv3d";
            MirType *ats[8] = { i64t, i64t, i64t, i64t, i64t, i64t, i64t, i32t };
            uint32_t ls[8] = {
                f_arg_i64(ctx, args, NULL, 0, 1, line), f_arg_i64(ctx, args, NULL, 1, 1, line),
                f_arg_i64(ctx, args, NULL, 2, 3, line), f_arg_i64(ctx, args, "stride", -1, 1, line),
                f_arg_i64(ctx, args, "padding", -1, 0, line), f_arg_i64(ctx, args, "dilation", -1, 1, line),
                f_arg_i64(ctx, args, "groups", -1, 1, line), f_arg_i32(ctx, args, "bias", -1, 1, line)
            };
            return torch_emit_call(ctx, sym, mt, 8, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "ConvTranspose1d") || !strcmp(fnm, "ConvTranspose2d") || !strcmp(fnm, "ConvTranspose3d")) {
            char sym[64];
            snprintf(sym, sizeof(sym), "wky_nn_conv_transpose%s", fnm + 13);
            MirType *ats[9] = { i64t, i64t, i64t, i64t, i64t, i64t, i64t, i64t, i32t };
            uint32_t ls[9] = {
                f_arg_i64(ctx, args, NULL, 0, 1, line), f_arg_i64(ctx, args, NULL, 1, 1, line),
                f_arg_i64(ctx, args, NULL, 2, 3, line), f_arg_i64(ctx, args, "stride", -1, 1, line),
                f_arg_i64(ctx, args, "padding", -1, 0, line), f_arg_i64(ctx, args, "output_padding", -1, 0, line),
                f_arg_i64(ctx, args, "dilation", -1, 1, line), f_arg_i64(ctx, args, "groups", -1, 1, line),
                f_arg_i32(ctx, args, "bias", -1, 1, line)
            };
            return torch_emit_call(ctx, sym, mt, 9, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "MaxPool1d") || !strcmp(fnm, "MaxPool2d") || !strcmp(fnm, "MaxPool3d")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_nn_max_pool%s", fnm + 7);
            uint32_t k = f_arg_i64(ctx, args, "kernel_size", 0, 2, line);
            ASTNode *sn = f_named(args, "stride"); if (!sn) sn = f_pos(args, 1);
            MirType *ats[4] = { i64t, i64t, i64t, i64t };
            uint32_t ls[4] = { k, sn ? lower_expr_as(ctx, sn, i64t) : k,
                               f_arg_i64(ctx, args, "padding", -1, 0, line),
                               f_arg_i64(ctx, args, "dilation", -1, 1, line) };
            return torch_emit_call(ctx, sym, mt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "AvgPool1d") || !strcmp(fnm, "AvgPool2d") || !strcmp(fnm, "AvgPool3d")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_nn_avg_pool%s", fnm + 7);
            uint32_t k = f_arg_i64(ctx, args, "kernel_size", 0, 2, line);
            ASTNode *sn = f_named(args, "stride"); if (!sn) sn = f_pos(args, 1);
            MirType *ats[3] = { i64t, i64t, i64t };
            uint32_t ls[3] = { k, sn ? lower_expr_as(ctx, sn, i64t) : k, f_arg_i64(ctx, args, "padding", -1, 0, line) };
            return torch_emit_call(ctx, sym, mt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "AdaptiveAvgPool1d") || !strcmp(fnm, "AdaptiveMaxPool1d")) {
            const char *sym = !strcmp(fnm, "AdaptiveAvgPool1d") ? "wky_nn_adaptive_avg_pool1d" : "wky_nn_adaptive_max_pool1d";
            MirType *ats[1] = { i64t }; uint32_t ls[1] = { f_arg_i64(ctx, args, "output_size", 0, 1, line) };
            return torch_emit_call(ctx, sym, mt, 1, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "AdaptiveAvgPool2d") || !strcmp(fnm, "AdaptiveMaxPool2d")) {
            const char *sym = !strcmp(fnm, "AdaptiveAvgPool2d") ? "wky_nn_adaptive_avg_pool2d" : "wky_nn_adaptive_max_pool2d";
            ASTNode *a0 = f_pos(args, 0);
            uint32_t h, w;
            if (a0 && a0->type == NODE_STRUCT_LITERAL && a0->data.struct_lit.items) {
                h = lower_expr_as(ctx, a0->data.struct_lit.items->value, i64t);
                w = a0->data.struct_lit.items->next ? lower_expr_as(ctx, a0->data.struct_lit.items->next->value, i64t) : h;
            } else {
                h = f_arg_i64(ctx, args, NULL, 0, 1, line);
                w = f_pos(args, 1) ? f_arg_i64(ctx, args, NULL, 1, 1, line) : h;
            }
            MirType *ats[2] = { i64t, i64t }; uint32_t ls[2] = { h, w };
            return torch_emit_call(ctx, sym, mt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "AdaptiveAvgPool3d") || !strcmp(fnm, "AdaptiveMaxPool3d")) {
            const char *sym = !strcmp(fnm, "AdaptiveAvgPool3d") ? "wky_nn_adaptive_avg_pool3d" : "wky_nn_adaptive_max_pool3d";
            ASTNode *a0 = f_pos(args, 0);
            uint32_t d, h, w;
            if (a0 && a0->type == NODE_STRUCT_LITERAL && a0->data.struct_lit.items) {
                StructInitItem *it = a0->data.struct_lit.items;
                d = lower_expr_as(ctx, it->value, i64t);
                h = it->next ? lower_expr_as(ctx, it->next->value, i64t) : d;
                w = (it->next && it->next->next) ? lower_expr_as(ctx, it->next->next->value, i64t) : h;
            } else {
                d = f_arg_i64(ctx, args, NULL, 0, 1, line);
                h = f_pos(args, 1) ? f_arg_i64(ctx, args, NULL, 1, 1, line) : d;
                w = f_pos(args, 2) ? f_arg_i64(ctx, args, NULL, 2, 1, line) : h;
            }
            MirType *ats[3] = { i64t, i64t, i64t }; uint32_t ls[3] = { d, h, w };
            return torch_emit_call(ctx, sym, mt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Flatten")) {
            MirType *ats[2] = { i64t, i64t };
            uint32_t ls[2] = { f_arg_i64(ctx, args, "start_dim", 0, 1, line), f_arg_i64(ctx, args, "end_dim", 1, -1, line) };
            return torch_emit_call(ctx, "wky_nn_flatten", mt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Unflatten")) {
            uint32_t arr = 0, cnt = 0;
            f_pack_i64_list(ctx, f_pos(args, 1), &arr, &cnt, line);
            MirType *ats[3] = { i64t, pt, i64t };
            uint32_t ls[3] = { f_arg_i64(ctx, args, NULL, 0, 1, line), arr, cnt };
            return torch_emit_call(ctx, "wky_nn_unflatten", mt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "PixelShuffle") || !strcmp(fnm, "PixelUnshuffle")) {
            const char *sym = !strcmp(fnm, "PixelShuffle") ? "wky_nn_pixel_shuffle" : "wky_nn_pixel_unshuffle";
            MirType *ats[1] = { i64t }; uint32_t ls[1] = { f_arg_i64(ctx, args, NULL, 0, 2, line) };
            return torch_emit_call(ctx, sym, mt, 1, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Upsample")) {
            MirType *ats[3] = { f64t, pt, i32t };
            uint32_t ls[3] = { f_arg_f64(ctx, args, "scale_factor", 0, 2.0, line),
                               f_arg_str(ctx, args, "mode", -1, "nearest", line),
                               f_arg_i32(ctx, args, "align_corners", -1, 0, line) };
            return torch_emit_call(ctx, "wky_nn_upsample", mt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "ZeroPad2d")) {
            MirType *ats[4] = { i64t, i64t, i64t, i64t };
            uint32_t p0 = f_arg_i64(ctx, args, NULL, 0, 0, line);
            uint32_t ls[4] = { p0, f_pos(args, 1) ? f_arg_i64(ctx, args, NULL, 1, 0, line) : p0,
                               f_pos(args, 2) ? f_arg_i64(ctx, args, NULL, 2, 0, line) : p0,
                               f_pos(args, 3) ? f_arg_i64(ctx, args, NULL, 3, 0, line) : p0 };
            return torch_emit_call(ctx, "wky_nn_zero_pad2d", mt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "ConstantPad1d") || !strcmp(fnm, "ConstantPad2d") || !strcmp(fnm, "ConstantPad3d")) {
            uint32_t arr = 0, cnt = 0; f_pack_i64_list(ctx, f_pos(args, 0), &arr, &cnt, line);
            MirType *ats[3] = { pt, i64t, f64t };
            uint32_t ls[3] = { arr, cnt, f_arg_f64(ctx, args, "value", 1, 0.0, line) };
            return torch_emit_call(ctx, "wky_nn_constant_pad", mt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "ReflectionPad1d") || !strcmp(fnm, "ReflectionPad2d") ||
            !strcmp(fnm, "ReplicationPad1d") || !strcmp(fnm, "ReplicationPad2d") || !strcmp(fnm, "ReplicationPad3d")) {
            uint32_t arr = 0, cnt = 0; f_pack_i64_list(ctx, f_pos(args, 0), &arr, &cnt, line);
            const char *sym = !strncmp(fnm, "Reflection", 10) ? "wky_nn_reflection_pad" : "wky_nn_replication_pad";
            MirType *ats[2] = { pt, i64t }; uint32_t ls[2] = { arr, cnt };
            return torch_emit_call(ctx, sym, mt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Dropout1d") || !strcmp(fnm, "Dropout2d") || !strcmp(fnm, "Dropout3d") || !strcmp(fnm, "AlphaDropout")) {
            const char *sym = !strcmp(fnm, "Dropout1d") ? "wky_nn_dropout1d"
                            : !strcmp(fnm, "Dropout2d") ? "wky_nn_dropout2d"
                            : !strcmp(fnm, "Dropout3d") ? "wky_nn_dropout3d" : "wky_nn_alpha_dropout";
            MirType *ats[1] = { f64t }; uint32_t ls[1] = { f_arg_f64(ctx, args, "p", 0, 0.5, line) };
            return torch_emit_call(ctx, sym, mt, 1, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Unfold")) {
            MirType *ats[4] = { i64t, i64t, i64t, i64t };
            uint32_t ls[4] = { f_arg_i64(ctx, args, "kernel_size", 0, 2, line),
                               f_arg_i64(ctx, args, "dilation", -1, 1, line),
                               f_arg_i64(ctx, args, "padding", -1, 0, line),
                               f_arg_i64(ctx, args, "stride", -1, 1, line) };
            return torch_emit_call(ctx, "wky_nn_unfold", mt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Fold")) {
            MirType *ats[6] = { i64t, i64t, i64t, i64t, i64t, i64t };
            uint32_t ls[6] = { f_arg_i64(ctx, args, NULL, 0, 4, line), f_arg_i64(ctx, args, NULL, 1, 4, line),
                               f_arg_i64(ctx, args, "kernel_size", 2, 2, line),
                               f_arg_i64(ctx, args, "dilation", -1, 1, line),
                               f_arg_i64(ctx, args, "padding", -1, 0, line),
                               f_arg_i64(ctx, args, "stride", -1, 1, line) };
            return torch_emit_call(ctx, "wky_nn_fold", mt, 6, ats, NULL, ls, line);
        }
        /* Activations */
        if (!strcmp(fnm, "SELU") || !strcmp(fnm, "Mish") || !strcmp(fnm, "Hardswish") ||
            !strcmp(fnm, "Hardsigmoid") || !strcmp(fnm, "Softsign") || !strcmp(fnm, "LogSigmoid") ||
            !strcmp(fnm, "ReLU6")) {
            const char *sym = !strcmp(fnm, "SELU") ? "wky_nn_selu"
                            : !strcmp(fnm, "Mish") ? "wky_nn_mish"
                            : !strcmp(fnm, "Hardswish") ? "wky_nn_hardswish"
                            : !strcmp(fnm, "Hardsigmoid") ? "wky_nn_hardsigmoid"
                            : !strcmp(fnm, "Softsign") ? "wky_nn_softsign"
                            : !strcmp(fnm, "LogSigmoid") ? "wky_nn_log_sigmoid" : "wky_nn_relu6";
            return torch_emit_call(ctx, sym, mt, 0, NULL, NULL, NULL, line);
        }
        if (!strcmp(fnm, "ELU") || !strcmp(fnm, "CELU")) {
            MirType *ats[1] = { f64t }; uint32_t ls[1] = { f_arg_f64(ctx, args, "alpha", 0, 1.0, line) };
            return torch_emit_call(ctx, !strcmp(fnm, "ELU") ? "wky_nn_elu" : "wky_nn_celu", mt, 1, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "LeakyReLU")) {
            MirType *ats[1] = { f64t }; uint32_t ls[1] = { f_arg_f64(ctx, args, "negative_slope", 0, 0.01, line) };
            return torch_emit_call(ctx, "wky_nn_leaky_relu", mt, 1, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Hardtanh")) {
            MirType *ats[2] = { f64t, f64t };
            uint32_t ls[2] = { f_arg_f64(ctx, args, "min_val", 0, -1.0, line), f_arg_f64(ctx, args, "max_val", 1, 1.0, line) };
            return torch_emit_call(ctx, "wky_nn_hardtanh", mt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "PReLU")) {
            MirType *ats[2] = { i64t, f64t };
            uint32_t ls[2] = { f_arg_i64(ctx, args, "num_parameters", 0, 1, line), f_arg_f64(ctx, args, "init", 1, 0.25, line) };
            return torch_emit_call(ctx, "wky_nn_prelu", mt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Softplus")) {
            MirType *ats[2] = { f64t, f64t };
            uint32_t ls[2] = { f_arg_f64(ctx, args, "beta", 0, 1.0, line), f_arg_f64(ctx, args, "threshold", 1, 20.0, line) };
            return torch_emit_call(ctx, "wky_nn_softplus", mt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Softmax") || !strcmp(fnm, "LogSoftmax") || !strcmp(fnm, "GLU")) {
            const char *sym = !strcmp(fnm, "Softmax") ? "wky_nn_softmax"
                            : !strcmp(fnm, "LogSoftmax") ? "wky_nn_log_softmax" : "wky_nn_glu";
            MirType *ats[1] = { i64t }; uint32_t ls[1] = { f_arg_i64(ctx, args, "dim", 0, -1, line) };
            return torch_emit_call(ctx, sym, mt, 1, ats, NULL, ls, line);
        }
        /* Sequence / Attention / Transformer */
        if (!strcmp(fnm, "RNN") || !strcmp(fnm, "LSTM") || !strcmp(fnm, "GRU")) {
            const char *sym = !strcmp(fnm, "RNN") ? "wky_nn_rnn" : (!strcmp(fnm, "LSTM") ? "wky_nn_lstm" : "wky_nn_gru");
            MirType *ats[7] = { i64t, i64t, i64t, i32t, i32t, f64t, i32t };
            uint32_t ls[7] = {
                f_arg_i64(ctx, args, "input_size", 0, 1, line), f_arg_i64(ctx, args, "hidden_size", 1, 1, line),
                f_arg_i64(ctx, args, "num_layers", 2, 1, line), f_arg_i32(ctx, args, "bias", -1, 1, line),
                f_arg_i32(ctx, args, "batch_first", -1, 0, line), f_arg_f64(ctx, args, "dropout", -1, 0.0, line),
                f_arg_i32(ctx, args, "bidirectional", -1, 0, line)
            };
            return torch_emit_call(ctx, sym, mt, 7, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "RNNCell") || !strcmp(fnm, "LSTMCell") || !strcmp(fnm, "GRUCell")) {
            const char *sym = !strcmp(fnm, "RNNCell") ? "wky_nn_rnn_cell"
                            : (!strcmp(fnm, "LSTMCell") ? "wky_nn_lstm_cell" : "wky_nn_gru_cell");
            MirType *ats[3] = { i64t, i64t, i32t };
            uint32_t ls[3] = { f_arg_i64(ctx, args, NULL, 0, 1, line), f_arg_i64(ctx, args, NULL, 1, 1, line),
                               f_arg_i32(ctx, args, "bias", -1, 1, line) };
            return torch_emit_call(ctx, sym, mt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "MultiheadAttention")) {
            MirType *ats[4] = { i64t, i64t, f64t, i32t };
            uint32_t ls[4] = { f_arg_i64(ctx, args, "embed_dim", 0, 8, line),
                               f_arg_i64(ctx, args, "num_heads", 1, 1, line),
                               f_arg_f64(ctx, args, "dropout", -1, 0.0, line),
                               f_arg_i32(ctx, args, "bias", -1, 1, line) };
            return torch_emit_call(ctx, "wky_nn_multihead_attention", mt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "TransformerEncoderLayer") || !strcmp(fnm, "TransformerDecoderLayer")) {
            const char *sym = !strcmp(fnm, "TransformerEncoderLayer")
                            ? "wky_nn_transformer_encoder_layer" : "wky_nn_transformer_decoder_layer";
            MirType *ats[4] = { i64t, i64t, i64t, f64t };
            uint32_t ls[4] = { f_arg_i64(ctx, args, "d_model", 0, 8, line), f_arg_i64(ctx, args, "nhead", 1, 2, line),
                               f_arg_i64(ctx, args, "dim_feedforward", -1, 2048, line),
                               f_arg_f64(ctx, args, "dropout", -1, 0.1, line) };
            return torch_emit_call(ctx, sym, mt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "TransformerEncoder") || !strcmp(fnm, "TransformerDecoder")) {
            const char *sym = !strcmp(fnm, "TransformerEncoder")
                            ? "wky_nn_transformer_encoder" : "wky_nn_transformer_decoder";
            MirType *ats[5] = { i64t, i64t, i64t, f64t, i64t };
            uint32_t ls[5] = { f_arg_i64(ctx, args, "d_model", 0, 8, line), f_arg_i64(ctx, args, "nhead", 1, 2, line),
                               f_arg_i64(ctx, args, "dim_feedforward", -1, 2048, line),
                               f_arg_f64(ctx, args, "dropout", -1, 0.1, line),
                               f_arg_i64(ctx, args, "num_layers", 2, 1, line) };
            return torch_emit_call(ctx, sym, mt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Transformer")) {
            MirType *ats[6] = { i64t, i64t, i64t, i64t, i64t, f64t };
            uint32_t ls[6] = { f_arg_i64(ctx, args, "d_model", 0, 8, line), f_arg_i64(ctx, args, "nhead", 1, 2, line),
                               f_arg_i64(ctx, args, "num_encoder_layers", -1, 2, line),
                               f_arg_i64(ctx, args, "num_decoder_layers", -1, 2, line),
                               f_arg_i64(ctx, args, "dim_feedforward", -1, 64, line),
                               f_arg_f64(ctx, args, "dropout", -1, 0.1, line) };
            return torch_emit_call(ctx, "wky_nn_transformer", mt, 6, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Bilinear")) {
            MirType *ats[4] = { i64t, i64t, i64t, i32t };
            uint32_t ls[4] = { f_arg_i64(ctx, args, NULL, 0, 1, line), f_arg_i64(ctx, args, NULL, 1, 1, line),
                               f_arg_i64(ctx, args, NULL, 2, 1, line), f_arg_i32(ctx, args, "bias", -1, 1, line) };
            return torch_emit_call(ctx, "wky_nn_bilinear", mt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "EmbeddingBag")) {
            MirType *ats[3] = { i64t, i64t, pt };
            uint32_t ls[3] = { f_arg_i64(ctx, args, NULL, 0, 1, line), f_arg_i64(ctx, args, NULL, 1, 1, line),
                               f_arg_str(ctx, args, "mode", -1, "mean", line) };
            return torch_emit_call(ctx, "wky_nn_embedding_bag", mt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Sequential")) {
            uint32_t ms[16]; int cnt = 0;
            for (ASTNode *a = args; a && cnt < 16; a = a->next) ms[cnt++] = lower_expr_as(ctx, a, mt);
            MirType *at = mir_type_array(ctx->mod, mt, (uint64_t)(cnt > 0 ? cnt : 1));
            uint32_t arr = new_temp(ctx, at, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = arr, .is_static_origin = 1 });
            for (int i = 0; i < cnt; ++i) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = mir_path_index(ctx->arena, mir_path_local(arr), mir_sym_const(i)),
                    .has_src_path = 1, .src_path = mir_path_local(ms[i]), .has_dst_overwrite = 1
                });
            }
            MirType *ats[2] = { pt, i64t }; uint32_t ls[2] = { arr, f_i64(ctx, cnt, line) };
            return torch_emit_call(ctx, "wky_nn_sequential", mt, 2, ats, NULL, ls, line);
        }
    }

    /* ---- torch.nn.functional.* ---- */
    if (!strcmp(ns, "torch.nn.functional")) {
        if (!strcmp(fnm, "batch_norm")) {
            MirType *ats[8] = { tt, tt, tt, tt, tt, i32t, f64t, f64t };
            uint32_t ls[8] = {
                lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_t_opt(ctx, args, "running_mean", 1, line),
                f_arg_t_opt(ctx, args, "running_var", 2, line), f_arg_t_opt(ctx, args, "weight", 3, line),
                f_arg_t_opt(ctx, args, "bias", 4, line), f_arg_i32(ctx, args, "training", -1, 0, line),
                f_arg_f64(ctx, args, "momentum", -1, 0.1, line), f_arg_f64(ctx, args, "eps", -1, 1e-5, line)
            };
            return torch_emit_call(ctx, "wky_f_batch_norm", tt, 8, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "instance_norm")) {
            MirType *ats[8] = { tt, tt, tt, tt, tt, i32t, f64t, f64t };
            uint32_t ls[8] = {
                lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_t_opt(ctx, args, "running_mean", 1, line),
                f_arg_t_opt(ctx, args, "running_var", 2, line), f_arg_t_opt(ctx, args, "weight", 3, line),
                f_arg_t_opt(ctx, args, "bias", 4, line), f_arg_i32(ctx, args, "use_input_stats", -1, 1, line),
                f_arg_f64(ctx, args, "momentum", -1, 0.1, line), f_arg_f64(ctx, args, "eps", -1, 1e-5, line)
            };
            return torch_emit_call(ctx, "wky_f_instance_norm", tt, 8, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "group_norm")) {
            MirType *ats[5] = { tt, i64t, tt, tt, f64t };
            uint32_t ls[5] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i64(ctx, args, NULL, 1, 1, line),
                               f_arg_t_opt(ctx, args, "weight", 2, line), f_arg_t_opt(ctx, args, "bias", 3, line),
                               f_arg_f64(ctx, args, "eps", -1, 1e-5, line) };
            return torch_emit_call(ctx, "wky_f_group_norm", tt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "layer_norm")) {
            uint32_t arr = 0, cnt = 0; f_pack_i64_list(ctx, f_pos(args, 1), &arr, &cnt, line);
            MirType *ats[6] = { tt, pt, i64t, tt, tt, f64t };
            uint32_t ls[6] = { lower_expr_as(ctx, f_pos(args, 0), tt), arr, cnt,
                               f_arg_t_opt(ctx, args, "weight", 2, line), f_arg_t_opt(ctx, args, "bias", 3, line),
                               f_arg_f64(ctx, args, "eps", -1, 1e-5, line) };
            return torch_emit_call(ctx, "wky_f_layer_norm", tt, 6, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "rms_norm")) {
            uint32_t arr = 0, cnt = 0; f_pack_i64_list(ctx, f_pos(args, 1), &arr, &cnt, line);
            MirType *ats[5] = { tt, pt, i64t, tt, f64t };
            uint32_t ls[5] = { lower_expr_as(ctx, f_pos(args, 0), tt), arr, cnt,
                               f_arg_t_opt(ctx, args, "weight", 2, line), f_arg_f64(ctx, args, "eps", -1, 1e-6, line) };
            return torch_emit_call(ctx, "wky_f_rms_norm", tt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "normalize")) {
            MirType *ats[4] = { tt, f64t, i64t, f64t };
            uint32_t ls[4] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_f64(ctx, args, "p", -1, 2.0, line),
                               f_arg_i64(ctx, args, "dim", -1, 1, line), f_arg_f64(ctx, args, "eps", -1, 1e-12, line) };
            return torch_emit_call(ctx, "wky_f_normalize", tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "conv1d") || !strcmp(fnm, "conv2d") || !strcmp(fnm, "conv3d")) {
            const char *sym = !strcmp(fnm, "conv1d") ? "wky_f_conv1d" : (!strcmp(fnm, "conv2d") ? "wky_f_conv2d_ex" : "wky_f_conv3d");
            MirType *ats[7] = { tt, tt, tt, i64t, i64t, i64t, i64t };
            uint32_t ls[7] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt),
                               f_arg_t_opt(ctx, args, "bias", 2, line), f_arg_i64(ctx, args, "stride", -1, 1, line),
                               f_arg_i64(ctx, args, "padding", -1, 0, line), f_arg_i64(ctx, args, "dilation", -1, 1, line),
                               f_arg_i64(ctx, args, "groups", -1, 1, line) };
            return torch_emit_call(ctx, sym, tt, 7, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "conv_transpose1d") || !strcmp(fnm, "conv_transpose2d") || !strcmp(fnm, "conv_transpose3d")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_f_%s", fnm);
            MirType *ats[8] = { tt, tt, tt, i64t, i64t, i64t, i64t, i64t };
            uint32_t ls[8] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt),
                               f_arg_t_opt(ctx, args, "bias", 2, line), f_arg_i64(ctx, args, "stride", -1, 1, line),
                               f_arg_i64(ctx, args, "padding", -1, 0, line), f_arg_i64(ctx, args, "output_padding", -1, 0, line),
                               f_arg_i64(ctx, args, "dilation", -1, 1, line), f_arg_i64(ctx, args, "groups", -1, 1, line) };
            return torch_emit_call(ctx, sym, tt, 8, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "max_pool1d") || !strcmp(fnm, "max_pool2d") || !strcmp(fnm, "max_pool3d")) {
            uint32_t k = f_arg_i64(ctx, args, "kernel_size", 1, 2, line);
            ASTNode *sn = f_named(args, "stride"); if (!sn) sn = f_pos(args, 2);
            if (!strcmp(fnm, "max_pool2d")) {
                MirType *ats[4] = { tt, i64t, i64t, i64t };
                uint32_t ls[4] = { lower_expr_as(ctx, f_pos(args, 0), tt), k, sn ? lower_expr_as(ctx, sn, i64t) : k,
                                   f_arg_i64(ctx, args, "padding", -1, 0, line) };
                return torch_emit_call(ctx, "wky_f_max_pool2d", tt, 4, ats, NULL, ls, line);
            }
            const char *sym = !strcmp(fnm, "max_pool1d") ? "wky_f_max_pool1d" : "wky_f_max_pool3d";
            MirType *ats[5] = { tt, i64t, i64t, i64t, i64t };
            uint32_t ls[5] = { lower_expr_as(ctx, f_pos(args, 0), tt), k, sn ? lower_expr_as(ctx, sn, i64t) : k,
                               f_arg_i64(ctx, args, "padding", -1, 0, line), f_arg_i64(ctx, args, "dilation", -1, 1, line) };
            return torch_emit_call(ctx, sym, tt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "avg_pool1d") || !strcmp(fnm, "avg_pool2d") || !strcmp(fnm, "avg_pool3d")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_f_%s", fnm);
            uint32_t k = f_arg_i64(ctx, args, "kernel_size", 1, 2, line);
            ASTNode *sn = f_named(args, "stride"); if (!sn) sn = f_pos(args, 2);
            MirType *ats[4] = { tt, i64t, i64t, i64t };
            uint32_t ls[4] = { lower_expr_as(ctx, f_pos(args, 0), tt), k, sn ? lower_expr_as(ctx, sn, i64t) : k,
                               f_arg_i64(ctx, args, "padding", -1, 0, line) };
            return torch_emit_call(ctx, sym, tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "adaptive_avg_pool1d") || !strcmp(fnm, "adaptive_max_pool1d")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_f_%s", fnm);
            MirType *ats[2] = { tt, i64t }; uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i64(ctx, args, NULL, 1, 1, line) };
            return torch_emit_call(ctx, sym, tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "adaptive_avg_pool2d") || !strcmp(fnm, "adaptive_max_pool2d")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_f_%s", fnm);
            ASTNode *a1 = f_pos(args, 1);
            uint32_t h, w;
            if (a1 && a1->type == NODE_STRUCT_LITERAL && a1->data.struct_lit.items) {
                h = lower_expr_as(ctx, a1->data.struct_lit.items->value, i64t);
                w = a1->data.struct_lit.items->next ? lower_expr_as(ctx, a1->data.struct_lit.items->next->value, i64t) : h;
            } else {
                h = f_arg_i64(ctx, args, NULL, 1, 1, line);
                w = f_pos(args, 2) ? f_arg_i64(ctx, args, NULL, 2, 1, line) : h;
            }
            MirType *ats[3] = { tt, i64t, i64t }; uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), tt), h, w };
            return torch_emit_call(ctx, sym, tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "adaptive_avg_pool3d") || !strcmp(fnm, "adaptive_max_pool3d")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_f_%s", fnm);
            ASTNode *a1 = f_pos(args, 1);
            uint32_t d, h, w;
            if (a1 && a1->type == NODE_STRUCT_LITERAL && a1->data.struct_lit.items) {
                StructInitItem *it = a1->data.struct_lit.items;
                d = lower_expr_as(ctx, it->value, i64t);
                h = it->next ? lower_expr_as(ctx, it->next->value, i64t) : d;
                w = (it->next && it->next->next) ? lower_expr_as(ctx, it->next->next->value, i64t) : h;
            } else {
                d = f_arg_i64(ctx, args, NULL, 1, 1, line);
                h = f_pos(args, 2) ? f_arg_i64(ctx, args, NULL, 2, 1, line) : d;
                w = f_pos(args, 3) ? f_arg_i64(ctx, args, NULL, 3, 1, line) : h;
            }
            MirType *ats[4] = { tt, i64t, i64t, i64t }; uint32_t ls[4] = { lower_expr_as(ctx, f_pos(args, 0), tt), d, h, w };
            return torch_emit_call(ctx, sym, tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "unfold")) {
            MirType *ats[5] = { tt, i64t, i64t, i64t, i64t };
            uint32_t ls[5] = { lower_expr_as(ctx, f_pos(args, 0), tt),
                               f_arg_i64(ctx, args, "kernel_size", 1, 2, line),
                               f_arg_i64(ctx, args, "dilation", -1, 1, line),
                               f_arg_i64(ctx, args, "padding", -1, 0, line),
                               f_arg_i64(ctx, args, "stride", -1, 1, line) };
            return torch_emit_call(ctx, "wky_f_unfold", tt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "fold")) {
            MirType *ats[7] = { tt, i64t, i64t, i64t, i64t, i64t, i64t };
            uint32_t ls[7] = { lower_expr_as(ctx, f_pos(args, 0), tt),
                               f_arg_i64(ctx, args, NULL, 1, 4, line), f_arg_i64(ctx, args, NULL, 2, 4, line),
                               f_arg_i64(ctx, args, "kernel_size", 3, 2, line),
                               f_arg_i64(ctx, args, "dilation", -1, 1, line),
                               f_arg_i64(ctx, args, "padding", -1, 0, line),
                               f_arg_i64(ctx, args, "stride", -1, 1, line) };
            return torch_emit_call(ctx, "wky_f_fold", tt, 7, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "dropout1d") || !strcmp(fnm, "dropout2d") ||
            !strcmp(fnm, "dropout3d") || !strcmp(fnm, "alpha_dropout")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_f_%s", fnm);
            MirType *ats[3] = { tt, f64t, i32t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), tt),
                               f_arg_f64(ctx, args, "p", 1, 0.5, line),
                               f_arg_i32(ctx, args, "training", 2, 1, line) };
            return torch_emit_call(ctx, sym, tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "pad")) {
            uint32_t arr = 0, cnt = 0; f_pack_i64_list(ctx, f_pos(args, 1), &arr, &cnt, line);
            MirType *ats[5] = { tt, pt, i64t, pt, f64t };
            uint32_t ls[5] = { lower_expr_as(ctx, f_pos(args, 0), tt), arr, cnt,
                               f_arg_str(ctx, args, "mode", -1, "constant", line), f_arg_f64(ctx, args, "value", -1, 0.0, line) };
            return torch_emit_call(ctx, "wky_f_pad", tt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "interpolate")) {
            ASTNode *sz = f_named(args, "size");
            uint32_t arr = 0, cnt = 0;
            if (sz) f_pack_i64_list(ctx, sz, &arr, &cnt, line);
            else { arr = f_i64(ctx, 0, line); cnt = f_i64(ctx, 0, line); }
            MirType *ats[6] = { tt, pt, i64t, f64t, pt, i32t };
            uint32_t ls[6] = { lower_expr_as(ctx, f_pos(args, 0), tt), arr, cnt,
                               f_arg_f64(ctx, args, "scale_factor", -1, 1.0, line),
                               f_arg_str(ctx, args, "mode", -1, "nearest", line),
                               f_arg_i32(ctx, args, "align_corners", -1, 0, line) };
            return torch_emit_call(ctx, "wky_f_interpolate", tt, 6, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "pixel_shuffle") || !strcmp(fnm, "pixel_unshuffle")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_f_%s", fnm);
            MirType *ats[2] = { tt, i64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i64(ctx, args, NULL, 1, 2, line) };
            return torch_emit_call(ctx, sym, tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "selu") || !strcmp(fnm, "mish") || !strcmp(fnm, "hardswish") ||
            !strcmp(fnm, "hardsigmoid") || !strcmp(fnm, "softsign") || !strcmp(fnm, "log_sigmoid") ||
            !strcmp(fnm, "relu6") || !strcmp(fnm, "tanhshrink")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_f_%s", fnm);
            return emit_u1(ctx, sym, lower_expr_as(ctx, f_pos(args, 0), tt), line);
        }
        if (!strcmp(fnm, "elu") || !strcmp(fnm, "celu")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_f_%s", fnm);
            MirType *ats[2] = { tt, f64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_f64(ctx, args, "alpha", 1, 1.0, line) };
            return torch_emit_call(ctx, sym, tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "hardtanh")) {
            MirType *ats[3] = { tt, f64t, f64t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_f64(ctx, args, "min_val", 1, -1.0, line),
                               f_arg_f64(ctx, args, "max_val", 2, 1.0, line) };
            return torch_emit_call(ctx, "wky_f_hardtanh", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "prelu")) return emit_b2(ctx, "wky_f_prelu", lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt), line);
        if (!strcmp(fnm, "glu")) {
            MirType *ats[2] = { tt, i64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i64(ctx, args, "dim", 1, -1, line) };
            return torch_emit_call(ctx, "wky_f_glu", tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "softshrink") || !strcmp(fnm, "hardshrink")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_f_%s", fnm);
            MirType *ats[2] = { tt, f64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_f64(ctx, args, "lambd", 1, 0.5, line) };
            return torch_emit_call(ctx, sym, tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "smooth_l1_loss")) {
            MirType *ats[3] = { tt, tt, f64t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt),
                               f_arg_f64(ctx, args, "beta", -1, 1.0, line) };
            return torch_emit_call(ctx, "wky_f_smooth_l1_loss", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "huber_loss")) {
            MirType *ats[3] = { tt, tt, f64t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt),
                               f_arg_f64(ctx, args, "delta", -1, 1.0, line) };
            return torch_emit_call(ctx, "wky_f_huber_loss", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "binary_cross_entropy") || !strcmp(fnm, "nll_loss")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_f_%s", fnm);
            return emit_b2(ctx, sym, lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt), line);
        }
        if (!strcmp(fnm, "kl_div")) {
            MirType *ats[3] = { tt, tt, i32t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt),
                               f_arg_i32(ctx, args, "log_target", -1, 0, line) };
            return torch_emit_call(ctx, "wky_f_kl_div", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "cosine_embedding_loss") || !strcmp(fnm, "margin_ranking_loss")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_f_%s", fnm);
            MirType *ats[4] = { tt, tt, tt, f64t };
            uint32_t ls[4] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt),
                               lower_expr_as(ctx, f_pos(args, 2), tt), f_arg_f64(ctx, args, "margin", -1, 0.0, line) };
            return torch_emit_call(ctx, sym, tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "triplet_margin_loss")) {
            MirType *ats[5] = { tt, tt, tt, f64t, f64t };
            uint32_t ls[5] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt),
                               lower_expr_as(ctx, f_pos(args, 2), tt), f_arg_f64(ctx, args, "margin", -1, 1.0, line),
                               f_arg_f64(ctx, args, "p", -1, 2.0, line) };
            return torch_emit_call(ctx, "wky_f_triplet_margin_loss", tt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "poisson_nll_loss")) {
            MirType *ats[5] = { tt, tt, i32t, i32t, f64t };
            uint32_t ls[5] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt),
                               f_arg_i32(ctx, args, "log_input", -1, 1, line),
                               f_arg_i32(ctx, args, "full", -1, 0, line),
                               f_arg_f64(ctx, args, "eps", -1, 1e-8, line) };
            return torch_emit_call(ctx, "wky_f_poisson_nll_loss", tt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "ctc_loss")) {
            MirType *ats[5] = { tt, tt, tt, tt, i64t };
            uint32_t ls[5] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt),
                               lower_expr_as(ctx, f_pos(args, 2), tt), lower_expr_as(ctx, f_pos(args, 3), tt),
                               f_arg_i64(ctx, args, "blank", -1, 0, line) };
            return torch_emit_call(ctx, "wky_f_ctc_loss", tt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "cosine_similarity")) {
            MirType *ats[4] = { tt, tt, i64t, f64t };
            uint32_t ls[4] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt),
                               f_arg_i64(ctx, args, "dim", -1, 1, line), f_arg_f64(ctx, args, "eps", -1, 1e-8, line) };
            return torch_emit_call(ctx, "wky_f_cosine_similarity", tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "pairwise_distance")) {
            MirType *ats[4] = { tt, tt, f64t, f64t };
            uint32_t ls[4] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt),
                               f_arg_f64(ctx, args, "p", -1, 2.0, line), f_arg_f64(ctx, args, "eps", -1, 1e-6, line) };
            return torch_emit_call(ctx, "wky_f_pairwise_distance", tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "one_hot")) {
            MirType *ats[2] = { tt, i64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i64(ctx, args, "num_classes", 1, -1, line) };
            return torch_emit_call(ctx, "wky_f_one_hot", tt, 2, ats, NULL, ls, line);
        }
    }

    /* ---- torch.nn.utils.* & torch.nn.init.* ---- */
    if (!strcmp(ns, "torch.nn.utils") || !strcmp(ns, "nn.utils")) {
        if (!strcmp(fnm, "clip_grad_norm_") || !strcmp(fnm, "clip_grad_norm")) {
            MirType *ats[3] = { mt, f64t, f64t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), mt), f_arg_f64(ctx, args, "max_norm", 1, 1.0, line),
                               f_arg_f64(ctx, args, "norm_type", -1, 2.0, line) };
            return torch_emit_call(ctx, "wky_nn_clip_grad_norm", f64t, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "clip_grad_value_") || !strcmp(fnm, "clip_grad_value")) {
            MirType *ats[2] = { mt, f64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), mt), f_arg_f64(ctx, args, "clip_value", 1, 1.0, line) };
            return torch_emit_call(ctx, "wky_nn_clip_grad_value", vt, 2, ats, NULL, ls, line);
        }
    }
    if (!strcmp(ns, "torch.nn.init") || !strcmp(ns, "nn.init")) {
        if (!strcmp(fnm, "xavier_uniform_") || !strcmp(fnm, "xavier_normal_") || !strcmp(fnm, "orthogonal_")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_init_%.*s", (int)(strlen(fnm) - 1), fnm);
            MirType *ats[2] = { tt, f64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_f64(ctx, args, "gain", 1, 1.0, line) };
            return torch_emit_call(ctx, sym, vt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "kaiming_uniform_") || !strcmp(fnm, "kaiming_normal_")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_init_%.*s", (int)(strlen(fnm) - 1), fnm);
            MirType *ats[2] = { tt, f64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_f64(ctx, args, "a", 1, 0.0, line) };
            return torch_emit_call(ctx, sym, vt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "zeros_") || !strcmp(fnm, "ones_")) {
            MirType *ats[1] = { tt }; uint32_t ls[1] = { lower_expr_as(ctx, f_pos(args, 0), tt) };
            return torch_emit_call(ctx, !strcmp(fnm, "zeros_") ? "wky_init_zeros" : "wky_init_ones", vt, 1, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "constant_")) {
            MirType *ats[2] = { tt, f64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_f64(ctx, args, "val", 1, 0.0, line) };
            return torch_emit_call(ctx, "wky_init_constant", vt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "normal_") || !strcmp(fnm, "uniform_")) {
            MirType *ats[3] = { tt, f64t, f64t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), tt),
                               f_arg_f64(ctx, args, !strcmp(fnm, "normal_") ? "mean" : "a", 1, 0.0, line),
                               f_arg_f64(ctx, args, !strcmp(fnm, "normal_") ? "std" : "b", 2, 1.0, line) };
            return torch_emit_call(ctx, !strcmp(fnm, "normal_") ? "wky_init_normal" : "wky_init_uniform", vt, 3, ats, NULL, ls, line);
        }
    }

    /* ---- torch.optim.* extra optimizers ---- */
    if (!strcmp(ns, "torch.optim")) {
        if (!strcmp(fnm, "RMSprop")) {
            MirType *ats[6] = { mt, f64t, f64t, f64t, f64t, f64t };
            uint32_t ls[6] = { lower_expr_as(ctx, f_pos(args, 0), mt), f_arg_f64(ctx, args, "lr", 1, 1e-2, line),
                               f_arg_f64(ctx, args, "alpha", -1, 0.99, line), f_arg_f64(ctx, args, "eps", -1, 1e-8, line),
                               f_arg_f64(ctx, args, "weight_decay", -1, 0.0, line), f_arg_f64(ctx, args, "momentum", -1, 0.0, line) };
            return torch_emit_call(ctx, "wky_optim_rmsprop", ot, 6, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "Adagrad")) {
            MirType *ats[5] = { mt, f64t, f64t, f64t, f64t };
            uint32_t ls[5] = { lower_expr_as(ctx, f_pos(args, 0), mt), f_arg_f64(ctx, args, "lr", 1, 1e-2, line),
                               f_arg_f64(ctx, args, "lr_decay", -1, 0.0, line),
                               f_arg_f64(ctx, args, "weight_decay", -1, 0.0, line), f_arg_f64(ctx, args, "eps", -1, 1e-10, line) };
            return torch_emit_call(ctx, "wky_optim_adagrad", ot, 5, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "LBFGS")) {
            MirType *ats[3] = { mt, f64t, i64t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), mt), f_arg_f64(ctx, args, "lr", 1, 1.0, line),
                               f_arg_i64(ctx, args, "max_iter", -1, 20, line) };
            return torch_emit_call(ctx, "wky_optim_lbfgs", ot, 3, ats, NULL, ls, line);
        }
    }

    /* ---- torch.optim.lr_scheduler.* ---- */
    if (!strcmp(ns, "torch.optim.lr_scheduler")) {
        if (!strcmp(fnm, "StepLR")) {
            MirType *ats[3] = { ot, i64t, f64t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), ot), f_arg_i64(ctx, args, "step_size", 1, 10, line),
                               f_arg_f64(ctx, args, "gamma", -1, 0.1, line) };
            return torch_emit_call(ctx, "wky_sched_step_lr", sct, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "MultiStepLR")) {
            uint32_t arr = 0, cnt = 0; f_pack_i64_list(ctx, f_named(args, "milestones") ? f_named(args, "milestones") : f_pos(args, 1), &arr, &cnt, line);
            MirType *ats[4] = { ot, pt, i64t, f64t };
            uint32_t ls[4] = { lower_expr_as(ctx, f_pos(args, 0), ot), arr, cnt, f_arg_f64(ctx, args, "gamma", -1, 0.1, line) };
            return torch_emit_call(ctx, "wky_sched_multistep_lr", sct, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "ExponentialLR")) {
            MirType *ats[2] = { ot, f64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), ot), f_arg_f64(ctx, args, "gamma", 1, 0.9, line) };
            return torch_emit_call(ctx, "wky_sched_exponential_lr", sct, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "CosineAnnealingLR")) {
            MirType *ats[3] = { ot, i64t, f64t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), ot), f_arg_i64(ctx, args, "T_max", 1, 10, line),
                               f_arg_f64(ctx, args, "eta_min", -1, 0.0, line) };
            return torch_emit_call(ctx, "wky_sched_cosine_annealing_lr", sct, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "LinearLR")) {
            MirType *ats[4] = { ot, f64t, f64t, i64t };
            uint32_t ls[4] = { lower_expr_as(ctx, f_pos(args, 0), ot),
                               f_arg_f64(ctx, args, "start_factor", -1, 1.0 / 3.0, line),
                               f_arg_f64(ctx, args, "end_factor", -1, 1.0, line),
                               f_arg_i64(ctx, args, "total_iters", -1, 5, line) };
            return torch_emit_call(ctx, "wky_sched_linear_lr", sct, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "ReduceLROnPlateau")) {
            MirType *ats[4] = { ot, f64t, i64t, f64t };
            uint32_t ls[4] = { lower_expr_as(ctx, f_pos(args, 0), ot), f_arg_f64(ctx, args, "factor", -1, 0.1, line),
                               f_arg_i64(ctx, args, "patience", -1, 10, line), f_arg_f64(ctx, args, "min_lr", -1, 0.0, line) };
            return torch_emit_call(ctx, "wky_sched_reduce_on_plateau", sct, 4, ats, NULL, ls, line);
        }
    }

    /* ---- torch.amp.* / torch.cuda.amp.* ---- */
    if (!strcmp(ns, "torch.amp") || !strcmp(ns, "torch.cuda.amp")) {
        if (!strcmp(fnm, "GradScaler")) {
            MirType *ats[4] = { f64t, f64t, f64t, i64t };
            uint32_t ls[4] = { f_arg_f64(ctx, args, "init_scale", -1, 65536.0, line),
                               f_arg_f64(ctx, args, "growth_factor", -1, 2.0, line),
                               f_arg_f64(ctx, args, "backoff_factor", -1, 0.5, line),
                               f_arg_i64(ctx, args, "growth_interval", -1, 2000, line) };
            return torch_emit_call(ctx, "wky_amp_grad_scaler", gst, 4, ats, NULL, ls, line);
        }
    }

    /* ---- torch.linalg.* ---- */
    if (!strcmp(ns, "torch.linalg")) {
        if (!strcmp(fnm, "det") || !strcmp(fnm, "inv") || !strcmp(fnm, "pinv") ||
            !strcmp(fnm, "cholesky") || !strcmp(fnm, "eigvalsh") ||
            !strcmp(fnm, "matrix_rank") || !strcmp(fnm, "cond")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_linalg_%s", fnm);
            return emit_u1(ctx, sym, lower_expr_as(ctx, f_pos(args, 0), tt), line);
        }
        if (!strcmp(fnm, "norm")) {
            MirType *ats[2] = { tt, f64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_f64(ctx, args, "ord", 1, 2.0, line) };
            return torch_emit_call(ctx, "wky_linalg_norm", tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "vector_norm")) {
            MirType *ats[4] = { tt, f64t, i64t, i32t };
            uint32_t ls[4] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_f64(ctx, args, "ord", -1, 2.0, line),
                               f_arg_i64(ctx, args, "dim", -1, -1, line), f_arg_i32(ctx, args, "keepdim", -1, 0, line) };
            return torch_emit_call(ctx, "wky_linalg_vector_norm", tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "matrix_norm")) {
            MirType *ats[3] = { tt, f64t, i32t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_f64(ctx, args, "ord", -1, 2.0, line),
                               f_arg_i32(ctx, args, "keepdim", -1, 0, line) };
            return torch_emit_call(ctx, "wky_linalg_matrix_norm", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "solve") || !strcmp(fnm, "lstsq")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_linalg_%s", fnm);
            return emit_b2(ctx, sym, lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt), line);
        }
        if (!strcmp(fnm, "qr_q") || !strcmp(fnm, "qr_r") || !strcmp(fnm, "svd_s") || !strcmp(fnm, "slogdet_logabsdet")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_linalg_%s", fnm);
            return emit_u1(ctx, sym, lower_expr_as(ctx, f_pos(args, 0), tt), line);
        }
        if (!strcmp(fnm, "matrix_power")) {
            MirType *ats[2] = { tt, i64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i64(ctx, args, NULL, 1, 1, line) };
            return torch_emit_call(ctx, "wky_linalg_matrix_power", tt, 2, ats, NULL, ls, line);
        }
    }

    /* ---- torch.fft.* ---- */
    if (!strcmp(ns, "torch.fft")) {
        if (!strcmp(fnm, "rfft") || !strcmp(fnm, "irfft") || !strcmp(fnm, "fft") || !strcmp(fnm, "ifft")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_fft_%s", fnm);
            MirType *ats[3] = { tt, i64t, i64t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i64(ctx, args, "n", -1, -1, line),
                               f_arg_i64(ctx, args, "dim", -1, -1, line) };
            return torch_emit_call(ctx, sym, tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "rfft2") || !strcmp(fnm, "irfft2") || !strcmp(fnm, "fft2") || !strcmp(fnm, "ifft2")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_fft_%s", fnm);
            return emit_u1(ctx, sym, lower_expr_as(ctx, f_pos(args, 0), tt), line);
        }
        if (!strcmp(fnm, "fftshift") || !strcmp(fnm, "ifftshift")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_fft_%s", fnm);
            MirType *ats[2] = { tt, i64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i64(ctx, args, "dim", -1, INT64_MIN, line) };
            return torch_emit_call(ctx, sym, tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "fftfreq") || !strcmp(fnm, "rfftfreq")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_fft_%s", fnm);
            MirType *ats[4] = { i64t, f64t, i32t, i32t };
            uint32_t ls[4] = { f_arg_i64(ctx, args, "n", 0, 8, line), f_arg_f64(ctx, args, "d", -1, 1.0, line),
                               f_eval_dev(ctx, f_named(args, "device"), line), f_eval_dt(ctx, f_named(args, "dtype"), line) };
            return torch_emit_call(ctx, sym, tt, 4, ats, NULL, ls, line);
        }
    }

    /* ---- torch.autograd.* ---- */
    if (!strcmp(ns, "torch.autograd") && !strcmp(fnm, "grad")) {
        return emit_b2(ctx, "wky_autograd_grad", lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt), line);
    }

    /* ---- torch.* extra functions ---- */
    if (!strcmp(ns, "torch")) {
        if (in_list(fnm, kUnaryTensorOps)) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", fnm);
            return emit_u1(ctx, sym, lower_expr_as(ctx, f_pos(args, 0), tt), line);
        }
        if (in_list(fnm, kBinaryTensorOps)) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", fnm);
            return emit_b2(ctx, sym, lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt), line);
        }
        if (!strcmp(fnm, "where")) {
            MirType *ats[3] = { tt, tt, tt };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt), lower_expr_as(ctx, f_pos(args, 2), tt) };
            return torch_emit_call(ctx, "wky_tensor_where", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "lerp")) {
            MirType *ats[3] = { tt, tt, f64t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt), f_arg_f64(ctx, args, NULL, 2, 0.5, line) };
            return torch_emit_call(ctx, "wky_tensor_lerp", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "cross")) {
            MirType *ats[3] = { tt, tt, i64t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt), f_arg_i64(ctx, args, "dim", -1, -1, line) };
            return torch_emit_call(ctx, "wky_tensor_cross", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "addmm") || !strcmp(fnm, "baddbmm")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", fnm);
            MirType *ats[5] = { tt, tt, tt, f64t, f64t };
            uint32_t ls[5] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt),
                               lower_expr_as(ctx, f_pos(args, 2), tt), f_arg_f64(ctx, args, "beta", -1, 1.0, line),
                               f_arg_f64(ctx, args, "alpha", -1, 1.0, line) };
            return torch_emit_call(ctx, sym, tt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "einsum")) {
            uint32_t eq = lower_expr(ctx, f_pos(args, 0));
            uint32_t ts[8]; int cnt = 0;
            for (int i = 1; i < 9; ++i) { ASTNode *a = f_pos(args, i); if (!a) break; ts[cnt++] = lower_expr_as(ctx, a, tt); }
            MirType *at = mir_type_array(ctx->mod, tt, (uint64_t)(cnt > 0 ? cnt : 1));
            uint32_t arr = new_temp(ctx, at, line);
            mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){ .op = MIR_OP_CONST_NULL, .line = line, .dst_local = arr, .is_static_origin = 1 });
            for (int i = 0; i < cnt; ++i) {
                mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
                    .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                    .has_dst_path = 1, .dst_path = mir_path_index(ctx->arena, mir_path_local(arr), mir_sym_const(i)),
                    .has_src_path = 1, .src_path = mir_path_local(ts[i]), .has_dst_overwrite = 1
                });
            }
            MirType *ats[3] = { pt, pt, i64t }; uint32_t ls[3] = { eq, arr, f_i64(ctx, cnt, line) };
            return torch_emit_call(ctx, "wky_tensor_einsum", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "randint")) {
            uint32_t lo = f_arg_i64(ctx, args, NULL, 0, 0, line);
            uint32_t hi = f_arg_i64(ctx, args, NULL, 1, 10, line);
            uint32_t arr = 0, cnt = 0; f_pack_i64_list(ctx, f_pos(args, 2), &arr, &cnt, line);
            MirType *ats[6] = { i64t, i64t, pt, i64t, i32t, i32t };
            uint32_t ls[6] = { lo, hi, arr, cnt, f_eval_dev(ctx, f_named(args, "device"), line), f_eval_dt(ctx, f_named(args, "dtype"), line) };
            return torch_emit_call(ctx, "wky_tensor_randint", tt, 6, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "randperm")) {
            MirType *ats[3] = { i64t, i32t, i32t };
            uint32_t ls[3] = { f_arg_i64(ctx, args, NULL, 0, 1, line), f_eval_dev(ctx, f_named(args, "device"), line), f_eval_dt(ctx, f_named(args, "dtype"), line) };
            return torch_emit_call(ctx, "wky_tensor_randperm", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "normal")) {
            uint32_t arr = 0, cnt = 0; f_pack_i64_list(ctx, f_pos(args, 2), &arr, &cnt, line);
            MirType *ats[6] = { f64t, f64t, pt, i64t, i32t, i32t };
            uint32_t ls[6] = { f_arg_f64(ctx, args, "mean", 0, 0.0, line), f_arg_f64(ctx, args, "std", 1, 1.0, line),
                               arr, cnt, f_eval_dev(ctx, f_named(args, "device"), line), f_eval_dt(ctx, f_named(args, "dtype"), line) };
            return torch_emit_call(ctx, "wky_tensor_normal_dist", tt, 6, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "bernoulli") || !strcmp(fnm, "poisson")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", fnm);
            return emit_u1(ctx, sym, lower_expr_as(ctx, f_pos(args, 0), tt), line);
        }
        if (!strcmp(fnm, "multinomial")) {
            MirType *ats[3] = { tt, i64t, i32t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i64(ctx, args, "num_samples", 1, 1, line),
                               f_arg_i32(ctx, args, "replacement", -1, 0, line) };
            return torch_emit_call(ctx, "wky_tensor_multinomial", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "set_num_threads")) {
            MirType *ats[1] = { i64t }; uint32_t ls[1] = { f_arg_i64(ctx, args, NULL, 0, 1, line) };
            return torch_emit_call(ctx, "wky_torch_set_num_threads", vt, 1, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "get_num_threads")) {
            return torch_emit_call(ctx, "wky_torch_get_num_threads", i64t, 0, NULL, NULL, NULL, line);
        }
        if (!strcmp(fnm, "save")) {
            MirType *ats[2] = { tt, pt }; uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr(ctx, f_pos(args, 1)) };
            return torch_emit_call(ctx, "wky_torch_save_tensor", vt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "load")) {
            MirType *ats[1] = { pt }; uint32_t ls[1] = { lower_expr(ctx, f_pos(args, 0)) };
            return torch_emit_call(ctx, "wky_torch_load_tensor", tt, 1, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "equal")) {
            MirType *ats[2] = { tt, tt }; uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt) };
            return torch_emit_call(ctx, "wky_tensor_equal", i32t, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "bincount")) {
            MirType *ats[2] = { tt, i64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i64(ctx, args, "minlength", -1, 0, line) };
            return torch_emit_call(ctx, "wky_tensor_bincount", tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "unique")) {
            MirType *ats[2] = { tt, i32t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i32(ctx, args, "sorted", -1, 1, line) };
            return torch_emit_call(ctx, "wky_tensor_unique", tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "diag")) {
            MirType *ats[2] = { tt, i64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i64(ctx, args, "diagonal", 1, 0, line) };
            return torch_emit_call(ctx, "wky_tensor_diag", tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "prod") || !strcmp(fnm, "var") || !strcmp(fnm, "any") || !strcmp(fnm, "all")) {
            ASTNode *dn = f_named(args, "dim");
            uint32_t t0 = lower_expr_as(ctx, f_pos(args, 0), tt);
            if (dn) {
                char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s_dim", fnm);
                MirType *ats[3] = { tt, i64t, i32t };
                uint32_t ls[3] = { t0, lower_expr_as(ctx, dn, i64t), f_arg_i32(ctx, args, "keepdim", -1, 0, line) };
                return torch_emit_call(ctx, sym, tt, 3, ats, NULL, ls, line);
            }
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", fnm);
            return emit_u1(ctx, sym, t0, line);
        }
        if (!strcmp(fnm, "fmod") || !strcmp(fnm, "remainder")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", fnm);
            MirType *ats[2] = { tt, f64t };
            uint32_t ls[2] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_f64(ctx, args, NULL, 1, 1.0, line) };
            return torch_emit_call(ctx, sym, tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "kthvalue")) {
            MirType *ats[3] = { tt, i64t, i64t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), tt),
                               f_arg_i64(ctx, args, "k", 1, 1, line), f_arg_i64(ctx, args, "dim", -1, -1, line) };
            return torch_emit_call(ctx, "wky_tensor_kthvalue", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "rot90")) {
            MirType *ats[4] = { tt, i64t, i64t, i64t };
            uint32_t ls[4] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i64(ctx, args, "k", 1, 1, line),
                               f_arg_i64(ctx, args, "d0", 2, 0, line), f_arg_i64(ctx, args, "d1", 3, 1, line) };
            return torch_emit_call(ctx, "wky_tensor_rot90", tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "chunk_at")) {
            MirType *ats[4] = { tt, i64t, i64t, i64t };
            uint32_t ls[4] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i64(ctx, args, "chunks", 1, 1, line),
                               f_arg_i64(ctx, args, "dim", 2, 0, line), f_arg_i64(ctx, args, "idx", 3, 0, line) };
            return torch_emit_call(ctx, "wky_tensor_chunk_at", tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "diagonal")) {
            MirType *ats[4] = { tt, i64t, i64t, i64t };
            uint32_t ls[4] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i64(ctx, args, "offset", 1, 0, line),
                               f_arg_i64(ctx, args, "dim1", 2, 0, line), f_arg_i64(ctx, args, "dim2", 3, 1, line) };
            return torch_emit_call(ctx, "wky_tensor_diagonal", tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(fnm, "diff")) {
            MirType *ats[3] = { tt, i64t, i64t };
            uint32_t ls[3] = { lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_i64(ctx, args, "n", -1, 1, line),
                               f_arg_i64(ctx, args, "dim", -1, -1, line) };
            return torch_emit_call(ctx, "wky_tensor_diff", tt, 3, ats, NULL, ls, line);
        }
    }

    *handled = 0;
    return MIR_NO_LOCAL;
}

uint32_t torch_lower_method_full(BuildCtx *ctx, const MirType *ot, uint32_t self,
                                 const char *mem, ASTNode *args, uint32_t line, int *handled) {
    *handled = 1;
    MirType *tt   = mir_type_torch_handle(ctx->mod, MIR_TY_TENSOR, NULL);
    MirType *opt_t= mir_type_torch_handle(ctx->mod, MIR_TY_OPTIM, NULL);
    MirType *sct  = mir_type_torch_handle(ctx->mod, MIR_TY_LR_SCHEDULER, NULL);
    MirType *gst  = mir_type_torch_handle(ctx->mod, MIR_TY_GRAD_SCALER, NULL);
    MirType *mt   = mir_type_torch_handle(ctx->mod, MIR_TY_NN_MODULE, NULL);
    MirType *i32t = mir_type_prim(ctx->mod, MIR_TY_I32);
    MirType *i64t = mir_type_prim(ctx->mod, MIR_TY_I64);
    MirType *f64t = mir_type_prim(ctx->mod, MIR_TY_F64);
    MirType *pt   = mir_type_prim(ctx->mod, MIR_TY_RAW_PTR);
    MirType *vt   = mir_type_prim(ctx->mod, MIR_TY_VOID);

    if (ot && ot->kind == MIR_TY_TENSOR) {
        if (in_list(mem, kUnaryTensorOps)) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
            return emit_u1(ctx, sym, self, line);
        }
        if (in_list(mem, kBinaryTensorOps)) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
            return emit_b2(ctx, sym, self, lower_expr_as(ctx, f_pos(args, 0), tt), line);
        }
        if (!strcmp(mem, "slice")) {
            MirType *ats[5] = { tt, i64t, i64t, i64t, i64t };
            uint32_t ls[5] = { self, f_arg_i64(ctx, args, "dim", 0, 0, line), f_arg_i64(ctx, args, "start", 1, 0, line),
                               f_arg_i64(ctx, args, "end", 2, INT64_MAX, line), f_arg_i64(ctx, args, "step", 3, 1, line) };
            return torch_emit_call(ctx, "wky_tensor_slice", tt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "narrow")) {
            MirType *ats[4] = { tt, i64t, i64t, i64t };
            uint32_t ls[4] = { self, f_arg_i64(ctx, args, NULL, 0, 0, line), f_arg_i64(ctx, args, NULL, 1, 0, line),
                               f_arg_i64(ctx, args, NULL, 2, 1, line) };
            return torch_emit_call(ctx, "wky_tensor_narrow", tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "masked_fill")) {
            MirType *ats[3] = { tt, tt, f64t };
            uint32_t ls[3] = { self, lower_expr_as(ctx, f_pos(args, 0), tt), f_arg_f64(ctx, args, NULL, 1, 0.0, line) };
            return torch_emit_call(ctx, "wky_tensor_masked_fill", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "masked_select")) return emit_b2(ctx, "wky_tensor_masked_select", self, lower_expr_as(ctx, f_pos(args, 0), tt), line);
        if (!strcmp(mem, "gather") || !strcmp(mem, "index_select")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
            MirType *ats[3] = { tt, i64t, tt };
            uint32_t ls[3] = { self, f_arg_i64(ctx, args, "dim", 0, 0, line), lower_expr_as(ctx, f_pos(args, 1), tt) };
            return torch_emit_call(ctx, sym, tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "scatter") || !strcmp(mem, "scatter_add") || !strcmp(mem, "index_add")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
            MirType *ats[4] = { tt, i64t, tt, tt };
            uint32_t ls[4] = { self, f_arg_i64(ctx, args, "dim", 0, 0, line),
                               lower_expr_as(ctx, f_pos(args, 1), tt), lower_expr_as(ctx, f_pos(args, 2), tt) };
            return torch_emit_call(ctx, sym, tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "sort") || !strcmp(mem, "argsort")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
            MirType *ats[3] = { tt, i64t, i32t };
            uint32_t ls[3] = { self, f_arg_i64(ctx, args, "dim", 0, -1, line), f_arg_i32(ctx, args, "descending", -1, 0, line) };
            return torch_emit_call(ctx, sym, tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "topk") || !strcmp(mem, "topk_indices")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
            MirType *ats[4] = { tt, i64t, i64t, i32t };
            uint32_t ls[4] = { self, f_arg_i64(ctx, args, "k", 0, 1, line), f_arg_i64(ctx, args, "dim", -1, -1, line),
                               f_arg_i32(ctx, args, "largest", -1, 1, line) };
            return torch_emit_call(ctx, sym, tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "flip") || !strcmp(mem, "repeat") || !strcmp(mem, "expand") ||
            !strcmp(mem, "broadcast_to") || !strcmp(mem, "tile")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
            uint32_t arr = 0, cnt = 0; f_pack_dims_args(ctx, args, &arr, &cnt, line);
            MirType *ats[3] = { tt, pt, i64t }; uint32_t ls[3] = { self, arr, cnt };
            return torch_emit_call(ctx, sym, tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "roll")) {
            MirType *ats[3] = { tt, i64t, i64t };
            uint32_t ls[3] = { self, f_arg_i64(ctx, args, "shifts", 0, 1, line), f_arg_i64(ctx, args, "dims", 1, -1, line) };
            return torch_emit_call(ctx, "wky_tensor_roll", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "norm")) {
            ASTNode *dn = f_named(args, "dim");
            if (dn) {
                MirType *ats[4] = { tt, f64t, i64t, i32t };
                uint32_t ls[4] = { self, f_arg_f64(ctx, args, "p", -1, 2.0, line),
                                   lower_expr_as(ctx, dn, i64t), f_arg_i32(ctx, args, "keepdim", -1, 0, line) };
                return torch_emit_call(ctx, "wky_tensor_norm_dim", tt, 4, ats, NULL, ls, line);
            }
            MirType *ats[2] = { tt, f64t }; uint32_t ls[2] = { self, f_arg_f64(ctx, args, "p", 0, 2.0, line) };
            return torch_emit_call(ctx, "wky_tensor_norm", tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "cumsum") || !strcmp(mem, "cumprod")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
            MirType *ats[2] = { tt, i64t }; uint32_t ls[2] = { self, f_arg_i64(ctx, args, "dim", 0, 0, line) };
            return torch_emit_call(ctx, sym, tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "fill_")) {
            MirType *ats[2] = { tt, f64t }; uint32_t ls[2] = { self, f_arg_f64(ctx, args, NULL, 0, 0.0, line) };
            return torch_emit_call(ctx, "wky_tensor_fill_", tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "clamp_")) {
            MirType *ats[3] = { tt, f64t, f64t };
            uint32_t ls[3] = { self, f_arg_f64(ctx, args, NULL, 0, 0.0, line), f_arg_f64(ctx, args, NULL, 1, 1.0, line) };
            return torch_emit_call(ctx, "wky_tensor_clamp_", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "normal_") || !strcmp(mem, "uniform_")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
            MirType *ats[3] = { tt, f64t, f64t };
            uint32_t ls[3] = { self, f_arg_f64(ctx, args, NULL, 0, 0.0, line), f_arg_f64(ctx, args, NULL, 1, 1.0, line) };
            return torch_emit_call(ctx, sym, tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "movedim") || !strcmp(mem, "swapdims")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
            MirType *ats[3] = { tt, i64t, i64t };
            uint32_t ls[3] = { self, f_arg_i64(ctx, args, NULL, 0, 0, line), f_arg_i64(ctx, args, NULL, 1, 1, line) };
            return torch_emit_call(ctx, sym, tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "diag")) {
            MirType *ats[2] = { tt, i64t }; uint32_t ls[2] = { self, f_arg_i64(ctx, args, "diagonal", 0, 0, line) };
            return torch_emit_call(ctx, "wky_tensor_diag", tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "nan_to_num")) {
            MirType *ats[4] = { tt, f64t, f64t, f64t };
            uint32_t ls[4] = { self, f_arg_f64(ctx, args, "nan", -1, 0.0, line),
                               f_arg_f64(ctx, args, "posinf", -1, 1e30, line), f_arg_f64(ctx, args, "neginf", -1, -1e30, line) };
            return torch_emit_call(ctx, "wky_tensor_nan_to_num", tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "equal")) {
            MirType *ats[2] = { tt, tt }; uint32_t ls[2] = { self, lower_expr_as(ctx, f_pos(args, 0), tt) };
            return torch_emit_call(ctx, "wky_tensor_equal", i32t, 2, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "prod") || !strcmp(mem, "var") || !strcmp(mem, "any") || !strcmp(mem, "all")) {
            ASTNode *dn = f_named(args, "dim");
            if (!dn) dn = f_pos(args, 0);
            if (dn) {
                char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s_dim", mem);
                MirType *ats[3] = { tt, i64t, i32t };
                uint32_t ls[3] = { self, lower_expr_as(ctx, dn, i64t), f_arg_i32(ctx, args, "keepdim", -1, 0, line) };
                return torch_emit_call(ctx, sym, tt, 3, ats, NULL, ls, line);
            }
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
            return emit_u1(ctx, sym, self, line);
        }
        if (!strcmp(mem, "fmod") || !strcmp(mem, "remainder")) {
            char sym[64]; snprintf(sym, sizeof(sym), "wky_tensor_%s", mem);
            MirType *ats[2] = { tt, f64t };
            uint32_t ls[2] = { self, f_arg_f64(ctx, args, NULL, 0, 1.0, line) };
            return torch_emit_call(ctx, sym, tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "kthvalue")) {
            MirType *ats[3] = { tt, i64t, i64t };
            uint32_t ls[3] = { self, f_arg_i64(ctx, args, "k", 0, 1, line), f_arg_i64(ctx, args, "dim", -1, -1, line) };
            return torch_emit_call(ctx, "wky_tensor_kthvalue", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "rot90")) {
            MirType *ats[4] = { tt, i64t, i64t, i64t };
            uint32_t ls[4] = { self, f_arg_i64(ctx, args, "k", 0, 1, line),
                               f_arg_i64(ctx, args, "d0", 1, 0, line), f_arg_i64(ctx, args, "d1", 2, 1, line) };
            return torch_emit_call(ctx, "wky_tensor_rot90", tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "chunk_at")) {
            MirType *ats[4] = { tt, i64t, i64t, i64t };
            uint32_t ls[4] = { self, f_arg_i64(ctx, args, "chunks", 0, 1, line),
                               f_arg_i64(ctx, args, "dim", 1, 0, line), f_arg_i64(ctx, args, "idx", 2, 0, line) };
            return torch_emit_call(ctx, "wky_tensor_chunk_at", tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "diagonal")) {
            MirType *ats[4] = { tt, i64t, i64t, i64t };
            uint32_t ls[4] = { self, f_arg_i64(ctx, args, "offset", 0, 0, line),
                               f_arg_i64(ctx, args, "dim1", 1, 0, line), f_arg_i64(ctx, args, "dim2", 2, 1, line) };
            return torch_emit_call(ctx, "wky_tensor_diagonal", tt, 4, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "diff")) {
            MirType *ats[3] = { tt, i64t, i64t };
            uint32_t ls[3] = { self, f_arg_i64(ctx, args, "n", -1, 1, line), f_arg_i64(ctx, args, "dim", -1, -1, line) };
            return torch_emit_call(ctx, "wky_tensor_diff", tt, 3, ats, NULL, ls, line);
        }
    }

    if (ot && ot->kind == MIR_TY_NN_MODULE) {
        if (!strcmp(mem, "forward_qkv")) {
            MirType *ats[5] = { mt, tt, tt, tt, i32t };
            uint32_t ls[5] = { self, lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt),
                               lower_expr_as(ctx, f_pos(args, 2), tt), f_arg_i32(ctx, args, "need_weights", -1, 0, line) };
            return torch_emit_call(ctx, "wky_nn_mha_forward", tt, 5, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "forward_2") || !strcmp(mem, "forward_pair")) {
            MirType *ats[3] = { mt, tt, tt };
            uint32_t ls[3] = { self, lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt) };
            return torch_emit_call(ctx, "wky_nn_transformer_forward", tt, 3, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "forward_bilinear")) {
            MirType *ats[3] = { mt, tt, tt };
            uint32_t ls[3] = { self, lower_expr_as(ctx, f_pos(args, 0), tt), lower_expr_as(ctx, f_pos(args, 1), tt) };
            return torch_emit_call(ctx, "wky_nn_bilinear_forward", tt, 3, ats, NULL, ls, line);
        }
    }

    if (ot && ot->kind == MIR_TY_OPTIM) {
        if (!strcmp(mem, "get_lr")) {
            MirType *ats[1] = { opt_t }; uint32_t ls[1] = { self };
            return torch_emit_call(ctx, "wky_optim_get_lr", f64t, 1, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "set_lr")) {
            MirType *ats[2] = { opt_t, f64t }; uint32_t ls[2] = { self, f_arg_f64(ctx, args, NULL, 0, 1e-3, line) };
            return torch_emit_call(ctx, "wky_optim_set_lr", vt, 2, ats, NULL, ls, line);
        }
    }

    if (ot && ot->kind == MIR_TY_LR_SCHEDULER) {
        if (!strcmp(mem, "step")) {
            ASTNode *m = f_pos(args, 0);
            if (m) {
                MirType *ats[2] = { sct, f64t }; uint32_t ls[2] = { self, lower_expr_as(ctx, m, f64t) };
                return torch_emit_call(ctx, "wky_sched_step_metric", vt, 2, ats, NULL, ls, line);
            }
            MirType *ats[1] = { sct }; uint32_t ls[1] = { self };
            return torch_emit_call(ctx, "wky_sched_step", vt, 1, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "get_last_lr")) {
            MirType *ats[1] = { sct }; uint32_t ls[1] = { self };
            return torch_emit_call(ctx, "wky_sched_get_last_lr", f64t, 1, ats, NULL, ls, line);
        }
    }

    if (ot && ot->kind == MIR_TY_GRAD_SCALER) {
        if (!strcmp(mem, "scale")) {
            MirType *ats[2] = { gst, tt }; uint32_t ls[2] = { self, lower_expr_as(ctx, f_pos(args, 0), tt) };
            return torch_emit_call(ctx, "wky_scaler_scale", tt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "unscale_") || !strcmp(mem, "step")) {
            MirType *ats[2] = { gst, opt_t }; uint32_t ls[2] = { self, lower_expr_as(ctx, f_pos(args, 0), opt_t) };
            return torch_emit_call(ctx, !strcmp(mem, "step") ? "wky_scaler_step" : "wky_scaler_unscale", vt, 2, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "update")) {
            MirType *ats[1] = { gst }; uint32_t ls[1] = { self };
            return torch_emit_call(ctx, "wky_scaler_update", vt, 1, ats, NULL, ls, line);
        }
        if (!strcmp(mem, "get_scale")) {
            MirType *ats[1] = { gst }; uint32_t ls[1] = { self };
            return torch_emit_call(ctx, "wky_scaler_get_scale", f64t, 1, ats, NULL, ls, line);
        }
    }

    *handled = 0;
    return MIR_NO_LOCAL;
}
