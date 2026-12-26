#include "mir_build_internal.h"
#include <math.h>

/* Symbolic expression DAG for @kernel reverse-mode differentiation & fused CPU loops. */
typedef enum {
    KE_CONST = 0,
    KE_PARAM,
    KE_NEG,
    KE_ADD,
    KE_SUB,
    KE_MUL,
    KE_DIV,
    KE_POW,
    KE_TANH,
    KE_SIGMOID,
    KE_SOFTPLUS,
    KE_RELU,
    KE_EXP,
    KE_LOG,
    KE_SQRT,
    KE_SIN,
    KE_COS,
    KE_ABS
} KExprKind;

typedef struct KExpr {
    KExprKind kind;
    double cval;
    int pidx;
    struct KExpr *a;
    struct KExpr *b;
} KExpr;

typedef struct KEnv {
    const char *name;
    KExpr *expr;
    struct KEnv *next;
} KEnv;

static KExpr *kconst(Arena *a, double v) {
    KExpr *e = arena_alloc(a, sizeof(*e));
    memset(e, 0, sizeof(*e));
    e->kind = KE_CONST;
    e->cval = v;
    return e;
}

static KExpr *kparam(Arena *a, int idx) {
    KExpr *e = arena_alloc(a, sizeof(*e));
    memset(e, 0, sizeof(*e));
    e->kind = KE_PARAM;
    e->pidx = idx;
    return e;
}

static KExpr *ku(Arena *a, KExprKind k, KExpr *x) {
    if (k == KE_NEG && x->kind == KE_CONST) return kconst(a, -x->cval);
    if (k == KE_NEG && x->kind == KE_NEG) return x->a;
    KExpr *e = arena_alloc(a, sizeof(*e));
    memset(e, 0, sizeof(*e));
    e->kind = k;
    e->a = x;
    return e;
}

static KExpr *kb(Arena *a, KExprKind k, KExpr *x, KExpr *y) {
    if (x->kind == KE_CONST && y->kind == KE_CONST) {
        if (k == KE_ADD) return kconst(a, x->cval + y->cval);
        if (k == KE_SUB) return kconst(a, x->cval - y->cval);
        if (k == KE_MUL) return kconst(a, x->cval * y->cval);
        if (k == KE_DIV && y->cval != 0.0) return kconst(a, x->cval / y->cval);
        if (k == KE_POW) return kconst(a, pow(x->cval, y->cval));
    }
    if (k == KE_ADD) {
        if (x->kind == KE_CONST && x->cval == 0.0) return y;
        if (y->kind == KE_CONST && y->cval == 0.0) return x;
    } else if (k == KE_SUB) {
        if (y->kind == KE_CONST && y->cval == 0.0) return x;
        if (x->kind == KE_CONST && x->cval == 0.0) return ku(a, KE_NEG, y);
    } else if (k == KE_MUL) {
        if ((x->kind == KE_CONST && x->cval == 0.0) || (y->kind == KE_CONST && y->cval == 0.0))
            return kconst(a, 0.0);
        if (x->kind == KE_CONST && x->cval == 1.0) return y;
        if (y->kind == KE_CONST && y->cval == 1.0) return x;
    } else if (k == KE_DIV) {
        if (x->kind == KE_CONST && x->cval == 0.0) return kconst(a, 0.0);
        if (y->kind == KE_CONST && y->cval == 1.0) return x;
    }
    KExpr *e = arena_alloc(a, sizeof(*e));
    memset(e, 0, sizeof(*e));
    e->kind = k;
    e->a = x;
    e->b = y;
    return e;
}

static KExpr *parse_kexpr(Arena *a, ASTNode *n, KEnv *env, const char *pnames[2], int arity,
                          char *err, size_t err_cap) {
    if (!n) { snprintf(err, err_cap, "empty expression in @kernel"); return NULL; }
    if (n->type == NODE_LITERAL) {
        if (n->data_type &&
            (n->data_type->kind == TYPE_F16 || n->data_type->kind == TYPE_BF16 ||
             n->data_type->kind == TYPE_F32 || n->data_type->kind == TYPE_F64))
            return kconst(a, n->data.literal.f_val);
        return kconst(a, (double)n->data.literal.i64_val);
    }
    if (n->type == NODE_CAST && n->data.cast.val)
        return parse_kexpr(a, n->data.cast.val, env, pnames, arity, err, err_cap);
    if (n->type == NODE_VAR_REF && n->data.var_ref.name) {
        for (KEnv *it = env; it; it = it->next)
            if (!strcmp(it->name, n->data.var_ref.name)) return it->expr;
        for (int i = 0; i < arity; ++i)
            if (pnames[i] && !strcmp(pnames[i], n->data.var_ref.name)) return kparam(a, i);
        snprintf(err, err_cap, "unknown identifier '%s' in @kernel", n->data.var_ref.name);
        return NULL;
    }
    if (n->type == NODE_BINARY_OP) {
        int op = n->data.bin_op.op;
        if (n->data.bin_op.unary_negation) {
            KExpr *r = parse_kexpr(a, n->data.bin_op.right, env, pnames, arity, err, err_cap);
            return r ? ku(a, KE_NEG, r) : NULL;
        }
        KExpr *l = parse_kexpr(a, n->data.bin_op.left, env, pnames, arity, err, err_cap);
        KExpr *r = l ? parse_kexpr(a, n->data.bin_op.right, env, pnames, arity, err, err_cap) : NULL;
        if (!l || !r) return NULL;
        switch (op) {
        case TOK_PLUS:  return kb(a, KE_ADD, l, r);
        case TOK_MINUS: return kb(a, KE_SUB, l, r);
        case TOK_STAR:  return kb(a, KE_MUL, l, r);
        case TOK_SLASH: return kb(a, KE_DIV, l, r);
        default:
            snprintf(err, err_cap, "unsupported operator in @kernel");
            return NULL;
        }
    }
    if (n->type == NODE_CALL && n->data.call.callee && n->data.call.callee->type == NODE_VAR_REF) {
        const char *fn = n->data.call.callee->data.var_ref.name;
        ASTNode *a0 = n->data.call.args;
        ASTNode *a1 = a0 ? a0->next : NULL;
        if (a0 && !a1) {
            KExpr *x = parse_kexpr(a, a0, env, pnames, arity, err, err_cap);
            if (!x) return NULL;
            if (!strcmp(fn, "tanh"))     return ku(a, KE_TANH, x);
            if (!strcmp(fn, "sigmoid"))  return ku(a, KE_SIGMOID, x);
            if (!strcmp(fn, "softplus")) return ku(a, KE_SOFTPLUS, x);
            if (!strcmp(fn, "relu"))     return ku(a, KE_RELU, x);
            if (!strcmp(fn, "exp"))      return ku(a, KE_EXP, x);
            if (!strcmp(fn, "log"))      return ku(a, KE_LOG, x);
            if (!strcmp(fn, "sqrt"))     return ku(a, KE_SQRT, x);
            if (!strcmp(fn, "sin"))      return ku(a, KE_SIN, x);
            if (!strcmp(fn, "cos"))      return ku(a, KE_COS, x);
            if (!strcmp(fn, "abs") || !strcmp(fn, "fabs")) return ku(a, KE_ABS, x);
        } else if (a0 && a1 && !a1->next && !strcmp(fn, "pow")) {
            KExpr *x = parse_kexpr(a, a0, env, pnames, arity, err, err_cap);
            KExpr *y = x ? parse_kexpr(a, a1, env, pnames, arity, err, err_cap) : NULL;
            if (!x || !y) return NULL;
            return kb(a, KE_POW, x, y);
        }
        snprintf(err, err_cap, "unsupported call '%s' in @kernel", fn ? fn : "?");
        return NULL;
    }
    snprintf(err, err_cap, "unsupported expression kind in @kernel");
    return NULL;
}

static KExpr *kdiff(Arena *a, KExpr *e, int wrt) {
    switch (e->kind) {
    case KE_CONST: return kconst(a, 0.0);
    case KE_PARAM: return kconst(a, e->pidx == wrt ? 1.0 : 0.0);
    case KE_NEG:   return ku(a, KE_NEG, kdiff(a, e->a, wrt));
    case KE_ADD:   return kb(a, KE_ADD, kdiff(a, e->a, wrt), kdiff(a, e->b, wrt));
    case KE_SUB:   return kb(a, KE_SUB, kdiff(a, e->a, wrt), kdiff(a, e->b, wrt));
    case KE_MUL: {
        KExpr *da = kdiff(a, e->a, wrt), *db = kdiff(a, e->b, wrt);
        return kb(a, KE_ADD, kb(a, KE_MUL, da, e->b), kb(a, KE_MUL, e->a, db));
    }
    case KE_DIV: {
        KExpr *da = kdiff(a, e->a, wrt), *db = kdiff(a, e->b, wrt);
        KExpr *num = kb(a, KE_SUB, kb(a, KE_MUL, da, e->b), kb(a, KE_MUL, e->a, db));
        return kb(a, KE_DIV, num, kb(a, KE_MUL, e->b, e->b));
    }
    case KE_POW: {
        KExpr *da = kdiff(a, e->a, wrt), *db = kdiff(a, e->b, wrt);
        if (e->b->kind == KE_CONST) {
            KExpr *p = kb(a, KE_POW, e->a, kconst(a, e->b->cval - 1.0));
            return kb(a, KE_MUL, kb(a, KE_MUL, kconst(a, e->b->cval), p), da);
        }
        KExpr *term = kb(a, KE_ADD, kb(a, KE_MUL, db, ku(a, KE_LOG, e->a)),
                         kb(a, KE_DIV, kb(a, KE_MUL, e->b, da), e->a));
        return kb(a, KE_MUL, e, term);
    }
    case KE_TANH: {
        KExpr *th = ku(a, KE_TANH, e->a);
        KExpr *d = kb(a, KE_SUB, kconst(a, 1.0), kb(a, KE_MUL, th, th));
        return kb(a, KE_MUL, d, kdiff(a, e->a, wrt));
    }
    case KE_SIGMOID: {
        KExpr *s = ku(a, KE_SIGMOID, e->a);
        return kb(a, KE_MUL, kb(a, KE_MUL, s, kb(a, KE_SUB, kconst(a, 1.0), s)), kdiff(a, e->a, wrt));
    }
    case KE_SOFTPLUS:
        return kb(a, KE_MUL, ku(a, KE_SIGMOID, e->a), kdiff(a, e->a, wrt));
    case KE_EXP:
        return kb(a, KE_MUL, ku(a, KE_EXP, e->a), kdiff(a, e->a, wrt));
    case KE_LOG:
        return kb(a, KE_DIV, kdiff(a, e->a, wrt), e->a);
    case KE_SQRT: {
        KExpr *sq = ku(a, KE_SQRT, e->a);
        return kb(a, KE_DIV, kb(a, KE_MUL, kconst(a, 0.5), kdiff(a, e->a, wrt)), sq);
    }
    case KE_SIN:
        return kb(a, KE_MUL, ku(a, KE_COS, e->a), kdiff(a, e->a, wrt));
    case KE_COS:
        return kb(a, KE_MUL, ku(a, KE_NEG, ku(a, KE_SIN, e->a)), kdiff(a, e->a, wrt));
    case KE_RELU:
    case KE_ABS:
        /* Lowered directly via branch/select on e->a inside emit_kexpr_diff? Handled below via special hook. */
        return kb(a, KE_MUL, kdiff(a, e->a, wrt), kconst(a, 1.0));
    }
    return kconst(a, 0.0);
}

static uint32_t emit_fconst(BuildCtx *ctx, MirType *fty, double v, uint32_t line) {
    uint32_t t = new_temp(ctx, fty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CONST_FLOAT, .line = line, .dst_local = t, .float_imm = v
    });
    return t;
}

static uint32_t emit_libm1(BuildCtx *ctx, const char *base, MirType *fty, uint32_t x, uint32_t line) {
    int is_f64 = (fty->kind == MIR_TY_F64);
    char nm[32];
    snprintf(nm, sizeof(nm), "%s%s", base, is_f64 ? "" : "f");
    MirType *ats[1] = { fty };
    MirAccessMode ms[1] = { MIR_MODE_COPY };
    uint32_t ls[1] = { x };
    return torch_emit_call(ctx, nm, fty, 1, ats, ms, ls, line);
}

static uint32_t emit_libm2(BuildCtx *ctx, const char *base, MirType *fty, uint32_t a, uint32_t b, uint32_t line) {
    int is_f64 = (fty->kind == MIR_TY_F64);
    char nm[32];
    snprintf(nm, sizeof(nm), "%s%s", base, is_f64 ? "" : "f");
    MirType *ats[2] = { fty, fty };
    MirAccessMode ms[2] = { MIR_MODE_COPY, MIR_MODE_COPY };
    uint32_t ls[2] = { a, b };
    return torch_emit_call(ctx, nm, fty, 2, ats, ms, ls, line);
}

static uint32_t emit_fbin(BuildCtx *ctx, MirSubOp sub, MirType *fty, uint32_t a, uint32_t b, uint32_t line) {
    uint32_t dst = new_temp(ctx, fty, line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CHECKED_BINOP, .sub_op = sub, .line = line, .dst_local = dst,
        .has_src_path = 1, .src_path = mir_path_local(a),
        .has_src2_path = 1, .src2_path = mir_path_local(b)
    });
    return dst;
}

static uint32_t emit_fselect(BuildCtx *ctx, MirSubOp cmp_op, MirType *fty,
                             uint32_t lhs, uint32_t rhs, uint32_t tval, uint32_t fval, uint32_t line) {
    uint32_t cond = new_temp(ctx, mir_type_prim(ctx->mod, MIR_TY_BOOL), line);
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_CMP, .sub_op = cmp_op, .line = line, .dst_local = cond,
        .has_src_path = 1, .src_path = mir_path_local(lhs),
        .has_src2_path = 1, .src2_path = mir_path_local(rhs)
    });
    uint32_t dst = new_temp(ctx, fty, line);
    uint32_t tbb = mir_add_block(ctx->mod, ctx->fn, "ksel_t");
    uint32_t fbb = mir_add_block(ctx->mod, ctx->fn, "ksel_f");
    uint32_t mbb = mir_add_block(ctx->mod, ctx->fn, "ksel_m");
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){
        .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond, .target = tbb, .else_target = fbb
    };
    ctx->cur_bb = tbb;
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
        .has_dst_path = 1, .dst_path = mir_path_local(dst),
        .has_src_path = 1, .src_path = mir_path_local(tval), .has_dst_overwrite = 1
    });
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = mbb };
    ctx->cur_bb = fbb;
    mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
        .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
        .has_dst_path = 1, .dst_path = mir_path_local(dst),
        .has_src_path = 1, .src_path = mir_path_local(fval), .has_dst_overwrite = 1
    });
    ctx->fn->blocks[ctx->cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = mbb };
    ctx->cur_bb = mbb;
    return dst;
}

static uint32_t emit_builtin_scalar_op(BuildCtx *ctx, const char *fn, MirType *fty,
                                       uint32_t x, uint32_t y_opt, uint32_t line) {
    if (!strcmp(fn, "tanh") || !strcmp(fn, "exp") || !strcmp(fn, "log") ||
        !strcmp(fn, "sqrt") || !strcmp(fn, "sin") || !strcmp(fn, "cos"))
        return emit_libm1(ctx, fn, fty, x, line);
    if (!strcmp(fn, "abs") || !strcmp(fn, "fabs"))
        return emit_libm1(ctx, "fabs", fty, x, line);
    if (!strcmp(fn, "pow"))
        return emit_libm2(ctx, "pow", fty, x, y_opt, line);
    if (!strcmp(fn, "sigmoid")) {
        uint32_t negx = new_temp(ctx, fty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_UNOP, .sub_op = MIR_UN_NEG, .line = line, .dst_local = negx,
            .has_src_path = 1, .src_path = mir_path_local(x)
        });
        uint32_t ex = emit_libm1(ctx, "exp", fty, negx, line);
        uint32_t one = emit_fconst(ctx, fty, 1.0, line);
        uint32_t den = emit_fbin(ctx, MIR_BIN_ADD, fty, one, ex, line);
        return emit_fbin(ctx, MIR_BIN_DIV, fty, one, den, line);
    }
    if (!strcmp(fn, "softplus")) {
        /* Numerically stable softplus(x) = x > 20 ? x : log(1 + exp(x)) */
        uint32_t twenty = emit_fconst(ctx, fty, 20.0, line);
        uint32_t ex = emit_libm1(ctx, "exp", fty, x, line);
        uint32_t one = emit_fconst(ctx, fty, 1.0, line);
        uint32_t lg = emit_libm1(ctx, "log", fty, emit_fbin(ctx, MIR_BIN_ADD, fty, one, ex, line), line);
        return emit_fselect(ctx, MIR_CMP_GT, fty, x, twenty, x, lg, line);
    }
    if (!strcmp(fn, "relu")) {
        uint32_t z = emit_fconst(ctx, fty, 0.0, line);
        return emit_fselect(ctx, MIR_CMP_GT, fty, x, z, x, z, line);
    }
    return MIR_NO_LOCAL;
}

static uint32_t emit_kexpr_mir(BuildCtx *ctx, KExpr *e, MirType *fty, uint32_t p0, uint32_t p1, uint32_t line) {
    switch (e->kind) {
    case KE_CONST: return emit_fconst(ctx, fty, e->cval, line);
    case KE_PARAM: return e->pidx == 0 ? p0 : p1;
    case KE_NEG: {
        uint32_t a = emit_kexpr_mir(ctx, e->a, fty, p0, p1, line);
        uint32_t dst = new_temp(ctx, fty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_UNOP, .sub_op = MIR_UN_NEG, .line = line, .dst_local = dst,
            .has_src_path = 1, .src_path = mir_path_local(a)
        });
        return dst;
    }
    case KE_ADD: return emit_fbin(ctx, MIR_BIN_ADD, fty, emit_kexpr_mir(ctx, e->a, fty, p0, p1, line), emit_kexpr_mir(ctx, e->b, fty, p0, p1, line), line);
    case KE_SUB: return emit_fbin(ctx, MIR_BIN_SUB, fty, emit_kexpr_mir(ctx, e->a, fty, p0, p1, line), emit_kexpr_mir(ctx, e->b, fty, p0, p1, line), line);
    case KE_MUL: return emit_fbin(ctx, MIR_BIN_MUL, fty, emit_kexpr_mir(ctx, e->a, fty, p0, p1, line), emit_kexpr_mir(ctx, e->b, fty, p0, p1, line), line);
    case KE_DIV: return emit_fbin(ctx, MIR_BIN_DIV, fty, emit_kexpr_mir(ctx, e->a, fty, p0, p1, line), emit_kexpr_mir(ctx, e->b, fty, p0, p1, line), line);
    case KE_POW: return emit_builtin_scalar_op(ctx, "pow", fty, emit_kexpr_mir(ctx, e->a, fty, p0, p1, line), emit_kexpr_mir(ctx, e->b, fty, p0, p1, line), line);
    case KE_TANH: return emit_builtin_scalar_op(ctx, "tanh", fty, emit_kexpr_mir(ctx, e->a, fty, p0, p1, line), MIR_NO_LOCAL, line);
    case KE_SIGMOID: return emit_builtin_scalar_op(ctx, "sigmoid", fty, emit_kexpr_mir(ctx, e->a, fty, p0, p1, line), MIR_NO_LOCAL, line);
    case KE_SOFTPLUS: return emit_builtin_scalar_op(ctx, "softplus", fty, emit_kexpr_mir(ctx, e->a, fty, p0, p1, line), MIR_NO_LOCAL, line);
    case KE_RELU: return emit_builtin_scalar_op(ctx, "relu", fty, emit_kexpr_mir(ctx, e->a, fty, p0, p1, line), MIR_NO_LOCAL, line);
    case KE_EXP: return emit_builtin_scalar_op(ctx, "exp", fty, emit_kexpr_mir(ctx, e->a, fty, p0, p1, line), MIR_NO_LOCAL, line);
    case KE_LOG: return emit_builtin_scalar_op(ctx, "log", fty, emit_kexpr_mir(ctx, e->a, fty, p0, p1, line), MIR_NO_LOCAL, line);
    case KE_SQRT: return emit_builtin_scalar_op(ctx, "sqrt", fty, emit_kexpr_mir(ctx, e->a, fty, p0, p1, line), MIR_NO_LOCAL, line);
    case KE_SIN: return emit_builtin_scalar_op(ctx, "sin", fty, emit_kexpr_mir(ctx, e->a, fty, p0, p1, line), MIR_NO_LOCAL, line);
    case KE_COS: return emit_builtin_scalar_op(ctx, "cos", fty, emit_kexpr_mir(ctx, e->a, fty, p0, p1, line), MIR_NO_LOCAL, line);
    case KE_ABS: return emit_builtin_scalar_op(ctx, "abs", fty, emit_kexpr_mir(ctx, e->a, fty, p0, p1, line), MIR_NO_LOCAL, line);
    }
    return emit_fconst(ctx, fty, 0.0, line);
}

/* Exact reverse-mode derivative handling piecewise ops (relu, abs) cleanly. */
static uint32_t emit_kdiff_mir(BuildCtx *ctx, KExpr *e, int wrt, MirType *fty, uint32_t p0, uint32_t p1, uint32_t line) {
    if (e->kind == KE_RELU) {
        uint32_t xv = emit_kexpr_mir(ctx, e->a, fty, p0, p1, line);
        uint32_t dx = emit_kdiff_mir(ctx, e->a, wrt, fty, p0, p1, line);
        uint32_t z = emit_fconst(ctx, fty, 0.0, line);
        return emit_fselect(ctx, MIR_CMP_GT, fty, xv, z, dx, z, line);
    }
    if (e->kind == KE_ABS) {
        uint32_t xv = emit_kexpr_mir(ctx, e->a, fty, p0, p1, line);
        uint32_t dx = emit_kdiff_mir(ctx, e->a, wrt, fty, p0, p1, line);
        uint32_t z = emit_fconst(ctx, fty, 0.0, line);
        uint32_t ndx = new_temp(ctx, fty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_UNOP, .sub_op = MIR_UN_NEG, .line = line, .dst_local = ndx,
            .has_src_path = 1, .src_path = mir_path_local(dx)
        });
        return emit_fselect(ctx, MIR_CMP_GE, fty, xv, z, dx, ndx, line);
    }
    KExpr *de = kdiff(ctx->arena, e, wrt);
    if (e->kind == KE_ADD) {
        return emit_fbin(ctx, MIR_BIN_ADD, fty, emit_kdiff_mir(ctx, e->a, wrt, fty, p0, p1, line), emit_kdiff_mir(ctx, e->b, wrt, fty, p0, p1, line), line);
    }
    if (e->kind == KE_SUB) {
        return emit_fbin(ctx, MIR_BIN_SUB, fty, emit_kdiff_mir(ctx, e->a, wrt, fty, p0, p1, line), emit_kdiff_mir(ctx, e->b, wrt, fty, p0, p1, line), line);
    }
    if (e->kind == KE_MUL) {
        uint32_t av = emit_kexpr_mir(ctx, e->a, fty, p0, p1, line);
        uint32_t bv = emit_kexpr_mir(ctx, e->b, fty, p0, p1, line);
        uint32_t da = emit_kdiff_mir(ctx, e->a, wrt, fty, p0, p1, line);
        uint32_t db = emit_kdiff_mir(ctx, e->b, wrt, fty, p0, p1, line);
        return emit_fbin(ctx, MIR_BIN_ADD, fty, emit_fbin(ctx, MIR_BIN_MUL, fty, da, bv, line),
                         emit_fbin(ctx, MIR_BIN_MUL, fty, av, db, line), line);
    }
    if (e->kind == KE_NEG) {
        uint32_t da = emit_kdiff_mir(ctx, e->a, wrt, fty, p0, p1, line);
        uint32_t dst = new_temp(ctx, fty, line);
        mir_emit(ctx->mod, ctx->fn, ctx->cur_bb, (MirInst){
            .op = MIR_OP_UNOP, .sub_op = MIR_UN_NEG, .line = line, .dst_local = dst,
            .has_src_path = 1, .src_path = mir_path_local(da)
        });
        return dst;
    }
    return emit_kexpr_mir(ctx, de, fty, p0, p1, line);
}

static KExpr *extract_kernel_body(Arena *a, ASTNode *body, const char *pnames[2], int arity,
                                  char *err, size_t err_cap) {
    if (!body || body->type != NODE_BLOCK) {
        snprintf(err, err_cap, "@kernel body must be a block");
        return NULL;
    }
    KEnv *env = NULL;
    for (ASTNode *s = body->data.block.stmts; s; s = s->next) {
        if (s->type == NODE_VAR_DECL && s->data.var_decl.name && s->data.var_decl.init) {
            KExpr *val = parse_kexpr(a, s->data.var_decl.init, env, pnames, arity, err, err_cap);
            if (!val) return NULL;
            KEnv *e = arena_alloc(a, sizeof(*e));
            e->name = s->data.var_decl.name;
            e->expr = val;
            e->next = env;
            env = e;
        } else if (s->type == NODE_RETURN) {
            if (!s->data.ret_stmt.expr) {
                snprintf(err, err_cap, "@kernel must return a scalar float value");
                return NULL;
            }
            return parse_kexpr(a, s->data.ret_stmt.expr, env, pnames, arity, err, err_cap);
        } else {
            snprintf(err, err_cap, "unsupported statement in @kernel (use local bindings and return)");
            return NULL;
        }
    }
    snprintf(err, err_cap, "@kernel must end with a return statement");
    return NULL;
}

int torch_try_lower_kernel_scalar_call(BuildCtx *ctx, const char *cname, ASTNode *args,
                                       MirType *expected_ty, uint32_t line, uint32_t *out_id) {
    if (!cname || !ctx->fn || !ctx->fn->is_kernel) return 0;
    if (!strcmp(cname, "tanh") || !strcmp(cname, "sigmoid") || !strcmp(cname, "softplus") ||
        !strcmp(cname, "relu") || !strcmp(cname, "exp") || !strcmp(cname, "log") ||
        !strcmp(cname, "sqrt") || !strcmp(cname, "sin") || !strcmp(cname, "cos") ||
        !strcmp(cname, "abs") || !strcmp(cname, "fabs")) {
        if (!args || args->next) return 0;
        MirType *fty = (expected_ty && is_float_type(expected_ty)) ? expected_ty : ctx->fn->ret_type;
        if (!is_float_type(fty)) fty = mir_type_prim(ctx->mod, MIR_TY_F32);
        uint32_t xv = lower_expr_as(ctx, args, fty);
        *out_id = emit_builtin_scalar_op(ctx, cname, fty, xv, MIR_NO_LOCAL, line);
        return 1;
    }
    if (!strcmp(cname, "pow") && args && args->next && !args->next->next) {
        MirType *fty = (expected_ty && is_float_type(expected_ty)) ? expected_ty : ctx->fn->ret_type;
        if (!is_float_type(fty)) fty = mir_type_prim(ctx->mod, MIR_TY_F32);
        uint32_t av = lower_expr_as(ctx, args, fty);
        uint32_t bv = lower_expr_as(ctx, args->next, fty);
        *out_id = emit_builtin_scalar_op(ctx, "pow", fty, av, bv, line);
        return 1;
    }
    return 0;
}

void torch_lower_kernel_body(BuildMod *bm, MirFunc *fn, ASTNode *decl, MirDiagList *diags) {
    /* Lower the scalar body itself (with libm/softplus/sigmoid/relu builtins enabled). */
    BuildCtx sctx = { .arena = bm->arena, .bm = bm, .mod = bm->mod, .fn = fn, .diags = diags,
                      .module_name = decl->module_name };
    for (uint32_t i = 0; i < fn->param_count; ++i)
        bind_local(&sctx, fn->params[i].name, fn->params[i].local_id);
    sctx.cur_bb = mir_add_block(bm->mod, fn, "entry");
    lower_stmt(&sctx, decl->data.func.body);
    if (fn->blocks[sctx.cur_bb].term.kind == MIR_TERM_NONE)
        fn->blocks[sctx.cur_bb].term = (MirTerm){ .kind = MIR_TERM_RET, .line = fn->line };
}

TorchKernelEntry *torch_find_kernel(const BuildMod *bm, const char *name) {
    if (!bm || !name) return NULL;
    for (TorchKernelEntry *k = bm->torch_kernels; k; k = k->next)
        if (!strcmp(k->name, name)) return k;
    return NULL;
}

void torch_synthesize_kernel(BuildMod *bm, MirFunc *fn, ASTNode *decl, MirDiagList *diags) {
    MirModule *m = bm->mod;
    Arena *a = bm->arena;
    uint32_t line = resolve_src_line(decl->line);
    if (!fn || !decl || !decl->data.func.body) return;
    if (fn->param_count < 1 || fn->param_count > 2) {
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, line, fn->name,
                               "@kernel supports 1 or 2 scalar float parameters");
        return;
    }
    MirType *fty = fn->ret_type;
    if (!fty || (fty->kind != MIR_TY_F32 && fty->kind != MIR_TY_F64)) {
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, line, fn->name,
                               "@kernel return type must be f32 or f64");
        return;
    }
    if (fn->param_count == 2 && fty->kind == MIR_TY_F64) {
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, line, fn->name,
                               "binary @kernel currently supports f32 tensors");
        return;
    }
    int arity = (int)fn->param_count;
    const char *pnames[2] = { fn->params[0].name, arity > 1 ? fn->params[1].name : NULL };
    for (int i = 0; i < arity; ++i) {
        if (!fn->params[i].type || fn->params[i].type->kind != fty->kind) {
            mir_record_build_error(m, MIR_ERR_STRUCTURAL, line, fn->name,
                                   "@kernel parameters must match return float type");
            return;
        }
    }
    char err[256] = "";
    KExpr *ke = extract_kernel_body(a, decl->data.func.body, pnames, arity, err, sizeof(err));
    if (!ke) {
        mir_record_build_error(m, MIR_ERR_STRUCTURAL, line, fn->name, err);
        return;
    }
    m->uses_torch = 1;

    MirType *ptr_ty = mir_type_prim(m, MIR_TY_RAW_PTR);
    ptr_ty->inner = fty;
    MirType *i64_ty = mir_type_prim(m, MIR_TY_I64);
    MirType *void_ty = mir_type_prim(m, MIR_TY_VOID);

    char fwd_name[128], bwd_name[128];
    snprintf(fwd_name, sizeof(fwd_name), "__wky_kloop_%s", fn->name);
    snprintf(bwd_name, sizeof(bwd_name), "__wky_kloop_bwd_%s", fn->name);

    /* Forward loop: void __wky_kloop_<name>(const T *x, [const T *b,] T *out, int64_t n) */
    {
        MirFunc *ff = mir_add_func(m, fwd_name, void_ty, line);
        ff->is_c_abi = 1;
        ff->is_unsafe = 1;
        uint32_t xp = mir_add_local(m, ff, "x", ptr_ty, 1, MIR_MODE_COPY, (int)line);
        uint32_t bp = (arity == 2) ? mir_add_local(m, ff, "b", ptr_ty, 1, MIR_MODE_COPY, (int)line) : MIR_NO_LOCAL;
        uint32_t op = mir_add_local(m, ff, "out", ptr_ty, 1, MIR_MODE_COPY, (int)line);
        uint32_t np = mir_add_local(m, ff, "n", i64_ty, 1, MIR_MODE_COPY, (int)line);
        BuildCtx ctx = { .arena = a, .bm = bm, .mod = m, .fn = ff, .diags = diags, .in_unsafe = 1 };
        ctx.cur_bb = mir_add_block(m, ff, "entry");
        uint32_t i_loc = mir_add_local(m, ff, "i", i64_ty, 0, MIR_MODE_COPY, (int)line);
        uint32_t z = new_temp(&ctx, i64_ty, line);
        mir_emit(m, ff, ctx.cur_bb, (MirInst){ .op = MIR_OP_CONST_INT, .line = line, .dst_local = z, .int_imm = 0 });
        mir_emit(m, ff, ctx.cur_bb, (MirInst){
            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1, .dst_path = mir_path_local(i_loc),
            .has_src_path = 1, .src_path = mir_path_local(z), .has_dst_overwrite = 1
        });
        uint32_t hdr = mir_add_block(m, ff, "hdr");
        uint32_t body = mir_add_block(m, ff, "body");
        uint32_t done = mir_add_block(m, ff, "done");
        ff->blocks[ctx.cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        ctx.cur_bb = hdr;
        uint32_t cond = new_temp(&ctx, mir_type_prim(m, MIR_TY_BOOL), line);
        mir_emit(m, ff, hdr, (MirInst){
            .op = MIR_OP_CMP, .sub_op = MIR_CMP_LT, .line = line, .dst_local = cond,
            .has_src_path = 1, .src_path = mir_path_local(i_loc),
            .has_src2_path = 1, .src2_path = mir_path_local(np)
        });
        ff->blocks[hdr].term = (MirTerm){ .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond, .target = body, .else_target = done };
        ctx.cur_bb = body;
        uint32_t x0 = new_temp(&ctx, fty, line);
        mir_emit(m, ff, body, (MirInst){
            .op = MIR_OP_LOAD, .line = line, .dst_local = x0,
            .has_src_path = 1, .src_path = mir_path_index(a, mir_path_local(xp), mir_sym_local(i_loc))
        });
        uint32_t x1 = MIR_NO_LOCAL;
        if (arity == 2) {
            x1 = new_temp(&ctx, fty, line);
            mir_emit(m, ff, body, (MirInst){
                .op = MIR_OP_LOAD, .line = line, .dst_local = x1,
                .has_src_path = 1, .src_path = mir_path_index(a, mir_path_local(bp), mir_sym_local(i_loc))
            });
        }
        uint32_t yv = emit_kexpr_mir(&ctx, ke, fty, x0, x1, line);
        mir_emit(m, ff, ctx.cur_bb, (MirInst){
            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1, .dst_path = mir_path_index(a, mir_path_local(op), mir_sym_local(i_loc)),
            .has_src_path = 1, .src_path = mir_path_local(yv), .has_dst_overwrite = 1
        });
        uint32_t one = new_temp(&ctx, i64_ty, line);
        mir_emit(m, ff, ctx.cur_bb, (MirInst){ .op = MIR_OP_CONST_INT, .line = line, .dst_local = one, .int_imm = 1 });
        uint32_t nxt = new_temp(&ctx, i64_ty, line);
        mir_emit(m, ff, ctx.cur_bb, (MirInst){
            .op = MIR_OP_WRAP_BINOP, .sub_op = MIR_BIN_ADD, .line = line, .dst_local = nxt,
            .has_src_path = 1, .src_path = mir_path_local(i_loc),
            .has_src2_path = 1, .src2_path = mir_path_local(one)
        });
        mir_emit(m, ff, ctx.cur_bb, (MirInst){
            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1, .dst_path = mir_path_local(i_loc),
            .has_src_path = 1, .src_path = mir_path_local(nxt), .has_dst_overwrite = 1
        });
        ff->blocks[ctx.cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        ff->blocks[done].term = (MirTerm){ .kind = MIR_TERM_RET, .line = line };
    }

    /* Backward loop:
     *   unary:  void __wky_kloop_bwd_<name>(const T *x, const T *dy, T *dx, int64_t n)
     *   binary: void __wky_kloop_bwd_<name>(const T *a, const T *b, const T *dy, T *da, T *db, int64_t n) */
    {
        MirFunc *bf = mir_add_func(m, bwd_name, void_ty, line);
        bf->is_c_abi = 1;
        bf->is_unsafe = 1;
        uint32_t xp = mir_add_local(m, bf, "x", ptr_ty, 1, MIR_MODE_COPY, (int)line);
        uint32_t bp = (arity == 2) ? mir_add_local(m, bf, "b", ptr_ty, 1, MIR_MODE_COPY, (int)line) : MIR_NO_LOCAL;
        uint32_t dyp = mir_add_local(m, bf, "dy", ptr_ty, 1, MIR_MODE_COPY, (int)line);
        uint32_t dap = mir_add_local(m, bf, "da", ptr_ty, 1, MIR_MODE_COPY, (int)line);
        uint32_t dbp = (arity == 2) ? mir_add_local(m, bf, "db", ptr_ty, 1, MIR_MODE_COPY, (int)line) : MIR_NO_LOCAL;
        uint32_t np = mir_add_local(m, bf, "n", i64_ty, 1, MIR_MODE_COPY, (int)line);
        BuildCtx ctx = { .arena = a, .bm = bm, .mod = m, .fn = bf, .diags = diags, .in_unsafe = 1 };
        ctx.cur_bb = mir_add_block(m, bf, "entry");
        uint32_t i_loc = mir_add_local(m, bf, "i", i64_ty, 0, MIR_MODE_COPY, (int)line);
        uint32_t z = new_temp(&ctx, i64_ty, line);
        mir_emit(m, bf, ctx.cur_bb, (MirInst){ .op = MIR_OP_CONST_INT, .line = line, .dst_local = z, .int_imm = 0 });
        mir_emit(m, bf, ctx.cur_bb, (MirInst){
            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1, .dst_path = mir_path_local(i_loc),
            .has_src_path = 1, .src_path = mir_path_local(z), .has_dst_overwrite = 1
        });
        uint32_t hdr = mir_add_block(m, bf, "hdr");
        uint32_t body = mir_add_block(m, bf, "body");
        uint32_t done = mir_add_block(m, bf, "done");
        bf->blocks[ctx.cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        ctx.cur_bb = hdr;
        uint32_t cond = new_temp(&ctx, mir_type_prim(m, MIR_TY_BOOL), line);
        mir_emit(m, bf, hdr, (MirInst){
            .op = MIR_OP_CMP, .sub_op = MIR_CMP_LT, .line = line, .dst_local = cond,
            .has_src_path = 1, .src_path = mir_path_local(i_loc),
            .has_src2_path = 1, .src2_path = mir_path_local(np)
        });
        bf->blocks[hdr].term = (MirTerm){ .kind = MIR_TERM_COND_BR, .line = line, .cond_local = cond, .target = body, .else_target = done };
        ctx.cur_bb = body;
        uint32_t x0 = new_temp(&ctx, fty, line);
        mir_emit(m, bf, body, (MirInst){
            .op = MIR_OP_LOAD, .line = line, .dst_local = x0,
            .has_src_path = 1, .src_path = mir_path_index(a, mir_path_local(xp), mir_sym_local(i_loc))
        });
        uint32_t x1 = MIR_NO_LOCAL;
        if (arity == 2) {
            x1 = new_temp(&ctx, fty, line);
            mir_emit(m, bf, body, (MirInst){
                .op = MIR_OP_LOAD, .line = line, .dst_local = x1,
                .has_src_path = 1, .src_path = mir_path_index(a, mir_path_local(bp), mir_sym_local(i_loc))
            });
        }
        uint32_t dyv = new_temp(&ctx, fty, line);
        mir_emit(m, bf, body, (MirInst){
            .op = MIR_OP_LOAD, .line = line, .dst_local = dyv,
            .has_src_path = 1, .src_path = mir_path_index(a, mir_path_local(dyp), mir_sym_local(i_loc))
        });
        uint32_t df0 = emit_kdiff_mir(&ctx, ke, 0, fty, x0, x1, line);
        uint32_t da0 = emit_fbin(&ctx, MIR_BIN_MUL, fty, dyv, df0, line);
        mir_emit(m, bf, ctx.cur_bb, (MirInst){
            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1, .dst_path = mir_path_index(a, mir_path_local(dap), mir_sym_local(i_loc)),
            .has_src_path = 1, .src_path = mir_path_local(da0), .has_dst_overwrite = 1
        });
        if (arity == 2) {
            uint32_t df1 = emit_kdiff_mir(&ctx, ke, 1, fty, x0, x1, line);
            uint32_t db0 = emit_fbin(&ctx, MIR_BIN_MUL, fty, dyv, df1, line);
            mir_emit(m, bf, ctx.cur_bb, (MirInst){
                .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
                .has_dst_path = 1, .dst_path = mir_path_index(a, mir_path_local(dbp), mir_sym_local(i_loc)),
                .has_src_path = 1, .src_path = mir_path_local(db0), .has_dst_overwrite = 1
            });
        }
        uint32_t one = new_temp(&ctx, i64_ty, line);
        mir_emit(m, bf, ctx.cur_bb, (MirInst){ .op = MIR_OP_CONST_INT, .line = line, .dst_local = one, .int_imm = 1 });
        uint32_t nxt = new_temp(&ctx, i64_ty, line);
        mir_emit(m, bf, ctx.cur_bb, (MirInst){
            .op = MIR_OP_WRAP_BINOP, .sub_op = MIR_BIN_ADD, .line = line, .dst_local = nxt,
            .has_src_path = 1, .src_path = mir_path_local(i_loc),
            .has_src2_path = 1, .src2_path = mir_path_local(one)
        });
        mir_emit(m, bf, ctx.cur_bb, (MirInst){
            .op = MIR_OP_STORE, .line = line, .dst_local = MIR_NO_LOCAL,
            .has_dst_path = 1, .dst_path = mir_path_local(i_loc),
            .has_src_path = 1, .src_path = mir_path_local(nxt), .has_dst_overwrite = 1
        });
        bf->blocks[ctx.cur_bb].term = (MirTerm){ .kind = MIR_TERM_BR, .line = line, .target = hdr };
        bf->blocks[done].term = (MirTerm){ .kind = MIR_TERM_RET, .line = line };
    }

    TorchKernelEntry *ent = arena_alloc(a, sizeof(*ent));
    ent->name = arena_strdup(a, fn->name);
    ent->fwd_name = arena_strdup(a, fwd_name);
    ent->bwd_name = arena_strdup(a, bwd_name);
    ent->is_f64 = (fty->kind == MIR_TY_F64);
    ent->arity = arity;
    ent->next = bm->torch_kernels;
    bm->torch_kernels = ent;
}
