#include "contract_check_internal.h"
#include <ctype.h>

/* ============================================================================
 * @induction(param) structural induction verifier for `proof fn` theorems over
 * finite, acyclic, recursive Whisky enums (e.g. `enum IntList { Nil, Cons(i64, owner<IntList>) }`).
 *
 * Soundness rules:
 *   1. Only permitted on `proof fn` declarations.
 *   2. Induction variable must be a parameter of an enum type.
 *   3. Every recursive `spec fn` / `math fn` referenced by the theorem must
 *      match on its first enum parameter, cover every constructor, and make
 *      recursive calls ONLY on direct proper self-typed subvalues (`rest`).
 *   4. For each base constructor (no self-typed fields), checks `!P[a := C(...)]`
 *      is UNSAT under Z3.
 *   5. For each inductive constructor (one or more self-typed fields `r_k`),
 *      assumes `P[a := r_k]` ONLY for those direct proper subvalues, and checks
 *      `!P[a := C(...)]` is UNSAT under Z3.
 *   6. Fails closed on missing constructors, non-structural recursion,
 *      unsupported expressions, or solver unknown/timeout/SAT.
 * ============================================================================ */

typedef enum {
    IND_INT = 0,
    IND_VAR,
    IND_CALL,
    IND_BINOP
} IndKind;

typedef struct IndExpr {
    IndKind kind;
    int64_t ival;
    const char *name;
    const char *op; /* "+", "-", "*", "==", "!=", "<", "<=", ">", ">=", "&&", "||" */
    struct IndExpr *args[8];
    uint32_t arg_cnt;
    struct IndExpr *lhs, *rhs;
} IndExpr;

typedef struct {
    const char *p;
    Arena *arena;
    char err[256];
    int failed;
} IndParser;

static void ind_ws(IndParser *ip) {
    while (*ip->p && isspace((unsigned char)*ip->p)) ip->p++;
}

static int ind_match(IndParser *ip, const char *tok) {
    ind_ws(ip);
    size_t n = strlen(tok);
    if (!strncmp(ip->p, tok, n)) {
        if (n == 1 && (tok[0] == '=' || tok[0] == '!' || tok[0] == '<' || tok[0] == '>' ||
                       tok[0] == '&' || tok[0] == '|') && ip->p[1] == '=')
            return 0;
        ip->p += n;
        return 1;
    }
    return 0;
}

static IndExpr *ind_parse_expr(IndParser *ip);

static IndExpr *ind_new(IndParser *ip, IndKind k) {
    IndExpr *e = arena_alloc(ip->arena, sizeof(*e));
    memset(e, 0, sizeof(*e));
    e->kind = k;
    return e;
}

static IndExpr *ind_parse_atom(IndParser *ip) {
    ind_ws(ip);
    if (ind_match(ip, "(")) {
        IndExpr *e = ind_parse_expr(ip);
        if (!e || !ind_match(ip, ")")) {
            if (!ip->failed) snprintf(ip->err, sizeof(ip->err), "expected ')' in induction expression");
            ip->failed = 1;
            return NULL;
        }
        return e;
    }
    if (isdigit((unsigned char)*ip->p)) {
        char *end = NULL;
        long long v = strtoll(ip->p, &end, 10);
        ip->p = end;
        IndExpr *e = ind_new(ip, IND_INT);
        e->ival = v;
        return e;
    }
    if (isalpha((unsigned char)*ip->p) || *ip->p == '_') {
        const char *s = ip->p;
        while (isalnum((unsigned char)*ip->p) || *ip->p == '_') ip->p++;
        size_t n = (size_t)(ip->p - s);
        char *nm = arena_alloc(ip->arena, n + 1);
        memcpy(nm, s, n);
        nm[n] = '\0';
        ind_ws(ip);
        if (*ip->p == '(') {
            ip->p++;
            IndExpr *c = ind_new(ip, IND_CALL);
            c->name = nm;
            ind_ws(ip);
            if (*ip->p != ')') {
                while (!ip->failed) {
                    if (c->arg_cnt >= 8u) {
                        snprintf(ip->err, sizeof(ip->err), "induction call exceeds 8 arguments");
                        ip->failed = 1;
                        return NULL;
                    }
                    c->args[c->arg_cnt++] = ind_parse_expr(ip);
                    ind_ws(ip);
                    if (*ip->p == ',') { ip->p++; continue; }
                    if (*ip->p == ')') break;
                    snprintf(ip->err, sizeof(ip->err), "expected ',' or ')' in induction call");
                    ip->failed = 1;
                    return NULL;
                }
            }
            if (!ip->failed) ip->p++;
            return c;
        }
        IndExpr *v = ind_new(ip, IND_VAR);
        v->name = nm;
        return v;
    }
    snprintf(ip->err, sizeof(ip->err), "unexpected token in induction expression near '%s'", ip->p);
    ip->failed = 1;
    return NULL;
}

static IndExpr *ind_parse_add(IndParser *ip) {
    IndExpr *l = ind_parse_atom(ip);
    while (l && !ip->failed) {
        const char *op = ind_match(ip, "+") ? "+" : (ind_match(ip, "-") ? "-" : (ind_match(ip, "*") ? "*" : NULL));
        if (!op) break;
        IndExpr *b = ind_new(ip, IND_BINOP);
        b->op = op; b->lhs = l; b->rhs = ind_parse_atom(ip);
        l = b;
    }
    return l;
}

static IndExpr *ind_parse_cmp(IndParser *ip) {
    IndExpr *l = ind_parse_add(ip);
    while (l && !ip->failed) {
        const char *op = NULL;
        if (ind_match(ip, "==")) op = "==";
        else if (ind_match(ip, "!=")) op = "!=";
        else if (ind_match(ip, "<=")) op = "<=";
        else if (ind_match(ip, ">=")) op = ">=";
        else if (ind_match(ip, "<")) op = "<";
        else if (ind_match(ip, ">")) op = ">";
        if (!op) break;
        IndExpr *b = ind_new(ip, IND_BINOP);
        b->op = op; b->lhs = l; b->rhs = ind_parse_add(ip);
        l = b;
    }
    return l;
}

static IndExpr *ind_parse_expr(IndParser *ip) {
    IndExpr *l = ind_parse_cmp(ip);
    while (l && !ip->failed) {
        const char *op = ind_match(ip, "&&") ? "&&" : (ind_match(ip, "||") ? "||" : NULL);
        if (!op) break;
        IndExpr *b = ind_new(ip, IND_BINOP);
        b->op = op; b->lhs = l; b->rhs = ind_parse_cmp(ip);
        l = b;
    }
    return l;
}

static const MirType *unwrap_rec_enum_type(const MirType *t) {
    if (!t) return NULL;
    if (t->kind == MIR_TY_OWNER || t->kind == MIR_TY_HEAP ||
        t->kind == MIR_TY_SHARED || t->kind == MIR_TY_VIEW_REF ||
        t->kind == MIR_TY_RAW_PTR)
        return t->inner;
    return t;
}

typedef struct {
    const char *variant_name;
    const char *binders[8];
    uint32_t binder_cnt;
    IndExpr *body;
} IndArm;

typedef struct {
    const MirFunc *fn;
    const MirEnum *en;
    const char *match_param;
    IndArm arms[16];
    uint32_t arm_cnt;
    int returns_enum;
} IndSpecDef;

static int parse_ind_match_spec(Arena *arena, const MirModule *mod, const MirFunc *sf,
                                const MirEnum *en, IndSpecDef *out, char *err, size_t err_cap) {
    memset(out, 0, sizeof(*out));
    out->fn = sf;
    out->en = en;
    const char *src = sf->spec_body_expr;
    if (!src || !src[0]) {
        snprintf(err, err_cap, "spec fn '%s' needs a match expression body for @induction", sf->name);
        return 0;
    }
    IndParser ip = { .p = src, .arena = arena };
    ind_ws(&ip);
    if (strncmp(ip.p, "match", 5) != 0 || isalnum((unsigned char)ip.p[5])) {
        snprintf(err, err_cap, "spec fn '%s' must begin with `match <param> { ... }` for @induction", sf->name);
        return 0;
    }
    ip.p += 5;
    ind_ws(&ip);
    const char *ps = ip.p;
    while (isalnum((unsigned char)*ip.p) || *ip.p == '_') ip.p++;
    size_t pl = (size_t)(ip.p - ps);
    char *mp = arena_alloc(arena, pl + 1);
    memcpy(mp, ps, pl); mp[pl] = '\0';
    out->match_param = mp;
    if (sf->param_count == 0 || !sf->params[0].name || strcmp(sf->params[0].name, mp) != 0) {
        snprintf(err, err_cap, "spec fn '%s' must match on its first enum parameter '%s'",
                 sf->name, sf->param_count ? sf->params[0].name : "?");
        return 0;
    }
    if (!ind_match(&ip, "{")) {
        snprintf(err, err_cap, "expected '{' in match body of '%s'", sf->name);
        return 0;
    }
    int covered[16] = {0};
    while (!ip.failed) {
        ind_ws(&ip);
        if (*ip.p == '}') { ip.p++; break; }
        if (out->arm_cnt >= 16u) {
            snprintf(err, err_cap, "too many match arms in '%s'", sf->name);
            return 0;
        }
        const char *vs = ip.p;
        while (isalnum((unsigned char)*ip.p) || *ip.p == '_') ip.p++;
        size_t vl = (size_t)(ip.p - vs);
        char *vn = arena_alloc(arena, vl + 1);
        memcpy(vn, vs, vl); vn[vl] = '\0';
        IndArm *arm = &out->arms[out->arm_cnt];
        arm->variant_name = vn;
        const MirEnumVariant *ev = mir_find_enum_variant(en, vn);
        if (!ev) {
            snprintf(err, err_cap, "unknown constructor '%s' in spec fn '%s'", vn, sf->name);
            return 0;
        }
        for (uint32_t vi = 0; vi < en->variant_count && vi < 16u; ++vi)
            if (!strcmp(en->variants[vi].name, vn)) covered[vi] = 1;
        ind_ws(&ip);
        if (*ip.p == '(') {
            ip.p++;
            while (!ip.failed) {
                ind_ws(&ip);
                if (*ip.p == ')') { ip.p++; break; }
                const char *bs = ip.p;
                while (isalnum((unsigned char)*ip.p) || *ip.p == '_') ip.p++;
                size_t bl = (size_t)(ip.p - bs);
                char *bn = arena_alloc(arena, bl + 1);
                memcpy(bn, bs, bl); bn[bl] = '\0';
                if (arm->binder_cnt < 8u) arm->binders[arm->binder_cnt++] = bn;
                ind_ws(&ip);
                if (*ip.p == ',') { ip.p++; continue; }
                if (*ip.p == ')') { ip.p++; break; }
                snprintf(err, err_cap, "expected ',' or ')' in pattern of '%s'", sf->name);
                return 0;
            }
        }
        if (arm->binder_cnt != ev->payload_count) {
            snprintf(err, err_cap, "constructor '%s' arity mismatch in spec fn '%s'", vn, sf->name);
            return 0;
        }
        if (!ind_match(&ip, "=>")) {
            snprintf(err, err_cap, "expected '=>' in match arm of '%s'", sf->name);
            return 0;
        }
        arm->body = ind_parse_expr(&ip);
        if (!arm->body || ip.failed) {
            snprintf(err, err_cap, "%s", ip.err[0] ? ip.err : "invalid arm body");
            return 0;
        }
        out->arm_cnt++;
        ind_match(&ip, ",");
    }
    for (uint32_t vi = 0; vi < en->variant_count && vi < 16u; ++vi) {
        if (!covered[vi]) {
            snprintf(err, err_cap, "non-exhaustive match in spec fn '%s': missing constructor '%s'",
                     sf->name, en->variants[vi].name);
            return 0;
        }
    }
    out->returns_enum = (sf->ret_type && unwrap_rec_enum_type(sf->ret_type)->kind == MIR_TY_ENUM &&
                         unwrap_rec_enum_type(sf->ret_type)->name &&
                         !strcmp(unwrap_rec_enum_type(sf->ret_type)->name, en->name));
    (void)mod;
    return 1;
}

/* Enforce strict structural recursion: any self-call inside a match arm may ONLY pass
 * a direct proper self-typed subvalue binder as argument 0. */
static int check_structural_rec_expr(const IndExpr *e, const char *self_name,
                                     const char *const *sub_binders, uint32_t sub_cnt,
                                     char *err, size_t err_cap) {
    if (!e) return 1;
    if (e->kind == IND_CALL) {
        if (e->name && !strcmp(e->name, self_name)) {
            int ok = (e->arg_cnt >= 1 && e->args[0] && e->args[0]->kind == IND_VAR);
            if (ok) {
                ok = 0;
                for (uint32_t i = 0; i < sub_cnt; ++i)
                    if (!strcmp(e->args[0]->name, sub_binders[i])) { ok = 1; break; }
            }
            if (!ok) {
                snprintf(err, err_cap,
                         "non-structural recursion in '%s': recursive call argument 0 must be a proper subvalue binder",
                         self_name);
                return 0;
            }
        }
        for (uint32_t i = 0; i < e->arg_cnt; ++i)
            if (!check_structural_rec_expr(e->args[i], self_name, sub_binders, sub_cnt, err, err_cap))
                return 0;
    } else if (e->kind == IND_BINOP) {
        return check_structural_rec_expr(e->lhs, self_name, sub_binders, sub_cnt, err, err_cap) &&
               check_structural_rec_expr(e->rhs, self_name, sub_binders, sub_cnt, err, err_cap);
    }
    return 1;
}

static void collect_ind_callees(const IndExpr *e, const MirModule *mod,
                                const char **out_names, uint32_t *cnt, uint32_t max) {
    if (!e) return;
    if (e->kind == IND_CALL && e->name) {
        const MirFunc *sf = mir_find_func(mod, e->name);
        if (sf && (sf->assurance.is_spec_fn || sf->assurance.is_math_fn)) {
            int dup = 0;
            for (uint32_t i = 0; i < *cnt; ++i)
                if (!strcmp(out_names[i], sf->name)) { dup = 1; break; }
            if (!dup && *cnt < max) out_names[(*cnt)++] = sf->name;
        }
        for (uint32_t i = 0; i < e->arg_cnt; ++i)
            collect_ind_callees(e->args[i], mod, out_names, cnt, max);
    } else if (e->kind == IND_BINOP) {
        collect_ind_callees(e->lhs, mod, out_names, cnt, max);
        collect_ind_callees(e->rhs, mod, out_names, cnt, max);
    }
}

static void emit_ind_expr_smt(FILE *f, const IndExpr *e, const MirEnum *en,
                              const char *const *bnames, const char *const *brepls, uint32_t bcnt) {
    if (!e) { fputs("0", f); return; }
    switch (e->kind) {
    case IND_INT:
        fprintf(f, "%lld", (long long)e->ival);
        break;
    case IND_VAR:
        for (uint32_t i = 0; i < bcnt; ++i) {
            if (!strcmp(e->name, bnames[i])) { fputs(brepls[i], f); return; }
        }
        if (mir_find_enum_variant(en, e->name))
            fprintf(f, "ctor_%s_%s", en->name, e->name);
        else
            fprintf(f, "v_%s", e->name);
        break;
    case IND_CALL: {
        const MirEnumVariant *ev = mir_find_enum_variant(en, e->name);
        if (ev) {
            if (e->arg_cnt == 0) fprintf(f, "ctor_%s_%s", en->name, e->name);
            else {
                fprintf(f, "(ctor_%s_%s", en->name, e->name);
                for (uint32_t i = 0; i < e->arg_cnt; ++i) {
                    fputc(' ', f);
                    emit_ind_expr_smt(f, e->args[i], en, bnames, brepls, bcnt);
                }
                fputc(')', f);
            }
        } else {
            if (e->arg_cnt == 0) fprintf(f, "fn_%s", e->name);
            else {
                fprintf(f, "(fn_%s", e->name);
                for (uint32_t i = 0; i < e->arg_cnt; ++i) {
                    fputc(' ', f);
                    emit_ind_expr_smt(f, e->args[i], en, bnames, brepls, bcnt);
                }
                fputc(')', f);
            }
        }
        break;
    }
    case IND_BINOP: {
        const char *sop = e->op;
        if (!strcmp(sop, "==")) sop = "=";
        else if (!strcmp(sop, "&&")) sop = "and";
        else if (!strcmp(sop, "||")) sop = "or";
        else if (!strcmp(sop, "!=")) {
            fputs("(not (= ", f);
            emit_ind_expr_smt(f, e->lhs, en, bnames, brepls, bcnt);
            fputc(' ', f);
            emit_ind_expr_smt(f, e->rhs, en, bnames, brepls, bcnt);
            fputs("))", f);
            return;
        }
        fprintf(f, "(%s ", sop);
        emit_ind_expr_smt(f, e->lhs, en, bnames, brepls, bcnt);
        fputc(' ', f);
        emit_ind_expr_smt(f, e->rhs, en, bnames, brepls, bcnt);
        fputc(')', f);
        break;
    }
    }
}

WkyContractStatus verify_induction_proof(Arena *arena, const MirModule *mod, MirFunc *fn,
                                         WkyContractDiag *diag_out,
                                         char *err_buf, size_t err_cap) {
    const char *iparam = fn->assurance.induction_param;
    if (!fn->assurance.is_proof_fn) {
        snprintf(err_buf, err_cap, "%s: @induction is only permitted on `proof fn` declarations", fn->name);
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "induction", iparam, NULL, err_buf);
        return WKY_CONTRACT_VIOLATED;
    }
    if (!fn->ensures_expr || !fn->ensures_expr[0]) {
        snprintf(err_buf, err_cap, "%s: @induction proof fn requires an `ensures` theorem", fn->name);
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "induction", iparam, NULL, err_buf);
        return WKY_CONTRACT_VIOLATED;
    }
    int pidx = -1;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (fn->params[pi].name && !strcmp(fn->params[pi].name, iparam)) {
            pidx = (int)pi;
            break;
        }
    }
    if (pidx < 0) {
        snprintf(err_buf, err_cap, "%s: @induction(%s) does not name a parameter of this proof fn",
                 fn->name, iparam);
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "induction", iparam, NULL, err_buf);
        return WKY_CONTRACT_VIOLATED;
    }
    const MirType *et = unwrap_rec_enum_type(fn->params[pidx].type);
    const MirEnum *en = (et && et->kind == MIR_TY_ENUM && et->name) ? mir_find_enum(mod, et->name) : NULL;
    if (!en || en->variant_count == 0) {
        snprintf(err_buf, err_cap, "%s: @induction(%s) requires an enum parameter type",
                 fn->name, iparam);
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "induction", iparam, NULL, err_buf);
        return WKY_CONTRACT_VIOLATED;
    }

    IndParser ep = { .p = fn->ensures_expr, .arena = arena };
    IndExpr *goal = ind_parse_expr(&ep);
    if (!goal || ep.failed) {
        snprintf(err_buf, err_cap, "%s: failed to parse @induction ensures: %s", fn->name, ep.err);
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "induction", fn->ensures_expr, NULL, err_buf);
        return WKY_CONTRACT_VIOLATED;
    }

    const char *spec_names[16];
    uint32_t spec_cnt = 0;
    collect_ind_callees(goal, mod, spec_names, &spec_cnt, 16u);
    IndSpecDef defs[16];
    for (uint32_t si = 0; si < spec_cnt; ++si) {
        const MirFunc *sf = mir_find_func(mod, spec_names[si]);
        if (!parse_ind_match_spec(arena, mod, sf, en, &defs[si], err_buf, err_cap)) {
            record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                 "induction", spec_names[si], NULL, err_buf);
            return WKY_CONTRACT_VIOLATED;
        }
        /* Validate every arm's structural recursion on direct proper subvalues only. */
        for (uint32_t ai = 0; ai < defs[si].arm_cnt; ++ai) {
            const MirEnumVariant *ev = mir_find_enum_variant(en, defs[si].arms[ai].variant_name);
            const char *subs[8];
            uint32_t sub_cnt = 0;
            for (uint32_t bi = 0; bi < ev->payload_count && bi < 8u; ++bi) {
                const MirType *ft = unwrap_rec_enum_type(ev->payload_types[bi]);
                if (ft && ft->kind == MIR_TY_ENUM && ft->name && !strcmp(ft->name, en->name))
                    subs[sub_cnt++] = defs[si].arms[ai].binders[bi];
            }
            if (!check_structural_rec_expr(defs[si].arms[ai].body, sf->name, subs, sub_cnt, err_buf, err_cap)) {
                record_contract_diag(arena, diag_out, mod, fn->name, sf->line, sf->col,
                                     "termination", sf->name, NULL, err_buf);
                return WKY_CONTRACT_VIOLATED;
            }
        }
    }

    /* Check each constructor case: base cases (no IH) and inductive cases (IH on direct subvalues ONLY). */
    for (uint32_t vi = 0; vi < en->variant_count; ++vi) {
        const MirEnumVariant *ev = &en->variants[vi];
        char *smt = NULL;
        size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) {
            snprintf(err_buf, err_cap, "open_memstream failed");
            return WKY_CONTRACT_SOLVER_ERROR;
        }
        fputs("(set-logic ALL)\n", f);
        fprintf(f, "(declare-datatype %s (", en->name);
        for (uint32_t cv = 0; cv < en->variant_count; ++cv) {
            const MirEnumVariant *cev = &en->variants[cv];
            fprintf(f, " (ctor_%s_%s", en->name, cev->name);
            for (uint32_t pi = 0; pi < cev->payload_count; ++pi) {
                const MirType *ft = unwrap_rec_enum_type(cev->payload_types[pi]);
                if (ft && ft->kind == MIR_TY_ENUM && ft->name && !strcmp(ft->name, en->name))
                    fprintf(f, " (sel_%s_%s_%u %s)", en->name, cev->name, pi, en->name);
                else
                    fprintf(f, " (sel_%s_%s_%u Int)", en->name, cev->name, pi);
            }
            fputc(')', f);
        }
        fputs("))\n", f);

        for (uint32_t si = 0; si < spec_cnt; ++si) {
            const IndSpecDef *d = &defs[si];
            fprintf(f, "(declare-fun fn_%s (", d->fn->name);
            for (uint32_t pi = 0; pi < d->fn->param_count; ++pi) {
                const MirType *pt = unwrap_rec_enum_type(d->fn->params[pi].type);
                fputs((pt && pt->kind == MIR_TY_ENUM && pt->name && !strcmp(pt->name, en->name))
                          ? en->name : "Int", f);
                if (pi + 1 < d->fn->param_count) fputc(' ', f);
            }
            fprintf(f, ") %s)\n", d->returns_enum ? en->name : "Int");
        }

        /* Declare proof fn parameters (other than the inducted parameter). */
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if ((int)pi == pidx) continue;
            const MirType *pt = unwrap_rec_enum_type(fn->params[pi].type);
            fprintf(f, "(declare-const v_%s %s)\n", fn->params[pi].name,
                    (pt && pt->kind == MIR_TY_ENUM && pt->name && !strcmp(pt->name, en->name))
                        ? en->name : "Int");
        }

        /* Declare Skolem payload variables for this constructor case. */
        const char *sk_names[8];
        const char *sk_syms[8];
        const char *rec_subs[8];
        uint32_t rec_cnt = 0;
        char ctor_term[512];
        size_t cpos = 0;
        cpos += (size_t)snprintf(ctor_term + cpos, sizeof(ctor_term) - cpos,
                                 ev->payload_count ? "(ctor_%s_%s" : "ctor_%s_%s",
                                 en->name, ev->name);
        for (uint32_t pi = 0; pi < ev->payload_count && pi < 8u; ++pi) {
            const MirType *ft = unwrap_rec_enum_type(ev->payload_types[pi]);
            int is_self = (ft && ft->kind == MIR_TY_ENUM && ft->name && !strcmp(ft->name, en->name));
            char snm[64];
            snprintf(snm, sizeof(snm), "ind_%s_%u", ev->name, pi);
            sk_names[pi] = arena_strdup(arena, snm);
            sk_syms[pi] = sk_names[pi];
            fprintf(f, "(declare-const %s %s)\n", sk_syms[pi], is_self ? en->name : "Int");
            cpos += (size_t)snprintf(ctor_term + cpos, sizeof(ctor_term) - cpos, " %s", sk_syms[pi]);
            if (is_self) rec_subs[rec_cnt++] = sk_syms[pi];
        }
        if (ev->payload_count)
            snprintf(ctor_term + cpos, sizeof(ctor_term) - cpos, ")");

        /* Emit quantified structural unfolding axioms for each referenced spec/math fn. */
        for (uint32_t si = 0; si < spec_cnt; ++si) {
            const IndSpecDef *d = &defs[si];
            for (uint32_t ai = 0; ai < d->arm_cnt; ++ai) {
                const IndArm *arm = &d->arms[ai];
                const MirEnumVariant *aev = mir_find_enum_variant(en, arm->variant_name);
                const char *bn[16], *br[16];
                uint32_t bc = 0;
                int has_q = (aev->payload_count > 0 || d->fn->param_count > 1);
                if (has_q) fputs("(assert (forall (", f);
                int qfirst = 1;
                for (uint32_t bi = 0; bi < aev->payload_count; ++bi) {
                    const MirType *ft = unwrap_rec_enum_type(aev->payload_types[bi]);
                    int is_s = (ft && ft->kind == MIR_TY_ENUM && ft->name && !strcmp(ft->name, en->name));
                    char qn[64];
                    snprintf(qn, sizeof(qn), "q_%u_%s", si, arm->binders[bi]);
                    bn[bc] = arm->binders[bi];
                    br[bc] = arena_strdup(arena, qn);
                    bc++;
                    if (!qfirst) fputc(' ', f);
                    qfirst = 0;
                    fprintf(f, "(%s %s)", qn, is_s ? en->name : "Int");
                }
                for (uint32_t pi = 1; pi < d->fn->param_count; ++pi) {
                    const MirType *pt = unwrap_rec_enum_type(d->fn->params[pi].type);
                    int is_s = (pt && pt->kind == MIR_TY_ENUM && pt->name && !strcmp(pt->name, en->name));
                    char qn[64];
                    snprintf(qn, sizeof(qn), "qp_%u_%u", si, pi);
                    bn[bc] = d->fn->params[pi].name;
                    br[bc] = arena_strdup(arena, qn);
                    bc++;
                    if (!qfirst) fputc(' ', f);
                    qfirst = 0;
                    fprintf(f, "(%s %s)", qn, is_s ? en->name : "Int");
                }
                if (has_q) fputs(") (= ", f);
                else fputs("(assert (= ", f);
                fprintf(f, "(fn_%s ", d->fn->name);
                if (aev->payload_count == 0) fprintf(f, "ctor_%s_%s", en->name, aev->name);
                else {
                    fprintf(f, "(ctor_%s_%s", en->name, aev->name);
                    for (uint32_t bi = 0; bi < aev->payload_count; ++bi)
                        fprintf(f, " %s", br[bi]);
                    fputc(')', f);
                }
                for (uint32_t pi = 1; pi < d->fn->param_count; ++pi)
                    fprintf(f, " %s", br[aev->payload_count + pi - 1]);
                fputs(") ", f);
                emit_ind_expr_smt(f, arm->body, en, bn, br, bc);
                fputs(has_q ? ")))\n" : "))\n", f);
            }
        }

        /* Assume IH(rest) strictly for each direct proper self-typed subvalue. */
        for (uint32_t ri = 0; ri < rec_cnt; ++ri) {
            const char *ih_n[1] = { iparam };
            const char *ih_r[1] = { rec_subs[ri] };
            fputs("(assert ", f);
            emit_ind_expr_smt(f, goal, en, ih_n, ih_r, 1);
            fputs(")\n", f);
        }

        /* Assert negation of goal at constructor term `ctor_term`. */
        const char *gn[1] = { iparam };
        const char *gr[1] = { ctor_term };
        fputs("(assert (not ", f);
        emit_ind_expr_smt(f, goal, en, gn, gr, 1);
        fputs("))\n(check-sat)\n", f);
        fclose(f);

        char zerr[256] = "";
        char ce[256] = "";
        WkyZ3Status zs = wky_z3_check_smt(smt, ce, sizeof(ce), zerr, sizeof(zerr));
        free(smt);
        if (zs != WKY_Z3_UNSAT) {
            snprintf(err_buf, err_cap,
                     "%s: @induction(%s) failed on constructor '%s.%s' (%s%s%s)",
                     fn->name, iparam, en->name, ev->name,
                     zs == WKY_Z3_SAT ? "counterexample" : "solver unresolved",
                     zerr[0] ? ": " : "", zerr);
            record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                 "induction", fn->ensures_expr, ce[0] ? ce : NULL, err_buf);
            fn->evidence.contracts = WKY_PROP_FAILED;
            fn->evidence.total = WKY_PROP_FAILED;
            return WKY_CONTRACT_VIOLATED;
        }
    }
    fn->evidence.contracts = WKY_PROP_VERIFIED;
    fn->evidence.total = WKY_PROP_VERIFIED;
    fn->evidence.no_abort = WKY_PROP_VERIFIED;
    return WKY_CONTRACT_OK;
}
