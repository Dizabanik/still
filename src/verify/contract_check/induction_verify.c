#include "contract_check_internal.h"
#include <ctype.h>

/* ============================================================================
 * @induction(param) verifier for `proof fn` theorems:
 *   1. Structural induction over finite, acyclic, recursive Whisky enums
 *      (including non-first enum parameters and arbitrary constructor arities).
 *   2. Mathematical induction over non-negative integers / Nat parameters
 *      (`math_int`, `u8..u128`, or `i8..i128` when `requires => param >= 0`).
 *
 * Soundness rules:
 *   - Only permitted on `proof fn` declarations.
 *   - Every recursive `spec fn` / `math fn` referenced by the theorem must
 *     terminate structurally:
 *       * Enum mode: exhaustive `match` on an enum parameter `match_pidx`,
 *         with self-calls passing ONLY a direct proper self-typed subvalue.
 *       * Nat mode: `if (p == 0) ... else ...` / `if (p <= 0) ... else ...` /
 *         `p == 0 ? ... : ...`, with zero self-calls in base branch and
 *         self-calls in step branch passing strictly `p - 1`.
 *   - Non-recursive `spec fn` / `math fn` helpers unfold directly.
 *   - Induction hypotheses are ALWAYS guarded by `requires` when present:
 *       `requires(sub) => P(sub)` (enum) or `requires(k) => P(k)` (Nat).
 *   - Division/modulo (`/` and `%`) require non-zero denominators checked
 *     under the exact hypothesis/case context.
 *   - Fails closed on missing constructors, non-structural recursion,
 *     shadowed binders, unsupported syntax, or solver SAT/unknown/error.
 * ============================================================================ */

typedef enum {
    IND_INT = 0,
    IND_BOOL,
    IND_VAR,
    IND_CALL,
    IND_UNOP,
    IND_BINOP,
    IND_ITE,
    IND_LET
} IndKind;

typedef struct IndExpr {
    IndKind kind;
    const char *num_str; /* exact unsigned decimal digits for IND_INT */
    int bval;            /* for IND_BOOL */
    const char *name;    /* var, callee, or let binder */
    const char *op;      /* "-", "!", "+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">=", "&&", "||" */
    struct IndExpr **args;
    uint32_t arg_cnt;
    uint32_t arg_cap;
    struct IndExpr *cond, *lhs, *rhs;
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

static int ind_match_kw(IndParser *ip, const char *kw) {
    ind_ws(ip);
    size_t n = strlen(kw);
    if (!strncmp(ip->p, kw, n) && !(isalnum((unsigned char)ip->p[n]) || ip->p[n] == '_')) {
        ip->p += n;
        return 1;
    }
    return 0;
}

static int ind_match(IndParser *ip, const char *tok) {
    ind_ws(ip);
    size_t n = strlen(tok);
    if (!strncmp(ip->p, tok, n)) {
        if (n == 1) {
            char nx = ip->p[1];
            if ((tok[0] == '=' || tok[0] == '!' || tok[0] == '<' || tok[0] == '>') && nx == '=')
                return 0;
            if (tok[0] == '=' && nx == '>')
                return 0;
            if (tok[0] == '&' && nx != '&')
                return 0;
            if (tok[0] == '|' && nx != '|')
                return 0;
            if (tok[0] == '-' && nx == '>')
                return 0;
        }
        ip->p += n;
        return 1;
    }
    return 0;
}

static IndExpr *ind_new(IndParser *ip, IndKind k) {
    IndExpr *e = arena_alloc(ip->arena, sizeof(*e));
    memset(e, 0, sizeof(*e));
    e->kind = k;
    return e;
}

static void ind_arg_push(IndParser *ip, IndExpr *call, IndExpr *arg) {
    if (call->arg_cnt == call->arg_cap) {
        uint32_t nc = call->arg_cap ? call->arg_cap * 2u : 4u;
        IndExpr **na = arena_alloc(ip->arena, sizeof(*na) * nc);
        if (call->arg_cnt) memcpy(na, call->args, sizeof(*na) * call->arg_cnt);
        call->args = na;
        call->arg_cap = nc;
    }
    call->args[call->arg_cnt++] = arg;
}

static char *ind_parse_ident(IndParser *ip) {
    ind_ws(ip);
    if (!(isalpha((unsigned char)*ip->p) || *ip->p == '_')) return NULL;
    const char *s = ip->p;
    while (isalnum((unsigned char)*ip->p) || *ip->p == '_') ip->p++;
    size_t n = (size_t)(ip->p - s);
    char *nm = arena_alloc(ip->arena, n + 1);
    memcpy(nm, s, n);
    nm[n] = '\0';
    return nm;
}

static IndExpr *ind_parse_expr(IndParser *ip);

static IndExpr *ind_parse_branch_body(IndParser *ip) {
    ind_ws(ip);
    if (ind_match(ip, "{")) {
        IndExpr *e = ind_parse_expr(ip);
        ind_match(ip, ";");
        if (!e || !ind_match(ip, "}")) {
            if (!ip->failed) snprintf(ip->err, sizeof(ip->err), "expected '}' in induction branch");
            ip->failed = 1;
            return NULL;
        }
        return e;
    }
    return ind_parse_expr(ip);
}

static IndExpr *ind_parse_atom(IndParser *ip) {
    ind_ws(ip);
    if (ind_match_kw(ip, "if")) {
        int paren = ind_match(ip, "(");
        IndExpr *c = ind_parse_expr(ip);
        if (paren && !ind_match(ip, ")")) {
            snprintf(ip->err, sizeof(ip->err), "expected ')' after if condition");
            ip->failed = 1;
            return NULL;
        }
        IndExpr *t = ind_parse_branch_body(ip);
        if (!ind_match_kw(ip, "else")) {
            snprintf(ip->err, sizeof(ip->err), "expected 'else' in induction if-expression");
            ip->failed = 1;
            return NULL;
        }
        IndExpr *f = ind_parse_branch_body(ip);
        if (!c || !t || !f || ip->failed) return NULL;
        IndExpr *n = ind_new(ip, IND_ITE);
        n->cond = c; n->lhs = t; n->rhs = f;
        return n;
    }
    if (ind_match_kw(ip, "let") || ind_match_kw(ip, "auto")) {
        char *bn = ind_parse_ident(ip);
        if (!bn || !ind_match(ip, "=")) {
            snprintf(ip->err, sizeof(ip->err), "expected 'let <name> = <expr>; <body>' in induction expression");
            ip->failed = 1;
            return NULL;
        }
        IndExpr *val = ind_parse_expr(ip);
        if (!val || !ind_match(ip, ";")) {
            if (!ip->failed) snprintf(ip->err, sizeof(ip->err), "expected ';' after let binding in induction expression");
            ip->failed = 1;
            return NULL;
        }
        IndExpr *body = ind_parse_expr(ip);
        if (!body || ip->failed) return NULL;
        IndExpr *n = ind_new(ip, IND_LET);
        n->name = bn; n->lhs = val; n->rhs = body;
        return n;
    }
    if (ind_match_kw(ip, "true")) {
        IndExpr *e = ind_new(ip, IND_BOOL);
        e->bval = 1;
        return e;
    }
    if (ind_match_kw(ip, "false")) {
        IndExpr *e = ind_new(ip, IND_BOOL);
        e->bval = 0;
        return e;
    }
    if (ind_match(ip, "(")) {
        /* Support optional integer casts like `(math_int)x` or `(i64)0`. */
        const char *save = ip->p;
        char *cast_nm = ind_parse_ident(ip);
        if (cast_nm && (!strcmp(cast_nm, "math_int") || !strcmp(cast_nm, "i8") || !strcmp(cast_nm, "u8") ||
                        !strcmp(cast_nm, "i16") || !strcmp(cast_nm, "u16") || !strcmp(cast_nm, "i32") ||
                        !strcmp(cast_nm, "u32") || !strcmp(cast_nm, "i64") || !strcmp(cast_nm, "u64") ||
                        !strcmp(cast_nm, "i128") || !strcmp(cast_nm, "u128") ||
                        !strcmp(cast_nm, "isize") || !strcmp(cast_nm, "usize"))) {
            if (ind_match(ip, ")")) {
                ind_ws(ip);
                if (isdigit((unsigned char)*ip->p) || isalpha((unsigned char)*ip->p) ||
                    *ip->p == '_' || *ip->p == '(' || *ip->p == '-' || *ip->p == '!') {
                    return ind_parse_atom(ip);
                }
            }
        }
        ip->p = save;
        IndExpr *e = ind_parse_expr(ip);
        if (!e || !ind_match(ip, ")")) {
            if (!ip->failed) snprintf(ip->err, sizeof(ip->err), "expected ')' in induction expression");
            ip->failed = 1;
            return NULL;
        }
        return e;
    }
    if (isdigit((unsigned char)*ip->p)) {
        const char *s = ip->p;
        char *buf = arena_alloc(ip->arena, 128);
        size_t len = 0;
        if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) {
            ip->p += 2;
            unsigned __int128 acc = 0;
            while (isxdigit((unsigned char)*ip->p) || *ip->p == '_') {
                if (*ip->p == '_') { ip->p++; continue; }
                unsigned d = (*ip->p >= '0' && *ip->p <= '9') ? (unsigned)(*ip->p - '0')
                           : (*ip->p >= 'a' && *ip->p <= 'f') ? (unsigned)(*ip->p - 'a' + 10)
                                                              : (unsigned)(*ip->p - 'A' + 10);
                if (acc > (~((unsigned __int128)0) - d) / 16u) {
                    snprintf(ip->err, sizeof(ip->err), "hex literal exceeds 128 bits in induction expression");
                    ip->failed = 1;
                    return NULL;
                }
                acc = acc * 16u + d;
                ip->p++;
            }
            if (acc == 0) { buf[len++] = '0'; }
            else {
                char tmp[64]; int ti = 0;
                while (acc > 0 && ti < 63) { tmp[ti++] = (char)('0' + (unsigned)(acc % 10u)); acc /= 10u; }
                while (ti > 0) buf[len++] = tmp[--ti];
            }
            buf[len] = '\0';
        } else {
            while (isdigit((unsigned char)*ip->p) || *ip->p == '_') {
                if (*ip->p == '_') { ip->p++; continue; }
                if (len + 1 < 128) buf[len++] = *ip->p;
                else {
                    char *nb = arena_alloc(ip->arena, len + 128);
                    memcpy(nb, buf, len);
                    buf = nb;
                    buf[len++] = *ip->p;
                }
                ip->p++;
            }
            /* Strip leading zeros while keeping a single "0". */
            size_t lz = 0;
            while (lz + 1 < len && buf[lz] == '0') lz++;
            if (lz) memmove(buf, buf + lz, len - lz), len -= lz;
            buf[len] = '\0';
        }
        /* Ignore optional integer suffix like u64/i128/u128. */
        if ((*ip->p == 'u' || *ip->p == 'i') && isdigit((unsigned char)ip->p[1])) {
            ip->p++;
            while (isdigit((unsigned char)*ip->p)) ip->p++;
        }
        IndExpr *e = ind_new(ip, IND_INT);
        e->num_str = buf;
        return e;
    }
    if (isalpha((unsigned char)*ip->p) || *ip->p == '_') {
        char *nm = ind_parse_ident(ip);
        ind_ws(ip);
        /* Skip optional explicit generic type args like `list_len<T>(rest)`. */
        if (*ip->p == '<') {
            const char *q = ip->p + 1;
            int depth = 1;
            while (*q && depth > 0) {
                if (*q == '<') depth++;
                else if (*q == '>') depth--;
                else if (!isalnum((unsigned char)*q) && *q != '_' && *q != ',' && !isspace((unsigned char)*q))
                    break;
                q++;
            }
            if (depth == 0) {
                const char *after = q;
                while (*after && isspace((unsigned char)*after)) after++;
                if (*after == '(') ip->p = after;
            }
        }
        if (*ip->p == '(') {
            ip->p++;
            IndExpr *c = ind_new(ip, IND_CALL);
            c->name = nm;
            ind_ws(ip);
            if (*ip->p != ')') {
                while (!ip->failed) {
                    IndExpr *arg = ind_parse_expr(ip);
                    if (!arg || ip->failed) return NULL;
                    ind_arg_push(ip, c, arg);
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

static IndExpr *ind_parse_unary(IndParser *ip) {
    ind_ws(ip);
    if (ind_match(ip, "-")) {
        IndExpr *a = ind_parse_unary(ip);
        if (!a || ip->failed) return NULL;
        IndExpr *u = ind_new(ip, IND_UNOP);
        u->op = "-"; u->lhs = a;
        return u;
    }
    if (ind_match(ip, "!")) {
        IndExpr *a = ind_parse_unary(ip);
        if (!a || ip->failed) return NULL;
        IndExpr *u = ind_new(ip, IND_UNOP);
        u->op = "!"; u->lhs = a;
        return u;
    }
    return ind_parse_atom(ip);
}

static IndExpr *ind_parse_mul(IndParser *ip) {
    IndExpr *l = ind_parse_unary(ip);
    while (l && !ip->failed) {
        const char *op = ind_match(ip, "*") ? "*" : (ind_match(ip, "/") ? "/" : (ind_match(ip, "%") ? "%" : NULL));
        if (!op) break;
        IndExpr *b = ind_new(ip, IND_BINOP);
        b->op = op; b->lhs = l; b->rhs = ind_parse_unary(ip);
        l = b;
    }
    return l;
}

static IndExpr *ind_parse_add(IndParser *ip) {
    IndExpr *l = ind_parse_mul(ip);
    while (l && !ip->failed) {
        const char *op = ind_match(ip, "+") ? "+" : (ind_match(ip, "-") ? "-" : NULL);
        if (!op) break;
        IndExpr *b = ind_new(ip, IND_BINOP);
        b->op = op; b->lhs = l; b->rhs = ind_parse_mul(ip);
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

static IndExpr *ind_parse_and(IndParser *ip) {
    IndExpr *l = ind_parse_cmp(ip);
    while (l && !ip->failed) {
        if (!ind_match(ip, "&&")) break;
        IndExpr *b = ind_new(ip, IND_BINOP);
        b->op = "&&"; b->lhs = l; b->rhs = ind_parse_cmp(ip);
        l = b;
    }
    return l;
}

static IndExpr *ind_parse_or(IndParser *ip) {
    IndExpr *l = ind_parse_and(ip);
    while (l && !ip->failed) {
        if (!ind_match(ip, "||")) break;
        IndExpr *b = ind_new(ip, IND_BINOP);
        b->op = "||"; b->lhs = l; b->rhs = ind_parse_and(ip);
        l = b;
    }
    return l;
}

static IndExpr *ind_parse_expr(IndParser *ip) {
    IndExpr *c = ind_parse_or(ip);
    if (!c || ip->failed) return c;
    if (ind_match(ip, "?")) {
        IndExpr *t = ind_parse_expr(ip);
        if (!t || !ind_match(ip, ":")) {
            if (!ip->failed) snprintf(ip->err, sizeof(ip->err), "expected ':' in ternary induction expression");
            ip->failed = 1;
            return NULL;
        }
        IndExpr *f = ind_parse_expr(ip);
        if (!f || ip->failed) return NULL;
        IndExpr *ite = ind_new(ip, IND_ITE);
        ite->cond = c; ite->lhs = t; ite->rhs = f;
        return ite;
    }
    return c;
}

static const MirType *unwrap_rec_enum_type(const MirType *t) {
    if (!t) return NULL;
    if (t->kind == MIR_TY_OWNER || t->kind == MIR_TY_HEAP ||
        t->kind == MIR_TY_SHARED || t->kind == MIR_TY_VIEW_REF ||
        t->kind == MIR_TY_RAW_PTR)
        return t->inner;
    return t;
}

static int ind_is_int_type(const MirType *t, int *is_unsigned_out) {
    if (!t) return 0;
    switch (t->kind) {
    case MIR_TY_U8: case MIR_TY_U16: case MIR_TY_U32: case MIR_TY_U64: case MIR_TY_U128:
        if (is_unsigned_out) *is_unsigned_out = 1;
        return 1;
    case MIR_TY_I8: case MIR_TY_I16: case MIR_TY_I32: case MIR_TY_I64: case MIR_TY_I128:
    case MIR_TY_MATH_INT:
        if (is_unsigned_out) *is_unsigned_out = 0;
        return 1;
    default:
        return 0;
    }
}

typedef struct {
    const char *variant_name;
    const char **binders;
    uint32_t binder_cnt;
    uint32_t binder_cap;
    IndExpr *body;
} IndArm;

typedef struct {
    const MirFunc *fn;
    const MirEnum *en;        /* non-NULL for enum-recursive specs */
    const char *match_param;
    uint32_t match_pidx;
    int is_nonrec;            /* 1 for pure non-recursive spec/math fn helper */
    IndExpr *simple_body;     /* for is_nonrec */
    IndArm *arms;
    uint32_t arm_cnt;
    uint32_t arm_cap;
    /* Nat-recursive specs: if (p == 0 || p <= 0) nat_base else nat_step */
    int is_nat_rec;
    IndExpr *nat_base;
    IndExpr *nat_step;
    int returns_enum;
} IndSpecDef;

static void ind_arm_binder_push(Arena *arena, IndArm *arm, const char *b) {
    if (arm->binder_cnt == arm->binder_cap) {
        uint32_t nc = arm->binder_cap ? arm->binder_cap * 2u : 4u;
        const char **nb = arena_alloc(arena, sizeof(*nb) * nc);
        if (arm->binder_cnt) memcpy(nb, arm->binders, sizeof(*nb) * arm->binder_cnt);
        arm->binders = nb;
        arm->binder_cap = nc;
    }
    arm->binders[arm->binder_cnt++] = b;
}

static IndArm *ind_def_arm_push(Arena *arena, IndSpecDef *def) {
    if (def->arm_cnt == def->arm_cap) {
        uint32_t nc = def->arm_cap ? def->arm_cap * 2u : 8u;
        IndArm *na = arena_alloc(arena, sizeof(*na) * nc);
        if (def->arm_cnt) memcpy(na, def->arms, sizeof(*na) * def->arm_cnt);
        def->arms = na;
        def->arm_cap = nc;
    }
    IndArm *a = &def->arms[def->arm_cnt++];
    memset(a, 0, sizeof(*a));
    return a;
}

static int ind_expr_calls_self(const IndExpr *e, const char *self_name) {
    if (!e) return 0;
    if (e->kind == IND_CALL) {
        if (e->name && !strcmp(e->name, self_name)) return 1;
        for (uint32_t i = 0; i < e->arg_cnt; ++i)
            if (ind_expr_calls_self(e->args[i], self_name)) return 1;
        return 0;
    }
    return ind_expr_calls_self(e->cond, self_name) ||
           ind_expr_calls_self(e->lhs, self_name) ||
           ind_expr_calls_self(e->rhs, self_name);
}

static int ind_is_zero_lit(const IndExpr *e) {
    return e && e->kind == IND_INT && e->num_str && !strcmp(e->num_str, "0");
}

static int ind_is_one_lit(const IndExpr *e) {
    return e && e->kind == IND_INT && e->num_str && !strcmp(e->num_str, "1");
}

static int ind_is_var_named(const IndExpr *e, const char *nm) {
    return e && e->kind == IND_VAR && e->name && !strcmp(e->name, nm);
}

static int ind_parse_enum_or_helper_spec(Arena *arena, const MirModule *mod, const MirFunc *sf,
                                         const MirEnum *en, IndSpecDef *out, char *err, size_t err_cap) {
    memset(out, 0, sizeof(*out));
    out->fn = sf;
    out->en = en;
    const char *src = sf->spec_body_expr;
    if (!src || !src[0]) {
        snprintf(err, err_cap, "spec fn '%s' needs a body expression for @induction", sf->name);
        return 0;
    }
    IndParser ip = { .p = src, .arena = arena };
    ind_ws(&ip);
    if (strncmp(ip.p, "match", 5) != 0 || isalnum((unsigned char)ip.p[5]) || ip.p[5] == '_') {
        IndExpr *body = ind_parse_expr(&ip);
        ind_ws(&ip);
        if (!body || ip.failed || *ip.p != '\0') {
            snprintf(err, err_cap, "spec fn '%s' body failed to parse for @induction: %s",
                     sf->name, ip.err[0] ? ip.err : "trailing tokens");
            return 0;
        }
        if (ind_expr_calls_self(body, sf->name)) {
            snprintf(err, err_cap, "recursive spec fn '%s' must begin with `match <param> { ... }` for enum @induction", sf->name);
            return 0;
        }
        out->is_nonrec = 1;
        out->simple_body = body;
        out->returns_enum = (en && sf->ret_type && unwrap_rec_enum_type(sf->ret_type)->kind == MIR_TY_ENUM &&
                             unwrap_rec_enum_type(sf->ret_type)->name &&
                             !strcmp(unwrap_rec_enum_type(sf->ret_type)->name, en->name));
        return 1;
    }
    ip.p += 5;
    char *mp = ind_parse_ident(&ip);
    if (!mp) {
        snprintf(err, err_cap, "expected parameter name after 'match' in spec fn '%s'", sf->name);
        return 0;
    }
    int found_pidx = -1;
    for (uint32_t pi = 0; pi < sf->param_count; ++pi) {
        if (sf->params[pi].name && !strcmp(sf->params[pi].name, mp)) {
            const MirType *pt = unwrap_rec_enum_type(sf->params[pi].type);
            if (en && pt && pt->kind == MIR_TY_ENUM && pt->name && !strcmp(pt->name, en->name)) {
                found_pidx = (int)pi;
                break;
            }
        }
    }
    if (found_pidx < 0) {
        snprintf(err, err_cap, "spec fn '%s' must match on a parameter of enum type '%s'",
                 sf->name, en ? en->name : "?");
        return 0;
    }
    out->match_param = mp;
    out->match_pidx = (uint32_t)found_pidx;
    if (!ind_match(&ip, "{")) {
        snprintf(err, err_cap, "expected '{' in match body of '%s'", sf->name);
        return 0;
    }
    unsigned char *covered = arena_alloc(arena, en->variant_count ? en->variant_count : 1);
    memset(covered, 0, en->variant_count ? en->variant_count : 1);
    while (!ip.failed) {
        ind_ws(&ip);
        if (*ip.p == '}') { ip.p++; break; }
        char *vn = ind_parse_ident(&ip);
        if (!vn) {
            snprintf(err, err_cap, "expected constructor name in match of '%s'", sf->name);
            return 0;
        }
        const MirEnumVariant *ev = mir_find_enum_variant(en, vn);
        if (!ev) {
            snprintf(err, err_cap, "unknown constructor '%s' in spec fn '%s'", vn, sf->name);
            return 0;
        }
        for (uint32_t vi = 0; vi < en->variant_count; ++vi)
            if (!strcmp(en->variants[vi].name, vn)) covered[vi] = 1;
        IndArm *arm = ind_def_arm_push(arena, out);
        arm->variant_name = vn;
        ind_ws(&ip);
        if (*ip.p == '(') {
            ip.p++;
            while (!ip.failed) {
                ind_ws(&ip);
                if (*ip.p == ')') { ip.p++; break; }
                char *bn = ind_parse_ident(&ip);
                if (!bn) {
                    snprintf(err, err_cap, "expected binder name in pattern of '%s'", sf->name);
                    return 0;
                }
                ind_arm_binder_push(arena, arm, bn);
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
        ind_match(&ip, ",");
    }
    for (uint32_t vi = 0; vi < en->variant_count; ++vi) {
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

static int ind_parse_nat_spec(Arena *arena, const MirFunc *sf, IndSpecDef *out, char *err, size_t err_cap) {
    memset(out, 0, sizeof(*out));
    out->fn = sf;
    const char *src = sf->spec_body_expr;
    if (!src || !src[0]) {
        snprintf(err, err_cap, "spec fn '%s' needs a body expression for Nat @induction", sf->name);
        return 0;
    }
    IndParser ip = { .p = src, .arena = arena };
    IndExpr *body = ind_parse_expr(&ip);
    ind_ws(&ip);
    if (!body || ip.failed || *ip.p != '\0') {
        snprintf(err, err_cap, "spec fn '%s' body failed to parse for Nat @induction: %s",
                 sf->name, ip.err[0] ? ip.err : "trailing tokens");
        return 0;
    }
    if (!ind_expr_calls_self(body, sf->name)) {
        out->is_nonrec = 1;
        out->simple_body = body;
        return 1;
    }
    if (body->kind != IND_ITE || !body->cond || body->cond->kind != IND_BINOP) {
        snprintf(err, err_cap,
                 "recursive spec fn '%s' must have form `if (n == 0) base else step` (or ternary) for Nat @induction",
                 sf->name);
        return 0;
    }
    const char *cop = body->cond->op;
    IndExpr *cl = body->cond->lhs, *cr = body->cond->rhs;
    int base_is_lhs = 0;
    int match_pidx = -1;
    const char *mp = NULL;
    if (!strcmp(cop, "==") || !strcmp(cop, "<=")) {
        if (cl->kind == IND_VAR && ind_is_zero_lit(cr)) { mp = cl->name; base_is_lhs = 1; }
        else if (!strcmp(cop, "==") && cr->kind == IND_VAR && ind_is_zero_lit(cl)) { mp = cr->name; base_is_lhs = 1; }
    } else if (!strcmp(cop, "!=") || !strcmp(cop, ">")) {
        if (cl->kind == IND_VAR && ind_is_zero_lit(cr)) { mp = cl->name; base_is_lhs = 0; }
        else if (!strcmp(cop, "!=") && cr->kind == IND_VAR && ind_is_zero_lit(cl)) { mp = cr->name; base_is_lhs = 0; }
    }
    if (mp) {
        for (uint32_t pi = 0; pi < sf->param_count; ++pi) {
            if (sf->params[pi].name && !strcmp(sf->params[pi].name, mp) &&
                ind_is_int_type(sf->params[pi].type, NULL)) {
                match_pidx = (int)pi;
                break;
            }
        }
    }
    if (match_pidx < 0) {
        snprintf(err, err_cap,
                 "recursive spec fn '%s' must test an integer parameter against 0 for Nat @induction",
                 sf->name);
        return 0;
    }
    out->is_nat_rec = 1;
    out->match_param = mp;
    out->match_pidx = (uint32_t)match_pidx;
    out->nat_base = base_is_lhs ? body->lhs : body->rhs;
    out->nat_step = base_is_lhs ? body->rhs : body->lhs;
    return 1;
}

static int check_structural_rec_expr(Arena *arena, const IndExpr *e, const char *self_name,
                                     uint32_t match_pidx,
                                     const char *const *sub_binders, uint32_t sub_cnt,
                                     char *err, size_t err_cap) {
    if (!e) return 1;
    if (e->kind == IND_LET) {
        if (!check_structural_rec_expr(arena, e->lhs, self_name, match_pidx, sub_binders, sub_cnt, err, err_cap))
            return 0;
        const char **nb = arena_alloc(arena, sizeof(*nb) * (sub_cnt ? sub_cnt : 1));
        uint32_t nc = 0;
        for (uint32_t i = 0; i < sub_cnt; ++i)
            if (strcmp(sub_binders[i], e->name) != 0) nb[nc++] = sub_binders[i];
        return check_structural_rec_expr(arena, e->rhs, self_name, match_pidx, nb, nc, err, err_cap);
    }
    if (e->kind == IND_CALL) {
        if (e->name && !strcmp(e->name, self_name)) {
            int ok = (e->arg_cnt > match_pidx && e->args[match_pidx] &&
                      e->args[match_pidx]->kind == IND_VAR);
            if (ok) {
                ok = 0;
                for (uint32_t i = 0; i < sub_cnt; ++i)
                    if (!strcmp(e->args[match_pidx]->name, sub_binders[i])) { ok = 1; break; }
            }
            if (!ok) {
                snprintf(err, err_cap,
                         "non-structural recursion in '%s': recursive call argument %u must be a proper subvalue binder",
                         self_name, match_pidx);
                return 0;
            }
        }
        for (uint32_t i = 0; i < e->arg_cnt; ++i)
            if (!check_structural_rec_expr(arena, e->args[i], self_name, match_pidx, sub_binders, sub_cnt, err, err_cap))
                return 0;
        return 1;
    }
    return check_structural_rec_expr(arena, e->cond, self_name, match_pidx, sub_binders, sub_cnt, err, err_cap) &&
           check_structural_rec_expr(arena, e->lhs, self_name, match_pidx, sub_binders, sub_cnt, err, err_cap) &&
           check_structural_rec_expr(arena, e->rhs, self_name, match_pidx, sub_binders, sub_cnt, err, err_cap);
}

static int check_nat_rec_expr(const IndExpr *e, const char *self_name,
                              const char *match_param, uint32_t match_pidx, int shadowed,
                              char *err, size_t err_cap) {
    if (!e) return 1;
    if (e->kind == IND_LET) {
        if (!check_nat_rec_expr(e->lhs, self_name, match_param, match_pidx, shadowed, err, err_cap))
            return 0;
        int sh = shadowed || (e->name && !strcmp(e->name, match_param));
        return check_nat_rec_expr(e->rhs, self_name, match_param, match_pidx, sh, err, err_cap);
    }
    if (e->kind == IND_CALL) {
        if (e->name && !strcmp(e->name, self_name)) {
            int ok = !shadowed && e->arg_cnt > match_pidx && e->args[match_pidx] &&
                     e->args[match_pidx]->kind == IND_BINOP &&
                     !strcmp(e->args[match_pidx]->op, "-") &&
                     ind_is_var_named(e->args[match_pidx]->lhs, match_param) &&
                     ind_is_one_lit(e->args[match_pidx]->rhs);
            if (!ok) {
                snprintf(err, err_cap,
                         "non-structural Nat recursion in '%s': recursive call argument %u must be `%s - 1`",
                         self_name, match_pidx, match_param);
                return 0;
            }
        }
        for (uint32_t i = 0; i < e->arg_cnt; ++i)
            if (!check_nat_rec_expr(e->args[i], self_name, match_param, match_pidx, shadowed, err, err_cap))
                return 0;
        return 1;
    }
    return check_nat_rec_expr(e->cond, self_name, match_param, match_pidx, shadowed, err, err_cap) &&
           check_nat_rec_expr(e->lhs, self_name, match_param, match_pidx, shadowed, err, err_cap) &&
           check_nat_rec_expr(e->rhs, self_name, match_param, match_pidx, shadowed, err, err_cap);
}

typedef struct {
    const char **names;
    uint32_t count;
    uint32_t cap;
} IndNameVec;

static void ind_collect_callees(Arena *arena, const IndExpr *e, const MirModule *mod, IndNameVec *out) {
    if (!e) return;
    if (e->kind == IND_CALL && e->name) {
        const MirFunc *sf = mir_find_func(mod, e->name);
        if (sf && (sf->assurance.is_spec_fn || sf->assurance.is_math_fn)) {
            int dup = 0;
            for (uint32_t i = 0; i < out->count; ++i)
                if (!strcmp(out->names[i], sf->name)) { dup = 1; break; }
            if (!dup) {
                if (out->count == out->cap) {
                    uint32_t nc = out->cap ? out->cap * 2u : 8u;
                    const char **nn = arena_alloc(arena, sizeof(*nn) * nc);
                    if (out->count) memcpy(nn, out->names, sizeof(*nn) * out->count);
                    out->names = nn;
                    out->cap = nc;
                }
                out->names[out->count++] = sf->name;
            }
        }
        for (uint32_t i = 0; i < e->arg_cnt; ++i)
            ind_collect_callees(arena, e->args[i], mod, out);
        return;
    }
    ind_collect_callees(arena, e->cond, mod, out);
    ind_collect_callees(arena, e->lhs, mod, out);
    ind_collect_callees(arena, e->rhs, mod, out);
}

static void emit_ind_expr_smt(FILE *f, const IndExpr *e, const MirEnum *en,
                              const char *const *bnames, const char *const *brepls, uint32_t bcnt) {
    if (!e) { fputs("0", f); return; }
    switch (e->kind) {
    case IND_INT:
        fputs(e->num_str ? e->num_str : "0", f);
        break;
    case IND_BOOL:
        fputs(e->bval ? "true" : "false", f);
        break;
    case IND_VAR:
        for (uint32_t i = bcnt; i > 0; --i) {
            if (!strcmp(e->name, bnames[i - 1])) { fputs(brepls[i - 1], f); return; }
        }
        if (en && mir_find_enum_variant(en, e->name))
            fprintf(f, "ctor_%s_%s", en->name, e->name);
        else
            fprintf(f, "v_%s", e->name);
        break;
    case IND_CALL: {
        const MirEnumVariant *ev = en ? mir_find_enum_variant(en, e->name) : NULL;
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
    case IND_UNOP:
        fprintf(f, "(%s ", !strcmp(e->op, "!") ? "not" : "-");
        emit_ind_expr_smt(f, e->lhs, en, bnames, brepls, bcnt);
        fputc(')', f);
        break;
    case IND_ITE:
        fputs("(ite ", f);
        emit_ind_expr_smt(f, e->cond, en, bnames, brepls, bcnt);
        fputc(' ', f);
        emit_ind_expr_smt(f, e->lhs, en, bnames, brepls, bcnt);
        fputc(' ', f);
        emit_ind_expr_smt(f, e->rhs, en, bnames, brepls, bcnt);
        fputc(')', f);
        break;
    case IND_LET: {
        char lnm[128];
        snprintf(lnm, sizeof(lnm), "let_%u_%s", bcnt, e->name);
        fprintf(f, "(let ((%s ", lnm);
        emit_ind_expr_smt(f, e->lhs, en, bnames, brepls, bcnt);
        fputs(")) ", f);
        const char **nb = malloc(sizeof(*nb) * ((size_t)bcnt + 1u));
        const char **nr = malloc(sizeof(*nr) * ((size_t)bcnt + 1u));
        if (nb && nr) {
            if (bcnt) {
                memcpy(nb, bnames, sizeof(*nb) * bcnt);
                memcpy(nr, brepls, sizeof(*nr) * bcnt);
            }
            nb[bcnt] = e->name;
            nr[bcnt] = lnm;
            emit_ind_expr_smt(f, e->rhs, en, nb, nr, bcnt + 1u);
        }
        free(nb); free(nr);
        fputc(')', f);
        break;
    }
    case IND_BINOP: {
        const char *sop = e->op;
        if (!strcmp(sop, "==")) sop = "=";
        else if (!strcmp(sop, "&&")) sop = "and";
        else if (!strcmp(sop, "||")) sop = "or";
        else if (!strcmp(sop, "/")) sop = "div";
        else if (!strcmp(sop, "%")) sop = "mod";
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

static int ind_expr_has_div_mod(const IndExpr *e) {
    if (!e) return 0;
    if (e->kind == IND_BINOP && (!strcmp(e->op, "/") || !strcmp(e->op, "%"))) return 1;
    for (uint32_t i = 0; i < e->arg_cnt; ++i)
        if (ind_expr_has_div_mod(e->args[i])) return 1;
    return ind_expr_has_div_mod(e->cond) || ind_expr_has_div_mod(e->lhs) || ind_expr_has_div_mod(e->rhs);
}

static void ind_emit_div_nz_conj(FILE *f, const IndExpr *e, const MirEnum *en,
                                 const char *const *bnames, const char *const *brepls, uint32_t bcnt) {
    if (!e) return;
    if (e->kind == IND_BINOP && (!strcmp(e->op, "/") || !strcmp(e->op, "%"))) {
        fputs(" (not (= ", f);
        emit_ind_expr_smt(f, e->rhs, en, bnames, brepls, bcnt);
        fputs(" 0))", f);
    }
    if (e->kind == IND_ITE) {
        ind_emit_div_nz_conj(f, e->cond, en, bnames, brepls, bcnt);
        if (ind_expr_has_div_mod(e->lhs)) {
            fputs(" (=> ", f);
            emit_ind_expr_smt(f, e->cond, en, bnames, brepls, bcnt);
            fputs(" (and true", f);
            ind_emit_div_nz_conj(f, e->lhs, en, bnames, brepls, bcnt);
            fputs("))", f);
        }
        if (ind_expr_has_div_mod(e->rhs)) {
            fputs(" (=> (not ", f);
            emit_ind_expr_smt(f, e->cond, en, bnames, brepls, bcnt);
            fputs(") (and true", f);
            ind_emit_div_nz_conj(f, e->rhs, en, bnames, brepls, bcnt);
            fputs("))", f);
        }
        return;
    }
    for (uint32_t i = 0; i < e->arg_cnt; ++i)
        ind_emit_div_nz_conj(f, e->args[i], en, bnames, brepls, bcnt);
    ind_emit_div_nz_conj(f, e->cond, en, bnames, brepls, bcnt);
    ind_emit_div_nz_conj(f, e->lhs, en, bnames, brepls, bcnt);
    ind_emit_div_nz_conj(f, e->rhs, en, bnames, brepls, bcnt);
}

static const char *ind_sort_for_type(Arena *arena, const MirEnum *en, const MirType *t) {
    if (en) {
        const MirType *u = unwrap_rec_enum_type(t);
        if (u && u->kind == MIR_TY_ENUM && u->name && !strcmp(u->name, en->name))
            return en->name;
        if (t && t->kind == MIR_TY_STRUCT && t->name && en->type_param_count > 0) {
            for (uint32_t k = 0; k < en->type_param_count; ++k) {
                if (en->type_params[k] && !strcmp(t->name, en->type_params[k])) {
                    char buf[96];
                    snprintf(buf, sizeof(buf), "sort_%s", en->type_params[k]);
                    return arena_strdup(arena, buf);
                }
            }
        }
    }
    if (t && t->kind == MIR_TY_BOOL) return "Bool";
    return "Int";
}

static WkyContractStatus ind_run_queries(Arena *arena, const MirModule *mod, MirFunc *fn,
                                         const char *iparam,
                                         char **case_smts, const size_t *case_lens,
                                         const char **case_labels, uint32_t case_cnt,
                                         int *cpc_pin_verified,
                                         WkyContractDiag *diag_out,
                                         char *err_buf, size_t err_cap) {
    char *all = NULL;
    size_t asz = 0;
    FILE *af = open_memstream(&all, &asz);
    if (af) {
        for (uint32_t vi = 0; vi < case_cnt; ++vi) {
            fprintf(af, ";;CASE %u %s\n", vi, case_labels[vi]);
            fwrite(case_smts[vi], 1, case_lens[vi], af);
        }
        fclose(af);
        still_sha256_hex((const unsigned char *)all, asz, fn->proof_digest);
        free(all);
    }

    if (mod->strict_cert) {
        if (cpc_pin_verified && !*cpc_pin_verified) {
            char sig_path[1280], root_h[65] = "", tree_h[65] = "", pin_err[512] = "";
            if (!wky_cpc_find_sig_path(NULL, sig_path, sizeof(sig_path))) {
                snprintf(err_buf, err_cap, "%s: --strict-cert failed: Cpc.eo not found for @induction", fn->name);
                fn->evidence.contracts = WKY_PROP_UNRESOLVED;
                fn->evidence.total = WKY_PROP_UNRESOLVED;
                return WKY_CONTRACT_SOLVER_ERROR;
            }
            if (!wky_cpc_verify_sig_pin(sig_path, root_h, tree_h, pin_err, sizeof(pin_err))) {
                snprintf(err_buf, err_cap, "%s: --strict-cert Cpc.eo pin failed: %s", fn->name, pin_err);
                fn->evidence.contracts = WKY_PROP_UNRESOLVED;
                fn->evidence.total = WKY_PROP_UNRESOLVED;
                return WKY_CONTRACT_SOLVER_ERROR;
            }
            *cpc_pin_verified = 1;
        }
        WkyCpcBatchItem *batch = calloc(case_cnt, sizeof(*batch));
        if (!batch) {
            snprintf(err_buf, err_cap, "OOM allocating CPC batch for @induction");
            return WKY_CONTRACT_SOLVER_ERROR;
        }
        for (uint32_t vi = 0; vi < case_cnt; ++vi)
            batch[vi].smt_source = case_smts[vi];
        wky_cvc5_cpc_prove_batch(batch, case_cnt, NULL, 1);
        for (uint32_t vi = 0; vi < case_cnt; ++vi) {
            if (batch[vi].status == WKY_ALETHE_OK) continue;
            if (batch[vi].status == WKY_ALETHE_SAT) {
                char ce[256] = "", zerr[256] = "";
                (void)wky_z3_check_smt(case_smts[vi], ce, sizeof(ce), zerr, sizeof(zerr));
                snprintf(err_buf, err_cap,
                         "%s: @induction(%s) failed on '%s' (counterexample)",
                         fn->name, iparam, case_labels[vi]);
                record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                     "induction", fn->ensures_expr, ce[0] ? ce : NULL, err_buf);
                free(batch);
                fn->evidence.contracts = WKY_PROP_FAILED;
                fn->evidence.total = WKY_PROP_FAILED;
                return WKY_CONTRACT_VIOLATED;
            }
            snprintf(err_buf, err_cap,
                     "%s: --strict-cert @induction(%s) cvc5 CPC->Ethos check failed on '%s': %s",
                     fn->name, iparam, case_labels[vi], batch[vi].err);
            record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                 "solver", err_buf, NULL,
                                 "ensure cvc5 1.5.0, ethos 0.3.0, and pinned Cpc.eo are intact");
            free(batch);
            fn->evidence.contracts = WKY_PROP_UNRESOLVED;
            fn->evidence.total = WKY_PROP_UNRESOLVED;
            return WKY_CONTRACT_SOLVER_ERROR;
        }
        free(batch);
    } else {
        for (uint32_t vi = 0; vi < case_cnt; ++vi) {
            char zerr[256] = "", ce[256] = "";
            WkyZ3Status zs = wky_z3_check_smt(case_smts[vi], ce, sizeof(ce), zerr, sizeof(zerr));
            if (zs != WKY_Z3_UNSAT) {
                int is_sat = (zs == WKY_Z3_SAT);
                snprintf(err_buf, err_cap,
                         "%s: @induction(%s) failed on '%s' (%s%s%s)",
                         fn->name, iparam, case_labels[vi],
                         is_sat ? "counterexample" : "solver unresolved",
                         zerr[0] ? ": " : "", zerr);
                record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                     "induction", fn->ensures_expr, ce[0] ? ce : NULL, err_buf);
                fn->evidence.contracts = is_sat ? WKY_PROP_FAILED : WKY_PROP_UNRESOLVED;
                fn->evidence.total = is_sat ? WKY_PROP_FAILED : WKY_PROP_UNRESOLVED;
                return is_sat ? WKY_CONTRACT_VIOLATED : WKY_CONTRACT_SOLVER_ERROR;
            }
        }
    }
    fn->evidence.contracts = WKY_PROP_VERIFIED;
    fn->evidence.total = WKY_PROP_VERIFIED;
    fn->evidence.no_abort = WKY_PROP_VERIFIED;
    return WKY_CONTRACT_OK;
}

static void ind_emit_spec_decls_and_axioms(Arena *arena, FILE *f, const MirEnum *en,
                                           const IndSpecDef *defs, uint32_t spec_cnt) {
    for (uint32_t si = 0; si < spec_cnt; ++si) {
        const IndSpecDef *d = &defs[si];
        fprintf(f, "(declare-fun fn_%s (", d->fn->name);
        for (uint32_t pi = 0; pi < d->fn->param_count; ++pi) {
            fputs(ind_sort_for_type(arena, en, d->fn->params[pi].type), f);
            if (pi + 1 < d->fn->param_count) fputc(' ', f);
        }
        fprintf(f, ") %s)\n", d->returns_enum ? en->name : ind_sort_for_type(arena, en, d->fn->ret_type));
    }
    for (uint32_t si = 0; si < spec_cnt; ++si) {
        const IndSpecDef *d = &defs[si];
        if (d->is_nonrec) {
            uint32_t pc = d->fn->param_count;
            const char **bn = pc ? arena_alloc(arena, sizeof(*bn) * pc) : NULL;
            const char **br = pc ? arena_alloc(arena, sizeof(*br) * pc) : NULL;
            if (pc) fputs("(assert (forall (", f);
            for (uint32_t pi = 0; pi < pc; ++pi) {
                char qn[96];
                snprintf(qn, sizeof(qn), "qn_%u_%u", si, pi);
                bn[pi] = d->fn->params[pi].name;
                br[pi] = arena_strdup(arena, qn);
                if (pi) fputc(' ', f);
                fprintf(f, "(%s %s)", qn, ind_sort_for_type(arena, en, d->fn->params[pi].type));
            }
            fputs(pc ? ") (= (fn_" : "(assert (= fn_", f);
            fputs(d->fn->name, f);
            for (uint32_t pi = 0; pi < pc; ++pi) fprintf(f, " %s", br[pi]);
            if (pc) fputs(") ", f);
            else fputs(" ", f);
            emit_ind_expr_smt(f, d->simple_body, en, bn, br, pc);
            fputs(pc ? ")))\n" : "))\n", f);
            continue;
        }
        if (d->is_nat_rec) {
            uint32_t pc = d->fn->param_count;
            const char **bn = pc ? arena_alloc(arena, sizeof(*bn) * pc) : NULL;
            const char **br = pc ? arena_alloc(arena, sizeof(*br) * pc) : NULL;
            /* Base axiom: fn_s(... 0 ...) == base */
            int qcnt_b = 0;
            for (uint32_t pi = 0; pi < pc; ++pi) {
                if (pi == d->match_pidx) { bn[pi] = d->fn->params[pi].name; br[pi] = "0"; continue; }
                char qn[96];
                snprintf(qn, sizeof(qn), "qnb_%u_%u", si, pi);
                bn[pi] = d->fn->params[pi].name;
                br[pi] = arena_strdup(arena, qn);
                qcnt_b++;
            }
            if (qcnt_b) {
                fputs("(assert (forall (", f);
                int first = 1;
                for (uint32_t pi = 0; pi < pc; ++pi) {
                    if (pi == d->match_pidx) continue;
                    if (!first) fputc(' ', f);
                    first = 0;
                    fprintf(f, "(%s %s)", br[pi], ind_sort_for_type(arena, en, d->fn->params[pi].type));
                }
                fputs(") (= ", f);
            } else {
                fputs("(assert (= ", f);
            }
            fprintf(f, "(fn_%s", d->fn->name);
            for (uint32_t pi = 0; pi < pc; ++pi) fprintf(f, " %s", br[pi]);
            fputs(") ", f);
            emit_ind_expr_smt(f, d->nat_base, en, bn, br, pc);
            fputs(qcnt_b ? ")))\n" : "))\n", f);

            /* Step axiom: forall q > 0, fn_s(... q ...) == step */
            fputs("(assert (forall (", f);
            for (uint32_t pi = 0; pi < pc; ++pi) {
                char qn[96];
                snprintf(qn, sizeof(qn), "qns_%u_%u", si, pi);
                bn[pi] = d->fn->params[pi].name;
                br[pi] = arena_strdup(arena, qn);
                if (pi) fputc(' ', f);
                fprintf(f, "(%s %s)", qn, ind_sort_for_type(arena, en, d->fn->params[pi].type));
            }
            fprintf(f, ") (=> (> %s 0) (= (fn_%s", br[d->match_pidx], d->fn->name);
            for (uint32_t pi = 0; pi < pc; ++pi) fprintf(f, " %s", br[pi]);
            fputs(") ", f);
            emit_ind_expr_smt(f, d->nat_step, en, bn, br, pc);
            fputs("))))\n", f);
            continue;
        }
        /* Enum recursive match axioms (supports match on ANY param `d->match_pidx`!). */
        for (uint32_t ai = 0; ai < d->arm_cnt; ++ai) {
            const IndArm *arm = &d->arms[ai];
            const MirEnumVariant *aev = mir_find_enum_variant(en, arm->variant_name);
            uint32_t max_b = aev->payload_count + d->fn->param_count;
            const char **bn = max_b ? arena_alloc(arena, sizeof(*bn) * max_b) : NULL;
            const char **br = max_b ? arena_alloc(arena, sizeof(*br) * max_b) : NULL;
            uint32_t bc = 0;
            int has_q = (aev->payload_count > 0 || d->fn->param_count > 1);
            if (has_q) fputs("(assert (forall (", f);
            int qfirst = 1;
            for (uint32_t bi = 0; bi < aev->payload_count; ++bi) {
                char qn[96];
                snprintf(qn, sizeof(qn), "q_%u_%u_%s", si, ai, arm->binders[bi]);
                bn[bc] = arm->binders[bi];
                br[bc] = arena_strdup(arena, qn);
                bc++;
                if (!qfirst) fputc(' ', f);
                qfirst = 0;
                fprintf(f, "(%s %s)", qn, ind_sort_for_type(arena, en, aev->payload_types[bi]));
            }
            const char **param_syms = d->fn->param_count ? arena_alloc(arena, sizeof(*param_syms) * d->fn->param_count) : NULL;
            for (uint32_t pi = 0; pi < d->fn->param_count; ++pi) {
                if (pi == d->match_pidx) { param_syms[pi] = NULL; continue; }
                char qn[96];
                snprintf(qn, sizeof(qn), "qp_%u_%u_%u", si, ai, pi);
                bn[bc] = d->fn->params[pi].name;
                br[bc] = arena_strdup(arena, qn);
                param_syms[pi] = br[bc];
                bc++;
                if (!qfirst) fputc(' ', f);
                qfirst = 0;
                fprintf(f, "(%s %s)", qn, ind_sort_for_type(arena, en, d->fn->params[pi].type));
            }
            if (has_q) fputs(") (= ", f);
            else fputs("(assert (= ", f);
            fprintf(f, "(fn_%s", d->fn->name);
            for (uint32_t pi = 0; pi < d->fn->param_count; ++pi) {
                if (pi == d->match_pidx) {
                    if (aev->payload_count == 0) fprintf(f, " ctor_%s_%s", en->name, aev->name);
                    else {
                        fprintf(f, " (ctor_%s_%s", en->name, aev->name);
                        for (uint32_t bi = 0; bi < aev->payload_count; ++bi)
                            fprintf(f, " %s", br[bi]);
                        fputc(')', f);
                    }
                } else {
                    fprintf(f, " %s", param_syms[pi]);
                }
            }
            fputs(") ", f);
            emit_ind_expr_smt(f, arm->body, en, bn, br, bc);
            fputs(has_q ? ")))\n" : "))\n", f);
        }
    }
}

static void ind_collect_transitive_specs(Arena *arena, const MirModule *mod,
                                         IndExpr *goal, IndExpr *req,
                                         IndNameVec *spec_names) {
    ind_collect_callees(arena, goal, mod, spec_names);
    if (req) ind_collect_callees(arena, req, mod, spec_names);
    for (uint32_t i = 0; i < spec_names->count; ++i) {
        const MirFunc *sf = mir_find_func(mod, spec_names->names[i]);
        if (!sf || !sf->spec_body_expr) continue;
        IndParser tp = { .p = sf->spec_body_expr, .arena = arena };
        ind_ws(&tp);
        if (!strncmp(tp.p, "match", 5) && !isalnum((unsigned char)tp.p[5]) && tp.p[5] != '_') continue;
        IndExpr *b = ind_parse_expr(&tp);
        if (b && !tp.failed) ind_collect_callees(arena, b, mod, spec_names);
    }
}

static WkyContractStatus verify_nat_induction(Arena *arena, const MirModule *mod, MirFunc *fn,
                                              int pidx, int is_unsigned,
                                              IndExpr *goal, IndExpr *req,
                                              int *cpc_pin_verified,
                                              WkyContractDiag *diag_out,
                                              char *err_buf, size_t err_cap) {
    const char *iparam = fn->assurance.induction_param;
    if (!is_unsigned && !req) {
        snprintf(err_buf, err_cap,
                 "%s: @induction(%s) on signed/math_int parameter requires a precondition proving `%s >= 0`",
                 fn->name, iparam, iparam);
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "induction", iparam, NULL, err_buf);
        return WKY_CONTRACT_VIOLATED;
    }

    IndNameVec spec_names = {0};
    ind_collect_transitive_specs(arena, mod, goal, req, &spec_names);
    IndSpecDef *defs = spec_names.count ? arena_alloc(arena, sizeof(*defs) * spec_names.count) : NULL;
    for (uint32_t si = 0; si < spec_names.count; ++si) {
        const MirFunc *sf = mir_find_func(mod, spec_names.names[si]);
        if (!ind_parse_nat_spec(arena, sf, &defs[si], err_buf, err_cap)) {
            record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                 "induction", spec_names.names[si], NULL, err_buf);
            return WKY_CONTRACT_VIOLATED;
        }
        if (defs[si].is_nat_rec) {
            if (ind_expr_calls_self(defs[si].nat_base, sf->name)) {
                snprintf(err_buf, err_cap,
                         "non-structural Nat recursion in '%s': base branch must not call itself", sf->name);
                record_contract_diag(arena, diag_out, mod, fn->name, sf->line, sf->col,
                                     "termination", sf->name, NULL, err_buf);
                return WKY_CONTRACT_VIOLATED;
            }
            if (!check_nat_rec_expr(defs[si].nat_step, sf->name, defs[si].match_param, defs[si].match_pidx, 0,
                                    err_buf, err_cap)) {
                record_contract_diag(arena, diag_out, mod, fn->name, sf->line, sf->col,
                                     "termination", sf->name, NULL, err_buf);
                return WKY_CONTRACT_VIOLATED;
            }
        }
    }

    /* Queries: [optional nonneg check if signed/math_int], base (n = 0), step (k -> k + 1). */
    uint32_t max_q = 3u;
    char *case_smts[3] = {0};
    size_t case_lens[3] = {0};
    const char *case_labels[3] = {0};
    uint32_t qi = 0;

    if (!is_unsigned) {
        char *smt = NULL; size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) { snprintf(err_buf, err_cap, "open_memstream failed"); return WKY_CONTRACT_SOLVER_ERROR; }
        fputs("(set-logic ALL)\n", f);
        ind_emit_spec_decls_and_axioms(arena, f, NULL, defs, spec_names.count);
        for (uint32_t pi = 0; pi < fn->param_count; ++pi)
            fprintf(f, "(declare-const v_%s %s)\n", fn->params[pi].name, ind_sort_for_type(arena, NULL, fn->params[pi].type));
        fputs("(assert ", f);
        emit_ind_expr_smt(f, req, NULL, NULL, NULL, 0);
        fprintf(f, ")\n(assert (not (>= v_%s 0)))\n(check-sat)\n", iparam);
        fclose(f);
        case_smts[qi] = smt; case_lens[qi] = sz; case_labels[qi] = "nonnegativity(n >= 0)";
        qi++;
    }

    /* Base case: n = 0 */
    {
        char *smt = NULL; size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) {
            for (uint32_t j = 0; j < qi; ++j) free(case_smts[j]);
            snprintf(err_buf, err_cap, "open_memstream failed");
            return WKY_CONTRACT_SOLVER_ERROR;
        }
        fputs("(set-logic ALL)\n", f);
        ind_emit_spec_decls_and_axioms(arena, f, NULL, defs, spec_names.count);
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if ((int)pi == pidx) continue;
            fprintf(f, "(declare-const v_%s %s)\n", fn->params[pi].name, ind_sort_for_type(arena, NULL, fn->params[pi].type));
        }
        const char *bn[1] = { iparam }, *br[1] = { "0" };
        if (req) {
            fputs("(assert ", f);
            emit_ind_expr_smt(f, req, NULL, bn, br, 1);
            fputs(")\n", f);
        }
        fputs("(assert (not (and true", f);
        ind_emit_div_nz_conj(f, goal, NULL, bn, br, 1);
        fputc(' ', f);
        emit_ind_expr_smt(f, goal, NULL, bn, br, 1);
        fputs(")))\n(check-sat)\n", f);
        fclose(f);
        case_smts[qi] = smt; case_lens[qi] = sz; case_labels[qi] = "base(n = 0)";
        qi++;
    }

    /* Inductive step: forall k >= 0, (req(k) => P(k)) => (req(k + 1) => P(k + 1)) */
    {
        char *smt = NULL; size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) {
            for (uint32_t j = 0; j < qi; ++j) free(case_smts[j]);
            snprintf(err_buf, err_cap, "open_memstream failed");
            return WKY_CONTRACT_SOLVER_ERROR;
        }
        fputs("(set-logic ALL)\n", f);
        ind_emit_spec_decls_and_axioms(arena, f, NULL, defs, spec_names.count);
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if ((int)pi == pidx) continue;
            fprintf(f, "(declare-const v_%s %s)\n", fn->params[pi].name, ind_sort_for_type(arena, NULL, fn->params[pi].type));
        }
        fputs("(declare-const ind_k Int)\n(assert (>= ind_k 0))\n", f);
        const char *bk[1] = { iparam }, *rk[1] = { "ind_k" };
        const char *rk1[1] = { "(+ ind_k 1)" };
        if (req) {
            fputs("(assert (=> ", f);
            emit_ind_expr_smt(f, req, NULL, bk, rk, 1);
            fputc(' ', f);
            emit_ind_expr_smt(f, goal, NULL, bk, rk, 1);
            fputs("))\n(assert ", f);
            emit_ind_expr_smt(f, req, NULL, bk, rk1, 1);
            fputs(")\n", f);
        } else {
            fputs("(assert ", f);
            emit_ind_expr_smt(f, goal, NULL, bk, rk, 1);
            fputs(")\n", f);
        }
        fputs("(assert (not (and true", f);
        ind_emit_div_nz_conj(f, goal, NULL, bk, rk1, 1);
        fputc(' ', f);
        emit_ind_expr_smt(f, goal, NULL, bk, rk1, 1);
        fputs(")))\n(check-sat)\n", f);
        fclose(f);
        case_smts[qi] = smt; case_lens[qi] = sz; case_labels[qi] = "step(k -> k + 1)";
        qi++;
    }
    (void)max_q;

    WkyContractStatus st = ind_run_queries(arena, mod, fn, iparam, case_smts, case_lens, case_labels, qi,
                                           cpc_pin_verified, diag_out, err_buf, err_cap);
    for (uint32_t j = 0; j < qi; ++j) free(case_smts[j]);
    return st;
}

WkyContractStatus verify_induction_proof(Arena *arena, const MirModule *mod, MirFunc *fn,
                                         int *cpc_pin_verified,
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

    IndParser ep = { .p = fn->ensures_expr, .arena = arena };
    IndExpr *goal = ind_parse_expr(&ep);
    ind_ws(&ep);
    if (!goal || ep.failed || *ep.p != '\0') {
        snprintf(err_buf, err_cap, "%s: failed to parse @induction ensures: %s",
                 fn->name, ep.err[0] ? ep.err : "trailing tokens");
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "induction", fn->ensures_expr, NULL, err_buf);
        return WKY_CONTRACT_VIOLATED;
    }
    IndExpr *req = NULL;
    if (fn->requires_expr && fn->requires_expr[0]) {
        IndParser rp = { .p = fn->requires_expr, .arena = arena };
        req = ind_parse_expr(&rp);
        ind_ws(&rp);
        if (!req || rp.failed || *rp.p != '\0') {
            snprintf(err_buf, err_cap, "%s: failed to parse @induction requires: %s",
                     fn->name, rp.err[0] ? rp.err : "trailing tokens");
            record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                 "induction", fn->requires_expr, NULL, err_buf);
            return WKY_CONTRACT_VIOLATED;
        }
    }

    int is_unsigned = 0;
    if (ind_is_int_type(fn->params[pidx].type, &is_unsigned)) {
        return verify_nat_induction(arena, mod, fn, pidx, is_unsigned, goal, req,
                                    cpc_pin_verified, diag_out, err_buf, err_cap);
    }

    const MirType *et = unwrap_rec_enum_type(fn->params[pidx].type);
    const MirEnum *en = (et && et->kind == MIR_TY_ENUM && et->name) ? mir_find_enum(mod, et->name) : NULL;
    if (!en || en->variant_count == 0) {
        snprintf(err_buf, err_cap, "%s: @induction(%s) requires an enum or integer parameter type",
                 fn->name, iparam);
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "induction", iparam, NULL, err_buf);
        return WKY_CONTRACT_VIOLATED;
    }

    IndNameVec spec_names = {0};
    ind_collect_callees(arena, goal, mod, &spec_names);
    if (req) ind_collect_callees(arena, req, mod, &spec_names);
    IndSpecDef *defs = spec_names.count ? arena_alloc(arena, sizeof(*defs) * spec_names.count) : NULL;
    for (uint32_t si = 0; si < spec_names.count; ++si) {
        const MirFunc *sf = mir_find_func(mod, spec_names.names[si]);
        if (!ind_parse_enum_or_helper_spec(arena, mod, sf, en, &defs[si], err_buf, err_cap)) {
            record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                 "induction", spec_names.names[si], NULL, err_buf);
            return WKY_CONTRACT_VIOLATED;
        }
        /* Discover any helpers called from inside spec arms/bodies. */
        if (defs[si].is_nonrec) {
            ind_collect_callees(arena, defs[si].simple_body, mod, &spec_names);
        } else {
            for (uint32_t ai = 0; ai < defs[si].arm_cnt; ++ai) {
                const MirEnumVariant *ev = mir_find_enum_variant(en, defs[si].arms[ai].variant_name);
                const char **subs = ev->payload_count ? arena_alloc(arena, sizeof(*subs) * ev->payload_count) : NULL;
                uint32_t sub_cnt = 0;
                for (uint32_t bi = 0; bi < ev->payload_count; ++bi) {
                    const MirType *ft = unwrap_rec_enum_type(ev->payload_types[bi]);
                    if (ft && ft->kind == MIR_TY_ENUM && ft->name && !strcmp(ft->name, en->name))
                        subs[sub_cnt++] = defs[si].arms[ai].binders[bi];
                }
                if (!check_structural_rec_expr(arena, defs[si].arms[ai].body, sf->name, defs[si].match_pidx,
                                               subs, sub_cnt, err_buf, err_cap)) {
                    record_contract_diag(arena, diag_out, mod, fn->name, sf->line, sf->col,
                                         "termination", sf->name, NULL, err_buf);
                    return WKY_CONTRACT_VIOLATED;
                }
                ind_collect_callees(arena, defs[si].arms[ai].body, mod, &spec_names);
            }
        }
        if (si + 1 < spec_names.count) {
            /* Grow defs dynamically if transitive helpers were appended. */
            IndSpecDef *nd = arena_alloc(arena, sizeof(*nd) * spec_names.count);
            memcpy(nd, defs, sizeof(*nd) * (si + 1));
            defs = nd;
        }
    }

    char **case_smts = calloc(en->variant_count, sizeof(*case_smts));
    size_t *case_lens = calloc(en->variant_count, sizeof(*case_lens));
    const char **case_labels = calloc(en->variant_count, sizeof(*case_labels));
    if (!case_smts || !case_lens || !case_labels) {
        free(case_smts); free(case_lens); free(case_labels);
        snprintf(err_buf, err_cap, "OOM allocating @induction queries");
        return WKY_CONTRACT_SOLVER_ERROR;
    }

    for (uint32_t vi = 0; vi < en->variant_count; ++vi) {
        const MirEnumVariant *ev = &en->variants[vi];
        char lbl[160];
        snprintf(lbl, sizeof(lbl), "constructor '%s.%s'", en->name, ev->name);
        case_labels[vi] = arena_strdup(arena, lbl);
        char *smt = NULL; size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) {
            for (uint32_t j = 0; j < vi; ++j) free(case_smts[j]);
            free(case_smts); free(case_lens); free(case_labels);
            snprintf(err_buf, err_cap, "open_memstream failed");
            return WKY_CONTRACT_SOLVER_ERROR;
        }
        fputs("(set-logic ALL)\n", f);
        for (uint32_t tp = 0; tp < en->type_param_count; ++tp)
            fprintf(f, "(declare-sort sort_%s 0)\n", en->type_params[tp]);
        fprintf(f, "(declare-datatype %s (", en->name);
        for (uint32_t cv = 0; cv < en->variant_count; ++cv) {
            const MirEnumVariant *cev = &en->variants[cv];
            fprintf(f, " (ctor_%s_%s", en->name, cev->name);
            for (uint32_t pi = 0; pi < cev->payload_count; ++pi)
                fprintf(f, " (sel_%s_%s_%u %s)", en->name, cev->name, pi,
                        ind_sort_for_type(arena, en, cev->payload_types[pi]));
            fputc(')', f);
        }
        fputs("))\n", f);

        ind_emit_spec_decls_and_axioms(arena, f, en, defs, spec_names.count);

        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if ((int)pi == pidx) continue;
            fprintf(f, "(declare-const v_%s %s)\n", fn->params[pi].name,
                    ind_sort_for_type(arena, en, fn->params[pi].type));
        }

        const char **sk_syms = ev->payload_count ? arena_alloc(arena, sizeof(*sk_syms) * ev->payload_count) : NULL;
        const char **rec_subs = ev->payload_count ? arena_alloc(arena, sizeof(*rec_subs) * ev->payload_count) : NULL;
        uint32_t rec_cnt = 0;
        char *ctor_term = NULL; size_t ctsz = 0;
        FILE *cf = open_memstream(&ctor_term, &ctsz);
        if (ev->payload_count) fprintf(cf, "(ctor_%s_%s", en->name, ev->name);
        else fprintf(cf, "ctor_%s_%s", en->name, ev->name);
        for (uint32_t pi = 0; pi < ev->payload_count; ++pi) {
            const MirType *ft = unwrap_rec_enum_type(ev->payload_types[pi]);
            int is_self = (ft && ft->kind == MIR_TY_ENUM && ft->name && !strcmp(ft->name, en->name));
            char snm[96];
            snprintf(snm, sizeof(snm), "ind_%s_%u", ev->name, pi);
            sk_syms[pi] = arena_strdup(arena, snm);
            fprintf(f, "(declare-const %s %s)\n", sk_syms[pi],
                    ind_sort_for_type(arena, en, ev->payload_types[pi]));
            fprintf(cf, " %s", sk_syms[pi]);
            if (is_self) rec_subs[rec_cnt++] = sk_syms[pi];
        }
        if (ev->payload_count) fputc(')', cf);
        fclose(cf);

        const char *gn[1] = { iparam };
        const char *gr[1] = { ctor_term };
        for (uint32_t ri = 0; ri < rec_cnt; ++ri) {
            const char *ih_r[1] = { rec_subs[ri] };
            if (req) {
                fputs("(assert (=> ", f);
                emit_ind_expr_smt(f, req, en, gn, ih_r, 1);
                fputc(' ', f);
                emit_ind_expr_smt(f, goal, en, gn, ih_r, 1);
                fputs("))\n", f);
            } else {
                fputs("(assert ", f);
                emit_ind_expr_smt(f, goal, en, gn, ih_r, 1);
                fputs(")\n", f);
            }
        }
        if (req) {
            fputs("(assert ", f);
            emit_ind_expr_smt(f, req, en, gn, gr, 1);
            fputs(")\n", f);
        }
        fputs("(assert (not (and true", f);
        ind_emit_div_nz_conj(f, goal, en, gn, gr, 1);
        fputc(' ', f);
        emit_ind_expr_smt(f, goal, en, gn, gr, 1);
        fputs(")))\n(check-sat)\n", f);
        fclose(f);
        case_smts[vi] = smt;
        case_lens[vi] = sz;
    }

    WkyContractStatus st = ind_run_queries(arena, mod, fn, iparam, case_smts, case_lens, case_labels,
                                           en->variant_count, cpc_pin_verified, diag_out, err_buf, err_cap);
    for (uint32_t j = 0; j < en->variant_count; ++j) free(case_smts[j]);
    free(case_smts); free(case_lens); free(case_labels);
    return st;
}
