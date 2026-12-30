#include "contract_check_internal.h"
#include "still/lean_export.h"
#include <ctype.h>
#include <sys/stat.h>
#include <unistd.h>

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
    long long nat_base_hi;
    int uses_strong_step;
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

static int ind_expr_calls_any(const IndExpr *e, const char *const *names, uint32_t cnt) {
    if (!e || !cnt) return 0;
    if (e->kind == IND_CALL) {
        if (e->name) {
            for (uint32_t i = 0; i < cnt; ++i)
                if (names[i] && !strcmp(e->name, names[i])) return 1;
        }
        for (uint32_t i = 0; i < e->arg_cnt; ++i)
            if (ind_expr_calls_any(e->args[i], names, cnt)) return 1;
        return 0;
    }
    return ind_expr_calls_any(e->cond, names, cnt) ||
           ind_expr_calls_any(e->lhs, names, cnt) ||
           ind_expr_calls_any(e->rhs, names, cnt);
}

static int ind_parse_small_pos_int(const IndExpr *e, long long *out) {
    if (!e || e->kind != IND_INT || !e->num_str || !e->num_str[0]) return 0;
    long long v = 0;
    for (const char *p = e->num_str; *p; ++p) {
        if (*p < '0' || *p > '9') return 0;
        if (v > 100000000LL) return 0;
        v = v * 10 + (*p - '0');
    }
    *out = v;
    return 1;
}

static int ind_parse_nat_spec_ex(Arena *arena, const MirFunc *sf,
                                 const char *const *scc_names, uint32_t scc_cnt,
                                 IndSpecDef *out, char *err, size_t err_cap) {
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
    int calls_self = ind_expr_calls_self(body, sf->name);
    int calls_scc = calls_self || (scc_cnt > 1 && ind_expr_calls_any(body, scc_names, scc_cnt));
    if (!calls_scc) {
        out->is_nonrec = 1;
        out->simple_body = body;
        return 1;
    }
    if (body->kind != IND_ITE || !body->cond || body->cond->kind != IND_BINOP) {
        snprintf(err, err_cap,
                 "recursive spec fn '%s' must have form `if (n == 0) base else step` (or `<= B` / `< B` / ternary) for Nat @induction",
                 sf->name);
        return 0;
    }
    const char *cop = body->cond->op;
    IndExpr *cl = body->cond->lhs, *cr = body->cond->rhs;
    int base_is_lhs = 0;
    int match_pidx = -1;
    const char *mp = NULL;
    long long cval = 0;
    if (!strcmp(cop, "==") || !strcmp(cop, "<=") || !strcmp(cop, "<")) {
        if (cl->kind == IND_VAR && ind_parse_small_pos_int(cr, &cval) &&
            (strcmp(cop, "<") != 0 || cval > 0)) {
            mp = cl->name; base_is_lhs = 1;
            out->nat_base_hi = !strcmp(cop, "<") ? (cval - 1) : cval;
        } else if (!strcmp(cop, "==") && cr->kind == IND_VAR && ind_parse_small_pos_int(cl, &cval)) {
            mp = cr->name; base_is_lhs = 1; out->nat_base_hi = cval;
        }
    } else if (!strcmp(cop, "!=") || !strcmp(cop, ">") || !strcmp(cop, ">=")) {
        if (cl->kind == IND_VAR && ind_parse_small_pos_int(cr, &cval) &&
            (strcmp(cop, ">=") != 0 || cval > 0)) {
            mp = cl->name; base_is_lhs = 0;
            out->nat_base_hi = !strcmp(cop, ">=") ? (cval - 1) : cval;
        } else if (!strcmp(cop, "!=") && cr->kind == IND_VAR && ind_parse_small_pos_int(cl, &cval)) {
            mp = cr->name; base_is_lhs = 0; out->nat_base_hi = cval;
        }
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
                 "recursive spec fn '%s' must test an integer parameter against a non-negative constant for Nat @induction",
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

static int ind_arg_strictly_decreases(const IndExpr *arg, const char *match_param,
                                      long long base_hi, int *used_strong) {
    if (!arg || arg->kind != IND_BINOP || !arg->op) return 0;
    long long c = 0;
    if (!strcmp(arg->op, "-") && ind_is_var_named(arg->lhs, match_param) &&
        ind_parse_small_pos_int(arg->rhs, &c) && c >= 1 && c <= base_hi + 1) {
        if (c >= 2 && used_strong) *used_strong = 1;
        return 1;
    }
    if (!strcmp(arg->op, "/") && ind_is_var_named(arg->lhs, match_param) &&
        ind_parse_small_pos_int(arg->rhs, &c) && c >= 2) {
        if (used_strong) *used_strong = 1;
        return 1;
    }
    return 0;
}

static int check_nat_rec_expr_ex(const IndExpr *e, const char *self_name,
                                 const char *const *scc_names, uint32_t scc_cnt,
                                 const char *match_param, uint32_t match_pidx,
                                 long long base_hi, int shadowed, int *used_strong,
                                 int *is_nested_out,
                                 char *err, size_t err_cap) {
    if (!e) return 1;
    if (e->kind == IND_LET) {
        if (!check_nat_rec_expr_ex(e->lhs, self_name, scc_names, scc_cnt,
                                   match_param, match_pidx, base_hi, shadowed, used_strong, is_nested_out, err, err_cap))
            return 0;
        int sh = shadowed || (e->name && !strcmp(e->name, match_param));
        return check_nat_rec_expr_ex(e->rhs, self_name, scc_names, scc_cnt,
                                     match_param, match_pidx, base_hi, sh, used_strong, is_nested_out, err, err_cap);
    }
    if (e->kind == IND_CALL) {
        int is_rec = e->name && !strcmp(e->name, self_name);
        if (!is_rec && e->name) {
            for (uint32_t i = 0; i < scc_cnt; ++i)
                if (scc_names[i] && !strcmp(e->name, scc_names[i])) { is_rec = 1; break; }
        }
        if (is_rec) {
            for (uint32_t i = 0; i < e->arg_cnt; ++i) {
                if (ind_expr_calls_any(e->args[i], scc_names, scc_cnt)) {
                    if (is_nested_out) *is_nested_out = 1;
                    snprintf(err, err_cap,
                             "nested recursion in '%s': recursive call '%s' passes a recursive call as argument %u (use --lean-fallback=auto to route to Lean 4)",
                             self_name, e->name, i);
                    return 0;
                }
            }
            int ok = !shadowed && e->arg_cnt > match_pidx &&
                     ind_arg_strictly_decreases(e->args[match_pidx], match_param, base_hi, used_strong);
            if (!ok) {
                snprintf(err, err_cap,
                         "non-structural Nat recursion in '%s': recursive call '%s' arg %u must strictly decrease `%s` (`%s - c` with 1 <= c <= %lld or `%s / c` with c >= 2)",
                         self_name, e->name, match_pidx, match_param, match_param, base_hi + 1, match_param);
                return 0;
            }
        }
        for (uint32_t i = 0; i < e->arg_cnt; ++i)
            if (!check_nat_rec_expr_ex(e->args[i], self_name, scc_names, scc_cnt,
                                       match_param, match_pidx, base_hi, shadowed, used_strong, is_nested_out, err, err_cap))
                return 0;
        return 1;
    }
    return check_nat_rec_expr_ex(e->cond, self_name, scc_names, scc_cnt,
                                 match_param, match_pidx, base_hi, shadowed, used_strong, is_nested_out, err, err_cap) &&
           check_nat_rec_expr_ex(e->lhs, self_name, scc_names, scc_cnt,
                                 match_param, match_pidx, base_hi, shadowed, used_strong, is_nested_out, err, err_cap) &&
           check_nat_rec_expr_ex(e->rhs, self_name, scc_names, scc_cnt,
                                 match_param, match_pidx, base_hi, shadowed, used_strong, is_nested_out, err, err_cap);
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
            /* Base axiom: for 0 <= q <= nat_base_hi, fn_s(... q ...) == base */
            int has_q = (d->nat_base_hi > 0 || pc > 1);
            fputs(has_q ? "(assert (forall (" : "(assert ", f);
            int first_b = 1;
            for (uint32_t pi = 0; pi < pc; ++pi) {
                if (d->nat_base_hi == 0 && pi == d->match_pidx) {
                    bn[pi] = d->fn->params[pi].name; br[pi] = "0"; continue;
                }
                char qn[96];
                snprintf(qn, sizeof(qn), "qnb_%u_%u", si, pi);
                bn[pi] = d->fn->params[pi].name;
                br[pi] = arena_strdup(arena, qn);
                if (!first_b) fputc(' ', f);
                first_b = 0;
                fprintf(f, "(%s %s)", br[pi], ind_sort_for_type(arena, en, d->fn->params[pi].type));
            }
            if (!has_q) {
                fputs("(= ", f);
            } else if (d->nat_base_hi > 0) {
                fprintf(f, ") (=> (and (<= 0 %s) (<= %s %lld)) (= ",
                        br[d->match_pidx], br[d->match_pidx], d->nat_base_hi);
            } else {
                fputs(") (= ", f);
            }
            fprintf(f, "(fn_%s", d->fn->name);
            for (uint32_t pi = 0; pi < pc; ++pi) fprintf(f, " %s", br[pi]);
            fputs(") ", f);
            emit_ind_expr_smt(f, d->nat_base, en, bn, br, pc);
            fputs(d->nat_base_hi > 0 ? "))))\n" : (has_q ? ")))\n" : "))\n"), f);

            /* Step axiom: forall q > nat_base_hi, fn_s(... q ...) == step */
            fputs("(assert (forall (", f);
            for (uint32_t pi = 0; pi < pc; ++pi) {
                char qn[96];
                snprintf(qn, sizeof(qn), "qns_%u_%u", si, pi);
                bn[pi] = d->fn->params[pi].name;
                br[pi] = arena_strdup(arena, qn);
                if (pi) fputc(' ', f);
                fprintf(f, "(%s %s)", qn, ind_sort_for_type(arena, en, d->fn->params[pi].type));
            }
            fprintf(f, ") (=> (> %s %lld) (= (fn_%s", br[d->match_pidx], d->nat_base_hi, d->fn->name);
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

static int ind_find_spec_idx(const IndNameVec *v, const char *nm) {
    for (uint32_t i = 0; i < v->count; ++i)
        if (!strcmp(v->names[i], nm)) return (int)i;
    return -1;
}

static int ind_expr_has_nested_rec(const IndExpr *e, const char *const *scc_names, uint32_t scc_cnt) {
    if (!e || scc_cnt == 0) return 0;
    if (e->kind == IND_CALL) {
        int is_rec = 0;
        if (e->name) {
            for (uint32_t i = 0; i < scc_cnt; ++i)
                if (scc_names[i] && !strcmp(e->name, scc_names[i])) { is_rec = 1; break; }
        }
        if (is_rec) {
            for (uint32_t i = 0; i < e->arg_cnt; ++i)
                if (ind_expr_calls_any(e->args[i], scc_names, scc_cnt)) return 1;
        }
        for (uint32_t i = 0; i < e->arg_cnt; ++i)
            if (ind_expr_has_nested_rec(e->args[i], scc_names, scc_cnt)) return 1;
        return 0;
    }
    return ind_expr_has_nested_rec(e->cond, scc_names, scc_cnt) ||
           ind_expr_has_nested_rec(e->lhs, scc_names, scc_cnt) ||
           ind_expr_has_nested_rec(e->rhs, scc_names, scc_cnt);
}

static int ind_collect_nat_specs_checked(Arena *arena, const MirModule *mod, MirFunc *fn,
                                         IndExpr *goal, IndExpr *req,
                                         IndNameVec *spec_names, IndSpecDef **defs_out,
                                         int *used_strong_out, int *is_nested_out,
                                         WkyContractDiag *diag_out, char *err_buf, size_t err_cap) {
    if (is_nested_out) *is_nested_out = 0;
    ind_collect_transitive_specs(arena, mod, goal, req, spec_names);
    uint32_t n = spec_names->count;
    IndSpecDef *defs = n ? arena_alloc(arena, sizeof(*defs) * n) : NULL;
    /* Determine which spec functions participate in a self or mutual call cycle. */
    unsigned char *in_cycle = n ? arena_alloc(arena, n) : NULL;
    if (n) memset(in_cycle, 0, n);
    for (uint32_t i = 0; i < n; ++i) {
        const MirFunc *si = mir_find_func(mod, spec_names->names[i]);
        if (!si || !si->spec_body_expr) continue;
        IndParser tp = { .p = si->spec_body_expr, .arena = arena };
        IndExpr *tb = ind_parse_expr(&tp);
        if (!tb || tp.failed) continue;
        IndNameVec reach = {0};
        ind_collect_callees(arena, tb, mod, &reach);
        for (uint32_t r = 0; r < reach.count; ++r) {
            if (!strcmp(reach.names[r], si->name)) { in_cycle[i] = 1; continue; }
            const MirFunc *sf2 = mir_find_func(mod, reach.names[r]);
            if (!sf2 || !sf2->spec_body_expr) continue;
            IndParser p2 = { .p = sf2->spec_body_expr, .arena = arena };
            IndExpr *b2 = ind_parse_expr(&p2);
            if (!b2 || p2.failed) continue;
            ind_collect_callees(arena, b2, mod, &reach);
        }
    }
    /* Compute the exact set of cyclic partners per spec fn. */
    for (uint32_t i = 0; i < n; ++i) {
        const MirFunc *sf = mir_find_func(mod, spec_names->names[i]);
        IndNameVec peers = {0};
        if (in_cycle[i]) {
            for (uint32_t j = 0; j < n; ++j) {
                if (j == i || in_cycle[j]) {
                    if (peers.count == peers.cap) {
                        uint32_t nc = peers.cap ? peers.cap * 2u : 4u;
                        const char **nn = arena_alloc(arena, sizeof(*nn) * nc);
                        if (peers.count) memcpy(nn, peers.names, sizeof(*nn) * peers.count);
                        peers.names = nn; peers.cap = nc;
                    }
                    peers.names[peers.count++] = spec_names->names[j];
                }
            }
        }
        /* Detect nested recursion (e.g. mc91(mc91(n+11)), ack(m-1, ack(m, n-1))) BEFORE
         * shape checks so --lean-fallback=auto routes cleanly regardless of branch polarity. */
        if (in_cycle[i] && sf && sf->spec_body_expr) {
            IndParser np = { .p = sf->spec_body_expr, .arena = arena };
            IndExpr *nb = ind_parse_expr(&np);
            if (nb && !np.failed && ind_expr_has_nested_rec(nb, peers.names, peers.count)) {
                if (is_nested_out) *is_nested_out = 1;
                snprintf(err_buf, err_cap,
                         "nested recursion in '%s' (use --lean-fallback=auto to route to Lean 4)",
                         sf->name);
                record_contract_diag(arena, diag_out, mod, fn->name, sf->line, sf->col,
                                     "termination", sf->name, NULL, err_buf);
                return 0;
            }
        }
        if (!ind_parse_nat_spec_ex(arena, sf, peers.names, peers.count, &defs[i], err_buf, err_cap)) {
            record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                 "induction", spec_names->names[i], NULL, err_buf);
            return 0;
        }
        if (defs[i].nat_base_hi > 0 && used_strong_out) *used_strong_out = 1;
        if (defs[i].is_nat_rec) {
            if (ind_expr_calls_any(defs[i].nat_base, peers.names, peers.count)) {
                snprintf(err_buf, err_cap,
                         "non-structural Nat recursion in '%s': base branch must not call itself or its cycle peer",
                         sf->name);
                record_contract_diag(arena, diag_out, mod, fn->name, sf->line, sf->col,
                                     "termination", sf->name, NULL, err_buf);
                return 0;
            }
            if (!check_nat_rec_expr_ex(defs[i].nat_step, sf->name, peers.names, peers.count,
                                       defs[i].match_param, defs[i].match_pidx,
                                       defs[i].nat_base_hi, 0, used_strong_out, is_nested_out,
                                       err_buf, err_cap)) {
                record_contract_diag(arena, diag_out, mod, fn->name, sf->line, sf->col,
                                     "termination", sf->name, NULL, err_buf);
                return 0;
            }
        }
    }
    (void)ind_find_spec_idx;
    *defs_out = defs;
    return 1;
}

static WkyContractStatus verify_nat_induction_ex(Arena *arena, const MirModule *mod, MirFunc *fn,
                                                 const char *iparam, int pidx, int is_unsigned,
                                                 int force_strong, IndExpr *goal, IndExpr *req,
                                                 int *cpc_pin_verified,
                                                 WkyContractDiag *diag_out,
                                                 char *err_buf, size_t err_cap) {
    if (!is_unsigned && !req) {
        snprintf(err_buf, err_cap,
                 "%s: @induction(%s) on signed/math_int parameter requires a precondition proving `%s >= 0`",
                 fn->name, iparam, iparam);
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "induction", iparam, NULL, err_buf);
        return WKY_CONTRACT_VIOLATED;
    }

    IndNameVec spec_names = {0};
    IndSpecDef *defs = NULL;
    int use_strong = force_strong;
    int is_nested = 0;
    if (!ind_collect_nat_specs_checked(arena, mod, fn, goal, req, &spec_names, &defs,
                                       &use_strong, &is_nested, diag_out, err_buf, err_cap)) {
        if (is_nested && mod->lean_fallback_mode != WKY_LEAN_FALLBACK_OFF) {
            WkyContractStatus lst = wky_try_lean_nested_rec_fallback(arena, mod, fn, err_buf, "spec",
                                                                     diag_out, err_buf, err_cap);
            if (lst == WKY_CONTRACT_OK) {
                fn->evidence.contracts = WKY_PROP_VERIFIED;
                fn->evidence.total = WKY_PROP_VERIFIED;
                fn->evidence.no_abort = WKY_PROP_VERIFIED;
            }
            return lst;
        }
        return WKY_CONTRACT_VIOLATED;
    }

    /* Queries: [optional nonneg check], base (n = 0), step (standard or strong course-of-values). */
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

    /* Inductive step: standard (k -> k + 1) or strong (∀ 0 <= j < k. P(j) => P(k)). */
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
        fputs("(declare-const ind_k Int)\n", f);
        if (use_strong) {
            const char *bj[1] = { iparam }, *rj[1] = { "ind_j" };
            const char *rk[1] = { "ind_k" };
            fputs("(assert (> ind_k 0))\n", f);
            fputs("(assert (forall ((ind_j Int)) (=> (and (<= 0 ind_j) (< ind_j ind_k)) ", f);
            if (req) {
                fputs("(=> ", f);
                emit_ind_expr_smt(f, req, NULL, bj, rj, 1);
                fputc(' ', f);
                emit_ind_expr_smt(f, goal, NULL, bj, rj, 1);
                fputc(')', f);
            } else {
                emit_ind_expr_smt(f, goal, NULL, bj, rj, 1);
            }
            fputs(")))\n", f);
            if (req) {
                fputs("(assert ", f);
                emit_ind_expr_smt(f, req, NULL, bj, rk, 1);
                fputs(")\n", f);
            }
            fputs("(assert (not (and true", f);
            ind_emit_div_nz_conj(f, goal, NULL, bj, rk, 1);
            fputc(' ', f);
            emit_ind_expr_smt(f, goal, NULL, bj, rk, 1);
            fputs(")))\n(check-sat)\n", f);
            fclose(f);
            case_smts[qi] = smt; case_lens[qi] = sz; case_labels[qi] = "strong_step(∀j<k. P(j) => P(k))";
        } else {
            fputs("(assert (>= ind_k 0))\n", f);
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
        }
        qi++;
    }

    WkyContractStatus st = ind_run_queries(arena, mod, fn, iparam, case_smts, case_lens, case_labels, qi,
                                           cpc_pin_verified, diag_out, err_buf, err_cap);
    for (uint32_t j = 0; j < qi; ++j) free(case_smts[j]);
    return st;
}

/* ---- Lean 4 fallback for nested recursion & @lean-fallback=require ---- */
static void lf_mkdir_p(const char *dir) {
    char tmp[1024];
    snprintf(tmp, sizeof(tmp), "%s", dir);
    for (char *p = tmp + 1; *p; ++p) {
        if (*p == '/') { *p = '\0'; (void)mkdir(tmp, 0755); *p = '/'; }
    }
    (void)mkdir(tmp, 0755);
}

static int lf_file_exists(const char *p) {
    struct stat st;
    return p && p[0] && stat(p, &st) == 0 && S_ISREG(st.st_mode);
}

/* Render the induction AST, never user-supplied Lean text. Use Nat for
 * nonnegative arithmetic and Int whenever subtraction or signed values
 * occur. In particular, Nat's truncated subtraction is not SMT subtraction. */
typedef struct {
    FILE *out;
    const MirFunc *fn;
    IndNameVec specs;
    int use_int;
    int failed;
} LfGoal;

static IndExpr *lf_parse(Arena *arena, const char *s) {
    if (!s) return NULL;
    IndParser ip = {.p = s, .arena = arena};
    IndExpr *e = ind_parse_expr(&ip);
    ind_ws(&ip);
    return ip.failed || *ip.p ? NULL : e;
}

static int lf_needs_int(const IndExpr *e) {
    return e && (e->kind == IND_CALL || (e->op && !strcmp(e->op, "-")) ||
                 lf_needs_int(e->cond) || lf_needs_int(e->lhs) || lf_needs_int(e->rhs));
}

static void lf_expr(LfGoal *g, const IndExpr *e) {
    FILE *out = g->out;
    if (!e || g->failed) { g->failed = 1; return; }
    switch (e->kind) {
    case IND_INT:
        fprintf(out, "(%s : %s)", e->num_str, g->use_int ? "Int" : "Nat");
        return;
    case IND_BOOL:
        fputs(e->bval ? "True" : "False", out);
        return;
    case IND_VAR:
        for (uint32_t i = 0; i < g->fn->param_count; ++i) {
            if (strcmp(g->fn->params[i].name, e->name)) continue;
            int uns = 0;
            ind_is_int_type(g->fn->params[i].type, &uns);
            fprintf(out, g->use_int && uns ? "(Int.ofNat x%u)" : "x%u", i);
            return;
        }
        g->failed = 1;
        return;
    case IND_CALL: {
        int idx = ind_find_spec_idx(&g->specs, e->name);
        if (idx < 0) { g->failed = 1; return; }
        fprintf(out, "(f%d", idx);
        for (uint32_t i = 0; i < e->arg_cnt; ++i) {
            fputc(' ', out);
            lf_expr(g, e->args[i]);
        }
        fputc(')', out);
        return;
    }
    case IND_UNOP:
        fputs(!strcmp(e->op, "!") ? "(¬ " : "(-", out);
        lf_expr(g, e->lhs);
        break;
    case IND_ITE:
        fputs("(if ", out);
        lf_expr(g, e->cond);
        fputs(" then ", out);
        lf_expr(g, e->lhs);
        fputs(" else ", out);
        lf_expr(g, e->rhs);
        break;
    case IND_BINOP: {
        const char *op = e->op;
        if (!strcmp(op, "==")) op = "=";
        else if (!strcmp(op, "!=")) op = "≠";
        else if (!strcmp(op, "&&")) op = "∧";
        else if (!strcmp(op, "||")) op = "∨";
        else if ((!strcmp(op, "/") || !strcmp(op, "%")) &&
                 (e->rhs->kind != IND_INT || !strcmp(e->rhs->num_str, "0"))) {
            /* Lean division is total. Never discharge an unchecked divisor. */
            g->failed = 1;
            return;
        }
        fputc('(', out);
        lf_expr(g, e->lhs);
        fprintf(out, " %s ", op);
        lf_expr(g, e->rhs);
        break;
    }
    default:
        g->failed = 1;
        return;
    }
    fputc(')', out);
}

static void lf_args(FILE *out, const MirFunc *fn) {
    for (uint32_t i = 0; i < fn->param_count; ++i) fprintf(out, " x%u", i);
}

/* Equations alone admit arbitrary fixed points for divergent definitions.
 * Require a natural rank decreasing at each evaluated call, including calls
 * nested inside arguments. The ranks share one order across mutual calls. */
static void lf_descent(LfGoal *g, const IndExpr *e, uint32_t caller) {
    if (!e || g->failed) return;
    FILE *out = g->out;
    if (e->kind == IND_CALL) {
        fprintf(out, " ∧ (rank%d", ind_find_spec_idx(&g->specs, e->name));
        for (uint32_t i = 0; i < e->arg_cnt; ++i) {
            fputc(' ', out);
            lf_expr(g, e->args[i]);
        }
        fprintf(out, " < rank%u", caller);
        lf_args(out, g->fn);
        fputc(')', out);
        for (uint32_t i = 0; i < e->arg_cnt; ++i) lf_descent(g, e->args[i], caller);
    } else if (e->kind == IND_ITE) {
        lf_descent(g, e->cond, caller);
        fputs(" ∧ (if ", out);
        lf_expr(g, e->cond);
        fputs(" then (True", out);
        lf_descent(g, e->lhs, caller);
        fputs(") else (True", out);
        lf_descent(g, e->rhs, caller);
        fputs("))", out);
    } else {
        lf_descent(g, e->lhs, caller);
        lf_descent(g, e->rhs, caller);
    }
}

static const char *lf_induction_goal(Arena *arena, const MirModule *mod, const MirFunc *fn) {
    IndExpr *goal = lf_parse(arena, fn->ensures_expr);
    IndExpr *req = lf_parse(arena, fn->requires_expr);
    if (!goal || (fn->requires_expr && !req)) return NULL;
    LfGoal g = {.use_int = lf_needs_int(goal) || lf_needs_int(req)};
    ind_collect_transitive_specs(arena, mod, goal, req, &g.specs);
    char *buf = NULL;
    size_t size = 0;
    FILE *out = open_memstream(&buf, &size);
    if (!out) return NULL;
    g.out = out;
    for (uint32_t i = 0; i < g.specs.count; ++i) {
        const MirFunc *sf = mir_find_func(mod, g.specs.names[i]);
        if (!sf || !sf->assurance.is_spec_fn || sf->requires_expr || !sf->ret_type ||
            sf->ret_type->kind != MIR_TY_MATH_INT) { g.failed = 1; break; }
        for (int r = 0; r < 2; ++r) {
            fprintf(out, "∃ %s%u : ", r ? "rank" : "f", i);
            for (uint32_t j = 0; j < sf->param_count; ++j) {
                if (sf->params[j].type->kind != MIR_TY_MATH_INT) g.failed = 1;
                fputs("Int → ", out);
            }
            fputs(r ? "Nat, " : "Int, ", out);
        }
    }
    for (uint32_t i = 0; i < g.specs.count && !g.failed; ++i) {
        g.fn = mir_find_func(mod, g.specs.names[i]);
        IndExpr *body = lf_parse(arena, g.fn->spec_body_expr);
        fputc('(', out);
        for (uint32_t j = 0; j < g.fn->param_count; ++j) fprintf(out, "∀ (x%u : Int), ", j);
        fprintf(out, "f%u", i);
        lf_args(out, g.fn);
        fputs(" = ", out);
        lf_expr(&g, body);
        lf_descent(&g, body, i);
        fputs(") ∧ ", out);
    }
    g.fn = fn;
    for (uint32_t i = 0; i < fn->param_count; ++i) {
        int uns = 0;
        if (!ind_is_int_type(fn->params[i].type, &uns)) g.failed = 1;
        if (!uns) g.use_int = 1;
        fprintf(out, "∀ (x%u : %s), ", i, uns ? "Nat" : "Int");
    }
    if (req) {
        lf_expr(&g, req);
        fputs(" → ", out);
    }
    lf_expr(&g, goal);
    if (ferror(out)) g.failed = 1;
    if (fclose(out) != 0) g.failed = 1;
    const char *prop = g.failed ? NULL : arena_strdup(arena, buf);
    free(buf);
    return prop;
}

int mir_func_has_nested_recursion(const MirFunc *fn, const ContractCallGraph *cg, uint32_t fi) {
    if (!fn || !cg || fi >= cg->nf || fn->is_extern || fn->block_count == 0) return 0;
    if (!cg->self_loop[fi] && cg->scc_size[cg->scc_id[fi]] <= 1) return 0;
    uint32_t lc = fn->local_count;
    if (lc == 0) return 0;
    uint32_t my_scc = cg->scc_id[fi];
    unsigned char *tainted = calloc(lc, 1);
    if (!tainted) return 0;
    int nested = 0;
    /* Bounded fixed-point def-use propagation of locals derived from calls in the same SCC. */
    for (int iter = 0; iter < 8 && !nested; ++iter) {
        int changed = 0;
        for (uint32_t bi = 0; bi < fn->block_count && !nested; ++bi) {
            const MirBlock *blk = &fn->blocks[bi];
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                if (in->op == MIR_OP_CALL && in->callee_name) {
                    int ci = -1;
                    for (uint32_t k = 0; k < cg->nf; ++k)
                        if (cg->fns[k]->name && !strcmp(cg->fns[k]->name, in->callee_name)) { ci = (int)k; break; }
                    if (ci >= 0 && cg->scc_id[ci] == my_scc) {
                        for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                            uint32_t rl = in->args[ai].path.root_local;
                            if (rl < lc && tainted[rl]) { nested = 1; break; }
                        }
                        if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc && !tainted[in->dst_local]) {
                            tainted[in->dst_local] = 1; changed = 1;
                        }
                        continue;
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc && !tainted[in->dst_local]) {
                    int src_t = 0;
                    if (in->has_src_path && in->src_path.root_local < lc && tainted[in->src_path.root_local]) src_t = 1;
                    if (in->has_src2_path && in->src2_path.root_local < lc && tainted[in->src2_path.root_local]) src_t = 1;
                    for (uint32_t ai = 0; ai < in->arg_count && !src_t; ++ai)
                        if (in->args[ai].path.root_local < lc && tainted[in->args[ai].path.root_local]) src_t = 1;
                    if (src_t) { tainted[in->dst_local] = 1; changed = 1; }
                }
            }
        }
        if (!changed) break;
    }
    free(tainted);
    return nested;
}

WkyContractStatus wky_try_lean_nested_rec_fallback(Arena *arena, const MirModule *mod, MirFunc *fn,
                                                   const char *reason, const char *req_thm_kind,
                                                   WkyContractDiag *diag_out,
                                                   char *err_buf, size_t err_cap) {
    /* Copy `reason` upfront because callers may pass `err_buf` as `reason`. */
    const char *why = (reason && reason[0]) ? arena_strdup(arena, reason) : "nested recursion";
    const char *cdir = (mod->lean_fallback_cache_dir && mod->lean_fallback_cache_dir[0])
        ? mod->lean_fallback_cache_dir : ".wky-cache/lean_models";
    lf_mkdir_p(cdir);

    const char *src = mod->source_path ? mod->source_path : (fn->file ? fn->file : "module.wky");
    const char *sl = strrchr(src, '/');
    const char *base = sl ? sl + 1 : src;
    char stem[256];
    snprintf(stem, sizeof(stem), "%s", base);
    char *dot = strrchr(stem, '.');
    if (dot && !strcmp(dot, ".wky")) *dot = '\0';

    char dir[768] = ".";
    if (sl) {
        size_t dl = (size_t)(sl - src);
        if (dl >= sizeof(dir)) dl = sizeof(dir) - 1;
        memcpy(dir, src, dl);
        dir[dl] = '\0';
        if (!dl) strcpy(dir, "/");
    }

    char model_tmp[1024], mdigest[65] = "", merr[1024] = "";
    snprintf(model_tmp, sizeof(model_tmp), "%s/%s.tmp.%d.lean", cdir, stem, (int)getpid());
    if (!wky_emit_lean_model(arena, mod, model_tmp, mdigest, merr, sizeof(merr))) {
        unlink(model_tmp);
        snprintf(err_buf, err_cap,
                 "%s: %s; automatic Lean 4 fallback failed to emit model: %s",
                 fn->name, why, merr);
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "lean_fallback", fn->name, NULL, err_buf);
        return WKY_CONTRACT_SOLVER_ERROR;
    }

    char d16[17]; memcpy(d16, mdigest, 16); d16[16] = '\0';
    char model_path[1152], stub_path[1152];
    snprintf(model_path, sizeof(model_path), "%s/%s_%s.lean", cdir, stem, d16);
    snprintf(stub_path, sizeof(stub_path), "%s/%s_%s.proof.stub.lean", cdir, stem, d16);
    if (rename(model_tmp, model_path) != 0) {
        unlink(model_tmp);
        snprintf(err_buf, err_cap, "%s: could not install extracted Lean model '%s'", fn->name, model_path);
        return WKY_CONTRACT_SOLVER_ERROR;
    }

    int termination = !strcmp(req_thm_kind, "terminates");
    const char *expected_thm = fmt_arena(arena, "%s_%s", fn->name, termination ? "terminates" : "spec");
    const char *prop = termination ? wky_lean_termination_goal(arena, mod, fn)
                                   : lf_induction_goal(arena, mod, fn);
    if (!prop || strspn(expected_thm, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_")
                 != strlen(expected_thm)) {
        snprintf(err_buf, err_cap, "%s: cannot translate the required Lean fallback proposition", fn->name);
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "lean_fallback", expected_thm, NULL, err_buf);
        return WKY_CONTRACT_VIOLATED;
    }
    WkyLeanGoal goal = {.theorem = expected_thm, .prop = prop, .receipt = fn->proof_digest};

    FILE *sf = fopen(stub_path, "w");
    if (sf) {
        fprintf(sf,
                "-- Auto-generated Lean 4 fallback proof stub for '%s'\n"
                "-- Reason: %s\n"
                "-- Model:  %s (SHA256: %s)\n"
                "-- Save completed proof to: %s/%s.proof.lean\n\n"
                "open Whisky.Model\n\n"
                "theorem %s :\n  %s := by\n  sorry\n",
                fn->name, why, model_path, mdigest, dir, stem, expected_thm, prop);
        fclose(sf);
    }

    char cand1[1024], cand2[1024];
    snprintf(cand1, sizeof(cand1), "%s/%s.proof.lean", dir, stem);
    snprintf(cand2, sizeof(cand2), "%s/%s.lean", dir, stem);
    const char *proof_path = NULL;
    if (mod->lean_fallback_proof && mod->lean_fallback_proof[0]) proof_path = mod->lean_fallback_proof;
    else if (lf_file_exists(cand1)) proof_path = cand1;
    else if (lf_file_exists(cand2)) proof_path = cand2;

    if (!proof_path || !lf_file_exists(proof_path)) {
        snprintf(err_buf, err_cap,
                 "%s: routed to Lean 4 (%s). Model emitted: %s. Stub emitted: %s. Provide verified proof '%s' (declaring `theorem %s`) at %s (fail-closed)",
                 fn->name, why,
                 model_path, stub_path, expected_thm, expected_thm, cand1);
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "lean_fallback", expected_thm, NULL, err_buf);
        return WKY_CONTRACT_VIOLATED;
    }

    int hit = 0;
    if (!wky_verify_lean_goal_cached(model_path, proof_path, &goal, cdir,
                                     !mod->lean_fallback_no_cache, &hit, merr, sizeof(merr))) {
        const char *hint = "";
        if (strstr(merr, "Unknown identifier `_root_.")) hint = "missing required theorem. ";
        else if (strstr(merr, "has type\n  True\n")) hint = "trivial theorem. ";
        snprintf(err_buf, err_cap,
                 "%s: Lean 4 fallback verification FAILED for %s in '%s': %s%s (expected statement: %s)",
                 fn->name, expected_thm, proof_path, hint, merr, stub_path);
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "lean_fallback", expected_thm, NULL, err_buf);
        return strstr(merr, "failed to invoke lean") ? WKY_CONTRACT_SOLVER_ERROR : WKY_CONTRACT_VIOLATED;
    }

    fprintf(stderr, "[lean-fallback: verified '%s' (%s) via %s (%s)]\n",
            fn->name, expected_thm, proof_path, hit ? "cache-hit" : "checked");
    return WKY_CONTRACT_OK;
}

static WkyContractStatus verify_lex_nat_induction(Arena *arena, const MirModule *mod, MirFunc *fn,
                                                  const char *const *params, const int *pidxs,
                                                  const int *is_uns, uint32_t k,
                                                  IndExpr *goal, IndExpr *req,
                                                  int *cpc_pin_verified,
                                                  WkyContractDiag *diag_out,
                                                  char *err_buf, size_t err_cap) {
    (void)pidxs;
    int any_signed = 0;
    for (uint32_t i = 0; i < k; ++i)
        if (!is_uns[i]) any_signed = 1;
    if (any_signed && !req) {
        snprintf(err_buf, err_cap,
                 "%s: @induction(%s) on signed/math_int parameters requires `requires` proving nonnegativity",
                 fn->name, fn->assurance.induction_param);
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "induction", fn->assurance.induction_param, NULL, err_buf);
        return WKY_CONTRACT_VIOLATED;
    }
    IndNameVec spec_names = {0};
    IndSpecDef *defs = NULL;
    int unused_strong = 0, is_nested = 0;
    if (!ind_collect_nat_specs_checked(arena, mod, fn, goal, req, &spec_names, &defs,
                                       &unused_strong, &is_nested, diag_out, err_buf, err_cap)) {
        if (is_nested && mod->lean_fallback_mode != WKY_LEAN_FALLBACK_OFF) {
            WkyContractStatus lst = wky_try_lean_nested_rec_fallback(arena, mod, fn, err_buf, "spec",
                                                                     diag_out, err_buf, err_cap);
            if (lst == WKY_CONTRACT_OK) {
                fn->evidence.contracts = WKY_PROP_VERIFIED;
                fn->evidence.total = WKY_PROP_VERIFIED;
                fn->evidence.no_abort = WKY_PROP_VERIFIED;
            }
            return lst;
        }
        return WKY_CONTRACT_VIOLATED;
    }

    char *case_smts[2] = {0};
    size_t case_lens[2] = {0};
    const char *case_labels[2] = {0};
    uint32_t qi = 0;
    if (any_signed) {
        char *smt = NULL; size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) return WKY_CONTRACT_SOLVER_ERROR;
        fputs("(set-logic ALL)\n", f);
        ind_emit_spec_decls_and_axioms(arena, f, NULL, defs, spec_names.count);
        for (uint32_t pi = 0; pi < fn->param_count; ++pi)
            fprintf(f, "(declare-const v_%s %s)\n", fn->params[pi].name, ind_sort_for_type(arena, NULL, fn->params[pi].type));
        fputs("(assert ", f);
        emit_ind_expr_smt(f, req, NULL, NULL, NULL, 0);
        fputs(")\n(assert (not (and", f);
        for (uint32_t i = 0; i < k; ++i)
            fprintf(f, " (>= v_%s 0)", params[i]);
        fputs(")))\n(check-sat)\n", f);
        fclose(f);
        case_smts[qi] = smt; case_lens[qi] = sz;
        case_labels[qi] = arena_strdup(arena, "nonnegativity(all >= 0)");
        qi++;
    }
    {
        char *smt = NULL; size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) {
            for (uint32_t j = 0; j < qi; ++j) free(case_smts[j]);
            return WKY_CONTRACT_SOLVER_ERROR;
        }
        fputs("(set-logic ALL)\n", f);
        ind_emit_spec_decls_and_axioms(arena, f, NULL, defs, spec_names.count);
        for (uint32_t pi = 0; pi < fn->param_count; ++pi)
            fprintf(f, "(declare-const v_%s %s)\n", fn->params[pi].name, ind_sort_for_type(arena, NULL, fn->params[pi].type));
        fputs("(assert (and", f);
        for (uint32_t i = 0; i < k; ++i)
            fprintf(f, " (>= v_%s 0)", params[i]);
        fputs("))\n", f);

        const char **brj = arena_alloc(arena, sizeof(*brj) * k);
        fputs("(assert (forall (", f);
        for (uint32_t i = 0; i < k; ++i) {
            char jnm[32];
            snprintf(jnm, sizeof(jnm), "ind_j%u", i + 1u);
            brj[i] = arena_strdup(arena, jnm);
            if (i) fputc(' ', f);
            fprintf(f, "(%s Int)", brj[i]);
        }
        fputs(") (=> (and", f);
        for (uint32_t i = 0; i < k; ++i)
            fprintf(f, " (<= 0 %s)", brj[i]);
        /* Lexicographic strict decrease: OR_{m=0..k-1} ((AND_{j<m} ind_j == v_p) && ind_m < v_p) */
        fputs(" (or", f);
        for (uint32_t m = 0; m < k; ++m) {
            if (m == 0) {
                fprintf(f, " (< %s v_%s)", brj[0], params[0]);
            } else {
                fputs(" (and", f);
                for (uint32_t j = 0; j < m; ++j)
                    fprintf(f, " (= %s v_%s)", brj[j], params[j]);
                fprintf(f, " (< %s v_%s))", brj[m], params[m]);
            }
        }
        fputs(")) ", f);
        if (req) {
            fputs("(=> ", f);
            emit_ind_expr_smt(f, req, NULL, params, brj, k);
            fputc(' ', f);
            emit_ind_expr_smt(f, goal, NULL, params, brj, k);
            fputc(')', f);
        } else {
            emit_ind_expr_smt(f, goal, NULL, params, brj, k);
        }
        fputs(")))\n", f);
        if (req) {
            fputs("(assert ", f);
            emit_ind_expr_smt(f, req, NULL, NULL, NULL, 0);
            fputs(")\n", f);
        }
        fputs("(assert (not (and true", f);
        ind_emit_div_nz_conj(f, goal, NULL, NULL, NULL, 0);
        fputc(' ', f);
        emit_ind_expr_smt(f, goal, NULL, NULL, NULL, 0);
        fputs(")))\n(check-sat)\n", f);
        fclose(f);
        char lbl[256];
        snprintf(lbl, sizeof(lbl), "lexicographic_step((%s))", fn->assurance.induction_param);
        case_smts[qi] = smt; case_lens[qi] = sz; case_labels[qi] = arena_strdup(arena, lbl);
        qi++;
    }
    WkyContractStatus st = ind_run_queries(arena, mod, fn, fn->assurance.induction_param,
                                           case_smts, case_lens, case_labels, qi,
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
    if (mod->lean_fallback_mode == WKY_LEAN_FALLBACK_REQUIRE) {
        WkyContractStatus lst = wky_try_lean_nested_rec_fallback(
            arena, mod, fn, "@induction routed via --lean-fallback=require", "spec",
            diag_out, err_buf, err_cap);
        if (lst == WKY_CONTRACT_OK) {
            fn->evidence.contracts = WKY_PROP_VERIFIED;
            fn->evidence.total = WKY_PROP_VERIFIED;
            fn->evidence.no_abort = WKY_PROP_VERIFIED;
        }
        return lst;
    }
    const char *raw_ip = fn->assurance.induction_param;
    int force_strong = 0;
    while (*raw_ip && isspace((unsigned char)*raw_ip)) raw_ip++;
    if (!strncmp(raw_ip, "strong", 6) && isspace((unsigned char)raw_ip[6])) {
        force_strong = 1;
        raw_ip += 6;
        while (*raw_ip && isspace((unsigned char)*raw_ip)) raw_ip++;
    }
    iparam = raw_ip;
    if (strchr(raw_ip, ',')) {
        uint32_t k = 0, cap = 4;
        const char **params = arena_alloc(arena, sizeof(*params) * cap);
        int *pidxs = arena_alloc(arena, sizeof(*pidxs) * cap);
        int *is_uns = arena_alloc(arena, sizeof(*is_uns) * cap);
        const char *cur = raw_ip;
        for (;;) {
            while (*cur && isspace((unsigned char)*cur)) cur++;
            const char *cma = strchr(cur, ',');
            size_t len = cma ? (size_t)(cma - cur) : strlen(cur);
            while (len > 0 && isspace((unsigned char)cur[len - 1])) len--;
            if (len == 0) {
                snprintf(err_buf, err_cap, "%s: @induction(%s) contains an empty parameter name",
                         fn->name, fn->assurance.induction_param);
                record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                     "induction", fn->assurance.induction_param, NULL, err_buf);
                return WKY_CONTRACT_VIOLATED;
            }
            char *nm = arena_alloc(arena, len + 1);
            memcpy(nm, cur, len); nm[len] = '\0';
            int pidx = -1, u = 0;
            for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                if (fn->params[pi].name && !strcmp(fn->params[pi].name, nm)) { pidx = (int)pi; break; }
            }
            if (pidx < 0 || !ind_is_int_type(fn->params[pidx].type, &u)) {
                snprintf(err_buf, err_cap, "%s: @induction(%s) requires distinct integer parameters (bad: '%s')",
                         fn->name, fn->assurance.induction_param, nm);
                record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                     "induction", fn->assurance.induction_param, NULL, err_buf);
                return WKY_CONTRACT_VIOLATED;
            }
            for (uint32_t prev = 0; prev < k; ++prev) {
                if (pidxs[prev] == pidx) {
                    snprintf(err_buf, err_cap, "%s: @induction(%s) repeats parameter '%s'",
                             fn->name, fn->assurance.induction_param, nm);
                    record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                         "induction", fn->assurance.induction_param, NULL, err_buf);
                    return WKY_CONTRACT_VIOLATED;
                }
            }
            if (k == cap) {
                uint32_t ncap = cap * 2u;
                const char **np = arena_alloc(arena, sizeof(*np) * ncap);
                int *ni = arena_alloc(arena, sizeof(*ni) * ncap);
                int *nu = arena_alloc(arena, sizeof(*nu) * ncap);
                memcpy(np, params, sizeof(*np) * k);
                memcpy(ni, pidxs, sizeof(*ni) * k);
                memcpy(nu, is_uns, sizeof(*nu) * k);
                params = np; pidxs = ni; is_uns = nu; cap = ncap;
            }
            params[k] = nm; pidxs[k] = pidx; is_uns[k] = u; k++;
            if (!cma) break;
            cur = cma + 1;
        }
        IndParser ep = { .p = fn->ensures_expr, .arena = arena };
        IndExpr *goal = ind_parse_expr(&ep);
        ind_ws(&ep);
        if (!goal || ep.failed || *ep.p != '\0') {
            snprintf(err_buf, err_cap, "%s: failed to parse @induction ensures: %s",
                     fn->name, ep.err[0] ? ep.err : "trailing tokens");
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
                return WKY_CONTRACT_VIOLATED;
            }
        }
        return verify_lex_nat_induction(arena, mod, fn, params, pidxs, is_uns, k,
                                        goal, req, cpc_pin_verified, diag_out, err_buf, err_cap);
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
        return verify_nat_induction_ex(arena, mod, fn, iparam, pidx, is_unsigned, force_strong,
                                       goal, req, cpc_pin_verified, diag_out, err_buf, err_cap);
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
