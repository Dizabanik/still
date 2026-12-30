#include "contract_check_internal.h"
#include <limits.h>

/* ============================================================================
 * Interprocedural helper summary inference & --explain-contracts reporting.
 *
 * Hard soundness rules:
 *   1. Never modifies a function's declared `requires_expr` / `ensures_expr`.
 *   2. Never installs an inferred precondition as a public restriction.
 *   3. Every candidate summary is independently verified by `verify_func_body`
 *      and checked for domain inhabitation before any caller may use it.
 *   4. Shared-body `MIR_INSN_PROVED_TRAP_FREE` flags are installed ONLY when
 *      ALL call sites across the entire module discharged the inferred domain
 *      and the helper is private, non-C-ABI, and not address-taken.
 * ============================================================================ */

static const char *ifmt(Arena *arena, const char *fmt, ...) {
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    if (n < 0) { va_end(ap2); return ""; }
    char *buf = arena_alloc(arena, (size_t)n + 1u);
    vsnprintf(buf, (size_t)n + 1u, fmt, ap2);
    va_end(ap2);
    return buf;
}

static int int_type_bounds(const MirType *t, int *is_signed_out, uint32_t *bits_out,
                           __int128 *min_out, unsigned __int128 *max_out) {
    if (!t) return 0;
    int sgn = 0;
    uint32_t w = 0;
    switch (t->kind) {
    case MIR_TY_I8:   sgn = 1; w = 8;   break;
    case MIR_TY_I16:  sgn = 1; w = 16;  break;
    case MIR_TY_I32:  sgn = 1; w = 32;  break;
    case MIR_TY_I64:  sgn = 1; w = 64;  break;
    case MIR_TY_I128: sgn = 1; w = 128; break;
    case MIR_TY_U8:   sgn = 0; w = 8;   break;
    case MIR_TY_U16:  sgn = 0; w = 16;  break;
    case MIR_TY_U32:  sgn = 0; w = 32;  break;
    case MIR_TY_U64:  sgn = 0; w = 64;  break;
    case MIR_TY_U128: sgn = 0; w = 128; break;
    default: return 0;
    }
    if (is_signed_out) *is_signed_out = sgn;
    if (bits_out) *bits_out = w;
    if (min_out) {
        if (!sgn) *min_out = 0;
        else if (w == 128) *min_out = (__int128)((unsigned __int128)1u << 127);
        else *min_out = -((__int128)1 << (w - 1));
    }
    if (max_out) {
        if (w == 128) {
            unsigned __int128 all = ~((unsigned __int128)0);
            *max_out = sgn ? (all >> 1) : all;
        } else {
            *max_out = sgn ? (((unsigned __int128)1u << (w - 1)) - 1u)
                           : (((unsigned __int128)1u << w) - 1u);
        }
    }
    return 1;
}

static const char *fmt_s128(Arena *arena, __int128 v) {
    char buf[64];
    int pos = (int)sizeof(buf) - 1;
    buf[pos] = '\0';
    int neg = (v < 0);
    unsigned __int128 u = neg ? (unsigned __int128)(-(v + 1)) + 1u : (unsigned __int128)v;
    if (u == 0) buf[--pos] = '0';
    while (u > 0) {
        buf[--pos] = (char)('0' + (int)(u % 10u));
        u /= 10u;
    }
    if (neg) buf[--pos] = '-';
    return arena_strdup(arena, buf + pos);
}

static const char *fmt_u128(Arena *arena, unsigned __int128 u) {
    char buf[64];
    int pos = (int)sizeof(buf) - 1;
    buf[pos] = '\0';
    if (u == 0) buf[--pos] = '0';
    while (u > 0) {
        buf[--pos] = (char)('0' + (int)(u % 10u));
        u /= 10u;
    }
    return arena_strdup(arena, buf + pos);
}

static int is_scalar_infer_type(const MirType *t) {
    if (!t) return 0;
    return t->kind == MIR_TY_BOOL || int_type_bounds(t, NULL, NULL, NULL, NULL);
}

static int is_true_expr(const char *e) {
    return !e || !e[0] || !strcmp(e, "true");
}

static const char *conjoin_clean(Arena *arena, const char *a, const char *b) {
    if (is_true_expr(a)) return is_true_expr(b) ? "true" : b;
    if (is_true_expr(b)) return a;
    if (!strcmp(a, b)) return a;
    /* Avoid duplicate top-level substring when already exact conjunct. */
    return ifmt(arena, "(%s) && (%s)", a, b);
}

static int str_is_ident_ch(char c) {
    return isalnum((unsigned char)c) || c == '_';
}

/* Substitute identifier tokens `name -> repl` in a contract expression string,
 * skipping member accesses (`.name`) and `old(name)` when `skip_old` is 0. */
static const char *subst_idents(Arena *arena, const char *expr,
                                const char *const *names, const char *const *repls,
                                uint32_t cnt) {
    if (!expr || !expr[0] || cnt == 0) return expr;
    size_t len = strlen(expr);
    size_t cap = len * 2u + 64u;
    char *out = malloc(cap);
    if (!out) return NULL;
    size_t oi = 0;
    for (size_t i = 0; i < len;) {
        if (isalpha((unsigned char)expr[i]) || expr[i] == '_') {
            size_t s = i;
            while (i < len && str_is_ident_ch(expr[i])) i++;
            size_t wl = i - s;
            int is_member = (s > 0 && expr[s - 1] == '.');
            const char *rep = NULL;
            if (!is_member) {
                for (uint32_t k = 0; k < cnt; ++k) {
                    if (names[k] && strlen(names[k]) == wl &&
                        !strncmp(names[k], expr + s, wl)) {
                        rep = repls[k];
                        break;
                    }
                }
            }
            if (rep) {
                size_t rl = strlen(rep);
                while (oi + rl + 4u >= cap) {
                    cap *= 2u;
                    char *g = realloc(out, cap);
                    if (!g) { free(out); return NULL; }
                    out = g;
                }
                out[oi++] = '(';
                memcpy(out + oi, rep, rl);
                oi += rl;
                out[oi++] = ')';
            } else {
                while (oi + wl + 2u >= cap) {
                    cap *= 2u;
                    char *g = realloc(out, cap);
                    if (!g) { free(out); return NULL; }
                    out = g;
                }
                memcpy(out + oi, expr + s, wl);
                oi += wl;
            }
        } else {
            if (oi + 2u >= cap) {
                cap *= 2u;
                char *g = realloc(out, cap);
                if (!g) { free(out); return NULL; }
                out = g;
            }
            out[oi++] = expr[i++];
        }
    }
    out[oi] = '\0';
    const char *res = arena_strdup(arena, out);
    free(out);
    return res;
}

static int func_is_infer_candidate(const MirFunc *fn, const ContractCallGraph *cg, uint32_t fi) {
    if (!fn || fn->is_extern || fn->is_pub || fn->is_c_abi || fn->block_count == 0) return 0;
    if (cg->addr_taken[fi]) return 0;
    if (cg->self_loop[fi] || cg->scc_size[cg->scc_id[fi]] > 1) return 0;
    if (fn->requires_expr && fn->requires_expr[0]) return 0;
    if (fn->assurance.is_draft || fn->is_unsafe || fn->assurance.is_spec_fn ||
        fn->assurance.is_proof_fn || fn->assurance.is_math_fn || fn->assurance.is_boundary) return 0;
    if (fn->name && !strcmp(fn->name, "__wky_globals_init")) return 0;
    return 1;
}

static int func_has_backedge(const MirFunc *fn) {
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirTerm *t = &fn->blocks[bi].term;
        if (t->kind == MIR_TERM_BR && t->target <= bi) return 1;
        if (t->kind == MIR_TERM_COND_BR && (t->target <= bi || t->else_target <= bi)) return 1;
    }
    return 0;
}

static int topo_sort_dag_funcs(Arena *arena, const MirModule *mod, const ContractCallGraph *cg,
                                uint32_t **order_out) {
    uint32_t nf = cg->nf;
    if (nf == 0) { *order_out = NULL; return 0; }
    unsigned char *state = calloc(nf, 1); /* 0=unvisited, 1=visiting, 2=done */
    uint32_t *order = arena_alloc(arena, sizeof(*order) * nf);
    uint32_t on = 0;
    if (!state) return 0;

    /* Iterative DFS postorder so callees appear before callers. */
    uint32_t *stk_u = calloc(nf * 2u + 4u, sizeof(uint32_t));
    uint32_t *stk_i = calloc(nf * 2u + 4u, sizeof(uint32_t));
    if (!stk_u || !stk_i) { free(state); free(stk_u); free(stk_i); return 0; }
    (void)mod;
    for (uint32_t root = 0; root < nf; ++root) {
        if (state[root] != 0) continue;
        uint32_t sp = 0;
        state[root] = 1;
        stk_u[sp] = root;
        stk_i[sp] = 0;
        sp++;
        while (sp > 0) {
            uint32_t u = stk_u[sp - 1];
            uint32_t ei = stk_i[sp - 1];
            if (ei < cg->adj_cnt[u]) {
                stk_i[sp - 1]++;
                int v = cg->adj[u][ei];
                if (v >= 0 && (uint32_t)v < nf && state[v] == 0) {
                    state[v] = 1;
                    stk_u[sp] = (uint32_t)v;
                    stk_i[sp] = 0;
                    sp++;
                }
            } else {
                state[u] = 2;
                order[on++] = u;
                sp--;
            }
        }
    }
    free(state);
    free(stk_u);
    free(stk_i);
    *order_out = order;
    return (int)on;
}

static const char *build_writes_desc(Arena *arena, const MirModule *mod, const MirFunc *fn) {
    char buf[512];
    size_t pos = 0;
    buf[0] = '\0';
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT ||
            (fn->params[pi].type &&
             (fn->params[pi].type->kind == MIR_TY_VIEW_SLICE ||
              fn->params[pi].type->kind == MIR_TY_VIEW_REF ||
              fn->params[pi].type->kind == MIR_TY_STRIDE) &&
             fn->params[pi].type->access == MIR_ORIGIN_MUT)) {
            int n = snprintf(buf + pos, sizeof(buf) - pos, "%s%s %s",
                             pos ? ", " : "",
                             fn->params[pi].mode == MIR_MODE_OUT ? "out" : "mut",
                             fn->params[pi].name ? fn->params[pi].name : "?");
            if (n > 0 && pos + (size_t)n < sizeof(buf)) pos += (size_t)n;
        }
    }
    int writes_global = 0;
    for (uint32_t bi = 0; bi < fn->block_count && !writes_global; ++bi) {
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
            const MirInst *in = &fn->blocks[bi].insts[ii];
            if (in->op == MIR_OP_GLOBAL_STORE) { writes_global = 1; break; }
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *c = mir_find_func(mod, in->callee_name);
                if (c && !c->assurance.is_pure && c->inferred_summary &&
                    c->inferred_summary->writes_desc &&
                    strstr(c->inferred_summary->writes_desc, "global")) {
                    writes_global = 1;
                    break;
                }
            }
        }
    }
    if (writes_global) {
        int n = snprintf(buf + pos, sizeof(buf) - pos, "%sglobals", pos ? ", " : "");
        if (n > 0 && pos + (size_t)n < sizeof(buf)) pos += (size_t)n;
    }
    return pos ? arena_strdup(arena, buf) : "none";
}

/* Format a checked binop safety predicate in exact mathematical-integer syntax. */
static const char *binop_safety_expr(Arena *arena, const MirType *dt, MirSubOp sub,
                                     const char *ls, const char *rs) {
    int sgn = 0;
    uint32_t w = 0;
    __int128 mn = 0;
    unsigned __int128 mx = 0;
    if (!ls || !rs || !int_type_bounds(dt, &sgn, &w, &mn, &mx)) return NULL;
    if (sub == MIR_BIN_ADD) {
        if (!sgn) return ifmt(arena, "(%s) + (%s) <= %s", ls, rs, fmt_u128(arena, mx));
        return ifmt(arena, "%s <= (%s) + (%s) && (%s) + (%s) <= %s",
                    fmt_s128(arena, mn), ls, rs, ls, rs, fmt_s128(arena, mx));
    }
    if (sub == MIR_BIN_SUB) {
        if (!sgn) return ifmt(arena, "(%s) <= (%s)", rs, ls);
        return ifmt(arena, "%s <= (%s) - (%s) && (%s) - (%s) <= %s",
                    fmt_s128(arena, mn), ls, rs, ls, rs, fmt_s128(arena, mx));
    }
    if (sub == MIR_BIN_MUL) {
        if (!sgn) return ifmt(arena, "(%s) * (%s) <= %s", ls, rs, fmt_u128(arena, mx));
        return ifmt(arena, "%s <= (%s) * (%s) && (%s) * (%s) <= %s",
                    fmt_s128(arena, mn), ls, rs, ls, rs, fmt_s128(arena, mx));
    }
    if (sub == MIR_BIN_DIV || sub == MIR_BIN_MOD) {
        if (!sgn) return ifmt(arena, "(%s) != 0", rs);
        return ifmt(arena, "(%s) != 0 && !((%s) == %s && (%s) == -1)",
                    rs, ls, fmt_s128(arena, mn), rs);
    }
    if (sub == MIR_BIN_SHL || sub == MIR_BIN_SHR) {
        if (!sgn) return ifmt(arena, "(%s) < %u", rs, w);
        return ifmt(arena, "0 <= (%s) && (%s) < %u", rs, rs, w);
    }
    return NULL;
}

static const char *mir_bin_sym(MirSubOp sub) {
    switch (sub) {
    case MIR_BIN_ADD: return "+";
    case MIR_BIN_SUB: return "-";
    case MIR_BIN_MUL: return "*";
    case MIR_BIN_DIV: return "/";
    case MIR_BIN_MOD: return "%";
    case MIR_BIN_AND: return "&";
    case MIR_BIN_OR:  return "|";
    case MIR_BIN_XOR: return "^";
    default: return NULL;
    }
}

static const char *mir_cmp_sym(MirSubOp sub) {
    switch (sub) {
    case MIR_CMP_EQ: return "==";
    case MIR_CMP_NE: return "!=";
    case MIR_CMP_LT: return "<";
    case MIR_CMP_LE: return "<=";
    case MIR_CMP_GT: return ">";
    case MIR_CMP_GE: return ">=";
    default: return NULL;
    }
}

/* Forward symbolic pass for DAG helper: produces entry-parameter expressions
 * for checked operations, exit `mut` parameter equations, and return equation. */
typedef struct {
    const char *expr;       /* expression in terms of entry param names */
    int valid;
    int is_bool;
    int is_slice_len;
    const char *len_expr;
} InferVal;

static int infer_is_neg_pair(const char *a, const char *b, const char **pos_out) {
    if (!a || !b) return 0;
    size_t la = strlen(a), lb = strlen(b);
    if (la == lb + 3u && a[0] == '!' && a[1] == '(' && a[la - 1] == ')' && !strncmp(a + 2, b, lb)) {
        if (pos_out) *pos_out = b;
        return 1;
    }
    if (lb == la + 3u && b[0] == '!' && b[1] == '(' && b[lb - 1] == ')' && !strncmp(b + 2, a, la)) {
        if (pos_out) *pos_out = a;
        return 1;
    }
    return 0;
}

static int infer_split_complement_pc(Arena *arena, const char *a, const char *b,
                                     const char **prefix_out,
                                     const char **a_cond_out,
                                     const char **b_cond_out) {
    const char *pos = NULL;
    if (infer_is_neg_pair(a, b, &pos)) {
        if (prefix_out) *prefix_out = "true";
        if (a_cond_out) *a_cond_out = a;
        if (b_cond_out) *b_cond_out = b;
        return 1;
    }
    if (!a || !b) return 0;
    size_t la = strlen(a), lb = strlen(b);
    if (la < 9u || lb < 9u || a[0] != '(' || b[0] != '(' || a[la - 1] != ')' || b[lb - 1] != ')')
        return 0;
    /* Find the top-level `) && (` split by tracking parenthesis depth. */
    size_t sa = 0, sb = 0;
    int depth = 0;
    for (size_t i = 0; i + 6u <= la; ++i) {
        if (a[i] == '(') depth++;
        else if (a[i] == ')') {
            depth--;
            if (depth == 0 && !strncmp(a + i, ") && (", 6)) { sa = i; break; }
        }
    }
    depth = 0;
    for (size_t i = 0; i + 6u <= lb; ++i) {
        if (b[i] == '(') depth++;
        else if (b[i] == ')') {
            depth--;
            if (depth == 0 && !strncmp(b + i, ") && (", 6)) { sb = i; break; }
        }
    }
    if (!sa || !sb || sa != sb || strncmp(a + 1, b + 1, sa - 1) != 0) return 0;
    size_t pa = sa - 1;
    size_t lca = la - 1 - (sa + 6u);
    size_t lcb = lb - 1 - (sb + 6u);
    char *bp = arena_alloc(arena, pa + 1u);
    char *ba = arena_alloc(arena, lca + 1u);
    char *bb = arena_alloc(arena, lcb + 1u);
    memcpy(bp, a + 1, pa); bp[pa] = '\0';
    memcpy(ba, a + sa + 6u, lca); ba[lca] = '\0';
    memcpy(bb, b + sb + 6u, lcb); bb[lcb] = '\0';
    if (!infer_is_neg_pair(ba, bb, &pos)) return 0;
    (void)pos;
    if (prefix_out) *prefix_out = bp;
    if (a_cond_out) *a_cond_out = ba;
    if (b_cond_out) *b_cond_out = bb;
    return 1;
}

static void infer_join_edge(Arena *arena, uint32_t lc,
                            unsigned char *bb_reached, InferVal **bb_env, const char **bb_pc,
                            uint32_t target, const InferVal *env, const char *pc) {
    if (!bb_reached[target]) {
        InferVal *cp = arena_alloc(arena, sizeof(*cp) * lc);
        memcpy(cp, env, sizeof(*cp) * lc);
        bb_env[target] = cp;
        bb_pc[target] = pc;
        bb_reached[target] = 1;
        return;
    }
    const char *old_pc = bb_pc[target] ? bb_pc[target] : "true";
    const char *new_pc = pc ? pc : "true";
    const char *pfx = NULL, *ac = NULL, *bc = NULL;
    int is_comp = infer_split_complement_pc(arena, old_pc, new_pc, &pfx, &ac, &bc);

    InferVal *je = bb_env[target];
    for (uint32_t li = 0; li < lc; ++li) {
        if (je[li].valid && env[li].valid && je[li].expr && env[li].expr &&
            !strcmp(je[li].expr, env[li].expr)) continue;
        if (je[li].is_slice_len && env[li].is_slice_len && je[li].len_expr && env[li].len_expr &&
            !strcmp(je[li].len_expr, env[li].len_expr)) continue;
        if (is_comp && je[li].valid && env[li].valid && je[li].is_bool && env[li].is_bool &&
            je[li].expr && env[li].expr &&
            strlen(je[li].expr) + strlen(env[li].expr) + strlen(ac) + strlen(bc) < 1024u) {
            if (!strcmp(je[li].expr, "true")) {
                je[li] = (InferVal){ .expr = ifmt(arena, "(%s) || (%s)", ac, env[li].expr),
                                     .valid = 1, .is_bool = 1 };
                continue;
            }
            if (!strcmp(env[li].expr, "true")) {
                je[li] = (InferVal){ .expr = ifmt(arena, "(%s) || (%s)", bc, je[li].expr),
                                     .valid = 1, .is_bool = 1 };
                continue;
            }
            if (!strcmp(je[li].expr, "false")) {
                je[li] = (InferVal){ .expr = ifmt(arena, "(%s) && (%s)", bc, env[li].expr),
                                     .valid = 1, .is_bool = 1 };
                continue;
            }
            if (!strcmp(env[li].expr, "false")) {
                je[li] = (InferVal){ .expr = ifmt(arena, "(%s) && (%s)", ac, je[li].expr),
                                     .valid = 1, .is_bool = 1 };
                continue;
            }
        }
        je[li] = (InferVal){0};
    }
    if (is_comp) {
        bb_pc[target] = pfx;
    } else if (!strcmp(old_pc, new_pc)) {
        bb_pc[target] = old_pc;
    } else if (!is_true_expr(old_pc) && !is_true_expr(new_pc) &&
               strlen(old_pc) + strlen(new_pc) < 1024u) {
        bb_pc[target] = ifmt(arena, "(%s) || (%s)", old_pc, new_pc);
    } else {
        bb_pc[target] = "true";
    }
}

static int expr_only_uses_params(const MirFunc *fn, const char *expr) {
    if (!expr || !expr[0]) return 0;
    size_t len = strlen(expr);
    for (size_t i = 0; i < len;) {
        if (isalpha((unsigned char)expr[i]) || expr[i] == '_') {
            size_t s = i;
            while (i < len && str_is_ident_ch(expr[i])) i++;
            size_t wl = i - s;
            if (s > 0 && expr[s - 1] == '.') continue; /* `.len` */
            if (wl == 4 && !strncmp(expr + s, "true", 4)) continue;
            if (wl == 5 && !strncmp(expr + s, "false", 5)) continue;
            if (wl == 3 && !strncmp(expr + s, "old", 3)) continue;
            int found = 0;
            for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                const char *pn = fn->params[pi].name;
                if (pn && strlen(pn) == wl && !strncmp(pn, expr + s, wl)) {
                    found = 1;
                    break;
                }
            }
            if (!found) return 0;
        } else {
            i++;
        }
    }
    return 1;
}

static const char *binop_safety_reason_ex(const MirType *dt, MirSubOp sub) {
    int sgn = 0;
    (void)int_type_bounds(dt, &sgn, NULL, NULL, NULL);
    if (sub == MIR_BIN_DIV || sub == MIR_BIN_MOD) return "division/modulo by zero possible under @no_abort";
    if (sub == MIR_BIN_SHL || sub == MIR_BIN_SHR) return "shift count out of range possible under @no_abort";
    if (sub == MIR_BIN_ADD) return sgn ? "checked signed ADD may overflow under @no_abort"
                                       : "checked unsigned ADD may overflow under @no_abort";
    if (sub == MIR_BIN_SUB) return sgn ? "checked signed SUB may overflow under @no_abort"
                                       : "checked unsigned SUB may underflow under @no_abort";
    if (sub == MIR_BIN_MUL) return sgn ? "checked signed MUL may overflow under @no_abort"
                                       : "checked unsigned MUL may overflow under @no_abort";
    return "arithmetic overflow possible under @no_abort";
}

static const char *binop_safety_hint(MirSubOp sub) {
    if (sub == MIR_BIN_ADD)
        return "add `@requires(rhs <= MAX - lhs)` (or guard with `if (rhs <= MAX - lhs)`) before adding";
    if (sub == MIR_BIN_SUB)
        return "add `@requires(rhs <= lhs)` (or guard subtraction) before subtracting";
    if (sub == MIR_BIN_DIV || sub == MIR_BIN_MOD)
        return "guard divisor != 0 before dividing/taking modulo";
    if (sub == MIR_BIN_SHL || sub == MIR_BIN_SHR)
        return "guard shift count < bit width before shifting";
    return "establish the callee's precondition before the call (state may have changed at an earlier call)";
}

static void infer_dag_summary(Arena *arena, const MirModule *mod, const MirFunc *fn,
                              const char **req_out, const char **req_reason_out,
                              const char **req_hint_out,
                              const char **req_chain_out, const char **ens_out) {
    *req_out = NULL;
    if (req_reason_out) *req_reason_out = NULL;
    if (req_hint_out) *req_hint_out = NULL;
    if (req_chain_out) *req_chain_out = NULL;
    *ens_out = NULL;
    if (!fn || fn->block_count == 0 || func_has_backedge(fn)) return;
    if (fn->block_count > 32) return;
    uint32_t lc = fn->local_count;
    uint32_t nb = fn->block_count;
    if (lc == 0 || lc > 512) return;

    /* Per-block entry symbolic environment (simple single-pass DAG with join clearing). */
    InferVal **bb_env = arena_alloc(arena, sizeof(*bb_env) * nb);
    const char **bb_pc = arena_alloc(arena, sizeof(*bb_pc) * nb);
    unsigned char *bb_reached = arena_alloc(arena, nb);
    memset(bb_env, 0, sizeof(*bb_env) * nb);
    memset(bb_pc, 0, sizeof(*bb_pc) * nb);
    memset(bb_reached, 0, nb);

    InferVal *entry = arena_alloc(arena, sizeof(*entry) * lc);
    memset(entry, 0, sizeof(*entry) * lc);
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        uint32_t lid = fn->params[pi].local_id;
        if (lid >= lc || !fn->params[pi].name) continue;
        const MirType *pt = fn->params[pi].type;
        if (is_scalar_infer_type(pt)) {
            entry[lid] = (InferVal){
                .expr = fn->params[pi].name,
                .valid = 1,
                .is_bool = (pt->kind == MIR_TY_BOOL)
            };
        } else if (pt && (pt->kind == MIR_TY_VIEW_SLICE || pt->kind == MIR_TY_STRIDE)) {
            entry[lid] = (InferVal){
                .is_slice_len = 1,
                .len_expr = ifmt(arena, "%s.len", fn->params[pi].name)
            };
        } else if (pt && pt->kind == MIR_TY_ARRAY) {
            entry[lid] = (InferVal){
                .is_slice_len = 1,
                .len_expr = fmt_u128(arena, pt->array_len)
            };
        }
    }
    bb_env[0] = entry;
    bb_pc[0] = "true";
    bb_reached[0] = 1;

    const char *req_acc = "true";
    const char *req_reason = NULL;
    const char *req_hint = NULL;
    const char *req_chain = NULL;
    uint32_t req_terms = 0;
    const char *ret_expr = NULL;
    int ret_cnt = 0;
    int has_branch_ret = 0;
    const char *mut_cond_exprs[16] = {0};
    int mut_ok[16];
    for (uint32_t pi = 0; pi < fn->param_count && pi < 16; ++pi) mut_ok[pi] = 1;

    /* Simple single-exit / diamond return tracking for 1-3 block DAGs like `fill` and `debit`. */
    const char *ret_pcs[8] = {0};
    const char *ret_vals[8] = {0};
    const char *mut_vals[8][16];
    memset(mut_vals, 0, sizeof(mut_vals));

    for (uint32_t bi = 0; bi < nb; ++bi) {
        if (!bb_reached[bi]) continue;
        InferVal *env = arena_alloc(arena, sizeof(*env) * lc);
        memcpy(env, bb_env[bi], sizeof(*env) * lc);
        const char *pc = bb_pc[bi] ? bb_pc[bi] : "true";
        const MirBlock *blk = &fn->blocks[bi];

        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            switch (in->op) {
            case MIR_OP_CONST_INT:
                if (in->dst_local < lc) {
                    const MirType *dt = fn->locals[in->dst_local].type;
                    int sgn = 0;
                    int_type_bounds(dt, &sgn, NULL, NULL, NULL);
                    const char *cs = sgn ? fmt_s128(arena, (__int128)in->int_imm)
                                         : fmt_u128(arena, (unsigned __int128)(uint64_t)in->int_imm);
                    if (in->has_int_imm_hi && dt && (dt->kind == MIR_TY_I128 || dt->kind == MIR_TY_U128)) {
                        unsigned __int128 u = ((unsigned __int128)in->int_imm_hi << 64) |
                                              (unsigned __int128)(uint64_t)in->int_imm;
                        cs = sgn ? fmt_s128(arena, (__int128)u) : fmt_u128(arena, u);
                    }
                    env[in->dst_local] = (InferVal){ .expr = cs, .valid = 1 };
                }
                break;
            case MIR_OP_CONST_BOOL:
                if (in->dst_local < lc)
                    env[in->dst_local] = (InferVal){ .expr = in->int_imm ? "true" : "false", .valid = 1, .is_bool = 1 };
                break;
            case MIR_OP_COPY:
            case MIR_OP_MOVE:
            case MIR_OP_LOAD:
                if (in->dst_local < lc) {
                    if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc) {
                        env[in->dst_local] = env[in->src_path.root_local];
                    } else if (in->has_src_path && in->src_path.proj_count == 1 &&
                               in->src_path.projs[0].kind == MIR_PROJ_INDEX &&
                               in->src_path.root_local < lc &&
                               env[in->src_path.root_local].is_slice_len) {
                        /* Record index bounds obligation on slice/array load! */
                        const MirSymExpr *ix = &in->src_path.projs[0].index_expr;
                        const char *ixs = NULL;
                        if (ix->kind == MIR_SYM_CONST) ixs = fmt_s128(arena, (__int128)ix->value);
                        else if (ix->kind == MIR_SYM_LOCAL && ix->local_id < lc && env[ix->local_id].valid)
                            ixs = env[ix->local_id].expr;
                        if (ixs && env[in->src_path.root_local].len_expr && req_terms < 16) {
                            const char *cond = ifmt(arena, "0 <= (%s) && (%s) < (%s)",
                                                    ixs, ixs, env[in->src_path.root_local].len_expr);
                            if (expr_only_uses_params(fn, cond)) {
                                const char *g = is_true_expr(pc) ? cond : ifmt(arena, "!(%s) || (%s)", pc, cond);
                                req_acc = conjoin_clean(arena, req_acc, g);
                                if (!req_reason) req_reason = "slice/array bounds";
                                if (!req_chain) req_chain = fn->name;
                                req_terms++;
                            }
                        }
                        env[in->dst_local] = (InferVal){0};
                    } else {
                        env[in->dst_local] = (InferVal){0};
                    }
                }
                break;
            case MIR_OP_SLICE_LEN:
                if (in->dst_local < lc) {
                    if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc &&
                        env[in->src_path.root_local].is_slice_len &&
                        env[in->src_path.root_local].len_expr) {
                        env[in->dst_local] = (InferVal){ .expr = env[in->src_path.root_local].len_expr, .valid = 1 };
                    } else {
                        env[in->dst_local] = (InferVal){0};
                    }
                }
                break;
            case MIR_OP_STORE:
            case MIR_OP_REINIT:
                if (in->has_dst_path && in->dst_path.proj_count == 0 && in->dst_path.root_local < lc) {
                    if (in->has_src_path && in->src_path.proj_count == 0 && in->src_path.root_local < lc)
                        env[in->dst_path.root_local] = env[in->src_path.root_local];
                    else
                        env[in->dst_path.root_local] = (InferVal){0};
                } else if (in->has_dst_path && in->dst_path.proj_count == 1 &&
                           in->dst_path.projs[0].kind == MIR_PROJ_INDEX &&
                           in->dst_path.root_local < lc &&
                           env[in->dst_path.root_local].is_slice_len) {
                    const MirSymExpr *ix = &in->dst_path.projs[0].index_expr;
                    const char *ixs = NULL;
                    if (ix->kind == MIR_SYM_CONST) ixs = fmt_s128(arena, (__int128)ix->value);
                    else if (ix->kind == MIR_SYM_LOCAL && ix->local_id < lc && env[ix->local_id].valid)
                        ixs = env[ix->local_id].expr;
                    if (ixs && env[in->dst_path.root_local].len_expr && req_terms < 16) {
                        const char *cond = ifmt(arena, "0 <= (%s) && (%s) < (%s)",
                                                ixs, ixs, env[in->dst_path.root_local].len_expr);
                        if (expr_only_uses_params(fn, cond)) {
                            const char *g = is_true_expr(pc) ? cond : ifmt(arena, "!(%s) || (%s)", pc, cond);
                            req_acc = conjoin_clean(arena, req_acc, g);
                            if (!req_reason) req_reason = "slice/array bounds";
                            if (!req_chain) req_chain = fn->name;
                            req_terms++;
                        }
                    }
                }
                break;
            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP:
                if (in->dst_local < lc && in->has_src_path && in->src_path.proj_count == 0 &&
                    in->has_src2_path && in->src2_path.proj_count == 0 &&
                    in->src_path.root_local < lc && in->src2_path.root_local < lc) {
                    InferVal lv = env[in->src_path.root_local];
                    InferVal rv = env[in->src2_path.root_local];
                    const MirType *dt = fn->locals[in->dst_local].type;
                    if (lv.valid && rv.valid && dt && int_type_bounds(dt, NULL, NULL, NULL, NULL)) {
                        if (in->op == MIR_OP_CHECKED_BINOP && req_terms < 16) {
                            const char *cond = binop_safety_expr(arena, dt, in->sub_op, lv.expr, rv.expr);
                            if (cond && expr_only_uses_params(fn, cond)) {
                                const char *g = is_true_expr(pc) ? cond : ifmt(arena, "!(%s) || (%s)", pc, cond);
                                req_acc = conjoin_clean(arena, req_acc, g);
                                if (!req_reason) req_reason = binop_safety_reason_ex(dt, in->sub_op);
                                if (!req_hint) req_hint = binop_safety_hint(in->sub_op);
                                if (!req_chain) req_chain = fn->name;
                                req_terms++;
                            }
                        }
                        const char *bs = mir_bin_sym(in->sub_op);
                        if (in->op == MIR_OP_CHECKED_BINOP && bs &&
                            (in->sub_op == MIR_BIN_ADD || in->sub_op == MIR_BIN_SUB || in->sub_op == MIR_BIN_MUL)) {
                            env[in->dst_local] = (InferVal){
                                .expr = ifmt(arena, "(%s) %s (%s)", lv.expr, bs, rv.expr),
                                .valid = 1
                            };
                        } else {
                            env[in->dst_local] = (InferVal){0};
                        }
                    } else if (lv.valid && rv.valid && lv.is_bool && rv.is_bool &&
                               (in->sub_op == MIR_BIN_AND || in->sub_op == MIR_BIN_OR)) {
                        env[in->dst_local] = (InferVal){
                            .expr = ifmt(arena, "(%s) %s (%s)", lv.expr,
                                         in->sub_op == MIR_BIN_AND ? "&&" : "||", rv.expr),
                            .valid = 1, .is_bool = 1
                        };
                    } else {
                        env[in->dst_local] = (InferVal){0};
                    }
                } else if (in->dst_local < lc) {
                    env[in->dst_local] = (InferVal){0};
                }
                break;
            case MIR_OP_UNOP:
                if (in->dst_local < lc && in->has_src_path && in->src_path.proj_count == 0 &&
                    in->src_path.root_local < lc && env[in->src_path.root_local].valid) {
                    InferVal sv = env[in->src_path.root_local];
                    if (in->sub_op == MIR_UN_NOT && sv.is_bool) {
                        env[in->dst_local] = (InferVal){ .expr = ifmt(arena, "!(%s)", sv.expr), .valid = 1, .is_bool = 1 };
                    } else if (in->sub_op == MIR_UN_NEG && int_type_bounds(fn->locals[in->dst_local].type, NULL, NULL, NULL, NULL)) {
                        int sgn = 0; __int128 mn = 0;
                        int_type_bounds(fn->locals[in->dst_local].type, &sgn, NULL, &mn, NULL);
                        if (sgn && req_terms < 16) {
                            const char *cond = ifmt(arena, "(%s) != %s", sv.expr, fmt_s128(arena, mn));
                            if (expr_only_uses_params(fn, cond)) {
                                const char *g = is_true_expr(pc) ? cond : ifmt(arena, "!(%s) || (%s)", pc, cond);
                                req_acc = conjoin_clean(arena, req_acc, g);
                                if (!req_reason) req_reason = "signed negation overflow";
                                if (!req_chain) req_chain = fn->name;
                                req_terms++;
                            }
                        }
                        env[in->dst_local] = (InferVal){ .expr = ifmt(arena, "-(%s)", sv.expr), .valid = 1 };
                    } else {
                        env[in->dst_local] = (InferVal){0};
                    }
                } else if (in->dst_local < lc) {
                    env[in->dst_local] = (InferVal){0};
                }
                break;
            case MIR_OP_CMP:
                if (in->dst_local < lc && in->has_src_path && in->src_path.proj_count == 0 &&
                    in->has_src2_path && in->src2_path.proj_count == 0 &&
                    in->src_path.root_local < lc && in->src2_path.root_local < lc) {
                    InferVal lv = env[in->src_path.root_local];
                    InferVal rv = env[in->src2_path.root_local];
                    const char *cs = mir_cmp_sym(in->sub_op);
                    if (lv.valid && rv.valid && cs) {
                        env[in->dst_local] = (InferVal){
                            .expr = ifmt(arena, "(%s) %s (%s)", lv.expr, cs, rv.expr),
                            .valid = 1, .is_bool = 1
                        };
                    } else {
                        env[in->dst_local] = (InferVal){0};
                    }
                } else if (in->dst_local < lc) {
                    env[in->dst_local] = (InferVal){0};
                }
                break;
            case MIR_OP_CAST:
                if (in->dst_local < lc && in->has_src_path && in->src_path.proj_count == 0 &&
                    in->src_path.root_local < lc && env[in->src_path.root_local].valid &&
                    in->cast_type && int_type_bounds(in->cast_type, NULL, NULL, NULL, NULL) &&
                    int_type_bounds(fn->locals[in->src_path.root_local].type, NULL, NULL, NULL, NULL)) {
                    int dsgn = 0, ssgn = 0; uint32_t dw = 0, sw = 0;
                    __int128 dmn = 0; unsigned __int128 dmx = 0;
                    int_type_bounds(in->cast_type, &dsgn, &dw, &dmn, &dmx);
                    int_type_bounds(fn->locals[in->src_path.root_local].type, &ssgn, &sw, NULL, NULL);
                    const char *sx = env[in->src_path.root_local].expr;
                    int is_widening = (dsgn == ssgn && dw >= sw) || (dsgn && !ssgn && dw > sw);
                    if (in->int_imm != MIR_CAST_LOSSY && !is_widening && (dw < sw || dsgn != ssgn) && req_terms < 16) {
                        const char *cond = dsgn
                            ? ifmt(arena, "%s <= (%s) && (%s) <= %s",
                                   fmt_s128(arena, dmn), sx, sx, fmt_s128(arena, (__int128)dmx))
                            : ifmt(arena, "0 <= (%s) && (%s) <= %s",
                                   sx, sx, fmt_u128(arena, dmx));
                        if (expr_only_uses_params(fn, cond)) {
                            const char *g = is_true_expr(pc) ? cond : ifmt(arena, "!(%s) || (%s)", pc, cond);
                            req_acc = conjoin_clean(arena, req_acc, g);
                            if (!req_reason) req_reason = "cast out of range";
                            if (!req_chain) req_chain = fn->name;
                            req_terms++;
                        }
                    }
                    env[in->dst_local] = (InferVal){ .expr = sx, .valid = 1 };
                } else if (in->dst_local < lc) {
                    env[in->dst_local] = (InferVal){0};
                }
                break;
            case MIR_OP_CALL: {
                const MirFunc *callee = in->callee_name ? mir_find_func(mod, in->callee_name) : NULL;
                int cv2 = 0;
                const char *creq = callee ? callee_effective_req(callee, &cv2) : NULL;
                if (callee && creq && req_terms < 16 && in->arg_count == callee->param_count) {
                    const char *names[16];
                    const char *repls[16];
                    uint32_t sc = 0;
                    int all_ok = 1;
                    for (uint32_t ai = 0; ai < callee->param_count && sc < 16; ++ai) {
                        if (in->args[ai].path.proj_count != 0 || in->args[ai].path.root_local >= lc ||
                            !env[in->args[ai].path.root_local].valid) {
                            all_ok = 0; break;
                        }
                        names[sc] = callee->params[ai].name;
                        repls[sc] = env[in->args[ai].path.root_local].expr;
                        sc++;
                    }
                    if (all_ok) {
                        const char *sub = subst_idents(arena, creq, names, repls, sc);
                        if (sub && expr_only_uses_params(fn, sub)) {
                            const char *g = is_true_expr(pc) ? sub : ifmt(arena, "!(%s) || (%s)", pc, sub);
                            req_acc = conjoin_clean(arena, req_acc, g);
                            if (!req_reason) {
                                req_reason = (callee->inferred_summary && callee->inferred_summary->inferred_req_reason)
                                                 ? callee->inferred_summary->inferred_req_reason
                                                 : "callee precondition";
                            }
                            if (!req_hint && callee->inferred_summary && callee->inferred_summary->inferred_req_hint) {
                                req_hint = callee->inferred_summary->inferred_req_hint;
                            }
                            if (!req_chain || !strcmp(req_chain, fn->name)) {
                                const char *cchain = (callee->inferred_summary &&
                                                      callee->inferred_summary->inferred_req_chain)
                                                         ? callee->inferred_summary->inferred_req_chain
                                                         : callee->name;
                                req_chain = ifmt(arena, "%s -> %s", fn->name, cchain);
                            }
                            req_terms++;
                        }
                    }
                }
                /* Havoc mut/out args conservatively (or substitute simple single-mut inferred_ens). */
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    if (in->args[ai].path.root_local >= lc) continue;
                    int is_mut = (in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT) ||
                                 (callee && ai < callee->param_count &&
                                  (callee->params[ai].mode == MIR_MODE_MUT || callee->params[ai].mode == MIR_MODE_OUT));
                    if (is_mut) env[in->args[ai].path.root_local] = (InferVal){0};
                }
                if (in->dst_local < lc) env[in->dst_local] = (InferVal){0};
                break;
            }
            default:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    env[in->dst_local] = (InferVal){0};
                break;
            }
        }

        const MirTerm *t = &blk->term;
        if (t->kind == MIR_TERM_BR && t->target < nb) {
            infer_join_edge(arena, lc, bb_reached, bb_env, bb_pc, t->target, env, pc);
        } else if (t->kind == MIR_TERM_COND_BR) {
            const char *ce = (t->cond_local < lc && env[t->cond_local].valid && env[t->cond_local].is_bool)
                                 ? env[t->cond_local].expr : NULL;
            if (t->target < nb) {
                const char *tpc = ce ? conjoin_clean(arena, pc, ce) : pc;
                infer_join_edge(arena, lc, bb_reached, bb_env, bb_pc, t->target, env, tpc);
            }
            if (t->else_target < nb) {
                const char *epc = ce ? conjoin_clean(arena, pc, ifmt(arena, "!(%s)", ce)) : pc;
                infer_join_edge(arena, lc, bb_reached, bb_env, bb_pc, t->else_target, env, epc);
            }
        } else if (t->kind == MIR_TERM_RET) {
            if (ret_cnt < 8) {
                ret_pcs[ret_cnt] = pc;
                if (t->has_ret_path && t->ret_path.proj_count == 0 && t->ret_path.root_local < lc &&
                    env[t->ret_path.root_local].valid)
                    ret_vals[ret_cnt] = env[t->ret_path.root_local].expr;
                for (uint32_t pi = 0; pi < fn->param_count && pi < 16; ++pi) {
                    if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                    uint32_t lid = fn->params[pi].local_id;
                    if (lid < lc && env[lid].valid && is_scalar_infer_type(fn->params[pi].type))
                        mut_vals[ret_cnt][pi] = env[lid].expr;
                    else
                        mut_ok[pi] = 0;
                }
                ret_cnt++;
            } else {
                has_branch_ret = 1;
            }
        }
    }

    if (!is_true_expr(req_acc) && expr_only_uses_params(fn, req_acc)) {
        *req_out = req_acc;
        if (req_reason_out) *req_reason_out = req_reason;
        if (req_hint_out) *req_hint_out = req_hint;
        if (req_chain_out) *req_chain_out = req_chain ? req_chain : fn->name;
    }

    /* Synthesize v2 `ensures` over `mut` params (using `old(p)`) and `return`. */
    if (!has_branch_ret && ret_cnt == 1) {
        const char *ens = "true";
        const char *old_names[16];
        const char *old_repls[16];
        uint32_t oc = 0;
        for (uint32_t pi = 0; pi < fn->param_count && oc < 16; ++pi) {
            if (fn->params[pi].mode == MIR_MODE_MUT && fn->params[pi].name) {
                old_names[oc] = fn->params[pi].name;
                old_repls[oc] = ifmt(arena, "old(%s)", fn->params[pi].name);
                oc++;
            }
        }
        for (uint32_t pi = 0; pi < fn->param_count && pi < 16; ++pi) {
            if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                mut_ok[pi] && mut_vals[0][pi] && fn->params[pi].name &&
                expr_only_uses_params(fn, mut_vals[0][pi])) {
                const char *rhs = subst_idents(arena, mut_vals[0][pi], old_names, old_repls, oc);
                if (rhs)
                    ens = conjoin_clean(arena, ens, ifmt(arena, "%s == %s", fn->params[pi].name, rhs));
            }
        }
        if (fn->ret_type && fn->ret_type->kind != MIR_TY_VOID && ret_vals[0] &&
            expr_only_uses_params(fn, ret_vals[0])) {
            const char *rhs = subst_idents(arena, ret_vals[0], old_names, old_repls, oc);
            if (rhs) ens = conjoin_clean(arena, ens, ifmt(arena, "return == %s", rhs));
        }
        if (!is_true_expr(ens)) *ens_out = ens;
    } else if (!has_branch_ret && ret_cnt == 2 &&
               !is_true_expr(ret_pcs[0]) && !is_true_expr(ret_pcs[1])) {
        (void)ret_expr;
        (void)mut_cond_exprs;
        const char *ens = "true";
        const char *old_names[16];
        const char *old_repls[16];
        uint32_t oc = 0;
        for (uint32_t pi = 0; pi < fn->param_count && oc < 16; ++pi) {
            if (fn->params[pi].mode == MIR_MODE_MUT && fn->params[pi].name) {
                old_names[oc] = fn->params[pi].name;
                old_repls[oc] = ifmt(arena, "old(%s)", fn->params[pi].name);
                oc++;
            }
        }
        for (uint32_t pi = 0; pi < fn->param_count && pi < 16; ++pi) {
            if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                mut_ok[pi] && mut_vals[0][pi] && mut_vals[1][pi] && fn->params[pi].name &&
                expr_only_uses_params(fn, mut_vals[0][pi]) &&
                expr_only_uses_params(fn, mut_vals[1][pi])) {
                const char *c0 = subst_idents(arena, ret_pcs[0], old_names, old_repls, oc);
                const char *v0 = subst_idents(arena, mut_vals[0][pi], old_names, old_repls, oc);
                const char *v1 = subst_idents(arena, mut_vals[1][pi], old_names, old_repls, oc);
                if (c0 && v0 && v1) {
                    const char *rhs = !strcmp(v0, v1) ? v0 : ifmt(arena, "(%s) ? (%s) : (%s)", c0, v0, v1);
                    ens = conjoin_clean(arena, ens, ifmt(arena, "%s == %s", fn->params[pi].name, rhs));
                }
            }
        }
        if (fn->ret_type && fn->ret_type->kind != MIR_TY_VOID && ret_vals[0] && ret_vals[1] &&
            expr_only_uses_params(fn, ret_vals[0]) && expr_only_uses_params(fn, ret_vals[1])) {
            const char *c0 = subst_idents(arena, ret_pcs[0], old_names, old_repls, oc);
            const char *r0 = subst_idents(arena, ret_vals[0], old_names, old_repls, oc);
            const char *r1 = subst_idents(arena, ret_vals[1], old_names, old_repls, oc);
            if (c0 && r0 && r1) {
                const char *rhs = !strcmp(r0, r1) ? r0 : ifmt(arena, "(%s) ? (%s) : (%s)", c0, r0, r1);
                ens = conjoin_clean(arena, ens, ifmt(arena, "return == %s", rhs));
            }
        }
        if (!is_true_expr(ens)) *ens_out = ens;
    }
}

/* Check `exists params . req_expr` is SAT (inhabited) and optionally `exists params . !req_expr` is SAT (nontrivial). */
static int check_req_sat_mode(Arena *arena, const MirModule *mod, const MirFunc *fn,
                              const char *req_expr, int negate) {
    if (is_true_expr(req_expr)) return negate ? 0 : 1;
    DxVarVec pv = {0};
    SubstVec sv = {0};
    char *smt = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&smt, &sz);
    if (!f) return 0;
    fputs("(set-logic ALL)\n", f);
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        DxSort ps;
        if (!fn->params[pi].name) continue;
        if (contract_val_sort(fn->params[pi].type, &ps) &&
            (ps.kind == DX_SORT_BV || ps.kind == DX_SORT_BOOL)) {
            dxvarvec_push(&pv, (DxVar){ .name = fn->params[pi].name, .sort = ps, .mir_type = fn->params[pi].type });
            fprintf(f, "(declare-const _ip%u ", pi);
            dx_emit_sort(f, ps);
            fputs(")\n", f);
            substvec_push(&sv, fn->params[pi].name, ifmt(arena, "_ip%u", pi), ps);
        } else if (fn->params[pi].type &&
                   (fn->params[pi].type->kind == MIR_TY_VIEW_SLICE ||
                    fn->params[pi].type->kind == MIR_TY_STRIDE)) {
            DxSort ls = { .kind = DX_SORT_BV, .width = 64, .is_signed = 1 };
            const char *ln = ifmt(arena, "%s.len", fn->params[pi].name);
            const char *sym = ifmt(arena, "_ipl%u", pi);
            dxvarvec_push(&pv, (DxVar){ .name = ln, .sort = ls, .mir_type = NULL });
            fprintf(f, "(declare-const %s (_ BitVec 64))\n(assert (bvsge %s (_ bv0 64)))\n", sym, sym);
            substvec_push(&sv, ln, sym, ls);
        }
    }
    DxNode *node = NULL;
    int esc = 0;
    char derr[256] = "";
    int ok = dx_parse_and_check_v2(arena, mod, req_expr, pv.items, pv.count,
                                   0, 0, 1, 1, &node, NULL, &esc, derr, sizeof(derr)) &&
             dx_refs_all_bound(node, sv.subs, sv.count);
    if (!ok) {
        fclose(f); free(smt); free(pv.items); substvec_free(&sv);
        return 0;
    }
    char *s = dx_to_smt_str(arena, node, sv.subs, sv.count);
    if (negate) fprintf(f, "(assert (not %s))\n(check-sat)\n", s);
    else fprintf(f, "(assert %s)\n(check-sat)\n", s);
    fclose(f);
    free(pv.items);
    substvec_free(&sv);
    char zerr[256] = "";
    WkyZ3Status zs = wky_z3_check_smt(smt, NULL, 0, zerr, sizeof(zerr));
    free(smt);
    return zs == WKY_Z3_SAT;
}

static int check_req_inhabited(Arena *arena, const MirModule *mod, const MirFunc *fn,
                               const char *req_expr) {
    return check_req_sat_mode(arena, mod, fn, req_expr, 0);
}

const char *callee_effective_req(const MirFunc *callee, int *is_v2_out) {
    if (!callee) return NULL;
    if (callee->requires_expr && callee->requires_expr[0]) {
        if (is_v2_out) *is_v2_out = callee->assurance.is_contract_v2;
        return callee->requires_expr;
    }
    if (callee->inferred_summary && callee->inferred_summary->verified_under_req &&
        callee->inferred_summary->has_inferred_req &&
        callee->inferred_summary->inferred_req &&
        callee->inferred_summary->inferred_req[0]) {
        if (is_v2_out) *is_v2_out = 1;
        return callee->inferred_summary->inferred_req;
    }
    return NULL;
}

const char *callee_effective_ens(const MirFunc *callee, int *is_v2_out) {
    if (!callee) return NULL;
    if (callee->ensures_expr && callee->ensures_expr[0]) {
        if (is_v2_out) *is_v2_out = callee->assurance.is_contract_v2;
        return callee->ensures_expr;
    }
    if (callee->inferred_summary && callee->inferred_summary->verified_under_req &&
        callee->inferred_summary->has_inferred_ens &&
        callee->inferred_summary->inferred_ens &&
        callee->inferred_summary->inferred_ens[0]) {
        if (is_v2_out) *is_v2_out = 1;
        return callee->inferred_summary->inferred_ens;
    }
    return NULL;
}

void record_inferred_call_site(MirModule *mod, const char *caller, const char *callee,
                               uint32_t line, uint32_t col, uint32_t bb, uint32_t ii,
                               const char *cond_expr, const char *state_note,
                               int discharged, int is_external_or_unproved) {
    if (!mod) return;
    if (mod->inferred_call_count == mod->inferred_call_cap) {
        uint32_t ncap = mod->inferred_call_cap ? mod->inferred_call_cap * 2u : 32u;
        WkyInferredCallSite *ni = arena_alloc(mod->arena, sizeof(*ni) * ncap);
        if (mod->inferred_calls && mod->inferred_call_count)
            memcpy(ni, mod->inferred_calls, sizeof(*ni) * mod->inferred_call_count);
        mod->inferred_calls = ni;
        mod->inferred_call_cap = ncap;
    }
    mod->inferred_calls[mod->inferred_call_count++] = (WkyInferredCallSite){
        .caller_name = caller,
        .callee_name = callee,
        .line = line,
        .col = col,
        .block_id = bb,
        .inst_idx = ii,
        .cond_expr = cond_expr,
        .state_note = state_note,
        .discharged = discharged,
        .is_external_or_unproved = is_external_or_unproved
    };
    /* Only increment discharged_count when explicitly confirmed (discharged == 1).
     * Pending sites pass discharged == -1 and are finalized once Z3 finishes. */
    if (callee && discharged == 1) {
        MirFunc *cf = mir_find_func(mod, callee);
        if (cf && cf->inferred_summary)
            cf->inferred_summary->discharged_count++;
    }
}

void confirm_inferred_call_sites_for_caller(MirModule *mod, const char *caller, int succeeded,
                                              uint32_t fail_line) {
    if (!mod || !caller) return;
    MirFunc *caller_fn = mir_find_func(mod, caller);
    for (uint32_t i = 0; i < mod->inferred_call_count; ++i) {
        WkyInferredCallSite *cs = &mod->inferred_calls[i];
        if (!cs->caller_name || strcmp(cs->caller_name, caller) != 0) continue;
        if (cs->discharged != -1) continue;
        if (succeeded) {
            cs->discharged = 1;
            if (cs->callee_name) {
                MirFunc *cf = mir_find_func(mod, cs->callee_name);
                if (cf && cf->inferred_summary) {
                    if (caller_fn && caller_fn->inferred_summary &&
                        caller_fn->inferred_summary->has_inferred_req) {
                        /* Defer credit until caller_fn itself is proved closed at finalize time. */
                        if (caller_fn->inferred_summary->proved_callee_count < 16)
                            caller_fn->inferred_summary->proved_callees[
                                caller_fn->inferred_summary->proved_callee_count++] = cs->callee_name;
                    } else {
                        cf->inferred_summary->discharged_count++;
                    }
                }
            }
        } else if (fail_line == 0 || cs->line == fail_line) {
            cs->discharged = 0;
            cs->is_external_or_unproved = 1;
        } else {
            cs->discharged = 0;
        }
    }
}

void interproc_count_all_callers(MirModule *mod, const ContractCallGraph *cg) {
    if (!mod || !cg) return;
    for (uint32_t fi = 0; fi < cg->nf; ++fi) {
        if (cg->fns[fi]->inferred_summary) {
            cg->fns[fi]->inferred_summary->caller_count = 0;
            cg->fns[fi]->inferred_summary->discharged_count = 0;
        }
    }
    for (MirFunc *fn = mod->funcs; fn; fn = fn->next) {
        if (fn->is_extern) continue;
        for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
            for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
                const MirInst *in = &fn->blocks[bi].insts[ii];
                if (in->op != MIR_OP_CALL || !in->callee_name) continue;
                MirFunc *cf = mir_find_func(mod, in->callee_name);
                if (cf && cf->inferred_summary)
                    cf->inferred_summary->caller_count++;
            }
        }
    }
}

void interproc_infer_and_verify(Arena *arena, MirModule *mod, const ContractCallGraph *cg,
                                int report_only, WkyContractCacheStats *stats,
                                char *err_buf, size_t err_cap) {
    if (!mod || !cg || cg->nf == 0) return;
    mod->inferred_calls = NULL;
    mod->inferred_call_count = 0;
    mod->inferred_call_cap = 0;

    uint32_t *order = NULL;
    int on = topo_sort_dag_funcs(arena, mod, cg, &order);
    if (on <= 0) return;

    for (int oi = 0; oi < on; ++oi) {
        uint32_t fi = order[oi];
        MirFunc *fn = cg->fns[fi];
        if (!func_is_infer_candidate(fn, cg, fi)) continue;

        WkyInferredSummary *sum = arena_alloc(arena, sizeof(*sum));
        memset(sum, 0, sizeof(*sum));
        sum->is_candidate = 1;
        sum->guards_retained = 1;
        sum->writes_desc = build_writes_desc(arena, mod, fn);
        fn->inferred_summary = sum;

        const char *req_cand = NULL, *req_reason = NULL, *req_hint = NULL, *req_chain = NULL, *ens_cand = NULL;
        infer_dag_summary(arena, mod, fn, &req_cand, &req_reason, &req_hint, &req_chain, &ens_cand);
        if (!req_cand && !ens_cand) continue;

        if (req_cand && !check_req_sat_mode(arena, mod, fn, req_cand, 1)) {
            /* Tautological candidate precondition (e.g. a + 0 fits in i32): drop it so
             * the helper stays unconditional and uses normal VC caching. */
            req_cand = NULL;
            req_reason = NULL;
            req_hint = NULL;
            req_chain = NULL;
        }
        if (!req_cand && !ens_cand) continue;

        if (req_cand) {
            sum->inferred_req = req_cand;
            sum->inferred_req_reason = req_reason;
            sum->inferred_req_hint = req_hint;
            sum->inferred_req_chain = req_chain;
            sum->has_inferred_req = 1;
            sum->req_is_inhabited = check_req_inhabited(arena, mod, fn, req_cand);
            if (!sum->req_is_inhabited) {
                sum->guard_reason = "candidate precondition is uninhabited or unparseable";
                continue;
            }
        } else {
            sum->req_is_inhabited = 1;
        }
        if (ens_cand && !fn->ensures_expr) {
            sum->inferred_ens = ens_cand;
            sum->has_inferred_ens = 1;
        }
        if (report_only && !mod->verify_contracts) {
            sum->guard_reason = "reporting mode (verification not requested)";
            continue;
        }

        /* Independently verify candidate summary via verify_func_body using temporary
         * save/restore so declared public contracts are never mutated. */
        uint32_t total_insts = count_func_insts(fn);
        uint32_t *inst_off = fn->block_count ? arena_alloc(arena, sizeof(*inst_off) * fn->block_count) : NULL;
        uint32_t acc = 0;
        for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
            inst_off[bi] = acc;
            acc += fn->blocks[bi].inst_count;
        }
        unsigned char *cand_proved = total_insts ? arena_alloc(arena, total_insts) : NULL;
        if (cand_proved) memset(cand_proved, 0, total_insts);
        unsigned char *cand_proved_req = total_insts ? arena_alloc(arena, total_insts) : NULL;
        if (cand_proved_req) memset(cand_proved_req, 0, total_insts);
        int cand_depth = 0, can_refine = 0;
        uint32_t obs_checked = 0;
        char digest[65] = "";
        char verr[1024] = "";
        WkyContractDiag vdiag = {0};

        const char *sv_req = fn->requires_expr;
        const char *sv_ens = fn->ensures_expr;
        int sv_v2 = fn->assurance.is_contract_v2;
        DxNode *sv_ra = fn->req_ast, *sv_ea = fn->ens_ast;
        int sv_mode = fn->contracts_ast_mode;

        fn->requires_expr = sum->has_inferred_req ? sum->inferred_req : NULL;
        fn->ensures_expr = sum->has_inferred_ens ? sum->inferred_ens : sv_ens;
        fn->assurance.is_contract_v2 = 1;
        fn->req_ast = NULL;
        fn->ens_ast = NULL;
        fn->contracts_ast_mode = -1;

        WkyContractStatus st = verify_func_body(arena, mod, fn, cg, (int)fi,
                                                1 /* eff_no_abort */,
                                                0 /* eff_total checked separately */,
                                                0, &can_refine,
                                                cand_proved, cand_proved_req, &cand_depth,
                                                inst_off, &obs_checked, digest, &vdiag,
                                                verr, sizeof(verr));
        if (st != WKY_CONTRACT_OK && sum->has_inferred_ens && !sv_ens) {
            /* Drop unverified postcondition candidate and retry safety alone. */
            sum->has_inferred_ens = 0;
            sum->inferred_ens = NULL;
            fn->ensures_expr = NULL;
            fn->ens_ast = NULL;
            fn->contracts_ast_mode = -1;
            if (cand_proved) memset(cand_proved, 0, total_insts);
            if (cand_proved_req) memset(cand_proved_req, 0, total_insts);
            digest[0] = '\0';
            verr[0] = '\0';
            memset(&vdiag, 0, sizeof(vdiag));
            st = verify_func_body(arena, mod, fn, cg, (int)fi,
                                  1, 0, 0, &can_refine,
                                  cand_proved, cand_proved_req, &cand_depth,
                                  inst_off, &obs_checked, digest, &vdiag,
                                  verr, sizeof(verr));
        }

        fn->requires_expr = sv_req;
        fn->ensures_expr = sv_ens;
        fn->assurance.is_contract_v2 = sv_v2;
        fn->req_ast = sv_ra;
        fn->ens_ast = sv_ea;
        fn->contracts_ast_mode = sv_mode;

        if (st == WKY_CONTRACT_OK) {
            sum->verified_under_req = 1;
            sum->saved_cand_proved = cand_proved;
            sum->saved_inst_count = total_insts;
            memcpy(sum->proof_digest, digest, 65);
            confirm_inferred_call_sites_for_caller(mod, fn->name, 1, 0);
            if (stats) stats->obligations_checked += obs_checked;
            if (mod->explain_facts || mod->explain_contracts) {
                fprintf(stdout, "[infer] %s:%u: verified private helper `%s` under %s%s%s\n",
                        fn->file ? fn->file : (mod->source_file ? mod->source_file : "?"),
                        fn->line, fn->name,
                        sum->has_inferred_req ? sum->inferred_req : "true",
                        sum->has_inferred_ens ? " => " : "",
                        sum->has_inferred_ens ? sum->inferred_ens : "");
            }
        } else {
            confirm_inferred_call_sites_for_caller(mod, fn->name, 0, vdiag.line);
            sum->verified_under_req = 0;
            sum->has_inferred_ens = 0;
            sum->inferred_ens = NULL;
            sum->guard_reason = verr[0] ? arena_strdup(arena, verr) : "candidate domain failed verification";
            (void)err_buf; (void)err_cap;
        }
    }
    /* Note: caller_count counts every direct call edge across all non-extern funcs;
     * discharged_count preserves credit already confirmed during infer_and_verify. */
    for (uint32_t fi = 0; fi < cg->nf; ++fi) {
        if (cg->fns[fi]->inferred_summary)
            cg->fns[fi]->inferred_summary->caller_count = 0;
    }
    for (MirFunc *mf = mod->funcs; mf; mf = mf->next) {
        if (mf->is_extern) continue;
        for (uint32_t bi = 0; bi < mf->block_count; ++bi) {
            for (uint32_t ii = 0; ii < mf->blocks[bi].inst_count; ++ii) {
                const MirInst *in = &mf->blocks[bi].insts[ii];
                if (in->op != MIR_OP_CALL || !in->callee_name) continue;
                MirFunc *cf = mir_find_func(mod, in->callee_name);
                if (cf && cf->inferred_summary)
                    cf->inferred_summary->caller_count++;
            }
        }
    }
}

void interproc_finalize_summaries(Arena *arena, MirModule *mod, const ContractCallGraph *cg,
                                  int report_only, WkyContractCacheStats *stats) {
    if (!mod || !cg) return;
    (void)arena;
    /* Fixed-point top-down closure: a conditional private helper `apply_debit`
     * credits its own verified calls to `debit` once ALL callers of `apply_debit`
     * have discharged `apply_debit`'s domain! */
    unsigned char *credited = cg->nf ? calloc(cg->nf, 1) : NULL;
    for (uint32_t iter = 0; iter < cg->nf + 1u; ++iter) {
        int changed = 0;
        for (uint32_t fi = 0; fi < cg->nf; ++fi) {
            MirFunc *fn = cg->fns[fi];
            WkyInferredSummary *s = fn->inferred_summary;
            if (!s || !s->verified_under_req || (credited && credited[fi])) continue;
            int closed_private = !fn->is_pub && !fn->is_c_abi && !cg->addr_taken[fi];
            if (!report_only && closed_private && s->caller_count >= 1 &&
                s->discharged_count >= s->caller_count) {
                s->all_callers_discharged = 1;
                s->guards_retained = 0;
                s->guard_reason = NULL;
                s->root_status = "proved";
                if (credited) credited[fi] = 1;
                for (uint32_t k = 0; k < s->proved_callee_count; ++k) {
                    MirFunc *cf = mir_find_func(mod, s->proved_callees[k]);
                    if (cf && cf->inferred_summary) {
                        cf->inferred_summary->discharged_count++;
                        changed = 1;
                    }
                }
                if (!mod->draft_mode && !fn->assurance.is_draft && s->saved_cand_proved) {
                    uint32_t acc = 0;
                    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
                        MirBlock *blk = &fn->blocks[bi];
                        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                            uint32_t flat = acc + ii;
                            if (flat < s->saved_inst_count && s->saved_cand_proved[flat]) {
                                blk->insts[ii].proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                                if (stats) stats->insns_proved_trap_free++;
                            }
                        }
                        acc += blk->inst_count;
                    }
                }
                if (fn->evidence.no_abort != WKY_PROP_FAILED)
                    fn->evidence.no_abort = WKY_PROP_VERIFIED;
                memcpy(fn->proof_digest, s->proof_digest, 65);
                changed = 1;
            }
        }
        if (!changed) break;
    }
    free(credited);

    for (uint32_t fi = 0; fi < cg->nf; ++fi) {
        MirFunc *fn = cg->fns[fi];
        WkyInferredSummary *s = fn->inferred_summary;
        if (s && s->verified_under_req && !s->all_callers_discharged) {
            int closed_private = !fn->is_pub && !fn->is_c_abi && !cg->addr_taken[fi];
            s->guards_retained = 1;
            if (!closed_private)
                s->guard_reason = cg->addr_taken[fi]
                    ? "function address is taken"
                    : "function is publicly exported or C ABI";
            else if (s->caller_count == 0)
                s->guard_reason = "no callers discovered (conditional domain only)";
            else
                s->guard_reason = "one or more callers did not discharge inferred precondition";
            s->root_status = "incomplete";
            if (s->has_inferred_req && fn->evidence.no_abort == WKY_PROP_VERIFIED)
                fn->evidence.no_abort = WKY_PROP_UNRESOLVED;
        }
    }
}

typedef struct {
    const MirFunc **slots;
    uint32_t cap;
    uint32_t count;
} MirFuncPtrSet;

static uint32_t mf_ptr_hash(const MirFunc *fn) {
    uintptr_t x = (uintptr_t)fn;
    x ^= x >> 16;
    x *= 0x45d9f3bu;
    x ^= x >> 16;
    return (uint32_t)x;
}

static int mf_ptr_set_init(MirFuncPtrSet *s, uint32_t cap) {
    s->slots = calloc(cap, sizeof(*s->slots));
    if (!s->slots) { s->cap = 0; s->count = 0; return 0; }
    s->cap = cap;
    s->count = 0;
    return 1;
}

static void mf_ptr_set_free(MirFuncPtrSet *s) {
    free(s->slots);
    s->slots = NULL;
    s->cap = 0;
    s->count = 0;
}

/* Returns: 1 if newly inserted, 0 if already present, -1 on OOM. */
static int mf_ptr_set_insert(MirFuncPtrSet *s, const MirFunc *fn) {
    if (!s->slots) {
        if (!mf_ptr_set_init(s, 64u)) return -1;
    } else if ((s->count + 1u) * 10u >= s->cap * 7u) {
        if (s->cap > (UINT32_MAX / 2u)) return -1;
        uint32_t ncap = s->cap * 2u;
        const MirFunc **nslots = calloc(ncap, sizeof(*nslots));
        if (!nslots) return -1;
        uint32_t nmask = ncap - 1u;
        for (uint32_t i = 0; i < s->cap; ++i) {
            if (!s->slots[i]) continue;
            uint32_t h = mf_ptr_hash(s->slots[i]) & nmask;
            while (nslots[h]) h = (h + 1u) & nmask;
            nslots[h] = s->slots[i];
        }
        free(s->slots);
        s->slots = nslots;
        s->cap = ncap;
    }
    uint32_t mask = s->cap - 1u;
    uint32_t h = mf_ptr_hash(fn) & mask;
    while (s->slots[h]) {
        if (s->slots[h] == fn) return 0;
        h = (h + 1u) & mask;
    }
    s->slots[h] = fn;
    s->count++;
    return 1;
}

static const char *classify_root_status_rec(const MirModule *mod, const MirFunc *fn,
                                            MirFuncPtrSet *vis) {
    if (!fn) return "incomplete";
    if (fn->is_extern) {
        int contracted = (fn->requires_expr || fn->ensures_expr ||
                          fn->ensures_ok_expr || fn->ensures_err_expr);
        return (contracted || fn->evidence.no_abort == WKY_PROP_TRUSTED ||
                fn->evidence.contracts == WKY_PROP_TRUSTED)
                   ? "proved_under_assumptions" : "incomplete";
    }
    int ins = mf_ptr_set_insert(vis, fn);
    if (ins < 0) return "incomplete";
    if (ins == 0) return "proved";

    if (fn->evidence.no_abort == WKY_PROP_FAILED || fn->evidence.total == WKY_PROP_FAILED ||
        fn->evidence.contracts == WKY_PROP_FAILED || fn->evidence.fallible_alloc == WKY_PROP_FAILED)
        return "refuted";
    int incomplete = (fn->evidence.no_abort == WKY_PROP_UNSUPPORTED ||
                      fn->evidence.no_abort == WKY_PROP_UNRESOLVED ||
                      fn->evidence.total == WKY_PROP_UNSUPPORTED ||
                      fn->evidence.total == WKY_PROP_UNRESOLVED ||
                      fn->evidence.fallible_alloc == WKY_PROP_UNRESOLVED ||
                      fn->evidence.fallible_alloc == WKY_PROP_UNSUPPORTED ||
                      (fn->inferred_summary && fn->inferred_summary->verified_under_req &&
                       fn->inferred_summary->guards_retained));
    int assumed = (fn->assurance.is_abort_on_oom ||
                   (mir_func_taint_mask(mod, fn) & (WKY_TAINT_UNSAFE | WKY_TAINT_UNVERIFIED_FFI | WKY_TAINT_DRAFT)) != 0);
    if (fn->evidence.no_abort != WKY_PROP_VERIFIED && fn->evidence.no_abort != WKY_PROP_TRUSTED)
        incomplete = 1;
    if (fn->evidence.no_abort == WKY_PROP_TRUSTED) assumed = 1;

    /* Transitively propagate weakest root status across every reachable direct callee. */
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
            const MirInst *in = &fn->blocks[bi].insts[ii];
            if (in->op != MIR_OP_CALL || !in->callee_name) continue;
            const MirFunc *cf = mir_find_func(mod, in->callee_name);
            if (!cf) { incomplete = 1; continue; }
            const char *cs = classify_root_status_rec(mod, cf, vis);
            if (!strcmp(cs, "refuted")) return "refuted";
            if (!strcmp(cs, "incomplete")) incomplete = 1;
            else if (!strcmp(cs, "proved_under_assumptions")) assumed = 1;
        }
    }
    if (incomplete) return "incomplete";
    if (assumed) return "proved_under_assumptions";
    return "proved";
}

const char *wky_func_root_status(const MirModule *mod, const MirFunc *fn) {
    MirFuncPtrSet vis = {0};
    const char *st = classify_root_status_rec(mod, fn, &vis);
    mf_ptr_set_free(&vis);
    return st;
}

static const char *classify_root_status(const MirModule *mod, const MirFunc *fn) {
    return wky_func_root_status(mod, fn);
}

void wky_verify_print_contract_explain(FILE *out, const MirModule *mod, int json) {
    if (!out || !mod) return;
    if (json) {
        fputs("{\"type\":\"explain_contracts\",\"functions\":[", out);
        int first = 1;
        for (const MirFunc *fn = mod->funcs; fn; fn = fn->next) {
            if (fn->block_count == 0 && !fn->is_extern) continue;
            if (!first) fputc(',', out);
            first = 0;
            const WkyInferredSummary *s = fn->inferred_summary;
            const char *rs = (s && s->root_status) ? s->root_status : classify_root_status(mod, fn);
            fputs("{\"name\":", out);
            still_diag_json_string(out, fn->name ? fn->name : "");
            fputs(",\"root_status\":", out);
            still_diag_json_string(out, rs);
            fputs(",\"inferred_req\":", out);
            still_diag_json_string(out, (s && s->has_inferred_req) ? s->inferred_req : "");
            fputs(",\"inferred_ens\":", out);
            still_diag_json_string(out, (s && s->has_inferred_ens) ? s->inferred_ens : "");
            fputs(",\"writes\":", out);
            still_diag_json_string(out, (s && s->writes_desc) ? s->writes_desc : "");
            fputs(",\"guard_reason\":", out);
            still_diag_json_string(out, (s && s->guard_reason) ? s->guard_reason : "");
            fprintf(out, ",\"verified_under_req\":%s,\"all_callers_discharged\":%s,"
                         "\"guards_retained\":%s,\"callers\":%u,\"discharged\":%u}",
                    (s && s->verified_under_req) ? "true" : "false",
                    (s && s->all_callers_discharged) ? "true" : "false",
                    (!s || s->guards_retained) ? "true" : "false",
                    s ? s->caller_count : 0u,
                    s ? s->discharged_count : 0u);
        }
        fputs("],\"call_sites\":[", out);
        for (uint32_t i = 0; i < mod->inferred_call_count; ++i) {
            const WkyInferredCallSite *cs = &mod->inferred_calls[i];
            if (i) fputc(',', out);
            fputs("{\"caller\":", out);
            still_diag_json_string(out, cs->caller_name ? cs->caller_name : "");
            fputs(",\"callee\":", out);
            still_diag_json_string(out, cs->callee_name ? cs->callee_name : "");
            fprintf(out, ",\"line\":%u,\"col\":%u,\"discharged\":%s,\"status\":\"%s\",\"cond\":",
                    cs->line, cs->col, cs->discharged == 1 ? "true" : "false",
                    cs->discharged == 1 ? "proved" : (cs->discharged == 0 ? "unproved" : "pending"));
            still_diag_json_string(out, cs->cond_expr ? cs->cond_expr : "");
            fputs(",\"state\":", out);
            still_diag_json_string(out, cs->state_note ? cs->state_note : "");
            fputc('}', out);
        }
        fputs("]}\n", out);
        return;
    }

    for (const MirFunc *fn = mod->funcs; fn; fn = fn->next) {
        if (fn->block_count == 0 && !fn->is_extern) continue;
        const WkyInferredSummary *s = fn->inferred_summary;
        const char *rs = (s && s->root_status) ? s->root_status : classify_root_status(mod, fn);
        fprintf(out, "contract: %-24s status=%s", fn->name ? fn->name : "?", rs);
        if (s && s->verified_under_req) {
            fprintf(out, " callers=%u/%u guards=%s",
                    s->discharged_count, s->caller_count,
                    s->guards_retained ? "retained" : "elided");
        }
        fputc('\n', out);
        if (s && s->has_inferred_req)
            fprintf(out, "  domain       %s%s\n", s->inferred_req,
                    s->verified_under_req ? " (verified)" : " (unverified)");
        if (s && s->writes_desc && strcmp(s->writes_desc, "none") != 0)
            fprintf(out, "  may write    %s\n", s->writes_desc);
        if (s && s->has_inferred_ens)
            fprintf(out, "  returns      %s\n", s->inferred_ens);
        if (s && s->guards_retained && s->guard_reason)
            fprintf(out, "  guard kept   %s\n", s->guard_reason);
    }
    for (uint32_t i = 0; i < mod->inferred_call_count; ++i) {
        const WkyInferredCallSite *cs = &mod->inferred_calls[i];
        fprintf(out, "call: %s -> %s (line %u): %s [%s]%s%s\n",
                cs->caller_name ? cs->caller_name : "?",
                cs->callee_name ? cs->callee_name : "?",
                cs->line,
                cs->discharged == 1 ? "proved" : (cs->discharged == 0 ? "unproved" : "pending"),
                cs->cond_expr ? cs->cond_expr : "",
                (cs->state_note && cs->state_note[0]) ? " " : "",
                (cs->state_note && cs->state_note[0]) ? cs->state_note : "");
    }
}
