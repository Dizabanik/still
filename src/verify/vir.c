#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/vir.h"
#include "still/alethe_carcara.h"
#include "still/delta_expr.h"
#include "support/sha256.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

const char *vir_ob_kind_name(VirObKind k) {
    switch (k) {
    case VIR_OB_OVERFLOW:      return "overflow";
    case VIR_OB_UNDERFLOW:     return "underflow";
    case VIR_OB_DIV0:          return "div0";
    case VIR_OB_INT_MIN_DIV:   return "int_min_div";
    case VIR_OB_SHIFT_OOB:     return "shift_oob";
    case VIR_OB_CAST_RANGE:    return "cast_range";
    case VIR_OB_ENSURES:       return "ensures";
    case VIR_OB_FAULT_ENSURES: return "fault_ensures";
    }
    return "unknown";
}

const char *vir_validate_status_name(VirValidateStatus st) {
    switch (st) {
    case VIR_VAL_OK:                    return "ok";
    case VIR_VAL_MISSING_OB:            return "missing_obligation";
    case VIR_VAL_DUPLICATE_OB:          return "duplicate_obligation";
    case VIR_VAL_SUBSTITUTED_OB:        return "substituted_obligation";
    case VIR_VAL_PREDICATE_MISMATCH:    return "predicate_mismatch";
    case VIR_VAL_PATH_COND_MISMATCH:    return "path_cond_mismatch";
    case VIR_VAL_STATE_MISMATCH:        return "state_mismatch";
    case VIR_VAL_UNAPPROVED_ASSUMPTION: return "unapproved_assumption";
    case VIR_VAL_STALE_EVIDENCE:        return "stale_evidence";
    case VIR_VAL_UNRESOLVED_OB:         return "unresolved_obligation";
    }
    return "unknown";
}

static char *vir_fmt(Arena *arena, const char *fmt, ...) {
    char stack[512];
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(stack, sizeof(stack), fmt, ap);
    va_end(ap);
    if (n < 0) { va_end(ap2); return arena_strdup(arena, ""); }
    if ((size_t)n < sizeof(stack)) { va_end(ap2); return arena_strdup(arena, stack); }
    char *buf = arena_alloc(arena, (size_t)n + 1);
    vsnprintf(buf, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    return buf;
}

static int vir_scalar_info(const MirType *ty, uint32_t *width_out, int *signed_out, int *is_bool_out) {
    if (!ty) return 0;
    if (is_bool_out) *is_bool_out = 0;
    switch (ty->kind) {
    case MIR_TY_BOOL:
        if (width_out) *width_out = 1;
        if (signed_out) *signed_out = 0;
        if (is_bool_out) *is_bool_out = 1;
        return 1;
    case MIR_TY_I8:   if (width_out) *width_out = 8;  if (signed_out) *signed_out = 1; return 1;
    case MIR_TY_I16:  if (width_out) *width_out = 16; if (signed_out) *signed_out = 1; return 1;
    case MIR_TY_I32:  if (width_out) *width_out = 32; if (signed_out) *signed_out = 1; return 1;
    case MIR_TY_I64:  if (width_out) *width_out = 64; if (signed_out) *signed_out = 1; return 1;
    case MIR_TY_U8:
    case MIR_TY_CHAR: if (width_out) *width_out = 8;  if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_U16:  if (width_out) *width_out = 16; if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_U32:  if (width_out) *width_out = 32; if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_U64:  if (width_out) *width_out = 64; if (signed_out) *signed_out = 0; return 1;
    default: return 0;
    }
}

static void int_bounds_signed(uint32_t w, int64_t *lo, int64_t *hi) {
    if (w == 8)       { *lo = INT8_MIN;  *hi = INT8_MAX;  }
    else if (w == 16) { *lo = INT16_MIN; *hi = INT16_MAX; }
    else if (w == 32) { *lo = INT32_MIN; *hi = INT32_MAX; }
    else              { *lo = INT64_MIN; *hi = INT64_MAX; }
}

static uint64_t int_max_unsigned(uint32_t w) {
    if (w == 8)  return UINT8_MAX;
    if (w == 16) return UINT16_MAX;
    if (w == 32) return UINT32_MAX;
    return UINT64_MAX;
}

static const char *smt_int_lit(Arena *arena, int64_t v) {
    if (v >= 0) return vir_fmt(arena, "%lld", (long long)v);
    if (v == INT64_MIN) return arena_strdup(arena, "(- 9223372036854775808)");
    return vir_fmt(arena, "(- %lld)", (long long)(-v));
}

static const char *smt_uint_lit(Arena *arena, uint64_t v) {
    return vir_fmt(arena, "%llu", (unsigned long long)v);
}

void vir_compute_func_mir_sha256(Arena *arena, const MirFunc *fn, char out_hex[65]) {
    char *mir_txt = mir_print_func(arena, fn);
    char *sig_txt = mir_print_func_sig(arena, fn);
    size_t sl = strlen(sig_txt), ml = strlen(mir_txt);
    char *buf = malloc(sl + ml + 32);
    if (!buf) { memset(out_hex, '0', 64); out_hex[64] = '\0'; return; }
    int hdr = snprintf(buf, sl + ml + 32, "wky_vir_mir v%u\n", WKY_MIR_CHECKER_VERSION);
    memcpy(buf + hdr, sig_txt, sl);
    memcpy(buf + hdr + sl, mir_txt, ml);
    still_sha256_hex((const unsigned char *)buf, (size_t)hdr + sl + ml, out_hex);
    free(buf);
}

typedef struct {
    const char *sym;
    uint32_t width;
    int is_signed;
    int is_bool;
    int valid;
} VirVal;

typedef struct {
    uint32_t from_bb;
    const char *pc;
    VirVal *vals;
} VirEdge;

typedef struct {
    VirObligation *items;
    uint32_t count;
    uint32_t cap;
} VirObVec;

static void virobvec_push(VirObVec *v, VirObligation ob) {
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2 : 16;
        VirObligation *ni = realloc(v->items, sizeof(*ni) * nc);
        if (!ni) abort();
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->count++] = ob;
}

typedef struct {
    const char **items;
    uint32_t count;
    uint32_t cap;
} StrArr;

static void strarr_push(StrArr *v, const char *s) {
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2 : 32;
        const char **ni = realloc(v->items, sizeof(*ni) * nc);
        if (!ni) abort();
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->count++] = s;
}

/* Compute SHA-256 over the ordered entry + current local environment. */
static void compute_state_digest(uint32_t lc, const VirVal *entry_vals, const VirVal *cur_vals,
                                 char out_hex[65]) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) { memset(out_hex, '0', 64); out_hex[64] = '\0'; return; }
    for (uint32_t i = 0; i < lc; ++i) {
        fprintf(f, "e%u:%d:%u:%d:%d:%s|", i, entry_vals[i].valid, entry_vals[i].width,
                entry_vals[i].is_signed, entry_vals[i].is_bool,
                entry_vals[i].valid ? entry_vals[i].sym : "-");
    }
    fputc('\n', f);
    for (uint32_t i = 0; i < lc; ++i) {
        fprintf(f, "c%u:%d:%u:%d:%d:%s|", i, cur_vals[i].valid, cur_vals[i].width,
                cur_vals[i].is_signed, cur_vals[i].is_bool,
                cur_vals[i].valid ? cur_vals[i].sym : "-");
    }
    fclose(f);
    still_sha256_hex((const unsigned char *)buf, sz, out_hex);
    free(buf);
}

/* Topological ordering of reachable DAG blocks from bb0. Rejects cycles (loops). */
static int topo_dag_order(const MirFunc *fn, uint32_t *order_out, uint32_t *n_out,
                          char *err_buf, size_t err_cap) {
    uint32_t nb = fn->block_count;
    if (nb == 0) { *n_out = 0; return 1; }
    unsigned char *color = calloc(nb, 1); /* 0=white, 1=gray, 2=black */
    uint32_t *stack_b = malloc(sizeof(uint32_t) * nb);
    uint32_t *stack_s = malloc(sizeof(uint32_t) * nb);
    uint32_t *post = malloc(sizeof(uint32_t) * nb);
    if (!color || !stack_b || !stack_s || !post) {
        free(color); free(stack_b); free(stack_s); free(post);
        snprintf(err_buf, err_cap, "vir: out of memory in CFG walk");
        return 0;
    }
    uint32_t sp = 0, pn = 0;
    stack_b[sp] = 0; stack_s[sp] = 0; color[0] = 1; sp++;
    while (sp > 0) {
        uint32_t b = stack_b[sp - 1];
        uint32_t s = stack_s[sp - 1];
        const MirTerm *t = &fn->blocks[b].term;
        uint32_t succ[2];
        uint32_t ns = 0;
        if (t->kind == MIR_TERM_BR && t->target < nb) succ[ns++] = t->target;
        else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < nb) succ[ns++] = t->target;
            if (t->else_target < nb && t->else_target != t->target) succ[ns++] = t->else_target;
        }
        if (s < ns) {
            stack_s[sp - 1] = s + 1;
            uint32_t nxt = succ[s];
            if (color[nxt] == 1) {
                free(color); free(stack_b); free(stack_s); free(post);
                snprintf(err_buf, err_cap, "vir: function '%s' contains a CFG cycle/loop (unsupported in M0 scalar subset)", fn->name);
                return 0;
            }
            if (color[nxt] == 0) {
                color[nxt] = 1;
                stack_b[sp] = nxt; stack_s[sp] = 0; sp++;
            }
        } else {
            color[b] = 2;
            post[pn++] = b;
            sp--;
        }
    }
    for (uint32_t i = 0; i < pn; ++i) order_out[i] = post[pn - 1 - i];
    *n_out = pn;
    free(color); free(stack_b); free(stack_s); free(post);
    return 1;
}

static const char *vir_bv_sort(Arena *arena, uint32_t w, int is_bool) {
    return is_bool ? arena_strdup(arena, "Bool") : vir_fmt(arena, "(_ BitVec %u)", w);
}

static const char *vir_sort_str(Arena *arena, VirArithMode mode, uint32_t w, int is_bool) {
    if (is_bool) return arena_strdup(arena, "Bool");
    return (mode == VIR_ARITH_MATH_INT) ? arena_strdup(arena, "Int") : vir_bv_sort(arena, w, 0);
}

static const char *vir_const_str(Arena *arena, VirArithMode mode, int64_t val, uint32_t w, int is_signed) {
    if (mode == VIR_ARITH_MATH_INT) {
        if (is_signed) return smt_int_lit(arena, val);
        uint64_t uv = (uint64_t)val;
        if (w < 64) uv &= ((1ULL << w) - 1ULL);
        return smt_uint_lit(arena, uv);
    }
    uint64_t uv = (uint64_t)val;
    if (w < 64) uv &= ((1ULL << w) - 1ULL);
    return vir_fmt(arena, "(_ bv%llu %u)", (unsigned long long)uv, w);
}

static int vir_op_is_math_int_ok(MirOpcode op, MirSubOp sub) {
    if (op == MIR_OP_WRAP_BINOP) return 0;
    if (op == MIR_OP_UNOP && sub == MIR_UN_BNOT) return 0;
    if ((op == MIR_OP_CHECKED_BINOP) &&
        (sub == MIR_BIN_AND || sub == MIR_BIN_OR || sub == MIR_BIN_XOR ||
         sub == MIR_BIN_SHL || sub == MIR_BIN_SHR))
        return 0;
    return 1;
}

static int build_contract_subst(Arena *arena, const MirFunc *fn, const VirVal *vals,
                                const char *ret_sym, int has_ret,
                                VirArithMode mode, DxVar **vars_out, uint32_t *vc_out,
                                DxSubst **subs_out, uint32_t *sc_out) {
    uint32_t cap = fn->param_count + (has_ret ? 1u : 0u);
    DxVar *vars = cap ? arena_alloc(arena, sizeof(*vars) * cap) : NULL;
    DxSubst *subs = cap ? arena_alloc(arena, sizeof(*subs) * cap) : NULL;
    uint32_t vc = 0, sc = 0;
    int force_int = (mode == VIR_ARITH_MATH_INT);
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        DxSort ds;
        if (!dx_sort_from_mir_type(fn->params[pi].type, force_int, &ds)) continue;
        vars[vc++] = (DxVar){ .name = fn->params[pi].name, .sort = ds, .mir_type = fn->params[pi].type };
        uint32_t lid = fn->params[pi].local_id;
        if (lid < fn->local_count && vals[lid].valid) {
            DxNode *nd = arena_alloc(arena, sizeof(*nd));
            memset(nd, 0, sizeof(*nd));
            nd->kind = DX_VAR;
            nd->is_raw_smt = 1;
            nd->name = vals[lid].sym;
            nd->sort = ds;
            subs[sc++] = (DxSubst){ .name = fn->params[pi].name, .expr = nd };
        }
    }
    if (has_ret && fn->ret_type && fn->ret_type->kind != MIR_TY_VOID) {
        DxSort rs;
        if (dx_sort_from_mir_type(fn->ret_type, force_int, &rs)) {
            vars[vc++] = (DxVar){ .name = "ret", .sort = rs, .mir_type = fn->ret_type };
            DxNode *nd = arena_alloc(arena, sizeof(*nd));
            memset(nd, 0, sizeof(*nd));
            nd->kind = DX_VAR;
            nd->is_raw_smt = 1;
            nd->name = ret_sym;
            nd->sort = rs;
            subs[sc++] = (DxSubst){ .name = "ret", .expr = nd };
        }
    }
    *vars_out = vars; *vc_out = vc;
    *subs_out = subs; *sc_out = sc;
    return 1;
}

static char *vir_dx_to_str(Arena *arena, const DxNode *n, const DxSubst *subs, uint32_t sc) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return arena_strdup(arena, "false");
    dx_emit_smt(f, n, "v_", subs, sc);
    fclose(f);
    char *res = arena_strdup(arena, buf);
    free(buf);
    return res;
}

static void add_ob(Arena *arena, VirObVec *obs, const MirFunc *fn, const char mir_sha[65],
                   uint32_t bi, uint32_t ii, MirOpcode op, MirSubOp sub,
                   uint32_t width, int is_signed, uint32_t line, uint32_t col,
                   VirObKind kind, const char *operands_sig, const char *pc,
                   const VirVal *entry_vals, const VirVal *cur_vals,
                   const char *pred, uint32_t assume_mask) {
    VirObligation ob;
    memset(&ob, 0, sizeof(ob));
    ob.oid = vir_fmt(arena, "%s:bb%u:i%u:%s", fn->name, bi, ii, vir_ob_kind_name(kind));
    ob.kind = kind;
    ob.block_id = bi;
    ob.inst_idx = ii;
    ob.op = op;
    ob.sub_op = sub;
    ob.bit_width = width;
    ob.is_signed = is_signed;
    ob.line = line;
    ob.col = col;
    ob.operands_sig = arena_strdup(arena, operands_sig ? operands_sig : "");
    ob.path_cond = arena_strdup(arena, pc ? pc : "true");
    compute_state_digest(fn->local_count, entry_vals, cur_vals, ob.state_digest);
    ob.predicate = arena_strdup(arena, pred);
    ob.assumption_mask = assume_mask;
    memcpy(ob.mir_sha256, mir_sha, 65);
    ob.status = VIR_OB_UNRESOLVED;
    virobvec_push(obs, ob);
}

static int vir_build_core(Arena *arena, const MirModule *mod, const MirFunc *fn,
                          VirArithMode mode, int want_decls,
                          VirFunc *out_vf, VirObVec *out_obs,
                          char *err_buf, size_t err_cap) {
    if (!mod || !fn) {
        snprintf(err_buf, err_cap, "vir: null module/function");
        return 0;
    }
    if (fn->is_extern || fn->block_count == 0) {
        snprintf(err_buf, err_cap, "vir: function '%s' has no MIR body", fn->name);
        return 0;
    }
    uint32_t lc = fn->local_count;
    uint32_t nb = fn->block_count;
    for (uint32_t li = 0; li < lc; ++li) {
        if (fn->locals[li].is_global) {
            snprintf(err_buf, err_cap, "vir: global '%s' unsupported in M0 scalar subset",
                     fn->locals[li].name ? fn->locals[li].name : "?");
            return 0;
        }
        uint32_t w = 0; int sgn = 0, ib = 0;
        if (!vir_scalar_info(fn->locals[li].type, &w, &sgn, &ib)) {
            snprintf(err_buf, err_cap, "vir: non-scalar local '%s' unsupported in M0 scalar subset",
                     fn->locals[li].name ? fn->locals[li].name : "?");
            return 0;
        }
    }
    uint32_t *order = arena_alloc(arena, sizeof(uint32_t) * nb);
    uint32_t n_ord = 0;
    if (!topo_dag_order(fn, order, &n_ord, err_buf, err_cap)) return 0;

    char mir_sha[65];
    vir_compute_func_mir_sha256(arena, fn, mir_sha);

    StrArr decls = {0};
    VirObVec obs = {0};
    uint32_t seq = 0;
    uint32_t func_assume = fn->requires_expr ? VIR_ASSUME_REQUIRES : VIR_ASSUME_NONE;

    VirVal *entry_vals = lc ? arena_alloc(arena, sizeof(*entry_vals) * lc) : NULL;
    if (lc) memset(entry_vals, 0, sizeof(*entry_vals) * lc);

    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        uint32_t lid = fn->params[pi].local_id;
        uint32_t w = 0; int sgn = 0, ib = 0;
        if (lid >= lc || !vir_scalar_info(fn->params[pi].type, &w, &sgn, &ib)) {
            snprintf(err_buf, err_cap, "vir: unsupported parameter '%s' in '%s'",
                     fn->params[pi].name ? fn->params[pi].name : "?", fn->name);
            free(decls.items); free(obs.items);
            return 0;
        }
        const char *ps = vir_fmt(arena, "v_%s", fn->params[pi].name);
        entry_vals[lid] = (VirVal){ .sym = ps, .width = w, .is_signed = sgn, .is_bool = ib, .valid = 1 };
        if (want_decls) {
            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ps, vir_sort_str(arena, mode, w, ib)));
            if (mode == VIR_ARITH_MATH_INT && !ib) {
                if (sgn) {
                    int64_t lo, hi; int_bounds_signed(w, &lo, &hi);
                    strarr_push(&decls, vir_fmt(arena, "(assert (and (<= %s %s) (<= %s %s)))",
                                                smt_int_lit(arena, lo), ps, ps, smt_int_lit(arena, hi)));
                } else {
                    uint64_t hi = int_max_unsigned(w);
                    strarr_push(&decls, vir_fmt(arena, "(assert (and (<= 0 %s) (<= %s %s)))",
                                                ps, ps, smt_uint_lit(arena, hi)));
                }
            }
        }
    }

    if (fn->requires_expr && fn->requires_expr[0]) {
        DxVar *rv = NULL; DxSubst *rs = NULL; uint32_t rvc = 0, rsc = 0;
        build_contract_subst(arena, fn, entry_vals, NULL, 0, mode, &rv, &rvc, &rs, &rsc);
        DxNode *req = NULL; int esc = 0;
        if (!dx_parse_and_check(arena, mod, fn->requires_expr, rv, rvc,
                                mode == VIR_ARITH_MATH_INT, 0, 1, &req, NULL, &esc, err_buf, err_cap)) {
            free(decls.items); free(obs.items);
            return 0;
        }
        if (want_decls) {
            strarr_push(&decls, vir_fmt(arena, "(assert %s)", vir_dx_to_str(arena, req, rs, rsc)));
        }
    }

    VirEdge **in_edges = arena_alloc(arena, sizeof(*in_edges) * nb);
    uint32_t *in_cnt = arena_alloc(arena, sizeof(*in_cnt) * nb);
    uint32_t *in_cap = arena_alloc(arena, sizeof(*in_cap) * nb);
    memset(in_edges, 0, sizeof(*in_edges) * nb);
    memset(in_cnt, 0, sizeof(*in_cnt) * nb);
    memset(in_cap, 0, sizeof(*in_cap) * nb);

    for (uint32_t oi = 0; oi < n_ord; ++oi) {
        uint32_t bi = order[oi];
        const MirBlock *blk = &fn->blocks[bi];
        VirVal *vals = lc ? arena_alloc(arena, sizeof(*vals) * lc) : NULL;
        if (lc) memset(vals, 0, sizeof(*vals) * lc);
        const char *pc = "true";
        uint32_t pc_assume = func_assume;

        if (bi == 0) {
            if (lc) memcpy(vals, entry_vals, sizeof(*vals) * lc);
        } else if (in_cnt[bi] == 0) {
            continue;
        } else if (in_cnt[bi] == 1) {
            pc = in_edges[bi][0].pc;
            if (lc) memcpy(vals, in_edges[bi][0].vals, sizeof(*vals) * lc);
            pc_assume |= VIR_ASSUME_BRANCH_COND;
        } else {
            pc_assume |= VIR_ASSUME_BRANCH_COND;
            uint32_t ec = in_cnt[bi];
            const char *pnm = vir_fmt(arena, "_pc_b%u", bi);
            char *pb = NULL; size_t psz = 0;
            FILE *pf = open_memstream(&pb, &psz);
            fprintf(pf, "(define-fun %s () Bool (or", pnm);
            for (uint32_t e = 0; e < ec; ++e) fprintf(pf, " %s", in_edges[bi][e].pc);
            fputs("))", pf);
            fclose(pf);
            if (want_decls) strarr_push(&decls, arena_strdup(arena, pb));
            free(pb);
            pc = pnm;

            for (uint32_t li = 0; li < lc; ++li) {
                int all_ok = 1, same = 1;
                VirVal first = in_edges[bi][0].vals[li];
                for (uint32_t e = 0; e < ec; ++e) {
                    VirVal ev = in_edges[bi][e].vals[li];
                    if (!ev.valid || ev.width != first.width ||
                        ev.is_signed != first.is_signed || ev.is_bool != first.is_bool) {
                        all_ok = 0; break;
                    }
                    if (strcmp(ev.sym, first.sym) != 0) same = 0;
                }
                if (!all_ok) continue;
                if (same) {
                    vals[li] = first;
                } else {
                    const char *mn = vir_fmt(arena, "_s%u", seq++);
                    char *mb = NULL; size_t msz = 0;
                    FILE *mf = open_memstream(&mb, &msz);
                    fprintf(mf, "(define-fun %s () %s ", mn,
                            vir_sort_str(arena, mode, first.width, first.is_bool));
                    for (uint32_t e = 0; e + 1 < ec; ++e)
                        fprintf(mf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].sym);
                    fputs(in_edges[bi][ec - 1].vals[li].sym, mf);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', mf);
                    fputc(')', mf);
                    fclose(mf);
                    if (want_decls) strarr_push(&decls, arena_strdup(arena, mb));
                    free(mb);
                    vals[li] = (VirVal){ .sym = mn, .width = first.width, .is_signed = first.is_signed,
                                         .is_bool = first.is_bool, .valid = 1 };
                }
            }
        }

        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->is_ghost) continue;
            if (in->has_src_path && in->src_path.proj_count > 0) goto unsupp;
            if (in->has_src2_path && in->src2_path.proj_count > 0) goto unsupp;
            if (in->has_dst_path && in->dst_path.proj_count > 0) goto unsupp;

            switch (in->op) {
            case MIR_OP_NOP:
            case MIR_OP_END_SCOPE:
                break;

            case MIR_OP_CONST_INT: {
                if (in->dst_local >= lc) goto unsupp;
                uint32_t w = 0; int sgn = 0, ib = 0;
                vir_scalar_info(fn->locals[in->dst_local].type, &w, &sgn, &ib);
                vals[in->dst_local] = (VirVal){
                    .sym = ib ? (in->int_imm ? "true" : "false")
                              : vir_const_str(arena, mode, in->int_imm, w, sgn),
                    .width = w, .is_signed = sgn, .is_bool = ib, .valid = 1
                };
                break;
            }
            case MIR_OP_CONST_BOOL: {
                if (in->dst_local >= lc) goto unsupp;
                vals[in->dst_local] = (VirVal){
                    .sym = in->int_imm ? "true" : "false",
                    .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1
                };
                break;
            }
            case MIR_OP_COPY:
            case MIR_OP_MOVE:
            case MIR_OP_LOAD:
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc) goto unsupp;
                if (!vals[in->src_path.root_local].valid) goto unsupp;
                vals[in->dst_local] = vals[in->src_path.root_local];
                break;

            case MIR_OP_STORE:
                if (!in->has_dst_path || in->dst_path.root_local >= lc ||
                    !in->has_src_path || in->src_path.root_local >= lc) goto unsupp;
                if (!vals[in->src_path.root_local].valid) goto unsupp;
                vals[in->dst_path.root_local] = vals[in->src_path.root_local];
                break;

            case MIR_OP_UNOP: {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc) goto unsupp;
                if (!vir_op_is_math_int_ok(in->op, in->sub_op) && mode == VIR_ARITH_MATH_INT) goto unsupp;
                VirVal sv = vals[in->src_path.root_local];
                if (!sv.valid) goto unsupp;
                const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                const char *expr = NULL;
                if (in->sub_op == MIR_UN_NOT && sv.is_bool) expr = vir_fmt(arena, "(not %s)", sv.sym);
                else if (in->sub_op == MIR_UN_BNOT && !sv.is_bool) expr = vir_fmt(arena, "(bvnot %s)", sv.sym);
                else if (in->sub_op == MIR_UN_NEG && !sv.is_bool) {
                    expr = (mode == VIR_ARITH_MATH_INT)
                               ? vir_fmt(arena, "(- %s)", sv.sym)
                               : vir_fmt(arena, "(bvneg %s)", sv.sym);
                } else goto unsupp;
                if (want_decls)
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s %s)",
                                                res_sym, vir_sort_str(arena, mode, sv.width, sv.is_bool), expr));
                vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = sv.width,
                                                .is_signed = sv.is_signed, .is_bool = sv.is_bool, .valid = 1 };
                break;
            }

            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP: {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc) goto unsupp;
                if (mode == VIR_ARITH_MATH_INT && !vir_op_is_math_int_ok(in->op, in->sub_op)) goto unsupp;
                VirVal lv = vals[in->src_path.root_local];
                VirVal rv = vals[in->src2_path.root_local];
                if (!lv.valid || !rv.valid || lv.is_bool || rv.is_bool || lv.width != rv.width) goto unsupp;
                uint32_t w = lv.width;
                int sgn = lv.is_signed;
                const char *opsig = vir_fmt(arena, "lhs=%s:%c%u,rhs=%s:%c%u",
                                            lv.sym, sgn ? 'i' : 'u', w, rv.sym, rv.is_signed ? 'i' : 'u', w);
                const char *expr = NULL;
                int is_chk = (in->op == MIR_OP_CHECKED_BINOP);

                if (mode == VIR_ARITH_MATH_INT) {
                    int64_t slo = 0, shi = 0; int_bounds_signed(w, &slo, &shi);
                    uint64_t uhi = int_max_unsigned(w);
                    if (in->sub_op == MIR_BIN_ADD) {
                        expr = vir_fmt(arena, "(+ %s %s)", lv.sym, rv.sym);
                        if (is_chk) {
                            const char *pred = sgn
                                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", smt_int_lit(arena, slo), expr, expr, smt_int_lit(arena, shi))
                                : vir_fmt(arena, "(<= %s %s)", expr, smt_uint_lit(arena, uhi));
                            add_ob(arena, &obs, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                                   in->line, in->col, VIR_OB_OVERFLOW, opsig, pc, entry_vals, vals, pred, pc_assume);
                        }
                    } else if (in->sub_op == MIR_BIN_SUB) {
                        expr = vir_fmt(arena, "(- %s %s)", lv.sym, rv.sym);
                        if (is_chk) {
                            const char *pred = sgn
                                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", smt_int_lit(arena, slo), expr, expr, smt_int_lit(arena, shi))
                                : vir_fmt(arena, "(>= %s 0)", expr);
                            add_ob(arena, &obs, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                                   in->line, in->col, sgn ? VIR_OB_OVERFLOW : VIR_OB_UNDERFLOW, opsig, pc, entry_vals, vals, pred, pc_assume);
                        }
                    } else if (in->sub_op == MIR_BIN_MUL) {
                        expr = vir_fmt(arena, "(* %s %s)", lv.sym, rv.sym);
                        if (is_chk) {
                            const char *pred = sgn
                                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", smt_int_lit(arena, slo), expr, expr, smt_int_lit(arena, shi))
                                : vir_fmt(arena, "(<= %s %s)", expr, smt_uint_lit(arena, uhi));
                            add_ob(arena, &obs, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                                   in->line, in->col, VIR_OB_OVERFLOW, opsig, pc, entry_vals, vals, pred, pc_assume);
                        }
                    } else if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
                        if (sgn) {
                            /* SMT-LIB2 Int div/mod is Euclidean, not truncating toward zero:
                             * fail closed in MATH_INT mode and require VIR_ARITH_BV for signed div/mod. */
                            snprintf(err_buf, err_cap,
                                     "vir: signed div/mod in '%s' bb%u:i%u requires VIR_ARITH_BV (Euclidean Int div/mod differs from truncating machine semantics)",
                                     fn->name, bi, ii);
                            free(decls.items); free(obs.items);
                            return 0;
                        }
                        add_ob(arena, &obs, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_DIV0, opsig, pc, entry_vals, vals,
                               vir_fmt(arena, "(distinct %s 0)", rv.sym), pc_assume);
                        expr = vir_fmt(arena, "(%s %s %s)", in->sub_op == MIR_BIN_DIV ? "div" : "mod", lv.sym, rv.sym);
                    } else {
                        goto unsupp;
                    }
                } else {
                    const char *bop = NULL;
                    switch (in->sub_op) {
                    case MIR_BIN_ADD: bop = "bvadd"; break;
                    case MIR_BIN_SUB: bop = "bvsub"; break;
                    case MIR_BIN_MUL: bop = "bvmul"; break;
                    case MIR_BIN_DIV: bop = sgn ? "bvsdiv" : "bvudiv"; break;
                    case MIR_BIN_MOD: bop = sgn ? "bvsrem" : "bvurem"; break;
                    case MIR_BIN_AND: bop = "bvand"; break;
                    case MIR_BIN_OR:  bop = "bvor";  break;
                    case MIR_BIN_XOR: bop = "bvxor"; break;
                    case MIR_BIN_SHL: bop = "bvshl"; break;
                    case MIR_BIN_SHR: bop = sgn ? "bvashr" : "bvlshr"; break;
                    default: goto unsupp;
                    }
                    if (is_chk && in->sub_op == MIR_BIN_ADD) {
                        const char *pred = sgn
                            ? vir_fmt(arena, "(and (=> (and (bvslt %s (_ bv0 %u)) (bvslt %s (_ bv0 %u))) (bvslt (bvadd %s %s) (_ bv0 %u))) (=> (and (bvsge %s (_ bv0 %u)) (bvsge %s (_ bv0 %u))) (bvsge (bvadd %s %s) (_ bv0 %u))))",
                                      lv.sym, w, rv.sym, w, lv.sym, rv.sym, w,
                                      lv.sym, w, rv.sym, w, lv.sym, rv.sym, w)
                            : vir_fmt(arena, "(bvuge (bvadd %s %s) %s)", lv.sym, rv.sym, lv.sym);
                        add_ob(arena, &obs, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_OVERFLOW, opsig, pc, entry_vals, vals, pred, pc_assume);
                    } else if (is_chk && in->sub_op == MIR_BIN_SUB) {
                        const char *pred = sgn
                            ? vir_fmt(arena, "(and (=> (and (bvslt %s (_ bv0 %u)) (bvsge %s (_ bv0 %u))) (bvslt (bvsub %s %s) (_ bv0 %u))) (=> (and (bvsge %s (_ bv0 %u)) (bvslt %s (_ bv0 %u))) (bvsge (bvsub %s %s) (_ bv0 %u))))",
                                      lv.sym, w, rv.sym, w, lv.sym, rv.sym, w,
                                      lv.sym, w, rv.sym, w, lv.sym, rv.sym, w)
                            : vir_fmt(arena, "(bvuge %s %s)", lv.sym, rv.sym);
                        add_ob(arena, &obs, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, sgn ? VIR_OB_OVERFLOW : VIR_OB_UNDERFLOW, opsig, pc, entry_vals, vals, pred, pc_assume);
                    } else if (is_chk && in->sub_op == MIR_BIN_MUL) {
                        const char *pred = sgn
                            ? vir_fmt(arena, "(= (bvmul ((_ sign_extend %u) %s) ((_ sign_extend %u) %s)) ((_ sign_extend %u) (bvmul %s %s)))",
                                      w, lv.sym, w, rv.sym, w, lv.sym, rv.sym)
                            : vir_fmt(arena, "(= (bvmul ((_ zero_extend %u) %s) ((_ zero_extend %u) %s)) ((_ zero_extend %u) (bvmul %s %s)))",
                                      w, lv.sym, w, rv.sym, w, lv.sym, rv.sym);
                        add_ob(arena, &obs, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_OVERFLOW, opsig, pc, entry_vals, vals, pred, pc_assume);
                    } else if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
                        add_ob(arena, &obs, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_DIV0, opsig, pc, entry_vals, vals,
                               vir_fmt(arena, "(distinct %s (_ bv0 %u))", rv.sym, w), pc_assume);
                        if (sgn) {
                            uint64_t sign_bit = (w == 64) ? (1ULL << 63) : (1ULL << (w - 1));
                            uint64_t neg_one = (w == 64) ? UINT64_MAX : ((1ULL << w) - 1ULL);
                            add_ob(arena, &obs, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                                   in->line, in->col, VIR_OB_INT_MIN_DIV, opsig, pc, entry_vals, vals,
                                   vir_fmt(arena, "(not (and (= %s (_ bv%llu %u)) (= %s (_ bv%llu %u))))",
                                           lv.sym, (unsigned long long)sign_bit, w,
                                           rv.sym, (unsigned long long)neg_one, w), pc_assume);
                        }
                    } else if (in->sub_op == MIR_BIN_SHL || in->sub_op == MIR_BIN_SHR) {
                        add_ob(arena, &obs, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_SHIFT_OOB, opsig, pc, entry_vals, vals,
                               vir_fmt(arena, "(bvult %s (_ bv%u %u))", rv.sym, w, w), pc_assume);
                    }
                    expr = vir_fmt(arena, "(%s %s %s)", bop, lv.sym, rv.sym);
                }

                const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                if (want_decls)
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s %s)",
                                                res_sym, vir_sort_str(arena, mode, w, 0), expr));
                vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = w,
                                                .is_signed = sgn, .is_bool = 0, .valid = 1 };
                break;
            }

            case MIR_OP_CMP: {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc) goto unsupp;
                VirVal lv = vals[in->src_path.root_local];
                VirVal rv = vals[in->src2_path.root_local];
                if (!lv.valid || !rv.valid || lv.width != rv.width || lv.is_bool != rv.is_bool) goto unsupp;
                const char *cop = NULL;
                if (mode == VIR_ARITH_MATH_INT || lv.is_bool) {
                    switch (in->sub_op) {
                    case MIR_CMP_EQ: cop = "="; break;
                    case MIR_CMP_NE: cop = "distinct"; break;
                    case MIR_CMP_LT: cop = "<"; break;
                    case MIR_CMP_LE: cop = "<="; break;
                    case MIR_CMP_GT: cop = ">"; break;
                    case MIR_CMP_GE: cop = ">="; break;
                    default: goto unsupp;
                    }
                } else {
                    switch (in->sub_op) {
                    case MIR_CMP_EQ: cop = "="; break;
                    case MIR_CMP_NE: cop = "distinct"; break;
                    case MIR_CMP_LT: cop = lv.is_signed ? "bvslt" : "bvult"; break;
                    case MIR_CMP_LE: cop = lv.is_signed ? "bvsle" : "bvule"; break;
                    case MIR_CMP_GT: cop = lv.is_signed ? "bvsgt" : "bvugt"; break;
                    case MIR_CMP_GE: cop = lv.is_signed ? "bvsge" : "bvuge"; break;
                    default: goto unsupp;
                    }
                }
                const char *cs = vir_fmt(arena, "_s%u", seq++);
                if (want_decls)
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Bool (%s %s %s))",
                                                cs, cop, lv.sym, rv.sym));
                vals[in->dst_local] = (VirVal){ .sym = cs, .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                break;
            }

            case MIR_OP_CAST: {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc) goto unsupp;
                VirVal sv = vals[in->src_path.root_local];
                uint32_t dw = 0; int dsgn = 0, dib = 0;
                if (!sv.valid || sv.is_bool || !vir_scalar_info(fn->locals[in->dst_local].type, &dw, &dsgn, &dib) || dib)
                    goto unsupp;
                const char *opsig = vir_fmt(arena, "src=%s:%c%u->%c%u",
                                            sv.sym, sv.is_signed ? 'i' : 'u', sv.width, dsgn ? 'i' : 'u', dw);
                const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                if (mode == VIR_ARITH_MATH_INT) {
                    if (in->int_imm == MIR_CAST_CHECKED) {
                        const char *pred = NULL;
                        if (dsgn) {
                            int64_t lo, hi; int_bounds_signed(dw, &lo, &hi);
                            pred = vir_fmt(arena, "(and (<= %s %s) (<= %s %s))",
                                           smt_int_lit(arena, lo), sv.sym, sv.sym, smt_int_lit(arena, hi));
                        } else {
                            pred = vir_fmt(arena, "(and (<= 0 %s) (<= %s %s))",
                                           sv.sym, sv.sym, smt_uint_lit(arena, int_max_unsigned(dw)));
                        }
                        add_ob(arena, &obs, fn, mir_sha, bi, ii, in->op, in->sub_op, dw, dsgn,
                               in->line, in->col, VIR_OB_CAST_RANGE, opsig, pc, entry_vals, vals, pred, pc_assume);
                    }
                    if (want_decls)
                        strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Int %s)", res_sym, sv.sym));
                } else {
                    const char *ce = NULL;
                    if (dw == sv.width) ce = sv.sym;
                    else if (dw > sv.width)
                        ce = vir_fmt(arena, "((_ %s_extend %u) %s)", sv.is_signed ? "sign" : "zero", dw - sv.width, sv.sym);
                    else
                        ce = vir_fmt(arena, "((_ extract %u 0) %s)", dw - 1, sv.sym);
                    if (in->int_imm == MIR_CAST_CHECKED) {
                        uint32_t ww = (dw > sv.width ? dw : sv.width) + 1;
                        const char *lw = vir_fmt(arena, "((_ %s_extend %u) %s)", sv.is_signed ? "sign" : "zero", ww - sv.width, sv.sym);
                        const char *rw = vir_fmt(arena, "((_ %s_extend %u) %s)", dsgn ? "sign" : "zero", ww - dw, ce);
                        add_ob(arena, &obs, fn, mir_sha, bi, ii, in->op, in->sub_op, dw, dsgn,
                               in->line, in->col, VIR_OB_CAST_RANGE, opsig, pc, entry_vals, vals,
                               vir_fmt(arena, "(= %s %s)", lw, rw), pc_assume);
                    }
                    if (want_decls)
                        strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec %u) %s)", res_sym, dw, ce));
                }
                vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = dw, .is_signed = dsgn, .is_bool = 0, .valid = 1 };
                break;
            }

            default:
            unsupp:
                snprintf(err_buf, err_cap, "vir: unsupported opcode %d in '%s' bb%u:i%u (line %u)",
                         (int)in->op, fn->name, bi, ii, in->line);
                free(decls.items); free(obs.items);
                return 0;
            }
        }

        const MirTerm *t = &blk->term;
        if (t->kind == MIR_TERM_RET) {
            if (fn->ensures_expr && fn->ensures_expr[0]) {
                int has_ret = (t->has_ret_path && t->ret_path.proj_count == 0 &&
                               t->ret_path.root_local < lc && vals[t->ret_path.root_local].valid);
                const char *rsym = has_ret ? vals[t->ret_path.root_local].sym : NULL;
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_contract_subst(arena, fn, entry_vals, rsym, has_ret, mode, &ev, &evc, &es, &esc);
                DxNode *ens = NULL; int esc_err = 0;
                if (!dx_parse_and_check(arena, mod, fn->ensures_expr, ev, evc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &ens, NULL, &esc_err, err_buf, err_cap)) {
                    free(decls.items); free(obs.items);
                    return 0;
                }
                const char *opsig = has_ret ? vir_fmt(arena, "ret=%s", rsym) : "ret=void";
                add_ob(arena, &obs, fn, mir_sha, bi, blk->inst_count, MIR_OP_NOP, MIR_BIN_ADD,
                       has_ret ? vals[t->ret_path.root_local].width : 0,
                       has_ret ? vals[t->ret_path.root_local].is_signed : 0,
                       t->line, t->col, VIR_OB_ENSURES, opsig, pc, entry_vals, vals,
                       vir_dx_to_str(arena, ens, es, esc), pc_assume);
            }
        } else if (t->kind == MIR_TERM_BR && t->target < nb) {
            uint32_t d = t->target;
            if (in_cnt[d] == in_cap[d]) {
                uint32_t nc = in_cap[d] ? in_cap[d] * 2 : 4;
                VirEdge *ne = arena_alloc(arena, sizeof(*ne) * nc);
                if (in_cnt[d]) memcpy(ne, in_edges[d], sizeof(*ne) * in_cnt[d]);
                in_edges[d] = ne; in_cap[d] = nc;
            }
            VirVal *snap = lc ? arena_alloc(arena, sizeof(*snap) * lc) : NULL;
            if (lc) memcpy(snap, vals, sizeof(*snap) * lc);
            in_edges[d][in_cnt[d]++] = (VirEdge){ .from_bb = bi, .pc = pc, .vals = snap };
        } else if (t->kind == MIR_TERM_COND_BR && t->cond_local < lc && vals[t->cond_local].valid && vals[t->cond_local].is_bool) {
            const char *tpc = vir_fmt(arena, "_e%u", seq++);
            const char *epc = vir_fmt(arena, "_e%u", seq++);
            if (want_decls) {
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Bool (and %s %s))", tpc, pc, vals[t->cond_local].sym));
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Bool (and %s (not %s)))", epc, pc, vals[t->cond_local].sym));
            }
            uint32_t tgts[2] = { t->target, t->else_target };
            const char *conds[2] = { tpc, epc };
            for (int k = 0; k < 2; ++k) {
                uint32_t d = tgts[k];
                if (d >= nb) continue;
                if (in_cnt[d] == in_cap[d]) {
                    uint32_t nc = in_cap[d] ? in_cap[d] * 2 : 4;
                    VirEdge *ne = arena_alloc(arena, sizeof(*ne) * nc);
                    if (in_cnt[d]) memcpy(ne, in_edges[d], sizeof(*ne) * in_cnt[d]);
                    in_edges[d] = ne; in_cap[d] = nc;
                }
                VirVal *snap = lc ? arena_alloc(arena, sizeof(*snap) * lc) : NULL;
                if (lc) memcpy(snap, vals, sizeof(*snap) * lc);
                in_edges[d][in_cnt[d]++] = (VirEdge){ .from_bb = bi, .pc = conds[k], .vals = snap };
            }
        } else if (t->kind != MIR_TERM_UNREACHABLE && t->kind != MIR_TERM_FAULT_RET) {
            snprintf(err_buf, err_cap, "vir: unsupported terminator %d in '%s' bb%u", (int)t->kind, fn->name, bi);
            free(decls.items); free(obs.items);
            return 0;
        }
    }

    if (out_vf) {
        memset(out_vf, 0, sizeof(*out_vf));
        out_vf->name = arena_strdup(arena, fn->name);
        out_vf->mode = mode;
        out_vf->ssa_count = seq;
        memcpy(out_vf->mir_sha256, mir_sha, 65);
        out_vf->decls = arena_alloc(arena, sizeof(const char *) * (decls.count ? decls.count : 1));
        if (decls.count) memcpy(out_vf->decls, decls.items, sizeof(const char *) * decls.count);
        out_vf->decl_count = decls.count;
        out_vf->obs = arena_alloc(arena, sizeof(VirObligation) * (obs.count ? obs.count : 1));
        if (obs.count) memcpy(out_vf->obs, obs.items, sizeof(VirObligation) * obs.count);
        out_vf->ob_count = obs.count;
    }
    if (out_obs) {
        out_obs->items = arena_alloc(arena, sizeof(VirObligation) * (obs.count ? obs.count : 1));
        if (obs.count) memcpy(out_obs->items, obs.items, sizeof(VirObligation) * obs.count);
        out_obs->count = obs.count;
        out_obs->cap = obs.count;
    }
    free(decls.items);
    free(obs.items);
    return 1;
}

int vir_lower_func(Arena *arena, const MirModule *mod, const MirFunc *fn,
                   VirArithMode mode, VirFunc *out, char *err_buf, size_t err_cap) {
    return vir_build_core(arena, mod, fn, mode, 1, out, NULL, err_buf, err_cap);
}

/* Independent expected-obligation extractor: intentionally separate from
 * vir_lower_func / vir_build_core so an omitted or altered obligation rule inside
 * the Vir lowering switch is caught by vir_validate_manifest. Walks the typed
 * MirFunc CFG directly and builds expectations from declarative M0 rules. */
static const char *indep_safety_pred(Arena *arena, VirArithMode mode,
                                     MirOpcode op, MirSubOp sub,
                                     uint32_t w, int sgn,
                                     const char *ls, const char *rs,
                                     uint32_t src_w, int src_sgn,
                                     VirObKind kind) {
    if (mode == VIR_ARITH_MATH_INT) {
        int64_t slo = 0, shi = 0; int_bounds_signed(w, &slo, &shi);
        uint64_t uhi = int_max_unsigned(w);
        if (kind == VIR_OB_DIV0) return vir_fmt(arena, "(distinct %s 0)", rs);
        if (kind == VIR_OB_UNDERFLOW) return vir_fmt(arena, "(>= (- %s %s) 0)", ls, rs);
        if (kind == VIR_OB_OVERFLOW) {
            const char *aop = (sub == MIR_BIN_ADD) ? "+" : (sub == MIR_BIN_SUB) ? "-" : "*";
            const char *ex = vir_fmt(arena, "(%s %s %s)", aop, ls, rs);
            return sgn
                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", smt_int_lit(arena, slo), ex, ex, smt_int_lit(arena, shi))
                : vir_fmt(arena, "(<= %s %s)", ex, smt_uint_lit(arena, uhi));
        }
        if (kind == VIR_OB_CAST_RANGE) {
            (void)src_w; (void)src_sgn;
            return sgn
                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", smt_int_lit(arena, slo), ls, ls, smt_int_lit(arena, shi))
                : vir_fmt(arena, "(and (<= 0 %s) (<= %s %s))", ls, ls, smt_uint_lit(arena, uhi));
        }
        return NULL;
    }
    /* Machine bit-vector rules */
    (void)op;
    if (kind == VIR_OB_DIV0) return vir_fmt(arena, "(distinct %s (_ bv0 %u))", rs, w);
    if (kind == VIR_OB_INT_MIN_DIV) {
        uint64_t sbit = (w == 64) ? (1ULL << 63) : (1ULL << (w - 1));
        uint64_t none = (w == 64) ? UINT64_MAX : ((1ULL << w) - 1ULL);
        return vir_fmt(arena, "(not (and (= %s (_ bv%llu %u)) (= %s (_ bv%llu %u))))",
                       ls, (unsigned long long)sbit, w, rs, (unsigned long long)none, w);
    }
    if (kind == VIR_OB_SHIFT_OOB) return vir_fmt(arena, "(bvult %s (_ bv%u %u))", rs, w, w);
    if (kind == VIR_OB_UNDERFLOW) return vir_fmt(arena, "(bvuge %s %s)", ls, rs);
    if (kind == VIR_OB_OVERFLOW) {
        if (sub == MIR_BIN_ADD) {
            return sgn
                ? vir_fmt(arena, "(and (=> (and (bvslt %s (_ bv0 %u)) (bvslt %s (_ bv0 %u))) (bvslt (bvadd %s %s) (_ bv0 %u))) (=> (and (bvsge %s (_ bv0 %u)) (bvsge %s (_ bv0 %u))) (bvsge (bvadd %s %s) (_ bv0 %u))))",
                          ls, w, rs, w, ls, rs, w, ls, w, rs, w, ls, rs, w)
                : vir_fmt(arena, "(bvuge (bvadd %s %s) %s)", ls, rs, ls);
        }
        if (sub == MIR_BIN_SUB && sgn) {
            return vir_fmt(arena, "(and (=> (and (bvslt %s (_ bv0 %u)) (bvsge %s (_ bv0 %u))) (bvslt (bvsub %s %s) (_ bv0 %u))) (=> (and (bvsge %s (_ bv0 %u)) (bvslt %s (_ bv0 %u))) (bvsge (bvsub %s %s) (_ bv0 %u))))",
                           ls, w, rs, w, ls, rs, w, ls, w, rs, w, ls, rs, w);
        }
        if (sub == MIR_BIN_MUL) {
            const char *ext = sgn ? "sign" : "zero";
            return vir_fmt(arena, "(= (bvmul ((_ %s_extend %u) %s) ((_ %s_extend %u) %s)) ((_ %s_extend %u) (bvmul %s %s)))",
                           ext, w, ls, ext, w, rs, ext, w, ls, rs);
        }
    }
    if (kind == VIR_OB_CAST_RANGE) {
        const char *ce = (w == src_w) ? ls
                       : (w > src_w)  ? vir_fmt(arena, "((_ %s_extend %u) %s)", src_sgn ? "sign" : "zero", w - src_w, ls)
                                      : vir_fmt(arena, "((_ extract %u 0) %s)", w - 1, ls);
        uint32_t ww = (w > src_w ? w : src_w) + 1;
        const char *lw = vir_fmt(arena, "((_ %s_extend %u) %s)", src_sgn ? "sign" : "zero", ww - src_w, ls);
        const char *rw = vir_fmt(arena, "((_ %s_extend %u) %s)", sgn ? "sign" : "zero", ww - w, ce);
        return vir_fmt(arena, "(= %s %s)", lw, rw);
    }
    return NULL;
}

int vir_extract_expected_obligations(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                     VirArithMode mode, VirObligation **expected_out,
                                     uint32_t *count_out, char *err_buf, size_t err_cap) {
    if (!mod || !fn || fn->is_extern || fn->block_count == 0) {
        snprintf(err_buf, err_cap, "vir-indep: invalid function");
        return 0;
    }
    uint32_t lc = fn->local_count, nb = fn->block_count;
    for (uint32_t li = 0; li < lc; ++li) {
        uint32_t w = 0; int s = 0, b = 0;
        if (fn->locals[li].is_global || !vir_scalar_info(fn->locals[li].type, &w, &s, &b)) {
            snprintf(err_buf, err_cap, "vir-indep: non-scalar/global local unsupported");
            return 0;
        }
    }
    uint32_t *order = arena_alloc(arena, sizeof(uint32_t) * nb);
    uint32_t n_ord = 0;
    if (!topo_dag_order(fn, order, &n_ord, err_buf, err_cap)) return 0;

    char mir_sha[65];
    vir_compute_func_mir_sha256(arena, fn, mir_sha);
    uint32_t base_assume = fn->requires_expr ? VIR_ASSUME_REQUIRES : VIR_ASSUME_NONE;

    VirVal *entry_env = lc ? arena_alloc(arena, sizeof(*entry_env) * lc) : NULL;
    if (lc) memset(entry_env, 0, sizeof(*entry_env) * lc);
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        uint32_t lid = fn->params[pi].local_id, w = 0; int s = 0, b = 0;
        if (lid >= lc || !vir_scalar_info(fn->params[pi].type, &w, &s, &b)) {
            snprintf(err_buf, err_cap, "vir-indep: unsupported param");
            return 0;
        }
        entry_env[lid] = (VirVal){ .sym = vir_fmt(arena, "v_%s", fn->params[pi].name),
                                   .width = w, .is_signed = s, .is_bool = b, .valid = 1 };
    }

    VirEdge **preds = arena_alloc(arena, sizeof(*preds) * nb);
    uint32_t *pcnt = arena_alloc(arena, sizeof(*pcnt) * nb);
    uint32_t *pcap = arena_alloc(arena, sizeof(*pcap) * nb);
    memset(preds, 0, sizeof(*preds) * nb);
    memset(pcnt, 0, sizeof(*pcnt) * nb);
    memset(pcap, 0, sizeof(*pcap) * nb);

    VirObVec exp = {0};
    uint32_t id_seq = 0;

    for (uint32_t oi = 0; oi < n_ord; ++oi) {
        uint32_t bi = order[oi];
        const MirBlock *blk = &fn->blocks[bi];
        VirVal *env = lc ? arena_alloc(arena, sizeof(*env) * lc) : NULL;
        if (lc) memset(env, 0, sizeof(*env) * lc);
        const char *pc = "true";
        uint32_t assume = base_assume;

        if (bi == 0) {
            if (lc) memcpy(env, entry_env, sizeof(*env) * lc);
        } else if (pcnt[bi] == 0) {
            continue;
        } else if (pcnt[bi] == 1) {
            pc = preds[bi][0].pc;
            if (lc) memcpy(env, preds[bi][0].vals, sizeof(*env) * lc);
            assume |= VIR_ASSUME_BRANCH_COND;
        } else {
            pc = vir_fmt(arena, "_pc_b%u", bi);
            assume |= VIR_ASSUME_BRANCH_COND;
            for (uint32_t li = 0; li < lc; ++li) {
                int ok = 1, same = 1;
                VirVal f = preds[bi][0].vals[li];
                for (uint32_t e = 0; e < pcnt[bi]; ++e) {
                    VirVal ev = preds[bi][e].vals[li];
                    if (!ev.valid || ev.width != f.width || ev.is_signed != f.is_signed || ev.is_bool != f.is_bool) {
                        ok = 0; break;
                    }
                    if (strcmp(ev.sym, f.sym) != 0) same = 0;
                }
                if (!ok) continue;
                env[li] = same ? f : (VirVal){ .sym = vir_fmt(arena, "_s%u", id_seq++),
                                               .width = f.width, .is_signed = f.is_signed, .is_bool = f.is_bool, .valid = 1 };
            }
        }

        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->is_ghost) continue;
            if ((in->has_src_path && in->src_path.proj_count > 0) ||
                (in->has_src2_path && in->src2_path.proj_count > 0) ||
                (in->has_dst_path && in->dst_path.proj_count > 0)) {
                free(exp.items);
                snprintf(err_buf, err_cap, "vir-indep: projection unsupported in M0");
                return 0;
            }
            if (in->op == MIR_OP_NOP || in->op == MIR_OP_END_SCOPE) continue;
            if (in->op == MIR_OP_CONST_INT || in->op == MIR_OP_CONST_BOOL) {
                if (in->dst_local >= lc) { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: invalid dst"); return 0; }
                uint32_t w = 0; int s = 0, b = 0;
                vir_scalar_info(fn->locals[in->dst_local].type, &w, &s, &b);
                env[in->dst_local] = (VirVal){
                    .sym = (in->op == MIR_OP_CONST_BOOL || b)
                               ? (in->int_imm ? "true" : "false")
                               : vir_const_str(arena, mode, in->int_imm, w, s),
                    .width = w, .is_signed = s, .is_bool = (in->op == MIR_OP_CONST_BOOL) ? 1 : b, .valid = 1
                };
            } else if (in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE || in->op == MIR_OP_LOAD) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc || !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: invalid copy/load operand"); return 0;
                }
                env[in->dst_local] = env[in->src_path.root_local];
            } else if (in->op == MIR_OP_STORE) {
                if (!in->has_dst_path || in->dst_path.root_local >= lc || !in->has_src_path || in->src_path.root_local >= lc || !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: invalid store operand"); return 0;
                }
                env[in->dst_path.root_local] = env[in->src_path.root_local];
            } else if (in->op == MIR_OP_UNOP) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc || !env[in->src_path.root_local].valid ||
                    (mode == VIR_ARITH_MATH_INT && in->sub_op == MIR_UN_BNOT)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: invalid unop operand"); return 0;
                }
                VirVal sv = env[in->src_path.root_local];
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", id_seq++),
                                               .width = sv.width, .is_signed = sv.is_signed, .is_bool = sv.is_bool, .valid = 1 };
            } else if (in->op == MIR_OP_CMP) {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc ||
                    !env[in->src_path.root_local].valid || !env[in->src2_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: invalid cmp operand"); return 0;
                }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", id_seq++),
                                               .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
            } else if (in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP) {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc ||
                    !env[in->src_path.root_local].valid || !env[in->src2_path.root_local].valid ||
                    (mode == VIR_ARITH_MATH_INT && !vir_op_is_math_int_ok(in->op, in->sub_op))) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: invalid binop operand"); return 0;
                }
                VirVal lv = env[in->src_path.root_local], rv = env[in->src2_path.root_local];
                uint32_t w = lv.width; int sgn = lv.is_signed;
                const char *opsig = vir_fmt(arena, "lhs=%s:%c%u,rhs=%s:%c%u",
                                            lv.sym, sgn ? 'i' : 'u', w, rv.sym, rv.is_signed ? 'i' : 'u', w);
                int chk = (in->op == MIR_OP_CHECKED_BINOP);
                if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
                    if (mode == VIR_ARITH_MATH_INT && sgn) {
                        free(exp.items);
                        snprintf(err_buf, err_cap, "vir-indep: signed div/mod unsupported in MATH_INT mode");
                        return 0;
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                           VIR_OB_DIV0, opsig, pc, entry_env, env,
                           indep_safety_pred(arena, mode, in->op, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, VIR_OB_DIV0), assume);
                    if (sgn) {
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                               VIR_OB_INT_MIN_DIV, opsig, pc, entry_env, env,
                               indep_safety_pred(arena, mode, in->op, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, VIR_OB_INT_MIN_DIV), assume);
                    }
                } else if (chk && in->sub_op == MIR_BIN_ADD) {
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                           VIR_OB_OVERFLOW, opsig, pc, entry_env, env,
                           indep_safety_pred(arena, mode, in->op, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, VIR_OB_OVERFLOW), assume);
                } else if (chk && in->sub_op == MIR_BIN_SUB) {
                    VirObKind k = sgn ? VIR_OB_OVERFLOW : VIR_OB_UNDERFLOW;
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                           k, opsig, pc, entry_env, env,
                           indep_safety_pred(arena, mode, in->op, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, k), assume);
                } else if (chk && in->sub_op == MIR_BIN_MUL) {
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                           VIR_OB_OVERFLOW, opsig, pc, entry_env, env,
                           indep_safety_pred(arena, mode, in->op, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, VIR_OB_OVERFLOW), assume);
                } else if (mode == VIR_ARITH_BV && (in->sub_op == MIR_BIN_SHL || in->sub_op == MIR_BIN_SHR)) {
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                           VIR_OB_SHIFT_OOB, opsig, pc, entry_env, env,
                           indep_safety_pred(arena, mode, in->op, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, VIR_OB_SHIFT_OOB), assume);
                }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", id_seq++),
                                               .width = w, .is_signed = sgn, .is_bool = 0, .valid = 1 };
            } else if (in->op == MIR_OP_CAST) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc || !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: invalid cast operand"); return 0;
                }
                VirVal sv = env[in->src_path.root_local];
                uint32_t dw = 0; int dsgn = 0, dib = 0;
                if (sv.is_bool || !vir_scalar_info(fn->locals[in->dst_local].type, &dw, &dsgn, &dib) || dib) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: non-int cast unsupported"); return 0;
                }
                if (in->int_imm == MIR_CAST_CHECKED) {
                    const char *opsig = vir_fmt(arena, "src=%s:%c%u->%c%u",
                                                sv.sym, sv.is_signed ? 'i' : 'u', sv.width, dsgn ? 'i' : 'u', dw);
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, dw, dsgn, in->line, in->col,
                           VIR_OB_CAST_RANGE, opsig, pc, entry_env, env,
                           indep_safety_pred(arena, mode, in->op, in->sub_op, dw, dsgn, sv.sym, NULL, sv.width, sv.is_signed, VIR_OB_CAST_RANGE), assume);
                }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", id_seq++),
                                               .width = dw, .is_signed = dsgn, .is_bool = 0, .valid = 1 };
            } else {
                free(exp.items);
                snprintf(err_buf, err_cap, "vir-indep: unsupported opcode %d", (int)in->op);
                return 0;
            }
        }

        const MirTerm *t = &blk->term;
        if (t->kind == MIR_TERM_RET && fn->ensures_expr && fn->ensures_expr[0]) {
            int has_ret = (t->has_ret_path && t->ret_path.proj_count == 0 &&
                           t->ret_path.root_local < lc && env[t->ret_path.root_local].valid);
            const char *rsym = has_ret ? env[t->ret_path.root_local].sym : NULL;
            DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
            build_contract_subst(arena, fn, entry_env, rsym, has_ret, mode, &ev, &evc, &es, &esc);
            DxNode *ens = NULL; int esc_err = 0;
            if (!dx_parse_and_check(arena, mod, fn->ensures_expr, ev, evc,
                                    mode == VIR_ARITH_MATH_INT, 0, 1, &ens, NULL, &esc_err, err_buf, err_cap)) {
                free(exp.items);
                return 0;
            }
            const char *opsig = has_ret ? vir_fmt(arena, "ret=%s", rsym) : "ret=void";
            add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count, MIR_OP_NOP, MIR_BIN_ADD,
                   has_ret ? env[t->ret_path.root_local].width : 0,
                   has_ret ? env[t->ret_path.root_local].is_signed : 0,
                   t->line, t->col, VIR_OB_ENSURES, opsig, pc, entry_env, env,
                   vir_dx_to_str(arena, ens, es, esc), assume);
        } else if (t->kind == MIR_TERM_BR && t->target < nb) {
            uint32_t d = t->target;
            if (pcnt[d] == pcap[d]) {
                uint32_t nc = pcap[d] ? pcap[d] * 2 : 4;
                VirEdge *ne = arena_alloc(arena, sizeof(*ne) * nc);
                if (pcnt[d]) memcpy(ne, preds[d], sizeof(*ne) * pcnt[d]);
                preds[d] = ne; pcap[d] = nc;
            }
            VirVal *snap = lc ? arena_alloc(arena, sizeof(*snap) * lc) : NULL;
            if (lc) memcpy(snap, env, sizeof(*snap) * lc);
            preds[d][pcnt[d]++] = (VirEdge){ .from_bb = bi, .pc = pc, .vals = snap };
        } else if (t->kind == MIR_TERM_COND_BR && t->cond_local < lc && env[t->cond_local].valid) {
            const char *tpc = vir_fmt(arena, "_e%u", id_seq++);
            const char *epc = vir_fmt(arena, "_e%u", id_seq++);
            const char *conds[2] = { tpc, epc };
            uint32_t tgts[2] = { t->target, t->else_target };
            for (int k = 0; k < 2; ++k) {
                uint32_t d = tgts[k];
                if (d >= nb) continue;
                if (pcnt[d] == pcap[d]) {
                    uint32_t nc = pcap[d] ? pcap[d] * 2 : 4;
                    VirEdge *ne = arena_alloc(arena, sizeof(*ne) * nc);
                    if (pcnt[d]) memcpy(ne, preds[d], sizeof(*ne) * pcnt[d]);
                    preds[d] = ne; pcap[d] = nc;
                }
                VirVal *snap = lc ? arena_alloc(arena, sizeof(*snap) * lc) : NULL;
                if (lc) memcpy(snap, env, sizeof(*snap) * lc);
                preds[d][pcnt[d]++] = (VirEdge){ .from_bb = bi, .pc = conds[k], .vals = snap };
            }
        }
    }

    *expected_out = arena_alloc(arena, sizeof(VirObligation) * (exp.count ? exp.count : 1));
    if (exp.count) memcpy(*expected_out, exp.items, sizeof(VirObligation) * exp.count);
    *count_out = exp.count;
    free(exp.items);
    return 1;
}

VirValidateStatus vir_validate_manifest(const VirObligation *expected,
                                        uint32_t expected_count,
                                        const VirObligation *emitted,
                                        uint32_t emitted_count,
                                        const char expected_mir_sha256[65],
                                        int require_discharged,
                                        char *err_buf, size_t err_cap) {
    unsigned char *matched = expected_count ? calloc(expected_count, 1) : NULL;

    /* 1. Detect duplicates among emitted obligations. */
    for (uint32_t i = 0; i < emitted_count; ++i) {
        if (!emitted[i].oid) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: emitted obligation %u has null oid", i);
            return VIR_VAL_SUBSTITUTED_OB;
        }
        for (uint32_t j = i + 1; j < emitted_count; ++j) {
            if (emitted[j].oid && strcmp(emitted[i].oid, emitted[j].oid) == 0) {
                free(matched);
                snprintf(err_buf, err_cap, "vir manifest: duplicate obligation '%s'", emitted[i].oid);
                return VIR_VAL_DUPLICATE_OB;
            }
        }
    }

    /* 2. Bind every emitted obligation semantically to its expected counterpart. */
    for (uint32_t i = 0; i < emitted_count; ++i) {
        const VirObligation *em = &emitted[i];
        int found = -1;
        for (uint32_t k = 0; k < expected_count; ++k) {
            if (strcmp(em->oid, expected[k].oid) == 0) { found = (int)k; break; }
        }
        if (found < 0) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: unexpected/substituted obligation '%s'", em->oid);
            return VIR_VAL_SUBSTITUTED_OB;
        }
        const VirObligation *ex = &expected[found];
        matched[found] = 1;

        if ((em->assumption_mask & ~VIR_ASSUME_ALLOWED_MASK) != 0 ||
            (em->assumption_mask & ~ex->assumption_mask) != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' uses unapproved assumption mask 0x%x (expected <= 0x%x)",
                     em->oid, em->assumption_mask, ex->assumption_mask);
            return VIR_VAL_UNAPPROVED_ASSUMPTION;
        }
        if (expected_mir_sha256 && expected_mir_sha256[0] &&
            strncmp(em->mir_sha256, expected_mir_sha256, 64) != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' has stale MIR digest (proof evidence does not match current MIR)",
                     em->oid);
            return VIR_VAL_STALE_EVIDENCE;
        }
        if (em->kind != ex->kind || em->block_id != ex->block_id || em->inst_idx != ex->inst_idx ||
            em->op != ex->op || em->sub_op != ex->sub_op || em->bit_width != ex->bit_width ||
            em->is_signed != ex->is_signed ||
            strcmp(em->operands_sig ? em->operands_sig : "", ex->operands_sig ? ex->operands_sig : "") != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' substituted operation/operands metadata",
                     em->oid);
            return VIR_VAL_SUBSTITUTED_OB;
        }
        if (strcmp(em->path_cond ? em->path_cond : "", ex->path_cond ? ex->path_cond : "") != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' path condition mismatch (got '%s', expected '%s')",
                     em->oid, em->path_cond ? em->path_cond : "", ex->path_cond ? ex->path_cond : "");
            return VIR_VAL_PATH_COND_MISMATCH;
        }
        if (strncmp(em->state_digest, ex->state_digest, 64) != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' entry/current state digest mismatch",
                     em->oid);
            return VIR_VAL_STATE_MISMATCH;
        }
        if (strcmp(em->predicate ? em->predicate : "", ex->predicate ? ex->predicate : "") != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' predicate mismatch (got '%s', expected '%s')",
                     em->oid, em->predicate ? em->predicate : "", ex->predicate ? ex->predicate : "");
            return VIR_VAL_PREDICATE_MISMATCH;
        }
        if (require_discharged &&
            (em->status != VIR_OB_VERIFIED_CPC_ETHOS || !em->proof_digest[0])) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' is not independently discharged (status=%d)",
                     em->oid, (int)em->status);
            return VIR_VAL_UNRESOLVED_OB;
        }
    }

    /* 3. Verify every expected obligation is accounted for (zero omissions). */
    for (uint32_t k = 0; k < expected_count; ++k) {
        if (!matched[k]) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: missing required obligation '%s'", expected[k].oid);
            return VIR_VAL_MISSING_OB;
        }
    }
    free(matched);
    return VIR_VAL_OK;
}

char *vir_emit_smt2_obligation(Arena *arena, const VirFunc *vf, const VirObligation *ob) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return arena_strdup(arena, "");
    fprintf(f, "(set-logic %s)\n", vf->mode == VIR_ARITH_MATH_INT ? "QF_LIA" : "QF_BV");
    for (uint32_t i = 0; i < vf->decl_count; ++i)
        fprintf(f, "%s\n", vf->decls[i]);
    fprintf(f, "(assert (and %s (not %s)))\n(check-sat)\n", ob->path_cond, ob->predicate);
    fclose(f);
    char *out = arena_strdup(arena, buf);
    free(buf);
    return out;
}

int vir_verify_func_strict(Arena *arena, const MirModule *mod, const MirFunc *fn,
                           VirArithMode mode, const char *cpc_sig_path,
                           VirFunc *out_vf, char *err_buf, size_t err_cap) {
    VirFunc vf = {0};
    if (!vir_lower_func(arena, mod, fn, mode, &vf, err_buf, err_cap)) return 0;

    VirObligation *expected = NULL;
    uint32_t expected_cnt = 0;
    if (!vir_extract_expected_obligations(arena, mod, fn, mode, &expected, &expected_cnt, err_buf, err_cap))
        return 0;

    VirValidateStatus vs = vir_validate_manifest(expected, expected_cnt, vf.obs, vf.ob_count,
                                                 vf.mir_sha256, 0, err_buf, err_cap);
    if (vs != VIR_VAL_OK) return 0;

    for (uint32_t i = 0; i < vf.ob_count; ++i) {
        VirObligation *ob = &vf.obs[i];
        char *smt = vir_emit_smt2_obligation(arena, &vf, ob);
        WkyAletheReport rep = {0};
        char cerr[512] = "";
        WkyAletheStatus st = wky_cvc5_cpc_prove_and_check(arena, smt, cpc_sig_path, 1, &rep, cerr, sizeof(cerr));
        if (st == WKY_ALETHE_OK) {
            ob->status = VIR_OB_VERIFIED_CPC_ETHOS;
            still_sha256_hex((const unsigned char *)smt, strlen(smt), ob->proof_digest);
        } else if (st == WKY_ALETHE_SAT) {
            ob->status = VIR_OB_REFUTED;
            snprintf(err_buf, err_cap, "vir: obligation '%s' refuted (sat): %s", ob->oid, ob->predicate);
            if (out_vf) *out_vf = vf;
            return 0;
        } else if (strstr(cerr, "timed out") || strstr(cerr, "timeout")) {
            ob->status = VIR_OB_TIMEOUT_UNRESOLVED;
            snprintf(err_buf, err_cap, "vir: obligation '%s' unresolved (timeout): %s", ob->oid, cerr);
            if (out_vf) *out_vf = vf;
            return 0;
        } else {
            ob->status = VIR_OB_UNKNOWN_UNRESOLVED;
            snprintf(err_buf, err_cap, "vir: obligation '%s' unresolved: %s", ob->oid, cerr);
            if (out_vf) *out_vf = vf;
            return 0;
        }
    }

    vs = vir_validate_manifest(expected, expected_cnt, vf.obs, vf.ob_count,
                               vf.mir_sha256, 1, err_buf, err_cap);
    if (out_vf) *out_vf = vf;
    return vs == VIR_VAL_OK;
}
