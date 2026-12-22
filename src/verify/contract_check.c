#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/contract_check.h"
#include "still/alethe_carcara.h"
#include "still/delta_expr.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const char *sym;
    DxSort sort;
    int valid;
} SymVal;

typedef struct {
    const char *pc;
    const char *cond;
    uint32_t line;
    const char *desc;
} Obligation;

typedef struct {
    uint32_t local_id;
    uint32_t field_idx;
    const char *param_name;
    const char *field_name;
    const char *entry_sym;
    DxSort sort;
    int is_mut_param;
} TrackedField;

typedef struct {
    uint32_t from_bb;
    const char *cond;
    SymVal *exit_state;
    SymVal *exit_fields;
} EdgeState;

static int find_tracked_field(const TrackedField *tfs, uint32_t count,
                              uint32_t local_id, uint32_t field_idx) {
    for (uint32_t i = 0; i < count; ++i)
        if (tfs[i].local_id == local_id && tfs[i].field_idx == field_idx) return (int)i;
    return -1;
}

static char *fmt_arena(Arena *arena, const char *fmt, ...) {
    char stack_buf[512];
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(stack_buf, sizeof(stack_buf), fmt, ap);
    va_end(ap);
    if (n < 0) { va_end(ap2); return ""; }
    if ((size_t)n < sizeof(stack_buf)) {
        va_end(ap2);
        return arena_strdup(arena, stack_buf);
    }
    char *out = arena_alloc(arena, (size_t)n + 1);
    vsnprintf(out, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    return out;
}

static int bv_int_sort(const MirType *t, DxSort *out) {
    return dx_sort_from_mir_type(t, 0, out) &&
           (out->kind == DX_SORT_BV || out->kind == DX_SORT_BOOL || out->kind == DX_SORT_INT);
}

static int is_bv_scalar(DxSort s) {
    return s.kind == DX_SORT_BV;
}

static const char *coerce_sym_bv(Arena *arena, SymVal sv, DxSort target) {
    if (!sv.valid) return NULL;
    if (dx_sorts_equal(sv.sort, target)) return sv.sym;
    if (sv.sort.kind == DX_SORT_BV && target.kind == DX_SORT_BV) {
        if (target.width > sv.sort.width) {
            return fmt_arena(arena, "((_ %s %u) %s)",
                             sv.sort.is_signed ? "sign_extend" : "zero_extend",
                             target.width - sv.sort.width, sv.sym);
        }
        if (target.width < sv.sort.width) {
            return fmt_arena(arena, "((_ extract %u 0) %s)", target.width - 1, sv.sym);
        }
        return sv.sym; /* same width signedness cast */
    }
    if (sv.sort.kind == DX_SORT_BOOL && target.kind == DX_SORT_BV) {
        return fmt_arena(arena, "(ite %s (_ bv1 %u) (_ bv0 %u))",
                         sv.sym, target.width, target.width);
    }
    if (sv.sort.kind == DX_SORT_BV && target.kind == DX_SORT_BOOL) {
        return fmt_arena(arena, "(distinct %s (_ bv0 %u))", sv.sym, sv.sort.width);
    }
    return NULL;
}

static const char *bv_msb(Arena *arena, const char *e, uint32_t w) {
    return fmt_arena(arena, "((_ extract %u %u) %s)", w - 1, w - 1, e);
}

static const char *bv_min_signed(Arena *arena, uint32_t w) {
    /* 1 << (w - 1) */
    uint64_t val = (w == 64) ? (1ULL << 63) : (1ULL << (w - 1));
    return fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)val, w);
}

static const char *bv_all_ones(Arena *arena, uint32_t w) {
    uint64_t val = (w == 64) ? UINT64_MAX : ((1ULL << w) - 1ULL);
    return fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)val, w);
}

static int dfs_topo(const MirFunc *fn, uint32_t bb, unsigned char *color,
                    uint32_t *post, uint32_t *post_n) {
    color[bb] = 1; /* visiting */
    const MirTerm *t = &fn->blocks[bb].term;
    uint32_t succs[2];
    uint32_t sc = 0;
    if (t->kind == MIR_TERM_BR && t->target < fn->block_count) succs[sc++] = t->target;
    else if (t->kind == MIR_TERM_COND_BR) {
        if (t->target < fn->block_count) succs[sc++] = t->target;
        if (t->else_target < fn->block_count && t->else_target != t->target)
            succs[sc++] = t->else_target;
    }
    for (uint32_t i = 0; i < sc; ++i) {
        uint32_t nx = succs[i];
        if (color[nx] == 1) return 0; /* back-edge -> loop! */
        if (color[nx] == 0 && !dfs_topo(fn, nx, color, post, post_n)) return 0;
    }
    color[bb] = 2;
    post[(*post_n)++] = bb;
    return 1;
}

static char *dx_to_smt_str(Arena *arena, const DxNode *n,
                           const DxSubst *substs, uint32_t subst_cnt) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *mf = open_memstream(&buf, &sz);
    if (!mf) return "false";
    dx_emit_smt(mf, n, "v_", substs, subst_cnt);
    fclose(mf);
    char *res = arena_strdup(arena, buf);
    free(buf);
    return res;
}

static WkyContractStatus run_obligations_z3(Arena *arena,
                                            int strict_cert,
                                            const char *decls_and_defs,
                                            const Obligation *obs, uint32_t ob_count,
                                            const char *func_name,
                                            char *err_buf, size_t err_cap) {
    if (ob_count == 0) return WKY_CONTRACT_OK;
    /* Fast path: check all obligations simultaneously in a single query. */
    char *smt = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&smt, &sz);
    if (!f) {
        snprintf(err_buf, err_cap, "open_memstream failed");
        return WKY_CONTRACT_SOLVER_ERROR;
    }
    fputs(decls_and_defs, f);
    if (ob_count == 1) {
        fprintf(f, "(assert (and %s (not %s)))\n(check-sat)\n", obs[0].pc, obs[0].cond);
    } else {
        fputs("(assert (or", f);
        for (uint32_t i = 0; i < ob_count; ++i) {
            fprintf(f, " (and %s (not %s))", obs[i].pc, obs[i].cond);
        }
        fputs("))\n(check-sat)\n", f);
    }
    fclose(f);

    const char *dump_vc = getenv("WKY_DUMP_VC_SMT");
    if (dump_vc && *dump_vc) {
        FILE *df = fopen(dump_vc, "w");
        if (df) { fputs(smt, df); fclose(df); }
    }

    if (strict_cert) {
        /* Under --strict-cert, require certified CPC proof via cvc5 1.5.0 -> Ethos 0.3.0
         * (covers QF_UFBV bit-vectors, LIA, and EUF with zero silent Z3 fallback!). */
        WkyAletheReport arep;
        char aerr[512] = "";
        WkyAletheStatus ast = wky_cvc5_cpc_prove_and_check(arena, smt, NULL, 1, &arep, aerr, sizeof(aerr));
        free(smt);
        if (ast == WKY_ALETHE_OK) return WKY_CONTRACT_OK;
        if (ast != WKY_ALETHE_SAT) {
            snprintf(err_buf, err_cap, "%s: --strict-cert certified cvc5 CPC->Ethos check failed: %s",
                     func_name, aerr);
            return WKY_CONTRACT_SOLVER_ERROR;
        }
        /* ast == WKY_ALETHE_SAT: fall through to pinpoint exact failing obligation + counterexample. */
    } else {
        WkyZ3Status zs = wky_z3_check_smt(smt, NULL, 0, err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_UNSAT) return WKY_CONTRACT_OK;
        if (zs == WKY_Z3_ERROR) return WKY_CONTRACT_SOLVER_ERROR;
    }

    /* At least one obligation failed: pinpoint the exact failing obligation + model. */
    for (uint32_t i = 0; i < ob_count; ++i) {
        smt = NULL; sz = 0;
        f = open_memstream(&smt, &sz);
        if (!f) {
            snprintf(err_buf, err_cap, "open_memstream failed");
            return WKY_CONTRACT_SOLVER_ERROR;
        }
        fputs(decls_and_defs, f);
        fprintf(f, "(assert (and %s (not %s)))\n(check-sat)\n(get-model)\n",
                obs[i].pc, obs[i].cond);
        fclose(f);
        char ce[512] = "";
        WkyZ3Status zs = wky_z3_check_smt(smt, ce, sizeof(ce), err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_ERROR) return WKY_CONTRACT_SOLVER_ERROR;
        if (zs == WKY_Z3_SAT) {
            snprintf(err_buf, err_cap,
                     "%s (line %u): %s (counterexample: %s)",
                     func_name, obs[i].line, obs[i].desc, ce);
            return WKY_CONTRACT_VIOLATED;
        }
    }
    snprintf(err_buf, err_cap, "%s: combined contract query was sat but no single obligation matched", func_name);
    return WKY_CONTRACT_SOLVER_ERROR;
}

static WkyContractStatus verify_func_body(Arena *arena, const MirModule *mod,
                                          const MirFunc *fn,
                                          char *err_buf, size_t err_cap) {
    if (fn->is_extern || fn->block_count == 0) return WKY_CONTRACT_OK;
    uint32_t nb = fn->block_count;
    unsigned char *color = arena_alloc(arena, nb);
    uint32_t *post = arena_alloc(arena, sizeof(*post) * nb);
    memset(color, 0, nb);
    uint32_t post_n = 0;
    if (!dfs_topo(fn, 0, color, post, &post_n)) {
        snprintf(err_buf, err_cap,
                 "%s (line %u): loop detected inside contracted function; inductive loop invariant verification is not yet supported (fail-closed)",
                 fn->name, fn->line);
        return WKY_CONTRACT_UNSUPPORTED_LOOP;
    }
    uint32_t *topo = arena_alloc(arena, sizeof(*topo) * post_n);
    for (uint32_t i = 0; i < post_n; ++i) topo[i] = post[post_n - 1 - i];

    char *decls = NULL;
    size_t dsz = 0;
    FILE *df = open_memstream(&decls, &dsz);
    if (!df) {
        snprintf(err_buf, err_cap, "open_memstream failed");
        return WKY_CONTRACT_SOLVER_ERROR;
    }
    fputs("(set-logic QF_UFBV)\n", df);

    /* Declare function parameters as v_<name> and track param DxVars. */
    DxVar pvars[17];
    uint32_t pc = fn->param_count < 16 ? fn->param_count : 16;
    for (uint32_t i = 0; i < pc; ++i) {
        DxSort s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        if (!bv_int_sort(fn->params[i].type, &s)) {
            fclose(df); free(decls);
            snprintf(err_buf, err_cap, "%s: unsupported parameter type for '%s' in contract verifier",
                     fn->name, fn->params[i].name);
            return WKY_CONTRACT_VIOLATED;
        }
        pvars[i] = (DxVar){ .name = fn->params[i].name, .sort = s, .mir_type = fn->params[i].type };
        fprintf(df, "(declare-const v_%s ", fn->params[i].name);
        dx_emit_sort(df, s);
        fputs(")\n", df);
    }

    DxSort ret_sort = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    if (fn->ret_type && fn->ret_type->kind != MIR_TY_VOID)
        bv_int_sort(fn->ret_type, &ret_sort);

    /* Parse @requires and @ensures (if any). */
    DxNode *req_node = NULL, *ens_node = NULL;
    if (fn->requires_expr) {
        int esc = 0;
        if (!dx_parse_and_check(arena, mod, fn->requires_expr, pvars, pc, 0, 0, 1,
                                &req_node, NULL, &esc, err_buf, err_cap)) {
            fclose(df); free(decls);
            return WKY_CONTRACT_VIOLATED;
        }
        if (dx_has_post(req_node)) {
            fclose(df); free(decls);
            snprintf(err_buf, err_cap, "%s: post(...) is only allowed in @ensures(...), not @requires(...)",
                     fn->name);
            return WKY_CONTRACT_VIOLATED;
        }
    }
    if (fn->ensures_expr) {
        DxVar qvars[17];
        memcpy(qvars, pvars, sizeof(DxVar) * pc);
        qvars[pc] = (DxVar){ .name = "ret", .sort = ret_sort, .mir_type = fn->ret_type };
        int esc = 0;
        if (!dx_parse_and_check(arena, mod, fn->ensures_expr, qvars, pc + 1, 0, 0, 1,
                                &ens_node, NULL, &esc, err_buf, err_cap)) {
            fclose(df); free(decls);
            return WKY_CONTRACT_VIOLATED;
        }
    }

    /* Declare any entry-state field projections mentioned in @requires / @ensures.
     * `post_*` symbols are substituted with exact exit-state SSA values at MIR_TERM_RET. */
    DxVar fvars[64];
    uint32_t fcount = 0;
    dx_collect_fields(arena, req_node, fvars, &fcount, 64);
    dx_collect_fields(arena, ens_node, fvars, &fcount, 64);
    for (uint32_t i = 0; i < fcount; ++i) {
        if (strncmp(fvars[i].name, "post_", 5) == 0) {
            /* Validate that `post(x)` / `post(s.f)` targets a `mut` or `out` parameter! */
            const char *rest = fvars[i].name + 5;
            const char *sep = strstr(rest, "__");
            size_t plen = sep ? (size_t)(sep - rest) : strlen(rest);
            int ok_mut_out = 0;
            for (uint32_t pi = 0; pi < pc; ++pi) {
                if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                    strlen(fn->params[pi].name) == plen &&
                    strncmp(fn->params[pi].name, rest, plen) == 0) {
                    ok_mut_out = 1;
                    break;
                }
            }
            if (!ok_mut_out) {
                fclose(df); free(decls);
                snprintf(err_buf, err_cap,
                         "%s: post(%.*s...) requires a `mut` or `out` parameter",
                         fn->name, (int)plen, rest);
                return WKY_CONTRACT_VIOLATED;
            }
            continue;
        }
        fprintf(df, "(declare-const v_%s ", fvars[i].name);
        dx_emit_sort(df, fvars[i].sort);
        fputs(")\n", df);
    }

    /* Track scalar fields of struct parameters (enables exact @strong_fault_rollback proofs
     * on `mut Struct` parameters and field-projection @ensures like `post(dst.alg_id) == 1`). */
    TrackedField tfields[128];
    uint32_t tf_count = 0;
    for (uint32_t pi = 0; pi < pc; ++pi) {
        const MirType *pt = fn->params[pi].type;
        if (!pt || pt->kind != MIR_TY_STRUCT || !pt->name) continue;
        const MirStruct *st = mir_find_struct(mod, pt->name);
        if (!st || st->is_opaque) continue;
        for (uint32_t fi = 0; fi < st->field_count && tf_count < 128; ++fi) {
            DxSort fs;
            if (!bv_int_sort(st->fields[fi].type, &fs) ||
                (fs.kind != DX_SORT_BV && fs.kind != DX_SORT_BOOL))
                continue;
            char *flat = fmt_arena(arena, "%s__%s", fn->params[pi].name, st->fields[fi].name);
            int already_decl = 0;
            for (uint32_t k = 0; k < fcount; ++k) {
                if (!strcmp(fvars[k].name, flat)) { already_decl = 1; break; }
            }
            char *esym = fmt_arena(arena, "v_%s", flat);
            if (!already_decl) {
                fprintf(df, "(declare-const %s ", esym);
                dx_emit_sort(df, fs);
                fputs(")\n", df);
            }
            tfields[tf_count++] = (TrackedField){
                .local_id = fn->params[pi].local_id,
                .field_idx = fi,
                .param_name = fn->params[pi].name,
                .field_name = st->fields[fi].name,
                .entry_sym = esym,
                .sort = fs,
                .is_mut_param = (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT)
            };
        }
    }

    /* Assert function precondition @requires(...) at entry. */
    if (req_node) {
        fputs("(assert ", df);
        dx_emit_smt(df, req_node, "v_", NULL, 0);
        fputs(")\n", df);
    }

    /* Track declared uninterpreted functions for pure+deterministic callees. */
    const char *uf_names[64];
    uint32_t uf_count = 0;

    /* Per-block incoming edges array. */
    EdgeState **in_edges = arena_alloc(arena, sizeof(*in_edges) * nb);
    uint32_t *in_cap = arena_alloc(arena, sizeof(*in_cap) * nb);
    uint32_t *in_cnt = arena_alloc(arena, sizeof(*in_cnt) * nb);
    memset(in_edges, 0, sizeof(*in_edges) * nb);
    memset(in_cap, 0, sizeof(*in_cap) * nb);
    memset(in_cnt, 0, sizeof(*in_cnt) * nb);

    Obligation *obs = NULL;
    uint32_t ob_cnt = 0, ob_cap = 0;
    #define PUSH_OB(pc_s, cond_s, ln, dsc) do { \
        if (ob_cnt == ob_cap) { \
            uint32_t nc = ob_cap ? ob_cap * 2 : 32; \
            Obligation *no = realloc(obs, sizeof(*no) * nc); \
            if (!no) { fclose(df); free(decls); free(obs); snprintf(err_buf, err_cap, "OOM"); return WKY_CONTRACT_SOLVER_ERROR; } \
            obs = no; ob_cap = nc; \
        } \
        obs[ob_cnt++] = (Obligation){ .pc = (pc_s), .cond = (cond_s), .line = (ln), .desc = (dsc) }; \
    } while (0)

    uint32_t sym_seq = 0;
    uint32_t lc = fn->local_count;
    int check_no_abort = fn->assurance.is_no_abort || fn->assurance.is_boundary;

    for (uint32_t ti = 0; ti < post_n; ++ti) {
        uint32_t bi = topo[ti];
        const MirBlock *blk = &fn->blocks[bi];
        SymVal *state = lc ? arena_alloc(arena, sizeof(*state) * lc) : NULL;
        if (lc) memset(state, 0, sizeof(*state) * lc);
        SymVal *fstate = tf_count ? arena_alloc(arena, sizeof(*fstate) * tf_count) : NULL;
        if (tf_count) memset(fstate, 0, sizeof(*fstate) * tf_count);

        const char *pc_sym = "true";
        if (bi == 0) {
            for (uint32_t pi = 0; pi < pc; ++pi) {
                uint32_t lid = fn->params[pi].local_id;
                if (lid < lc) {
                    state[lid] = (SymVal){
                        .sym = fmt_arena(arena, "v_%s", fn->params[pi].name),
                        .sort = pvars[pi].sort,
                        .valid = 1
                    };
                }
            }
            for (uint32_t fi = 0; fi < tf_count; ++fi) {
                fstate[fi] = (SymVal){
                    .sym = tfields[fi].entry_sym,
                    .sort = tfields[fi].sort,
                    .valid = 1
                };
            }
        } else if (in_cnt[bi] == 0) {
            continue; /* unreachable */
        } else if (in_cnt[bi] == 1) {
            pc_sym = in_edges[bi][0].cond;
            if (lc) memcpy(state, in_edges[bi][0].exit_state, sizeof(*state) * lc);
            if (tf_count) memcpy(fstate, in_edges[bi][0].exit_fields, sizeof(*fstate) * tf_count);
        } else {
            uint32_t ec = in_cnt[bi];
            char *pc_name = fmt_arena(arena, "_pc_b%u", bi);
            fprintf(df, "(define-fun %s () Bool (or", pc_name);
            for (uint32_t ei = 0; ei < ec; ++ei) fprintf(df, " %s", in_edges[bi][ei].cond);
            fputs("))\n", df);
            pc_sym = pc_name;

            for (uint32_t li = 0; li < lc; ++li) {
                int all_valid = 1, all_same = 1;
                SymVal first = in_edges[bi][0].exit_state[li];
                for (uint32_t ei = 0; ei < ec; ++ei) {
                    SymVal ev = in_edges[bi][ei].exit_state[li];
                    if (!ev.valid) { all_valid = 0; break; }
                    if (ev.sym != first.sym && strcmp(ev.sym, first.sym) != 0) all_same = 0;
                    if (!dx_sorts_equal(ev.sort, first.sort)) { all_valid = 0; break; }
                }
                if (!all_valid) continue;
                if (all_same) {
                    state[li] = first;
                } else {
                    char *mname = fmt_arena(arena, "_m%u", sym_seq++);
                    fprintf(df, "(define-fun %s () ", mname);
                    dx_emit_sort(df, first.sort);
                    fputc(' ', df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei) {
                        fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, in_edges[bi][ei].exit_state[li].sym);
                    }
                    fputs(in_edges[bi][ec - 1].exit_state[li].sym, df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                    fputs(")\n", df);
                    state[li] = (SymVal){ .sym = mname, .sort = first.sort, .valid = 1 };
                }
            }
            for (uint32_t fi = 0; fi < tf_count; ++fi) {
                int all_valid = 1, all_same = 1;
                SymVal first = in_edges[bi][0].exit_fields[fi];
                for (uint32_t ei = 0; ei < ec; ++ei) {
                    SymVal ev = in_edges[bi][ei].exit_fields[fi];
                    if (!ev.valid) { all_valid = 0; break; }
                    if (ev.sym != first.sym && strcmp(ev.sym, first.sym) != 0) all_same = 0;
                    if (!dx_sorts_equal(ev.sort, first.sort)) { all_valid = 0; break; }
                }
                if (!all_valid) continue;
                if (all_same) {
                    fstate[fi] = first;
                } else {
                    char *mname = fmt_arena(arena, "_fm%u", sym_seq++);
                    fprintf(df, "(define-fun %s () ", mname);
                    dx_emit_sort(df, first.sort);
                    fputc(' ', df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei) {
                        fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, in_edges[bi][ei].exit_fields[fi].sym);
                    }
                    fputs(in_edges[bi][ec - 1].exit_fields[fi].sym, df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                    fputs(")\n", df);
                    fstate[fi] = (SymVal){ .sym = mname, .sort = first.sort, .valid = 1 };
                }
            }
        }

        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->is_ghost) continue;
            /* Under @no_abort, verify fixed-array index projections (`[N]T`) stay in bounds! */
            if (check_no_abort) {
                const MirPath *paths[3] = {
                    in->has_dst_path ? &in->dst_path : NULL,
                    in->has_src_path ? &in->src_path : NULL,
                    in->has_src2_path ? &in->src2_path : NULL
                };
                for (int pk = 0; pk < 3; ++pk) {
                    const MirPath *p = paths[pk];
                    if (!p || p->proj_count == 0 || p->root_local >= lc) continue;
                    const MirType *pty = fn->locals[p->root_local].type;
                    for (uint32_t pj = 0; pj < p->proj_count && pty; ++pj) {
                        const MirProj *pr = &p->projs[pj];
                        if (pr->kind == MIR_PROJ_FIELD) {
                            if (pty->kind == MIR_TY_VIEW_REF || pty->kind == MIR_TY_OWNER) pty = pty->inner;
                            const MirStruct *ms = (pty && pty->kind == MIR_TY_STRUCT && pty->name)
                                                      ? mir_find_struct(mod, pty->name) : NULL;
                            pty = (ms && pr->field_index < ms->field_count) ? ms->fields[pr->field_index].type : NULL;
                        } else if (pr->kind == MIR_PROJ_DEREF) {
                            pty = pty->inner;
                        } else if (pr->kind == MIR_PROJ_INDEX) {
                            if (pty->kind == MIR_TY_ARRAY && pty->array_len > 0) {
                                if (pr->index_expr.kind == MIR_SYM_CONST) {
                                    if (pr->index_expr.value < 0 ||
                                        (uint64_t)pr->index_expr.value >= pty->array_len) {
                                        PUSH_OB(pc_sym, "false", in->line,
                                                "constant array index out of bounds under @no_abort");
                                    }
                                } else if (pr->index_expr.kind == MIR_SYM_LOCAL &&
                                           pr->index_expr.local_id < lc &&
                                           state[pr->index_expr.local_id].valid) {
                                    DxSort u64s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                                    const char *isym = coerce_sym_bv(arena, state[pr->index_expr.local_id], u64s);
                                    if (isym) {
                                        PUSH_OB(pc_sym,
                                                fmt_arena(arena, "(bvult %s (_ bv%llu 64))",
                                                          isym, (unsigned long long)pty->array_len),
                                                in->line, "array index may be out of bounds under @no_abort");
                                    } else {
                                        PUSH_OB(pc_sym, "false", in->line,
                                                "array index sort unmodeled under @no_abort");
                                    }
                                } else {
                                    PUSH_OB(pc_sym, "false", in->line,
                                            "dynamic array index unmodeled; cannot prove bounds under @no_abort");
                                }
                            }
                            pty = pty->inner;
                        }
                    }
                }
            }
            switch (in->op) {
            case MIR_OP_NOP:
            case MIR_OP_END_LOAN:
            case MIR_OP_END_SCOPE:
            case MIR_OP_ORIGIN_JOIN:
            case MIR_OP_LOOP_INDEX:
            case MIR_OP_GHOST:
            case MIR_OP_ASSERT:
            case MIR_OP_ASSUME:
            case MIR_OP_LINEARIZE:
            case MIR_OP_LOCK_ACQUIRE:
            case MIR_OP_LOCK_RELEASE:
            case MIR_OP_ATOMIC_LOAD:
            case MIR_OP_ATOMIC_STORE:
            case MIR_OP_ATOMIC_CAS:
            case MIR_OP_FREE:
            case MIR_OP_DROP:
                break;

            case MIR_OP_CONST_INT:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (bv_int_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_BV) {
                        uint64_t uv = (uint64_t)in->int_imm;
                        if (ds.width < 64) uv &= ((1ULL << ds.width) - 1ULL);
                        state[in->dst_local] = (SymVal){
                            .sym = fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)uv, ds.width),
                            .sort = ds, .valid = 1
                        };
                    } else if (ds.kind == DX_SORT_BOOL) {
                        state[in->dst_local] = (SymVal){
                            .sym = in->int_imm ? "true" : "false",
                            .sort = ds, .valid = 1
                        };
                    }
                }
                break;

            case MIR_OP_CONST_BOOL:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    state[in->dst_local] = (SymVal){
                        .sym = in->int_imm ? "true" : "false",
                        .sort = (DxSort){ .kind = DX_SORT_BOOL }, .valid = 1
                    };
                }
                break;

            case MIR_OP_COPY:
            case MIR_OP_LOAD:
            case MIR_OP_MOVE:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    int tf_idx = -1;
                    if (in->has_src_path && in->src_path.proj_count == 1 &&
                        in->src_path.projs[0].kind == MIR_PROJ_FIELD) {
                        tf_idx = find_tracked_field(tfields, tf_count,
                                                    in->src_path.root_local,
                                                    in->src_path.projs[0].field_index);
                    }
                    if (tf_idx >= 0 && fstate[tf_idx].valid) {
                        DxSort ds;
                        SymVal sv = fstate[tf_idx];
                        if (bv_int_sort(fn->locals[in->dst_local].type, &ds)) {
                            const char *c = coerce_sym_bv(arena, sv, ds);
                            state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                                     : (SymVal){ .valid = 0 };
                        } else {
                            state[in->dst_local] = sv;
                        }
                    } else if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                        DxSort ds;
                        SymVal sv = state[in->src_path.root_local];
                        if (bv_int_sort(fn->locals[in->dst_local].type, &ds)) {
                            const char *c = coerce_sym_bv(arena, sv, ds);
                            state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                                     : (SymVal){ .valid = 0 };
                        } else {
                            state[in->dst_local] = sv;
                        }
                    } else {
                        DxSort ds;
                        if (bv_int_sort(fn->locals[in->dst_local].type, &ds) &&
                            (ds.kind == DX_SORT_BV || ds.kind == DX_SORT_BOOL)) {
                            char *un = fmt_arena(arena, "_u%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", un);
                            dx_emit_sort(df, ds);
                            fputs(")\n", df);
                            state[in->dst_local] = (SymVal){ .sym = un, .sort = ds, .valid = 1 };
                        } else {
                            state[in->dst_local].valid = 0;
                        }
                    }
                }
                break;

            case MIR_OP_STORE:
            case MIR_OP_REINIT:
                if (in->has_dst_path && in->dst_path.proj_count == 1 &&
                    in->dst_path.projs[0].kind == MIR_PROJ_FIELD) {
                    int tf_idx = find_tracked_field(tfields, tf_count,
                                                    in->dst_path.root_local,
                                                    in->dst_path.projs[0].field_index);
                    if (tf_idx >= 0) {
                        if (in->has_src_path && in->src_path.proj_count == 0 &&
                            in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                            const char *c = coerce_sym_bv(arena, state[in->src_path.root_local],
                                                          tfields[tf_idx].sort);
                            fstate[tf_idx] = c ? (SymVal){ .sym = c, .sort = tfields[tf_idx].sort, .valid = 1 }
                                               : (SymVal){ .valid = 0 };
                        } else {
                            char *hv = fmt_arena(arena, "_fhv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", hv);
                            dx_emit_sort(df, tfields[tf_idx].sort);
                            fputs(")\n", df);
                            fstate[tf_idx] = (SymVal){ .sym = hv, .sort = tfields[tf_idx].sort, .valid = 1 };
                        }
                    }
                } else if (in->has_dst_path && in->dst_path.proj_count == 0 &&
                    in->dst_path.root_local < lc) {
                    uint32_t dl = in->dst_path.root_local;
                    if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                        DxSort ds;
                        if (bv_int_sort(fn->locals[dl].type, &ds)) {
                            const char *c = coerce_sym_bv(arena, state[in->src_path.root_local], ds);
                            state[dl] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                          : (SymVal){ .valid = 0 };
                        } else {
                            state[dl].valid = 0;
                        }
                    } else {
                        state[dl].valid = 0;
                    }
                }
                break;

            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
                    in->has_src_path && in->src_path.proj_count == 0 &&
                    in->has_src2_path && in->src2_path.proj_count == 0) {
                    DxSort ds;
                    if (!bv_int_sort(fn->locals[in->dst_local].type, &ds) || !is_bv_scalar(ds)) {
                        if (ds.kind == DX_SORT_BOOL &&
                            (in->sub_op == MIR_BIN_AND || in->sub_op == MIR_BIN_OR || in->sub_op == MIR_BIN_XOR)) {
                            SymVal lv = state[in->src_path.root_local];
                            SymVal rv = state[in->src2_path.root_local];
                            const char *ls = coerce_sym_bv(arena, lv, ds);
                            const char *rs = coerce_sym_bv(arena, rv, ds);
                            if (ls && rs) {
                                const char *bop = in->sub_op == MIR_BIN_AND ? "and" :
                                                  in->sub_op == MIR_BIN_OR  ? "or"  : "distinct";
                                char *t = fmt_arena(arena, "_t%u", sym_seq++);
                                fprintf(df, "(define-fun %s () Bool (%s %s %s))\n", t, bop, ls, rs);
                                state[in->dst_local] = (SymVal){ .sym = t, .sort = ds, .valid = 1 };
                            } else {
                                state[in->dst_local].valid = 0;
                            }
                        } else {
                            state[in->dst_local].valid = 0;
                        }
                        break;
                    }
                    const char *ls = coerce_sym_bv(arena, state[in->src_path.root_local], ds);
                    const char *rs = coerce_sym_bv(arena, state[in->src2_path.root_local], ds);
                    if (!ls || !rs) { state[in->dst_local].valid = 0; break; }
                    uint32_t w = ds.width;
                    int sgn = ds.is_signed;
                    const char *op = "bvadd";
                    switch (in->sub_op) {
                    case MIR_BIN_ADD: op = "bvadd"; break;
                    case MIR_BIN_SUB: op = "bvsub"; break;
                    case MIR_BIN_MUL: op = "bvmul"; break;
                    case MIR_BIN_DIV: op = sgn ? "bvsdiv" : "bvudiv"; break;
                    case MIR_BIN_MOD: op = sgn ? "bvsrem" : "bvurem"; break;
                    case MIR_BIN_AND: op = "bvand"; break;
                    case MIR_BIN_OR:  op = "bvor";  break;
                    case MIR_BIN_XOR: op = "bvxor"; break;
                    case MIR_BIN_SHL: op = "bvshl"; break;
                    case MIR_BIN_SHR: op = sgn ? "bvashr" : "bvlshr"; break;
                    default: break;
                    }
                    char *t = fmt_arena(arena, "_t%u", sym_seq++);
                    fprintf(df, "(define-fun %s () (_ BitVec %u) (%s %s %s))\n", t, w, op, ls, rs);
                    if (check_no_abort && in->op == MIR_OP_CHECKED_BINOP) {
                        if (in->sub_op == MIR_BIN_ADD) {
                            if (sgn) {
                                const char *ml = bv_msb(arena, ls, w), *mr = bv_msb(arena, rs, w), *mt = bv_msb(arena, t, w);
                                PUSH_OB(pc_sym, fmt_arena(arena, "(not (and (= %s %s) (distinct %s %s)))", ml, mr, mt, ml),
                                        in->line, "checked signed ADD may overflow under @no_abort");
                            } else {
                                PUSH_OB(pc_sym, fmt_arena(arena, "(not (bvult %s %s))", t, ls),
                                        in->line, "checked unsigned ADD may overflow under @no_abort");
                            }
                        } else if (in->sub_op == MIR_BIN_SUB) {
                            if (sgn) {
                                const char *ml = bv_msb(arena, ls, w), *mr = bv_msb(arena, rs, w), *mt = bv_msb(arena, t, w);
                                PUSH_OB(pc_sym, fmt_arena(arena, "(not (and (distinct %s %s) (distinct %s %s)))", ml, mr, mt, ml),
                                        in->line, "checked signed SUB may overflow under @no_abort");
                            } else {
                                PUSH_OB(pc_sym, fmt_arena(arena, "(not (bvult %s %s))", ls, rs),
                                        in->line, "checked unsigned SUB may underflow under @no_abort");
                            }
                        } else if (in->sub_op == MIR_BIN_MUL) {
                            if (sgn) {
                                PUSH_OB(pc_sym,
                                        fmt_arena(arena, "(= (bvmul ((_ sign_extend %u) %s) ((_ sign_extend %u) %s)) ((_ sign_extend %u) %s))",
                                                  w, ls, w, rs, w, t),
                                        in->line, "checked signed MUL may overflow under @no_abort");
                            } else {
                                PUSH_OB(pc_sym,
                                        fmt_arena(arena, "(= ((_ extract %u %u) (bvmul ((_ zero_extend %u) %s) ((_ zero_extend %u) %s))) (_ bv0 %u))",
                                                  2 * w - 1, w, w, ls, w, rs, w),
                                        in->line, "checked unsigned MUL may overflow under @no_abort");
                            }
                        } else if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
                            PUSH_OB(pc_sym, fmt_arena(arena, "(distinct %s (_ bv0 %u))", rs, w),
                                    in->line, "division/modulo by zero possible under @no_abort");
                            if (sgn) {
                                PUSH_OB(pc_sym,
                                        fmt_arena(arena, "(not (and (= %s %s) (= %s %s)))",
                                                  ls, bv_min_signed(arena, w), rs, bv_all_ones(arena, w)),
                                        in->line, "signed division/modulo INT_MIN / -1 overflow possible under @no_abort");
                            }
                        }
                    } else if (check_no_abort && in->op == MIR_OP_WRAP_BINOP &&
                               (in->sub_op == MIR_BIN_SHL || in->sub_op == MIR_BIN_SHR)) {
                        PUSH_OB(pc_sym, fmt_arena(arena, "(bvult %s (_ bv%u %u))", rs, w, w),
                                in->line, "shift count >= bit width (poison/UB) possible under @no_abort");
                    }
                    state[in->dst_local] = (SymVal){ .sym = t, .sort = ds, .valid = 1 };
                } else if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    state[in->dst_local].valid = 0;
                }
                break;

            case MIR_OP_CMP:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
                    in->has_src_path && in->src_path.proj_count == 0 &&
                    in->has_src2_path && in->src2_path.proj_count == 0) {
                    SymVal lv = state[in->src_path.root_local];
                    SymVal rv = state[in->src2_path.root_local];
                    if (!lv.valid || !rv.valid) { state[in->dst_local].valid = 0; break; }
                    if (lv.sort.kind == DX_SORT_BOOL && rv.sort.kind == DX_SORT_BOOL) {
                        const char *cop = in->sub_op == MIR_CMP_EQ ? "=" : "distinct";
                        char *t = fmt_arena(arena, "_c%u", sym_seq++);
                        fprintf(df, "(define-fun %s () Bool (%s %s %s))\n", t, cop, lv.sym, rv.sym);
                        state[in->dst_local] = (SymVal){ .sym = t, .sort = (DxSort){ .kind = DX_SORT_BOOL }, .valid = 1 };
                        break;
                    }
                    DxSort cs = lv.sort;
                    const char *rs = coerce_sym_bv(arena, rv, cs);
                    if (!rs || cs.kind != DX_SORT_BV) { state[in->dst_local].valid = 0; break; }
                    int sgn = cs.is_signed;
                    const char *cop = "=";
                    switch (in->sub_op) {
                    case MIR_CMP_EQ: cop = "="; break;
                    case MIR_CMP_NE: cop = "distinct"; break;
                    case MIR_CMP_LT: cop = sgn ? "bvslt" : "bvult"; break;
                    case MIR_CMP_LE: cop = sgn ? "bvsle" : "bvule"; break;
                    case MIR_CMP_GT: cop = sgn ? "bvsgt" : "bvugt"; break;
                    case MIR_CMP_GE: cop = sgn ? "bvsge" : "bvuge"; break;
                    default: break;
                    }
                    char *t = fmt_arena(arena, "_c%u", sym_seq++);
                    fprintf(df, "(define-fun %s () Bool (%s %s %s))\n", t, cop, lv.sym, rs);
                    state[in->dst_local] = (SymVal){ .sym = t, .sort = (DxSort){ .kind = DX_SORT_BOOL }, .valid = 1 };
                }
                break;

            case MIR_OP_CAST:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (in->has_src_path && in->src_path.proj_count == 0 &&
                        bv_int_sort(fn->locals[in->dst_local].type, &ds)) {
                        const char *c = coerce_sym_bv(arena, state[in->src_path.root_local], ds);
                        state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                                 : (SymVal){ .valid = 0 };
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                }
                break;

            case MIR_OP_CALL: {
                const MirFunc *callee = in->callee_name ? mir_find_func(mod, in->callee_name) : NULL;
                DxSubst call_substs[16];
                DxVar c_pvars[17];
                uint32_t c_pc = (callee && callee->param_count < 16) ? callee->param_count : 0;
                int args_ok = (callee != NULL && in->arg_count == callee->param_count);
                if (args_ok) {
                    for (uint32_t ai = 0; ai < c_pc; ++ai) {
                        DxSort as;
                        if (!bv_int_sort(callee->params[ai].type, &as) ||
                            in->args[ai].path.proj_count != 0 ||
                            in->args[ai].path.root_local >= lc ||
                            !state[in->args[ai].path.root_local].valid) {
                            args_ok = 0; break;
                        }
                        c_pvars[ai] = (DxVar){ .name = callee->params[ai].name, .sort = as, .mir_type = callee->params[ai].type };
                        const char *cs = coerce_sym_bv(arena, state[in->args[ai].path.root_local], as);
                        if (!cs) { args_ok = 0; break; }
                        DxNode *an = arena_alloc(arena, sizeof(*an));
                        memset(an, 0, sizeof(*an));
                        an->kind = DX_VAR;
                        an->name = cs;
                        an->is_raw_smt = 1;
                        an->sort = as;
                        call_substs[ai] = (DxSubst){ .name = callee->params[ai].name, .expr = an };
                    }
                }
                if (callee && callee->requires_expr) {
                    if (!args_ok) {
                        PUSH_OB(pc_sym, "false", in->line,
                                fmt_arena(arena, "cannot verify callee '%s' @requires(%s) on unmodeled call arguments (fail-closed)",
                                          callee->name, callee->requires_expr));
                    } else {
                        DxNode *creq = NULL;
                        int esc = 0;
                        if (dx_parse_and_check(arena, mod, callee->requires_expr, c_pvars, c_pc,
                                               0, 0, 1, &creq, NULL, &esc, err_buf, err_cap)) {
                            char *req_s = dx_to_smt_str(arena, creq, call_substs, c_pc);
                            PUSH_OB(pc_sym, req_s, in->line,
                                    fmt_arena(arena, "callee '%s' @requires(%s) may be violated",
                                              callee->name, callee->requires_expr));
                        } else {
                            PUSH_OB(pc_sym, "false", in->line,
                                    fmt_arena(arena, "callee '%s' @requires(%s) could not be checked (fail-closed)",
                                              callee->name, callee->requires_expr));
                        }
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (bv_int_sort(fn->locals[in->dst_local].type, &ds) &&
                        (ds.kind == DX_SORT_BV || ds.kind == DX_SORT_BOOL)) {
                        const char *rsym = NULL;
                        if (args_ok && callee && callee->assurance.is_pure &&
                            callee->assurance.is_deterministic &&
                            callee->assurance.fuel == 0 && !callee->ensures_expr && c_pc > 0) {
                            /* Declare pure deterministic UF once. */
                            int seen = 0;
                            for (uint32_t ui = 0; ui < uf_count; ++ui)
                                if (!strcmp(uf_names[ui], callee->name)) { seen = 1; break; }
                            if (!seen && uf_count < 64) {
                                uf_names[uf_count++] = callee->name;
                                fprintf(df, "(declare-fun uf_%s (", callee->name);
                                for (uint32_t ai = 0; ai < c_pc; ++ai) {
                                    if (ai) fputc(' ', df);
                                    dx_emit_sort(df, c_pvars[ai].sort);
                                }
                                fputs(") ", df);
                                dx_emit_sort(df, ds);
                                fputs(")\n", df);
                            }
                            char *buf = NULL; size_t bsz = 0;
                            FILE *bf = open_memstream(&buf, &bsz);
                            if (bf) {
                                fprintf(bf, "(uf_%s", callee->name);
                                for (uint32_t ai = 0; ai < c_pc; ++ai)
                                    fprintf(bf, " %s", call_substs[ai].expr->name);
                                fputc(')', bf);
                                fclose(bf);
                                rsym = arena_strdup(arena, buf);
                                free(buf);
                            }
                        }
                        if (!rsym) {
                            char *rn = fmt_arena(arena, "_r%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", rn);
                            dx_emit_sort(df, ds);
                            fputs(")\n", df);
                            rsym = rn;
                        }
                        state[in->dst_local] = (SymVal){ .sym = rsym, .sort = ds, .valid = 1 };
                        if (args_ok && callee->ensures_expr) {
                            DxVar cqvars[17];
                            memcpy(cqvars, c_pvars, sizeof(DxVar) * c_pc);
                            cqvars[c_pc] = (DxVar){ .name = "ret", .sort = ds, .mir_type = callee->ret_type };
                            DxNode *rn = arena_alloc(arena, sizeof(*rn));
                            memset(rn, 0, sizeof(*rn));
                            rn->kind = DX_VAR;
                            rn->name = rsym;
                            rn->is_raw_smt = 1;
                            rn->sort = ds;
                            call_substs[c_pc] = (DxSubst){ .name = "ret", .expr = rn };
                            DxNode *cens = NULL;
                            int esc = 0;
                            if (dx_parse_and_check(arena, mod, callee->ensures_expr, cqvars, c_pc + 1,
                                                   0, 0, 1, &cens, NULL, &esc, err_buf, err_cap)) {
                                char *ens_s = dx_to_smt_str(arena, cens, call_substs, c_pc + 1);
                                fprintf(df, "(assert (=> %s %s))\n", pc_sym, ens_s);
                            }
                        }
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                }
                /* Soundness: havoc any `mut` or `out` argument passed to a callee so
                 * caller SMT verification never assumes the callee left it unchanged! */
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    int is_mut_arg = (in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT) ||
                                     (callee && ai < callee->param_count &&
                                      (callee->params[ai].mode == MIR_MODE_MUT || callee->params[ai].mode == MIR_MODE_OUT));
                    if (is_mut_arg && in->args[ai].path.root_local < lc) {
                        uint32_t rl = in->args[ai].path.root_local;
                        DxSort ms;
                        if (bv_int_sort(fn->locals[rl].type, &ms)) {
                            char *hv = fmt_arena(arena, "_hv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", hv);
                            dx_emit_sort(df, ms);
                            fputs(")\n", df);
                            state[rl] = (SymVal){ .sym = hv, .sort = ms, .valid = 1 };
                        } else {
                            state[rl].valid = 0;
                        }
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id == rl) {
                                char *fhv = fmt_arena(arena, "_fhv%u", sym_seq++);
                                fprintf(df, "(declare-const %s ", fhv);
                                dx_emit_sort(df, tfields[fi].sort);
                                fputs(")\n", df);
                                fstate[fi] = (SymVal){ .sym = fhv, .sort = tfields[fi].sort, .valid = 1 };
                            }
                        }
                    }
                }
                break;
            }

            case MIR_OP_MUT_PAIR:
                if (check_no_abort && in->has_src2_path) {
                    MirPath jp = mir_path_local((uint32_t)in->int_imm);
                    SymVal iv = in->src2_path.root_local < lc ? state[in->src2_path.root_local] : (SymVal){0};
                    SymVal jv = jp.root_local < lc ? state[jp.root_local] : (SymVal){0};
                    if (!iv.valid || !jv.valid) {
                        PUSH_OB(pc_sym, "false", in->line,
                                "arr.pair(i, j) indices are unmodeled; cannot prove i != j under @no_abort");
                    } else {
                        const char *js = coerce_sym_bv(arena, jv, iv.sort);
                        if (!js) {
                            PUSH_OB(pc_sym, "false", in->line,
                                    "arr.pair(i, j) index sort mismatch under @no_abort");
                        } else {
                            PUSH_OB(pc_sym, fmt_arena(arena, "(distinct %s %s)", iv.sym, js),
                                    in->line, "arr.pair(i, j) may alias (must prove i != j under @no_abort)");
                        }
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    state[in->dst_local].valid = 0;
                }
                break;

            default:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (bv_int_sort(fn->locals[in->dst_local].type, &ds) &&
                        (ds.kind == DX_SORT_BV || ds.kind == DX_SORT_BOOL)) {
                        char *un = fmt_arena(arena, "_u%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", un);
                        dx_emit_sort(df, ds);
                        fputs(")\n", df);
                        state[in->dst_local] = (SymVal){ .sym = un, .sort = ds, .valid = 1 };
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                }
                break;
            }
        }

        const MirTerm *t = &blk->term;
        if (t->kind == MIR_TERM_FAULT_RET) {
            if (fn->assurance.is_strong_fault_rollback) {
                /* Semantic @strong_fault_rollback proof: on EVERY fault/Err exit path (after
                 * LIFO errdefer execution), every `mut` parameter (scalar and tracked struct fields)
                 * MUST equal its entry value: `view(self_after) == view(self_before)`. */
                for (uint32_t pi = 0; pi < pc; ++pi) {
                    if (fn->params[pi].mode != MIR_MODE_MUT) continue;
                    uint32_t lid = fn->params[pi].local_id;
                    if (fn->params[pi].type && fn->params[pi].type->kind == MIR_TY_STRUCT) {
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != lid) continue;
                            const char *cond_s = fstate[fi].valid
                                ? fmt_arena(arena, "(= %s %s)", fstate[fi].sym, tfields[fi].entry_sym)
                                : "false";
                            PUSH_OB(pc_sym, cond_s, t->line,
                                    fmt_arena(arena,
                                              "@strong_fault_rollback violated: '%s.%s' not restored to entry state on fault exit",
                                              tfields[fi].param_name, tfields[fi].field_name));
                        }
                    } else if (lid < lc) {
                        const char *esym = fmt_arena(arena, "v_%s", fn->params[pi].name);
                        const char *cond_s = state[lid].valid
                            ? fmt_arena(arena, "(= %s %s)", state[lid].sym, esym)
                            : "false";
                        PUSH_OB(pc_sym, cond_s, t->line,
                                fmt_arena(arena,
                                          "@strong_fault_rollback violated: mut parameter '%s' not restored to entry state on fault exit",
                                          fn->params[pi].name));
                    }
                }
            }
            /* Soundness: dynamic `return Err(code)` must prove error code != 0 (prevents
             * forging Ok(0) via `i32 code = 0; return Err(code);` bypassing `out` init!). */
            if (t->has_ret_path) {
                DxSort esort;
                if (t->ret_path.proj_count == 0 && t->ret_path.root_local < lc &&
                    state[t->ret_path.root_local].valid &&
                    bv_int_sort(fn->ret_type, &esort) && esort.kind == DX_SORT_BV) {
                    const char *cs = coerce_sym_bv(arena, state[t->ret_path.root_local], esort);
                    if (cs) {
                        PUSH_OB(pc_sym, fmt_arena(arena, "(distinct %s (_ bv0 %u))", cs, esort.width),
                                t->line, "Err(code) error code may be 0 (forging Ok(0) forbidden)");
                    } else {
                        PUSH_OB(pc_sym, "false", t->line, "Err(code) error code sort unmodeled (must be non-zero)");
                    }
                } else {
                    PUSH_OB(pc_sym, "false", t->line, "Err(code) error code is unmodeled; cannot prove non-zero");
                }
            }
            /* Soundness: a non-Result/Fault function declaring @ensures(...) (without @unique_mod(OkEq))
             * MUST NOT bypass its postcondition by executing `return Err(...)`! */
            MirTypeKind rk = fn->ret_type ? fn->ret_type->kind : MIR_TY_VOID;
            int is_tagged_err = (rk == MIR_TY_RESULT || rk == MIR_TY_FAULT ||
                                 (fn->unique_mod_expr && strcmp(fn->unique_mod_expr, "OkEq") == 0));
            if (ens_node && !is_tagged_err) {
                PUSH_OB(pc_sym, "false", t->line,
                        fmt_arena(arena, "`return Err(...)` cannot bypass @ensures(%s) on non-Result/Fault function",
                                  fn->ensures_expr));
            }
        } else if (t->kind == MIR_TERM_RET && ens_node) {
            /* Build post-state substitution map for `ret`, `post(mut_param)`, and `post(mut_struct.field)`. */
            DxSubst rsubs[160];
            DxNode rnodes[160];
            uint32_t rsub_cnt = 0;

            for (uint32_t pi = 0; pi < pc && rsub_cnt < 158; ++pi) {
                if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                uint32_t lid = fn->params[pi].local_id;
                if (fn->params[pi].type && fn->params[pi].type->kind == MIR_TY_STRUCT) continue;
                const char *psym = NULL;
                if (lid < lc && state[lid].valid) {
                    psym = coerce_sym_bv(arena, state[lid], pvars[pi].sort);
                }
                if (!psym) {
                    char *pu = fmt_arena(arena, "_post_u%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", pu);
                    dx_emit_sort(df, pvars[pi].sort);
                    fputs(")\n", df);
                    psym = pu;
                }
                rnodes[rsub_cnt] = (DxNode){
                    .kind = DX_VAR, .name = psym, .is_raw_smt = 1, .sort = pvars[pi].sort
                };
                rsubs[rsub_cnt] = (DxSubst){
                    .name = fmt_arena(arena, "post_%s", fn->params[pi].name),
                    .expr = &rnodes[rsub_cnt]
                };
                rsub_cnt++;
            }
            for (uint32_t fi = 0; fi < tf_count && rsub_cnt < 158; ++fi) {
                if (!tfields[fi].is_mut_param) continue;
                const char *fsym = fstate[fi].valid ? fstate[fi].sym : NULL;
                if (!fsym) {
                    char *pu = fmt_arena(arena, "_post_fu%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", pu);
                    dx_emit_sort(df, tfields[fi].sort);
                    fputs(")\n", df);
                    fsym = pu;
                }
                rnodes[rsub_cnt] = (DxNode){
                    .kind = DX_VAR, .name = fsym, .is_raw_smt = 1, .sort = tfields[fi].sort
                };
                rsubs[rsub_cnt] = (DxSubst){
                    .name = fmt_arena(arena, "post_%s__%s", tfields[fi].param_name, tfields[fi].field_name),
                    .expr = &rnodes[rsub_cnt]
                };
                rsub_cnt++;
            }

            if (!fn->ret_type || fn->ret_type->kind == MIR_TY_VOID) {
                char *es = dx_to_smt_str(arena, ens_node, rsubs, rsub_cnt);
                PUSH_OB(pc_sym, es, t->line,
                        fmt_arena(arena, "postcondition @ensures(%s) may be violated",
                                  fn->ensures_expr));
            } else if (!t->has_ret_path || t->ret_path.proj_count != 0 ||
                       t->ret_path.root_local >= lc || !state[t->ret_path.root_local].valid) {
                /* Cannot prove postcondition on unmodeled return path -> fail-closed. */
                char *ret_u = fmt_arena(arena, "_ret_u%u", sym_seq++);
                fprintf(df, "(declare-const %s ", ret_u);
                dx_emit_sort(df, ret_sort);
                fputs(")\n", df);
                rnodes[rsub_cnt] = (DxNode){ .kind = DX_VAR, .name = ret_u, .is_raw_smt = 1, .sort = ret_sort };
                rsubs[rsub_cnt] = (DxSubst){ .name = "ret", .expr = &rnodes[rsub_cnt] };
                rsub_cnt++;
                char *es = dx_to_smt_str(arena, ens_node, rsubs, rsub_cnt);
                PUSH_OB(pc_sym, es, t->line,
                        fmt_arena(arena, "postcondition @ensures(%s) violated on unmodeled return value",
                                  fn->ensures_expr));
            } else {
                const char *rs = coerce_sym_bv(arena, state[t->ret_path.root_local], ret_sort);
                if (!rs) {
                    PUSH_OB(pc_sym, "false", t->line, "return type mismatch checking @ensures");
                } else {
                    rnodes[rsub_cnt] = (DxNode){ .kind = DX_VAR, .name = rs, .is_raw_smt = 1, .sort = ret_sort };
                    rsubs[rsub_cnt] = (DxSubst){ .name = "ret", .expr = &rnodes[rsub_cnt] };
                    rsub_cnt++;
                    char *es = dx_to_smt_str(arena, ens_node, rsubs, rsub_cnt);
                    PUSH_OB(pc_sym, es, t->line,
                            fmt_arena(arena, "postcondition @ensures(%s) may be violated",
                                      fn->ensures_expr));
                }
            }
        } else if (t->kind == MIR_TERM_BR && t->target < nb) {
            uint32_t dst_b = t->target;
            if (in_cnt[dst_b] == in_cap[dst_b]) {
                uint32_t nc = in_cap[dst_b] ? in_cap[dst_b] * 2 : 4;
                EdgeState *ne = arena_alloc(arena, sizeof(*ne) * nc);
                if (in_cnt[dst_b]) memcpy(ne, in_edges[dst_b], sizeof(*ne) * in_cnt[dst_b]);
                in_edges[dst_b] = ne;
                in_cap[dst_b] = nc;
            }
            SymVal *snap = lc ? arena_alloc(arena, sizeof(*snap) * lc) : NULL;
            if (lc) memcpy(snap, state, sizeof(*snap) * lc);
            SymVal *fsnap = tf_count ? arena_alloc(arena, sizeof(*fsnap) * tf_count) : NULL;
            if (tf_count) memcpy(fsnap, fstate, sizeof(*fsnap) * tf_count);
            in_edges[dst_b][in_cnt[dst_b]++] = (EdgeState){
                .from_bb = bi, .cond = pc_sym, .exit_state = snap, .exit_fields = fsnap
            };
        } else if (t->kind == MIR_TERM_COND_BR) {
            const char *cs = (t->cond_local < lc && state[t->cond_local].valid)
                                 ? coerce_sym_bv(arena, state[t->cond_local], (DxSort){ .kind = DX_SORT_BOOL })
                                 : NULL;
            if (!cs) {
                char *uc = fmt_arena(arena, "_uc%u", sym_seq++);
                fprintf(df, "(declare-const %s Bool)\n", uc);
                cs = uc;
            }
            char *tcond = fmt_arena(arena, "_e%u", sym_seq++);
            char *econd = fmt_arena(arena, "_e%u", sym_seq++);
            fprintf(df, "(define-fun %s () Bool (and %s %s))\n", tcond, pc_sym, cs);
            fprintf(df, "(define-fun %s () Bool (and %s (not %s)))\n", econd, pc_sym, cs);
            uint32_t targets[2] = { t->target, t->else_target };
            const char *conds[2] = { tcond, econd };
            for (int k = 0; k < 2; ++k) {
                uint32_t dst_b = targets[k];
                if (dst_b >= nb) continue;
                if (in_cnt[dst_b] == in_cap[dst_b]) {
                    uint32_t nc = in_cap[dst_b] ? in_cap[dst_b] * 2 : 4;
                    EdgeState *ne = arena_alloc(arena, sizeof(*ne) * nc);
                    if (in_cnt[dst_b]) memcpy(ne, in_edges[dst_b], sizeof(*ne) * in_cnt[dst_b]);
                    in_edges[dst_b] = ne;
                    in_cap[dst_b] = nc;
                }
                SymVal *snap = lc ? arena_alloc(arena, sizeof(*snap) * lc) : NULL;
                if (lc) memcpy(snap, state, sizeof(*snap) * lc);
                SymVal *fsnap = tf_count ? arena_alloc(arena, sizeof(*fsnap) * tf_count) : NULL;
                if (tf_count) memcpy(fsnap, fstate, sizeof(*fsnap) * tf_count);
                in_edges[dst_b][in_cnt[dst_b]++] = (EdgeState){
                    .from_bb = bi, .cond = conds[k], .exit_state = snap, .exit_fields = fsnap
                };
            }
        }
    }
    fclose(df);

    WkyContractStatus st = run_obligations_z3(arena, mod->strict_cert, decls, obs, ob_cnt,
                                              fn->name, err_buf, err_cap);
    free(decls);
    free(obs);
    #undef PUSH_OB
    return st;
}

WkyContractStatus wky_verify_module_contracts(Arena *arena,
                                              const MirModule *mod,
                                              int verify_all_contracted,
                                              char *err_buf, size_t err_cap) {
    for (const MirFunc *fn = mod->funcs; fn; fn = fn->next) {
        if (fn->is_extern) continue;
        int should_verify = fn->assurance.is_boundary ||
                            fn->assurance.is_strong_fault_rollback ||
                            (verify_all_contracted && (fn->requires_expr || fn->ensures_expr));
        if (!should_verify) continue;
        WkyContractStatus st = verify_func_body(arena, mod, fn, err_buf, err_cap);
        if (st != WKY_CONTRACT_OK) return st;
    }
    return WKY_CONTRACT_OK;
}
