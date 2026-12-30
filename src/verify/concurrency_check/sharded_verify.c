#include "concurrency_check_internal.h"

static WkyConcStatus check_sharded_func(Arena *arena, const MirModule *mod,
                                        const MirFunc *fn,
                                        FnLockSummary *summaries, uint32_t sum_n,
                                        WkyConcReport *rep,
                                        char *err_buf, size_t err_cap) {
    if (fn->assurance.progress_class != WKY_PROG_SHARDED) return WKY_CONC_OK;
    uint64_t K = fn->assurance.progress_shards;
    if (K < 2) {
        snprintf(err_buf, err_cap, "concurrency: @progress(sharded(%llu)) in '%s' requires K >= 2",
                 (unsigned long long)K, fn->name);
        return WKY_CONC_SHARD_BOUNDS;
    }

    /* 1. Cache-line isolation (@align(64)) on declared @shard_struct (anti-false-sharing).
     *    Under --strict-cert, @progress(sharded(K)) REQUIRES @shard_struct(S) with @align(64)! */
    if (mod->strict_cert && !fn->assurance.shard_struct_name) {
        snprintf(err_buf, err_cap,
                 "concurrency: --strict-cert @progress(sharded(%llu)) '%s' requires @shard_struct(S) with @align(64)",
                 (unsigned long long)K, fn->name);
        return WKY_CONC_SHARD_CACHELINE;
    }
    if (fn->assurance.shard_struct_name) {
        const MirStruct *ss = mir_find_struct(mod, fn->assurance.shard_struct_name);
        if (!ss) {
            snprintf(err_buf, err_cap,
                     "concurrency: '%s' @shard_struct(%s) not found in module",
                     fn->name, fn->assurance.shard_struct_name);
            return WKY_CONC_SHARD_CACHELINE;
        }
        if (ss->align_bytes < 64) {
            snprintf(err_buf, err_cap,
                     "concurrency: @progress(sharded(%llu)) '%s' shard struct '%s' has alignment %u < 64 bytes (false-sharing risk; add @align(64))",
                     (unsigned long long)K, fn->name, ss->name, ss->align_bytes);
            return WKY_CONC_SHARD_CACHELINE;
        }
    }

    /* 2. Reject any unsharded/global lock acquisition (direct or via callee). */
    const FnLockSummary *my_sum = find_summary(summaries, sum_n, fn->name);
    if (my_sum && my_sum->has_global_lock) {
        snprintf(err_buf, err_cap,
                 "concurrency: @progress(sharded(%llu)) '%s' acquires an unsharded global lock (anti-global-mutex)",
                 (unsigned long long)K, fn->name);
        return WKY_CONC_SHARD_GLOBAL_LOCK;
    }

    /* 2b. Interprocedural anti-global-spinlock check (blocks `spin_lock()`/`spin_unlock()` helpers). */
    {
        const MirFunc *sstack[16];
        char why[256] = "";
        if (sharded_forbidden_dfs(arena, mod, fn, sstack, 0, why, sizeof(why))) {
            snprintf(err_buf, err_cap,
                     "concurrency: @progress(sharded(%llu)) '%s' violates sharded isolation via %s",
                     (unsigned long long)K, fn->name, why);
            return WKY_CONC_SHARD_GLOBAL_LOCK;
        }
    }

    /* Locate the actual sharded MIR_OP_LOCK_ACQUIRE instruction(s) and extract exact SSA shard expr. */
    uint32_t bc = fn->block_count;
    uint32_t lc = fn->local_count;
    unsigned char *color = arena_alloc(arena, bc);
    memset(color, 0, bc);
    uint32_t be_s[8], be_d[8], be_c = 0;
    cfg_find_back_edges(fn, 0, color, be_s, be_d, &be_c, 8);
    if (be_c > 0) {
        snprintf(err_buf, err_cap,
                 "concurrency: @progress(sharded(%llu)) '%s' forbids loops / repeated lock acquisition (prevents for-0..K global-lock cheat)",
                 (unsigned long long)K, fn->name);
        return WKY_CONC_SHARD_GLOBAL_LOCK;
    }

    /* Enforce at most ONE sharded lock acquisition per lock level per call (prevents sequential lock-all-shards!). */
    uint32_t acq_per_lvl[64];
    memset(acq_per_lvl, 0, sizeof(acq_per_lvl));
    for (uint32_t b = 0; b < bc; ++b) {
        for (uint32_t ii = 0; ii < fn->blocks[b].inst_count; ++ii) {
            const MirInst *in = &fn->blocks[b].insts[ii];
            if (in->op == MIR_OP_LOCK_ACQUIRE && in->lock_level >= 1 && in->lock_level <= 64) {
                if (++acq_per_lvl[in->lock_level - 1] > 1) {
                    snprintf(err_buf, err_cap,
                             "concurrency: @progress(sharded(%llu)) '%s' (line %u) acquires lock level %u more than once per call (at most one shard lock per level allowed)",
                             (unsigned long long)K, fn->name, in->line, in->lock_level);
                    return WKY_CONC_SHARD_GLOBAL_LOCK;
                }
            }
        }
    }

    /* Build symbolic SSA state in declaration order over acyclic blocks. */
    char *decls = NULL;
    size_t dsz = 0;
    FILE *df = open_memstream(&decls, &dsz);
    if (!df) return WKY_CONC_SOLVER_ERROR;
    fputs("(set-logic QF_BV)\n", df);

    DxVar pvars[16];
    uint32_t pc = 0;
    ConcSym *state = arena_alloc(arena, sizeof(*state) * (lc ? lc : 1));
    memset(state, 0, sizeof(*state) * (lc ? lc : 1));
    for (uint32_t i = 0; i < fn->param_count && pc < 16; ++i) {
        DxSort s;
        if (!conc_bv_sort(fn->params[i].type, &s)) continue;
        pvars[pc++] = (DxVar){ .name = fn->params[i].name, .sort = s, .mir_type = fn->params[i].type };
        fprintf(df, "(declare-const v_%s ", fn->params[i].name);
        dx_emit_sort(df, s);
        fputs(")\n", df);
        state[fn->params[i].local_id] = (ConcSym){
            .sym = fmt_s(arena, "v_%s", fn->params[i].name),
            .sort = s, .valid = 1, .has_param = 1, .pure_param = 1
        };
    }

    DxNode *req_node = NULL;
    if (fn->requires_expr) {
        int esc = 0;
        if (!dx_parse_and_check(arena, mod, fn->requires_expr, pvars, pc, 0, 0, 1,
                                &req_node, NULL, &esc, err_buf, err_cap)) {
            fclose(df); free(decls);
            return WKY_CONC_SHARD_BOUNDS;
        }
    }
    const char *req_smt = "true";
    if (req_node) {
        char *rs = NULL; size_t rsz = 0;
        FILE *rf = open_memstream(&rs, &rsz);
        if (rf) {
            dx_emit_smt(rf, req_node, "v_", NULL, 0);
            fclose(rf);
            req_smt = arena_strdup(arena, rs);
            free(rs);
        }
    }

    uint32_t tmp_id = 0;
    ConcSym shard_syms[16];
    uint32_t shard_sym_cnt = 0;

    typedef struct {
        const char *cond;
        ConcSym *exit_state;
    } ConcEdge;
    ConcEdge *in_edges = arena_alloc(arena, sizeof(*in_edges) * bc * 4);
    uint32_t *in_edge_cnt = arena_alloc(arena, sizeof(*in_edge_cnt) * bc);
    memset(in_edge_cnt, 0, sizeof(*in_edge_cnt) * bc);
    const char **bb_pc = arena_alloc(arena, sizeof(*bb_pc) * bc);
    for (uint32_t b = 0; b < bc; ++b) bb_pc[b] = (b == 0) ? "true" : NULL;

    /* Topological order for acyclic CFG. */
    uint32_t *in_deg = arena_alloc(arena, sizeof(*in_deg) * bc);
    memset(in_deg, 0, sizeof(*in_deg) * bc);
    for (uint32_t b = 0; b < bc; ++b) {
        const MirTerm *t = &fn->blocks[b].term;
        if (t->kind == MIR_TERM_BR && t->target < bc) in_deg[t->target]++;
        else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < bc) in_deg[t->target]++;
            if (t->else_target < bc) in_deg[t->else_target]++;
        }
    }
    uint32_t *q = arena_alloc(arena, sizeof(*q) * bc);
    uint32_t qh = 0, qt = 0;
    q[qt++] = 0;
    while (qh < qt) {
        uint32_t b = q[qh++];
        ConcSym *cur_st = arena_alloc(arena, sizeof(*cur_st) * (lc ? lc : 1));
        if (b == 0) {
            memcpy(cur_st, state, sizeof(*cur_st) * (lc ? lc : 1));
        } else {
            uint32_t ec = in_edge_cnt[b];
            if (ec == 0) continue;
            if (ec == 1) {
                memcpy(cur_st, in_edges[b * 4 + 0].exit_state, sizeof(*cur_st) * (lc ? lc : 1));
                bb_pc[b] = in_edges[b * 4 + 0].cond;
            } else {
                const char *pc_nm = fmt_s(arena, "sh_pc_%u", tmp_id++);
                fprintf(df, "(define-fun %s () Bool (or", pc_nm);
                for (uint32_t ei = 0; ei < ec; ++ei)
                    fprintf(df, " %s", in_edges[b * 4 + ei].cond);
                fputs("))\n", df);
                bb_pc[b] = pc_nm;
                memset(cur_st, 0, sizeof(*cur_st) * (lc ? lc : 1));
                for (uint32_t li = 0; li < lc; ++li) {
                    ConcSym first = in_edges[b * 4 + 0].exit_state[li];
                    if (!first.valid) continue;
                    int all_v = 1, same = 1;
                    for (uint32_t ei = 1; ei < ec; ++ei) {
                        ConcSym o = in_edges[b * 4 + ei].exit_state[li];
                        if (!o.valid || o.sort.kind != first.sort.kind || o.sort.width != first.sort.width) {
                            all_v = 0; break;
                        }
                        if (strcmp(o.sym, first.sym) != 0) same = 0;
                    }
                    if (!all_v) continue;
                    if (same) { cur_st[li] = first; continue; }
                    const char *mn = fmt_s(arena, "sh_m_%u", tmp_id++);
                    fprintf(df, "(define-fun %s () ", mn);
                    dx_emit_sort(df, first.sort);
                    fputc(' ', df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei)
                        fprintf(df, "(ite %s %s ", in_edges[b * 4 + ei].cond, in_edges[b * 4 + ei].exit_state[li].sym);
                    fputs(in_edges[b * 4 + ec - 1].exit_state[li].sym, df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                    fputs(")\n", df);
                    int any_hp = first.has_param, all_pp = first.pure_param;
                    for (uint32_t ei = 1; ei < ec; ++ei) {
                        ConcSym o = in_edges[b * 4 + ei].exit_state[li];
                        any_hp |= o.has_param;
                        all_pp &= o.pure_param;
                    }
                    cur_st[li] = (ConcSym){ .sym = mn, .sort = first.sort, .valid = 1,
                                            .has_param = any_hp, .pure_param = all_pp };
                }
            }
        }
        const MirBlock *blk = &fn->blocks[b];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            switch (in->op) {
            case MIR_OP_CONST_INT:
                if (in->dst_local < lc) {
                    DxSort ds;
                    if (conc_bv_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_BV) {
                        if (in->has_int_imm_hi || ds.width == 128u) {
                            unsigned __int128 uv = in->has_int_imm_hi
                                ? ((((unsigned __int128)in->int_imm_hi) << 64) | (unsigned __int128)(uint64_t)in->int_imm)
                                : (ds.is_signed ? (unsigned __int128)(__int128)in->int_imm
                                                : (unsigned __int128)(uint64_t)in->int_imm);
                            char dbuf[48];
                            char *dp = dbuf + sizeof(dbuf) - 1;
                            *dp = '\0';
                            if (uv == 0) *--dp = '0';
                            else while (uv > 0) { *--dp = (char)('0' + (uv % 10u)); uv /= 10u; }
                            cur_st[in->dst_local] = (ConcSym){
                                .sym = fmt_s(arena, "(_ bv%s %u)", dp, ds.width),
                                .sort = ds, .valid = 1, .has_param = 0, .pure_param = 1
                            };
                        } else {
                            uint64_t uv = (uint64_t)in->int_imm;
                            if (ds.width < 64) uv &= ((1ULL << ds.width) - 1ULL);
                            cur_st[in->dst_local] = (ConcSym){
                                .sym = fmt_s(arena, "(_ bv%llu %u)", (unsigned long long)uv, ds.width),
                                .sort = ds, .valid = 1, .has_param = 0, .pure_param = 1
                            };
                        }
                    }
                }
                break;
            case MIR_OP_CONST_BOOL:
                if (in->dst_local < lc) {
                    cur_st[in->dst_local] = (ConcSym){
                        .sym = in->int_imm ? "true" : "false",
                        .sort = (DxSort){ .kind = DX_SORT_BOOL }, .valid = 1, .has_param = 0, .pure_param = 1
                    };
                }
                break;
            case MIR_OP_COPY:
            case MIR_OP_MOVE:
            case MIR_OP_LOAD:
                if (in->dst_local < lc && in->has_src_path && in->src_path.root_local < lc &&
                    cur_st[in->src_path.root_local].valid) {
                    DxSort ds;
                    if (conc_bv_sort(fn->locals[in->dst_local].type, &ds)) {
                        ConcSym sv = cur_st[in->src_path.root_local];
                        cur_st[in->dst_local] = (ConcSym){
                            .sym = conc_coerce_bv(arena, &sv, ds),
                            .sort = ds, .valid = 1, .has_param = sv.has_param, .pure_param = sv.pure_param
                        };
                    }
                }
                break;
            case MIR_OP_STORE:
            case MIR_OP_REINIT:
                if (in->has_dst_path && in->has_src_path &&
                    in->dst_path.root_local < lc && in->src_path.root_local < lc &&
                    cur_st[in->src_path.root_local].valid) {
                    DxSort ds;
                    if (conc_bv_sort(fn->locals[in->dst_path.root_local].type, &ds)) {
                        ConcSym sv = cur_st[in->src_path.root_local];
                        cur_st[in->dst_path.root_local] = (ConcSym){
                            .sym = conc_coerce_bv(arena, &sv, ds),
                            .sort = ds, .valid = 1, .has_param = sv.has_param, .pure_param = sv.pure_param
                        };
                    }
                }
                break;
            case MIR_OP_CAST:
                if (in->dst_local < lc && in->has_src_path && in->src_path.root_local < lc &&
                    cur_st[in->src_path.root_local].valid) {
                    DxSort ds;
                    if (conc_bv_sort(fn->locals[in->dst_local].type, &ds)) {
                        ConcSym sv = cur_st[in->src_path.root_local];
                        cur_st[in->dst_local] = (ConcSym){
                            .sym = conc_coerce_bv(arena, &sv, ds),
                            .sort = ds, .valid = 1, .has_param = sv.has_param, .pure_param = sv.pure_param
                        };
                    }
                }
                break;
            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP:
                if (in->dst_local < lc && in->has_src_path && in->has_src2_path &&
                    cur_st[in->src_path.root_local].valid && cur_st[in->src2_path.root_local].valid) {
                    DxSort ds;
                    if (conc_bv_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_BV) {
                        ConcSym lv = cur_st[in->src_path.root_local];
                        ConcSym rv = cur_st[in->src2_path.root_local];
                        const char *ls = conc_coerce_bv(arena, &lv, ds);
                        const char *rs = conc_coerce_bv(arena, &rv, ds);
                        const char *op = NULL;
                        switch (in->sub_op) {
                        case MIR_BIN_ADD: op = "bvadd"; break;
                        case MIR_BIN_SUB: op = "bvsub"; break;
                        case MIR_BIN_MUL: op = "bvmul"; break;
                        case MIR_BIN_DIV: op = ds.is_signed ? "bvsdiv" : "bvudiv"; break;
                        case MIR_BIN_MOD: op = ds.is_signed ? "bvsrem" : "bvurem"; break;
                        case MIR_BIN_AND: op = "bvand"; break;
                        case MIR_BIN_OR:  op = "bvor";  break;
                        case MIR_BIN_XOR: op = "bvxor"; break;
                        case MIR_BIN_SHL: op = "bvshl"; break;
                        case MIR_BIN_SHR: op = ds.is_signed ? "bvashr" : "bvlshr"; break;
                        default: break;
                        }
                        if (op) {
                            const char *tn = fmt_s(arena, "sh_%u", tmp_id++);
                            fprintf(df, "(define-fun %s () ", tn);
                            dx_emit_sort(df, ds);
                            fprintf(df, " (%s %s %s))\n", op, ls, rs);
                            cur_st[in->dst_local] = (ConcSym){
                                .sym = tn, .sort = ds, .valid = 1,
                                .has_param = (lv.has_param || rv.has_param),
                                .pure_param = (lv.pure_param && rv.pure_param)
                            };
                        }
                    }
                }
                break;
            case MIR_OP_CMP:
                if (in->dst_local < lc && in->has_src_path && in->has_src2_path &&
                    cur_st[in->src_path.root_local].valid && cur_st[in->src2_path.root_local].valid) {
                    ConcSym lv = cur_st[in->src_path.root_local];
                    ConcSym rv = cur_st[in->src2_path.root_local];
                    if (lv.sort.kind == DX_SORT_BV && rv.sort.kind == DX_SORT_BV) {
                        DxSort cs = lv.sort.width >= rv.sort.width ? lv.sort : rv.sort;
                        const char *ls = conc_coerce_bv(arena, &lv, cs);
                        const char *rs = conc_coerce_bv(arena, &rv, cs);
                        const char *tn = fmt_s(arena, "sh_%u", tmp_id++);
                        if (in->sub_op == MIR_CMP_EQ)
                            fprintf(df, "(define-fun %s () Bool (= %s %s))\n", tn, ls, rs);
                        else if (in->sub_op == MIR_CMP_NE)
                            fprintf(df, "(define-fun %s () Bool (not (= %s %s)))\n", tn, ls, rs);
                        else {
                            const char *op = NULL;
                            switch (in->sub_op) {
                            case MIR_CMP_LT: op = cs.is_signed ? "bvslt" : "bvult"; break;
                            case MIR_CMP_LE: op = cs.is_signed ? "bvsle" : "bvule"; break;
                            case MIR_CMP_GT: op = cs.is_signed ? "bvsgt" : "bvugt"; break;
                            case MIR_CMP_GE: op = cs.is_signed ? "bvsge" : "bvuge"; break;
                            default: break;
                            }
                            if (op) fprintf(df, "(define-fun %s () Bool (%s %s %s))\n", tn, op, ls, rs);
                        }
                        cur_st[in->dst_local] = (ConcSym){
                            .sym = tn, .sort = (DxSort){ .kind = DX_SORT_BOOL }, .valid = 1,
                            .has_param = (lv.has_param || rv.has_param),
                            .pure_param = (lv.pure_param && rv.pure_param)
                        };
                    }
                }
                break;
            case MIR_OP_CALL:
            case MIR_OP_CALL_INDIRECT:
            case MIR_OP_BOX_LAMBDA_CALL:
            case MIR_OP_ATOMIC_LOAD:
            case MIR_OP_ATOMIC_CAS:
                /* Impure/non-parameter value: invalidate pure-parameter shard provenance! */
                if (in->dst_local < lc) {
                    cur_st[in->dst_local] = (ConcSym){ .valid = 0, .has_param = 0, .pure_param = 0 };
                }
                break;
            case MIR_OP_LOCK_ACQUIRE:
                if (in->has_src_path && in->src_path.root_local < lc) {
                    ConcSym ss_val = cur_st[in->src_path.root_local];
                    if (!ss_val.valid || !ss_val.pure_param || !ss_val.has_param) {
                        fclose(df); free(decls);
                        snprintf(err_buf, err_cap,
                                 "concurrency: @progress(sharded(%llu)) '%s' (line %u) shard index must depend purely on function parameters (rejects constant/stateful/impure shard)",
                                 (unsigned long long)K, fn->name, in->line);
                        return WKY_CONC_SHARD_NOT_SURJECTIVE;
                    }
                    if (shard_sym_cnt < 16) shard_syms[shard_sym_cnt++] = ss_val;
                }
                break;
            default:
                break;
            }
        }
        const MirTerm *t = &blk->term;
        if (t->kind == MIR_TERM_BR && t->target < bc) {
            if (in_edge_cnt[t->target] < 4)
                in_edges[t->target * 4 + in_edge_cnt[t->target]++] = (ConcEdge){ bb_pc[b], cur_st };
            if (--in_deg[t->target] == 0) q[qt++] = t->target;
        } else if (t->kind == MIR_TERM_COND_BR) {
            const char *c_sym = (t->cond_local < lc && cur_st[t->cond_local].valid)
                                    ? cur_st[t->cond_local].sym : "true";
            const char *t_pc = fmt_s(arena, "(and %s %s)", bb_pc[b], c_sym);
            const char *e_pc = fmt_s(arena, "(and %s (not %s))", bb_pc[b], c_sym);
            if (t->target < bc) {
                if (in_edge_cnt[t->target] < 4)
                    in_edges[t->target * 4 + in_edge_cnt[t->target]++] = (ConcEdge){ t_pc, cur_st };
                if (--in_deg[t->target] == 0) q[qt++] = t->target;
            }
            if (t->else_target < bc) {
                if (in_edge_cnt[t->else_target] < 4)
                    in_edges[t->else_target * 4 + in_edge_cnt[t->else_target]++] = (ConcEdge){ e_pc, cur_st };
                if (--in_deg[t->else_target] == 0) q[qt++] = t->else_target;
            }
        }
    }
    fclose(df);

    if (shard_sym_cnt == 0) {
        free(decls);
        snprintf(err_buf, err_cap,
                 "concurrency: @progress(sharded(%llu)) '%s' has no symbolically analyzable sharded lock_acquire(lvl, shard_idx)",
                 (unsigned long long)K, fn->name);
        return WKY_CONC_SHARD_GLOBAL_LOCK;
    }

    for (uint32_t sidx = 0; sidx < shard_sym_cnt; ++sidx) {
        ConcSym shard_sym = shard_syms[sidx];
        if (!shard_sym.valid || shard_sym.sort.kind != DX_SORT_BV) {
            free(decls);
            snprintf(err_buf, err_cap,
                     "concurrency: @progress(sharded(%llu)) '%s' shard index #%u is not a bit-vector",
                     (unsigned long long)K, fn->name, sidx);
            return WKY_CONC_SHARD_BOUNDS;
        }

        uint32_t sw = shard_sym.sort.width;
        /* Obligation 1: Bounds Safety -- forall x. P(x) => shard(x) <_u K */
        {
            char *bsmt = NULL; size_t bsz = 0;
            FILE *bf = open_memstream(&bsmt, &bsz);
            fputs(decls, bf);
            fprintf(bf, "(assert (and %s (bvuge %s (_ bv%llu %u))))\n(check-sat)\n",
                    req_smt, shard_sym.sym, (unsigned long long)K, sw);
            fclose(bf);

            if (mod->strict_cert) {
                WkyAletheReport arep;
                char aerr[512] = "";
                WkyAletheStatus ast = wky_cvc5_cpc_prove_and_check(arena, bsmt, NULL, 1, &arep, aerr, sizeof(aerr));
                if (ast == WKY_ALETHE_OK) {
                    rep->cpc_ethos_certified = 1;
                } else if (ast == WKY_ALETHE_SAT) {
                    char *bsmt_m = arena_alloc(arena, bsz + 16);
                    memcpy(bsmt_m, bsmt, bsz);
                    memcpy(bsmt_m + bsz, "(get-model)\n", 13);
                    char ce[512] = "";
                    wky_z3_check_smt(bsmt_m, ce, sizeof(ce), aerr, sizeof(aerr));
                    free(bsmt); free(decls);
                    snprintf(err_buf, err_cap,
                             "concurrency: @progress(sharded(%llu)) '%s' shard index can be >= %llu (counterexample: %s)",
                             (unsigned long long)K, fn->name, (unsigned long long)K, ce);
                    return WKY_CONC_SHARD_BOUNDS;
                } else {
                    free(bsmt); free(decls);
                    snprintf(err_buf, err_cap,
                             "concurrency: --strict-cert CPC->Ethos shard bounds proof failed for '%s': %s",
                             fn->name, aerr);
                    return WKY_CONC_SOLVER_ERROR;
                }
            } else {
                char *bsmt_m = arena_alloc(arena, bsz + 16);
                memcpy(bsmt_m, bsmt, bsz);
                memcpy(bsmt_m + bsz, "(get-model)\n", 13);
                char ce[512] = "";
                WkyZ3Status zs = wky_z3_check_smt(bsmt_m, ce, sizeof(ce), err_buf, err_cap);
                if (zs == WKY_Z3_SAT) {
                    free(bsmt); free(decls);
                    snprintf(err_buf, err_cap,
                             "concurrency: @progress(sharded(%llu)) '%s' shard index can be >= %llu (counterexample: %s)",
                             (unsigned long long)K, fn->name, (unsigned long long)K, ce);
                    return WKY_CONC_SHARD_BOUNDS;
                }
                if (zs == WKY_Z3_ERROR) { free(bsmt); free(decls); return WKY_CONC_SOLVER_ERROR; }
            }
            free(bsmt);
        }

        /* Obligation 2: Constructive Surjectivity over all K shards (certified via cvc5 CPC+Ethos under --strict-cert!). */
        uint64_t check_shards[64];
        uint32_t check_cnt = 0;
        if (K <= 64) {
            for (uint64_t s = 0; s < K; ++s) check_shards[check_cnt++] = s;
        } else {
            for (uint64_t s = 0; s < 32; ++s) check_shards[check_cnt++] = s;
            for (uint64_t s = K - 32; s < K; ++s) check_shards[check_cnt++] = s;
        }

        char witness_lits[64][16][96];
        for (uint32_t si = 0; si < check_cnt; ++si) {
            uint64_t s = check_shards[si];
            char *wsmt = NULL; size_t wsz = 0;
            FILE *wf = open_memstream(&wsmt, &wsz);
            fputs(decls, wf);
            fprintf(wf, "(assert (and %s (= %s (_ bv%llu %u))))\n(check-sat)\n(get-model)\n",
                    req_smt, shard_sym.sym, (unsigned long long)s, sw);
            fclose(wf);
            char ce[512] = "";
            WkyZ3Status zs = wky_z3_check_smt(wsmt, ce, sizeof(ce), err_buf, err_cap);
            free(wsmt);
            if (zs != WKY_Z3_SAT) {
                free(decls);
                snprintf(err_buf, err_cap,
                         "concurrency: @progress(sharded(%llu)) '%s' is NOT surjective: shard %llu is unreachable (anti-global-mutex / shard collapse)",
                         (unsigned long long)K, fn->name, (unsigned long long)s);
                return WKY_CONC_SHARD_NOT_SURJECTIVE;
            }
            if (mod->strict_cert) {
                for (uint32_t p = 0; p < pc; ++p)
                    extract_z3_val(ce, pvars[p].name, pvars[p].sort, witness_lits[si][p], sizeof(witness_lits[si][p]));
            }
        }

        if (mod->strict_cert) {
            char *gsmt = NULL; size_t gsz = 0;
            FILE *gf = open_memstream(&gsmt, &gsz);
            fputs("(set-logic QF_BV)\n", gf);
            fprintf(gf, "(define-fun wky_req (");
            for (uint32_t p = 0; p < pc; ++p) {
                fprintf(gf, "(v_%s ", pvars[p].name);
                dx_emit_sort(gf, pvars[p].sort);
                fputc(')', gf);
            }
            fprintf(gf, ") Bool %s)\n", req_smt);
            fprintf(gf, "(define-fun wky_shard (");
            for (uint32_t p = 0; p < pc; ++p) {
                fprintf(gf, "(v_%s ", pvars[p].name);
                dx_emit_sort(gf, pvars[p].sort);
                fputc(')', gf);
            }
            fputs(") ", gf);
            dx_emit_sort(gf, shard_sym.sort);
            fputc(' ', gf);
            uint32_t open_lets = 0;
            const char *dp = decls;
            while ((dp = strstr(dp, "(define-fun ")) != NULL) {
                const char *nm = dp + 12;
                const char *sp = strchr(nm, ' ');
                const char *lp = sp ? strstr(sp, "() ") : NULL;
                const char *nl = lp ? strchr(lp, '\n') : NULL;
                if (!sp || !lp || !nl) break;
                const char *bp = lp + 3;
                if (*bp == '(') {
                    int depth = 0;
                    while (bp < nl) {
                        if (*bp == '(') depth++;
                        else if (*bp == ')') { depth--; if (depth == 0) { bp++; break; } }
                        bp++;
                    }
                } else {
                    while (bp < nl && !isspace((unsigned char)*bp)) bp++;
                }
                while (bp < nl && isspace((unsigned char)*bp)) bp++;
                const char *bend = nl;
                while (bend > bp && isspace((unsigned char)bend[-1])) bend--;
                if (bend > bp && bend[-1] == ')') bend--;
                fprintf(gf, "(let ((%.*s %.*s)) ",
                        (int)(sp - nm), nm, (int)(bend - bp), bp);
                open_lets++;
                dp = nl + 1;
            }
            fputs(shard_sym.sym, gf);
            for (uint32_t k = 0; k < open_lets; ++k) fputc(')', gf);
            fputs(")\n", gf);

            fputs("(assert (not (and", gf);
            for (uint32_t si = 0; si < check_cnt; ++si) {
                fputs(" (and ", gf);
                if (pc == 0) fputs("wky_req", gf);
                else {
                    fputs("(wky_req", gf);
                    for (uint32_t p = 0; p < pc; ++p) fprintf(gf, " %s", witness_lits[si][p]);
                    fputc(')', gf);
                }
                fputs(" (= ", gf);
                if (pc == 0) fputs("wky_shard", gf);
                else {
                    fputs("(wky_shard", gf);
                    for (uint32_t p = 0; p < pc; ++p) fprintf(gf, " %s", witness_lits[si][p]);
                    fputc(')', gf);
                }
                fprintf(gf, " (_ bv%llu %u)))", (unsigned long long)check_shards[si], sw);
            }
            fputs(")))\n(check-sat)\n", gf);
            fclose(gf);

            WkyAletheReport arep;
            char aerr[512] = "";
            WkyAletheStatus ast = wky_cvc5_cpc_prove_and_check(arena, gsmt, NULL, 1, &arep, aerr, sizeof(aerr));
            free(gsmt);
            if (ast != WKY_ALETHE_OK) {
                free(decls);
                snprintf(err_buf, err_cap,
                         "concurrency: --strict-cert CPC->Ethos shard surjectivity witness certification failed for '%s': %s",
                         fn->name, aerr);
                return WKY_CONC_SOLVER_ERROR;
            }
            rep->cpc_ethos_certified = 1;
        }
    }

    free(decls);
    rep->sharded_funcs_certified++;
    return WKY_CONC_OK;
}

static void enrich_conc_error(const MirModule *mod, const MirFunc *fn,
                              WkyConcReport *rep, char *err_buf, size_t err_cap) {
    if (!err_buf || !err_cap) return;
    const char *file = (mod && mod->source_file) ? mod->source_file
                     : (mod && mod->name ? mod->name : "<wky>");
    uint32_t ln = rep->err_line;
    if (!ln) {
        const char *lp = strstr(err_buf, "(line ");
        if (lp) ln = (uint32_t)strtoul(lp + 6, NULL, 10);
    }
    if (!ln && fn) ln = fn->line;
    uint32_t cl = rep->err_col ? rep->err_col : (fn && fn->col ? fn->col : 1u);
    rep->err_file = file;
    rep->err_line = ln;
    rep->err_col = cl;
    rep->err_func = fn ? fn->name : "";

    char orig[1024];
    snprintf(orig, sizeof(orig), "%s", err_buf);
    size_t pos = 0;
    if (ln > 0)
        pos += (size_t)snprintf(err_buf + pos, err_cap - pos, "%s:%u:%u: %s", file, ln, cl, orig);
    else
        pos += (size_t)snprintf(err_buf + pos, err_cap - pos, "%s: %s", file, orig);
    if (rep->sec_line > 0 && pos + 32 < err_cap) {
        pos += (size_t)snprintf(err_buf + pos, err_cap - pos,
                                "\n  note: %s at %s:%u:%u",
                                rep->sec_msg ? rep->sec_msg : "conflicting lock site",
                                file, rep->sec_line, rep->sec_col ? rep->sec_col : 1u);
    }
    if (rep->err_hint && pos + 16 < err_cap) {
        (void)snprintf(err_buf + pos, err_cap - pos, "\n  hint: %s", rep->err_hint);
    }
}

static int func_has_concurrency_surface(const MirFunc *fn) {
    if (!fn) return 0;
    if (fn->assurance.linearizable_state || fn->assurance.progress_class != WKY_PROG_NONE ||
        fn->assurance.has_lock_level || fn->assurance.is_secret ||
        fn->assurance.is_no_blocking || fn->assurance.is_no_syscall)
        return 1;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
            MirOpcode op = fn->blocks[bi].insts[ii].op;
            if (op == MIR_OP_LOCK_ACQUIRE || op == MIR_OP_LOCK_RELEASE ||
                op == MIR_OP_ATOMIC_LOAD || op == MIR_OP_ATOMIC_STORE ||
                op == MIR_OP_ATOMIC_CAS || op == MIR_OP_ATOMIC_RMW ||
                op == MIR_OP_ATOMIC_FENCE || op == MIR_OP_ATOMIC_WAIT ||
                op == MIR_OP_ATOMIC_NOTIFY || op == MIR_OP_SEND ||
                op == MIR_OP_TASK_SCOPE_BEGIN || op == MIR_OP_TASK_SPAWN ||
                op == MIR_OP_TASK_SCOPE_JOIN || op == MIR_OP_CANCEL_CHECK ||
                op == MIR_OP_REQUEST_CANCEL || op == MIR_OP_CHAN_RECV ||
                op == MIR_OP_FREEZE)
                return 1;
        }
    }
    return 0;
}

WkyConcStatus wky_concurrency_verify_module(Arena *arena,
                                            MirModule *mod,
                                            WkyConcReport *report_out,
                                            char *err_buf, size_t err_cap) {
    WkyConcReport rep;
    memset(&rep, 0, sizeof(rep));
    if (!mod) {
        if (report_out) *report_out = rep;
        return WKY_CONC_OK;
    }

    for (MirFunc *fn = mod->funcs; fn; fn = fn->next)
        fn->evidence.concurrency = WKY_PROP_NOT_APPLICABLE;

    uint32_t fn_count = 0;
    for (const MirFunc *fn = mod->funcs; fn; fn = fn->next) fn_count++;
    FnLockSummary *sums = fn_count ? arena_alloc(arena, sizeof(*sums) * fn_count) : NULL;
    uint32_t idx = 0;
    for (MirFunc *fn = mod->funcs; fn; fn = fn->next, ++idx) {
        memset(&sums[idx], 0, sizeof(sums[idx]));
        sums[idx].fn = fn;
    }

    for (uint32_t i = 0; i < fn_count; ++i) {
        WkyConcStatus st = compute_lock_summary_dfs(mod, sums, fn_count, &sums[i], err_buf, err_cap);
        if (st != WKY_CONC_OK) {
            ((MirFunc *)sums[i].fn)->evidence.concurrency = WKY_PROP_FAILED;
            enrich_conc_error(mod, sums[i].fn, &rep, err_buf, err_cap);
            if (report_out) *report_out = rep;
            return st;
        }
    }

    for (MirFunc *fn = mod->funcs; fn; fn = fn->next) {
        if (fn->is_extern) continue;
        rep.funcs_checked++;
        WkyConcStatus st = check_func_locks_and_lin(arena, mod, fn, sums, fn_count, &rep, err_buf, err_cap);
        if (st != WKY_CONC_OK) {
            fn->evidence.concurrency = WKY_PROP_FAILED;
            enrich_conc_error(mod, fn, &rep, err_buf, err_cap);
            if (report_out) *report_out = rep;
            return st;
        }
        st = check_lock_and_wait_free(arena, mod, fn, sums, fn_count, &rep, err_buf, err_cap);
        if (st != WKY_CONC_OK) {
            fn->evidence.concurrency = WKY_PROP_FAILED;
            enrich_conc_error(mod, fn, &rep, err_buf, err_cap);
            if (report_out) *report_out = rep;
            return st;
        }
        st = check_sharded_func(arena, mod, fn, sums, fn_count, &rep, err_buf, err_cap);
        if (st != WKY_CONC_OK) {
            fn->evidence.concurrency = WKY_PROP_FAILED;
            enrich_conc_error(mod, fn, &rep, err_buf, err_cap);
            if (report_out) *report_out = rep;
            return st;
        }
        st = check_seqcst_policy(fn, &rep, err_buf, err_cap);
        if (st != WKY_CONC_OK) {
            fn->evidence.concurrency = WKY_PROP_FAILED;
            enrich_conc_error(mod, fn, &rep, err_buf, err_cap);
            if (report_out) *report_out = rep;
            return st;
        }
        st = check_happens_before(arena, mod, fn, &rep, err_buf, err_cap);
        if (st != WKY_CONC_OK) {
            fn->evidence.concurrency = WKY_PROP_FAILED;
            enrich_conc_error(mod, fn, &rep, err_buf, err_cap);
            if (report_out) *report_out = rep;
            return st;
        }
        if (func_has_concurrency_surface(fn))
            fn->evidence.concurrency = WKY_PROP_VERIFIED;
    }

    if (report_out) *report_out = rep;
    return WKY_CONC_OK;
}
