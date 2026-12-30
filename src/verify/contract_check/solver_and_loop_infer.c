#include "contract_check_internal.h"

static int smt_has_bv_int_op(const char *s) {
    return s && (strstr(s, "(bv2nat ") || strstr(s, "(ubv_to_int ") ||
                 strstr(s, "(sbv_to_int ") || strstr(s, "(_ int2bv "));
}

static int ob_needs_all_logic(const char *decls_and_defs, const Obligation *obs, uint32_t ob_count) {
    if (strstr(decls_and_defs, " Int") || smt_has_bv_int_op(decls_and_defs)) return 1;
    for (uint32_t i = 0; i < ob_count; ++i) {
        if ((obs[i].cond && (strstr(obs[i].cond, "(+ ") || strstr(obs[i].cond, "(- ") ||
                             strstr(obs[i].cond, "(* ") || smt_has_bv_int_op(obs[i].cond))) ||
            (obs[i].pc && (strstr(obs[i].pc, "(+ ") || strstr(obs[i].pc, "(- ") ||
                           strstr(obs[i].pc, "(* ") || smt_has_bv_int_op(obs[i].pc))))
            return 1;
    }
    return 0;
}

static void emit_decls_with_logic(FILE *f, const char *decls_and_defs, size_t full_len,
                                  size_t decl_len, int tighten_bv, int force_all) {
    if (force_all && !strncmp(decls_and_defs, "(set-logic QF_", 14)) {
        const char *nl = strchr(decls_and_defs, '\n');
        if (nl) {
            size_t skip = (size_t)(nl - decls_and_defs) + 1u;
            size_t use_len = (decl_len > 0 && decl_len <= full_len) ? decl_len : full_len;
            fputs("(set-logic ALL)\n", f);
            if (use_len > skip) fwrite(decls_and_defs + skip, 1, use_len - skip, f);
            return;
        }
    }
    emit_ob_decls_slice(f, decls_and_defs, full_len, decl_len, tighten_bv);
}

WkyContractStatus run_obligations_z3(Arena *arena,
                                            const MirModule *mod,
                                            const char *decls_and_defs,
                                            const Obligation *obs, uint32_t ob_count,
                                            const char *func_name,
                                            uint32_t *obs_checked_out,
                                            char proof_digest_out[65],
                                            WkyContractDiag *diag_out,
                                            char *err_buf, size_t err_cap) {
    if (obs_checked_out) *obs_checked_out += ob_count;
    if (ob_count == 0) {
        still_sha256_hex((const unsigned char *)"trivial_ok", 10, proof_digest_out);
        return WKY_CONTRACT_OK;
    }
    size_t full_decls_len = strlen(decls_and_defs);
    int force_all_logic = ob_needs_all_logic(decls_and_defs, obs, ob_count);
    char *smt = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&smt, &sz);
    if (!f) {
        snprintf(err_buf, err_cap, "open_memstream failed");
        return WKY_CONTRACT_SOLVER_ERROR;
    }
    emit_decls_with_logic(f, decls_and_defs, full_decls_len, full_decls_len, 0, force_all_logic);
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

    still_sha256_hex((const unsigned char *)smt, sz, proof_digest_out);

    const char *dump_vc = getenv("WKY_DUMP_VC_SMT");
    if (dump_vc && *dump_vc) {
        FILE *df = fopen(dump_vc, "w");
        if (df) { fputs(smt, df); fclose(df); }
    }

    int has_interleaved_assert = 0;
    for (uint32_t i = 0; i < ob_count; ++i) {
        if (obs[i].decl_len > 0 && obs[i].decl_len < full_decls_len &&
            strstr(decls_and_defs + obs[i].decl_len, "(assert ") != NULL) {
            has_interleaved_assert = 1;
            break;
        }
    }

    if (mod->strict_cert) {
        /* Prove each obligation individually with cvc5 1.5.0 CPC -> Ethos 0.3.0
         * (parallelized via bounded worker pool; earliest failing index wins
         * deterministically). Slice decls_and_defs to obs[i].decl_len so post-call
         * @ensures never leak backwards to prove earlier @requires/safety obligations. */
        WkyCpcBatchItem *batch = ob_count ? calloc(ob_count, sizeof(*batch)) : NULL;
        char **osmts = ob_count ? calloc(ob_count, sizeof(*osmts)) : NULL;
        for (uint32_t i = 0; i < ob_count; ++i) {
            size_t osz = 0;
            FILE *of = open_memstream(&osmts[i], &osz);
            if (!of) {
                for (uint32_t j = 0; j < i; ++j) free(osmts[j]);
                free(osmts); free(batch); free(smt);
                snprintf(err_buf, err_cap, "open_memstream failed");
                return WKY_CONTRACT_SOLVER_ERROR;
            }
            emit_decls_with_logic(of, decls_and_defs, full_decls_len, obs[i].decl_len, 1, force_all_logic);
            fprintf(of, "(assert (and %s (not %s)))\n(check-sat)\n", obs[i].pc, obs[i].cond);
            fclose(of);
            batch[i].smt_source = osmts[i];
        }
        wky_cvc5_cpc_prove_batch(batch, ob_count, NULL, 1);
        for (uint32_t i = 0; i < ob_count; ++i) {
            WkyAletheStatus ast = batch[i].status;
            if (ast == WKY_ALETHE_OK) continue;
            if (ast == WKY_ALETHE_SAT) {
                char ce[512] = "";
                char *msmt = NULL; size_t msz = 0;
                FILE *mf = open_memstream(&msmt, &msz);
                if (mf) {
                    emit_decls_with_logic(mf, decls_and_defs, full_decls_len, obs[i].decl_len, 0, force_all_logic);
                    if (obs[i].model_decls) fputs(obs[i].model_decls, mf);
                    fprintf(mf, "(assert (and %s (not %s)))\n(check-sat)\n(get-model)\n",
                            obs[i].pc, obs[i].cond);
                    fclose(mf);
                    char zerr[256] = "";
                    (void)wky_z3_check_smt(msmt, ce, sizeof(ce), zerr, sizeof(zerr));
                    free(msmt);
                }
                for (uint32_t j = 0; j < ob_count; ++j) free(osmts[j]);
                free(osmts); free(batch); free(smt);
                format_contract_error(err_buf, err_cap, mod, func_name,
                                      obs[i].line, obs[i].col, obs[i].desc, ce, obs[i].hint);
                record_contract_diag(arena, diag_out, mod, func_name,
                                     obs[i].line, obs[i].col,
                                     obs[i].kind, obs[i].expr ? obs[i].expr : obs[i].desc,
                                     ce, obs[i].hint);
                return WKY_CONTRACT_VIOLATED;
            }
            char aerr_copy[512];
            snprintf(aerr_copy, sizeof(aerr_copy), "%s", batch[i].err);
            for (uint32_t j = 0; j < ob_count; ++j) free(osmts[j]);
            free(osmts); free(batch); free(smt);
            snprintf(err_buf, err_cap, "%s: --strict-cert certified cvc5 CPC->Ethos check failed: %s",
                     func_name, aerr_copy);
            record_contract_diag(arena, diag_out, mod, func_name, 0, 0, "solver", aerr_copy, NULL,
                                 "ensure cvc5 1.5.0, ethos 0.3.0, and pinned Cpc.eo are intact");
            return WKY_CONTRACT_SOLVER_ERROR;
        }
        for (uint32_t j = 0; j < ob_count; ++j) free(osmts[j]);
        free(osmts); free(batch); free(smt);
        return WKY_CONTRACT_OK;
    } else if (!has_interleaved_assert) {
        WkyZ3Status zs = wky_z3_check_smt(smt, NULL, 0, err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_UNSAT) return WKY_CONTRACT_OK;
        if (zs == WKY_Z3_ERROR) return WKY_CONTRACT_SOLVER_ERROR;
    } else {
        /* When post-call `(assert ...)` statements exist between obligations, check each
         * obligation against its exact prefix so callee @ensures never proves its own @requires. */
        free(smt);
        for (uint32_t i = 0; i < ob_count; ++i) {
            smt = NULL; sz = 0;
            f = open_memstream(&smt, &sz);
            if (!f) {
                snprintf(err_buf, err_cap, "open_memstream failed");
                return WKY_CONTRACT_SOLVER_ERROR;
            }
            emit_decls_with_logic(f, decls_and_defs, full_decls_len, obs[i].decl_len, 0, force_all_logic);
            if (obs[i].model_decls) fputs(obs[i].model_decls, f);
            fprintf(f, "(assert (and %s (not %s)))\n(check-sat)\n(get-model)\n",
                    obs[i].pc, obs[i].cond);
            fclose(f);
            char ce[512] = "";
            WkyZ3Status zs = wky_z3_check_smt(smt, ce, sizeof(ce), err_buf, err_cap);
            free(smt);
            if (zs == WKY_Z3_ERROR) return WKY_CONTRACT_SOLVER_ERROR;
            if (zs == WKY_Z3_SAT) {
                format_contract_error(err_buf, err_cap, mod, func_name,
                                      obs[i].line, obs[i].col, obs[i].desc, ce, obs[i].hint);
                record_contract_diag(arena, diag_out, mod, func_name,
                                     obs[i].line, obs[i].col,
                                     obs[i].kind, obs[i].expr ? obs[i].expr : obs[i].desc,
                                     ce, obs[i].hint);
                return WKY_CONTRACT_VIOLATED;
            }
        }
        return WKY_CONTRACT_OK;
    }

    /* At least one obligation failed: pinpoint exact failing obligation + counterexample. */
    for (uint32_t i = 0; i < ob_count; ++i) {
        smt = NULL; sz = 0;
        f = open_memstream(&smt, &sz);
        if (!f) {
            snprintf(err_buf, err_cap, "open_memstream failed");
            return WKY_CONTRACT_SOLVER_ERROR;
        }
        emit_decls_with_logic(f, decls_and_defs, full_decls_len, obs[i].decl_len, 0, force_all_logic);
        if (obs[i].model_decls) fputs(obs[i].model_decls, f);
        fprintf(f, "(assert (and %s (not %s)))\n(check-sat)\n(get-model)\n",
                obs[i].pc, obs[i].cond);
        fclose(f);
        char ce[512] = "";
        WkyZ3Status zs = wky_z3_check_smt(smt, ce, sizeof(ce), err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_ERROR) return WKY_CONTRACT_SOLVER_ERROR;
        if (zs == WKY_Z3_SAT) {
            format_contract_error(err_buf, err_cap, mod, func_name,
                                  obs[i].line, obs[i].col, obs[i].desc, ce, obs[i].hint);
            record_contract_diag(arena, diag_out, mod, func_name,
                                 obs[i].line, obs[i].col,
                                 obs[i].kind, obs[i].expr ? obs[i].expr : obs[i].desc,
                                 ce, obs[i].hint);
            return WKY_CONTRACT_VIOLATED;
        }
    }
    snprintf(err_buf, err_cap, "%s: combined contract query was sat but no single obligation matched", func_name);
    return WKY_CONTRACT_SOLVER_ERROR;
}

int cc_static_call_depth(const MirModule *mod, const MirFunc *fn,
                                const MirFunc **stack, uint32_t depth,
                                unsigned long long *max_out) {
    for (uint32_t i = 0; i < depth; ++i)
        if (stack[i] == fn) return 0;
    stack[depth] = fn;
    unsigned long long cur = 1;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
            const MirInst *in = &fn->blocks[bi].insts[ii];
            if (in->op == MIR_OP_CALL_INDIRECT || in->op == MIR_OP_BOX_LAMBDA_CALL) return -1;
            if (in->op != MIR_OP_CALL || !in->callee_name) continue;
            const MirFunc *c = mir_find_func(mod, in->callee_name);
            if (!c) continue;
            unsigned long long sub = 0;
            int rc = cc_static_call_depth(mod, c, stack, depth + 1, &sub);
            if (rc <= 0) return rc;
            unsigned long long cand = 0;
            if (__builtin_add_overflow(sub, 1ULL, &cand)) return -1;
            if (cand > cur) cur = cand;
        }
    }
    *max_out = cur;
    return 1;
}

void emit_refinement_cond(Arena *arena, const MirModule *mod,
                                 const char *ref_name, SymVal sv,
                                 FILE *df, Obligation **obs_p, uint32_t *ob_cnt_p, uint32_t *ob_cap_p,
                                 const char *pc_sym, int assume,
                                 uint32_t line, uint32_t col, const char *ctx_label,
                                 char *err_buf, size_t err_cap) {
    if (!ref_name || !mod) return;
    const MirRefinement *rf = mir_find_refinement(mod, ref_name);
    if (!rf || !rf->pred_expr) return;
    DxSort rs;
    if (!contract_val_sort(rf->base_type, &rs)) return;
    const char *sym = sv.valid ? coerce_sym_bv(arena, sv, rs) : NULL;
    if (!sym) {
        if (!assume) {
            if (*ob_cnt_p == *ob_cap_p) {
                uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                if (no) { *obs_p = no; *ob_cap_p = nc; }
            }
            if (*ob_cnt_p < *ob_cap_p) {
                (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                    .pc = pc_sym, .cond = "false", .line = line, .col = col,
                    .kind = "refinement", .expr = rf->pred_expr,
                    .desc = fmt_arena(arena, "cannot verify refinement '%s' (%s) on unmodeled value (%s)",
                                      rf->name, rf->pred_expr, ctx_label),
                    .hint = "pass a modeled scalar value proven to satisfy the refinement predicate"
                };
            }
        }
        return;
    }
    DxVar it_v = { .name = "it", .sort = rs, .mir_type = rf->base_type };
    DxNode *pn = NULL;
    int esc = 0;
    if (!dx_parse_and_check(arena, mod, rf->pred_expr, &it_v, 1, 0, 0, 1, &pn, NULL, &esc, err_buf, err_cap))
        return;
    SubstVec ssv = {0};
    substvec_push(&ssv, "it", sym, rs);
    char *ps = dx_to_smt_str(arena, pn, ssv.subs, ssv.count);
    substvec_free(&ssv);
    if (assume) {
        fprintf(df, "(assert (=> %s %s))\n", pc_sym, ps);
    } else {
        if (*ob_cnt_p == *ob_cap_p) {
            uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
            Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
            if (no) { *obs_p = no; *ob_cap_p = nc; }
        }
        if (*ob_cnt_p < *ob_cap_p) {
            (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                .pc = pc_sym, .cond = ps, .line = line, .col = col,
                .kind = "refinement", .expr = rf->pred_expr,
                .desc = fmt_arena(arena, "refinement '%s' (%s) may be violated (%s)",
                                  rf->name, rf->pred_expr, ctx_label),
                .hint = fmt_arena(arena, "prove `%s` before initializing, assigning, passing, or returning `%s`",
                                  rf->pred_expr, rf->name)
            };
        }
    }
}

static const char *fmt_u128_dec_a(Arena *arena, unsigned __int128 v) {
    char tmp[48];
    if (v == 0) return "0";
    int n = 0;
    while (v > 0 && n < 47) {
        tmp[n++] = (char)('0' + (unsigned)(v % 10u));
        v /= 10u;
    }
    char *buf = arena_alloc(arena, (size_t)n + 1u);
    for (int i = 0; i < n; ++i) buf[i] = tmp[n - 1 - i];
    buf[n] = '\0';
    return buf;
}

static const char *fmt_i128_dec_a(Arena *arena, __int128 v) {
    if (v >= 0) return fmt_u128_dec_a(arena, (unsigned __int128)v);
    unsigned __int128 mag = 0u - (unsigned __int128)v;
    return fmt_arena(arena, "-%s", fmt_u128_dec_a(arena, mag));
}

static const char *bv_ext_w(Arena *arena, const char *sym, DxSort s, uint32_t ext_w) {
    uint32_t w = (s.kind == DX_SORT_BV && s.width) ? s.width : 64u;
    if (w >= ext_w) return sym;
    return fmt_arena(arena, "((_ %s %u) %s)",
                     s.is_signed ? "sign_extend" : "zero_extend",
                     ext_w - w, sym);
}

static const char *bv_w_scale(Arena *arena, const char *count_s, __int128 coeff, uint32_t ext_w) {
    if (coeff == 0) return fmt_arena(arena, "(_ bv0 %u)", ext_w);
    if (coeff == 1) return count_s;
    if (coeff == -1) return fmt_arena(arena, "(bvneg %s)", count_s);
    unsigned __int128 mag = (coeff < 0) ? (0u - (unsigned __int128)coeff) : (unsigned __int128)coeff;
    const char *prod = fmt_arena(arena, "(bvmul %s (_ bv%s %u))",
                                 count_s, fmt_u128_dec_a(arena, mag), ext_w);
    return (coeff < 0) ? fmt_arena(arena, "(bvneg %s)", prod) : prod;
}

static unsigned __int128 sort_max_u128(DxSort s) {
    uint32_t w = s.width ? s.width : 64u;
    if (s.is_signed) {
        if (w >= 128u) return (((unsigned __int128)1) << 127) - 1u;
        return (unsigned __int128)((1ULL << (w - 1u)) - 1ULL);
    }
    if (w >= 128u) return ~(unsigned __int128)0;
    if (w >= 64u) return (unsigned __int128)~0ULL;
    return (unsigned __int128)((1ULL << w) - 1ULL);
}

static const char *sort_min_lit_w(Arena *arena, DxSort s, uint32_t ext_w) {
    if (!s.is_signed) return fmt_arena(arena, "(_ bv0 %u)", ext_w);
    uint32_t w = s.width ? s.width : 64u;
    unsigned __int128 mag = (w >= 128u) ? (((unsigned __int128)1) << 127)
                          : ((w >= 64u) ? (unsigned __int128)(1ULL << 63)
                                        : (unsigned __int128)(1ULL << (w - 1u)));
    return fmt_arena(arena, "(bvneg (_ bv%s %u))", fmt_u128_dec_a(arena, mag), ext_w);
}


uint32_t infer_canon_loop_accs(Arena *arena, const MirFunc *fn, const NaturalLoop *lp,
                                      const SymVal *entry_state,
                                      InferredCanonAcc *out_accs, uint32_t max_accs) {
    uint32_t nb = fn->block_count, lc = fn->local_count;
    if (lp->body_bb >= nb || lp->step_bb >= nb || lp->hdr_bb >= nb) return 0;
    if (lp->step_const == 0 || lp->step_const == INT64_MIN) return 0;

    /* Collect blocks inside loop body reachable from body_bb without entering hdr_bb/step_bb/exit_bb. */
    unsigned char *in_body = arena_alloc(arena, nb);
    memset(in_body, 0, nb);
    uint32_t *queue = arena_alloc(arena, sizeof(*queue) * nb);
    uint32_t qh = 0, qt = 0;
    int has_early_exit = 0;
    if (lp->body_bb != lp->step_bb && lp->body_bb != lp->hdr_bb && lp->body_bb != lp->exit_bb) {
        in_body[lp->body_bb] = 1;
        queue[qt++] = lp->body_bb;
    }
    while (qh < qt) {
        uint32_t b = queue[qh++];
        const MirTerm *bt = &fn->blocks[b].term;
        uint32_t succs[2]; uint32_t sc = 0;
        if (bt->kind == MIR_TERM_BR && bt->target < nb) succs[sc++] = bt->target;
        else if (bt->kind == MIR_TERM_COND_BR) {
            if (bt->target < nb) succs[sc++] = bt->target;
            if (bt->else_target < nb && bt->else_target != bt->target) succs[sc++] = bt->else_target;
        }
        for (uint32_t i = 0; i < sc; ++i) {
            uint32_t s = succs[i];
            if (s == lp->exit_bb) { has_early_exit = 1; continue; }
            if (s == lp->step_bb) continue;
            if (!lp->in_loop[s]) {
                /* Allow break-trampoline blocks (e.g. `if (cond) { break; }` jumping to for_exit)
                 * as long as they contain no writes and branch straight to exit_bb. */
                const MirBlock *sb = &fn->blocks[s];
                int pure_break = (sb->term.kind == MIR_TERM_BR && sb->term.target == lp->exit_bb);
                for (uint32_t si = 0; pure_break && si < sb->inst_count; ++si) {
                    MirOpcode sop = sb->insts[si].op;
                    if (!sb->insts[si].is_ghost && sop != MIR_OP_NOP &&
                        sop != MIR_OP_END_SCOPE && sop != MIR_OP_END_LOAN && sop != MIR_OP_DROP)
                        pure_break = 0;
                }
                if (pure_break) { has_early_exit = 1; continue; }
                return 0;
            }
            if (s == lp->hdr_bb) return 0; /* unexpected exit/inner-header */
            if (!in_body[s]) { in_body[s] = 1; queue[qt++] = s; }
        }
    }
    uint32_t body_n = qt;
    if (body_n == 0) return 0;

    /* Topological sort of body DAG (bail safely if body contains any inner cycle). */
    uint32_t *indeg = arena_alloc(arena, sizeof(*indeg) * nb);
    memset(indeg, 0, sizeof(*indeg) * nb);
    for (uint32_t b = 0; b < nb; ++b) {
        if (!in_body[b]) continue;
        const MirTerm *bt = &fn->blocks[b].term;
        if (bt->kind == MIR_TERM_BR && bt->target < nb && in_body[bt->target])
            indeg[bt->target]++;
        else if (bt->kind == MIR_TERM_COND_BR) {
            if (bt->target < nb && in_body[bt->target]) indeg[bt->target]++;
            if (bt->else_target < nb && bt->else_target != bt->target && in_body[bt->else_target])
                indeg[bt->else_target]++;
        }
    }
    uint32_t *topo = arena_alloc(arena, sizeof(*topo) * body_n);
    uint32_t th = 0, tt = 0;
    for (uint32_t b = 0; b < nb; ++b)
        if (in_body[b] && indeg[b] == 0) topo[tt++] = b;
    while (th < tt) {
        uint32_t b = topo[th++];
        const MirTerm *bt = &fn->blocks[b].term;
        uint32_t succs[2]; uint32_t sc = 0;
        if (bt->kind == MIR_TERM_BR && bt->target < nb) succs[sc++] = bt->target;
        else if (bt->kind == MIR_TERM_COND_BR) {
            if (bt->target < nb) succs[sc++] = bt->target;
            if (bt->else_target < nb && bt->else_target != bt->target) succs[sc++] = bt->else_target;
        }
        for (uint32_t i = 0; i < sc; ++i) {
            uint32_t s = succs[i];
            if (in_body[s] && --indeg[s] == 0) topo[tt++] = s;
        }
    }
    if (tt != body_n) return 0; /* inner cycle present inside body */

    __int128 *cvals = lc ? arena_alloc(arena, sizeof(*cvals) * lc) : NULL;
    unsigned char *cvalid = lc ? arena_alloc(arena, lc) : NULL;
    unsigned __int128 *rlo = lc ? arena_alloc(arena, sizeof(*rlo) * lc) : NULL;
    unsigned __int128 *rhi = lc ? arena_alloc(arena, sizeof(*rhi) * lc) : NULL;
    unsigned char *rvalid = lc ? arena_alloc(arena, lc) : NULL;
    unsigned __int128 *bb_rlo = (nb && lc) ? arena_alloc(arena, sizeof(*bb_rlo) * nb * lc) : NULL;
    unsigned __int128 *bb_rhi = (nb && lc) ? arena_alloc(arena, sizeof(*bb_rhi) * nb * lc) : NULL;
    unsigned char *bb_rvalid = (nb && lc) ? arena_alloc(arena, nb * lc) : NULL;
    unsigned char *bb_rinit = nb ? arena_alloc(arena, nb) : NULL;
    uint32_t *min_w = arena_alloc(arena, sizeof(*min_w) * nb);
    uint32_t *max_w = arena_alloc(arena, sizeof(*max_w) * nb);
    unsigned char *seen_b = arena_alloc(arena, nb);
    uint32_t found = 0;
    const __int128 i128_min = -(((__int128)1) << 126) - (((__int128)1) << 126);
    const unsigned __int128 max_safe_delta = ((unsigned __int128)1) << 120;

    for (uint32_t acc = 0; acc < lc && found < max_accs; ++acc) {
        if (acc == lp->iv_local || !lp->mod_locals[acc] || !entry_state[acc].valid) continue;
        DxSort acc_s;
        if (!bv_int_sort(fn->locals[acc].type, &acc_s) || acc_s.kind != DX_SORT_BV) continue;
        int bad_write = 0;
        for (uint32_t lb = 0; lb < nb && !bad_write; ++lb) {
            if (!lp->in_loop[lb] || in_body[lb]) continue;
            for (uint32_t ii = 0; ii < fn->blocks[lb].inst_count; ++ii) {
                if (!fn->blocks[lb].insts[ii].is_ghost && inst_writes_local(&fn->blocks[lb].insts[ii], acc)) {
                    bad_write = 1; break;
                }
            }
        }
        if (bad_write) continue;

        int has_delta = 0;
        int is_range_delta = 0;
        __int128 delta_k = 0;
        __int128 rdelta_lo = 0, rdelta_hi = 0;
        int ok = 1;
        uint32_t *w_in_blk = arena_alloc(arena, sizeof(*w_in_blk) * nb);
        memset(w_in_blk, 0, sizeof(*w_in_blk) * nb);
        if (bb_rvalid) memset(bb_rvalid, 0, nb * lc);
        if (bb_rinit) memset(bb_rinit, 0, nb);

        for (uint32_t ti = 0; ti < body_n && ok; ++ti) {
            uint32_t b = topo[ti];
            const MirBlock *blk = &fn->blocks[b];
            if (lc) {
                memset(cvalid, 0, lc);
                if (bb_rinit && bb_rinit[b]) {
                    memcpy(rvalid, bb_rvalid + (size_t)b * lc, lc);
                    memcpy(rlo, bb_rlo + (size_t)b * lc, sizeof(*rlo) * lc);
                    memcpy(rhi, bb_rhi + (size_t)b * lc, sizeof(*rhi) * lc);
                } else {
                    memset(rvalid, 0, lc);
                }
            }
            uint32_t tmp_res = MIR_NO_LOCAL;
            __int128 tmp_delta = 0;
            int tmp_is_range = 0;
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                if (in->is_ghost) continue;
                if (in->op == MIR_OP_CONST_INT && in->dst_local < lc) {
                    if (in->has_int_imm_hi) {
                        unsigned __int128 u = (((unsigned __int128)in->int_imm_hi) << 64) |
                                              (unsigned __int128)(uint64_t)in->int_imm;
                        const MirType *dt = fn->locals[in->dst_local].type;
                        if (dt && dt->kind == MIR_TY_U128 && u > (((unsigned __int128)1) << 127) - 1u) {
                            cvalid[in->dst_local] = 0;
                            rvalid[in->dst_local] = 0;
                        } else {
                            cvalid[in->dst_local] = 1;
                            cvals[in->dst_local] = (__int128)u;
                            if (u <= max_safe_delta) { rvalid[in->dst_local] = 1; rlo[in->dst_local] = u; rhi[in->dst_local] = u; }
                            else rvalid[in->dst_local] = 0;
                        }
                    } else {
                        cvalid[in->dst_local] = 1;
                        cvals[in->dst_local] = (__int128)in->int_imm;
                        if (in->int_imm >= 0) {
                            rvalid[in->dst_local] = 1;
                            rlo[in->dst_local] = (unsigned __int128)(uint64_t)in->int_imm;
                            rhi[in->dst_local] = (unsigned __int128)(uint64_t)in->int_imm;
                        } else {
                            rvalid[in->dst_local] = 0;
                        }
                    }
                    continue;
                }
                /* Track nonnegative unsigned scalar ranges from slice/array loads, casts, mul, add. */
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc && in->dst_local != acc) {
                    if ((in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE || in->op == MIR_OP_LOAD) &&
                        in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc && rvalid[in->src_path.root_local]) {
                        rvalid[in->dst_local] = 1;
                        rlo[in->dst_local] = rlo[in->src_path.root_local];
                        rhi[in->dst_local] = rhi[in->src_path.root_local];
                    } else if (in->op == MIR_OP_LOAD && in->has_src_path &&
                               in->src_path.proj_count == 1 &&
                               in->src_path.projs[0].kind == MIR_PROJ_INDEX &&
                               in->src_path.root_local < lc) {
                        const MirType *et = fn->locals[in->dst_local].type;
                        DxSort es;
                        if (et && bv_int_sort(et, &es) && es.kind == DX_SORT_BV && !es.is_signed && es.width <= 64u) {
                            rvalid[in->dst_local] = 1;
                            rlo[in->dst_local] = 0;
                            rhi[in->dst_local] = (es.width == 64u) ? (unsigned __int128)UINT64_MAX
                                                                   : (((unsigned __int128)1u << es.width) - 1u);
                        } else rvalid[in->dst_local] = 0;
                    } else if (in->op == MIR_OP_CAST && in->has_src_path &&
                               in->src_path.proj_count == 0 && in->src_path.root_local < lc &&
                               rvalid[in->src_path.root_local]) {
                        DxSort ss, ds;
                        if (bv_int_sort(fn->locals[in->src_path.root_local].type, &ss) &&
                            bv_int_sort(fn->locals[in->dst_local].type, &ds) &&
                            ss.kind == DX_SORT_BV && ds.kind == DX_SORT_BV &&
                            !ss.is_signed && !ds.is_signed && ds.width >= ss.width) {
                            rvalid[in->dst_local] = 1;
                            rlo[in->dst_local] = rlo[in->src_path.root_local];
                            rhi[in->dst_local] = rhi[in->src_path.root_local];
                        } else rvalid[in->dst_local] = 0;
                    } else if (in->op == MIR_OP_CHECKED_BINOP && in->sub_op == MIR_BIN_MUL &&
                               in->has_src_path && in->has_src2_path &&
                               in->src_path.proj_count == 0 && in->src2_path.proj_count == 0 &&
                               in->src_path.root_local < lc && in->src2_path.root_local < lc &&
                               in->src_path.root_local != acc && in->src2_path.root_local != acc &&
                               rvalid[in->src_path.root_local] && rvalid[in->src2_path.root_local]) {
                        unsigned __int128 p_lo = 0, p_hi = 0;
                        if (!__builtin_mul_overflow(rlo[in->src_path.root_local], rlo[in->src2_path.root_local], &p_lo) &&
                            !__builtin_mul_overflow(rhi[in->src_path.root_local], rhi[in->src2_path.root_local], &p_hi) &&
                            p_hi <= max_safe_delta) {
                            rvalid[in->dst_local] = 1;
                            rlo[in->dst_local] = p_lo;
                            rhi[in->dst_local] = p_hi;
                        } else rvalid[in->dst_local] = 0;
                    } else if (in->op == MIR_OP_CHECKED_BINOP && in->sub_op == MIR_BIN_ADD &&
                               in->has_src_path && in->has_src2_path &&
                               in->src_path.proj_count == 0 && in->src2_path.proj_count == 0 &&
                               in->src_path.root_local < lc && in->src2_path.root_local < lc &&
                               in->src_path.root_local != acc && in->src2_path.root_local != acc &&
                               rvalid[in->src_path.root_local] && rvalid[in->src2_path.root_local]) {
                        unsigned __int128 s_lo = 0, s_hi = 0;
                        if (!__builtin_add_overflow(rlo[in->src_path.root_local], rlo[in->src2_path.root_local], &s_lo) &&
                            !__builtin_add_overflow(rhi[in->src_path.root_local], rhi[in->src2_path.root_local], &s_hi) &&
                            s_hi <= max_safe_delta) {
                            rvalid[in->dst_local] = 1;
                            rlo[in->dst_local] = s_lo;
                            rhi[in->dst_local] = s_hi;
                        } else rvalid[in->dst_local] = 0;
                    } else {
                        rvalid[in->dst_local] = 0;
                    }
                }
                if ((in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP) &&
                    (in->sub_op == MIR_BIN_ADD || in->sub_op == MIR_BIN_SUB) &&
                    in->has_src_path && in->has_src2_path &&
                    in->src_path.proj_count == 0 && in->src2_path.proj_count == 0) {
                    uint32_t r1 = in->src_path.root_local, r2 = in->src2_path.root_local;
                    int match = 0;
                    __int128 k = 0;
                    if (r1 == acc && r2 < lc && cvalid[r2] && cvals[r2] != i128_min) {
                        k = (in->sub_op == MIR_BIN_SUB) ? -cvals[r2] : cvals[r2];
                        match = (k != 0);
                    } else if (in->sub_op == MIR_BIN_ADD && r2 == acc && r1 < lc && cvalid[r1]) {
                        k = cvals[r1];
                        match = (k != i128_min && k != 0);
                    }
                    if (match) {
                        if (!has_delta) { has_delta = 1; delta_k = k; }
                        else if (is_range_delta) {
                            if (k < rdelta_lo) rdelta_lo = k;
                            if (k > rdelta_hi) rdelta_hi = k;
                        } else if (delta_k != k) { ok = 0; break; }
                        tmp_res = in->dst_local;
                        tmp_delta = k;
                        tmp_is_range = is_range_delta;
                        if (in->dst_local == acc) { w_in_blk[b]++; tmp_res = MIR_NO_LOCAL; }
                        continue;
                    }
                    /* Bounded nonnegative range delta: `acc + y` where `0 <= y <= rhi[y]`. */
                    if (in->op == MIR_OP_CHECKED_BINOP && in->sub_op == MIR_BIN_ADD &&
                        !acc_s.is_signed) {
                        uint32_t other = (r1 == acc) ? r2 : ((r2 == acc) ? r1 : MIR_NO_LOCAL);
                        if (other != MIR_NO_LOCAL && other < lc && rvalid[other] && rhi[other] > 0) {
                            __int128 dlo = (__int128)rlo[other];
                            __int128 dhi = (__int128)rhi[other];
                            if (!has_delta) {
                                has_delta = 1; is_range_delta = 1;
                                rdelta_lo = dlo; rdelta_hi = dhi;
                            } else if (!is_range_delta) {
                                is_range_delta = 1;
                                rdelta_lo = (delta_k < dlo) ? delta_k : dlo;
                                rdelta_hi = (delta_k > dhi) ? delta_k : dhi;
                            } else {
                                if (dlo < rdelta_lo) rdelta_lo = dlo;
                                if (dhi > rdelta_hi) rdelta_hi = dhi;
                            }
                            tmp_res = in->dst_local;
                            tmp_delta = dhi;
                            tmp_is_range = 1;
                            if (in->dst_local == acc) { w_in_blk[b]++; tmp_res = MIR_NO_LOCAL; }
                            continue;
                        }
                    }
                }
                if (inst_writes_local(in, acc)) {
                    if ((in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE || in->op == MIR_OP_STORE) &&
                        in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local == tmp_res && tmp_res != MIR_NO_LOCAL &&
                        (tmp_is_range || tmp_delta == delta_k)) {
                        w_in_blk[b]++;
                        tmp_res = MIR_NO_LOCAL;
                    } else {
                        ok = 0; break;
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc && in->op != MIR_OP_CONST_INT)
                    cvalid[in->dst_local] = 0;
            }
            if (bb_rvalid && bb_rinit) {
                const MirTerm *bt = &blk->term;
                uint32_t succs[2]; uint32_t sc = 0;
                if (bt->kind == MIR_TERM_BR && bt->target < nb) succs[sc++] = bt->target;
                else if (bt->kind == MIR_TERM_COND_BR) {
                    if (bt->target < nb) succs[sc++] = bt->target;
                    if (bt->else_target < nb && bt->else_target != bt->target) succs[sc++] = bt->else_target;
                }
                for (uint32_t si = 0; si < sc; ++si) {
                    uint32_t s = succs[si];
                    if (!in_body[s]) continue;
                    size_t off = (size_t)s * lc;
                    if (!bb_rinit[s]) {
                        memcpy(bb_rvalid + off, rvalid, lc);
                        memcpy(bb_rlo + off, rlo, sizeof(*rlo) * lc);
                        memcpy(bb_rhi + off, rhi, sizeof(*rhi) * lc);
                        bb_rinit[s] = 1;
                    } else {
                        for (uint32_t li = 0; li < lc; ++li) {
                            if (bb_rvalid[off + li] && rvalid[li]) {
                                if (rlo[li] < bb_rlo[off + li]) bb_rlo[off + li] = rlo[li];
                                if (rhi[li] > bb_rhi[off + li]) bb_rhi[off + li] = rhi[li];
                            } else {
                                bb_rvalid[off + li] = 0;
                            }
                        }
                    }
                }
            }
        }
        if (!ok || !has_delta || (!is_range_delta && delta_k == 0) || (is_range_delta && rdelta_hi <= 0)) continue;

        /* DP over body DAG for exact (min_w, max_w) writes per iteration reaching step_bb. */
        memset(seen_b, 0, nb);
        min_w[lp->body_bb] = w_in_blk[lp->body_bb];
        max_w[lp->body_bb] = w_in_blk[lp->body_bb];
        seen_b[lp->body_bb] = 1;
        for (uint32_t ti = 0; ti < body_n; ++ti) {
            uint32_t b = topo[ti];
            if (!seen_b[b]) continue;
            const MirTerm *bt = &fn->blocks[b].term;
            uint32_t succs[2]; uint32_t sc = 0;
            if (bt->kind == MIR_TERM_BR && bt->target < nb) succs[sc++] = bt->target;
            else if (bt->kind == MIR_TERM_COND_BR) {
                if (bt->target < nb) succs[sc++] = bt->target;
                if (bt->else_target < nb && bt->else_target != bt->target) succs[sc++] = bt->else_target;
            }
            for (uint32_t i = 0; i < sc; ++i) {
                uint32_t s = succs[i];
                if (!in_body[s]) continue;
                uint32_t cand_mn = min_w[b] + w_in_blk[s];
                uint32_t cand_mx = max_w[b] + w_in_blk[s];
                if (!seen_b[s]) { min_w[s] = cand_mn; max_w[s] = cand_mx; seen_b[s] = 1; }
                else {
                    if (cand_mn < min_w[s]) min_w[s] = cand_mn;
                    if (cand_mx > max_w[s]) max_w[s] = cand_mx;
                }
            }
        }
        int step_reached = 0;
        uint32_t mn = 0, mx = 0;
        for (uint32_t b = 0; b < nb; ++b) {
            if (!in_body[b] || !seen_b[b]) continue;
            const MirTerm *bt = &fn->blocks[b].term;
            int hits_step = (bt->kind == MIR_TERM_BR && bt->target == lp->step_bb) ||
                            (bt->kind == MIR_TERM_COND_BR &&
                             (bt->target == lp->step_bb || bt->else_target == lp->step_bb));
            if (!hits_step) continue;
            if (!step_reached) { mn = min_w[b]; mx = max_w[b]; step_reached = 1; }
            else {
                if (min_w[b] < mn) mn = min_w[b];
                if (max_w[b] > mx) mx = max_w[b];
            }
        }
        if (!step_reached) {
            /* All paths break early; still sound using max over all body blocks! */
            for (uint32_t b = 0; b < nb; ++b) {
                if (in_body[b] && seen_b[b] && max_w[b] > mx) mx = max_w[b];
            }
            if (mx == 0) continue;
            mn = 0;
        }
        if (mx == 0 || mx > 16u) continue;
        /* Avoid 128-bit signed overflow in mx * delta_hi / mx * delta_k. */
        __int128 check_prod = 0;
        if (is_range_delta) {
            if (__builtin_mul_overflow((__int128)mx, rdelta_hi, &check_prod)) continue;
            if (__builtin_mul_overflow((__int128)mn, rdelta_lo, &check_prod)) continue;
        } else {
            if (__builtin_mul_overflow((__int128)mx, delta_k, &check_prod)) continue;
        }
        out_accs[found++] = (InferredCanonAcc){
            .acc_local = acc,
            .acc_sort = acc_s,
            .delta_k = is_range_delta ? rdelta_hi : delta_k,
            .is_range_delta = is_range_delta,
            .delta_lo = is_range_delta ? rdelta_lo : delta_k,
            .delta_hi = is_range_delta ? rdelta_hi : delta_k,
            .min_w = mn,
            .max_w = mx,
            .is_exact = (!is_range_delta && step_reached && mn == mx && !has_early_exit),
            .has_early_exit = has_early_exit || !step_reached
        };
    }
    return found;
}

void emit_canon_loop_acc_formulas(Arena *arena, const MirFunc *fn,
                                         const NaturalLoop *lp,
                                         const char *lo_s, const char *hi_s, DxSort iv_sort,
                                         const SymVal *entry_state,
                                         const SymVal *bstate, const SymVal *estate,
                                         const InferredCanonAcc *accs, uint32_t acc_cnt,
                                         const char *pc_sym, uint32_t line, uint32_t col,
                                         int explain_facts,
                                         Obligation **obs_p, uint32_t *ob_cnt_p, uint32_t *ob_cap_p,
                                         const char **extra_bcond_out,
                                         const char **extra_econd_out) {
    *extra_bcond_out = NULL;
    *extra_econd_out = NULL;
    if (acc_cnt == 0) return;

    int asc = (lp->step_const > 0);
    uint64_t step_abs = asc ? (uint64_t)lp->step_const : (uint64_t)(-(lp->step_const + 1)) + 1ULL;
    uint32_t max_bw = (iv_sort.kind == DX_SORT_BV && iv_sort.width) ? iv_sort.width : 64u;
    for (uint32_t k = 0; k < acc_cnt; ++k) {
        uint32_t aw = accs[k].acc_sort.width ? accs[k].acc_sort.width : 64u;
        if (aw > max_bw) max_bw = aw;
    }
    uint32_t ext_w = (max_bw > 64u) ? 260u : 132u;
    const char *lo_ext = bv_ext_w(arena, lo_s, iv_sort, ext_w);
    const char *hi_ext = bv_ext_w(arena, hi_s, iv_sort, ext_w);
    const char *ivb_ext = bv_ext_w(arena, bstate[lp->iv_local].sym, iv_sort, ext_w);
    const char *step_ext = fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)step_abs, ext_w);

    const char *has_trips = asc
        ? fmt_arena(arena, "(%s %s %s)", lp->cmp_op == MIR_CMP_LT ? "bvslt" : "bvsle", lo_ext, hi_ext)
        : fmt_arena(arena, "(%s %s %s)", lp->cmp_op == MIR_CMP_GT ? "bvsgt" : "bvsge", lo_ext, hi_ext);
    const char *span = asc
        ? fmt_arena(arena, "(bvsub %s %s)", hi_ext, lo_ext)
        : fmt_arena(arena, "(bvsub %s %s)", lo_ext, hi_ext);
    const char *idx_diff = asc
        ? fmt_arena(arena, "(bvsub %s %s)", ivb_ext, lo_ext)
        : fmt_arena(arena, "(bvsub %s %s)", lo_ext, ivb_ext);
    int is_strict = (lp->cmp_op == MIR_CMP_LT || lp->cmp_op == MIR_CMP_GT);
    const char *pos_trips = NULL;
    const char *idx_expr = NULL;
    if (step_abs == 1ULL) {
        pos_trips = is_strict ? span : fmt_arena(arena, "(bvadd %s (_ bv1 %u))", span, ext_w);
        idx_expr = idx_diff;
    } else {
        const char *num = is_strict ? fmt_arena(arena, "(bvsub %s (_ bv1 %u))", span, ext_w) : span;
        pos_trips = fmt_arena(arena, "(bvadd (bvudiv %s %s) (_ bv1 %u))", num, step_ext, ext_w);
        idx_expr = fmt_arena(arena, "(bvudiv %s %s)", idx_diff, step_ext);
    }
    const char *trips = fmt_arena(arena, "(ite %s %s (_ bv0 %u))", has_trips, pos_trips, ext_w);

    const char *bc = NULL;
    const char *ec = NULL;
    if (step_abs > 1ULL) {
        bc = fmt_arena(arena, "(= (bvurem %s %s) (_ bv0 %u))", idx_diff, step_ext, ext_w);
    }

    for (uint32_t k = 0; k < acc_cnt; ++k) {
        const InferredCanonAcc *ac = &accs[k];
        if (!bstate[ac->acc_local].valid || !estate[ac->acc_local].valid) continue;
        const char *a0 = bv_ext_w(arena, entry_state[ac->acc_local].sym, ac->acc_sort, ext_w);
        const char *ab = bv_ext_w(arena, bstate[ac->acc_local].sym, ac->acc_sort, ext_w);
        const char *ax = bv_ext_w(arena, estate[ac->acc_local].sym, ac->acc_sort, ext_w);
        __int128 mn_d = (__int128)ac->min_w * (ac->is_range_delta ? ac->delta_lo : ac->delta_k);
        __int128 mx_d = (__int128)ac->max_w * (ac->is_range_delta ? ac->delta_hi : ac->delta_k);

        const char *max_lit = fmt_arena(arena, "(_ bv%s %u)",
                                        fmt_u128_dec_a(arena, sort_max_u128(ac->acc_sort)), ext_w);
        const char *min_lit = sort_min_lit_w(arena, ac->acc_sort, ext_w);

        const char *end_mn = fmt_arena(arena, "(bvadd %s %s)", a0, bv_w_scale(arena, trips, mn_d, ext_w));
        const char *end_mx = fmt_arena(arena, "(bvadd %s %s)", a0, bv_w_scale(arena, trips, mx_d, ext_w));
        const char *range_ob = fmt_arena(arena, "(and (bvsge %s %s) (and (bvsle %s %s) (and (bvsge %s %s) (bvsle %s %s))))",
                                         end_mn, min_lit, end_mn, max_lit, end_mx, min_lit, end_mx, max_lit);
        if (*ob_cnt_p == *ob_cap_p) {
            uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
            Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
            if (no) { *obs_p = no; *ob_cap_p = nc; }
        }
        if (*ob_cnt_p < *ob_cap_p) {
            (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                .pc = pc_sym, .cond = range_ob, .line = line, .col = col,
                .kind = "overflow", .expr = fn->locals[ac->acc_local].name,
                .desc = fmt_arena(arena, "inferred loop accumulator '%s' may overflow/underflow",
                                  fn->locals[ac->acc_local].name),
                .hint = "bound loop trip count so the accumulator stays within its type range"
            };
        }

        const char *b_mn = fmt_arena(arena, "(bvadd %s %s)", a0, bv_w_scale(arena, idx_expr, mn_d, ext_w));
        const char *b_mx = fmt_arena(arena, "(bvadd %s %s)", a0, bv_w_scale(arena, idx_expr, mx_d, ext_w));
        const char *b_pred = ac->is_exact
            ? fmt_arena(arena, "(= %s %s)", ab, b_mx)
            : (mx_d > 0
                   ? fmt_arena(arena, "(and (bvsge %s %s) (bvsle %s %s))", ab, b_mn, ab, b_mx)
                   : fmt_arena(arena, "(and (bvsge %s %s) (bvsle %s %s))", ab, b_mx, ab, b_mn));
        const char *e_lo = ac->has_early_exit ? a0 : end_mn;
        const char *e_pred = ac->is_exact
            ? fmt_arena(arena, "(= %s %s)", ax, end_mx)
            : (mx_d > 0
                   ? fmt_arena(arena, "(and (bvsge %s %s) (bvsle %s %s))", ax, e_lo, ax, end_mx)
                   : fmt_arena(arena, "(and (bvsge %s %s) (bvsle %s %s))", ax, end_mx, ax, e_lo));
        bc = bc ? fmt_arena(arena, "(and %s %s)", bc, b_pred) : b_pred;
        ec = ec ? fmt_arena(arena, "(and %s %s)", ec, e_pred) : e_pred;

        if (explain_facts) {
            fprintf(stdout,
                    "[fact] %s:%u: inferred %s accumulator %s (step=%lld, delta=%s, writes=[%u,%u]%s) (source: loop-accumulator inference)\n",
                    fn->name, line,
                    ac->is_exact ? "exact" : "bounded",
                    fn->locals[ac->acc_local].name,
                    (long long)lp->step_const, fmt_i128_dec_a(arena, ac->delta_k),
                    ac->min_w, ac->max_w,
                    ac->has_early_exit ? ", early-exit" : "");
        }
    }
    *extra_bcond_out = bc;
    *extra_econd_out = ec;
}

const char *build_canon_loop_hdr_hint(Arena *arena, const MirFunc *fn,
                                      FILE *df, uint32_t *sym_seq_p,
                                      const NaturalLoop *lp,
                                      SymVal canon_lo_val, SymVal canon_hi_val,
                                      const SymVal *entry_state,
                                      const SymVal *hdr_state,
                                      uint32_t line, int explain_facts) {
    if (!lp || !lp->is_canon_total_ok) return NULL;
    uint32_t lc = fn->local_count;
    uint32_t iv = lp->iv_local;
    if (iv >= lc || !hdr_state[iv].valid) return NULL;
    DxSort iv_sort;
    if (!bv_int_sort(fn->locals[iv].type, &iv_sort) || iv_sort.kind != DX_SORT_BV)
        return NULL;
    const char *lo_s = coerce_sym_bv(arena, canon_lo_val, iv_sort);
    const char *hi_s = coerce_sym_bv(arena, canon_hi_val, iv_sort);
    if (!lo_s || !hi_s) return NULL;
    if (lp->step_const == 0 || lp->step_const == INT64_MIN) return NULL;

    uint32_t acc_cap = lc ? lc : 1u;
    InferredCanonAcc *inf_accs = arena_alloc(arena, sizeof(*inf_accs) * acc_cap);
    uint32_t acc_cnt = infer_canon_loop_accs(arena, fn, lp, entry_state, inf_accs, acc_cap);
    uint32_t max_bw = iv_sort.width ? iv_sort.width : 64u;
    for (uint32_t k = 0; k < acc_cnt; ++k) {
        uint32_t aw = inf_accs[k].acc_sort.width ? inf_accs[k].acc_sort.width : 64u;
        if (aw > max_bw) max_bw = aw;
    }
    uint32_t ext_w = (max_bw > 64u) ? 260u : 132u;

    int asc = (lp->step_const > 0);
    int is_strict = (lp->cmp_op == MIR_CMP_LT || lp->cmp_op == MIR_CMP_GT);
    uint64_t step_abs = asc ? (uint64_t)lp->step_const
                            : (uint64_t)(-(lp->step_const + 1)) + 1ULL;
    const char *lo_ext = bv_ext_w(arena, lo_s, iv_sort, ext_w);
    const char *hi_ext = bv_ext_w(arena, hi_s, iv_sort, ext_w);
    const char *ivb_ext = bv_ext_w(arena, hdr_state[iv].sym, iv_sort, ext_w);
    const char *step_ext = fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)step_abs, ext_w);

    const char *iv_max_ext = fmt_arena(arena, "(_ bv%s %u)",
                                       fmt_u128_dec_a(arena, sort_max_u128(iv_sort)), ext_w);
    const char *iv_min_ext = sort_min_lit_w(arena, iv_sort, ext_w);

    uint64_t over = is_strict ? (step_abs - 1ULL) : step_abs;
    const char *over_ext = fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)over, ext_w);
    const char *no_wrap_iv = (over == 0ULL)
        ? "true"
        : (asc ? fmt_arena(arena, "(bvsle (bvadd %s %s) %s)", hi_ext, over_ext, iv_max_ext)
               : fmt_arena(arena, "(bvsge (bvsub %s %s) %s)", hi_ext, over_ext, iv_min_ext));

    const char *has_trips = asc
        ? fmt_arena(arena, "(%s %s %s)", is_strict ? "bvslt" : "bvsle", lo_ext, hi_ext)
        : fmt_arena(arena, "(%s %s %s)", is_strict ? "bvsgt" : "bvsge", lo_ext, hi_ext);
    const char *span = asc
        ? fmt_arena(arena, "(bvsub %s %s)", hi_ext, lo_ext)
        : fmt_arena(arena, "(bvsub %s %s)", lo_ext, hi_ext);
    const char *idx_diff = asc
        ? fmt_arena(arena, "(bvsub %s %s)", ivb_ext, lo_ext)
        : fmt_arena(arena, "(bvsub %s %s)", lo_ext, ivb_ext);

    const char *iv_range = asc
        ? (over == 0ULL
               ? fmt_arena(arena, "(and (bvsle %s %s) (bvsle %s %s))", lo_ext, ivb_ext, ivb_ext, hi_ext)
               : fmt_arena(arena, "(and (bvsle %s %s) (bvsle %s (bvadd %s %s)))", lo_ext, ivb_ext, ivb_ext, hi_ext, over_ext))
        : (over == 0ULL
               ? fmt_arena(arena, "(and (bvsle %s %s) (bvsle %s %s))", hi_ext, ivb_ext, ivb_ext, lo_ext)
               : fmt_arena(arena, "(and (bvsle (bvsub %s %s) %s) (bvsle %s %s))", hi_ext, over_ext, ivb_ext, ivb_ext, lo_ext));
    if (step_abs > 1ULL) {
        iv_range = fmt_arena(arena, "(and %s (= (bvurem %s %s) (_ bv0 %u)))", iv_range, idx_diff, step_ext, ext_w);
    }
    const char *b_iv = fmt_arena(arena, "(and (=> (not %s) (= %s %s)) (=> %s %s))",
                                 has_trips, ivb_ext, lo_ext, has_trips, iv_range);
    const char *hint = strcmp(no_wrap_iv, "true") == 0
        ? b_iv
        : fmt_arena(arena, "(=> %s %s)", no_wrap_iv, b_iv);

    /* Also conjoin inferred accumulator invariants, guarded by (no_wrap_iv && range_ob)
     * so true user hints strictly add to inferred facts without introducing spurious
     * overflow obligations when a user invariant constrains a conditional accumulator. */
    if (acc_cnt > 0) {
        const char *pos_trips = NULL;
        const char *idx_expr = NULL;
        if (step_abs == 1ULL) {
            pos_trips = is_strict ? span : fmt_arena(arena, "(bvadd %s (_ bv1 %u))", span, ext_w);
            idx_expr = idx_diff;
        } else {
            const char *num = is_strict ? fmt_arena(arena, "(bvsub %s (_ bv1 %u))", span, ext_w) : span;
            pos_trips = fmt_arena(arena, "(bvadd (bvudiv %s %s) (_ bv1 %u))", num, step_ext, ext_w);
            idx_expr = fmt_arena(arena, "(bvudiv %s %s)", idx_diff, step_ext);
        }
        const char *trips = fmt_arena(arena, "(ite %s %s (_ bv0 %u))", has_trips, pos_trips, ext_w);
        for (uint32_t k = 0; k < acc_cnt; ++k) {
            const InferredCanonAcc *ac = &inf_accs[k];
            if (!hdr_state[ac->acc_local].valid) continue;
            const char *a0 = bv_ext_w(arena, entry_state[ac->acc_local].sym, ac->acc_sort, ext_w);
            const char *ab = bv_ext_w(arena, hdr_state[ac->acc_local].sym, ac->acc_sort, ext_w);
            __int128 mn_d = (__int128)ac->min_w * ac->delta_k;
            __int128 mx_d = (__int128)ac->max_w * ac->delta_k;
            const char *max_lit = fmt_arena(arena, "(_ bv%s %u)",
                                            fmt_u128_dec_a(arena, sort_max_u128(ac->acc_sort)), ext_w);
            const char *min_lit = sort_min_lit_w(arena, ac->acc_sort, ext_w);
            const char *end_mn = fmt_arena(arena, "(bvadd %s %s)", a0, bv_w_scale(arena, trips, mn_d, ext_w));
            const char *end_mx = fmt_arena(arena, "(bvadd %s %s)", a0, bv_w_scale(arena, trips, mx_d, ext_w));
            const char *range_ob = fmt_arena(arena,
                "(and (bvsge %s %s) (and (bvsle %s %s) (and (bvsge %s %s) (bvsle %s %s))))",
                end_mn, min_lit, end_mn, max_lit, end_mx, min_lit, end_mx, max_lit);
            const char *b_mn = fmt_arena(arena, "(bvadd %s %s)", a0, bv_w_scale(arena, idx_expr, mn_d, ext_w));
            const char *b_mx = fmt_arena(arena, "(bvadd %s %s)", a0, bv_w_scale(arena, idx_expr, mx_d, ext_w));
            const char *b_pred = ac->is_exact
                ? fmt_arena(arena, "(= %s %s)", ab, b_mx)
                : (mx_d > 0
                       ? fmt_arena(arena, "(and (bvsge %s %s) (bvsle %s %s))", ab, b_mn, ab, b_mx)
                       : fmt_arena(arena, "(and (bvsge %s %s) (bvsle %s %s))", ab, b_mx, ab, b_mn));
            const char *guard = strcmp(no_wrap_iv, "true") == 0
                ? range_ob
                : fmt_arena(arena, "(and %s %s)", no_wrap_iv, range_ob);
            const char *acc_hint = fmt_arena(arena, "(=> %s %s)", guard, b_pred);
            hint = fmt_arena(arena, "(and %s %s)", hint, acc_hint);
            if (explain_facts) {
                fprintf(stdout,
                        "[fact] %s:%u: conjoined inferred %s accumulator %s with loop invariant hint (step=%lld, delta=%s, writes=[%u,%u]%s)\n",
                        fn->name, line,
                        ac->is_exact ? "exact" : "bounded",
                        fn->locals[ac->acc_local].name,
                        (long long)lp->step_const, fmt_i128_dec_a(arena, ac->delta_k),
                        ac->min_w, ac->max_w,
                        ac->has_early_exit ? ", early-exit" : "");
            }
        }
    }

    char *hname = fmt_arena(arena, "_lch%u", (*sym_seq_p)++);
    fprintf(df, "(define-fun %s () Bool %s)\n", hname, hint);
    return hname;
}

int mir_func_may_fault(const MirFunc *fn) {
    if (!fn || fn->is_extern) return 1;
    if (fn->ret_type && (fn->ret_type->kind == MIR_TY_RESULT || fn->ret_type->kind == MIR_TY_FAULT))
        return 1;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi)
        if (fn->blocks[bi].term.kind == MIR_TERM_FAULT_RET) return 1;
    return 0;
}

