#include "contract_check_internal.h"

static int try_classify_canonical_for(const MirFunc *fn, NaturalLoop *lp,
                                      const uint32_t *be_srcs, uint32_t be_cnt) {
    if (be_cnt != 1) return 0;
    uint32_t nb = fn->block_count;
    uint32_t lc = fn->local_count;
    uint32_t hdr_bb = lp->hdr_bb;
    uint32_t step_bb = be_srcs[0];

    /* 1. Find preheader predecessor(s) of hdr_bb outside loop and verify MIR_OP_LOOP_INDEX. */
    uint32_t pre_cnt = 0;
    uint32_t iv = MIR_NO_LOCAL;
    for (uint32_t bi = 0; bi < nb; ++bi) {
        if (lp->in_loop[bi]) continue;
        const MirTerm *bt = &fn->blocks[bi].term;
        int jumps_to_hdr = (bt->kind == MIR_TERM_BR && bt->target == hdr_bb) ||
                           (bt->kind == MIR_TERM_COND_BR &&
                            (bt->target == hdr_bb || bt->else_target == hdr_bb));
        if (!jumps_to_hdr) continue;
        pre_cnt++;
        uint32_t found_iv = MIR_NO_LOCAL;
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
            if (fn->blocks[bi].insts[ii].op == MIR_OP_LOOP_INDEX)
                found_iv = fn->blocks[bi].insts[ii].dst_local;
        }
        if (found_iv == MIR_NO_LOCAL || found_iv >= lc) return 0;
        if (iv == MIR_NO_LOCAL) iv = found_iv;
        else if (iv != found_iv) return 0;
    }
    if (pre_cnt == 0 || iv == MIR_NO_LOCAL) return 0;
    DxSort iv_sort;
    if (!bv_int_sort(fn->locals[iv].type, &iv_sort) || iv_sort.kind != DX_SORT_BV)
        return 0;

    /* 2. Inspect hdr_bb: must be COND_BR driven by `iv < hi` or `iv <= hi`. */
    const MirBlock *hb = &fn->blocks[hdr_bb];
    if (hb->term.kind != MIR_TERM_COND_BR ||
        hb->term.target >= nb || hb->term.else_target >= nb)
        return 0;
    uint32_t cond_l = hb->term.cond_local;
    MirSubOp cmp_op = MIR_CMP_EQ;
    uint32_t hi_local = MIR_NO_LOCAL;
    uint32_t hi_slice_src = MIR_NO_LOCAL;
    uint32_t hi_slice_cast = MIR_NO_LOCAL;
    uint32_t mixed_ge_local = MIR_NO_LOCAL;
    uint32_t mixed_cmp_local = MIR_NO_LOCAL;
    int found_cmp = 0;
    uint32_t iv_cast_local = MIR_NO_LOCAL;
    for (uint32_t ii = 0; ii < hb->inst_count; ++ii) {
        const MirInst *in = &hb->insts[ii];
        if (in->is_ghost || in->op == MIR_OP_NOP) continue;
        if (in->op == MIR_OP_CONST_INT || in->op == MIR_OP_CONST_BOOL) continue;
        if ((in->op == MIR_OP_COPY || in->op == MIR_OP_LOAD) &&
            in->has_src_path && in->src_path.proj_count == 0) continue;
        if (in->op == MIR_OP_SLICE_LEN && in->has_src_path && in->src_path.proj_count == 0 &&
            in->src_path.root_local < lc && in->dst_local < lc) {
            const MirType *sty = fn->locals[in->src_path.root_local].type;
            if (sty && (sty->kind == MIR_TY_VIEW_SLICE || sty->kind == MIR_TY_ARRAY || sty->kind == MIR_TY_STRIDE)) {
                hi_slice_src = in->dst_local;
                continue;
            }
            return 0;
        }
        if (in->op == MIR_OP_CAST && in->has_src_path && in->src_path.proj_count == 0 &&
            in->src_path.root_local == iv && in->dst_local < lc) {
            DxSort cs;
            if (bv_int_sort(fn->locals[in->dst_local].type, &cs) && cs.kind == DX_SORT_BV &&
                cs.width >= iv_sort.width) {
                iv_cast_local = in->dst_local;
                continue;
            }
            return 0;
        }
        if (in->op == MIR_OP_CAST && in->has_src_path && in->src_path.proj_count == 0 &&
            hi_slice_src != MIR_NO_LOCAL && in->src_path.root_local == hi_slice_src &&
            in->dst_local < lc) {
            hi_slice_cast = in->dst_local;
            continue;
        }
        if (in->op == MIR_OP_CAST && in->has_src_path && in->src_path.proj_count == 0 &&
            in->dst_local < lc) {
            int src_is_hdr_const = 0;
            for (uint32_t k = 0; k < ii; ++k) {
                if (hb->insts[k].op == MIR_OP_CONST_INT &&
                    hb->insts[k].dst_local == in->src_path.root_local) {
                    src_is_hdr_const = 1;
                    break;
                }
            }
            if (src_is_hdr_const) continue;
            return 0;
        }
        if (in->op == MIR_OP_CMP && in->sub_op == MIR_CMP_GE &&
            hi_slice_src != MIR_NO_LOCAL && in->has_src_path && in->src_path.proj_count == 0 &&
            in->src_path.root_local == hi_slice_src && in->has_src2_path &&
            in->src2_path.proj_count == 0) {
            mixed_ge_local = in->dst_local;
            continue;
        }
        if (in->op == MIR_OP_WRAP_BINOP && in->sub_op == MIR_BIN_AND &&
            in->dst_local == cond_l && mixed_ge_local != MIR_NO_LOCAL &&
            mixed_cmp_local != MIR_NO_LOCAL &&
            in->has_src_path && in->src_path.proj_count == 0 &&
            in->has_src2_path && in->src2_path.proj_count == 0 &&
            ((in->src_path.root_local == mixed_ge_local && in->src2_path.root_local == mixed_cmp_local) ||
             (in->src_path.root_local == mixed_cmp_local && in->src2_path.root_local == mixed_ge_local))) {
            found_cmp = 1;
            continue;
        }
        if (in->op == MIR_OP_CMP &&
            (in->sub_op == MIR_CMP_LT || in->sub_op == MIR_CMP_LE ||
             in->sub_op == MIR_CMP_GT || in->sub_op == MIR_CMP_GE) &&
            in->has_src_path && in->src_path.proj_count == 0 &&
            in->has_src2_path && in->src2_path.proj_count == 0 &&
            (in->src_path.root_local == iv ||
             (iv_cast_local != MIR_NO_LOCAL && in->src_path.root_local == iv_cast_local)) &&
            in->src2_path.root_local < lc) {
            cmp_op = in->sub_op;
            hi_local = (hi_slice_cast != MIR_NO_LOCAL && in->src2_path.root_local == hi_slice_cast)
                           ? hi_slice_src : in->src2_path.root_local;
            if (in->dst_local == cond_l) {
                found_cmp = 1;
                continue;
            }
            if (mixed_ge_local != MIR_NO_LOCAL) {
                mixed_cmp_local = in->dst_local;
                continue;
            }
            return 0;
        }
        return 0;
    }
    if (!found_cmp) return 0;

    uint32_t body_bb = hb->term.target;
    uint32_t exit_bb = hb->term.else_target;
    if (!lp->in_loop[body_bb] || lp->in_loop[exit_bb]) return 0;

    /* 3. Verify step_bb does `iv = iv +/- step_c` (non-zero, matching comparison direction)
     *    and body never writes iv. */
    int expect_asc = (cmp_op == MIR_CMP_LT || cmp_op == MIR_CMP_LE);
    const MirBlock *sb = &fn->blocks[step_bb];
    if (sb->term.kind != MIR_TERM_BR || sb->term.target != hdr_bb) return 0;
    int64_t step_c = 0;
    uint32_t step_res_local = MIR_NO_LOCAL;
    int stored_iv = 0;
    for (uint32_t ii = 0; ii < sb->inst_count; ++ii) {
        const MirInst *in = &sb->insts[ii];
        if (in->is_ghost || in->op == MIR_OP_NOP || in->op == MIR_OP_END_LOAN ||
            in->op == MIR_OP_END_SCOPE) continue;
        if (in->op == MIR_OP_CONST_INT) continue;
        if ((in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP) &&
            (in->sub_op == MIR_BIN_ADD || in->sub_op == MIR_BIN_SUB) &&
            in->has_src_path && in->src_path.proj_count == 0 &&
            in->src_path.root_local == iv &&
            in->has_src2_path && in->src2_path.proj_count == 0) {
            uint32_t c_lid = in->src2_path.root_local;
            int found_c = 0;
            int64_t raw_c = 0;
            for (int k = (int)ii - 1; k >= 0; --k) {
                if (sb->insts[k].op == MIR_OP_CONST_INT && !sb->insts[k].has_int_imm_hi && sb->insts[k].dst_local == c_lid) {
                    raw_c = sb->insts[k].int_imm;
                    found_c = 1;
                    break;
                }
            }
            if (!found_c || raw_c == 0 || raw_c == INT64_MIN) return 0;
            step_c = (in->sub_op == MIR_BIN_SUB) ? -raw_c : raw_c;
            if (expect_asc && step_c <= 0) return 0;
            if (!expect_asc && step_c >= 0) return 0;
            step_res_local = in->dst_local;
            continue;
        }
        if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
            in->has_dst_path && in->dst_path.proj_count == 0 &&
            in->dst_path.root_local == iv &&
            in->has_src_path && in->src_path.proj_count == 0 &&
            in->src_path.root_local == step_res_local) {
            stored_iv = 1;
            continue;
        }
        if ((in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE) &&
            in->dst_local == iv && in->has_src_path && in->src_path.proj_count == 0 &&
            in->src_path.root_local == step_res_local) {
            stored_iv = 1;
            continue;
        }
        return 0;
    }
    if (!stored_iv || step_c == 0) return 0;

    for (uint32_t bi = 0; bi < nb; ++bi) {
        if (!lp->in_loop[bi] || bi == hdr_bb || bi == step_bb) continue;
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            if (!blk->insts[ii].is_ghost && inst_writes_local(&blk->insts[ii], iv))
                return 0;
        }
    }
    /* Reject if hi_local is mutated in loop body (unless freshly defined as const in hdr_bb). */
    int hi_written_in_body = 0;
    for (uint32_t bi = 0; bi < nb; ++bi) {
        if (!lp->in_loop[bi] || bi == hdr_bb) continue;
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
            if (!fn->blocks[bi].insts[ii].is_ghost && inst_writes_local(&fn->blocks[bi].insts[ii], hi_local))
                hi_written_in_body = 1;
        }
    }
    if (hi_written_in_body) {
        int hi_is_hdr_const = (hi_slice_src == hi_local);
        for (uint32_t ii = 0; ii < hb->inst_count && !hi_is_hdr_const; ++ii) {
            if (hb->insts[ii].op == MIR_OP_CONST_INT && hb->insts[ii].dst_local == hi_local) {
                hi_is_hdr_const = 1;
                break;
            }
        }
        if (!hi_is_hdr_const) return 0;
    }

    lp->step_bb = step_bb;
    lp->body_bb = body_bb;
    lp->exit_bb = exit_bb;
    lp->iv_local = iv;
    lp->hi_local = hi_local;
    lp->cmp_op = cmp_op;
    lp->step_const = step_c;
    lp->mod_locals[iv] = 1;
    return 1;
}

int parse_decreases_tuple(Arena *arena, const MirModule *mod, const char *expr,
                                 const DxVar *vars, uint32_t var_count,
                                 DecTuple *out, char *err_buf, size_t err_cap) {
    memset(out, 0, sizeof(*out));
    if (!expr || !*expr) return 1;
    const char **parts = NULL;
    uint32_t pcnt = 0, pcap = 0;
    const char *p = expr;
    int depth = 0;
    const char *start = p;
    while (1) {
        if (*p == '(') depth++;
        else if (*p == ')') depth--;
        if ((*p == ',' && depth == 0) || *p == '\0') {
            const char *s = start, *e = p;
            while (s < e && isspace((unsigned char)*s)) s++;
            while (e > s && isspace((unsigned char)e[-1])) e--;
            if (s == e) {
                free(parts);
                snprintf(err_buf, err_cap, "empty component in @decreases(...)");
                return 0;
            }
            char *piece = arena_alloc(arena, (size_t)(e - s) + 1);
            memcpy(piece, s, (size_t)(e - s));
            piece[e - s] = '\0';
            if (pcnt == pcap) {
                uint32_t nc = pcap ? pcap * 2 : 4;
                const char **np = realloc(parts, sizeof(*np) * nc);
                if (!np) abort();
                parts = np; pcap = nc;
            }
            parts[pcnt++] = piece;
            if (*p == '\0') break;
            start = p + 1;
        }
        p++;
    }
    if (depth != 0) {
        free(parts);
        snprintf(err_buf, err_cap, "unbalanced parentheses in @decreases(...)");
        return 0;
    }
    out->nodes = arena_alloc(arena, sizeof(*out->nodes) * pcnt);
    out->exprs = arena_alloc(arena, sizeof(*out->exprs) * pcnt);
    out->count = pcnt;
    for (uint32_t i = 0; i < pcnt; ++i) {
        int esc = 0;
        DxNode *dn = NULL;
        if (!dx_parse_and_check(arena, mod, parts[i], vars, var_count, 0, 0, 0,
                                &dn, NULL, &esc, err_buf, err_cap)) {
            free(parts);
            return 0;
        }
        if (dx_has_post(dn)) {
            free(parts);
            snprintf(err_buf, err_cap, "post(...) is not allowed in @decreases(...)");
            return 0;
        }
        if (dn->sort.kind != DX_SORT_BV && dn->sort.kind != DX_SORT_LIT_INT) {
            free(parts);
            snprintf(err_buf, err_cap, "@decreases(...) component must have an integer bit-vector type");
            return 0;
        }
        out->nodes[i] = dn;
        out->exprs[i] = parts[i];
    }
    free(parts);
    return 1;
}

const char *build_lex_lt_smt(Arena *arena, const char *const *next_smts,
                                    const char *const *cur_smts, uint32_t k) {
    if (k == 0) return "false";
    const char *res = fmt_arena(arena, "(bvslt %s %s)", next_smts[k - 1], cur_smts[k - 1]);
    for (int i = (int)k - 2; i >= 0; --i) {
        res = fmt_arena(arena, "(or (bvslt %s %s) (and (= %s %s) %s))",
                        next_smts[i], cur_smts[i], next_smts[i], cur_smts[i], res);
    }
    return res;
}

static int parse_loop_contract_exprs(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                     NaturalLoop *lp, int check_total,
                                     char *err_buf, size_t err_cap) {
    const MirBlock *hb = &fn->blocks[lp->hdr_bb];
    uint32_t lc = fn->local_count;
    uint32_t hdr_line = hb->term.line ? hb->term.line : fn->line;

    DxVar *lvars = arena_alloc(arena, sizeof(*lvars) * (lc + fn->param_count + 1));
    uint32_t *lids = arena_alloc(arena, sizeof(*lids) * (lc + fn->param_count + 1));
    uint32_t lcnt = 0;

    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        DxSort s;
        if (!contract_val_sort(fn->params[pi].type, &s)) continue;
        lvars[lcnt] = (DxVar){ .name = fn->params[pi].name, .sort = s, .mir_type = fn->params[pi].type };
        lids[lcnt] = fn->params[pi].local_id;
        lcnt++;
    }
    for (uint32_t li = 0; li < lc; ++li) {
        const MirLocal *loc = &fn->locals[li];
        if (loc->is_param || loc->is_temp || !loc->name || !loc->name[0]) continue;
        DxSort s;
        if (!contract_val_sort(loc->type, &s)) continue;
        int prev_idx = -1;
        for (uint32_t k = 0; k < lcnt; ++k) {
            if (!strcmp(lvars[k].name, loc->name)) { prev_idx = (int)k; break; }
        }
        if (prev_idx < 0) {
            lvars[lcnt] = (DxVar){ .name = loc->name, .sort = s, .mir_type = loc->type };
            lids[lcnt] = li;
            lcnt++;
        } else {
            /* Prefer local declared on or before hdr_line (closest enclosing scope). */
            int prev_line = fn->locals[lids[prev_idx]].decl_line;
            int cur_line = loc->decl_line;
            int prev_ok = (prev_line <= (int)hdr_line);
            int cur_ok = (cur_line <= (int)hdr_line);
            if ((cur_ok && !prev_ok) || (cur_ok && prev_ok && cur_line >= prev_line)) {
                lvars[prev_idx] = (DxVar){ .name = loc->name, .sort = s, .mir_type = loc->type };
                lids[prev_idx] = li;
            }
        }
    }

    lp->lvars = lvars;
    lp->lvar_local_ids = lids;
    lp->lvar_cnt = lcnt;
    if (!lp->inv_expr) lp->inv_expr = hb->loop_invariant_expr ? hb->loop_invariant_expr : "true";
    if (!lp->dec_expr) lp->dec_expr = hb->loop_decreases_expr;

    int esc = 0;
    if (!dx_parse_and_check(arena, mod, lp->inv_expr, lvars, lcnt, 0, 0, 1,
                            &lp->inv_node, NULL, &esc, err_buf, err_cap)) {
        return 0;
    }
    if (dx_has_post(lp->inv_node)) {
        snprintf(err_buf, err_cap, "post(...) is not allowed in loop @invariant(...)");
        return 0;
    }
    if (lp->dec_expr) {
        if (!parse_decreases_tuple(arena, mod, lp->dec_expr, lvars, lcnt,
                                   &lp->dec_tuple, err_buf, err_cap)) {
            return 0;
        }
    } else if (check_total && !lp->is_canon_total_ok) {
        snprintf(err_buf, err_cap,
                 "loop inside @total function requires @decreases(...) termination measure");
        return 0;
    }
    return 1;
}

/* Returns: 1 = OK, 0 = unsupported/irreducible loop, -1 = invalid @invariant/@decreases expr. */
int detect_natural_loops(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                int check_total, int allow_unmodeled_loops,
                                int refine, int *can_refine, NaturalLoop **loops_out, uint32_t *loop_cnt_out,
                                char *err_buf, size_t err_cap) {
    *loops_out = NULL;
    *loop_cnt_out = 0;
    uint32_t nb = fn->block_count;
    uint32_t lc = fn->local_count;
    if (nb == 0) return 1;

    /* 1. Compute reachable blocks from entry bb0. */
    unsigned char *reach = arena_alloc(arena, nb);
    memset(reach, 0, nb);
    uint32_t *q = arena_alloc(arena, sizeof(*q) * nb);
    uint32_t qh = 0, qt = 0;
    reach[0] = 1;
    q[qt++] = 0;
    while (qh < qt) {
        uint32_t b = q[qh++];
        const MirTerm *t = &fn->blocks[b].term;
        uint32_t succs[2]; uint32_t sc = 0;
        if (t->kind == MIR_TERM_BR && t->target < nb) succs[sc++] = t->target;
        else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < nb) succs[sc++] = t->target;
            if (t->else_target < nb && t->else_target != t->target) succs[sc++] = t->else_target;
        }
        for (uint32_t i = 0; i < sc; ++i) {
            if (!reach[succs[i]]) { reach[succs[i]] = 1; q[qt++] = succs[i]; }
        }
    }

    /* 2. Compute exact dominator matrix dom[b * nb + d] = (d dominates b). */
    unsigned char *dom = arena_alloc(arena, (size_t)nb * nb);
    memset(dom, 0, (size_t)nb * nb);
    dom[0 * nb + 0] = 1;
    for (uint32_t b = 1; b < nb; ++b) {
        if (!reach[b]) continue;
        for (uint32_t d = 0; d < nb; ++d) dom[b * nb + d] = reach[d];
    }
    int changed = 1;
    while (changed) {
        changed = 0;
        for (uint32_t b = 1; b < nb; ++b) {
            if (!reach[b]) continue;
            unsigned char new_d_init = 0;
            for (uint32_t d = 0; d < nb; ++d) {
                if (d == b) continue;
                unsigned char all_p = 1;
                int has_p = 0;
                for (uint32_t p = 0; p < nb; ++p) {
                    if (!reach[p]) continue;
                    const MirTerm *pt = &fn->blocks[p].term;
                    int edge = (pt->kind == MIR_TERM_BR && pt->target == b) ||
                               (pt->kind == MIR_TERM_COND_BR && (pt->target == b || pt->else_target == b));
                    if (!edge) continue;
                    has_p = 1;
                    if (!dom[p * nb + d]) { all_p = 0; break; }
                }
                unsigned char nv = (has_p && all_p) ? 1 : 0;
                if (dom[b * nb + d] != nv) { dom[b * nb + d] = nv; changed = 1; }
                (void)new_d_init;
            }
            if (!dom[b * nb + b]) { dom[b * nb + b] = 1; changed = 1; }
        }
    }

    /* 3. Collect all natural back-edges (u -> h where h dominates u), grouped by header h. */
    uint32_t *hdrs = nb ? arena_alloc(arena, sizeof(*hdrs) * nb) : NULL;
    uint32_t hdr_cnt = 0;
    for (uint32_t u = 0; u < nb; ++u) {
        if (!reach[u]) continue;
        const MirTerm *t = &fn->blocks[u].term;
        uint32_t succs[2]; uint32_t sc = 0;
        if (t->kind == MIR_TERM_BR && t->target < nb) succs[sc++] = t->target;
        else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < nb) succs[sc++] = t->target;
            if (t->else_target < nb && t->else_target != t->target) succs[sc++] = t->else_target;
        }
        for (uint32_t i = 0; i < sc; ++i) {
            uint32_t h = succs[i];
            if (dom[u * nb + h]) {
                int seen = 0;
                for (uint32_t k = 0; k < hdr_cnt; ++k)
                    if (hdrs[k] == h) { seen = 1; break; }
                if (!seen) hdrs[hdr_cnt++] = h;
            }
        }
    }
    if (hdr_cnt == 0) return 1;

    NaturalLoop *loops = arena_alloc(arena, sizeof(*loops) * hdr_cnt);
    memset(loops, 0, sizeof(*loops) * hdr_cnt);

    for (uint32_t li = 0; li < hdr_cnt; ++li) {
        uint32_t h = hdrs[li];
        NaturalLoop *lp = &loops[li];
        lp->hdr_bb = h;
        lp->in_loop = arena_alloc(arena, nb);
        memset(lp->in_loop, 0, nb);
        lp->in_loop[h] = 1;

        uint32_t *be_srcs = nb ? arena_alloc(arena, sizeof(*be_srcs) * nb) : NULL;
        uint32_t be_cnt = 0;
        qh = 0; qt = 0;
        for (uint32_t u = 0; u < nb; ++u) {
            if (!reach[u] || !dom[u * nb + h]) continue;
            const MirTerm *t = &fn->blocks[u].term;
            int back = (t->kind == MIR_TERM_BR && t->target == h) ||
                       (t->kind == MIR_TERM_COND_BR && (t->target == h || t->else_target == h));
            if (!back) continue;
            be_srcs[be_cnt++] = u;
            if (!lp->in_loop[u]) { lp->in_loop[u] = 1; q[qt++] = u; }
        }
        while (qh < qt) {
            uint32_t cur = q[qh++];
            for (uint32_t p = 0; p < nb; ++p) {
                if (!reach[p] || lp->in_loop[p]) continue;
                const MirTerm *pt = &fn->blocks[p].term;
                int reaches = (pt->kind == MIR_TERM_BR && pt->target == cur) ||
                              (pt->kind == MIR_TERM_COND_BR && (pt->target == cur || pt->else_target == cur));
                if (reaches) { lp->in_loop[p] = 1; q[qt++] = p; }
            }
        }

        /* Single-entry check (reducibility): no reachable block outside loop may jump to b != h inside loop. */
        for (uint32_t p = 0; p < nb; ++p) {
            if (!reach[p] || lp->in_loop[p]) continue;
            const MirTerm *pt = &fn->blocks[p].term;
            if (pt->kind == MIR_TERM_BR && pt->target < nb &&
                lp->in_loop[pt->target] && pt->target != h) return 0;
            if (pt->kind == MIR_TERM_COND_BR) {
                if (pt->target < nb && lp->in_loop[pt->target] && pt->target != h) return 0;
                if (pt->else_target < nb && lp->in_loop[pt->else_target] && pt->else_target != h) return 0;
            }
        }

        /* Collect all modified locals across the entire natural loop (including inner loops!). */
        lp->mod_locals = arena_alloc(arena, lc ? lc : 1);
        memset(lp->mod_locals, 0, lc ? lc : 1);
        for (uint32_t bi = 0; bi < nb; ++bi) {
            if (!lp->in_loop[bi]) continue;
            const MirBlock *blk = &fn->blocks[bi];
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                if (in->is_ghost) continue;
                record_inst_mod_locals(fn, in, lp->mod_locals);
                lp->writes_borrowed_range |= inst_may_write_borrowed_range(mod, fn, in);
            }
        }

        const char *additional_candidate = NULL;
        if (fn->blocks[h].loop_invariant_expr || fn->blocks[h].loop_decreases_expr) {
            lp->kind = LOOP_ANNOTATED;
            lp->is_canon_total_ok = try_classify_canonical_for(fn, lp, be_srcs, be_cnt);
            if (!parse_loop_contract_exprs(arena, mod, fn, lp, check_total, err_buf, err_cap))
                return -1;
        } else if (try_classify_canonical_for(fn, lp, be_srcs, be_cnt)) {
            lp->kind = LOOP_CANONICAL;
        } else if (mir_infer_counted_loop(arena, fn, h, lp->in_loop, &lp->inv_expr, &lp->dec_expr) ||
                   mir_infer_interval_loop(arena, fn, h, lp->in_loop, &lp->inv_expr, &lp->dec_expr,
                                           &additional_candidate)) {
            lp->kind = LOOP_ANNOTATED;
            if (!additional_candidate)
                additional_candidate = mir_loop_prefix_candidate(arena, fn, h, lp->in_loop);
            if (additional_candidate) {
                *can_refine = 1;
                if (refine)
                    lp->inv_expr = fmt_arena(arena, "(%s) && (%s)", lp->inv_expr, additional_candidate);
            }
            if (mod->explain_facts)
                fprintf(stderr, "loop candidates in %s bb%u: invariant %s, decreases %s\n",
                        fn->name, h, lp->inv_expr, lp->dec_expr);
            if (!parse_loop_contract_exprs(arena, mod, fn, lp, check_total, err_buf, err_cap))
                return -1;
        } else if (allow_unmodeled_loops) {
            lp->kind = LOOP_UNMODELED_CALLER;
        } else {
            return 0;
        }
    }

    *loops_out = loops;
    *loop_cnt_out = hdr_cnt;
    return 1;
}

/* =========================================================================
 * Per-Function Content-Addressed Merkle VC Cache (`.wky-cache/shards/`)
 * ========================================================================= */

int vc_mkdir_p(const char *path) {
    char tmp[1024];
    size_t len = strlen(path);
    if (len == 0 || len >= sizeof(tmp)) return 0;
    memcpy(tmp, path, len + 1);
    for (char *p = tmp + 1; *p; ++p) {
        if (*p == '/') {
            *p = '\0';
            if (mkdir(tmp, 0755) != 0 && errno != EEXIST) return 0;
            *p = '/';
        }
    }
    if (mkdir(tmp, 0755) != 0 && errno != EEXIST) return 0;
    return 1;
}

static int cmp_cstr_ptr(const void *a, const void *b) {
    const char *sa = *(const char *const *)a;
    const char *sb = *(const char *const *)b;
    return strcmp(sa ? sa : "", sb ? sb : "");
}

static void collect_structs_from_type(const MirModule *mod, const MirType *t,
                                      StrVec *names, uint32_t depth) {
    if (!t || depth > 64) return;
    if (t->kind == MIR_TY_STRUCT && t->name) {
        if (strvec_contains(names, t->name)) return;
        strvec_push_unique(names, t->name);
        const MirStruct *s = mir_find_struct(mod, t->name);
        if (s) {
            for (uint32_t fi = 0; fi < s->field_count; ++fi)
                collect_structs_from_type(mod, s->fields[fi].type, names, depth + 1);
        }
        return;
    }
    if (t->inner) collect_structs_from_type(mod, t->inner, names, depth + 1);
    if (t->error) collect_structs_from_type(mod, t->error, names, depth + 1);
}

static void collect_spec_refs_in_expr(Arena *arena, const MirModule *mod, const char *expr,
                                      StrVec *spec_fns) {
    if (!expr) return;
    const char *p = expr;
    while (*p) {
        if (isalpha((unsigned char)*p) || *p == '_') {
            const char *s = p;
            while (*p && (isalnum((unsigned char)*p) || *p == '_')) p++;
            size_t len = (size_t)(p - s);
            const char *q = p;
            while (*q == ' ' || *q == '\t') q++;
            if (*q == '(' && len > 0) {
                char *nm = arena_alloc(arena, len + 1);
                memcpy(nm, s, len);
                nm[len] = '\0';
                const MirFunc *sf = mir_find_func(mod, nm);
                if (sf) strvec_push_unique(spec_fns, sf->name);
            }
        } else {
            p++;
        }
    }
}

/* Compute canonical ABI identity for VC cache & manifest binding. */
const char *vc_host_abi_id(const MirModule *mod) {
    if (mod && mod->target_abi && mod->target_abi[0]) return mod->target_abi;
#if defined(__aarch64__) || defined(_M_ARM64)
#  define WKY_ARCH_TAG "arm64"
#elif defined(__x86_64__) || defined(_M_X64)
#  define WKY_ARCH_TAG "x86_64"
#else
#  define WKY_ARCH_TAG "other"
#endif
#if defined(__APPLE__)
#  define WKY_OS_TAG "darwin"
#elif defined(__linux__)
#  define WKY_OS_TAG "linux"
#else
#  define WKY_OS_TAG "other"
#endif
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
#  define WKY_END_TAG "be"
#else
#  define WKY_END_TAG "le"
#endif
    return WKY_ARCH_TAG "-" WKY_OS_TAG "-lp64-" WKY_END_TAG;
#undef WKY_ARCH_TAG
#undef WKY_OS_TAG
#undef WKY_END_TAG
}

/* Compute per-function Merkle VC cache key:
 *   SHA-256( header[checker_ver, edition, abi, mode, solver, draft, verify_all, strict_cert,
 *                   forbid_entry_traps, bounds_mode, pkg, is_spec, is_proof_only,
 *                   eff_no_abort, eff_total, in_rec, fn_taint, fn_eff, cpc_sig, cpc_tree]
 *          + fn normalized MIR body (no line/col, no proof_flags)
 *          + sorted direct callee SIGNATURES & CONTRACTS ONLY (NEVER opaque callee bodies!)
 *          + full bodies ONLY for transparent `@fuel(N)` callees & referenced spec/logical_size fns
 *          + sorted transitively referenced MirStruct definitions (fields, @inv, @align)
 *          + sorted SCC peer signatures & contracts ) */
void compute_func_vc_key(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                const ContractCallGraph *cg, int fn_idx,
                                int eff_no_abort, int eff_total, int in_rec_cycle,
                                char out_hex[65]) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) { memset(out_hex, '0', 64); out_hex[64] = '\0'; return; }

    const char *mode_s = mod->strict_cert ? "cvc5_cpc_ethos" : "z3_qfbv";
    const char *solver_s = mod->strict_cert ? "cvc5-1.5.0+ethos-0.3.0" : "z3-bv";
    int is_draft = (mod->draft_mode || fn->assurance.is_draft) ? 1 : 0;
    uint32_t fn_taint = mir_func_taint_mask(mod, fn);
    uint32_t fn_eff = mir_func_effect_mask(mod, fn);
    fprintf(f,
            "wky_vc_key v5\nchecker_ver=%u\nedition=%s\nabi=%s\nmode=%s\nsolver=%s\n"
            "draft=%d\nverify_all=%d\nstrict_cert=%d\nforbid_entry_traps=%d\n"
            "pkg=%s\nis_spec_pkg=%d\nis_proof_only=%d\n"
            "eff_no_abort=%d\neff_total=%d\nin_rec=%d\nbounds_mode=%d\n"
            "fn_taint=0x%x\nfn_eff=0x%x\ncpc_sig=%s\ncpc_tree=%s\n",
            WKY_MIR_CHECKER_VERSION, WKY_SEMANTIC_EDITION, vc_host_abi_id(mod),
            mode_s, solver_s, is_draft, mod->verify_all ? 1 : 0, mod->strict_cert ? 1 : 0,
            mod->forbid_entry_traps ? 1 : 0,
            mod->package_name ? mod->package_name : "",
            mod->is_spec_package ? 1 : 0, mod->is_proof_only ? 1 : 0,
            eff_no_abort, eff_total, in_rec_cycle, mod->bounds_check_mode,
            fn_taint, fn_eff,
            WKY_CPC_SIG_SHA256, WKY_CPC_TREE_SHA256);
    if (in_rec_cycle)
        fprintf(f, "lean_termination=%s\n", fn->lean_term_proved ? fn->proof_digest : "none");

    /* 1. Function's own normalized MIR body (line/col stripped by mir_print_func). */
    char *fbody = mir_print_func(arena, fn);
    fprintf(f, "---FN_BODY---\n%s", fbody);

    /* 2. Dynamic callee, spec-body, struct, and SCC-peer sets (zero silent truncation). */
    StrVec callees = {0}, spec_bodies = {0}, structs = {0}, scc_peers = {0};

    for (uint32_t pi = 0; pi < fn->param_count; ++pi)
        collect_structs_from_type(mod, fn->params[pi].type, &structs, 0);
    collect_structs_from_type(mod, fn->ret_type, &structs, 0);
    for (uint32_t li = 0; li < fn->local_count; ++li)
        collect_structs_from_type(mod, fn->locals[li].type, &structs, 0);

    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_CALL && in->callee_name)
                strvec_push_unique(&callees, in->callee_name);
        }
    }
    if (cg && fn_idx >= 0 && (uint32_t)fn_idx < cg->nf) {
        uint32_t cid = cg->scc_id[fn_idx];
        if (cg->scc_size[cid] > 1 || cg->self_loop[fn_idx]) {
            for (uint32_t u = 0; u < cg->nf; ++u) {
                if (cg->scc_id[u] == cid && u != (uint32_t)fn_idx)
                    strvec_push_unique(&scc_peers, cg->fns[u]->name);
            }
        }
    }
    if (callees.count > 1) qsort(callees.items, callees.count, sizeof(callees.items[0]), cmp_cstr_ptr);
    fprintf(f, "---CALLEE_SIGS---\n");
    for (uint32_t k = 0; k < callees.count; ++k) {
        const MirFunc *cf = mir_find_func(mod, callees.items[k]);
        if (cf) {
            char *csig = mir_print_func_sig(arena, cf);
            fputs(csig, f);
            if (cf->inferred_summary && cf->inferred_summary->verified_under_req) {
                fprintf(f, "inferred_req=%s\ninferred_ens=%s\n",
                        cf->inferred_summary->inferred_req ? cf->inferred_summary->inferred_req : "",
                        cf->inferred_summary->inferred_ens ? cf->inferred_summary->inferred_ens : "");
            }
            for (uint32_t pi = 0; pi < cf->param_count; ++pi)
                collect_structs_from_type(mod, cf->params[pi].type, &structs, 0);
            collect_structs_from_type(mod, cf->ret_type, &structs, 0);
            if (cf->assurance.fuel > 0)
                strvec_push_unique(&spec_bodies, cf->name);
        } else {
            fprintf(f, "extern_missing %s\n", callees.items[k]);
        }
    }
    if (scc_peers.count > 0) {
        if (scc_peers.count > 1) qsort(scc_peers.items, scc_peers.count, sizeof(scc_peers.items[0]), cmp_cstr_ptr);
        fprintf(f, "---SCC_PEERS---\n");
        for (uint32_t k = 0; k < scc_peers.count; ++k) {
            const MirFunc *pf = mir_find_func(mod, scc_peers.items[k]);
            if (pf) fputs(mir_print_func_sig(arena, pf), f);
        }
    }

    collect_spec_refs_in_expr(arena, mod, fn->requires_expr, &spec_bodies);
    collect_spec_refs_in_expr(arena, mod, fn->ensures_expr, &spec_bodies);
    collect_spec_refs_in_expr(arena, mod, fn->ensures_ok_expr, &spec_bodies);
    collect_spec_refs_in_expr(arena, mod, fn->ensures_err_expr, &spec_bodies);
    collect_spec_refs_in_expr(arena, mod, fn->unique_mod_expr, &spec_bodies);
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        collect_spec_refs_in_expr(arena, mod, fn->blocks[bi].loop_invariant_expr, &spec_bodies);
        collect_spec_refs_in_expr(arena, mod, fn->blocks[bi].loop_decreases_expr, &spec_bodies);
    }
    if (fn->assurance.logical_size_fn) {
        const MirFunc *lf = mir_find_func(mod, fn->assurance.logical_size_fn);
        fprintf(f, "---LOGICAL_SIZE---\n");
        if (lf) fputs(mir_print_func(arena, lf), f);
        else fprintf(f, "missing %s\n", fn->assurance.logical_size_fn);
    }
    for (const MirGlobal *g = mod->globals; g; g = g->next) {
        if (mir_type_has_inv(mod, g->type))
            collect_structs_from_type(mod, g->type, &structs, 0);
    }
    for (uint32_t k = 0; k < structs.count; ++k) {
        const MirStruct *s = mir_find_struct(mod, structs.items[k]);
        if (s && s->inv_expr)
            collect_spec_refs_in_expr(arena, mod, s->inv_expr, &spec_bodies);
    }
    if (spec_bodies.count > 0) {
        for (uint32_t k = 0; k < spec_bodies.count; ++k) {
            const MirFunc *sf = mir_find_func(mod, spec_bodies.items[k]);
            if (!sf) continue;
            for (uint32_t bi = 0; bi < sf->block_count; ++bi) {
                for (uint32_t ii = 0; ii < sf->blocks[bi].inst_count; ++ii) {
                    const MirInst *in = &sf->blocks[bi].insts[ii];
                    if (in->op == MIR_OP_CALL && in->callee_name) {
                        const MirFunc *sub = mir_find_func(mod, in->callee_name);
                        if (sub && (sub->assurance.is_spec_fn || sub->assurance.is_math_fn))
                            strvec_push_unique(&spec_bodies, sub->name);
                    }
                }
            }
        }
        if (spec_bodies.count > 1) qsort(spec_bodies.items, spec_bodies.count, sizeof(spec_bodies.items[0]), cmp_cstr_ptr);
        fprintf(f, "---SPEC_FN_BODIES---\n");
        for (uint32_t k = 0; k < spec_bodies.count; ++k) {
            const MirFunc *sf = mir_find_func(mod, spec_bodies.items[k]);
            if (sf) fputs(mir_print_func(arena, sf), f);
        }
    }

    /* Include global structs carrying @inv referenced by this function. */
    if (structs.count > 1) qsort(structs.items, structs.count, sizeof(structs.items[0]), cmp_cstr_ptr);
    fprintf(f, "---STRUCTS---\n");
    for (uint32_t k = 0; k < structs.count; ++k) {
        const MirStruct *s = mir_find_struct(mod, structs.items[k]);
        if (s) fputs(mir_print_struct(arena, s), f);
    }
    /* Include refinement type predicates referenced by this function or its callees. */
    fprintf(f, "---REFINEMENTS---\n");
    for (const MirRefinement *rf = mod->refinements; rf; rf = rf->next) {
        int used = (fn->ret_refinement && !strcmp(fn->ret_refinement, rf->name));
        for (uint32_t li = 0; li < fn->local_count && !used; ++li)
            if (fn->locals[li].refinement_name && !strcmp(fn->locals[li].refinement_name, rf->name)) used = 1;
        for (uint32_t k = 0; k < callees.count && !used; ++k) {
            const MirFunc *cf = mir_find_func(mod, callees.items[k]);
            if (!cf) continue;
            if (cf->ret_refinement && !strcmp(cf->ret_refinement, rf->name)) used = 1;
            for (uint32_t pi = 0; pi < cf->param_count && !used; ++pi)
                if (cf->params[pi].refinement_name && !strcmp(cf->params[pi].refinement_name, rf->name)) used = 1;
        }
        if (used) fprintf(f, "ref %s %s\n", rf->name, rf->pred_expr);
    }

    strvec_free(&callees);
    strvec_free(&spec_bodies);
    strvec_free(&structs);
    strvec_free(&scc_peers);
    fclose(f);
    still_sha256_hex((const unsigned char *)buf, sz, out_hex);
    free(buf);
}

uint32_t count_func_insts(const MirFunc *fn) {
    uint32_t n = 0;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) n += fn->blocks[bi].inst_count;
    return n;
}

int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

int is_valid_hex64(const char *s) {
    if (!s || strlen(s) != 64) return 0;
    for (int i = 0; i < 64; ++i)
        if (hex_nibble(s[i]) < 0) return 0;
    return 1;
}

