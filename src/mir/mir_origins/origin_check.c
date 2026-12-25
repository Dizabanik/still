#include "mir_origins_internal.h"

static int analyze_origins(const MirModule *m, const MirFunc *fn, MirDiagList *diags,
                            RawCapturePass *capture) {
    if (!fn->block_count) return 1;
    Arena work;
    arena_init(&work, 65536);
    uint32_t before = diags ? diags->count : 0;

    uint32_t bc = fn->block_count, lc = fn->local_count;
    uint32_t bytes = (lc + 7u) / 8u;
    if (!bytes) bytes = 1;

    unsigned char **live_in = NULL, **live_out = NULL;
    compute_live_out(&work, fn, &live_in, &live_out, bytes);

    OrigEnv entry;
    entry.local_count = lc;
    entry.ref_origin = arena_alloc(&work, sizeof(*entry.ref_origin) * (lc ? lc : 1));
    entry.elem_origin = arena_alloc(&work, sizeof(*entry.elem_origin) * (lc ? lc : 1));
    entry.suspended_by = arena_alloc(&work, sizeof(*entry.suspended_by) * (lc ? lc : 1));
    entry.ended_loans = arena_alloc(&work, lc ? lc : 1);
    entry.loan_line = arena_alloc(&work, sizeof(*entry.loan_line) * (lc ? lc : 1));
    entry.loan_col = arena_alloc(&work, sizeof(*entry.loan_col) * (lc ? lc : 1));
    if (lc) memset(entry.ended_loans, 0, lc);
    for (uint32_t i = 0; i < lc; ++i) {
        mir_origin_set_init(&entry.ref_origin[i]);
        mir_origin_set_init(&entry.elem_origin[i]);
        entry.suspended_by[i] = MIR_NO_LOCAL;
        entry.loan_line[i] = fn->locals[i].decl_line > 0 ? (uint32_t)fn->locals[i].decl_line : 0;
        entry.loan_col[i] = fn->locals[i].decl_col > 0 ? (uint32_t)fn->locals[i].decl_col : 1;
    }
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        const MirParam *p = &fn->params[pi];
        if (mir_type_is_view(m, p->type) ||
            (capture && capture->summary && carries_address(m, p->type))) {
            MirOrigin o = {
                .root_local = p->local_id,
                .access = (p->mode == MIR_MODE_MUT) ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                .path = mir_path_local(p->local_id)
            };
            mir_origin_set_add(&work, &entry.ref_origin[p->local_id], o);
        }
    }

    OrigEnv *in_env = arena_alloc(&work, sizeof(*in_env) * bc);
    unsigned char *reached = arena_alloc(&work, bc);
    memset(reached, 0, bc);
    in_env[0] = oenv_clone(&work, &entry);
    reached[0] = 1;

    uint32_t qcap = bc + 1;
    uint32_t *queue = arena_alloc(&work, sizeof(*queue) * qcap);
    unsigned char *queued = arena_alloc(&work, bc);
    memset(queued, 0, bc);
    uint32_t qh = 0, qt = 0;
    queue[qt++] = 0;
    queued[0] = 1;

    while (qh != qt) {
        uint32_t bi = queue[qh];
        qh = (qh + 1) % qcap;
        queued[bi] = 0;
        OrigEnv out = oenv_clone(&work, &in_env[bi]);
        transfer_origin_block(&work, m, fn, &fn->blocks[bi], &out, live_out[bi], bytes,
                              &entry, diags, capture, 0);
        const MirTerm *t = &fn->blocks[bi].term;
        uint32_t succs[2];
        uint32_t sc = 0;
        if (t->kind == MIR_TERM_BR && t->target < bc) succs[sc++] = t->target;
        else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < bc) succs[sc++] = t->target;
            if (t->else_target < bc) succs[sc++] = t->else_target;
        }
        for (uint32_t s = 0; s < sc; ++s) {
            uint32_t target = succs[s];
            OrigEnv edge = oenv_clone(&work, &out);
            int changed = !reached[target];
            if (changed) {
                in_env[target] = edge;
                reached[target] = 1;
            } else {
                changed = oenv_merge(&work, &in_env[target], &edge);
            }
            if (changed && !queued[target]) {
                queue[qt] = target;
                qt = (qt + 1) % qcap;
                queued[target] = 1;
            }
        }
    }

    for (uint32_t bi = 0; bi < bc; ++bi) {
        if (!reached[bi]) continue;
        OrigEnv out = oenv_clone(&work, &in_env[bi]);
        transfer_origin_block(&work, m, fn, &fn->blocks[bi], &out, live_out[bi], bytes,
                              &entry, diags, capture, 1);
    }

    arena_free(&work);
    return (diags ? diags->count : 0) == before;
}

int mir_check_origins(const MirModule *m, const MirFunc *fn, MirDiagList *diags) {
    return analyze_origins(m, fn, diags, NULL);
}

int mir_check_raw_captures(const MirModule *m, MirDiagList *diags) {
    Arena work;
    arena_init(&work, 4096);
    RawCapturePass pass = { .entries = arena_alloc(&work, m->func_count * sizeof(*pass.entries)) };
    for (const MirFunc *fn = m->funcs; fn; fn = fn->next) {
        if (fn->is_extern || !fn->block_count || !fn->param_count) continue;
        int seeded = 0;
        for (uint32_t a = 0; a < fn->param_count; ++a)
            seeded |= carries_address(m, fn->params[a].type);
        if (!seeded) continue;
        unsigned char *params = arena_alloc(&work, fn->param_count);
        memset(params, 0, fn->param_count);
        pass.entries[pass.count++] = (RawCapture){ .fn = fn, .captures = params };
    }
    do {
        pass.changed = 0;
        for (uint32_t i = 0; i < pass.count; ++i) {
            pass.summary = &pass.entries[i];
            analyze_origins(m, pass.summary->fn, NULL, &pass);
        }
    } while (pass.changed);
    pass.summary = NULL;

    int ok = 1;
    for (uint32_t i = 0; i < pass.count; ++i) {
        const RawCapture *effect = &pass.entries[i];
        const MirFunc *fn = effect->fn;
        if (!fn->is_nocapture) continue;
        for (uint32_t a = 0; a < fn->param_count; ++a) {
            if (!effect->captures[a] || !retains_origins(m, fn->params[a].type)) continue;
            char msg[256];
            const char *why = (effect->captures[a] & CAPTURE_RETAIN) ? "may retain" :
                              (effect->captures[a] & CAPTURE_RETURN) ? "may return" :
                              "calls a function with unknown capture behavior for";
            snprintf(msg, sizeof(msg), "nocapture contract failed: `%s` %s parameter `%s`", fn->name, why, fn->params[a].name);
            mir_diag_add_span(diags, MIR_ERR_ORIGIN_BOUNDARY, fn->line, fn->col, 0, 0, NULL, fn->name, msg, NULL);
            if (diags && diags->tail) diags->tail->file = fn->file;
            ok = 0;
        }
    }
    for (const MirFunc *fn = m->funcs; fn; fn = fn->next) {
        int check = 0;
        for (uint32_t b = 0; b < fn->block_count && !check; ++b) {
            for (uint32_t i = 0; i < fn->blocks[b].inst_count && !check; ++i) {
                const MirInst *in = &fn->blocks[b].insts[i];
                if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) && in->has_dst_path &&
                    in->dst_path.proj_count && fn->locals[in->dst_path.root_local].type->kind == MIR_TY_RAW_PTR) {
                    check = 1;
                    continue;
                }
                if (in->op != MIR_OP_CALL) continue;
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                const RawCapture *effect = find_capture(&pass, callee);
                check = copies_raw_memory(callee);
                for (uint32_t a = 0; effect && a < callee->param_count && !check; ++a)
                    check = effect->captures[a] & (CAPTURE_RETAIN | CAPTURE_RETURN);
            }
        }
        if (check) {
            MirDiagnostic *tail = diags ? diags->tail : NULL;
            if (!analyze_origins(m, fn, diags, &pass)) ok = 0;
            for (MirDiagnostic *d = diags ? (tail ? tail->next : diags->head) : NULL; d; d = d->next)
                d->file = fn->file;
        }
    }
    arena_free(&work);
    return ok;
}
