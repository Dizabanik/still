#include "concurrency_check_internal.h"

static WkyConcStatus check_nonblocking_body(Arena *arena, const MirModule *mod,
                                            const MirFunc *fn, int is_wf, int require_lin,
                                            FnLockSummary *summaries, uint32_t sum_n,
                                            uint32_t depth, int *any_atomic_out, int *any_cas_loop_out,
                                            char *err_buf, size_t err_cap) {
    if (depth > 32) {
        snprintf(err_buf, err_cap,
                 "concurrency: @progress(%s) '%s' exceeds static call depth / recursive cycle",
                 is_wf ? "wait_free" : "lock_free", fn->name);
        return WKY_CONC_LOCK_FREE_VIOLATION;
    }
    if (fn->is_extern || !fn->block_count) {
        snprintf(err_buf, err_cap,
                 "concurrency: @progress(%s) cannot call unverified extern function '%s'",
                 is_wf ? "wait_free" : "lock_free", fn->name);
        return WKY_CONC_LOCK_FREE_VIOLATION;
    }
    const FnLockSummary *my_sum = find_summary(summaries, sum_n, fn->name);
    if (my_sum && my_sum->has_any_lock) {
        snprintf(err_buf, err_cap,
                 "concurrency: @progress(%s) function '%s' forbids locks (direct or transitive; anti-global-mutex)",
                 is_wf ? "wait_free" : "lock_free", fn->name);
        return WKY_CONC_LOCK_FREE_VIOLATION;
    }

    uint32_t bc = fn->block_count;
    int saw_linearize = 0;
    int saw_atomic_op = 0;
    int saw_atomic_store_or_cas = 0;
    int saw_cas_loop = 0;

    /* 1. Weak-memory ordering check (ARM64 / x86-TSO): forbid Relaxed atomic ops on
     *    synchronization/linearization primitives in lock_free/wait_free functions (and callees!). */
    for (uint32_t bi = 0; bi < bc; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_LINEARIZE) saw_linearize = 1;
            if (in->op == MIR_OP_ATOMIC_LOAD || in->op == MIR_OP_ATOMIC_STORE || in->op == MIR_OP_ATOMIC_CAS)
                saw_atomic_op = 1;
            if (in->op == MIR_OP_ATOMIC_STORE || in->op == MIR_OP_ATOMIC_CAS)
                saw_atomic_store_or_cas = 1;
            if (in->op == MIR_OP_ATOMIC_CAS && in->mem_order == WKY_ORD_RELAXED) {
                snprintf(err_buf, err_cap,
                         "concurrency: @progress(%s) '%s' (line %u) forbids Relaxed atomic CAS (weak-memory ARM64/TSO requires AcqRel or SeqCst)",
                         is_wf ? "wait_free" : "lock_free", fn->name, in->line);
                return WKY_CONC_WEAK_MEM_ORDER;
            }
            if (in->op == MIR_OP_ATOMIC_STORE && in->mem_order == WKY_ORD_RELAXED) {
                snprintf(err_buf, err_cap,
                         "concurrency: @progress(%s) '%s' (line %u) forbids Relaxed atomic store (requires Release or SeqCst)",
                         is_wf ? "wait_free" : "lock_free", fn->name, in->line);
                return WKY_CONC_WEAK_MEM_ORDER;
            }
            if (in->op == MIR_OP_ATOMIC_LOAD && in->mem_order == WKY_ORD_RELAXED) {
                snprintf(err_buf, err_cap,
                         "concurrency: @progress(%s) '%s' (line %u) forbids Relaxed atomic load (requires Acquire or SeqCst)",
                         is_wf ? "wait_free" : "lock_free", fn->name, in->line);
                return WKY_CONC_WEAK_MEM_ORDER;
            }
        }
    }

    if (require_lin && !saw_linearize) {
        snprintf(err_buf, err_cap,
                 "concurrency: @progress(%s) function '%s' must declare an explicit linearize() step",
                 is_wf ? "wait_free" : "lock_free", fn->name);
        return WKY_CONC_LOCK_FREE_VIOLATION;
    }
    /* Reject non-atomic writes to `mut` shared parameters anywhere in @progress(lock_free/wait_free)! */
    if (require_lin) {
        unsigned char *is_mut_param = arena_alloc(arena, fn->local_count ? fn->local_count : 1);
        memset(is_mut_param, 0, fn->local_count ? fn->local_count : 1);
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if (fn->params[pi].mode == MIR_MODE_MUT && fn->params[pi].local_id < fn->local_count)
                is_mut_param[fn->params[pi].local_id] = 1;
        }
        for (uint32_t bi = 0; bi < bc; ++bi) {
            for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
                const MirInst *in = &fn->blocks[bi].insts[ii];
                if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                    in->has_dst_path && in->dst_path.root_local < fn->local_count &&
                    is_mut_param[in->dst_path.root_local]) {
                    snprintf(err_buf, err_cap,
                             "concurrency: @progress(%s) '%s' (line %u) performs non-atomic write to shared `mut` parameter `%s` (data race / disguised unlock rejected)",
                             is_wf ? "wait_free" : "lock_free", fn->name, in->line,
                             fn->locals[in->dst_path.root_local].name);
                    return WKY_CONC_LOCK_FREE_VIOLATION;
                }
                if (in->op == MIR_OP_CALL && in->callee_name) {
                    const MirFunc *sub = mir_find_func(mod, in->callee_name);
                    for (uint32_t ai = 0; sub && ai < in->arg_count; ++ai) {
                        uint32_t rl = in->args[ai].path.root_local;
                        if (rl < fn->local_count && fn->locals[rl].is_global) {
                            snprintf(err_buf, err_cap,
                                     "concurrency: @progress(%s) '%s' (line %u) passes module global `%s` to helper '%s' (disguised global spinlock / hidden lock state rejected)",
                                     is_wf ? "wait_free" : "lock_free", fn->name, in->line,
                                     fn->locals[rl].name, in->callee_name);
                            return WKY_CONC_LOCK_FREE_VIOLATION;
                        }
                        if (rl < fn->local_count && is_mut_param[rl] &&
                            callee_writes_param_any(mod, sub, ai, 0)) {
                            snprintf(err_buf, err_cap,
                                     "concurrency: @progress(%s) '%s' (line %u) calls '%s' which writes shared `mut` parameter `%s` (transitive spinlock unlock / race rejected)",
                                     is_wf ? "wait_free" : "lock_free", fn->name, in->line,
                                     in->callee_name, fn->locals[rl].name);
                            return WKY_CONC_LOCK_FREE_VIOLATION;
                        }
                    }
                }
            }
        }
    }

    unsigned char *color = arena_alloc(arena, bc);
    memset(color, 0, bc);
    uint32_t be_src[64], be_dst[64], be_cnt = 0;
    cfg_find_back_edges(fn, 0, color, be_src, be_dst, &be_cnt, 64);

    if (is_wf && be_cnt > 0) {
        snprintf(err_buf, err_cap,
                 "concurrency: @progress(wait_free) function '%s' contains an unbounded loop/retry cycle",
                 fn->name);
        return WKY_CONC_LOCK_FREE_VIOLATION;
    }

    /* Recursively audit ALL transitive callees so an LLM cannot hide a spinloop or lock in a helper! */
    for (uint32_t bi = 0; bi < bc; ++bi) {
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
            const MirInst *in = &fn->blocks[bi].insts[ii];
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *callee = mir_find_func(mod, in->callee_name);
                if (!callee) {
                    snprintf(err_buf, err_cap,
                             "concurrency: @progress(%s) '%s' calls unknown/external helper '%s' (fail-closed)",
                             is_wf ? "wait_free" : "lock_free", fn->name, in->callee_name);
                    return WKY_CONC_LOCK_FREE_VIOLATION;
                }
                int sub_atom = 0, sub_cas_loop = 0;
                WkyConcStatus cst = check_nonblocking_body(arena, mod, callee, is_wf, 0,
                                                           summaries, sum_n, depth + 1,
                                                           &sub_atom, &sub_cas_loop, err_buf, err_cap);
                if (cst != WKY_CONC_OK) return cst;
                if (sub_atom) saw_atomic_op = 1;
                if (sub_cas_loop) saw_cas_loop = 1;
            }
        }
    }

    if (any_atomic_out) *any_atomic_out = saw_atomic_op;
    if (require_lin && !saw_atomic_op) {
        snprintf(err_buf, err_cap,
                 "concurrency: @progress(%s) function '%s' performs zero atomic operations (degenerate no-op rejected)",
                 is_wf ? "wait_free" : "lock_free", fn->name);
        return WKY_CONC_LOCK_FREE_VIOLATION;
    }

    if (is_wf) {
        if (any_cas_loop_out) *any_cas_loop_out = 0;
        return WKY_CONC_OK;
    }

    /* Reject loopless @progress(lock_free) bypasses on `mut` state or atomic_store/one-shot CAS!
     * (Defeats `atomic_load_acq + atomic_store_rel` lost-update races, bare store/load cheats,
     * and one-shot ignored CAS outside a retry loop.) */
    if (require_lin && be_cnt == 0 && !saw_cas_loop) {
        int has_mut_param = 0;
        for (uint32_t pi = 0; pi < fn->param_count; ++pi)
            if (fn->params[pi].mode == MIR_MODE_MUT) has_mut_param = 1;
        if (has_mut_param || saw_atomic_store_or_cas) {
            snprintf(err_buf, err_cap,
                     "concurrency: @progress(lock_free) '%s' mutates or accesses shared state without a CAS-retry loop (loopless atomic_load/store lost-update race or one-shot CAS rejected; use a CAS-retry loop or @progress(wait_free) for read-only loads)",
                     fn->name);
            return WKY_CONC_LOCK_FREE_VIOLATION;
        }
    }

    /* 2. @progress(lock_free): enforce Canonical Lock-Free CAS-Retry Form per loop header!
     *    Rules enforced for every natural loop headed by `hdr`:
     *      (a) Loop body must contain a valid ATOMIC_CAS whose expected value was freshly
     *          loaded from the SAME atomic target inside the loop.
     *      (b) EVERY back-edge (u -> hdr) MUST have executed that valid CAS along all paths
     *          from hdr (kills pre-CAS spin branches like `if ((v & 1) != 0) continue;`!).
     *      (c) Loop exit/retry branch must be guarded by that CAS result with winning polarity
     *          exiting the loop (and failing polarity retrying).
     *      (d) ZERO other writes (ATOMIC_STORE OR second ATOMIC_CAS, direct or via transitive
     *          callee) to `cas_target` anywhere in the function (kills both store-unlock AND
     *          CAS-unlock disguised spinlocks!). */
    unsigned char *hdr_done = arena_alloc(arena, bc);
    memset(hdr_done, 0, bc);
    unsigned char *in_loop = arena_alloc(arena, bc);
    unsigned char *tmp_loop = arena_alloc(arena, bc);
    for (uint32_t e = 0; e < be_cnt; ++e) {
        uint32_t hdr = be_dst[e];
        if (hdr_done[hdr]) continue;
        hdr_done[hdr] = 1;
        /* Union all natural-loop blocks for all back-edges targeting this header `hdr`. */
        memset(in_loop, 0, bc);
        for (uint32_t e2 = 0; e2 < be_cnt; ++e2) {
            if (be_dst[e2] != hdr) continue;
            collect_loop_blocks(fn, hdr, be_src[e2], tmp_loop);
            for (uint32_t b = 0; b < bc; ++b) in_loop[b] |= tmp_loop[b];
        }

        uint32_t lc = fn->local_count;
        uint32_t *loaded_from = arena_alloc(arena, sizeof(*loaded_from) * (lc ? lc : 1));
        for (uint32_t l = 0; l < lc; ++l) loaded_from[l] = MIR_NO_LOCAL;

        for (int pass = 0; pass < 3; ++pass) {
            for (uint32_t b = 0; b < bc; ++b) {
                if (!in_loop[b]) continue;
                for (uint32_t ii = 0; ii < fn->blocks[b].inst_count; ++ii) {
                    const MirInst *in = &fn->blocks[b].insts[ii];
                    if (in->op == MIR_OP_ATOMIC_LOAD && in->dst_local < lc && in->has_src_path) {
                        loaded_from[in->dst_local] = in->src_path.root_local;
                    } else if ((in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE || in->op == MIR_OP_LOAD) &&
                               in->dst_local < lc && in->has_src_path && in->src_path.root_local < lc) {
                        if (loaded_from[in->src_path.root_local] != MIR_NO_LOCAL)
                            loaded_from[in->dst_local] = loaded_from[in->src_path.root_local];
                    } else if (in->op == MIR_OP_STORE && in->has_dst_path && in->has_src_path &&
                               in->dst_path.root_local < lc && in->src_path.root_local < lc) {
                        if (loaded_from[in->src_path.root_local] != MIR_NO_LOCAL)
                            loaded_from[in->dst_path.root_local] = loaded_from[in->src_path.root_local];
                    }
                }
            }
        }

        int found_valid_cas = 0;
        uint32_t cas_bb = 0, cas_ii = 0;
        uint32_t cas_target = MIR_NO_LOCAL;
        uint32_t cas_bool_local = MIR_NO_LOCAL;
        for (uint32_t b = 0; b < bc; ++b) {
            if (!in_loop[b]) continue;
            for (uint32_t ii = 0; ii < fn->blocks[b].inst_count; ++ii) {
                const MirInst *in = &fn->blocks[b].insts[ii];
                if (in->op == MIR_OP_ATOMIC_CAS && in->has_dst_path && in->has_src_path &&
                    in->src_path.root_local < lc) {
                    if (in->has_src2_path && in->src2_path.root_local < lc &&
                        (in->src_path.root_local == in->src2_path.root_local ||
                         (loaded_from[in->src_path.root_local] != MIR_NO_LOCAL &&
                          loaded_from[in->src2_path.root_local] == loaded_from[in->src_path.root_local]))) {
                        snprintf(err_buf, err_cap,
                                 "concurrency: @progress(lock_free) '%s' (line %u) performs no-op CAS with expected == desired (degenerate CAS rejected)",
                                 fn->name, in->line);
                        return WKY_CONC_LOCK_FREE_VIOLATION;
                    }
                    uint32_t tgt = in->dst_path.root_local;
                    uint32_t exp_src = loaded_from[in->src_path.root_local];
                    if (exp_src == tgt && !found_valid_cas) {
                        found_valid_cas = 1;
                        cas_bb = b;
                        cas_ii = ii;
                        cas_target = tgt;
                        cas_bool_local = in->dst_local;
                    }
                }
            }
        }
        if (!found_valid_cas) {
            snprintf(err_buf, err_cap,
                     "concurrency: @progress(lock_free) '%s' loop lacks a CAS guarded by a fresh atomic_load of the same target (busy-wait or constant-CAS spinlock rejected)",
                     fn->name);
            return WKY_CONC_LOCK_FREE_VIOLATION;
        }
        saw_cas_loop = 1;

        int has_mut_param = 0;
        unsigned char *is_mut_p = arena_alloc(arena, lc ? lc : 1);
        memset(is_mut_p, 0, lc ? lc : 1);
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if (fn->params[pi].mode == MIR_MODE_MUT && fn->params[pi].local_id < lc) {
                is_mut_p[fn->params[pi].local_id] = 1;
                has_mut_param = 1;
            }
        }
        /* Reject fake CAS loops targeting a thread-private stack local (e.g. `u64 fake = 0`)
         * instead of a shared parameter! */
        if (cas_target >= lc || !fn->locals[cas_target].is_param ||
            (has_mut_param && !is_mut_p[cas_target])) {
            snprintf(err_buf, err_cap,
                     "concurrency: @progress(lock_free) '%s' CAS loop targets thread-private or non-mut local '%s' instead of shared parameter (fake-local CAS bypass rejected)",
                     fn->name, cas_target < lc ? fn->locals[cas_target].name : "?");
            return WKY_CONC_LOCK_FREE_VIOLATION;
        }

        /* (a2) Pre-loop entry reachability check: reject dead/skipped CAS loops where
         *      the loop header immediately exits on entry (e.g. `bool done = true; while (!done)`). */
        {
            unsigned char *has_c = arena_alloc(arena, lc ? lc : 1);
            int64_t *val_c = arena_alloc(arena, sizeof(*val_c) * (lc ? lc : 1));
            memset(has_c, 0, lc ? lc : 1);
            memset(val_c, 0, sizeof(*val_c) * (lc ? lc : 1));
            /* Forward evaluate pre-loop blocks from entry (0) to hdr along straight-line / single-entry prefix. */
            unsigned char *pre_vis = arena_alloc(arena, bc);
            memset(pre_vis, 0, bc);
            uint32_t cur = 0;
            for (uint32_t step = 0; step < bc && cur < bc && !pre_vis[cur]; ++step) {
                pre_vis[cur] = 1;
                for (uint32_t ii = 0; ii < fn->blocks[cur].inst_count; ++ii) {
                    const MirInst *in = &fn->blocks[cur].insts[ii];
                    if ((in->op == MIR_OP_CONST_INT || in->op == MIR_OP_CONST_BOOL) && in->dst_local < lc) {
                        has_c[in->dst_local] = 1;
                        val_c[in->dst_local] = in->int_imm;
                    } else if ((in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE || in->op == MIR_OP_LOAD ||
                                in->op == MIR_OP_CAST) && in->dst_local < lc && in->has_src_path &&
                               in->src_path.root_local < lc && in->src_path.proj_count == 0) {
                        has_c[in->dst_local] = has_c[in->src_path.root_local];
                        val_c[in->dst_local] = val_c[in->src_path.root_local];
                    } else if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                               in->has_dst_path && in->dst_path.proj_count == 0 &&
                               in->dst_path.root_local < lc && in->has_src_path &&
                               in->src_path.proj_count == 0 && in->src_path.root_local < lc) {
                        has_c[in->dst_path.root_local] = has_c[in->src_path.root_local];
                        val_c[in->dst_path.root_local] = val_c[in->src_path.root_local];
                    } else if ((in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP) &&
                               in->dst_local < lc &&
                               in->has_src_path && in->src_path.proj_count == 0 && in->src_path.root_local < lc &&
                               in->has_src2_path && in->src2_path.proj_count == 0 && in->src2_path.root_local < lc &&
                               has_c[in->src_path.root_local] && has_c[in->src2_path.root_local]) {
                        int64_t a = val_c[in->src_path.root_local], b2 = val_c[in->src2_path.root_local];
                        int64_t r = 0; int ok_b = 1;
                        switch (in->sub_op) {
                        case MIR_BIN_ADD: r = (int64_t)((uint64_t)a + (uint64_t)b2); break;
                        case MIR_BIN_SUB: r = (int64_t)((uint64_t)a - (uint64_t)b2); break;
                        case MIR_BIN_AND: r = a & b2; break;
                        case MIR_BIN_OR:  r = a | b2; break;
                        case MIR_BIN_XOR: r = a ^ b2; break;
                        default: ok_b = 0; break;
                        }
                        has_c[in->dst_local] = (unsigned char)ok_b;
                        val_c[in->dst_local] = r;
                    } else if (in->op == MIR_OP_CMP && in->dst_local < lc &&
                               in->has_src_path && in->src_path.proj_count == 0 && in->src_path.root_local < lc &&
                               in->has_src2_path && in->src2_path.proj_count == 0 && in->src2_path.root_local < lc &&
                               has_c[in->src_path.root_local] && has_c[in->src2_path.root_local]) {
                        int64_t a = val_c[in->src_path.root_local], b2 = val_c[in->src2_path.root_local];
                        int64_t r = 0;
                        switch (in->sub_op) {
                        case MIR_CMP_EQ: r = (a == b2); break;
                        case MIR_CMP_NE: r = (a != b2); break;
                        case MIR_CMP_LT: r = (a < b2); break;
                        case MIR_CMP_LE: r = (a <= b2); break;
                        case MIR_CMP_GT: r = (a > b2); break;
                        case MIR_CMP_GE: r = (a >= b2); break;
                        default: break;
                        }
                        has_c[in->dst_local] = 1;
                        val_c[in->dst_local] = r;
                    } else if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                        has_c[in->dst_local] = 0;
                    }
                }
                const MirTerm *t = &fn->blocks[cur].term;
                if (cur == hdr) {
                    if (t->kind == MIR_TERM_COND_BR && t->cond_local < lc && has_c[t->cond_local]) {
                        uint32_t taken = val_c[t->cond_local] ? t->target : t->else_target;
                        if (taken < bc && !in_loop[taken]) {
                            snprintf(err_buf, err_cap,
                                     "concurrency: @progress(lock_free) '%s' CAS loop is dead/skipped on entry (e.g. `bool done = true;` zero-atomic bypass rejected)",
                                     fn->name);
                            return WKY_CONC_LOCK_FREE_VIOLATION;
                        }
                    }
                    break;
                }
                if (t->kind == MIR_TERM_BR && t->target < bc) {
                    cur = t->target;
                } else if (t->kind == MIR_TERM_COND_BR && t->cond_local < lc && has_c[t->cond_local]) {
                    cur = val_c[t->cond_local] ? t->target : t->else_target;
                } else {
                    break;
                }
            }
        }

        /* (b) Forward must-execute-CAS dataflow across in_loop: EVERY back-edge -> hdr must execute CAS! */
        unsigned char *cd_reach = arena_alloc(arena, bc);
        unsigned char *cd_in = arena_alloc(arena, bc);
        memset(cd_reach, 0, bc);
        memset(cd_in, 0, bc);
        cd_reach[hdr] = 1;
        cd_in[hdr] = 0;
        int cd_changed = 1;
        for (uint32_t it = 0; it < bc * 4 + 8 && cd_changed; ++it) {
            cd_changed = 0;
            for (uint32_t b = 0; b < bc; ++b) {
                if (!in_loop[b] || !cd_reach[b]) continue;
                unsigned char cd = cd_in[b];
                if (b == cas_bb) cd = 1;
                const MirTerm *t = &fn->blocks[b].term;
                uint32_t succs[2] = { 0, 0 };
                uint32_t sc = 0;
                if (t->kind == MIR_TERM_BR && t->target < bc) succs[sc++] = t->target;
                else if (t->kind == MIR_TERM_COND_BR) {
                    if (t->target < bc) succs[sc++] = t->target;
                    if (t->else_target < bc) succs[sc++] = t->else_target;
                }
                for (uint32_t si = 0; si < sc; ++si) {
                    uint32_t v = succs[si];
                    if (!in_loop[v]) continue;
                    if (v == hdr) {
                        if (!cd) {
                            snprintf(err_buf, err_cap,
                                     "concurrency: @progress(lock_free) '%s' has a loop back-edge skipping the CAS (pre-CAS spin/bit-wait rejected)",
                                     fn->name);
                            return WKY_CONC_LOCK_FREE_VIOLATION;
                        }
                        continue;
                    }
                    if (!cd_reach[v]) {
                        cd_reach[v] = 1;
                        cd_in[v] = cd;
                        cd_changed = 1;
                    } else {
                        unsigned char ncd = (unsigned char)(cd_in[v] & cd);
                        if (ncd != cd_in[v]) { cd_in[v] = ncd; cd_changed = 1; }
                    }
                }
            }
        }

        /* (c) Track exact CAS success/failure polarity (+1 = CAS won, -1 = CAS failed) for exit/retry check. */
        signed char *cas_pol = arena_alloc(arena, lc ? lc : 1);
        unsigned char *is_zero = arena_alloc(arena, lc ? lc : 1);
        unsigned char *is_one = arena_alloc(arena, lc ? lc : 1);
        memset(cas_pol, 0, lc ? lc : 1);
        memset(is_zero, 0, lc ? lc : 1);
        memset(is_one, 0, lc ? lc : 1);
        if (cas_bool_local < lc) cas_pol[cas_bool_local] = 1;
        for (int pass = 0; pass < 4; ++pass) {
            for (uint32_t b = 0; b < bc; ++b) {
                if (!in_loop[b]) continue;
                for (uint32_t ii = 0; ii < fn->blocks[b].inst_count; ++ii) {
                    const MirInst *in = &fn->blocks[b].insts[ii];
                    if ((in->op == MIR_OP_CONST_INT || in->op == MIR_OP_CONST_BOOL) && in->dst_local < lc) {
                        if (in->int_imm == 0) is_zero[in->dst_local] = 1;
                        else if (in->int_imm == 1) is_one[in->dst_local] = 1;
                    } else if (in->op == MIR_OP_STORE && in->has_dst_path && in->has_src_path &&
                               in->dst_path.root_local < lc && in->src_path.root_local < lc &&
                               cas_pol[in->src_path.root_local] != 0) {
                        cas_pol[in->dst_path.root_local] = cas_pol[in->src_path.root_local];
                    } else if ((in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE || in->op == MIR_OP_LOAD ||
                                in->op == MIR_OP_CAST) && in->dst_local < lc &&
                               in->has_src_path && in->src_path.root_local < lc &&
                               cas_pol[in->src_path.root_local] != 0) {
                        cas_pol[in->dst_local] = cas_pol[in->src_path.root_local];
                    } else if (in->op == MIR_OP_CMP && in->dst_local < lc &&
                               in->has_src_path && in->has_src2_path &&
                               in->src_path.root_local < lc && in->src2_path.root_local < lc) {
                        uint32_t a = in->src_path.root_local, r = in->src2_path.root_local;
                        signed char pa = cas_pol[a], pr = cas_pol[r];
                        if (in->sub_op == MIR_CMP_EQ) {
                            if (pa != 0 && is_zero[r]) cas_pol[in->dst_local] = (signed char)(-pa);
                            else if (pr != 0 && is_zero[a]) cas_pol[in->dst_local] = (signed char)(-pr);
                            else if (pa != 0 && is_one[r]) cas_pol[in->dst_local] = pa;
                            else if (pr != 0 && is_one[a]) cas_pol[in->dst_local] = pr;
                        } else if (in->sub_op == MIR_CMP_NE) {
                            if (pa != 0 && is_zero[r]) cas_pol[in->dst_local] = pa;
                            else if (pr != 0 && is_zero[a]) cas_pol[in->dst_local] = pr;
                            else if (pa != 0 && is_one[r]) cas_pol[in->dst_local] = (signed char)(-pa);
                            else if (pr != 0 && is_one[a]) cas_pol[in->dst_local] = (signed char)(-pr);
                        }
                    }
                }
            }
        }
        /* Reject post-CAS spinlock flag overrides inside the loop body:
         * e.g. `if ((old & 1) != 0) { done = false; }` overwriting the CAS-result loop flag! */
        for (uint32_t b = 0; b < bc; ++b) {
            if (!in_loop[b]) continue;
            for (uint32_t ii = 0; ii < fn->blocks[b].inst_count; ++ii) {
                const MirInst *in = &fn->blocks[b].insts[ii];
                if (in->op == MIR_OP_STORE && in->has_dst_path && in->has_src_path &&
                    in->dst_path.root_local < lc && in->src_path.root_local < lc &&
                    cas_pol[in->dst_path.root_local] != 0 &&
                    cas_pol[in->src_path.root_local] == 0) {
                    snprintf(err_buf, err_cap,
                             "concurrency: @progress(lock_free) '%s' (line %u) overwrites CAS loop-exit flag `%s` with a non-CAS value (post-CAS spinlock override rejected)",
                             fn->name, in->line, fn->locals[in->dst_path.root_local].name);
                    return WKY_CONC_LOCK_FREE_VIOLATION;
                }
            }
        }

        int saw_valid_exit = 0;
        for (uint32_t b = 0; b < bc; ++b) {
            if (!in_loop[b]) continue;
            const MirTerm *t = &fn->blocks[b].term;
            if (t->kind == MIR_TERM_COND_BR) {
                int then_in = (t->target < bc && in_loop[t->target]);
                int else_in = (t->else_target < bc && in_loop[t->else_target]);
                if (then_in != else_in) {
                    signed char pol = (t->cond_local < lc) ? cas_pol[t->cond_local] : 0;
                    if (pol == 0) {
                        snprintf(err_buf, err_cap,
                                 "concurrency: @progress(lock_free) '%s' retries on a non-CAS condition (potential spinlock wait)",
                                 fn->name);
                        return WKY_CONC_LOCK_FREE_VIOLATION;
                    }
                    /* pol == +1 (CAS won) => then MUST exit (!then_in); pol == -1 (CAS failed) => else MUST exit (!else_in). */
                    int win_exits = (pol > 0) ? !then_in : !else_in;
                    if (!win_exits) {
                        snprintf(err_buf, err_cap,
                                 "concurrency: @progress(lock_free) '%s' loop does not exit on winning CAS",
                                 fn->name);
                        return WKY_CONC_LOCK_FREE_VIOLATION;
                    }
                    saw_valid_exit = 1;
                }
            }
        }
        if (!saw_valid_exit) {
            snprintf(err_buf, err_cap,
                     "concurrency: @progress(lock_free) '%s' CAS loop lacks a CAS-guarded exit branch",
                     fn->name);
            return WKY_CONC_LOCK_FREE_VIOLATION;
        }

        /* (d) Reject disguised spinlock unlock ANYWHERE in function or callees:
         *     NO atomic_store, NO second atomic_cas, AND NO plain non-atomic write to `cas_target`! */
        for (uint32_t b = 0; b < bc; ++b) {
            for (uint32_t ii = 0; ii < fn->blocks[b].inst_count; ++ii) {
                const MirInst *in = &fn->blocks[b].insts[ii];
                if (b == cas_bb && ii == cas_ii) continue;
                if ((in->op == MIR_OP_ATOMIC_STORE || in->op == MIR_OP_ATOMIC_CAS ||
                     in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                    in->has_dst_path && in->dst_path.root_local == cas_target) {
                    snprintf(err_buf, err_cap,
                             "concurrency: @progress(lock_free) '%s' (line %u) performs secondary %s on CAS target (disguised spinlock unlock rejected)",
                             fn->name, in->line,
                             in->op == MIR_OP_ATOMIC_CAS ? "atomic_cas" :
                             (in->op == MIR_OP_ATOMIC_STORE ? "atomic_store" : "non-atomic store"));
                    return WKY_CONC_LOCK_FREE_VIOLATION;
                }
                if (in->op == MIR_OP_CALL && in->callee_name) {
                    const MirFunc *sub = mir_find_func(mod, in->callee_name);
                    for (uint32_t ai = 0; sub && ai < in->arg_count; ++ai) {
                        if (in->args[ai].path.root_local == cas_target &&
                            callee_writes_param_any(mod, sub, ai, 0)) {
                            snprintf(err_buf, err_cap,
                                     "concurrency: @progress(lock_free) '%s' (line %u) calls '%s' which writes CAS target (transitive spinlock unlock rejected)",
                                     fn->name, in->line, in->callee_name);
                            return WKY_CONC_LOCK_FREE_VIOLATION;
                        }
                    }
                }
            }
        }

        /* (e) Semantic no-op & fixed-point CAS verification via SMT (`old + 0`, `old ^ 0`, `old | 1`). */
        {
            WkyConcStatus sp = check_cas_semantic_progress(arena, fn, in_loop, hdr, cas_bb, cas_ii,
                                                           cas_target, err_buf, err_cap);
            if (sp != WKY_CONC_OK) return sp;
        }
    }

    /* Reject ANY `atomic_store` inside @progress(lock_free) (either on a shared `mut`
     * parameter OR on a module global — kills lost-update races and disguised spinlock unlocks!). */
    {
        unsigned char *mp = arena_alloc(arena, fn->local_count ? fn->local_count : 1);
        memset(mp, 0, fn->local_count ? fn->local_count : 1);
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if (fn->params[pi].mode == MIR_MODE_MUT && fn->params[pi].local_id < fn->local_count)
                mp[fn->params[pi].local_id] = 1;
        }
        for (uint32_t b = 0; b < bc; ++b) {
            for (uint32_t ii = 0; ii < fn->blocks[b].inst_count; ++ii) {
                const MirInst *in = &fn->blocks[b].insts[ii];
                if (in->op == MIR_OP_ATOMIC_STORE && in->has_dst_path &&
                    in->dst_path.root_local < fn->local_count) {
                    if (mp[in->dst_path.root_local]) {
                        snprintf(err_buf, err_cap,
                                 "concurrency: @progress(lock_free) '%s' (line %u) performs atomic_store on shared mut parameter `%s` (lost-update race / unlocked write rejected)",
                                 fn->name, in->line, fn->locals[in->dst_path.root_local].name);
                        return WKY_CONC_LOCK_FREE_VIOLATION;
                    }
                    if (fn->locals[in->dst_path.root_local].is_global || !require_lin) {
                        snprintf(err_buf, err_cap,
                                 "concurrency: @progress(lock_free) '%s' (line %u) performs atomic_store on global/helper target `%s` (disguised spinlock unlock rejected)",
                                 fn->name, in->line, fn->locals[in->dst_path.root_local].name);
                        return WKY_CONC_LOCK_FREE_VIOLATION;
                    }
                }
            }
        }
    }
    if (any_cas_loop_out) *any_cas_loop_out = saw_cas_loop;
    return WKY_CONC_OK;
}

WkyConcStatus check_lock_and_wait_free(Arena *arena, const MirModule *mod,
                                              const MirFunc *fn,
                                              FnLockSummary *summaries, uint32_t sum_n,
                                              WkyConcReport *rep,
                                              char *err_buf, size_t err_cap) {
    WkyProgressClass pc = fn->assurance.progress_class;
    int is_wf = (pc == WKY_PROG_WAIT_FREE);
    int is_lf = (pc == WKY_PROG_LOCK_FREE);
    if (!is_wf && !is_lf) return WKY_CONC_OK;
    int any_atom = 0, any_cas_loop = 0;
    WkyConcStatus st = check_nonblocking_body(arena, mod, fn, is_wf, 1, summaries, sum_n, 0,
                                              &any_atom, &any_cas_loop, err_buf, err_cap);
    if (st != WKY_CONC_OK) return st;
    if (is_wf) rep->wait_free_funcs_checked++;
    else rep->lock_free_funcs_checked++;
    return WKY_CONC_OK;
}

/* --- Pass 4: @progress(sharded(K)) real MIR SSA SMT verifier (bounds + surjectivity + @align(64)) --- */
/* Parse Z3 `(get-model)` output: `(define-fun v_<name> () <sort> <val>)` */
int extract_z3_val(const char *ce_str, const char *var_name, DxSort sort,
                          char *smt_lit_out, size_t cap) {
    char pat[128];
    snprintf(pat, sizeof(pat), "(define-fun v_%s () ", var_name);
    const char *p = strstr(ce_str, pat);
    if (!p) {
        if (sort.kind == DX_SORT_BOOL) snprintf(smt_lit_out, cap, "false");
        else snprintf(smt_lit_out, cap, "(_ bv0 %u)", sort.width ? sort.width : 64u);
        return 1;
    }
    p += strlen(pat);
    while (*p && isspace((unsigned char)*p)) p++;
    /* Skip sort (`(_ BitVec N)` or `Bool`). */
    if (*p == '(') {
        int d = 0;
        while (*p) {
            if (*p == '(') d++;
            else if (*p == ')') { d--; if (d == 0) { p++; break; } }
            p++;
        }
    } else {
        while (*p && !isspace((unsigned char)*p)) p++;
    }
    while (*p && isspace((unsigned char)*p)) p++;
    /* Read literal (either `#x...`, `#b...`, `true`, `false`, or `(_ bvN W)`). */
    size_t i = 0;
    if (*p == '(') {
        int d = 0;
        while (*p && i + 1 < cap) {
            if (*p == '(') d++;
            else if (*p == ')') d--;
            smt_lit_out[i++] = *p++;
            if (d == 0) break;
        }
    } else {
        while (*p && *p != ')' && !isspace((unsigned char)*p) && i + 1 < cap)
            smt_lit_out[i++] = *p++;
    }
    smt_lit_out[i] = '\0';
    return i > 0;
}

/* Interprocedural anti-global-spinlock check for @progress(sharded(K)):
 * forbids direct or transitive loops, recursion, atomic CAS, or atomic operations
 * targeting module globals (catches `spin_lock()` / `spin_unlock()` global mutex wrappers). */
int sharded_forbidden_dfs(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                 const MirFunc **stack, uint32_t depth,
                                 char *why_buf, size_t why_cap) {
    if (!fn) return 0;
    for (uint32_t i = 0; i < depth; ++i) {
        if (stack[i] == fn) {
            snprintf(why_buf, why_cap, "recursive helper '%s' (disguised spinlock rejected)", fn->name);
            return 1;
        }
    }
    if (depth >= 16) {
        snprintf(why_buf, why_cap, "excessive call depth at '%s' (fail-closed)", fn->name);
        return 1;
    }
    stack[depth] = fn;
    uint32_t bc = fn->block_count;
    if (depth > 0 && bc > 0) {
        unsigned char *col = arena_alloc(arena, bc);
        memset(col, 0, bc);
        uint32_t bs[4], bd[4], bn = 0;
        cfg_find_back_edges(fn, 0, col, bs, bd, &bn, 4);
        if (bn > 0) {
            snprintf(why_buf, why_cap, "callee '%s' contains a loop (disguised global spinlock rejected)", fn->name);
            return 1;
        }
    }
    for (uint32_t b = 0; b < bc; ++b) {
        for (uint32_t ii = 0; ii < fn->blocks[b].inst_count; ++ii) {
            const MirInst *in = &fn->blocks[b].insts[ii];
            if (in->op == MIR_OP_ATOMIC_CAS) {
                snprintf(why_buf, why_cap, "'%s' (line %u) executes atomic_cas (disguised global spinlock rejected)",
                         fn->name, in->line);
                return 1;
            }
            if ((in->op == MIR_OP_ATOMIC_STORE || in->op == MIR_OP_ATOMIC_LOAD) &&
                ((in->has_dst_path && in->dst_path.root_local < fn->local_count &&
                  fn->locals[in->dst_path.root_local].is_global) ||
                 (in->has_src_path && in->src_path.root_local < fn->local_count &&
                  fn->locals[in->src_path.root_local].is_global))) {
                snprintf(why_buf, why_cap, "'%s' (line %u) accesses global atomic state (global lock/state forbidden in sharded boundary)",
                         fn->name, in->line);
                return 1;
            }
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *callee = mir_find_func(mod, in->callee_name);
                if (callee && sharded_forbidden_dfs(arena, mod, callee, stack, depth + 1, why_buf, why_cap))
                    return 1;
            }
        }
    }
    return 0;
}

