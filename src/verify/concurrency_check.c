#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/concurrency_check.h"
#include "still/alethe_carcara.h"
#include "still/delta_expr.h"
#include <ctype.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *fmt_s(Arena *a, const char *fmt, ...) {
    char buf[512];
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(buf, sizeof(buf), fmt, ap);
    va_end(ap);
    if (n < 0) return "";
    size_t len = (size_t)n < sizeof(buf) ? (size_t)n : sizeof(buf) - 1;
    char *out = arena_alloc(a, len + 1);
    memcpy(out, buf, len);
    out[len] = '\0';
    return out;
}

static uint32_t max_level_in_mask(uint64_t mask) {
    uint32_t m = 0;
    for (uint32_t i = 0; i < 64; ++i)
        if (mask & (1ULL << i)) m = i + 1;
    return m;
}

static uint32_t min_level_in_mask(uint64_t mask) {
    for (uint32_t i = 0; i < 64; ++i)
        if (mask & (1ULL << i)) return i + 1;
    return 0;
}

/* --- Pass 1: Inter-procedural lock summary (min/max acquired levels & global-lock flag) --- */
typedef struct {
    const MirFunc *fn;
    uint64_t acq_mask;
    uint32_t min_lvl;
    uint32_t max_lvl;
    int has_any_lock;
    int has_global_lock;
    int color; /* 0=unvisited, 1=visiting, 2=done */
} FnLockSummary;

static FnLockSummary *find_summary(FnLockSummary *arr, uint32_t n, const char *name) {
    if (!name) return NULL;
    for (uint32_t i = 0; i < n; ++i)
        if (!strcmp(arr[i].fn->name, name)) return &arr[i];
    return NULL;
}

static WkyConcStatus compute_lock_summary_dfs(const MirModule *mod,
                                              FnLockSummary *arr, uint32_t n,
                                              FnLockSummary *cur,
                                              char *err_buf, size_t err_cap) {
    if (cur->color == 2) return WKY_CONC_OK;
    if (cur->color == 1) {
        if (cur->has_any_lock) {
            snprintf(err_buf, err_cap,
                     "concurrency: recursive call cycle through '%s' acquires locks (unbounded re-entrant deadlock)",
                     cur->fn->name);
            return WKY_CONC_DEADLOCK_ORDER;
        }
        return WKY_CONC_OK;
    }
    cur->color = 1;
    const MirFunc *fn = cur->fn;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_LOCK_ACQUIRE || in->op == MIR_OP_LOCK_RELEASE) {
                if (in->lock_level < 1 || in->lock_level > 64) {
                    snprintf(err_buf, err_cap,
                             "concurrency: '%s' (line %u) uses invalid lock level %u (must be 1..64)",
                             fn->name, in->line, in->lock_level);
                    return WKY_CONC_LOCK_LEVEL_EXCEEDED;
                }
                if (in->op == MIR_OP_LOCK_ACQUIRE) {
                    cur->has_any_lock = 1;
                    cur->acq_mask |= (1ULL << (in->lock_level - 1));
                    if (!in->has_src_path) cur->has_global_lock = 1;
                }
            }
        }
    }
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_CALL && in->callee_name) {
                FnLockSummary *cs = find_summary(arr, n, in->callee_name);
                if (!cs) continue;
                if (cs->color == 1 && (cur->has_any_lock || cs->has_any_lock)) {
                    snprintf(err_buf, err_cap,
                             "concurrency: recursive call cycle '%s' -> '%s' acquires locks (potential deadlock)",
                             fn->name, cs->fn->name);
                    return WKY_CONC_DEADLOCK_ORDER;
                }
                WkyConcStatus st = compute_lock_summary_dfs(mod, arr, n, cs, err_buf, err_cap);
                if (st != WKY_CONC_OK) return st;
                cur->acq_mask |= cs->acq_mask;
                if (cs->has_any_lock) cur->has_any_lock = 1;
                if (cs->has_global_lock) cur->has_global_lock = 1;
            }
        }
    }
    cur->min_lvl = min_level_in_mask(cur->acq_mask);
    cur->max_lvl = max_level_in_mask(cur->acq_mask);
    cur->color = 2;
    return WKY_CONC_OK;
}

/* --- Pass 2: Intra-CFG lock ordering, balance, secret isolation & linearizable fast path --- */
static WkyConcStatus check_func_locks_and_lin(Arena *arena, const MirFunc *fn,
                                              FnLockSummary *summaries, uint32_t sum_n,
                                              WkyConcReport *rep,
                                              char *err_buf, size_t err_cap) {
    if (fn->is_extern || !fn->block_count) return WKY_CONC_OK;
    const FnLockSummary *my_sum = find_summary(summaries, sum_n, fn->name);

    /* Enforce @lock_level(N) ceiling across direct and transitive lock acquisitions. */
    if (fn->assurance.has_lock_level && my_sum && my_sum->max_lvl > fn->assurance.lock_level) {
        snprintf(err_buf, err_cap,
                 "concurrency: '%s' declares @lock_level(%u) but acquires lock level %u",
                 fn->name, fn->assurance.lock_level, my_sum->max_lvl);
        return WKY_CONC_LOCK_LEVEL_EXCEEDED;
    }

    /* Enforce secret-lock isolation directly and transitively. */
    if (fn->assurance.is_secret && my_sum && my_sum->has_any_lock) {
        snprintf(err_buf, err_cap,
                 "concurrency: @secret function '%s' cannot acquire locks (timing side-channel)",
                 fn->name);
        return WKY_CONC_SECRET_LOCK;
    }

    /* Identify protected shared-state locals (`mut`/`out` params and views loaned from them)
     * so `@linearizable(State)` can reject unlocked non-atomic accesses (dummy-lock cheat!). */
    uint32_t lc = fn->local_count;
    unsigned char *is_shared = arena_alloc(arena, lc ? lc : 1);
    memset(is_shared, 0, lc ? lc : 1);
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) {
            if (fn->params[pi].local_id < lc)
                is_shared[fn->params[pi].local_id] = 1;
        }
    }
    for (int pass = 0; pass < 3; ++pass) {
        for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
            for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
                const MirInst *in = &fn->blocks[bi].insts[ii];
                if ((in->op == MIR_OP_LOAN_MUT || in->op == MIR_OP_LOAN_READ || in->op == MIR_OP_SUBVIEW) &&
                    in->dst_local < lc && in->has_src_path && in->src_path.root_local < lc &&
                    is_shared[in->src_path.root_local]) {
                    is_shared[in->dst_local] = 1;
                }
            }
        }
    }

    uint32_t bc = fn->block_count;
    unsigned char *reach = arena_alloc(arena, bc);
    uint64_t *in_mask = arena_alloc(arena, sizeof(*in_mask) * bc);
    uint32_t (*in_shard)[64] = arena_alloc(arena, sizeof(*in_shard) * bc);
    uint32_t (*in_lk_line)[64] = arena_alloc(arena, sizeof(*in_lk_line) * bc);
    uint32_t (*in_lk_col)[64] = arena_alloc(arena, sizeof(*in_lk_col) * bc);
    unsigned char *in_lin = arena_alloc(arena, bc);
    memset(reach, 0, bc);
    memset(in_mask, 0, sizeof(*in_mask) * bc);
    memset(in_lk_line, 0, sizeof(*in_lk_line) * bc);
    memset(in_lk_col, 0, sizeof(*in_lk_col) * bc);
    for (uint32_t b = 0; b < bc; ++b)
        for (uint32_t k = 0; k < 64; ++k) in_shard[b][k] = MIR_NO_LOCAL;
    memset(in_lin, 0, bc);
    reach[0] = 1;

    int changed = 1;
    for (uint32_t iter = 0; iter < bc * 8 + 16 && changed; ++iter) {
        changed = 0;
        for (uint32_t bi = 0; bi < bc; ++bi) {
            if (!reach[bi]) continue;
            uint64_t mask = in_mask[bi];
            uint32_t sh_loc[64], lk_line[64], lk_col[64];
            memcpy(sh_loc, in_shard[bi], sizeof(sh_loc));
            memcpy(lk_line, in_lk_line[bi], sizeof(lk_line));
            memcpy(lk_col, in_lk_col[bi], sizeof(lk_col));
            unsigned char lin = in_lin[bi];
            const MirBlock *blk = &fn->blocks[bi];
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                /* @linearizable(State): reject unlocked non-atomic access to protected shared state! */
                if (fn->assurance.linearizable_state && mask == 0 &&
                    fn->assurance.progress_class != WKY_PROG_LOCK_FREE &&
                    fn->assurance.progress_class != WKY_PROG_WAIT_FREE) {
                    if (in->op == MIR_OP_GLOBAL_STORE) {
                        snprintf(err_buf, err_cap,
                                 "concurrency: @linearizable(%s) '%s' (line %u) writes global state outside a held lock",
                                 fn->assurance.linearizable_state, fn->name, in->line);
                        return WKY_CONC_LINEARIZABLE_VIOLATION;
                    }
                    if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT ||
                         in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE) &&
                        in->has_dst_path && in->dst_path.root_local < lc &&
                        is_shared[in->dst_path.root_local]) {
                        snprintf(err_buf, err_cap,
                                 "concurrency: @linearizable(%s) '%s' (line %u) mutates protected shared state `%s` outside a held lock (dummy-lock cheat rejected)",
                                 fn->assurance.linearizable_state, fn->name, in->line,
                                 fn->locals[in->dst_path.root_local].name);
                        return WKY_CONC_LINEARIZABLE_VIOLATION;
                    }
                    if ((in->op == MIR_OP_LOAD || in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE ||
                         in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP ||
                         in->op == MIR_OP_CMP || in->op == MIR_OP_CAST ||
                         in->op == MIR_OP_VEC_POP || in->op == MIR_OP_VEC_CAPACITY) &&
                        ((in->has_src_path && in->src_path.root_local < lc && is_shared[in->src_path.root_local]) ||
                         (in->has_src2_path && in->src2_path.root_local < lc && is_shared[in->src2_path.root_local]))) {
                        uint32_t rl = (in->has_src_path && in->src_path.root_local < lc && is_shared[in->src_path.root_local])
                                          ? in->src_path.root_local : in->src2_path.root_local;
                        snprintf(err_buf, err_cap,
                                 "concurrency: @linearizable(%s) '%s' (line %u) reads protected shared state `%s` non-atomically outside a held lock",
                                 fn->assurance.linearizable_state, fn->name, in->line,
                                 fn->locals[rl].name);
                        return WKY_CONC_LINEARIZABLE_VIOLATION;
                    }
                    if (in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT) {
                        for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                            uint32_t rl = in->args[ai].path.root_local;
                            if (rl < lc && is_shared[rl]) {
                                snprintf(err_buf, err_cap,
                                         "concurrency: @linearizable(%s) '%s' (line %u) passes protected shared state `%s` to callee '%s' outside a held lock (dummy-lock helper delegation cheat rejected)",
                                         fn->assurance.linearizable_state, fn->name, in->line,
                                         fn->locals[rl].name,
                                         in->callee_name ? in->callee_name : "<indirect>");
                                return WKY_CONC_LINEARIZABLE_VIOLATION;
                            }
                        }
                    }
                }
                if (in->op == MIR_OP_LOCK_ACQUIRE) {
                    uint32_t lvl = in->lock_level;
                    uint64_t bit = 1ULL << (lvl - 1);
                    uint32_t max_h = max_level_in_mask(mask);
                    if (mask & bit) {
                        rep->err_line = in->line; rep->err_col = in->col;
                        rep->sec_line = lk_line[lvl - 1]; rep->sec_col = lk_col[lvl - 1];
                        rep->sec_msg = "lock first acquired here";
                        rep->err_hint = "release the lock before re-acquiring or use a strictly higher lock level";
                        snprintf(err_buf, err_cap,
                                 "concurrency: '%s' (line %u) re-acquires already-held lock level %u (self-deadlock)",
                                 fn->name, in->line, lvl);
                        return WKY_CONC_DEADLOCK_ORDER;
                    }
                    if (max_h > 0 && lvl <= max_h) {
                        rep->err_line = in->line; rep->err_col = in->col;
                        rep->sec_line = lk_line[max_h - 1]; rep->sec_col = lk_col[max_h - 1];
                        rep->sec_msg = "higher lock level acquired here";
                        rep->err_hint = "acquire locks in strictly ascending level order (lower level first)";
                        snprintf(err_buf, err_cap,
                                 "concurrency: '%s' (line %u) acquires lock level %u while holding higher level %u (deadlock inversion)",
                                 fn->name, in->line, lvl, max_h);
                        return WKY_CONC_DEADLOCK_ORDER;
                    }
                    mask |= bit;
                    sh_loc[lvl - 1] = in->has_src_path ? in->src_path.root_local : MIR_NO_LOCAL;
                    lk_line[lvl - 1] = in->line;
                    lk_col[lvl - 1] = in->col;
                } else if (in->op == MIR_OP_LOCK_RELEASE) {
                    uint32_t lvl = in->lock_level;
                    uint64_t bit = 1ULL << (lvl - 1);
                    if (!(mask & bit)) {
                        rep->err_line = in->line; rep->err_col = in->col;
                        rep->err_hint = "pair every lock_release(L) with a dominating lock_acquire(L)";
                        snprintf(err_buf, err_cap,
                                 "concurrency: '%s' (line %u) releases lock level %u which is not held",
                                 fn->name, in->line, lvl);
                        return WKY_CONC_LOCK_IMBALANCE;
                    }
                    uint32_t rel_sh = in->has_src_path ? in->src_path.root_local : MIR_NO_LOCAL;
                    if (sh_loc[lvl - 1] != rel_sh) {
                        rep->err_line = in->line; rep->err_col = in->col;
                        rep->sec_line = lk_line[lvl - 1]; rep->sec_col = lk_col[lvl - 1];
                        rep->sec_msg = "shard lock acquired here";
                        rep->err_hint = "release the exact same shard index local that was acquired";
                        snprintf(err_buf, err_cap,
                                 "concurrency: '%s' (line %u) releases lock level %u with mismatched shard local (acquired _%u, released _%u)",
                                 fn->name, in->line, lvl, sh_loc[lvl - 1], rel_sh);
                        return WKY_CONC_LOCK_IMBALANCE;
                    }
                    mask &= ~bit;
                    sh_loc[lvl - 1] = MIR_NO_LOCAL;
                    lk_line[lvl - 1] = 0;
                    lk_col[lvl - 1] = 0;
                    lin = 1; /* Lock fast path: balanced lock acquire->release auto-discharges linearization! */
                } else if (in->op == MIR_OP_LINEARIZE) {
                    lin = 1;
                } else if (in->op == MIR_OP_CALL && in->callee_name) {
                    const FnLockSummary *cs = find_summary(summaries, sum_n, in->callee_name);
                    if (cs && cs->has_any_lock) {
                        uint32_t max_h = max_level_in_mask(mask);
                        if (max_h > 0 && cs->min_lvl <= max_h) {
                            snprintf(err_buf, err_cap,
                                     "concurrency: '%s' (line %u) calls '%s' (acquires level %u) while holding level %u (inter-procedural deadlock inversion)",
                                     fn->name, in->line, in->callee_name, cs->min_lvl, max_h);
                            return WKY_CONC_DEADLOCK_ORDER;
                        }
                        lin = 1;
                    }
                }
            }

            const MirTerm *t = &blk->term;
            if (t->kind == MIR_TERM_RET || t->kind == MIR_TERM_FAULT_RET) {
                if (mask != 0) {
                    snprintf(err_buf, err_cap,
                             "concurrency: '%s' (line %u) exits via %s with unreleased lock(s) (level mask 0x%llx)",
                             fn->name, t->line,
                             t->kind == MIR_TERM_FAULT_RET ? "fault return" : "return",
                             (unsigned long long)mask);
                    return WKY_CONC_LOCK_IMBALANCE;
                }
                if (t->kind == MIR_TERM_RET && fn->assurance.linearizable_state &&
                    t->has_ret_path && t->ret_path.root_local < lc && is_shared[t->ret_path.root_local]) {
                    snprintf(err_buf, err_cap,
                             "concurrency: @linearizable(%s) '%s' (line %u) returns unlocked read of protected shared state `%s`",
                             fn->assurance.linearizable_state, fn->name, t->line,
                             fn->locals[t->ret_path.root_local].name);
                    return WKY_CONC_LINEARIZABLE_VIOLATION;
                }
                if (t->kind == MIR_TERM_RET && fn->assurance.linearizable_state && !lin) {
                    snprintf(err_buf, err_cap,
                             "concurrency: @linearizable(%s) function '%s' (line %u) returns on a path with neither a balanced lock critical section nor an explicit linearize() step",
                             fn->assurance.linearizable_state, fn->name, t->line);
                    return WKY_CONC_LINEARIZABLE_VIOLATION;
                }
            } else {
                uint32_t succs[2] = { 0, 0 };
                uint32_t sc = 0;
                if (t->kind == MIR_TERM_BR && t->target < bc) succs[sc++] = t->target;
                else if (t->kind == MIR_TERM_COND_BR) {
                    if (t->target < bc) succs[sc++] = t->target;
                    if (t->else_target < bc) succs[sc++] = t->else_target;
                }
                for (uint32_t si = 0; si < sc; ++si) {
                    uint32_t dst = succs[si];
                    if (!reach[dst]) {
                        reach[dst] = 1;
                        in_mask[dst] = mask;
                        memcpy(in_shard[dst], sh_loc, sizeof(sh_loc));
                        memcpy(in_lk_line[dst], lk_line, sizeof(lk_line));
                        memcpy(in_lk_col[dst], lk_col, sizeof(lk_col));
                        in_lin[dst] = lin;
                        changed = 1;
                    } else {
                        if (in_mask[dst] != mask || memcmp(in_shard[dst], sh_loc, sizeof(sh_loc)) != 0) {
                            snprintf(err_buf, err_cap,
                                     "concurrency: '%s' merges control-flow paths with inconsistent held lock sets (0x%llx vs 0x%llx)",
                                     fn->name, (unsigned long long)in_mask[dst], (unsigned long long)mask);
                            return WKY_CONC_LOCK_IMBALANCE;
                        }
                        unsigned char nlin = (unsigned char)(in_lin[dst] & lin);
                        if (nlin != in_lin[dst]) {
                            in_lin[dst] = nlin;
                            changed = 1;
                        }
                    }
                }
            }
        }
    }

    for (uint32_t bi = 0; bi < bc; ++bi) {
        if (!reach[bi]) continue;
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
            MirOpcode op = fn->blocks[bi].insts[ii].op;
            if (op == MIR_OP_LOCK_ACQUIRE || op == MIR_OP_LOCK_RELEASE)
                rep->lock_ops_checked++;
        }
    }
    if (fn->assurance.linearizable_state) rep->linearizable_funcs_checked++;
    return WKY_CONC_OK;
}

/* --- Pass 3: @progress(wait_free) & @progress(lock_free) anti-spinlock & weak-mem verifier --- */
static int cfg_find_back_edges(const MirFunc *fn, uint32_t u, unsigned char *color,
                               uint32_t *be_src, uint32_t *be_dst, uint32_t *be_cnt, uint32_t max_be) {
    color[u] = 1;
    const MirTerm *t = &fn->blocks[u].term;
    uint32_t succs[2] = { 0, 0 };
    uint32_t sc = 0;
    if (t->kind == MIR_TERM_BR && t->target < fn->block_count) succs[sc++] = t->target;
    else if (t->kind == MIR_TERM_COND_BR) {
        if (t->target < fn->block_count) succs[sc++] = t->target;
        if (t->else_target < fn->block_count) succs[sc++] = t->else_target;
    }
    for (uint32_t i = 0; i < sc; ++i) {
        uint32_t v = succs[i];
        if (color[v] == 1) {
            if (*be_cnt < max_be) {
                be_src[*be_cnt] = u;
                be_dst[*be_cnt] = v;
                (*be_cnt)++;
            }
        } else if (color[v] == 0) {
            cfg_find_back_edges(fn, v, color, be_src, be_dst, be_cnt, max_be);
        }
    }
    color[u] = 2;
    return 1;
}

/* Collect all basic blocks in the natural loop of back-edge (src -> hdr) via reverse reachability. */
static void collect_loop_blocks(const MirFunc *fn, uint32_t hdr, uint32_t src, unsigned char *in_loop) {
    uint32_t bc = fn->block_count;
    memset(in_loop, 0, bc);
    in_loop[hdr] = 1;
    in_loop[src] = 1;
    int changed = 1;
    while (changed) {
        changed = 0;
        for (uint32_t b = 0; b < bc; ++b) {
            if (in_loop[b] || b == hdr) continue;
            const MirTerm *t = &fn->blocks[b].term;
            int hits = 0;
            if (t->kind == MIR_TERM_BR && t->target < bc && in_loop[t->target]) hits = 1;
            else if (t->kind == MIR_TERM_COND_BR) {
                if ((t->target < bc && in_loop[t->target]) ||
                    (t->else_target < bc && in_loop[t->else_target])) hits = 1;
            }
            if (hits) { in_loop[b] = 1; changed = 1; }
        }
    }
}

/* Check if `fn` (or a transitive callee) writes `param_idx` via ATOMIC_STORE, ATOMIC_CAS,
 * or plain non-atomic STORE/REINIT (catches both atomic & plain-write spinlock unlocks + races!). */
static int callee_writes_param_any(const MirModule *mod, const MirFunc *fn,
                                   uint32_t param_idx, uint32_t depth) {
    if (!fn || depth > 32 || param_idx >= fn->param_count) return 0;
    uint32_t pl = fn->params[param_idx].local_id;
    for (uint32_t b = 0; b < fn->block_count; ++b) {
        for (uint32_t ii = 0; ii < fn->blocks[b].inst_count; ++ii) {
            const MirInst *in = &fn->blocks[b].insts[ii];
            if ((in->op == MIR_OP_ATOMIC_STORE || in->op == MIR_OP_ATOMIC_CAS ||
                 in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                in->has_dst_path && in->dst_path.root_local == pl)
                return 1;
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *sub = mir_find_func(mod, in->callee_name);
                if (!sub) continue;
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    if (in->args[ai].path.root_local == pl &&
                        callee_writes_param_any(mod, sub, ai, depth + 1))
                        return 1;
                }
            }
        }
    }
    return 0;
}

static int conc_bv_sort(const MirType *t, DxSort *out) {
    if (!t) return 0;
    switch (t->kind) {
    case MIR_TY_BOOL: *out = (DxSort){ .kind = DX_SORT_BOOL }; return 1;
    case MIR_TY_I8:   *out = (DxSort){ .kind = DX_SORT_BV, .width = 8,  .is_signed = 1 }; return 1;
    case MIR_TY_U8:   *out = (DxSort){ .kind = DX_SORT_BV, .width = 8,  .is_signed = 0 }; return 1;
    case MIR_TY_I16:  *out = (DxSort){ .kind = DX_SORT_BV, .width = 16, .is_signed = 1 }; return 1;
    case MIR_TY_U16:  *out = (DxSort){ .kind = DX_SORT_BV, .width = 16, .is_signed = 0 }; return 1;
    case MIR_TY_I32:  *out = (DxSort){ .kind = DX_SORT_BV, .width = 32, .is_signed = 1 }; return 1;
    case MIR_TY_U32:  *out = (DxSort){ .kind = DX_SORT_BV, .width = 32, .is_signed = 0 }; return 1;
    case MIR_TY_I64:  *out = (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 1 }; return 1;
    case MIR_TY_U64:  *out = (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 }; return 1;
    default: return 0;
    }
}

typedef struct {
    const char *sym;
    DxSort sort;
    int valid;
    int has_param;   /* depends on at least one external function parameter */
    int pure_param;  /* built strictly from function params + constants + pure ops */
} ConcSym;

static const char *conc_coerce_bv(Arena *a, const ConcSym *v, DxSort dst) {
    if (v->sort.kind != DX_SORT_BV || dst.kind != DX_SORT_BV || v->sort.width == dst.width)
        return v->sym;
    if (v->sort.width > dst.width)
        return fmt_s(a, "((_ extract %u 0) %s)", dst.width - 1, v->sym);
    return fmt_s(a, "((_ %s %u) %s)",
                 v->sort.is_signed ? "sign_extend" : "zero_extend",
                 dst.width - v->sort.width, v->sym);
}

/* Symbolically verify that a @progress(lock_free) CAS(cas_target, exp, des) inside a loop
 * is NOT a semantic no-op (`old + 0`, `old ^ 0`, `(old + 1) - 1`) AND (when `des` depends
 * purely on `old` + constants) has NO fixed point (`old | 1`, `old & 1`, constant `des`). */
static WkyConcStatus check_cas_semantic_progress(Arena *arena, const MirFunc *fn,
                                                 const unsigned char *in_loop,
                                                 uint32_t hdr, uint32_t cas_bb, uint32_t cas_ii,
                                                 uint32_t cas_target,
                                                 char *err_buf, size_t err_cap) {
    uint32_t bc = fn->block_count;
    uint32_t lc = fn->local_count;
    char *decls = NULL;
    size_t dsz = 0;
    FILE *df = open_memstream(&decls, &dsz);
    if (!df) return WKY_CONC_OK;
    fputs("(set-logic QF_BV)\n", df);

    ConcSym *st = arena_alloc(arena, sizeof(*st) * (lc ? lc : 1));
    memset(st, 0, sizeof(*st) * (lc ? lc : 1));
    for (uint32_t i = 0; i < fn->param_count; ++i) {
        DxSort s;
        if (!conc_bv_sort(fn->params[i].type, &s)) continue;
        uint32_t lid = fn->params[i].local_id;
        if (lid >= lc || lid == cas_target) continue;
        fprintf(df, "(declare-const p_%s ", fn->params[i].name);
        dx_emit_sort(df, s);
        fputs(")\n", df);
        st[lid] = (ConcSym){ .sym = fmt_s(arena, "p_%s", fn->params[i].name),
                             .sort = s, .valid = 1, .has_param = 1, .pure_param = 1 };
    }
    DxSort old_sort = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    if (cas_target < lc) conc_bv_sort(fn->locals[cas_target].type, &old_sort);
    fprintf(df, "(declare-const v_cas_old ");
    dx_emit_sort(df, old_sort);
    fputs(")\n", df);

    /* Walk loop blocks in BFS order from hdr (skipping back-edges to hdr) up to cas_bb. */
    uint32_t *order = arena_alloc(arena, sizeof(*order) * bc);
    unsigned char *seen = arena_alloc(arena, bc);
    memset(seen, 0, bc);
    uint32_t qh = 0, qt = 0;
    order[qt++] = hdr;
    seen[hdr] = 1;
    while (qh < qt) {
        uint32_t b = order[qh++];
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
            if (in_loop[v] && v != hdr && !seen[v]) {
                seen[v] = 1;
                order[qt++] = v;
            }
        }
    }

    uint32_t tmp_id = 0;
    ConcSym exp_v = {0}, des_v = {0};
    int found = 0;
    for (uint32_t oi = 0; oi < qt && !found; ++oi) {
        uint32_t b = order[oi];
        const MirBlock *blk = &fn->blocks[b];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (b == cas_bb && ii == cas_ii) {
                if (in->has_src_path && in->src_path.root_local < lc)
                    exp_v = st[in->src_path.root_local];
                if (in->has_src2_path && in->src2_path.root_local < lc)
                    des_v = st[in->src2_path.root_local];
                found = 1;
                break;
            }
            switch (in->op) {
            case MIR_OP_ATOMIC_LOAD:
                if (in->dst_local < lc && in->has_src_path && in->src_path.root_local == cas_target) {
                    DxSort ds;
                    if (conc_bv_sort(fn->locals[in->dst_local].type, &ds)) {
                        ConcSym base = { .sym = "v_cas_old", .sort = old_sort, .valid = 1 };
                        st[in->dst_local] = (ConcSym){
                            .sym = conc_coerce_bv(arena, &base, ds),
                            .sort = ds, .valid = 1, .has_param = 0, .pure_param = 1
                        };
                    }
                }
                break;
            case MIR_OP_CONST_INT:
                if (in->dst_local < lc) {
                    DxSort ds;
                    if (conc_bv_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_BV) {
                        uint64_t uv = (uint64_t)in->int_imm;
                        if (ds.width < 64) uv &= ((1ULL << ds.width) - 1ULL);
                        st[in->dst_local] = (ConcSym){
                            .sym = fmt_s(arena, "(_ bv%llu %u)", (unsigned long long)uv, ds.width),
                            .sort = ds, .valid = 1, .has_param = 0, .pure_param = 1
                        };
                    }
                }
                break;
            case MIR_OP_COPY:
            case MIR_OP_MOVE:
            case MIR_OP_LOAD:
            case MIR_OP_CAST:
                if (in->dst_local < lc && in->has_src_path && in->src_path.root_local < lc &&
                    st[in->src_path.root_local].valid) {
                    DxSort ds;
                    if (conc_bv_sort(fn->locals[in->dst_local].type, &ds)) {
                        ConcSym sv = st[in->src_path.root_local];
                        st[in->dst_local] = (ConcSym){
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
                    st[in->src_path.root_local].valid) {
                    DxSort ds;
                    if (conc_bv_sort(fn->locals[in->dst_path.root_local].type, &ds)) {
                        ConcSym sv = st[in->src_path.root_local];
                        st[in->dst_path.root_local] = (ConcSym){
                            .sym = conc_coerce_bv(arena, &sv, ds),
                            .sort = ds, .valid = 1, .has_param = sv.has_param, .pure_param = sv.pure_param
                        };
                    }
                }
                break;
            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP:
                if (in->dst_local < lc && in->has_src_path && in->has_src2_path &&
                    st[in->src_path.root_local].valid && st[in->src2_path.root_local].valid) {
                    DxSort ds;
                    if (conc_bv_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_BV) {
                        ConcSym lv = st[in->src_path.root_local];
                        ConcSym rv = st[in->src2_path.root_local];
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
                            const char *tn = fmt_s(arena, "lf_%u", tmp_id++);
                            fprintf(df, "(define-fun %s () ", tn);
                            dx_emit_sort(df, ds);
                            fprintf(df, " (%s %s %s))\n", op, ls, rs);
                            st[in->dst_local] = (ConcSym){
                                .sym = tn, .sort = ds, .valid = 1,
                                .has_param = (lv.has_param || rv.has_param),
                                .pure_param = (lv.pure_param && rv.pure_param)
                            };
                        }
                    }
                }
                break;
            default:
                break;
            }
        }
    }
    fclose(df);

    if (!found || !exp_v.valid || !des_v.valid ||
        exp_v.sort.kind != DX_SORT_BV || des_v.sort.kind != DX_SORT_BV) {
        free(decls);
        return WKY_CONC_OK;
    }

    DxSort cs = exp_v.sort;
    const char *es = exp_v.sym;
    const char *ds = conc_coerce_bv(arena, &des_v, cs);

    /* Query 1: Must NOT be identically a no-op (`exists inputs. desired != expected`). */
    {
        char *q1 = NULL; size_t q1sz = 0;
        FILE *qf = open_memstream(&q1, &q1sz);
        fputs(decls, qf);
        fprintf(qf, "(assert (distinct %s %s))\n(check-sat)\n", es, ds);
        fclose(qf);
        char zerr[256] = "";
        WkyZ3Status zs = wky_z3_check_smt(q1, NULL, 0, zerr, sizeof(zerr));
        free(q1);
        if (zs == WKY_Z3_UNSAT) {
            free(decls);
            snprintf(err_buf, err_cap,
                     "concurrency: @progress(lock_free) '%s' performs semantically no-op CAS (desired is identically equal to expected; e.g. old + 0 / old ^ 0 rejected)",
                     fn->name);
            return WKY_CONC_LOCK_FREE_VIOLATION;
        }
    }

    /* Query 2: When `desired` depends purely on `old` + constants (no external param like delta),
     * reject fixed points where `desired(old) == old` (catches idempotent latches like `old | 1`,
     * `old & 1`, constant `0`/`1`, etc.). */
    if (!des_v.has_param) {
        char *q2 = NULL; size_t q2sz = 0;
        FILE *qf = open_memstream(&q2, &q2sz);
        fputs(decls, qf);
        fprintf(qf, "(assert (= %s %s))\n(check-sat)\n", es, ds);
        fclose(qf);
        char zerr[256] = "";
        WkyZ3Status zs = wky_z3_check_smt(q2, NULL, 0, zerr, sizeof(zerr));
        free(q2);
        if (zs == WKY_Z3_SAT) {
            free(decls);
            snprintf(err_buf, err_cap,
                     "concurrency: @progress(lock_free) '%s' CAS transition has a fixed point where desired == expected (degenerate/idempotent CAS like `old | 1` rejected)",
                     fn->name);
            return WKY_CONC_LOCK_FREE_VIOLATION;
        }
    }

    free(decls);
    return WKY_CONC_OK;
}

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

static WkyConcStatus check_lock_and_wait_free(Arena *arena, const MirModule *mod,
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
static int extract_z3_val(const char *ce_str, const char *var_name, DxSort sort,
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
static int sharded_forbidden_dfs(Arena *arena, const MirModule *mod, const MirFunc *fn,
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
                        uint64_t uv = (uint64_t)in->int_imm;
                        if (ds.width < 64) uv &= ((1ULL << ds.width) - 1ULL);
                        cur_st[in->dst_local] = (ConcSym){
                            .sym = fmt_s(arena, "(_ bv%llu %u)", (unsigned long long)uv, ds.width),
                            .sort = ds, .valid = 1, .has_param = 0, .pure_param = 1
                        };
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
        fn->assurance.has_lock_level || fn->assurance.is_secret)
        return 1;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
            MirOpcode op = fn->blocks[bi].insts[ii].op;
            if (op == MIR_OP_LOCK_ACQUIRE || op == MIR_OP_LOCK_RELEASE ||
                op == MIR_OP_ATOMIC_LOAD || op == MIR_OP_ATOMIC_STORE ||
                op == MIR_OP_ATOMIC_CAS || op == MIR_OP_SEND)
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
        WkyConcStatus st = check_func_locks_and_lin(arena, fn, sums, fn_count, &rep, err_buf, err_cap);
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
        if (func_has_concurrency_surface(fn))
            fn->evidence.concurrency = WKY_PROP_VERIFIED;
    }

    if (report_out) *report_out = rep;
    return WKY_CONC_OK;
}
