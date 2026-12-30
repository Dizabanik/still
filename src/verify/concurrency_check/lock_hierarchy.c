#include "concurrency_check_internal.h"


const char *fmt_s(Arena *a, const char *fmt, ...) {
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


FnLockSummary *find_summary(FnLockSummary *arr, uint32_t n, const char *name) {
    if (!name) return NULL;
    for (uint32_t i = 0; i < n; ++i)
        if (!strcmp(arr[i].fn->name, name)) return &arr[i];
    return NULL;
}

static int is_direct_blocking_extern(const MirFunc *ce, const char *name) {
    if (!name) return 0;
    if (!strcmp(name, "wky_mutex_lock") || !strcmp(name, "wky_mutex_lock_pair") ||
        !strcmp(name, "wky_mutex_wait") || !strcmp(name, "wky_mutex_unlock") ||
        !strcmp(name, "wky_mutex_unlock_pair") || !strcmp(name, "wky_mutex_notify_all") ||
        !strcmp(name, "wky_shard_lock") || !strcmp(name, "wky_shard_unlock"))
        return 0;
    if (!strcmp(name, "wky_chan_recv") || !strcmp(name, "wky_chan_send") ||
        !strncmp(name, "wky_atomic_wait", 15) ||
        !strcmp(name, "wky_rt_lock_acquire") ||
        !strcmp(name, "wky_rt_lock_acquire_checked") ||
        !strcmp(name, "sleep") || !strcmp(name, "usleep") || !strcmp(name, "nanosleep") ||
        !strcmp(name, "pthread_cond_wait") || !strcmp(name, "pthread_join") ||
        !strcmp(name, "pthread_mutex_lock") ||
        !strcmp(name, "poll") || !strcmp(name, "ppoll") ||
        !strcmp(name, "select") || !strcmp(name, "epoll_wait") ||
        !strcmp(name, "kevent") || !strcmp(name, "waitpid"))
        return 1;
    if (ce && ce->is_extern && ce->assurance.has_explicit_effects &&
        (ce->assurance.effect_mask & WKY_EFF_BLOCKING) != 0)
        return 1;
    return 0;
}

static int is_print_or_flush_intrinsic(const char *name) {
    if (!name) return 0;
    return !strncmp(name, "__wky_print_", 12) ||
           !strcmp(name, "__wky_flush") ||
           !strcmp(name, "__wky_std_eputs");
}

static int is_direct_syscall_extern(const MirFunc *ce, const char *name) {
    if (!name) return 0;
    if (is_print_or_flush_intrinsic(name)) return 1;
    if (!strncmp(name, "wky_fs_", 7) ||
        !strncmp(name, "wky_net_", 8) ||
        !strncmp(name, "wky_proc_", 9) ||
        !strncmp(name, "wky_clock_", 10) ||
        !strncmp(name, "wky_sys_", 8) ||
        !strncmp(name, "wky_mutex_", 10) ||
        !strncmp(name, "wky_chan_", 9) ||
        !strncmp(name, "wky_shard_", 10) ||
        !strncmp(name, "wky_task_", 9) ||
        !strncmp(name, "wky_atomic_wait", 15) ||
        !strncmp(name, "wky_atomic_notify", 17) ||
        !strncmp(name, "wky_rt_lock_", 12) ||
        !strncmp(name, "wky_rt_task_", 12) ||
        !strncmp(name, "pthread_", 8))
        return 1;
    if (!strcmp(name, "printf") || !strcmp(name, "vprintf") ||
        !strcmp(name, "fprintf") || !strcmp(name, "vfprintf") ||
        !strcmp(name, "puts") || !strcmp(name, "fputs") ||
        !strcmp(name, "putchar") || !strcmp(name, "fputc") ||
        !strcmp(name, "fflush") || !strcmp(name, "scanf") ||
        !strcmp(name, "fscanf") || !strcmp(name, "fopen") ||
        !strcmp(name, "fclose") || !strcmp(name, "fread") ||
        !strcmp(name, "fwrite") || !strcmp(name, "fseek") ||
        !strcmp(name, "ftell") || !strcmp(name, "open") ||
        !strcmp(name, "openat") || !strcmp(name, "read") ||
        !strcmp(name, "pread") || !strcmp(name, "write") ||
        !strcmp(name, "pwrite") || !strcmp(name, "lseek") ||
        !strcmp(name, "close") || !strcmp(name, "fsync") ||
        !strcmp(name, "fdatasync") || !strcmp(name, "stat") ||
        !strcmp(name, "fstat") || !strcmp(name, "lstat") ||
        !strcmp(name, "remove") || !strcmp(name, "unlink") ||
        !strcmp(name, "rename") || !strcmp(name, "mkdir") ||
        !strcmp(name, "rmdir") || !strcmp(name, "sleep") ||
        !strcmp(name, "usleep") || !strcmp(name, "nanosleep") ||
        !strcmp(name, "syscall") || !strcmp(name, "mmap") ||
        !strcmp(name, "munmap") || !strcmp(name, "mprotect") ||
        !strcmp(name, "brk") || !strcmp(name, "sbrk") ||
        !strcmp(name, "clock_gettime") || !strcmp(name, "gettimeofday") ||
        !strcmp(name, "socket") || !strcmp(name, "bind") ||
        !strcmp(name, "listen") || !strcmp(name, "accept") ||
        !strcmp(name, "connect") || !strcmp(name, "send") ||
        !strcmp(name, "sendto") || !strcmp(name, "sendmsg") ||
        !strcmp(name, "recv") || !strcmp(name, "recvfrom") ||
        !strcmp(name, "recvmsg") || !strcmp(name, "poll") ||
        !strcmp(name, "ppoll") || !strcmp(name, "select") ||
        !strcmp(name, "epoll_wait") || !strcmp(name, "kevent") ||
        !strcmp(name, "fork") || !strcmp(name, "execve") ||
        !strcmp(name, "waitpid") || !strcmp(name, "kill") ||
        !strcmp(name, "exit") || !strcmp(name, "_exit") ||
        !strcmp(name, "abort") || !strcmp(name, "pipe") ||
        !strcmp(name, "dup") || !strcmp(name, "dup2") ||
        !strcmp(name, "fcntl") || !strcmp(name, "ioctl") ||
        !strcmp(name, "getpid") || !strcmp(name, "gettid") ||
        !strcmp(name, "sched_yield"))
        return 1;
    if (ce && ce->is_extern && ce->assurance.has_explicit_effects &&
        (ce->assurance.effect_mask & (WKY_EFF_SYSCALL | WKY_EFF_IO | WKY_EFF_CLOCK)) != 0)
        return 1;
    return 0;
}

WkyConcStatus compute_lock_summary_dfs(const MirModule *mod,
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
            if (in->op == MIR_OP_SEND || in->op == MIR_OP_CHAN_RECV ||
                in->op == MIR_OP_TASK_SCOPE_BEGIN || in->op == MIR_OP_TASK_SPAWN ||
                in->op == MIR_OP_TASK_SCOPE_JOIN || in->op == MIR_OP_ATOMIC_WAIT) {
                cur->has_wait_op = 1;
            }
            if (in->op == MIR_OP_SEND || in->op == MIR_OP_CHAN_RECV ||
                in->op == MIR_OP_TASK_SCOPE_JOIN || in->op == MIR_OP_ATOMIC_WAIT) {
                cur->has_blocking = 1;
            }
            if (in->op == MIR_OP_SEND || in->op == MIR_OP_CHAN_RECV ||
                in->op == MIR_OP_TASK_SCOPE_BEGIN || in->op == MIR_OP_TASK_SPAWN ||
                in->op == MIR_OP_TASK_SCOPE_JOIN || in->op == MIR_OP_ATOMIC_WAIT ||
                in->op == MIR_OP_ATOMIC_NOTIFY || in->op == MIR_OP_LOCK_ACQUIRE ||
                in->op == MIR_OP_LOCK_RELEASE) {
                cur->has_syscall = 1;
            }
            if (in->op == MIR_OP_ALLOC || in->op == MIR_OP_VEC_NEW ||
                in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE ||
                in->op == MIR_OP_FREEZE ||
                (in->op == MIR_OP_VEC_EDIT && (in->int_imm & MIR_VEC_EDIT_KIND_MASK) != MIR_VEC_DRAIN) ||
                (in->op == MIR_OP_BOX_LAMBDA_NEW && in->int_imm > 0)) {
                cur->has_alloc = 1;
            }
            if (in->op == MIR_OP_CALL_INDIRECT || in->op == MIR_OP_BOX_LAMBDA_CALL) cur->has_indirect_call = 1;
            if (in->op == MIR_OP_INTRINSIC && is_print_or_flush_intrinsic(in->callee_name)) {
                cur->has_syscall = 1;
            }
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *ce = mir_find_func(mod, in->callee_name);
                if (!strcmp(in->callee_name, "wky_rt_lock_acquire") ||
                    !strcmp(in->callee_name, "wky_rt_lock_acquire_checked"))
                    cur->has_any_lock = 1;
                if (is_direct_blocking_extern(ce, in->callee_name))
                    cur->has_blocking = 1;
                if (is_direct_syscall_extern(ce, in->callee_name))
                    cur->has_syscall = 1;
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
                if (cs->has_wait_op) cur->has_wait_op = 1;
                if (cs->has_blocking) cur->has_blocking = 1;
                if (cs->has_alloc) cur->has_alloc = 1;
                if (cs->has_syscall) cur->has_syscall = 1;
                if (cs->has_indirect_call) cur->has_indirect_call = 1;
            }
        }
    }
    cur->min_lvl = min_level_in_mask(cur->acq_mask);
    cur->max_lvl = max_level_in_mask(cur->acq_mask);
    cur->color = 2;
    return WKY_CONC_OK;
}

/* --- Pass 2: Intra-CFG lock ordering, balance, secret isolation & linearizable fast path --- */
WkyConcStatus check_func_locks_and_lin(Arena *arena, const MirModule *mod, const MirFunc *fn,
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

    /* Phase 6: blocking concurrency ops cannot appear inside explicit @total functions without progress proof. */
    if (fn->assurance.has_explicit_total && my_sum && (my_sum->has_any_lock || my_sum->has_wait_op)) {
        snprintf(err_buf, err_cap,
                 "concurrency: @total function '%s' performs blocking concurrency op (lock/channel/task join); mark @partial or remove blocking",
                 fn->name);
        return WKY_CONC_LOCK_FREE_VIOLATION;
    }

    /* Standalone composable annotations: @no_blocking and @no_syscall. */
    if (fn->assurance.is_no_blocking && my_sum &&
        (my_sum->has_any_lock || my_sum->has_wait_op || my_sum->has_blocking || my_sum->has_indirect_call)) {
        snprintf(err_buf, err_cap,
                 "concurrency: @no_blocking function '%s' performs blocking op (lock/channel/task/atomic_wait/indirect call)",
                 fn->name);
        return WKY_CONC_LOCK_FREE_VIOLATION;
    }
    if (fn->assurance.is_no_syscall && my_sum && my_sum->has_syscall) {
        snprintf(err_buf, err_cap,
                 "concurrency: @no_syscall function '%s' performs OS syscall or blocking runtime op (direct or transitive)",
                 fn->name);
        return WKY_CONC_LOCK_FREE_VIOLATION;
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
                if ((in->op == MIR_OP_LOAN_MUT || in->op == MIR_OP_LOAN_READ || in->op == MIR_OP_SUBVIEW ||
                     in->op == MIR_OP_MUT_PAIR) &&
                    in->dst_local < lc && in->has_src_path && in->src_path.root_local < lc &&
                    is_shared[in->src_path.root_local]) {
                    is_shared[in->dst_local] = 1;
                }
            }
        }
    }

    typedef struct {
        MirPath path;
        int is_write;
        uint32_t scope_lvl;
        uint32_t line;
        uint32_t spawn_bb;
        uint32_t spawn_ii;
    } TaskArgAccess;
    uint32_t max_ta = 128u;
    uint32_t bc = fn->block_count;
    unsigned char *reach = arena_alloc(arena, bc);
    uint64_t *in_mask = arena_alloc(arena, sizeof(*in_mask) * bc);
    uint32_t *in_scope = arena_alloc(arena, sizeof(*in_scope) * bc);
    uint32_t *in_ta_cnt = arena_alloc(arena, sizeof(*in_ta_cnt) * bc);
    TaskArgAccess **in_ta = arena_alloc(arena, sizeof(*in_ta) * bc);
    uint64_t *in_locked_loan = arena_alloc(arena, sizeof(*in_locked_loan) * bc * (lc ? lc : 1));
    uint32_t (*in_shard)[64] = arena_alloc(arena, sizeof(*in_shard) * bc);
    uint32_t (*in_lk_line)[64] = arena_alloc(arena, sizeof(*in_lk_line) * bc);
    uint32_t (*in_lk_col)[64] = arena_alloc(arena, sizeof(*in_lk_col) * bc);
    unsigned char *in_lin = arena_alloc(arena, bc);
    memset(reach, 0, bc);
    memset(in_mask, 0, sizeof(*in_mask) * bc);
    memset(in_scope, 0, sizeof(*in_scope) * bc);
    memset(in_ta_cnt, 0, sizeof(*in_ta_cnt) * bc);
    memset(in_ta, 0, sizeof(*in_ta) * bc);
    memset(in_locked_loan, 0, sizeof(*in_locked_loan) * bc * (lc ? lc : 1));
    memset(in_lk_line, 0, sizeof(*in_lk_line) * bc);
    memset(in_lk_col, 0, sizeof(*in_lk_col) * bc);
    for (uint32_t b = 0; b < bc; ++b)
        for (uint32_t k = 0; k < 64; ++k) in_shard[b][k] = MIR_NO_LOCAL;
    memset(in_lin, 0, bc);
    reach[0] = 1;

    TaskArgAccess *ta_buf = arena_alloc(arena, sizeof(*ta_buf) * max_ta);
    int changed = 1;
    for (uint32_t iter = 0; iter < bc * 8 + 16 && changed; ++iter) {
        changed = 0;
        for (uint32_t bi = 0; bi < bc; ++bi) {
            if (!reach[bi]) continue;
            uint64_t mask = in_mask[bi];
            uint32_t sc_depth = in_scope[bi];
            uint32_t ta_cnt = in_ta_cnt[bi];
            if (ta_cnt > 0 && in_ta[bi])
                memcpy(ta_buf, in_ta[bi], sizeof(*ta_buf) * ta_cnt);
            uint64_t *ll_mask = arena_alloc(arena, sizeof(*ll_mask) * (lc ? lc : 1));
            memcpy(ll_mask, &in_locked_loan[bi * (lc ? lc : 1)], sizeof(*ll_mask) * (lc ? lc : 1));
            uint32_t sh_loc[64], lk_line[64], lk_col[64];
            memcpy(sh_loc, in_shard[bi], sizeof(sh_loc));
            memcpy(lk_line, in_lk_line[bi], sizeof(lk_line));
            memcpy(lk_col, in_lk_col[bi], sizeof(lk_col));
            unsigned char lin = in_lin[bi];
            const MirBlock *blk = &fn->blocks[bi];
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                /* Phase 6: forbid blocking/channel/task ops and indirect callbacks while holding a lock. */
                if (mask != 0) {
                    if (in->op == MIR_OP_SEND || in->op == MIR_OP_CHAN_RECV ||
                        in->op == MIR_OP_TASK_SCOPE_BEGIN || in->op == MIR_OP_TASK_SPAWN ||
                        in->op == MIR_OP_TASK_SCOPE_JOIN || in->op == MIR_OP_CANCEL_CHECK ||
                        in->op == MIR_OP_ATOMIC_WAIT) {
                        uint32_t max_h = max_level_in_mask(mask);
                        rep->err_line = in->line; rep->err_col = in->col;
                        rep->sec_line = max_h ? lk_line[max_h - 1] : 0;
                        rep->sec_col = max_h ? lk_col[max_h - 1] : 0;
                        rep->sec_msg = "lock acquired here";
                        rep->err_hint = "move blocking operations outside the lock critical section";
                        snprintf(err_buf, err_cap,
                                 "concurrency: '%s' (line %u) executes blocking/channel/task/cancel op while holding lock(s) (mask 0x%llx)",
                                 fn->name, in->line, (unsigned long long)mask);
                        return WKY_CONC_DEADLOCK_ORDER;
                    }
                    if (in->op == MIR_OP_CALL_INDIRECT) {
                        rep->err_line = in->line; rep->err_col = in->col;
                        snprintf(err_buf, err_cap,
                                 "concurrency: '%s' (line %u) invokes indirect callback while holding lock(s) (reentry/deadlock risk)",
                                 fn->name, in->line);
                        return WKY_CONC_DEADLOCK_ORDER;
                    }
                    if (in->op == MIR_OP_CALL && in->callee_name) {
                        const MirFunc *ce = mir_find_func(mod, in->callee_name);
                        const FnLockSummary *cs = find_summary(summaries, sum_n, in->callee_name);
                        if (is_direct_blocking_extern(ce, in->callee_name)) {
                            uint32_t max_h = max_level_in_mask(mask);
                            rep->err_line = in->line; rep->err_col = in->col;
                            rep->sec_line = max_h ? lk_line[max_h - 1] : 0;
                            rep->sec_col = max_h ? lk_col[max_h - 1] : 0;
                            rep->sec_msg = "lock acquired here";
                            rep->err_hint = "move blocking calls outside the lock critical section";
                            snprintf(err_buf, err_cap,
                                     "concurrency: '%s' (line %u) calls blocking '%s' while holding lock level %u",
                                     fn->name, in->line, in->callee_name, max_h);
                            return WKY_CONC_DEADLOCK_ORDER;
                        }
                        if (cs && (cs->has_wait_op || cs->has_blocking)) {
                            uint32_t max_h = max_level_in_mask(mask);
                            char trace[1024];
                            mir_find_effect_path(mod, cs->fn, WKY_EFF_BLOCKING, trace, sizeof(trace));
                            rep->err_line = in->line; rep->err_col = in->col;
                            rep->sec_line = max_h ? lk_line[max_h - 1] : 0;
                            rep->sec_col = max_h ? lk_col[max_h - 1] : 0;
                            rep->sec_msg = "lock acquired here";
                            rep->err_hint = "move blocking calls outside the lock critical section";
                            snprintf(err_buf, err_cap,
                                     "concurrency: '%s' (line %u) calls '%s' (performs blocking channel/task op) while holding lock(s) (mask 0x%llx)%s",
                                     fn->name, in->line, in->callee_name, (unsigned long long)mask, trace);
                            return WKY_CONC_DEADLOCK_ORDER;
                        }
                    }
                }
                /* Phase 6: track locked borrows so locked views cannot escape lock scope. */
                if ((in->op == MIR_OP_LOAN_READ || in->op == MIR_OP_LOAN_MUT ||
                     in->op == MIR_OP_SUBVIEW || in->op == MIR_OP_MUT_PAIR) &&
                    in->dst_local < lc && in->has_src_path && in->src_path.root_local < lc) {
                    uint32_t srl = in->src_path.root_local;
                    if (ll_mask[srl] != 0)
                        ll_mask[in->dst_local] = ll_mask[srl];
                    else if (mask != 0 && is_shared[srl])
                        ll_mask[in->dst_local] = mask;
                } else if ((in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE || in->op == MIR_OP_LOAD) &&
                           in->dst_local < lc && in->has_src_path && in->src_path.root_local < lc &&
                           ll_mask[in->src_path.root_local] != 0) {
                    const MirType *dt = fn->locals[in->dst_local].type;
                    if (dt && (dt->kind == MIR_TY_VIEW_REF || dt->kind == MIR_TY_VIEW_SLICE ||
                               dt->kind == MIR_TY_RAW_PTR))
                        ll_mask[in->dst_local] = ll_mask[in->src_path.root_local];
                } else if ((in->op == MIR_OP_END_LOAN || in->op == MIR_OP_END_SCOPE) &&
                           in->dst_local < lc) {
                    ll_mask[in->dst_local] = 0;
                } else if (in->op == MIR_OP_DROP && in->has_src_path && in->src_path.root_local < lc) {
                    ll_mask[in->src_path.root_local] = 0;
                }
                if ((in->op == MIR_OP_SEND || in->op == MIR_OP_GLOBAL_STORE) &&
                    in->has_src_path && in->src_path.root_local < lc &&
                    ll_mask[in->src_path.root_local] != 0) {
                    rep->err_line = in->line; rep->err_col = in->col;
                    snprintf(err_buf, err_cap,
                             "concurrency: '%s' (line %u) escapes locked view `%s` via %s",
                             fn->name, in->line, fn->locals[in->src_path.root_local].name,
                             in->op == MIR_OP_SEND ? "thread_send" : "global store");
                    return WKY_CONC_LINEARIZABLE_VIOLATION;
                }
                /* Phase 6: structured task scope lifecycle & sibling disjointness. */
                if (in->op == MIR_OP_TASK_SCOPE_BEGIN) {
                    sc_depth++;
                } else if (in->op == MIR_OP_TASK_SCOPE_JOIN) {
                    if (sc_depth == 0) {
                        rep->err_line = in->line; rep->err_col = in->col;
                        snprintf(err_buf, err_cap,
                                 "concurrency: '%s' (line %u) joins task scope when no structured scope is active",
                                 fn->name, in->line);
                        return WKY_CONC_LINEARIZABLE_VIOLATION;
                    }
                    while (ta_cnt > 0 && ta_buf[ta_cnt - 1].scope_lvl == sc_depth) ta_cnt--;
                    sc_depth--;
                } else if (in->op == MIR_OP_TASK_SPAWN) {
                    if (sc_depth == 0) {
                        rep->err_line = in->line; rep->err_col = in->col;
                        snprintf(err_buf, err_cap,
                                 "concurrency: '%s' (line %u) spawns detached task outside structured tasks/parallel scope",
                                 fn->name, in->line);
                        return WKY_CONC_LINEARIZABLE_VIOLATION;
                    }
                    for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                        uint32_t rl = in->args[ai].path.root_local;
                        if (rl < lc && ll_mask[rl] != 0) {
                            rep->err_line = in->line; rep->err_col = in->col;
                            snprintf(err_buf, err_cap,
                                     "concurrency: '%s' (line %u) escapes locked view `%s` into spawned task",
                                     fn->name, in->line, fn->locals[rl].name);
                            return WKY_CONC_LINEARIZABLE_VIOLATION;
                        }
                        int is_w = (in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT);
                        if (!is_w && rl < lc) {
                            const MirType *at = mir_resolve_path_type(mod, fn, &in->args[ai].path);
                            if (at && (at->kind == MIR_TY_SHARED || at->kind == MIR_TY_RAW_PTR)) {
                                rep->err_line = in->line; rep->err_col = in->col;
                                snprintf(err_buf, err_cap,
                                         "concurrency: '%s' (line %u) shares non-Shareable `%s` across parallel/tasks sibling (use atomic<T> or atomic_shared<T>)",
                                         fn->name, in->line,
                                         fn->locals[rl].name ? fn->locals[rl].name : "?");
                                return WKY_CONC_LINEARIZABLE_VIOLATION;
                            }
                            if (at && !mir_type_is_shareable(mod, at) && mir_type_contains_atomic(mod, at)) {
                                rep->err_line = in->line; rep->err_col = in->col;
                                snprintf(err_buf, err_cap,
                                         "concurrency: '%s' (line %u) shares `%s` containing non-Shareable field across parallel/tasks sibling",
                                         fn->name, in->line,
                                         fn->locals[rl].name ? fn->locals[rl].name : "?");
                                return WKY_CONC_LINEARIZABLE_VIOLATION;
                            }
                        }
                        for (uint32_t ti = 0; ti < ta_cnt; ++ti) {
                            if (ta_buf[ti].scope_lvl != sc_depth) continue;
                            if (ta_buf[ti].spawn_bb == bi && ta_buf[ti].spawn_ii == ii) continue;
                            if ((is_w || ta_buf[ti].is_write) &&
                                mir_paths_may_overlap(&in->args[ai].path, &ta_buf[ti].path, NULL)) {
                                rep->err_line = in->line; rep->err_col = in->col;
                                rep->sec_line = ta_buf[ti].line;
                                rep->sec_msg = "conflicting sibling task argument here";
                                snprintf(err_buf, err_cap,
                                         "concurrency: '%s' (line %u) spawns task with overlapping %s access on `%s` (data race across parallel/tasks siblings)",
                                         fn->name, in->line,
                                         is_w && ta_buf[ti].is_write ? "mut/mut" : "mut/read",
                                         rl < lc && fn->locals[rl].name ? fn->locals[rl].name : "?");
                                return WKY_CONC_LINEARIZABLE_VIOLATION;
                            }
                        }
                        if (ta_cnt < max_ta) {
                            ta_buf[ta_cnt++] = (TaskArgAccess){
                                .path = in->args[ai].path,
                                .is_write = is_w,
                                .scope_lvl = sc_depth,
                                .line = in->line,
                                .spawn_bb = bi,
                                .spawn_ii = ii
                            };
                        } else {
                            snprintf(err_buf, err_cap,
                                     "concurrency: '%s' exceeds 128 tracked task arguments (fail-closed)",
                                     fn->name);
                            return WKY_CONC_LINEARIZABLE_VIOLATION;
                        }
                    }
                } else if (sc_depth > 0 && ta_cnt > 0 &&
                           in->op != MIR_OP_NOP && in->op != MIR_OP_END_LOAN &&
                           in->op != MIR_OP_END_SCOPE && in->op != MIR_OP_DROP &&
                           in->op != MIR_OP_GHOST && in->op != MIR_OP_ASSERT &&
                           in->op != MIR_OP_ASSUME) {
                    /* Parent thread may not conflict with any active child task borrow before join! */
                    if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT ||
                         in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE) &&
                        in->has_dst_path) {
                        for (uint32_t ti = 0; ti < ta_cnt; ++ti) {
                            if (mir_paths_may_overlap(&in->dst_path, &ta_buf[ti].path, NULL)) {
                                rep->err_line = in->line; rep->err_col = in->col;
                                rep->sec_line = ta_buf[ti].line;
                                rep->sec_msg = "borrowed by active task spawned here";
                                snprintf(err_buf, err_cap,
                                         "concurrency: '%s' (line %u) mutates `%s` while borrowed by an active task before scope join",
                                         fn->name, in->line,
                                         in->dst_path.root_local < lc && fn->locals[in->dst_path.root_local].name
                                             ? fn->locals[in->dst_path.root_local].name : "?");
                                return WKY_CONC_LINEARIZABLE_VIOLATION;
                            }
                        }
                    }
                    if (in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT) {
                        for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                            int is_w = (in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT);
                            for (uint32_t ti = 0; ti < ta_cnt; ++ti) {
                                if ((is_w || ta_buf[ti].is_write) &&
                                    mir_paths_may_overlap(&in->args[ai].path, &ta_buf[ti].path, NULL)) {
                                    rep->err_line = in->line; rep->err_col = in->col;
                                    rep->sec_line = ta_buf[ti].line;
                                    rep->sec_msg = "borrowed by active task spawned here";
                                    snprintf(err_buf, err_cap,
                                             "concurrency: '%s' (line %u) accesses `%s` in call while borrowed by an active task before scope join",
                                             fn->name, in->line,
                                             in->args[ai].path.root_local < lc && fn->locals[in->args[ai].path.root_local].name
                                                 ? fn->locals[in->args[ai].path.root_local].name : "?");
                                    return WKY_CONC_LINEARIZABLE_VIOLATION;
                                }
                            }
                        }
                    }
                    const MirPath *rpaths[2] = {
                        in->has_src_path ? &in->src_path : NULL,
                        in->has_src2_path ? &in->src2_path : NULL
                    };
                    for (int ri = 0; ri < 2; ++ri) {
                        if (!rpaths[ri]) continue;
                        for (uint32_t ti = 0; ti < ta_cnt; ++ti) {
                            if (ta_buf[ti].is_write &&
                                mir_paths_may_overlap(rpaths[ri], &ta_buf[ti].path, NULL)) {
                                rep->err_line = in->line; rep->err_col = in->col;
                                rep->sec_line = ta_buf[ti].line;
                                rep->sec_msg = "mutably borrowed by active task spawned here";
                                snprintf(err_buf, err_cap,
                                         "concurrency: '%s' (line %u) reads `%s` while mutably borrowed by an active task before scope join",
                                         fn->name, in->line,
                                         rpaths[ri]->root_local < lc && fn->locals[rpaths[ri]->root_local].name
                                             ? fn->locals[rpaths[ri]->root_local].name : "?");
                                return WKY_CONC_LINEARIZABLE_VIOLATION;
                            }
                        }
                    }
                }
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
                    /* Phase 6: forbid releasing a lock while any derived locked view is still live. */
                    for (uint32_t lid = 0; lid < lc; ++lid) {
                        if (ll_mask[lid] & bit) {
                            rep->err_line = in->line; rep->err_col = in->col;
                            snprintf(err_buf, err_cap,
                                     "concurrency: '%s' (line %u) releases lock level %u while locked view `%s` is still live (escaping locked reference)",
                                     fn->name, in->line, lvl, fn->locals[lid].name ? fn->locals[lid].name : "?");
                            return WKY_CONC_LINEARIZABLE_VIOLATION;
                        }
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
                if (sc_depth != 0) {
                    snprintf(err_buf, err_cap,
                             "concurrency: '%s' (line %u) exits via %s with unjoined structured task scope (depth %u)",
                             fn->name, t->line,
                             t->kind == MIR_TERM_FAULT_RET ? "fault return" : "return",
                             sc_depth);
                    return WKY_CONC_LOCK_IMBALANCE;
                }
                if (t->has_ret_path && t->ret_path.root_local < lc &&
                    ll_mask[t->ret_path.root_local] != 0) {
                    snprintf(err_buf, err_cap,
                             "concurrency: '%s' (line %u) returns locked view `%s` outside lock scope",
                             fn->name, t->line,
                             fn->locals[t->ret_path.root_local].name ? fn->locals[t->ret_path.root_local].name : "?");
                    return WKY_CONC_LINEARIZABLE_VIOLATION;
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
                if (t->kind == MIR_TERM_RET && fn->assurance.linearizable_state &&
                    fn->assurance.progress_class == WKY_PROG_NONE) {
                    const MirFunc *model_fn = mir_find_func(mod, fn->assurance.linearizable_state);
                    if (model_fn && model_fn->assurance.is_spec_fn && !fn->ensures_expr && !fn->ensures_ok_expr) {
                        snprintf(err_buf, err_cap,
                                 "concurrency: @linearizable(%s) '%s' references spec model '%s' but lacks an `@ensures`/`@ensures_ok` refinement postcondition",
                                 fn->assurance.linearizable_state, fn->name, model_fn->name);
                        return WKY_CONC_LINEARIZABLE_VIOLATION;
                    }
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
                        in_scope[dst] = sc_depth;
                        in_ta_cnt[dst] = ta_cnt;
                        if (ta_cnt > 0) {
                            in_ta[dst] = arena_alloc(arena, sizeof(*ta_buf) * max_ta);
                            memcpy(in_ta[dst], ta_buf, sizeof(*ta_buf) * ta_cnt);
                        }
                        memcpy(&in_locked_loan[dst * (lc ? lc : 1)], ll_mask, sizeof(*ll_mask) * (lc ? lc : 1));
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
                        if (in_scope[dst] != sc_depth) {
                            snprintf(err_buf, err_cap,
                                     "concurrency: '%s' merges control-flow paths with inconsistent task scope depth (%u vs %u)",
                                     fn->name, in_scope[dst], sc_depth);
                            return WKY_CONC_LOCK_IMBALANCE;
                        }
                        for (uint32_t ti = 0; ti < ta_cnt; ++ti) {
                            int seen = 0;
                            for (uint32_t dj = 0; dj < in_ta_cnt[dst]; ++dj) {
                                if (in_ta[dst][dj].spawn_bb == ta_buf[ti].spawn_bb &&
                                    in_ta[dst][dj].spawn_ii == ta_buf[ti].spawn_ii &&
                                    mir_path_equal(&in_ta[dst][dj].path, &ta_buf[ti].path)) {
                                    seen = 1; break;
                                }
                            }
                            if (!seen && in_ta_cnt[dst] < max_ta) {
                                if (!in_ta[dst]) in_ta[dst] = arena_alloc(arena, sizeof(*ta_buf) * max_ta);
                                in_ta[dst][in_ta_cnt[dst]++] = ta_buf[ti];
                                changed = 1;
                            }
                        }
                        uint64_t *dll = &in_locked_loan[dst * (lc ? lc : 1)];
                        for (uint32_t lid = 0; lid < lc; ++lid) {
                            if ((dll[lid] | ll_mask[lid]) != dll[lid]) {
                                dll[lid] |= ll_mask[lid];
                                changed = 1;
                            }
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

/* Wave 14: ARM64 Release/Acquire happens-before dataflow check & @linearizable(State)
 * model refinement audit.
 *
 *   1. Tracks two conservative forward dataflow bits per basic block (outside held locks):
 *      - `dirty_pub`: a non-atomic store wrote to a shared `mut` payload/slice/field/global
 *        since the last Release/AcqRel/SeqCst atomic store/RMW/CAS or fence.
 *      - `relaxed_ld`: a Relaxed atomic load executed since the last Acquire/AcqRel/SeqCst
 *        load/RMW/CAS or fence.
 *      Rejects publishing a dirty payload with a Relaxed/Acquire store (ARM64 reordering)
 *      and rejects reading a shared `mut`/global payload after a Relaxed load without an
 *      Acquire barrier, while leaving independent relaxed stats counters valid.
 *   2. When `@linearizable(State)` names a concrete `struct State` or `spec fn <State>_step`
 *      / `<State>_inv`, enforces that every `linearize()` marker occurs on an actual atomic
 *      operation or inside a held lock critical section. */
WkyConcStatus check_happens_before(Arena *arena, const MirModule *mod,
                                   const MirFunc *fn, WkyConcReport *rep,
                                   char *err_buf, size_t err_cap) {
    if (!fn || fn->is_extern || !fn->block_count) return WKY_CONC_OK;
    int has_any_relaxed = 0, has_any_atomic = 0;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            MirOpcode op = blk->insts[ii].op;
            if (op == MIR_OP_ATOMIC_LOAD || op == MIR_OP_ATOMIC_STORE ||
                op == MIR_OP_ATOMIC_CAS || op == MIR_OP_ATOMIC_RMW ||
                op == MIR_OP_ATOMIC_FENCE) {
                has_any_atomic = 1;
                if (blk->insts[ii].mem_order == WKY_ORD_RELAXED) has_any_relaxed = 1;
            }
        }
    }
    if (fn->assurance.linearizable_state && mod) {
        const char *sn = fn->assurance.linearizable_state;
        int has_model = (mir_find_struct(mod, sn) != NULL);
        if (!has_model) {
            size_t sl = strlen(sn);
            for (const MirFunc *mf = mod->funcs; mf; mf = mf->next) {
                if ((mf->assurance.is_spec_fn || mf->assurance.is_math_fn) && mf->name &&
                    !strncmp(mf->name, sn, sl) && mf->name[sl] == '_') {
                    has_model = 1;
                    break;
                }
            }
        }
        if (has_model) {
            int saw_lin = 0, saw_sync_near = 0, lock_d = 0;
            for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
                const MirBlock *blk = &fn->blocks[bi];
                for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                    const MirInst *in = &blk->insts[ii];
                    if (in->op == MIR_OP_LOCK_ACQUIRE) lock_d++;
                    else if (in->op == MIR_OP_LOCK_RELEASE && lock_d > 0) lock_d--;
                    else if (in->op == MIR_OP_ATOMIC_LOAD || in->op == MIR_OP_ATOMIC_STORE ||
                             in->op == MIR_OP_ATOMIC_CAS || in->op == MIR_OP_ATOMIC_RMW) {
                        saw_sync_near = 1;
                    } else if (in->op == MIR_OP_LINEARIZE) {
                        saw_lin = 1;
                        if (lock_d == 0 && !saw_sync_near && !has_any_atomic) {
                            rep->err_line = in->line; rep->err_col = in->col;
                            snprintf(err_buf, err_cap,
                                     "concurrency: @linearizable(%s) '%s' (line %u) places linearize() without any atomic operation or held lock",
                                     sn, fn->name, in->line);
                            return WKY_CONC_LINEARIZABLE_VIOLATION;
                        }
                    }
                }
            }
            (void)saw_lin;
        }
    }

    if (!has_any_relaxed) return WKY_CONC_OK;

    int is_dtor = 0;
    if (mod) {
        for (const MirStruct *s = mod->structs; s; s = s->next) {
            if (s->destructor == fn) { is_dtor = 1; break; }
        }
    }

    uint32_t nb = fn->block_count, lc = fn->local_count;
    unsigned char *is_shared_mut = arena_alloc(arena, lc ? lc : 1);
    memset(is_shared_mut, 0, lc ? lc : 1);
    int has_shared_mut = 0;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        const MirParam *p = &fn->params[pi];
        if (p->local_id >= lc || !p->type) continue;
        if (p->type->kind == MIR_TY_ATOMIC) continue;
        /* A struct destructor executes under exclusive ownership of `self`. */
        if (is_dtor && pi == 0) continue;
        if (p->mode == MIR_MODE_MUT &&
            (p->type->kind == MIR_TY_VIEW_SLICE || p->type->kind == MIR_TY_VIEW_REF ||
             p->type->kind == MIR_TY_ARRAY || p->type->kind == MIR_TY_STRUCT)) {
            is_shared_mut[p->local_id] = 1;
            has_shared_mut = 1;
        }
    }
    for (uint32_t li = 0; li < lc; ++li) {
        if (fn->locals[li].is_global && fn->locals[li].type &&
            fn->locals[li].type->kind != MIR_TY_ATOMIC) {
            is_shared_mut[li] = 1;
            has_shared_mut = 1;
        }
    }
    if (!has_shared_mut) return WKY_CONC_OK;

    /* Forward dataflow bitmask: bit 0 = dirty_pub, bit 1 = relaxed_ld, bit 2 = lock_held. */
    unsigned char *in_bits = arena_alloc(arena, nb);
    unsigned char *out_bits = arena_alloc(arena, nb);
    memset(in_bits, 0, nb);
    memset(out_bits, 0, nb);
    for (uint32_t iter = 0; iter < nb * 4u + 8u; ++iter) {
        int changed = 0;
        for (uint32_t bi = 0; bi < nb; ++bi) {
            unsigned char st = in_bits[bi];
            const MirBlock *blk = &fn->blocks[bi];
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                if (in->is_ghost) continue;
                if (in->op == MIR_OP_LOCK_ACQUIRE) {
                    st |= 4u;
                    continue;
                }
                if (in->op == MIR_OP_LOCK_RELEASE) {
                    st &= (unsigned char)~4u;
                    st &= (unsigned char)~1u; /* mutex unlock acts as release */
                    continue;
                }
                if (in->op == MIR_OP_ATOMIC_FENCE) {
                    if (in->mem_order == WKY_ORD_RELEASE || in->mem_order == WKY_ORD_ACQ_REL ||
                        in->mem_order == WKY_ORD_SEQ_CST)
                        st &= (unsigned char)~1u;
                    if (in->mem_order == WKY_ORD_ACQUIRE || in->mem_order == WKY_ORD_ACQ_REL ||
                        in->mem_order == WKY_ORD_SEQ_CST)
                        st &= (unsigned char)~2u;
                    continue;
                }
                if (in->op == MIR_OP_ATOMIC_STORE || in->op == MIR_OP_ATOMIC_RMW ||
                    in->op == MIR_OP_ATOMIC_CAS) {
                    if (in->mem_order == WKY_ORD_RELEASE || in->mem_order == WKY_ORD_ACQ_REL ||
                        in->mem_order == WKY_ORD_SEQ_CST) {
                        st &= (unsigned char)~1u;
                    } else if (!(st & 4u) && (st & 1u)) {
                        rep->err_line = in->line; rep->err_col = in->col;
                        snprintf(err_buf, err_cap,
                                 "concurrency: '%s' (line %u) writes shared payload before non-Release atomic operation without Release/SeqCst ordering or Release fence (ARM64 publication race)",
                                 fn->name, in->line);
                        return WKY_CONC_WEAK_MEM_ORDER;
                    }
                    if ((in->op == MIR_OP_ATOMIC_RMW || in->op == MIR_OP_ATOMIC_CAS) &&
                        (in->mem_order == WKY_ORD_ACQUIRE || in->mem_order == WKY_ORD_ACQ_REL ||
                         in->mem_order == WKY_ORD_SEQ_CST))
                        st &= (unsigned char)~2u;
                    continue;
                }
                if (in->op == MIR_OP_ATOMIC_LOAD) {
                    if (in->mem_order == WKY_ORD_ACQUIRE || in->mem_order == WKY_ORD_SEQ_CST)
                        st &= (unsigned char)~2u;
                    else if (in->mem_order == WKY_ORD_RELAXED && !(st & 4u))
                        st |= 2u;
                    continue;
                }
                if (in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT ||
                    in->op == MIR_OP_SLICE_FILL || in->op == MIR_OP_SLICE_COPY ||
                    in->op == MIR_OP_SLICE_SORT || in->op == MIR_OP_GLOBAL_STORE) {
                    if (!(st & 4u) && in->has_dst_path && in->dst_path.root_local < lc &&
                        is_shared_mut[in->dst_path.root_local]) {
                        st |= 1u;
                    }
                    if (!(st & 4u) && in->op == MIR_OP_GLOBAL_STORE) {
                        st |= 1u;
                    }
                }
                if (in->op == MIR_OP_LOAD || in->op == MIR_OP_COPY) {
                    if (!(st & 4u) && (st & 2u) &&
                        in->has_src_path && in->src_path.root_local < lc &&
                        is_shared_mut[in->src_path.root_local]) {
                        rep->err_line = in->line; rep->err_col = in->col;
                        snprintf(err_buf, err_cap,
                                 "concurrency: '%s' (line %u) reads shared payload after Relaxed atomic load without Acquire/SeqCst ordering or Acquire fence (ARM64 visibility race)",
                                 fn->name, in->line);
                        return WKY_CONC_WEAK_MEM_ORDER;
                    }
                }
            }
            out_bits[bi] = st;
            const MirTerm *t = &blk->term;
            if (t->kind == MIR_TERM_BR && t->target < nb) {
                unsigned char nv = (unsigned char)(in_bits[t->target] | st);
                if (nv != in_bits[t->target]) { in_bits[t->target] = nv; changed = 1; }
            } else if (t->kind == MIR_TERM_COND_BR) {
                if (t->target < nb) {
                    unsigned char nv = (unsigned char)(in_bits[t->target] | st);
                    if (nv != in_bits[t->target]) { in_bits[t->target] = nv; changed = 1; }
                }
                if (t->else_target < nb) {
                    unsigned char nv = (unsigned char)(in_bits[t->else_target] | st);
                    if (nv != in_bits[t->else_target]) { in_bits[t->else_target] = nv; changed = 1; }
                }
            }
        }
        if (!changed) break;
    }
    return WKY_CONC_OK;
}

/* Phase 6: SeqCst default — Relaxed banned everywhere; weak Acquire/Release/AcqRel forbidden
 * outside certified @progress(lock_free|wait_free) functions (@linearizable alone is insufficient). */
WkyConcStatus check_seqcst_policy(const MirFunc *fn, WkyConcReport *rep,
                                  char *err_buf, size_t err_cap) {
    if (!fn || fn->is_extern || !fn->block_count) return WKY_CONC_OK;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op != MIR_OP_ATOMIC_LOAD && in->op != MIR_OP_ATOMIC_STORE &&
                in->op != MIR_OP_ATOMIC_CAS && in->op != MIR_OP_ATOMIC_RMW &&
                in->op != MIR_OP_ATOMIC_FENCE) continue;
            if (in->mem_order == WKY_ORD_RELAXED) {
                /* Permit explicit memory_order.relaxed on first-class atomic<T> outside
                 * @linearizable and @progress(lock_free|wait_free) sync boundaries. */
                if (in->atomic_from_typed &&
                    !fn->assurance.linearizable_state &&
                    fn->assurance.progress_class == WKY_PROG_NONE &&
                    in->op != MIR_OP_ATOMIC_FENCE) {
                    continue;
                }
                if (in->atomic_from_typed &&
                    (fn->assurance.progress_class == WKY_PROG_LOCK_FREE ||
                     fn->assurance.progress_class == WKY_PROG_WAIT_FREE ||
                     fn->assurance.progress_class == WKY_PROG_OBSTRUCTION_FREE)) {
                    continue; /* validated strictly inside check_nonblocking_body */
                }
                rep->err_line = in->line; rep->err_col = in->col;
                snprintf(err_buf, err_cap,
                         "concurrency: '%s' (line %u) forbids Relaxed atomic ordering (Phase 6 requires SeqCst outside certified lock-free/wait-free code)",
                         fn->name, in->line);
                return WKY_CONC_WEAK_MEM_ORDER;
            }
            if (fn->assurance.progress_class != WKY_PROG_LOCK_FREE &&
                fn->assurance.progress_class != WKY_PROG_WAIT_FREE &&
                fn->assurance.progress_class != WKY_PROG_OBSTRUCTION_FREE &&
                in->mem_order != WKY_ORD_SEQ_CST) {
                if (in->atomic_from_typed && !fn->assurance.linearizable_state) continue;
                rep->err_line = in->line; rep->err_col = in->col;
                snprintf(err_buf, err_cap,
                         "concurrency: '%s' (line %u) uses non-SeqCst atomic ordering without @progress(lock_free|wait_free) (@linearizable alone cannot justify weak memory orders)",
                         fn->name, in->line);
                return WKY_CONC_WEAK_MEM_ORDER;
            }
        }
    }
    return WKY_CONC_OK;
}

/* --- Pass 3: @progress(wait_free) & @progress(lock_free) anti-spinlock & weak-mem verifier --- */
int cfg_find_back_edges(const MirFunc *fn, uint32_t u, unsigned char *color,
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
void collect_loop_blocks(const MirFunc *fn, uint32_t hdr, uint32_t src, unsigned char *in_loop) {
    uint32_t bc = fn->block_count;
    memset(in_loop, 0, bc);
    in_loop[hdr] = 1;
    if (hdr == src) return;
    uint32_t *stack = malloc(sizeof(uint32_t) * (bc ? bc : 1));
    if (!stack) return;
    uint32_t sp = 0;
    in_loop[src] = 1;
    stack[sp++] = src;
    while (sp > 0) {
        uint32_t v = stack[--sp];
        for (uint32_t b = 0; b < bc; ++b) {
            if (in_loop[b]) continue;
            const MirTerm *t = &fn->blocks[b].term;
            int goes = (t->kind == MIR_TERM_BR && t->target == v) ||
                       (t->kind == MIR_TERM_COND_BR && (t->target == v || t->else_target == v));
            if (goes) {
                in_loop[b] = 1;
                stack[sp++] = b;
            }
        }
    }
    free(stack);
}

/* Check if `fn` (or a transitive callee) writes `param_idx` via ATOMIC_STORE, ATOMIC_CAS,
 * or plain non-atomic STORE/REINIT (catches both atomic & plain-write spinlock unlocks + races!). */
int callee_writes_param_any(const MirModule *mod, const MirFunc *fn,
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

int conc_bv_sort(const MirType *t, DxSort *out) {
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
    case MIR_TY_I128: *out = (DxSort){ .kind = DX_SORT_BV, .width = 128, .is_signed = 1 }; return 1;
    case MIR_TY_U128: *out = (DxSort){ .kind = DX_SORT_BV, .width = 128, .is_signed = 0 }; return 1;
    default: return 0;
    }
}


const char *conc_coerce_bv(Arena *a, const ConcSym *v, DxSort dst) {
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
WkyConcStatus check_cas_semantic_progress(Arena *arena, const MirFunc *fn,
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
                            st[in->dst_local] = (ConcSym){
                                .sym = fmt_s(arena, "(_ bv%s %u)", dp, ds.width),
                                .sort = ds, .valid = 1, .has_param = 0, .pure_param = 1
                            };
                        } else {
                            uint64_t uv = (uint64_t)in->int_imm;
                            if (ds.width < 64) uv &= ((1ULL << ds.width) - 1ULL);
                            st[in->dst_local] = (ConcSym){
                                .sym = fmt_s(arena, "(_ bv%llu %u)", (unsigned long long)uv, ds.width),
                                .sort = ds, .valid = 1, .has_param = 0, .pure_param = 1
                            };
                        }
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

