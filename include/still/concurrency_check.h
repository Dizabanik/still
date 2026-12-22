#ifndef STILL_CONCURRENCY_CHECK_H
#define STILL_CONCURRENCY_CHECK_H

#include "still/arena.h"
#include "still/mir.h"
#include <stddef.h>
#include <stdint.h>

typedef enum {
    WKY_CONC_OK = 0,
    WKY_CONC_DEADLOCK_ORDER = 1,
    WKY_CONC_LOCK_IMBALANCE = 2,
    WKY_CONC_LOCK_LEVEL_EXCEEDED = 3,
    WKY_CONC_SECRET_LOCK = 4,
    WKY_CONC_LINEARIZABLE_VIOLATION = 5,
    WKY_CONC_SHARD_BOUNDS = 6,
    WKY_CONC_SHARD_NOT_SURJECTIVE = 7,
    WKY_CONC_SHARD_GLOBAL_LOCK = 8,
    WKY_CONC_SHARD_CACHELINE = 9,
    WKY_CONC_LOCK_FREE_VIOLATION = 10,
    WKY_CONC_WEAK_MEM_ORDER = 11,
    WKY_CONC_SOLVER_ERROR = 12
} WkyConcStatus;

typedef struct {
    uint32_t funcs_checked;
    uint32_t lock_ops_checked;
    uint32_t sharded_funcs_certified;
    uint32_t lock_free_funcs_checked;
    uint32_t wait_free_funcs_checked;
    uint32_t linearizable_funcs_checked;
    int cpc_ethos_certified;
    /* Populated on failure for exact file:line:col + JSON diagnostics. */
    const char *err_file;
    uint32_t err_line;
    uint32_t err_col;
    uint32_t sec_line;
    uint32_t sec_col;
    const char *sec_msg;
    const char *err_func;
    const char *err_hint;
} WkyConcReport;

/* Verify all Phase 4 concurrency obligations across a MIR module:
 *   1. Intra-CFG + inter-procedural strict ascending lock-level ordering (deadlock freedom)
 *   2. Balanced lock release on every RET and FAULT_RET exit + @lock_level(N) ceiling
 *   3. Secret-lock isolation (ban locks in @secret functions)
 *   4. @linearizable(State) lock fast path / explicit @linearize discharge
 *   5. @progress(sharded(K)): zero global locks, @align(64) cache-line isolation,
 *      actual MIR SSA bounds proof + constructive surjectivity across all K shards
 *      (certified via cvc5 1.5.0 CPC + Ethos 0.3.0 under mod->strict_cert!)
 *   6. @progress(wait_free) & @progress(lock_free): zero locks, CAS-guarded back-edges,
 *      disguised spinlock rejection, weak-memory ordering check (no Relaxed linearize). */
WkyConcStatus wky_concurrency_verify_module(Arena *arena,
                                            const MirModule *mod,
                                            WkyConcReport *report_out,
                                            char *err_buf, size_t err_cap);

#endif
