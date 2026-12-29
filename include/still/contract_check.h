#ifndef STILL_CONTRACT_CHECK_H
#define STILL_CONTRACT_CHECK_H

#include "still/arena.h"
#include "still/mir.h"
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

typedef enum {
    WKY_CONTRACT_OK = 0,
    WKY_CONTRACT_VIOLATED = 1,
    WKY_CONTRACT_UNSUPPORTED_LOOP = 2,
    WKY_CONTRACT_SOLVER_ERROR = 3
} WkyContractStatus;

typedef struct {
    int enable_cache;           /* 1 = use per-function content-addressed VC cache */
    const char *cache_dir;      /* default ".wky-cache/shards" when NULL */
} WkyContractCacheOpts;

typedef struct {
    uint32_t funcs_checked;
    uint32_t cache_hits;
    uint32_t cache_misses;
    uint32_t cache_writes;
    uint32_t cache_tampered;
    uint32_t insns_proved_trap_free;
    uint32_t obligations_checked;
    double elapsed_ms;
} WkyContractCacheStats;

typedef struct {
    const char *file;
    uint32_t line;
    uint32_t col;
    const char *func_name;
    const char *category;       /* false_claim | missing_fact | contradictory_assumptions | unsupported_semantics | solver_limit | invalid_certificate */
    const char *kind;           /* e.g. "requires", "ensures", "overflow", "div0", "bounds", "loop", "cache" */
    const char *expr;           /* failing obligation / contract expression */
    const char *counterexample; /* abstract SMT solver model if SAT (not replayed) */
    const char *hint;           /* actionable remediation hint */
} WkyContractDiag;

/* Verify `@boundary` / `@strong_fault_rollback` / `@no_abort` functions (and
 * any function carrying `@requires` or `@ensures` when `verify_all_contracted`
 * is non-zero) against their `wky_mir` bodies via Z3 SMT or cvc5 CPC + Ethos:
 *   - `@requires(x) => @ensures(x, ret)`
 *   - `@no_abort` arithmetic overflow, div/mod-by-zero, signed INT_MIN/-1, shift UB, bounds, arr.pair
 *   - canonical counted `for` loops (inductive range invariant; non-counted loops fail closed)
 *   - callee `@requires(...)` preconditions at direct call sites
 *   - sets `MIR_INSN_PROVED_TRAP_FREE` ONLY on discharged instructions when not `--draft`/`@draft`
 *   - optional per-function Merkle VC cache under `.wky-cache/shards/`
 * Fail-closed on solver errors, timeouts, tampered cache shards, or unverified loops. */
WkyContractStatus wky_verify_module_contracts_ex(Arena *arena,
                                                 MirModule *mod,
                                                 int verify_all_contracted,
                                                 const WkyContractCacheOpts *cache_opts,
                                                 WkyContractCacheStats *stats_out,
                                                 WkyContractDiag *diag_out,
                                                 char *err_buf, size_t err_cap);

typedef enum {
    WKY_COV_VERIFIED = 0,
    WKY_COV_ERASED = 1,
    WKY_COV_REJECTED_IN_VERIFIED = 2
} WkyCovStatus;

typedef struct {
    MirOpcode op;
    const char *name;
    WkyCovStatus status;
    const char *obligations;
    const char *assumptions;
} WkyMirOpCoverage;

const WkyMirOpCoverage *wky_mir_opcode_coverage(MirOpcode op);
uint32_t wky_mir_opcode_coverage_count(void);
int wky_mir_func_requires_is_runtime_evaluable(Arena *arena, const MirModule *mod, const MirFunc *fn);
void wky_verify_print_inventory(FILE *out, const MirModule *mod, int json);
void wky_verify_print_contract_explain(FILE *out, const MirModule *mod, int json);
const char *wky_func_root_status(const MirModule *mod, const MirFunc *fn);

WkyContractStatus wky_verify_module_contracts(Arena *arena,
                                              MirModule *mod,
                                              int verify_all_contracted,
                                              char *err_buf, size_t err_cap);

#endif
