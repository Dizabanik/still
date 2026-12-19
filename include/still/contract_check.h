#ifndef STILL_CONTRACT_CHECK_H
#define STILL_CONTRACT_CHECK_H

#include "still/arena.h"
#include "still/mir.h"
#include <stddef.h>

typedef enum {
    WKY_CONTRACT_OK = 0,
    WKY_CONTRACT_VIOLATED = 1,
    WKY_CONTRACT_UNSUPPORTED_LOOP = 2,
    WKY_CONTRACT_SOLVER_ERROR = 3
} WkyContractStatus;

/* Verify `@boundary` functions (and any function carrying `@requires` or
 * `@ensures` when `verify_all_contracted` is non-zero) against their `wky_mir`
 * bodies via Z3 SMT:
 *   - `@requires(x) => @ensures(x, ret)`
 *   - `@no_abort` arithmetic overflow, div/mod-by-zero, signed INT_MIN/-1, shift UB
 *   - callee `@requires(...)` preconditions at direct call sites
 * Fail-closed on solver errors, timeouts, or loops lacking inductive proofs. */
WkyContractStatus wky_verify_module_contracts(Arena *arena,
                                              const MirModule *mod,
                                              int verify_all_contracted,
                                              char *err_buf, size_t err_cap);

#endif
