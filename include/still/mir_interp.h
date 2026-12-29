#ifndef STILL_MIR_INTERP_H
#define STILL_MIR_INTERP_H

#include "still/mir.h"
#include <stddef.h>
#include <stdint.h>

typedef enum {
    WKY_INTERP_OK = 0,
    WKY_INTERP_TRAP_OVERFLOW = 1,
    WKY_INTERP_TRAP_DIV0 = 2,
    WKY_INTERP_TRAP_SHIFT = 3,
    WKY_INTERP_STEP_LIMIT = 4,
    WKY_INTERP_ERROR = 5
} WkyInterpStatus;

/* Deterministic flat wky_mir reference interpreter for differential fuzzing
 * against LLVM -O3 native binaries. Executes exact checked signed arithmetic,
 * wrapping bitwise ops, shift-count traps, comparisons, casts, branches, and
 * direct calls. */
WkyInterpStatus mir_interp_call(const MirModule *mod,
                                const char *func_name,
                                const uint64_t *args,
                                uint32_t arg_count,
                                uint64_t max_steps,
                                uint64_t *result_out,
                                char *err_buf, size_t err_cap);

WkyInterpStatus mir_interp_call_u128(const MirModule *mod,
                                     const char *func_name,
                                     const unsigned __int128 *args,
                                     uint32_t arg_count,
                                     uint64_t max_steps,
                                     unsigned __int128 *result_out,
                                     char *err_buf, size_t err_cap);

#endif
