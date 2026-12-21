#ifndef STILL_SPEC_BINDER_H
#define STILL_SPEC_BINDER_H

#include "still/arena.h"
#include "still/mir.h"
#include <stddef.h>
#include <stdint.h>

typedef enum {
    WKY_BIND_OK = 0,
    WKY_BIND_MISSING_EXPORT = 1,
    WKY_BIND_SIGNATURE_MISMATCH = 2,
    WKY_BIND_ASSURANCE_MISMATCH = 3,
    WKY_BIND_ABI_MISMATCH = 4,
    WKY_BIND_SIMULATION_MISSING = 5
} WkyBindStatus;

typedef struct {
    const char *struct_name;
    uint64_t total_size;
    uint64_t align;
    uint64_t pad_bytes;
    uint32_t field_offsets[64];
    uint32_t field_count;
} WkyAbiLayout;

typedef struct {
    uint32_t bound_funcs;
    uint32_t abi_structs_checked;
    uint32_t opaque_modules_checked;
    char abi_digest_hex[65];
} WkyBindReport;

/* Compute exact C Value-ABI layout (offsets, size, align, padding bytes) for a MirStruct. */
int wky_abi_compute_layout(const MirModule *mod, const MirStruct *st, WkyAbiLayout *out);

/* Bind locked `*-spec` MirModule to untrusted `*-impl` MirModule directly on flat wky_mir:
 *   1. Exact export/signature/mode/from/holds/assurance binding
 *   2. Byte-for-byte Value-ABI layout verification on `@c_layout` structs
 *   3. Module-level `(Inv_M, View_M)` simulation check on opaque structs */
WkyBindStatus wky_spec_bind_modules(Arena *arena,
                                    const MirModule *spec_mod,
                                    const MirModule *impl_mod,
                                    WkyBindReport *report_out,
                                    char *err_buf, size_t err_cap);

/* Emit hardened `extern "C"` entrypoint wrapper shells (NULL checks, overflow-safe
 * pairwise pointer disjointness, 1-bit atomic reentrancy guard, and zeroed outbound
 * struct padding bytes) for every exported `@boundary` / `pub` function. */
int wky_emit_c_entrypoint_shells(const MirModule *mod, const char *out_path,
                                 char *err_buf, size_t err_cap);

#endif
