#ifndef STILL_WKY_VCC_H
#define STILL_WKY_VCC_H

#include "still/mir.h"
#include <stddef.h>
#include <stdint.h>

/* =========================================================================
 * Phase 5: wky-vcc — Standalone Zero-LLVM Lean-Verified Native Backend
 *
 * Compiles verified flat `wky_mir` directly to native ARM64 or x86-64
 * machine code (Mach-O 64-bit relocatable `.o` or ELF64 `.o`) without
 * touching LLVM 21, and emits a deterministic Lean 4 translation-certificate
 * module proving bit-for-bit byte equality with `lean/WkyVcc/`.
 *
 * Also supports Rattle-style `@asm_verified(arm64|x86_64, "<hex>")`
 * functions whose verified machine bytes are embedded directly into `.text`,
 * audited by `wky-asm-gate`, and exported for Lean 4 ISA verification.
 * ========================================================================= */

typedef enum {
    WKY_VCC_ARCH_ARM64  = 0,
    WKY_VCC_ARCH_X86_64 = 1
} WkyVccArch;

typedef enum {
    WKY_VCC_FMT_MACHO = 0,
    WKY_VCC_FMT_ELF   = 1
} WkyVccFormat;

typedef struct WkyVccConfig {
    WkyVccArch arch;
    WkyVccFormat format;
    int proved_no_abort;    /* 1 if SMT/cvc5+Ethos already proved @no_abort obligations */
    int only_certified;     /* 1 to emit only @certified_binary / @asm_verified funcs */
} WkyVccConfig;

typedef struct WkyVccReport {
    uint32_t funcs_emitted;
    uint32_t asm_verified_emitted;
    uint32_t secret_funcs_emitted;
    size_t text_bytes;
    char text_sha256[65];
} WkyVccReport;

/* Compile `mod` directly to a linkable native `.o` file (Mach-O ARM64 or ELF64 ARM64/x86-64)
 * with ZERO LLVM calls, and optionally emit a Lean 4 translation certificate at `lean_cert_path`.
 * Returns 1 on success, 0 on error (writing reason into `err_buf`). */
int wky_vcc_emit_module(Arena *arena,
                        const MirModule *mod,
                        const WkyVccConfig *cfg,
                        const char *obj_path,
                        const char *lean_cert_path,
                        WkyVccReport *report_out,
                        char *err_buf, size_t err_cap);

#endif /* STILL_WKY_VCC_H */
