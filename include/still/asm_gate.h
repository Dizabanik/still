#ifndef STILL_ASM_GATE_H
#define STILL_ASM_GATE_H

#include "still/arena.h"
#include "still/mir.h"
#include <stddef.h>
#include <stdint.h>

typedef enum {
    WKY_ASM_ARCH_UNKNOWN = 0,
    WKY_ASM_ARCH_ARM64,
    WKY_ASM_ARCH_X86_64
} WkyAsmArch;

typedef enum {
    WKY_ASM_OK = 0,
    WKY_ASM_TRAP_FOUND = 1,
    WKY_ASM_STACK_EXCEEDED = 2,
    WKY_ASM_DYNAMIC_ALLOCA = 3,
    WKY_ASM_INDIRECT_CALL = 4,
    WKY_ASM_RECURSION = 5,
    WKY_ASM_CT_VIOLATION = 6,
    WKY_ASM_TOOL_ERROR = 7
} WkyAsmStatus;

typedef struct WkyAsmReport {
    WkyAsmArch arch;
    uint32_t funcs_checked;
    uint64_t worst_stack_bytes;
    const char *worst_func;
    /* Populated on violation for exact .wky file:line:col + JSON diagnostics. */
    const char *err_file;
    uint32_t err_line;
    uint32_t err_col;
    const char *err_func;
    const char *err_hint;
} WkyAsmReport;

/* Check disassembled object text directly (supports ARM64 & x86-64).
 * When `mir` is non-NULL, checks `@boundary` / `@no_abort` / `@secret` functions
 * and honors per-function `@max_stack(N)`. Otherwise checks all symbols using
 * `default_max_stack`. */
WkyAsmStatus wky_asm_gate_check_text(Arena *arena,
                                     const char *disasm_text,
                                     WkyAsmArch arch_hint,
                                     const MirModule *mir,
                                     uint64_t default_max_stack,
                                     int check_ct_all,
                                     WkyAsmReport *report_out,
                                     char *err_buf, size_t err_cap);

/* Disassemble `obj_path` via `llvm-objdump -d` and verify post-O3 machine code. */
WkyAsmStatus wky_asm_gate_check_file(Arena *arena,
                                     const char *obj_path,
                                     const MirModule *mir,
                                     uint64_t default_max_stack,
                                     int check_ct_all,
                                     WkyAsmReport *report_out,
                                     char *err_buf, size_t err_cap);

#endif
