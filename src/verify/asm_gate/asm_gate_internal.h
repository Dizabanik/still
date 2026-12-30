#pragma once
/* Auto-split internal header for src/verify/asm_gate.c (verbatim declarations). */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif

#include "still/asm_gate.h"
#include <ctype.h>
#include <errno.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;
typedef struct {
    uint64_t addr;
    char *mnem;
    char *ops;
    int is_uncond_br;
    int is_cond_br;
    int is_tail_call;
    int is_ret;
    int is_dit_set1;
    int is_dit_clear;
    int is_isb;
    int is_lfence;
    int is_prologue;
    int is_epilogue;
    int has_br_target;
    uint64_t br_target;
    int is_stack_write;
    int is_stack_zero;
    uint64_t slot_key1;
    int has_slot2;
    uint64_t slot_key2;
    uint32_t vec_def_mask;
    uint32_t vec_zero_mask;
    uint32_t avx_def_mask;   /* x86-64 ymm0..15 / zmm0..31 upper lanes (>128-bit) */
    uint32_t avx_zero_mask;  /* cleared by VEX/EVEX full-width zero or vzeroupper/vzeroall */
    uint8_t kreg_def_mask;   /* x86-64 AVX-512 opmask registers k0..k7 */
    uint8_t kreg_zero_mask;  /* cleared only by unmasked kxor{b,w,d,q} %kN, %kN, %kD */
    uint32_t gpr_def_mask;
    uint32_t gpr_zero_mask;
} AsmInsn;
typedef struct {
    const char *name;      /* normalized (leading '_' stripped on Mach-O) */
    const char *raw_name;
    uint64_t frame_bytes;
    const char **callees;
    uint32_t callee_count;
    uint32_t callee_cap;
    AsmInsn *insns;
    uint32_t insn_count;
    uint32_t insn_cap;
    int has_trap;
    int has_precond_trap;
    const char *trap_detail;
    int has_dyn_alloca;
    int has_indirect;
    int has_ct_viol;
    const char *ct_detail;
    int has_dit_enable;
    int has_stack_zero;
} AsmFunc;
typedef struct {
    uint64_t addr;
    const char *name;
    int is_global;
} SymMap;

/* Cross-unit internal linkage declarations. */
void add_callee(Arena *arena, AsmFunc *fn, const char *callee);
void add_func_insn(Arena *arena, AsmFunc *fn, const AsmInsn *in);
WkyAsmStatus asm_enrich_fail(const MirModule *mir, const MirFunc *mf,
                                    const AsmFunc *af, WkyAsmReport *rep,
                                    WkyAsmStatus st, const char *hint,
                                    char *err_buf, size_t err_cap);
WkyAsmStatus calc_stack_dfs(AsmFunc *funcs, uint32_t count, AsmFunc *cur,
                                   const MirModule *mir,
                                   unsigned char *vis, uint64_t *memo,
                                   const AsmFunc **stack, uint32_t depth, uint32_t stack_cap,
                                   int *hit_cycle_out,
                                   uint64_t *out_bytes,
                                   char *err_buf, size_t err_cap);
void classify_arm64_gpr(const char *mnem, const char *ops,
                               uint32_t *def_mask, uint32_t *zero_mask);
void classify_arm64_vec(const char *mnem, const char *ops,
                               uint32_t *def_mask, uint32_t *zero_mask);
void classify_x86_regs_and_stack(const char *mnem, const char *ops, AsmInsn *ai);
WkyAsmArch detect_arch(const char *text, WkyAsmArch hint);
const char *extract_branch_target(Arena *arena, const char *ops, int *is_intra_offset);
int find_insn_by_addr(const AsmFunc *fn, uint64_t addr);
AsmFunc *find_trap_dfs(AsmFunc *funcs, uint32_t count, AsmFunc *cur,
                              unsigned char *vis, const MirFunc *sibling_caller);
int is_arm64_callee_saved_pair(const char *ops);
int is_arm64_frame_record_pair(const char *ops);
int is_arm64_var_indexed_mem(const char *mnem, const char *ops);
int is_ct_unsafe_helper(const char *sym);
int is_precond_trap_callee(const char *sym);
int is_stack_probe_helper(const char *sym);
int is_trap_callee(const char *sym);
int is_x86_var_indexed_mem(const char *ops);
const char *lookup_sym_addr(const SymMap *syms, uint32_t count, uint64_t addr);
const char *norm_sym(const char *s);
int parse_arm64_stack_slots(const char *mnem, const char *ops,
                                   uint64_t *k1, int *has2, uint64_t *k2);
int parse_hex_branch_addr(const char *ops, uint64_t *addr_out);
int parse_imm_val(const char *s, uint64_t *out);
int parse_insn_line_ex(char *line, uint64_t *addr_out,
                              char **mnem_out, char **ops_out);
const char *parse_reloc_target(Arena *arena, const char *line);
int parse_sym_header(const char *line, uint64_t *addr_out, char *out, size_t cap);
int parse_symtab_line(Arena *arena, const char *line, SymMap *out);
int slot_index_of(uint64_t *table, uint32_t *count, uint64_t key);
const char *strip_proven_sym(const char *s);
WkyAsmStatus verify_arm64_ct_cfg(Arena *arena, const AsmFunc *af,
                                        int check_dit, int check_scrub, int is_void_ret,
                                        char *err_buf, size_t err_cap);
WkyAsmStatus verify_x86_ct_cfg(Arena *arena, const AsmFunc *af,
                                      int check_dit, int check_scrub, int is_void_ret,
                                      char *err_buf, size_t err_cap);
