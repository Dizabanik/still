#include "asm_gate_internal.h"

/* AT&T syntax puts the destination last. A source like 8(%rsp)
 * reads a stack slot without changing the stack pointer. */
static int x86_rsp_destination(const char *ops) {
    const char *dst = strrchr(ops, ',');
    if (!dst) return 0;
    ++dst;
    while (isspace((unsigned char)*dst)) ++dst;
    return !strncmp(dst, "%rsp", 4) && (!dst[4] || isspace((unsigned char)dst[4]));
}

/* A scalar expression cannot introduce a call to one of its caller's
 * other MIR callees. Keep the conservative walk for anything that can
 * call code (including implicit calls, e.g. destructors). */
static int asm_scalar_leaf(const MirFunc *fn) {
    /* Wide arithmetic, aggregates and floats can lower to support calls. */
    for (uint32_t i = 0; i < fn->local_count; ++i) {
        const MirType *ty = fn->locals[i].type;
        if (!ty || ty->kind < MIR_TY_BOOL || ty->kind > MIR_TY_U64) return 0;
    }
    for (uint32_t b = 0; b < fn->block_count; ++b) {
        const MirBlock *block = &fn->blocks[b];
        for (uint32_t i = 0; i < block->inst_count; ++i) {
            switch (block->insts[i].op) {
            case MIR_OP_NOP: case MIR_OP_CONST_INT: case MIR_OP_CONST_BOOL:
            case MIR_OP_COPY: case MIR_OP_LOAD: case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP: case MIR_OP_UNOP: case MIR_OP_CMP:
            case MIR_OP_CAST:
                break;
            default:
                return 0;
            }
        }
    }
    return fn->block_count != 0;
}

WkyAsmStatus wky_asm_gate_check_text(Arena *arena,
                                     const char *disasm_text,
                                     WkyAsmArch arch_hint,
                                     const MirModule *mir,
                                     uint64_t default_max_stack,
                                     int check_ct_all,
                                     WkyAsmReport *report_out,
                                     char *err_buf, size_t err_cap) {
    if (report_out) memset(report_out, 0, sizeof(*report_out));
    if (!disasm_text || !*disasm_text) {
        snprintf(err_buf, err_cap, "empty disassembly output");
        return WKY_ASM_TOOL_ERROR;
    }
    WkyAsmArch arch = detect_arch(disasm_text, arch_hint);
    if (arch == WKY_ASM_ARCH_UNKNOWN) {
        snprintf(err_buf, err_cap, "could not detect target architecture (ARM64/x86-64) from disassembly");
        return WKY_ASM_TOOL_ERROR;
    }
    if (report_out) report_out->arch = arch;

    AsmFunc *funcs = NULL;
    uint32_t fc = 0, fcap = 0;
    AsmFunc *cur = NULL;
    SymMap *symtab = NULL;
    uint32_t sym_cnt = 0, sym_cap = 0;
    int in_symtab = 0;

    char *copy = arena_strdup(arena, disasm_text);
    char *cursor = copy;
    while (*cursor) {
        char *line = cursor;
        char *nl = strchr(cursor, '\n');
        if (nl) { *nl = '\0'; cursor = nl + 1; }
        else cursor += strlen(cursor);

        if (!strncmp(line, "SYMBOL TABLE:", 13)) { in_symtab = 1; continue; }
        if (!strncmp(line, "Disassembly of section", 22)) { in_symtab = 0; continue; }
        if (in_symtab) {
            SymMap sm;
            if (parse_symtab_line(arena, line, &sm)) {
                if (sym_cnt == sym_cap) {
                    uint32_t nc = sym_cap ? sym_cap * 2 : 16;
                    SymMap *ns = arena_alloc(arena, sizeof(*ns) * nc);
                    if (sym_cnt) memcpy(ns, symtab, sizeof(*ns) * sym_cnt);
                    symtab = ns;
                    sym_cap = nc;
                }
                symtab[sym_cnt++] = sm;
            }
            continue;
        }

        char sym_buf[256];
        uint64_t hdr_addr = 0;
        if (parse_sym_header(line, &hdr_addr, sym_buf, sizeof(sym_buf))) {
            const char *resolved = (!strncmp(sym_buf, "ltmp", 4) && isdigit((unsigned char)sym_buf[4]))
                                       ? lookup_sym_addr(symtab, sym_cnt, hdr_addr)
                                       : NULL;
            const char *use_name = resolved ? resolved : sym_buf;
            if (fc == fcap) {
                uint32_t nc = fcap ? fcap * 2 : 16;
                AsmFunc *nf = arena_alloc(arena, sizeof(*nf) * nc);
                if (fc) memcpy(nf, funcs, sizeof(*nf) * fc);
                funcs = nf;
                fcap = nc;
            }
            cur = &funcs[fc++];
            memset(cur, 0, sizeof(*cur));
            cur->raw_name = arena_strdup(arena, use_name);
            cur->name = arena_strdup(arena, norm_sym(use_name));
            continue;
        }
        if (!cur) continue;
        /* Check relocation lines emitted by `llvm-objdump -d -r` (essential on Mach-O/ELF!). */
        const char *rtgt = parse_reloc_target(arena, line);
        if (rtgt) {
            /* If the immediately preceding instruction was an unconditional branch (`b` on ARM64
             * or `jmp`/`jmpq` on x86-64) targeting an external symbol, flag it as a tail call! */
            if (cur->insn_count > 0 && strcmp(rtgt, cur->name) != 0) {
                AsmInsn *prev = &cur->insns[cur->insn_count - 1];
                if (!strcmp(prev->mnem, "b") || !strcmp(prev->mnem, "jmp") || !strcmp(prev->mnem, "jmpq")) {
                    prev->is_tail_call = 1;
                    prev->is_uncond_br = 0;
                }
            }
            if (is_trap_callee(rtgt)) {
                cur->has_trap = 1;
                cur->trap_detail = rtgt;
            } else if (is_precond_trap_callee(rtgt)) {
                cur->has_precond_trap = 1;
            } else if (is_ct_unsafe_helper(rtgt)) {
                cur->has_ct_viol = 1;
                cur->ct_detail = rtgt;
                add_callee(arena, cur, rtgt);
            } else if (is_stack_probe_helper(rtgt)) {
                /* Track probe helpers explicitly (allowed for static frames, audited in CT). */
                add_callee(arena, cur, rtgt);
            } else if (strcmp(rtgt, cur->name) != 0) {
                add_callee(arena, cur, rtgt);
            }
            continue;
        }
        uint64_t insn_addr = 0;
        char *mnem = NULL, *ops = NULL;
        if (!parse_insn_line_ex(line, &insn_addr, &mnem, &ops)) continue;

        /* Normalize mnemonic to lowercase for safe matching. */
        for (char *q = mnem; *q; ++q) *q = (char)tolower((unsigned char)*q);

        if (arch == WKY_ASM_ARCH_ARM64) {
            AsmInsn ai;
            memset(&ai, 0, sizeof(ai));
            ai.addr = insn_addr;
            ai.mnem = mnem;
            ai.ops = ops;
            if (!strcmp(mnem, "msr") && (strstr(ops, "dit") || strstr(ops, "DIT"))) {
                if (strstr(ops, "#1") || strstr(ops, "#0x1")) {
                    ai.is_dit_set1 = 1;
                    cur->has_dit_enable = 1;
                } else if (strstr(ops, "#0") || strstr(ops, "#0x0")) {
                    ai.is_dit_clear = 1;
                }
            } else if (!strcmp(mnem, "isb")) {
                ai.is_isb = 1;
            } else if (!strcmp(mnem, "ret") || !strcmp(mnem, "retaa") || !strcmp(mnem, "retab")) {
                ai.is_ret = 1;
            } else if (!strcmp(mnem, "br") || !strcmp(mnem, "braa") || !strcmp(mnem, "brab") ||
                       !strcmp(mnem, "braaz") || !strcmp(mnem, "brabz")) {
                ai.is_tail_call = 1;
                cur->has_indirect = 1;
            } else if (!strcmp(mnem, "b") || !strncmp(mnem, "b.", 2) ||
                       !strcmp(mnem, "cbz") || !strcmp(mnem, "cbnz") ||
                       !strcmp(mnem, "tbz") || !strcmp(mnem, "tbnz")) {
                int intra = 0;
                const char *tgt = extract_branch_target(arena, ops, &intra);
                int is_cond = strcmp(mnem, "b") != 0;
                if (is_cond) {
                    ai.is_cond_br = 1;
                } else if (!intra && tgt && strcmp(tgt, cur->name) != 0) {
                    ai.is_tail_call = 1;
                } else {
                    ai.is_uncond_br = 1;
                }
                uint64_t baddr = 0;
                if (parse_hex_branch_addr(ops, &baddr)) {
                    ai.has_br_target = 1;
                    ai.br_target = baddr;
                }
            }
            int is_prologue_cs_save = (!cur->has_dit_enable && !strcmp(mnem, "stp") &&
                                       is_arm64_callee_saved_pair(ops));
            if ((!strcmp(mnem, "sub") && !strncmp(ops, "sp,", 3)) ||
                (!strcmp(mnem, "stp") && is_arm64_frame_record_pair(ops)) ||
                is_prologue_cs_save ||
                (!strcmp(mnem, "mov") && !strcmp(ops, "x29, sp")) ||
                (!strcmp(mnem, "add") && !strncmp(ops, "x29, sp,", 8))) {
                ai.is_prologue = 1;
            }
            if ((!strcmp(mnem, "add") && !strncmp(ops, "sp,", 3)) ||
                (!strcmp(mnem, "ldp") &&
                 (is_arm64_frame_record_pair(ops) || is_arm64_callee_saved_pair(ops)))) {
                ai.is_epilogue = 1;
            }
            if (!strcmp(mnem, "str") || !strcmp(mnem, "stp") || !strcmp(mnem, "stur")) {
                if (!is_arm64_frame_record_pair(ops) && !is_prologue_cs_save &&
                    parse_arm64_stack_slots(mnem, ops, &ai.slot_key1, &ai.has_slot2, &ai.slot_key2)) {
                    if (strstr(ops, "xzr") || strstr(ops, "wzr")) {
                        ai.is_stack_zero = 1;
                        cur->has_stack_zero = 1;
                    } else {
                        ai.is_stack_write = 1;
                    }
                }
            }
            classify_arm64_vec(mnem, ops, &ai.vec_def_mask, &ai.vec_zero_mask);
            classify_arm64_gpr(mnem, ops, &ai.gpr_def_mask, &ai.gpr_zero_mask);
            add_func_insn(arena, cur, &ai);

            if (!strcmp(mnem, "brk") || !strcmp(mnem, "udf") || !strcmp(mnem, "hlt")) {
                cur->has_trap = 1;
                cur->trap_detail = arena_strdup(arena, mnem);
            } else if (!strcmp(mnem, "sdiv") || !strcmp(mnem, "udiv") ||
                       !strncmp(mnem, "fdiv", 4) || !strncmp(mnem, "fsqrt", 5) ||
                       !strncmp(mnem, "frsqrte", 7) || !strncmp(mnem, "frecpe", 6) ||
                       !strncmp(mnem, "frsqrts", 7) || !strncmp(mnem, "frecps", 6)) {
                cur->has_ct_viol = 1;
                cur->ct_detail = arena_strdup(arena, mnem);
            } else if (!strcmp(mnem, "blr") || !strcmp(mnem, "blraa") || !strcmp(mnem, "blrab")) {
                cur->has_indirect = 1;
            } else if (!strcmp(mnem, "bl") || !strcmp(mnem, "b")) {
                int intra = 0;
                const char *tgt = extract_branch_target(arena, ops, &intra);
                if (tgt) {
                    if (is_trap_callee(tgt)) {
                        cur->has_trap = 1;
                        cur->trap_detail = tgt;
                    } else if (is_precond_trap_callee(tgt)) {
                        cur->has_precond_trap = 1;
                    } else if (is_ct_unsafe_helper(tgt)) {
                        cur->has_ct_viol = 1;
                        cur->ct_detail = tgt;
                        add_callee(arena, cur, tgt);
                    } else if (!strcmp(mnem, "bl") && !intra) {
                        add_callee(arena, cur, tgt);
                    } else if (!strcmp(mnem, "b") && !intra && strcmp(tgt, cur->name) != 0) {
                        add_callee(arena, cur, tgt);
                    }
                }
            } else if (!strcmp(mnem, "sub") && !strncmp(ops, "sp,", 3)) {
                const char *c1 = strchr(ops, ',');
                const char *c2 = c1 ? strchr(c1 + 1, ',') : NULL;
                if (c2) {
                    uint64_t imm = 0;
                    if (parse_imm_val(c2 + 1, &imm)) cur->frame_bytes += imm;
                    else if (!strstr(c2 + 1, "sp")) cur->has_dyn_alloca = 1;
                }
            } else if ((!strcmp(mnem, "stp") || !strcmp(mnem, "str")) && strstr(ops, "[sp, #-")) {
                const char *pos = strstr(ops, "[sp, #-");
                uint64_t imm = 0;
                if (parse_imm_val(pos + 7, &imm)) cur->frame_bytes += imm;
            }
        } else { /* WKY_ASM_ARCH_X86_64 */
            AsmInsn ai;
            memset(&ai, 0, sizeof(ai));
            ai.addr = insn_addr;
            ai.mnem = mnem;
            ai.ops = ops;
            if (!strcmp(mnem, "lfence")) {
                ai.is_lfence = 1;
            } else if (!strcmp(mnem, "ret") || !strcmp(mnem, "retq")) {
                ai.is_ret = 1;
            } else if (!strcmp(mnem, "jmp") || !strcmp(mnem, "jmpq")) {
                if (ops[0] == '*') {
                    ai.is_tail_call = 1;
                } else {
                    int intra = 0;
                    const char *tgt = extract_branch_target(arena, ops, &intra);
                    if (!intra && tgt && strcmp(tgt, cur->name) != 0) ai.is_tail_call = 1;
                    else ai.is_uncond_br = 1;
                    uint64_t baddr = 0;
                    if (parse_hex_branch_addr(ops, &baddr)) {
                        ai.has_br_target = 1;
                        ai.br_target = baddr;
                    }
                }
            } else if (mnem[0] == 'j') {
                ai.is_cond_br = 1;
                uint64_t baddr = 0;
                if (parse_hex_branch_addr(ops, &baddr)) {
                    ai.has_br_target = 1;
                    ai.br_target = baddr;
                }
            }
            if (!strcmp(mnem, "push") || !strcmp(mnem, "pushq") || !strcmp(mnem, "endbr64") ||
                ((!strcmp(mnem, "sub") || !strcmp(mnem, "subq")) && x86_rsp_destination(ops)) ||
                ((!strcmp(mnem, "mov") || !strcmp(mnem, "movq")) && !strcmp(ops, "%rsp, %rbp"))) {
                ai.is_prologue = 1;
            }
            if (!strcmp(mnem, "pop") || !strcmp(mnem, "popq") || !strcmp(mnem, "leave") || !strcmp(mnem, "leaveq") ||
                ((!strcmp(mnem, "add") || !strcmp(mnem, "addq")) && x86_rsp_destination(ops))) {
                ai.is_epilogue = 1;
            }
            classify_x86_regs_and_stack(mnem, ops, &ai);
            if (ai.is_stack_zero) cur->has_stack_zero = 1;
            add_func_insn(arena, cur, &ai);

            if (!strcmp(mnem, "ud2") || !strcmp(mnem, "ud1") ||
                !strcmp(mnem, "int3") || !strcmp(mnem, "hlt")) {
                cur->has_trap = 1;
                cur->trap_detail = arena_strdup(arena, mnem);
            } else if (!strcmp(mnem, "div") || !strcmp(mnem, "idiv") ||
                       !strcmp(mnem, "divq") || !strcmp(mnem, "idivq") ||
                       !strcmp(mnem, "divl") || !strcmp(mnem, "idivl") ||
                       !strcmp(mnem, "divss") || !strcmp(mnem, "divsd") ||
                       !strcmp(mnem, "divps") || !strcmp(mnem, "divpd") ||
                       !strcmp(mnem, "vdivss") || !strcmp(mnem, "vdivsd") ||
                       !strcmp(mnem, "vdivps") || !strcmp(mnem, "vdivpd") ||
                       !strcmp(mnem, "sqrtss") || !strcmp(mnem, "sqrtsd") ||
                       !strcmp(mnem, "sqrtps") || !strcmp(mnem, "sqrtpd") ||
                       !strcmp(mnem, "vsqrtss") || !strcmp(mnem, "vsqrtsd") ||
                       !strcmp(mnem, "vsqrtps") || !strcmp(mnem, "vsqrtpd") ||
                       !strncmp(mnem, "rcp", 3) || !strncmp(mnem, "vrcp", 4) ||
                       !strncmp(mnem, "rsqrt", 5) || !strncmp(mnem, "vrsqrt", 6)) {
                cur->has_ct_viol = 1;
                cur->ct_detail = arena_strdup(arena, mnem);
            } else if (!strcmp(mnem, "rep") && (strstr(ops, "movsb") || strstr(ops, "stosb"))) {
                cur->has_ct_viol = 1;
                cur->ct_detail = "rep movsb/stosb";
            } else if (!strcmp(mnem, "call") || !strcmp(mnem, "callq") || !strcmp(mnem, "jmp") || !strcmp(mnem, "jmpq")) {
                if (ops[0] == '*') {
                    cur->has_indirect = 1;
                } else {
                    int intra = 0;
                    const char *tgt = extract_branch_target(arena, ops, &intra);
                    if (tgt) {
                        if (is_trap_callee(tgt)) {
                            cur->has_trap = 1;
                            cur->trap_detail = tgt;
                        } else if (is_precond_trap_callee(tgt)) {
                            cur->has_precond_trap = 1;
                        } else if (is_ct_unsafe_helper(tgt)) {
                            cur->has_ct_viol = 1;
                            cur->ct_detail = tgt;
                            add_callee(arena, cur, tgt);
                        } else if (!strncmp(mnem, "call", 4) && !intra) {
                            add_callee(arena, cur, tgt);
                        } else if (!intra && strcmp(tgt, cur->name) != 0) {
                            add_callee(arena, cur, tgt);
                        }
                    }
                }
            } else if ((!strcmp(mnem, "sub") || !strcmp(mnem, "subq")) && x86_rsp_destination(ops)) {
                if (ops[0] == '$') {
                    uint64_t imm = 0;
                    if (parse_imm_val(ops, &imm)) cur->frame_bytes += imm;
                } else {
                    cur->has_dyn_alloca = 1;
                }
            } else if (!strcmp(mnem, "push") || !strcmp(mnem, "pushq")) {
                cur->frame_bytes += 8;
            }
        }
    }

    if (fc == 0) {
        snprintf(err_buf, err_cap, "no function symbols found in disassembly");
        return WKY_ASM_TOOL_ERROR;
    }

    unsigned char *vis = arena_alloc(arena, fc);
    uint64_t *memo = arena_alloc(arena, sizeof(*memo) * fc);
    memset(vis, 0, fc);
    memset(memo, 0, sizeof(*memo) * fc);

    uint64_t max_stack_seen = 0;
    const char *worst_fn = NULL;
    uint32_t checked = 0;

    for (uint32_t i = 0; i < fc; ++i) {
        AsmFunc *af = &funcs[i];
        const char *base_name = strip_proven_sym(af->name);
        int is_proven_sym = (base_name != af->name);
        const MirFunc *mf = mir ? mir_find_func(mir, base_name) : NULL;
        int has_inv_param = 0;
        if (mir && mf) {
            for (uint32_t pi = 0; pi < mf->param_count; ++pi) {
                if (mf->params[pi].mode != MIR_MODE_OUT && mir_type_has_inv(mir, mf->params[pi].type)) {
                    has_inv_param = 1;
                    break;
                }
            }
        }
        int allows_precond_trap = (!is_proven_sym && !(mir && mir->forbid_entry_traps) && mf &&
                                   ((mf->requires_expr && mf->requires_expr[0]) || has_inv_param));
        int must_check_trap = mir ? (mf && (mf->assurance.is_boundary || mf->assurance.is_no_abort)) : 1;
        if (mir && mir->forbid_entry_traps && af->has_precond_trap) must_check_trap = 1;
        int must_check_ct = check_ct_all || (mf && mf->assurance.is_secret);
        uint64_t limit = (mf && mf->assurance.max_stack_bytes) ? mf->assurance.max_stack_bytes : default_max_stack;
        if (!limit) limit = 65536u;

        if (!must_check_trap && !must_check_ct) continue;
        checked++;

        if (must_check_trap && (af->has_trap || (af->has_precond_trap && !allows_precond_trap))) {
            snprintf(err_buf, err_cap,
                     "asm-gate: '%s' contains reachable trap '%s' (%s)",
                     af->name, af->has_trap ? (af->trap_detail ? af->trap_detail : "trap") : "__wky_precond_trap",
                     (mir && mir->forbid_entry_traps && af->has_precond_trap)
                         ? "forbidden under --forbid-entry-traps; wrap with a fallible validator"
                         : "forbidden under @no_abort");
            return asm_enrich_fail(mir, mf, af, report_out, WKY_ASM_TRAP_FOUND,
                                   "prove safety via --verify-contracts / @requires(...) so trap elision removes the trap",
                                   err_buf, err_cap);
        }
        if (must_check_ct && af->has_ct_viol) {
            snprintf(err_buf, err_cap,
                     "asm-gate: @secret function '%s' uses variable-latency instruction '%s'",
                     af->name, af->ct_detail ? af->ct_detail : "ct");
            return asm_enrich_fail(mir, mf, af, report_out, WKY_ASM_CT_VIOLATION,
                                   "replace variable-latency div/sqrt/helper ops with constant-time bitwise logic",
                                   err_buf, err_cap);
        }
        if (must_check_ct && arch == WKY_ASM_ARCH_ARM64) {
            int check_dit = (check_ct_all & 2) != 0;
            int check_scrub = (mir ? (mf && mf->assurance.is_secret) : check_dit);
            int is_void_ret = (mir && mf && (!mf->ret_type || mf->ret_type->kind == MIR_TY_VOID));
            WkyAsmStatus cgs = verify_arm64_ct_cfg(arena, af, check_dit, check_scrub, is_void_ret,
                                                   err_buf, err_cap);
            if (cgs != WKY_ASM_OK)
                return asm_enrich_fail(mir, mf, af, report_out, cgs,
                                       "ensure @secret code is branchless, uses constant-index memory, and scrubs all registers/slots",
                                       err_buf, err_cap);
        } else if (must_check_ct && arch == WKY_ASM_ARCH_X86_64) {
            int check_dit = (check_ct_all & 2) != 0;
            int check_scrub = (mir ? (mf && mf->assurance.is_secret) : check_dit);
            int is_void_ret = (mir && mf && (!mf->ret_type || mf->ret_type->kind == MIR_TY_VOID));
            WkyAsmStatus cgs = verify_x86_ct_cfg(arena, af, check_dit, check_scrub, is_void_ret,
                                                 err_buf, err_cap);
            if (cgs != WKY_ASM_OK)
                return asm_enrich_fail(mir, mf, af, report_out, cgs,
                                       "ensure @secret code is branchless, uses constant-index memory, and scrubs all registers/slots",
                                       err_buf, err_cap);
        }
        if (must_check_trap) {
            /* Propagate trap absence transitively across the full direct call graph. */
            unsigned char *tvis = arena_alloc(arena, fc);
            memset(tvis, 0, fc);
            AsmFunc *trap_hit = find_trap_dfs(funcs, fc, af, tvis, NULL);
            if (trap_hit) {
                snprintf(err_buf, err_cap,
                         "asm-gate: '%s' transitively reaches '%s' containing trap '%s' post-O3",
                         af->name, trap_hit->name, trap_hit->trap_detail ? trap_hit->trap_detail : "trap");
                return asm_enrich_fail(mir, mf, af, report_out, WKY_ASM_TRAP_FOUND,
                                       "eliminate traps in called helper or mark and verify callee under @no_abort",
                                       err_buf, err_cap);
            }
            uint64_t total_stack = 0;
            uint32_t stack_cap = fc ? fc + 1u : 1u;
            const AsmFunc **dfs_stk = arena_alloc(arena, sizeof(*dfs_stk) * stack_cap);
            int hc = 0;
            WkyAsmStatus ss = calc_stack_dfs(funcs, fc, af, mir, vis, memo, dfs_stk, 0, stack_cap, &hc, &total_stack, err_buf, err_cap);
            if (ss != WKY_ASM_OK)
                return asm_enrich_fail(mir, mf, af, report_out, ss,
                                       "avoid dynamic alloca, indirect calls, or unbounded recursion under @no_abort",
                                       err_buf, err_cap);
            if (total_stack > max_stack_seen) {
                max_stack_seen = total_stack;
                worst_fn = af->name;
            }
            if (total_stack > limit) {
                snprintf(err_buf, err_cap,
                         "asm-gate: '%s' worst-case post-O3 stack %llu bytes exceeds budget %llu bytes",
                         af->name, (unsigned long long)total_stack, (unsigned long long)limit);
                return asm_enrich_fail(mir, mf, af, report_out, WKY_ASM_STACK_EXCEEDED,
                                       "reduce local stack arrays or raise @max_stack(N) in the locked spec",
                                       err_buf, err_cap);
            }
        }
    }

    /* Verify every required MIR function: @secret/@boundary must remain present directly,
     * while an inlined @no_abort function (including lambdas) is verified through all
     * surviving callers in the reverse call graph (fail-closed if any caller traps or overflows). */
    if (mir) {
        uint32_t mir_fc = 0;
        for (const MirFunc *mf = mir->funcs; mf; mf = mf->next) mir_fc++;
        const MirFunc **all_mf = mir_fc ? arena_alloc(arena, sizeof(*all_mf) * mir_fc) : NULL;
        {
            uint32_t idx = 0;
            for (const MirFunc *mf = mir->funcs; mf; mf = mf->next) all_mf[idx++] = mf;
        }
        unsigned char *rev_vis = mir_fc ? arena_alloc(arena, mir_fc) : NULL;
        const MirFunc **queue = mir_fc ? arena_alloc(arena, sizeof(*queue) * mir_fc) : NULL;
        unsigned char *caller_seen = arena_alloc(arena, fc);

        for (uint32_t mi = 0; mi < mir_fc; ++mi) {
            const MirFunc *mf = all_mf[mi];
            if (mf->is_extern || mf->assurance.is_spec_fn || mf->assurance.is_proof_fn) continue;
            if (!(mf->assurance.is_boundary || mf->assurance.is_no_abort || mf->assurance.is_secret)) continue;

            int found_direct = 0;
            for (uint32_t i = 0; i < fc; ++i) {
                if (!strcmp(strip_proven_sym(funcs[i].name), mf->name)) {
                    found_direct = 1;
                    break;
                }
            }
            if (found_direct) continue;

            if (mf->assurance.is_boundary || mf->assurance.is_secret) {
                snprintf(err_buf, err_cap,
                         "asm-gate: required function '%s' not found in post-O3 object (fail-closed)",
                         mf->name);
                return asm_enrich_fail(mir, mf, NULL, report_out, WKY_ASM_TOOL_ERROR,
                                       "ensure the boundary/secret function is `pub` and not eliminated by dead-code removal",
                                       err_buf, err_cap);
            }

            /* Reverse-call-graph BFS stopping at surviving object symbols. */
            memset(rev_vis, 0, mir_fc);
            memset(caller_seen, 0, fc);
            uint32_t qh = 0, qt = 0;
            rev_vis[mi] = 1;
            queue[qt++] = mf;
            int addr_taken = 0;
            uint32_t surviving_callers = 0;
            uint64_t mf_limit = mf->assurance.max_stack_bytes ? mf->assurance.max_stack_bytes : default_max_stack;
            if (!mf_limit) mf_limit = 65536u;

            while (qh < qt) {
                const MirFunc *target = queue[qh++];
                for (uint32_t ci = 0; ci < mir_fc; ++ci) {
                    const MirFunc *cmf = all_mf[ci];
                    if (cmf->is_extern || cmf->assurance.is_spec_fn || cmf->assurance.is_proof_fn) continue;
                    int calls_target = 0;
                    for (uint32_t bi = 0; bi < cmf->block_count && !calls_target; ++bi) {
                        const MirBlock *blk = &cmf->blocks[bi];
                        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                            const MirInst *in = &blk->insts[ii];
                            if (in->op == MIR_OP_CALL && in->callee_name &&
                                !strcmp(in->callee_name, target->name)) {
                                calls_target = 1;
                                break;
                            }
                            if (in->op == MIR_OP_FUNC_ADDR && in->callee_name &&
                                !strcmp(in->callee_name, target->name)) {
                                calls_target = 1;
                                if (target == mf) addr_taken = 1;
                                break;
                            }
                            if (in->op == MIR_OP_BOX_LAMBDA_NEW && in->aux_name &&
                                !strcmp(in->aux_name, target->name)) {
                                calls_target = 1;
                                if (target == mf) addr_taken = 1;
                                break;
                            }
                        }
                    }
                    if (!calls_target) continue;

                    int cmf_survives = 0;
                    for (uint32_t ai = 0; ai < fc; ++ai) {
                        if (strcmp(strip_proven_sym(funcs[ai].name), cmf->name) != 0) continue;
                        cmf_survives = 1;
                        if (caller_seen[ai]) continue;
                        caller_seen[ai] = 1;
                        surviving_callers++;

                        AsmFunc *caf = &funcs[ai];
                        const char *cbase = strip_proven_sym(caf->name);
                        int c_is_proven = (cbase != caf->name);
                        int c_has_inv_param = 0;
                        for (uint32_t pi = 0; pi < cmf->param_count; ++pi) {
                            if (cmf->params[pi].mode != MIR_MODE_OUT &&
                                mir_type_has_inv(mir, cmf->params[pi].type)) {
                                c_has_inv_param = 1;
                                break;
                            }
                        }
                        int c_allows_precond = (!c_is_proven && !mir->forbid_entry_traps &&
                                                ((cmf->requires_expr && cmf->requires_expr[0]) || c_has_inv_param));
                        if (caf->has_trap || (caf->has_precond_trap && !c_allows_precond)) {
                            snprintf(err_buf, err_cap,
                                     "asm-gate: inlined @no_abort function '%s' could not be verified because caller '%s' contains reachable trap '%s'",
                                     mf->name, caf->name,
                                     caf->has_trap ? (caf->trap_detail ? caf->trap_detail : "trap") : "__wky_precond_trap");
                            return asm_enrich_fail(mir, mf, caf, report_out, WKY_ASM_TRAP_FOUND,
                                                   "remove traps in caller or compile with -O0 / mark helper @cold to inspect it standalone",
                                                   err_buf, err_cap);
                        }
                        unsigned char *tvis = arena_alloc(arena, fc);
                        memset(tvis, 0, fc);
                        /* Direct traps above and the full stack walk below still
                         * apply. Exclude only distinct sibling edges at the root,
                         * never a symbol reached again through another callee. */
                        AsmFunc *trap_hit = find_trap_dfs(funcs, fc, caf, tvis,
                                                          asm_scalar_leaf(mf) ? cmf : NULL);
                        if (trap_hit) {
                            snprintf(err_buf, err_cap,
                                     "asm-gate: inlined @no_abort function '%s' caller '%s' transitively reaches '%s' containing trap '%s'",
                                     mf->name, caf->name, trap_hit->name,
                                     trap_hit->trap_detail ? trap_hit->trap_detail : "trap");
                            return asm_enrich_fail(mir, mf, caf, report_out, WKY_ASM_TRAP_FOUND,
                                                   "eliminate traps in caller's callees or compile with -O0 / mark helper @cold to inspect it standalone",
                                                   err_buf, err_cap);
                        }
                        uint64_t total_stack = 0;
                        uint32_t stack_cap = fc ? fc + 1u : 1u;
                        const AsmFunc **dfs_stk = arena_alloc(arena, sizeof(*dfs_stk) * stack_cap);
                        int hc = 0;
                        WkyAsmStatus ss = calc_stack_dfs(funcs, fc, caf, mir, vis, memo, dfs_stk, 0, stack_cap, &hc, &total_stack, err_buf, err_cap);
                        if (ss != WKY_ASM_OK)
                            return asm_enrich_fail(mir, mf, caf, report_out, ss,
                                                   "avoid dynamic alloca, indirect calls, or unbounded recursion in callers of @no_abort functions",
                                                   err_buf, err_cap);
                        if (total_stack > max_stack_seen) {
                            max_stack_seen = total_stack;
                            worst_fn = caf->name;
                        }
                        if (total_stack > mf_limit) {
                            snprintf(err_buf, err_cap,
                                     "asm-gate: inlined @no_abort function '%s' caller '%s' worst-case stack %llu bytes exceeds budget %llu bytes",
                                     mf->name, caf->name,
                                     (unsigned long long)total_stack,
                                     (unsigned long long)mf_limit);
                            return asm_enrich_fail(mir, mf, caf, report_out, WKY_ASM_STACK_EXCEEDED,
                                                   "reduce stack usage or raise @max_stack(N), or compile with -O0 to inspect standalone",
                                                   err_buf, err_cap);
                        }
                    }
                    if (!cmf_survives && !rev_vis[ci]) {
                        rev_vis[ci] = 1;
                        queue[qt++] = cmf;
                    }
                }
            }

            if (surviving_callers > 0) {
                checked++;
            } else if (mf->is_pub || mf->is_c_abi || addr_taken) {
                snprintf(err_buf, err_cap,
                         "asm-gate: required function '%s' not found in post-O3 object (fail-closed)",
                         mf->name);
                return asm_enrich_fail(mir, mf, NULL, report_out, WKY_ASM_TOOL_ERROR,
                                       "ensure the function is reachable or retained in the emitted object file",
                                       err_buf, err_cap);
            }
        }
    }
    if (report_out) {
        report_out->funcs_checked = checked;
        report_out->worst_stack_bytes = max_stack_seen;
        report_out->worst_func = worst_fn;
    }
    return WKY_ASM_OK;
}

static const char *find_objdump(void) {
    static const char *const cands[] = {
        "/opt/homebrew/opt/llvm@21/bin/llvm-objdump",
        "/usr/lib/llvm-21/bin/llvm-objdump",
        "/opt/homebrew/opt/llvm/bin/llvm-objdump",
        "llvm-objdump",
        "objdump",
        NULL
    };
    const char *path_env = getenv("PATH");
    for (int i = 0; cands[i]; ++i) {
        if (strchr(cands[i], '/')) {
            if (access(cands[i], X_OK) == 0) return cands[i];
        } else if (path_env) {
            char *pdup = strdup(path_env);
            if (!pdup) continue;
            char *tok = strtok(pdup, ":");
            while (tok) {
                char full[1024];
                snprintf(full, sizeof(full), "%s/%s", tok, cands[i]);
                if (access(full, X_OK) == 0) { free(pdup); return cands[i]; }
                tok = strtok(NULL, ":");
            }
            free(pdup);
        }
    }
    return NULL;
}

WkyAsmStatus wky_asm_gate_check_file(Arena *arena,
                                     const char *obj_path,
                                     const MirModule *mir,
                                     uint64_t default_max_stack,
                                     int check_ct_all,
                                     WkyAsmReport *report_out,
                                     char *err_buf, size_t err_cap) {
    const char *tool = find_objdump();
    if (!tool) {
        snprintf(err_buf, err_cap, "no llvm-objdump/objdump found on host (fail-closed)");
        return WKY_ASM_TOOL_ERROR;
    }
    int pipefd[2];
    if (pipe(pipefd) != 0) {
        snprintf(err_buf, err_cap, "pipe failed: %s", strerror(errno));
        return WKY_ASM_TOOL_ERROR;
    }
    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_adddup2(&fa, pipefd[1], STDOUT_FILENO);
    posix_spawn_file_actions_adddup2(&fa, pipefd[1], STDERR_FILENO);
    posix_spawn_file_actions_addclose(&fa, pipefd[0]);
    posix_spawn_file_actions_addclose(&fa, pipefd[1]);
    char *argv[] = { (char *)tool, "-d", "-r", "-t", (char *)obj_path, NULL };
    pid_t pid;
    int sr = posix_spawnp(&pid, tool, &fa, NULL, argv, environ);
    posix_spawn_file_actions_destroy(&fa);
    close(pipefd[1]);
    if (sr != 0) {
        close(pipefd[0]);
        snprintf(err_buf, err_cap, "failed to run '%s': %s", tool, strerror(sr));
        return WKY_ASM_TOOL_ERROR;
    }
    size_t cap = 65536, total = 0;
    char *buf = malloc(cap);
    if (!buf) { close(pipefd[0]); return WKY_ASM_TOOL_ERROR; }
    ssize_t n;
    while ((n = read(pipefd[0], buf + total, cap - 1 - total)) > 0) {
        total += (size_t)n;
        if (total + 1 >= cap) {
            cap *= 2;
            char *nb = realloc(buf, cap);
            if (!nb) { free(buf); close(pipefd[0]); return WKY_ASM_TOOL_ERROR; }
            buf = nb;
        }
    }
    buf[total] = '\0';
    close(pipefd[0]);
    int status = 0;
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        snprintf(err_buf, err_cap, "'%s -d %s' failed: %.200s", tool, obj_path, buf);
        free(buf);
        return WKY_ASM_TOOL_ERROR;
    }
    WkyAsmStatus rs = wky_asm_gate_check_text(arena, buf, WKY_ASM_ARCH_UNKNOWN,
                                              mir, default_max_stack, check_ct_all,
                                              report_out, err_buf, err_cap);
    free(buf);
    return rs;
}
