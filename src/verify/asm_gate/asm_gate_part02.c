#include "asm_gate_internal.h"

/* CFG-based ARM64 DIT ordering/dominance + tail-call ban + CT branch/index ban + all-exit-path stack, NEON & GPR scrubbing. */
WkyAsmStatus verify_arm64_ct_cfg(Arena *arena, const AsmFunc *af,
                                        int check_dit, int check_scrub, int is_void_ret,
                                        char *err_buf, size_t err_cap) {
    uint32_t n = af->insn_count;
    if (n == 0) return WKY_ASM_OK;
    const uint32_t gpr_check_mask = is_void_ret ? 0x3FFFFu : 0x3FFFEu; /* x0..x17 for void, x1..x17 otherwise */

    /* 1. Identify basic block leaders. */
    unsigned char *is_leader = arena_alloc(arena, n);
    memset(is_leader, 0, n);
    is_leader[0] = 1;
    for (uint32_t i = 0; i < n; ++i) {
        const AsmInsn *in = &af->insns[i];
        if (in->is_cond_br || in->is_uncond_br || in->is_ret || in->is_tail_call) {
            if (i + 1 < n) is_leader[i + 1] = 1;
            if ((in->is_cond_br || in->is_uncond_br) && in->has_br_target) {
                int tgt = find_insn_by_addr(af, in->br_target);
                if (tgt >= 0) is_leader[tgt] = 1;
            }
        }
    }
    uint32_t *bb_of = arena_alloc(arena, sizeof(*bb_of) * n);
    uint32_t *bb_start = arena_alloc(arena, sizeof(*bb_start) * n);
    uint32_t *bb_end = arena_alloc(arena, sizeof(*bb_end) * n);
    uint32_t bc = 0;
    for (uint32_t i = 0; i < n; ++i) {
        if (is_leader[i]) {
            if (bc > 0) bb_end[bc - 1] = i;
            bb_start[bc++] = i;
        }
        bb_of[i] = bc - 1;
    }
    bb_end[bc - 1] = n;

    /* Map distinct stack slots (up to 64); fail closed on overflow. */
    uint64_t slot_keys[64];
    uint32_t slot_cnt = 0;
    int slot_overflow = 0;
    for (uint32_t i = 0; i < n; ++i) {
        const AsmInsn *in = &af->insns[i];
        if (in->is_stack_write || in->is_stack_zero) {
            if (slot_index_of(slot_keys, &slot_cnt, in->slot_key1) < 0) slot_overflow = 1;
            if (in->has_slot2 && slot_index_of(slot_keys, &slot_cnt, in->slot_key2) < 0) slot_overflow = 1;
        }
    }
    if (check_scrub && slot_overflow) {
        snprintf(err_buf, err_cap,
                 "asm-gate: @secret function '%s' exceeds 64 tracked stack slots (fail-closed)", af->name);
        return WKY_ASM_CT_VIOLATION;
    }

    /* 2. Build successor lists (max 2 successors per basic block). */
    int32_t *succ0 = arena_alloc(arena, sizeof(*succ0) * bc);
    int32_t *succ1 = arena_alloc(arena, sizeof(*succ1) * bc);
    for (uint32_t b = 0; b < bc; ++b) {
        succ0[b] = -1; succ1[b] = -1;
        const AsmInsn *last = &af->insns[bb_end[b] - 1];
        if (last->is_ret || last->is_tail_call) {
            continue;
        } else if (last->is_uncond_br) {
            if (last->has_br_target) {
                int tgt = find_insn_by_addr(af, last->br_target);
                if (tgt >= 0) succ0[b] = (int32_t)bb_of[tgt];
            }
        } else if (last->is_cond_br) {
            if (b + 1 < bc) succ0[b] = (int32_t)(b + 1);
            if (last->has_br_target) {
                int tgt = find_insn_by_addr(af, last->br_target);
                if (tgt >= 0) succ1[b] = (int32_t)bb_of[tgt];
            }
        } else {
            if (b + 1 < bc) succ0[b] = (int32_t)(b + 1);
        }
    }

    /* 3. Forward dataflow:
     *    - dit_in/out:  0 = OFF, 1 = WAIT_ISB, 2 = ACTIVE (must-join = min)
     *    - clear_in/out: whether `msr DIT, #0` already happened (may-join = max)
     *    - dirty_slots: may-be-unscrubbed stack slots (union)
     *    - dirty_vecs:  may-be-unscrubbed v0..v31 registers (union)
     *    - dirty_gprs:  may-be-unscrubbed caller-saved non-return GPRs x1..x17 (union) */
    int *reach = arena_alloc(arena, sizeof(*reach) * bc);
    int *dit_in = arena_alloc(arena, sizeof(*dit_in) * bc);
    int *dit_out = arena_alloc(arena, sizeof(*dit_out) * bc);
    int *clr_in = arena_alloc(arena, sizeof(*clr_in) * bc);
    int *clr_out = arena_alloc(arena, sizeof(*clr_out) * bc);
    uint64_t *ds_in = arena_alloc(arena, sizeof(*ds_in) * bc);
    uint64_t *ds_out = arena_alloc(arena, sizeof(*ds_out) * bc);
    uint32_t *dv_in = arena_alloc(arena, sizeof(*dv_in) * bc);
    uint32_t *dv_out = arena_alloc(arena, sizeof(*dv_out) * bc);
    uint32_t *dg_in = arena_alloc(arena, sizeof(*dg_in) * bc);
    uint32_t *dg_out = arena_alloc(arena, sizeof(*dg_out) * bc);
    memset(reach, 0, sizeof(*reach) * bc);
    memset(dit_in, 0, sizeof(*dit_in) * bc);
    memset(dit_out, 0, sizeof(*dit_out) * bc);
    memset(clr_in, 0, sizeof(*clr_in) * bc);
    memset(clr_out, 0, sizeof(*clr_out) * bc);
    memset(ds_in, 0, sizeof(*ds_in) * bc);
    memset(ds_out, 0, sizeof(*ds_out) * bc);
    memset(dv_in, 0, sizeof(*dv_in) * bc);
    memset(dv_out, 0, sizeof(*dv_out) * bc);
    memset(dg_in, 0, sizeof(*dg_in) * bc);
    memset(dg_out, 0, sizeof(*dg_out) * bc);
    reach[0] = 1;

    int changed = 1;
    for (uint32_t iter = 0; iter < bc * 8 + 16 && changed; ++iter) {
        changed = 0;
        for (uint32_t b = 0; b < bc; ++b) {
            if (!reach[b]) continue;
            int d = dit_in[b];
            int c = clr_in[b];
            uint64_t ds = ds_in[b];
            uint32_t dv = dv_in[b];
            uint32_t dg = dg_in[b];
            for (uint32_t i = bb_start[b]; i < bb_end[b]; ++i) {
                const AsmInsn *in = &af->insns[i];
                if (in->is_dit_set1) { if (d == 0) d = 1; }
                else if (in->is_isb) { if (d == 1) d = 2; }
                else if (in->is_dit_clear) { d = 0; c = 1; }
                if (in->is_stack_zero) {
                    int s1 = slot_index_of(slot_keys, &slot_cnt, in->slot_key1);
                    if (s1 >= 0) ds &= ~(1ULL << (unsigned)s1);
                    if (in->has_slot2) {
                        int s2 = slot_index_of(slot_keys, &slot_cnt, in->slot_key2);
                        if (s2 >= 0) ds &= ~(1ULL << (unsigned)s2);
                    }
                } else if (in->is_stack_write) {
                    int s1 = slot_index_of(slot_keys, &slot_cnt, in->slot_key1);
                    if (s1 >= 0) ds |= (1ULL << (unsigned)s1);
                    if (in->has_slot2) {
                        int s2 = slot_index_of(slot_keys, &slot_cnt, in->slot_key2);
                        if (s2 >= 0) ds |= (1ULL << (unsigned)s2);
                    }
                }
                dv &= ~in->vec_zero_mask;
                dv |= in->vec_def_mask;
                dg &= ~in->gpr_zero_mask;
                dg |= in->gpr_def_mask;
            }
            dit_out[b] = d; clr_out[b] = c; ds_out[b] = ds; dv_out[b] = dv; dg_out[b] = dg;
            int32_t succs[2] = { succ0[b], succ1[b] };
            for (int si = 0; si < 2; ++si) {
                int32_t t = succs[si];
                if (t < 0) continue;
                if (!reach[t]) {
                    reach[t] = 1;
                    dit_in[t] = d; clr_in[t] = c; ds_in[t] = ds; dv_in[t] = dv; dg_in[t] = dg;
                    changed = 1;
                } else {
                    int nd = d < dit_in[t] ? d : dit_in[t];
                    int nc = clr_in[t] | c;
                    uint64_t nds = ds_in[t] | ds;
                    uint32_t ndv = dv_in[t] | dv;
                    uint32_t ndg = dg_in[t] | dg;
                    if (nd != dit_in[t] || nc != clr_in[t] || nds != ds_in[t] ||
                        ndv != dv_in[t] || ndg != dg_in[t]) {
                        dit_in[t] = nd; clr_in[t] = nc; ds_in[t] = nds; dv_in[t] = ndv; dg_in[t] = ndg;
                        changed = 1;
                    }
                }
            }
        }
    }

    /* 4. Check every reachable instruction, forbid tail calls, and verify every `ret` exit path. */
    for (uint32_t b = 0; b < bc; ++b) {
        if (!reach[b]) continue;
        int d = dit_in[b];
        int c = clr_in[b];
        uint64_t ds = ds_in[b];
        uint32_t dv = dv_in[b];
        uint32_t dg = dg_in[b];
        for (uint32_t i = bb_start[b]; i < bb_end[b]; ++i) {
            const AsmInsn *in = &af->insns[i];
            if (in->is_tail_call) {
                snprintf(err_buf, err_cap,
                         "asm-gate: @secret function '%s' performs tail-call jump '%s %s' (forbidden: bypasses exit scrubbing)",
                         af->name, in->mnem, in->ops);
                return WKY_ASM_CT_VIOLATION;
            }
            if (in->is_cond_br) {
                snprintf(err_buf, err_cap,
                         "asm-gate: @secret function '%s' contains secret-dependent conditional branch '%s %s' (forbidden: timing side-channel; use branchless bitwise/csel)",
                         af->name, in->mnem, in->ops);
                return WKY_ASM_CT_VIOLATION;
            }
            if (is_arm64_var_indexed_mem(in->mnem, in->ops)) {
                snprintf(err_buf, err_cap,
                         "asm-gate: @secret function '%s' performs variable-indexed memory access '%s %s' (forbidden: cache-timing side-channel)",
                         af->name, in->mnem, in->ops);
                return WKY_ASM_CT_VIOLATION;
            }
            if (in->is_dit_set1) {
                if (d == 0) d = 1;
                continue;
            }
            if (in->is_isb) {
                if (d == 1) d = 2;
                continue;
            }
            if (in->is_dit_clear) {
                if (check_dit && (ds != 0 || dv != 0 || (dg & gpr_check_mask) != 0)) {
                    snprintf(err_buf, err_cap,
                             "asm-gate: '%s' clears DIT (`msr DIT, #0`) before scrubbing completes",
                             af->name);
                    return WKY_ASM_CT_VIOLATION;
                }
                d = 0; c = 1;
                continue;
            }
            if (in->is_stack_zero) {
                int s1 = slot_index_of(slot_keys, &slot_cnt, in->slot_key1);
                if (s1 >= 0) ds &= ~(1ULL << (unsigned)s1);
                if (in->has_slot2) {
                    int s2 = slot_index_of(slot_keys, &slot_cnt, in->slot_key2);
                    if (s2 >= 0) ds &= ~(1ULL << (unsigned)s2);
                }
            } else if (in->is_stack_write) {
                int s1 = slot_index_of(slot_keys, &slot_cnt, in->slot_key1);
                if (s1 >= 0) ds |= (1ULL << (unsigned)s1);
                if (in->has_slot2) {
                    int s2 = slot_index_of(slot_keys, &slot_cnt, in->slot_key2);
                    if (s2 >= 0) ds |= (1ULL << (unsigned)s2);
                }
            }
            dv &= ~in->vec_zero_mask;
            dv |= in->vec_def_mask;
            dg &= ~in->gpr_zero_mask;
            dg |= in->gpr_def_mask;

            if (in->is_ret) {
                if (check_dit && !c && d != 2) {
                    snprintf(err_buf, err_cap,
                             "asm-gate: '%s' returns without active ARM64 DIT (`msr DIT, #1` followed by `isb`)",
                             af->name);
                    return WKY_ASM_CT_VIOLATION;
                }
                if (dv != 0) {
                    snprintf(err_buf, err_cap,
                             "asm-gate: @secret function '%s' returns with unscrubbed NEON/vector register mask 0x%x",
                             af->name, dv);
                    return WKY_ASM_CT_VIOLATION;
                }
                if (check_scrub && (dg & gpr_check_mask) != 0) {
                    snprintf(err_buf, err_cap,
                             "asm-gate: @secret function '%s' returns with unscrubbed caller-saved GPR mask 0x%x",
                             af->name, dg & gpr_check_mask);
                    return WKY_ASM_CT_VIOLATION;
                }
                if (check_scrub && ds != 0) {
                    snprintf(err_buf, err_cap,
                             "asm-gate: @secret function '%s' has exit path leaving %u stack slot(s) unscrubbed before ret",
                             af->name, (unsigned)__builtin_popcountll(ds));
                    return WKY_ASM_CT_VIOLATION;
                }
                continue;
            }
            if (check_dit) {
                if (in->is_prologue && d == 0 && !c) continue;
                if (in->is_epilogue && c && ds == 0 && dv == 0 && (dg & gpr_check_mask) == 0) continue;
                if (d != 2) {
                    const char *why = c ? "DIT cleared before secret ops/scrubbing finished" :
                                      (d == 1 ? "`msr DIT, #1` missing dominating `isb` barrier" :
                                                "instruction executes before dominating `msr DIT, #1; isb`");
                    snprintf(err_buf, err_cap, "asm-gate: '%s' violates ARM64 DIT at '%s': %s",
                             af->name, in->mnem, why);
                    return WKY_ASM_CT_VIOLATION;
                }
            }
        }
    }
    return WKY_ASM_OK;
}

/* CFG-based x86-64 DOITM parity: dominating `lfence` (under --check-dit), tail-call ban,
 * and all-exit-path stack, XMM/YMM/ZMM (including upper-lane AVX/vzeroupper) & caller-saved GPR scrubbing. */
WkyAsmStatus verify_x86_ct_cfg(Arena *arena, const AsmFunc *af,
                                      int check_dit, int check_scrub, int is_void_ret,
                                      char *err_buf, size_t err_cap) {
    uint32_t n = af->insn_count;
    if (n == 0) return WKY_ASM_OK;
    const uint32_t gpr_check_mask = is_void_ret ? 0x1FFu : 0x1FEu; /* rax..r11 for void, rcx..r11 otherwise */

    unsigned char *is_leader = arena_alloc(arena, n);
    memset(is_leader, 0, n);
    is_leader[0] = 1;
    for (uint32_t i = 0; i < n; ++i) {
        const AsmInsn *in = &af->insns[i];
        if (in->is_cond_br || in->is_uncond_br || in->is_ret || in->is_tail_call) {
            if (i + 1 < n) is_leader[i + 1] = 1;
            if ((in->is_cond_br || in->is_uncond_br) && in->has_br_target) {
                int tgt = find_insn_by_addr(af, in->br_target);
                if (tgt >= 0) is_leader[tgt] = 1;
            }
        }
    }
    uint32_t *bb_of = arena_alloc(arena, sizeof(*bb_of) * n);
    uint32_t *bb_start = arena_alloc(arena, sizeof(*bb_start) * n);
    uint32_t *bb_end = arena_alloc(arena, sizeof(*bb_end) * n);
    uint32_t bc = 0;
    for (uint32_t i = 0; i < n; ++i) {
        if (is_leader[i]) {
            if (bc > 0) bb_end[bc - 1] = i;
            bb_start[bc++] = i;
        }
        bb_of[i] = bc - 1;
    }
    bb_end[bc - 1] = n;

    uint64_t slot_keys[64];
    uint32_t slot_cnt = 0;
    int slot_overflow = 0;
    for (uint32_t i = 0; i < n; ++i) {
        const AsmInsn *in = &af->insns[i];
        if (in->is_stack_write || in->is_stack_zero) {
            if (slot_index_of(slot_keys, &slot_cnt, in->slot_key1) < 0) slot_overflow = 1;
        }
    }
    if (check_scrub && slot_overflow) {
        snprintf(err_buf, err_cap,
                 "asm-gate: @secret x86-64 function '%s' exceeds 64 tracked stack slots (fail-closed)", af->name);
        return WKY_ASM_CT_VIOLATION;
    }

    int32_t *succ0 = arena_alloc(arena, sizeof(*succ0) * bc);
    int32_t *succ1 = arena_alloc(arena, sizeof(*succ1) * bc);
    for (uint32_t b = 0; b < bc; ++b) {
        succ0[b] = -1; succ1[b] = -1;
        const AsmInsn *last = &af->insns[bb_end[b] - 1];
        if (last->is_ret || last->is_tail_call) {
            continue;
        } else if (last->is_uncond_br) {
            if (last->has_br_target) {
                int tgt = find_insn_by_addr(af, last->br_target);
                if (tgt >= 0) succ0[b] = (int32_t)bb_of[tgt];
            }
        } else if (last->is_cond_br) {
            if (b + 1 < bc) succ0[b] = (int32_t)(b + 1);
            if (last->has_br_target) {
                int tgt = find_insn_by_addr(af, last->br_target);
                if (tgt >= 0) succ1[b] = (int32_t)bb_of[tgt];
            }
        } else {
            if (b + 1 < bc) succ0[b] = (int32_t)(b + 1);
        }
    }

    int *reach = arena_alloc(arena, sizeof(*reach) * bc);
    int *lf_in = arena_alloc(arena, sizeof(*lf_in) * bc);
    int *lf_out = arena_alloc(arena, sizeof(*lf_out) * bc);
    uint64_t *ds_in = arena_alloc(arena, sizeof(*ds_in) * bc);
    uint64_t *ds_out = arena_alloc(arena, sizeof(*ds_out) * bc);
    uint32_t *dv_in = arena_alloc(arena, sizeof(*dv_in) * bc);
    uint32_t *dv_out = arena_alloc(arena, sizeof(*dv_out) * bc);
    uint32_t *da_in = arena_alloc(arena, sizeof(*da_in) * bc);
    uint32_t *da_out = arena_alloc(arena, sizeof(*da_out) * bc);
    uint8_t *dk_in = arena_alloc(arena, sizeof(*dk_in) * bc);
    uint8_t *dk_out = arena_alloc(arena, sizeof(*dk_out) * bc);
    uint32_t *dg_in = arena_alloc(arena, sizeof(*dg_in) * bc);
    uint32_t *dg_out = arena_alloc(arena, sizeof(*dg_out) * bc);
    memset(reach, 0, sizeof(*reach) * bc);
    memset(lf_in, 0, sizeof(*lf_in) * bc);
    memset(lf_out, 0, sizeof(*lf_out) * bc);
    memset(ds_in, 0, sizeof(*ds_in) * bc);
    memset(ds_out, 0, sizeof(*ds_out) * bc);
    memset(dv_in, 0, sizeof(*dv_in) * bc);
    memset(dv_out, 0, sizeof(*dv_out) * bc);
    memset(da_in, 0, sizeof(*da_in) * bc);
    memset(da_out, 0, sizeof(*da_out) * bc);
    memset(dk_in, 0, sizeof(*dk_in) * bc);
    memset(dk_out, 0, sizeof(*dk_out) * bc);
    memset(dg_in, 0, sizeof(*dg_in) * bc);
    memset(dg_out, 0, sizeof(*dg_out) * bc);
    reach[0] = 1;

    int changed = 1;
    for (uint32_t iter = 0; iter < bc * 8 + 16 && changed; ++iter) {
        changed = 0;
        for (uint32_t b = 0; b < bc; ++b) {
            if (!reach[b]) continue;
            int lf = lf_in[b];
            uint64_t ds = ds_in[b];
            uint32_t dv = dv_in[b];
            uint32_t da = da_in[b];
            uint8_t dk = dk_in[b];
            uint32_t dg = dg_in[b];
            for (uint32_t i = bb_start[b]; i < bb_end[b]; ++i) {
                const AsmInsn *in = &af->insns[i];
                if (in->is_lfence) lf = 1;
                if (in->is_stack_zero) {
                    int s1 = slot_index_of(slot_keys, &slot_cnt, in->slot_key1);
                    if (s1 >= 0) ds &= ~(1ULL << (unsigned)s1);
                } else if (in->is_stack_write) {
                    int s1 = slot_index_of(slot_keys, &slot_cnt, in->slot_key1);
                    if (s1 >= 0) ds |= (1ULL << (unsigned)s1);
                }
                dv &= ~in->vec_zero_mask;
                dv |= in->vec_def_mask;
                da &= ~in->avx_zero_mask;
                da |= in->avx_def_mask;
                dk = (uint8_t)((dk & (uint8_t)~in->kreg_zero_mask) | in->kreg_def_mask);
                dg &= ~in->gpr_zero_mask;
                dg |= in->gpr_def_mask;
            }
            lf_out[b] = lf; ds_out[b] = ds; dv_out[b] = dv; da_out[b] = da; dk_out[b] = dk; dg_out[b] = dg;
            int32_t succs[2] = { succ0[b], succ1[b] };
            for (int si = 0; si < 2; ++si) {
                int32_t t = succs[si];
                if (t < 0) continue;
                if (!reach[t]) {
                    reach[t] = 1;
                    lf_in[t] = lf; ds_in[t] = ds; dv_in[t] = dv; da_in[t] = da; dk_in[t] = dk; dg_in[t] = dg;
                    changed = 1;
                } else {
                    int nlf = lf < lf_in[t] ? lf : lf_in[t];
                    uint64_t nds = ds_in[t] | ds;
                    uint32_t ndv = dv_in[t] | dv;
                    uint32_t nda = da_in[t] | da;
                    uint8_t ndk = (uint8_t)(dk_in[t] | dk);
                    uint32_t ndg = dg_in[t] | dg;
                    if (nlf != lf_in[t] || nds != ds_in[t] || ndv != dv_in[t] ||
                        nda != da_in[t] || ndk != dk_in[t] || ndg != dg_in[t]) {
                        lf_in[t] = nlf; ds_in[t] = nds; dv_in[t] = ndv; da_in[t] = nda; dk_in[t] = ndk; dg_in[t] = ndg;
                        changed = 1;
                    }
                }
            }
        }
    }

    for (uint32_t b = 0; b < bc; ++b) {
        if (!reach[b]) continue;
        int lf = lf_in[b];
        uint64_t ds = ds_in[b];
        uint32_t dv = dv_in[b];
        uint32_t da = da_in[b];
        uint8_t dk = dk_in[b];
        uint32_t dg = dg_in[b];
        for (uint32_t i = bb_start[b]; i < bb_end[b]; ++i) {
            const AsmInsn *in = &af->insns[i];
            if (in->is_tail_call) {
                snprintf(err_buf, err_cap,
                         "asm-gate: @secret x86-64 function '%s' performs tail-call jump '%s %s' (forbidden: bypasses exit scrubbing)",
                         af->name, in->mnem, in->ops);
                return WKY_ASM_CT_VIOLATION;
            }
            if (in->is_cond_br) {
                snprintf(err_buf, err_cap,
                         "asm-gate: @secret x86-64 function '%s' contains secret-dependent conditional branch '%s %s' (forbidden: timing side-channel; use branchless bitwise/cmov)",
                         af->name, in->mnem, in->ops);
                return WKY_ASM_CT_VIOLATION;
            }
            if (is_x86_var_indexed_mem(in->ops)) {
                snprintf(err_buf, err_cap,
                         "asm-gate: @secret x86-64 function '%s' performs variable-indexed memory access '%s %s' (forbidden: cache-timing side-channel)",
                         af->name, in->mnem, in->ops);
                return WKY_ASM_CT_VIOLATION;
            }
            if (in->is_lfence) { lf = 1; continue; }
            if (in->is_stack_zero) {
                int s1 = slot_index_of(slot_keys, &slot_cnt, in->slot_key1);
                if (s1 >= 0) ds &= ~(1ULL << (unsigned)s1);
            } else if (in->is_stack_write) {
                int s1 = slot_index_of(slot_keys, &slot_cnt, in->slot_key1);
                if (s1 >= 0) ds |= (1ULL << (unsigned)s1);
            }
            dv &= ~in->vec_zero_mask;
            dv |= in->vec_def_mask;
            da &= ~in->avx_zero_mask;
            da |= in->avx_def_mask;
            dk = (uint8_t)((dk & (uint8_t)~in->kreg_zero_mask) | in->kreg_def_mask);
            dg &= ~in->gpr_zero_mask;
            dg |= in->gpr_def_mask;

            if (in->is_ret) {
                if (check_dit && !lf) {
                    snprintf(err_buf, err_cap,
                             "asm-gate: x86-64 function '%s' returns without dominating DOITM speculation barrier (`lfence`)",
                             af->name);
                    return WKY_ASM_CT_VIOLATION;
                }
                if (dv != 0) {
                    snprintf(err_buf, err_cap,
                             "asm-gate: @secret x86-64 function '%s' returns with unscrubbed XMM/vector register mask 0x%x",
                             af->name, dv);
                    return WKY_ASM_CT_VIOLATION;
                }
                if (da != 0) {
                    snprintf(err_buf, err_cap,
                             "asm-gate: @secret x86-64 function '%s' returns with unscrubbed AVX/AVX-512 upper lane mask 0x%x (requires full-width VEX/EVEX zero or vzeroupper)",
                             af->name, da);
                    return WKY_ASM_CT_VIOLATION;
                }
                if (dk != 0) {
                    snprintf(err_buf, err_cap,
                             "asm-gate: @secret x86-64 function '%s' returns with unscrubbed AVX-512 opmask register mask 0x%x (k0-k7; requires kxor* zeroing)",
                             af->name, (unsigned)dk);
                    return WKY_ASM_CT_VIOLATION;
                }
                if (check_scrub && (dg & gpr_check_mask) != 0) {
                    snprintf(err_buf, err_cap,
                             "asm-gate: @secret x86-64 function '%s' returns with unscrubbed caller-saved GPR mask 0x%x",
                             af->name, dg & gpr_check_mask);
                    return WKY_ASM_CT_VIOLATION;
                }
                if (check_scrub && ds != 0) {
                    snprintf(err_buf, err_cap,
                             "asm-gate: @secret x86-64 function '%s' has exit path leaving %u stack slot(s) unscrubbed before ret",
                             af->name, (unsigned)__builtin_popcountll(ds));
                    return WKY_ASM_CT_VIOLATION;
                }
                continue;
            }
            if (check_dit && !in->is_prologue && !lf) {
                snprintf(err_buf, err_cap,
                         "asm-gate: x86-64 function '%s' executes '%s' before dominating `lfence` barrier",
                         af->name, in->mnem);
                return WKY_ASM_CT_VIOLATION;
            }
        }
    }
    return WKY_ASM_OK;
}

static AsmFunc *find_asm_func(AsmFunc *funcs, uint32_t count, const char *name) {
    const char *n = norm_sym(name);
    for (uint32_t i = 0; i < count; ++i) {
        if (!strcmp(funcs[i].name, n)) return &funcs[i];
    }
    return NULL;
}

AsmFunc *find_trap_dfs(AsmFunc *funcs, uint32_t count, AsmFunc *cur,
                              unsigned char *vis) {
    uint32_t idx = (uint32_t)(cur - funcs);
    if (vis[idx]) return NULL;
    vis[idx] = 1;
    if (cur->has_trap) return cur;
    for (uint32_t i = 0; i < cur->callee_count; ++i) {
        AsmFunc *c = find_asm_func(funcs, count, cur->callees[i]);
        if (!c) continue;
        AsmFunc *hit = find_trap_dfs(funcs, count, c, vis);
        if (hit) return hit;
    }
    return NULL;
}

WkyAsmStatus calc_stack_dfs(AsmFunc *funcs, uint32_t count, AsmFunc *cur,
                                   const MirModule *mir,
                                   unsigned char *vis, uint64_t *memo,
                                   const AsmFunc **stack, uint32_t depth, uint32_t stack_cap,
                                   int *hit_cycle_out,
                                   uint64_t *out_bytes,
                                   char *err_buf, size_t err_cap) {
    uint32_t idx = (uint32_t)(cur - funcs);
    if (vis[idx] == 2) { *out_bytes = memo[idx]; return WKY_ASM_OK; }
    if (vis[idx] == 1) {
        if (hit_cycle_out) *hit_cycle_out = 1;
        const MirFunc *mf = mir ? mir_find_func(mir, strip_proven_sym(cur->name)) : NULL;
        if (!mf || !mf->decreases_expr || mf->assurance.max_depth < 2u) {
            snprintf(err_buf, err_cap,
                     "unbounded recursion cycle through '%s' (requires proved @decreases + @max_depth >= 2)",
                     cur->name);
            return WKY_ASM_RECURSION;
        }
        if (!mf->depth_bound_proved) {
            snprintf(err_buf, err_cap,
                     "unproved recursive @max_depth(%llu) on '%s' (entry depth obligation must be discharged by verifier)",
                     (unsigned long long)mf->assurance.max_depth, cur->name);
            return WKY_ASM_RECURSION;
        }
        uint64_t max_cycle_frame = cur->frame_bytes;
        for (uint32_t p = depth; p > 0; --p) {
            const AsmFunc *sf = stack[p - 1];
            if (sf->frame_bytes > max_cycle_frame) max_cycle_frame = sf->frame_bytes;
            if (sf == cur) break;
        }
        uint64_t extra = 0;
        if (__builtin_mul_overflow(max_cycle_frame, (uint64_t)(mf->assurance.max_depth - 1u), &extra)) {
            snprintf(err_buf, err_cap,
                     "stack accounting overflow computing @max_depth(%llu) * %llu bytes for '%s'",
                     (unsigned long long)mf->assurance.max_depth,
                     (unsigned long long)max_cycle_frame, cur->name);
            return WKY_ASM_STACK_EXCEEDED;
        }
        *out_bytes = extra;
        return WKY_ASM_OK;
    }
    if (cur->has_dyn_alloca) {
        snprintf(err_buf, err_cap, "'%s' performs dynamic stack allocation (alloca/VLA) forbidden under @no_abort", cur->name);
        return WKY_ASM_DYNAMIC_ALLOCA;
    }
    if (cur->has_indirect) {
        snprintf(err_buf, err_cap, "'%s' performs indirect call without static stack ceiling", cur->name);
        return WKY_ASM_INDIRECT_CALL;
    }
    if (depth >= stack_cap) {
        snprintf(err_buf, err_cap, "call depth exceeds stack-gate analysis limit at '%s'", cur->name);
        return WKY_ASM_RECURSION;
    }
    vis[idx] = 1;
    stack[depth] = cur;
    uint64_t max_acyclic_sub = 0;
    uint64_t max_cycle_sub = 0;
    int local_cycle = 0;
    for (uint32_t i = 0; i < cur->callee_count; ++i) {
        AsmFunc *c = find_asm_func(funcs, count, cur->callees[i]);
        if (!c) continue;
        uint64_t sub = 0;
        int child_cycle = 0;
        WkyAsmStatus st = calc_stack_dfs(funcs, count, c, mir, vis, memo,
                                         stack, depth + 1, stack_cap, &child_cycle,
                                         &sub, err_buf, err_cap);
        if (st != WKY_ASM_OK) return st;
        if (child_cycle) {
            local_cycle = 1;
            if (sub > max_cycle_sub) max_cycle_sub = sub;
        } else {
            if (sub > max_acyclic_sub) max_acyclic_sub = sub;
        }
    }
    uint64_t sub_total = 0;
    if (__builtin_add_overflow(max_acyclic_sub, max_cycle_sub, &sub_total)) {
        vis[idx] = 0;
        snprintf(err_buf, err_cap, "stack accounting overflow combining nested/cleanup and cycle frames in '%s'", cur->name);
        return WKY_ASM_STACK_EXCEEDED;
    }
    uint64_t total = 0;
    if (__builtin_add_overflow(cur->frame_bytes, sub_total, &total)) {
        vis[idx] = 0;
        snprintf(err_buf, err_cap, "stack accounting overflow adding frame bytes for '%s'", cur->name);
        return WKY_ASM_STACK_EXCEEDED;
    }
    if (local_cycle) {
        vis[idx] = 0;
        if (hit_cycle_out) *hit_cycle_out = 1;
    } else {
        vis[idx] = 2;
        memo[idx] = total;
    }
    *out_bytes = total;
    return WKY_ASM_OK;
}

WkyAsmStatus asm_enrich_fail(const MirModule *mir, const MirFunc *mf,
                                    const AsmFunc *af, WkyAsmReport *rep,
                                    WkyAsmStatus st, const char *hint,
                                    char *err_buf, size_t err_cap) {
    const char *file = (mir && mir->source_file) ? mir->source_file
                     : (mir && mir->name ? mir->name : NULL);
    uint32_t ln = mf ? mf->line : 0;
    uint32_t cl = (mf && mf->col) ? mf->col : 1u;
    if (rep) {
        rep->err_file = file;
        rep->err_line = ln;
        rep->err_col = cl;
        rep->err_func = af ? af->name : (mf ? mf->name : NULL);
        rep->err_hint = hint;
    }
    if (err_buf && err_cap && file && ln > 0) {
        char orig[1024];
        snprintf(orig, sizeof(orig), "%s", err_buf);
        if (hint && *hint)
            snprintf(err_buf, err_cap, "%s:%u:%u: %s\n  hint: %s", file, ln, cl, orig, hint);
        else
            snprintf(err_buf, err_cap, "%s:%u:%u: %s", file, ln, cl, orig);
    } else if (err_buf && err_cap && hint && *hint) {
        size_t l = strlen(err_buf);
        if (l + 16 < err_cap) snprintf(err_buf + l, err_cap - l, "\n  hint: %s", hint);
    }
    return st;
}

