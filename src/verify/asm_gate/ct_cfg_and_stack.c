#include "asm_gate_internal.h"

/* Dynamic stack-slot table and multi-word bitset (no fixed 64-slot ceiling). */
typedef struct {
    uint64_t *keys;
    uint32_t count;
    uint32_t cap;
    Arena *arena;
} CtSlotTab;

static int ct_slot_find(const CtSlotTab *tab, uint64_t key) {
    for (uint32_t i = 0; i < tab->count; ++i)
        if (tab->keys[i] == key) return (int)i;
    return -1;
}

static int ct_slot_intern(CtSlotTab *tab, uint64_t key) {
    int idx = ct_slot_find(tab, key);
    if (idx >= 0) return idx;
    if (tab->count == tab->cap) {
        uint32_t nc = tab->cap ? tab->cap * 2u : 64u;
        uint64_t *nk = arena_alloc(tab->arena, sizeof(uint64_t) * nc);
        if (tab->count) memcpy(nk, tab->keys, sizeof(uint64_t) * tab->count);
        tab->keys = nk;
        tab->cap = nc;
    }
    tab->keys[tab->count] = key;
    return (int)(tab->count++);
}

static inline uint32_t ct_bs_words(uint32_t slot_cnt) {
    return slot_cnt ? ((slot_cnt + 63u) / 64u) : 1u;
}
static inline void ct_bs_set(uint64_t *bs, int idx) {
    if (idx >= 0) bs[(uint32_t)idx / 64u] |= (1ULL << ((uint32_t)idx & 63u));
}
static inline void ct_bs_clr(uint64_t *bs, int idx) {
    if (idx >= 0) bs[(uint32_t)idx / 64u] &= ~(1ULL << ((uint32_t)idx & 63u));
}
static inline int ct_bs_get(const uint64_t *bs, int idx) {
    return idx >= 0 && ((bs[(uint32_t)idx / 64u] >> ((uint32_t)idx & 63u)) & 1ULL) != 0ULL;
}
static inline int ct_bs_or_changed(uint64_t *dst, const uint64_t *src, uint32_t words) {
    int ch = 0;
    for (uint32_t w = 0; w < words; ++w) {
        uint64_t nv = dst[w] | src[w];
        if (nv != dst[w]) { dst[w] = nv; ch = 1; }
    }
    return ch;
}
static inline uint32_t ct_bs_popcount(const uint64_t *bs, uint32_t words) {
    uint32_t total = 0;
    for (uint32_t w = 0; w < words; ++w) total += (uint32_t)__builtin_popcountll(bs[w]);
    return total;
}

/* Parse an ARM64 integer register token: 0..30 = x0..x30/w0..w30, -2 = sp/wsp, -3 = xzr/wzr, -1 = other. */
static int ct_arm64_reg(const char *tok) {
    if (!tok) return -1;
    while (*tok == ' ' || *tok == '\t') tok++;
    char buf[16];
    size_t i = 0;
    while (isalnum((unsigned char)tok[i]) && i + 1 < sizeof(buf)) {
        buf[i] = (char)tolower((unsigned char)tok[i]);
        i++;
    }
    buf[i] = '\0';
    if (!strcmp(buf, "sp") || !strcmp(buf, "wsp")) return -2;
    if (!strcmp(buf, "xzr") || !strcmp(buf, "wzr")) return -3;
    if (!strcmp(buf, "fp")) return 29;
    if (!strcmp(buf, "lr")) return 30;
    if ((buf[0] == 'x' || buf[0] == 'w') && isdigit((unsigned char)buf[1])) {
        char *end = NULL;
        long id = strtol(buf + 1, &end, 10);
        if (end && *end == '\0' && id >= 0 && id <= 30) return (int)id;
    }
    return -1;
}

static int ct_split_ops(const char *ops, const char *ptrs[6]) {
    int cnt = 0, depth = 0;
    const char *p = ops ? ops : "";
    while (*p == ' ' || *p == '\t') p++;
    if (!*p) return 0;
    ptrs[cnt++] = p;
    for (; *p && cnt < 6; ++p) {
        if (*p == '[' || *p == '(') depth++;
        else if ((*p == ']' || *p == ')') && depth > 0) depth--;
        else if (*p == ',' && depth == 0) {
            const char *q = p + 1;
            while (*q == ' ' || *q == '\t') q++;
            ptrs[cnt++] = q;
        }
    }
    return cnt;
}

static int ct_is_const_op(const char *tok) {
    if (!tok) return 0;
    while (*tok == ' ' || *tok == '\t') tok++;
    if (*tok == '#' || *tok == ':' || *tok == '$') return 1;
    for (const char *p = tok; *p && *p != ',' && *p != ' '; ++p) {
        if (*p == '@') return 1; /* @PAGE / @PAGEOFF constant reloc */
    }
    return 0;
}

static int ct_arm64_mem_base_reg(const char *mnem, const char *ops) {
    if (!mnem || !ops) return -1;
    if (strncmp(mnem, "ldr", 3) != 0 && strncmp(mnem, "str", 3) != 0 &&
        strncmp(mnem, "ldp", 3) != 0 && strncmp(mnem, "stp", 3) != 0 &&
        strncmp(mnem, "ldur", 4) != 0 && strncmp(mnem, "stur", 4) != 0 &&
        strncmp(mnem, "ld1", 3) != 0 && strncmp(mnem, "st1", 3) != 0)
        return -1;
    const char *lb = strchr(ops, '[');
    if (!lb) return -1;
    return ct_arm64_reg(lb + 1);
}

static void ct_arm64_step_taint(const AsmInsn *in, const CtSlotTab *slots,
                                uint32_t *rt, uint64_t *st) {
    const char *m = in->mnem;
    const char *op[6] = {0};
    int oc = ct_split_ops(in->ops, op);
    if (oc == 0) return;

    if (!strncmp(m, "ldp", 3) || !strncmp(m, "stp", 3)) {
        if (!strncmp(m, "stp", 3) && oc >= 3) {
            int r1 = ct_arm64_reg(op[0]), r2 = ct_arm64_reg(op[1]);
            if (in->is_stack_zero || in->is_stack_write) {
                int s1 = ct_slot_find(slots, in->slot_key1);
                if (s1 >= 0) {
                    if (!in->is_stack_zero && r1 >= 0 && (*rt & (1u << r1))) ct_bs_set(st, s1);
                    else ct_bs_clr(st, s1);
                }
                if (in->has_slot2) {
                    int s2 = ct_slot_find(slots, in->slot_key2);
                    if (s2 >= 0) {
                        if (!in->is_stack_zero && r2 >= 0 && (*rt & (1u << r2))) ct_bs_set(st, s2);
                        else ct_bs_clr(st, s2);
                    }
                }
            }
        } else if (!strncmp(m, "ldp", 3) && oc >= 3) {
            int r1 = ct_arm64_reg(op[0]), r2 = ct_arm64_reg(op[1]);
            uint64_t k1 = 0, k2 = 0; int has2 = 0;
            int is_stk = parse_arm64_stack_slots(m, in->ops, &k1, &has2, &k2);
            int s1 = is_stk ? ct_slot_find(slots, k1) : -1;
            int s2 = (is_stk && has2) ? ct_slot_find(slots, k2) : -1;
            if (r1 >= 0) {
                if (s1 >= 0 && ct_bs_get(st, s1)) *rt |= (1u << r1);
                else *rt &= ~(1u << r1);
            }
            if (r2 >= 0) {
                if (s2 >= 0 && ct_bs_get(st, s2)) *rt |= (1u << r2);
                else *rt &= ~(1u << r2);
            }
        }
        return;
    }
    if (!strncmp(m, "str", 3) || !strncmp(m, "stur", 4)) {
        if (in->is_stack_zero || in->is_stack_write) {
            int r0 = ct_arm64_reg(op[0]);
            int s1 = ct_slot_find(slots, in->slot_key1);
            if (s1 >= 0) {
                if (!in->is_stack_zero && r0 >= 0 && (*rt & (1u << r0))) ct_bs_set(st, s1);
                else ct_bs_clr(st, s1);
            }
        }
        return;
    }
    if (!strncmp(m, "ldr", 3) || !strncmp(m, "ldur", 4)) {
        int rd = ct_arm64_reg(op[0]);
        if (rd >= 0) {
            uint64_t k1 = 0, k2 = 0; int has2 = 0;
            if (parse_arm64_stack_slots(m, in->ops, &k1, &has2, &k2)) {
                int s1 = ct_slot_find(slots, k1);
                if (s1 >= 0 && ct_bs_get(st, s1)) *rt |= (1u << rd);
                else *rt &= ~(1u << rd);
            } else {
                *rt &= ~(1u << rd);
            }
        }
        return;
    }
    if (!strcmp(m, "cmp") || !strcmp(m, "cmn") || !strcmp(m, "tst") ||
        !strcmp(m, "ccmp") || !strcmp(m, "ccmn") || !strcmp(m, "nop") ||
        !strcmp(m, "isb") || !strcmp(m, "dsb") || !strcmp(m, "dmb") ||
        !strcmp(m, "msr") || !strcmp(m, "bl") || !strcmp(m, "blr") ||
        !strcmp(m, "b") || !strcmp(m, "ret") || in->is_cond_br)
        return;

    int rd = ct_arm64_reg(op[0]);
    if (rd < 0) return;
    uint32_t rbit = 1u << (unsigned)rd;

    if (!strcmp(m, "adrp") || !strcmp(m, "adr") || !strcmp(m, "movz") || !strcmp(m, "movn")) {
        *rt &= ~rbit;
        return;
    }
    if (!strcmp(m, "movk")) return;
    if (!strcmp(m, "mov") || !strcmp(m, "sxtw") || !strcmp(m, "uxtw") ||
        !strcmp(m, "sxtb") || !strcmp(m, "uxtb") || !strcmp(m, "sxth") || !strcmp(m, "uxth")) {
        if (oc >= 2) {
            int rs = ct_arm64_reg(op[1]);
            if (rs >= 0 && (*rt & (1u << rs))) *rt |= rbit;
            else *rt &= ~rbit;
        }
        return;
    }
    if (!strcmp(m, "bfxil") || !strcmp(m, "bfi") || !strcmp(m, "sbfiz") || !strcmp(m, "ubfiz")) {
        int rs = (oc >= 2) ? ct_arm64_reg(op[1]) : -1;
        if (rs == -3) return;
        *rt |= rbit;
        return;
    }
    if (!strcmp(m, "add") || !strcmp(m, "adds") || !strcmp(m, "sub") || !strcmp(m, "subs") ||
        !strcmp(m, "orr") || !strcmp(m, "orn") || !strcmp(m, "eor") || !strcmp(m, "eon") ||
        !strcmp(m, "and") || !strcmp(m, "ands") || !strcmp(m, "bic") || !strcmp(m, "bics") ||
        !strcmp(m, "lsl") || !strcmp(m, "lsr") || !strcmp(m, "asr") || !strcmp(m, "ror")) {
        if (oc >= 3) {
            int rn = ct_arm64_reg(op[1]);
            int is_const2 = ct_is_const_op(op[2]);
            int r2 = is_const2 ? -3 : ct_arm64_reg(op[2]);
            int has_reg_shift = (oc >= 4 && !ct_is_const_op(op[3]) && ct_arm64_reg(op[3]) >= 0);
            if (!has_reg_shift && (is_const2 || r2 == -3)) {
                if (rn >= 0 && (*rt & (1u << rn))) *rt |= rbit;
                else *rt &= ~rbit;
                return;
            }
            if (!has_reg_shift && rn == -3 && (!strcmp(m, "orr") || !strcmp(m, "add"))) {
                if (r2 >= 0 && (*rt & (1u << r2))) *rt |= rbit;
                else *rt &= ~rbit;
                return;
            }
            *rt |= rbit;
        }
        return;
    }
    if (!strcmp(m, "madd") || !strcmp(m, "msub") || !strcmp(m, "mul") ||
        !strcmp(m, "smaddl") || !strcmp(m, "umaddl") || !strcmp(m, "smull") || !strcmp(m, "umull") ||
        !strcmp(m, "csel") || !strcmp(m, "csinc") || !strcmp(m, "csinv") || !strcmp(m, "csneg") ||
        !strcmp(m, "cinc") || !strcmp(m, "cinv") || !strcmp(m, "cneg") ||
        !strcmp(m, "cset") || !strcmp(m, "csetm") || !strcmp(m, "extr") ||
        !strcmp(m, "sbfx") || !strcmp(m, "ubfx")) {
        *rt |= rbit;
    }
}

/* Parse an x86-64 integer register token: 0..15 = rax..r15, -2 = rip, -1 = other. */
static int ct_x86_reg(const char *tok) {
    if (!tok) return -1;
    while (*tok == ' ' || *tok == '\t') tok++;
    if (*tok != '%') return -1;
    char reg[16];
    size_t i = 0;
    const char *p = tok + 1;
    while (isalnum((unsigned char)*p) && i + 1 < sizeof(reg))
        reg[i++] = (char)tolower((unsigned char)*p++);
    reg[i] = '\0';
    if (!strcmp(reg, "rip") || !strcmp(reg, "eip")) return -2;
    static const struct { const char *n; int id; } tbl[] = {
        {"rax",0},{"eax",0},{"ax",0},{"al",0},{"ah",0},
        {"rcx",1},{"ecx",1},{"cx",1},{"cl",1},{"ch",1},
        {"rdx",2},{"edx",2},{"dx",2},{"dl",2},{"dh",2},
        {"rsi",3},{"esi",3},{"si",3},{"sil",3},
        {"rdi",4},{"edi",4},{"di",4},{"dil",4},
        {"rbx",5},{"ebx",5},{"bx",5},{"bl",5},{"bh",5},
        {"rsp",6},{"esp",6},{"sp",6},{"spl",6},
        {"rbp",7},{"ebp",7},{"bp",7},{"bpl",7},
        {"r8",8},{"r8d",8},{"r8w",8},{"r8b",8},
        {"r9",9},{"r9d",9},{"r9w",9},{"r9b",9},
        {"r10",10},{"r10d",10},{"r10w",10},{"r10b",10},
        {"r11",11},{"r11d",11},{"r11w",11},{"r11b",11},
        {"r12",12},{"r12d",12},{"r12w",12},{"r12b",12},
        {"r13",13},{"r13d",13},{"r13w",13},{"r13b",13},
        {"r14",14},{"r14d",14},{"r14w",14},{"r14b",14},
        {"r15",15},{"r15d",15},{"r15w",15},{"r15b",15},
    };
    for (size_t k = 0; k < sizeof(tbl) / sizeof(tbl[0]); ++k)
        if (!strcmp(reg, tbl[k].n)) return tbl[k].id;
    return -1;
}

static int ct_x86_mem_uses_tainted_base(const char *mnem, const char *ops, uint32_t rt) {
    if (!mnem || !ops || !rt) return 0;
    if (!strncmp(mnem, "lea", 3)) return 0; /* lea computes an address without dereferencing memory */
    const char *lp = strchr(ops, '(');
    while (lp) {
        int base = ct_x86_reg(lp + 1);
        if (base >= 0 && (rt & (1u << (unsigned)base))) return 1;
        lp = strchr(lp + 1, '(');
    }
    return 0;
}

static void ct_x86_step_taint(const AsmInsn *in, const CtSlotTab *slots,
                              uint32_t *rt, uint64_t *st) {
    const char *m = in->mnem;
    const char *op[6] = {0};
    int oc = ct_split_ops(in->ops, op);
    if (oc < 2) return;
    if (!strcmp(m, "cmp") || !strcmp(m, "cmpl") || !strcmp(m, "cmpq") || !strcmp(m, "cmpb") || !strcmp(m, "cmpw") ||
        !strcmp(m, "test") || !strcmp(m, "testl") || !strcmp(m, "testq") || !strcmp(m, "testb") || !strcmp(m, "testw"))
        return;
    const char *src = op[0];
    const char *dst = op[oc - 1];
    if (in->is_stack_zero || in->is_stack_write) {
        int s1 = ct_slot_find(slots, in->slot_key1);
        if (s1 >= 0) {
            int rs = ct_x86_reg(src);
            if (!in->is_stack_zero && rs >= 0 && (*rt & (1u << rs))) ct_bs_set(st, s1);
            else ct_bs_clr(st, s1);
        }
        return;
    }
    int rd = ct_x86_reg(dst);
    if (rd < 0) return;
    uint32_t rbit = 1u << (unsigned)rd;
    if (!strncmp(m, "lea", 3)) {
        const char *lp = strchr(src, '(');
        const char *rp = lp ? strchr(lp + 1, ')') : NULL;
        if (lp && rp && memchr(lp + 1, ',', (size_t)(rp - lp - 1))) {
            *rt |= rbit;
        } else if (lp) {
            int rb = ct_x86_reg(lp + 1);
            if (rb >= 0 && (*rt & (1u << rb))) *rt |= rbit;
            else *rt &= ~rbit;
        } else {
            *rt &= ~rbit;
        }
        return;
    }
    if (!strncmp(m, "mov", 3)) {
        if (ct_is_const_op(src)) { *rt &= ~rbit; return; }
        const char *lp = strchr(src, '(');
        if (lp) {
            uint64_t base_tag = 0;
            int is_stk = 0;
            if (strstr(lp, "%rbp")) { base_tag = (1ULL << 63); is_stk = 1; }
            else if (strstr(lp, "%rsp")) { is_stk = 1; }
            if (is_stk) {
                char buf[32]; size_t len = (size_t)(lp - src);
                if (len >= sizeof(buf)) len = sizeof(buf) - 1;
                memcpy(buf, src, len); buf[len] = '\0';
                int64_t off = strtoll(buf, NULL, 0);
                uint64_t sk = base_tag | (uint64_t)(off + (1LL << 31));
                int s1 = ct_slot_find(slots, sk);
                if (s1 >= 0 && ct_bs_get(st, s1)) *rt |= rbit;
                else *rt &= ~rbit;
                return;
            }
            *rt &= ~rbit;
            return;
        }
        int rs = ct_x86_reg(src);
        if (rs >= 0 && (*rt & (1u << rs))) *rt |= rbit;
        else *rt &= ~rbit;
        return;
    }
    if (!strncmp(m, "xor", 3) || !strncmp(m, "sub", 3)) {
        int rs = ct_x86_reg(src);
        if (rs == rd && !strchr(src, '(')) { *rt &= ~rbit; return; }
    }
    if (!strncmp(m, "add", 3) || !strncmp(m, "sub", 3) || !strncmp(m, "or", 2) ||
        !strncmp(m, "xor", 3) || !strncmp(m, "and", 3) || !strncmp(m, "cmov", 4) ||
        !strncmp(m, "imul", 4) || !strncmp(m, "shl", 3) || !strncmp(m, "shr", 3) ||
        !strncmp(m, "sal", 3) || !strncmp(m, "sar", 3) || !strncmp(m, "adc", 3) ||
        !strncmp(m, "sbb", 3)) {
        if (ct_is_const_op(src)) return;
        *rt |= rbit;
    }
}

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

    /* Map distinct stack slots dynamically with zero fixed slot cap. */
    CtSlotTab slots = { .arena = arena };
    for (uint32_t i = 0; i < n; ++i) {
        const AsmInsn *in = &af->insns[i];
        if (in->is_stack_write || in->is_stack_zero) {
            ct_slot_intern(&slots, in->slot_key1);
            if (in->has_slot2) ct_slot_intern(&slots, in->slot_key2);
        }
    }
    uint32_t bs_w = ct_bs_words(slots.count);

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
     *    - dirty_slots: may-be-unscrubbed stack slots (dynamic multi-word union)
     *    - dirty_vecs:  may-be-unscrubbed v0..v31 registers (union)
     *    - dirty_gprs:  may-be-unscrubbed caller-saved non-return GPRs x1..x17 (union) */
    int *reach = arena_alloc(arena, sizeof(*reach) * bc);
    int *dit_in = arena_alloc(arena, sizeof(*dit_in) * bc);
    int *dit_out = arena_alloc(arena, sizeof(*dit_out) * bc);
    int *clr_in = arena_alloc(arena, sizeof(*clr_in) * bc);
    int *clr_out = arena_alloc(arena, sizeof(*clr_out) * bc);
    uint64_t *ds_in = arena_alloc(arena, sizeof(uint64_t) * bc * bs_w);
    uint64_t *ds_out = arena_alloc(arena, sizeof(uint64_t) * bc * bs_w);
    uint32_t *dv_in = arena_alloc(arena, sizeof(*dv_in) * bc);
    uint32_t *dv_out = arena_alloc(arena, sizeof(*dv_out) * bc);
    uint32_t *dg_in = arena_alloc(arena, sizeof(*dg_in) * bc);
    uint32_t *dg_out = arena_alloc(arena, sizeof(*dg_out) * bc);
    uint32_t *pt_in = arena_alloc(arena, sizeof(*pt_in) * bc);
    uint32_t *pt_out = arena_alloc(arena, sizeof(*pt_out) * bc);
    uint64_t *st_in = arena_alloc(arena, sizeof(uint64_t) * bc * bs_w);
    uint64_t *st_out = arena_alloc(arena, sizeof(uint64_t) * bc * bs_w);
    uint64_t *ds = arena_alloc(arena, sizeof(uint64_t) * bs_w);
    uint64_t *st = arena_alloc(arena, sizeof(uint64_t) * bs_w);
    memset(reach, 0, sizeof(*reach) * bc);
    memset(dit_in, 0, sizeof(*dit_in) * bc);
    memset(dit_out, 0, sizeof(*dit_out) * bc);
    memset(clr_in, 0, sizeof(*clr_in) * bc);
    memset(clr_out, 0, sizeof(*clr_out) * bc);
    memset(ds_in, 0, sizeof(uint64_t) * bc * bs_w);
    memset(ds_out, 0, sizeof(uint64_t) * bc * bs_w);
    memset(dv_in, 0, sizeof(*dv_in) * bc);
    memset(dv_out, 0, sizeof(*dv_out) * bc);
    memset(dg_in, 0, sizeof(*dg_in) * bc);
    memset(dg_out, 0, sizeof(*dg_out) * bc);
    memset(pt_in, 0, sizeof(*pt_in) * bc);
    memset(pt_out, 0, sizeof(*pt_out) * bc);
    memset(st_in, 0, sizeof(uint64_t) * bc * bs_w);
    memset(st_out, 0, sizeof(uint64_t) * bc * bs_w);
    reach[0] = 1;

    int changed = 1;
    for (uint32_t iter = 0; iter < bc * 8 + 16 && changed; ++iter) {
        changed = 0;
        for (uint32_t b = 0; b < bc; ++b) {
            if (!reach[b]) continue;
            int d = dit_in[b];
            int c = clr_in[b];
            memcpy(ds, ds_in + (size_t)b * bs_w, sizeof(uint64_t) * bs_w);
            uint32_t dv = dv_in[b];
            uint32_t dg = dg_in[b];
            uint32_t pt = pt_in[b];
            memcpy(st, st_in + (size_t)b * bs_w, sizeof(uint64_t) * bs_w);
            for (uint32_t i = bb_start[b]; i < bb_end[b]; ++i) {
                const AsmInsn *in = &af->insns[i];
                if (in->is_dit_set1) { if (d == 0) d = 1; }
                else if (in->is_isb) { if (d == 1) d = 2; }
                else if (in->is_dit_clear) { d = 0; c = 1; }
                if (in->is_stack_zero) {
                    ct_bs_clr(ds, ct_slot_find(&slots, in->slot_key1));
                    if (in->has_slot2) ct_bs_clr(ds, ct_slot_find(&slots, in->slot_key2));
                } else if (in->is_stack_write) {
                    ct_bs_set(ds, ct_slot_find(&slots, in->slot_key1));
                    if (in->has_slot2) ct_bs_set(ds, ct_slot_find(&slots, in->slot_key2));
                }
                ct_arm64_step_taint(in, &slots, &pt, st);
                dv &= ~in->vec_zero_mask;
                dv |= in->vec_def_mask;
                dg &= ~in->gpr_zero_mask;
                dg |= in->gpr_def_mask;
            }
            dit_out[b] = d; clr_out[b] = c;
            memcpy(ds_out + (size_t)b * bs_w, ds, sizeof(uint64_t) * bs_w);
            dv_out[b] = dv; dg_out[b] = dg; pt_out[b] = pt;
            memcpy(st_out + (size_t)b * bs_w, st, sizeof(uint64_t) * bs_w);
            int32_t succs[2] = { succ0[b], succ1[b] };
            for (int si = 0; si < 2; ++si) {
                int32_t t = succs[si];
                if (t < 0) continue;
                if (!reach[t]) {
                    reach[t] = 1;
                    dit_in[t] = d; clr_in[t] = c;
                    memcpy(ds_in + (size_t)t * bs_w, ds, sizeof(uint64_t) * bs_w);
                    dv_in[t] = dv; dg_in[t] = dg; pt_in[t] = pt;
                    memcpy(st_in + (size_t)t * bs_w, st, sizeof(uint64_t) * bs_w);
                    changed = 1;
                } else {
                    int nd = d < dit_in[t] ? d : dit_in[t];
                    int nc = clr_in[t] | c;
                    int dsc = ct_bs_or_changed(ds_in + (size_t)t * bs_w, ds, bs_w);
                    uint32_t ndv = dv_in[t] | dv;
                    uint32_t ndg = dg_in[t] | dg;
                    uint32_t npt = pt_in[t] | pt;
                    int stc = ct_bs_or_changed(st_in + (size_t)t * bs_w, st, bs_w);
                    if (nd != dit_in[t] || nc != clr_in[t] || dsc ||
                        ndv != dv_in[t] || ndg != dg_in[t] || npt != pt_in[t] || stc) {
                        dit_in[t] = nd; clr_in[t] = nc;
                        dv_in[t] = ndv; dg_in[t] = ndg;
                        pt_in[t] = npt;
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
        memcpy(ds, ds_in + (size_t)b * bs_w, sizeof(uint64_t) * bs_w);
        uint32_t dv = dv_in[b];
        uint32_t dg = dg_in[b];
        uint32_t pt = pt_in[b];
        memcpy(st, st_in + (size_t)b * bs_w, sizeof(uint64_t) * bs_w);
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
            int mbase = ct_arm64_mem_base_reg(in->mnem, in->ops);
            if (is_arm64_var_indexed_mem(in->mnem, in->ops) ||
                (mbase >= 0 && (pt & (1u << (unsigned)mbase)))) {
                snprintf(err_buf, err_cap,
                         "asm-gate: @secret function '%s' performs variable-indexed memory access '%s %s' (forbidden: cache-timing side-channel)",
                         af->name, in->mnem, in->ops);
                return WKY_ASM_CT_VIOLATION;
            }
            ct_arm64_step_taint(in, &slots, &pt, st);
            if (in->is_dit_set1) {
                if (d == 0) d = 1;
                continue;
            }
            if (in->is_isb) {
                if (d == 1) d = 2;
                continue;
            }
            uint32_t ds_dirty = ct_bs_popcount(ds, bs_w);
            if (in->is_dit_clear) {
                if (check_dit && (ds_dirty != 0 || dv != 0 || (dg & gpr_check_mask) != 0)) {
                    snprintf(err_buf, err_cap,
                             "asm-gate: '%s' clears DIT (`msr DIT, #0`) before scrubbing completes",
                             af->name);
                    return WKY_ASM_CT_VIOLATION;
                }
                d = 0; c = 1;
                continue;
            }
            if (in->is_stack_zero) {
                ct_bs_clr(ds, ct_slot_find(&slots, in->slot_key1));
                if (in->has_slot2) ct_bs_clr(ds, ct_slot_find(&slots, in->slot_key2));
            } else if (in->is_stack_write) {
                ct_bs_set(ds, ct_slot_find(&slots, in->slot_key1));
                if (in->has_slot2) ct_bs_set(ds, ct_slot_find(&slots, in->slot_key2));
            }
            dv &= ~in->vec_zero_mask;
            dv |= in->vec_def_mask;
            dg &= ~in->gpr_zero_mask;
            dg |= in->gpr_def_mask;
            ds_dirty = ct_bs_popcount(ds, bs_w);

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
                if (check_scrub && ds_dirty != 0) {
                    snprintf(err_buf, err_cap,
                             "asm-gate: @secret function '%s' has exit path leaving %u stack slot(s) unscrubbed before ret",
                             af->name, ds_dirty);
                    return WKY_ASM_CT_VIOLATION;
                }
                continue;
            }
            if (check_dit) {
                if (in->is_prologue && d == 0 && !c) continue;
                if (in->is_epilogue && c && ds_dirty == 0 && dv == 0 && (dg & gpr_check_mask) == 0) continue;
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

    CtSlotTab slots = { .arena = arena };
    for (uint32_t i = 0; i < n; ++i) {
        const AsmInsn *in = &af->insns[i];
        if (in->is_stack_write || in->is_stack_zero) {
            ct_slot_intern(&slots, in->slot_key1);
        }
    }
    uint32_t bs_w = ct_bs_words(slots.count);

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
    uint64_t *ds_in = arena_alloc(arena, sizeof(uint64_t) * bc * bs_w);
    uint64_t *ds_out = arena_alloc(arena, sizeof(uint64_t) * bc * bs_w);
    uint32_t *dv_in = arena_alloc(arena, sizeof(*dv_in) * bc);
    uint32_t *dv_out = arena_alloc(arena, sizeof(*dv_out) * bc);
    uint32_t *da_in = arena_alloc(arena, sizeof(*da_in) * bc);
    uint32_t *da_out = arena_alloc(arena, sizeof(*da_out) * bc);
    uint8_t *dk_in = arena_alloc(arena, sizeof(*dk_in) * bc);
    uint8_t *dk_out = arena_alloc(arena, sizeof(*dk_out) * bc);
    uint32_t *dg_in = arena_alloc(arena, sizeof(*dg_in) * bc);
    uint32_t *dg_out = arena_alloc(arena, sizeof(*dg_out) * bc);
    uint32_t *pt_in = arena_alloc(arena, sizeof(*pt_in) * bc);
    uint32_t *pt_out = arena_alloc(arena, sizeof(*pt_out) * bc);
    uint64_t *st_in = arena_alloc(arena, sizeof(uint64_t) * bc * bs_w);
    uint64_t *st_out = arena_alloc(arena, sizeof(uint64_t) * bc * bs_w);
    uint64_t *ds = arena_alloc(arena, sizeof(uint64_t) * bs_w);
    uint64_t *st = arena_alloc(arena, sizeof(uint64_t) * bs_w);
    memset(reach, 0, sizeof(*reach) * bc);
    memset(lf_in, 0, sizeof(*lf_in) * bc);
    memset(lf_out, 0, sizeof(*lf_out) * bc);
    memset(ds_in, 0, sizeof(uint64_t) * bc * bs_w);
    memset(ds_out, 0, sizeof(uint64_t) * bc * bs_w);
    memset(dv_in, 0, sizeof(*dv_in) * bc);
    memset(dv_out, 0, sizeof(*dv_out) * bc);
    memset(da_in, 0, sizeof(*da_in) * bc);
    memset(da_out, 0, sizeof(*da_out) * bc);
    memset(dk_in, 0, sizeof(*dk_in) * bc);
    memset(dk_out, 0, sizeof(*dk_out) * bc);
    memset(dg_in, 0, sizeof(*dg_in) * bc);
    memset(dg_out, 0, sizeof(*dg_out) * bc);
    memset(pt_in, 0, sizeof(*pt_in) * bc);
    memset(pt_out, 0, sizeof(*pt_out) * bc);
    memset(st_in, 0, sizeof(uint64_t) * bc * bs_w);
    memset(st_out, 0, sizeof(uint64_t) * bc * bs_w);
    reach[0] = 1;

    int changed = 1;
    for (uint32_t iter = 0; iter < bc * 8 + 16 && changed; ++iter) {
        changed = 0;
        for (uint32_t b = 0; b < bc; ++b) {
            if (!reach[b]) continue;
            int lf = lf_in[b];
            memcpy(ds, ds_in + (size_t)b * bs_w, sizeof(uint64_t) * bs_w);
            uint32_t dv = dv_in[b];
            uint32_t da = da_in[b];
            uint8_t dk = dk_in[b];
            uint32_t dg = dg_in[b];
            uint32_t pt = pt_in[b];
            memcpy(st, st_in + (size_t)b * bs_w, sizeof(uint64_t) * bs_w);
            for (uint32_t i = bb_start[b]; i < bb_end[b]; ++i) {
                const AsmInsn *in = &af->insns[i];
                if (in->is_lfence) lf = 1;
                if (in->is_stack_zero) {
                    ct_bs_clr(ds, ct_slot_find(&slots, in->slot_key1));
                } else if (in->is_stack_write) {
                    ct_bs_set(ds, ct_slot_find(&slots, in->slot_key1));
                }
                ct_x86_step_taint(in, &slots, &pt, st);
                dv &= ~in->vec_zero_mask;
                dv |= in->vec_def_mask;
                da &= ~in->avx_zero_mask;
                da |= in->avx_def_mask;
                dk = (uint8_t)((dk & (uint8_t)~in->kreg_zero_mask) | in->kreg_def_mask);
                dg &= ~in->gpr_zero_mask;
                dg |= in->gpr_def_mask;
            }
            lf_out[b] = lf;
            memcpy(ds_out + (size_t)b * bs_w, ds, sizeof(uint64_t) * bs_w);
            dv_out[b] = dv; da_out[b] = da; dk_out[b] = dk; dg_out[b] = dg; pt_out[b] = pt;
            memcpy(st_out + (size_t)b * bs_w, st, sizeof(uint64_t) * bs_w);
            int32_t succs[2] = { succ0[b], succ1[b] };
            for (int si = 0; si < 2; ++si) {
                int32_t t = succs[si];
                if (t < 0) continue;
                if (!reach[t]) {
                    reach[t] = 1;
                    lf_in[t] = lf;
                    memcpy(ds_in + (size_t)t * bs_w, ds, sizeof(uint64_t) * bs_w);
                    dv_in[t] = dv; da_in[t] = da; dk_in[t] = dk; dg_in[t] = dg; pt_in[t] = pt;
                    memcpy(st_in + (size_t)t * bs_w, st, sizeof(uint64_t) * bs_w);
                    changed = 1;
                } else {
                    int nlf = lf < lf_in[t] ? lf : lf_in[t];
                    int dsc = ct_bs_or_changed(ds_in + (size_t)t * bs_w, ds, bs_w);
                    uint32_t ndv = dv_in[t] | dv;
                    uint32_t nda = da_in[t] | da;
                    uint8_t ndk = (uint8_t)(dk_in[t] | dk);
                    uint32_t ndg = dg_in[t] | dg;
                    uint32_t npt = pt_in[t] | pt;
                    int stc = ct_bs_or_changed(st_in + (size_t)t * bs_w, st, bs_w);
                    if (nlf != lf_in[t] || dsc || ndv != dv_in[t] ||
                        nda != da_in[t] || ndk != dk_in[t] || ndg != dg_in[t] ||
                        npt != pt_in[t] || stc) {
                        lf_in[t] = nlf; dv_in[t] = ndv; da_in[t] = nda; dk_in[t] = ndk; dg_in[t] = ndg;
                        pt_in[t] = npt;
                        changed = 1;
                    }
                }
            }
        }
    }

    for (uint32_t b = 0; b < bc; ++b) {
        if (!reach[b]) continue;
        int lf = lf_in[b];
        memcpy(ds, ds_in + (size_t)b * bs_w, sizeof(uint64_t) * bs_w);
        uint32_t dv = dv_in[b];
        uint32_t da = da_in[b];
        uint8_t dk = dk_in[b];
        uint32_t dg = dg_in[b];
        uint32_t pt = pt_in[b];
        memcpy(st, st_in + (size_t)b * bs_w, sizeof(uint64_t) * bs_w);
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
            if (is_x86_var_indexed_mem(in->ops) || ct_x86_mem_uses_tainted_base(in->mnem, in->ops, pt)) {
                snprintf(err_buf, err_cap,
                         "asm-gate: @secret x86-64 function '%s' performs variable-indexed memory access '%s %s' (forbidden: cache-timing side-channel)",
                         af->name, in->mnem, in->ops);
                return WKY_ASM_CT_VIOLATION;
            }
            ct_x86_step_taint(in, &slots, &pt, st);
            if (in->is_lfence) { lf = 1; continue; }
            if (in->is_stack_zero) {
                ct_bs_clr(ds, ct_slot_find(&slots, in->slot_key1));
            } else if (in->is_stack_write) {
                ct_bs_set(ds, ct_slot_find(&slots, in->slot_key1));
            }
            dv &= ~in->vec_zero_mask;
            dv |= in->vec_def_mask;
            da &= ~in->avx_zero_mask;
            da |= in->avx_def_mask;
            dk = (uint8_t)((dk & (uint8_t)~in->kreg_zero_mask) | in->kreg_def_mask);
            dg &= ~in->gpr_zero_mask;
            dg |= in->gpr_def_mask;

            if (in->is_ret) {
                uint32_t ds_dirty = ct_bs_popcount(ds, bs_w);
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
                if (check_scrub && ds_dirty != 0) {
                    snprintf(err_buf, err_cap,
                             "asm-gate: @secret x86-64 function '%s' has exit path leaving %u stack slot(s) unscrubbed before ret",
                             af->name, ds_dirty);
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

static int asm_direct_mir_call(const MirFunc *caller, const char *symbol) {
    const char *name = strip_proven_sym(symbol);
    for (uint32_t b = 0; b < caller->block_count; ++b) {
        const MirBlock *block = &caller->blocks[b];
        for (uint32_t i = 0; i < block->inst_count; ++i) {
            const MirInst *in = &block->insts[i];
            if (in->op != MIR_OP_CALL || !in->callee_name) continue;
            if (!strcmp(in->callee_name, name)) return 1;
            /* Mach-O adds one leading underscore even to __wky_ names. */
            if (!strncmp(name, "___", 3) && !strcmp(in->callee_name, name + 1)) return 1;
        }
    }
    return 0;
}

AsmFunc *find_trap_dfs(AsmFunc *funcs, uint32_t count, AsmFunc *cur,
                              unsigned char *vis, const MirFunc *sibling_caller) {
    uint32_t idx = (uint32_t)(cur - funcs);
    if (vis[idx]) return NULL;
    vis[idx] = 1;
    if (cur->has_trap) return cur;
    for (uint32_t i = 0; i < cur->callee_count; ++i) {
        AsmFunc *c = find_asm_func(funcs, count, cur->callees[i]);
        if (!c || (sibling_caller && asm_direct_mir_call(sibling_caller, c->name))) continue;
        AsmFunc *hit = find_trap_dfs(funcs, count, c, vis, NULL);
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

