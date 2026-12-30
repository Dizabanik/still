#include "asm_gate_internal.h"





const char *norm_sym(const char *s) {
    return (s && s[0] == '_' && s[1] != '_') ? s + 1 : s;
}

const char *strip_proven_sym(const char *s) {
    if (!s) return s;
    if (strncmp(s, "l___wky_proven_", 15) == 0) return s + 15;
    if (strncmp(s, "___wky_proven_", 14) == 0)  return s + 14;
    if (strncmp(s, "__wky_proven_", 13) == 0)   return s + 13;
    return s;
}

static char *trim_s(char *s) {
    while (*s && isspace((unsigned char)*s)) s++;
    size_t n = strlen(s);
    while (n && isspace((unsigned char)s[n - 1])) s[--n] = '\0';
    return s;
}

int is_precond_trap_callee(const char *sym) {
    if (!sym) return 0;
    return !strcmp(sym, "__wky_precond_trap") || !strcmp(sym, "___wky_precond_trap");
}

int is_trap_callee(const char *sym) {
    const char *n = norm_sym(sym);
    if (!n) return 0;
    return !strcmp(n, "abort") || !strcmp(n, "wky_trap") ||
           !strcmp(n, "__builtin_trap") || !strcmp(n, "__stack_chk_fail") ||
           !strcmp(n, "___stack_chk_fail") || !strcmp(n, "exit") ||
           !strcmp(n, "_exit");
}

/* Compiler-synthesized helper calls that break constant-time or require auditing. */
int is_ct_unsafe_helper(const char *sym) {
    const char *n = norm_sym(sym);
    if (!n) return 0;
    return !strcmp(n, "memcpy") || !strcmp(n, "memmove") || !strcmp(n, "memset") ||
           !strcmp(n, "__divti3") || !strcmp(n, "__udivti3") ||
           !strcmp(n, "__divdi3") || !strcmp(n, "__udivdi3") ||
           !strcmp(n, "__modti3") || !strcmp(n, "__umodti3") ||
           !strncmp(n, "__aeabi_idiv", 12) || !strncmp(n, "__aeabi_uidiv", 13);
}

int is_stack_probe_helper(const char *sym) {
    const char *n = norm_sym(sym);
    if (!n) return 0;
    return !strcmp(n, "__chkstk") || !strcmp(n, "___chkstk_darwin") ||
           !strcmp(n, "__probe_stack");
}

int parse_imm_val(const char *s, uint64_t *out) {
    if (!s) return 0;
    while (*s == ' ' || *s == '\t' || *s == '#' || *s == '$') s++;
    int neg = 0;
    if (*s == '-') { neg = 1; s++; }
    if (!isdigit((unsigned char)*s)) return 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 0);
    if (end == s) return 0;
    (void)neg;
    *out = v;
    return 1;
}

const char *extract_branch_target(Arena *arena, const char *ops, int *is_intra_offset) {
    if (is_intra_offset) *is_intra_offset = 0;
    const char *lt = strchr(ops, '<');
    const char *gt = lt ? strchr(lt + 1, '>') : NULL;
    if (lt && gt && gt > lt + 1) {
        size_t len = (size_t)(gt - lt - 1);
        char *nm = arena_alloc(arena, len + 1);
        memcpy(nm, lt + 1, len);
        nm[len] = '\0';
        char *plus = strchr(nm, '+');
        if (plus) {
            if (is_intra_offset) *is_intra_offset = 1;
            *plus = '\0';
        }
        return arena_strdup(arena, norm_sym(nm));
    }
    /* Fallback: trailing symbol token (e.g. `bl _abort`). */
    const char *end = ops + strlen(ops);
    while (end > ops && isspace((unsigned char)end[-1])) end--;
    const char *start = end;
    while (start > ops && (isalnum((unsigned char)start[-1]) || start[-1] == '_' || start[-1] == '.' || start[-1] == '$'))
        start--;
    if (end > start && !isdigit((unsigned char)*start)) {
        size_t len = (size_t)(end - start);
        char *nm = arena_alloc(arena, len + 1);
        memcpy(nm, start, len);
        nm[len] = '\0';
        return arena_strdup(arena, norm_sym(nm));
    }
    return NULL;
}

void add_callee(Arena *arena, AsmFunc *fn, const char *callee) {
    if (!callee || !*callee) return;
    for (uint32_t i = 0; i < fn->callee_count; ++i)
        if (!strcmp(fn->callees[i], callee)) return;
    if (fn->callee_count == fn->callee_cap) {
        uint32_t nc = fn->callee_cap ? fn->callee_cap * 2 : 8;
        const char **arr = arena_alloc(arena, sizeof(*arr) * nc);
        if (fn->callee_count) memcpy(arr, fn->callees, sizeof(*arr) * fn->callee_count);
        fn->callees = arr;
        fn->callee_cap = nc;
    }
    fn->callees[fn->callee_count++] = callee;
}


int parse_symtab_line(Arena *arena, const char *line, SymMap *out) {
    /* e.g. `0000000000000000 g     F __TEXT,__text _mask`
     * or   `0000000000000000 g     F .text  0000000000000015 mask` */
    if (!isxdigit((unsigned char)line[0])) return 0;
    char *end = NULL;
    unsigned long long addr = strtoull(line, &end, 16);
    if (end == line || (*end != ' ' && *end != '\t')) return 0;
    if (!strstr(end, " F ")) return 0;
    int is_global = (strstr(end, " g ") != NULL);
    /* Last whitespace-delimited token is the symbol name. */
    const char *p = line + strlen(line);
    while (p > line && isspace((unsigned char)p[-1])) p--;
    const char *s = p;
    while (s > line && !isspace((unsigned char)s[-1])) s--;
    if (p <= s) return 0;
    size_t len = (size_t)(p - s);
    char *nm = arena_alloc(arena, len + 1);
    memcpy(nm, s, len);
    nm[len] = '\0';
    if (!strncmp(nm, "ltmp", 4) && isdigit((unsigned char)nm[4])) return 0;
    out->addr = addr;
    out->name = nm;
    out->is_global = is_global;
    return 1;
}

const char *lookup_sym_addr(const SymMap *syms, uint32_t count, uint64_t addr) {
    const char *best = NULL;
    for (uint32_t i = 0; i < count; ++i) {
        if (syms[i].addr != addr) continue;
        if (syms[i].is_global) return syms[i].name;
        if (!best) best = syms[i].name;
    }
    return best;
}

const char *parse_reloc_target(Arena *arena, const char *line) {
    if (!strstr(line, "RELOC_BRANCH") && !strstr(line, "R_X86_64_PLT32") &&
        !strstr(line, "R_X86_64_PC32") && !strstr(line, "R_AARCH64_CALL26") &&
        !strstr(line, "R_AARCH64_JUMP26"))
        return NULL;
    const char *p = line + strlen(line);
    while (p > line && isspace((unsigned char)p[-1])) p--;
    const char *s = p;
    while (s > line && !isspace((unsigned char)s[-1])) s--;
    if (p <= s) return NULL;
    size_t len = (size_t)(p - s);
    char *nm = arena_alloc(arena, len + 1);
    memcpy(nm, s, len);
    nm[len] = '\0';
    char *add = strpbrk(nm, "+-");
    if (add) *add = '\0';
    /* LLVM can refer to an ELF section instead of the local callee. */
    if (!strncmp(nm, ".text.wky.", 10)) nm += 10;
    return *nm ? arena_strdup(arena, norm_sym(nm)) : NULL;
}

int parse_sym_header(const char *line, uint64_t *addr_out, char *out, size_t cap) {
    /* Matches llvm-objdump headers: `0000000000000000 <_foo>:` or `<_foo>:` */
    const char *lt = strchr(line, '<');
    const char *gt = lt ? strchr(lt + 1, '>') : NULL;
    if (!lt || !gt || gt[1] != ':') return 0;
    if (addr_out) {
        *addr_out = 0;
        const char *p = line;
        while (*p && isspace((unsigned char)*p)) p++;
        if (isxdigit((unsigned char)*p)) *addr_out = strtoull(p, NULL, 16);
    }
    size_t len = (size_t)(gt - lt - 1);
    if (!len || len + 1 >= cap) return 0;
    memcpy(out, lt + 1, len);
    out[len] = '\0';
    return 1;
}

WkyAsmArch detect_arch(const char *text, WkyAsmArch hint) {
    if (hint != WKY_ASM_ARCH_UNKNOWN) return hint;
    if (strstr(text, "arm64") || strstr(text, "aarch64")) return WKY_ASM_ARCH_ARM64;
    if (strstr(text, "x86-64") || strstr(text, "x86_64") || strstr(text, "%rsp") || strstr(text, "%rbp"))
        return WKY_ASM_ARCH_X86_64;
    if (strstr(text, "sp, sp") || strstr(text, "\tret\n") || strstr(text, " stp\t") || strstr(text, " bl\t"))
        return WKY_ASM_ARCH_ARM64;
    return WKY_ASM_ARCH_UNKNOWN;
}

int parse_insn_line_ex(char *line, uint64_t *addr_out,
                              char **mnem_out, char **ops_out) {
    if (addr_out) *addr_out = 0;
    line = trim_s(line);
    if (!*line) return 0;
    /* Skip address prefix up to ':' if present. */
    char *colon = strchr(line, ':');
    if (!colon) return 0;
    if (addr_out && isxdigit((unsigned char)*line))
        *addr_out = strtoull(line, NULL, 16);
    char *p = colon + 1;
    while (*p && isspace((unsigned char)*p)) p++;
    /* Skip raw hex encoding bytes (e.g. "a9be7bfd" or "48 83 ec 20"). */
    while (*p) {
        char *s = p;
        while (*p && isxdigit((unsigned char)*p)) p++;
        size_t len = (size_t)(p - s);
        if ((len == 2 || len == 8 || len == 4) && (*p == ' ' || *p == '\t')) {
            while (*p && isspace((unsigned char)*p)) p++;
            /* Keep skipping only if next token is also 2-hex-digit byte or tabs follow */
            if (len == 8) break;
            continue;
        }
        p = s;
        break;
    }
    while (*p && isspace((unsigned char)*p)) p++;
    if (!*p || !isalpha((unsigned char)*p)) return 0;
    char *m = p;
    while (*p && !isspace((unsigned char)*p)) p++;
    if (*p) *p++ = '\0';
    while (*p && isspace((unsigned char)*p)) p++;
    /* Strip trailing comments (`//` or `;` or `# `). */
    char *c1 = strstr(p, "//");
    if (c1) *c1 = '\0';
    char *c2 = strchr(p, ';');
    if (c2) *c2 = '\0';
    *mnem_out = m;
    *ops_out = trim_s(p);
    return 1;
}

int parse_arm64_stack_slots(const char *mnem, const char *ops,
                                   uint64_t *k1, int *has2, uint64_t *k2) {
    *has2 = 0;
    const char *b = strstr(ops, "[sp");
    uint64_t base_tag = 0;
    if (!b) {
        b = strstr(ops, "[x29");
        if (!b) return 0;
        base_tag = (1ULL << 63);
    }
    int64_t off = 0;
    const char *comma = strchr(b, ',');
    const char *rb = strchr(b, ']');
    if (comma && rb && comma < rb) {
        const char *q = comma + 1;
        while (*q && (*q == ' ' || *q == '\t' || *q == '#')) q++;
        off = strtoll(q, NULL, 0);
    }
    /* Encode signed offset biased by 2^31 so negative [x29, #-8] never collides. */
    uint64_t enc = base_tag | (uint64_t)((int64_t)off + (1LL << 31));
    *k1 = enc;
    if (!strcmp(mnem, "stp")) {
        int step = (ops[0] == 'w') ? 4 : ((ops[0] == 'q') ? 16 : 8);
        *has2 = 1;
        *k2 = base_tag | (uint64_t)((int64_t)(off + step) + (1LL << 31));
    }
    return 1;
}

int is_arm64_frame_record_pair(const char *ops) {
    return strstr(ops, "x29, x30") != NULL;
}

static int parse_arm64_x_reg(const char *s, const char **after) {
    if (!s || s[0] != 'x' || !isdigit((unsigned char)s[1])) return -1;
    char *end = NULL;
    long n = strtol(s + 1, &end, 10);
    if (n < 0 || n > 30) return -1;
    if (after) *after = end;
    return (int)n;
}

/* Matches ABI callee-saved register save/restore pairs (`stp/ldp x19..x30, x19..x30, [sp...]`).
 * Only exempted as non-secret prologue saves BEFORE `msr DIT, #1` executes (saves caller state). */
int is_arm64_callee_saved_pair(const char *ops) {
    if (!ops) return 0;
    const char *p = ops;
    while (*p == ' ' || *p == '\t') p++;
    int r1 = parse_arm64_x_reg(p, &p);
    if (r1 < 19 || r1 > 30) return 0;
    while (*p == ' ' || *p == '\t') p++;
    if (*p != ',') return 0;
    p++;
    while (*p == ' ' || *p == '\t') p++;
    int r2 = parse_arm64_x_reg(p, &p);
    if (r2 < 19 || r2 > 30) return 0;
    while (*p == ' ' || *p == '\t') p++;
    if (*p != ',') return 0;
    return strstr(p, "[sp") != NULL;
}

static int parse_vec_reg_num(const char *tok) {
    if (!tok || !*tok) return -1;
    char c = (char)tolower((unsigned char)tok[0]);
    if (c != 'v' && c != 'q' && c != 'd' && c != 's' && c != 'h' && c != 'b') return -1;
    if (!isdigit((unsigned char)tok[1])) return -1;
    char *end = NULL;
    long n = strtol(tok + 1, &end, 10);
    if (n < 0 || n > 31) return -1;
    if (*end == '\0' || *end == '.' || *end == ',' || *end == ' ' || *end == '\t' || *end == ']')
        return (int)n;
    return -1;
}

void classify_arm64_vec(const char *mnem, const char *ops,
                               uint32_t *def_mask, uint32_t *zero_mask) {
    *def_mask = 0;
    *zero_mask = 0;
    /* Only consider instructions whose first operand is a vector/FP register. */
    if (!strcmp(mnem, "str") || !strcmp(mnem, "stp") || !strcmp(mnem, "stur") ||
        !strcmp(mnem, "cmp") || !strcmp(mnem, "fcmp") || !strcmp(mnem, "fcmpe") ||
        !strcmp(mnem, "st1") || !strcmp(mnem, "st2"))
        return;
    const char *p = ops;
    while (*p && isspace((unsigned char)*p)) p++;
    int dst = parse_vec_reg_num(p);
    if (dst < 0) return;
    uint32_t bit = 1u << (unsigned)dst;
    /* Detect guaranteed zeroing patterns for NEON/FP registers.
     * Note: llvm-objdump emits `movi.2d v0, #0000000000000000` on Mach-O ARM64. */
    if (!strcmp(mnem, "movi") || !strncmp(mnem, "movi.", 5)) {
        const char *c = strchr(p, ',');
        if (c) {
            c++;
            while (*c && (*c == ' ' || *c == '\t' || *c == '#')) c++;
            char *end = NULL;
            unsigned long long v = strtoull(c, &end, 0);
            if (end > c && v == 0ULL) {
                *zero_mask = bit;
                return;
            }
        }
    } else if (!strcmp(mnem, "eor") || !strncmp(mnem, "eor.", 4)) {
        const char *c1 = strchr(p, ',');
        const char *c2 = c1 ? strchr(c1 + 1, ',') : NULL;
        if (c1 && c2) {
            const char *s1 = c1 + 1; while (*s1 && isspace((unsigned char)*s1)) s1++;
            const char *s2 = c2 + 1; while (*s2 && isspace((unsigned char)*s2)) s2++;
            if (parse_vec_reg_num(s1) == dst && parse_vec_reg_num(s2) == dst) {
                *zero_mask = bit;
                return;
            }
        }
    } else if ((!strcmp(mnem, "fmov") || !strcmp(mnem, "dup")) &&
               (strstr(p, "xzr") || strstr(p, "wzr"))) {
        *zero_mask = bit;
        return;
    }
    *def_mask = bit;
}

static int parse_arm64_caller_gpr(const char *tok) {
    if (!tok || !*tok) return -1;
    char c = (char)tolower((unsigned char)tok[0]);
    if (c != 'x' && c != 'w') return -1;
    if (!isdigit((unsigned char)tok[1])) return -1;
    char *end = NULL;
    long n = strtol(tok + 1, &end, 10);
    /* Caller-saved GPRs on ARM64: x0..x17 / w0..w17 (x0 checked only on void-returning @secret fns; x18 platform). */
    if (n < 0 || n > 17) return -1;
    if (*end == '\0' || *end == ',' || *end == ' ' || *end == '\t' || *end == ']')
        return (int)n;
    return -1;
}

static int is_arm64_zero_reg(const char *tok) {
    return (!strncmp(tok, "xzr", 3) || !strncmp(tok, "wzr", 3)) &&
           (tok[3] == '\0' || tok[3] == ',' || isspace((unsigned char)tok[3]));
}

void classify_arm64_gpr(const char *mnem, const char *ops,
                               uint32_t *def_mask, uint32_t *zero_mask) {
    *def_mask = 0;
    *zero_mask = 0;
    if (!strcmp(mnem, "str") || !strcmp(mnem, "stp") || !strcmp(mnem, "stur") ||
        !strcmp(mnem, "strb") || !strcmp(mnem, "strh") || !strcmp(mnem, "stlr") ||
        !strcmp(mnem, "cmp") || !strcmp(mnem, "cmn") || !strcmp(mnem, "tst") ||
        !strcmp(mnem, "cbz") || !strcmp(mnem, "cbnz") || !strcmp(mnem, "tbz") ||
        !strcmp(mnem, "tbnz") || !strcmp(mnem, "b") || !strncmp(mnem, "b.", 2) ||
        !strcmp(mnem, "bl") || !strcmp(mnem, "blr") || !strcmp(mnem, "br") ||
        !strcmp(mnem, "braa") || !strcmp(mnem, "brab") || !strcmp(mnem, "msr") ||
        !strcmp(mnem, "ret") || !strcmp(mnem, "prfm"))
        return;
    const char *p = ops;
    while (*p && isspace((unsigned char)*p)) p++;
    int dst = parse_arm64_caller_gpr(p);
    if (!strcmp(mnem, "ldp")) {
        if (dst >= 0) *def_mask |= (1u << (unsigned)dst);
        const char *c1 = strchr(p, ',');
        if (c1) {
            c1++; while (*c1 && isspace((unsigned char)*c1)) c1++;
            int dst2 = parse_arm64_caller_gpr(c1);
            if (dst2 >= 0) *def_mask |= (1u << (unsigned)dst2);
        }
        return;
    }
    if (dst < 0) return;
    uint32_t bit = 1u << (unsigned)dst;
    const char *c1 = strchr(p, ',');
    if (c1) {
        const char *s1 = c1 + 1;
        while (*s1 && isspace((unsigned char)*s1)) s1++;
        if (!strcmp(mnem, "mov") || !strcmp(mnem, "movz")) {
            if (is_arm64_zero_reg(s1)) { *zero_mask = bit; return; }
            if (*s1 == '#') {
                char *end = NULL;
                unsigned long long v = strtoull(s1 + 1, &end, 0);
                if (end > s1 + 1 && v == 0ULL) { *zero_mask = bit; return; }
            }
        } else if (!strcmp(mnem, "eor") || !strcmp(mnem, "sub")) {
            const char *c2 = strchr(s1, ',');
            if (c2) {
                const char *s2 = c2 + 1; while (*s2 && isspace((unsigned char)*s2)) s2++;
                if (parse_arm64_caller_gpr(s1) == dst && parse_arm64_caller_gpr(s2) == dst) {
                    *zero_mask = bit;
                    return;
                }
            }
        } else if (!strcmp(mnem, "orr")) {
            const char *c2 = strchr(s1, ',');
            if (c2) {
                const char *s2 = c2 + 1; while (*s2 && isspace((unsigned char)*s2)) s2++;
                if (is_arm64_zero_reg(s1) && is_arm64_zero_reg(s2)) {
                    *zero_mask = bit;
                    return;
                }
            }
        }
    }
    *def_mask = bit;
}

/* --- x86-64 AT&T syntax classifiers (for DOITM + all-exit-path CFG parity) --- */
static int parse_x86_caller_gpr(const char *tok, int *width_out) {
    if (width_out) *width_out = 0;
    if (!tok || tok[0] != '%') return -1;
    char reg[16];
    size_t i = 0;
    const char *p = tok + 1;
    while (*p && isalnum((unsigned char)*p) && i + 1 < sizeof(reg))
        reg[i++] = (char)tolower((unsigned char)*p++);
    reg[i] = '\0';
    if (*p != '\0' && *p != ',' && !isspace((unsigned char)*p)) return -1;
    /* Caller-saved GPRs on x86-64 SysV: bit 0 = rax (checked on void-returning @secret fns),
     * bits 1..8 = rcx, rdx, rsi, rdi, r8, r9, r10, r11.
     * Track bit-width so partial 8/16-bit writes (e.g. `xor %al, %al`) never count as full 64-bit scrubbing! */
    static const struct { const char *name; int id; int width; } tbl[] = {
        {"rax",0,64}, {"eax",0,32}, {"ax",0,16},  {"al",0,8},  {"ah",0,8},
        {"rcx",1,64}, {"ecx",1,32}, {"cx",1,16},  {"cl",1,8},  {"ch",1,8},
        {"rdx",2,64}, {"edx",2,32}, {"dx",2,16},  {"dl",2,8},  {"dh",2,8},
        {"rsi",3,64}, {"esi",3,32}, {"si",3,16},  {"sil",3,8},
        {"rdi",4,64}, {"edi",4,32}, {"di",4,16},  {"dil",4,8},
        {"r8",5,64},  {"r8d",5,32}, {"r8w",5,16}, {"r8b",5,8},
        {"r9",6,64},  {"r9d",6,32}, {"r9w",6,16}, {"r9b",6,8},
        {"r10",7,64}, {"r10d",7,32},{"r10w",7,16},{"r10b",7,8},
        {"r11",8,64}, {"r11d",8,32},{"r11w",8,16},{"r11b",8,8},
    };
    for (size_t k = 0; k < sizeof(tbl) / sizeof(tbl[0]); ++k) {
        if (!strcmp(reg, tbl[k].name)) {
            if (width_out) *width_out = tbl[k].width;
            return tbl[k].id;
        }
    }
    return -1;
}

static int parse_x86_vec_reg(const char *tok, int *width_out, int *masked_out) {
    if (width_out) *width_out = 0;
    if (masked_out) *masked_out = 0;
    if (!tok || tok[0] != '%') return -1;
    char pfx = (char)tolower((unsigned char)tok[1]);
    if ((pfx != 'x' && pfx != 'y' && pfx != 'z') ||
        tolower((unsigned char)tok[2]) != 'm' || tolower((unsigned char)tok[3]) != 'm')
        return -1;
    if (!isdigit((unsigned char)tok[4])) return -1;
    char *end = NULL;
    long n = strtol(tok + 4, &end, 10);
    if (n < 0 || n > 31) return -1;
    if (*end == '{') {
        /* AVX-512 opmask `{kN}` / `{kN}{z}`: track as dirty, never as guaranteed unmasked zeroing. */
        if (width_out) *width_out = (pfx == 'z') ? 512 : (pfx == 'y' ? 256 : 128);
        if (masked_out) *masked_out = 1;
        return (int)n;
    }
    if (*end == '\0' || *end == ',' || isspace((unsigned char)*end)) {
        if (width_out) *width_out = (pfx == 'z') ? 512 : (pfx == 'y' ? 256 : 128);
        return (int)n;
    }
    return -1;
}

static int parse_x86_kreg(const char *tok, int *masked_out) {
    if (masked_out) *masked_out = 0;
    if (!tok || tok[0] != '%' || tolower((unsigned char)tok[1]) != 'k') return -1;
    if (tok[2] < '0' || tok[2] > '7') return -1;
    int id = tok[2] - '0';
    if (tok[3] == '{') {
        if (masked_out) *masked_out = 1;
        return id;
    }
    if (tok[3] == '\0' || tok[3] == ',' || isspace((unsigned char)tok[3]))
        return id;
    return -1;
}

static const char *last_operand_top(const char *ops) {
    int paren = 0;
    const char *last = ops;
    for (const char *p = ops; *p; ++p) {
        if (*p == '(') paren++;
        else if (*p == ')' && paren > 0) paren--;
        else if (*p == ',' && paren == 0) last = p + 1;
    }
    while (*last && isspace((unsigned char)*last)) last++;
    return last;
}

static int parse_x86_stack_slot(const char *op, uint64_t *key_out) {
    const char *lp = strchr(op, '(');
    if (!lp) return 0;
    uint64_t base_tag = 0;
    if (strstr(lp, "%rbp")) base_tag = (1ULL << 63);
    else if (!strstr(lp, "%rsp")) return 0;
    int64_t off = 0;
    if (lp > op) {
        char buf[32];
        size_t len = (size_t)(lp - op);
        if (len >= sizeof(buf)) len = sizeof(buf) - 1;
        memcpy(buf, op, len);
        buf[len] = '\0';
        off = strtoll(buf, NULL, 0);
    }
    *key_out = base_tag | (uint64_t)(off + (1LL << 31));
    return 1;
}

void classify_x86_regs_and_stack(const char *mnem, const char *ops, AsmInsn *ai) {
    if (!strcmp(mnem, "vzeroupper")) {
        /* Clears upper lanes (>128-bit) of ymm0..15 / zmm0..15 only (NOT xmm0..15 lower 128 bits, NOT zmm16..31). */
        ai->avx_zero_mask = 0xFFFFu;
        return;
    }
    if (!strcmp(mnem, "vzeroall")) {
        /* Zeroes full width of ymm0..15 (lower 128 bits + upper lanes of regs 0..15). */
        ai->vec_zero_mask = 0xFFFFu;
        ai->avx_zero_mask = 0xFFFFu;
        return;
    }
    if (!strcmp(mnem, "cmp") || !strcmp(mnem, "cmpl") || !strcmp(mnem, "cmpq") ||
        !strcmp(mnem, "test") || !strcmp(mnem, "testl") || !strcmp(mnem, "testq") ||
        !strcmp(mnem, "push") || !strcmp(mnem, "pushq") || !strcmp(mnem, "pop") ||
        !strcmp(mnem, "popq") || !strcmp(mnem, "call") || !strcmp(mnem, "callq") ||
        !strcmp(mnem, "jmp") || !strcmp(mnem, "jmpq") || mnem[0] == 'j' ||
        !strcmp(mnem, "ret") || !strcmp(mnem, "retq") || !strcmp(mnem, "lfence"))
        return;

    const char *dst = last_operand_top(ops);
    const char *src = ops;
    while (*src && isspace((unsigned char)*src)) src++;

    /* Stack slot writes / zeroes in AT&T syntax (`dst` is `off(%rbp|%rsp)`). */
    if (strchr(dst, '(')) {
        uint64_t sk = 0;
        if (parse_x86_stack_slot(dst, &sk)) {
            ai->slot_key1 = sk;
            int is_zero_imm = (src[0] == '$' && strtoull(src + 1, NULL, 0) == 0ULL &&
                               isdigit((unsigned char)src[1]));
            if ((!strncmp(mnem, "mov", 3)) && is_zero_imm) {
                ai->is_stack_zero = 1;
            } else {
                ai->is_stack_write = 1;
            }
        }
        return;
    }

    /* XMM/YMM/ZMM vector registers (`dst` is `%xmmN` / `%ymmN` / `%zmmN`). */
    int vw = 0, dst_masked = 0;
    int xd = parse_x86_vec_reg(dst, &vw, &dst_masked);
    if (xd >= 0) {
        uint32_t bit = 1u << (unsigned)xd;
        if (!dst_masked && (!strcmp(mnem, "pxor") || !strcmp(mnem, "xorps") || !strcmp(mnem, "xorpd"))) {
            /* Legacy SSE xor zeroes bits 0..127 ONLY; upper YMM/ZMM lanes remain dirty! */
            int sw = 0, sm = 0;
            if (parse_x86_vec_reg(src, &sw, &sm) == xd && !sm) { ai->vec_zero_mask = bit; return; }
        } else if (!dst_masked && (!strcmp(mnem, "vpxor") || !strcmp(mnem, "vpxord") || !strcmp(mnem, "vpxorq") ||
                   !strcmp(mnem, "vxorps") || !strcmp(mnem, "vxorpd"))) {
            /* Unmasked VEX/EVEX xor with identical operands zero-extends across full 512-bit register width. */
            int sw1 = 0, sw2 = 0, sm1 = 0, sm2 = 0;
            int s1 = parse_x86_vec_reg(src, &sw1, &sm1);
            const char *c1 = strchr(src, ',');
            if (c1 && !sm1) {
                c1++; while (*c1 && isspace((unsigned char)*c1)) c1++;
                if (s1 >= 0 && parse_x86_vec_reg(c1, &sw2, &sm2) == s1 && !sm2 && sw1 == sw2) {
                    ai->vec_zero_mask = bit;
                    ai->avx_zero_mask = bit;
                    return;
                }
            }
        }
        ai->vec_def_mask = bit;
        if (vw > 128) ai->avx_def_mask = bit;
        return;
    }

    /* AVX-512 opmask registers (`dst` is `%k0`..`%k7`, e.g. from vpcmp, vptestm, kmov).
     * Note: `vzeroupper` and `vzeroall` do NOT clear k0..k7! Only unmasked `kxor{b,w,d,q} %kS, %kS, %kD`
     * (which zero-extends to all 64 bits of %kD) scrubs an opmask register. */
    int kmasked = 0;
    int kd = parse_x86_kreg(dst, &kmasked);
    if (kd >= 0) {
        uint8_t kbit = (uint8_t)(1u << (unsigned)kd);
        if (!kmasked && (!strcmp(mnem, "kxorb") || !strcmp(mnem, "kxorw") ||
                         !strcmp(mnem, "kxord") || !strcmp(mnem, "kxorq"))) {
            int sm1 = 0, sm2 = 0;
            int s1 = parse_x86_kreg(src, &sm1);
            const char *c1 = strchr(src, ',');
            if (c1 && !sm1) {
                c1++; while (*c1 && isspace((unsigned char)*c1)) c1++;
                if (s1 >= 0 && parse_x86_kreg(c1, &sm2) == s1 && !sm2) {
                    ai->kreg_zero_mask = kbit;
                    return;
                }
            }
        }
        ai->kreg_def_mask = kbit;
        return;
    }

    /* Caller-saved GPRs (`rax, rcx, rdx, rsi, rdi, r8..r11`); only 32/64-bit zeroing scrubs all 64 bits! */
    int gw = 0;
    int gd = parse_x86_caller_gpr(dst, &gw);
    if (gd >= 0) {
        uint32_t bit = 1u << (unsigned)gd;
        if (gw >= 32 && (!strcmp(mnem, "xor") || !strcmp(mnem, "xorl") || !strcmp(mnem, "xorq") ||
            !strcmp(mnem, "sub") || !strcmp(mnem, "subl") || !strcmp(mnem, "subq"))) {
            int sw = 0;
            if (parse_x86_caller_gpr(src, &sw) == gd && sw == gw) { ai->gpr_zero_mask = bit; return; }
        } else if (gw >= 32 && (!strcmp(mnem, "mov") || !strcmp(mnem, "movl") || !strcmp(mnem, "movq"))) {
            if (src[0] == '$' && isdigit((unsigned char)src[1]) && strtoull(src + 1, NULL, 0) == 0ULL) {
                ai->gpr_zero_mask = bit;
                return;
            }
        }
        ai->gpr_def_mask = bit;
    }
}

int parse_hex_branch_addr(const char *ops, uint64_t *addr_out) {
    /* Matches `0x1c`, `1c <foo+0x1c>`, etc. (last hex token before `<` or end). */
    const char *lt = strchr(ops, '<');
    const char *end = lt ? lt : (ops + strlen(ops));
    while (end > ops && isspace((unsigned char)end[-1])) end--;
    const char *s = end;
    while (s > ops && !isspace((unsigned char)s[-1]) && s[-1] != ',') s--;
    if (end <= s) return 0;
    if (s + 2 < end && s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) s += 2;
    if (!isxdigit((unsigned char)*s)) return 0;
    char buf[32];
    size_t len = (size_t)(end - s);
    if (len >= sizeof(buf)) return 0;
    memcpy(buf, s, len);
    buf[len] = '\0';
    for (size_t i = 0; i < len; ++i)
        if (!isxdigit((unsigned char)buf[i])) return 0;
    *addr_out = strtoull(buf, NULL, 16);
    return 1;
}

void add_func_insn(Arena *arena, AsmFunc *fn, const AsmInsn *in) {
    if (fn->insn_count == fn->insn_cap) {
        uint32_t nc = fn->insn_cap ? fn->insn_cap * 2 : 32;
        AsmInsn *arr = arena_alloc(arena, sizeof(*arr) * nc);
        if (fn->insn_count) memcpy(arr, fn->insns, sizeof(*arr) * fn->insn_count);
        fn->insns = arr;
        fn->insn_cap = nc;
    }
    fn->insns[fn->insn_count++] = *in;
}

int find_insn_by_addr(const AsmFunc *fn, uint64_t addr) {
    for (uint32_t i = 0; i < fn->insn_count; ++i)
        if (fn->insns[i].addr == addr) return (int)i;
    return -1;
}

int slot_index_of(uint64_t *table, uint32_t *count, uint64_t key) {
    for (uint32_t i = 0; i < *count; ++i)
        if (table[i] == key) return (int)i;
    if (*count >= 64) return -1;
    table[*count] = key;
    return (int)((*count)++);
}

int is_arm64_var_indexed_mem(const char *mnem, const char *ops) {
    if (!mnem || !ops) return 0;
    if (strncmp(mnem, "ldr", 3) != 0 && strncmp(mnem, "str", 3) != 0 &&
        strncmp(mnem, "ldp", 3) != 0 && strncmp(mnem, "stp", 3) != 0 &&
        strncmp(mnem, "ldur", 4) != 0 && strncmp(mnem, "stur", 4) != 0 &&
        strncmp(mnem, "ld1", 3) != 0 && strncmp(mnem, "st1", 3) != 0)
        return 0;
    const char *lb = strchr(ops, '[');
    const char *rb = lb ? strchr(lb + 1, ']') : NULL;
    if (!lb || !rb) return 0;
    const char *comma = memchr(lb + 1, ',', (size_t)(rb - lb - 1));
    if (!comma) return 0;
    const char *p = comma + 1;
    while (p < rb && (*p == ' ' || *p == '\t')) p++;
    if (p >= rb || *p == '#') return 0;
    /* Register-indexed addressing `[xBase, xIdx]` or `[xBase, wIdx, uxtw #2]` */
    char c = (char)tolower((unsigned char)*p);
    return (c == 'x' || c == 'w') && (p + 1 < rb) && isdigit((unsigned char)p[1]);
}

int is_x86_var_indexed_mem(const char *ops) {
    if (!ops) return 0;
    const char *lp = strchr(ops, '(');
    while (lp) {
        const char *rp = strchr(lp + 1, ')');
        if (!rp) break;
        const char *comma = memchr(lp + 1, ',', (size_t)(rp - lp - 1));
        if (comma) {
            const char *p = comma + 1;
            while (p < rp && (*p == ' ' || *p == '\t')) p++;
            if (p < rp && *p == '%') return 1;
        }
        lp = strchr(rp + 1, '(');
    }
    return 0;
}

