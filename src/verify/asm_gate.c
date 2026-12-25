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

static const char *norm_sym(const char *s) {
    return (s && s[0] == '_' && s[1] != '_') ? s + 1 : s;
}

static const char *strip_proven_sym(const char *s) {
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

static int is_precond_trap_callee(const char *sym) {
    if (!sym) return 0;
    return !strcmp(sym, "__wky_precond_trap") || !strcmp(sym, "___wky_precond_trap");
}

static int is_trap_callee(const char *sym) {
    const char *n = norm_sym(sym);
    if (!n) return 0;
    return !strcmp(n, "abort") || !strcmp(n, "wky_trap") ||
           !strcmp(n, "__builtin_trap") || !strcmp(n, "__stack_chk_fail") ||
           !strcmp(n, "___stack_chk_fail") || !strcmp(n, "exit") ||
           !strcmp(n, "_exit");
}

/* Compiler-synthesized helper calls that break constant-time or require auditing. */
static int is_ct_unsafe_helper(const char *sym) {
    const char *n = norm_sym(sym);
    if (!n) return 0;
    return !strcmp(n, "memcpy") || !strcmp(n, "memmove") || !strcmp(n, "memset") ||
           !strcmp(n, "__divti3") || !strcmp(n, "__udivti3") ||
           !strcmp(n, "__divdi3") || !strcmp(n, "__udivdi3") ||
           !strcmp(n, "__modti3") || !strcmp(n, "__umodti3") ||
           !strncmp(n, "__aeabi_idiv", 12) || !strncmp(n, "__aeabi_uidiv", 13);
}

static int is_stack_probe_helper(const char *sym) {
    const char *n = norm_sym(sym);
    if (!n) return 0;
    return !strcmp(n, "__chkstk") || !strcmp(n, "___chkstk_darwin") ||
           !strcmp(n, "__probe_stack");
}

static int parse_imm_val(const char *s, uint64_t *out) {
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

static const char *extract_branch_target(Arena *arena, const char *ops, int *is_intra_offset) {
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
    while (start > ops && (isalnum((unsigned char)start[-1]) || start[-1] == '_' || start[-1] == '.'))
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

static void add_callee(Arena *arena, AsmFunc *fn, const char *callee) {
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

typedef struct {
    uint64_t addr;
    const char *name;
    int is_global;
} SymMap;

static int parse_symtab_line(Arena *arena, const char *line, SymMap *out) {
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

static const char *lookup_sym_addr(const SymMap *syms, uint32_t count, uint64_t addr) {
    const char *best = NULL;
    for (uint32_t i = 0; i < count; ++i) {
        if (syms[i].addr != addr) continue;
        if (syms[i].is_global) return syms[i].name;
        if (!best) best = syms[i].name;
    }
    return best;
}

static const char *parse_reloc_target(Arena *arena, const char *line) {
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
    return *nm ? arena_strdup(arena, norm_sym(nm)) : NULL;
}

static int parse_sym_header(const char *line, uint64_t *addr_out, char *out, size_t cap) {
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

static WkyAsmArch detect_arch(const char *text, WkyAsmArch hint) {
    if (hint != WKY_ASM_ARCH_UNKNOWN) return hint;
    if (strstr(text, "arm64") || strstr(text, "aarch64")) return WKY_ASM_ARCH_ARM64;
    if (strstr(text, "x86-64") || strstr(text, "x86_64") || strstr(text, "%rsp") || strstr(text, "%rbp"))
        return WKY_ASM_ARCH_X86_64;
    if (strstr(text, "sp, sp") || strstr(text, "\tret\n") || strstr(text, " stp\t") || strstr(text, " bl\t"))
        return WKY_ASM_ARCH_ARM64;
    return WKY_ASM_ARCH_UNKNOWN;
}

static int parse_insn_line_ex(char *line, uint64_t *addr_out,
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

static int parse_arm64_stack_slots(const char *mnem, const char *ops,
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

static int is_arm64_frame_record_pair(const char *ops) {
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
static int is_arm64_callee_saved_pair(const char *ops) {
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

static void classify_arm64_vec(const char *mnem, const char *ops,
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

static void classify_arm64_gpr(const char *mnem, const char *ops,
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

static void classify_x86_regs_and_stack(const char *mnem, const char *ops, AsmInsn *ai) {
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

static int parse_hex_branch_addr(const char *ops, uint64_t *addr_out) {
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

static void add_func_insn(Arena *arena, AsmFunc *fn, const AsmInsn *in) {
    if (fn->insn_count == fn->insn_cap) {
        uint32_t nc = fn->insn_cap ? fn->insn_cap * 2 : 32;
        AsmInsn *arr = arena_alloc(arena, sizeof(*arr) * nc);
        if (fn->insn_count) memcpy(arr, fn->insns, sizeof(*arr) * fn->insn_count);
        fn->insns = arr;
        fn->insn_cap = nc;
    }
    fn->insns[fn->insn_count++] = *in;
}

static int find_insn_by_addr(const AsmFunc *fn, uint64_t addr) {
    for (uint32_t i = 0; i < fn->insn_count; ++i)
        if (fn->insns[i].addr == addr) return (int)i;
    return -1;
}

static int slot_index_of(uint64_t *table, uint32_t *count, uint64_t key) {
    for (uint32_t i = 0; i < *count; ++i)
        if (table[i] == key) return (int)i;
    if (*count >= 64) return -1;
    table[*count] = key;
    return (int)((*count)++);
}

static int is_arm64_var_indexed_mem(const char *mnem, const char *ops) {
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

static int is_x86_var_indexed_mem(const char *ops) {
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

/* CFG-based ARM64 DIT ordering/dominance + tail-call ban + CT branch/index ban + all-exit-path stack, NEON & GPR scrubbing. */
static WkyAsmStatus verify_arm64_ct_cfg(Arena *arena, const AsmFunc *af,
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
static WkyAsmStatus verify_x86_ct_cfg(Arena *arena, const AsmFunc *af,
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

static AsmFunc *find_trap_dfs(AsmFunc *funcs, uint32_t count, AsmFunc *cur,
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

static WkyAsmStatus calc_stack_dfs(AsmFunc *funcs, uint32_t count, AsmFunc *cur,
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

static WkyAsmStatus asm_enrich_fail(const MirModule *mir, const MirFunc *mf,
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
                ((!strcmp(mnem, "sub") || !strcmp(mnem, "subq")) && strstr(ops, "%rsp")) ||
                ((!strcmp(mnem, "mov") || !strcmp(mnem, "movq")) && !strcmp(ops, "%rsp, %rbp"))) {
                ai.is_prologue = 1;
            }
            if (!strcmp(mnem, "pop") || !strcmp(mnem, "popq") || !strcmp(mnem, "leave") || !strcmp(mnem, "leaveq") ||
                ((!strcmp(mnem, "add") || !strcmp(mnem, "addq")) && strstr(ops, "%rsp"))) {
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
            } else if ((!strcmp(mnem, "sub") || !strcmp(mnem, "subq")) && strstr(ops, "%rsp")) {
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
            AsmFunc *trap_hit = find_trap_dfs(funcs, fc, af, tvis);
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

    /* Fail-closed if MIR declares @boundary/@no_abort/@secret symbols that vanished from object. */
    if (mir && checked == 0) {
        for (const MirFunc *mf = mir->funcs; mf; mf = mf->next) {
            if (!mf->is_extern &&
                (mf->assurance.is_boundary || mf->assurance.is_no_abort || mf->assurance.is_secret)) {
                snprintf(err_buf, err_cap,
                         "asm-gate: required function '%s' not found in post-O3 object (fail-closed)",
                         mf->name);
                return asm_enrich_fail(mir, mf, NULL, report_out, WKY_ASM_TOOL_ERROR,
                                       "ensure the boundary function is `pub` and not eliminated by dead-code removal",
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
