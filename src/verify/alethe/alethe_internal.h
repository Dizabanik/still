#pragma once
/* Auto-split internal header for src/verify/alethe_carcara.c (verbatim declarations). */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif

#include "still/alethe_carcara.h"
#include "still/driver.h"
#include "still/mir.h"
#include "support/sha256.h"
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <spawn.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

extern char **environ;
typedef struct {
    char *real_path;
    char *rel_path;
    char sha256[65];
} CpcFileEntry;
typedef struct {
    CpcFileEntry items[256];
    size_t count;
    char root_dir[PATH_MAX];
    size_t root_dir_len;
} CpcWalkState;
/* =========================================================================
 * Certified CPC Proof Optimizations
 *   1. Dead `declare-const` / 0-ary `define-fun` pruning (equisatisfiable).
 *   2. Zero-TCB antisymmetry equality cuts (Cut + Weakening rule: each
 *      candidate `(= A B)` is independently certified from its 2 ordering
 *      conjuncts by cvc5 CPC + Ethos before being asserted into the query).
 *   3. Exact total-bijection `QF_BV -> QF_LIA/QF_NIA` accelerator (strict
 *      allowlist covering pure BV arithmetic/comparisons/extends/ite;
 *      disable via `WKY_NO_BV_TO_INT=1`; SAT always confirmed on raw QF_BV).
 * ========================================================================= */

typedef enum {
    SCMD_SET_LOGIC = 0,
    SCMD_DECL_CONST,
    SCMD_DECL_FUN,
    SCMD_DEF_FUN0,
    SCMD_ASSERT,
    SCMD_CHECK_SAT,
    SCMD_OTHER
} SmtCmdKind;
typedef struct {
    SmtCmdKind kind;
    const char *start;
    size_t len;
    char name[128];
    const char *args_start;
    size_t args_len;
    const char *sort_start;
    size_t sort_len;
    const char *body_start;
    size_t body_len;
    int keep;
} SmtCmd;
typedef struct {
    SmtCmd *items;
    uint32_t count;
    uint32_t cap;
} SmtCmdVec;
typedef struct {
    int dom; /* 1=bv_u, 2=bv_s, 3=int */
    char lhs[96];
    char rhs[96];
    const char *expr;
    size_t len;
} OrderFact;
typedef struct {
    char lhs[96];
    char rhs[96];
} EqFact;
typedef struct {
    OrderFact *orders;
    uint32_t ocnt, ocap;
    EqFact *eqs;
    uint32_t ecnt, ecap;
} FactSet;
/* ---- Exact total-bijection QF_BV -> QF_LIA/QF_NIA translator ---- */

typedef enum {
    B2IS_BOOL = 0,
    B2IS_BV,
    B2IS_ARRAY
} B2ISortKind;
typedef struct {
    B2ISortKind kind;
    uint32_t width;      /* B2IS_BV */
    uint32_t idx_sort;   /* B2IS_ARRAY: index into ctx->sorts */
    uint32_t val_sort;   /* B2IS_ARRAY: index into ctx->sorts */
    int is_const;
    unsigned __int128 cval;
    unsigned __int128 max_val;
    uint32_t sbits;      /* exact signed range fit: [-2^(sbits-1), 2^(sbits-1)-1]; 0 = unknown/width */
} B2ISort;
typedef struct {
    char name[128];
    B2ISort sort;
    const char *raw_body;
    size_t raw_body_len;
} B2ISym;
typedef struct {
    char name[128];
    B2ISort *arg_sorts;
    uint32_t nargs;
    B2ISort ret_sort;
} B2IFunc;
typedef struct {
    char *term;
    uint32_t width;
} B2IRangeAssert;
typedef struct {
    B2ISym *syms;
    uint32_t scnt, scap;
    B2IFunc *funcs;
    uint32_t fcnt, fcap;
    B2ISort *sorts;
    uint32_t sort_cnt, sort_cap;
    B2IRangeAssert *rngs;
    uint32_t rcnt, rcap;
    char prefix[64];
    int signed_widths[257];
    int sdiv_widths[257];
    int srem_widths[257];
    int signed_mode; /* 1 = centered [-2^(w-1), 2^(w-1)-1] bijection (pure signed queries) */
    int has_nonlinear;
    int has_array;
    int has_uf;
    int ok;
} B2ICtx;

/* Cross-unit internal linkage declarations. */
void b2i_add_sym(B2ICtx *ctx, const char *name, B2ISort s);
void b2i_add_sym_ex(B2ICtx *ctx, const char *name, B2ISort s,
                           const char *raw_body, size_t raw_body_len);
const B2ISym *b2i_find_sym(const B2ICtx *ctx, const char *name);
unsigned __int128 bv_max_u128(uint32_t w);
int check_lockfile_cpc_pin(const char *root_hex, const char *tree_hex,
                                  char *err_buf, size_t err_cap);
int cpc_entry_cmp(const void *a, const void *b);
int cpc_walk_file(CpcWalkState *st, const char *path, char *err_buf, size_t err_cap);
void fmt_pow2(uint32_t w, char buf[48]);
void fmt_u128(unsigned __int128 v, char buf[48]);
uint64_t monotonic_ms_now(void);
int parse_bv_const_u128(const char *s, size_t len, unsigned __int128 *val_out, uint32_t *width_out);
int parse_sexpr_head_args(const char *s, size_t len,
                                 char *head_out, size_t hcap,
                                 const char **a0, size_t *l0,
                                 const char **a1, size_t *l1,
                                 int *nargs_out);
int parse_smt_top_commands(const char *src, SmtCmdVec *out);
unsigned __int128 pow2_u128(uint32_t w);
int read_atom(Arena *arena, const char **p, char *buf, size_t cap);
int run_cmd_capture_dyn(char *const argv[], char **out_ptr, int *exit_code);
int run_cmd_capture_dyn_timeout(char *const argv[], unsigned timeout_ms,
                                       char **out_ptr, int *exit_code, int *timed_out);
int skip_sexpr(const char **p);
void skip_ws_cmt(const char **p);
char *smt_add_certified_antisym_cuts(const char *src,
                                            const char *cpc_sig_path,
                                            int require_external,
                                            uint64_t deadline_ms);
char *smt_add_certified_bv_cuts(const char *src,
                                       const char *cpc_sig_path,
                                       int require_external,
                                       uint64_t deadline_ms);
int smt_contains_tok(const char *s, const char *tok);
int smt_has_expensive_op(const char *s);
char *smt_prune_dead_defs(const char *src);
int tool_on_path(const char *name);
int wky_cpc_find_sig_path(const char *explicit_path, char *out_buf, size_t out_cap);
WkyAletheStatus wky_cvc5_cpc_prove_and_check_raw(const char *smt_source,
                                                        const char *cpc_sig_path,
                                                        int require_external,
                                                        unsigned tlimit_ms,
                                                        WkyAletheReport *report_out,
                                                        char *err_buf, size_t err_cap);
WkyAletheStatus wky_ethos_verify_cpc_tlimit(const char *smt_problem_path,
                                                    const char *proof_path,
                                                    const char *cpc_sig_path,
                                                    int require_ethos,
                                                    unsigned tlimit_ms,
                                                    WkyAletheReport *report_out,
                                                    char *err_buf, size_t err_cap);
