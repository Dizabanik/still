#pragma once
/* Auto-split internal header for src/verify/delta_expr.c (verbatim declarations). */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif

#include "still/delta_expr.h"
#include <ctype.h>
#include <errno.h>
#include <spawn.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;
typedef struct {
    Arena *arena;
    const MirModule *mod;
    const char *p;
    uint32_t nodes;
    const DxVar *vars;
    uint32_t var_count;
    int force_math_int;
    int contract_v2_ensures;
    const char *active_specs[16];
    uint32_t spec_depth;
    int in_spec_body;
    int skip_expand;
    const MirParam *active_params;
    DxNode *const *active_args;
    uint32_t active_arg_cnt;
    char err[256];
    int failed;
} DxParser;

/* Cross-unit internal linkage declarations. */
void dx_emit_seq_elem_int(FILE *f, const DxNode *n, const char *idx_smt,
                          const char *var_prefix,
                          const DxSubst *substs, uint32_t subst_count);
void dx_emit_smt(FILE *f, const DxNode *n, const char *var_prefix,
                 const DxSubst *substs, uint32_t subst_count);
void dx_emit_smt_ex(FILE *f, const DxNode *n, const char *var_prefix,
                    const DxSubst *substs, uint32_t subst_count, int in_bv_wrap);
void dx_emit_smt_as(FILE *f, const DxNode *n, DxSort target, const char *var_prefix,
                    const DxSubst *substs, uint32_t subst_count);
void dx_emit_smt_as_ex(FILE *f, const DxNode *n, DxSort target, const char *var_prefix,
                       const DxSubst *substs, uint32_t subst_count, int in_bv_wrap);
DxNode *dx_expand_spec_call(DxParser *dp, const MirFunc *callee,
                                   DxNode **args, uint32_t arg_cnt);
void dx_fail(DxParser *dp, const char *msg);
int dx_match(DxParser *dp, const char *tok);
DxNode *dx_new(DxParser *dp, DxKind k);
int dx_parse_and_check_v2(Arena *arena, const MirModule *mod, const char *expr,
                          const DxVar *vars, uint32_t var_count,
                          int force_math_int, int enforce_cap, int require_bool,
                          int contract_v2_ensures,
                          DxNode **out, uint32_t *node_count_out,
                          int *escalated_out, char *err_buf, size_t err_cap);
DxNode *dx_parse_or_pub(DxParser *dp);
DxNode *dx_subst_args_pub(Arena *arena, const DxNode *n,
                          const MirParam *params, DxNode *const *args, uint32_t arg_cnt);
void dx_skip_ws(DxParser *dp);
int dx_sort_from_mir_type(const MirType *ty, int force_math_int, DxSort *out);
int dx_typecheck(DxNode *n, int force_math_int, char *err, size_t err_cap);
DxSort effective_sort(const DxNode *n);
uint32_t dx_lit_min_bits_node(const DxNode *n);
int dx_lit_fits_sort(const DxNode *n, DxSort target);
const DxNode *find_subst(const char *name, const DxSubst *substs, uint32_t count);
const DxVar *find_var(const DxParser *dp, const char *name);
const MirType *resolve_field_type(const MirModule *mod, const MirType *base,
                                         const char *field);
void resolve_lit_sort(DxNode *n, DxSort target);
int unify_int_sorts(DxSort a, DxSort b, int force_math_int, DxSort *out,
                           char *err, size_t err_cap);
