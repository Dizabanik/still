#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/delta_check.h"
#include "still/alethe_carcara.h"
#include "still/driver.h"
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char *trim_ws(char *s) {
    while (*s && isspace((unsigned char)*s)) s++;
    size_t n = strlen(s);
    while (n && isspace((unsigned char)s[n - 1])) s[--n] = '\0';
    return s;
}

static int parse_lambda_or_expr(Arena *arena, char *raw,
                                const char **params, uint32_t *pcount,
                                const char **expr_out) {
    raw = trim_ws(raw);
    *pcount = 0;
    if (raw[0] == '|') {
        char *end = strchr(raw + 1, '|');
        if (!end) return 0;
        *end = '\0';
        char *p = raw + 1;
        while (*p) {
            while (*p && (isspace((unsigned char)*p) || *p == ',')) p++;
            if (!*p) break;
            char *s = p;
            while (*p && (isalnum((unsigned char)*p) || *p == '_')) p++;
            if (p == s || *pcount >= 16) return 0;
            size_t len = (size_t)(p - s);
            char *nm = arena_alloc(arena, len + 1);
            memcpy(nm, s, len);
            nm[len] = '\0';
            params[(*pcount)++] = nm;
        }
        raw = trim_ws(end + 1);
    }
    size_t elen = strlen(raw);
    if (elen && raw[elen - 1] == ';') raw[--elen] = '\0';
    raw = trim_ws(raw);
    if (!*raw) return 0;
    *expr_out = arena_strdup(arena, raw);
    return 1;
}

static int parse_embed_list(Arena *arena, char *raw, WkyDeltaSpec *out,
                            char *err_buf, size_t err_cap) {
    raw = trim_ws(raw);
    size_t elen = strlen(raw);
    if (elen && raw[elen - 1] == ';') raw[--elen] = '\0';
    char *cur = raw;
    while (*cur) {
        char *comma = strchr(cur, ',');
        if (comma) *comma = '\0';
        char *item = trim_ws(cur);
        if (!*item) {
            snprintf(err_buf, err_cap, "empty entry in embed clause");
            return 0;
        }
        char *eq = strchr(item, '=');
        if (!eq || eq[1] == '=') {
            snprintf(err_buf, err_cap, "expected 'new_param = expr' in embed clause");
            return 0;
        }
        *eq = '\0';
        char *nm = trim_ws(item);
        char *ex = trim_ws(eq + 1);
        if (!*nm || !*ex) {
            snprintf(err_buf, err_cap, "malformed 'new_param = expr' in embed clause");
            return 0;
        }
        for (size_t k = 0; nm[k]; ++k) {
            if (!isalnum((unsigned char)nm[k]) && nm[k] != '_') {
                snprintf(err_buf, err_cap, "invalid parameter name '%s' in embed clause", nm);
                return 0;
            }
        }
        for (uint32_t k = 0; k < out->embed_count; ++k) {
            if (!strcmp(out->embed_names[k], nm)) {
                snprintf(err_buf, err_cap, "duplicate embed mapping for '%s'", nm);
                return 0;
            }
        }
        if (out->embed_count >= 16) {
            snprintf(err_buf, err_cap, "too many embed mappings (max 16)");
            return 0;
        }
        out->embed_names[out->embed_count] = arena_strdup(arena, nm);
        out->embed_exprs[out->embed_count] = arena_strdup(arena, ex);
        out->embed_count++;
        if (!comma) break;
        cur = comma + 1;
    }
    return out->embed_count > 0;
}

int wky_delta_parse_file(Arena *arena, const char *path, WkyDeltaSpec *out,
                         char *err_buf, size_t err_cap) {
    memset(out, 0, sizeof(*out));
    char *text = read_file(path);
    char *cursor = text;
    int ok = 1;
    while (*cursor && ok) {
        char *line = cursor;
        char *nl = strchr(cursor, '\n');
        if (nl) { *nl = '\0'; cursor = nl + 1; }
        else cursor += strlen(cursor);
        char *comment = strstr(line, "//");
        if (comment) *comment = '\0';
        line = trim_ws(line);
        if (!*line) continue;
        char *colon = strchr(line, ':');
        if (!colon) {
            snprintf(err_buf, err_cap, "expected 'key: value;' in delta file");
            ok = 0; break;
        }
        *colon = '\0';
        char *key = trim_ws(line);
        char *val = trim_ws(colon + 1);
        if (!strcmp(key, "function")) {
            size_t n = strlen(val);
            if (n && val[n - 1] == ';') val[--n] = '\0';
            out->func_name = arena_strdup(arena, trim_ws(val));
        } else if (!strcmp(key, "logic")) {
            size_t n = strlen(val);
            if (n && val[n - 1] == ';') val[--n] = '\0';
            char *lv = trim_ws(val);
            if (!strcmp(lv, "int")) out->use_math_int = 1;
            else if (!strcmp(lv, "bv")) out->use_math_int = 0;
            else {
                snprintf(err_buf, err_cap, "unknown logic '%s' (expected 'bv' or 'int')", lv);
                ok = 0;
            }
        } else if (!strcmp(key, "drop_inputs")) {
            if (!parse_lambda_or_expr(arena, val, out->drop_params, &out->drop_param_count, &out->drop_expr)) {
                snprintf(err_buf, err_cap, "malformed drop_inputs clause");
                ok = 0;
            }
        } else if (!strcmp(key, "drop_instances")) {
            if (out->drop_instances_expr ||
                !parse_lambda_or_expr(arena, val, out->instance_params,
                                      &out->instance_param_count, &out->drop_instances_expr)) {
                snprintf(err_buf, err_cap, "malformed or duplicate drop_instances clause");
                ok = 0;
            }
        } else if (!strcmp(key, "relax_outputs")) {
            if (!parse_lambda_or_expr(arena, val, out->relax_params, &out->relax_param_count, &out->relax_expr)) {
                snprintf(err_buf, err_cap, "malformed relax_outputs clause");
                ok = 0;
            }
        } else if (!strcmp(key, "embed")) {
            if (!parse_embed_list(arena, val, out, err_buf, err_cap)) ok = 0;
        } else if (!strcmp(key, "project")) {
            const char *dummy_params[16];
            uint32_t dummy_cnt = 0;
            if (!parse_lambda_or_expr(arena, val, dummy_params, &dummy_cnt, &out->project_expr)) {
                snprintf(err_buf, err_cap, "malformed project clause");
                ok = 0;
            }
        } else {
            snprintf(err_buf, err_cap, "unknown delta key '%s'", key);
            ok = 0;
        }
    }
    free(text);
    return ok;
}

static int from_deps_equal(const MirFunc *a, const MirFunc *b) {
    if (a->has_explicit_from != b->has_explicit_from ||
        a->from_dep_count != b->from_dep_count) return 0;
    for (uint32_t i = 0; i < a->from_dep_count; ++i) {
        if (a->from_deps[i].param_index != b->from_deps[i].param_index) return 0;
    }
    return 1;
}

static int holds_deps_equal(const MirFunc *a, const MirFunc *b) {
    if (a->holds_dep_count != b->holds_dep_count) return 0;
    for (uint32_t i = 0; i < a->holds_dep_count; ++i) {
        if (a->holds_deps[i].dst_param != b->holds_deps[i].dst_param ||
            a->holds_deps[i].src_param != b->holds_deps[i].src_param) return 0;
    }
    return 1;
}

static int delta_func_may_fault(const MirFunc *fn) {
    if (!fn) return 0;
    if (fn->ret_type && (fn->ret_type->kind == MIR_TY_RESULT || fn->ret_type->kind == MIR_TY_FAULT))
        return 1;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi)
        if (fn->blocks[bi].term.kind == MIR_TERM_FAULT_RET) return 1;
    return 0;
}

static void check_assurance_diff(const MirModule *old_m, const MirFunc *old_f,
                                 const MirModule *new_m, const MirFunc *new_f,
                                 char *issues, size_t cap, int *weakened) {
    const MirAssurance *oa = &old_f->assurance, *na = &new_f->assurance;
    size_t pos = strlen(issues);
    #define ADD_ISSUE(fmt, ...) do { \
        *weakened = 1; \
        if (pos + 1 < cap) pos += (size_t)snprintf(issues + pos, cap - pos, fmt, ##__VA_ARGS__); \
    } while (0)
    if (oa->is_boundary && !na->is_boundary) ADD_ISSUE("dropped @boundary; ");
    if (oa->is_deterministic && !na->is_deterministic) ADD_ISSUE("dropped @deterministic; ");
    if (!oa->is_nondeterministic && na->is_nondeterministic) ADD_ISSUE("added @nondeterministic; ");
    if (oa->is_total && !na->is_total) ADD_ISSUE("dropped @total; ");
    if (oa->is_no_abort && !na->is_no_abort) ADD_ISSUE("dropped @no_abort; ");
    if (oa->is_noalloc && !na->is_noalloc) ADD_ISSUE("dropped @noalloc; ");
    if (oa->is_fallible_alloc && !na->is_fallible_alloc) ADD_ISSUE("dropped @fallible_alloc; ");
    if (oa->is_strong_fault_rollback && !na->is_strong_fault_rollback) ADD_ISSUE("dropped @strong_fault_rollback; ");
    if (oa->is_pure && !na->is_pure) ADD_ISSUE("dropped @effects(pure); ");
    if ((na->effect_mask & ~oa->effect_mask) != 0) {
        char os[160], ns[160];
        mir_effect_mask_format(oa->effect_mask, os, sizeof(os));
        mir_effect_mask_format(na->effect_mask, ns, sizeof(ns));
        ADD_ISSUE("widened @effects (%s -> %s); ", os, ns);
    }
    uint32_t oeff = mir_func_effect_mask(old_m, old_f);
    uint32_t neff = mir_func_effect_mask(new_m, new_f);
    if ((neff & ~oeff) != 0) {
        char os[160], ns[160];
        mir_effect_mask_format(oeff, os, sizeof(os));
        mir_effect_mask_format(neff, ns, sizeof(ns));
        ADD_ISSUE("widened transitive @effects (%s -> %s); ", os, ns);
    }
    if (!oa->is_draft && na->is_draft) ADD_ISSUE("added @draft; ");
    if (!oa->is_abort_on_oom && na->is_abort_on_oom) ADD_ISSUE("added @abort_on_oom; ");
    if (oa->is_secret && !na->is_secret) ADD_ISSUE("dropped @secret; ");
    if (oa->is_certified_binary && !na->is_certified_binary) ADD_ISSUE("dropped @certified_binary; ");
    if (!oa->is_asm_verified && na->is_asm_verified) ADD_ISSUE("added unapproved @asm_verified; ");
    else if (oa->is_asm_verified && na->is_asm_verified &&
             (!oa->asm_verified_hex || !na->asm_verified_hex ||
              strcmp(oa->asm_verified_hex, na->asm_verified_hex) != 0))
        ADD_ISSUE("modified @asm_verified machine bytes; ");
    if (oa->max_stack_bytes > 0 && (na->max_stack_bytes == 0 || na->max_stack_bytes > oa->max_stack_bytes))
        ADD_ISSUE("loosened @max_stack (%llu -> %llu); ",
                  oa->max_stack_bytes, na->max_stack_bytes);
    if (oa->max_depth > 0 && (na->max_depth == 0 || na->max_depth > oa->max_depth))
        ADD_ISSUE("loosened @max_depth (%llu -> %llu); ", oa->max_depth, na->max_depth);
    if (oa->logical_size_fn && (!na->logical_size_fn || strcmp(oa->logical_size_fn, na->logical_size_fn) != 0)) {
        ADD_ISSUE("changed @logical_size definition; ");
    } else if (oa->logical_size_fn && na->logical_size_fn) {
        const MirFunc *olf = mir_find_func(old_m, oa->logical_size_fn);
        const MirFunc *nlf = mir_find_func(new_m, na->logical_size_fn);
        if (!olf || !nlf) {
            ADD_ISSUE("missing @logical_size helper '%s'; ", oa->logical_size_fn);
        } else {
            char olh[65], nlh[65];
            mir_hash_func(old_m, olf, olh);
            mir_hash_func(new_m, nlf, nlh);
            if (strcmp(olh, nlh) != 0)
                ADD_ISSUE("modified @logical_size body '%s'; ", oa->logical_size_fn);
        }
    }
    /* Refined struct @inv(...) tightening/change detection (anti-newtype-laundering). */
    for (const MirStruct *ns = new_m->structs; ns; ns = ns->next) {
        if (!ns->inv_expr) continue;
        const MirStruct *os = mir_find_struct(old_m, ns->name);
        if (!os) ADD_ISSUE("added refined struct '%s' @inv(%s); ", ns->name, ns->inv_expr);
        else if (!os->inv_expr || strcmp(os->inv_expr, ns->inv_expr) != 0)
            ADD_ISSUE("changed struct '%s' @inv(%s); ", ns->name, ns->inv_expr);
    }
    if (oa->has_space_bounds && !na->has_space_bounds)
        ADD_ISSUE("dropped @space(%llu,%llu,%llu); ",
                  (unsigned long long)oa->space_c1, (unsigned long long)oa->space_c2, (unsigned long long)oa->space_c0);
    else if (oa->has_space_bounds && na->has_space_bounds &&
             (na->space_c1 > oa->space_c1 || na->space_c2 > oa->space_c2 || na->space_c0 > oa->space_c0))
        ADD_ISSUE("loosened @space (%llu,%llu,%llu -> %llu,%llu,%llu); ",
                  (unsigned long long)oa->space_c1, (unsigned long long)oa->space_c2, (unsigned long long)oa->space_c0,
                  (unsigned long long)na->space_c1, (unsigned long long)na->space_c2, (unsigned long long)na->space_c0);
    uint32_t ot = mir_func_taint_mask(old_m, old_f), nt = mir_func_taint_mask(new_m, new_f);
    if ((nt & ~ot) & WKY_TAINT_UNSAFE) ADD_ISSUE("introduced transitive unsafe; ");
    if ((nt & ~ot) & WKY_TAINT_UNVERIFIED_FFI) ADD_ISSUE("introduced transitive unverified FFI; ");
    if ((nt & ~ot) & WKY_TAINT_DRAFT) ADD_ISSUE("introduced transitive @draft; ");
    if ((nt & ~ot) & WKY_TAINT_ABORT_ON_OOM) ADD_ISSUE("introduced transitive @abort_on_oom; ");
    if (!from_deps_equal(old_f, new_f)) ADD_ISSUE("changed from(...) origin contract; ");
    if (!holds_deps_equal(old_f, new_f)) ADD_ISSUE("changed holds(...) origin contract; ");
    if (!delta_func_may_fault(old_f) && delta_func_may_fault(new_f))
        ADD_ISSUE("introduced new error/fault return path; ");
    if (old_f->param_count == new_f->param_count) {
        for (uint32_t i = 0; i < old_f->param_count; ++i) {
            if (old_f->params[i].mode != new_f->params[i].mode)
                ADD_ISSUE("changed param '%s' access/aliasing mode (%d -> %d); ",
                          old_f->params[i].name ? old_f->params[i].name : "?",
                          (int)old_f->params[i].mode, (int)new_f->params[i].mode);
        }
    }
    /* Phase 4: Concurrency assurance weakening detection */
    if (oa->has_lock_level && (!na->has_lock_level || na->lock_level > oa->lock_level))
        ADD_ISSUE("raised/dropped @lock_level (%u -> %u); ",
                  oa->lock_level, na->has_lock_level ? na->lock_level : 0u);
    if (oa->linearizable_state &&
        (!na->linearizable_state || strcmp(oa->linearizable_state, na->linearizable_state) != 0))
        ADD_ISSUE("dropped/changed @linearizable(%s); ", oa->linearizable_state);
    if (oa->progress_class == WKY_PROG_WAIT_FREE && na->progress_class != WKY_PROG_WAIT_FREE)
        ADD_ISSUE("downgraded @progress(wait_free); ");
    else if (oa->progress_class == WKY_PROG_LOCK_FREE &&
             na->progress_class != WKY_PROG_WAIT_FREE && na->progress_class != WKY_PROG_LOCK_FREE)
        ADD_ISSUE("downgraded @progress(lock_free); ");
    else if (oa->progress_class == WKY_PROG_SHARDED) {
        if (na->progress_class == WKY_PROG_NONE)
            ADD_ISSUE("dropped @progress(sharded(%llu)); ", (unsigned long long)oa->progress_shards);
        else if (na->progress_class == WKY_PROG_SHARDED && na->progress_shards < oa->progress_shards)
            ADD_ISSUE("reduced @progress(sharded) (%llu -> %llu); ",
                      (unsigned long long)oa->progress_shards, (unsigned long long)na->progress_shards);
    }
    if (oa->shard_struct_name &&
        (!na->shard_struct_name || strcmp(oa->shard_struct_name, na->shard_struct_name) != 0))
        ADD_ISSUE("changed/dropped @shard_struct(%s); ", oa->shard_struct_name);
    for (const MirStruct *os = old_m->structs; os; os = os->next) {
        if (os->align_bytes == 0) continue;
        const MirStruct *ns = mir_find_struct(new_m, os->name);
        if (!ns || ns->align_bytes < os->align_bytes)
            ADD_ISSUE("loosened struct '%s' @align (%u -> %u); ",
                      os->name, os->align_bytes, ns ? ns->align_bytes : 0u);
    }
    #undef ADD_ISSUE
}

static void emit_var_decls(FILE *f, const DxVar *vars, uint32_t count, const char *pfx) {
    for (uint32_t i = 0; i < count; ++i) {
        fprintf(f, "(declare-const %s%s ", pfx, vars[i].name);
        dx_emit_sort(f, vars[i].sort);
        fputs(")\n", f);
    }
}

static int dx_uses_bv_int_conv(const DxNode *n) {
    if (!n) return 0;
    if (n->kind == DX_CAST && n->lhs &&
        ((n->sort.kind == DX_SORT_INT && n->lhs->sort.kind == DX_SORT_BV) ||
         (n->sort.kind == DX_SORT_BV && n->lhs->sort.kind == DX_SORT_INT)))
        return 1;
    return dx_uses_bv_int_conv(n->cond) || dx_uses_bv_int_conv(n->lhs) || dx_uses_bv_int_conv(n->rhs);
}

static int dx_has_div_by_var(const DxNode *n) {
    if (!n) return 0;
    if (n->kind == DX_BINOP && (n->op == DOP_DIV || n->op == DOP_MOD)) {
        if (!n->rhs || n->rhs->kind != DX_INT || n->rhs->uval == 0) return 1;
    }
    return dx_has_div_by_var(n->cond) || dx_has_div_by_var(n->lhs) || dx_has_div_by_var(n->rhs);
}

static int dx_is_nonlinear_int(const DxNode *n) {
    if (!n) return 0;
    if (n->kind == DX_BINOP && (n->op == DOP_MUL || n->op == DOP_DIV || n->op == DOP_MOD)) {
        int l_lit = (n->lhs && n->lhs->kind == DX_INT);
        int r_lit = (n->rhs && n->rhs->kind == DX_INT);
        if (n->op == DOP_MUL && !l_lit && !r_lit) return 1;
        if ((n->op == DOP_DIV || n->op == DOP_MOD) && !r_lit) return 1;
    }
    return dx_is_nonlinear_int(n->cond) || dx_is_nonlinear_int(n->lhs) || dx_is_nonlinear_int(n->rhs);
}

static WkyDeltaStatus check_embed_injective(Arena *arena,
                                            int strict_cert,
                                            int use_math_int,
                                            const DxVar *old_vars, uint32_t old_pc,
                                            const DxNode *p_old,
                                            const DxSubst *embed_substs, uint32_t new_pc,
                                            const DxVar *new_vars,
                                            const DxVar *fvars, uint32_t fcount,
                                            const char *anchor_label, const char *fn_name,
                                            char *err_buf, size_t err_cap) {
    char *smt = NULL;
    size_t smt_sz = 0;
    FILE *f = open_memstream(&smt, &smt_sz);
    if (!f) {
        snprintf(err_buf, err_cap, "open_memstream failed");
        return WKY_DELTA_SOLVER_ERROR;
    }
    int nonlinear = 0, mixed = dx_uses_bv_int_conv(p_old);
    for (uint32_t j = 0; j < new_pc; ++j) {
        if (dx_is_nonlinear_int(embed_substs[j].expr)) nonlinear = 1;
        if (dx_uses_bv_int_conv(embed_substs[j].expr)) mixed = 1;
    }
    fprintf(f, "(set-logic %s)\n",
            mixed ? "ALL" : (use_math_int ? (nonlinear ? "QF_NIA" : "QF_LIA") : "QF_BV"));
    emit_var_decls(f, old_vars, old_pc, "a_");
    emit_var_decls(f, old_vars, old_pc, "b_");
    emit_var_decls(f, fvars, fcount, "a_");
    emit_var_decls(f, fvars, fcount, "b_");

    fputs("(assert ", f); dx_emit_smt(f, p_old, "a_", NULL, 0); fputs(")\n", f);
    fputs("(assert ", f); dx_emit_smt(f, p_old, "b_", NULL, 0); fputs(")\n", f);
    for (uint32_t j = 0; j < new_pc; ++j) {
        fputs("(assert (= ", f);
        dx_emit_smt_as(f, embed_substs[j].expr, new_vars[j].sort, "a_", NULL, 0);
        fputc(' ', f);
        dx_emit_smt_as(f, embed_substs[j].expr, new_vars[j].sort, "b_", NULL, 0);
        fputs("))\n", f);
    }
    if (old_pc == 0) {
        fputs("(assert (not true))\n(check-sat)\n", f);
    } else if (old_pc == 1) {
        fprintf(f, "(assert (not (= a_%s b_%s)))\n(check-sat)\n",
                old_vars[0].name, old_vars[0].name);
    } else {
        fputs("(assert (not (and", f);
        for (uint32_t i = 0; i < old_pc; ++i) {
            fprintf(f, " (= a_%s b_%s)", old_vars[i].name, old_vars[i].name);
        }
        fputs(")))\n(check-sat)\n", f);
    }
    fclose(f);

    if (strict_cert) {
        WkyAletheReport arep;
        char aerr[512] = "";
        WkyAletheStatus ast = wky_cvc5_cpc_prove_and_check(arena, smt, NULL, 1, &arep, aerr, sizeof(aerr));
        if (ast == WKY_ALETHE_OK) { free(smt); return WKY_DELTA_OK; }
        if (ast != WKY_ALETHE_SAT) {
            free(smt);
            snprintf(err_buf, err_cap, "[%s] %s: --strict-cert CPC->Ethos embed injectivity failed: %s",
                     anchor_label, fn_name, aerr);
            return WKY_DELTA_SOLVER_ERROR;
        }
    }
    char ce[512] = "";
    char *smt_m = arena_alloc(arena, smt_sz + 16);
    memcpy(smt_m, smt, smt_sz);
    memcpy(smt_m + smt_sz, "(get-model)\n", 13);
    free(smt);
    WkyZ3Status zs = wky_z3_check_smt(smt_m, ce, sizeof(ce), err_buf, err_cap);
    if (zs == WKY_Z3_UNSAT) return strict_cert ? WKY_DELTA_SOLVER_ERROR : WKY_DELTA_OK;
    if (zs == WKY_Z3_SAT) {
        snprintf(err_buf, err_cap,
                 "[%s] %s: embed refinement is NOT injective on P_old (counterexample: %s)",
                 anchor_label, fn_name, ce);
        return WKY_DELTA_REJECTED;
    }
    return WKY_DELTA_SOLVER_ERROR;
}

static WkyDeltaStatus check_equiv(Arena *arena,
                                  int strict_cert,
                                  int use_math_int,
                                  const DxVar *old_vars, uint32_t old_pc,
                                  int include_ret, DxSort ret_new_sort,
                                  const DxVar *fvars, uint32_t fcount,
                                  const DxNode *p_old, const DxNode *p_new,
                                  const DxNode *q_new, const DxNode *q_old,
                                  const DxSubst *embed_substs, uint32_t embed_cnt,
                                  const DxSubst *proj_subst,
                                  int is_relax,
                                  const DxNode *delta_node,
                                  char *ce, size_t ce_cap,
                                  char *err_buf, size_t err_cap) {
    char *smt = NULL;
    size_t smt_sz = 0;
    FILE *f = open_memstream(&smt, &smt_sz);
    if (!f) {
        snprintf(err_buf, err_cap, "open_memstream failed");
        return WKY_DELTA_SOLVER_ERROR;
    }
    int nonlinear = dx_is_nonlinear_int(p_old) || dx_is_nonlinear_int(p_new) ||
                    dx_is_nonlinear_int(q_old) || dx_is_nonlinear_int(q_new) ||
                    dx_is_nonlinear_int(delta_node);
    int mixed = dx_uses_bv_int_conv(p_old) || dx_uses_bv_int_conv(p_new) ||
                dx_uses_bv_int_conv(q_old) || dx_uses_bv_int_conv(q_new) ||
                dx_uses_bv_int_conv(delta_node);
    fprintf(f, "(set-logic %s)\n",
            mixed ? "ALL" : (use_math_int ? (nonlinear ? "QF_NIA" : "QF_LIA") : "QF_BV"));
    emit_var_decls(f, old_vars, old_pc, "v_");
    if (include_ret) {
        fputs("(declare-const v_ret ", f);
        dx_emit_sort(f, ret_new_sort);
        fputs(")\n", f);
    }
    emit_var_decls(f, fvars, fcount, "v_");

    fputs("(define-fun actual_delta () Bool ", f);
    if (!is_relax) {
        fputs("(and ", f);
        dx_emit_smt(f, p_old, "v_", NULL, 0);
        fputs(" (not ", f);
        dx_emit_smt(f, p_new, "v_", embed_substs, embed_cnt);
        fputs("))", f);
    } else {
        fputs("(and ", f);
        dx_emit_smt(f, p_old, "v_", NULL, 0);
        fputc(' ', f);
        dx_emit_smt(f, p_new, "v_", embed_substs, embed_cnt);
        fputc(' ', f);
        dx_emit_smt(f, q_new, "v_", embed_substs, embed_cnt);
        fputs(" (not ", f);
        dx_emit_smt(f, q_old, "v_", proj_subst, proj_subst ? 1u : 0u);
        fputs("))", f);
    }
    fputs(")\n(define-fun claimed_delta () Bool ", f);
    dx_emit_smt(f, delta_node, "v_", NULL, 0);
    fputs(")\n(assert (not (= claimed_delta actual_delta)))\n(check-sat)\n", f);
    fclose(f);

    if (strict_cert) {
        WkyAletheReport arep;
        char aerr[512] = "";
        WkyAletheStatus ast = wky_cvc5_cpc_prove_and_check(arena, smt, NULL, 1, &arep, aerr, sizeof(aerr));
        if (ast == WKY_ALETHE_OK) { free(smt); return WKY_DELTA_OK; }
        if (ast != WKY_ALETHE_SAT) {
            free(smt);
            snprintf(err_buf, err_cap, "--strict-cert CPC->Ethos delta equivalence check failed: %s", aerr);
            return WKY_DELTA_SOLVER_ERROR;
        }
    }
    char *smt_m = arena_alloc(arena, smt_sz + 16);
    memcpy(smt_m, smt, smt_sz);
    memcpy(smt_m + smt_sz, "(get-model)\n", 13);
    free(smt);
    WkyZ3Status zs = wky_z3_check_smt(smt_m, ce, ce_cap, err_buf, err_cap);
    if (zs == WKY_Z3_UNSAT) return strict_cert ? WKY_DELTA_SOLVER_ERROR : WKY_DELTA_OK;
    if (zs == WKY_Z3_SAT) return WKY_DELTA_REJECTED;
    return WKY_DELTA_SOLVER_ERROR;
}

static void print_delta_card(FILE *out, const char *anchor_label, const MirFunc *fn,
                             int strict_cert,
                             const WkyDeltaSpec *delta_opt,
                             const char *drop_text, const char *relax_text,
                             const char *assurance_issues, int weakened) {
    if (!out) return;
    fprintf(out, "╔══════════════════════════════════════════════════════════════════════╗\n");
    if (strict_cert)
        fprintf(out, "║ WHISKY BOUNDARY DELTA CARD  (Proved Exact by cvc5 CPC + Ethos)       ║\n");
    else
        fprintf(out, "║ WHISKY BOUNDARY DELTA CARD  (Proved Exact by Z3 SMT)                 ║\n");
    fprintf(out, "╠══════════════════════════════════════════════════════════════════════╣\n");
    fprintf(out, "║ Function:   %-56s ║\n", fn->name);
    fprintf(out, "║ Anchor:     %-56s ║\n", anchor_label);
    fprintf(out, "║                                                                      ║\n");
    if (delta_opt && delta_opt->embed_count > 0) {
        fprintf(out, "║ [i] API REFINEMENT (embed, proved injective on P_old):               ║\n");
        for (uint32_t i = 0; i < delta_opt->embed_count; ++i) {
            char line[128];
            snprintf(line, sizeof(line), "%s = %s", delta_opt->embed_names[i], delta_opt->embed_exprs[i]);
            fprintf(out, "║     %-64s ║\n", line);
        }
    }
    if (delta_opt && delta_opt->project_expr) {
        fprintf(out, "║ [i] OUTPUT PROJECTION (project):                                     ║\n");
        fprintf(out, "║     %-64s ║\n", delta_opt->project_expr);
    }
    if (drop_text && strcmp(drop_text, "false") != 0)
        fprintf(out, "║ [!] BREAKING SPEC DELTA (drop_inputs):                               ║\n"
                     "║     %-64s ║\n", drop_text);
    else
        fprintf(out, "║ [OK] drop_inputs:    false                                           ║\n");
    if (relax_text && strcmp(relax_text, "false") != 0)
        fprintf(out, "║ [!] BREAKING SPEC DELTA (relax_outputs):                             ║\n"
                     "║     %-64s ║\n", relax_text);
    else
        fprintf(out, "║ [OK] relax_outputs:  false                                           ║\n");
    if (weakened)
        fprintf(out, "║ [!] ASSURANCE WEAKENED:                                              ║\n"
                     "║     %-64s ║\n", assurance_issues);
    else
        fprintf(out, "║ [OK] assurance:      unchanged (space c1=%llu,c2=%llu,c0=%llu)          ║\n",
                (unsigned long long)fn->assurance.space_c1,
                (unsigned long long)fn->assurance.space_c2,
                (unsigned long long)fn->assurance.space_c0);
    fprintf(out, "╚══════════════════════════════════════════════════════════════════════╝\n");
}

static int build_param_vars(const MirFunc *fn, int use_math_int,
                            DxVar out_vars[16], uint32_t *out_pc,
                            char *err_buf, size_t err_cap) {
    uint32_t pc = fn->param_count < 16 ? fn->param_count : 16;
    for (uint32_t i = 0; i < pc; ++i) {
        DxSort s;
        if (!dx_sort_from_mir_type(fn->params[i].type, use_math_int, &s)) {
            snprintf(err_buf, err_cap, "%s: unsupported parameter type for '%s' in delta check",
                     fn->name, fn->params[i].name);
            return 0;
        }
        out_vars[i] = (DxVar){
            .name = fn->params[i].name,
            .sort = s,
            .mir_type = fn->params[i].type
        };
    }
    *out_pc = pc;
    return 1;
}

static const MirGenericFunction *find_generic(const MirModule *mod, const char *name) {
    for (const MirGenericFunction *g = mod->generic_functions; g; g = g->next)
        if (!strcmp(g->name, name)) return g;
    return NULL;
}

static int same_value_domain(const ValueConstraint *a, const ValueConstraint *b) {
    while (a && b) {
        if (strcmp(a->operator, b->operator) || strcmp(a->left->key, b->left->key) ||
            !!a->right != !!b->right || (a->right && strcmp(a->right->key, b->right->key))) return 0;
        a = a->next;
        b = b->next;
    }
    return !a && !b;
}

/* Return the numbered SMT term for this value. Publish a second term
 * for its definedness so wraparound cannot widen a generic domain. */
static unsigned emit_value_term(FILE *smt, const ValueExpr *expr, unsigned *sequence) {
    unsigned left = 0, right = 0;
    const char *op = NULL;
    switch (expr->kind) {
    case VALUE_LITERAL: case VALUE_PARAMETER: break;
    case VALUE_ADD: op = "bvadd"; break;
    case VALUE_SUB: op = "bvsub"; break;
    case VALUE_MUL: op = "bvmul"; break;
    case VALUE_DIV: op = "bvudiv"; break;
    case VALUE_REM: op = "bvurem"; break;
    default: return 0;
    }
    if (op) {
        left = emit_value_term(smt, expr->left, sequence);
        right = emit_value_term(smt, expr->right, sequence);
        if (!left || !right) return 0;
    }
    unsigned term = ++*sequence;
    fprintf(smt, "(define-fun cv%u () (_ BitVec 64) ", term);
    if (op) fprintf(smt, "(%s cv%u cv%u)", op, left, right);
    else if (expr->kind == VALUE_PARAMETER) fprintf(smt, "v_%s", expr->key);
    else fprintf(smt, "(_ bv%llu 64)", (unsigned long long)expr->value);
    fprintf(smt, ")\n(define-fun cd%u () Bool ", term);
    if (!op) {
        fputs("true)\n", smt);
        return term;
    }
    fprintf(smt, "(and cd%u cd%u ", left, right);
    switch (expr->kind) {
    case VALUE_ADD: fprintf(smt, "(bvuge cv%u cv%u)", term, left); break;
    case VALUE_SUB: fprintf(smt, "(bvuge cv%u cv%u)", left, right); break;
    case VALUE_MUL:
        fprintf(smt, "(= ((_ extract 127 64) (bvmul ((_ zero_extend 64) cv%u) ((_ zero_extend 64) cv%u))) (_ bv0 64))",
                left, right);
        break;
    default: fprintf(smt, "(not (= cv%u (_ bv0 64)))", right); break;
    }
    fputs("))\n", smt);
    return term;
}

static unsigned emit_value_domain(FILE *smt, const ValueConstraint *constraints, unsigned *sequence) {
    if (!constraints) {
        unsigned id = ++*sequence;
        fprintf(smt, "(define-fun domain%u () Bool true)\n", id);
        return id;
    }
    unsigned previous = emit_value_domain(smt, constraints->next, sequence);
    unsigned left = emit_value_term(smt, constraints->left, sequence);
    unsigned right = constraints->right ? emit_value_term(smt, constraints->right, sequence) : 0;
    if (!previous || !left || (constraints->right && !right)) return 0;
    unsigned id = ++*sequence;
    fprintf(smt, "(define-fun domain%u () Bool (and domain%u cd%u ", id, previous, left);
    const char *op = constraints->operator;
    if (!right) {
        fprintf(smt, "(not (= cv%u (_ bv0 64))) (= (bvand cv%u (bvsub cv%u (_ bv1 64))) (_ bv0 64))",
                left, left, left);
    } else {
        const char *relation = !strcmp(op, "==") ? "=" : !strcmp(op, "!=") ? "distinct" :
            !strcmp(op, "<") ? "bvult" : !strcmp(op, "<=") ? "bvule" : !strcmp(op, ">") ? "bvugt" : "bvuge";
        fprintf(smt, "cd%u (%s cv%u cv%u)", right, relation, left, right);
    }
    fputs("))\n", smt);
    return id;
}

int wky_generic_domain_satisfiable(const ValueConstraint *domain,
                                   char *const *parameters, unsigned count, unsigned value_mask,
                                   char *err, size_t err_cap) {
    char *text = NULL;
    size_t size = 0;
    FILE *smt = open_memstream(&text, &size);
    if (!smt) return -2;
    fputs("(set-logic QF_BV)\n", smt);
    for (unsigned i = 0; i < count; ++i)
        if (value_mask & (1u << i))
            fprintf(smt, "(declare-const v_%s (_ BitVec 64))\n", parameters[i]);
    unsigned sequence = 0;
    unsigned expression = emit_value_domain(smt, domain, &sequence);
    if (expression) fprintf(smt, "(assert domain%u)\n(check-sat)\n", expression);
    fclose(smt);
    WkyZ3Status result = expression ? wky_z3_check_smt(text, NULL, 0, err, err_cap) : WKY_Z3_ERROR;
    free(text);
    return !expression ? -1 : result == WKY_Z3_UNSAT ? 0 : result == WKY_Z3_SAT ? 1 : -2;
}

static WkyDeltaStatus check_generic_domain(Arena *arena, const MirModule *mod,
                                          const MirGenericFunction *old, const MirGenericFunction *new,
                                          const WkyDeltaSpec *delta, const MirFunc *concrete,
                                          char *err, size_t err_cap) {
    DxVar vars[8] = {0};
    uint32_t count = 0;
    for (unsigned i = 0; i < old->parameter_count; ++i) {
        if (!(old->value_parameters & (1u << i))) continue;
        vars[count++] = (DxVar){.name = old->parameters[i], .sort = {.kind = DX_SORT_BV, .width = 64}};
    }
    if (!concrete && (!delta || !delta->drop_instances_expr) &&
        same_value_domain(old->value_constraints, new->value_constraints)) return WKY_DELTA_OK;

    const char *claim = delta && delta->drop_instances_expr ? delta->drop_instances_expr : "false";
    if (delta && delta->instance_param_count) {
        if (delta->instance_param_count != count) {
            snprintf(err, err_cap, "drop_instances must bind the compile-time value parameters of '%s'", old->name);
            return WKY_DELTA_REJECTED;
        }
        for (uint32_t i = 0; i < count; ++i)
            if (strcmp(vars[i].name, delta->instance_params[i])) {
                snprintf(err, err_cap, "drop_instances parameter %u must be named '%s'", i + 1, vars[i].name);
                return WKY_DELTA_REJECTED;
            }
    }
    DxNode *claimed = NULL;
    int escalation = 0;
    if (!concrete && !dx_parse_and_check(arena, mod, claim, vars, count, 0, 0, 1,
                                       &claimed, NULL, &escalation, err, err_cap))
        return WKY_DELTA_REJECTED;

    char *text = NULL;
    size_t size = 0;
    FILE *smt = open_memstream(&text, &size);
    if (!smt) return WKY_DELTA_SOLVER_ERROR;
    fputs("(set-logic QF_BV)\n", smt);
    emit_var_decls(smt, vars, count, "v_");
    unsigned sequence = 0;
    unsigned before = emit_value_domain(smt, old->value_constraints, &sequence);
    unsigned after = emit_value_domain(smt, new->value_constraints, &sequence);
    if (!before || !after) {
        fclose(smt);
        free(text);
        snprintf(err, err_cap, "the value domain of '%s' depends on type layout or associated constants", old->name);
        return WKY_DELTA_ESCALATE_AUDIT;
    }
    if (concrete) {
        for (unsigned i = 0; i < old->parameter_count; ++i)
            if (old->value_parameters & (1u << i))
                fprintf(smt, "(assert (= v_%s (_ bv%llu 64)))\n", old->parameters[i],
                        (unsigned long long)concrete->generic_values[i]);
        fprintf(smt, "(assert (not (and domain%u (not domain%u))))\n", before, after);
    } else {
        fprintf(smt, "(assert (and domain%u (not (= (not domain%u) ", before, after);
        dx_emit_smt(smt, claimed, "v_", NULL, 0);
        fputs("))))\n", smt);
    }
    fputs("(check-sat)\n", smt);
    fclose(smt);
    WkyDeltaStatus status;
    if (mod->strict_cert) {
        WkyAletheReport report;
        WkyAletheStatus result = wky_cvc5_cpc_prove_and_check(arena, text, NULL, 1, &report, err, err_cap);
        status = result == WKY_ALETHE_OK ? WKY_DELTA_OK :
            result == WKY_ALETHE_SAT ? WKY_DELTA_REJECTED : WKY_DELTA_SOLVER_ERROR;
    } else {
        WkyZ3Status result = wky_z3_check_smt(text, NULL, 0, err, err_cap);
        status = result == WKY_Z3_UNSAT ? WKY_DELTA_OK :
            result == WKY_Z3_SAT ? WKY_DELTA_REJECTED : WKY_DELTA_SOLVER_ERROR;
    }
    free(text);
    if (status == WKY_DELTA_REJECTED)
        snprintf(err, err_cap, "drop_instances for '%s' does not exactly describe the removed value arguments", old->name);
    return status;
}

static int type_references_enum(const MirModule *m, const MirType *t, const char *ename, uint32_t depth) {
    if (!t || !ename || depth > 32) return 0;
    if (t->kind == MIR_TY_ENUM && t->name && !strcmp(t->name, ename)) return 1;
    if (type_references_enum(m, t->inner, ename, depth + 1)) return 1;
    if (type_references_enum(m, t->error, ename, depth + 1)) return 1;
    if (type_references_enum(m, t->cb_ret, ename, depth + 1)) return 1;
    for (uint32_t i = 0; i < t->cb_param_count; ++i)
        if (type_references_enum(m, t->cb_params[i].type, ename, depth + 1)) return 1;
    if (t->kind == MIR_TY_STRUCT && t->name && m) {
        const MirStruct *s = mir_find_struct(m, t->name);
        for (uint32_t i = 0; s && i < s->field_count; ++i)
            if (type_references_enum(m, s->fields[i].type, ename, depth + 1)) return 1;
    }
    return 0;
}

static int enum_is_public_api(const MirModule *m, const MirEnum *e) {
    if (!m || !e || !e->name) return 0;
    if (e->is_pub) return 1;
    for (const MirFunc *f = m->funcs; f; f = f->next) {
        if (!f->is_pub && !f->assurance.is_boundary) continue;
        if (type_references_enum(m, f->ret_type, e->name, 0)) return 1;
        for (uint32_t i = 0; i < f->param_count; ++i)
            if (type_references_enum(m, f->params[i].type, e->name, 0)) return 1;
    }
    return 0;
}

static WkyDeltaStatus check_public_enums(const char *anchor_label,
                                         const MirModule *anchor_mod,
                                         const MirModule *new_mod,
                                         char *err_buf, size_t err_cap) {
    for (const MirEnum *oe = anchor_mod->enums; oe; oe = oe->next) {
        if (!enum_is_public_api(anchor_mod, oe)) continue;
        const MirEnum *ne = mir_find_enum(new_mod, oe->name);
        if (!ne) {
            snprintf(err_buf, err_cap, "[%s] public enum '%s' was removed", anchor_label, oe->name);
            return WKY_DELTA_REJECTED;
        }
        for (uint32_t i = 0; i < oe->variant_count; ++i) {
            const MirEnumVariant *ov = &oe->variants[i];
            const MirEnumVariant *nv = mir_find_enum_variant(ne, ov->name);
            if (!nv) {
                snprintf(err_buf, err_cap,
                         "[%s] public enum '%s' removed or renamed variant '%s'",
                         anchor_label, oe->name, ov->name);
                return WKY_DELTA_REJECTED;
            }
            if (nv->tag != ov->tag || nv->payload_count != ov->payload_count ||
                nv->is_from != ov->is_from) {
                snprintf(err_buf, err_cap,
                         "[%s] public enum '%s' changed variant '%s' layout",
                         anchor_label, oe->name, ov->name);
                return WKY_DELTA_REJECTED;
            }
            for (uint32_t j = 0; j < ov->payload_count; ++j) {
                if (!mir_types_equal(ov->payload_types[j], nv->payload_types[j])) {
                    snprintf(err_buf, err_cap,
                             "[%s] public enum '%s' changed payload type of variant '%s'",
                             anchor_label, oe->name, ov->name);
                    return WKY_DELTA_REJECTED;
                }
            }
        }
        for (uint32_t i = 0; i < ne->variant_count; ++i) {
            if (!mir_find_enum_variant(oe, ne->variants[i].name)) {
                snprintf(err_buf, err_cap,
                         "[%s] public enum '%s' added variant '%s', breaking callers' exhaustive match",
                         anchor_label, oe->name, ne->variants[i].name);
                return WKY_DELTA_REJECTED;
            }
        }
    }
    return WKY_DELTA_OK;
}

WkyDeltaStatus wky_delta_verify_anchor(Arena *arena,
                                       const char *anchor_label,
                                       const MirModule *anchor_mod,
                                       const MirModule *new_mod,
                                       const WkyDeltaSpec *delta,
                                       FILE *card_out,
                                       char *err_buf, size_t err_cap) {
    WkyDeltaStatus est = check_public_enums(anchor_label, anchor_mod, new_mod, err_buf, err_cap);
    if (est != WKY_DELTA_OK) return est;
    int matched_instance_delta = 0;
    for (const MirGenericFunction *old = anchor_mod->generic_functions; old; old = old->next) {
        if (!old->is_pub || !old->value_parameters || old->is_library) continue;
        const MirGenericFunction *new = find_generic(new_mod, old->name);
        if (!new || !new->is_pub || old->parameter_count != new->parameter_count ||
            old->value_parameters != new->value_parameters) {
            snprintf(err_buf, err_cap, "[%s] public value generic '%s' was removed or changed its parameters",
                     anchor_label, old->name);
            return WKY_DELTA_REJECTED;
        }
        for (unsigned i = 0; i < old->parameter_count; ++i) {
            if (!(old->value_parameters & (1u << i)) || !strcmp(old->parameters[i], new->parameters[i])) continue;
            snprintf(err_buf, err_cap, "[%s] value parameter '%s' was renamed in '%s'",
                     anchor_label, old->parameters[i], old->name);
            return WKY_DELTA_REJECTED;
        }
        const WkyDeltaSpec *claim = delta && delta->drop_instances_expr &&
            (!delta->func_name || !strcmp(delta->func_name, old->name)) ? delta : NULL;
        if (claim) matched_instance_delta = 1;
        WkyDeltaStatus status = check_generic_domain(arena, new_mod, old, new, claim, NULL, err_buf, err_cap);
        if (status != WKY_DELTA_OK) return status;
    }
    if (delta && delta->drop_instances_expr && !matched_instance_delta) {
        snprintf(err_buf, err_cap, "drop_instances targets no public value generic");
        return WKY_DELTA_REJECTED;
    }
    for (const MirFunc *old_f = anchor_mod->funcs; old_f; old_f = old_f->next) {
        if (!old_f->is_pub && !old_f->assurance.is_boundary && !old_f->assurance.has_lemma_version) continue;
        const MirFunc *new_f = mir_find_func(new_mod, old_f->name);
        if (!new_f) {
            const MirGenericFunction *old = old_f->generic_template;
            if (old && !old->is_library && old->value_parameters) {
                const MirGenericFunction *new = find_generic(new_mod, old->name);
                if (new && check_generic_domain(arena, new_mod, old, new, NULL, old_f, err_buf, err_cap) == WKY_DELTA_OK)
                    continue;
            }
            snprintf(err_buf, err_cap, "[%s] exported boundary/lemma '%s' was removed", anchor_label, old_f->name);
            return WKY_DELTA_REJECTED;
        }
        if (old_f->assurance.has_lemma_version) {
            if (!new_f->assurance.has_lemma_version) {
                snprintf(err_buf, err_cap,
                         "[%s] %s: dropped @lemma_version(\"%u.%u.%u\") on versioned lemma",
                         anchor_label, old_f->name,
                         old_f->assurance.lemma_ver_major,
                         old_f->assurance.lemma_ver_minor,
                         old_f->assurance.lemma_ver_patch);
                return WKY_DELTA_REJECTED;
            }
            uint32_t om = old_f->assurance.lemma_ver_major, on = old_f->assurance.lemma_ver_minor, op = old_f->assurance.lemma_ver_patch;
            uint32_t nm = new_f->assurance.lemma_ver_major, nn = new_f->assurance.lemma_ver_minor, np = new_f->assurance.lemma_ver_patch;
            int downgraded = (nm < om) || (nm == om && nn < on) || (nm == om && nn == on && np < op);
            if (downgraded) {
                snprintf(err_buf, err_cap,
                         "[%s] %s: @lemma_version downgraded (%u.%u.%u -> %u.%u.%u)",
                         anchor_label, old_f->name, om, on, op, nm, nn, np);
                return WKY_DELTA_REJECTED;
            }
            if (nm > om) {
                char msg[256];
                snprintf(msg, sizeof(msg), "breaking lemma major bump %u.%u.%u -> %u.%u.%u", om, on, op, nm, nn, np);
                print_delta_card(card_out, anchor_label, new_f, new_mod->strict_cert, NULL, "false", "false", msg, 1);
                continue;
            }
        }
        char oh[65], nh[65];
        mir_hash_func(anchor_mod, old_f, oh);
        mir_hash_func(new_mod, new_f, nh);
        if (!strcmp(oh, nh)) continue; /* 0 ms untouched boundary fast path (includes transitive taint!) */

        char issues[512] = "";
        int weakened = 0;
        check_assurance_diff(anchor_mod, old_f, new_mod, new_f, issues, sizeof(issues), &weakened);

        int matches_delta = delta && (!delta->func_name || !strcmp(delta->func_name, old_f->name));
        const WkyDeltaSpec *fd = matches_delta ? delta : NULL;
        int use_math_int = (fd && fd->use_math_int) ? 1 : 0;

        /* Build typed variable environments for old and new boundaries. */
        DxVar old_vars[17], new_vars[17];
        uint32_t old_pc = 0, new_pc = 0;
        if (!build_param_vars(old_f, use_math_int, old_vars, &old_pc, err_buf, err_cap) ||
            !build_param_vars(new_f, use_math_int, new_vars, &new_pc, err_buf, err_cap)) {
            return WKY_DELTA_REJECTED;
        }

        int has_embed = fd && fd->embed_count > 0;
        int sig_changed = (old_pc != new_pc);
        if (!sig_changed) {
            for (uint32_t i = 0; i < old_pc; ++i) {
                if (strcmp(old_vars[i].name, new_vars[i].name) != 0 ||
                    !dx_sorts_equal(old_vars[i].sort, new_vars[i].sort)) {
                    sig_changed = 1;
                    break;
                }
            }
        }
        if (sig_changed && !has_embed) {
            if (old_pc != new_pc) {
                snprintf(err_buf, err_cap,
                         "[%s] %s: parameter count changed (%u -> %u); API refactors require embed/project refinement",
                         anchor_label, old_f->name, old_pc, new_pc);
            } else {
                for (uint32_t i = 0; i < old_pc; ++i) {
                    if (strcmp(old_vars[i].name, new_vars[i].name) != 0) {
                        snprintf(err_buf, err_cap,
                                 "[%s] %s: parameter %u renamed (%s -> %s); API refactors require embed/project refinement",
                                 anchor_label, old_f->name, i, old_vars[i].name, new_vars[i].name);
                        break;
                    }
                    if (!dx_sorts_equal(old_vars[i].sort, new_vars[i].sort)) {
                        snprintf(err_buf, err_cap,
                                 "[%s] %s: parameter '%s' type changed; API refactors require embed/project refinement",
                                 anchor_label, old_f->name, old_vars[i].name);
                        break;
                    }
                }
            }
            return WKY_DELTA_REJECTED;
        }

        DxSort old_ret_s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        DxSort new_ret_s = old_ret_s;
        if (old_f->ret_type && old_f->ret_type->kind != MIR_TY_VOID)
            dx_sort_from_mir_type(old_f->ret_type, use_math_int, &old_ret_s);
        if (new_f->ret_type && new_f->ret_type->kind != MIR_TY_VOID)
            dx_sort_from_mir_type(new_f->ret_type, use_math_int, &new_ret_s);

        int has_project = fd && fd->project_expr != NULL;
        if (!dx_sorts_equal(old_ret_s, new_ret_s) && !has_project) {
            snprintf(err_buf, err_cap,
                     "[%s] %s: return type changed; API refactors require project refinement",
                     anchor_label, old_f->name);
            return WKY_DELTA_REJECTED;
        }

        /* Parse embed mappings (if supplied). */
        DxSubst embed_substs[16];
        uint32_t embed_cnt = 0;
        if (has_embed) {
            for (uint32_t j = 0; j < new_pc; ++j) {
                const char *expr_s = NULL;
                for (uint32_t k = 0; k < fd->embed_count; ++k) {
                    if (!strcmp(fd->embed_names[k], new_vars[j].name)) {
                        expr_s = fd->embed_exprs[k];
                        break;
                    }
                }
                if (!expr_s) {
                    snprintf(err_buf, err_cap,
                             "[%s] %s: embed clause missing mapping for new parameter '%s'",
                             anchor_label, old_f->name, new_vars[j].name);
                    return WKY_DELTA_REJECTED;
                }
                int esc = 0;
                DxNode *en = NULL;
                if (!dx_parse_and_check(arena, anchor_mod, expr_s, old_vars, old_pc,
                                        use_math_int, 1, 0, &en, NULL, &esc, err_buf, err_cap)) {
                    return esc ? WKY_DELTA_ESCALATE_AUDIT : WKY_DELTA_REJECTED;
                }
                if (dx_has_div_by_var(en)) {
                    snprintf(err_buf, err_cap,
                             "[%s] %s: embed expression for '%s' is not provably total (division by variable or zero)",
                             anchor_label, old_f->name, new_vars[j].name);
                    return WKY_DELTA_REJECTED;
                }
                if (en->sort.kind != DX_SORT_LIT_INT) {
                    if (new_vars[j].sort.kind == DX_SORT_BOOL && en->sort.kind != DX_SORT_BOOL) {
                        snprintf(err_buf, err_cap,
                                 "[%s] %s: embed expression for '%s' must be Bool",
                                 anchor_label, old_f->name, new_vars[j].name);
                        return WKY_DELTA_REJECTED;
                    }
                    if (new_vars[j].sort.kind == DX_SORT_BV &&
                        (en->sort.kind != DX_SORT_BV || en->sort.width > new_vars[j].sort.width)) {
                        snprintf(err_buf, err_cap,
                                 "[%s] %s: embed expression for '%s' has incompatible type/width",
                                 anchor_label, old_f->name, new_vars[j].name);
                        return WKY_DELTA_REJECTED;
                    }
                    if (new_vars[j].sort.kind == DX_SORT_INT && en->sort.kind != DX_SORT_INT) {
                        snprintf(err_buf, err_cap,
                                 "[%s] %s: embed expression for '%s' must be Int",
                                 anchor_label, old_f->name, new_vars[j].name);
                        return WKY_DELTA_REJECTED;
                    }
                } else if (new_vars[j].sort.kind == DX_SORT_BOOL) {
                    snprintf(err_buf, err_cap,
                             "[%s] %s: integer literal cannot embed into Bool parameter '%s'",
                             anchor_label, old_f->name, new_vars[j].name);
                    return WKY_DELTA_REJECTED;
                }
                embed_substs[embed_cnt++] = (DxSubst){ .name = new_vars[j].name, .expr = en };
            }
            /* Reject extraneous embed names that do not exist in new_f. */
            for (uint32_t k = 0; k < fd->embed_count; ++k) {
                int found = 0;
                for (uint32_t j = 0; j < new_pc; ++j)
                    if (!strcmp(fd->embed_names[k], new_vars[j].name)) { found = 1; break; }
                if (!found) {
                    snprintf(err_buf, err_cap,
                             "[%s] %s: embed clause references unknown parameter '%s'",
                             anchor_label, old_f->name, fd->embed_names[k]);
                    return WKY_DELTA_REJECTED;
                }
            }
        }

        /* Add `ret` for postcondition/relax_outputs/project environments. */
        DxVar old_qvars[17], new_qvars[17], ret_only_vars[1];
        memcpy(old_qvars, old_vars, sizeof(DxVar) * old_pc);
        old_qvars[old_pc] = (DxVar){ .name = "ret", .sort = old_ret_s, .mir_type = old_f->ret_type };
        memcpy(new_qvars, new_vars, sizeof(DxVar) * new_pc);
        new_qvars[new_pc] = (DxVar){ .name = "ret", .sort = new_ret_s, .mir_type = new_f->ret_type };
        ret_only_vars[0] = (DxVar){ .name = "ret", .sort = new_ret_s, .mir_type = new_f->ret_type };

        DxVar delta_qvars[17];
        memcpy(delta_qvars, old_vars, sizeof(DxVar) * old_pc);
        delta_qvars[old_pc] = (DxVar){ .name = "ret", .sort = new_ret_s, .mir_type = new_f->ret_type };

        const char *p_old_s = old_f->requires_expr ? old_f->requires_expr : "true";
        const char *p_new_s = new_f->requires_expr ? new_f->requires_expr : "true";
        const char *q_old_s = old_f->ensures_expr ? old_f->ensures_expr : "true";
        const char *q_new_s = new_f->ensures_expr ? new_f->ensures_expr : "true";
        const char *drop_s = (fd && fd->drop_expr) ? fd->drop_expr : "false";
        const char *relax_s = (fd && fd->relax_expr) ? fd->relax_expr : "false";

        int esc = 0;
        DxNode *p_old = NULL, *p_new = NULL, *q_old = NULL, *q_new = NULL;
        DxNode *d_drop = NULL, *d_relax = NULL, *proj_node = NULL;
        if (!dx_parse_and_check(arena, anchor_mod, p_old_s, old_vars, old_pc, use_math_int, 0, 1, &p_old, NULL, &esc, err_buf, err_cap) ||
            !dx_parse_and_check(arena, new_mod, p_new_s, new_vars, new_pc, use_math_int, 0, 1, &p_new, NULL, &esc, err_buf, err_cap) ||
            !dx_parse_and_check(arena, anchor_mod, q_old_s, old_qvars, old_pc + 1, use_math_int, 0, 1, &q_old, NULL, &esc, err_buf, err_cap) ||
            !dx_parse_and_check(arena, new_mod, q_new_s, new_qvars, new_pc + 1, use_math_int, 0, 1, &q_new, NULL, &esc, err_buf, err_cap)) {
            return WKY_DELTA_REJECTED;
        }
        if (has_project) {
            if (!dx_parse_and_check(arena, new_mod, fd->project_expr, ret_only_vars, 1,
                                    use_math_int, 1, 0, &proj_node, NULL, &esc, err_buf, err_cap))
                return esc ? WKY_DELTA_ESCALATE_AUDIT : WKY_DELTA_REJECTED;
            if (proj_node->sort.kind != DX_SORT_LIT_INT) {
                if ((old_ret_s.kind == DX_SORT_BOOL) != (proj_node->sort.kind == DX_SORT_BOOL) ||
                    (old_ret_s.kind == DX_SORT_INT) != (proj_node->sort.kind == DX_SORT_INT) ||
                    (old_ret_s.kind == DX_SORT_BV && proj_node->sort.kind == DX_SORT_BV &&
                     proj_node->sort.width > old_ret_s.width)) {
                    snprintf(err_buf, err_cap,
                             "[%s] %s: project expression has incompatible type/width for old return type",
                             anchor_label, old_f->name);
                    return WKY_DELTA_REJECTED;
                }
            }
        }
        if (!dx_parse_and_check(arena, anchor_mod, drop_s, old_vars, old_pc,
                                use_math_int, 1, 1, &d_drop, NULL, &esc, err_buf, err_cap))
            return esc ? WKY_DELTA_ESCALATE_AUDIT : WKY_DELTA_REJECTED;
        if (!dx_parse_and_check(arena, anchor_mod, relax_s, delta_qvars, old_pc + 1,
                                use_math_int, 1, 1, &d_relax, NULL, &esc, err_buf, err_cap))
            return esc ? WKY_DELTA_ESCALATE_AUDIT : WKY_DELTA_REJECTED;

        /* Collect flattened field symbols across all participating expressions. */
        DxVar fvars[64];
        uint32_t fcount = 0;
        dx_collect_fields(arena, p_old, fvars, &fcount, 64);
        dx_collect_fields(arena, p_new, fvars, &fcount, 64);
        dx_collect_fields(arena, q_old, fvars, &fcount, 64);
        dx_collect_fields(arena, q_new, fvars, &fcount, 64);
        dx_collect_fields(arena, d_drop, fvars, &fcount, 64);
        dx_collect_fields(arena, d_relax, fvars, &fcount, 64);
        dx_collect_fields(arena, proj_node, fvars, &fcount, 64);
        for (uint32_t j = 0; j < embed_cnt; ++j)
            dx_collect_fields(arena, embed_substs[j].expr, fvars, &fcount, 64);

        if (has_embed) {
            WkyDeltaStatus ist = check_embed_injective(
                arena, new_mod->strict_cert, use_math_int, old_vars, old_pc, p_old,
                embed_substs, new_pc, new_vars, fvars, fcount,
                anchor_label, old_f->name, err_buf, err_cap);
            if (ist != WKY_DELTA_OK) return ist;
        }

        DxSubst proj_subst = { .name = "ret", .expr = proj_node };
        const char *fsrc = new_mod->source_file ? new_mod->source_file : "<wky>";
        uint32_t fln = new_f->line;
        uint32_t fcl = new_f->col ? new_f->col : 1u;
        char ce[512] = "";
        WkyDeltaStatus st = check_equiv(
            arena, new_mod->strict_cert, use_math_int, old_vars, old_pc, 0, new_ret_s, fvars, fcount,
            p_old, p_new, NULL, NULL, embed_substs, embed_cnt, NULL,
            0, d_drop, ce, sizeof(ce), err_buf, err_cap);
        if (st != WKY_DELTA_OK) {
            if (st == WKY_DELTA_REJECTED)
                snprintf(err_buf, err_cap,
                         "%s:%u:%u: [%s] %s: drop_inputs delta is NOT bidirectionally exact (old @requires(%s) vs new @requires(%s), counterexample: %s)\n  hint: preserve the original @requires domain or declare the exact dropped inputs via `drop_inputs: ...;` in a .wdelta file",
                         fsrc, fln, fcl, anchor_label, old_f->name, p_old_s, p_new_s, ce);
            return st;
        }
        ce[0] = '\0';
        st = check_equiv(
            arena, new_mod->strict_cert, use_math_int, old_vars, old_pc, 1, new_ret_s, fvars, fcount,
            p_old, p_new, q_new, q_old, embed_substs, embed_cnt,
            has_project ? &proj_subst : NULL,
            1, d_relax, ce, sizeof(ce), err_buf, err_cap);
        if (st != WKY_DELTA_OK) {
            if (st == WKY_DELTA_REJECTED)
                snprintf(err_buf, err_cap,
                         "%s:%u:%u: [%s] %s: relax_outputs delta is NOT bidirectionally exact (old @ensures(%s) vs new @ensures(%s), counterexample: %s)\n  hint: preserve the original @ensures postcondition or declare the exact relaxation via `relax_outputs: ...;` in a .wdelta file",
                         fsrc, fln, fcl, anchor_label, old_f->name, q_old_s, q_new_s, ce);
            return st;
        }
        /* For same-major @lemma_version lemmas, enforce unconditional equivalence of
         * the stated @ensures formula so rewriting `ensures a - b <= a` to `ensures true`
         * or a wrapping formula is rejected even when @requires implies @ensures. */
        if (old_f->assurance.has_lemma_version) {
            DxNode b_true = { .kind = DX_BOOL, .uval = 1, .sort = { .kind = DX_SORT_BOOL } };
            DxNode b_false = { .kind = DX_BOOL, .uval = 0, .sort = { .kind = DX_SORT_BOOL } };
            ce[0] = '\0';
            WkyDeltaStatus lst1 = check_equiv(
                arena, new_mod->strict_cert, use_math_int, old_vars, old_pc, 1, new_ret_s, fvars, fcount,
                &b_true, &b_true, q_new, q_old, embed_substs, embed_cnt,
                has_project ? &proj_subst : NULL, 1, &b_false, ce, sizeof(ce), err_buf, err_cap);
            if (lst1 == WKY_DELTA_OK) {
                lst1 = check_equiv(
                    arena, new_mod->strict_cert, use_math_int, old_vars, old_pc, 1, new_ret_s, fvars, fcount,
                    &b_true, &b_true, q_old, q_new, embed_substs, embed_cnt,
                    has_project ? &proj_subst : NULL, 1, &b_false, ce, sizeof(ce), err_buf, err_cap);
            }
            if (lst1 != WKY_DELTA_OK) {
                if (lst1 == WKY_DELTA_REJECTED)
                    snprintf(err_buf, err_cap,
                             "%s:%u:%u: [%s] %s: same-major @lemma_version changed stated @ensures (%s -> %s, counterexample: %s)\n  hint: preserve the lemma statement or bump the major version",
                             fsrc, fln, fcl, anchor_label, old_f->name, q_old_s, q_new_s, ce);
                return lst1;
            }
        }
        /* Outcome clauses (@ensures_ok / @ensures_err) must also preserve exact equivalence. */
        const char *oc_old[2] = { old_f->ensures_ok_expr, old_f->ensures_err_expr };
        const char *oc_new[2] = { new_f->ensures_ok_expr, new_f->ensures_err_expr };
        const char *oc_lbl[2] = { "@ensures_ok", "@ensures_err" };
        for (int oi = 0; oi < 2; ++oi) {
            if (!oc_old[oi] && !oc_new[oi]) continue;
            const char *os = oc_old[oi] ? oc_old[oi] : "true";
            const char *ns = oc_new[oi] ? oc_new[oi] : "true";
            DxNode *on = NULL, *nn = NULL;
            if (!dx_parse_and_check(arena, anchor_mod, os, old_qvars, old_pc + 1, use_math_int, 0, 1, &on, NULL, &esc, err_buf, err_cap) ||
                !dx_parse_and_check(arena, new_mod, ns, new_qvars, new_pc + 1, use_math_int, 0, 1, &nn, NULL, &esc, err_buf, err_cap))
                return WKY_DELTA_REJECTED;
            DxVar ofv[64]; uint32_t ofc = fcount;
            memcpy(ofv, fvars, sizeof(DxVar) * fcount);
            dx_collect_fields(arena, on, ofv, &ofc, 64);
            dx_collect_fields(arena, nn, ofv, &ofc, 64);
            ce[0] = '\0';
            st = check_equiv(
                arena, new_mod->strict_cert, use_math_int, old_vars, old_pc, 1, new_ret_s, ofv, ofc,
                p_old, p_new, nn, on, embed_substs, embed_cnt,
                has_project ? &proj_subst : NULL,
                1, d_relax, ce, sizeof(ce), err_buf, err_cap);
            if (st != WKY_DELTA_OK) {
                if (st == WKY_DELTA_REJECTED)
                    snprintf(err_buf, err_cap,
                             "%s:%u:%u: [%s] %s: %s delta is NOT bidirectionally exact (old %s(%s) vs new %s(%s), counterexample: %s)\n  hint: preserve the original outcome clause or declare the exact relaxation via `relax_outputs: ...;` in a .wdelta file",
                             fsrc, fln, fcl, anchor_label, old_f->name, oc_lbl[oi], oc_lbl[oi], os, oc_lbl[oi], ns, ce);
                return st;
            }
        }

        int has_breaking_spec = strcmp(drop_s, "false") != 0 || strcmp(relax_s, "false") != 0 ||
                                has_embed || has_project;
        if (has_breaking_spec || weakened) {
            print_delta_card(card_out, anchor_label, new_f, new_mod->strict_cert, fd, drop_s, relax_s, issues, weakened);
        }
        if (weakened) {
            snprintf(err_buf, err_cap,
                     "%s:%u:%u: [%s] %s: %s\n  hint: boundary Assurance Tuple attributes cannot be weakened without an approved release-epoch update",
                     fsrc, fln, fcl, anchor_label, new_f->name, issues);
            return WKY_DELTA_REJECTED;
        }
    }
    return WKY_DELTA_OK;
}
