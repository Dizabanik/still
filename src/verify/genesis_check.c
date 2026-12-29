#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/genesis_check.h"
#include "still/delta_expr.h"
#include "still/driver.h"
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char *g_trim(char *s) {
    while (*s && isspace((unsigned char)*s)) s++;
    size_t n = strlen(s);
    while (n && isspace((unsigned char)s[n - 1])) s[--n] = '\0';
    return s;
}

static int g_parse_lambda(Arena *arena, char *raw,
                          const char **first_param_out,
                          const char **expr_out) {
    raw = g_trim(raw);
    if (first_param_out) *first_param_out = NULL;
    if (raw[0] == '|') {
        char *end = strchr(raw + 1, '|');
        if (!end) return 0;
        *end = '\0';
        char *p = g_trim(raw + 1);
        if (first_param_out && *p) {
            char *s = p;
            while (*p && (isalnum((unsigned char)*p) || *p == '_')) p++;
            size_t len = (size_t)(p - s);
            if (len) {
                char *nm = arena_alloc(arena, len + 1);
                memcpy(nm, s, len);
                nm[len] = '\0';
                *first_param_out = nm;
            }
        }
        raw = g_trim(end + 1);
    }
    size_t n = strlen(raw);
    if (n && raw[n - 1] == ';') raw[--n] = '\0';
    raw = g_trim(raw);
    if (!*raw) return 0;
    *expr_out = arena_strdup(arena, raw);
    return 1;
}

static WkyRefinedTypeSpec *find_or_add_refined(Arena *arena, WkyGenesisSpec *out,
                                               const char *type_name) {
    for (uint32_t i = 0; i < out->refined_count; ++i) {
        if (!strcmp(out->refined[i].type_name, type_name)) return &out->refined[i];
    }
    if (out->refined_count >= 8) return NULL;
    WkyRefinedTypeSpec *r = &out->refined[out->refined_count++];
    memset(r, 0, sizeof(*r));
    r->type_name = arena_strdup(arena, type_name);
    return r;
}

int wky_genesis_parse_file(Arena *arena, const char *path, WkyGenesisSpec *out,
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
        char *cmt = strstr(line, "//");
        if (cmt) *cmt = '\0';
        line = g_trim(line);
        if (!*line) continue;
        char *colon = strchr(line, ':');
        if (!colon) {
            snprintf(err_buf, err_cap, "expected 'key: value;' in genesis file");
            ok = 0; break;
        }
        *colon = '\0';
        char *key = g_trim(line);
        char *val = g_trim(colon + 1);
        if (!strcmp(key, "function")) {
            size_t n = strlen(val);
            if (n && val[n - 1] == ';') val[--n] = '\0';
            out->func_name = arena_strdup(arena, g_trim(val));
        } else if (!strcmp(key, "logic")) {
            size_t n = strlen(val);
            if (n && val[n - 1] == ';') val[--n] = '\0';
            char *lv = g_trim(val);
            if (!strcmp(lv, "int")) out->use_math_int = 1;
            else if (!strcmp(lv, "bv")) out->use_math_int = 0;
            else { snprintf(err_buf, err_cap, "unknown logic '%s'", lv); ok = 0; }
        } else if (!strcmp(key, "excluded_inputs")) {
            if (!g_parse_lambda(arena, val, NULL, &out->excluded_expr)) {
                snprintf(err_buf, err_cap, "malformed excluded_inputs clause");
                ok = 0;
            }
        } else if (!strcmp(key, "error_inputs")) {
            if (!g_parse_lambda(arena, val, NULL, &out->error_expr)) {
                snprintf(err_buf, err_cap, "malformed error_inputs clause");
                ok = 0;
            }
        } else if (!strcmp(key, "refined_type") || !strcmp(key, "type_excluded")) {
            char *sp = val;
            while (*sp && !isspace((unsigned char)*sp)) sp++;
            if (sp == val || !*sp) {
                snprintf(err_buf, err_cap, "expected '<TypeName> |v| <expr>;' in %s", key);
                ok = 0; break;
            }
            *sp = '\0';
            WkyRefinedTypeSpec *rt = find_or_add_refined(arena, out, g_trim(val));
            if (!rt) {
                snprintf(err_buf, err_cap, "too many refined_type entries (max 8)");
                ok = 0; break;
            }
            const char *vname = NULL, *expr = NULL;
            if (!g_parse_lambda(arena, sp + 1, &vname, &expr) || !vname) {
                snprintf(err_buf, err_cap, "malformed lambda in %s for '%s'", key, rt->type_name);
                ok = 0; break;
            }
            if (!rt->var_name) rt->var_name = vname;
            else if (strcmp(rt->var_name, vname) != 0) {
                snprintf(err_buf, err_cap, "refined_type '%s' parameter mismatch (%s vs %s)",
                         rt->type_name, rt->var_name, vname);
                ok = 0; break;
            }
            if (!strcmp(key, "refined_type")) rt->inv_expr = expr;
            else rt->excluded_expr = expr;
        } else {
            snprintf(err_buf, err_cap, "unknown genesis key '%s'", key);
            ok = 0;
        }
    }
    free(text);
    return ok;
}

static void emit_decls(FILE *f, const DxVar *vars, uint32_t count, const char *pfx) {
    for (uint32_t i = 0; i < count; ++i) {
        fprintf(f, "(declare-const %s%s ", pfx, vars[i].name);
        dx_emit_sort(f, vars[i].sort);
        fputs(")\n", f);
    }
}

static WkyGenesisStatus check_refined_types(Arena *arena, const MirModule *mod,
                                            const WkyGenesisSpec *spec,
                                            char *err_buf, size_t err_cap) {
    if (!spec) return WKY_GENESIS_OK;
    for (uint32_t i = 0; i < spec->refined_count; ++i) {
        const WkyRefinedTypeSpec *rt = &spec->refined[i];
        if (!rt->inv_expr || !rt->excluded_expr) {
            snprintf(err_buf, err_cap,
                     "refined_type '%s': both refined_type and type_excluded are required",
                     rt->type_name);
            return WKY_GENESIS_REJECTED;
        }
        DxVar rv = {
            .name = rt->var_name ? rt->var_name : "v",
            .sort = spec->use_math_int
                        ? (DxSort){ .kind = DX_SORT_INT }
                        : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 }
        };
        int esc = 0;
        DxNode *inv = NULL, *excl = NULL;
        if (!dx_parse_and_check(arena, mod, rt->inv_expr, &rv, 1, spec->use_math_int, 0, 1,
                                &inv, NULL, &esc, err_buf, err_cap))
            return WKY_GENESIS_REJECTED;
        if (!dx_parse_and_check(arena, mod, rt->excluded_expr, &rv, 1, spec->use_math_int, 1, 1,
                                &excl, NULL, &esc, err_buf, err_cap))
            return esc ? WKY_GENESIS_ESCALATE_AUDIT : WKY_GENESIS_REJECTED;

        char *smt = NULL; size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) { snprintf(err_buf, err_cap, "open_memstream failed"); return WKY_GENESIS_SOLVER_ERROR; }
        fprintf(f, "(set-logic %s)\n", spec->use_math_int ? "QF_NIA" : "QF_BV");
        emit_decls(f, &rv, 1, "v_");
        fputs("(assert (not (= ", f);
        dx_emit_smt(f, excl, "v_", NULL, 0);
        fputs(" (not ", f);
        dx_emit_smt(f, inv, "v_", NULL, 0);
        fputs("))))\n(check-sat)\n(get-model)\n", f);
        fclose(f);

        char ce[512] = "";
        WkyZ3Status zs = wky_z3_check_smt(smt, ce, sizeof(ce), err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_SAT) {
            snprintf(err_buf, err_cap,
                     "refined_type '%s': type_excluded is NOT bidirectionally exact (counterexample: %s)",
                     rt->type_name, ce);
            return WKY_GENESIS_REJECTED;
        }
        if (zs == WKY_Z3_ERROR) return WKY_GENESIS_SOLVER_ERROR;
    }
    return WKY_GENESIS_OK;
}

static const char *stub_const_expr(DxSort s, int which, char buf[64]) {
    if (s.kind == DX_SORT_BOOL) return which == 0 ? "false" : "true";
    if (s.kind == DX_SORT_INT) {
        if (which == 0) return "0";
        if (which == 1) return "1";
        return "42";
    }
    uint32_t w = s.width ? s.width : 64u;
    if (which == 0) { snprintf(buf, 64, "(_ bv0 %u)", w); return buf; }
    if (which == 1) { snprintf(buf, 64, "(_ bv1 %u)", w); return buf; }
    if (w == 128u) {
        snprintf(buf, 64, "(_ bv%s 128)",
                 s.is_signed ? "170141183460469231731687303715884105727"
                             : "340282366920938463463374607431768211455");
        return buf;
    }
    uint64_t mx = s.is_signed
                      ? ((w == 64) ? (uint64_t)INT64_MAX : ((1ULL << (w - 1)) - 1ULL))
                      : ((w == 64) ? UINT64_MAX : ((1ULL << w) - 1ULL));
    snprintf(buf, 64, "(_ bv%llu %u)", (unsigned long long)mx, w);
    return buf;
}

static void print_genesis_card(FILE *out, const MirFunc *fn, const char *mode_label,
                               const char *excl_text, const char *err_text,
                               uint32_t stubs_refuted, int multi_stratum_ok,
                               const WkyGenesisSpec *spec) {
    if (!out) return;
    fprintf(out, "╔══════════════════════════════════════════════════════════════════════╗\n");
    fprintf(out, "║ WHISKY GENESIS SPEC CARD  (Proved by Z3 SMT)                         ║\n");
    fprintf(out, "╠══════════════════════════════════════════════════════════════════════╣\n");
    fprintf(out, "║ Function:        %-51s ║\n", fn->name);
    fprintf(out, "║ Uniqueness:      %-51s ║\n", mode_label);
    fprintf(out, "║ excluded_inputs: %-51s ║\n", excl_text ? excl_text : "false");
    if (err_text)
        fprintf(out, "║ error_inputs:    %-51s ║\n", err_text);
    if (spec) {
        for (uint32_t i = 0; i < spec->refined_count; ++i) {
            char line[128];
            snprintf(line, sizeof(line), "%s excludes: %s",
                     spec->refined[i].type_name, spec->refined[i].excluded_expr);
            fprintf(out, "║ refined_type:    %-51s ║\n", line);
        }
    }
    {
        char sbuf[64];
        snprintf(sbuf, sizeof(sbuf), "%u constructive witnesses", stubs_refuted);
        fprintf(out, "║ Stubs refuted:   %-51s ║\n", sbuf);
    }
    if (multi_stratum_ok >= 0)
        fprintf(out, "║ ok strata:       %s                                          ║\n",
                multi_stratum_ok ? ">= 3 distinct" : "< 3 (small)  ");
    fprintf(out, "╚══════════════════════════════════════════════════════════════════════╝\n");
}

static WkyGenesisStatus verify_genesis_func(Arena *arena, const MirModule *mod,
                                            const MirFunc *fn,
                                            const WkyGenesisSpec *spec,
                                            FILE *card_out,
                                            char *err_buf, size_t err_cap) {
    int matches = spec && (!spec->func_name || !strcmp(spec->func_name, fn->name));
    const WkyGenesisSpec *fs = matches ? spec : NULL;
    int use_int = (fs && fs->use_math_int) ? 1 : 0;

    DxVar pvars[16], qvars[17];
    uint32_t pc = fn->param_count < 16 ? fn->param_count : 16;
    for (uint32_t i = 0; i < pc; ++i) {
        DxSort s;
        if (!dx_sort_from_mir_type(fn->params[i].type, use_int, &s)) {
            snprintf(err_buf, err_cap, "%s: unsupported param '%s' in genesis check",
                     fn->name, fn->params[i].name);
            return WKY_GENESIS_REJECTED;
        }
        pvars[i] = (DxVar){ .name = fn->params[i].name, .sort = s, .mir_type = fn->params[i].type };
    }
    DxSort ret_s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    if (fn->ret_type && fn->ret_type->kind != MIR_TY_VOID) {
        if (!dx_sort_from_mir_type(fn->ret_type, use_int, &ret_s)) {
            snprintf(err_buf, err_cap, "%s: unsupported return type in genesis check", fn->name);
            return WKY_GENESIS_REJECTED;
        }
    }
    memcpy(qvars, pvars, sizeof(DxVar) * pc);
    qvars[pc] = (DxVar){ .name = "ret", .sort = ret_s, .mir_type = fn->ret_type };

    const char *req_s = fn->requires_expr ? fn->requires_expr : "true";
    const char *ens_s = fn->ensures_expr ? fn->ensures_expr : "true";
    int esc = 0;
    DxNode *p_node = NULL, *q_node = NULL, *q_ok_node = NULL, *q_err_node = NULL;
    DxNode *excl_node = NULL, *err_node = NULL, *obs_node = NULL;
    if (!dx_parse_and_check(arena, mod, req_s, pvars, pc, use_int, 0, 1, &p_node, NULL, &esc, err_buf, err_cap) ||
        !dx_parse_and_check(arena, mod, ens_s, qvars, pc + 1, use_int, 0, 1, &q_node, NULL, &esc, err_buf, err_cap)) {
        return WKY_GENESIS_REJECTED;
    }
    if (fn->ensures_ok_expr &&
        !dx_parse_and_check(arena, mod, fn->ensures_ok_expr, qvars, pc + 1, use_int, 0, 1, &q_ok_node, NULL, &esc, err_buf, err_cap))
        return WKY_GENESIS_REJECTED;
    if (fn->ensures_err_expr &&
        !dx_parse_and_check(arena, mod, fn->ensures_err_expr, qvars, pc + 1, use_int, 0, 1, &q_err_node, NULL, &esc, err_buf, err_cap))
        return WKY_GENESIS_REJECTED;

    int is_okeq = (fn->unique_mod_expr && !strcmp(fn->unique_mod_expr, "OkEq"));
    int has_obs = (fn->unique_mod_expr && !is_okeq);
    if (has_obs) {
        DxVar ret_only = { .name = "ret", .sort = ret_s, .mir_type = fn->ret_type };
        if (!dx_parse_and_check(arena, mod, fn->unique_mod_expr, &ret_only, 1,
                                use_int, 0, 0, &obs_node, NULL, &esc, err_buf, err_cap))
            return WKY_GENESIS_REJECTED;
    }

    /* Domain projection check: excluded_inputs <=> !P(x). */
    const char *excl_s = (fs && fs->excluded_expr) ? fs->excluded_expr : "false";
    if (!dx_parse_and_check(arena, mod, excl_s, pvars, pc, use_int, 1, 1,
                            &excl_node, NULL, &esc, err_buf, err_cap))
        return esc ? WKY_GENESIS_ESCALATE_AUDIT : WKY_GENESIS_REJECTED;

    /* OkEq requires explicit error_inputs projection (stops silent Err laundering). */
    const char *err_s = (fs && fs->error_expr) ? fs->error_expr : NULL;
    if (is_okeq) {
        if (!err_s) {
            snprintf(err_buf, err_cap,
                     "%s: @unique_mod(OkEq) requires explicit `error_inputs:` in Genesis spec",
                     fn->name);
            return WKY_GENESIS_REJECTED;
        }
        if (!dx_parse_and_check(arena, mod, err_s, pvars, pc, use_int, 1, 1,
                                &err_node, NULL, &esc, err_buf, err_cap))
            return esc ? WKY_GENESIS_ESCALATE_AUDIT : WKY_GENESIS_REJECTED;
    }

    DxVar fvars[64];
    uint32_t fcount = 0;
    dx_collect_fields(arena, p_node, fvars, &fcount, 64);
    dx_collect_fields(arena, q_node, fvars, &fcount, 64);
    dx_collect_fields(arena, q_ok_node, fvars, &fcount, 64);
    dx_collect_fields(arena, q_err_node, fvars, &fcount, 64);
    dx_collect_fields(arena, excl_node, fvars, &fcount, 64);
    dx_collect_fields(arena, err_node, fvars, &fcount, 64);
    dx_collect_fields(arena, obs_node, fvars, &fcount, 64);

    const char *logic = use_int ? "QF_NIA" : "QF_BV";

    /* 1. Satisfiability / non-vacuity on active Ok domain: exists x, ret. P_ok(x) && Q(x, ret) */
    {
        char *smt = NULL; size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) { snprintf(err_buf, err_cap, "open_memstream failed"); return WKY_GENESIS_SOLVER_ERROR; }
        fprintf(f, "(set-logic %s)\n", logic);
        emit_decls(f, pvars, pc, "v_");
        emit_decls(f, fvars, fcount, "v_");
        fputs("(declare-const v_ret ", f); dx_emit_sort(f, ret_s); fputs(")\n", f);
        fputs("(assert (and ", f);
        dx_emit_smt(f, p_node, "v_", NULL, 0);
        if (err_node) { fputs(" (not ", f); dx_emit_smt(f, err_node, "v_", NULL, 0); fputc(')', f); }
        fputc(' ', f);
        dx_emit_smt(f, q_node, "v_", NULL, 0);
        if (q_ok_node) { fputc(' ', f); dx_emit_smt(f, q_ok_node, "v_", NULL, 0); }
        fputs("))\n(check-sat)\n", f);
        fclose(f);
        WkyZ3Status zs = wky_z3_check_smt(smt, NULL, 0, err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_UNSAT) {
            snprintf(err_buf, err_cap,
                     "%s: vacuous/contradictory spec (no input/output satisfies @requires && !error_inputs && @ensures/@ensures_ok)",
                     fn->name);
            return WKY_GENESIS_REJECTED;
        }
        if (zs == WKY_Z3_ERROR) return WKY_GENESIS_SOLVER_ERROR;
    }
    if (q_err_node) {
        char *smt = NULL; size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) { snprintf(err_buf, err_cap, "open_memstream failed"); return WKY_GENESIS_SOLVER_ERROR; }
        fprintf(f, "(set-logic %s)\n", logic);
        emit_decls(f, pvars, pc, "v_");
        emit_decls(f, fvars, fcount, "v_");
        fputs("(declare-const v_ret ", f); dx_emit_sort(f, ret_s); fputs(")\n", f);
        fputs("(assert (and ", f);
        dx_emit_smt(f, p_node, "v_", NULL, 0);
        fputc(' ', f);
        dx_emit_smt(f, q_err_node, "v_", NULL, 0);
        fputs("))\n(check-sat)\n", f);
        fclose(f);
        WkyZ3Status zs = wky_z3_check_smt(smt, NULL, 0, err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_UNSAT) {
            snprintf(err_buf, err_cap,
                     "%s: vacuous/contradictory @ensures_err spec (no input/output satisfies @requires && @ensures_err)",
                     fn->name);
            return WKY_GENESIS_REJECTED;
        }
        if (zs == WKY_Z3_ERROR) return WKY_GENESIS_SOLVER_ERROR;
    }

    /* 2. Exact excluded_inputs <=> !P(x) */
    {
        char *smt = NULL; size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) { snprintf(err_buf, err_cap, "open_memstream failed"); return WKY_GENESIS_SOLVER_ERROR; }
        fprintf(f, "(set-logic %s)\n", logic);
        emit_decls(f, pvars, pc, "v_");
        emit_decls(f, fvars, fcount, "v_");
        fputs("(assert (not (= ", f);
        dx_emit_smt(f, excl_node, "v_", NULL, 0);
        fputs(" (not ", f);
        dx_emit_smt(f, p_node, "v_", NULL, 0);
        fputs("))))\n(check-sat)\n(get-model)\n", f);
        fclose(f);
        char ce[512] = "";
        WkyZ3Status zs = wky_z3_check_smt(smt, ce, sizeof(ce), err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_SAT) {
            snprintf(err_buf, err_cap,
                     "%s: excluded_inputs is NOT bidirectionally exact with !@requires (counterexample: %s)",
                     fn->name, ce);
            return WKY_GENESIS_REJECTED;
        }
        if (zs == WKY_Z3_ERROR) return WKY_GENESIS_SOLVER_ERROR;
    }

    /* 3. Observer non-triviality witness if @unique_mod(obs) */
    if (obs_node) {
        char *smt = NULL; size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) { snprintf(err_buf, err_cap, "open_memstream failed"); return WKY_GENESIS_SOLVER_ERROR; }
        fprintf(f, "(set-logic %s)\n", logic);
        fputs("(declare-const y1_ret ", f); dx_emit_sort(f, ret_s); fputs(")\n", f);
        fputs("(declare-const y2_ret ", f); dx_emit_sort(f, ret_s); fputs(")\n", f);
        emit_decls(f, fvars, fcount, "y1_");
        emit_decls(f, fvars, fcount, "y2_");
        DxNode r1 = { .kind = DX_VAR, .name = "y1_ret", .is_raw_smt = 1, .sort = ret_s };
        DxNode r2 = { .kind = DX_VAR, .name = "y2_ret", .is_raw_smt = 1, .sort = ret_s };
        DxSubst s1 = { .name = "ret", .expr = &r1 };
        DxSubst s2 = { .name = "ret", .expr = &r2 };
        fputs("(assert (distinct ", f);
        dx_emit_smt(f, obs_node, "y1_", &s1, 1);
        fputc(' ', f);
        dx_emit_smt(f, obs_node, "y2_", &s2, 1);
        fputs("))\n(check-sat)\n", f);
        fclose(f);
        WkyZ3Status zs = wky_z3_check_smt(smt, NULL, 0, err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_UNSAT) {
            snprintf(err_buf, err_cap,
                     "%s: @unique_mod(%s) observer is trivial/constant (must distinguish at least two outputs)",
                     fn->name, fn->unique_mod_expr);
            return WKY_GENESIS_REJECTED;
        }
        if (zs == WKY_Z3_ERROR) return WKY_GENESIS_SOLVER_ERROR;
    }

    /* 4. Uniqueness by default (or mod OkEq / mod observer) */
    {
        char *smt = NULL; size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) { snprintf(err_buf, err_cap, "open_memstream failed"); return WKY_GENESIS_SOLVER_ERROR; }
        fprintf(f, "(set-logic %s)\n", logic);
        emit_decls(f, pvars, pc, "v_");
        emit_decls(f, fvars, fcount, "v_");
        fputs("(declare-const y1 ", f); dx_emit_sort(f, ret_s); fputs(")\n", f);
        fputs("(declare-const y2 ", f); dx_emit_sort(f, ret_s); fputs(")\n", f);
        DxNode r1 = { .kind = DX_VAR, .name = "y1", .is_raw_smt = 1, .sort = ret_s };
        DxNode r2 = { .kind = DX_VAR, .name = "y2", .is_raw_smt = 1, .sort = ret_s };
        DxSubst s1 = { .name = "ret", .expr = &r1 };
        DxSubst s2 = { .name = "ret", .expr = &r2 };
        fputs("(assert (and ", f);
        dx_emit_smt(f, p_node, "v_", NULL, 0);
        if (err_node) { fputs(" (not ", f); dx_emit_smt(f, err_node, "v_", NULL, 0); fputc(')', f); }
        fputc(' ', f);
        dx_emit_smt(f, q_node, "v_", &s1, 1);
        fputc(' ', f);
        dx_emit_smt(f, q_node, "v_", &s2, 1);
        if (obs_node) {
            fputs(" (distinct ", f);
            dx_emit_smt(f, obs_node, "v_", &s1, 1);
            fputc(' ', f);
            dx_emit_smt(f, obs_node, "v_", &s2, 1);
            fputc(')', f);
        } else {
            fputs(" (distinct y1 y2)", f);
        }
        fputs("))\n(check-sat)\n(get-model)\n", f);
        fclose(f);
        char ce[512] = "";
        WkyZ3Status zs = wky_z3_check_smt(smt, ce, sizeof(ce), err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_SAT) {
            snprintf(err_buf, err_cap,
                     "%s: spec is UNDER-CONSTRAINED (fails uniqueness; counterexample: %s)",
                     fn->name, ce);
            return WKY_GENESIS_REJECTED;
        }
        if (zs == WKY_Z3_ERROR) return WKY_GENESIS_SOLVER_ERROR;
    }

    /* 5. Multi-stratum Ok witnesses (defeats single-input Ok / always-Err cheating) */
    int multi_stratum_ok = -1;
    if (is_okeq && pc > 0) {
        char *smt = NULL; size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) { snprintf(err_buf, err_cap, "open_memstream failed"); return WKY_GENESIS_SOLVER_ERROR; }
        fprintf(f, "(set-logic %s)\n", logic);
        const char *pfx[3] = { "a_", "b_", "c_" };
        for (int k = 0; k < 3; ++k) {
            emit_decls(f, pvars, pc, pfx[k]);
            emit_decls(f, fvars, fcount, pfx[k]);
            fputs("(assert (and ", f);
            dx_emit_smt(f, p_node, pfx[k], NULL, 0);
            fputs(" (not ", f);
            dx_emit_smt(f, err_node, pfx[k], NULL, 0);
            fputs(")))\n", f);
        }
        /* Pairwise distinct input tuples. */
        int pairs[3][2] = { {0, 1}, {0, 2}, {1, 2} };
        for (int pi = 0; pi < 3; ++pi) {
            fputs("(assert (or", f);
            for (uint32_t j = 0; j < pc; ++j)
                fprintf(f, " (distinct %s%s %s%s)", pfx[pairs[pi][0]], pvars[j].name,
                        pfx[pairs[pi][1]], pvars[j].name);
            fputs("))\n", f);
        }
        fputs("(check-sat)\n", f);
        fclose(f);
        WkyZ3Status zs = wky_z3_check_smt(smt, NULL, 0, err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_ERROR) return WKY_GENESIS_SOLVER_ERROR;
        multi_stratum_ok = (zs == WKY_Z3_SAT) ? 1 : 0;
        if (!multi_stratum_ok) {
            snprintf(err_buf, err_cap,
                     "%s: @unique_mod(OkEq) has fewer than 3 distinct ok inputs (rejecting partial err laundering)",
                     fn->name);
            return WKY_GENESIS_REJECTED;
        }
    }

    /* 6. Constructive stub refutation: for each degenerate stub g(x),
     * prove exists x. P_ok(x) && !Q(x, g(x)). */
    uint32_t stubs_refuted = 0;
    int num_consts = (ret_s.kind == DX_SORT_BOOL) ? 2 : 3;
    for (int ci = 0; ci < num_consts; ++ci) {
        char cbuf[64];
        const char *cexpr = stub_const_expr(ret_s, ci, cbuf);
        const char *label = (ret_s.kind == DX_SORT_BOOL)
                                ? (ci == 0 ? "const_false" : "const_true")
                                : (ci == 0 ? "const_0" : (ci == 1 ? "const_1" : "const_max"));
        char *smt = NULL; size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) { snprintf(err_buf, err_cap, "open_memstream failed"); return WKY_GENESIS_SOLVER_ERROR; }
        fprintf(f, "(set-logic %s)\n", logic);
        emit_decls(f, pvars, pc, "v_");
        emit_decls(f, fvars, fcount, "v_");
        DxNode gn = { .kind = DX_VAR, .name = cexpr, .is_raw_smt = 1, .sort = ret_s };
        DxSubst gsub = { .name = "ret", .expr = &gn };
        fputs("(assert (and ", f);
        dx_emit_smt(f, p_node, "v_", NULL, 0);
        if (err_node) { fputs(" (not ", f); dx_emit_smt(f, err_node, "v_", NULL, 0); fputc(')', f); }
        fputs(" (not ", f);
        dx_emit_smt(f, q_node, "v_", &gsub, 1);
        fputs(")))\n(check-sat)\n", f);
        fclose(f);
        WkyZ3Status zs = wky_z3_check_smt(smt, NULL, 0, err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_ERROR) return WKY_GENESIS_SOLVER_ERROR;
        if (zs == WKY_Z3_UNSAT) {
            snprintf(err_buf, err_cap,
                     "%s: degenerate stub '%s' satisfies @ensures(%s) on all valid inputs",
                     fn->name, label, ens_s);
            return WKY_GENESIS_REJECTED;
        }
        stubs_refuted++;
    }
    for (uint32_t pi = 0; pi < pc; ++pi) {
        if (!dx_sorts_equal(pvars[pi].sort, ret_s)) continue;
        char id_sym[128];
        snprintf(id_sym, sizeof(id_sym), "v_%s", pvars[pi].name);
        char *smt = NULL; size_t sz = 0;
        FILE *f = open_memstream(&smt, &sz);
        if (!f) { snprintf(err_buf, err_cap, "open_memstream failed"); return WKY_GENESIS_SOLVER_ERROR; }
        fprintf(f, "(set-logic %s)\n", logic);
        emit_decls(f, pvars, pc, "v_");
        emit_decls(f, fvars, fcount, "v_");
        DxNode gn = { .kind = DX_VAR, .name = id_sym, .is_raw_smt = 1, .sort = ret_s };
        DxSubst gsub = { .name = "ret", .expr = &gn };
        fputs("(assert (and ", f);
        dx_emit_smt(f, p_node, "v_", NULL, 0);
        if (err_node) { fputs(" (not ", f); dx_emit_smt(f, err_node, "v_", NULL, 0); fputc(')', f); }
        fputs(" (not ", f);
        dx_emit_smt(f, q_node, "v_", &gsub, 1);
        fputs(")))\n(check-sat)\n", f);
        fclose(f);
        WkyZ3Status zs = wky_z3_check_smt(smt, NULL, 0, err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_ERROR) return WKY_GENESIS_SOLVER_ERROR;
        if (zs == WKY_Z3_UNSAT) {
            snprintf(err_buf, err_cap,
                     "%s: degenerate stub 'identity(%s)' satisfies @ensures(%s) on all valid inputs",
                     fn->name, pvars[pi].name, ens_s);
            return WKY_GENESIS_REJECTED;
        }
        stubs_refuted++;
    }

    const char *mode_label = is_okeq ? "OkEq (err_inputs isolated)"
                           : has_obs ? fn->unique_mod_expr
                                     : "exact (y1 == y2)";
    print_genesis_card(card_out, fn, mode_label, excl_s, err_s,
                       stubs_refuted, multi_stratum_ok, fs);
    return WKY_GENESIS_OK;
}

WkyGenesisStatus wky_genesis_verify_module(Arena *arena,
                                           const MirModule *mod,
                                           const WkyGenesisSpec *spec,
                                           FILE *card_out,
                                           char *err_buf, size_t err_cap) {
    WkyGenesisStatus rs = check_refined_types(arena, mod, spec, err_buf, err_cap);
    if (rs != WKY_GENESIS_OK) return rs;
    for (const MirFunc *fn = mod->funcs; fn; fn = fn->next) {
        if (!fn->assurance.is_boundary) continue;
        WkyGenesisStatus st = verify_genesis_func(arena, mod, fn, spec, card_out, err_buf, err_cap);
        if (st != WKY_GENESIS_OK) return st;
    }
    return WKY_GENESIS_OK;
}
