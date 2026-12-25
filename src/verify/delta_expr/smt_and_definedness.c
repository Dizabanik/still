#include "delta_expr_internal.h"

void dx_emit_smt(FILE *f, const DxNode *n, const char *var_prefix,
                 const DxSubst *substs, uint32_t subst_count) {
    if (!n) { fputs("false", f); return; }
    const char *pfx = var_prefix ? var_prefix : "v_";
    switch (n->kind) {
    case DX_BOOL:
        fputs(n->uval ? "true" : "false", f);
        break;
    case DX_INT: {
        DxSort s = effective_sort(n);
        if (s.kind == DX_SORT_INT)
            fprintf(f, "%llu", (unsigned long long)n->uval);
        else
            fprintf(f, "(_ bv%llu %u)", (unsigned long long)n->uval, s.width);
        break;
    }
    case DX_VAR: {
        if (n->is_raw_smt) {
            fputs(n->name, f);
            break;
        }
        const DxNode *sub = find_subst(n->name, substs, subst_count);
        if (sub) {
            if (n->mir_type && (n->mir_type->kind == MIR_TY_ARRAY ||
                                n->mir_type->kind == MIR_TY_VEC ||
                                n->mir_type->kind == MIR_TY_VIEW_SLICE))
                fputs(sub->name, f);
            else
                dx_emit_smt_as(f, sub, effective_sort(n), var_prefix, NULL, 0);
        } else {
            fprintf(f, "%s%s", pfx, n->name);
        }
        break;
    }
    case DX_INDEX: {
        DxSort idx_s = (n->rhs->sort.kind == DX_SORT_INT)
                           ? (DxSort){ .kind = DX_SORT_INT }
                           : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        const DxNode *arr_sub = NULL;
        if (n->lhs && n->lhs->kind == DX_VAR && !n->lhs->is_raw_smt)
            arr_sub = find_subst(n->lhs->name, substs, subst_count);
        else if (n->lhs && n->lhs->kind == DX_FIELD && n->lhs->flat_sym)
            arr_sub = find_subst(n->lhs->flat_sym, substs, subst_count);
        if (arr_sub && arr_sub->arr_elems && arr_sub->arr_len > 0) {
            if (n->rhs->kind == DX_INT && n->rhs->uval < arr_sub->arr_len) {
                fputs(arr_sub->arr_elems[n->rhs->uval], f);
                break;
            }
            char *ibuf = NULL; size_t isz = 0;
            FILE *imf = open_memstream(&ibuf, &isz);
            dx_emit_smt_as(imf, n->rhs, idx_s, var_prefix, substs, subst_count);
            fclose(imf);
            for (uint64_t k = 0; k + 1 < arr_sub->arr_len; ++k) {
                if (idx_s.kind == DX_SORT_INT)
                    fprintf(f, "(ite (= %s %llu) %s ", ibuf, (unsigned long long)k, arr_sub->arr_elems[k]);
                else
                    fprintf(f, "(ite (= %s (_ bv%llu 64)) %s ", ibuf, (unsigned long long)k, arr_sub->arr_elems[k]);
            }
            fputs(arr_sub->arr_elems[arr_sub->arr_len - 1], f);
            for (uint64_t k = 0; k + 1 < arr_sub->arr_len; ++k) fputc(')', f);
            free(ibuf);
            break;
        }
        fputs("(select ", f);
        dx_emit_smt(f, n->lhs, var_prefix, substs, subst_count);
        fputc(' ', f);
        dx_emit_smt_as(f, n->rhs, idx_s, var_prefix, substs, subst_count);
        fputc(')', f);
        break;
    }
    case DX_FIELD: {
        if (n->flat_sym) {
            const DxNode *sub = find_subst(n->flat_sym, substs, subst_count);
            if (sub) {
                dx_emit_smt_as(f, sub, effective_sort(n), var_prefix, NULL, 0);
                break;
            }
        }
        fprintf(f, "%s%s", pfx, n->flat_sym ? n->flat_sym : "field");
        break;
    }
    case DX_ITE: {
        DxSort s = effective_sort(n);
        fputs("(ite ", f);
        dx_emit_smt(f, n->cond, var_prefix, substs, subst_count);
        fputc(' ', f);
        if (s.kind == DX_SORT_BOOL) dx_emit_smt(f, n->lhs, var_prefix, substs, subst_count);
        else dx_emit_smt_as(f, n->lhs, s, var_prefix, substs, subst_count);
        fputc(' ', f);
        if (s.kind == DX_SORT_BOOL) dx_emit_smt(f, n->rhs, var_prefix, substs, subst_count);
        else dx_emit_smt_as(f, n->rhs, s, var_prefix, substs, subst_count);
        fputc(')', f);
        break;
    }
    case DX_UNOP: {
        DxSort s = effective_sort(n);
        if (n->op == DOP_NOT) {
            fputs("(not ", f);
            dx_emit_smt(f, n->lhs, var_prefix, substs, subst_count);
            fputc(')', f);
        } else if (n->op == DOP_BNOT) {
            fputs("(bvnot ", f);
            dx_emit_smt_as(f, n->lhs, s, var_prefix, substs, subst_count);
            fputc(')', f);
        } else {
            fputs(s.kind == DX_SORT_INT ? "(- " : "(bvneg ", f);
            dx_emit_smt_as(f, n->lhs, s, var_prefix, substs, subst_count);
            fputc(')', f);
        }
        break;
    }
    case DX_BINOP: {
        if (n->op == DOP_OR || n->op == DOP_AND) {
            fprintf(f, "(%s ", n->op == DOP_OR ? "or" : "and");
            dx_emit_smt(f, n->lhs, var_prefix, substs, subst_count);
            fputc(' ', f);
            dx_emit_smt(f, n->rhs, var_prefix, substs, subst_count);
            fputc(')', f);
            break;
        }
        if ((n->op == DOP_EQ || n->op == DOP_NE) &&
            n->lhs->sort.kind == DX_SORT_BOOL && n->rhs->sort.kind == DX_SORT_BOOL) {
            fprintf(f, "(%s ", n->op == DOP_EQ ? "=" : "distinct");
            dx_emit_smt(f, n->lhs, var_prefix, substs, subst_count);
            fputc(' ', f);
            dx_emit_smt(f, n->rhs, var_prefix, substs, subst_count);
            fputc(')', f);
            break;
        }
        DxSort ls = effective_sort(n->lhs), rs = effective_sort(n->rhs);
        DxSort cs = effective_sort(n);
        if (n->op >= DOP_EQ && n->op <= DOP_GE) {
            if (n->lhs->sort.kind == DX_SORT_LIT_INT) cs = rs;
            else if (n->rhs->sort.kind == DX_SORT_LIT_INT) cs = ls;
            else if (ls.kind == DX_SORT_BV && rs.kind == DX_SORT_BV)
                cs = ls.width >= rs.width ? ls : rs;
            else cs = ls;
        }
        int is_int = (cs.kind == DX_SORT_INT);
        int is_sgn = (cs.kind == DX_SORT_BV && cs.is_signed);
        const char *op = "=";
        switch (n->op) {
        case DOP_EQ:   op = "="; break;
        case DOP_NE:   op = "distinct"; break;
        case DOP_LT:   op = is_int ? "<"   : (is_sgn ? "bvslt" : "bvult"); break;
        case DOP_LE:   op = is_int ? "<="  : (is_sgn ? "bvsle" : "bvule"); break;
        case DOP_GT:   op = is_int ? ">"   : (is_sgn ? "bvsgt" : "bvugt"); break;
        case DOP_GE:   op = is_int ? ">="  : (is_sgn ? "bvsge" : "bvuge"); break;
        case DOP_BOR:  op = "bvor"; break;
        case DOP_BXOR: op = "bvxor"; break;
        case DOP_BAND: op = "bvand"; break;
        case DOP_SHL:  op = "bvshl"; break;
        case DOP_SHR:  op = is_sgn ? "bvashr" : "bvlshr"; break;
        case DOP_ADD:  op = is_int ? "+"   : "bvadd"; break;
        case DOP_SUB:  op = is_int ? "-"   : "bvsub"; break;
        case DOP_MUL:  op = is_int ? "*"   : "bvmul"; break;
        case DOP_DIV:  op = is_int ? "div" : (is_sgn ? "bvsdiv" : "bvudiv"); break;
        case DOP_MOD:  op = is_int ? "mod" : (is_sgn ? "bvsrem" : "bvurem"); break;
        default: break;
        }
        fprintf(f, "(%s ", op);
        dx_emit_smt_as(f, n->lhs, cs, var_prefix, substs, subst_count);
        fputc(' ', f);
        dx_emit_smt_as(f, n->rhs, cs, var_prefix, substs, subst_count);
        fputc(')', f);
        break;
    }
    }
}

WkyZ3Status wky_z3_check_smt(const char *smt_source,
                             char *counterexample, size_t ce_cap,
                             char *err_buf, size_t err_cap) {
    char smt_path[] = "/tmp/wky_smt_XXXXXX";
    int fd = mkstemp(smt_path);
    if (fd < 0) {
        snprintf(err_buf, err_cap, "cannot create temp SMT file: %s", strerror(errno));
        return WKY_Z3_ERROR;
    }
    size_t slen = strlen(smt_source);
    size_t written = 0;
    while (written < slen) {
        ssize_t w = write(fd, smt_source + written, slen - written);
        if (w < 0) {
            if (errno == EINTR) continue;
            close(fd);
            unlink(smt_path);
            snprintf(err_buf, err_cap, "failed writing SMT query: %s", strerror(errno));
            return WKY_Z3_ERROR;
        }
        written += (size_t)w;
    }
    close(fd);

    int pipefd[2];
    if (pipe(pipefd) != 0) {
        unlink(smt_path);
        snprintf(err_buf, err_cap, "pipe failed: %s", strerror(errno));
        return WKY_Z3_ERROR;
    }
    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_adddup2(&fa, pipefd[1], STDOUT_FILENO);
    posix_spawn_file_actions_adddup2(&fa, pipefd[1], STDERR_FILENO);
    posix_spawn_file_actions_addclose(&fa, pipefd[0]);
    posix_spawn_file_actions_addclose(&fa, pipefd[1]);
    char *argv[] = { "z3", "-T:10", "-smt2", smt_path, NULL };
    pid_t pid;
    int sr = posix_spawnp(&pid, "z3", &fa, NULL, argv, environ);
    posix_spawn_file_actions_destroy(&fa);
    close(pipefd[1]);
    if (sr != 0) {
        close(pipefd[0]);
        unlink(smt_path);
        snprintf(err_buf, err_cap, "failed to launch z3 SMT solver: %s (fail-closed)", strerror(sr));
        return WKY_Z3_ERROR;
    }
    char out[4096];
    size_t total = 0;
    ssize_t n;
    while (total + 1 < sizeof(out) && (n = read(pipefd[0], out + total, sizeof(out) - 1 - total)) > 0)
        total += (size_t)n;
    out[total] = '\0';
    close(pipefd[0]);
    int status = 0;
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    unlink(smt_path);

    if (!strncmp(out, "unsat", 5) &&
        (out[5] == '\n' || out[5] == '\r' || out[5] == '\0' || out[5] == ' '))
        return WKY_Z3_UNSAT;
    if (!strncmp(out, "sat", 3) &&
        (out[3] == '\n' || out[3] == '\r' || out[3] == '\0' || out[3] == ' ')) {
        if (counterexample && ce_cap) {
            size_t j = 0;
            for (size_t i = 0; i < total && j + 1 < ce_cap; ++i) {
                char ch = (out[i] == '\n' || out[i] == '\r') ? ' ' : out[i];
                if (ch == ' ' && j > 0 && counterexample[j - 1] == ' ') continue;
                counterexample[j++] = ch;
            }
            counterexample[j] = '\0';
        }
        return WKY_Z3_SAT;
    }
    snprintf(err_buf, err_cap, "z3 did not return unsat/sat (fail-closed): %.200s", out);
    return WKY_Z3_ERROR;
}

static char *dx_smt_to_arena(Arena *arena, const DxNode *n, const char *var_prefix,
                             const DxSubst *substs, uint32_t subst_count,
                             const DxSort *as_sort) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return arena_strdup(arena, "false");
    if (as_sort) dx_emit_smt_as(f, n, *as_sort, var_prefix, substs, subst_count);
    else dx_emit_smt(f, n, var_prefix, substs, subst_count);
    fclose(f);
    char *out = arena_strdup(arena, buf ? buf : "false");
    free(buf);
    return out;
}

static char *dx_fmt_arena(Arena *arena, const char *fmt, ...) {
    char stack[512];
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(stack, sizeof(stack), fmt, ap);
    va_end(ap);
    if (n < 0) { va_end(ap2); return arena_strdup(arena, ""); }
    if ((size_t)n < sizeof(stack)) { va_end(ap2); return arena_strdup(arena, stack); }
    char *buf = arena_alloc(arena, (size_t)n + 1);
    vsnprintf(buf, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    return buf;
}

static void dx_push_def(Arena *arena, DxDefinedOb **arr, uint32_t *cnt, uint32_t *cap,
                        const char *pred, const char *kind, const char *desc, const char *guard) {
    const char *eff_g = (guard && guard[0]) ? guard : "true";
    for (uint32_t i = 0; i < *cnt; ++i) {
        if (!strcmp((*arr)[i].smt_pred, pred) && !strcmp((*arr)[i].guard_smt, eff_g) &&
            !strcmp((*arr)[i].kind, kind))
            return;
    }
    if (*cnt == *cap) {
        uint32_t nc = *cap ? *cap * 2 : 8;
        DxDefinedOb *g = arena_alloc(arena, sizeof(*g) * nc);
        if (*cnt) memcpy(g, *arr, sizeof(*g) * (*cnt));
        *arr = g;
        *cap = nc;
    }
    (*arr)[(*cnt)++] = (DxDefinedOb){
        .smt_pred = pred, .kind = kind, .desc = desc,
        .guard_smt = eff_g
    };
}

static void dx_walk_definedness(Arena *arena, const DxNode *n,
                                const char *var_prefix,
                                const DxSubst *substs, uint32_t subst_count,
                                const char *guard,
                                DxDefinedOb **arr, uint32_t *cnt, uint32_t *cap) {
    if (!n) return;
    if (n->kind == DX_ITE) {
        dx_walk_definedness(arena, n->cond, var_prefix, substs, subst_count, guard, arr, cnt, cap);
        char *cs = dx_smt_to_arena(arena, n->cond, var_prefix, substs, subst_count, NULL);
        char *tg = (!strcmp(guard, "true")) ? cs : dx_fmt_arena(arena, "(and %s %s)", guard, cs);
        char *ncs = dx_fmt_arena(arena, "(not %s)", cs);
        char *eg = (!strcmp(guard, "true")) ? ncs : dx_fmt_arena(arena, "(and %s %s)", guard, ncs);
        dx_walk_definedness(arena, n->lhs, var_prefix, substs, subst_count, tg, arr, cnt, cap);
        dx_walk_definedness(arena, n->rhs, var_prefix, substs, subst_count, eg, arr, cnt, cap);
        return;
    }
    if (n->kind == DX_BINOP && n->op == DOP_AND) {
        dx_walk_definedness(arena, n->lhs, var_prefix, substs, subst_count, guard, arr, cnt, cap);
        char *ls = dx_smt_to_arena(arena, n->lhs, var_prefix, substs, subst_count, NULL);
        char *rg = (!strcmp(guard, "true")) ? ls : dx_fmt_arena(arena, "(and %s %s)", guard, ls);
        dx_walk_definedness(arena, n->rhs, var_prefix, substs, subst_count, rg, arr, cnt, cap);
        return;
    }
    if (n->kind == DX_BINOP && n->op == DOP_OR) {
        dx_walk_definedness(arena, n->lhs, var_prefix, substs, subst_count, guard, arr, cnt, cap);
        char *ls = dx_smt_to_arena(arena, n->lhs, var_prefix, substs, subst_count, NULL);
        char *n_ls = dx_fmt_arena(arena, "(not %s)", ls);
        char *rg = (!strcmp(guard, "true")) ? n_ls : dx_fmt_arena(arena, "(and %s %s)", guard, n_ls);
        dx_walk_definedness(arena, n->rhs, var_prefix, substs, subst_count, rg, arr, cnt, cap);
        return;
    }
    if (n->lhs) dx_walk_definedness(arena, n->lhs, var_prefix, substs, subst_count, guard, arr, cnt, cap);
    if (n->rhs) dx_walk_definedness(arena, n->rhs, var_prefix, substs, subst_count, guard, arr, cnt, cap);

    if (n->kind == DX_BINOP && (n->op == DOP_DIV || n->op == DOP_MOD)) {
        DxSort cs = effective_sort(n);
        if (cs.kind == DX_SORT_INT) {
            char *rs = dx_smt_to_arena(arena, n->rhs, var_prefix, substs, subst_count, &cs);
            dx_push_def(arena, arr, cnt, cap,
                        dx_fmt_arena(arena, "(distinct %s 0)", rs),
                        "div0", "division/modulo divisor in specification may be zero", guard);
        } else if (cs.kind == DX_SORT_BV) {
            uint32_t w = cs.width ? cs.width : 64u;
            char *rs = dx_smt_to_arena(arena, n->rhs, var_prefix, substs, subst_count, &cs);
            dx_push_def(arena, arr, cnt, cap,
                        dx_fmt_arena(arena, "(distinct %s (_ bv0 %u))", rs, w),
                        "div0", "division/modulo divisor in specification may be zero", guard);
            if (cs.is_signed) {
                char *ls = dx_smt_to_arena(arena, n->lhs, var_prefix, substs, subst_count, &cs);
                uint64_t imin = (w >= 64u) ? (1ULL << 63) : (1ULL << (w - 1u));
                uint64_t neg1 = (w >= 64u) ? ~0ULL : ((1ULL << w) - 1ULL);
                dx_push_def(arena, arr, cnt, cap,
                            dx_fmt_arena(arena, "(not (and (= %s (_ bv%llu %u)) (= %s (_ bv%llu %u))))",
                                         ls, (unsigned long long)imin, w,
                                         rs, (unsigned long long)neg1, w),
                            "div0", "signed INT_MIN / -1 or INT_MIN % -1 in specification may overflow", guard);
            }
        }
    } else if (n->kind == DX_BINOP && (n->op == DOP_SHL || n->op == DOP_SHR)) {
        DxSort ls = effective_sort(n->lhs);
        DxSort rs = effective_sort(n->rhs);
        uint32_t w = (ls.kind == DX_SORT_BV && ls.width) ? ls.width : 64u;
        if (rs.kind == DX_SORT_INT) {
            char *rs_s = dx_smt_to_arena(arena, n->rhs, var_prefix, substs, subst_count, &rs);
            dx_push_def(arena, arr, cnt, cap,
                        dx_fmt_arena(arena, "(and (<= 0 %s) (< %s %u))", rs_s, rs_s, w),
                        "shift", "shift count in specification may be out of range", guard);
        } else if (rs.kind == DX_SORT_BV) {
            uint32_t rw = rs.width ? rs.width : 64u;
            DxSort target = (ls.kind == DX_SORT_BV && ls.width > rw) ? ls : rs;
            uint32_t tw = target.width ? target.width : 64u;
            char *rs_s = dx_smt_to_arena(arena, n->rhs, var_prefix, substs, subst_count, &target);
            dx_push_def(arena, arr, cnt, cap,
                        dx_fmt_arena(arena, "(bvult %s (_ bv%u %u))", rs_s, w, tw),
                        "shift", "shift count in specification may be >= bit width", guard);
        }
    } else if (n->kind == DX_INDEX) {
        if (n->lhs && n->lhs->mir_type &&
            n->lhs->mir_type->kind == MIR_TY_ARRAY && n->lhs->mir_type->array_len > 0) {
            uint64_t len = n->lhs->mir_type->array_len;
            DxSort is = effective_sort(n->rhs);
            if (is.kind == DX_SORT_INT) {
                char *is_s = dx_smt_to_arena(arena, n->rhs, var_prefix, substs, subst_count, &is);
                dx_push_def(arena, arr, cnt, cap,
                            dx_fmt_arena(arena, "(and (<= 0 %s) (< %s %llu))",
                                         is_s, is_s, (unsigned long long)len),
                            "bounds", "array index in specification may be out of bounds", guard);
            } else {
                DxSort idx64 = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                char *is_s = dx_smt_to_arena(arena, n->rhs, var_prefix, substs, subst_count, &idx64);
                dx_push_def(arena, arr, cnt, cap,
                            dx_fmt_arena(arena, "(bvult %s (_ bv%llu 64))",
                                         is_s, (unsigned long long)len),
                            "bounds", "array index in specification may be out of bounds", guard);
            }
        }
    }
}

int dx_collect_definedness(Arena *arena, const DxNode *n,
                           const char *var_prefix,
                           const DxSubst *substs, uint32_t subst_count,
                           const char *guard_smt,
                           DxDefinedOb **obs_out, uint32_t *count_out) {
    DxDefinedOb *arr = NULL;
    uint32_t cnt = 0, cap = 0;
    dx_walk_definedness(arena, n, var_prefix, substs, subst_count,
                        (guard_smt && guard_smt[0]) ? guard_smt : "true",
                        &arr, &cnt, &cap);
    if (obs_out) *obs_out = arr;
    if (count_out) *count_out = cnt;
    return 1;
}

int dx_compile_func_contracts(Arena *arena, const MirModule *mod, MirFunc *fn,
                              int force_math_int, char *err_buf, size_t err_cap) {
    if (!fn) return 1;
    int mode = force_math_int ? 1 : 0;
    if (fn->contracts_ast_mode == mode) return 1;
    uint32_t pc = fn->param_count;
    DxVar *pvars = pc ? arena_alloc(arena, sizeof(*pvars) * pc) : NULL;
    uint32_t dx_pc = 0;
    for (uint32_t i = 0; i < pc; ++i) {
        DxSort s;
        if (!dx_sort_from_mir_type(fn->params[i].type, force_math_int, &s)) continue;
        pvars[dx_pc++] = (DxVar){
            .name = fn->params[i].name,
            .sort = s,
            .mir_type = fn->params[i].type,
            .is_mut_param = (fn->params[i].mode == MIR_MODE_MUT || fn->params[i].mode == MIR_MODE_OUT)
        };
    }
    DxSort ret_sort = force_math_int
                          ? (DxSort){ .kind = DX_SORT_INT }
                          : (DxSort){ .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    if (fn->ret_type && fn->ret_type->kind != MIR_TY_VOID)
        (void)dx_sort_from_mir_type(fn->ret_type, force_math_int, &ret_sort);
    DxVar *qvars = arena_alloc(arena, sizeof(*qvars) * (dx_pc + 1u));
    if (dx_pc) memcpy(qvars, pvars, sizeof(*qvars) * dx_pc);
    qvars[dx_pc] = (DxVar){ .name = "ret", .sort = ret_sort, .mir_type = fn->ret_type };

    DxNode *req_n = NULL, *ens_n = NULL, *ok_n = NULL, *err_n = NULL;
    int esc = 0;
    int v2 = fn->assurance.is_contract_v2;
    if (fn->requires_expr && fn->requires_expr[0] &&
        !dx_parse_and_check_v2(arena, mod, fn->requires_expr, pvars, dx_pc,
                               force_math_int, 0, 1, 0, &req_n, NULL, &esc, err_buf, err_cap))
        return 0;
    if (fn->ensures_expr && fn->ensures_expr[0] &&
        !dx_parse_and_check_v2(arena, mod, fn->ensures_expr, qvars, dx_pc + 1u,
                               force_math_int, 0, 1, v2, &ens_n, NULL, &esc, err_buf, err_cap))
        return 0;
    if (fn->ensures_ok_expr && fn->ensures_ok_expr[0] &&
        !dx_parse_and_check_v2(arena, mod, fn->ensures_ok_expr, qvars, dx_pc + 1u,
                               force_math_int, 0, 1, v2, &ok_n, NULL, &esc, err_buf, err_cap))
        return 0;
    if (fn->ensures_err_expr && fn->ensures_err_expr[0] &&
        !dx_parse_and_check_v2(arena, mod, fn->ensures_err_expr, qvars, dx_pc + 1u,
                               force_math_int, 0, 1, v2, &err_n, NULL, &esc, err_buf, err_cap))
        return 0;
    fn->req_ast = req_n;
    fn->ens_ast = ens_n;
    fn->ens_ok_ast = ok_n;
    fn->ens_err_ast = err_n;
    fn->contracts_ast_mode = mode;
    return 1;
}
