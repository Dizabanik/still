#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/delta_check.h"
#include "still/driver.h"
#include <ctype.h>
#include <errno.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;

/* --- Strict 20-node Primitive Delta DSL AST --- */
typedef enum {
    DX_BOOL = 0,
    DX_INT,
    DX_VAR,
    DX_FIELD,
    DX_UNOP,
    DX_BINOP
} DxKind;

typedef enum {
    DOP_NOT = 0, DOP_BNOT, DOP_NEG,
    DOP_OR, DOP_AND,
    DOP_EQ, DOP_NE, DOP_LT, DOP_LE, DOP_GT, DOP_GE,
    DOP_BOR, DOP_BXOR, DOP_BAND,
    DOP_SHL, DOP_SHR,
    DOP_ADD, DOP_SUB, DOP_MUL, DOP_DIV, DOP_MOD
} DxOp;

typedef struct DxNode {
    DxKind kind;
    DxOp op;
    uint64_t uval;
    const char *name;
    const char *field;
    struct DxNode *lhs;
    struct DxNode *rhs;
} DxNode;

typedef struct {
    Arena *arena;
    const char *p;
    uint32_t nodes;
    const char *const *allowed_vars;
    uint32_t allowed_count;
    int allow_ret;
    int is_bool_ctx;
    char err[256];
    int failed;
} DxParser;

static void dx_fail(DxParser *dp, const char *msg) {
    if (!dp->failed) {
        dp->failed = 1;
        snprintf(dp->err, sizeof(dp->err), "%s", msg);
    }
}

static void dx_skip_ws(DxParser *dp) {
    while (*dp->p && isspace((unsigned char)*dp->p)) dp->p++;
}

static int dx_match(DxParser *dp, const char *tok) {
    dx_skip_ws(dp);
    size_t n = strlen(tok);
    if (!strncmp(dp->p, tok, n)) {
        if (n == 1 && (tok[0] == '&' || tok[0] == '|' || tok[0] == '<' || tok[0] == '>' || tok[0] == '=' || tok[0] == '!')) {
            char nx = dp->p[1];
            if ((tok[0] == '&' && nx == '&') || (tok[0] == '|' && nx == '|') ||
                (tok[0] == '<' && (nx == '=' || nx == '<')) ||
                (tok[0] == '>' && (nx == '=' || nx == '>')) ||
                ((tok[0] == '=' || tok[0] == '!') && nx == '='))
                return 0;
        }
        dp->p += n;
        return 1;
    }
    return 0;
}

static DxNode *dx_new(DxParser *dp, DxKind k) {
    dp->nodes++;
    DxNode *n = arena_alloc(dp->arena, sizeof(*n));
    memset(n, 0, sizeof(*n));
    n->kind = k;
    return n;
}

static int var_allowed(const DxParser *dp, const char *name) {
    if (dp->allow_ret && !strcmp(name, "ret")) return 1;
    for (uint32_t i = 0; i < dp->allowed_count; ++i) {
        if (!strcmp(dp->allowed_vars[i], name)) return 1;
    }
    return 0;
}

static DxNode *dx_parse_or(DxParser *dp);

static DxNode *dx_parse_primary(DxParser *dp) {
    dx_skip_ws(dp);
    if (dp->failed) return NULL;
    if (*dp->p == '(') {
        dp->p++;
        DxNode *e = dx_parse_or(dp);
        dx_skip_ws(dp);
        if (*dp->p != ')') { dx_fail(dp, "expected ')'"); return NULL; }
        dp->p++;
        return e;
    }
    if (isdigit((unsigned char)*dp->p)) {
        char *end = NULL;
        unsigned long long v = strtoull(dp->p, &end, 0);
        if (end == dp->p) { dx_fail(dp, "invalid integer literal"); return NULL; }
        dp->p = end;
        DxNode *n = dx_new(dp, DX_INT);
        n->uval = v;
        return n;
    }
    if (isalpha((unsigned char)*dp->p) || *dp->p == '_') {
        const char *start = dp->p;
        while (isalnum((unsigned char)*dp->p) || *dp->p == '_') dp->p++;
        size_t len = (size_t)(dp->p - start);
        char *ident = arena_alloc(dp->arena, len + 1);
        memcpy(ident, start, len);
        ident[len] = '\0';
        dx_skip_ws(dp);
        if (*dp->p == '(') {
            dx_fail(dp, "calls to helpers, P_old, or P_new are forbidden in the Primitive Delta DSL");
            return NULL;
        }
        if (!strcmp(ident, "true") || !strcmp(ident, "false")) {
            DxNode *n = dx_new(dp, DX_BOOL);
            n->uval = (!strcmp(ident, "true")) ? 1 : 0;
            return n;
        }
        if (!var_allowed(dp, ident)) {
            char msg[256];
            snprintf(msg, sizeof(msg), "identifier '%s' is not a parameter of this boundary", ident);
            dx_fail(dp, msg);
            return NULL;
        }
        DxNode *n = dx_new(dp, DX_VAR);
        n->name = ident;
        while (dx_match(dp, ".")) {
            dx_skip_ws(dp);
            const char *fs = dp->p;
            while (isalnum((unsigned char)*dp->p) || *dp->p == '_') dp->p++;
            size_t fl = (size_t)(dp->p - fs);
            if (!fl) { dx_fail(dp, "expected field name after '.'"); return NULL; }
            char *fn = arena_alloc(dp->arena, fl + 1);
            memcpy(fn, fs, fl);
            fn[fl] = '\0';
            DxNode *proj = dx_new(dp, DX_FIELD);
            proj->lhs = n;
            proj->field = fn;
            n = proj;
        }
        return n;
    }
    dx_fail(dp, "unexpected token in contract/delta expression");
    return NULL;
}

static DxNode *dx_parse_unary(DxParser *dp) {
    if (dx_match(dp, "!")) {
        DxNode *n = dx_new(dp, DX_UNOP); n->op = DOP_NOT; n->lhs = dx_parse_unary(dp); return n;
    }
    if (dx_match(dp, "~")) {
        DxNode *n = dx_new(dp, DX_UNOP); n->op = DOP_BNOT; n->lhs = dx_parse_unary(dp); return n;
    }
    if (dx_match(dp, "-")) {
        DxNode *n = dx_new(dp, DX_UNOP); n->op = DOP_NEG; n->lhs = dx_parse_unary(dp); return n;
    }
    return dx_parse_primary(dp);
}

static DxNode *dx_parse_mul(DxParser *dp) {
    DxNode *l = dx_parse_unary(dp);
    for (;;) {
        DxOp op;
        if (dx_match(dp, "*")) op = DOP_MUL;
        else if (dx_match(dp, "/")) op = DOP_DIV;
        else if (dx_match(dp, "%")) op = DOP_MOD;
        else break;
        DxNode *n = dx_new(dp, DX_BINOP); n->op = op; n->lhs = l; n->rhs = dx_parse_unary(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_add(DxParser *dp) {
    DxNode *l = dx_parse_mul(dp);
    for (;;) {
        DxOp op;
        if (dx_match(dp, "+")) op = DOP_ADD;
        else if (dx_match(dp, "-")) op = DOP_SUB;
        else break;
        DxNode *n = dx_new(dp, DX_BINOP); n->op = op; n->lhs = l; n->rhs = dx_parse_mul(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_shift(DxParser *dp) {
    DxNode *l = dx_parse_add(dp);
    for (;;) {
        DxOp op;
        if (dx_match(dp, "<<")) op = DOP_SHL;
        else if (dx_match(dp, ">>")) op = DOP_SHR;
        else break;
        DxNode *n = dx_new(dp, DX_BINOP); n->op = op; n->lhs = l; n->rhs = dx_parse_add(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_band(DxParser *dp) {
    DxNode *l = dx_parse_shift(dp);
    while (dx_match(dp, "&")) {
        DxNode *n = dx_new(dp, DX_BINOP); n->op = DOP_BAND; n->lhs = l; n->rhs = dx_parse_shift(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_bxor(DxParser *dp) {
    DxNode *l = dx_parse_band(dp);
    while (dx_match(dp, "^")) {
        DxNode *n = dx_new(dp, DX_BINOP); n->op = DOP_BXOR; n->lhs = l; n->rhs = dx_parse_band(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_bor(DxParser *dp) {
    DxNode *l = dx_parse_bxor(dp);
    while (dx_match(dp, "|")) {
        DxNode *n = dx_new(dp, DX_BINOP); n->op = DOP_BOR; n->lhs = l; n->rhs = dx_parse_bxor(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_cmp(DxParser *dp) {
    DxNode *l = dx_parse_bor(dp);
    for (;;) {
        DxOp op;
        if (dx_match(dp, "==")) op = DOP_EQ;
        else if (dx_match(dp, "!=")) op = DOP_NE;
        else if (dx_match(dp, "<=")) op = DOP_LE;
        else if (dx_match(dp, ">=")) op = DOP_GE;
        else if (dx_match(dp, "<")) op = DOP_LT;
        else if (dx_match(dp, ">")) op = DOP_GT;
        else break;
        DxNode *n = dx_new(dp, DX_BINOP); n->op = op; n->lhs = l; n->rhs = dx_parse_bor(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_and(DxParser *dp) {
    DxNode *l = dx_parse_cmp(dp);
    while (dx_match(dp, "&&")) {
        DxNode *n = dx_new(dp, DX_BINOP); n->op = DOP_AND; n->lhs = l; n->rhs = dx_parse_cmp(dp); l = n;
    }
    return l;
}

static DxNode *dx_parse_or(DxParser *dp) {
    DxNode *l = dx_parse_and(dp);
    while (dx_match(dp, "||")) {
        DxNode *n = dx_new(dp, DX_BINOP); n->op = DOP_OR; n->lhs = l; n->rhs = dx_parse_and(dp); l = n;
    }
    return l;
}

static int dx_is_bool_expr(const DxNode *n) {
    if (!n) return 0;
    if (n->kind == DX_BOOL) return 1;
    if (n->kind == DX_UNOP && n->op == DOP_NOT) return 1;
    if (n->kind == DX_BINOP) {
        return n->op == DOP_OR || n->op == DOP_AND ||
               (n->op >= DOP_EQ && n->op <= DOP_GE);
    }
    return 0;
}

static void emit_smt_expr(FILE *f, const DxNode *n) {
    if (!n) { fputs("false", f); return; }
    switch (n->kind) {
    case DX_BOOL:
        fputs(n->uval ? "true" : "false", f);
        break;
    case DX_INT:
        fprintf(f, "(_ bv%llu 64)", (unsigned long long)n->uval);
        break;
    case DX_VAR:
        fprintf(f, "v_%s", n->name);
        break;
    case DX_FIELD:
        fprintf(f, "v_");
        {
            /* Flatten a.b into deterministic symbol name v_a__b */
            const DxNode *cur = n;
            const char *parts[16];
            int pc = 0;
            while (cur->kind == DX_FIELD && pc < 16) { parts[pc++] = cur->field; cur = cur->lhs; }
            if (cur->kind == DX_VAR) fputs(cur->name, f);
            for (int i = pc - 1; i >= 0; --i) fprintf(f, "__%s", parts[i]);
        }
        break;
    case DX_UNOP:
        if (n->op == DOP_NOT) { fputs("(not ", f); emit_smt_expr(f, n->lhs); fputc(')', f); }
        else if (n->op == DOP_BNOT) { fputs("(bvnot ", f); emit_smt_expr(f, n->lhs); fputc(')', f); }
        else { fputs("(bvneg ", f); emit_smt_expr(f, n->lhs); fputc(')', f); }
        break;
    case DX_BINOP: {
        const char *op = NULL;
        switch (n->op) {
        case DOP_OR:   op = "or"; break;
        case DOP_AND:  op = "and"; break;
        case DOP_EQ:   op = "="; break;
        case DOP_NE:   op = "distinct"; break;
        case DOP_LT:   op = "bvult"; break;
        case DOP_LE:   op = "bvule"; break;
        case DOP_GT:   op = "bvugt"; break;
        case DOP_GE:   op = "bvuge"; break;
        case DOP_BOR:  op = "bvor"; break;
        case DOP_BXOR: op = "bvxor"; break;
        case DOP_BAND: op = "bvand"; break;
        case DOP_SHL:  op = "bvshl"; break;
        case DOP_SHR:  op = "bvlshr"; break;
        case DOP_ADD:  op = "bvadd"; break;
        case DOP_SUB:  op = "bvsub"; break;
        case DOP_MUL:  op = "bvmul"; break;
        case DOP_DIV:  op = "bvudiv"; break;
        case DOP_MOD:  op = "bvurem"; break;
        default:       op = "="; break;
        }
        fprintf(f, "(%s ", op);
        emit_smt_expr(f, n->lhs);
        fputc(' ', f);
        emit_smt_expr(f, n->rhs);
        fputc(')', f);
        break;
    }
    }
}

static void collect_field_syms(Arena *arena, const DxNode *n,
                               const char **syms, uint32_t *count, uint32_t max) {
    if (!n) return;
    if (n->kind == DX_FIELD) {
        char buf[256];
        size_t pos = 0;
        const DxNode *cur = n;
        const char *parts[16];
        int pc = 0;
        while (cur->kind == DX_FIELD && pc < 16) { parts[pc++] = cur->field; cur = cur->lhs; }
        if (cur->kind == DX_VAR) pos += (size_t)snprintf(buf + pos, sizeof(buf) - pos, "%s", cur->name);
        for (int i = pc - 1; i >= 0 && pos + 2 < sizeof(buf); --i)
            pos += (size_t)snprintf(buf + pos, sizeof(buf) - pos, "__%s", parts[i]);
        for (uint32_t i = 0; i < *count; ++i)
            if (!strcmp(syms[i], buf)) return;
        if (*count < max) syms[(*count)++] = arena_strdup(arena, buf);
        return;
    }
    collect_field_syms(arena, n->lhs, syms, count, max);
    collect_field_syms(arena, n->rhs, syms, count, max);
}

static WkyDeltaStatus run_z3_equiv(Arena *arena,
                                   const char *const *param_names, uint32_t param_count,
                                   int allow_ret,
                                   const DxNode *expected_lhs_a, const DxNode *expected_lhs_b,
                                   const DxNode *expected_lhs_c, const DxNode *expected_lhs_d,
                                   int is_relax,
                                   const DxNode *delta_node,
                                   char *counterexample, size_t ce_cap,
                                   char *err_buf, size_t err_cap) {
    char smt_path[] = "/tmp/wky_delta_XXXXXX";
    int fd = mkstemp(smt_path);
    if (fd < 0) {
        snprintf(err_buf, err_cap, "cannot create temp SMT file: %s", strerror(errno));
        return WKY_DELTA_SOLVER_ERROR;
    }
    FILE *f = fdopen(fd, "w");
    if (!f) { close(fd); unlink(smt_path); return WKY_DELTA_SOLVER_ERROR; }

    fputs("(set-logic QF_BV)\n", f);
    for (uint32_t i = 0; i < param_count; ++i)
        fprintf(f, "(declare-const v_%s (_ BitVec 64))\n", param_names[i]);
    if (allow_ret)
        fputs("(declare-const v_ret (_ BitVec 64))\n", f);
    const char *fsyms[64];
    uint32_t fcount = 0;
    collect_field_syms(arena, expected_lhs_a, fsyms, &fcount, 64);
    collect_field_syms(arena, expected_lhs_b, fsyms, &fcount, 64);
    collect_field_syms(arena, expected_lhs_c, fsyms, &fcount, 64);
    collect_field_syms(arena, expected_lhs_d, fsyms, &fcount, 64);
    collect_field_syms(arena, delta_node, fsyms, &fcount, 64);
    for (uint32_t i = 0; i < fcount; ++i)
        fprintf(f, "(declare-const v_%s (_ BitVec 64))\n", fsyms[i]);

    fputs("(define-fun actual_delta () Bool ", f);
    if (!is_relax) {
        /* P_old && !P_new */
        fputs("(and ", f);
        emit_smt_expr(f, expected_lhs_a);
        fputs(" (not ", f);
        emit_smt_expr(f, expected_lhs_b);
        fputs("))", f);
    } else {
        /* P_old && P_new && Q_new && !Q_old */
        fputs("(and ", f);
        emit_smt_expr(f, expected_lhs_a);
        fputc(' ', f);
        emit_smt_expr(f, expected_lhs_b);
        fputc(' ', f);
        emit_smt_expr(f, expected_lhs_c);
        fputs(" (not ", f);
        emit_smt_expr(f, expected_lhs_d);
        fputs("))", f);
    }
    fputs(")\n(define-fun claimed_delta () Bool ", f);
    emit_smt_expr(f, delta_node);
    fputs(")\n(assert (not (= claimed_delta actual_delta)))\n(check-sat)\n(get-model)\n", f);
    fclose(f);

    int pipefd[2];
    if (pipe(pipefd) != 0) { unlink(smt_path); return WKY_DELTA_SOLVER_ERROR; }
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
        return WKY_DELTA_SOLVER_ERROR;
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
        return WKY_DELTA_OK;
    if (!strncmp(out, "sat", 3) &&
        (out[3] == '\n' || out[3] == '\r' || out[3] == '\0' || out[3] == ' ')) {
        if (counterexample && ce_cap) {
            /* Compact single-line model summary for diagnostic output. */
            size_t j = 0;
            for (size_t i = 0; i < total && j + 1 < ce_cap; ++i) {
                char ch = out[i] == '\n' ? ' ' : out[i];
                if (ch == ' ' && j > 0 && counterexample[j - 1] == ' ') continue;
                counterexample[j++] = ch;
            }
            counterexample[j] = '\0';
        }
        return WKY_DELTA_REJECTED;
    }
    snprintf(err_buf, err_cap, "z3 did not return unsat/sat (fail-closed): %.200s", out);
    return WKY_DELTA_SOLVER_ERROR;
}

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
        char *hash = strstr(line, "//");
        if (hash) *hash = '\0';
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
        } else if (!strcmp(key, "drop_inputs")) {
            if (!parse_lambda_or_expr(arena, val, out->drop_params, &out->drop_param_count, &out->drop_expr)) {
                snprintf(err_buf, err_cap, "malformed drop_inputs clause");
                ok = 0;
            }
        } else if (!strcmp(key, "relax_outputs")) {
            if (!parse_lambda_or_expr(arena, val, out->relax_params, &out->relax_param_count, &out->relax_expr)) {
                snprintf(err_buf, err_cap, "malformed relax_outputs clause");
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

static DxNode *parse_checked_expr(Arena *arena, const char *expr,
                                  const char *const *vars, uint32_t vcount,
                                  int allow_ret, int enforce_cap,
                                  WkyDeltaStatus *status_out,
                                  char *err_buf, size_t err_cap) {
    DxParser dp = {
        .arena = arena, .p = expr,
        .allowed_vars = vars, .allowed_count = vcount,
        .allow_ret = allow_ret
    };
    DxNode *n = dx_parse_or(&dp);
    dx_skip_ws(&dp);
    if (!dp.failed && *dp.p != '\0') dx_fail(&dp, "trailing tokens in expression");
    if (dp.failed) {
        snprintf(err_buf, err_cap, "%s", dp.err);
        *status_out = WKY_DELTA_REJECTED;
        return NULL;
    }
    if (!dx_is_bool_expr(n)) {
        snprintf(err_buf, err_cap, "contract/delta expression must be boolean");
        *status_out = WKY_DELTA_REJECTED;
        return NULL;
    }
    if (enforce_cap && dp.nodes > WKY_DELTA_MAX_NODES) {
        snprintf(err_buf, err_cap,
                 "FULL_SPEC_REWRITE_AUDIT: delta expression uses %u nodes (cap is %u)",
                 dp.nodes, WKY_DELTA_MAX_NODES);
        *status_out = WKY_DELTA_ESCALATE_AUDIT;
        return NULL;
    }
    *status_out = WKY_DELTA_OK;
    return n;
}

static int from_deps_equal(const MirFunc *a, const MirFunc *b) {
    if (a->has_explicit_from != b->has_explicit_from ||
        a->from_dep_count != b->from_dep_count) return 0;
    for (uint32_t i = 0; i < a->from_dep_count; ++i) {
        if (a->from_deps[i].param_index != b->from_deps[i].param_index ||
            a->from_deps[i].ret_slot != b->from_deps[i].ret_slot) return 0;
    }
    return 1;
}

static int holds_deps_equal(const MirFunc *a, const MirFunc *b) {
    if (a->holds_dep_count != b->holds_dep_count) return 0;
    for (uint32_t i = 0; i < a->holds_dep_count; ++i) {
        if (a->holds_deps[i].dst_param != b->holds_deps[i].dst_param ||
            a->holds_deps[i].src_param != b->holds_deps[i].src_param ||
            a->holds_deps[i].dst_slot != b->holds_deps[i].dst_slot) return 0;
    }
    return 1;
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
    if (oa->is_fallible_alloc && !na->is_fallible_alloc) ADD_ISSUE("dropped @fallible_alloc; ");
    if (oa->is_strong_fault_rollback && !na->is_strong_fault_rollback) ADD_ISSUE("dropped @strong_fault_rollback; ");
    if (oa->is_pure && !na->is_pure) ADD_ISSUE("dropped @effects(pure); ");
    if ((na->effect_mask & ~oa->effect_mask) != 0)
        ADD_ISSUE("widened @effects (0x%x -> 0x%x); ", oa->effect_mask, na->effect_mask);
    if (!oa->is_draft && na->is_draft) ADD_ISSUE("added @draft; ");
    if (!oa->is_abort_on_oom && na->is_abort_on_oom) ADD_ISSUE("added @abort_on_oom; ");
    if (na->space_c1 > oa->space_c1 || na->space_c2 > oa->space_c2 || na->space_c0 > oa->space_c0)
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
    #undef ADD_ISSUE
}

static void print_delta_card(FILE *out, const char *anchor_label, const MirFunc *fn,
                             const char *drop_text, const char *relax_text,
                             const char *assurance_issues, int weakened) {
    if (!out) return;
    fprintf(out, "╔══════════════════════════════════════════════════════════════════════╗\n");
    fprintf(out, "║ WHISKY BOUNDARY DELTA CARD  (Proved Exact by Z3 SMT)                 ║\n");
    fprintf(out, "╠══════════════════════════════════════════════════════════════════════╣\n");
    fprintf(out, "║ Function:   %-56s ║\n", fn->name);
    fprintf(out, "║ Anchor:     %-56s ║\n", anchor_label);
    fprintf(out, "║                                                                      ║\n");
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

WkyDeltaStatus wky_delta_verify_anchor(Arena *arena,
                                       const char *anchor_label,
                                       const MirModule *anchor_mod,
                                       const MirModule *new_mod,
                                       const WkyDeltaSpec *delta,
                                       FILE *card_out,
                                       char *err_buf, size_t err_cap) {
    WkyDeltaStatus overall = WKY_DELTA_OK;
    for (const MirFunc *old_f = anchor_mod->funcs; old_f; old_f = old_f->next) {
        if (!old_f->is_pub && !old_f->assurance.is_boundary) continue;
        const MirFunc *new_f = mir_find_func(new_mod, old_f->name);
        if (!new_f) {
            snprintf(err_buf, err_cap, "[%s] exported boundary '%s' was removed", anchor_label, old_f->name);
            return WKY_DELTA_REJECTED;
        }
        char oh[65], nh[65];
        mir_hash_func(anchor_mod, old_f, oh);
        mir_hash_func(new_mod, new_f, nh);
        if (!strcmp(oh, nh)) continue; /* 0 ms untouched boundary fast path */

        /* 1. Check Assurance Tuple & origin contract weakening. */
        char issues[512] = "";
        int weakened = 0;
        check_assurance_diff(anchor_mod, old_f, new_mod, new_f, issues, sizeof(issues), &weakened);

        /* 2. Check parameter list match (API refactor requires embed/project). */
        if (old_f->param_count != new_f->param_count) {
            snprintf(err_buf, err_cap,
                     "[%s] %s: parameter count changed (%u -> %u); API refactors require embed/project refinement",
                     anchor_label, old_f->name, old_f->param_count, new_f->param_count);
            return WKY_DELTA_REJECTED;
        }
        const char *pnames[16];
        uint32_t pc = old_f->param_count < 16 ? old_f->param_count : 16;
        for (uint32_t i = 0; i < pc; ++i) {
            pnames[i] = old_f->params[i].name;
            if (strcmp(old_f->params[i].name, new_f->params[i].name) != 0) {
                snprintf(err_buf, err_cap,
                         "[%s] %s: parameter %u renamed (%s -> %s); API refactors require embed/project refinement",
                         anchor_label, old_f->name, i, old_f->params[i].name, new_f->params[i].name);
                return WKY_DELTA_REJECTED;
            }
        }

        const char *p_old_s = old_f->requires_expr ? old_f->requires_expr : "true";
        const char *p_new_s = new_f->requires_expr ? new_f->requires_expr : "true";
        const char *q_old_s = old_f->ensures_expr ? old_f->ensures_expr : "true";
        const char *q_new_s = new_f->ensures_expr ? new_f->ensures_expr : "true";

        int matches_delta = delta && (!delta->func_name || !strcmp(delta->func_name, old_f->name));
        const char *drop_s = (matches_delta && delta->drop_expr) ? delta->drop_expr : "false";
        const char *relax_s = (matches_delta && delta->relax_expr) ? delta->relax_expr : "false";

        WkyDeltaStatus st = WKY_DELTA_OK;
        DxNode *p_old = parse_checked_expr(arena, p_old_s, pnames, pc, 0, 0, &st, err_buf, err_cap);
        if (!p_old) return st;
        DxNode *p_new = parse_checked_expr(arena, p_new_s, pnames, pc, 0, 0, &st, err_buf, err_cap);
        if (!p_new) return st;
        DxNode *q_old = parse_checked_expr(arena, q_old_s, pnames, pc, 1, 0, &st, err_buf, err_cap);
        if (!q_old) return st;
        DxNode *q_new = parse_checked_expr(arena, q_new_s, pnames, pc, 1, 0, &st, err_buf, err_cap);
        if (!q_new) return st;

        /* Strictly enforce 20-node cap + zero-indirection on delta DSL! */
        DxNode *d_drop = parse_checked_expr(arena, drop_s, pnames, pc, 0, 1, &st, err_buf, err_cap);
        if (!d_drop) return st;
        DxNode *d_relax = parse_checked_expr(arena, relax_s, pnames, pc, 1, 1, &st, err_buf, err_cap);
        if (!d_relax) return st;

        char ce[512] = "";
        st = run_z3_equiv(arena, pnames, pc, 0, p_old, p_new, NULL, NULL, 0, d_drop,
                          ce, sizeof(ce), err_buf, err_cap);
        if (st != WKY_DELTA_OK) {
            if (st == WKY_DELTA_REJECTED)
                snprintf(err_buf, err_cap,
                         "[%s] %s: drop_inputs delta is NOT bidirectionally exact (counterexample: %s)",
                         anchor_label, old_f->name, ce);
            return st;
        }
        ce[0] = '\0';
        st = run_z3_equiv(arena, pnames, pc, 1, p_old, p_new, q_new, q_old, 1, d_relax,
                          ce, sizeof(ce), err_buf, err_cap);
        if (st != WKY_DELTA_OK) {
            if (st == WKY_DELTA_REJECTED)
                snprintf(err_buf, err_cap,
                         "[%s] %s: relax_outputs delta is NOT bidirectionally exact (counterexample: %s)",
                         anchor_label, old_f->name, ce);
            return st;
        }

        int has_breaking_spec = strcmp(drop_s, "false") != 0 || strcmp(relax_s, "false") != 0;
        if (has_breaking_spec || weakened) {
            print_delta_card(card_out, anchor_label, new_f, drop_s, relax_s, issues, weakened);
        }
        if (weakened) {
            snprintf(err_buf, err_cap, "[%s] %s: %s", anchor_label, new_f->name, issues);
            return WKY_DELTA_REJECTED;
        }
    }
    return overall;
}
