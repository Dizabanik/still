#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/contract_check.h"
#include "still/alethe_carcara.h"
#include "still/delta_expr.h"
#include "still/diagnostics.h"
#include "support/sha256.h"
#include <ctype.h>
#include <errno.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

/* =========================================================================
 * Canonical MIR Opcode Coverage Matrix (Phase 1.7)
 * Every MIR_OP_* must have a complete row (enforced by _Static_assert).
 * ========================================================================= */

static const WkyMirOpCoverage k_mir_cov[] = {
    { MIR_OP_NOP,            "nop",            WKY_COV_VERIFIED, "none", "no state change" },
    { MIR_OP_CONST_INT,      "const_int",      WKY_COV_VERIFIED, "none", "exact bit-vector literal" },
    { MIR_OP_CONST_FLOAT,    "const_float",    WKY_COV_VERIFIED, "none (float BV math forbidden)", "opaque IEEE-width sort" },
    { MIR_OP_CONST_BOOL,     "const_bool",     WKY_COV_VERIFIED, "none", "exact Bool literal" },
    { MIR_OP_CONST_NULL,     "const_null",     WKY_COV_VERIFIED, "none", "zero-initialized scalar/struct fields" },
    { MIR_OP_CONST_STR,      "const_str",      WKY_COV_VERIFIED, "none", "static origin, unmodeled bytes" },
    { MIR_OP_COPY,           "copy",           WKY_COV_VERIFIED, "array index bounds on src/dst paths", "value/field copy" },
    { MIR_OP_MOVE,           "move",           WKY_COV_VERIFIED, "ownership move + bounds on paths", "value/field transfer" },
    { MIR_OP_FIELD_MOVE,     "field_move",     WKY_COV_VERIFIED, "partial move + bounds", "unmodeled/field value" },
    { MIR_OP_REINIT,         "reinit",         WKY_COV_VERIFIED, "bounds on dst path", "updated local/field state" },
    { MIR_OP_ALLOC,          "alloc",          WKY_COV_VERIFIED, "@fallible_alloc/@noalloc/@space (mir_verify)", "fresh opaque handle" },
    { MIR_OP_FREE,           "free",           WKY_COV_VERIFIED, "ownership live check (mir_ownership)", "none" },
    { MIR_OP_DROP,           "drop",           WKY_COV_VERIFIED, "destructor call-graph edges (@no_abort/@total)", "none" },
    { MIR_OP_LOAN_READ,      "loan_read",      WKY_COV_VERIFIED, "borrow/origin rules (mir_origins)", "read-only alias" },
    { MIR_OP_LOAN_MUT,       "loan_mut",       WKY_COV_VERIFIED, "exclusive borrow (mir_origins); fail-closed on unresolved/nested/global/@inv borrow", "havocs borrowed local/fields; tracks loan across CFG" },
    { MIR_OP_END_LOAN,       "end_loan",       WKY_COV_VERIFIED, "none", "loan released" },
    { MIR_OP_SUBVIEW,        "subview",        WKY_COV_VERIFIED, "origin bounds (mir_origins)", "fresh opaque view" },
    { MIR_OP_ORIGIN_JOIN,    "origin_join",    WKY_COV_VERIFIED, "origin monotone join (mir_origins)", "none" },
    { MIR_OP_VEC_NEW,        "vec_new",        WKY_COV_VERIFIED, "@noalloc (mir_verify)", "empty vec" },
    { MIR_OP_VEC_PUSH,       "vec_push",       WKY_COV_VERIFIED, "@noalloc/@fallible_alloc", "opaque updated vec" },
    { MIR_OP_VEC_POP,        "vec_pop",        WKY_COV_VERIFIED, "non-empty proof required (fail-closed under @no_abort)", "fresh opaque elem outside @no_abort" },
    { MIR_OP_VEC_RESERVE,    "vec_reserve",    WKY_COV_VERIFIED, "forbid trapping reserve under @no_abort/@strong_fault_rollback", "opaque bool" },
    { MIR_OP_VEC_CAPACITY,   "vec_capacity",   WKY_COV_VERIFIED, "none", "fresh opaque i64" },
    { MIR_OP_LOAD,           "load",           WKY_COV_VERIFIED, "array index bounds on src path", "loaded local/field/element" },
    { MIR_OP_STORE,          "store",          WKY_COV_VERIFIED, "array index bounds on dst path", "updated local/field/element" },
    { MIR_OP_CHECKED_BINOP,  "checked_binop",  WKY_COV_VERIFIED, "overflow/underflow/div0/INT_MIN%-1 (int); none (float)", "exact BV op; umod tautology; opaque float" },
    { MIR_OP_WRAP_BINOP,     "wrap_binop",     WKY_COV_VERIFIED, "shift count < bit width", "exact wrapping/bitwise BV op" },
    { MIR_OP_UNOP,           "unop",           WKY_COV_VERIFIED, "none (BV/Bool/opaque float)", "exact BV/Bool unop; opaque float" },
    { MIR_OP_CMP,            "cmp",            WKY_COV_VERIFIED, "none (BV/Bool/opaque float)", "exact BV/Bool cmp; opaque Bool for float" },
    { MIR_OP_CAST,           "cast",           WKY_COV_VERIFIED, "range fits on checked casts (fail closed on float->int)", "exact BV cast; opaque float cast" },
    { MIR_OP_FUNC_ADDR,      "func_addr",      WKY_COV_VERIFIED, "reject non-runtime-evaluable @requires/param @inv targets", "points to checked entry wrapper" },
    { MIR_OP_SIZEOF,         "sizeof",         WKY_COV_VERIFIED, "none", "fresh opaque integer" },
    { MIR_OP_ENUM_CONSTRUCT, "enum_construct", WKY_COV_VERIFIED, "none", "fresh opaque enum" },
    { MIR_OP_ENUM_TAG,       "enum_tag",       WKY_COV_VERIFIED, "none", "fresh opaque tag" },
    { MIR_OP_ENUM_PAYLOAD,   "enum_payload",   WKY_COV_VERIFIED, "none", "fresh opaque payload" },
    { MIR_OP_SLICE_LEN,      "slice_len",      WKY_COV_VERIFIED, "none", "fresh opaque i64" },
    { MIR_OP_SLICE_SUB,      "slice_sub",      WKY_COV_VERIFIED, "slice range proof required (fail-closed under @no_abort)", "fresh opaque slice outside @no_abort" },
    { MIR_OP_INTRINSIC,      "intrinsic",      WKY_COV_VERIFIED, "none (saturating/math intrinsics)", "fresh opaque result" },
    { MIR_OP_CALL,           "call",           WKY_COV_VERIFIED, "callee @requires, arg & global @inv, SCC @decreases, extern/@partial bans", "havoc mut/out & globals (unless pure), assume @ensures w/ post() & @inv" },
    { MIR_OP_CALL_INDIRECT,  "call_indirect",  WKY_COV_REJECTED_IN_VERIFIED, "callback contract type not yet designed", "none" },
    { MIR_OP_SEND,           "send",           WKY_COV_VERIFIED, "@secret/origin==empty (mir_verify/mir_origins)", "none" },
    { MIR_OP_GLOBAL_STORE,   "global_store",   WKY_COV_VERIFIED, "global @inv after store", "updated global state" },
    { MIR_OP_LOOP_INDEX,     "loop_index",     WKY_COV_VERIFIED, "canonical counted loop rules", "induction var entry snapshot" },
    { MIR_OP_GHOST,          "ghost",          WKY_COV_ERASED,   "none (erased before LLVM)", "none" },
    { MIR_OP_ASSERT,         "assert",         WKY_COV_ERASED,   "verification marker", "none" },
    { MIR_OP_ASSUME,         "assume",         WKY_COV_ERASED,   "internal marker only (never user-writable)", "none" },
    { MIR_OP_LINEARIZE,      "linearize",      WKY_COV_ERASED,   "checked by concurrency_check.c", "none" },
    { MIR_OP_FAULT_CREATE,   "fault_create",   WKY_COV_VERIFIED, "non-zero code on fault_ret", "fresh opaque fault" },
    { MIR_OP_END_SCOPE,      "end_scope",      WKY_COV_VERIFIED, "none (drops elaborated explicitly)", "none" },
    { MIR_OP_MUT_PAIR,       "mut_pair",       WKY_COV_VERIFIED, "i != j disjointness under @no_abort", "none" },
    { MIR_OP_LOCK_ACQUIRE,   "lock_acquire",   WKY_COV_VERIFIED, "lock-level ordering (concurrency_check.c)", "none" },
    { MIR_OP_LOCK_RELEASE,   "lock_release",   WKY_COV_VERIFIED, "lock balance (concurrency_check.c)", "none" },
    { MIR_OP_ATOMIC_LOAD,    "atomic_load",    WKY_COV_VERIFIED, "memory order rules (concurrency_check.c)", "fresh opaque value" },
    { MIR_OP_ATOMIC_STORE,   "atomic_store",   WKY_COV_VERIFIED, "memory order rules (concurrency_check.c)", "none" },
    { MIR_OP_ATOMIC_CAS,     "atomic_cas",     WKY_COV_VERIFIED, "canonical lock-free CAS rules (concurrency_check.c)", "fresh opaque bool" },
    { MIR_OP_FINISH_STRUCT,  "finish_struct",  WKY_COV_VERIFIED, "check struct @inv (including nested fields)", "destructor flag / verified @inv" }
};
_Static_assert(sizeof(k_mir_cov) / sizeof(k_mir_cov[0]) == MIR_OP_COUNT,
               "k_mir_cov must contain exactly one entry for every MirOpcode");

uint32_t wky_mir_opcode_coverage_count(void) {
    return (uint32_t)(sizeof(k_mir_cov) / sizeof(k_mir_cov[0]));
}

const WkyMirOpCoverage *wky_mir_opcode_coverage(MirOpcode op) {
    if ((uint32_t)op >= (uint32_t)MIR_OP_COUNT) return NULL;
    return &k_mir_cov[op];
}

typedef struct {
    const char *sym;
    DxSort sort;
    int valid;
} SymVal;

typedef struct {
    const char *pc;
    const char *cond;
    uint32_t line;
    uint32_t col;
    const char *kind;
    const char *expr;
    const char *desc;
    const char *hint;
    size_t decl_len;
} Obligation;

typedef struct {
    uint32_t local_id;
    uint32_t field_idx;
    int has_elem_idx;
    uint64_t elem_idx;
    const char *param_name;
    const char *field_name;
    const char *entry_sym;
    DxSort sort;
    int is_mut_param;
    int is_param;
} TrackedField;

typedef struct {
    TrackedField *items;
    uint32_t count;
    uint32_t cap;
} TrackedFieldList;

static void tfl_push(TrackedFieldList *l, TrackedField tf) {
    if (l->count == l->cap) {
        uint32_t nc = l->cap ? l->cap * 2 : 32;
        TrackedField *ni = realloc(l->items, sizeof(*ni) * nc);
        if (!ni) abort();
        l->items = ni;
        l->cap = nc;
    }
    l->items[l->count++] = tf;
}

#define CONTRACT_SCALAR_ARR_MAX 16u

typedef struct {
    uint32_t local_id;
    uint32_t elem_off;
    uint64_t len;
    const char *name;
    const char *entry_elems[CONTRACT_SCALAR_ARR_MAX];
    DxSort elem_sort;
    int is_param;
    int is_mut_param;
} ScalarArr;

typedef struct {
    ScalarArr *items;
    uint32_t count;
    uint32_t cap;
    uint32_t total_elems;
} ScalarArrList;

static void sal_push(ScalarArrList *l, ScalarArr sa) {
    if (l->count == l->cap) {
        uint32_t nc = l->cap ? l->cap * 2 : 8;
        ScalarArr *ni = realloc(l->items, sizeof(*ni) * nc);
        if (!ni) abort();
        l->items = ni;
        l->cap = nc;
    }
    sa.elem_off = l->total_elems;
    l->total_elems += (uint32_t)sa.len;
    l->items[l->count++] = sa;
}

static int find_scalar_arr(const ScalarArr *sarrs, uint32_t count, uint32_t local_id) {
    for (uint32_t i = 0; i < count; ++i)
        if (sarrs[i].local_id == local_id) return (int)i;
    return -1;
}

typedef struct {
    const char **items;
    uint32_t count;
    uint32_t cap;
} StrVec;

static int strvec_contains(const StrVec *v, const char *s) {
    for (uint32_t i = 0; i < v->count; ++i)
        if (!strcmp(v->items[i], s)) return 1;
    return 0;
}

static void strvec_push_unique(StrVec *v, const char *s) {
    if (!s || strvec_contains(v, s)) return;
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2 : 32;
        const char **ni = realloc(v->items, sizeof(*ni) * nc);
        if (!ni) abort();
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->count++] = s;
}

static void strvec_free(StrVec *v) {
    free(v->items);
    v->items = NULL; v->count = 0; v->cap = 0;
}

typedef struct {
    DxVar *items;
    uint32_t count;
    uint32_t cap;
} DxVarVec;

static void dxvarvec_push(DxVarVec *v, DxVar dv) {
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2 : 32;
        DxVar *ni = realloc(v->items, sizeof(*ni) * nc);
        if (!ni) abort();
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->count++] = dv;
}

typedef struct {
    DxSubst *subs;
    DxNode *nodes;
    uint32_t count;
    uint32_t cap;
} SubstVec;

static void substvec_push(SubstVec *v, const char *name, const char *raw_smt, DxSort sort) {
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2 : 64;
        DxSubst *ns = realloc(v->subs, sizeof(*ns) * nc);
        DxNode *nn = realloc(v->nodes, sizeof(*nn) * nc);
        if (!ns || !nn) abort();
        /* Fix up expr pointers after realloc! */
        for (uint32_t i = 0; i < v->count; ++i) ns[i].expr = &nn[i];
        v->subs = ns;
        v->nodes = nn;
        v->cap = nc;
    }
    uint32_t idx = v->count++;
    v->nodes[idx] = (DxNode){ .kind = DX_VAR, .name = raw_smt, .is_raw_smt = 1, .sort = sort };
    v->subs[idx] = (DxSubst){ .name = name, .expr = &v->nodes[idx] };
}

static void substvec_push_arr(SubstVec *v, const char *name,
                              const char *const *elems, uint64_t len, DxSort elem_sort) {
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2 : 64;
        DxSubst *ns = realloc(v->subs, sizeof(*ns) * nc);
        DxNode *nn = realloc(v->nodes, sizeof(*nn) * nc);
        if (!ns || !nn) abort();
        for (uint32_t i = 0; i < v->count; ++i) ns[i].expr = &nn[i];
        v->subs = ns;
        v->nodes = nn;
        v->cap = nc;
    }
    uint32_t idx = v->count++;
    v->nodes[idx] = (DxNode){ .kind = DX_VAR, .name = name, .is_raw_smt = 1, .sort = elem_sort,
                              .arr_elems = elems, .arr_len = len };
    v->subs[idx] = (DxSubst){ .name = name, .expr = &v->nodes[idx] };
}

static void substvec_free(SubstVec *v) {
    free(v->subs); free(v->nodes);
    v->subs = NULL; v->nodes = NULL; v->count = 0; v->cap = 0;
}

typedef struct {
    uint32_t from_bb;
    const char *cond;
    SymVal *exit_state;
    SymVal *exit_fields;
    SymVal *exit_arrs;
    unsigned char *exit_mut_loan;
} EdgeState;

typedef enum {
    LOOP_ANNOTATED = 0,
    LOOP_CANONICAL = 1,
    LOOP_UNMODELED_CALLER = 2
} LoopKind;

typedef struct {
    DxNode **nodes;
    const char **exprs;
    uint32_t count;
} DecTuple;

typedef struct {
    LoopKind kind;
    uint32_t hdr_bb;
    uint32_t step_bb;      /* for LOOP_CANONICAL */
    uint32_t body_bb;      /* for LOOP_CANONICAL */
    uint32_t exit_bb;      /* for LOOP_CANONICAL */
    uint32_t iv_local;     /* for LOOP_CANONICAL */
    uint32_t hi_local;     /* for LOOP_CANONICAL */
    MirSubOp cmp_op;       /* MIR_CMP_LT, MIR_CMP_LE, MIR_CMP_GT, or MIR_CMP_GE */
    int64_t step_const;    /* non-zero step constant (>0 ascending, <0 countdown) */
    int is_canon_total_ok; /* 1 if LOOP_ANNOTATED is also canonical counted */
    unsigned char *in_loop;   /* [block_count] */
    unsigned char *mod_locals;/* [local_count] */
    /* For LOOP_ANNOTATED: */
    const char *inv_expr;
    const char *dec_expr;
    DxNode *inv_node;
    DecTuple dec_tuple;
    DxVar *lvars;
    uint32_t *lvar_local_ids;
    uint32_t lvar_cnt;
    const char **entry_dec_smt;   /* [dec_tuple.count] 66-bit signed BV evaluated at hdr */
    const char *canon_iv_entry_sym; /* for LOOP_CANONICAL @total strict increase check */
} NaturalLoop;

typedef struct {
    MirFunc **fns;
    uint32_t nf;
    int **adj;                     /* [nf] adjacency lists */
    uint32_t *adj_cnt;
    uint32_t *scc_id;              /* [nf] Tarjan SCC id */
    uint32_t *scc_size;            /* [scc_cnt] */
    unsigned char *self_loop;      /* [nf] direct self-edge */
    uint32_t scc_cnt;
    unsigned char *eff_no_abort;   /* [nf] */
    unsigned char *eff_total;      /* [nf] */
    unsigned char *calls_requires; /* [nf] */
    unsigned char *touches_inv;    /* [nf] */
    unsigned char *addr_taken;     /* [nf] */
    int *na_pred;                  /* [nf] BFS parent from @no_abort/@boundary root (-1 if root/none) */
    int *tot_pred;                 /* [nf] BFS parent from @total root (-1 if root/none) */
} ContractCallGraph;

static int cg_find_func(const ContractCallGraph *cg, const char *name) {
    if (!cg || !name) return -1;
    for (uint32_t i = 0; i < cg->nf; ++i)
        if (cg->fns[i]->name && !strcmp(cg->fns[i]->name, name)) return (int)i;
    return -1;
}

static int cg_is_recursive_edge(const ContractCallGraph *cg, int u, int v) {
    if (!cg || u < 0 || v < 0 || (uint32_t)u >= cg->nf || (uint32_t)v >= cg->nf) return 0;
    return (u == v) || (cg->scc_id[u] == cg->scc_id[v]);
}

typedef struct {
    const ContractCallGraph *cg;
    int *disc;
    int *low;
    int *stack;
    unsigned char *on_stack;
    uint32_t top;
    int timer;
    uint32_t scc_cnt;
    uint32_t *scc_id;
    uint32_t *scc_size;
} TarjanState;

static void tarjan_dfs(TarjanState *ts, int u) {
    ts->disc[u] = ts->low[u] = ++ts->timer;
    ts->stack[ts->top++] = u;
    ts->on_stack[u] = 1;
    for (uint32_t ei = 0; ei < ts->cg->adj_cnt[u]; ++ei) {
        int v = ts->cg->adj[u][ei];
        if (!ts->disc[v]) {
            tarjan_dfs(ts, v);
            if (ts->low[v] < ts->low[u]) ts->low[u] = ts->low[v];
        } else if (ts->on_stack[v]) {
            if (ts->disc[v] < ts->low[u]) ts->low[u] = ts->disc[v];
        }
    }
    if (ts->low[u] == ts->disc[u]) {
        uint32_t cid = ts->scc_cnt++;
        uint32_t sz = 0;
        while (ts->top > 0) {
            int w = ts->stack[--ts->top];
            ts->on_stack[w] = 0;
            ts->scc_id[w] = cid;
            sz++;
            if (w == u) break;
        }
        ts->scc_size[cid] = sz;
    }
}

static int func_touches_inv(const MirModule *mod, const MirFunc *fn) {
    if (!mod || !fn) return 0;
    if (mir_type_has_inv(mod, fn->ret_type)) return 1;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi)
        if (mir_type_has_inv(mod, fn->params[pi].type)) return 1;
    for (uint32_t li = 0; li < fn->local_count; ++li)
        if (mir_type_has_inv(mod, fn->locals[li].type)) return 1;
    for (const MirGlobal *g = mod->globals; g; g = g->next) {
        if (!mir_type_has_inv(mod, g->type)) continue;
        for (uint32_t li = 0; li < fn->local_count; ++li) {
            if (fn->locals[li].is_global && fn->locals[li].name && g->name &&
                !strcmp(fn->locals[li].name, g->name))
                return 1;
        }
    }
    return 0;
}

static void cg_add_edge(Arena *arena, int **adj, uint32_t *adj_cnt, uint32_t *adj_cap,
                        int u, int v, unsigned char *self_loop) {
    if (u == v) self_loop[u] = 1;
    for (uint32_t i = 0; i < adj_cnt[u]; ++i)
        if (adj[u][i] == v) return;
    if (adj_cnt[u] == adj_cap[u]) {
        uint32_t nc = adj_cap[u] ? adj_cap[u] * 2 : 8;
        int *na = arena_alloc(arena, sizeof(*na) * nc);
        if (adj_cnt[u]) memcpy(na, adj[u], sizeof(*na) * adj_cnt[u]);
        adj[u] = na;
        adj_cap[u] = nc;
    }
    adj[u][adj_cnt[u]++] = v;
}

static ContractCallGraph build_call_graph(Arena *arena, MirModule *mod) {
    ContractCallGraph cg = {0};
    uint32_t nf = 0;
    for (MirFunc *fn = mod->funcs; fn; fn = fn->next)
        if (!fn->is_extern) nf++;
    cg.nf = nf;
    if (nf == 0) return cg;

    cg.fns = arena_alloc(arena, sizeof(*cg.fns) * nf);
    uint32_t idx = 0;
    for (MirFunc *fn = mod->funcs; fn; fn = fn->next)
        if (!fn->is_extern) cg.fns[idx++] = fn;

    cg.adj = arena_alloc(arena, sizeof(*cg.adj) * nf);
    memset(cg.adj, 0, sizeof(*cg.adj) * nf);
    cg.adj_cnt = arena_alloc(arena, sizeof(*cg.adj_cnt) * nf);
    memset(cg.adj_cnt, 0, sizeof(*cg.adj_cnt) * nf);
    uint32_t *adj_cap = arena_alloc(arena, sizeof(*adj_cap) * nf);
    memset(adj_cap, 0, sizeof(*adj_cap) * nf);
    cg.self_loop = arena_alloc(arena, nf);
    memset(cg.self_loop, 0, nf);
    cg.eff_no_abort = arena_alloc(arena, nf);
    memset(cg.eff_no_abort, 0, nf);
    cg.eff_total = arena_alloc(arena, nf);
    memset(cg.eff_total, 0, nf);
    cg.calls_requires = arena_alloc(arena, nf);
    memset(cg.calls_requires, 0, nf);
    cg.touches_inv = arena_alloc(arena, nf);
    memset(cg.touches_inv, 0, nf);
    cg.addr_taken = arena_alloc(arena, nf);
    memset(cg.addr_taken, 0, nf);
    cg.na_pred = arena_alloc(arena, sizeof(*cg.na_pred) * nf);
    cg.tot_pred = arena_alloc(arena, sizeof(*cg.tot_pred) * nf);
    for (uint32_t i = 0; i < nf; ++i) { cg.na_pred[i] = -1; cg.tot_pred[i] = -1; }

    for (uint32_t u = 0; u < nf; ++u) {
        const MirFunc *fn = cg.fns[u];
        cg.touches_inv[u] = (unsigned char)func_touches_inv(mod, fn);
        for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
            const MirBlock *blk = &fn->blocks[bi];
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                if (in->op == MIR_OP_FUNC_ADDR && in->callee_name) {
                    int v = cg_find_func(&cg, in->callee_name);
                    if (v >= 0) cg.addr_taken[v] = 1;
                }
                if (in->op != MIR_OP_CALL || !in->callee_name) continue;
                const MirFunc *callee = mir_find_func(mod, in->callee_name);
                if (callee && callee->requires_expr) cg.calls_requires[u] = 1;
                int v = cg_find_func(&cg, in->callee_name);
                if (v >= 0) cg_add_edge(arena, cg.adj, cg.adj_cnt, adj_cap, (int)u, v, cg.self_loop);
            }
        }
        /* Include implicit destructor edges so @no_abort / @total / SCC cover cleanup! */
        for (const MirStruct *s = mod->structs; s; s = s->next) {
            if (s->destructor && mir_func_may_drop_struct(mod, fn, s)) {
                int dv = cg_find_func(&cg, s->destructor->name);
                if (dv >= 0) cg_add_edge(arena, cg.adj, cg.adj_cnt, adj_cap, (int)u, dv, cg.self_loop);
            }
        }
    }

    /* Tarjan SCC in O(V + E). */
    TarjanState ts = {
        .cg = &cg,
        .disc = arena_alloc(arena, sizeof(int) * nf),
        .low = arena_alloc(arena, sizeof(int) * nf),
        .stack = arena_alloc(arena, sizeof(int) * nf),
        .on_stack = arena_alloc(arena, nf),
        .scc_id = arena_alloc(arena, sizeof(uint32_t) * nf),
        .scc_size = arena_alloc(arena, sizeof(uint32_t) * nf)
    };
    memset(ts.disc, 0, sizeof(int) * nf);
    memset(ts.on_stack, 0, nf);
    for (uint32_t u = 0; u < nf; ++u) {
        if (!ts.disc[u]) tarjan_dfs(&ts, (int)u);
    }
    cg.scc_id = ts.scc_id;
    cg.scc_size = ts.scc_size;
    cg.scc_cnt = ts.scc_cnt;

    /* BFS propagation of @no_abort and @total recording shortest call-chain parent! */
    int *q = arena_alloc(arena, sizeof(int) * nf);
    uint32_t qh = 0, qt = 0;
    for (uint32_t u = 0; u < nf; ++u) {
        if (mod->verify_all || cg.fns[u]->assurance.is_no_abort || cg.fns[u]->assurance.is_boundary) {
            cg.eff_no_abort[u] = 1;
            q[qt++] = (int)u;
        }
    }
    while (qh < qt) {
        int u = q[qh++];
        for (uint32_t ei = 0; ei < cg.adj_cnt[u]; ++ei) {
            int v = cg.adj[u][ei];
            if (!cg.eff_no_abort[v]) {
                cg.eff_no_abort[v] = 1;
                cg.na_pred[v] = u;
                q[qt++] = v;
            }
        }
    }
    qh = 0; qt = 0;
    for (uint32_t u = 0; u < nf; ++u) {
        if (cg.fns[u]->assurance.is_total ||
            (mod->verify_all && !cg.fns[u]->assurance.is_partial)) {
            cg.eff_total[u] = 1;
            q[qt++] = (int)u;
        }
    }
    while (qh < qt) {
        int u = q[qh++];
        for (uint32_t ei = 0; ei < cg.adj_cnt[u]; ++ei) {
            int v = cg.adj[u][ei];
            if (!cg.eff_total[v]) {
                cg.eff_total[v] = 1;
                cg.tot_pred[v] = u;
                q[qt++] = v;
            }
        }
    }
    return cg;
}

static char *cg_format_chain(Arena *arena, const ContractCallGraph *cg, int fn_idx, const int *pred) {
    if (!cg || fn_idx < 0 || !pred || pred[fn_idx] < 0) return NULL;
    int path[1024];
    int n = 0;
    int cur = fn_idx;
    while (cur >= 0 && n < 1024) {
        path[n++] = cur;
        cur = pred[cur];
    }
    if (n <= 1) return NULL;
    char *buf = NULL; size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return NULL;
    for (int i = n - 1; i >= 0; --i) {
        if (i < n - 1) fputs(" -> ", f);
        fputs(cg->fns[path[i]]->name, f);
    }
    fclose(f);
    char *out = arena_strdup(arena, buf);
    free(buf);
    return out;
}

static int find_tracked_field_elem(const TrackedField *tfs, uint32_t count,
                                   uint32_t local_id, uint32_t field_idx,
                                   int has_elem_idx, uint64_t elem_idx) {
    for (uint32_t i = 0; i < count; ++i) {
        if (tfs[i].local_id == local_id && tfs[i].field_idx == field_idx &&
            tfs[i].has_elem_idx == has_elem_idx &&
            (!has_elem_idx || tfs[i].elem_idx == elem_idx))
            return (int)i;
    }
    return -1;
}

static int find_tracked_field(const TrackedField *tfs, uint32_t count,
                              uint32_t local_id, uint32_t field_idx) {
    return find_tracked_field_elem(tfs, count, local_id, field_idx, 0, 0);
}

static char *fmt_arena(Arena *arena, const char *fmt, ...) {
    char stack_buf[512];
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(stack_buf, sizeof(stack_buf), fmt, ap);
    va_end(ap);
    if (n < 0) { va_end(ap2); return ""; }
    if ((size_t)n < sizeof(stack_buf)) {
        va_end(ap2);
        return arena_strdup(arena, stack_buf);
    }
    char *out = arena_alloc(arena, (size_t)n + 1);
    vsnprintf(out, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    return out;
}

static char *read_source_file_line(const char *file, uint32_t line) {
    if (!file || line == 0) return NULL;
    FILE *f = fopen(file, "rb");
    if (!f) return NULL;
    char buf[512];
    uint32_t cur = 0;
    while (fgets(buf, sizeof(buf), f)) {
        cur++;
        if (cur == line) {
            size_t len = strlen(buf);
            while (len > 0 && (buf[len - 1] == '\n' || buf[len - 1] == '\r')) buf[--len] = '\0';
            fclose(f);
            return strdup(buf);
        }
    }
    fclose(f);
    return NULL;
}

static uint32_t resolve_diag_col(const char *file, uint32_t line, uint32_t raw_col) {
    if (raw_col > 0) return raw_col;
    if (line == 0) return 1;
    char *src = read_source_file_line(file, line);
    if (!src) return 1;
    uint32_t c = 1;
    while (src[c - 1] == ' ' || src[c - 1] == '\t') c++;
    free(src);
    return c;
}

static const char *classify_diag_category(const char *kind, const char *expr, const char *hint) {
    if (!kind) return "false_claim";
    if (!strcmp(kind, "loop") || !strcmp(kind, "unsupported")) return "unsupported_semantics";
    if (!strcmp(kind, "cache") || !strcmp(kind, "pin")) return "invalid_certificate";
    if (!strcmp(kind, "solver")) {
        if ((expr && (strstr(expr, "timeout") || strstr(expr, "timed out") || strstr(expr, "unknown"))) ||
            (hint && (strstr(hint, "timeout") || strstr(hint, "limit"))))
            return "solver_limit";
        return "invalid_certificate";
    }
    if (!strcmp(kind, "requires") || !strcmp(kind, "overflow") || !strcmp(kind, "underflow") ||
        !strcmp(kind, "div0") || !strcmp(kind, "shift") || !strcmp(kind, "bounds") ||
        !strcmp(kind, "invariant") || !strcmp(kind, "termination") || !strcmp(kind, "cast") ||
        !strcmp(kind, "depth"))
        return "missing_fact";
    return "false_claim";
}

static void record_contract_diag(Arena *arena, WkyContractDiag *diag_out,
                                 const MirModule *mod, const char *func_name,
                                 uint32_t line, uint32_t col,
                                 const char *kind, const char *expr,
                                 const char *ce, const char *hint) {
    if (!diag_out) return;
    const char *file = (mod && mod->source_file) ? mod->source_file
                     : (mod && mod->name ? mod->name : "<wky>");
    diag_out->file = file ? arena_strdup(arena, file) : "<wky>";
    diag_out->line = line;
    diag_out->col = resolve_diag_col(file, line, col);
    diag_out->func_name = func_name ? arena_strdup(arena, func_name) : "";
    diag_out->kind = kind ? arena_strdup(arena, kind) : "contract";
    diag_out->category = arena_strdup(arena, classify_diag_category(kind, expr, hint));
    diag_out->expr = expr ? arena_strdup(arena, expr) : "";
    diag_out->counterexample = (ce && *ce) ? arena_strdup(arena, ce) : NULL;
    diag_out->hint = (hint && *hint) ? arena_strdup(arena, hint) : NULL;
}

static void format_contract_error(char *err_buf, size_t err_cap,
                                  const MirModule *mod, const char *func_name,
                                  uint32_t line, uint32_t col,
                                  const char *desc, const char *ce, const char *hint) {
    if (!err_buf || !err_cap) return;
    const char *file = (mod && mod->source_file) ? mod->source_file
                     : (mod && mod->name ? mod->name : "<wky>");
    uint32_t uline = line;
    uint32_t ucol = resolve_diag_col(file, line, col);
    char *snippet = uline > 0 ? read_source_file_line(file, uline) : NULL;
    const char *trim_snip = snippet ? snippet : "";
    while (*trim_snip == ' ' || *trim_snip == '\t') trim_snip++;
    size_t pos = 0;
    if (uline > 0) {
        pos += (size_t)snprintf(err_buf + pos, err_cap - pos,
                                "%s:%u:%u: %s (line %u): %s",
                                file, uline, ucol, func_name, uline, desc);
    } else {
        pos += (size_t)snprintf(err_buf + pos, err_cap - pos,
                                "%s: %s: %s", file, func_name, desc);
    }
    if (ce && *ce && pos + 8 < err_cap)
        pos += (size_t)snprintf(err_buf + pos, err_cap - pos,
                                " (counterexample, abstract solver model — not replayed: %s)", ce);
    if (trim_snip[0] && pos + 16 < err_cap)
        pos += (size_t)snprintf(err_buf + pos, err_cap - pos, "\n  | %s", trim_snip);
    if (hint && *hint && pos + 16 < err_cap)
        (void)snprintf(err_buf + pos, err_cap - pos, "\n  hint: %s", hint);
    free(snippet);
}

static int bv_int_sort(const MirType *t, DxSort *out) {
    return dx_sort_from_mir_type(t, 0, out) &&
           (out->kind == DX_SORT_BV || out->kind == DX_SORT_BOOL || out->kind == DX_SORT_INT);
}

static int contract_val_sort(const MirType *t, DxSort *out) {
    return dx_sort_from_mir_type(t, 0, out) &&
           (out->kind == DX_SORT_BV || out->kind == DX_SORT_BOOL ||
            out->kind == DX_SORT_INT || out->kind == DX_SORT_FLOAT);
}

static int is_bv_scalar(DxSort s) {
    return s.kind == DX_SORT_BV;
}

static const char *coerce_sym_bv(Arena *arena, SymVal sv, DxSort target) {
    if (!sv.valid) return NULL;
    if (dx_sorts_equal(sv.sort, target)) return sv.sym;
    if (sv.sort.kind == DX_SORT_BV && target.kind == DX_SORT_BV) {
        if (target.width > sv.sort.width) {
            return fmt_arena(arena, "((_ %s %u) %s)",
                             sv.sort.is_signed ? "sign_extend" : "zero_extend",
                             target.width - sv.sort.width, sv.sym);
        }
        if (target.width < sv.sort.width) {
            return fmt_arena(arena, "((_ extract %u 0) %s)", target.width - 1, sv.sym);
        }
        return sv.sym; /* same width signedness cast */
    }
    if (sv.sort.kind == DX_SORT_BOOL && target.kind == DX_SORT_BV) {
        return fmt_arena(arena, "(ite %s (_ bv1 %u) (_ bv0 %u))",
                         sv.sym, target.width, target.width);
    }
    if (sv.sort.kind == DX_SORT_BV && target.kind == DX_SORT_BOOL) {
        return fmt_arena(arena, "(distinct %s (_ bv0 %u))", sv.sym, sv.sort.width);
    }
    return NULL;
}

static const char *bv_msb(Arena *arena, const char *e, uint32_t w) {
    return fmt_arena(arena, "((_ extract %u %u) %s)", w - 1, w - 1, e);
}

static const char *bv_min_signed(Arena *arena, uint32_t w) {
    uint64_t val = (w == 64) ? (1ULL << 63) : (1ULL << (w - 1));
    return fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)val, w);
}

static const char *bv_all_ones(Arena *arena, uint32_t w) {
    uint64_t val = (w == 64) ? UINT64_MAX : ((1ULL << w) - 1ULL);
    return fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)val, w);
}

/* =========================================================================
 * Dominator-Based Natural Loop Discovery (Nested Inductive & Counted Loops)
 * ========================================================================= */

static int find_loop_by_hdr(const NaturalLoop *loops, uint32_t loop_cnt, uint32_t hdr) {
    for (uint32_t i = 0; i < loop_cnt; ++i)
        if (loops[i].hdr_bb == hdr) return (int)i;
    return -1;
}

static int find_backedge_loop(const NaturalLoop *loops, uint32_t loop_cnt,
                              uint32_t src, uint32_t dst) {
    for (uint32_t i = 0; i < loop_cnt; ++i) {
        if (loops[i].hdr_bb == dst && loops[i].in_loop[src]) return (int)i;
    }
    return -1;
}

static int dfs_topo_skip(const MirFunc *fn, uint32_t bb, unsigned char *color,
                         const NaturalLoop *loops, uint32_t loop_cnt,
                         uint32_t *post, uint32_t *post_n) {
    color[bb] = 1;
    const MirTerm *t = &fn->blocks[bb].term;
    uint32_t succs[2];
    uint32_t sc = 0;
    if (t->kind == MIR_TERM_BR && t->target < fn->block_count) succs[sc++] = t->target;
    else if (t->kind == MIR_TERM_COND_BR) {
        if (t->target < fn->block_count) succs[sc++] = t->target;
        if (t->else_target < fn->block_count && t->else_target != t->target)
            succs[sc++] = t->else_target;
    }
    for (uint32_t i = 0; i < sc; ++i) {
        uint32_t nx = succs[i];
        if (find_backedge_loop(loops, loop_cnt, bb, nx) >= 0) continue;
        if (color[nx] == 1) return 0; /* irreducible cycle -> fail closed! */
        if (color[nx] == 0 && !dfs_topo_skip(fn, nx, color, loops, loop_cnt, post, post_n))
            return 0;
    }
    color[bb] = 2;
    post[(*post_n)++] = bb;
    return 1;
}

static int inst_writes_local(const MirInst *in, uint32_t lid) {
    if (in->dst_local == lid &&
        in->op != MIR_OP_END_LOAN && in->op != MIR_OP_END_SCOPE &&
        in->op != MIR_OP_LOOP_INDEX && in->op != MIR_OP_VEC_PUSH)
        return 1;
    if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT ||
         in->op == MIR_OP_GLOBAL_STORE || in->op == MIR_OP_ATOMIC_STORE ||
         in->op == MIR_OP_ATOMIC_CAS || in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE) &&
        in->has_dst_path && in->dst_path.root_local == lid)
        return 1;
    if (in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT) {
        for (uint32_t a = 0; a < in->arg_count; ++a) {
            if ((in->args[a].mode == MIR_MODE_MUT || in->args[a].mode == MIR_MODE_OUT) &&
                in->args[a].path.root_local == lid)
                return 1;
        }
    }
    return 0;
}

static void record_inst_mod_locals(const MirFunc *fn, const MirInst *in, unsigned char *mod) {
    uint32_t lc = fn->local_count;
    if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
        in->op != MIR_OP_END_LOAN && in->op != MIR_OP_END_SCOPE &&
        in->op != MIR_OP_LOOP_INDEX)
        mod[in->dst_local] = 1;
    if (in->has_dst_path && in->dst_path.root_local < lc &&
        (in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT ||
         in->op == MIR_OP_GLOBAL_STORE || in->op == MIR_OP_ATOMIC_STORE ||
         in->op == MIR_OP_ATOMIC_CAS || in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE))
        mod[in->dst_path.root_local] = 1;
    if (in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT) {
        for (uint32_t a = 0; a < in->arg_count; ++a) {
            if ((in->args[a].mode == MIR_MODE_MUT || in->args[a].mode == MIR_MODE_OUT) &&
                in->args[a].path.root_local < lc)
                mod[in->args[a].path.root_local] = 1;
        }
    }
}

static int try_classify_canonical_for(const MirFunc *fn, NaturalLoop *lp,
                                      const uint32_t *be_srcs, uint32_t be_cnt) {
    if (be_cnt != 1) return 0;
    uint32_t nb = fn->block_count;
    uint32_t lc = fn->local_count;
    uint32_t hdr_bb = lp->hdr_bb;
    uint32_t step_bb = be_srcs[0];

    /* 1. Find preheader predecessor(s) of hdr_bb outside loop and verify MIR_OP_LOOP_INDEX. */
    uint32_t pre_cnt = 0;
    uint32_t iv = MIR_NO_LOCAL;
    for (uint32_t bi = 0; bi < nb; ++bi) {
        if (lp->in_loop[bi]) continue;
        const MirTerm *bt = &fn->blocks[bi].term;
        int jumps_to_hdr = (bt->kind == MIR_TERM_BR && bt->target == hdr_bb) ||
                           (bt->kind == MIR_TERM_COND_BR &&
                            (bt->target == hdr_bb || bt->else_target == hdr_bb));
        if (!jumps_to_hdr) continue;
        pre_cnt++;
        uint32_t found_iv = MIR_NO_LOCAL;
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
            if (fn->blocks[bi].insts[ii].op == MIR_OP_LOOP_INDEX)
                found_iv = fn->blocks[bi].insts[ii].dst_local;
        }
        if (found_iv == MIR_NO_LOCAL || found_iv >= lc) return 0;
        if (iv == MIR_NO_LOCAL) iv = found_iv;
        else if (iv != found_iv) return 0;
    }
    if (pre_cnt == 0 || iv == MIR_NO_LOCAL) return 0;
    DxSort iv_sort;
    if (!bv_int_sort(fn->locals[iv].type, &iv_sort) || iv_sort.kind != DX_SORT_BV)
        return 0;

    /* 2. Inspect hdr_bb: must be COND_BR driven by `iv < hi` or `iv <= hi`. */
    const MirBlock *hb = &fn->blocks[hdr_bb];
    if (hb->term.kind != MIR_TERM_COND_BR ||
        hb->term.target >= nb || hb->term.else_target >= nb)
        return 0;
    uint32_t cond_l = hb->term.cond_local;
    MirSubOp cmp_op = MIR_CMP_EQ;
    uint32_t hi_local = MIR_NO_LOCAL;
    int found_cmp = 0;
    for (uint32_t ii = 0; ii < hb->inst_count; ++ii) {
        const MirInst *in = &hb->insts[ii];
        if (in->is_ghost || in->op == MIR_OP_NOP) continue;
        if (in->op == MIR_OP_CONST_INT || in->op == MIR_OP_CONST_BOOL) continue;
        if ((in->op == MIR_OP_COPY || in->op == MIR_OP_LOAD) &&
            in->has_src_path && in->src_path.proj_count == 0) continue;
        if (in->op == MIR_OP_CMP && in->dst_local == cond_l &&
            (in->sub_op == MIR_CMP_LT || in->sub_op == MIR_CMP_LE ||
             in->sub_op == MIR_CMP_GT || in->sub_op == MIR_CMP_GE) &&
            in->has_src_path && in->src_path.proj_count == 0 &&
            in->has_src2_path && in->src2_path.proj_count == 0 &&
            in->src_path.root_local == iv &&
            in->src2_path.root_local < lc) {
            cmp_op = in->sub_op;
            hi_local = in->src2_path.root_local;
            found_cmp = 1;
            continue;
        }
        return 0;
    }
    if (!found_cmp) return 0;

    uint32_t body_bb = hb->term.target;
    uint32_t exit_bb = hb->term.else_target;
    if (!lp->in_loop[body_bb] || lp->in_loop[exit_bb]) return 0;

    /* 3. Verify step_bb does `iv = iv +/- step_c` (non-zero, matching comparison direction)
     *    and body never writes iv. */
    int expect_asc = (cmp_op == MIR_CMP_LT || cmp_op == MIR_CMP_LE);
    const MirBlock *sb = &fn->blocks[step_bb];
    if (sb->term.kind != MIR_TERM_BR || sb->term.target != hdr_bb) return 0;
    int64_t step_c = 0;
    uint32_t step_res_local = MIR_NO_LOCAL;
    int stored_iv = 0;
    for (uint32_t ii = 0; ii < sb->inst_count; ++ii) {
        const MirInst *in = &sb->insts[ii];
        if (in->is_ghost || in->op == MIR_OP_NOP || in->op == MIR_OP_END_LOAN ||
            in->op == MIR_OP_END_SCOPE) continue;
        if (in->op == MIR_OP_CONST_INT) continue;
        if ((in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP) &&
            (in->sub_op == MIR_BIN_ADD || in->sub_op == MIR_BIN_SUB) &&
            in->has_src_path && in->src_path.proj_count == 0 &&
            in->src_path.root_local == iv &&
            in->has_src2_path && in->src2_path.proj_count == 0) {
            uint32_t c_lid = in->src2_path.root_local;
            int found_c = 0;
            int64_t raw_c = 0;
            for (int k = (int)ii - 1; k >= 0; --k) {
                if (sb->insts[k].op == MIR_OP_CONST_INT && sb->insts[k].dst_local == c_lid) {
                    raw_c = sb->insts[k].int_imm;
                    found_c = 1;
                    break;
                }
            }
            if (!found_c || raw_c == 0 || raw_c == INT64_MIN) return 0;
            step_c = (in->sub_op == MIR_BIN_SUB) ? -raw_c : raw_c;
            if (expect_asc && step_c <= 0) return 0;
            if (!expect_asc && step_c >= 0) return 0;
            step_res_local = in->dst_local;
            continue;
        }
        if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
            in->has_dst_path && in->dst_path.proj_count == 0 &&
            in->dst_path.root_local == iv &&
            in->has_src_path && in->src_path.proj_count == 0 &&
            in->src_path.root_local == step_res_local) {
            stored_iv = 1;
            continue;
        }
        if ((in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE) &&
            in->dst_local == iv && in->has_src_path && in->src_path.proj_count == 0 &&
            in->src_path.root_local == step_res_local) {
            stored_iv = 1;
            continue;
        }
        return 0;
    }
    if (!stored_iv || step_c == 0) return 0;

    for (uint32_t bi = 0; bi < nb; ++bi) {
        if (!lp->in_loop[bi] || bi == hdr_bb || bi == step_bb) continue;
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            if (!blk->insts[ii].is_ghost && inst_writes_local(&blk->insts[ii], iv))
                return 0;
        }
    }
    /* Reject if hi_local is mutated in loop body (unless freshly defined as const in hdr_bb). */
    int hi_written_in_body = 0;
    for (uint32_t bi = 0; bi < nb; ++bi) {
        if (!lp->in_loop[bi] || bi == hdr_bb) continue;
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
            if (!fn->blocks[bi].insts[ii].is_ghost && inst_writes_local(&fn->blocks[bi].insts[ii], hi_local))
                hi_written_in_body = 1;
        }
    }
    if (hi_written_in_body) {
        int hi_is_hdr_const = 0;
        for (uint32_t ii = 0; ii < hb->inst_count; ++ii) {
            if (hb->insts[ii].op == MIR_OP_CONST_INT && hb->insts[ii].dst_local == hi_local) {
                hi_is_hdr_const = 1;
                break;
            }
        }
        if (!hi_is_hdr_const) return 0;
    }

    lp->step_bb = step_bb;
    lp->body_bb = body_bb;
    lp->exit_bb = exit_bb;
    lp->iv_local = iv;
    lp->hi_local = hi_local;
    lp->cmp_op = cmp_op;
    lp->step_const = step_c;
    lp->mod_locals[iv] = 1;
    return 1;
}

static int parse_decreases_tuple(Arena *arena, const MirModule *mod, const char *expr,
                                 const DxVar *vars, uint32_t var_count,
                                 DecTuple *out, char *err_buf, size_t err_cap) {
    memset(out, 0, sizeof(*out));
    if (!expr || !*expr) return 1;
    const char **parts = NULL;
    uint32_t pcnt = 0, pcap = 0;
    const char *p = expr;
    int depth = 0;
    const char *start = p;
    while (1) {
        if (*p == '(') depth++;
        else if (*p == ')') depth--;
        if ((*p == ',' && depth == 0) || *p == '\0') {
            const char *s = start, *e = p;
            while (s < e && isspace((unsigned char)*s)) s++;
            while (e > s && isspace((unsigned char)e[-1])) e--;
            if (s == e) {
                free(parts);
                snprintf(err_buf, err_cap, "empty component in @decreases(...)");
                return 0;
            }
            char *piece = arena_alloc(arena, (size_t)(e - s) + 1);
            memcpy(piece, s, (size_t)(e - s));
            piece[e - s] = '\0';
            if (pcnt == pcap) {
                uint32_t nc = pcap ? pcap * 2 : 4;
                const char **np = realloc(parts, sizeof(*np) * nc);
                if (!np) abort();
                parts = np; pcap = nc;
            }
            parts[pcnt++] = piece;
            if (*p == '\0') break;
            start = p + 1;
        }
        p++;
    }
    if (depth != 0) {
        free(parts);
        snprintf(err_buf, err_cap, "unbalanced parentheses in @decreases(...)");
        return 0;
    }
    out->nodes = arena_alloc(arena, sizeof(*out->nodes) * pcnt);
    out->exprs = arena_alloc(arena, sizeof(*out->exprs) * pcnt);
    out->count = pcnt;
    for (uint32_t i = 0; i < pcnt; ++i) {
        int esc = 0;
        DxNode *dn = NULL;
        if (!dx_parse_and_check(arena, mod, parts[i], vars, var_count, 0, 0, 0,
                                &dn, NULL, &esc, err_buf, err_cap)) {
            free(parts);
            return 0;
        }
        if (dx_has_post(dn)) {
            free(parts);
            snprintf(err_buf, err_cap, "post(...) is not allowed in @decreases(...)");
            return 0;
        }
        if (dn->sort.kind != DX_SORT_BV && dn->sort.kind != DX_SORT_LIT_INT) {
            free(parts);
            snprintf(err_buf, err_cap, "@decreases(...) component must have an integer bit-vector type");
            return 0;
        }
        out->nodes[i] = dn;
        out->exprs[i] = parts[i];
    }
    free(parts);
    return 1;
}

static const char *build_lex_lt_smt(Arena *arena, const char *const *next_smts,
                                    const char *const *cur_smts, uint32_t k) {
    if (k == 0) return "false";
    const char *res = fmt_arena(arena, "(bvslt %s %s)", next_smts[k - 1], cur_smts[k - 1]);
    for (int i = (int)k - 2; i >= 0; --i) {
        res = fmt_arena(arena, "(or (bvslt %s %s) (and (= %s %s) %s))",
                        next_smts[i], cur_smts[i], next_smts[i], cur_smts[i], res);
    }
    return res;
}

static int parse_loop_contract_exprs(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                     NaturalLoop *lp, int check_total,
                                     char *err_buf, size_t err_cap) {
    const MirBlock *hb = &fn->blocks[lp->hdr_bb];
    uint32_t lc = fn->local_count;
    uint32_t hdr_line = hb->term.line ? hb->term.line : fn->line;

    DxVar *lvars = arena_alloc(arena, sizeof(*lvars) * (lc + fn->param_count + 1));
    uint32_t *lids = arena_alloc(arena, sizeof(*lids) * (lc + fn->param_count + 1));
    uint32_t lcnt = 0;

    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        DxSort s;
        if (!contract_val_sort(fn->params[pi].type, &s)) continue;
        lvars[lcnt] = (DxVar){ .name = fn->params[pi].name, .sort = s, .mir_type = fn->params[pi].type };
        lids[lcnt] = fn->params[pi].local_id;
        lcnt++;
    }
    for (uint32_t li = 0; li < lc; ++li) {
        const MirLocal *loc = &fn->locals[li];
        if (loc->is_param || loc->is_temp || !loc->name || !loc->name[0]) continue;
        DxSort s;
        if (!contract_val_sort(loc->type, &s)) continue;
        int prev_idx = -1;
        for (uint32_t k = 0; k < lcnt; ++k) {
            if (!strcmp(lvars[k].name, loc->name)) { prev_idx = (int)k; break; }
        }
        if (prev_idx < 0) {
            lvars[lcnt] = (DxVar){ .name = loc->name, .sort = s, .mir_type = loc->type };
            lids[lcnt] = li;
            lcnt++;
        } else {
            /* Prefer local declared on or before hdr_line (closest enclosing scope). */
            int prev_line = fn->locals[lids[prev_idx]].decl_line;
            int cur_line = loc->decl_line;
            int prev_ok = (prev_line <= (int)hdr_line);
            int cur_ok = (cur_line <= (int)hdr_line);
            if ((cur_ok && !prev_ok) || (cur_ok && prev_ok && cur_line >= prev_line)) {
                lvars[prev_idx] = (DxVar){ .name = loc->name, .sort = s, .mir_type = loc->type };
                lids[prev_idx] = li;
            }
        }
    }

    lp->lvars = lvars;
    lp->lvar_local_ids = lids;
    lp->lvar_cnt = lcnt;
    lp->inv_expr = hb->loop_invariant_expr ? hb->loop_invariant_expr : "true";
    lp->dec_expr = hb->loop_decreases_expr;

    int esc = 0;
    if (!dx_parse_and_check(arena, mod, lp->inv_expr, lvars, lcnt, 0, 0, 1,
                            &lp->inv_node, NULL, &esc, err_buf, err_cap)) {
        return 0;
    }
    if (dx_has_post(lp->inv_node)) {
        snprintf(err_buf, err_cap, "post(...) is not allowed in loop @invariant(...)");
        return 0;
    }
    if (lp->dec_expr) {
        if (!parse_decreases_tuple(arena, mod, lp->dec_expr, lvars, lcnt,
                                   &lp->dec_tuple, err_buf, err_cap)) {
            return 0;
        }
    } else if (check_total && !lp->is_canon_total_ok) {
        snprintf(err_buf, err_cap,
                 "loop inside @total function requires @decreases(...) termination measure");
        return 0;
    }
    return 1;
}

/* Returns: 1 = OK, 0 = unsupported/irreducible loop, -1 = invalid @invariant/@decreases expr. */
static int detect_natural_loops(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                int check_total, int allow_unmodeled_loops,
                                NaturalLoop **loops_out, uint32_t *loop_cnt_out,
                                char *err_buf, size_t err_cap) {
    *loops_out = NULL;
    *loop_cnt_out = 0;
    uint32_t nb = fn->block_count;
    uint32_t lc = fn->local_count;
    if (nb == 0) return 1;

    /* 1. Compute reachable blocks from entry bb0. */
    unsigned char *reach = arena_alloc(arena, nb);
    memset(reach, 0, nb);
    uint32_t *q = arena_alloc(arena, sizeof(*q) * nb);
    uint32_t qh = 0, qt = 0;
    reach[0] = 1;
    q[qt++] = 0;
    while (qh < qt) {
        uint32_t b = q[qh++];
        const MirTerm *t = &fn->blocks[b].term;
        uint32_t succs[2]; uint32_t sc = 0;
        if (t->kind == MIR_TERM_BR && t->target < nb) succs[sc++] = t->target;
        else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < nb) succs[sc++] = t->target;
            if (t->else_target < nb && t->else_target != t->target) succs[sc++] = t->else_target;
        }
        for (uint32_t i = 0; i < sc; ++i) {
            if (!reach[succs[i]]) { reach[succs[i]] = 1; q[qt++] = succs[i]; }
        }
    }

    /* 2. Compute exact dominator matrix dom[b * nb + d] = (d dominates b). */
    unsigned char *dom = arena_alloc(arena, (size_t)nb * nb);
    memset(dom, 0, (size_t)nb * nb);
    dom[0 * nb + 0] = 1;
    for (uint32_t b = 1; b < nb; ++b) {
        if (!reach[b]) continue;
        for (uint32_t d = 0; d < nb; ++d) dom[b * nb + d] = reach[d];
    }
    int changed = 1;
    while (changed) {
        changed = 0;
        for (uint32_t b = 1; b < nb; ++b) {
            if (!reach[b]) continue;
            unsigned char new_d_init = 0;
            for (uint32_t d = 0; d < nb; ++d) {
                if (d == b) continue;
                unsigned char all_p = 1;
                int has_p = 0;
                for (uint32_t p = 0; p < nb; ++p) {
                    if (!reach[p]) continue;
                    const MirTerm *pt = &fn->blocks[p].term;
                    int edge = (pt->kind == MIR_TERM_BR && pt->target == b) ||
                               (pt->kind == MIR_TERM_COND_BR && (pt->target == b || pt->else_target == b));
                    if (!edge) continue;
                    has_p = 1;
                    if (!dom[p * nb + d]) { all_p = 0; break; }
                }
                unsigned char nv = (has_p && all_p) ? 1 : 0;
                if (dom[b * nb + d] != nv) { dom[b * nb + d] = nv; changed = 1; }
                (void)new_d_init;
            }
            if (!dom[b * nb + b]) { dom[b * nb + b] = 1; changed = 1; }
        }
    }

    /* 3. Collect all natural back-edges (u -> h where h dominates u), grouped by header h. */
    uint32_t *hdrs = nb ? arena_alloc(arena, sizeof(*hdrs) * nb) : NULL;
    uint32_t hdr_cnt = 0;
    for (uint32_t u = 0; u < nb; ++u) {
        if (!reach[u]) continue;
        const MirTerm *t = &fn->blocks[u].term;
        uint32_t succs[2]; uint32_t sc = 0;
        if (t->kind == MIR_TERM_BR && t->target < nb) succs[sc++] = t->target;
        else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < nb) succs[sc++] = t->target;
            if (t->else_target < nb && t->else_target != t->target) succs[sc++] = t->else_target;
        }
        for (uint32_t i = 0; i < sc; ++i) {
            uint32_t h = succs[i];
            if (dom[u * nb + h]) {
                int seen = 0;
                for (uint32_t k = 0; k < hdr_cnt; ++k)
                    if (hdrs[k] == h) { seen = 1; break; }
                if (!seen) hdrs[hdr_cnt++] = h;
            }
        }
    }
    if (hdr_cnt == 0) return 1;

    NaturalLoop *loops = arena_alloc(arena, sizeof(*loops) * hdr_cnt);
    memset(loops, 0, sizeof(*loops) * hdr_cnt);

    for (uint32_t li = 0; li < hdr_cnt; ++li) {
        uint32_t h = hdrs[li];
        NaturalLoop *lp = &loops[li];
        lp->hdr_bb = h;
        lp->in_loop = arena_alloc(arena, nb);
        memset(lp->in_loop, 0, nb);
        lp->in_loop[h] = 1;

        uint32_t *be_srcs = nb ? arena_alloc(arena, sizeof(*be_srcs) * nb) : NULL;
        uint32_t be_cnt = 0;
        qh = 0; qt = 0;
        for (uint32_t u = 0; u < nb; ++u) {
            if (!reach[u] || !dom[u * nb + h]) continue;
            const MirTerm *t = &fn->blocks[u].term;
            int back = (t->kind == MIR_TERM_BR && t->target == h) ||
                       (t->kind == MIR_TERM_COND_BR && (t->target == h || t->else_target == h));
            if (!back) continue;
            be_srcs[be_cnt++] = u;
            if (!lp->in_loop[u]) { lp->in_loop[u] = 1; q[qt++] = u; }
        }
        while (qh < qt) {
            uint32_t cur = q[qh++];
            for (uint32_t p = 0; p < nb; ++p) {
                if (!reach[p] || lp->in_loop[p]) continue;
                const MirTerm *pt = &fn->blocks[p].term;
                int reaches = (pt->kind == MIR_TERM_BR && pt->target == cur) ||
                              (pt->kind == MIR_TERM_COND_BR && (pt->target == cur || pt->else_target == cur));
                if (reaches) { lp->in_loop[p] = 1; q[qt++] = p; }
            }
        }

        /* Single-entry check (reducibility): no reachable block outside loop may jump to b != h inside loop. */
        for (uint32_t p = 0; p < nb; ++p) {
            if (!reach[p] || lp->in_loop[p]) continue;
            const MirTerm *pt = &fn->blocks[p].term;
            if (pt->kind == MIR_TERM_BR && pt->target < nb &&
                lp->in_loop[pt->target] && pt->target != h) return 0;
            if (pt->kind == MIR_TERM_COND_BR) {
                if (pt->target < nb && lp->in_loop[pt->target] && pt->target != h) return 0;
                if (pt->else_target < nb && lp->in_loop[pt->else_target] && pt->else_target != h) return 0;
            }
        }

        /* Collect all modified locals across the entire natural loop (including inner loops!). */
        lp->mod_locals = arena_alloc(arena, lc ? lc : 1);
        memset(lp->mod_locals, 0, lc ? lc : 1);
        for (uint32_t bi = 0; bi < nb; ++bi) {
            if (!lp->in_loop[bi]) continue;
            const MirBlock *blk = &fn->blocks[bi];
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                if (!blk->insts[ii].is_ghost)
                    record_inst_mod_locals(fn, &blk->insts[ii], lp->mod_locals);
            }
        }

        /* Classify loop: (1) explicit @invariant/@decreases, (2) canonical counted `for`, (3) unmodeled caller. */
        if (fn->blocks[h].loop_invariant_expr || fn->blocks[h].loop_decreases_expr) {
            lp->kind = LOOP_ANNOTATED;
            lp->is_canon_total_ok = try_classify_canonical_for(fn, lp, be_srcs, be_cnt);
            if (!parse_loop_contract_exprs(arena, mod, fn, lp, check_total, err_buf, err_cap))
                return -1;
        } else if (try_classify_canonical_for(fn, lp, be_srcs, be_cnt)) {
            lp->kind = LOOP_CANONICAL;
        } else if (allow_unmodeled_loops) {
            lp->kind = LOOP_UNMODELED_CALLER;
        } else {
            return 0;
        }
    }

    *loops_out = loops;
    *loop_cnt_out = hdr_cnt;
    return 1;
}

/* =========================================================================
 * Per-Function Content-Addressed Merkle VC Cache (`.wky-cache/shards/`)
 * ========================================================================= */

static int vc_mkdir_p(const char *path) {
    char tmp[1024];
    size_t len = strlen(path);
    if (len == 0 || len >= sizeof(tmp)) return 0;
    memcpy(tmp, path, len + 1);
    for (char *p = tmp + 1; *p; ++p) {
        if (*p == '/') {
            *p = '\0';
            if (mkdir(tmp, 0755) != 0 && errno != EEXIST) return 0;
            *p = '/';
        }
    }
    if (mkdir(tmp, 0755) != 0 && errno != EEXIST) return 0;
    return 1;
}

static int cmp_cstr_ptr(const void *a, const void *b) {
    const char *sa = *(const char *const *)a;
    const char *sb = *(const char *const *)b;
    return strcmp(sa ? sa : "", sb ? sb : "");
}

static void collect_structs_from_type(const MirModule *mod, const MirType *t,
                                      StrVec *names, uint32_t depth) {
    if (!t || depth > 64) return;
    if (t->kind == MIR_TY_STRUCT && t->name) {
        if (strvec_contains(names, t->name)) return;
        strvec_push_unique(names, t->name);
        const MirStruct *s = mir_find_struct(mod, t->name);
        if (s) {
            for (uint32_t fi = 0; fi < s->field_count; ++fi)
                collect_structs_from_type(mod, s->fields[fi].type, names, depth + 1);
        }
        return;
    }
    if (t->inner) collect_structs_from_type(mod, t->inner, names, depth + 1);
    if (t->error) collect_structs_from_type(mod, t->error, names, depth + 1);
}

static void collect_spec_refs_in_expr(Arena *arena, const MirModule *mod, const char *expr,
                                      StrVec *spec_fns) {
    if (!expr) return;
    const char *p = expr;
    while (*p) {
        if (isalpha((unsigned char)*p) || *p == '_') {
            const char *s = p;
            while (*p && (isalnum((unsigned char)*p) || *p == '_')) p++;
            size_t len = (size_t)(p - s);
            const char *q = p;
            while (*q == ' ' || *q == '\t') q++;
            if (*q == '(' && len > 0) {
                char *nm = arena_alloc(arena, len + 1);
                memcpy(nm, s, len);
                nm[len] = '\0';
                const MirFunc *sf = mir_find_func(mod, nm);
                if (sf) strvec_push_unique(spec_fns, sf->name);
            }
        } else {
            p++;
        }
    }
}

/* Compute per-function Merkle VC cache key:
 *   SHA-256( header[checker_ver, mode, draft, eff_no_abort, eff_total, scc_members, cpc_sig, cpc_tree, solver_id]
 *          + fn normalized MIR body (no line/col, no proof_flags)
 *          + sorted direct callee SIGNATURES & CONTRACTS ONLY (NEVER opaque callee bodies!)
 *          + full bodies ONLY for transparent `@fuel(N)` callees & referenced spec/logical_size fns
 *          + sorted transitively referenced MirStruct definitions (fields, @inv, @align)
 *          + sorted SCC peer signatures & contracts ) */
static void compute_func_vc_key(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                const ContractCallGraph *cg, int fn_idx,
                                int eff_no_abort, int eff_total, int in_rec_cycle,
                                char out_hex[65]) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) { memset(out_hex, '0', 64); out_hex[64] = '\0'; return; }

    const char *mode_s = mod->strict_cert ? "cvc5_cpc_ethos" : "z3_qfbv";
    const char *solver_s = mod->strict_cert ? "cvc5-1.5.0+ethos-0.3.0" : "z3-bv";
    int is_draft = (mod->draft_mode || fn->assurance.is_draft) ? 1 : 0;
    fprintf(f, "wky_vc_key v3\nchecker_ver=%u\nmode=%s\nsolver=%s\ndraft=%d\neff_no_abort=%d\neff_total=%d\nin_rec=%d\nbounds_mode=%d\ncpc_sig=%s\ncpc_tree=%s\n",
            WKY_MIR_CHECKER_VERSION, mode_s, solver_s, is_draft,
            eff_no_abort, eff_total, in_rec_cycle, mod->bounds_check_mode,
            WKY_CPC_SIG_SHA256, WKY_CPC_TREE_SHA256);

    /* 1. Function's own normalized MIR body (line/col stripped by mir_print_func). */
    char *fbody = mir_print_func(arena, fn);
    fprintf(f, "---FN_BODY---\n%s", fbody);

    /* 2. Dynamic callee, spec-body, struct, and SCC-peer sets (zero silent truncation). */
    StrVec callees = {0}, spec_bodies = {0}, structs = {0}, scc_peers = {0};

    for (uint32_t pi = 0; pi < fn->param_count; ++pi)
        collect_structs_from_type(mod, fn->params[pi].type, &structs, 0);
    collect_structs_from_type(mod, fn->ret_type, &structs, 0);
    for (uint32_t li = 0; li < fn->local_count; ++li)
        collect_structs_from_type(mod, fn->locals[li].type, &structs, 0);

    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_CALL && in->callee_name)
                strvec_push_unique(&callees, in->callee_name);
        }
    }
    if (cg && fn_idx >= 0 && (uint32_t)fn_idx < cg->nf) {
        uint32_t cid = cg->scc_id[fn_idx];
        if (cg->scc_size[cid] > 1 || cg->self_loop[fn_idx]) {
            for (uint32_t u = 0; u < cg->nf; ++u) {
                if (cg->scc_id[u] == cid && u != (uint32_t)fn_idx)
                    strvec_push_unique(&scc_peers, cg->fns[u]->name);
            }
        }
    }
    if (callees.count > 1) qsort(callees.items, callees.count, sizeof(callees.items[0]), cmp_cstr_ptr);
    fprintf(f, "---CALLEE_SIGS---\n");
    for (uint32_t k = 0; k < callees.count; ++k) {
        const MirFunc *cf = mir_find_func(mod, callees.items[k]);
        if (cf) {
            char *csig = mir_print_func_sig(arena, cf);
            fputs(csig, f);
            for (uint32_t pi = 0; pi < cf->param_count; ++pi)
                collect_structs_from_type(mod, cf->params[pi].type, &structs, 0);
            collect_structs_from_type(mod, cf->ret_type, &structs, 0);
            if (cf->assurance.fuel > 0)
                strvec_push_unique(&spec_bodies, cf->name);
        } else {
            fprintf(f, "extern_missing %s\n", callees.items[k]);
        }
    }
    if (scc_peers.count > 0) {
        if (scc_peers.count > 1) qsort(scc_peers.items, scc_peers.count, sizeof(scc_peers.items[0]), cmp_cstr_ptr);
        fprintf(f, "---SCC_PEERS---\n");
        for (uint32_t k = 0; k < scc_peers.count; ++k) {
            const MirFunc *pf = mir_find_func(mod, scc_peers.items[k]);
            if (pf) fputs(mir_print_func_sig(arena, pf), f);
        }
    }

    collect_spec_refs_in_expr(arena, mod, fn->requires_expr, &spec_bodies);
    collect_spec_refs_in_expr(arena, mod, fn->ensures_expr, &spec_bodies);
    collect_spec_refs_in_expr(arena, mod, fn->ensures_ok_expr, &spec_bodies);
    collect_spec_refs_in_expr(arena, mod, fn->ensures_err_expr, &spec_bodies);
    collect_spec_refs_in_expr(arena, mod, fn->unique_mod_expr, &spec_bodies);
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        collect_spec_refs_in_expr(arena, mod, fn->blocks[bi].loop_invariant_expr, &spec_bodies);
        collect_spec_refs_in_expr(arena, mod, fn->blocks[bi].loop_decreases_expr, &spec_bodies);
    }
    if (fn->assurance.logical_size_fn) {
        const MirFunc *lf = mir_find_func(mod, fn->assurance.logical_size_fn);
        fprintf(f, "---LOGICAL_SIZE---\n");
        if (lf) fputs(mir_print_func(arena, lf), f);
        else fprintf(f, "missing %s\n", fn->assurance.logical_size_fn);
    }
    for (const MirGlobal *g = mod->globals; g; g = g->next) {
        if (mir_type_has_inv(mod, g->type))
            collect_structs_from_type(mod, g->type, &structs, 0);
    }
    for (uint32_t k = 0; k < structs.count; ++k) {
        const MirStruct *s = mir_find_struct(mod, structs.items[k]);
        if (s && s->inv_expr)
            collect_spec_refs_in_expr(arena, mod, s->inv_expr, &spec_bodies);
    }
    if (spec_bodies.count > 0) {
        for (uint32_t k = 0; k < spec_bodies.count; ++k) {
            const MirFunc *sf = mir_find_func(mod, spec_bodies.items[k]);
            if (!sf) continue;
            for (uint32_t bi = 0; bi < sf->block_count; ++bi) {
                for (uint32_t ii = 0; ii < sf->blocks[bi].inst_count; ++ii) {
                    const MirInst *in = &sf->blocks[bi].insts[ii];
                    if (in->op == MIR_OP_CALL && in->callee_name) {
                        const MirFunc *sub = mir_find_func(mod, in->callee_name);
                        if (sub && sub->assurance.is_spec_fn)
                            strvec_push_unique(&spec_bodies, sub->name);
                    }
                }
            }
        }
        if (spec_bodies.count > 1) qsort(spec_bodies.items, spec_bodies.count, sizeof(spec_bodies.items[0]), cmp_cstr_ptr);
        fprintf(f, "---SPEC_FN_BODIES---\n");
        for (uint32_t k = 0; k < spec_bodies.count; ++k) {
            const MirFunc *sf = mir_find_func(mod, spec_bodies.items[k]);
            if (sf) fputs(mir_print_func(arena, sf), f);
        }
    }

    /* Include global structs carrying @inv referenced by this function. */
    if (structs.count > 1) qsort(structs.items, structs.count, sizeof(structs.items[0]), cmp_cstr_ptr);
    fprintf(f, "---STRUCTS---\n");
    for (uint32_t k = 0; k < structs.count; ++k) {
        const MirStruct *s = mir_find_struct(mod, structs.items[k]);
        if (s) fputs(mir_print_struct(arena, s), f);
    }
    /* Include refinement type predicates referenced by this function or its callees. */
    fprintf(f, "---REFINEMENTS---\n");
    for (const MirRefinement *rf = mod->refinements; rf; rf = rf->next) {
        int used = (fn->ret_refinement && !strcmp(fn->ret_refinement, rf->name));
        for (uint32_t li = 0; li < fn->local_count && !used; ++li)
            if (fn->locals[li].refinement_name && !strcmp(fn->locals[li].refinement_name, rf->name)) used = 1;
        for (uint32_t k = 0; k < callees.count && !used; ++k) {
            const MirFunc *cf = mir_find_func(mod, callees.items[k]);
            if (!cf) continue;
            if (cf->ret_refinement && !strcmp(cf->ret_refinement, rf->name)) used = 1;
            for (uint32_t pi = 0; pi < cf->param_count && !used; ++pi)
                if (cf->params[pi].refinement_name && !strcmp(cf->params[pi].refinement_name, rf->name)) used = 1;
        }
        if (used) fprintf(f, "ref %s %s\n", rf->name, rf->pred_expr);
    }

    strvec_free(&callees);
    strvec_free(&spec_bodies);
    strvec_free(&structs);
    strvec_free(&scc_peers);
    fclose(f);
    still_sha256_hex((const unsigned char *)buf, sz, out_hex);
    free(buf);
}

static uint32_t count_func_insts(const MirFunc *fn) {
    uint32_t n = 0;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) n += fn->blocks[bi].inst_count;
    return n;
}

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static int is_valid_hex64(const char *s) {
    if (!s || strlen(s) != 64) return 0;
    for (int i = 0; i < 64; ++i)
        if (hex_nibble(s[i]) < 0) return 0;
    return 1;
}

/* Returns: 1 = verified cache HIT (and populates cand_proved & cand_proved_req), 0 = MISS, -1 = TAMPERED/CORRUPT (fail-closed). */
static int vc_cache_try_load(const char *cache_dir, const char *key_hex,
                             const MirModule *mod, const MirFunc *fn,
                             uint32_t total_insts,
                             unsigned char *cand_proved,
                             unsigned char *cand_proved_req,
                             int *cand_depth_proved,
                             char proof_digest_out[65],
                             char *err_buf, size_t err_cap) {
    char path[1024];
    snprintf(path, sizeof(path), "%s/%s.wvc", cache_dir, key_hex);
    FILE *f = fopen(path, "rb");
    if (!f) return 0; /* normal cache miss */

    fseek(f, 0, SEEK_END);
    long fsz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (fsz <= 0 || fsz > 1024 * 1024) {
        fclose(f);
        snprintf(err_buf, err_cap, "VC cache shard integrity FAILED (invalid size in '%s')", path);
        return -1;
    }
    char *raw = malloc((size_t)fsz + 1);
    if (!raw) { fclose(f); return 0; }
    size_t got = fread(raw, 1, (size_t)fsz, f);
    fclose(f);
    raw[got] = '\0';

    /* Locate `mac=` line at end and authenticate all preceding bytes + key_hex. */
    char *mac_line = strstr(raw, "\nmac=");
    if (!mac_line) {
        free(raw);
        snprintf(err_buf, err_cap, "VC cache shard integrity FAILED (missing MAC in '%s')", path);
        return -1;
    }
    size_t payload_len = (size_t)(mac_line - raw) + 1; /* include trailing '\n' before mac= */
    char file_mac[128] = "";
    {
        const char *mp = mac_line + 5;
        size_t mi = 0;
        while (mp[mi] && mp[mi] != '\n' && mp[mi] != '\r' && mi + 1 < sizeof(file_mac)) {
            file_mac[mi] = mp[mi];
            mi++;
        }
        file_mac[mi] = '\0';
    }
    if (!is_valid_hex64(file_mac)) {
        free(raw);
        snprintf(err_buf, err_cap, "VC cache shard integrity FAILED (malformed MAC in '%s')", path);
        return -1;
    }
    char *auth_buf = malloc(payload_len + 65);
    if (!auth_buf) { free(raw); return 0; }
    memcpy(auth_buf, raw, payload_len);
    memcpy(auth_buf + payload_len, key_hex, 64);
    char expect_mac[65];
    still_sha256_hex((const unsigned char *)auth_buf, payload_len + 64, expect_mac);
    free(auth_buf);
    if (strcmp(expect_mac, file_mac) != 0) {
        free(raw);
        snprintf(err_buf, err_cap,
                 "VC cache shard integrity FAILED (MAC mismatch / tampered shard '%s')", path);
        return -1;
    }

    /* Parse and cross-check every pinned field. */
    raw[payload_len] = '\0';
    const char *expect_mode = mod->strict_cert ? "cvc5_cpc_ethos" : "z3_qfbv";
    int saw_hdr = 0, saw_key = 0, saw_mode = 0, saw_ver = 0, saw_cpc = 0;
    int saw_status = 0, saw_func = 0, saw_insts = 0, saw_mask = 0, saw_req_mask = 0, saw_proof = 0;
    int saw_depth = 0;
    if (cand_depth_proved) *cand_depth_proved = 0;
    uint32_t expected_mask_bytes = (total_insts + 7u) / 8u;
    if (cand_proved && total_insts) memset(cand_proved, 0, total_insts);
    if (cand_proved_req && total_insts) memset(cand_proved_req, 0, total_insts);

    char *cur = raw;
    while (*cur) {
        char *nl = strchr(cur, '\n');
        if (nl) *nl = '\0';
        if (!strcmp(cur, "wky_vc_shard v3")) {
            saw_hdr = 1;
        } else if (!strncmp(cur, "depth_proved=", 13)) {
            if (cand_depth_proved) *cand_depth_proved = (strcmp(cur + 13, "1") == 0);
            if (strcmp(cur + 13, "0") != 0 && strcmp(cur + 13, "1") != 0) goto tamper;
            saw_depth = 1;
        } else if (!strncmp(cur, "key=", 4)) {
            if (strcmp(cur + 4, key_hex) != 0) goto tamper;
            saw_key = 1;
        } else if (!strncmp(cur, "mode=", 5)) {
            if (strcmp(cur + 5, expect_mode) != 0) goto tamper;
            saw_mode = 1;
        } else if (!strncmp(cur, "checker_ver=", 12)) {
            if ((uint32_t)strtoul(cur + 12, NULL, 10) != WKY_MIR_CHECKER_VERSION) goto tamper;
            saw_ver = 1;
        } else if (!strncmp(cur, "cpc_tree=", 9)) {
            if (strcmp(cur + 9, WKY_CPC_TREE_SHA256) != 0) goto tamper;
            saw_cpc = 1;
        } else if (!strncmp(cur, "status=", 7)) {
            if (strcmp(cur + 7, "OK") != 0) goto tamper;
            saw_status = 1;
        } else if (!strncmp(cur, "func=", 5)) {
            if (strcmp(cur + 5, fn->name) != 0) goto tamper;
            saw_func = 1;
        } else if (!strncmp(cur, "total_insts=", 12)) {
            if ((uint32_t)strtoul(cur + 12, NULL, 10) != total_insts) goto tamper;
            saw_insts = 1;
        } else if (!strncmp(cur, "proof_digest=", 13)) {
            if (!is_valid_hex64(cur + 13)) goto tamper;
            if (proof_digest_out) {
                memcpy(proof_digest_out, cur + 13, 64);
                proof_digest_out[64] = '\0';
            }
            saw_proof = 1;
        } else if (!strncmp(cur, "trap_free_hex=", 14)) {
            const char *hx = cur + 14;
            if (strlen(hx) != (size_t)expected_mask_bytes * 2u) goto tamper;
            for (uint32_t bi = 0; bi < expected_mask_bytes; ++bi) {
                int hi = hex_nibble(hx[bi * 2]);
                int lo = hex_nibble(hx[bi * 2 + 1]);
                if (hi < 0 || lo < 0) goto tamper;
                unsigned char byte_val = (unsigned char)((hi << 4) | lo);
                for (uint32_t bit = 0; bit < 8; ++bit) {
                    uint32_t idx = bi * 8u + bit;
                    if (idx < total_insts && cand_proved && (byte_val & (1u << bit)))
                        cand_proved[idx] = 1;
                }
            }
            saw_mask = 1;
        } else if (!strncmp(cur, "req_free_hex=", 13)) {
            const char *hx = cur + 13;
            if (strlen(hx) != (size_t)expected_mask_bytes * 2u) goto tamper;
            for (uint32_t bi = 0; bi < expected_mask_bytes; ++bi) {
                int hi = hex_nibble(hx[bi * 2]);
                int lo = hex_nibble(hx[bi * 2 + 1]);
                if (hi < 0 || lo < 0) goto tamper;
                unsigned char byte_val = (unsigned char)((hi << 4) | lo);
                for (uint32_t bit = 0; bit < 8; ++bit) {
                    uint32_t idx = bi * 8u + bit;
                    if (idx < total_insts && cand_proved_req && (byte_val & (1u << bit)))
                        cand_proved_req[idx] = 1;
                }
            }
            saw_req_mask = 1;
        }
        if (!nl) break;
        cur = nl + 1;
    }

    free(raw);
    if (!saw_hdr || !saw_key || !saw_mode || !saw_ver || !saw_cpc ||
        !saw_status || !saw_func || !saw_insts || !saw_mask || !saw_req_mask || !saw_proof || !saw_depth) {
        snprintf(err_buf, err_cap, "VC cache shard integrity FAILED (incomplete fields in '%s')", path);
        return -1;
    }
    return 1;

tamper:
    free(raw);
    snprintf(err_buf, err_cap,
             "VC cache shard integrity FAILED (field mismatch / tampered shard '%s')", path);
    return -1;
}

static int vc_cache_save(const char *cache_dir, const char *key_hex,
                         const MirModule *mod, const MirFunc *fn,
                         uint32_t total_insts,
                         const unsigned char *cand_proved,
                         const unsigned char *cand_proved_req,
                         int depth_proved,
                         const char proof_digest[65]) {
    if (!vc_mkdir_p(cache_dir)) return 0;
    const char *mode_s = mod->strict_cert ? "cvc5_cpc_ethos" : "z3_qfbv";
    uint32_t mask_bytes = (total_insts + 7u) / 8u;
    char *mask_hex = malloc((size_t)mask_bytes * 2u + 1u);
    char *req_hex = malloc((size_t)mask_bytes * 2u + 1u);
    if (!mask_hex || !req_hex) { free(mask_hex); free(req_hex); return 0; }
    static const char hex[] = "0123456789abcdef";
    int allow_flags = (!mod->draft_mode && !fn->assurance.is_draft);
    for (uint32_t bi = 0; bi < mask_bytes; ++bi) {
        unsigned char b = 0, rb = 0;
        if (allow_flags) {
            for (uint32_t bit = 0; bit < 8; ++bit) {
                uint32_t idx = bi * 8u + bit;
                if (idx < total_insts) {
                    if (cand_proved && cand_proved[idx]) b |= (unsigned char)(1u << bit);
                    if (cand_proved_req && cand_proved_req[idx]) rb |= (unsigned char)(1u << bit);
                }
            }
        }
        mask_hex[bi * 2]     = hex[(b >> 4) & 0xF];
        mask_hex[bi * 2 + 1] = hex[b & 0xF];
        req_hex[bi * 2]      = hex[(rb >> 4) & 0xF];
        req_hex[bi * 2 + 1]  = hex[rb & 0xF];
    }
    mask_hex[mask_bytes * 2u] = '\0';
    req_hex[mask_bytes * 2u] = '\0';

    char *payload = NULL;
    size_t psz = 0;
    FILE *pf = open_memstream(&payload, &psz);
    if (!pf) { free(mask_hex); free(req_hex); return 0; }
    fprintf(pf,
            "wky_vc_shard v3\n"
            "key=%s\n"
            "mode=%s\n"
            "checker_ver=%u\n"
            "cpc_tree=%s\n"
            "status=OK\n"
            "func=%s\n"
            "total_insts=%u\n"
            "trap_free_hex=%s\n"
            "req_free_hex=%s\n"
            "depth_proved=%d\n"
            "proof_digest=%s\n",
            key_hex, mode_s, WKY_MIR_CHECKER_VERSION, WKY_CPC_TREE_SHA256,
            fn->name, total_insts, mask_hex, req_hex, depth_proved ? 1 : 0, proof_digest);
    fclose(pf);
    free(mask_hex);
    free(req_hex);

    char *auth_buf = malloc(psz + 65);
    if (!auth_buf) { free(payload); return 0; }
    memcpy(auth_buf, payload, psz);
    memcpy(auth_buf + psz, key_hex, 64);
    char mac_hex[65];
    still_sha256_hex((const unsigned char *)auth_buf, psz + 64, mac_hex);
    free(auth_buf);

    char final_path[1024], tmp_path[1100];
    snprintf(final_path, sizeof(final_path), "%s/%s.wvc", cache_dir, key_hex);
    snprintf(tmp_path, sizeof(tmp_path), "%s/.%s.tmp.%ld", cache_dir, key_hex, (long)getpid());
    FILE *wf = fopen(tmp_path, "wb");
    if (!wf) { free(payload); return 0; }
    int ok = (fwrite(payload, 1, psz, wf) == psz) &&
             (fprintf(wf, "mac=%s\n", mac_hex) > 0);
    if (fclose(wf) != 0) ok = 0;
    free(payload);
    if (!ok) { unlink(tmp_path); return 0; }
    if (rename(tmp_path, final_path) != 0) { unlink(tmp_path); return 0; }
    return 1;
}

static char *dx_to_smt_str(Arena *arena, const DxNode *n,
                           const DxSubst *substs, uint32_t subst_cnt) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *mf = open_memstream(&buf, &sz);
    if (!mf) return "false";
    dx_emit_smt(mf, n, "v_", substs, subst_cnt);
    fclose(mf);
    char *res = arena_strdup(arena, buf);
    free(buf);
    return res;
}

static char *dx_to_smt_measure66_str(Arena *arena, const DxNode *n,
                                     const DxSubst *substs, uint32_t subst_cnt) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *mf = open_memstream(&buf, &sz);
    if (!mf) return "(_ bv0 66)";
    dx_emit_smt_measure66(mf, n, "v_", substs, subst_cnt);
    fclose(mf);
    char *res = arena_strdup(arena, buf);
    free(buf);
    return res;
}

static int dx_refs_all_bound(const DxNode *n, const DxSubst *substs, uint32_t subst_cnt) {
    uint32_t cap = 64, cnt = 0;
    const char **refs = malloc(sizeof(*refs) * cap);
    if (!refs) return 0;
    /* Collect all refs dynamically via helper closure (grow up to 4096). */
    while (1) {
        cnt = 0;
        dx_collect_all_refs(n, refs, &cnt, cap);
        if (cnt < cap) break;
        if (cap >= 65536u) { free(refs); return 0; }
        cap *= 2;
        const char **nr = realloc(refs, sizeof(*nr) * cap);
        if (!nr) { free(refs); return 0; }
        refs = nr;
    }
    int ok = 1;
    for (uint32_t r = 0; r < cnt; ++r) {
        int found = 0;
        for (uint32_t s = 0; s < subst_cnt; ++s) {
            if (!strcmp(substs[s].name, refs[r])) { found = 1; break; }
        }
        if (!found) { ok = 0; break; }
    }
    free(refs);
    return ok;
}

static int contract_scalar_arr_info(const MirType *t, uint64_t *len_out, DxSort *elem_sort_out) {
    if (!t || t->kind != MIR_TY_ARRAY || !t->inner ||
        t->array_len == 0 || t->array_len > CONTRACT_SCALAR_ARR_MAX)
        return 0;
    DxSort es;
    if (!contract_val_sort(t->inner, &es) ||
        (es.kind != DX_SORT_BV && es.kind != DX_SORT_BOOL && es.kind != DX_SORT_FLOAT))
        return 0;
    if (len_out) *len_out = t->array_len;
    if (elem_sort_out) *elem_sort_out = es;
    return 1;
}

static int contract_arr_all_valid(const SymVal *astate, const ScalarArr *sa) {
    for (uint64_t k = 0; k < sa->len; ++k)
        if (!astate[sa->elem_off + k].valid) return 0;
    return 1;
}

static const char *const *clone_arr_state_syms(Arena *arena, const SymVal *astate, const ScalarArr *sa) {
    const char **cp = arena_alloc(arena, sizeof(*cp) * sa->len);
    for (uint64_t k = 0; k < sa->len; ++k) cp[k] = astate[sa->elem_off + k].sym;
    return cp;
}

static const char *const *clone_arr_entry_syms(Arena *arena, const ScalarArr *sa) {
    const char **cp = arena_alloc(arena, sizeof(*cp) * sa->len);
    for (uint64_t k = 0; k < sa->len; ++k) cp[k] = sa->entry_elems[k];
    return cp;
}

static int build_loop_substs(Arena *arena, uint32_t lc,
                             const NaturalLoop *lp,
                             const SymVal *state,
                             const TrackedField *tfields, uint32_t tf_count,
                             const SymVal *fstate,
                             const ScalarArr *sarrs, uint32_t sa_count,
                             const SymVal *astate,
                             const DxNode *target_node,
                             SubstVec *sv_out) {
    sv_out->count = 0;
    for (uint32_t k = 0; k < lp->lvar_cnt; ++k) {
        uint32_t lid = lp->lvar_local_ids[k];
        if (lid >= lc) continue;
        int sai = find_scalar_arr(sarrs, sa_count, lid);
        if (sai >= 0) {
            if (contract_arr_all_valid(astate, &sarrs[sai])) {
                substvec_push_arr(sv_out, lp->lvars[k].name,
                                  clone_arr_state_syms(arena, astate, &sarrs[sai]),
                                  sarrs[sai].len, sarrs[sai].elem_sort);
            }
            continue;
        }
        if (state[lid].valid) {
            const char *cs = coerce_sym_bv(arena, state[lid], lp->lvars[k].sort);
            if (cs) substvec_push(sv_out, lp->lvars[k].name, cs, lp->lvars[k].sort);
        }
        for (uint32_t fi = 0; fi < tf_count; ++fi) {
            if (tfields[fi].local_id != lid || tfields[fi].has_elem_idx || !fstate[fi].valid) continue;
            substvec_push(sv_out,
                          fmt_arena(arena, "%s__%s", lp->lvars[k].name, tfields[fi].field_name),
                          fstate[fi].sym, tfields[fi].sort);
        }
    }
    return dx_refs_all_bound(target_node, sv_out->subs, sv_out->count);
}

static int dx_node_runtime_evaluable(const DxNode *n, int depth) {
    if (!n || depth > 64) return 0;
    if (n->is_post) return 0;
    switch (n->kind) {
    case DX_BOOL:
    case DX_INT:
    case DX_VAR:
        return 1;
    case DX_FIELD:
        return dx_node_runtime_evaluable(n->lhs, depth + 1);
    case DX_INDEX:
        return 0;
    case DX_ITE:
        return dx_node_runtime_evaluable(n->cond, depth + 1) &&
               dx_node_runtime_evaluable(n->lhs, depth + 1) &&
               dx_node_runtime_evaluable(n->rhs, depth + 1);
    case DX_UNOP:
        return dx_node_runtime_evaluable(n->lhs, depth + 1);
    case DX_BINOP:
        return dx_node_runtime_evaluable(n->lhs, depth + 1) &&
               dx_node_runtime_evaluable(n->rhs, depth + 1);
    }
    return 0;
}

static int struct_inv_runtime_evaluable(Arena *arena, const MirModule *mod,
                                        const MirStruct *s, int depth) {
    if (!s || depth > 32 || s->is_opaque) return 1;
    if (s->inv_expr && s->inv_expr[0]) {
        DxVarVec vars = {0};
        for (uint32_t fi = 0; fi < s->field_count; ++fi) {
            DxSort fs;
            if (!contract_val_sort(s->fields[fi].type, &fs)) continue;
            dxvarvec_push(&vars, (DxVar){ .name = s->fields[fi].name, .sort = fs, .mir_type = s->fields[fi].type });
        }
        DxNode *inv = NULL;
        int esc = 0;
        char err[256] = "";
        int ok = dx_parse_and_check(arena, mod, s->inv_expr, vars.items, vars.count, 0, 0, 1,
                                    &inv, NULL, &esc, err, sizeof(err)) &&
                 dx_node_runtime_evaluable(inv, 0);
        free(vars.items);
        if (!ok) return 0;
    }
    for (uint32_t fi = 0; fi < s->field_count; ++fi) {
        const MirType *ft = s->fields[fi].type;
        if (ft && ft->kind == MIR_TY_STRUCT) {
            if (!struct_inv_runtime_evaluable(arena, mod, mir_find_struct(mod, ft->name), depth + 1))
                return 0;
        }
    }
    return 1;
}

int wky_mir_func_requires_is_runtime_evaluable(Arena *arena, const MirModule *mod, const MirFunc *fn) {
    if (!mod || !fn) return 1;
    if (fn->requires_expr && fn->requires_expr[0]) {
        DxVarVec vars = {0};
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            DxSort ps;
            if (!contract_val_sort(fn->params[pi].type, &ps)) continue;
            dxvarvec_push(&vars, (DxVar){ .name = fn->params[pi].name, .sort = ps, .mir_type = fn->params[pi].type });
        }
        DxNode *req = NULL;
        int esc = 0;
        char err[256] = "";
        int ok = dx_parse_and_check(arena, mod, fn->requires_expr, vars.items, vars.count, 0, 0, 1,
                                    &req, NULL, &esc, err, sizeof(err)) &&
                 dx_node_runtime_evaluable(req, 0);
        free(vars.items);
        if (!ok) return 0;
    }
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (fn->params[pi].mode == MIR_MODE_OUT) continue;
        const MirType *pt = fn->params[pi].type;
        if (pt && (pt->kind == MIR_TY_VIEW_REF || pt->kind == MIR_TY_OWNER || pt->kind == MIR_TY_HEAP))
            pt = pt->inner;
        if (pt && pt->kind == MIR_TY_STRUCT) {
            if (!struct_inv_runtime_evaluable(arena, mod, mir_find_struct(mod, pt->name), 0))
                return 0;
        } else if (pt && pt->kind == MIR_TY_ARRAY && pt->inner && pt->inner->kind == MIR_TY_STRUCT) {
            if (mir_type_has_inv(mod, pt)) return 0;
        }
    }
    return 1;
}

static int parse_struct_inv_node(Arena *arena, const MirModule *mod, const MirStruct *s,
                                 DxNode **out, char *err_buf, size_t err_cap) {
    *out = NULL;
    if (!s || !s->inv_expr || !s->inv_expr[0] || s->is_opaque) return 1;
    DxVarVec vars = {0};
    for (uint32_t fi = 0; fi < s->field_count; ++fi) {
        DxSort fs;
        if (!contract_val_sort(s->fields[fi].type, &fs)) continue;
        dxvarvec_push(&vars, (DxVar){ .name = s->fields[fi].name, .sort = fs, .mir_type = s->fields[fi].type });
    }
    int esc = 0;
    int ok = dx_parse_and_check(arena, mod, s->inv_expr, vars.items, vars.count, 0, 0, 1,
                                out, NULL, &esc, err_buf, err_cap);
    free(vars.items);
    if (!ok) return 0;
    if (dx_has_post(*out)) {
        snprintf(err_buf, err_cap, "struct '%s' @inv(...) cannot use post(...)", s->name);
        return 0;
    }
    return 1;
}

/* Returns 1 if every applicable @inv obligation was emitted/assumed,
 * 0 if any @inv could not be statically checked/assumed (fail-closed for caller proof flag). */
static int emit_local_inv(Arena *arena, const MirModule *mod, const MirFunc *fn,
                          FILE *df, Obligation **obs_p, uint32_t *ob_cnt_p, uint32_t *ob_cap_p,
                          const char *pc_sym, uint32_t lid, const MirType *ty,
                          int has_elem_idx, uint64_t elem_idx,
                          const TrackedField *tfields, uint32_t tf_count,
                          const SymVal *fstate, int is_assume,
                          uint32_t line, uint32_t col, const char *ctx_desc) {
    if (!ty || !mir_type_has_inv(mod, ty)) return 1;
    if (ty->kind == MIR_TY_VIEW_REF || ty->kind == MIR_TY_OWNER || ty->kind == MIR_TY_HEAP) {
        return emit_local_inv(arena, mod, fn, df, obs_p, ob_cnt_p, ob_cap_p, pc_sym,
                              lid, ty->inner, has_elem_idx, elem_idx, tfields, tf_count, fstate,
                              is_assume, line, col, ctx_desc);
    }
    if (ty->kind == MIR_TY_ARRAY && ty->inner && mir_type_has_inv(mod, ty->inner)) {
        if (has_elem_idx || ty->array_len > 64) {
            if (!is_assume) {
                if (*ob_cnt_p == *ob_cap_p) {
                    uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                    Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                    if (!no) abort();
                    *obs_p = no; *ob_cap_p = nc;
                }
                (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                    .pc = pc_sym, .cond = "false", .line = line, .col = col,
                    .kind = "invariant", .expr = "array element @inv",
                    .desc = fmt_arena(arena, "cannot statically verify @inv on large/nested array in %s (fail-closed)", ctx_desc),
                    .hint = "use a smaller fixed-size array (<= 64) or check invariants per element"
                };
            }
            return 0;
        }
        int all_ok = 1;
        for (uint64_t ei = 0; ei < ty->array_len; ++ei) {
            if (!emit_local_inv(arena, mod, fn, df, obs_p, ob_cnt_p, ob_cap_p, pc_sym,
                                lid, ty->inner, 1, ei, tfields, tf_count, fstate,
                                is_assume, line, col, ctx_desc))
                all_ok = 0;
        }
        return all_ok;
    }
    if (ty->kind != MIR_TY_STRUCT || !ty->name) return 1;
    const MirStruct *s = mir_find_struct(mod, ty->name);
    if (!s || s->is_opaque) return 1;
    int all_ok = 1;
    if (s->inv_expr && s->inv_expr[0]) {
        DxNode *inv_n = NULL;
        char ierr[256] = "";
        int ok = parse_struct_inv_node(arena, mod, s, &inv_n, ierr, sizeof(ierr));
        if (!ok) {
            if (!is_assume) {
                if (*ob_cnt_p == *ob_cap_p) {
                    uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                    Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                    if (!no) abort();
                    *obs_p = no; *ob_cap_p = nc;
                }
                (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                    .pc = pc_sym, .cond = "false", .line = line, .col = col,
                    .kind = "invariant", .expr = s->inv_expr,
                    .desc = fmt_arena(arena, "invalid struct '%s' @inv(%s): %s", s->name, s->inv_expr, ierr),
                    .hint = "write @inv(...) using the struct's scalar field names"
                };
            }
            return 0;
        }
        SubstVec sv = {0};
        for (uint32_t fi = 0; fi < s->field_count; ++fi) {
            int tfi = find_tracked_field_elem(tfields, tf_count, lid, fi, has_elem_idx, elem_idx);
            if (tfi >= 0 && fstate[tfi].valid) {
                substvec_push(&sv, s->fields[fi].name, fstate[tfi].sym, fstate[tfi].sort);
            }
        }
        int bound = dx_refs_all_bound(inv_n, sv.subs, sv.count);
        if (bound) {
            char *inv_smt = dx_to_smt_str(arena, inv_n, sv.subs, sv.count);
            if (is_assume) {
                fprintf(df, "(assert (=> %s %s))\n", pc_sym, inv_smt);
            } else {
                if (*ob_cnt_p == *ob_cap_p) {
                    uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                    Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                    if (!no) abort();
                    *obs_p = no; *ob_cap_p = nc;
                }
                (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                    .pc = pc_sym, .cond = inv_smt, .line = line, .col = col,
                    .kind = "invariant", .expr = s->inv_expr,
                    .desc = fmt_arena(arena, "struct '%s' invariant @inv(%s) may be violated (%s)",
                                      s->name, s->inv_expr, ctx_desc),
                    .hint = "restore or establish the struct @inv(...) before construction completes, calls, or returns"
                };
            }
        } else {
            all_ok = 0;
            if (!is_assume) {
                if (*ob_cnt_p == *ob_cap_p) {
                    uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                    Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                    if (!no) abort();
                    *obs_p = no; *ob_cap_p = nc;
                }
                (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                    .pc = pc_sym, .cond = "false", .line = line, .col = col,
                    .kind = "invariant", .expr = s->inv_expr,
                    .desc = fmt_arena(arena, "struct '%s' invariant @inv(%s) references unmodeled state (%s, fail-closed)",
                                      s->name, s->inv_expr, ctx_desc),
                    .hint = "initialize all @inv(...) fields with modeled scalar expressions"
                };
            }
        }
        substvec_free(&sv);
    }
    /* Nested struct field invariants are checked at nested FINISH_STRUCT;
     * mark all_ok = 0 when a struct contains an un-inlined nested @inv field
     * so callers keep runtime entry checks until nested field paths are flattened. */
    for (uint32_t fi = 0; fi < s->field_count; ++fi) {
        if (mir_type_has_inv(mod, s->fields[fi].type)) {
            all_ok = 0;
            break;
        }
    }
    return all_ok;
}

static const char *resolve_sym_idx64(Arena *arena, uint32_t lc, const SymVal *state,
                                     const MirSymExpr *ix) {
    if (!ix) return NULL;
    if (ix->kind == MIR_SYM_CONST && ix->value >= 0)
        return fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)ix->value);
    if ((ix->kind == MIR_SYM_LOCAL || ix->kind == MIR_SYM_AFFINE) &&
        ix->local_id < lc && state[ix->local_id].valid) {
        DxSort u64s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        const char *isym = coerce_sym_bv(arena, state[ix->local_id], u64s);
        if (!isym) return NULL;
        if (ix->kind == MIR_SYM_AFFINE) {
            if (ix->scale != 1)
                isym = fmt_arena(arena, "(bvmul %s (_ bv%llu 64))",
                                 isym, (unsigned long long)(uint64_t)ix->scale);
            if (ix->value != 0)
                isym = fmt_arena(arena, "(bvadd %s (_ bv%llu 64))",
                                 isym, (unsigned long long)(uint64_t)ix->value);
        }
        return isym;
    }
    return NULL;
}

static void check_loop_backedge(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                FILE *df, Obligation **obs_p, uint32_t *ob_cnt_p, uint32_t *ob_cap_p,
                                const char *pc_sym, const NaturalLoop *blp,
                                const SymVal *state,
                                const TrackedField *tfields, uint32_t tf_count,
                                const SymVal *fstate,
                                const ScalarArr *sarrs, uint32_t sa_count,
                                const SymVal *astate,
                                int check_total, uint32_t bln, uint32_t col,
                                char *err_buf, size_t err_cap) {
    uint32_t lc = fn->local_count;
    #define BE_PUSH_OB(cond_s, knd, ex, dsc, hnt) do { \
        fflush(df); \
        long _bep = ftell(df); \
        if (*ob_cnt_p == *ob_cap_p) { \
            uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32; \
            Obligation *no = realloc(*obs_p, sizeof(*no) * nc); \
            if (!no) abort(); \
            *obs_p = no; *ob_cap_p = nc; \
        } \
        (*obs_p)[(*ob_cnt_p)++] = (Obligation){ \
            .pc = pc_sym, .cond = (cond_s), .line = bln, .col = col, \
            .kind = (knd), .expr = (ex), .desc = (dsc), .hint = (hnt), \
            .decl_len = (_bep > 0) ? (size_t)_bep : 0 }; \
    } while (0)

    if (blp->kind == LOOP_ANNOTATED) {
        SubstVec bsv = {0};
        if (build_loop_substs(arena, lc, blp, state, tfields, tf_count, fstate,
                              sarrs, sa_count, astate, blp->inv_node, &bsv)) {
            DxDefinedOb *ldefs = NULL; uint32_t ldcnt = 0;
            dx_collect_definedness(arena, blp->inv_node, "v_", bsv.subs, bsv.count, "true", &ldefs, &ldcnt);
            for (uint32_t di = 0; di < ldcnt; ++di) {
                if (*ob_cnt_p == *ob_cap_p) {
                    uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                    Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                    if (no) { *obs_p = no; *ob_cap_p = nc; }
                }
                const char *gpc = (!strcmp(ldefs[di].guard_smt, "true"))
                                      ? pc_sym : fmt_arena(arena, "(and %s %s)", pc_sym, ldefs[di].guard_smt);
                if (*ob_cnt_p < *ob_cap_p)
                    (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                        .pc = gpc, .cond = ldefs[di].smt_pred, .line = bln, .col = col,
                        .kind = ldefs[di].kind, .expr = blp->inv_expr,
                        .desc = fmt_arena(arena, "%s (loop @invariant(%s))", ldefs[di].desc, blp->inv_expr),
                        .hint = "guard division/modulo/shift/index inside loop @invariant(...)"
                    };
            }
            char *inv_b = dx_to_smt_str(arena, blp->inv_node, bsv.subs, bsv.count);
            BE_PUSH_OB(inv_b, "loop_invariant", blp->inv_expr,
                       fmt_arena(arena, "loop @invariant(%s) may not be preserved on back-edge", blp->inv_expr),
                       "strengthen @invariant(...) or fix loop body mutations");
        } else {
            BE_PUSH_OB("false", "loop_invariant", blp->inv_expr,
                       fmt_arena(arena, "loop @invariant(%s) references unmodeled state on back-edge", blp->inv_expr),
                       "keep all invariant variables modeled inside the loop body");
        }
        substvec_free(&bsv);

        /* Check struct @inv on loop-modified locals before returning to loop header. */
        for (uint32_t li = 0; li < lc; ++li) {
            if (blp->mod_locals[li] && mir_type_has_inv(mod, fn->locals[li].type)) {
                (void)emit_local_inv(arena, mod, fn, df, obs_p, ob_cnt_p, ob_cap_p, pc_sym,
                                     li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                     0, bln, col, "loop back-edge");
            }
        }

        if (blp->dec_tuple.count > 0) {
            int ok_dec = (blp->entry_dec_smt != NULL);
            const char **back_smts = arena_alloc(arena, sizeof(const char *) * blp->dec_tuple.count);
            for (uint32_t di = 0; di < blp->dec_tuple.count && ok_dec; ++di) {
                SubstVec dsv = {0};
                if (!blp->entry_dec_smt[di] ||
                    !build_loop_substs(arena, lc, blp, state, tfields, tf_count, fstate,
                                       sarrs, sa_count, astate, blp->dec_tuple.nodes[di], &dsv)) {
                    ok_dec = 0;
                } else {
                    back_smts[di] = dx_to_smt_measure66_str(arena, blp->dec_tuple.nodes[di],
                                                            dsv.subs, dsv.count);
                }
                substvec_free(&dsv);
            }
            if (!ok_dec) {
                BE_PUSH_OB("false", "termination", blp->dec_expr,
                           fmt_arena(arena, "loop @decreases(%s) could not be evaluated (fail-closed)", blp->dec_expr),
                           "ensure all variables in @decreases(...) are modeled integers");
            } else {
                for (uint32_t di = 0; di < blp->dec_tuple.count; ++di) {
                    BE_PUSH_OB(fmt_arena(arena, "(bvsge %s (_ bv0 66))", blp->entry_dec_smt[di]),
                               "termination", blp->dec_expr,
                               fmt_arena(arena, "loop @decreases(%s) may be negative", blp->dec_expr),
                               "ensure the termination measure is >= 0 on every iteration");
                    BE_PUSH_OB(fmt_arena(arena, "(bvsge %s (_ bv0 66))", back_smts[di]),
                               "termination", blp->dec_expr,
                               fmt_arena(arena, "loop @decreases(%s) becomes negative after iteration", blp->dec_expr),
                               "ensure the termination measure stays >= 0 after each iteration");
                }
                const char *lex_lt = build_lex_lt_smt(arena, back_smts, blp->entry_dec_smt, blp->dec_tuple.count);
                BE_PUSH_OB(lex_lt, "termination", blp->dec_expr,
                           fmt_arena(arena, "loop @decreases(%s) does not strictly decrease", blp->dec_expr),
                           "ensure each loop iteration strictly decreases the @decreases(...) measure lexicographically");
            }
            (void)err_buf; (void)err_cap;
            return;
        }
    }
    if ((blp->kind == LOOP_CANONICAL || (blp->kind == LOOP_ANNOTATED && blp->is_canon_total_ok)) &&
        check_total && blp->canon_iv_entry_sym &&
        blp->iv_local < lc && state[blp->iv_local].valid) {
        DxSort ivs = state[blp->iv_local].sort;
        if (ivs.kind == DX_SORT_BV && ivs.width > 0 && ivs.width < 66) {
            const char *ext = ivs.is_signed ? "sign_extend" : "zero_extend";
            uint32_t d = 66u - ivs.width;
            BE_PUSH_OB(fmt_arena(arena, "(%s ((_ %s %u) %s) ((_ %s %u) %s))",
                                 blp->step_const < 0 ? "bvslt" : "bvsgt",
                                 ext, d, state[blp->iv_local].sym, ext, d, blp->canon_iv_entry_sym),
                       "termination", "iv increases without wraparound",
                       "counted loop induction variable may wrap around under @total",
                       "bound the loop range so the step cannot overflow");
        }
    }
    #undef BE_PUSH_OB
}

static void emit_ob_decls_slice(FILE *f, const char *decls_and_defs,
                                size_t full_len, size_t decl_len, int tighten_bv) {
    size_t use_len = (decl_len > 0 && decl_len <= full_len) ? decl_len : full_len;
    if (tighten_bv && use_len >= 20 && !strncmp(decls_and_defs, "(set-logic QF_UFBV)\n", 20)) {
        char *tmp = malloc(use_len + 1u);
        if (tmp) {
            memcpy(tmp, decls_and_defs, use_len);
            tmp[use_len] = '\0';
            if (!strstr(tmp + 20, "(declare-fun ") &&
                !strstr(tmp + 20, "FloatingPoint") &&
                !strstr(tmp + 20, "Array") &&
                !strstr(tmp + 20, " Int") &&
                !strstr(tmp + 20, "fp.")) {
                fputs("(set-logic QF_BV)\n", f);
                fwrite(tmp + 20, 1, use_len - 20, f);
                free(tmp);
                return;
            }
            free(tmp);
        }
    }
    fwrite(decls_and_defs, 1, use_len, f);
}

static WkyContractStatus run_obligations_z3(Arena *arena,
                                            const MirModule *mod,
                                            const char *decls_and_defs,
                                            const Obligation *obs, uint32_t ob_count,
                                            const char *func_name,
                                            uint32_t *obs_checked_out,
                                            char proof_digest_out[65],
                                            WkyContractDiag *diag_out,
                                            char *err_buf, size_t err_cap) {
    if (obs_checked_out) *obs_checked_out += ob_count;
    if (ob_count == 0) {
        still_sha256_hex((const unsigned char *)"trivial_ok", 10, proof_digest_out);
        return WKY_CONTRACT_OK;
    }
    char *smt = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&smt, &sz);
    if (!f) {
        snprintf(err_buf, err_cap, "open_memstream failed");
        return WKY_CONTRACT_SOLVER_ERROR;
    }
    fputs(decls_and_defs, f);
    if (ob_count == 1) {
        fprintf(f, "(assert (and %s (not %s)))\n(check-sat)\n", obs[0].pc, obs[0].cond);
    } else {
        fputs("(assert (or", f);
        for (uint32_t i = 0; i < ob_count; ++i) {
            fprintf(f, " (and %s (not %s))", obs[i].pc, obs[i].cond);
        }
        fputs("))\n(check-sat)\n", f);
    }
    fclose(f);

    still_sha256_hex((const unsigned char *)smt, sz, proof_digest_out);

    const char *dump_vc = getenv("WKY_DUMP_VC_SMT");
    if (dump_vc && *dump_vc) {
        FILE *df = fopen(dump_vc, "w");
        if (df) { fputs(smt, df); fclose(df); }
    }

    size_t full_decls_len = strlen(decls_and_defs);
    int has_interleaved_assert = 0;
    for (uint32_t i = 0; i < ob_count; ++i) {
        if (obs[i].decl_len > 0 && obs[i].decl_len < full_decls_len &&
            strstr(decls_and_defs + obs[i].decl_len, "(assert ") != NULL) {
            has_interleaved_assert = 1;
            break;
        }
    }

    if (mod->strict_cert) {
        /* Prove each obligation individually with cvc5 1.5.0 CPC -> Ethos 0.3.0:
         * wide `(assert (or ...))` disjunctions cause exponential DSL-rewrite
         * proof blowup in cvc5 CPC, whereas individual VCs finish in milliseconds.
         * Slice decls_and_defs to obs[i].decl_len so post-call @ensures never
         * leak backwards to prove earlier @requires/safety obligations. */
        for (uint32_t i = 0; i < ob_count; ++i) {
            char *osmt = NULL;
            size_t osz = 0;
            FILE *of = open_memstream(&osmt, &osz);
            if (!of) {
                free(smt);
                snprintf(err_buf, err_cap, "open_memstream failed");
                return WKY_CONTRACT_SOLVER_ERROR;
            }
            emit_ob_decls_slice(of, decls_and_defs, full_decls_len, obs[i].decl_len, 1);
            fprintf(of, "(assert (and %s (not %s)))\n(check-sat)\n", obs[i].pc, obs[i].cond);
            fclose(of);
            WkyAletheReport arep;
            char aerr[512] = "";
            WkyAletheStatus ast = wky_cvc5_cpc_prove_and_check(arena, osmt, NULL, 1, &arep, aerr, sizeof(aerr));
            free(osmt);
            if (ast == WKY_ALETHE_OK) continue;
            if (ast == WKY_ALETHE_SAT) {
                char ce[512] = "";
                char *msmt = NULL; size_t msz = 0;
                FILE *mf = open_memstream(&msmt, &msz);
                if (mf) {
                    emit_ob_decls_slice(mf, decls_and_defs, full_decls_len, obs[i].decl_len, 0);
                    fprintf(mf, "(assert (and %s (not %s)))\n(check-sat)\n(get-model)\n",
                            obs[i].pc, obs[i].cond);
                    fclose(mf);
                    char zerr[256] = "";
                    (void)wky_z3_check_smt(msmt, ce, sizeof(ce), zerr, sizeof(zerr));
                    free(msmt);
                }
                free(smt);
                format_contract_error(err_buf, err_cap, mod, func_name,
                                      obs[i].line, obs[i].col, obs[i].desc, ce, obs[i].hint);
                record_contract_diag(arena, diag_out, mod, func_name,
                                     obs[i].line, obs[i].col,
                                     obs[i].kind, obs[i].expr ? obs[i].expr : obs[i].desc,
                                     ce, obs[i].hint);
                return WKY_CONTRACT_VIOLATED;
            }
            free(smt);
            snprintf(err_buf, err_cap, "%s: --strict-cert certified cvc5 CPC->Ethos check failed: %s",
                     func_name, aerr);
            record_contract_diag(arena, diag_out, mod, func_name, 0, 0, "solver", aerr, NULL,
                                 "ensure cvc5 1.5.0, ethos 0.3.0, and pinned Cpc.eo are intact");
            return WKY_CONTRACT_SOLVER_ERROR;
        }
        free(smt);
        return WKY_CONTRACT_OK;
    } else if (!has_interleaved_assert) {
        WkyZ3Status zs = wky_z3_check_smt(smt, NULL, 0, err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_UNSAT) return WKY_CONTRACT_OK;
        if (zs == WKY_Z3_ERROR) return WKY_CONTRACT_SOLVER_ERROR;
    } else {
        /* When post-call `(assert ...)` statements exist between obligations, check each
         * obligation against its exact prefix so callee @ensures never proves its own @requires. */
        free(smt);
        for (uint32_t i = 0; i < ob_count; ++i) {
            smt = NULL; sz = 0;
            f = open_memstream(&smt, &sz);
            if (!f) {
                snprintf(err_buf, err_cap, "open_memstream failed");
                return WKY_CONTRACT_SOLVER_ERROR;
            }
            emit_ob_decls_slice(f, decls_and_defs, full_decls_len, obs[i].decl_len, 0);
            fprintf(f, "(assert (and %s (not %s)))\n(check-sat)\n(get-model)\n",
                    obs[i].pc, obs[i].cond);
            fclose(f);
            char ce[512] = "";
            WkyZ3Status zs = wky_z3_check_smt(smt, ce, sizeof(ce), err_buf, err_cap);
            free(smt);
            if (zs == WKY_Z3_ERROR) return WKY_CONTRACT_SOLVER_ERROR;
            if (zs == WKY_Z3_SAT) {
                format_contract_error(err_buf, err_cap, mod, func_name,
                                      obs[i].line, obs[i].col, obs[i].desc, ce, obs[i].hint);
                record_contract_diag(arena, diag_out, mod, func_name,
                                     obs[i].line, obs[i].col,
                                     obs[i].kind, obs[i].expr ? obs[i].expr : obs[i].desc,
                                     ce, obs[i].hint);
                return WKY_CONTRACT_VIOLATED;
            }
        }
        return WKY_CONTRACT_OK;
    }

    /* At least one obligation failed: pinpoint exact failing obligation + counterexample. */
    for (uint32_t i = 0; i < ob_count; ++i) {
        smt = NULL; sz = 0;
        f = open_memstream(&smt, &sz);
        if (!f) {
            snprintf(err_buf, err_cap, "open_memstream failed");
            return WKY_CONTRACT_SOLVER_ERROR;
        }
        emit_ob_decls_slice(f, decls_and_defs, full_decls_len, obs[i].decl_len, 0);
        fprintf(f, "(assert (and %s (not %s)))\n(check-sat)\n(get-model)\n",
                obs[i].pc, obs[i].cond);
        fclose(f);
        char ce[512] = "";
        WkyZ3Status zs = wky_z3_check_smt(smt, ce, sizeof(ce), err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_ERROR) return WKY_CONTRACT_SOLVER_ERROR;
        if (zs == WKY_Z3_SAT) {
            format_contract_error(err_buf, err_cap, mod, func_name,
                                  obs[i].line, obs[i].col, obs[i].desc, ce, obs[i].hint);
            record_contract_diag(arena, diag_out, mod, func_name,
                                 obs[i].line, obs[i].col,
                                 obs[i].kind, obs[i].expr ? obs[i].expr : obs[i].desc,
                                 ce, obs[i].hint);
            return WKY_CONTRACT_VIOLATED;
        }
    }
    snprintf(err_buf, err_cap, "%s: combined contract query was sat but no single obligation matched", func_name);
    return WKY_CONTRACT_SOLVER_ERROR;
}

static int cc_static_call_depth(const MirModule *mod, const MirFunc *fn,
                                const MirFunc **stack, uint32_t depth,
                                unsigned long long *max_out) {
    for (uint32_t i = 0; i < depth; ++i)
        if (stack[i] == fn) return 0;
    stack[depth] = fn;
    unsigned long long cur = 1;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
            const MirInst *in = &fn->blocks[bi].insts[ii];
            if (in->op == MIR_OP_CALL_INDIRECT) return -1;
            if (in->op != MIR_OP_CALL || !in->callee_name) continue;
            const MirFunc *c = mir_find_func(mod, in->callee_name);
            if (!c) continue;
            unsigned long long sub = 0;
            int rc = cc_static_call_depth(mod, c, stack, depth + 1, &sub);
            if (rc <= 0) return rc;
            unsigned long long cand = 0;
            if (__builtin_add_overflow(sub, 1ULL, &cand)) return -1;
            if (cand > cur) cur = cand;
        }
    }
    *max_out = cur;
    return 1;
}

static void emit_refinement_cond(Arena *arena, const MirModule *mod,
                                 const char *ref_name, SymVal sv,
                                 FILE *df, Obligation **obs_p, uint32_t *ob_cnt_p, uint32_t *ob_cap_p,
                                 const char *pc_sym, int assume,
                                 uint32_t line, uint32_t col, const char *ctx_label,
                                 char *err_buf, size_t err_cap) {
    if (!ref_name || !mod) return;
    const MirRefinement *rf = mir_find_refinement(mod, ref_name);
    if (!rf || !rf->pred_expr) return;
    DxSort rs;
    if (!contract_val_sort(rf->base_type, &rs)) return;
    const char *sym = sv.valid ? coerce_sym_bv(arena, sv, rs) : NULL;
    if (!sym) {
        if (!assume) {
            if (*ob_cnt_p == *ob_cap_p) {
                uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                if (no) { *obs_p = no; *ob_cap_p = nc; }
            }
            if (*ob_cnt_p < *ob_cap_p) {
                (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                    .pc = pc_sym, .cond = "false", .line = line, .col = col,
                    .kind = "refinement", .expr = rf->pred_expr,
                    .desc = fmt_arena(arena, "cannot verify refinement '%s' (%s) on unmodeled value (%s)",
                                      rf->name, rf->pred_expr, ctx_label),
                    .hint = "pass a modeled scalar value proven to satisfy the refinement predicate"
                };
            }
        }
        return;
    }
    DxVar it_v = { .name = "it", .sort = rs, .mir_type = rf->base_type };
    DxNode *pn = NULL;
    int esc = 0;
    if (!dx_parse_and_check(arena, mod, rf->pred_expr, &it_v, 1, 0, 0, 1, &pn, NULL, &esc, err_buf, err_cap))
        return;
    SubstVec ssv = {0};
    substvec_push(&ssv, "it", sym, rs);
    char *ps = dx_to_smt_str(arena, pn, ssv.subs, ssv.count);
    substvec_free(&ssv);
    if (assume) {
        fprintf(df, "(assert (=> %s %s))\n", pc_sym, ps);
    } else {
        if (*ob_cnt_p == *ob_cap_p) {
            uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
            Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
            if (no) { *obs_p = no; *ob_cap_p = nc; }
        }
        if (*ob_cnt_p < *ob_cap_p) {
            (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                .pc = pc_sym, .cond = ps, .line = line, .col = col,
                .kind = "refinement", .expr = rf->pred_expr,
                .desc = fmt_arena(arena, "refinement '%s' (%s) may be violated (%s)",
                                  rf->name, rf->pred_expr, ctx_label),
                .hint = fmt_arena(arena, "prove `%s` before initializing, assigning, passing, or returning `%s`",
                                  rf->pred_expr, rf->name)
            };
        }
    }
}

static const char *bv_ext132(Arena *arena, const char *sym, DxSort s) {
    uint32_t w = (s.kind == DX_SORT_BV && s.width) ? s.width : 64u;
    if (w >= 132u) return sym;
    return fmt_arena(arena, "((_ %s %u) %s)",
                     s.is_signed ? "sign_extend" : "zero_extend",
                     132u - w, sym);
}

static const char *bv132_scale(Arena *arena, const char *count_s, int64_t coeff) {
    if (coeff == 0) return "(_ bv0 132)";
    if (coeff == 1) return count_s;
    if (coeff == -1) return fmt_arena(arena, "(bvneg %s)", count_s);
    uint64_t mag = (coeff < 0) ? (uint64_t)(-(coeff + 1)) + 1ULL : (uint64_t)coeff;
    const char *prod = fmt_arena(arena, "(bvmul %s (_ bv%llu 132))", count_s, (unsigned long long)mag);
    return (coeff < 0) ? fmt_arena(arena, "(bvneg %s)", prod) : prod;
}

typedef struct {
    uint32_t acc_local;
    DxSort acc_sort;
    int64_t delta_k;
    uint32_t min_w;
    uint32_t max_w;
    int is_exact;
    int has_early_exit;
} InferredCanonAcc;

static uint32_t infer_canon_loop_accs(Arena *arena, const MirFunc *fn, const NaturalLoop *lp,
                                      const SymVal *entry_state,
                                      InferredCanonAcc *out_accs, uint32_t max_accs) {
    uint32_t nb = fn->block_count, lc = fn->local_count;
    if (lp->body_bb >= nb || lp->step_bb >= nb || lp->hdr_bb >= nb) return 0;
    if (lp->step_const == 0 || lp->step_const == INT64_MIN) return 0;

    /* Collect blocks inside loop body reachable from body_bb without entering hdr_bb/step_bb/exit_bb. */
    unsigned char *in_body = arena_alloc(arena, nb);
    memset(in_body, 0, nb);
    uint32_t *queue = arena_alloc(arena, sizeof(*queue) * nb);
    uint32_t qh = 0, qt = 0;
    int has_early_exit = 0;
    if (lp->body_bb != lp->step_bb && lp->body_bb != lp->hdr_bb && lp->body_bb != lp->exit_bb) {
        in_body[lp->body_bb] = 1;
        queue[qt++] = lp->body_bb;
    }
    while (qh < qt) {
        uint32_t b = queue[qh++];
        const MirTerm *bt = &fn->blocks[b].term;
        uint32_t succs[2]; uint32_t sc = 0;
        if (bt->kind == MIR_TERM_BR && bt->target < nb) succs[sc++] = bt->target;
        else if (bt->kind == MIR_TERM_COND_BR) {
            if (bt->target < nb) succs[sc++] = bt->target;
            if (bt->else_target < nb && bt->else_target != bt->target) succs[sc++] = bt->else_target;
        }
        for (uint32_t i = 0; i < sc; ++i) {
            uint32_t s = succs[i];
            if (s == lp->exit_bb) { has_early_exit = 1; continue; }
            if (s == lp->step_bb) continue;
            if (!lp->in_loop[s]) {
                /* Allow break-trampoline blocks (e.g. `if (cond) { break; }` jumping to for_exit)
                 * as long as they contain no writes and branch straight to exit_bb. */
                const MirBlock *sb = &fn->blocks[s];
                int pure_break = (sb->term.kind == MIR_TERM_BR && sb->term.target == lp->exit_bb);
                for (uint32_t si = 0; pure_break && si < sb->inst_count; ++si) {
                    MirOpcode sop = sb->insts[si].op;
                    if (!sb->insts[si].is_ghost && sop != MIR_OP_NOP &&
                        sop != MIR_OP_END_SCOPE && sop != MIR_OP_END_LOAN && sop != MIR_OP_DROP)
                        pure_break = 0;
                }
                if (pure_break) { has_early_exit = 1; continue; }
                return 0;
            }
            if (s == lp->hdr_bb) return 0; /* unexpected exit/inner-header */
            if (!in_body[s]) { in_body[s] = 1; queue[qt++] = s; }
        }
    }
    uint32_t body_n = qt;
    if (body_n == 0) return 0;

    /* Topological sort of body DAG (bail safely if body contains any inner cycle). */
    uint32_t *indeg = arena_alloc(arena, sizeof(*indeg) * nb);
    memset(indeg, 0, sizeof(*indeg) * nb);
    for (uint32_t b = 0; b < nb; ++b) {
        if (!in_body[b]) continue;
        const MirTerm *bt = &fn->blocks[b].term;
        if (bt->kind == MIR_TERM_BR && bt->target < nb && in_body[bt->target])
            indeg[bt->target]++;
        else if (bt->kind == MIR_TERM_COND_BR) {
            if (bt->target < nb && in_body[bt->target]) indeg[bt->target]++;
            if (bt->else_target < nb && bt->else_target != bt->target && in_body[bt->else_target])
                indeg[bt->else_target]++;
        }
    }
    uint32_t *topo = arena_alloc(arena, sizeof(*topo) * body_n);
    uint32_t th = 0, tt = 0;
    for (uint32_t b = 0; b < nb; ++b)
        if (in_body[b] && indeg[b] == 0) topo[tt++] = b;
    while (th < tt) {
        uint32_t b = topo[th++];
        const MirTerm *bt = &fn->blocks[b].term;
        uint32_t succs[2]; uint32_t sc = 0;
        if (bt->kind == MIR_TERM_BR && bt->target < nb) succs[sc++] = bt->target;
        else if (bt->kind == MIR_TERM_COND_BR) {
            if (bt->target < nb) succs[sc++] = bt->target;
            if (bt->else_target < nb && bt->else_target != bt->target) succs[sc++] = bt->else_target;
        }
        for (uint32_t i = 0; i < sc; ++i) {
            uint32_t s = succs[i];
            if (in_body[s] && --indeg[s] == 0) topo[tt++] = s;
        }
    }
    if (tt != body_n) return 0; /* inner cycle present inside body */

    int64_t *cvals = lc ? arena_alloc(arena, sizeof(*cvals) * lc) : NULL;
    unsigned char *cvalid = lc ? arena_alloc(arena, lc) : NULL;
    uint32_t *min_w = arena_alloc(arena, sizeof(*min_w) * nb);
    uint32_t *max_w = arena_alloc(arena, sizeof(*max_w) * nb);
    unsigned char *seen_b = arena_alloc(arena, nb);
    uint32_t found = 0;

    for (uint32_t acc = 0; acc < lc && found < max_accs; ++acc) {
        if (acc == lp->iv_local || !lp->mod_locals[acc] || !entry_state[acc].valid) continue;
        DxSort acc_s;
        if (!bv_int_sort(fn->locals[acc].type, &acc_s) || acc_s.kind != DX_SORT_BV) continue;
        int bad_write = 0;
        for (uint32_t lb = 0; lb < nb && !bad_write; ++lb) {
            if (!lp->in_loop[lb] || in_body[lb]) continue;
            for (uint32_t ii = 0; ii < fn->blocks[lb].inst_count; ++ii) {
                if (!fn->blocks[lb].insts[ii].is_ghost && inst_writes_local(&fn->blocks[lb].insts[ii], acc)) {
                    bad_write = 1; break;
                }
            }
        }
        if (bad_write) continue;

        int has_delta = 0;
        int64_t delta_k = 0;
        int ok = 1;
        uint32_t *w_in_blk = arena_alloc(arena, sizeof(*w_in_blk) * nb);
        memset(w_in_blk, 0, sizeof(*w_in_blk) * nb);

        for (uint32_t ti = 0; ti < body_n && ok; ++ti) {
            uint32_t b = topo[ti];
            const MirBlock *blk = &fn->blocks[b];
            if (lc) memset(cvalid, 0, lc);
            uint32_t tmp_res = MIR_NO_LOCAL;
            int64_t tmp_delta = 0;
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                if (in->is_ghost) continue;
                if (in->op == MIR_OP_CONST_INT && in->dst_local < lc) {
                    cvalid[in->dst_local] = 1;
                    cvals[in->dst_local] = in->int_imm;
                    continue;
                }
                if ((in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP) &&
                    (in->sub_op == MIR_BIN_ADD || in->sub_op == MIR_BIN_SUB) &&
                    in->has_src_path && in->has_src2_path &&
                    in->src_path.proj_count == 0 && in->src2_path.proj_count == 0) {
                    uint32_t r1 = in->src_path.root_local, r2 = in->src2_path.root_local;
                    int match = 0;
                    int64_t k = 0;
                    if (r1 == acc && r2 < lc && cvalid[r2]) {
                        k = (in->sub_op == MIR_BIN_SUB) ? -cvals[r2] : cvals[r2];
                        match = (cvals[r2] != INT64_MIN && k != 0);
                    } else if (in->sub_op == MIR_BIN_ADD && r2 == acc && r1 < lc && cvalid[r1]) {
                        k = cvals[r1];
                        match = (k != INT64_MIN && k != 0);
                    }
                    if (match) {
                        if (!has_delta) { has_delta = 1; delta_k = k; }
                        else if (delta_k != k) { ok = 0; break; }
                        tmp_res = in->dst_local;
                        tmp_delta = k;
                        if (in->dst_local == acc) { w_in_blk[b]++; tmp_res = MIR_NO_LOCAL; }
                        continue;
                    }
                }
                if (inst_writes_local(in, acc)) {
                    if ((in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE || in->op == MIR_OP_STORE) &&
                        in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local == tmp_res && tmp_res != MIR_NO_LOCAL &&
                        tmp_delta == delta_k) {
                        w_in_blk[b]++;
                        tmp_res = MIR_NO_LOCAL;
                    } else {
                        ok = 0; break;
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc && in->op != MIR_OP_CONST_INT)
                    cvalid[in->dst_local] = 0;
            }
        }
        if (!ok || !has_delta || delta_k == 0) continue;

        /* DP over body DAG for exact (min_w, max_w) writes per iteration reaching step_bb. */
        memset(seen_b, 0, nb);
        min_w[lp->body_bb] = w_in_blk[lp->body_bb];
        max_w[lp->body_bb] = w_in_blk[lp->body_bb];
        seen_b[lp->body_bb] = 1;
        for (uint32_t ti = 0; ti < body_n; ++ti) {
            uint32_t b = topo[ti];
            if (!seen_b[b]) continue;
            const MirTerm *bt = &fn->blocks[b].term;
            uint32_t succs[2]; uint32_t sc = 0;
            if (bt->kind == MIR_TERM_BR && bt->target < nb) succs[sc++] = bt->target;
            else if (bt->kind == MIR_TERM_COND_BR) {
                if (bt->target < nb) succs[sc++] = bt->target;
                if (bt->else_target < nb && bt->else_target != bt->target) succs[sc++] = bt->else_target;
            }
            for (uint32_t i = 0; i < sc; ++i) {
                uint32_t s = succs[i];
                if (!in_body[s]) continue;
                uint32_t cand_mn = min_w[b] + w_in_blk[s];
                uint32_t cand_mx = max_w[b] + w_in_blk[s];
                if (!seen_b[s]) { min_w[s] = cand_mn; max_w[s] = cand_mx; seen_b[s] = 1; }
                else {
                    if (cand_mn < min_w[s]) min_w[s] = cand_mn;
                    if (cand_mx > max_w[s]) max_w[s] = cand_mx;
                }
            }
        }
        int step_reached = 0;
        uint32_t mn = 0, mx = 0;
        for (uint32_t b = 0; b < nb; ++b) {
            if (!in_body[b] || !seen_b[b]) continue;
            const MirTerm *bt = &fn->blocks[b].term;
            int hits_step = (bt->kind == MIR_TERM_BR && bt->target == lp->step_bb) ||
                            (bt->kind == MIR_TERM_COND_BR &&
                             (bt->target == lp->step_bb || bt->else_target == lp->step_bb));
            if (!hits_step) continue;
            if (!step_reached) { mn = min_w[b]; mx = max_w[b]; step_reached = 1; }
            else {
                if (min_w[b] < mn) mn = min_w[b];
                if (max_w[b] > mx) mx = max_w[b];
            }
        }
        if (!step_reached) {
            /* All paths break early; still sound using max over all body blocks! */
            for (uint32_t b = 0; b < nb; ++b) {
                if (in_body[b] && seen_b[b] && max_w[b] > mx) mx = max_w[b];
            }
            if (mx == 0) continue;
            mn = 0;
        }
        if (mx == 0 || mx > 16u) continue;
        /* Avoid 64-bit signed overflow in mx * delta_k. */
        int64_t check_prod = 0;
        if (__builtin_mul_overflow((int64_t)mx, delta_k, &check_prod)) continue;
        out_accs[found++] = (InferredCanonAcc){
            .acc_local = acc,
            .acc_sort = acc_s,
            .delta_k = delta_k,
            .min_w = mn,
            .max_w = mx,
            .is_exact = (step_reached && mn == mx && !has_early_exit),
            .has_early_exit = has_early_exit || !step_reached
        };
    }
    return found;
}

static void emit_canon_loop_acc_formulas(Arena *arena, const MirFunc *fn,
                                         const NaturalLoop *lp,
                                         const char *lo_s, const char *hi_s, DxSort iv_sort,
                                         const SymVal *entry_state,
                                         const SymVal *bstate, const SymVal *estate,
                                         const InferredCanonAcc *accs, uint32_t acc_cnt,
                                         const char *pc_sym, uint32_t line, uint32_t col,
                                         int explain_facts,
                                         Obligation **obs_p, uint32_t *ob_cnt_p, uint32_t *ob_cap_p,
                                         const char **extra_bcond_out,
                                         const char **extra_econd_out) {
    *extra_bcond_out = NULL;
    *extra_econd_out = NULL;
    if (acc_cnt == 0) return;

    int asc = (lp->step_const > 0);
    uint64_t step_abs = asc ? (uint64_t)lp->step_const : (uint64_t)(-(lp->step_const + 1)) + 1ULL;
    const char *lo132 = bv_ext132(arena, lo_s, iv_sort);
    const char *hi132 = bv_ext132(arena, hi_s, iv_sort);
    const char *ivb132 = bv_ext132(arena, bstate[lp->iv_local].sym, iv_sort);
    const char *step132 = fmt_arena(arena, "(_ bv%llu 132)", (unsigned long long)step_abs);

    const char *has_trips = asc
        ? fmt_arena(arena, "(%s %s %s)", lp->cmp_op == MIR_CMP_LT ? "bvslt" : "bvsle", lo132, hi132)
        : fmt_arena(arena, "(%s %s %s)", lp->cmp_op == MIR_CMP_GT ? "bvsgt" : "bvsge", lo132, hi132);
    const char *span = asc
        ? fmt_arena(arena, "(bvsub %s %s)", hi132, lo132)
        : fmt_arena(arena, "(bvsub %s %s)", lo132, hi132);
    const char *idx_diff = asc
        ? fmt_arena(arena, "(bvsub %s %s)", ivb132, lo132)
        : fmt_arena(arena, "(bvsub %s %s)", lo132, ivb132);
    int is_strict = (lp->cmp_op == MIR_CMP_LT || lp->cmp_op == MIR_CMP_GT);
    const char *pos_trips = NULL;
    const char *idx_expr = NULL;
    if (step_abs == 1ULL) {
        pos_trips = is_strict ? span : fmt_arena(arena, "(bvadd %s (_ bv1 132))", span);
        idx_expr = idx_diff;
    } else {
        const char *num = is_strict ? fmt_arena(arena, "(bvsub %s (_ bv1 132))", span) : span;
        pos_trips = fmt_arena(arena, "(bvadd (bvudiv %s %s) (_ bv1 132))", num, step132);
        idx_expr = fmt_arena(arena, "(bvudiv %s %s)", idx_diff, step132);
    }
    const char *trips = fmt_arena(arena, "(ite %s %s (_ bv0 132))", has_trips, pos_trips);

    const char *bc = NULL;
    const char *ec = NULL;
    if (step_abs > 1ULL) {
        bc = fmt_arena(arena, "(= (bvurem %s %s) (_ bv0 132))", idx_diff, step132);
    }

    for (uint32_t k = 0; k < acc_cnt; ++k) {
        const InferredCanonAcc *ac = &accs[k];
        if (!bstate[ac->acc_local].valid || !estate[ac->acc_local].valid) continue;
        const char *a0 = bv_ext132(arena, entry_state[ac->acc_local].sym, ac->acc_sort);
        const char *ab = bv_ext132(arena, bstate[ac->acc_local].sym, ac->acc_sort);
        const char *ax = bv_ext132(arena, estate[ac->acc_local].sym, ac->acc_sort);
        int64_t mn_d = (int64_t)ac->min_w * ac->delta_k;
        int64_t mx_d = (int64_t)ac->max_w * ac->delta_k;

        uint64_t amax = ac->acc_sort.is_signed
            ? ((ac->acc_sort.width >= 64) ? (uint64_t)INT64_MAX : ((1ULL << (ac->acc_sort.width - 1u)) - 1ULL))
            : ((ac->acc_sort.width >= 64) ? ~0ULL : ((1ULL << ac->acc_sort.width) - 1ULL));
        const char *max_lit = fmt_arena(arena, "(_ bv%llu 132)", (unsigned long long)amax);
        const char *min_lit = ac->acc_sort.is_signed
            ? fmt_arena(arena, "(bvneg (_ bv%llu 132))",
                        (unsigned long long)((ac->acc_sort.width >= 64) ? (1ULL << 63) : (1ULL << (ac->acc_sort.width - 1u))))
            : "(_ bv0 132)";

        const char *end_mn = fmt_arena(arena, "(bvadd %s %s)", a0, bv132_scale(arena, trips, mn_d));
        const char *end_mx = fmt_arena(arena, "(bvadd %s %s)", a0, bv132_scale(arena, trips, mx_d));
        const char *range_ob = fmt_arena(arena, "(and (bvsge %s %s) (and (bvsle %s %s) (and (bvsge %s %s) (bvsle %s %s))))",
                                         end_mn, min_lit, end_mn, max_lit, end_mx, min_lit, end_mx, max_lit);
        if (*ob_cnt_p == *ob_cap_p) {
            uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
            Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
            if (no) { *obs_p = no; *ob_cap_p = nc; }
        }
        if (*ob_cnt_p < *ob_cap_p) {
            (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                .pc = pc_sym, .cond = range_ob, .line = line, .col = col,
                .kind = "overflow", .expr = fn->locals[ac->acc_local].name,
                .desc = fmt_arena(arena, "inferred loop accumulator '%s' may overflow/underflow",
                                  fn->locals[ac->acc_local].name),
                .hint = "bound loop trip count so the accumulator stays within its type range"
            };
        }

        const char *b_mn = fmt_arena(arena, "(bvadd %s %s)", a0, bv132_scale(arena, idx_expr, mn_d));
        const char *b_mx = fmt_arena(arena, "(bvadd %s %s)", a0, bv132_scale(arena, idx_expr, mx_d));
        const char *b_pred = ac->is_exact
            ? fmt_arena(arena, "(= %s %s)", ab, b_mx)
            : (mx_d > 0
                   ? fmt_arena(arena, "(and (bvsge %s %s) (bvsle %s %s))", ab, b_mn, ab, b_mx)
                   : fmt_arena(arena, "(and (bvsge %s %s) (bvsle %s %s))", ab, b_mx, ab, b_mn));
        const char *e_lo = ac->has_early_exit ? a0 : end_mn;
        const char *e_pred = ac->is_exact
            ? fmt_arena(arena, "(= %s %s)", ax, end_mx)
            : (mx_d > 0
                   ? fmt_arena(arena, "(and (bvsge %s %s) (bvsle %s %s))", ax, e_lo, ax, end_mx)
                   : fmt_arena(arena, "(and (bvsge %s %s) (bvsle %s %s))", ax, end_mx, ax, e_lo));
        bc = bc ? fmt_arena(arena, "(and %s %s)", bc, b_pred) : b_pred;
        ec = ec ? fmt_arena(arena, "(and %s %s)", ec, e_pred) : e_pred;

        if (explain_facts) {
            fprintf(stdout,
                    "[fact] %s:%u: inferred %s accumulator %s (step=%lld, delta=%lld, writes=[%u,%u]%s) (source: loop-accumulator inference)\n",
                    fn->name, line,
                    ac->is_exact ? "exact" : "bounded",
                    fn->locals[ac->acc_local].name,
                    (long long)lp->step_const, (long long)ac->delta_k,
                    ac->min_w, ac->max_w,
                    ac->has_early_exit ? ", early-exit" : "");
        }
    }
    *extra_bcond_out = bc;
    *extra_econd_out = ec;
}

static int mir_func_may_fault(const MirFunc *fn) {
    if (!fn || fn->is_extern) return 1;
    if (fn->ret_type && (fn->ret_type->kind == MIR_TY_RESULT || fn->ret_type->kind == MIR_TY_FAULT))
        return 1;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi)
        if (fn->blocks[bi].term.kind == MIR_TERM_FAULT_RET) return 1;
    return 0;
}

static WkyContractStatus verify_func_body(Arena *arena, MirModule *mod,
                                          MirFunc *fn,
                                          const ContractCallGraph *cg,
                                          int fn_idx,
                                          int eff_no_abort,
                                          int eff_total,
                                          unsigned char *cand_proved,
                                          unsigned char *cand_proved_req,
                                          int *cand_depth_proved,
                                          const uint32_t *inst_off,
                                          uint32_t *obs_checked_out,
                                          char proof_digest_out[65],
                                          WkyContractDiag *diag_out,
                                          char *err_buf, size_t err_cap) {
    if (fn->is_extern || fn->block_count == 0) {
        still_sha256_hex((const unsigned char *)"empty_ok", 8, proof_digest_out);
        return WKY_CONTRACT_OK;
    }
    int check_no_abort = eff_no_abort || fn->assurance.is_no_abort || fn->assurance.is_boundary;
    int check_total = eff_total || fn->assurance.is_total;
    int is_unannotated_caller = (!check_no_abort && !check_total &&
                                 !fn->requires_expr && !fn->ensures_expr &&
                                 !fn->ensures_ok_expr && !fn->ensures_err_expr &&
                                 !fn->decreases_expr && !fn->assurance.is_strong_fault_rollback);
    const char *na_chain = (!fn->assurance.is_no_abort && !fn->assurance.is_boundary && eff_no_abort)
                               ? cg_format_chain(arena, cg, fn_idx, cg->na_pred) : NULL;
    const char *tot_chain = (!fn->assurance.is_total && eff_total)
                                ? cg_format_chain(arena, cg, fn_idx, cg->tot_pred) : NULL;

    uint32_t nb = fn->block_count;
    NaturalLoop *loops = NULL;
    uint32_t loop_cnt = 0;
    char loop_err[512] = "";
    int lrc = detect_natural_loops(arena, mod, fn, check_total, is_unannotated_caller,
                                   &loops, &loop_cnt, loop_err, sizeof(loop_err));
    if (lrc < 0) {
        format_contract_error(err_buf, err_cap, mod, fn->name, fn->line, fn->col,
                              loop_err[0] ? loop_err : "invalid loop @invariant/@decreases contract",
                              NULL,
                              "fix loop @invariant(...) / @decreases(...) syntax and ensure @total loops specify @decreases(...)");
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "loop", loop_err, NULL,
                             "add a valid boolean @invariant(...) and integer @decreases(...)");
        return WKY_CONTRACT_VIOLATED;
    }
    if (lrc == 0) {
        format_contract_error(err_buf, err_cap, mod, fn->name, fn->line, fn->col,
                              "loop detected inside contracted function; add @invariant(...) (and @decreases(...) for @total) or use a canonical counted for-loop (fail-closed)",
                              NULL,
                              "annotate `while`/`for` with `@invariant(...)` and `@decreases(...)`, or use a canonical counted `for` loop");
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "loop", "unverified loop", NULL,
                             "annotate the loop with @invariant(...) and @decreases(...)");
        return WKY_CONTRACT_UNSUPPORTED_LOOP;
    }

    unsigned char *color = arena_alloc(arena, nb);
    uint32_t *post = arena_alloc(arena, sizeof(*post) * nb);
    memset(color, 0, nb);
    uint32_t post_n = 0;
    if (!dfs_topo_skip(fn, 0, color, loops, loop_cnt, post, &post_n)) {
        format_contract_error(err_buf, err_cap, mod, fn->name, fn->line, fn->col,
                              "loop detected inside contracted function; irreducible loop CFG is not supported (fail-closed)",
                              NULL,
                              "use structured `while` / `for` loops with `@invariant(...)`");
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "loop", "irreducible loop", NULL,
                             "use structured while/for loops");
        return WKY_CONTRACT_UNSUPPORTED_LOOP;
    }
    uint32_t *topo = arena_alloc(arena, sizeof(*topo) * post_n);
    for (uint32_t i = 0; i < post_n; ++i) topo[i] = post[post_n - 1 - i];

    char *decls = NULL;
    size_t dsz = 0;
    FILE *df = open_memstream(&decls, &dsz);
    if (!df) {
        snprintf(err_buf, err_cap, "open_memstream failed");
        return WKY_CONTRACT_SOLVER_ERROR;
    }
    fputs("(set-logic QF_UFBV)\n", df);

    uint32_t pc = fn->param_count;
    DxVarVec pvars_v = {0};
    ScalarArrList sal = {0};
    int *pvar_valid = pc ? arena_alloc(arena, sizeof(int) * pc) : NULL;
    uint32_t *pvar_dx_idx = pc ? arena_alloc(arena, sizeof(uint32_t) * pc) : NULL;
    for (uint32_t i = 0; i < pc; ++i) {
        DxSort s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        uint64_t sal_len = 0; DxSort sal_es = {0};
        if (contract_scalar_arr_info(fn->params[i].type, &sal_len, &sal_es)) {
            pvar_valid[i] = 0;
            pvar_dx_idx[i] = pvars_v.count;
            dxvarvec_push(&pvars_v, (DxVar){ .name = fn->params[i].name, .sort = s, .mir_type = fn->params[i].type });
            ScalarArr sa = {
                .local_id = fn->params[i].local_id, .len = sal_len, .name = fn->params[i].name,
                .elem_sort = sal_es, .is_param = 1,
                .is_mut_param = (fn->params[i].mode == MIR_MODE_MUT || fn->params[i].mode == MIR_MODE_OUT)
            };
            for (uint64_t k = 0; k < sal_len; ++k) {
                char *es = fmt_arena(arena, "v_%s__el%llu", fn->params[i].name, (unsigned long long)k);
                sa.entry_elems[k] = es;
                fprintf(df, "(declare-const %s ", es);
                dx_emit_sort(df, sal_es);
                fputs(")\n", df);
            }
            sal_push(&sal, sa);
            continue;
        }
        if (!contract_val_sort(fn->params[i].type, &s)) {
            pvar_valid[i] = 0;
            pvar_dx_idx[i] = UINT32_MAX;
            continue;
        }
        pvar_valid[i] = 1;
        pvar_dx_idx[i] = pvars_v.count;
        dxvarvec_push(&pvars_v, (DxVar){ .name = fn->params[i].name, .sort = s, .mir_type = fn->params[i].type });
        fprintf(df, "(declare-const v_%s ", fn->params[i].name);
        dx_emit_sort(df, s);
        fputs(")\n", df);
    }
    DxVar *pvars = pvars_v.items;
    uint32_t dx_pc = pvars_v.count;

    DxSort ret_sort = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    if (fn->ret_type && fn->ret_type->kind != MIR_TY_VOID)
        contract_val_sort(fn->ret_type, &ret_sort);

    DxNode *req_node = NULL, *ens_node = NULL, *ens_ok_node = NULL, *ens_err_node = NULL;
    DecTuple fn_dec_tuple = {0};
    if (fn->requires_expr || fn->ensures_expr || fn->ensures_ok_expr || fn->ensures_err_expr) {
        if (!dx_compile_func_contracts(arena, mod, fn, 0, err_buf, err_cap)) {
            free(pvars_v.items); fclose(df); free(decls);
            const char *ck = fn->requires_expr ? "requires" : "ensures";
            const char *ce = fn->requires_expr ? fn->requires_expr
                                               : (fn->ensures_expr ? fn->ensures_expr : "");
            record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                 ck, ce, NULL, err_buf);
            return WKY_CONTRACT_VIOLATED;
        }
        req_node = fn->req_ast;
        ens_node = fn->ens_ast;
        ens_ok_node = fn->ens_ok_ast;
        ens_err_node = fn->ens_err_ast;
        if (req_node && dx_has_post(req_node)) {
            free(pvars_v.items); fclose(df); free(decls);
            snprintf(err_buf, err_cap, "%s: post(...) is only allowed in @ensures(...), not @requires(...)",
                     fn->name);
            return WKY_CONTRACT_VIOLATED;
        }
    }
    if (fn->decreases_expr) {
        if (!parse_decreases_tuple(arena, mod, fn->decreases_expr, pvars, dx_pc,
                                   &fn_dec_tuple, err_buf, err_cap)) {
            free(pvars_v.items); fclose(df); free(decls);
            record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                 "termination", fn->decreases_expr, NULL, err_buf);
            return WKY_CONTRACT_VIOLATED;
        }
    }
    if (cand_depth_proved) *cand_depth_proved = 0;

    DxVarVec fvars_v = {0};
    /* Dynamically collect all flattened field/post symbols (never truncates). */
    {
        uint32_t fcap = 64;
        DxVar *tmp = malloc(sizeof(*tmp) * fcap);
        while (tmp) {
            uint32_t fc = 0;
            dx_collect_fields(arena, req_node, tmp, &fc, fcap);
            dx_collect_fields(arena, ens_node, tmp, &fc, fcap);
            dx_collect_fields(arena, ens_ok_node, tmp, &fc, fcap);
            dx_collect_fields(arena, ens_err_node, tmp, &fc, fcap);
            for (uint32_t di = 0; di < fn_dec_tuple.count; ++di)
                dx_collect_fields(arena, fn_dec_tuple.nodes[di], tmp, &fc, fcap);
            if (fc < fcap) {
                for (uint32_t i = 0; i < fc; ++i) dxvarvec_push(&fvars_v, tmp[i]);
                break;
            }
            if (fcap >= 65536u) {
                free(tmp); free(pvars_v.items); fclose(df); free(decls);
                snprintf(err_buf, err_cap, "%s: contract references exceed field collection limit (fail-closed)", fn->name);
                return WKY_CONTRACT_SOLVER_ERROR;
            }
            fcap *= 2;
            DxVar *nt = realloc(tmp, sizeof(*nt) * fcap);
            if (!nt) {
                free(tmp); free(pvars_v.items); fclose(df); free(decls);
                snprintf(err_buf, err_cap, "%s: out of memory collecting contract fields (fail-closed)", fn->name);
                return WKY_CONTRACT_SOLVER_ERROR;
            }
            tmp = nt;
        }
        free(tmp);
    }
    DxVar *fvars = fvars_v.items;
    uint32_t fcount = fvars_v.count;
    for (uint32_t i = 0; i < fcount; ++i) {
        if (strncmp(fvars[i].name, "post_", 5) == 0) {
            const char *rest = fvars[i].name + 5;
            const char *sep = strstr(rest, "__");
            size_t plen = sep ? (size_t)(sep - rest) : strlen(rest);
            int ok_mut_out = 0;
            for (uint32_t pi = 0; pi < pc; ++pi) {
                if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                    strlen(fn->params[pi].name) == plen &&
                    strncmp(fn->params[pi].name, rest, plen) == 0) {
                    ok_mut_out = 1;
                    break;
                }
            }
            if (!ok_mut_out) {
                free(fvars_v.items); free(pvars_v.items); fclose(df); free(decls);
                snprintf(err_buf, err_cap,
                         "%s: post(%.*s...) requires a `mut` or `out` parameter",
                         fn->name, (int)plen, rest);
                return WKY_CONTRACT_VIOLATED;
            }
            continue;
        }
        fprintf(df, "(declare-const v_%s ", fvars[i].name);
        dx_emit_sort(df, fvars[i].sort);
        fputs(")\n", df);
    }

    /* Dynamically track scalar/bool/float fields of param structs, local structs,
     * global structs, AND fixed-size arrays [N]S (N <= 64) of structs! */
    TrackedFieldList tfl = {0};
    for (uint32_t pi = 0; pi < pc; ++pi) {
        const MirType *pt = fn->params[pi].type;
        if (pt && pt->kind == MIR_TY_ARRAY && pt->inner && pt->inner->kind == MIR_TY_STRUCT &&
            pt->array_len <= 64 && mir_type_has_inv(mod, pt)) {
            const MirStruct *st = mir_find_struct(mod, pt->inner->name);
            if (!st || st->is_opaque) continue;
            for (uint64_t ei = 0; ei < pt->array_len; ++ei) {
                for (uint32_t fi = 0; fi < st->field_count; ++fi) {
                    DxSort fs;
                    if (!contract_val_sort(st->fields[fi].type, &fs) ||
                        (fs.kind != DX_SORT_BV && fs.kind != DX_SORT_BOOL && fs.kind != DX_SORT_FLOAT))
                        continue;
                    char *esym = fmt_arena(arena, "v_%s_%llu__%s", fn->params[pi].name,
                                           (unsigned long long)ei, st->fields[fi].name);
                    fprintf(df, "(declare-const %s ", esym);
                    dx_emit_sort(df, fs);
                    fputs(")\n", df);
                    tfl_push(&tfl, (TrackedField){
                        .local_id = fn->params[pi].local_id, .field_idx = fi,
                        .has_elem_idx = 1, .elem_idx = ei,
                        .param_name = fn->params[pi].name, .field_name = st->fields[fi].name,
                        .entry_sym = esym, .sort = fs,
                        .is_mut_param = (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT),
                        .is_param = 1
                    });
                }
            }
            continue;
        }
        if (!pt || pt->kind != MIR_TY_STRUCT || !pt->name) continue;
        const MirStruct *st = mir_find_struct(mod, pt->name);
        if (!st || st->is_opaque) continue;
        for (uint32_t fi = 0; fi < st->field_count; ++fi) {
            DxSort fs;
            if (!contract_val_sort(st->fields[fi].type, &fs) ||
                (fs.kind != DX_SORT_BV && fs.kind != DX_SORT_BOOL && fs.kind != DX_SORT_FLOAT))
                continue;
            char *flat = fmt_arena(arena, "%s__%s", fn->params[pi].name, st->fields[fi].name);
            int already_decl = 0;
            for (uint32_t k = 0; k < fcount; ++k) {
                if (!strcmp(fvars[k].name, flat)) { already_decl = 1; break; }
            }
            char *esym = fmt_arena(arena, "v_%s", flat);
            if (!already_decl) {
                fprintf(df, "(declare-const %s ", esym);
                dx_emit_sort(df, fs);
                fputs(")\n", df);
            }
            tfl_push(&tfl, (TrackedField){
                .local_id = fn->params[pi].local_id, .field_idx = fi,
                .param_name = fn->params[pi].name, .field_name = st->fields[fi].name,
                .entry_sym = esym, .sort = fs,
                .is_mut_param = (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT),
                .is_param = 1
            });
        }
    }
    for (uint32_t li = 0; li < fn->local_count; ++li) {
        const MirLocal *loc = &fn->locals[li];
        if (loc->is_param || !loc->type) continue;
        const MirType *lt = loc->type;
        uint64_t sal_len = 0; DxSort sal_es = {0};
        if (contract_scalar_arr_info(lt, &sal_len, &sal_es)) {
            ScalarArr sa = {
                .local_id = li, .len = sal_len, .name = loc->name,
                .elem_sort = sal_es, .is_param = loc->is_global ? 1 : 0, .is_mut_param = 0
            };
            if (loc->is_global) {
                for (uint64_t k = 0; k < sal_len; ++k) {
                    char *es = fmt_arena(arena, "_gla%u_%llu", li, (unsigned long long)k);
                    sa.entry_elems[k] = es;
                    fprintf(df, "(declare-const %s ", es);
                    dx_emit_sort(df, sal_es);
                    fputs(")\n", df);
                }
            }
            sal_push(&sal, sa);
            continue;
        }
        if (lt->kind == MIR_TY_ARRAY && lt->inner && lt->inner->kind == MIR_TY_STRUCT &&
            lt->array_len <= 64 && mir_type_has_inv(mod, lt)) {
            const MirStruct *st = mir_find_struct(mod, lt->inner->name);
            if (!st || st->is_opaque) continue;
            for (uint64_t ei = 0; ei < lt->array_len; ++ei) {
                for (uint32_t fi = 0; fi < st->field_count; ++fi) {
                    DxSort fs;
                    if (!contract_val_sort(st->fields[fi].type, &fs) ||
                        (fs.kind != DX_SORT_BV && fs.kind != DX_SORT_BOOL && fs.kind != DX_SORT_FLOAT))
                        continue;
                    char *esym = NULL;
                    if (loc->is_global) {
                        esym = fmt_arena(arena, "_gl%u_%llu_%u", li, (unsigned long long)ei, fi);
                        fprintf(df, "(declare-const %s ", esym);
                        dx_emit_sort(df, fs);
                        fputs(")\n", df);
                    }
                    tfl_push(&tfl, (TrackedField){
                        .local_id = li, .field_idx = fi,
                        .has_elem_idx = 1, .elem_idx = ei,
                        .param_name = loc->name, .field_name = st->fields[fi].name,
                        .entry_sym = esym, .sort = fs,
                        .is_mut_param = 0, .is_param = loc->is_global ? 1 : 0
                    });
                }
            }
            continue;
        }
        if (lt->kind != MIR_TY_STRUCT || !lt->name) continue;
        const MirStruct *st = mir_find_struct(mod, lt->name);
        if (!st || st->is_opaque) continue;
        for (uint32_t fi = 0; fi < st->field_count; ++fi) {
            DxSort fs;
            if (!contract_val_sort(st->fields[fi].type, &fs) ||
                (fs.kind != DX_SORT_BV && fs.kind != DX_SORT_BOOL && fs.kind != DX_SORT_FLOAT))
                continue;
            char *esym = NULL;
            if (loc->is_global) {
                esym = fmt_arena(arena, "_gl%u_%u", li, fi);
                fprintf(df, "(declare-const %s ", esym);
                dx_emit_sort(df, fs);
                fputs(")\n", df);
            }
            tfl_push(&tfl, (TrackedField){
                .local_id = li, .field_idx = fi,
                .param_name = loc->name, .field_name = st->fields[fi].name,
                .entry_sym = esym, .sort = fs,
                .is_mut_param = 0, .is_param = loc->is_global ? 1 : 0
            });
        }
    }
    TrackedField *tfields = tfl.items;
    uint32_t tf_count = tfl.count;
    ScalarArr *sarrs = sal.items;
    uint32_t sa_count = sal.count;
    uint32_t sa_elems = sal.total_elems;

    SubstVec req_sv = {0};
    for (uint32_t si = 0; si < sa_count; ++si) {
        if (!sarrs[si].is_param || !sarrs[si].name) continue;
        substvec_push_arr(&req_sv, sarrs[si].name,
                          clone_arr_entry_syms(arena, &sarrs[si]),
                          sarrs[si].len, sarrs[si].elem_sort);
    }

    size_t pre_req_decls_len = 0;
    size_t req_decls_len = 0;
    if (req_node) {
        fflush(df);
        pre_req_decls_len = dsz;
        fputs("(assert ", df);
        dx_emit_smt(df, req_node, "v_", req_sv.subs, req_sv.count);
        fputs(")\n", df);
        fflush(df);
        req_decls_len = dsz;
    }
    const char **fn_dec_smts = NULL;
    if (fn_dec_tuple.count > 0) {
        fn_dec_smts = arena_alloc(arena, sizeof(*fn_dec_smts) * fn_dec_tuple.count);
        for (uint32_t di = 0; di < fn_dec_tuple.count; ++di)
            fn_dec_smts[di] = dx_to_smt_measure66_str(arena, fn_dec_tuple.nodes[di], NULL, 0);
    }

    StrVec uf_names = {0};

    EdgeState **in_edges = arena_alloc(arena, sizeof(*in_edges) * nb);
    uint32_t *in_cap = arena_alloc(arena, sizeof(*in_cap) * nb);
    uint32_t *in_cnt = arena_alloc(arena, sizeof(*in_cnt) * nb);
    memset(in_edges, 0, sizeof(*in_edges) * nb);
    memset(in_cap, 0, sizeof(*in_cap) * nb);
    memset(in_cnt, 0, sizeof(*in_cnt) * nb);

    Obligation *obs = NULL;
    uint32_t ob_cnt = 0, ob_cap = 0;
    #define PUSH_OB_EX(pc_s, cond_s, ln, cl, knd, ex, dsc, hnt) do { \
        fflush(df); \
        if (ob_cnt == ob_cap) { \
            uint32_t nc = ob_cap ? ob_cap * 2 : 32; \
            Obligation *no = realloc(obs, sizeof(*no) * nc); \
            if (!no) { fclose(df); free(decls); free(obs); snprintf(err_buf, err_cap, "OOM"); return WKY_CONTRACT_SOLVER_ERROR; } \
            obs = no; ob_cap = nc; \
        } \
        obs[ob_cnt++] = (Obligation){ .pc = (pc_s), .cond = (cond_s), .line = (ln), .col = (cl), \
                                      .kind = (knd), .expr = (ex), .desc = (dsc), .hint = (hnt), \
                                      .decl_len = dsz }; \
    } while (0)

    uint32_t sym_seq = 0;
    uint32_t lc = fn->local_count;

    for (uint32_t ti = 0; ti < post_n; ++ti) {
        uint32_t bi = topo[ti];
        const MirBlock *blk = &fn->blocks[bi];
        SymVal *state = lc ? arena_alloc(arena, sizeof(*state) * lc) : NULL;
        if (lc) memset(state, 0, sizeof(*state) * lc);
        SymVal *fstate = tf_count ? arena_alloc(arena, sizeof(*fstate) * tf_count) : NULL;
        if (tf_count) memset(fstate, 0, sizeof(*fstate) * tf_count);
        SymVal *astate = sa_elems ? arena_alloc(arena, sizeof(*astate) * sa_elems) : NULL;
        if (sa_elems) memset(astate, 0, sizeof(*astate) * sa_elems);
        unsigned char *mut_loan = lc ? arena_alloc(arena, sizeof(*mut_loan) * lc) : NULL;
        if (lc) memset(mut_loan, 0, lc);

        const char *pc_sym = "true";
        if (bi == 0) {
            for (uint32_t pi = 0; pi < pc; ++pi) {
                if (!pvar_valid[pi]) continue;
                uint32_t lid = fn->params[pi].local_id;
                if (lid < lc) {
                    state[lid] = (SymVal){
                        .sym = fmt_arena(arena, "v_%s", fn->params[pi].name),
                        .sort = pvars[pvar_dx_idx[pi]].sort,
                        .valid = 1
                    };
                }
            }
            for (uint32_t fi = 0; fi < tf_count; ++fi) {
                if (!tfields[fi].is_param) continue;
                fstate[fi] = (SymVal){
                    .sym = tfields[fi].entry_sym,
                    .sort = tfields[fi].sort,
                    .valid = 1
                };
            }
            for (uint32_t si = 0; si < sa_count; ++si) {
                if (!sarrs[si].is_param) continue;
                for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                    astate[sarrs[si].elem_off + k] = (SymVal){
                        .sym = sarrs[si].entry_elems[k],
                        .sort = sarrs[si].elem_sort,
                        .valid = 1
                    };
                }
            }
            /* Assume struct @inv on non-out params and globals at entry (checked at all callers/constructors). */
            for (uint32_t pi = 0; pi < pc; ++pi) {
                if (fn->params[pi].mode == MIR_MODE_OUT) continue;
                if (fn->params[pi].refinement_name && fn->params[pi].local_id < lc &&
                    state[fn->params[pi].local_id].valid) {
                    emit_refinement_cond(arena, mod, fn->params[pi].refinement_name,
                                         state[fn->params[pi].local_id], df, &obs, &ob_cnt, &ob_cap,
                                         "true", 1, fn->line, fn->col, "param entry", err_buf, err_cap);
                }
                emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, "true",
                               fn->params[pi].local_id, fn->params[pi].type, 0, 0,
                               tfields, tf_count, fstate, 1, fn->line, fn->col, "param entry");
            }
            for (uint32_t li = 0; li < lc; ++li) {
                if (fn->locals[li].is_global && mir_type_has_inv(mod, fn->locals[li].type)) {
                    emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, "true",
                                   li, fn->locals[li].type, 0, 0,
                                   tfields, tf_count, fstate, 1, fn->line, fn->col, "global entry");
                }
            }
            if (req_node) {
                fflush(df);
                req_decls_len = dsz;
            }
        } else if (in_cnt[bi] == 0) {
            continue; /* unreachable */
        } else if (in_cnt[bi] == 1) {
            pc_sym = in_edges[bi][0].cond;
            if (lc) memcpy(state, in_edges[bi][0].exit_state, sizeof(*state) * lc);
            if (tf_count) memcpy(fstate, in_edges[bi][0].exit_fields, sizeof(*fstate) * tf_count);
            if (sa_elems && in_edges[bi][0].exit_arrs) memcpy(astate, in_edges[bi][0].exit_arrs, sizeof(*astate) * sa_elems);
            if (lc && in_edges[bi][0].exit_mut_loan) memcpy(mut_loan, in_edges[bi][0].exit_mut_loan, lc);
        } else {
            uint32_t ec = in_cnt[bi];
            char *pc_name = fmt_arena(arena, "_pc_b%u", bi);
            fprintf(df, "(define-fun %s () Bool (or", pc_name);
            for (uint32_t ei = 0; ei < ec; ++ei) fprintf(df, " %s", in_edges[bi][ei].cond);
            fputs("))\n", df);
            pc_sym = pc_name;

            for (uint32_t li = 0; li < lc; ++li) {
                int all_valid = 1, all_same = 1;
                SymVal first = in_edges[bi][0].exit_state[li];
                for (uint32_t ei = 0; ei < ec; ++ei) {
                    SymVal ev = in_edges[bi][ei].exit_state[li];
                    if (!ev.valid) { all_valid = 0; break; }
                    if (ev.sym != first.sym && strcmp(ev.sym, first.sym) != 0) all_same = 0;
                    if (!dx_sorts_equal(ev.sort, first.sort)) { all_valid = 0; break; }
                }
                if (!all_valid) continue;
                if (all_same) {
                    state[li] = first;
                } else {
                    char *mname = fmt_arena(arena, "_m%u", sym_seq++);
                    fprintf(df, "(define-fun %s () ", mname);
                    dx_emit_sort(df, first.sort);
                    fputc(' ', df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei)
                        fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, in_edges[bi][ei].exit_state[li].sym);
                    fputs(in_edges[bi][ec - 1].exit_state[li].sym, df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                    fputs(")\n", df);
                    state[li] = (SymVal){ .sym = mname, .sort = first.sort, .valid = 1 };
                }
            }
            if (lc) {
                for (uint32_t li = 0; li < lc; ++li) {
                    unsigned char any_loan = 0;
                    for (uint32_t ei = 0; ei < ec; ++ei) {
                        if (in_edges[bi][ei].exit_mut_loan && in_edges[bi][ei].exit_mut_loan[li]) {
                            any_loan = 1;
                            break;
                        }
                    }
                    mut_loan[li] = any_loan;
                }
            }
            for (uint32_t fi = 0; fi < tf_count; ++fi) {
                int all_valid = 1, all_same = 1;
                SymVal first = in_edges[bi][0].exit_fields[fi];
                for (uint32_t ei = 0; ei < ec; ++ei) {
                    SymVal ev = in_edges[bi][ei].exit_fields[fi];
                    if (!ev.valid) { all_valid = 0; break; }
                    if (ev.sym != first.sym && strcmp(ev.sym, first.sym) != 0) all_same = 0;
                    if (!dx_sorts_equal(ev.sort, first.sort)) { all_valid = 0; break; }
                }
                if (!all_valid) continue;
                if (all_same) {
                    fstate[fi] = first;
                } else {
                    char *mname = fmt_arena(arena, "_fm%u", sym_seq++);
                    fprintf(df, "(define-fun %s () ", mname);
                    dx_emit_sort(df, first.sort);
                    fputc(' ', df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei)
                        fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, in_edges[bi][ei].exit_fields[fi].sym);
                    fputs(in_edges[bi][ec - 1].exit_fields[fi].sym, df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                    fputs(")\n", df);
                    fstate[fi] = (SymVal){ .sym = mname, .sort = first.sort, .valid = 1 };
                }
            }
            for (uint32_t ai = 0; ai < sa_elems; ++ai) {
                int all_valid = 1, all_same = 1;
                SymVal first = in_edges[bi][0].exit_arrs[ai];
                for (uint32_t ei = 0; ei < ec; ++ei) {
                    SymVal ev = in_edges[bi][ei].exit_arrs[ai];
                    if (!ev.valid) { all_valid = 0; break; }
                    if (ev.sym != first.sym && strcmp(ev.sym, first.sym) != 0) all_same = 0;
                    if (!dx_sorts_equal(ev.sort, first.sort)) { all_valid = 0; break; }
                }
                if (!all_valid) continue;
                if (all_same) {
                    astate[ai] = first;
                } else {
                    char *mname = fmt_arena(arena, "_am%u", sym_seq++);
                    fprintf(df, "(define-fun %s () ", mname);
                    dx_emit_sort(df, first.sort);
                    fputc(' ', df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei)
                        fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, in_edges[bi][ei].exit_arrs[ai].sym);
                    fputs(in_edges[bi][ec - 1].exit_arrs[ai].sym, df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                    fputs(")\n", df);
                    astate[ai] = (SymVal){ .sym = mname, .sort = first.sort, .valid = 1 };
                }
            }
        }

        /* Loop header handling:
         * - LOOP_CANONICAL: snapshot entry value of iv (executed specially after hdr insts)
         * - LOOP_ANNOTATED: check @invariant base case on pre-header state, havoc mod_locals,
         *   assume @invariant on havoced state, snapshot 66-bit @decreases measure, then
         *   execute hdr_bb normally!
         * - LOOP_UNMODELED_CALLER: havoc mod_locals with Inv = true, execute hdr_bb normally. */
        int hdr_loop_idx = find_loop_by_hdr(loops, loop_cnt, bi);
        SymVal loop_lo_val = {0};
        if (hdr_loop_idx >= 0) {
            NaturalLoop *lp = &loops[hdr_loop_idx];
            if (lp->kind == LOOP_CANONICAL) {
                uint32_t iv = lp->iv_local;
                if (iv < lc) loop_lo_val = state[iv];
            } else if (lp->kind == LOOP_ANNOTATED) {
                uint32_t hdr_ln = blk->term.line ? blk->term.line : fn->line;
                SubstVec pre_sv = {0};
                if (build_loop_substs(arena, lc, lp, state, tfields, tf_count, fstate,
                                      sarrs, sa_count, astate, lp->inv_node, &pre_sv)) {
                    DxDefinedOb *ldefs = NULL; uint32_t ldcnt = 0;
                    dx_collect_definedness(arena, lp->inv_node, "v_", pre_sv.subs, pre_sv.count, "true", &ldefs, &ldcnt);
                    for (uint32_t di = 0; di < ldcnt; ++di) {
                        const char *gpc = (!strcmp(ldefs[di].guard_smt, "true"))
                                              ? pc_sym : fmt_arena(arena, "(and %s %s)", pc_sym, ldefs[di].guard_smt);
                        PUSH_OB_EX(gpc, ldefs[di].smt_pred, hdr_ln, blk->term.col, ldefs[di].kind, lp->inv_expr,
                                   fmt_arena(arena, "%s (loop @invariant(%s))", ldefs[di].desc, lp->inv_expr),
                                   "guard division/modulo/shift/index inside loop @invariant(...)");
                    }
                    char *inv_pre = dx_to_smt_str(arena, lp->inv_node, pre_sv.subs, pre_sv.count);
                    PUSH_OB_EX(pc_sym, inv_pre, hdr_ln, blk->term.col, "loop_invariant", lp->inv_expr,
                               fmt_arena(arena, "loop @invariant(%s) may not hold on loop entry", lp->inv_expr),
                               "establish the loop invariant before entering the loop");
                } else {
                    PUSH_OB_EX(pc_sym, "false", hdr_ln, blk->term.col, "loop_invariant", lp->inv_expr,
                               fmt_arena(arena, "loop @invariant(%s) references uninitialized/unmodeled state on entry",
                                         lp->inv_expr),
                               "initialize all variables used in @invariant(...) before the loop");
                }
                substvec_free(&pre_sv);
                /* Check struct @inv on loop-modified locals before havoc. */
                for (uint32_t li = 0; li < lc; ++li) {
                    if (lp->mod_locals[li] && mir_type_has_inv(mod, fn->locals[li].type))
                        emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                       li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                       0, hdr_ln, blk->term.col, "loop entry");
                }
                /* Havoc ONLY mod_locals & their tracked fields (automatic framing for unmodified outer vars!). */
                for (uint32_t li = 0; li < lc; ++li) {
                    if (!lp->mod_locals[li]) continue;
                    DxSort ls;
                    if (contract_val_sort(fn->locals[li].type, &ls) &&
                        (ls.kind == DX_SORT_BV || ls.kind == DX_SORT_BOOL || ls.kind == DX_SORT_FLOAT)) {
                        char *lv = fmt_arena(arena, "_lv%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", lv);
                        dx_emit_sort(df, ls);
                        fputs(")\n", df);
                        state[li] = (SymVal){ .sym = lv, .sort = ls, .valid = 1 };
                    } else {
                        state[li].valid = 0;
                    }
                }
                for (uint32_t fi = 0; fi < tf_count; ++fi) {
                    if (tfields[fi].local_id < lc && lp->mod_locals[tfields[fi].local_id]) {
                        char *lfv = fmt_arena(arena, "_lfv%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", lfv);
                        dx_emit_sort(df, tfields[fi].sort);
                        fputs(")\n", df);
                        fstate[fi] = (SymVal){ .sym = lfv, .sort = tfields[fi].sort, .valid = 1 };
                    }
                }
                for (uint32_t si = 0; si < sa_count; ++si) {
                    if (sarrs[si].local_id < lc && lp->mod_locals[sarrs[si].local_id]) {
                        for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                            char *lav = fmt_arena(arena, "_lav%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", lav);
                            dx_emit_sort(df, sarrs[si].elem_sort);
                            fputs(")\n", df);
                            astate[sarrs[si].elem_off + k] = (SymVal){ .sym = lav, .sort = sarrs[si].elem_sort, .valid = 1 };
                        }
                    }
                }
                for (uint32_t li = 0; li < lc; ++li) {
                    if (lp->mod_locals[li] && mir_type_has_inv(mod, fn->locals[li].type))
                        emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                       li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                       1, hdr_ln, blk->term.col, "loop havoc");
                }
                SubstVec hdr_sv = {0};
                if (build_loop_substs(arena, lc, lp, state, tfields, tf_count, fstate,
                                      sarrs, sa_count, astate, lp->inv_node, &hdr_sv)) {
                    char *inv_hdr = dx_to_smt_str(arena, lp->inv_node, hdr_sv.subs, hdr_sv.count);
                    char *hpc = fmt_arena(arena, "_linv%u", sym_seq++);
                    fprintf(df, "(define-fun %s () Bool (and %s %s))\n", hpc, pc_sym, inv_hdr);
                    pc_sym = hpc;
                }
                substvec_free(&hdr_sv);
                if (lp->dec_tuple.count > 0) {
                    lp->entry_dec_smt = arena_alloc(arena, sizeof(const char *) * lp->dec_tuple.count);
                    for (uint32_t di = 0; di < lp->dec_tuple.count; ++di) {
                        SubstVec dec_sv = {0};
                        if (build_loop_substs(arena, lc, lp, state, tfields, tf_count, fstate,
                                              sarrs, sa_count, astate, lp->dec_tuple.nodes[di], &dec_sv)) {
                            lp->entry_dec_smt[di] = dx_to_smt_measure66_str(arena, lp->dec_tuple.nodes[di],
                                                                            dec_sv.subs, dec_sv.count);
                        } else {
                            lp->entry_dec_smt[di] = NULL;
                        }
                        substvec_free(&dec_sv);
                    }
                }
                if (lp->is_canon_total_ok && lp->iv_local < lc && state[lp->iv_local].valid) {
                    lp->canon_iv_entry_sym = state[lp->iv_local].sym;
                    if (mod->explain_facts) {
                        fprintf(stdout, "[fact] %s:%u: induction var '%s' increases monotonically toward '%s' (source: canonical counted loop)\n",
                                fn->name, hdr_ln,
                                fn->locals[lp->iv_local].name ? fn->locals[lp->iv_local].name : "i",
                                lp->hi_local < lc && fn->locals[lp->hi_local].name ? fn->locals[lp->hi_local].name : "hi");
                    }
                }
            } else if (lp->kind == LOOP_UNMODELED_CALLER) {
                for (uint32_t li = 0; li < lc; ++li) {
                    if (!lp->mod_locals[li]) continue;
                    DxSort ls;
                    if (contract_val_sort(fn->locals[li].type, &ls) &&
                        (ls.kind == DX_SORT_BV || ls.kind == DX_SORT_BOOL || ls.kind == DX_SORT_FLOAT)) {
                        char *lv = fmt_arena(arena, "_lu%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", lv);
                        dx_emit_sort(df, ls);
                        fputs(")\n", df);
                        state[li] = (SymVal){ .sym = lv, .sort = ls, .valid = 1 };
                    } else {
                        state[li].valid = 0;
                    }
                }
                for (uint32_t fi = 0; fi < tf_count; ++fi) {
                    if (tfields[fi].local_id < lc && lp->mod_locals[tfields[fi].local_id]) {
                        char *lfv = fmt_arena(arena, "_lfu%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", lfv);
                        dx_emit_sort(df, tfields[fi].sort);
                        fputs(")\n", df);
                        fstate[fi] = (SymVal){ .sym = lfv, .sort = tfields[fi].sort, .valid = 1 };
                    }
                }
                for (uint32_t si = 0; si < sa_count; ++si) {
                    if (sarrs[si].local_id < lc && lp->mod_locals[sarrs[si].local_id]) {
                        for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                            char *lav = fmt_arena(arena, "_lau%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", lav);
                            dx_emit_sort(df, sarrs[si].elem_sort);
                            fputs(")\n", df);
                            astate[sarrs[si].elem_off + k] = (SymVal){ .sym = lav, .sort = sarrs[si].elem_sort, .valid = 1 };
                        }
                    }
                }
            }
        }

        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            int is_ghost_proof = (in->is_ghost && in->op == MIR_OP_CALL && in->callee_name &&
                                  mir_find_func(mod, in->callee_name) &&
                                  mir_find_func(mod, in->callee_name)->assurance.is_proof_fn);
            if (in->is_ghost && !is_ghost_proof) continue;
            uint32_t flat_i = inst_off[bi] + ii;

            /* Phase 1.7 Coverage matrix gate: reject unverified opcodes in verified builds. */
            const WkyMirOpCoverage *cov = wky_mir_opcode_coverage(in->op);
            if (!cov) {
                PUSH_OB_EX(pc_sym, "false", in->line, in->col, "coverage", "unknown opcode",
                           "MIR opcode has no coverage matrix row (fail-closed)",
                           "add a row in k_mir_cov with obligations and tests");
            } else if ((check_no_abort || check_total || fn->assurance.is_boundary || mod->strict_cert) &&
                       cov->status == WKY_COV_REJECTED_IN_VERIFIED) {
                PUSH_OB_EX(pc_sym, "false", in->line, in->col, "coverage", cov->name,
                           fmt_arena(arena, "%s function cannot execute '%s': %s",
                                     check_total ? "@total" : "@no_abort", cov->name, cov->obligations),
                           "call a statically known function directly instead of an indirect callback");
            }

            /* Check array/vec/slice index projections under @no_abort and track bounds proof. */
            uint32_t proj_idx_cnt = 0;
            int all_idx_proved = 1;
            {
                const MirPath *paths[3] = {
                    in->has_dst_path ? &in->dst_path : NULL,
                    in->has_src_path ? &in->src_path : NULL,
                    in->has_src2_path ? &in->src2_path : NULL
                };
                for (int pk = 0; pk < 3; ++pk) {
                    const MirPath *p = paths[pk];
                    if (!p || p->proj_count == 0 || p->root_local >= lc) continue;
                    const MirType *pty = fn->locals[p->root_local].type;
                    for (uint32_t pj = 0; pj < p->proj_count && pty; ++pj) {
                        const MirProj *pr = &p->projs[pj];
                        if (pr->kind == MIR_PROJ_FIELD) {
                            if (pty->kind == MIR_TY_VIEW_REF || pty->kind == MIR_TY_OWNER) pty = pty->inner;
                            const MirStruct *ms = (pty && pty->kind == MIR_TY_STRUCT && pty->name)
                                                      ? mir_find_struct(mod, pty->name) : NULL;
                            pty = (ms && pr->field_index < ms->field_count) ? ms->fields[pr->field_index].type : NULL;
                        } else if (pr->kind == MIR_PROJ_DEREF) {
                            pty = pty->inner;
                        } else if (pr->kind == MIR_PROJ_INDEX) {
                            proj_idx_cnt++;
                            if (pty->kind == MIR_TY_VIEW_REF && pty->inner) pty = pty->inner;
                            if (pty->kind == MIR_TY_ARRAY && pty->array_len > 0) {
                                if (!check_no_abort) {
                                    all_idx_proved = 0;
                                } else if (pr->index_expr.kind == MIR_SYM_CONST) {
                                    if (pr->index_expr.value < 0 ||
                                        (uint64_t)pr->index_expr.value >= pty->array_len) {
                                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "bounds",
                                                   fmt_arena(arena, "idx < %llu", (unsigned long long)pty->array_len),
                                                   "constant array index out of bounds under @no_abort",
                                                   "ensure the constant index is strictly less than the array length");
                                        all_idx_proved = 0;
                                    }
                                } else if ((pr->index_expr.kind == MIR_SYM_LOCAL ||
                                            pr->index_expr.kind == MIR_SYM_AFFINE) &&
                                           pr->index_expr.local_id < lc &&
                                           state[pr->index_expr.local_id].valid) {
                                    DxSort u64s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                                    const char *isym = coerce_sym_bv(arena, state[pr->index_expr.local_id], u64s);
                                    if (isym) {
                                        if (pr->index_expr.kind == MIR_SYM_AFFINE) {
                                            if (pr->index_expr.scale != 1)
                                                isym = fmt_arena(arena, "(bvmul %s (_ bv%llu 64))",
                                                                 isym, (unsigned long long)(uint64_t)pr->index_expr.scale);
                                            if (pr->index_expr.value != 0)
                                                isym = fmt_arena(arena, "(bvadd %s (_ bv%llu 64))",
                                                                 isym, (unsigned long long)(uint64_t)pr->index_expr.value);
                                        }
                                        PUSH_OB_EX(pc_sym,
                                                   fmt_arena(arena, "(bvult %s (_ bv%llu 64))",
                                                             isym, (unsigned long long)pty->array_len),
                                                   in->line, in->col, "bounds",
                                                   fmt_arena(arena, "0 <= idx < %llu", (unsigned long long)pty->array_len),
                                                   "array index may be out of bounds under @no_abort",
                                                   "add `@requires(idx < N)` or guard the index before accessing the array");
                                    } else {
                                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "bounds", "idx < N",
                                                   "array index sort unmodeled under @no_abort",
                                                   "use a fixed-width integer index (i32/i64/u32/u64)");
                                        all_idx_proved = 0;
                                    }
                                } else {
                                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "bounds", "idx < N",
                                               "dynamic array index unmodeled; cannot prove bounds under @no_abort",
                                               "bind the index to a bounded local or canonical counted loop variable");
                                    all_idx_proved = 0;
                                }
                            } else {
                                /* Vec / Slice length not yet modeled in BV SMT -> keep runtime bounds check! */
                                all_idx_proved = 0;
                            }
                            pty = pty->inner;
                        }
                    }
                }
            }

            switch (in->op) {
            case MIR_OP_END_LOAN:
            case MIR_OP_END_SCOPE:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    mut_loan[in->dst_local] = 0;
                break;
            case MIR_OP_NOP:
            case MIR_OP_ORIGIN_JOIN:
            case MIR_OP_LOOP_INDEX:
            case MIR_OP_GHOST:
            case MIR_OP_ASSERT:
            case MIR_OP_ASSUME:
            case MIR_OP_LINEARIZE:
            case MIR_OP_LOCK_ACQUIRE:
            case MIR_OP_LOCK_RELEASE:
            case MIR_OP_ATOMIC_LOAD:
            case MIR_OP_ATOMIC_STORE:
            case MIR_OP_ATOMIC_CAS:
            case MIR_OP_FREE:
            case MIR_OP_DROP:
                break;

            case MIR_OP_CONST_INT:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (bv_int_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_BV) {
                        uint64_t uv = (uint64_t)in->int_imm;
                        if (ds.width < 64) uv &= ((1ULL << ds.width) - 1ULL);
                        state[in->dst_local] = (SymVal){
                            .sym = fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)uv, ds.width),
                            .sort = ds, .valid = 1
                        };
                    } else if (ds.kind == DX_SORT_BOOL) {
                        state[in->dst_local] = (SymVal){
                            .sym = in->int_imm ? "true" : "false",
                            .sort = ds, .valid = 1
                        };
                    }
                }
                break;

            case MIR_OP_CONST_BOOL:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    state[in->dst_local] = (SymVal){
                        .sym = in->int_imm ? "true" : "false",
                        .sort = (DxSort){ .kind = DX_SORT_BOOL }, .valid = 1
                    };
                }
                break;

            case MIR_OP_CONST_FLOAT:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (contract_val_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_FLOAT) {
                        char *fnm = fmt_arena(arena, "_fl%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", fnm);
                        dx_emit_sort(df, ds);
                        fputs(")\n", df);
                        state[in->dst_local] = (SymVal){ .sym = fnm, .sort = ds, .valid = 1 };
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                }
                break;

            case MIR_OP_CONST_NULL:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (bv_int_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_BV) {
                        state[in->dst_local] = (SymVal){
                            .sym = fmt_arena(arena, "(_ bv0 %u)", ds.width),
                            .sort = ds, .valid = 1
                        };
                    } else if (contract_val_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_BOOL) {
                        state[in->dst_local] = (SymVal){ .sym = "false", .sort = ds, .valid = 1 };
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                    for (uint32_t fi = 0; fi < tf_count; ++fi) {
                        if (tfields[fi].local_id != in->dst_local) continue;
                        if (tfields[fi].sort.kind == DX_SORT_BV) {
                            fstate[fi] = (SymVal){
                                .sym = fmt_arena(arena, "(_ bv0 %u)", tfields[fi].sort.width),
                                .sort = tfields[fi].sort, .valid = 1
                            };
                        } else if (tfields[fi].sort.kind == DX_SORT_BOOL) {
                            fstate[fi] = (SymVal){ .sym = "false", .sort = tfields[fi].sort, .valid = 1 };
                        } else {
                            char *fnm = fmt_arena(arena, "_fz%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", fnm);
                            dx_emit_sort(df, tfields[fi].sort);
                            fputs(")\n", df);
                            fstate[fi] = (SymVal){ .sym = fnm, .sort = tfields[fi].sort, .valid = 1 };
                        }
                    }
                }
                break;

            case MIR_OP_COPY:
            case MIR_OP_LOAD:
            case MIR_OP_MOVE:
                if (proj_idx_cnt > 0 && check_no_abort && all_idx_proved)
                    cand_proved[flat_i] = 1;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    int tf_idx = -1;
                    int sa_src = -1;
                    if (in->has_src_path && in->src_path.proj_count == 1 &&
                        in->src_path.projs[0].kind == MIR_PROJ_FIELD) {
                        tf_idx = find_tracked_field(tfields, tf_count,
                                                    in->src_path.root_local,
                                                    in->src_path.projs[0].field_index);
                    } else if (in->has_src_path && in->src_path.proj_count == 1 &&
                               in->src_path.projs[0].kind == MIR_PROJ_INDEX) {
                        sa_src = find_scalar_arr(sarrs, sa_count, in->src_path.root_local);
                    }
                    if (sa_src >= 0) {
                        const ScalarArr *sa = &sarrs[sa_src];
                        const MirSymExpr *ix = &in->src_path.projs[0].index_expr;
                        DxSort ds;
                        int has_ds = contract_val_sort(fn->locals[in->dst_local].type, &ds);
                        if (ix->kind == MIR_SYM_CONST && ix->value >= 0 && (uint64_t)ix->value < sa->len) {
                            SymVal ev = astate[sa->elem_off + (uint64_t)ix->value];
                            const char *c = (ev.valid && has_ds) ? coerce_sym_bv(arena, ev, ds) : NULL;
                            state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                                     : (SymVal){ .valid = 0 };
                        } else if (contract_arr_all_valid(astate, sa) && has_ds) {
                            const char *isym = resolve_sym_idx64(arena, lc, state, ix);
                            if (isym) {
                                char *an = fmt_arena(arena, "_ar%u", sym_seq++);
                                fprintf(df, "(define-fun %s () ", an);
                                dx_emit_sort(df, sa->elem_sort);
                                fputc(' ', df);
                                for (uint64_t k = 0; k + 1 < sa->len; ++k)
                                    fprintf(df, "(ite (= %s (_ bv%llu 64)) %s ",
                                            isym, (unsigned long long)k, astate[sa->elem_off + k].sym);
                                fputs(astate[sa->elem_off + sa->len - 1].sym, df);
                                for (uint64_t k = 0; k + 1 < sa->len; ++k) fputc(')', df);
                                fputs(")\n", df);
                                SymVal av = { .sym = an, .sort = sa->elem_sort, .valid = 1 };
                                const char *c = coerce_sym_bv(arena, av, ds);
                                state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                                         : (SymVal){ .valid = 0 };
                            } else {
                                state[in->dst_local].valid = 0;
                            }
                        } else {
                            state[in->dst_local].valid = 0;
                        }
                    } else if (tf_idx >= 0 && fstate[tf_idx].valid) {
                        DxSort ds;
                        SymVal sv = fstate[tf_idx];
                        if (contract_val_sort(fn->locals[in->dst_local].type, &ds)) {
                            const char *c = coerce_sym_bv(arena, sv, ds);
                            state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                                     : (SymVal){ .valid = 0 };
                        } else {
                            state[in->dst_local] = sv;
                        }
                    } else if (in->has_src_path && in->src_path.proj_count == 0 &&
                               in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                        DxSort ds;
                        SymVal sv = state[in->src_path.root_local];
                        if (contract_val_sort(fn->locals[in->dst_local].type, &ds)) {
                            const char *c = coerce_sym_bv(arena, sv, ds);
                            state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                                     : (SymVal){ .valid = 0 };
                        } else {
                            state[in->dst_local] = sv;
                        }
                    } else {
                        DxSort ds;
                        if (contract_val_sort(fn->locals[in->dst_local].type, &ds) &&
                            (ds.kind == DX_SORT_BV || ds.kind == DX_SORT_BOOL || ds.kind == DX_SORT_FLOAT)) {
                            char *un = fmt_arena(arena, "_u%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", un);
                            dx_emit_sort(df, ds);
                            fputs(")\n", df);
                            state[in->dst_local] = (SymVal){ .sym = un, .sort = ds, .valid = 1 };
                        } else {
                            state[in->dst_local].valid = 0;
                        }
                    }
                    /* Propagate tracked fields on whole-struct copy/move. */
                    if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc) {
                        mut_loan[in->dst_local] = mut_loan[in->src_path.root_local];
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != in->dst_local) continue;
                            int si = find_tracked_field(tfields, tf_count,
                                                        in->src_path.root_local,
                                                        tfields[fi].field_idx);
                            if (si >= 0) fstate[fi] = fstate[si];
                            else fstate[fi].valid = 0;
                        }
                        int dsa = find_scalar_arr(sarrs, sa_count, in->dst_local);
                        int ssa = find_scalar_arr(sarrs, sa_count, in->src_path.root_local);
                        if (dsa >= 0) {
                            if (ssa >= 0 && sarrs[dsa].len == sarrs[ssa].len &&
                                dx_sorts_equal(sarrs[dsa].elem_sort, sarrs[ssa].elem_sort)) {
                                for (uint64_t k = 0; k < sarrs[dsa].len; ++k)
                                    astate[sarrs[dsa].elem_off + k] = astate[sarrs[ssa].elem_off + k];
                            } else {
                                for (uint64_t k = 0; k < sarrs[dsa].len; ++k)
                                    astate[sarrs[dsa].elem_off + k].valid = 0;
                            }
                        }
                    } else {
                        mut_loan[in->dst_local] = 0;
                        int dsa = find_scalar_arr(sarrs, sa_count, in->dst_local);
                        if (dsa >= 0) {
                            for (uint64_t k = 0; k < sarrs[dsa].len; ++k)
                                astate[sarrs[dsa].elem_off + k].valid = 0;
                        }
                    }
                }
                break;

            case MIR_OP_STORE:
            case MIR_OP_REINIT:
                if (proj_idx_cnt > 0 && check_no_abort && all_idx_proved)
                    cand_proved[flat_i] = 1;
                if (in->has_dst_path && in->dst_path.proj_count == 2 &&
                    in->dst_path.projs[0].kind == MIR_PROJ_INDEX &&
                    in->dst_path.projs[1].kind == MIR_PROJ_FIELD) {
                    if (in->dst_path.projs[0].index_expr.kind == MIR_SYM_CONST &&
                        in->dst_path.projs[0].index_expr.value >= 0) {
                        uint64_t ei = (uint64_t)in->dst_path.projs[0].index_expr.value;
                        int tf_idx = find_tracked_field_elem(tfields, tf_count, in->dst_path.root_local,
                                                             in->dst_path.projs[1].field_index, 1, ei);
                        if (tf_idx >= 0) {
                            if (in->has_src_path && in->src_path.proj_count == 0 &&
                                in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                                const char *c = coerce_sym_bv(arena, state[in->src_path.root_local],
                                                              tfields[tf_idx].sort);
                                fstate[tf_idx] = c ? (SymVal){ .sym = c, .sort = tfields[tf_idx].sort, .valid = 1 }
                                                   : (SymVal){ .valid = 0 };
                            } else {
                                fstate[tf_idx].valid = 0;
                            }
                        }
                    } else {
                        /* Dynamic array-of-struct element write invalidates tracked fields conservatively. */
                        for (uint32_t fi = 0; fi < tf_count; ++fi)
                            if (tfields[fi].local_id == in->dst_path.root_local &&
                                tfields[fi].has_elem_idx &&
                                tfields[fi].field_idx == in->dst_path.projs[1].field_index)
                                fstate[fi].valid = 0;
                    }
                } else if (in->has_dst_path && in->dst_path.proj_count == 1 &&
                    in->dst_path.projs[0].kind == MIR_PROJ_FIELD) {
                    int tf_idx = find_tracked_field(tfields, tf_count,
                                                    in->dst_path.root_local,
                                                    in->dst_path.projs[0].field_index);
                    if (tf_idx >= 0) {
                        if (in->has_src_path && in->src_path.proj_count == 0 &&
                            in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                            const char *c = coerce_sym_bv(arena, state[in->src_path.root_local],
                                                          tfields[tf_idx].sort);
                            fstate[tf_idx] = c ? (SymVal){ .sym = c, .sort = tfields[tf_idx].sort, .valid = 1 }
                                               : (SymVal){ .valid = 0 };
                        } else {
                            char *hv = fmt_arena(arena, "_fhv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", hv);
                            dx_emit_sort(df, tfields[tf_idx].sort);
                            fputs(")\n", df);
                            fstate[tf_idx] = (SymVal){ .sym = hv, .sort = tfields[tf_idx].sort, .valid = 1 };
                        }
                    }
                } else if (in->has_dst_path && in->dst_path.proj_count == 1 &&
                           in->dst_path.projs[0].kind == MIR_PROJ_INDEX) {
                    int dsa = find_scalar_arr(sarrs, sa_count, in->dst_path.root_local);
                    if (dsa >= 0) {
                        const ScalarArr *sa = &sarrs[dsa];
                        const MirSymExpr *ix = &in->dst_path.projs[0].index_expr;
                        const char *vsym = NULL;
                        if (in->has_src_path && in->src_path.proj_count == 0 &&
                            in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                            vsym = coerce_sym_bv(arena, state[in->src_path.root_local], sa->elem_sort);
                        }
                        if (ix->kind == MIR_SYM_CONST && ix->value >= 0 && (uint64_t)ix->value < sa->len) {
                            astate[sa->elem_off + (uint64_t)ix->value] =
                                vsym ? (SymVal){ .sym = vsym, .sort = sa->elem_sort, .valid = 1 }
                                     : (SymVal){ .valid = 0 };
                        } else {
                            const char *isym = vsym ? resolve_sym_idx64(arena, lc, state, ix) : NULL;
                            for (uint64_t k = 0; k < sa->len; ++k) {
                                SymVal prev = astate[sa->elem_off + k];
                                if (isym && prev.valid) {
                                    char *aw = fmt_arena(arena, "_aw%u", sym_seq++);
                                    fprintf(df, "(define-fun %s () ", aw);
                                    dx_emit_sort(df, sa->elem_sort);
                                    fprintf(df, " (ite (= %s (_ bv%llu 64)) %s %s))\n",
                                            isym, (unsigned long long)k, vsym, prev.sym);
                                    astate[sa->elem_off + k] = (SymVal){ .sym = aw, .sort = sa->elem_sort, .valid = 1 };
                                } else {
                                    astate[sa->elem_off + k].valid = 0;
                                }
                            }
                        }
                    } else if (in->dst_path.projs[0].index_expr.kind == MIR_SYM_CONST &&
                               in->dst_path.projs[0].index_expr.value >= 0 &&
                               in->has_src_path && in->src_path.proj_count == 0 &&
                               in->src_path.root_local < lc) {
                        uint64_t ei = (uint64_t)in->dst_path.projs[0].index_expr.value;
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != in->dst_path.root_local ||
                                !tfields[fi].has_elem_idx || tfields[fi].elem_idx != ei) continue;
                            int si = find_tracked_field(tfields, tf_count,
                                                        in->src_path.root_local,
                                                        tfields[fi].field_idx);
                            if (si >= 0) fstate[fi] = fstate[si];
                            else fstate[fi].valid = 0;
                        }
                    }
                } else if (in->has_dst_path && in->dst_path.proj_count == 0 &&
                           in->dst_path.root_local < lc) {
                    uint32_t dl = in->dst_path.root_local;
                    if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                        DxSort ds;
                        if (contract_val_sort(fn->locals[dl].type, &ds)) {
                            const char *c = coerce_sym_bv(arena, state[in->src_path.root_local], ds);
                            state[dl] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                          : (SymVal){ .valid = 0 };
                        } else {
                            state[dl].valid = 0;
                        }
                    } else {
                        state[dl].valid = 0;
                    }
                    if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc) {
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != dl) continue;
                            int si = find_tracked_field(tfields, tf_count,
                                                        in->src_path.root_local,
                                                        tfields[fi].field_idx);
                            if (si >= 0) fstate[fi] = fstate[si];
                            else fstate[fi].valid = 0;
                        }
                        int dsa = find_scalar_arr(sarrs, sa_count, dl);
                        int ssa = find_scalar_arr(sarrs, sa_count, in->src_path.root_local);
                        if (dsa >= 0) {
                            if (ssa >= 0 && sarrs[dsa].len == sarrs[ssa].len &&
                                dx_sorts_equal(sarrs[dsa].elem_sort, sarrs[ssa].elem_sort)) {
                                for (uint64_t k = 0; k < sarrs[dsa].len; ++k)
                                    astate[sarrs[dsa].elem_off + k] = astate[sarrs[ssa].elem_off + k];
                            } else {
                                for (uint64_t k = 0; k < sarrs[dsa].len; ++k)
                                    astate[sarrs[dsa].elem_off + k].valid = 0;
                            }
                        }
                    } else {
                        int dsa = find_scalar_arr(sarrs, sa_count, dl);
                        if (dsa >= 0) {
                            for (uint64_t k = 0; k < sarrs[dsa].len; ++k)
                                astate[sarrs[dsa].elem_off + k].valid = 0;
                        }
                    }
                }
                if (in->has_dst_path && in->dst_path.root_local < lc &&
                    fn->locals[in->dst_path.root_local].is_global &&
                    mir_type_has_inv(mod, fn->locals[in->dst_path.root_local].type)) {
                    emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                   in->dst_path.root_local,
                                   fn->locals[in->dst_path.root_local].type,
                                   0, 0, tfields, tf_count, fstate, 0,
                                   in->line, in->col, "global store");
                }
                break;

            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
                    in->has_src_path && in->src_path.proj_count == 0 &&
                    in->has_src2_path && in->src2_path.proj_count == 0) {
                    DxSort ds;
                    if (contract_val_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_FLOAT) {
                        /* IEEE floating-point arithmetic (+, -, *, /, %) never aborts/traps in Whisky. */
                        char *ft = fmt_arena(arena, "_fop%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", ft);
                        dx_emit_sort(df, ds);
                        fputs(")\n", df);
                        state[in->dst_local] = (SymVal){ .sym = ft, .sort = ds, .valid = 1 };
                        break;
                    }
                    if (!bv_int_sort(fn->locals[in->dst_local].type, &ds) || !is_bv_scalar(ds)) {
                        if (ds.kind == DX_SORT_BOOL &&
                            (in->sub_op == MIR_BIN_AND || in->sub_op == MIR_BIN_OR || in->sub_op == MIR_BIN_XOR)) {
                            SymVal lv = state[in->src_path.root_local];
                            SymVal rv = state[in->src2_path.root_local];
                            const char *ls = coerce_sym_bv(arena, lv, ds);
                            const char *rs = coerce_sym_bv(arena, rv, ds);
                            if (ls && rs) {
                                const char *bop = in->sub_op == MIR_BIN_AND ? "and" :
                                                  in->sub_op == MIR_BIN_OR  ? "or"  : "distinct";
                                char *t = fmt_arena(arena, "_t%u", sym_seq++);
                                fprintf(df, "(define-fun %s () Bool (%s %s %s))\n", t, bop, ls, rs);
                                state[in->dst_local] = (SymVal){ .sym = t, .sort = ds, .valid = 1 };
                            } else {
                                state[in->dst_local].valid = 0;
                            }
                        } else {
                            state[in->dst_local].valid = 0;
                        }
                        break;
                    }
                    const char *ls = coerce_sym_bv(arena, state[in->src_path.root_local], ds);
                    const char *rs = coerce_sym_bv(arena, state[in->src2_path.root_local], ds);
                    if (!ls || !rs) { state[in->dst_local].valid = 0; break; }
                    uint32_t w = ds.width;
                    int sgn = ds.is_signed;
                    const char *op = "bvadd";
                    switch (in->sub_op) {
                    case MIR_BIN_ADD: op = "bvadd"; break;
                    case MIR_BIN_SUB: op = "bvsub"; break;
                    case MIR_BIN_MUL: op = "bvmul"; break;
                    case MIR_BIN_DIV: op = sgn ? "bvsdiv" : "bvudiv"; break;
                    case MIR_BIN_MOD: op = sgn ? "bvsrem" : "bvurem"; break;
                    case MIR_BIN_AND: op = "bvand"; break;
                    case MIR_BIN_OR:  op = "bvor";  break;
                    case MIR_BIN_XOR: op = "bvxor"; break;
                    case MIR_BIN_SHL: op = "bvshl"; break;
                    case MIR_BIN_SHR: op = sgn ? "bvashr" : "bvlshr"; break;
                    default: break;
                    }
                    char *t = fmt_arena(arena, "_t%u", sym_seq++);
                    fprintf(df, "(define-fun %s () (_ BitVec %u) (%s %s %s))\n", t, w, op, ls, rs);
                    if (in->sub_op == MIR_BIN_MOD && !sgn) {
                        /* Euclidean remainder tautology (BitVec.umod_lt in Lean stdlib):
                         * avoids 32/64-bit divider bit-blasting timeout in Z3/cvc5 (e.g. gcd). */
                        fprintf(df, "(assert (=> (distinct %s (_ bv0 %u)) (bvult %s %s)))\n",
                                rs, w, t, rs);
                    }
                    if (check_no_abort && in->op == MIR_OP_CHECKED_BINOP) {
                        int emitted_safety = 0;
                        if (in->sub_op == MIR_BIN_ADD) {
                            emitted_safety = 1;
                            if (sgn) {
                                const char *ml = bv_msb(arena, ls, w), *mr = bv_msb(arena, rs, w), *mt = bv_msb(arena, t, w);
                                PUSH_OB_EX(pc_sym, fmt_arena(arena, "(not (and (= %s %s) (distinct %s %s)))", ml, mr, mt, ml),
                                           in->line, in->col, "overflow", "signed add no-overflow",
                                           na_chain ? fmt_arena(arena, "checked signed ADD may overflow under @no_abort (call chain: %s)", na_chain)
                                                    : "checked signed ADD may overflow under @no_abort",
                                           "add a `@requires(...)` bound (e.g., for positive values `rhs <= MAX - lhs`) or guard before adding");
                            } else {
                                PUSH_OB_EX(pc_sym, fmt_arena(arena, "(not (bvult %s %s))", t, ls),
                                           in->line, in->col, "overflow", "unsigned add no-overflow",
                                           na_chain ? fmt_arena(arena, "checked unsigned ADD may overflow under @no_abort (call chain: %s)", na_chain)
                                                    : "checked unsigned ADD may overflow under @no_abort",
                                           "add `@requires(rhs <= MAX - lhs)` (or guard with `if (rhs <= MAX - lhs)`) before adding");
                            }
                        } else if (in->sub_op == MIR_BIN_SUB) {
                            emitted_safety = 1;
                            if (sgn) {
                                const char *ml = bv_msb(arena, ls, w), *mr = bv_msb(arena, rs, w), *mt = bv_msb(arena, t, w);
                                PUSH_OB_EX(pc_sym, fmt_arena(arena, "(not (and (distinct %s %s) (distinct %s %s)))", ml, mr, mt, ml),
                                           in->line, in->col, "overflow", "signed sub no-overflow",
                                           na_chain ? fmt_arena(arena, "checked signed SUB may overflow under @no_abort (call chain: %s)", na_chain)
                                                    : "checked signed SUB may overflow under @no_abort",
                                           "add `@requires(...)` range bounds before subtracting");
                            } else {
                                PUSH_OB_EX(pc_sym, fmt_arena(arena, "(not (bvult %s %s))", ls, rs),
                                           in->line, in->col, "overflow", "unsigned sub no-underflow",
                                           na_chain ? fmt_arena(arena, "checked unsigned SUB may underflow under @no_abort (call chain: %s)", na_chain)
                                                    : "checked unsigned SUB may underflow under @no_abort",
                                           "require `lhs >= rhs` before unsigned subtraction");
                            }
                        } else if (in->sub_op == MIR_BIN_MUL) {
                            emitted_safety = 1;
                            if (sgn) {
                                PUSH_OB_EX(pc_sym,
                                           fmt_arena(arena, "(= (bvmul ((_ sign_extend %u) %s) ((_ sign_extend %u) %s)) ((_ sign_extend %u) %s))",
                                                     w, ls, w, rs, w, t),
                                           in->line, in->col, "overflow", "signed mul no-overflow",
                                           na_chain ? fmt_arena(arena, "checked signed MUL may overflow under @no_abort (call chain: %s)", na_chain)
                                                    : "checked signed MUL may overflow under @no_abort",
                                           "bound operands via `@requires(...)` or widen before multiplying");
                            } else {
                                PUSH_OB_EX(pc_sym,
                                           fmt_arena(arena, "(= ((_ extract %u %u) (bvmul ((_ zero_extend %u) %s) ((_ zero_extend %u) %s))) (_ bv0 %u))",
                                                     2 * w - 1, w, w, ls, w, rs, w),
                                           in->line, in->col, "overflow", "unsigned mul no-overflow",
                                           na_chain ? fmt_arena(arena, "checked unsigned MUL may overflow under @no_abort (call chain: %s)", na_chain)
                                                    : "checked unsigned MUL may overflow under @no_abort",
                                           "bound operands via `@requires(...)` or widen before multiplying");
                            }
                        } else if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
                            emitted_safety = 1;
                            PUSH_OB_EX(pc_sym, fmt_arena(arena, "(distinct %s (_ bv0 %u))", rs, w),
                                       in->line, in->col, "div0", "divisor != 0",
                                       na_chain ? fmt_arena(arena, "division/modulo by zero possible under @no_abort (call chain: %s)", na_chain)
                                                : "division/modulo by zero possible under @no_abort",
                                       "add `@requires(d != 0)` or guard against zero divisor");
                            if (sgn) {
                                PUSH_OB_EX(pc_sym,
                                           fmt_arena(arena, "(not (and (= %s %s) (= %s %s)))",
                                                     ls, bv_min_signed(arena, w), rs, bv_all_ones(arena, w)),
                                           in->line, in->col, "div_overflow", "!(lhs == INT_MIN && rhs == -1)",
                                           na_chain ? fmt_arena(arena, "signed division/modulo INT_MIN / -1 overflow possible under @no_abort (call chain: %s)", na_chain)
                                                    : "signed division/modulo INT_MIN / -1 overflow possible under @no_abort",
                                           "add `@requires(!(a == INT_MIN && d == -1))` (or `d != -1` / `a > INT_MIN`)");
                            }
                        }
                        if (emitted_safety && (proj_idx_cnt == 0 || all_idx_proved))
                            cand_proved[flat_i] = 1;
                    } else if (check_no_abort && in->op == MIR_OP_WRAP_BINOP &&
                               (in->sub_op == MIR_BIN_SHL || in->sub_op == MIR_BIN_SHR)) {
                        PUSH_OB_EX(pc_sym, fmt_arena(arena, "(bvult %s (_ bv%u %u))", rs, w, w),
                                   in->line, in->col, "shift",
                                   fmt_arena(arena, "shift < %u", w),
                                   "shift count >= bit width (poison/UB) possible under @no_abort",
                                   "mask shift count or add `@requires(s < bit_width)`");
                        if (proj_idx_cnt == 0 || all_idx_proved)
                            cand_proved[flat_i] = 1;
                    }
                    state[in->dst_local] = (SymVal){ .sym = t, .sort = ds, .valid = 1 };
                } else if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    state[in->dst_local].valid = 0;
                }
                break;

            case MIR_OP_CMP:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
                    in->has_src_path && in->src_path.proj_count == 0 &&
                    in->has_src2_path && in->src2_path.proj_count == 0) {
                    SymVal lv = state[in->src_path.root_local];
                    SymVal rv = state[in->src2_path.root_local];
                    if (!lv.valid || !rv.valid) { state[in->dst_local].valid = 0; break; }
                    if (lv.sort.kind == DX_SORT_BOOL && rv.sort.kind == DX_SORT_BOOL) {
                        const char *cop = in->sub_op == MIR_CMP_EQ ? "=" : "distinct";
                        char *t = fmt_arena(arena, "_c%u", sym_seq++);
                        fprintf(df, "(define-fun %s () Bool (%s %s %s))\n", t, cop, lv.sym, rv.sym);
                        state[in->dst_local] = (SymVal){ .sym = t, .sort = (DxSort){ .kind = DX_SORT_BOOL }, .valid = 1 };
                        break;
                    }
                    if (lv.sort.kind == DX_SORT_FLOAT || rv.sort.kind == DX_SORT_FLOAT) {
                        char *t = fmt_arena(arena, "_fc%u", sym_seq++);
                        fprintf(df, "(declare-const %s Bool)\n", t);
                        state[in->dst_local] = (SymVal){ .sym = t, .sort = (DxSort){ .kind = DX_SORT_BOOL }, .valid = 1 };
                        break;
                    }
                    DxSort cs = lv.sort;
                    const char *rs = coerce_sym_bv(arena, rv, cs);
                    if (!rs || cs.kind != DX_SORT_BV) { state[in->dst_local].valid = 0; break; }
                    int sgn = cs.is_signed;
                    const char *cop = "=";
                    switch (in->sub_op) {
                    case MIR_CMP_EQ: cop = "="; break;
                    case MIR_CMP_NE: cop = "distinct"; break;
                    case MIR_CMP_LT: cop = sgn ? "bvslt" : "bvult"; break;
                    case MIR_CMP_LE: cop = sgn ? "bvsle" : "bvule"; break;
                    case MIR_CMP_GT: cop = sgn ? "bvsgt" : "bvugt"; break;
                    case MIR_CMP_GE: cop = sgn ? "bvsge" : "bvuge"; break;
                    default: break;
                    }
                    char *t = fmt_arena(arena, "_c%u", sym_seq++);
                    fprintf(df, "(define-fun %s () Bool (%s %s %s))\n", t, cop, lv.sym, rs);
                    state[in->dst_local] = (SymVal){ .sym = t, .sort = (DxSort){ .kind = DX_SORT_BOOL }, .valid = 1 };
                }
                break;

            case MIR_OP_UNOP:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (contract_val_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_FLOAT) {
                        char *t = fmt_arena(arena, "_fu%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", t);
                        dx_emit_sort(df, ds);
                        fputs(")\n", df);
                        state[in->dst_local] = (SymVal){ .sym = t, .sort = ds, .valid = 1 };
                    } else if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc && state[in->src_path.root_local].valid &&
                        bv_int_sort(fn->locals[in->dst_local].type, &ds)) {
                        const char *sv = coerce_sym_bv(arena, state[in->src_path.root_local], ds);
                        if (sv && ds.kind == DX_SORT_BOOL && in->sub_op == MIR_UN_NOT) {
                            char *t = fmt_arena(arena, "_u%u", sym_seq++);
                            fprintf(df, "(define-fun %s () Bool (not %s))\n", t, sv);
                            state[in->dst_local] = (SymVal){ .sym = t, .sort = ds, .valid = 1 };
                        } else if (sv && ds.kind == DX_SORT_BV &&
                                   (in->sub_op == MIR_UN_BNOT || in->sub_op == MIR_UN_NEG)) {
                            char *t = fmt_arena(arena, "_u%u", sym_seq++);
                            fprintf(df, "(define-fun %s () (_ BitVec %u) (%s %s))\n",
                                    t, ds.width, in->sub_op == MIR_UN_BNOT ? "bvnot" : "bvneg", sv);
                            state[in->dst_local] = (SymVal){ .sym = t, .sort = ds, .valid = 1 };
                        } else {
                            state[in->dst_local].valid = 0;
                        }
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                }
                break;

            case MIR_OP_CAST:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    const char *fits = NULL;
                    if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc &&
                        contract_val_sort(fn->locals[in->dst_local].type, &ds)) {
                        SymVal source = state[in->src_path.root_local];
                        if (ds.kind == DX_SORT_FLOAT || source.sort.kind == DX_SORT_FLOAT) {
                            /* Float<->Int/Float: MIR_CAST_CHECKED stays fits=NULL (fails closed under @no_abort);
                             * MIR_CAST_LOSSY (fptosi.sat/fptoui.sat) and MIR_CAST_PLAIN (int->float/float->float) never trap. */
                            char *fc = fmt_arena(arena, "_fcst%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", fc);
                            dx_emit_sort(df, ds);
                            fputs(")\n", df);
                            state[in->dst_local] = (SymVal){ .sym = fc, .sort = ds, .valid = 1 };
                        } else {
                            const char *c = coerce_sym_bv(arena, source, ds);
                            SymVal converted = { .sym = c, .sort = ds, .valid = c != NULL };
                            if (in->int_imm == MIR_CAST_CHECKED && check_no_abort && c &&
                                source.sort.kind == DX_SORT_BV && ds.kind == DX_SORT_BV) {
                                uint32_t width = source.sort.width > ds.width ? source.sort.width : ds.width;
                                DxSort wide = { .kind = DX_SORT_BV, .width = width + 1, .is_signed = 1 };
                                const char *lhs = coerce_sym_bv(arena, source, wide);
                                const char *rhs = coerce_sym_bv(arena, converted, wide);
                                if (lhs && rhs) fits = fmt_arena(arena, "(= %s %s)", lhs, rhs);
                            }
                            state[in->dst_local] = converted;
                        }
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                    if (in->int_imm == MIR_CAST_CHECKED && check_no_abort) {
                        PUSH_OB_EX(pc_sym, fits ? fits : "false", in->line, in->col,
                                   "overflow", "numeric conversion is in range",
                                   "checked numeric conversion may fail under @no_abort",
                                   "guard the conversion or require that its operand fits the destination");
                    }
                }
                break;

            case MIR_OP_FINISH_STRUCT:
                if (in->has_src_path && in->src_path.root_local < lc) {
                    emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                   in->src_path.root_local,
                                   fn->locals[in->src_path.root_local].type,
                                   0, 0, tfields, tf_count, fstate, 0,
                                   in->line, in->col, "construction");
                }
                break;

            case MIR_OP_GLOBAL_STORE:
                if (in->has_dst_path && in->dst_path.root_local < lc) {
                    uint32_t gl = in->dst_path.root_local;
                    if (in->dst_path.proj_count == 0 && in->has_src_path &&
                        in->src_path.proj_count == 0 && in->src_path.root_local < lc) {
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != gl) continue;
                            int si = find_tracked_field_elem(tfields, tf_count,
                                                             in->src_path.root_local,
                                                             tfields[fi].field_idx,
                                                             tfields[fi].has_elem_idx,
                                                             tfields[fi].elem_idx);
                            if (si >= 0) fstate[fi] = fstate[si];
                            else fstate[fi].valid = 0;
                        }
                    } else if (in->dst_path.proj_count == 1 &&
                               in->dst_path.projs[0].kind == MIR_PROJ_FIELD) {
                        int tfi = find_tracked_field(tfields, tf_count, gl,
                                                     in->dst_path.projs[0].field_index);
                        if (tfi >= 0) {
                            if (in->has_src_path && in->src_path.proj_count == 0 &&
                                in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                                const char *c = coerce_sym_bv(arena, state[in->src_path.root_local],
                                                              tfields[tfi].sort);
                                fstate[tfi] = c ? (SymVal){ .sym = c, .sort = tfields[tfi].sort, .valid = 1 }
                                                : (SymVal){ .valid = 0 };
                            } else {
                                fstate[tfi].valid = 0;
                            }
                        }
                    } else if (in->dst_path.proj_count == 2 &&
                               in->dst_path.projs[0].kind == MIR_PROJ_INDEX &&
                               in->dst_path.projs[1].kind == MIR_PROJ_FIELD) {
                        if (in->dst_path.projs[0].index_expr.kind == MIR_SYM_CONST &&
                            in->dst_path.projs[0].index_expr.value >= 0) {
                            uint64_t ei = (uint64_t)in->dst_path.projs[0].index_expr.value;
                            int tfi = find_tracked_field_elem(tfields, tf_count, gl,
                                                              in->dst_path.projs[1].field_index, 1, ei);
                            if (tfi >= 0) {
                                if (in->has_src_path && in->src_path.proj_count == 0 &&
                                    in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                                    const char *c = coerce_sym_bv(arena, state[in->src_path.root_local],
                                                                  tfields[tfi].sort);
                                    fstate[tfi] = c ? (SymVal){ .sym = c, .sort = tfields[tfi].sort, .valid = 1 }
                                                    : (SymVal){ .valid = 0 };
                                } else {
                                    fstate[tfi].valid = 0;
                                }
                            }
                        } else {
                            for (uint32_t fi = 0; fi < tf_count; ++fi)
                                if (tfields[fi].local_id == gl && tfields[fi].has_elem_idx &&
                                    tfields[fi].field_idx == in->dst_path.projs[1].field_index)
                                    fstate[fi].valid = 0;
                        }
                    } else if (in->dst_path.proj_count == 1 &&
                               in->dst_path.projs[0].kind == MIR_PROJ_INDEX) {
                        int dsa = find_scalar_arr(sarrs, sa_count, gl);
                        if (dsa >= 0) {
                            const ScalarArr *sa = &sarrs[dsa];
                            const MirSymExpr *ix = &in->dst_path.projs[0].index_expr;
                            const char *vsym = (in->has_src_path && in->src_path.proj_count == 0 &&
                                                in->src_path.root_local < lc && state[in->src_path.root_local].valid)
                                                   ? coerce_sym_bv(arena, state[in->src_path.root_local], sa->elem_sort)
                                                   : NULL;
                            if (ix->kind == MIR_SYM_CONST && ix->value >= 0 && (uint64_t)ix->value < sa->len) {
                                astate[sa->elem_off + (uint64_t)ix->value] =
                                    vsym ? (SymVal){ .sym = vsym, .sort = sa->elem_sort, .valid = 1 }
                                         : (SymVal){ .valid = 0 };
                            } else {
                                const char *isym = vsym ? resolve_sym_idx64(arena, lc, state, ix) : NULL;
                                for (uint64_t k = 0; k < sa->len; ++k) {
                                    SymVal prev = astate[sa->elem_off + k];
                                    if (isym && prev.valid) {
                                        char *aw = fmt_arena(arena, "_gaw%u", sym_seq++);
                                        fprintf(df, "(define-fun %s () ", aw);
                                        dx_emit_sort(df, sa->elem_sort);
                                        fprintf(df, " (ite (= %s (_ bv%llu 64)) %s %s))\n",
                                                isym, (unsigned long long)k, vsym, prev.sym);
                                        astate[sa->elem_off + k] = (SymVal){ .sym = aw, .sort = sa->elem_sort, .valid = 1 };
                                    } else {
                                        astate[sa->elem_off + k].valid = 0;
                                    }
                                }
                            }
                        } else if (in->dst_path.projs[0].index_expr.kind == MIR_SYM_CONST &&
                            in->dst_path.projs[0].index_expr.value >= 0 &&
                            in->has_src_path && in->src_path.proj_count == 0 &&
                            in->src_path.root_local < lc) {
                            uint64_t ei = (uint64_t)in->dst_path.projs[0].index_expr.value;
                            for (uint32_t fi = 0; fi < tf_count; ++fi) {
                                if (tfields[fi].local_id != gl ||
                                    !tfields[fi].has_elem_idx || tfields[fi].elem_idx != ei) continue;
                                int si = find_tracked_field(tfields, tf_count,
                                                            in->src_path.root_local,
                                                            tfields[fi].field_idx);
                                if (si >= 0) fstate[fi] = fstate[si];
                                else fstate[fi].valid = 0;
                            }
                        } else {
                            for (uint32_t fi = 0; fi < tf_count; ++fi)
                                if (tfields[fi].local_id == gl) fstate[fi].valid = 0;
                        }
                    } else {
                        for (uint32_t fi = 0; fi < tf_count; ++fi)
                            if (tfields[fi].local_id == gl) fstate[fi].valid = 0;
                    }
                    emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                   gl, fn->locals[gl].type, 0, 0, tfields, tf_count, fstate,
                                   0, in->line, in->col, "global store");
                }
                break;

            case MIR_OP_FUNC_ADDR:
                if (in->callee_name) {
                    const MirFunc *target = mir_find_func(mod, in->callee_name);
                    int t_has_inv_param = 0;
                    if (target) {
                        for (uint32_t pi = 0; pi < target->param_count; ++pi) {
                            if (target->params[pi].mode != MIR_MODE_OUT &&
                                mir_type_has_inv(mod, target->params[pi].type)) {
                                t_has_inv_param = 1;
                                break;
                            }
                        }
                    }
                    if (target && !target->is_extern &&
                        (target->requires_expr || t_has_inv_param) &&
                        !wky_mir_func_requires_is_runtime_evaluable(arena, mod, target)) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "requires", target->name,
                                   fmt_arena(arena, "cannot take function pointer to '%s': precondition/invariant is not runtime-evaluable",
                                             target->name),
                                   "use a runtime-evaluable @requires/@inv or call the function directly");
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    state[in->dst_local].valid = 0;
                break;

            case MIR_OP_CALL_INDIRECT: {
                if (check_no_abort) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "no_abort", "indirect call",
                               "@no_abort function cannot invoke unverified indirect callback/function pointer",
                               "call a statically known @no_abort function directly");
                }
                if (check_total) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "termination", "indirect call",
                               "@total function cannot invoke unverified indirect callback/function pointer",
                               "call a statically known terminating function directly");
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    state[in->dst_local].valid = 0;
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    if ((in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT) &&
                        in->args[ai].path.root_local < lc) {
                        uint32_t rl = in->args[ai].path.root_local;
                        state[rl].valid = 0;
                        for (uint32_t fi = 0; fi < tf_count; ++fi)
                            if (tfields[fi].local_id == rl) fstate[fi].valid = 0;
                    }
                }
                break;
            }

            case MIR_OP_CALL: {
                const MirFunc *callee = in->callee_name ? mir_find_func(mod, in->callee_name) : NULL;
                int callee_idx = (callee && !callee->is_extern) ? cg_find_func(cg, callee->name) : -1;
                int is_rec_edge = cg_is_recursive_edge(cg, fn_idx, callee_idx);

                /* Transitive @no_abort / @total checks on extern, @partial, @abort_on_oom, @draft callees. */
                if (check_no_abort && callee) {
                    if (callee->is_extern && !callee->is_stdc_builtin && !callee->assurance.is_no_abort) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "no_abort", callee->name,
                                   na_chain
                                       ? fmt_arena(arena, "@no_abort function cannot call unverified extern function '%s' (call chain: %s -> %s)",
                                                   callee->name, na_chain, callee->name)
                                       : fmt_arena(arena, "@no_abort function cannot call unverified extern function '%s'",
                                                   callee->name),
                                   "remove the extern call or mark an audited wrapper @no_abort");
                    } else if (!callee->is_extern && (callee->assurance.is_abort_on_oom || callee->assurance.is_draft)) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "no_abort", callee->name,
                                   na_chain
                                       ? fmt_arena(arena, "@no_abort function cannot call @abort_on_oom/@draft function '%s' (call chain: %s -> %s)",
                                                   callee->name, na_chain, callee->name)
                                       : fmt_arena(arena, "@no_abort function cannot call @abort_on_oom/@draft function '%s'",
                                                   callee->name),
                                   "remove @abort_on_oom/@draft from the callee");
                    }
                }
                if (check_total && callee) {
                    if (callee->is_extern && !callee->is_stdc_builtin && !callee->assurance.is_total) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "termination", callee->name,
                                   tot_chain
                                       ? fmt_arena(arena, "@total function cannot call unverified extern function '%s' (call chain: %s -> %s)",
                                                   callee->name, tot_chain, callee->name)
                                       : fmt_arena(arena, "@total function cannot call unverified extern function '%s'",
                                                   callee->name),
                                   "avoid unverified extern calls inside @total boundaries");
                    } else if (!callee->is_extern && callee->assurance.is_boundary && !callee->assurance.is_total) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "termination", callee->name,
                                   tot_chain
                                       ? fmt_arena(arena, "@total function cannot call @partial function '%s' (call chain: %s -> %s)",
                                                   callee->name, tot_chain, callee->name)
                                       : fmt_arena(arena, "@total function cannot call @partial function '%s'",
                                                   callee->name),
                                   "make the callee total or remove @total from the caller");
                    }
                }

                /* Check struct @inv on every non-out argument and every global before the call! */
                int all_arg_inv_ok = 1;
                if (callee) {
                    for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                        int is_out_a = (in->args[ai].mode == MIR_MODE_OUT) ||
                                       (ai < callee->param_count && callee->params[ai].mode == MIR_MODE_OUT);
                        if (is_out_a) continue;
                        uint32_t rl = in->args[ai].path.root_local;
                        if (rl < lc && in->args[ai].path.proj_count == 0 &&
                            mir_type_has_inv(mod, fn->locals[rl].type)) {
                            if (!emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                                rl, fn->locals[rl].type, 0, 0, tfields, tf_count, fstate,
                                                0, in->line, in->col, "call argument"))
                                all_arg_inv_ok = 0;
                        }
                    }
                    for (uint32_t li = 0; li < lc; ++li) {
                        if (fn->locals[li].is_global && mir_type_has_inv(mod, fn->locals[li].type)) {
                            (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                                 li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                                 0, in->line, in->col, "global before call");
                        }
                    }
                }

                SubstVec call_sv = {0};
                DxVarVec c_pvars_v = {0};
                uint32_t c_pc = callee ? callee->param_count : 0;
                int args_ok = (callee != NULL && in->arg_count == callee->param_count);
                if (args_ok) {
                    for (uint32_t ai = 0; ai < c_pc; ++ai) {
                        DxSort as;
                        if (!contract_val_sort(callee->params[ai].type, &as)) {
                            args_ok = 0;
                            break;
                        }
                        dxvarvec_push(&c_pvars_v, (DxVar){
                            .name = callee->params[ai].name,
                            .sort = as,
                            .mir_type = callee->params[ai].type,
                            .is_mut_param = (callee->params[ai].mode == MIR_MODE_MUT || callee->params[ai].mode == MIR_MODE_OUT)
                        });
                        int is_out_p = (callee->params[ai].mode == MIR_MODE_OUT || in->args[ai].mode == MIR_MODE_OUT);
                        const MirPath *ap = &in->args[ai].path;
                        const MirType *pt = callee->params[ai].type;
                        uint64_t pt_alen = 0; DxSort pt_aes = {0};
                        if (contract_scalar_arr_info(pt, &pt_alen, &pt_aes)) {
                            int asa = (ap->proj_count == 0 && ap->root_local < lc)
                                          ? find_scalar_arr(sarrs, sa_count, ap->root_local) : -1;
                            if (asa >= 0 && sarrs[asa].len == pt_alen &&
                                dx_sorts_equal(sarrs[asa].elem_sort, pt_aes) &&
                                contract_arr_all_valid(astate, &sarrs[asa])) {
                                substvec_push_arr(&call_sv, callee->params[ai].name,
                                                  clone_arr_state_syms(arena, astate, &sarrs[asa]),
                                                  pt_alen, pt_aes);
                            } else if (is_out_p) {
                                const char **oels = arena_alloc(arena, sizeof(*oels) * pt_alen);
                                for (uint64_t k = 0; k < pt_alen; ++k) {
                                    char *ou = fmt_arena(arena, "_outae%u", sym_seq++);
                                    fprintf(df, "(declare-const %s ", ou);
                                    dx_emit_sort(df, pt_aes);
                                    fputs(")\n", df);
                                    oels[k] = ou;
                                }
                                substvec_push_arr(&call_sv, callee->params[ai].name, oels, pt_alen, pt_aes);
                            }
                            continue;
                        }
                        if (pt && pt->kind == MIR_TY_STRUCT) {
                            if (ap->proj_count == 0 && ap->root_local < lc) {
                                for (uint32_t fi = 0; fi < tf_count; ++fi) {
                                    if (tfields[fi].local_id != ap->root_local || tfields[fi].has_elem_idx) continue;
                                    const char *fsym = fstate[fi].valid ? fstate[fi].sym : NULL;
                                    if (!fsym && is_out_p) {
                                        char *ou = fmt_arena(arena, "_outpre%u", sym_seq++);
                                        fprintf(df, "(declare-const %s ", ou);
                                        dx_emit_sort(df, tfields[fi].sort);
                                        fputs(")\n", df);
                                        fsym = ou;
                                    }
                                    if (!fsym) continue;
                                    substvec_push(&call_sv,
                                                  fmt_arena(arena, "%s__%s", callee->params[ai].name, tfields[fi].field_name),
                                                  fsym, tfields[fi].sort);
                                }
                            }
                        } else {
                            SymVal av = {0};
                            if (ap->proj_count == 0 && ap->root_local < lc) {
                                av = state[ap->root_local];
                            } else if (ap->proj_count == 1 && ap->projs[0].kind == MIR_PROJ_FIELD) {
                                int tfi = find_tracked_field(tfields, tf_count, ap->root_local,
                                                             ap->projs[0].field_index);
                                if (tfi >= 0) av = fstate[tfi];
                            }
                            const char *cs = av.valid ? coerce_sym_bv(arena, av, as) : NULL;
                            if (!cs && is_out_p) {
                                char *ou = fmt_arena(arena, "_outpre%u", sym_seq++);
                                fprintf(df, "(declare-const %s ", ou);
                                dx_emit_sort(df, as);
                                fputs(")\n", df);
                                cs = ou;
                            }
                            if (cs) substvec_push(&call_sv, callee->params[ai].name, cs, as);
                            if (callee->params[ai].refinement_name && callee->params[ai].mode != MIR_MODE_OUT) {
                                emit_refinement_cond(arena, mod, callee->params[ai].refinement_name, av,
                                                     df, &obs, &ob_cnt, &ob_cap, pc_sym, 0,
                                                     in->line, in->col, "call argument", err_buf, err_cap);
                            }
                        }
                    }
                }
                uint32_t pre_sub_cnt = call_sv.count;

                /* 1. Check callee @requires(...) on pre-call state (fail closed if any referenced arg unmodeled). */
                int req_discharged_here = 1;
                if (callee && callee->requires_expr) {
                    req_discharged_here = 0;
                    if (!args_ok) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "requires", callee->requires_expr,
                                   fmt_arena(arena, "cannot verify callee '%s' @requires(%s) on unmodeled call arguments (fail-closed)",
                                             callee->name, callee->requires_expr),
                                   "ensure arguments passed to the callee are tracked scalars satisfying its @requires");
                    } else {
                        DxNode *creq = NULL;
                        int esc = 0;
                        if (dx_parse_and_check(arena, mod, callee->requires_expr, c_pvars_v.items, c_pvars_v.count,
                                               0, 0, 1, &creq, NULL, &esc, err_buf, err_cap) &&
                            dx_refs_all_bound(creq, call_sv.subs, pre_sub_cnt)) {
                            char *req_s = dx_to_smt_str(arena, creq, call_sv.subs, pre_sub_cnt);
                            PUSH_OB_EX(pc_sym, req_s, in->line, in->col, "requires", callee->requires_expr,
                                       fmt_arena(arena, "callee '%s' @requires(%s) may be violated",
                                                 callee->name, callee->requires_expr),
                                       "establish the callee's @requires condition before the call");
                            req_discharged_here = 1;
                        } else {
                            PUSH_OB_EX(pc_sym, "false", in->line, in->col, "requires", callee->requires_expr,
                                       fmt_arena(arena, "callee '%s' @requires(%s) could not be checked on unmodeled/complex arguments (fail-closed)",
                                                 callee->name, callee->requires_expr),
                                       "pass tracked scalar/struct arguments satisfying the callee's @requires");
                        }
                    }
                }
                if (cand_proved_req && callee && !callee->is_extern && req_discharged_here && all_arg_inv_ok) {
                    cand_proved_req[flat_i] = 1;
                }

                /* 2. Check well-founded termination on direct & mutual recursion SCCs (supports lexicographic tuples)! */
                int recursion_ok = 1;
                if (is_rec_edge &&
                    (check_total || check_no_abort || fn->ensures_expr ||
                     fn->decreases_expr || (callee && callee->decreases_expr))) {
                    if (!fn->decreases_expr || fn_dec_tuple.count == 0 ||
                        !callee || !callee->decreases_expr) {
                        recursion_ok = 0;
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "termination", "decreases",
                                   fmt_arena(arena,
                                             "recursive call to '%s' requires @decreases(...) termination measure on all functions in the recursion cycle (fail-closed)",
                                             callee ? callee->name : "?"),
                                   "add `@decreases(...)` with a non-negative integer measure (or tuple) that strictly decreases on every recursive call");
                    } else if (!args_ok) {
                        recursion_ok = 0;
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "termination", callee->decreases_expr,
                                   fmt_arena(arena, "cannot verify recursive call to '%s' @decreases(%s) on unmodeled arguments (fail-closed)",
                                             callee->name, callee->decreases_expr),
                                   "pass modeled integer arguments to recursive calls");
                    } else {
                        DecTuple cdec = {0};
                        if (!parse_decreases_tuple(arena, mod, callee->decreases_expr,
                                                   c_pvars_v.items, c_pvars_v.count, &cdec, err_buf, err_cap) ||
                            cdec.count != fn_dec_tuple.count) {
                            recursion_ok = 0;
                            PUSH_OB_EX(pc_sym, "false", in->line, in->col, "termination", callee->decreases_expr,
                                       fmt_arena(arena, "recursive call to '%s' @decreases(%s) could not be matched against caller tuple (fail-closed)",
                                                 callee->name, callee->decreases_expr),
                                       "ensure all functions in the recursion cycle share the same @decreases(...) tuple arity");
                        } else {
                            int all_bound = 1;
                            const char **next_smts = arena_alloc(arena, sizeof(const char *) * cdec.count);
                            for (uint32_t di = 0; di < cdec.count; ++di) {
                                if (!dx_refs_all_bound(cdec.nodes[di], call_sv.subs, pre_sub_cnt)) {
                                    all_bound = 0; break;
                                }
                                next_smts[di] = dx_to_smt_measure66_str(arena, cdec.nodes[di], call_sv.subs, pre_sub_cnt);
                            }
                            if (!all_bound) {
                                recursion_ok = 0;
                                PUSH_OB_EX(pc_sym, "false", in->line, in->col, "termination", callee->decreases_expr,
                                           fmt_arena(arena, "recursive call to '%s' @decreases(%s) references unmodeled arguments (fail-closed)",
                                                     callee->name, callee->decreases_expr),
                                           "pass modeled integer arguments to recursive calls");
                            } else {
                                for (uint32_t di = 0; di < cdec.count; ++di) {
                                    PUSH_OB_EX(pc_sym, fmt_arena(arena, "(bvsge %s (_ bv0 66))", fn_dec_smts[di]),
                                               in->line, in->col, "termination", fn->decreases_expr,
                                               fmt_arena(arena, "termination measure @decreases(%s) may be negative",
                                                         fn->decreases_expr),
                                               "ensure every @decreases(...) component is always >= 0");
                                    PUSH_OB_EX(pc_sym, fmt_arena(arena, "(bvsge %s (_ bv0 66))", next_smts[di]),
                                               in->line, in->col, "termination", callee->decreases_expr,
                                               fmt_arena(arena, "recursive call to '%s' @decreases(%s) may be negative",
                                                         callee->name, callee->decreases_expr),
                                               "ensure every @decreases(...) component is always >= 0");
                                }
                                const char *lex_lt = build_lex_lt_smt(arena, next_smts, fn_dec_smts, cdec.count);
                                PUSH_OB_EX(pc_sym, lex_lt, in->line, in->col, "termination", callee->decreases_expr,
                                           fmt_arena(arena, "recursive call to '%s' does not strictly decrease @decreases(%s)",
                                                     callee->name, callee->decreases_expr),
                                           "ensure recursive calls strictly reduce the @decreases(...) measure lexicographically");
                            }
                        }
                    }
                }

                /* 3. Bind return value symbol (if non-void). */
                const char *rsym = NULL;
                DxSort ret_ds = { .kind = DX_SORT_UNKNOWN };
                int has_ret_sym = 0;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (contract_val_sort(fn->locals[in->dst_local].type, &ds) &&
                        (ds.kind == DX_SORT_BV || ds.kind == DX_SORT_BOOL || ds.kind == DX_SORT_FLOAT)) {
                        if (args_ok && !is_rec_edge && callee && callee->assurance.is_pure &&
                            callee->assurance.is_deterministic &&
                            callee->assurance.fuel == 0 && !callee->ensures_expr &&
                            c_pc > 0 && pre_sub_cnt >= c_pc) {
                            int all_param_bound = 1;
                            const char **uf_args = arena_alloc(arena, sizeof(const char *) * c_pc);
                            for (uint32_t ai = 0; ai < c_pc; ++ai) {
                                uf_args[ai] = NULL;
                                for (uint32_t si = 0; si < pre_sub_cnt; ++si) {
                                    if (!strcmp(call_sv.subs[si].name, callee->params[ai].name)) {
                                        uf_args[ai] = call_sv.subs[si].expr->name;
                                        break;
                                    }
                                }
                                if (!uf_args[ai]) { all_param_bound = 0; break; }
                            }
                            if (all_param_bound) {
                                if (!strvec_contains(&uf_names, callee->name)) {
                                    strvec_push_unique(&uf_names, callee->name);
                                    fprintf(df, "(declare-fun uf_%s (", callee->name);
                                    for (uint32_t ai = 0; ai < c_pc; ++ai) {
                                        if (ai) fputc(' ', df);
                                        dx_emit_sort(df, c_pvars_v.items[ai].sort);
                                    }
                                    fputs(") ", df);
                                    dx_emit_sort(df, ds);
                                    fputs(")\n", df);
                                }
                                char *buf = NULL; size_t bsz = 0;
                                FILE *bf = open_memstream(&buf, &bsz);
                                if (bf) {
                                    fprintf(bf, "(uf_%s", callee->name);
                                    for (uint32_t ai = 0; ai < c_pc; ++ai)
                                        fprintf(bf, " %s", uf_args[ai]);
                                    fputc(')', bf);
                                    fclose(bf);
                                    rsym = arena_strdup(arena, buf);
                                    free(buf);
                                }
                            }
                        }
                        if (!rsym) {
                            char *rn = fmt_arena(arena, "_r%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", rn);
                            dx_emit_sort(df, ds);
                            fputs(")\n", df);
                            rsym = rn;
                        }
                        state[in->dst_local] = (SymVal){ .sym = rsym, .sort = ds, .valid = 1 };
                        ret_ds = ds;
                        has_ret_sym = 1;
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                    /* Havoc returned struct fields and assume callee's return @inv! */
                    for (uint32_t fi = 0; fi < tf_count; ++fi) {
                        if (tfields[fi].local_id != in->dst_local) continue;
                        char *fhv = fmt_arena(arena, "_rfh%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", fhv);
                        dx_emit_sort(df, tfields[fi].sort);
                        fputs(")\n", df);
                        fstate[fi] = (SymVal){ .sym = fhv, .sort = tfields[fi].sort, .valid = 1 };
                    }
                    int rdsa = find_scalar_arr(sarrs, sa_count, in->dst_local);
                    if (rdsa >= 0) {
                        for (uint64_t k = 0; k < sarrs[rdsa].len; ++k) {
                            char *ahv = fmt_arena(arena, "_rah%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", ahv);
                            dx_emit_sort(df, sarrs[rdsa].elem_sort);
                            fputs(")\n", df);
                            astate[sarrs[rdsa].elem_off + k] = (SymVal){ .sym = ahv, .sort = sarrs[rdsa].elem_sort, .valid = 1 };
                        }
                    }
                    if (mir_type_has_inv(mod, fn->locals[in->dst_local].type)) {
                        emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                       in->dst_local, fn->locals[in->dst_local].type, 0, 0,
                                       tfields, tf_count, fstate, 1, in->line, in->col, "call return");
                    }
                    if (args_ok && recursion_ok && callee && !callee->is_extern &&
                        !callee->assurance.is_draft && callee->ret_refinement && has_ret_sym &&
                        (mod->verify_all || callee->assurance.is_no_abort ||
                         callee->assurance.is_boundary || callee->assurance.is_spec_fn ||
                         callee->assurance.is_proof_fn || callee->assurance.is_strong_fault_rollback ||
                         callee->requires_expr || callee->ensures_expr ||
                         callee->ensures_ok_expr || callee->ensures_err_expr || eff_no_abort)) {
                        emit_refinement_cond(arena, mod, callee->ret_refinement, state[in->dst_local],
                                             df, &obs, &ob_cnt, &ob_cap, pc_sym, 1,
                                             in->line, in->col, "call return", err_buf, err_cap);
                    }
                }

                /* 4. Havoc all `mut`/`out` arguments into fresh post-call symbols, bind `post_<param>`, and assume @inv! */
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    int is_mut_arg = (in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT) ||
                                     (callee && ai < callee->param_count &&
                                      (callee->params[ai].mode == MIR_MODE_MUT || callee->params[ai].mode == MIR_MODE_OUT));
                    if (!is_mut_arg || in->args[ai].path.root_local >= lc) continue;
                    const MirPath *ap = &in->args[ai].path;
                    uint32_t rl = ap->root_local;
                    const char *pname = (callee && ai < callee->param_count) ? callee->params[ai].name : NULL;
                    if (ap->proj_count == 1 && ap->projs[0].kind == MIR_PROJ_FIELD) {
                        int tfi = find_tracked_field(tfields, tf_count, rl, ap->projs[0].field_index);
                        if (tfi >= 0) {
                            char *fhv = fmt_arena(arena, "_fhv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", fhv);
                            dx_emit_sort(df, tfields[tfi].sort);
                            fputs(")\n", df);
                            fstate[tfi] = (SymVal){ .sym = fhv, .sort = tfields[tfi].sort, .valid = 1 };
                            if (pname)
                                substvec_push(&call_sv, fmt_arena(arena, "post_%s", pname), fhv, tfields[tfi].sort);
                        }
                    } else if (ap->proj_count == 0) {
                        DxSort ms;
                        if (contract_val_sort(fn->locals[rl].type, &ms) &&
                            (ms.kind == DX_SORT_BV || ms.kind == DX_SORT_BOOL || ms.kind == DX_SORT_FLOAT)) {
                            char *hv = fmt_arena(arena, "_hv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", hv);
                            dx_emit_sort(df, ms);
                            fputs(")\n", df);
                            state[rl] = (SymVal){ .sym = hv, .sort = ms, .valid = 1 };
                            if (pname && (!callee->params[ai].type ||
                                          (callee->params[ai].type->kind != MIR_TY_STRUCT &&
                                           !contract_scalar_arr_info(callee->params[ai].type, NULL, NULL))))
                                substvec_push(&call_sv, fmt_arena(arena, "post_%s", pname), hv, ms);
                        } else {
                            state[rl].valid = 0;
                        }
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != rl) continue;
                            char *fhv = fmt_arena(arena, "_fhv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", fhv);
                            dx_emit_sort(df, tfields[fi].sort);
                            fputs(")\n", df);
                            fstate[fi] = (SymVal){ .sym = fhv, .sort = tfields[fi].sort, .valid = 1 };
                            if (pname && !tfields[fi].has_elem_idx &&
                                callee->params[ai].type && callee->params[ai].type->kind == MIR_TY_STRUCT)
                                substvec_push(&call_sv,
                                              fmt_arena(arena, "post_%s__%s", pname, tfields[fi].field_name),
                                              fhv, tfields[fi].sort);
                        }
                        int asa = find_scalar_arr(sarrs, sa_count, rl);
                        if (asa >= 0) {
                            const char **pels = arena_alloc(arena, sizeof(*pels) * sarrs[asa].len);
                            for (uint64_t k = 0; k < sarrs[asa].len; ++k) {
                                char *ahv = fmt_arena(arena, "_ahv%u", sym_seq++);
                                fprintf(df, "(declare-const %s ", ahv);
                                dx_emit_sort(df, sarrs[asa].elem_sort);
                                fputs(")\n", df);
                                astate[sarrs[asa].elem_off + k] = (SymVal){ .sym = ahv, .sort = sarrs[asa].elem_sort, .valid = 1 };
                                pels[k] = ahv;
                            }
                            if (pname)
                                substvec_push_arr(&call_sv, fmt_arena(arena, "post_%s", pname),
                                                  pels, sarrs[asa].len, sarrs[asa].elem_sort);
                        }
                        if (mir_type_has_inv(mod, fn->locals[rl].type)) {
                            emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                           rl, fn->locals[rl].type, 0, 0, tfields, tf_count, fstate,
                                           1, in->line, in->col, "post-call mut/out");
                        }
                        if (args_ok && recursion_ok && callee && !callee->is_extern &&
                            !callee->assurance.is_draft && ai < callee->param_count &&
                            callee->params[ai].refinement_name && state[rl].valid &&
                            (mod->verify_all || callee->assurance.is_no_abort ||
                             callee->assurance.is_boundary || callee->assurance.is_spec_fn ||
                             callee->assurance.is_proof_fn || callee->assurance.is_strong_fault_rollback ||
                             callee->requires_expr || callee->ensures_expr ||
                             callee->ensures_ok_expr || callee->ensures_err_expr || eff_no_abort)) {
                            emit_refinement_cond(arena, mod, callee->params[ai].refinement_name, state[rl],
                                                 df, &obs, &ob_cnt, &ob_cap, pc_sym, 1,
                                                 in->line, in->col, "post-call mut/out", err_buf, err_cap);
                        }
                    } else {
                        state[rl].valid = 0;
                    }
                }

                /* 4b. Conservatively havoc ALL global locals & tracked global fields across calls
                 *     (unless callee is pure), then re-assume their @inv. */
                if (!callee || !callee->assurance.is_pure) {
                    for (uint32_t li = 0; li < lc; ++li) {
                        if (!fn->locals[li].is_global) continue;
                        DxSort gs;
                        if (contract_val_sort(fn->locals[li].type, &gs) &&
                            (gs.kind == DX_SORT_BV || gs.kind == DX_SORT_BOOL || gs.kind == DX_SORT_FLOAT)) {
                            char *ghv = fmt_arena(arena, "_ghv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", ghv);
                            dx_emit_sort(df, gs);
                            fputs(")\n", df);
                            state[li] = (SymVal){ .sym = ghv, .sort = gs, .valid = 1 };
                        } else {
                            state[li].valid = 0;
                        }
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != li) continue;
                            char *gfhv = fmt_arena(arena, "_gfhv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", gfhv);
                            dx_emit_sort(df, tfields[fi].sort);
                            fputs(")\n", df);
                            fstate[fi] = (SymVal){ .sym = gfhv, .sort = tfields[fi].sort, .valid = 1 };
                        }
                        int gsa = find_scalar_arr(sarrs, sa_count, li);
                        if (gsa >= 0) {
                            for (uint64_t k = 0; k < sarrs[gsa].len; ++k) {
                                char *gahv = fmt_arena(arena, "_gahv%u", sym_seq++);
                                fprintf(df, "(declare-const %s ", gahv);
                                dx_emit_sort(df, sarrs[gsa].elem_sort);
                                fputs(")\n", df);
                                astate[sarrs[gsa].elem_off + k] = (SymVal){ .sym = gahv, .sort = sarrs[gsa].elem_sort, .valid = 1 };
                            }
                        }
                        if (mir_type_has_inv(mod, fn->locals[li].type)) {
                            (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                                 li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                                 1, in->line, in->col, "post-call global");
                        }
                    }
                }

                /* 5. Assume callee @ensures(...) for BOTH void and non-void callees (including post(...)!).
                 *    NEVER assume @ensures if recursion check failed (prevents circular proof cheating!). */
                if (args_ok && recursion_ok && callee && callee->ensures_expr) {
                    DxVarVec cqv = {0};
                    for (uint32_t i = 0; i < c_pvars_v.count; ++i) dxvarvec_push(&cqv, c_pvars_v.items[i]);
                    if (has_ret_sym && callee->ret_type && callee->ret_type->kind != MIR_TY_VOID) {
                        dxvarvec_push(&cqv, (DxVar){ .name = "ret", .sort = ret_ds, .mir_type = callee->ret_type });
                        substvec_push(&call_sv, "ret", rsym, ret_ds);
                    }
                    DxNode *cens = NULL;
                    int esc = 0;
                    if (dx_parse_and_check_v2(arena, mod, callee->ensures_expr, cqv.items, cqv.count,
                                              0, 0, 1, callee->assurance.is_contract_v2,
                                              &cens, NULL, &esc, err_buf, err_cap) &&
                        dx_refs_all_bound(cens, call_sv.subs, call_sv.count)) {
                        char *ens_s = dx_to_smt_str(arena, cens, call_sv.subs, call_sv.count);
                        fprintf(df, "(assert (=> %s %s))\n", pc_sym, ens_s);
                    }
                    free(cqv.items);
                }
                /* 5b. Outcome-specific @ensures_ok at call sites: assume ONLY when callee cannot fault. */
                if (args_ok && recursion_ok && callee && callee->ensures_ok_expr && !mir_func_may_fault(callee)) {
                    DxVarVec cqv = {0};
                    for (uint32_t i = 0; i < c_pvars_v.count; ++i) dxvarvec_push(&cqv, c_pvars_v.items[i]);
                    if (has_ret_sym && callee->ret_type && callee->ret_type->kind != MIR_TY_VOID) {
                        dxvarvec_push(&cqv, (DxVar){ .name = "ret", .sort = ret_ds, .mir_type = callee->ret_type });
                        if (!callee->ensures_expr) substvec_push(&call_sv, "ret", rsym, ret_ds);
                    }
                    DxNode *cok = NULL;
                    int esc = 0;
                    if (dx_parse_and_check_v2(arena, mod, callee->ensures_ok_expr, cqv.items, cqv.count,
                                              0, 0, 1, callee->assurance.is_contract_v2,
                                              &cok, NULL, &esc, err_buf, err_cap) &&
                        dx_refs_all_bound(cok, call_sv.subs, call_sv.count)) {
                        char *ok_s = dx_to_smt_str(arena, cok, call_sv.subs, call_sv.count);
                        fprintf(df, "(assert (=> %s %s))\n", pc_sym, ok_s);
                    }
                    free(cqv.items);
                }
                free(c_pvars_v.items);
                substvec_free(&call_sv);
                break;
            }

            case MIR_OP_VEC_POP:
                if (check_no_abort) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "bounds", "vec_pop non-empty",
                               "vec_pop may trap on empty Vec under @no_abort (non-empty proof not yet modeled)",
                               "use std_vec_pop returning option<T> or verify outside @no_abort");
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    state[in->dst_local].valid = 0;
                break;

            case MIR_OP_SLICE_SUB:
                if (check_no_abort) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "bounds", "slice range in bounds",
                               "subslice operation may trap out of bounds under @no_abort (slice range proof not yet modeled)",
                               "avoid unchecked subslicing inside @no_abort until Phase 2 slice range proofs land");
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    state[in->dst_local].valid = 0;
                break;

            case MIR_OP_VEC_PUSH:
                if (check_no_abort && !fn->assurance.is_abort_on_oom) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "allocation", "vec_push",
                               "trapping `vec_push` may abort on capacity overflow or OOM under @no_abort/--verify-all",
                               "use fallible `vec_try_reserve` or opt out with @abort_on_oom outside --strict-cert");
                }
                if (in->has_dst_path && in->dst_path.root_local < lc)
                    state[in->dst_path.root_local].valid = 0;
                break;

            case MIR_OP_ALLOC: {
                int is_try = in->callee_name &&
                    (!strcmp(in->callee_name, "try_own") || !strcmp(in->callee_name, "try_heap"));
                const MirType *dmt = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                                         ? fn->locals[in->dst_local].type : NULL;
                int is_rc = dmt && (dmt->kind == MIR_TY_SHARED || dmt->kind == MIR_TY_ATOMIC_SHARED);
                if (check_no_abort && !fn->assurance.is_abort_on_oom && (!is_try || is_rc)) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "allocation",
                               in->callee_name ? in->callee_name : "alloc",
                               "trapping `own(n)` / `heap(n)` / `shared` allocation may abort on OOM under @no_abort/--verify-all",
                               "use `try_own(n)` / `try_heap(n)` returning null on OOM or opt out with @abort_on_oom outside --strict-cert");
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    state[in->dst_local].valid = 0;
                break;
            }

            case MIR_OP_VEC_RESERVE:
                if ((check_no_abort && !fn->assurance.is_abort_on_oom && in->dst_local == MIR_NO_LOCAL) ||
                    fn->assurance.is_strong_fault_rollback) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "allocation", "vec reserve",
                               "cannot verify trapping allocation or rollback of vec capacity",
                               "use `bool ok = vec_try_reserve(v, n);` outside @strong_fault_rollback");
                }
                if (in->dst_local < lc) state[in->dst_local].valid = 0;
                break;

            case MIR_OP_FIELD_MOVE:
                if (in->has_src_path && in->src_path.root_local < lc) {
                    uint32_t rl = in->src_path.root_local;
                    if (fn->locals[rl].is_global || mir_type_has_inv(mod, fn->locals[rl].type)) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "invariant", "field move",
                                   fmt_arena(arena,
                                             "partial field move on %s '%s' is not yet modeled under verified contracts (fail-closed)",
                                             fn->locals[rl].is_global ? "global" : "@inv struct",
                                             fn->locals[rl].name ? fn->locals[rl].name : "?"),
                                   "move or copy the whole value or avoid moving fields out of global/@inv values");
                    }
                    state[rl].valid = 0;
                    for (uint32_t fi = 0; fi < tf_count; ++fi)
                        if (tfields[fi].local_id == rl) fstate[fi].valid = 0;
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    state[in->dst_local].valid = 0;
                    mut_loan[in->dst_local] = 0;
                }
                break;

            case MIR_OP_SUBVIEW: {
                int is_mut_subview = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
                                      fn->locals[in->dst_local].type &&
                                      fn->locals[in->dst_local].type->access == MIR_ORIGIN_MUT);
                if (!is_mut_subview) {
                    if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                        state[in->dst_local].valid = 0;
                        mut_loan[in->dst_local] = 0;
                    }
                    break;
                }
                /* Fall through semantically to mutable loan handling! */
            }
            /* fallthrough */
            case MIR_OP_LOAN_MUT:
                if (!in->has_src_path || in->src_path.root_local >= lc) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "invariant", "with (mut ...) origin",
                               "mutable borrow has missing or unresolved origin (fail-closed)",
                               "borrow a named local directly without unresolved aliasing");
                    for (uint32_t li = 0; li < lc; ++li) state[li].valid = 0;
                    for (uint32_t fi = 0; fi < tf_count; ++fi) fstate[fi].valid = 0;
                } else {
                    uint32_t rl = in->src_path.root_local;
                    if (fn->locals[rl].is_global || mir_type_has_inv(mod, fn->locals[rl].type) || mut_loan[rl]) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "invariant", "with (mut ...) alias",
                                   fmt_arena(arena,
                                             "mutable borrow projection (`with (mut ...)`) on %s '%s' is not yet modeled under verified contracts (fail-closed)",
                                             mut_loan[rl] ? "nested mutable loan" :
                                             fn->locals[rl].is_global ? "global" : "@inv struct",
                                             fn->locals[rl].name ? fn->locals[rl].name : "?"),
                                   "mutate the value directly or via a helper taking `mut` until Phase 2.3 open/closed invariants land");
                    }
                    state[rl].valid = 0;
                    for (uint32_t fi = 0; fi < tf_count; ++fi)
                        if (tfields[fi].local_id == rl) fstate[fi].valid = 0;
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    state[in->dst_local].valid = 0;
                    mut_loan[in->dst_local] = 1;
                    for (uint32_t fi = 0; fi < tf_count; ++fi)
                        if (tfields[fi].local_id == in->dst_local) fstate[fi].valid = 0;
                }
                break;

            case MIR_OP_MUT_PAIR:
                if (!in->has_src_path || in->src_path.root_local >= lc) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "invariant", "arr.pair origin",
                               "arr.pair(i, j) has missing or unresolved origin (fail-closed)",
                               "invoke arr.pair on a concrete local/parameter array");
                    for (uint32_t li = 0; li < lc; ++li) state[li].valid = 0;
                    for (uint32_t fi = 0; fi < tf_count; ++fi) fstate[fi].valid = 0;
                } else {
                    uint32_t rl = in->src_path.root_local;
                    if (fn->locals[rl].is_global || mir_type_has_inv(mod, fn->locals[rl].type) || mut_loan[rl]) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "invariant", "arr.pair alias",
                                   "arr.pair(i, j) on global, @inv array, or nested mutable loan is not yet modeled (fail-closed)",
                                   "use a plain local/parameter array without @inv until Phase 2.3");
                    }
                    state[rl].valid = 0;
                    for (uint32_t fi = 0; fi < tf_count; ++fi)
                        if (tfields[fi].local_id == rl) fstate[fi].valid = 0;
                }
                if (check_no_abort && in->has_src2_path) {
                    MirPath jp = mir_path_local((uint32_t)in->int_imm);
                    SymVal iv = in->src2_path.root_local < lc ? state[in->src2_path.root_local] : (SymVal){0};
                    SymVal jv = jp.root_local < lc ? state[jp.root_local] : (SymVal){0};
                    if (!iv.valid || !jv.valid) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "disjoint_pair", "i != j",
                                   "arr.pair(i, j) indices are unmodeled; cannot prove i != j under @no_abort",
                                   "add `@requires(i != j)` before calling `arr.pair(i, j)`");
                    } else {
                        const char *js = coerce_sym_bv(arena, jv, iv.sort);
                        if (!js) {
                            PUSH_OB_EX(pc_sym, "false", in->line, in->col, "disjoint_pair", "i != j",
                                       "arr.pair(i, j) index sort mismatch under @no_abort",
                                       "use matching integer types for both pair indices");
                        } else {
                            PUSH_OB_EX(pc_sym, fmt_arena(arena, "(distinct %s %s)", iv.sym, js),
                                       in->line, in->col, "disjoint_pair", "i != j",
                                       "arr.pair(i, j) may alias (must prove i != j under @no_abort)",
                                       "add `@requires(i != j)` or guard with `if (i != j)`");
                            if (proj_idx_cnt == 0 || all_idx_proved)
                                cand_proved[flat_i] = 1;
                        }
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    state[in->dst_local].valid = 0;
                    mut_loan[in->dst_local] = 1;
                }
                break;

            default:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (contract_val_sort(fn->locals[in->dst_local].type, &ds) &&
                        (ds.kind == DX_SORT_BV || ds.kind == DX_SORT_BOOL || ds.kind == DX_SORT_FLOAT)) {
                        char *un = fmt_arena(arena, "_u%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", un);
                        dx_emit_sort(df, ds);
                        fputs(")\n", df);
                        state[in->dst_local] = (SymVal){ .sym = un, .sort = ds, .valid = 1 };
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                }
                break;
            }
            /* Refinement type enforcement on every write to a refined local. */
            if (in->op != MIR_OP_NOP && in->op != MIR_OP_END_SCOPE && in->op != MIR_OP_DROP &&
                in->op != MIR_OP_LOAN_READ && in->op != MIR_OP_LOAN_MUT && in->op != MIR_OP_END_LOAN &&
                in->op != MIR_OP_ASSERT) {
                uint32_t rdst = MIR_NO_LOCAL;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) rdst = in->dst_local;
                else if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                         in->has_dst_path && in->dst_path.proj_count == 0 && in->dst_path.root_local < lc)
                    rdst = in->dst_path.root_local;
                if (rdst != MIR_NO_LOCAL && fn->locals[rdst].refinement_name) {
                    emit_refinement_cond(arena, mod, fn->locals[rdst].refinement_name, state[rdst],
                                         df, &obs, &ob_cnt, &ob_cap, pc_sym, 0,
                                         in->line, in->col, "assignment/init", err_buf, err_cap);
                }
            }
        }

        const MirTerm *t = &blk->term;
        /* Canonical counted loop header emits havoced inductive body edge + havoced exit edge! */
        if (hdr_loop_idx >= 0 && loops[hdr_loop_idx].kind == LOOP_CANONICAL) {
            NaturalLoop *lp = &loops[hdr_loop_idx];
            uint32_t iv = lp->iv_local;
            DxSort iv_sort;
            bv_int_sort(fn->locals[iv].type, &iv_sort);
            const char *lo_s = coerce_sym_bv(arena, loop_lo_val, iv_sort);
            const char *hi_s = (lp->hi_local < lc) ? coerce_sym_bv(arena, state[lp->hi_local], iv_sort) : NULL;
            if (!lo_s || !hi_s) {
                fclose(df); free(decls); free(obs);
                format_contract_error(err_buf, err_cap, mod, fn->name, t->line ? t->line : fn->line, t->col,
                                      "loop detected inside contracted function; inductive loop invariant verification is not yet supported (fail-closed)",
                                      NULL,
                                      "ensure loop start and upper bound are modeled integer expressions");
                return WKY_CONTRACT_UNSUPPORTED_LOOP;
            }
            int asc = (lp->step_const > 0);
            const char *le_op = iv_sort.is_signed ? "bvsle" : "bvule";
            const char *cmp_op_s = (lp->cmp_op == MIR_CMP_LT)
                                       ? (iv_sort.is_signed ? "bvslt" : "bvult")
                                   : (lp->cmp_op == MIR_CMP_LE)
                                       ? le_op
                                   : (lp->cmp_op == MIR_CMP_GT)
                                       ? (iv_sort.is_signed ? "bvsgt" : "bvugt")
                                       : (iv_sort.is_signed ? "bvsge" : "bvuge");

            /* 1. Body & Exit states: havoc mod_locals & tracked fields. */
            SymVal *bstate = lc ? arena_alloc(arena, sizeof(*bstate) * lc) : NULL;
            if (lc) memcpy(bstate, state, sizeof(*bstate) * lc);
            SymVal *bfstate = tf_count ? arena_alloc(arena, sizeof(*bfstate) * tf_count) : NULL;
            if (tf_count) memcpy(bfstate, fstate, sizeof(*bfstate) * tf_count);
            SymVal *bastate = sa_elems ? arena_alloc(arena, sizeof(*bastate) * sa_elems) : NULL;
            if (sa_elems) memcpy(bastate, astate, sizeof(*bastate) * sa_elems);
            SymVal *estate = lc ? arena_alloc(arena, sizeof(*estate) * lc) : NULL;
            if (lc) memcpy(estate, state, sizeof(*estate) * lc);
            SymVal *efstate = tf_count ? arena_alloc(arena, sizeof(*efstate) * tf_count) : NULL;
            if (tf_count) memcpy(efstate, fstate, sizeof(*efstate) * tf_count);
            SymVal *eastate = sa_elems ? arena_alloc(arena, sizeof(*eastate) * sa_elems) : NULL;
            if (sa_elems) memcpy(eastate, astate, sizeof(*eastate) * sa_elems);
            for (uint32_t li = 0; li < lc; ++li) {
                if (!lp->mod_locals[li]) continue;
                DxSort ls;
                if (contract_val_sort(fn->locals[li].type, &ls) &&
                    (ls.kind == DX_SORT_BV || ls.kind == DX_SORT_BOOL || ls.kind == DX_SORT_FLOAT)) {
                    char *lv = fmt_arena(arena, "_lv%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", lv);
                    dx_emit_sort(df, ls);
                    fputs(")\n", df);
                    bstate[li] = (SymVal){ .sym = lv, .sort = ls, .valid = 1 };
                    char *lx = fmt_arena(arena, "_lx%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", lx);
                    dx_emit_sort(df, ls);
                    fputs(")\n", df);
                    estate[li] = (SymVal){ .sym = lx, .sort = ls, .valid = 1 };
                } else {
                    bstate[li].valid = 0;
                    estate[li].valid = 0;
                }
            }
            for (uint32_t fi = 0; fi < tf_count; ++fi) {
                if (tfields[fi].local_id < lc && lp->mod_locals[tfields[fi].local_id]) {
                    char *lfv = fmt_arena(arena, "_lfv%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", lfv);
                    dx_emit_sort(df, tfields[fi].sort);
                    fputs(")\n", df);
                    bfstate[fi] = (SymVal){ .sym = lfv, .sort = tfields[fi].sort, .valid = 1 };
                    char *lfx = fmt_arena(arena, "_lfx%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", lfx);
                    dx_emit_sort(df, tfields[fi].sort);
                    fputs(")\n", df);
                    efstate[fi] = (SymVal){ .sym = lfx, .sort = tfields[fi].sort, .valid = 1 };
                }
            }
            for (uint32_t si = 0; si < sa_count; ++si) {
                if (sarrs[si].local_id < lc && lp->mod_locals[sarrs[si].local_id]) {
                    for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                        char *lav = fmt_arena(arena, "_lav%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", lav);
                        dx_emit_sort(df, sarrs[si].elem_sort);
                        fputs(")\n", df);
                        bastate[sarrs[si].elem_off + k] = (SymVal){ .sym = lav, .sort = sarrs[si].elem_sort, .valid = 1 };
                        char *lax = fmt_arena(arena, "_lax%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", lax);
                        dx_emit_sort(df, sarrs[si].elem_sort);
                        fputs(")\n", df);
                        eastate[sarrs[si].elem_off + k] = (SymVal){ .sym = lax, .sort = sarrs[si].elem_sort, .valid = 1 };
                    }
                }
            }
            lp->canon_iv_entry_sym = bstate[iv].sym;

            /* Generalized multi-accumulator inference: arbitrary step/delta, `<`/`<=`/`>`/`>=`,
             * countdown loops, mixed widths, multi-block `if`/`else` & early-exit DAG bounds. */
            InferredCanonAcc inf_accs[16];
            uint32_t inf_acc_cnt = infer_canon_loop_accs(arena, fn, lp, state, inf_accs, 16);
            const char *extra_bcond = NULL, *extra_econd = NULL;
            emit_canon_loop_acc_formulas(arena, fn, lp, lo_s, hi_s, iv_sort,
                                         state, bstate, estate, inf_accs, inf_acc_cnt,
                                         pc_sym, t->line ? t->line : fn->line, t->col,
                                         mod->explain_facts, &obs, &ob_cnt, &ob_cap,
                                         &extra_bcond, &extra_econd);

            const char *iv_bound_b = asc
                ? fmt_arena(arena, "(%s %s %s)", le_op, lo_s, bstate[iv].sym)
                : fmt_arena(arena, "(%s %s %s)", le_op, bstate[iv].sym, lo_s);
            char *bcond = fmt_arena(arena, "_lind%u", sym_seq++);
            if (extra_bcond) {
                fprintf(df, "(define-fun %s () Bool (and %s (and %s (and (%s %s %s) %s))))\n",
                        bcond, pc_sym, iv_bound_b, cmp_op_s, bstate[iv].sym, hi_s, extra_bcond);
            } else {
                fprintf(df, "(define-fun %s () Bool (and %s (and %s (%s %s %s))))\n",
                        bcond, pc_sym, iv_bound_b, cmp_op_s, bstate[iv].sym, hi_s);
            }
            {
                uint32_t dst_b = lp->body_bb;
                if (in_cnt[dst_b] == in_cap[dst_b]) {
                    uint32_t nc = in_cap[dst_b] ? in_cap[dst_b] * 2 : 4;
                    EdgeState *ne = arena_alloc(arena, sizeof(*ne) * nc);
                    if (in_cnt[dst_b]) memcpy(ne, in_edges[dst_b], sizeof(*ne) * in_cnt[dst_b]);
                    in_edges[dst_b] = ne;
                    in_cap[dst_b] = nc;
                }
                unsigned char *mlsnap = lc ? arena_alloc(arena, lc) : NULL;
                if (lc) memcpy(mlsnap, mut_loan, lc);
                in_edges[dst_b][in_cnt[dst_b]++] = (EdgeState){
                    .from_bb = bi, .cond = bcond, .exit_state = bstate, .exit_fields = bfstate,
                    .exit_arrs = bastate, .exit_mut_loan = mlsnap
                };
            }

            char *econd = fmt_arena(arena, "_lexit%u", sym_seq++);
            if (extra_econd) {
                fprintf(df, "(define-fun %s () Bool (and %s (and (not (%s %s %s)) %s)))\n",
                        econd, pc_sym, cmp_op_s, estate[iv].sym, hi_s, extra_econd);
            } else {
                fprintf(df, "(define-fun %s () Bool (and %s (not (%s %s %s))))\n",
                        econd, pc_sym, cmp_op_s, estate[iv].sym, hi_s);
            }
            {
                uint32_t dst_b = lp->exit_bb;
                if (in_cnt[dst_b] == in_cap[dst_b]) {
                    uint32_t nc = in_cap[dst_b] ? in_cap[dst_b] * 2 : 4;
                    EdgeState *ne = arena_alloc(arena, sizeof(*ne) * nc);
                    if (in_cnt[dst_b]) memcpy(ne, in_edges[dst_b], sizeof(*ne) * in_cnt[dst_b]);
                    in_edges[dst_b] = ne;
                    in_cap[dst_b] = nc;
                }
                unsigned char *mlsnap = lc ? arena_alloc(arena, lc) : NULL;
                if (lc) memcpy(mlsnap, mut_loan, lc);
                in_edges[dst_b][in_cnt[dst_b]++] = (EdgeState){
                    .from_bb = bi, .cond = econd, .exit_state = estate, .exit_fields = efstate,
                    .exit_arrs = eastate, .exit_mut_loan = mlsnap
                };
            }
            continue;
        }

        if (t->kind == MIR_TERM_FAULT_RET) {
            /* Check struct @inv on mut/out params and globals on fault exits. */
            for (uint32_t pi = 0; pi < pc; ++pi) {
                if (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) {
                    uint32_t lid = fn->params[pi].local_id;
                    if (lid < lc && mir_type_has_inv(mod, fn->params[pi].type)) {
                        (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                             lid, fn->params[pi].type, 0, 0, tfields, tf_count, fstate,
                                             0, t->line, t->col, "fault return param");
                    }
                }
            }
            for (uint32_t li = 0; li < lc; ++li) {
                if (fn->locals[li].is_global && mir_type_has_inv(mod, fn->locals[li].type)) {
                    (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                         li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                         0, t->line, t->col, "fault return global");
                }
            }
            if (fn->assurance.is_strong_fault_rollback) {
                for (uint32_t pi = 0; pi < pc; ++pi) {
                    if (fn->params[pi].mode != MIR_MODE_MUT) continue;
                    uint32_t lid = fn->params[pi].local_id;
                    if (fn->params[pi].type && fn->params[pi].type->kind == MIR_TY_STRUCT) {
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != lid) continue;
                            const char *cond_s = fstate[fi].valid
                                ? fmt_arena(arena, "(= %s %s)", fstate[fi].sym, tfields[fi].entry_sym)
                                : "false";
                            PUSH_OB_EX(pc_sym, cond_s, t->line, t->col, "rollback",
                                       fmt_arena(arena, "%s.%s == old(%s.%s)",
                                                 tfields[fi].param_name, tfields[fi].field_name,
                                                 tfields[fi].param_name, tfields[fi].field_name),
                                       fmt_arena(arena,
                                                 "@strong_fault_rollback violated: '%s.%s' not restored to entry state on fault exit",
                                                 tfields[fi].param_name, tfields[fi].field_name),
                                       "add an `errdefer` restoring the field before mutating it");
                        }
                    } else if (lid < lc) {
                        const char *esym = fmt_arena(arena, "v_%s", fn->params[pi].name);
                        const char *cond_s = state[lid].valid
                            ? fmt_arena(arena, "(= %s %s)", state[lid].sym, esym)
                            : "false";
                        PUSH_OB_EX(pc_sym, cond_s, t->line, t->col, "rollback",
                                   fmt_arena(arena, "%s == old(%s)", fn->params[pi].name, fn->params[pi].name),
                                   fmt_arena(arena,
                                             "@strong_fault_rollback violated: mut parameter '%s' not restored to entry state on fault exit",
                                             fn->params[pi].name),
                                   "add an `errdefer` restoring the mut parameter on error exits");
                    }
                }
            }
            if (t->has_ret_path) {
                DxSort esort;
                if (t->ret_path.proj_count == 0 && t->ret_path.root_local < lc &&
                    state[t->ret_path.root_local].valid &&
                    bv_int_sort(fn->ret_type, &esort) && esort.kind == DX_SORT_BV) {
                    const char *cs = coerce_sym_bv(arena, state[t->ret_path.root_local], esort);
                    if (cs) {
                        PUSH_OB_EX(pc_sym, fmt_arena(arena, "(distinct %s (_ bv0 %u))", cs, esort.width),
                                   t->line, t->col, "fault_code", "err_code != 0",
                                   "Err(code) error code may be 0 (forging Ok(0) forbidden)",
                                   "return a strictly non-zero error code inside Err(...)");
                    } else {
                        PUSH_OB_EX(pc_sym, "false", t->line, t->col, "fault_code", "err_code != 0",
                                   "Err(code) error code sort unmodeled (must be non-zero)",
                                   "pass a modeled non-zero integer to Err(...)");
                    }
                } else {
                    PUSH_OB_EX(pc_sym, "false", t->line, t->col, "fault_code", "err_code != 0",
                               "Err(code) error code is unmodeled; cannot prove non-zero",
                               "pass a modeled non-zero integer to Err(...)");
                }
            }
            MirTypeKind rk = fn->ret_type ? fn->ret_type->kind : MIR_TY_VOID;
            int is_tagged_err = (rk == MIR_TY_RESULT || rk == MIR_TY_FAULT ||
                                 (fn->unique_mod_expr && strcmp(fn->unique_mod_expr, "OkEq") == 0));
            if (ens_node && !is_tagged_err) {
                PUSH_OB_EX(pc_sym, "false", t->line, t->col, "ensures", fn->ensures_expr,
                           fmt_arena(arena, "`return Err(...)` cannot bypass @ensures(%s) on non-Result/Fault function",
                                     fn->ensures_expr),
                           "annotate with `@unique_mod(OkEq)` or return a normal value satisfying @ensures");
            }
            if (ens_err_node) {
                SubstVec rsv = {0};
                for (uint32_t pi = 0; pi < pc; ++pi) {
                    if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                    uint32_t lid = fn->params[pi].local_id;
                    if (fn->params[pi].type && fn->params[pi].type->kind == MIR_TY_STRUCT) continue;
                    if (contract_scalar_arr_info(fn->params[pi].type, NULL, NULL)) continue;
                    DxSort psort;
                    if (!contract_val_sort(fn->params[pi].type, &psort)) continue;
                    const char *psym = (lid < lc && state[lid].valid) ? coerce_sym_bv(arena, state[lid], psort) : NULL;
                    if (!psym) {
                        char *pu = fmt_arena(arena, "_post_eu%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", pu);
                        dx_emit_sort(df, psort);
                        fputs(")\n", df);
                        psym = pu;
                    }
                    substvec_push(&rsv, fmt_arena(arena, "post_%s", fn->params[pi].name), psym, psort);
                }
                for (uint32_t fi = 0; fi < tf_count; ++fi) {
                    if (!tfields[fi].is_mut_param || tfields[fi].has_elem_idx) continue;
                    const char *fsym = fstate[fi].valid ? fstate[fi].sym : NULL;
                    if (!fsym) {
                        char *pu = fmt_arena(arena, "_post_efu%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", pu);
                        dx_emit_sort(df, tfields[fi].sort);
                        fputs(")\n", df);
                        fsym = pu;
                    }
                    substvec_push(&rsv,
                                  fmt_arena(arena, "post_%s__%s", tfields[fi].param_name, tfields[fi].field_name),
                                  fsym, tfields[fi].sort);
                }
                for (uint32_t si = 0; si < sa_count; ++si) {
                    if (!sarrs[si].is_param || !sarrs[si].name) continue;
                    substvec_push_arr(&rsv, sarrs[si].name,
                                      clone_arr_entry_syms(arena, &sarrs[si]),
                                      sarrs[si].len, sarrs[si].elem_sort);
                    if (!sarrs[si].is_mut_param) continue;
                    const char **pels = arena_alloc(arena, sizeof(*pels) * sarrs[si].len);
                    for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                        SymVal ev = astate[sarrs[si].elem_off + k];
                        if (ev.valid) { pels[k] = ev.sym; continue; }
                        char *pu = fmt_arena(arena, "_post_eae%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", pu);
                        dx_emit_sort(df, sarrs[si].elem_sort);
                        fputs(")\n", df);
                        pels[k] = pu;
                    }
                    substvec_push_arr(&rsv, fmt_arena(arena, "post_%s", sarrs[si].name),
                                      pels, sarrs[si].len, sarrs[si].elem_sort);
                }
                if (!fn->ret_type || fn->ret_type->kind == MIR_TY_VOID) {
                    DxDefinedOb *edefs = NULL; uint32_t edcnt = 0;
                    dx_collect_definedness(arena, ens_err_node, "v_", rsv.subs, rsv.count, "true", &edefs, &edcnt);
                    for (uint32_t di = 0; di < edcnt; ++di) {
                        const char *gpc = (!strcmp(edefs[di].guard_smt, "true"))
                                              ? pc_sym
                                              : fmt_arena(arena, "(and %s %s)", pc_sym, edefs[di].guard_smt);
                        PUSH_OB_EX(gpc, edefs[di].smt_pred, t->line, t->col, edefs[di].kind, fn->ensures_err_expr,
                                   fmt_arena(arena, "%s (@ensures_err(%s))", edefs[di].desc, fn->ensures_err_expr),
                                   "guard division/modulo/shift/index inside @ensures_err(...)");
                    }
                    char *es = dx_to_smt_str(arena, ens_err_node, rsv.subs, rsv.count);
                    PUSH_OB_EX(pc_sym, es, t->line, t->col, "ensures_err", fn->ensures_err_expr,
                               fmt_arena(arena, "error postcondition @ensures_err(%s) may be violated", fn->ensures_err_expr),
                               "fix error rollback/value or adjust @requires(...)");
                } else if (!t->has_ret_path || t->ret_path.proj_count != 0 ||
                           t->ret_path.root_local >= lc || !state[t->ret_path.root_local].valid) {
                    char *ret_u = fmt_arena(arena, "_ret_eu%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", ret_u);
                    dx_emit_sort(df, ret_sort);
                    fputs(")\n", df);
                    substvec_push(&rsv, "ret", ret_u, ret_sort);
                    char *es = dx_to_smt_str(arena, ens_err_node, rsv.subs, rsv.count);
                    PUSH_OB_EX(pc_sym, es, t->line, t->col, "ensures_err", fn->ensures_err_expr,
                               fmt_arena(arena, "error postcondition @ensures_err(%s) violated on unmodeled fault return",
                                         fn->ensures_err_expr),
                               "return a modeled error value satisfying @ensures_err");
                } else {
                    const char *rs = coerce_sym_bv(arena, state[t->ret_path.root_local], ret_sort);
                    if (!rs) {
                        PUSH_OB_EX(pc_sym, "false", t->line, t->col, "ensures_err", fn->ensures_err_expr,
                                   "return type mismatch checking @ensures_err",
                                   "match the Err(...) value type with the function signature");
                    } else {
                        substvec_push(&rsv, "ret", rs, ret_sort);
                        DxDefinedOb *edefs = NULL; uint32_t edcnt = 0;
                        dx_collect_definedness(arena, ens_err_node, "v_", rsv.subs, rsv.count, "true", &edefs, &edcnt);
                        for (uint32_t di = 0; di < edcnt; ++di) {
                            const char *gpc = (!strcmp(edefs[di].guard_smt, "true"))
                                                  ? pc_sym : fmt_arena(arena, "(and %s %s)", pc_sym, edefs[di].guard_smt);
                            PUSH_OB_EX(gpc, edefs[di].smt_pred, t->line, t->col, edefs[di].kind, fn->ensures_err_expr,
                                       fmt_arena(arena, "%s (@ensures_err(%s))", edefs[di].desc, fn->ensures_err_expr),
                                       "guard division/modulo/shift/index inside @ensures_err(...)");
                        }
                        char *es = dx_to_smt_str(arena, ens_err_node, rsv.subs, rsv.count);
                        PUSH_OB_EX(pc_sym, es, t->line, t->col, "ensures_err", fn->ensures_err_expr,
                                   fmt_arena(arena, "error postcondition @ensures_err(%s) may be violated", fn->ensures_err_expr),
                                   "fix error rollback/value or adjust @requires(...)");
                    }
                }
                substvec_free(&rsv);
            }
        } else if (t->kind == MIR_TERM_RET) {
            /* Check refinement type on returned value. */
            if (fn->ret_refinement && t->has_ret_path && t->ret_path.proj_count == 0 &&
                t->ret_path.root_local < lc) {
                emit_refinement_cond(arena, mod, fn->ret_refinement, state[t->ret_path.root_local],
                                     df, &obs, &ob_cnt, &ob_cap, pc_sym, 0,
                                     t->line, t->col, "return value", err_buf, err_cap);
            }
            /* Check struct @inv on return value, mut/out params, and globals on normal exit. */
            if (t->has_ret_path && t->ret_path.proj_count == 0 && t->ret_path.root_local < lc &&
                mir_type_has_inv(mod, fn->ret_type)) {
                (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                     t->ret_path.root_local, fn->ret_type, 0, 0,
                                     tfields, tf_count, fstate, 0, t->line, t->col, "return value");
            }
            for (uint32_t pi = 0; pi < pc; ++pi) {
                if (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) {
                    uint32_t lid = fn->params[pi].local_id;
                    if (lid < lc && mir_type_has_inv(mod, fn->params[pi].type)) {
                        (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                             lid, fn->params[pi].type, 0, 0, tfields, tf_count, fstate,
                                             0, t->line, t->col, "return param");
                    }
                }
            }
            for (uint32_t li = 0; li < lc; ++li) {
                if (fn->locals[li].is_global && mir_type_has_inv(mod, fn->locals[li].type)) {
                    (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                         li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                         0, t->line, t->col, "return global");
                }
            }
            if (ens_node || ens_ok_node) {
                SubstVec rsv = {0};

                for (uint32_t pi = 0; pi < pc; ++pi) {
                    if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                    uint32_t lid = fn->params[pi].local_id;
                    if (fn->params[pi].type && fn->params[pi].type->kind == MIR_TY_STRUCT) continue;
                    if (contract_scalar_arr_info(fn->params[pi].type, NULL, NULL)) continue;
                    DxSort psort;
                    if (!contract_val_sort(fn->params[pi].type, &psort)) continue;
                    const char *psym = NULL;
                    if (lid < lc && state[lid].valid)
                        psym = coerce_sym_bv(arena, state[lid], psort);
                    if (!psym) {
                        char *pu = fmt_arena(arena, "_post_u%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", pu);
                        dx_emit_sort(df, psort);
                        fputs(")\n", df);
                        psym = pu;
                    }
                    substvec_push(&rsv, fmt_arena(arena, "post_%s", fn->params[pi].name), psym, psort);
                }
                for (uint32_t fi = 0; fi < tf_count; ++fi) {
                    if (!tfields[fi].is_mut_param || tfields[fi].has_elem_idx) continue;
                    const char *fsym = fstate[fi].valid ? fstate[fi].sym : NULL;
                    if (!fsym) {
                        char *pu = fmt_arena(arena, "_post_fu%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", pu);
                        dx_emit_sort(df, tfields[fi].sort);
                        fputs(")\n", df);
                        fsym = pu;
                    }
                    substvec_push(&rsv,
                                  fmt_arena(arena, "post_%s__%s", tfields[fi].param_name, tfields[fi].field_name),
                                  fsym, tfields[fi].sort);
                }
                for (uint32_t si = 0; si < sa_count; ++si) {
                    if (!sarrs[si].is_param || !sarrs[si].name) continue;
                    substvec_push_arr(&rsv, sarrs[si].name,
                                      clone_arr_entry_syms(arena, &sarrs[si]),
                                      sarrs[si].len, sarrs[si].elem_sort);
                    if (!sarrs[si].is_mut_param) continue;
                    const char **pels = arena_alloc(arena, sizeof(*pels) * sarrs[si].len);
                    for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                        SymVal ev = astate[sarrs[si].elem_off + k];
                        if (ev.valid) { pels[k] = ev.sym; continue; }
                        char *pu = fmt_arena(arena, "_post_ae%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", pu);
                        dx_emit_sort(df, sarrs[si].elem_sort);
                        fputs(")\n", df);
                        pels[k] = pu;
                    }
                    substvec_push_arr(&rsv, fmt_arena(arena, "post_%s", sarrs[si].name),
                                      pels, sarrs[si].len, sarrs[si].elem_sort);
                }

                const DxNode *p_nodes[2] = { ens_node, ens_ok_node };
                const char *p_exprs[2] = { fn->ensures_expr, fn->ensures_ok_expr };
                const char *p_kinds[2] = { "ensures", "ensures_ok" };
                const char *p_labels[2] = { "@ensures", "@ensures_ok" };
                int ret_bound = 0;
                const char *ret_sym_use = NULL;
                int ret_mismatch = 0;
                if (fn->ret_type && fn->ret_type->kind != MIR_TY_VOID) {
                    if (!t->has_ret_path || t->ret_path.proj_count != 0 ||
                        t->ret_path.root_local >= lc || !state[t->ret_path.root_local].valid) {
                        char *ret_u = fmt_arena(arena, "_ret_u%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", ret_u);
                        dx_emit_sort(df, ret_sort);
                        fputs(")\n", df);
                        ret_sym_use = ret_u;
                        ret_bound = 1;
                    } else {
                        const char *rs = coerce_sym_bv(arena, state[t->ret_path.root_local], ret_sort);
                        if (!rs) ret_mismatch = 1;
                        else { ret_sym_use = rs; ret_bound = 2; }
                    }
                    if (ret_sym_use) substvec_push(&rsv, "ret", ret_sym_use, ret_sort);
                }
                for (int pi_e = 0; pi_e < 2; ++pi_e) {
                    if (!p_nodes[pi_e]) continue;
                    {
                        DxDefinedOb *defs = NULL; uint32_t dcnt = 0;
                        dx_collect_definedness(arena, p_nodes[pi_e], "v_", rsv.subs, rsv.count, "true", &defs, &dcnt);
                        for (uint32_t di = 0; di < dcnt; ++di) {
                            const char *gpc = (!strcmp(defs[di].guard_smt, "true"))
                                                  ? pc_sym
                                                  : fmt_arena(arena, "(and %s %s)", pc_sym, defs[di].guard_smt);
                            PUSH_OB_EX(gpc, defs[di].smt_pred, t->line, t->col, defs[di].kind, p_exprs[pi_e],
                                       fmt_arena(arena, "%s (%s)", defs[di].desc, p_exprs[pi_e]),
                                       "guard division/modulo/shift/index inside the specification expression");
                        }
                    }
                    if (!fn->ret_type || fn->ret_type->kind == MIR_TY_VOID) {
                        char *es = dx_to_smt_str(arena, p_nodes[pi_e], rsv.subs, rsv.count);
                        PUSH_OB_EX(pc_sym, es, t->line, t->col, p_kinds[pi_e], p_exprs[pi_e],
                                   fmt_arena(arena, "postcondition %s(%s) may be violated", p_labels[pi_e], p_exprs[pi_e]),
                                   "fix the function implementation or strengthen @requires(...) to satisfy the postcondition");
                    } else if (ret_mismatch) {
                        PUSH_OB_EX(pc_sym, "false", t->line, t->col, p_kinds[pi_e], p_exprs[pi_e],
                                   fmt_arena(arena, "return type mismatch checking %s", p_labels[pi_e]),
                                   "match the return expression type with the function signature");
                    } else if (ret_bound == 1) {
                        char *es = dx_to_smt_str(arena, p_nodes[pi_e], rsv.subs, rsv.count);
                        PUSH_OB_EX(pc_sym, es, t->line, t->col, p_kinds[pi_e], p_exprs[pi_e],
                                   fmt_arena(arena, "postcondition %s(%s) violated on unmodeled return value",
                                             p_labels[pi_e], p_exprs[pi_e]),
                                   "return a modeled scalar value that satisfies the postcondition");
                    } else {
                        char *es = dx_to_smt_str(arena, p_nodes[pi_e], rsv.subs, rsv.count);
                        PUSH_OB_EX(pc_sym, es, t->line, t->col, p_kinds[pi_e], p_exprs[pi_e],
                                   fmt_arena(arena, "postcondition %s(%s) may be violated", p_labels[pi_e], p_exprs[pi_e]),
                                   "fix the return value or add preconditions in @requires(...)");
                    }
                }
                substvec_free(&rsv);
            }
        } else if (t->kind == MIR_TERM_BR && t->target < nb) {
            int be_li = find_backedge_loop(loops, loop_cnt, bi, t->target);
            if (be_li >= 0) {
                NaturalLoop *blp = &loops[be_li];
                uint32_t bln = t->line ? t->line : fn->line;
                check_loop_backedge(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap,
                                    pc_sym, blp, state, tfields, tf_count, fstate,
                                    sarrs, sa_count, astate,
                                    check_total, bln, t->col, err_buf, err_cap);
            } else {
                uint32_t dst_b = t->target;
                if (in_cnt[dst_b] == in_cap[dst_b]) {
                    uint32_t nc = in_cap[dst_b] ? in_cap[dst_b] * 2 : 4;
                    EdgeState *ne = arena_alloc(arena, sizeof(*ne) * nc);
                    if (in_cnt[dst_b]) memcpy(ne, in_edges[dst_b], sizeof(*ne) * in_cnt[dst_b]);
                    in_edges[dst_b] = ne;
                    in_cap[dst_b] = nc;
                }
                SymVal *snap = lc ? arena_alloc(arena, sizeof(*snap) * lc) : NULL;
                if (lc) memcpy(snap, state, sizeof(*snap) * lc);
                SymVal *fsnap = tf_count ? arena_alloc(arena, sizeof(*fsnap) * tf_count) : NULL;
                if (tf_count) memcpy(fsnap, fstate, sizeof(*fsnap) * tf_count);
                SymVal *asnap = sa_elems ? arena_alloc(arena, sizeof(*asnap) * sa_elems) : NULL;
                if (sa_elems) memcpy(asnap, astate, sizeof(*asnap) * sa_elems);
                unsigned char *mlsnap = lc ? arena_alloc(arena, lc) : NULL;
                if (lc) memcpy(mlsnap, mut_loan, lc);
                in_edges[dst_b][in_cnt[dst_b]++] = (EdgeState){
                    .from_bb = bi, .cond = pc_sym, .exit_state = snap, .exit_fields = fsnap,
                    .exit_arrs = asnap, .exit_mut_loan = mlsnap
                };
            }
        } else if (t->kind == MIR_TERM_COND_BR) {
            const char *cs = (t->cond_local < lc && state[t->cond_local].valid)
                                 ? coerce_sym_bv(arena, state[t->cond_local], (DxSort){ .kind = DX_SORT_BOOL })
                                 : NULL;
            if (!cs) {
                char *uc = fmt_arena(arena, "_uc%u", sym_seq++);
                fprintf(df, "(declare-const %s Bool)\n", uc);
                cs = uc;
            }
            char *tcond = fmt_arena(arena, "_e%u", sym_seq++);
            char *econd = fmt_arena(arena, "_e%u", sym_seq++);
            fprintf(df, "(define-fun %s () Bool (and %s %s))\n", tcond, pc_sym, cs);
            fprintf(df, "(define-fun %s () Bool (and %s (not %s)))\n", econd, pc_sym, cs);
            uint32_t targets[2] = { t->target, t->else_target };
            const char *conds[2] = { tcond, econd };
            for (int k = 0; k < 2; ++k) {
                uint32_t dst_b = targets[k];
                if (dst_b >= nb) continue;
                int be_li = find_backedge_loop(loops, loop_cnt, bi, dst_b);
                if (be_li >= 0) {
                    NaturalLoop *blp = &loops[be_li];
                    uint32_t bln = t->line ? t->line : fn->line;
                    check_loop_backedge(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap,
                                        conds[k], blp, state, tfields, tf_count, fstate,
                                        sarrs, sa_count, astate,
                                        check_total, bln, t->col, err_buf, err_cap);
                    continue;
                }
                if (in_cnt[dst_b] == in_cap[dst_b]) {
                    uint32_t nc = in_cap[dst_b] ? in_cap[dst_b] * 2 : 4;
                    EdgeState *ne = arena_alloc(arena, sizeof(*ne) * nc);
                    if (in_cnt[dst_b]) memcpy(ne, in_edges[dst_b], sizeof(*ne) * in_cnt[dst_b]);
                    in_edges[dst_b] = ne;
                    in_cap[dst_b] = nc;
                }
                SymVal *snap = lc ? arena_alloc(arena, sizeof(*snap) * lc) : NULL;
                if (lc) memcpy(snap, state, sizeof(*snap) * lc);
                SymVal *fsnap = tf_count ? arena_alloc(arena, sizeof(*fsnap) * tf_count) : NULL;
                if (tf_count) memcpy(fsnap, fstate, sizeof(*fsnap) * tf_count);
                SymVal *asnap = sa_elems ? arena_alloc(arena, sizeof(*asnap) * sa_elems) : NULL;
                if (sa_elems) memcpy(asnap, astate, sizeof(*asnap) * sa_elems);
                unsigned char *mlsnap = lc ? arena_alloc(arena, lc) : NULL;
                if (lc) memcpy(mlsnap, mut_loan, lc);
                in_edges[dst_b][in_cnt[dst_b]++] = (EdgeState){
                    .from_bb = bi, .cond = conds[k], .exit_state = snap, .exit_fields = fsnap,
                    .exit_arrs = asnap, .exit_mut_loan = mlsnap
                };
            }
        }
    }
    fclose(df);

    if (cand_depth_proved && fn->assurance.max_depth > 0) {
        int in_rec_cc = (cg && fn_idx >= 0 &&
                         (cg->self_loop[fn_idx] || cg->scc_size[cg->scc_id[fn_idx]] > 1));
        if (in_rec_cc) {
            if (fn->assurance.max_depth < 2u || !fn->decreases_expr || fn_dec_tuple.count != 1) {
                PUSH_OB_EX("true", "false", fn->line, fn->col, "depth",
                           fn->decreases_expr ? fn->decreases_expr : "@max_depth",
                           fmt_arena(arena,
                                     "recursive @max_depth(%llu) on '%s' requires >= 2 frames and a single integer @decreases(...) measure (fail-closed)",
                                     (unsigned long long)fn->assurance.max_depth, fn->name),
                           "provide a single non-negative integer @decreases(...) measure and @max_depth(K >= 2)");
            } else if (!fn_dec_smts || !fn_dec_smts[0]) {
                PUSH_OB_EX("true", "false", fn->line, fn->col, "depth", fn->decreases_expr,
                           fmt_arena(arena,
                                     "recursive @max_depth(%llu) measure '%s' on '%s' references unmodeled entry parameters",
                                     (unsigned long long)fn->assurance.max_depth, fn->decreases_expr, fn->name),
                           "express @decreases(...) over tracked integer parameters");
            } else {
                int scc_ok = 1;
                uint32_t sid = cg->scc_id[fn_idx];
                for (uint32_t u = 0; u < cg->nf; ++u) {
                    if (cg->scc_id[u] != sid) continue;
                    const MirFunc *pf = cg->fns[u];
                    if (!pf->decreases_expr || !pf->decreases_expr[0] || strchr(pf->decreases_expr, ',') != NULL) {
                        scc_ok = 0;
                        PUSH_OB_EX("true", "false", pf->line, pf->col, "depth", "@max_depth",
                                   fmt_arena(arena,
                                             "mutual recursion peer '%s' in @max_depth(%llu) cycle lacks a single integer @decreases(...)",
                                             pf->name, (unsigned long long)fn->assurance.max_depth),
                                   "annotate every function in the recursive SCC with a single integer @decreases(...)");
                    }
                }
                if (scc_ok) {
                    unsigned long long k_bound = fn->assurance.max_depth;
                    if (k_bound > (1ULL << 62)) {
                        PUSH_OB_EX("true", "false", fn->line, fn->col, "depth", "@max_depth",
                                   "recursive @max_depth exceeds verifiable 62-bit measure bound",
                                   "choose a smaller @max_depth constant");
                    } else {
                        const char *pred = fmt_arena(arena,
                                                     "(and (bvsge %s (_ bv0 66)) (bvslt %s (_ bv%llu 66)))",
                                                     fn_dec_smts[0], fn_dec_smts[0], k_bound);
                        PUSH_OB_EX("true", pred, fn->line, fn->col, "depth",
                                   fmt_arena(arena, "0 <= %s && %s < %llu", fn->decreases_expr, fn->decreases_expr, k_bound),
                                   fmt_arena(arena,
                                             "recursive @max_depth(%llu) on '%s' is not established by @requires (entry measure '%s' may reach >= %llu)",
                                             k_bound, fn->name, fn->decreases_expr, k_bound),
                                   fmt_arena(arena, "add `@requires(%s < %llu)` (or increase @max_depth)",
                                             fn->decreases_expr, k_bound));
                        *cand_depth_proved = 1;
                    }
                }
            }
        } else {
            uint32_t nf = cg ? cg->nf : 1;
            const MirFunc **stk = calloc(nf + 4u, sizeof(*stk));
            unsigned long long dmax = 0;
            int arc = stk ? cc_static_call_depth(mod, fn, stk, 0, &dmax) : -1;
            free(stk);
            if (arc < 0) {
                PUSH_OB_EX("true", "false", fn->line, fn->col, "depth", "@max_depth",
                           fmt_arena(arena, "cannot establish @max_depth(%llu) on '%s' due to indirect call or depth overflow",
                                     (unsigned long long)fn->assurance.max_depth, fn->name),
                           "remove indirect calls inside @max_depth functions");
            } else if (arc == 0) {
                PUSH_OB_EX("true", "false", fn->line, fn->col, "depth", "@max_depth",
                           fmt_arena(arena, "cannot establish @max_depth(%llu) on '%s' because it calls into a recursive cycle",
                                     (unsigned long long)fn->assurance.max_depth, fn->name),
                           "bound the recursive callee or annotate this entry with a proved @decreases measure");
            } else if (dmax > fn->assurance.max_depth) {
                PUSH_OB_EX("true", "false", fn->line, fn->col, "depth", "@max_depth",
                           fmt_arena(arena, "static call depth %llu of '%s' exceeds @max_depth(%llu)",
                                     dmax, fn->name, (unsigned long long)fn->assurance.max_depth),
                           "reduce nested call depth or increase @max_depth");
            } else {
                *cand_depth_proved = 1;
            }
        }
    }

    /* Shared spec well-definedness check for @requires (checked BEFORE asserting @requires). */
    if (req_node && pre_req_decls_len > 0) {
        DxDefinedOb *rdefs = NULL; uint32_t rdcnt = 0;
        dx_collect_definedness(arena, req_node, "v_", req_sv.subs, req_sv.count, "true", &rdefs, &rdcnt);
        if (rdcnt > 0) {
            Obligation *robs = arena_alloc(arena, sizeof(*robs) * rdcnt);
            for (uint32_t di = 0; di < rdcnt; ++di) {
                robs[di] = (Obligation){
                    .pc = rdefs[di].guard_smt, .cond = rdefs[di].smt_pred,
                    .line = fn->line, .col = fn->col,
                    .kind = rdefs[di].kind, .expr = fn->requires_expr,
                    .desc = fmt_arena(arena, "%s (@requires(%s))", rdefs[di].desc, fn->requires_expr),
                    .hint = "guard division/modulo/shift/index inside @requires(...) using short-circuit `&&`"
                };
            }
            char *pre_req = arena_alloc(arena, pre_req_decls_len + 1u);
            memcpy(pre_req, decls, pre_req_decls_len);
            pre_req[pre_req_decls_len] = '\0';
            WkyContractStatus rst = run_obligations_z3(arena, mod, pre_req, robs, rdcnt,
                                                       fn->name, obs_checked_out, proof_digest_out,
                                                       diag_out, err_buf, err_cap);
            if (rst != WKY_CONTRACT_OK) {
                substvec_free(&req_sv); free(sal.items); free(tfl.items); free(fvars_v.items); free(pvars_v.items);
                strvec_free(&uf_names); free(decls); free(obs);
                return rst;
            }
        }
    }
    /* Shared contradictory/vacuous @requires check (matching Vir). */
    if (req_node && req_decls_len > 0) {
        char *rraw = malloc(req_decls_len + 1u);
        char *rsmt = malloc(req_decls_len + 32u);
        if (rraw && rsmt) {
            memcpy(rraw, decls, req_decls_len);
            rraw[req_decls_len] = '\0';
            const char *hdr = "";
            const char *body = rraw;
            size_t blen = req_decls_len;
            if (!strncmp(rraw, "(set-logic QF_UFBV)\n", 20) &&
                !strstr(rraw + 20, "(declare-fun ") &&
                !strstr(rraw + 20, "FloatingPoint") &&
                !strstr(rraw + 20, "Array") &&
                !strstr(rraw + 20, " Int") &&
                !strstr(rraw + 20, "fp.")) {
                hdr = "(set-logic QF_BV)\n";
                body = rraw + 20;
                blen = req_decls_len - 20;
            }
            size_t hlen = strlen(hdr);
            memcpy(rsmt, hdr, hlen);
            memcpy(rsmt + hlen, body, blen);
            memcpy(rsmt + hlen + blen, "(check-sat)\n", 13);
            free(rraw);
            int is_unsat = 0, is_sat = 0;
            char serr[512] = "";
            if (mod->strict_cert) {
                WkyAletheReport srep = {0};
                WkyAletheStatus sst = wky_cvc5_cpc_prove_and_check(arena, rsmt, NULL, 1, &srep, serr, sizeof(serr));
                is_unsat = (sst == WKY_ALETHE_OK);
                is_sat = (sst == WKY_ALETHE_SAT);
            } else {
                WkyZ3Status zs = wky_z3_check_smt(rsmt, NULL, 0, serr, sizeof(serr));
                is_unsat = (zs == WKY_Z3_UNSAT);
                is_sat = (zs == WKY_Z3_SAT);
            }
            free(rsmt);
            if (is_unsat) {
                snprintf(err_buf, err_cap,
                         "%s: contradictory/unsatisfiable @requires(%s) [contradictory_assumptions]",
                         fn->name, fn->requires_expr);
                record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                     "requires", fn->requires_expr, NULL,
                                     "remove contradictory constraints in @requires(...) so at least one valid input exists");
                substvec_free(&req_sv); free(sal.items); free(tfl.items); free(fvars_v.items); free(pvars_v.items);
                strvec_free(&uf_names); free(decls); free(obs);
                return WKY_CONTRACT_VIOLATED;
            }
            if (!is_sat) {
                snprintf(err_buf, err_cap,
                         "%s: could not verify @requires(%s) satisfiability (fail-closed): %s",
                         fn->name, fn->requires_expr, serr);
                record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                     "solver", serr, NULL,
                                     "simplify @requires(...) or verify solver configuration");
                substvec_free(&req_sv); free(sal.items); free(tfl.items); free(fvars_v.items); free(pvars_v.items);
                strvec_free(&uf_names); free(decls); free(obs);
                return WKY_CONTRACT_SOLVER_ERROR;
            }
        }
    }

    WkyContractStatus st = run_obligations_z3(arena, mod, decls, obs, ob_cnt,
                                              fn->name, obs_checked_out, proof_digest_out,
                                              diag_out, err_buf, err_cap);
    substvec_free(&req_sv);
    free(sal.items);
    free(tfl.items);
    free(fvars_v.items);
    free(pvars_v.items);
    strvec_free(&uf_names);
    free(decls);
    free(obs);
    #undef PUSH_OB_EX
    return st;
}

static int func_has_inv_param(const MirModule *mod, const MirFunc *fn) {
    if (!mod || !fn) return 0;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (fn->params[pi].mode == MIR_MODE_OUT) continue;
        if (mir_type_has_inv(mod, fn->params[pi].type)) return 1;
    }
    return 0;
}

static void apply_proved_flags(Arena *arena, MirModule *mod, MirFunc *fn,
                               int fn_addr_taken,
                               const unsigned char *cand_proved,
                               const unsigned char *cand_proved_req,
                               const uint32_t *inst_off,
                               uint32_t *proved_cnt_out) {
    /* Hard soundness invariant: NEVER set proof flags under --draft or @draft! */
    if (mod->draft_mode || fn->assurance.is_draft) return;
    /* Fail-closed: if an exported/address-taken function has a precondition or
     * non-out struct @inv that cannot be evaluated at runtime in a checked entry
     * wrapper, keep all runtime traps intact inside its body! */
    int needs_entry_check = (fn->requires_expr && fn->requires_expr[0]) ||
                            func_has_inv_param(mod, fn);
    int allow_trap_free = 1;
    if (needs_entry_check && (fn->is_pub || fn->is_c_abi || fn_addr_taken) &&
        !wky_mir_func_requires_is_runtime_evaluable(arena, mod, fn)) {
        allow_trap_free = 0;
    }
    fn->ret_refinement_proved = (allow_trap_free && !mod->draft_mode && !fn->assurance.is_draft) ? 1 : 0;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            uint32_t flat = inst_off[bi] + ii;
            if (allow_trap_free && cand_proved && cand_proved[flat]) {
                blk->insts[ii].proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                if (proved_cnt_out) (*proved_cnt_out)++;
            }
            if (allow_trap_free && !mod->draft_mode && !fn->assurance.is_draft) {
                blk->insts[ii].proof_flags |= MIR_INSN_PROVED_REFINEMENT;
            }
            if (cand_proved_req && cand_proved_req[flat]) {
                blk->insts[ii].proof_flags |= MIR_INSN_PROVED_REQUIRES;
            }
        }
    }
}

static void set_func_contract_evidence(MirFunc *fn, int eff_no_abort, int eff_total, int depth_proved) {
    int check_no_abort = eff_no_abort || fn->assurance.is_no_abort || fn->assurance.is_boundary;
    int check_total = eff_total || fn->assurance.is_total;
    int has_contract = (fn->requires_expr || fn->ensures_expr ||
                        fn->ensures_ok_expr || fn->ensures_err_expr ||
                        fn->assurance.is_strong_fault_rollback);
    if (fn->is_extern) {
        fn->evidence.contracts = has_contract ? WKY_PROP_TRUSTED : WKY_PROP_UNRESOLVED;
        fn->evidence.no_abort = fn->assurance.is_no_abort ? WKY_PROP_TRUSTED : WKY_PROP_UNRESOLVED;
        fn->evidence.total = fn->assurance.is_total ? WKY_PROP_TRUSTED : WKY_PROP_UNRESOLVED;
        fn->evidence.depth = (fn->assurance.max_depth > 0) ? WKY_PROP_TRUSTED : WKY_PROP_NOT_APPLICABLE;
        return;
    }
    if (!check_no_abort) {
        fn->evidence.no_abort = WKY_PROP_NOT_REQUESTED;
    } else if (fn->evidence.fallible_alloc == WKY_PROP_FAILED) {
        fn->evidence.no_abort = WKY_PROP_FAILED;
    } else if (fn->evidence.fallible_alloc == WKY_PROP_UNRESOLVED) {
        fn->evidence.no_abort = WKY_PROP_UNRESOLVED;
    } else if (fn->assurance.is_abort_on_oom) {
        fn->evidence.no_abort = WKY_PROP_TRUSTED;
    } else {
        fn->evidence.no_abort = WKY_PROP_VERIFIED;
    }
    if (fn->assurance.is_partial) {
        fn->evidence.total = WKY_PROP_NOT_APPLICABLE;
    } else if (check_total) {
        fn->evidence.total = WKY_PROP_VERIFIED;
    } else {
        fn->evidence.total = WKY_PROP_NOT_REQUESTED;
    }
    fn->evidence.contracts = has_contract ? WKY_PROP_VERIFIED : WKY_PROP_NOT_APPLICABLE;
    if (fn->assurance.max_depth > 0) {
        fn->evidence.depth = depth_proved ? WKY_PROP_VERIFIED : WKY_PROP_UNRESOLVED;
    } else {
        fn->evidence.depth = WKY_PROP_NOT_APPLICABLE;
    }
}

static void record_func_contract_failure(MirFunc *fn, const WkyContractDiag *diag) {
    WkyPropStatus fs = WKY_PROP_FAILED;
    if (diag && diag->category) {
        if (!strcmp(diag->category, "unsupported_semantics")) fs = WKY_PROP_UNSUPPORTED;
        else if (!strcmp(diag->category, "solver_limit") ||
                 !strcmp(diag->category, "invalid_certificate")) fs = WKY_PROP_UNRESOLVED;
    }
    const char *k = (diag && diag->kind) ? diag->kind : "";
    if (!strcmp(k, "depth")) fn->evidence.depth = fs;
    else if (!strcmp(k, "termination") || !strcmp(k, "decreases")) fn->evidence.total = fs;
    else if (!strcmp(k, "overflow") || !strcmp(k, "div0") || !strcmp(k, "bounds") ||
             !strcmp(k, "cast") || !strcmp(k, "shift") || !strcmp(k, "alloc") ||
             !strcmp(k, "trap")) fn->evidence.no_abort = fs;
    else fn->evidence.contracts = fs;
}

static int func_any_prop_eq(const WkyFuncEvidence *e, WkyPropStatus s) {
    return e->no_abort == s || e->total == s || e->fallible_alloc == s ||
           e->contracts == s || e->depth == s || e->concurrency == s ||
           e->vir_cpc == s || e->asm_gate == s;
}

WkyContractStatus wky_verify_module_contracts_ex(Arena *arena,
                                                 MirModule *mod,
                                                 int verify_all_contracted,
                                                 const WkyContractCacheOpts *cache_opts,
                                                 WkyContractCacheStats *stats_out,
                                                 WkyContractDiag *diag_out,
                                                 char *err_buf, size_t err_cap) {
    WkyContractCacheStats stats = {0};
    if (diag_out) memset(diag_out, 0, sizeof(*diag_out));
    mod->contracts_verified = 0;

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    /* Always clear any stale per-instruction proof flags before verification. */
    for (MirFunc *fn = mod->funcs; fn; fn = fn->next) {
        fn->evidence.no_abort = fn->is_extern
            ? (fn->assurance.is_no_abort ? WKY_PROP_TRUSTED : WKY_PROP_UNRESOLVED)
            : WKY_PROP_NOT_REQUESTED;
        fn->evidence.total = fn->is_extern
            ? (fn->assurance.is_total ? WKY_PROP_TRUSTED : WKY_PROP_UNRESOLVED)
            : WKY_PROP_NOT_REQUESTED;
        fn->evidence.contracts = fn->is_extern
            ? ((fn->requires_expr || fn->ensures_expr || fn->ensures_ok_expr || fn->ensures_err_expr)
                   ? WKY_PROP_TRUSTED : WKY_PROP_UNRESOLVED)
            : WKY_PROP_NOT_REQUESTED;
        fn->evidence.depth = fn->is_extern
            ? ((fn->assurance.max_depth > 0) ? WKY_PROP_TRUSTED : WKY_PROP_NOT_APPLICABLE)
            : WKY_PROP_NOT_REQUESTED;
        fn->depth_bound_proved = 0;
        fn->ret_refinement_proved = 0;
        for (uint32_t bi = 0; bi < fn->block_count; ++bi)
            for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii)
                fn->blocks[bi].insts[ii].proof_flags &=
                    ~(MIR_INSN_PROVED_TRAP_FREE | MIR_INSN_PROVED_REQUIRES | MIR_INSN_PROVED_REFINEMENT);
    }

    int use_cache = (cache_opts ? cache_opts->enable_cache : 1);
    /* Authoritative --strict-cert MUST unconditionally disable proof-cache reuse and
     * writes across all entry points, env vars, and cache options until independently
     * checked certificate replay exists. */
    if (mod->strict_cert) use_cache = 0;
    const char *env_nocache = getenv("WKY_NO_VC_CACHE");
    if (env_nocache && env_nocache[0] == '1') use_cache = 0;
    const char *dump_vc = getenv("WKY_DUMP_VC_SMT");
    if (dump_vc && *dump_vc) use_cache = 0;
    const char *cache_dir = (cache_opts && cache_opts->cache_dir && cache_opts->cache_dir[0])
                                ? cache_opts->cache_dir
                                : getenv("WKY_VC_CACHE_DIR");
    if (!cache_dir || !*cache_dir) cache_dir = ".wky-cache/shards";

    int cpc_pin_verified = 0;
    char trivial_digest[65];
    still_sha256_hex((const unsigned char *)"trivial_ok", 10, trivial_digest);
    char empty_digest[65];
    still_sha256_hex((const unsigned char *)"empty_ok", 8, empty_digest);

    ContractCallGraph cg = build_call_graph(arena, mod);

    for (uint32_t fi = 0; fi < cg.nf; ++fi) {
        MirFunc *fn = cg.fns[fi];
        int eff_no_abort = cg.eff_no_abort[fi];
        int eff_total = cg.eff_total[fi];
        int in_rec = (cg.self_loop[fi] || cg.scc_size[cg.scc_id[fi]] > 1);
        int should_verify = mod->verify_all ||
                            fn->assurance.is_boundary ||
                            fn->assurance.is_strong_fault_rollback ||
                            fn->assurance.is_spec_fn ||
                            fn->assurance.is_proof_fn ||
                            eff_no_abort ||
                            eff_total ||
                            fn->decreases_expr != NULL ||
                            cg.calls_requires[fi] ||
                            cg.touches_inv[fi] ||
                            (verify_all_contracted &&
                             (fn->requires_expr || fn->ensures_expr ||
                              fn->ensures_ok_expr || fn->ensures_err_expr ||
                              fn->assurance.is_no_abort));
        if (!should_verify) continue;
        if (mod->explain_facts && fn->requires_expr && fn->requires_expr[0]) {
            fprintf(stdout, "[fact] %s:%u: %s (source: entry @requires)\n",
                    fn->name, fn->line, fn->requires_expr);
        }
        stats.funcs_checked++;

        uint32_t total_insts = count_func_insts(fn);
        uint32_t *inst_off = fn->block_count ? arena_alloc(arena, sizeof(*inst_off) * fn->block_count) : NULL;
        uint32_t acc = 0;
        for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
            inst_off[bi] = acc;
            acc += fn->blocks[bi].inst_count;
        }
        unsigned char *cand_proved = total_insts ? arena_alloc(arena, total_insts) : NULL;
        if (cand_proved) memset(cand_proved, 0, total_insts);
        unsigned char *cand_proved_req = total_insts ? arena_alloc(arena, total_insts) : NULL;
        if (cand_proved_req) memset(cand_proved_req, 0, total_insts);
        int cand_depth_proved = 0;

        char key_hex[65] = "";
        if (use_cache) {
            char hit_proof[65] = "";
            compute_func_vc_key(arena, mod, fn, &cg, (int)fi, eff_no_abort, eff_total, in_rec, key_hex);
            int cr = vc_cache_try_load(cache_dir, key_hex, mod, fn,
                                       total_insts, cand_proved, cand_proved_req,
                                       &cand_depth_proved, hit_proof, err_buf, err_cap);
            if (cr < 0) {
                stats.cache_tampered++;
                record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                     "cache", key_hex, NULL,
                                     "delete corrupted shard or run with --no-vc-cache");
                record_func_contract_failure(fn, diag_out);
                if (stats_out) *stats_out = stats;
                return WKY_CONTRACT_SOLVER_ERROR;
            }
            if (cr > 0) {
                /* Under --strict-cert, ALWAYS verify live on-disk Cpc.eo tree pin ONCE before
                 * accepting any non-trivial cached proof shard! If Cpc.eo is tampered, fail
                 * closed immediately; if Cpc.eo isn't found on PATH, reject the cache hit and
                 * fall through to the fresh cvc5+ethos path (which fails closed cleanly). */
                int pin_ok = 1;
                if (mod->strict_cert && !cpc_pin_verified &&
                    strcmp(hit_proof, trivial_digest) != 0 &&
                    strcmp(hit_proof, empty_digest) != 0) {
                    char sig_path[1024] = "", root_h[65] = "", tree_h[65] = "", pin_err[512] = "";
                    if (!wky_cpc_find_sig_path(NULL, sig_path, sizeof(sig_path))) {
                        pin_ok = 0; /* do not accept cache hit without verifying live Cpc.eo */
                    } else if (!wky_cpc_verify_sig_pin(sig_path, root_h, tree_h, pin_err, sizeof(pin_err))) {
                        snprintf(err_buf, err_cap, "--strict-cert Cpc.eo pin verification FAILED: %s", pin_err);
                        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                             "pin", "Cpc.eo SHA-256 tree pin", NULL, pin_err);
                        record_func_contract_failure(fn, diag_out);
                        if (stats_out) *stats_out = stats;
                        return WKY_CONTRACT_SOLVER_ERROR;
                    } else {
                        cpc_pin_verified = 1;
                    }
                }
                if (pin_ok) {
                    stats.cache_hits++;
                    set_func_contract_evidence(fn, eff_no_abort, eff_total, cand_depth_proved);
                    fn->depth_bound_proved = cand_depth_proved;
                    apply_proved_flags(arena, mod, fn, cg.addr_taken[fi],
                                       cand_proved, cand_proved_req, inst_off, &stats.insns_proved_trap_free);
                    continue;
                }
            }
        }

        stats.cache_misses++;
        char proof_digest[65] = "";
        WkyContractStatus st = verify_func_body(arena, mod, fn, &cg, (int)fi,
                                                eff_no_abort, eff_total,
                                                cand_proved, cand_proved_req,
                                                &cand_depth_proved, inst_off,
                                                &stats.obligations_checked,
                                                proof_digest, diag_out, err_buf, err_cap);
        if (st != WKY_CONTRACT_OK) {
            /* Fail-closed: clear any flags set on earlier functions in this module too. */
            for (MirFunc *rf = mod->funcs; rf; rf = rf->next) {
                if (!rf->is_extern) {
                    rf->evidence.no_abort = WKY_PROP_NOT_REQUESTED;
                    rf->evidence.total = WKY_PROP_NOT_REQUESTED;
                    rf->evidence.contracts = WKY_PROP_NOT_REQUESTED;
                    rf->evidence.depth = WKY_PROP_NOT_REQUESTED;
                }
                rf->depth_bound_proved = 0;
                rf->ret_refinement_proved = 0;
                for (uint32_t bi = 0; bi < rf->block_count; ++bi)
                    for (uint32_t ii = 0; ii < rf->blocks[bi].inst_count; ++ii)
                        rf->blocks[bi].insts[ii].proof_flags &=
                            ~(MIR_INSN_PROVED_TRAP_FREE | MIR_INSN_PROVED_REQUIRES | MIR_INSN_PROVED_REFINEMENT);
            }
            record_func_contract_failure(fn, diag_out);
            clock_gettime(CLOCK_MONOTONIC, &t1);
            stats.elapsed_ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
                               (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
            if (stats_out) *stats_out = stats;
            return st;
        }
        set_func_contract_evidence(fn, eff_no_abort, eff_total, cand_depth_proved);
        fn->depth_bound_proved = cand_depth_proved;
        apply_proved_flags(arena, mod, fn, cg.addr_taken[fi],
                           cand_proved, cand_proved_req, inst_off, &stats.insns_proved_trap_free);
        if (use_cache && key_hex[0]) {
            if (vc_cache_save(cache_dir, key_hex, mod, fn, total_insts,
                              cand_proved, cand_proved_req, cand_depth_proved, proof_digest))
                stats.cache_writes++;
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    stats.elapsed_ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
                       (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
    if (!mod->draft_mode) mod->contracts_verified = 1;
    if (stats_out) *stats_out = stats;
    return WKY_CONTRACT_OK;
}

void wky_verify_print_inventory(FILE *out, const MirModule *mod, int json) {
    if (!out || !mod) return;
    uint32_t verified = 0, extern_cnt = 0, unverified = 0;
    uint32_t unsupported = 0, unresolved = 0, failed = 0;
    int incomplete_generic = (mod->generic_func_template_count > 0 ||
                              mod->generic_struct_template_count > 0);
    if (json) fputs("{\"type\":\"verify_inventory\",\"functions\":[", out);
    int first = 1;
    for (const MirFunc *fn = mod->funcs; fn; fn = fn->next) {
        if (fn->block_count == 0 && !fn->is_extern) continue;
        const WkyFuncEvidence *ev = &fn->evidence;
        const char *status = "unverified";
        const char *reason = "not_contracted";
        if (fn->is_extern) {
            int contracted = (fn->requires_expr || fn->ensures_expr ||
                              fn->ensures_ok_expr || fn->ensures_err_expr);
            if (contracted || ev->contracts == WKY_PROP_TRUSTED || ev->no_abort == WKY_PROP_TRUSTED) {
                status = "trusted_extern";
                reason = contracted ? "extern_contracted" : "extern_annotated";
                extern_cnt++;
            } else {
                status = "unresolved";
                reason = "extern_uncontracted";
                unresolved++;
            }
        } else if (func_any_prop_eq(ev, WKY_PROP_FAILED)) {
            status = "failed";
            reason = "property_failed";
            failed++;
        } else if (func_any_prop_eq(ev, WKY_PROP_UNSUPPORTED)) {
            status = "unsupported";
            reason = "unsupported_semantics";
            unsupported++;
        } else if (func_any_prop_eq(ev, WKY_PROP_UNRESOLVED)) {
            status = "unresolved";
            reason = "property_unresolved";
            unresolved++;
        } else if (ev->no_abort == WKY_PROP_VERIFIED && ev->total == WKY_PROP_VERIFIED) {
            status = "verified";
            reason = "verified_total_no_abort";
            verified++;
        } else if (ev->no_abort == WKY_PROP_VERIFIED &&
                   (ev->total == WKY_PROP_NOT_APPLICABLE || fn->assurance.is_partial)) {
            status = "verified";
            reason = "verified_partial";
            verified++;
        } else if (ev->vir_cpc == WKY_PROP_VERIFIED) {
            status = "verified";
            reason = "verified_vir_cpc";
            verified++;
        } else if (ev->no_abort == WKY_PROP_VERIFIED || ev->total == WKY_PROP_VERIFIED ||
                   ev->contracts == WKY_PROP_VERIFIED || ev->depth == WKY_PROP_VERIFIED ||
                   ev->asm_gate == WKY_PROP_VERIFIED || ev->concurrency == WKY_PROP_VERIFIED) {
            status = "verified";
            reason = "verified_subset";
            verified++;
        } else {
            if (fn->assurance.is_draft) reason = "draft";
            else if (fn->assurance.has_unsafe) reason = "has_unsafe";
            else if (fn->assurance.is_partial) reason = "partial";
            unverified++;
        }
        if (json) {
            if (!first) fputc(',', out);
            first = 0;
            fputs("{\"name\":", out);
            still_diag_json_string(out, fn->name ? fn->name : "");
            fputs(",\"status\":", out);
            still_diag_json_string(out, status);
            fputs(",\"reason\":", out);
            still_diag_json_string(out, reason);
            fprintf(out,
                    ",\"line\":%u,\"evidence\":{\"no_abort\":\"%s\",\"total\":\"%s\","
                    "\"fallible_alloc\":\"%s\",\"contracts\":\"%s\",\"depth\":\"%s\","
                    "\"concurrency\":\"%s\",\"vir_cpc\":\"%s\",\"asm_gate\":\"%s\"}}",
                    fn->line,
                    wky_prop_status_str(ev->no_abort),
                    wky_prop_status_str(ev->total),
                    wky_prop_status_str(ev->fallible_alloc),
                    wky_prop_status_str(ev->contracts),
                    wky_prop_status_str(ev->depth),
                    wky_prop_status_str(ev->concurrency),
                    wky_prop_status_str(ev->vir_cpc),
                    wky_prop_status_str(ev->asm_gate));
        } else {
            fprintf(out,
                    "inventory: %-14s %-24s (%s, line %u) "
                    "[no_abort=%s total=%s alloc=%s contracts=%s depth=%s conc=%s vir=%s asm=%s]\n",
                    status, fn->name ? fn->name : "?", reason, fn->line,
                    wky_prop_status_str(ev->no_abort),
                    wky_prop_status_str(ev->total),
                    wky_prop_status_str(ev->fallible_alloc),
                    wky_prop_status_str(ev->contracts),
                    wky_prop_status_str(ev->depth),
                    wky_prop_status_str(ev->concurrency),
                    wky_prop_status_str(ev->vir_cpc),
                    wky_prop_status_str(ev->asm_gate));
        }
    }
    if (json) {
        fprintf(out,
                "],\"verified\":%u,\"trusted_extern\":%u,\"unverified\":%u,"
                "\"unsupported\":%u,\"unresolved\":%u,\"failed\":%u,"
                "\"generic_func_templates\":%u,\"generic_struct_templates\":%u,"
                "\"incomplete_generic_coverage\":%s}\n",
                verified, extern_cnt, unverified, unsupported, unresolved, failed,
                mod->generic_func_template_count, mod->generic_struct_template_count,
                incomplete_generic ? "true" : "false");
    } else {
        fprintf(out,
                "inventory summary: verified=%u trusted_extern=%u unverified=%u "
                "unsupported=%u unresolved=%u failed=%u\n",
                verified, extern_cnt, unverified, unsupported, unresolved, failed);
        if (incomplete_generic) {
            fprintf(out,
                    "inventory generic templates: funcs=%u structs=%u (incomplete_generic_coverage=true)\n",
                    mod->generic_func_template_count, mod->generic_struct_template_count);
        }
    }
}

WkyContractStatus wky_verify_module_contracts(Arena *arena,
                                              MirModule *mod,
                                              int verify_all_contracted,
                                              char *err_buf, size_t err_cap) {
    return wky_verify_module_contracts_ex(arena, mod, verify_all_contracted,
                                          NULL, NULL, NULL, err_buf, err_cap);
}
