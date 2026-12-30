#include "contract_check_internal.h"
#include "still/mir_interp.h"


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
    { MIR_OP_VEC_NEW,        "vec_new",        WKY_COV_VERIFIED, "@noalloc (mir_verify)", "empty vec (len=0, cap=0)" },
    { MIR_OP_VEC_PUSH,       "vec_push",       WKY_COV_VERIFIED, "@noalloc/@fallible_alloc", "opaque updated vec (metadata cleared)" },
    { MIR_OP_VEC_POP,        "vec_pop",        WKY_COV_VERIFIED, "non-empty proof required (fail-closed under @no_abort)", "fresh opaque elem outside @no_abort" },
    { MIR_OP_VEC_RESERVE,    "vec_reserve",    WKY_COV_VERIFIED, "forbid trapping reserve under @no_abort/@strong_fault_rollback", "bool ok; tracks cap on try_reserve" },
    { MIR_OP_VEC_EDIT,       "vec_edit",       WKY_COV_VERIFIED, "fallible try_* trap-free; infallible proves bounds and cap (drain needs bounds only)", "updates tracked len/cap and option<i64>" },
    { MIR_OP_VEC_CAPACITY,   "vec_capacity",   WKY_COV_VERIFIED, "none", "tracked vec capacity or opaque i64" },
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
    { MIR_OP_SLICE_LEN,      "slice_len",      WKY_COV_VERIFIED, "none", "length of tracked slice or fixed array" },
    { MIR_OP_SLICE_SUB,      "slice_sub",      WKY_COV_VERIFIED, "slice endpoint bounds under @no_abort", "symbolic length and QF_AUFBV offset view for tracked read-only source" },
    { MIR_OP_SLICE_COPY,     "slice_copy",     WKY_COV_VERIFIED, "equal range lengths under @no_abort (fallible try_copy_from trap-free)", "modified elements are havoced; option<i64> tracks equal-length outcome" },
    { MIR_OP_SLICE_FILL,     "slice_fill",     WKY_COV_VERIFIED, "none", "modified elements are havoced" },
    { MIR_OP_SLICE_SPLIT,    "slice_split",    WKY_COV_VERIFIED, "split index and UTF-8 boundary under @no_abort (try_split_at trap-free)", "symbolic lengths and QF_AUFBV offset views" },
    { MIR_OP_SLICE_COMPARE,  "slice_compare",  WKY_COV_VERIFIED, "none", "result is an unknown boolean" },
    { MIR_OP_SLICE_QUERY,    "slice_query",    WKY_COV_VERIFIED, "none", "result is unknown" },
    { MIR_OP_SLICE_SORT,     "slice_sort",     WKY_COV_VERIFIED, "none", "modified elements are havoced" },
    { MIR_OP_RANGE_GUARD,    "range_guard",    WKY_COV_VERIFIED, "boolean guard under @no_abort", "no state change" },
    { MIR_OP_INTRINSIC,      "intrinsic",      WKY_COV_VERIFIED, "none (saturating/math intrinsics)", "fresh opaque result" },
    { MIR_OP_CALL,           "call",           WKY_COV_VERIFIED, "callee @requires, arg & global @inv, SCC @decreases, extern/@partial bans", "havoc mut/out & globals (unless pure), assume @ensures w/ post() & @inv" },
    { MIR_OP_CALL_INDIRECT,  "call_indirect",  WKY_COV_REJECTED_IN_VERIFIED, "callback contract type not yet designed", "none" },
    { MIR_OP_BOX_LAMBDA_NEW, "box_lambda_new", WKY_COV_VERIFIED, "rejects allocating box_lambda under @noalloc/@no_abort without @fallible_alloc", "havocs mut-borrowed capture origins" },
    { MIR_OP_BOX_LAMBDA_CALL,"box_lambda_call",WKY_COV_REJECTED_IN_VERIFIED, "type-erased indirect closure call not statically resolved", "havocs mut/out args and origins" },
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
    { MIR_OP_ATOMIC_RMW,     "atomic_rmw",     WKY_COV_VERIFIED, "memory order & progress rules (concurrency_check.c)", "fresh opaque value" },
    { MIR_OP_ATOMIC_FENCE,   "atomic_fence",   WKY_COV_VERIFIED, "memory order rules (concurrency_check.c)", "none" },
    { MIR_OP_ATOMIC_WAIT,    "atomic_wait",    WKY_COV_VERIFIED, "blocking/syscall rules (concurrency_check.c)", "none" },
    { MIR_OP_ATOMIC_NOTIFY,  "atomic_notify",  WKY_COV_VERIFIED, "syscall/blocking rules (concurrency_check.c)", "none" },
    { MIR_OP_FINISH_STRUCT,  "finish_struct",  WKY_COV_VERIFIED, "check struct @inv (including nested fields)", "destructor flag / verified @inv" },
    { MIR_OP_TASK_SCOPE_BEGIN,"task_scope_begin",WKY_COV_VERIFIED, "structured task scope balance & no lock held (concurrency_check.c)", "opaque scope handle" },
    { MIR_OP_TASK_SPAWN,     "task_spawn",     WKY_COV_VERIFIED, "no detached spawn, Send/origin==empty, sibling disjointness (concurrency_check.c)", "havoc shared state" },
    { MIR_OP_TASK_SCOPE_JOIN,"task_scope_join",WKY_COV_VERIFIED, "mandatory join on all exits & no lock held (concurrency_check.c)", "havoc shared state; fresh i32 status" },
    { MIR_OP_CANCEL_CHECK,   "cancel_check",   WKY_COV_VERIFIED, "cooperative cancellation point (concurrency_check.c)", "havoc shared state; fresh opaque bool" },
    { MIR_OP_REQUEST_CANCEL, "request_cancel", WKY_COV_VERIFIED, "cooperative cancellation request (concurrency_check.c)", "havoc shared state" },
    { MIR_OP_CHAN_RECV,      "chan_recv",      WKY_COV_VERIFIED, "forbidden under lock / @total (concurrency_check.c)", "havoc shared state; fresh opaque u64" },
    { MIR_OP_FREEZE,         "freeze",         WKY_COV_VERIFIED, "origin==empty & Send/freezable check (mir_origins)", "fresh immutable atomic_shared<T>" },
    { MIR_OP_SIMD_SPLAT,        "simd_splat",        WKY_COV_VERIFIED, "none", "splatted SIMD vector" },
    { MIR_OP_SIMD_IOTA,         "simd_iota",         WKY_COV_VERIFIED, "constant lane range (mir_build)", "iota SIMD vector" },
    { MIR_OP_SIMD_LOAD,         "simd_load",         WKY_COV_VERIFIED, "lane bounds check (simd_verify.c)", "loaded SIMD vector" },
    { MIR_OP_SIMD_MASKED_LOAD,  "simd_masked_load",  WKY_COV_VERIFIED, "zero passthru masked by live lanes", "masked SIMD vector" },
    { MIR_OP_SIMD_STORE,        "simd_store",        WKY_COV_VERIFIED, "lane bounds check (simd_verify.c)", "none" },
    { MIR_OP_SIMD_MASKED_STORE, "simd_masked_store", WKY_COV_VERIFIED, "active lane bounds check (simd_verify.c)", "none" },
    { MIR_OP_SIMD_BINOP,        "simd_binop",        WKY_COV_VERIFIED, "per-lane overflow/shift/div interval proof (simd_verify.c)", "lane-wise SIMD result" },
    { MIR_OP_SIMD_CMP,          "simd_cmp",          WKY_COV_VERIFIED, "none", "SIMD mask vector" },
    { MIR_OP_SIMD_UNOP,         "simd_unop",         WKY_COV_VERIFIED, "none", "lane-wise SIMD result" },
    { MIR_OP_SIMD_SELECT,       "simd_select",       WKY_COV_VERIFIED, "none (branchless blend)", "blended SIMD vector" },
    { MIR_OP_SIMD_WIDE,         "simd_wide",         WKY_COV_VERIFIED, "none (exact widening)", "widened SIMD vector" },
    { MIR_OP_SIMD_NARROW,       "simd_narrow",       WKY_COV_VERIFIED, "per-lane range proof or saturating (simd_verify.c)", "narrowed SIMD vector" },
    { MIR_OP_SIMD_SHUFFLE,      "simd_shuffle",      WKY_COV_VERIFIED, "compile-time lane index bounds (mir_build)", "shuffled SIMD vector" },
    { MIR_OP_SIMD_TBL,          "simd_tbl",          WKY_COV_VERIFIED, "per-lane table index proof (simd_verify.c)", "table-lookup SIMD vector" },
    { MIR_OP_SIMD_GATHER,       "simd_gather",       WKY_COV_VERIFIED, "per-lane gather bounds check (simd_verify.c)", "gathered SIMD vector" },
    { MIR_OP_SIMD_SCATTER,      "simd_scatter",      WKY_COV_VERIFIED, "per-lane scatter bounds check (simd_verify.c)", "none" },
    { MIR_OP_SIMD_REDUCE,       "simd_reduce",       WKY_COV_VERIFIED, "ordered float reduction (no reassoc)", "reduced scalar" },
    { MIR_OP_SIMD_UNZIP,        "simd_unzip",        WKY_COV_VERIFIED, "interleaved load bounds proof (simd_verify.c)", "deinterleaved SIMD vector" },
    { MIR_OP_SIMD_TARGET_INTRIN,"simd_target_intrin",WKY_COV_VERIFIED, "@target feature gate (simd_verify.c)", "target intrinsic result" }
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





void tfl_push(TrackedFieldList *l, TrackedField tf) {
    if (l->count == l->cap) {
        uint32_t nc = l->cap ? l->cap * 2 : 32;
        TrackedField *ni = realloc(l->items, sizeof(*ni) * nc);
        if (!ni) abort();
        l->items = ni;
        l->cap = nc;
    }
    l->items[l->count++] = tf;
}




void sal_push(ScalarArrList *l, ScalarArr sa) {
    if (l->count == l->cap) {
        uint32_t nc = l->cap ? l->cap * 2 : 8;
        ScalarArr *ni = realloc(l->items, sizeof(*ni) * nc);
        if (!ni) abort();
        l->items = ni;
        l->cap = nc;
    }
    sa.elem_off = l->total_elems;
    l->total_elems += sa.is_smt_arr ? 1u : (uint32_t)sa.len;
    l->items[l->count++] = sa;
}

int find_scalar_arr(const ScalarArr *sarrs, uint32_t count, uint32_t local_id) {
    for (uint32_t i = 0; i < count; ++i)
        if (!sarrs[i].has_field_idx && sarrs[i].local_id == local_id) return (int)i;
    return -1;
}

int find_scalar_arr_field(const ScalarArr *sarrs, uint32_t count, uint32_t local_id, uint32_t field_idx) {
    for (uint32_t i = 0; i < count; ++i)
        if (sarrs[i].has_field_idx && sarrs[i].local_id == local_id &&
            sarrs[i].field_idx == field_idx) return (int)i;
    return -1;
}


int strvec_contains(const StrVec *v, const char *s) {
    for (uint32_t i = 0; i < v->count; ++i)
        if (!strcmp(v->items[i], s)) return 1;
    return 0;
}

void strvec_push_unique(StrVec *v, const char *s) {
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

void strvec_free(StrVec *v) {
    free(v->items);
    v->items = NULL; v->count = 0; v->cap = 0;
}


void dxvarvec_push(DxVarVec *v, DxVar dv) {
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2 : 32;
        DxVar *ni = realloc(v->items, sizeof(*ni) * nc);
        if (!ni) abort();
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->count++] = dv;
}


void substvec_push(SubstVec *v, const char *name, const char *raw_smt, DxSort sort) {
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

void substvec_push_slice(SubstVec *v, const char *name, const char *arr_sym,
                         const char *base_off, DxSort elem_sort) {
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
    v->nodes[idx] = (DxNode){ .kind = DX_VAR, .name = arr_sym, .is_raw_smt = 1,
                              .sort = elem_sort, .arr_base_off = base_off };
    v->subs[idx] = (DxSubst){ .name = name, .expr = &v->nodes[idx] };
}

void substvec_push_arr(SubstVec *v, const char *name,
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

void substvec_free(SubstVec *v) {
    free(v->subs); free(v->nodes);
    v->subs = NULL; v->nodes = NULL; v->count = 0; v->cap = 0;
}






int cg_find_func(const ContractCallGraph *cg, const char *name) {
    if (!cg || !name) return -1;
    for (uint32_t i = 0; i < cg->nf; ++i)
        if (cg->fns[i]->name && !strcmp(cg->fns[i]->name, name)) return (int)i;
    return -1;
}

int cg_is_recursive_edge(const ContractCallGraph *cg, int u, int v) {
    if (!cg || u < 0 || v < 0 || (uint32_t)u >= cg->nf || (uint32_t)v >= cg->nf) return 0;
    return (u == v) || (cg->scc_id[u] == cg->scc_id[v]);
}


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

ContractCallGraph build_call_graph(Arena *arena, MirModule *mod) {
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
                if (in->op == MIR_OP_BOX_LAMBDA_NEW && in->aux_name) {
                    int v = cg_find_func(&cg, in->aux_name);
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
        if (mod->verify_all || cg.fns[u]->assurance.is_no_abort ||
            cg.fns[u]->assurance.is_boundary || cg.fns[u]->assurance.is_math_fn) {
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

char *cg_format_chain(Arena *arena, const ContractCallGraph *cg, int fn_idx, const int *pred) {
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

int find_tracked_field_elem(const TrackedField *tfs, uint32_t count,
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

int find_tracked_field(const TrackedField *tfs, uint32_t count,
                              uint32_t local_id, uint32_t field_idx) {
    return find_tracked_field_elem(tfs, count, local_id, field_idx, 0, 0);
}

char *fmt_arena(Arena *arena, const char *fmt, ...) {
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

void record_contract_diag(Arena *arena, WkyContractDiag *diag_out,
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

static int ce_is_internal_sym(const char *s) {
    if (!s || !s[0]) return 1;
    if (s[0] == '_') return 1;
    return 0;
}

static int ce_lookup_signed(const MirModule *mod, const MirFunc *fn, const char *sym,
                            int *is_signed_out, uint32_t *width_out) {
    *is_signed_out = 0;
    *width_out = 64u;
    if (!fn || !sym) return 0;
    const char *name = sym;
    if (!strncmp(name, "post_", 5)) name += 5;
    if ((!strcmp(name, "ret") || !strcmp(name, "return")) && fn->ret_type) {
        DxSort ds;
        if (dx_sort_from_mir_type(fn->ret_type, 0, &ds) && ds.kind == DX_SORT_BV) {
            *is_signed_out = ds.is_signed;
            *width_out = ds.width;
            return 1;
        }
        return 0;
    }
    for (uint32_t i = 0; i < fn->param_count; ++i) {
        const char *pn = fn->params[i].name;
        if (!pn) continue;
        size_t pl = strlen(pn);
        if (strncmp(name, pn, pl) != 0) continue;
        const char *rest = name + pl;
        const MirType *ty = fn->params[i].type;
        while (*rest && ty) {
            if (ty->kind == MIR_TY_VIEW_REF || ty->kind == MIR_TY_OWNER) ty = ty->inner;
            if (!strncmp(rest, "__el", 4) && isdigit((unsigned char)rest[4])) {
                rest += 4;
                while (isdigit((unsigned char)*rest)) rest++;
                if (ty->kind == MIR_TY_ARRAY || ty->kind == MIR_TY_VEC || ty->kind == MIR_TY_VIEW_SLICE)
                    ty = ty->inner;
                else return 0;
            } else if (!strncmp(rest, "__", 2)) {
                rest += 2;
                const char *end = strstr(rest, "__");
                size_t fl = end ? (size_t)(end - rest) : strlen(rest);
                if (ty->kind != MIR_TY_STRUCT || !mod) return 0;
                const MirStruct *st = mir_find_struct(mod, ty->name);
                if (!st) return 0;
                const MirType *ft = NULL;
                for (uint32_t fi = 0; fi < st->field_count; ++fi) {
                    if (strlen(st->fields[fi].name) == fl &&
                        !strncmp(st->fields[fi].name, rest, fl)) {
                        ft = st->fields[fi].type;
                        break;
                    }
                }
                ty = ft;
                rest += fl;
            } else {
                return 0;
            }
        }
        if (*rest == '\0' && ty) {
            DxSort ds;
            if (dx_sort_from_mir_type(ty, 0, &ds) && ds.kind == DX_SORT_BV) {
                *is_signed_out = ds.is_signed;
                *width_out = ds.width;
                return 1;
            }
        }
    }
    return 0;
}

static void ce_format_sym(const char *raw, char *out, size_t cap) {
    int is_post = 0;
    const char *p = raw;
    if (!strncmp(p, "v_", 2)) p += 2;
    if (!strncmp(p, "post_", 5)) { is_post = 1; p += 5; }
    size_t pos = 0;
    if (is_post) pos += (size_t)snprintf(out + pos, cap - pos, "post(");
    while (*p && pos + 4 < cap) {
        if (!strncmp(p, "__el", 4) && isdigit((unsigned char)p[4])) {
            out[pos++] = '[';
            p += 4;
            while (isdigit((unsigned char)*p) && pos + 3 < cap) out[pos++] = *p++;
            out[pos++] = ']';
        } else if (!strncmp(p, "__", 2)) {
            out[pos++] = '.';
            p += 2;
        } else {
            out[pos++] = *p++;
        }
    }
    if (is_post && pos + 2 < cap) out[pos++] = ')';
    out[pos] = '\0';
}

static int ce_parse_u128_base(const char *s, unsigned base, unsigned __int128 *out) {
    unsigned __int128 v = 0;
    int any = 0;
    while (*s) {
        unsigned d = 0;
        if (*s >= '0' && *s <= '9') d = (unsigned)(*s - '0');
        else if (base == 16 && *s >= 'a' && *s <= 'f') d = (unsigned)(*s - 'a' + 10);
        else if (base == 16 && *s >= 'A' && *s <= 'F') d = (unsigned)(*s - 'A' + 10);
        else break;
        if (d >= base) break;
        v = v * base + d;
        any = 1;
        s++;
    }
    if (out) *out = v;
    return any;
}

static void ce_fmt_u128(unsigned __int128 v, char *buf, size_t cap) {
    if (!cap) return;
    if (v == 0) { snprintf(buf, cap, "0"); return; }
    char tmp[48];
    int n = 0;
    while (v > 0 && n < 47) {
        tmp[n++] = (char)('0' + (unsigned)(v % 10u));
        v /= 10u;
    }
    size_t out_n = (size_t)n < cap - 1 ? (size_t)n : cap - 1;
    for (size_t i = 0; i < out_n; ++i) buf[i] = tmp[(size_t)n - 1u - i];
    buf[out_n] = '\0';
}

static void ce_fmt_int_bits(unsigned __int128 uv, int is_sgn, uint32_t w, char *buf, size_t cap) {
    if (w == 0) w = 64u;
    if (w < 128u) {
        unsigned __int128 mask = (((unsigned __int128)1) << w) - 1u;
        uv &= mask;
    }
    if (is_sgn && w > 0 && w <= 128u && ((uv >> (w - 1u)) & 1u)) {
        unsigned __int128 mag = (w == 128u) ? (0u - uv) : ((((unsigned __int128)1) << w) - uv);
        char mbuf[48];
        ce_fmt_u128(mag, mbuf, sizeof(mbuf));
        snprintf(buf, cap, "-%s", mbuf);
    } else {
        ce_fmt_u128(uv, buf, cap);
    }
}

static void ce_append_fmt(char *buf, size_t cap, size_t *pos, const char *fmt, ...) {
    if (!buf || !pos || cap == 0 || *pos >= cap - 1) return;
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(buf + *pos, cap - *pos, fmt, ap);
    va_end(ap);
    if (n <= 0) return;
    if ((size_t)n >= cap - *pos) *pos = cap - 1;
    else *pos += (size_t)n;
}

static int format_human_counterexample(const MirModule *mod, const char *func_name,
                                       const char *raw_ce, char *out, size_t cap) {
    if (!raw_ce || !*raw_ce || !cap) return 0;
    out[0] = '\0';
    const MirFunc *fn = (mod && func_name) ? mir_find_func(mod, func_name) : NULL;
    size_t pos = 0;
    uint32_t count = 0;
    const char *p = raw_ce;
    while ((p = strstr(p, "(define-fun ")) != NULL && pos + 32 < cap && count < 12) {
        p += 12;
        while (*p == ' ') p++;
        const char *ns = p;
        while (*p && *p != ' ' && *p != ')' && *p != '(') p++;
        size_t nlen = (size_t)(p - ns);
        if (nlen == 0 || nlen >= 128) continue;
        char sym[128];
        memcpy(sym, ns, nlen);
        sym[nlen] = '\0';
        const char *bare = !strncmp(sym, "v_", 2) ? sym + 2 : sym;
        if (ce_is_internal_sym(bare)) continue;
        while (*p == ' ') p++;
        if (strncmp(p, "()", 2) != 0) continue;
        p += 2;
        while (*p == ' ') p++;
        /* Skip sort token (balanced parens or bare word). */
        if (*p == '(') {
            if (!strncmp(p, "(Array", 6)) continue;
            int d = 0;
            while (*p) {
                if (*p == '(') d++;
                else if (*p == ')') { d--; if (d == 0) { p++; break; } }
                p++;
            }
        } else {
            while (*p && *p != ' ') p++;
        }
        while (*p == ' ') p++;
        char val[64] = "";
        if (!strncmp(p, "#x", 2)) {
            unsigned __int128 uv = 0;
            if (!ce_parse_u128_base(p + 2, 16, &uv)) continue;
            int is_sgn = 0; uint32_t w = 64;
            (void)ce_lookup_signed(mod, fn, bare, &is_sgn, &w);
            ce_fmt_int_bits(uv, is_sgn, w, val, sizeof(val));
        } else if (!strncmp(p, "#b", 2)) {
            unsigned __int128 uv = 0;
            if (!ce_parse_u128_base(p + 2, 2, &uv)) continue;
            int is_sgn = 0; uint32_t w = 64;
            (void)ce_lookup_signed(mod, fn, bare, &is_sgn, &w);
            ce_fmt_int_bits(uv, is_sgn, w, val, sizeof(val));
        } else if (!strncmp(p, "true", 4) && (p[4] == ' ' || p[4] == ')' || p[4] == '\0')) {
            snprintf(val, sizeof(val), "true");
        } else if (!strncmp(p, "false", 5) && (p[5] == ' ' || p[5] == ')' || p[5] == '\0')) {
            snprintf(val, sizeof(val), "false");
        } else if (*p == '(' && p[1] == '-' && p[2] == ' ') {
            unsigned __int128 uv = 0;
            if (!ce_parse_u128_base(p + 3, 10, &uv)) continue;
            char mbuf[48];
            ce_fmt_u128(uv, mbuf, sizeof(mbuf));
            snprintf(val, sizeof(val), "-%s", mbuf);
        } else if (isdigit((unsigned char)*p)) {
            unsigned __int128 uv = 0;
            if (!ce_parse_u128_base(p, 10, &uv)) continue;
            ce_fmt_u128(uv, val, sizeof(val));
        } else {
            continue;
        }
        char nice[160];
        ce_format_sym(sym, nice, sizeof(nice));
        ce_append_fmt(out, cap, &pos, "%s%s = %s", count ? ", " : "", nice, val);
        count++;
    }
    return count > 0;
}

static int try_replay_counterexample(const MirModule *mod, const char *func_name,
                                     const char *ce, char *out, size_t cap) {
    if (!mod || !func_name || !ce || !*ce || !out || !cap) return 0;
    const MirFunc *fn = mir_find_func(mod, func_name);
    if (!fn || fn->is_extern || !fn->block_count) return 0;
    unsigned __int128 *args = calloc(fn->param_count ? fn->param_count : 1u, sizeof(*args));
    if (!args) return 0;
    int rc = 0;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        const MirType *pt = fn->params[pi].type;
        if (!pt || fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) {
            free(args); return 0;
        }
        switch (pt->kind) {
        case MIR_TY_BOOL: case MIR_TY_CHAR:
        case MIR_TY_I8: case MIR_TY_U8:
        case MIR_TY_I16: case MIR_TY_U16:
        case MIR_TY_I32: case MIR_TY_U32:
        case MIR_TY_I64: case MIR_TY_U64:
        case MIR_TY_I128: case MIR_TY_U128:
            break;
        default:
            free(args); return 0;
        }
        if (!fn->params[pi].name) { free(args); return 0; }
        char needle[192];
        snprintf(needle, sizeof(needle), "(define-fun v_%s ", fn->params[pi].name);
        const char *hit = strstr(ce, needle);
        if (!hit) continue;
        const char *p = hit + strlen(needle);
        while (*p == ' ') p++;
        if (*p == '(') {
            int d = 0;
            while (*p) {
                if (*p == '(') d++;
                else if (*p == ')') { d--; if (d == 0) { p++; break; } }
                p++;
            }
        }
        while (*p == ' ') p++;
        if (*p == '(') {
            int d = 0;
            while (*p) {
                if (*p == '(') d++;
                else if (*p == ')') { d--; if (d == 0) { p++; break; } }
                p++;
            }
        } else {
            while (*p && *p != ' ') p++;
        }
        while (*p == ' ') p++;
        if (!strncmp(p, "#x", 2)) (void)ce_parse_u128_base(p + 2, 16, &args[pi]);
        else if (!strncmp(p, "#b", 2)) (void)ce_parse_u128_base(p + 2, 2, &args[pi]);
        else if (!strncmp(p, "true", 4)) args[pi] = 1u;
        else if (!strncmp(p, "false", 5)) args[pi] = 0u;
        else if (*p == '(' && p[1] == '-' && p[2] == ' ') {
            unsigned __int128 mag = 0;
            (void)ce_parse_u128_base(p + 3, 10, &mag);
            args[pi] = 0u - mag;
        } else if (isdigit((unsigned char)*p)) {
            (void)ce_parse_u128_base(p, 10, &args[pi]);
        }
        /* Sign-extend narrow signed parameters to 128 bits for mir_interp_call_u128. */
        if (pt->kind == MIR_TY_I8) args[pi] = (unsigned __int128)(__int128)(int8_t)args[pi];
        else if (pt->kind == MIR_TY_I16) args[pi] = (unsigned __int128)(__int128)(int16_t)args[pi];
        else if (pt->kind == MIR_TY_I32) args[pi] = (unsigned __int128)(__int128)(int32_t)args[pi];
        else if (pt->kind == MIR_TY_I64) args[pi] = (unsigned __int128)(__int128)(int64_t)args[pi];
    }
    unsigned __int128 rv = 0;
    char ierr[256] = "";
    WkyInterpStatus st = mir_interp_call_u128(mod, func_name, args, fn->param_count, 50000, &rv, ierr, sizeof(ierr));
    if (st == WKY_INTERP_ERROR || st == WKY_INTERP_STEP_LIMIT) { free(args); return 0; }
    char call_s[512];
    call_s[0] = '\0';
    size_t cp = 0;
    ce_append_fmt(call_s, sizeof(call_s), &cp, "%s(", func_name);
    for (uint32_t pi = 0; pi < fn->param_count && cp + 48 < sizeof(call_s); ++pi) {
        const MirType *pt = fn->params[pi].type;
        if (pt->kind == MIR_TY_BOOL) {
            ce_append_fmt(call_s, sizeof(call_s), &cp, "%s%s", pi ? ", " : "", args[pi] ? "true" : "false");
        } else {
            int is_sgn = (pt->kind == MIR_TY_I8 || pt->kind == MIR_TY_I16 ||
                          pt->kind == MIR_TY_I32 || pt->kind == MIR_TY_I64 || pt->kind == MIR_TY_I128);
            uint32_t w = (pt->kind == MIR_TY_I8 || pt->kind == MIR_TY_U8 || pt->kind == MIR_TY_CHAR) ? 8u
                       : (pt->kind == MIR_TY_I16 || pt->kind == MIR_TY_U16) ? 16u
                       : (pt->kind == MIR_TY_I32 || pt->kind == MIR_TY_U32) ? 32u
                       : (pt->kind == MIR_TY_I64 || pt->kind == MIR_TY_U64) ? 64u : 128u;
            char abuf[48];
            ce_fmt_int_bits(args[pi], is_sgn, w, abuf, sizeof(abuf));
            ce_append_fmt(call_s, sizeof(call_s), &cp, "%s%s", pi ? ", " : "", abuf);
        }
    }
    ce_append_fmt(call_s, sizeof(call_s), &cp, ")");
    if (st == WKY_INTERP_TRAP_OVERFLOW) {
        snprintf(out, cap, "replayed counterexample: %.460s overflows", call_s);
        rc = 1;
    } else if (st == WKY_INTERP_TRAP_DIV0) {
        snprintf(out, cap, "replayed counterexample: %.460s divides by zero", call_s);
        rc = 1;
    } else if (st == WKY_INTERP_TRAP_SHIFT) {
        snprintf(out, cap, "replayed counterexample: %.460s shifts out of range", call_s);
        rc = 1;
    } else if (st == WKY_INTERP_OK) {
        const MirType *rt = fn->ret_type;
        int rsgn = rt && (rt->kind == MIR_TY_I8 || rt->kind == MIR_TY_I16 ||
                          rt->kind == MIR_TY_I32 || rt->kind == MIR_TY_I64 || rt->kind == MIR_TY_I128);
        uint32_t rw = !rt ? 64u
                    : (rt->kind == MIR_TY_I8 || rt->kind == MIR_TY_U8 || rt->kind == MIR_TY_BOOL || rt->kind == MIR_TY_CHAR) ? 8u
                    : (rt->kind == MIR_TY_I16 || rt->kind == MIR_TY_U16) ? 16u
                    : (rt->kind == MIR_TY_I32 || rt->kind == MIR_TY_U32) ? 32u
                    : (rt->kind == MIR_TY_I64 || rt->kind == MIR_TY_U64) ? 64u : 128u;
        char rbuf[48];
        ce_fmt_int_bits(rv, rsgn, rw, rbuf, sizeof(rbuf));
        snprintf(out, cap, "replayed counterexample: %.420s -> %s", call_s, rbuf);
        rc = 2;
    }
    free(args);
    return rc;
}

void format_contract_error(char *err_buf, size_t err_cap,
                                  const MirModule *mod, const char *func_name,
                                  uint32_t line, uint32_t col,
                                  const char *desc, const char *ce, const char *hint) {
    if (!err_buf || !err_cap) return;
    err_buf[0] = '\0';
    const char *file = (mod && mod->source_file) ? mod->source_file
                     : (mod && mod->name ? mod->name : "<wky>");
    uint32_t uline = line;
    uint32_t ucol = resolve_diag_col(file, line, col);
    char *snippet = uline > 0 ? read_source_file_line(file, uline) : NULL;
    const char *trim_snip = snippet ? snippet : "";
    while (*trim_snip == ' ' || *trim_snip == '\t') trim_snip++;
    size_t pos = 0;
    if (uline > 0) {
        ce_append_fmt(err_buf, err_cap, &pos,
                      "%s:%u:%u: %s (line %u): %s",
                      file, uline, ucol, func_name, uline, desc);
    } else {
        ce_append_fmt(err_buf, err_cap, &pos,
                      "%s: %s: %s", file, func_name, desc);
    }
    if (ce && *ce && pos + 8 < err_cap) {
        char replay[512] = "";
        int rrc = try_replay_counterexample(mod, func_name, ce, replay, sizeof(replay));
        char human[512];
        int hok = format_human_counterexample(mod, func_name, ce, human, sizeof(human));
        if (rrc == 1 && hok) {
            ce_append_fmt(err_buf, err_cap, &pos,
                          " (%s; abstract solver model: %s)", replay, human);
        } else if (rrc == 1) {
            ce_append_fmt(err_buf, err_cap, &pos, " (%s)", replay);
        } else if (rrc == 2 && hok) {
            ce_append_fmt(err_buf, err_cap, &pos,
                          " (%s; abstract solver model: %s)", replay, human);
        } else if (hok) {
            ce_append_fmt(err_buf, err_cap, &pos,
                          " (counterexample, abstract solver model: %s)", human);
        } else {
            ce_append_fmt(err_buf, err_cap, &pos,
                          " (counterexample, abstract solver model — not replayed: %s)", ce);
        }
    }
    if (trim_snip[0] && pos + 16 < err_cap)
        ce_append_fmt(err_buf, err_cap, &pos, "\n  | %s", trim_snip);
    if (hint && *hint && pos + 16 < err_cap)
        ce_append_fmt(err_buf, err_cap, &pos, "\n  hint: %s", hint);
    free(snippet);
}

int bv_int_sort(const MirType *t, DxSort *out) {
    return dx_sort_from_mir_type(t, 0, out) &&
           (out->kind == DX_SORT_BV || out->kind == DX_SORT_BOOL || out->kind == DX_SORT_INT);
}

int contract_val_sort(const MirType *t, DxSort *out) {
    return dx_sort_from_mir_type(t, 0, out) &&
           (out->kind == DX_SORT_BV || out->kind == DX_SORT_BOOL ||
            out->kind == DX_SORT_INT || out->kind == DX_SORT_FLOAT);
}

int is_bv_scalar(DxSort s) {
    return s.kind == DX_SORT_BV;
}

const char *coerce_sym_bv(Arena *arena, SymVal sv, DxSort target) {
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

const char *bv_msb(Arena *arena, const char *e, uint32_t w) {
    return fmt_arena(arena, "((_ extract %u %u) %s)", w - 1, w - 1, e);
}

const char *bv_min_signed(Arena *arena, uint32_t w) {
    if (w == 128u) return arena_strdup(arena, "(_ bv170141183460469231731687303715884105728 128)");
    uint64_t val = (w == 64) ? (1ULL << 63) : (1ULL << (w - 1));
    return fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)val, w);
}

const char *bv_all_ones(Arena *arena, uint32_t w) {
    if (w == 128u) return arena_strdup(arena, "(_ bv340282366920938463463374607431768211455 128)");
    uint64_t val = (w == 64) ? UINT64_MAX : ((1ULL << w) - 1ULL);
    return fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)val, w);
}

/* =========================================================================
 * Dominator-Based Natural Loop Discovery (Nested Inductive & Counted Loops)
 * ========================================================================= */

int find_loop_by_hdr(const NaturalLoop *loops, uint32_t loop_cnt, uint32_t hdr) {
    for (uint32_t i = 0; i < loop_cnt; ++i)
        if (loops[i].hdr_bb == hdr) return (int)i;
    return -1;
}

int find_backedge_loop(const NaturalLoop *loops, uint32_t loop_cnt,
                              uint32_t src, uint32_t dst) {
    for (uint32_t i = 0; i < loop_cnt; ++i) {
        if (loops[i].hdr_bb == dst && loops[i].in_loop[src]) return (int)i;
    }
    return -1;
}

int dfs_topo_skip(const MirFunc *fn, uint32_t bb, unsigned char *color,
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

int inst_writes_local(const MirInst *in, uint32_t lid) {
    if (in->dst_local == lid &&
        in->op != MIR_OP_END_LOAN && in->op != MIR_OP_END_SCOPE &&
        in->op != MIR_OP_LOOP_INDEX && in->op != MIR_OP_VEC_PUSH)
        return 1;
    if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT ||
         in->op == MIR_OP_GLOBAL_STORE || in->op == MIR_OP_ATOMIC_STORE ||
         in->op == MIR_OP_ATOMIC_CAS || in->op == MIR_OP_ATOMIC_RMW ||
         in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE ||
         in->op == MIR_OP_VEC_EDIT) &&
        in->has_dst_path && in->dst_path.root_local == lid)
        return 1;
    if (in->op == MIR_OP_ATOMIC_CAS && in->cas_has_expected_out &&
        in->has_src_path && in->src_path.root_local == lid)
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

static int cc_type_has_mut_view(const MirType *t, int depth) {
    if (!t || depth > 16) return 0;
    if ((t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_VIEW_SLICE || t->kind == MIR_TY_STRIDE) &&
        t->access == MIR_ORIGIN_MUT) return 1;
    if (t->kind == MIR_TY_OPTION) return cc_type_has_mut_view(t->inner, depth + 1);
    if (t->kind == MIR_TY_RESULT)
        return cc_type_has_mut_view(t->inner, depth + 1) || cc_type_has_mut_view(t->error, depth + 1);
    return 0;
}

static int path_uses_range_view(const MirModule *mod, const MirFunc *fn,
                                 MirPath path, uint32_t prefixes) {
    for (uint32_t i = 0; i < prefixes; ++i) {
        path.proj_count = i;
        const MirType *type = mir_resolve_path_type(mod, fn, &path);
        if (type && (type->kind == MIR_TY_VIEW_SLICE || type->kind == MIR_TY_STRIDE)) return 1;
        if (type && type->kind == MIR_TY_VIEW_REF && type->access == MIR_ORIGIN_MUT &&
            !(i == 0 && path.root_local < fn->local_count &&
              fn->locals[path.root_local].is_param &&
              fn->locals[path.root_local].param_mode == MIR_MODE_MUT))
            return 1;
    }
    return 0;
}

int inst_may_write_borrowed_range(const MirModule *mod, const MirFunc *fn, const MirInst *in) {
    if (in->op == MIR_OP_SLICE_COPY || in->op == MIR_OP_SLICE_FILL || in->op == MIR_OP_SLICE_SORT ||
        in->op == MIR_OP_VEC_EDIT) return 1;
    if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) && in->has_dst_path)
        return path_uses_range_view(mod, fn, in->dst_path, in->dst_path.proj_count);
    if (in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT) {
        const MirFunc *callee = (in->op == MIR_OP_CALL && in->callee_name) ? mir_find_func(mod, in->callee_name) : NULL;
        if (callee && cc_type_has_mut_view(callee->ret_type, 0)) return 1;
        for (uint32_t i = 0; i < in->arg_count; ++i) {
            const MirCallArg *arg = &in->args[i];
            int mut_param = (arg->mode == MIR_MODE_MUT || arg->mode == MIR_MODE_OUT) ||
                (callee && i < callee->param_count &&
                 (callee->params[i].mode == MIR_MODE_MUT || callee->params[i].mode == MIR_MODE_OUT));
            if (mut_param && path_uses_range_view(mod, fn, arg->path, arg->path.proj_count + 1)) return 1;
            const MirType *aty = mir_resolve_path_type(mod, fn, &arg->path);
            if (aty && (aty->kind == MIR_TY_VIEW_SLICE || aty->kind == MIR_TY_STRIDE ||
                        aty->kind == MIR_TY_VIEW_REF) &&
                aty->access == MIR_ORIGIN_MUT) return 1;
        }
    }
    return 0;
}

void record_inst_mod_locals(const MirFunc *fn, const MirInst *in, unsigned char *mod) {
    uint32_t lc = fn->local_count;
    if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
        in->op != MIR_OP_END_LOAN && in->op != MIR_OP_END_SCOPE &&
        in->op != MIR_OP_LOOP_INDEX)
        mod[in->dst_local] = 1;
    if (in->has_dst_path && in->dst_path.root_local < lc &&
        (in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT ||
         in->op == MIR_OP_GLOBAL_STORE || in->op == MIR_OP_ATOMIC_STORE ||
         in->op == MIR_OP_ATOMIC_CAS || in->op == MIR_OP_ATOMIC_RMW ||
         in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE ||
         in->op == MIR_OP_VEC_EDIT))
        mod[in->dst_path.root_local] = 1;
    if (in->op == MIR_OP_ATOMIC_CAS && in->cas_has_expected_out &&
        in->has_src_path && in->src_path.root_local < lc)
        mod[in->src_path.root_local] = 1;
    if (in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT) {
        for (uint32_t a = 0; a < in->arg_count; ++a) {
            if ((in->args[a].mode == MIR_MODE_MUT || in->args[a].mode == MIR_MODE_OUT) &&
                in->args[a].path.root_local < lc)
                mod[in->args[a].path.root_local] = 1;
        }
    }
}

