#include "still/mir.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int check_path_bounds(const MirFunc *fn, const MirPath *p, uint32_t line,
                             const char *what, MirDiagList *diags) {
    if (p->root_local >= fn->local_count) {
        char msg[256];
        snprintf(msg, sizeof(msg), "%s references out-of-range local _%u", what, p->root_local);
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, line, fn->name, msg, NULL);
        return 0;
    }
    return 1;
}

typedef struct {
    const MirFunc **items;
    const MirFunc *inline_buf[256];
    uint32_t count;
    uint32_t cap;
    int heap_owned;
} TaintVisited;

static int taint_visited_add(TaintVisited *v, const MirFunc *fn) {
    for (uint32_t i = 0; i < v->count; ++i)
        if (v->items[i] == fn) return 0;
    if (v->count == v->cap) {
        uint32_t new_cap = v->cap * 2;
        const MirFunc **next = NULL;
        if (v->heap_owned) {
            next = realloc(v->items, sizeof(*next) * new_cap);
        } else {
            next = malloc(sizeof(*next) * new_cap);
            if (next) memcpy(next, v->items, sizeof(*next) * v->count);
        }
        if (!next) return 0; /* Out of memory: do not recurse infinitely. */
        v->items = next;
        v->cap = new_cap;
        v->heap_owned = 1;
    }
    v->items[v->count++] = fn;
    return 1;
}

static uint32_t taint_dfs(const MirModule *m, const MirFunc *fn, TaintVisited *visited) {
    if (!fn || !taint_visited_add(visited, fn)) return 0;
    uint32_t t = 0;
    if (fn->assurance.is_draft) t |= WKY_TAINT_DRAFT;
    if (fn->assurance.has_unverified_ffi || fn->is_extern) t |= WKY_TAINT_UNVERIFIED_FFI;
    if (fn->assurance.has_unsafe || fn->is_unsafe) t |= WKY_TAINT_UNSAFE;
    if (fn->assurance.is_abort_on_oom) t |= WKY_TAINT_ABORT_ON_OOM;
    if (!m) return t;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                if (callee) t |= taint_dfs(m, callee, visited);
            }
        }
    }
    return t;
}

uint32_t mir_func_taint_mask(const MirModule *m, const MirFunc *fn) {
    TaintVisited visited;
    visited.items = visited.inline_buf;
    visited.count = 0;
    visited.cap = 256;
    visited.heap_owned = 0;
    uint32_t t = taint_dfs(m, fn, &visited);
    if (visited.heap_owned) free(visited.items);
    return t;
}

static uint32_t effect_dfs(const MirModule *m, const MirFunc *fn, TaintVisited *visited) {
    if (!fn || !taint_visited_add(visited, fn)) return 0;
    uint32_t e = (fn->is_extern || fn->assurance.has_explicit_effects || fn->assurance.is_boundary)
                     ? fn->assurance.effect_mask
                     : 0u;
    if (!m) return e;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_ALLOC || in->op == MIR_OP_VEC_NEW || in->op == MIR_OP_VEC_PUSH)
                e |= WKY_EFF_ALLOC;
            else if (in->op == MIR_OP_SEND || in->op == MIR_OP_LOCK_ACQUIRE ||
                     in->op == MIR_OP_LOCK_RELEASE || in->op == MIR_OP_ATOMIC_LOAD ||
                     in->op == MIR_OP_ATOMIC_STORE || in->op == MIR_OP_ATOMIC_CAS)
                e |= WKY_EFF_SYNC;
            else if (in->op == MIR_OP_GLOBAL_STORE)
                e |= WKY_EFF_FFI;
            else if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                if (callee) e |= effect_dfs(m, callee, visited);
            }
        }
    }
    return e;
}

uint32_t mir_func_effect_mask(const MirModule *m, const MirFunc *fn) {
    TaintVisited visited;
    visited.items = visited.inline_buf;
    visited.count = 0;
    visited.cap = 256;
    visited.heap_owned = 0;
    uint32_t e = effect_dfs(m, fn, &visited);
    if (visited.heap_owned) free(visited.items);
    return e;
}

static int type_has_mut_view(const MirModule *m, const MirType *t, uint32_t depth) {
    if (!t || depth > 32) return 0;
    if ((t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_VIEW_SLICE) &&
        t->access == MIR_ORIGIN_MUT)
        return 1;
    if (t->kind == MIR_TY_VEC || t->kind == MIR_TY_ARRAY || t->kind == MIR_TY_OPTION ||
        t->kind == MIR_TY_HEAP || t->kind == MIR_TY_OWNER ||
        t->kind == MIR_TY_SHARED || t->kind == MIR_TY_ATOMIC_SHARED)
        return type_has_mut_view(m, t->inner, depth + 1);
    if (t->kind == MIR_TY_RESULT)
        return type_has_mut_view(m, t->inner, depth + 1) ||
               type_has_mut_view(m, t->error, depth + 1);
    return 0;
}

static int type_has_secret(const MirType *t, uint32_t depth) {
    if (!t || depth > 32) return 0;
    if (t->is_secret) return 1;
    return type_has_secret(t->inner, depth + 1) || type_has_secret(t->error, depth + 1);
}

static int check_struct_laws(const MirModule *m, MirDiagList *diags) {
    uint32_t before = diags ? diags->count : 0;
    for (const MirStruct *s = m->structs; s; s = s->next) {
        for (uint32_t i = 0; i < s->field_count; ++i) {
            const MirType *ft = s->fields[i].type;
            /* Read-only view law: forbid mut borrows stored inside `view struct`s. */
            if (s->is_view && type_has_mut_view(m, ft, 0)) {
                mir_diag_add(diags, MIR_ERR_ORIGIN_BOUNDARY, 0, s->name,
                             "view struct cannot contain `mut` borrowed fields (views are strictly read-only)",
                             "store immutable slices/refs or indices instead");
            }
            /* Secret ABI segregation: forbid mixing Secret<T> inside public / @c_layout structs. */
            if (s->is_c_layout && type_has_secret(ft, 0)) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, 0, s->name,
                             "Secret<T> fields cannot be mixed into @c_layout public ABI structs",
                             "segregate secret state into a dedicated private struct");
            }
        }
    }
    return (diags ? diags->count : 0) == before;
}

static uint64_t mir_type_est_bytes(const MirModule *m, const MirType *t, int depth) {
    if (!t || depth > 16) return 8;
    switch (t->kind) {
    case MIR_TY_VOID: return 0;
    case MIR_TY_BOOL: case MIR_TY_CHAR: case MIR_TY_I8: case MIR_TY_U8: return 1;
    case MIR_TY_I16: case MIR_TY_U16: return 2;
    case MIR_TY_I32: case MIR_TY_U32: case MIR_TY_F32: case MIR_TY_ENUM: case MIR_TY_FAULT: return 4;
    case MIR_TY_I64: case MIR_TY_U64: case MIR_TY_F64:
    case MIR_TY_OWNER: case MIR_TY_HEAP: case MIR_TY_SHARED: case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_VIEW_REF: case MIR_TY_RAW_PTR: case MIR_TY_CALLBACK: return 8;
    case MIR_TY_VIEW_SLICE: return 16;
    case MIR_TY_VEC: return 24;
    case MIR_TY_ARRAY: return t->array_len * mir_type_est_bytes(m, t->inner, depth + 1);
    case MIR_TY_STRUCT: {
        const MirStruct *s = t->name ? mir_find_struct(m, t->name) : NULL;
        if (!s || s->field_count == 0) return 8;
        uint64_t sum = 0;
        for (uint32_t i = 0; i < s->field_count; ++i)
            sum += mir_type_est_bytes(m, s->fields[i].type, depth + 1);
        return sum ? sum : 8;
    }
    default: return 8;
    }
}

static int check_structure(const MirModule *m, const MirFunc *fn, MirDiagList *diags) {
    uint32_t before = diags ? diags->count : 0;
    /* --strict-cert anti-gaming & expiration checks (transitive over call graph!). */
    if (m->today_iso && fn->assurance.experiment_expires &&
        strcmp(m->today_iso, fn->assurance.experiment_expires) > 0) {
        char msg[256];
        snprintf(msg, sizeof(msg),
                 "@experiment expired on %s (today is %s)",
                 fn->assurance.experiment_expires, m->today_iso);
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name, msg,
                     "remove the expired experiment or promote it to a verified boundary");
    }
    if (m->strict_cert) {
        uint32_t taint = mir_func_taint_mask(m, fn);
        if (taint & WKY_TAINT_DRAFT) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "`--strict-cert` rejects @draft (directly or transitively)",
                         "remove @draft or isolate in an unshipped experiment package");
        }
        if (taint & WKY_TAINT_UNSAFE) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "`--strict-cert` rejects `unsafe` (directly or transitively)",
                         "audit and wrap unsafe kernels behind a verified boundary allowlist");
        }
        if (taint & WKY_TAINT_UNVERIFIED_FFI) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "`--strict-cert` rejects unverified FFI / extern calls (directly or transitively)",
                         "replace with pure Whisky or allowlist in ffi-trust.toml");
        }
        if (taint & WKY_TAINT_ABORT_ON_OOM) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "`--strict-cert` rejects @abort_on_oom (directly or transitively)",
                         "use fallible allocation returning Fault<Oom>");
        }
        if (fn->assurance.is_boundary && fn->assurance.has_unsafe) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "@boundary cannot be marked unsafe under --strict-cert", NULL);
        }
    }
    /* Transitive @effects check: @boundary cannot call helpers with undeclared effects. */
    if (fn->assurance.is_boundary) {
        uint32_t teff = mir_func_effect_mask(m, fn);
        uint32_t undecl = teff & ~fn->assurance.effect_mask;
        if (undecl != 0) {
            char msg[256];
            snprintf(msg, sizeof(msg),
                     "@boundary declares @effects(0x%x) but transitively performs undeclared effects (0x%x)",
                     fn->assurance.effect_mask, teff);
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name, msg,
                         "declare the required effects on @boundary or remove the effectful call");
        }
    }
    /* Transitive @noalloc enforcement: direct or transitive heap allocation is strictly forbidden. */
    if (fn->assurance.is_noalloc && (mir_func_effect_mask(m, fn) & WKY_EFF_ALLOC) != 0) {
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                     "`@noalloc` function directly or transitively allocates heap memory",
                     "remove heap allocations or drop @noalloc");
    }
    for (uint32_t i = 0; i < fn->from_dep_count; ++i) {
        if (fn->from_deps[i].param_index >= fn->param_count) {
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, fn->line, fn->name,
                         "`from(...)` references out-of-range parameter index", NULL);
        }
    }
    for (uint32_t i = 0; i < fn->holds_dep_count; ++i) {
        const MirHoldsDep *hd = &fn->holds_deps[i];
        if (hd->dst_param >= fn->param_count || hd->src_param >= fn->param_count) {
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, fn->line, fn->name,
                         "`holds(...)` references out-of-range parameter index", NULL);
        } else if (fn->params[hd->dst_param].mode != MIR_MODE_MUT) {
            mir_diag_add(diags, MIR_ERR_ORIGIN_BOUNDARY, fn->line, fn->name,
                         "`holds(...)` destination parameter must use `mut` mode", NULL);
        }
    }
    if (!fn->is_extern && fn->block_count == 0) {
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, fn->line, fn->name,
                     "non-extern function has no basic blocks", NULL);
        return 0;
    }
    for (uint32_t i = 0; i < fn->local_count; ++i) {
        const MirType *lt = fn->locals[i].type;
        if (!lt) {
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, (uint32_t)fn->locals[i].decl_line, fn->name,
                         "local has NULL type", NULL);
        } else if (!fn->is_unsafe && lt->kind == MIR_TY_RAW_PTR) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, (uint32_t)fn->locals[i].decl_line, fn->name,
                         "raw pointer type is forbidden outside `unsafe` functions", NULL);
        } else if (lt->kind == MIR_TY_VEC && type_has_mut_view(m, lt->inner, 0)) {
            mir_diag_add(diags, MIR_ERR_ORIGIN_BOUNDARY, (uint32_t)fn->locals[i].decl_line, fn->name,
                         "Vec<mut Elem> is forbidden; `view` containers are strictly read-only",
                         "store indices or use `with (mut v[i] as e)` / `v.pair(i, j)`");
        } else if (lt->kind == MIR_TY_HEAP && lt->inner && !mir_type_is_copy(m, lt->inner)) {
            mir_diag_add(diags, MIR_ERR_OWNERSHIP, (uint32_t)fn->locals[i].decl_line, fn->name,
                         "Heap<T> is strictly for boxing plain copyable values; use `unique struct` for owned aggregates",
                         NULL);
        }
    }
    uint64_t space_const_bytes = 0;
    int space_const_ov = 0;
    int space_has_dyn_alloc = 0;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_ALLOC) {
                if (in->has_src_path) {
                    space_has_dyn_alloc = 1;
                } else {
                    const MirType *dmt = (in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count)
                                             ? fn->locals[in->dst_local].type : NULL;
                    uint64_t esz = (dmt && dmt->inner) ? mir_type_est_bytes(m, dmt->inner, 0) : 1;
                    uint64_t cnt = in->int_imm > 0 ? (uint64_t)in->int_imm : 1;
                    if (esz > 0 && cnt > UINT64_MAX / esz) space_const_ov = 1;
                    else {
                        uint64_t b = cnt * esz;
                        if (space_const_bytes > UINT64_MAX - b) space_const_ov = 1;
                        else space_const_bytes += b;
                    }
                }
            }
            if (fn->assurance.is_noalloc &&
                (in->op == MIR_OP_ALLOC || in->op == MIR_OP_VEC_NEW || in->op == MIR_OP_VEC_PUSH)) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                             "`@noalloc` function cannot allocate heap memory",
                             "remove heap allocation or drop @noalloc");
            }
            if (in->dst_local != MIR_NO_LOCAL && in->dst_local >= fn->local_count) {
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                             "instruction dst_local out of range", NULL);
            }
            if (in->has_dst_path) check_path_bounds(fn, &in->dst_path, in->line, "dst_path", diags);
            if (in->has_src_path) check_path_bounds(fn, &in->src_path, in->line, "src_path", diags);
            if (in->has_src2_path) check_path_bounds(fn, &in->src2_path, in->line, "src2_path", diags);
            for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                check_path_bounds(fn, &in->args[ai].path, in->line, "call arg", diags);
                for (uint32_t ci = 0; ci < in->args[ai].capture_root_count; ++ci) {
                    if (in->args[ai].capture_roots[ci] >= fn->local_count) {
                        mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                                     "callback capture root out of range", NULL);
                    }
                }
            }
            /* Hygiene: ghost data must not feed runtime stores, sends, or globals. */
            if ((in->op == MIR_OP_STORE || in->op == MIR_OP_GLOBAL_STORE || in->op == MIR_OP_SEND) &&
                in->has_src_path && in->src_path.root_local < fn->local_count &&
                fn->locals[in->src_path.root_local].is_ghost) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                             "ghost value cannot flow into runtime memory, globals, or channels", NULL);
            }
            /* Hygiene: Fault<K> constructor is reserved for trusted runtime shims. */
            if (in->op == MIR_OP_FAULT_CREATE &&
                strncmp(fn->name, "__wky_runtime_", 14) != 0) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                             "Fault<K> cannot be forged outside the trusted runtime micro-shim", NULL);
            }
            /* Hygiene: @effects(pure) cannot perform sends, locks, atomics, or global stores. */
            if (fn->assurance.is_pure &&
                (in->op == MIR_OP_SEND || in->op == MIR_OP_GLOBAL_STORE ||
                 in->op == MIR_OP_LOCK_ACQUIRE || in->op == MIR_OP_LOCK_RELEASE ||
                 in->op == MIR_OP_ATOMIC_LOAD || in->op == MIR_OP_ATOMIC_STORE ||
                 in->op == MIR_OP_ATOMIC_CAS)) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                             "`@pure` function cannot perform thread sends, locks, atomics, or global writes",
                             "declare @effects(sync) on concurrent boundaries");
            }
            /* Hygiene: @fallible_alloc rejects trapping `own(n)` (require `try_own`). */
            if (fn->assurance.is_fallible_alloc && in->op == MIR_OP_ALLOC &&
                in->callee_name && !strcmp(in->callee_name, "own")) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                             "trapping `own(n)` is forbidden under @fallible_alloc",
                             "use `try_own(n)` returning Fault<Oom> or opt out with @abort_on_oom");
            }
            /* Hygiene: @effects(pure) @boundary (or --strict-cert @pure) cannot allocate. */
            if (fn->assurance.is_pure && (fn->assurance.is_boundary || m->strict_cert) &&
                (in->op == MIR_OP_ALLOC || in->op == MIR_OP_VEC_NEW || in->op == MIR_OP_VEC_PUSH)) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                             "`@effects(pure)` boundary cannot allocate heap memory",
                             "declare @effects(alloc) or avoid heap allocation");
            }
        }
        const MirTerm *t = &blk->term;
        if (t->kind == MIR_TERM_NONE) {
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, fn->line, fn->name,
                         "basic block is missing terminator", NULL);
        } else if (t->kind == MIR_TERM_BR && t->target >= fn->block_count) {
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, t->line, fn->name,
                         "branch target block out of range", NULL);
        } else if (t->kind == MIR_TERM_COND_BR &&
                   (t->cond_local >= fn->local_count ||
                    t->target >= fn->block_count ||
                    t->else_target >= fn->block_count)) {
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, t->line, fn->name,
                         "conditional branch references invalid local or block", NULL);
        } else if ((t->kind == MIR_TERM_RET || t->kind == MIR_TERM_FAULT_RET) && t->has_ret_path) {
            check_path_bounds(fn, &t->ret_path, t->line, "ret_path", diags);
            if (t->kind == MIR_TERM_RET && t->ret_path.root_local < fn->local_count &&
                fn->locals[t->ret_path.root_local].is_ghost &&
                fn->ret_type && fn->ret_type->kind != MIR_TY_MATH_INT &&
                fn->ret_type->kind != MIR_TY_MATH_REAL) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, t->line, fn->name,
                             "ghost value cannot be returned as a runtime value", NULL);
            }
        }
    }
    /* Static @space(c1, c2, c0) enforcement against constant MIR_OP_ALLOC bytes:
     * heap_bytes <= c1 * logical_size + c2 * T_max + c0.
     * When logical_size is absent/0 (scalar-only params) or c1 == 0, static allocations
     * MUST NOT exceed c0 bytes! */
    if (fn->assurance.has_space_bounds) {
        int has_logical_input = (fn->assurance.logical_size_fn != NULL);
        for (uint32_t pi = 0; pi < fn->param_count && !has_logical_input; ++pi) {
            MirTypeKind k = fn->params[pi].type ? fn->params[pi].type->kind : MIR_TY_VOID;
            if (k == MIR_TY_VIEW_SLICE || k == MIR_TY_VEC || k == MIR_TY_OWNER ||
                k == MIR_TY_HEAP || k == MIR_TY_ARRAY || k == MIR_TY_STRUCT)
                has_logical_input = 1;
        }
        int non_concurrent = ((fn->assurance.effect_mask & WKY_EFF_SYNC) == 0);
        if ((!has_logical_input || fn->assurance.space_c1 == 0) &&
            (non_concurrent || fn->assurance.space_c2 == 0)) {
            if (space_const_ov || space_const_bytes > fn->assurance.space_c0) {
                char msg[256];
                snprintf(msg, sizeof(msg),
                         "@space(%llu, %llu, %llu) violated: static heap allocations total %llu bytes > c0=%llu",
                         (unsigned long long)fn->assurance.space_c1,
                         (unsigned long long)fn->assurance.space_c2,
                         (unsigned long long)fn->assurance.space_c0,
                         (unsigned long long)space_const_bytes,
                         (unsigned long long)fn->assurance.space_c0);
                mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name, msg,
                             "reduce heap allocation size/count to stay within @space(c1, c2, c0)");
            }
            if (space_has_dyn_alloc && fn->assurance.space_c1 == 0) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                             "@space(0, _, c0) forbids dynamic runtime-sized heap allocation",
                             "use constant-bounded allocation <= c0 or declare a non-zero linear coefficient");
            }
        }
    }
    (void)m;
    return (diags ? diags->count : 0) == before;
}

int mir_verify_func(const MirModule *m, const MirFunc *fn, MirDiagList *diags) {
    if (!check_structure(m, fn, diags)) return 0;
    if (fn->is_extern) return 1;
    int ok_own = mir_check_ownership(m, fn, diags);
    int ok_org = mir_check_origins(m, fn, diags);
    return ok_own && ok_org;
}

int mir_verify_module(const MirModule *m, MirDiagList *diags) {
    int ok = check_struct_laws(m, diags);
    for (MirFunc *fn = m->funcs; fn; fn = fn->next) {
        if (!mir_verify_func(m, fn, diags)) ok = 0;
    }
    return ok;
}
