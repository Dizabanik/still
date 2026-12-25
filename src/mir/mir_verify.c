#include "still/mir.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int mir_type_is_scalar(const MirType *t) {
    if (!t) return 0;
    switch (t->kind) {
    case MIR_TY_BOOL:
    case MIR_TY_CHAR:
    case MIR_TY_I8:  case MIR_TY_I16: case MIR_TY_I32: case MIR_TY_I64:
    case MIR_TY_U8:  case MIR_TY_U16: case MIR_TY_U32: case MIR_TY_U64:
    case MIR_TY_F16: case MIR_TY_BF16:
    case MIR_TY_F32: case MIR_TY_F64:
    case MIR_TY_ENUM:
        return 1;
    default:
        return 0;
    }
}

const MirType *mir_resolve_path_type(const MirModule *m, const MirFunc *fn, const MirPath *p) {
    if (!p || p->root_local >= fn->local_count) return NULL;
    const MirType *ty = fn->locals[p->root_local].type;
    for (uint32_t i = 0; i < p->proj_count && ty; ++i) {
        const MirProj *pr = &p->projs[i];
        if (pr->kind == MIR_PROJ_FIELD) {
            while (ty && (ty->kind == MIR_TY_VIEW_REF || ty->kind == MIR_TY_OWNER ||
                          ty->kind == MIR_TY_HEAP || ty->kind == MIR_TY_RAW_PTR))
                ty = ty->inner;
            if (ty && ty->kind == MIR_TY_STRUCT && ty->name) {
                const MirStruct *s = mir_find_struct(m, ty->name);
                ty = (s && pr->field_index < s->field_count) ? s->fields[pr->field_index].type : NULL;
            } else {
                ty = NULL;
            }
        } else if (pr->kind == MIR_PROJ_INDEX) {
            if (ty->kind == MIR_TY_VIEW_REF) ty = ty->inner;
            if (ty) ty = ty->inner;
        } else if (pr->kind == MIR_PROJ_DEREF) {
            ty = ty->inner;
        }
    }
    return ty;
}

int mir_func_may_drop_struct(const MirModule *m, const MirFunc *fn, const MirStruct *s) {
    for (uint32_t i = 0; i < fn->local_count; ++i) {
        const MirLocal *local = &fn->locals[i];
        if (!local->is_global && (!local->is_param || local->param_mode == MIR_MODE_TAKE) &&
            mir_type_drops_struct(m, local->type, s)) return 1;
    }
    for (uint32_t b = 0; b < fn->block_count; ++b) {
        const MirBlock *block = &fn->blocks[b];
        for (uint32_t i = 0; i < block->inst_count; ++i) {
            const MirInst *in = &block->insts[i];
            const MirPath *path = NULL;
            if ((in->op == MIR_OP_DROP || in->op == MIR_OP_FREE) && in->has_src_path) path = &in->src_path;
            if ((in->op == MIR_OP_REINIT || in->op == MIR_OP_GLOBAL_STORE) && in->has_dst_path) path = &in->dst_path;
            if (path && mir_type_drops_struct(m, mir_resolve_path_type(m, fn, path), s)) return 1;
        }
    }
    return 0;
}

static int has_untracked_cleanup_storage(const MirModule *m, const MirType *type, unsigned depth) {
    if (!type || depth > 64) return 0;
    switch (type->kind) {
    case MIR_TY_OWNER: case MIR_TY_HEAP: case MIR_TY_SHARED: case MIR_TY_ATOMIC_SHARED:
        return mir_type_has_destructor(m, type->inner) || has_untracked_cleanup_storage(m, type->inner, depth + 1);
    case MIR_TY_ARRAY: case MIR_TY_VEC: case MIR_TY_OPTION:
        return has_untracked_cleanup_storage(m, type->inner, depth + 1);
    case MIR_TY_RESULT:
        return has_untracked_cleanup_storage(m, type->inner, depth + 1) ||
               has_untracked_cleanup_storage(m, type->error, depth + 1);
    default:
        /* Struct fields and enum payloads are checked at their declarations. */
        return 0;
    }
}

static void check_cleanup_storage(const MirModule *m, const MirType *type, uint32_t line,
                                  const char *name, MirDiagList *diags) {
    if (has_untracked_cleanup_storage(m, type, 0))
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, line, name,
                     "this storage cannot track destruction of its elements", "use vec(T) or an inline array");
}

static void check_cleanup_partial_move(const MirModule *m, const MirFunc *fn, const MirPath *path,
                                       uint32_t line, MirDiagList *diags) {
    if (!mir_type_contains_owner(m, mir_resolve_path_type(m, fn, path))) return;
    MirPath prefix = *path;
    for (uint32_t i = 0; i < path->proj_count; ++i) {
        prefix.proj_count = i;
        const MirType *type = mir_resolve_path_type(m, fn, &prefix);
        while (type && (type->kind == MIR_TY_VIEW_REF || type->kind == MIR_TY_RAW_PTR)) type = type->inner;
        const MirStruct *s = type && type->kind == MIR_TY_STRUCT ? mir_find_struct(m, type->name) : NULL;
        if (s && s->destructor) {
            mir_diag_add(diags, MIR_ERR_OWNERSHIP, line, fn->name,
                         "cannot move an owned field out of a struct with a destructor", NULL);
            return;
        }
    }
}

static int check_path_bounds(const MirModule *m, const MirFunc *fn, const MirPath *p, uint32_t line,
                             const char *what, MirDiagList *diags) {
    if (p->root_local >= fn->local_count) {
        char msg[256];
        snprintf(msg, sizeof(msg), "%s references out-of-range local _%u", what, p->root_local);
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, line, fn->name, msg, NULL);
        return 0;
    }
    /* Compile-time constant bounds check on fixed-size arrays (`[N]T`). */
    const MirType *ty = fn->locals[p->root_local].type;
    for (uint32_t i = 0; i < p->proj_count && ty; ++i) {
        const MirProj *pr = &p->projs[i];
        if (pr->kind == MIR_PROJ_FIELD) {
            if (ty->kind == MIR_TY_VIEW_REF || ty->kind == MIR_TY_OWNER) ty = ty->inner;
            if (ty && ty->kind == MIR_TY_STRUCT && ty->name) {
                const MirStruct *s = mir_find_struct(m, ty->name);
                ty = (s && pr->field_index < s->field_count) ? s->fields[pr->field_index].type : NULL;
            } else {
                ty = NULL;
            }
        } else if (pr->kind == MIR_PROJ_DEREF) {
            ty = ty->inner;
        } else if (pr->kind == MIR_PROJ_INDEX) {
            if (ty->kind == MIR_TY_VIEW_REF && ty->inner) ty = ty->inner;
            if (ty->kind == MIR_TY_ARRAY && pr->index_expr.kind == MIR_SYM_CONST) {
                if (pr->index_expr.value < 0 || (uint64_t)pr->index_expr.value >= ty->array_len) {
                    char msg[256];
                    snprintf(msg, sizeof(msg),
                             "constant array index %lld out of bounds for fixed array of length %llu",
                             (long long)pr->index_expr.value, (unsigned long long)ty->array_len);
                    mir_diag_add(diags, MIR_ERR_HYGIENE, line, fn->name, msg,
                                 "array index must satisfy 0 <= index < length");
                    return 0;
                }
            }
            ty = ty->inner;
        }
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
    for (const MirStruct *s = m->structs; s; s = s->next)
        if (s->destructor && mir_func_may_drop_struct(m, fn, s)) t |= taint_dfs(m, s->destructor, visited);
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

static int writes_external_memory(const MirModule *m, const MirFunc *fn, const MirInst *in) {
    if (in->op == MIR_OP_GLOBAL_STORE) return 1;
    if ((in->op != MIR_OP_STORE && in->op != MIR_OP_REINIT) || !in->has_dst_path ||
        in->dst_path.root_local >= fn->local_count) return 0;
    MirPath prefix = in->dst_path;
    for (uint32_t i = 0; i < in->dst_path.proj_count; ++i) {
        prefix.proj_count = i;
        const MirType *ty = mir_resolve_path_type(m, fn, &prefix);
        if (ty && ty->kind == MIR_TY_RAW_PTR) return 1;
    }
    return 0;
}

static uint32_t effect_dfs(const MirModule *m, const MirFunc *fn, TaintVisited *visited) {
    if (!fn || !taint_visited_add(visited, fn)) return 0;
    uint32_t e = (fn->is_extern || fn->assurance.has_explicit_effects || fn->assurance.is_boundary)
                     ? fn->assurance.effect_mask
                     : 0u;
    if (!m) return e;
    for (const MirStruct *s = m->structs; s; s = s->next)
        if (s->destructor && mir_func_may_drop_struct(m, fn, s)) e |= effect_dfs(m, s->destructor, visited);
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_ALLOC || in->op == MIR_OP_VEC_NEW ||
                 in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE)
                e |= WKY_EFF_ALLOC;
            else if (in->op == MIR_OP_SEND || in->op == MIR_OP_LOCK_ACQUIRE ||
                     in->op == MIR_OP_LOCK_RELEASE || in->op == MIR_OP_ATOMIC_LOAD ||
                     in->op == MIR_OP_ATOMIC_STORE || in->op == MIR_OP_ATOMIC_CAS)
                e |= WKY_EFF_SYNC;
            else if (in->op == MIR_OP_CALL_INDIRECT || writes_external_memory(m, fn, in))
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

static const char *find_unknown_alloc_effect(const MirModule *m, const MirFunc *fn, TaintVisited *visited) {
    if (!fn || !taint_visited_add(visited, fn)) return NULL;
    if (fn->assurance.has_unverified_ffi) return fn->name;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *block = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < block->inst_count; ++ii) {
            const MirInst *in = &block->insts[ii];
            if (in->op == MIR_OP_CALL_INDIRECT) return "<indirect call>";
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const char *name = find_unknown_alloc_effect(m, mir_find_func(m, in->callee_name), visited);
                if (name) return name;
            }
        }
    }
    return NULL;
}

static uint64_t mir_type_est_bytes(const MirModule *m, const MirType *t, int depth);

/* Transitive check for trapping heap allocations (`own`/`heap`/`shared`/`vec_push`/unchecked `vec_reserve`) under @fallible_alloc. */
static int has_trapping_alloc_dfs(const MirModule *m, const MirFunc *fn, TaintVisited *visited) {
    if (!fn || !taint_visited_add(visited, fn)) return 0;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_VEC_RESERVE && in->dst_local == MIR_NO_LOCAL) return 1;
            if (in->op == MIR_OP_VEC_PUSH) return 1;
            if (in->op == MIR_OP_ALLOC) {
                int is_try = in->callee_name &&
                    (!strcmp(in->callee_name, "try_own") || !strcmp(in->callee_name, "try_heap"));
                const MirType *dmt = (in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count)
                                         ? fn->locals[in->dst_local].type : NULL;
                int is_rc = dmt && (dmt->kind == MIR_TY_SHARED || dmt->kind == MIR_TY_ATOMIC_SHARED);
                if (!is_try || is_rc) return 1;
            }
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                if (callee && has_trapping_alloc_dfs(m, callee, visited)) return 1;
            }
        }
    }
    return 0;
}

static int has_unknown_alloc_dfs(const MirModule *m, const MirFunc *fn, TaintVisited *visited) {
    if (!fn || !taint_visited_add(visited, fn)) return 0;
    if (fn->is_extern)
        return !(fn->assurance.is_noalloc || fn->assurance.is_fallible_alloc);
    if (fn->assurance.has_unverified_ffi) return 1;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_CALL_INDIRECT) return 1;
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                if (!callee || has_unknown_alloc_dfs(m, callee, visited)) return 1;
            }
        }
    }
    return 0;
}

static int mir_func_has_unknown_alloc(const MirModule *m, const MirFunc *fn) {
    TaintVisited visited;
    visited.items = visited.inline_buf;
    visited.count = 0;
    visited.cap = 256;
    visited.heap_owned = 0;
    int hit = has_unknown_alloc_dfs(m, fn, &visited);
    if (visited.heap_owned) free(visited.items);
    return hit;
}

static int mir_func_has_trapping_alloc(const MirModule *m, const MirFunc *fn) {
    TaintVisited visited;
    visited.items = visited.inline_buf;
    visited.count = 0;
    visited.cap = 256;
    visited.heap_owned = 0;
    int hit = has_trapping_alloc_dfs(m, fn, &visited);
    if (visited.heap_owned) free(visited.items);
    return hit;
}

/* Transitive check for mutable module-global access (forbidden in @secret). */
static int has_global_access_dfs(const MirModule *m, const MirFunc *fn, TaintVisited *visited) {
    if (!fn || !taint_visited_add(visited, fn)) return 0;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_GLOBAL_STORE ||
                (in->has_dst_path && in->dst_path.root_local < fn->local_count &&
                 fn->locals[in->dst_path.root_local].is_global) ||
                (in->has_src_path && in->src_path.root_local < fn->local_count &&
                 fn->locals[in->src_path.root_local].is_global) ||
                (in->has_src2_path && in->src2_path.root_local < fn->local_count &&
                 fn->locals[in->src2_path.root_local].is_global))
                return 1;
            for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                if (in->args[ai].path.root_local < fn->local_count &&
                    fn->locals[in->args[ai].path.root_local].is_global)
                    return 1;
            }
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                if (callee && has_global_access_dfs(m, callee, visited)) return 1;
            }
        }
        const MirTerm *t = &blk->term;
        if (t->kind == MIR_TERM_COND_BR && t->cond_local < fn->local_count &&
            fn->locals[t->cond_local].is_global)
            return 1;
        if ((t->kind == MIR_TERM_RET || t->kind == MIR_TERM_FAULT_RET) &&
            t->has_ret_path && t->ret_path.root_local < fn->local_count &&
            fn->locals[t->ret_path.root_local].is_global)
            return 1;
    }
    return 0;
}

static int mir_func_has_global_access(const MirModule *m, const MirFunc *fn) {
    TaintVisited visited;
    visited.items = visited.inline_buf;
    visited.count = 0;
    visited.cap = 256;
    visited.heap_owned = 0;
    int hit = has_global_access_dfs(m, fn, &visited);
    if (visited.heap_owned) free(visited.items);
    return hit;
}

/* Transitive check for thread_send (MIR_OP_SEND) — forbidden in @secret functions! */
static int has_thread_send_dfs(const MirModule *m, const MirFunc *fn, TaintVisited *visited) {
    if (!fn || !taint_visited_add(visited, fn)) return 0;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_SEND) return 1;
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                if (callee && has_thread_send_dfs(m, callee, visited)) return 1;
            }
        }
    }
    return 0;
}

static int mir_func_has_thread_send(const MirModule *m, const MirFunc *fn) {
    TaintVisited visited;
    visited.items = visited.inline_buf;
    visited.count = 0;
    visited.cap = 256;
    visited.heap_owned = 0;
    int hit = has_thread_send_dfs(m, fn, &visited);
    if (visited.heap_owned) free(visited.items);
    return hit;
}

static int block_in_cfg_loop(const MirFunc *fn, uint32_t start_bb) {
    uint32_t bc = fn->block_count;
    if (start_bb >= bc || bc > 1024) return bc > 1024;
    unsigned char vis[1024];
    uint32_t q[1024];
    memset(vis, 0, bc);
    uint32_t qh = 0, qt = 0;
    const MirTerm *st = &fn->blocks[start_bb].term;
    if (st->kind == MIR_TERM_BR && st->target < bc) {
        if (st->target == start_bb) return 1;
        vis[st->target] = 1; q[qt++] = st->target;
    } else if (st->kind == MIR_TERM_COND_BR) {
        if (st->target == start_bb || st->else_target == start_bb) return 1;
        if (st->target < bc && !vis[st->target]) { vis[st->target] = 1; q[qt++] = st->target; }
        if (st->else_target < bc && !vis[st->else_target]) { vis[st->else_target] = 1; q[qt++] = st->else_target; }
    }
    while (qh < qt) {
        uint32_t u = q[qh++];
        const MirTerm *t = &fn->blocks[u].term;
        uint32_t succs[2] = { 0, 0 };
        uint32_t sc = 0;
        if (t->kind == MIR_TERM_BR && t->target < bc) succs[sc++] = t->target;
        else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < bc) succs[sc++] = t->target;
            if (t->else_target < bc) succs[sc++] = t->else_target;
        }
        for (uint32_t i = 0; i < sc; ++i) {
            uint32_t v = succs[i];
            if (v == start_bb) return 1;
            if (!vis[v]) { vis[v] = 1; q[qt++] = v; }
        }
    }
    return 0;
}

typedef struct {
    uint64_t bytes;
    int overflow;
    int has_dyn;
    int has_cycle;
} SpaceAcc;

static void space_alloc_dfs(const MirModule *m, const MirFunc *fn,
                            const MirFunc **stack, uint32_t depth, SpaceAcc *acc) {
    if (!fn) return;
    for (uint32_t i = 0; i < depth; ++i) {
        if (stack[i] == fn) { acc->has_cycle = 1; return; }
    }
    if (depth >= 64) { acc->has_cycle = 1; return; }
    stack[depth] = fn;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        int in_loop = -1;
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_ALLOC) {
                if (in_loop < 0) in_loop = block_in_cfg_loop(fn, bi);
                if (in_loop || in->has_src_path) {
                    acc->has_dyn = 1;
                } else {
                    const MirType *dmt = (in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count)
                                             ? fn->locals[in->dst_local].type : NULL;
                    uint64_t esz = (dmt && dmt->inner) ? mir_type_est_bytes(m, dmt->inner, 0) : 1;
                    uint64_t cnt = in->int_imm > 0 ? (uint64_t)in->int_imm : 1;
                    if (esz > 0 && cnt > UINT64_MAX / esz) acc->overflow = 1;
                    else {
                        uint64_t b = cnt * esz;
                        if (acc->bytes > UINT64_MAX - b) acc->overflow = 1;
                        else acc->bytes += b;
                    }
                }
            } else if (in->op == MIR_OP_VEC_PUSH) {
                acc->has_dyn = 1;
            } else if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                if (callee) space_alloc_dfs(m, callee, stack, depth + 1, acc);
            }
        }
    }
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

typedef struct {
    const MirStruct *record;
    const MirEnum *tagged;
    unsigned char state; /* 0 unvisited, 1 active, 2 complete */
} LayoutNode;

static int visit_value_layout(LayoutNode *nodes, uint32_t count, LayoutNode *node);

static int type_has_finite_layout(LayoutNode *nodes, uint32_t count, const MirType *type) {
    if (!type) return 1;
    switch (type->kind) {
    case MIR_TY_ARRAY:
    case MIR_TY_OPTION:
        return type_has_finite_layout(nodes, count, type->inner);
    case MIR_TY_RESULT:
        return type_has_finite_layout(nodes, count, type->inner) &&
               type_has_finite_layout(nodes, count, type->error);
    case MIR_TY_STRUCT:
    case MIR_TY_ENUM:
        if (!type->name) return 1;
        for (uint32_t i = 0; i < count; ++i) {
            const char *name = type->kind == MIR_TY_STRUCT
                ? (nodes[i].record ? nodes[i].record->name : NULL)
                : (nodes[i].tagged ? nodes[i].tagged->name : NULL);
            if (name && !strcmp(name, type->name)) return visit_value_layout(nodes, count, &nodes[i]);
        }
        return 1;
    default:
        return 1; /* A pointer, owner or view does not embed its element. */
    }
}

static int visit_value_layout(LayoutNode *nodes, uint32_t count, LayoutNode *node) {
    if (node->state) return node->state == 2;
    node->state = 1;
    if (node->record) {
        for (uint32_t i = 0; i < node->record->field_count; ++i)
            if (!type_has_finite_layout(nodes, count, node->record->fields[i].type)) return 0;
    } else {
        for (uint32_t i = 0; i < node->tagged->variant_count; ++i) {
            const MirEnumVariant *v = &node->tagged->variants[i];
            for (uint32_t j = 0; j < v->payload_count; ++j)
                if (!type_has_finite_layout(nodes, count, v->payload_types[j])) return 0;
        }
    }
    node->state = 2;
    return 1;
}

static int check_value_layouts(const MirModule *m, MirDiagList *diags) {
    uint32_t count = m->struct_count + m->enum_count;
    if (!count) return 1;
    Arena work;
    arena_init(&work, 4096);
    LayoutNode *nodes = arena_alloc(&work, count * sizeof(*nodes));
    uint32_t i = 0;
    for (const MirStruct *s = m->structs; s; s = s->next) nodes[i++] = (LayoutNode){ .record = s };
    for (const MirEnum *e = m->enums; e; e = e->next) nodes[i++] = (LayoutNode){ .tagged = e };
    int ok = 1;
    for (i = 0; i < count; ++i) {
        if (visit_value_layout(nodes, count, &nodes[i])) continue;
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, 0,
                     nodes[i].record ? nodes[i].record->name : nodes[i].tagged->name,
                     "recursive value layout embeds itself without indirection",
                     "use a pointer or a container with indirect storage to break the cycle");
        ok = 0;
        break;
    }
    arena_free(&work);
    return ok;
}

static int is_c_value_type(const MirModule *m, const MirType *type, int allow_void, unsigned depth) {
    if (!type || depth > 64 || type->is_secret) return 0;
    switch (type->kind) {
    case MIR_TY_VOID: return allow_void;
    case MIR_TY_BOOL: case MIR_TY_CHAR:
    case MIR_TY_I8: case MIR_TY_I16: case MIR_TY_I32: case MIR_TY_I64:
    case MIR_TY_U8: case MIR_TY_U16: case MIR_TY_U32: case MIR_TY_U64:
    case MIR_TY_F16: case MIR_TY_BF16: case MIR_TY_F32: case MIR_TY_F64:
    case MIR_TY_RAW_PTR:
        return 1;
    case MIR_TY_STRUCT: {
        const MirStruct *s = mir_find_struct(m, type->name);
        return s && s->is_c_layout && !s->is_opaque && !s->is_unique && !s->is_view;
    }
    case MIR_TY_ARRAY:
        return type->array_len && is_c_value_type(m, type->inner, 0, depth + 1);
    case MIR_TY_CALLBACK:
        if (!is_c_value_type(m, type->cb_ret, 1, depth + 1)) return 0;
        for (uint32_t i = 0; i < type->cb_param_count; ++i)
            if (!is_c_value_type(m, type->cb_params[i].type, 0, depth + 1)) return 0;
        return 1;
    default:
        return 0;
    }
}

static int needs_c_abi_adapter(const MirType *type) {
    return type && (type->kind == MIR_TY_STRUCT || type->kind == MIR_TY_ARRAY ||
                    type->kind == MIR_TY_CALLBACK || type->kind == MIR_TY_BOOL);
}

static void check_c_signature(const MirModule *m, const MirFunc *fn, MirDiagList *diags) {
    if (!fn->is_c_abi && !(fn->is_extern && fn->line)) return;
    if (!is_c_value_type(m, fn->ret_type, 1, 0))
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, fn->line, fn->name,
                     "C ABI return type must be a C scalar, pointer, callback, or complete @c_layout record", NULL);
    int adapter = needs_c_abi_adapter(fn->ret_type);
    for (uint32_t i = 0; i < fn->param_count; ++i) {
        const MirType *type = fn->params[i].type;
        if (!is_c_value_type(m, type, 0, 0))
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, fn->line, fn->name,
                         "C ABI parameters must be C scalars, pointers, callbacks, or complete @c_layout records", NULL);
        adapter |= needs_c_abi_adapter(type);
    }
    if (fn->is_variadic && adapter)
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, fn->line, fn->name,
                     "variadic C calls with ABI adapters require a fixed-signature wrapper", NULL);
}

static void check_type_defined(const MirModule *m, const MirType *t, uint32_t line,
                               const char *who, MirDiagList *diags, unsigned depth) {
    if (!t || depth > 64) return;
    switch (t->kind) {
    case MIR_TY_STRUCT:
        if (t->name && !mir_find_struct(m, t->name) && !mir_find_enum(m, t->name)) {
            char msg[256];
            snprintf(msg, sizeof(msg), "unknown type '%s'", t->name);
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, line, who ? who : "<module>", msg,
                         "declare the struct/enum/type alias or check spelling (use `let` for type inference)");
        }
        break;
    case MIR_TY_ENUM:
        if (t->name && !mir_find_enum(m, t->name)) {
            char msg[256];
            snprintf(msg, sizeof(msg), "unknown type '%s'", t->name);
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, line, who ? who : "<module>", msg,
                         "declare the enum or check spelling");
        }
        break;
    case MIR_TY_CALLBACK:
        check_type_defined(m, t->cb_ret, line, who, diags, depth + 1);
        for (uint32_t i = 0; i < t->cb_param_count; ++i)
            check_type_defined(m, t->cb_params[i].type, line, who, diags, depth + 1);
        break;
    default:
        if (t->inner) check_type_defined(m, t->inner, line, who, diags, depth + 1);
        if (t->error) check_type_defined(m, t->error, line, who, diags, depth + 1);
        break;
    }
}

static int check_struct_laws(const MirModule *m, MirDiagList *diags) {
    uint32_t before = diags ? diags->count : 0;
    for (const MirStruct *s = m->structs; s; s = s->next) {
        if (s->inv_expr && s->inv_expr[0] && !s->is_opaque && (s->is_c_layout || s->is_c_union)) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, s->line, s->name,
                         "non-opaque @c_layout/@c_union struct cannot carry @inv(...) (C layout constructors bypass invariant checking)",
                         "make the struct a Whisky struct (drop @c_layout/@c_union) or an opaque handle");
        }
        for (uint32_t i = 0; i < s->field_count; ++i) {
            const MirType *ft = s->fields[i].type;
            check_type_defined(m, ft, s->fields[i].line, s->name, diags, 0);
            if (s->is_c_layout && !is_c_value_type(m, ft, 0, 0))
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, s->fields[i].line, s->name,
                             "@c_layout fields must be named C scalars, pointers, callbacks, arrays or complete @c_layout records", NULL);
            for (uint32_t j = 0; j < i; ++j) {
                if (strcmp(s->fields[i].name, s->fields[j].name)) continue;
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, s->fields[i].line, s->name,
                             "duplicate field declaration in struct", NULL);
                break;
            }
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

static int check_enum_tags(const MirModule *m, MirDiagList *diags) {
    int ok = 1;
    for (const MirEnum *e = m->enums; e; e = e->next) {
        if (!e->has_payload) continue;
        /* Dispatch and drop can recover the payload type only from its tag. */
        for (uint32_t i = 0; i < e->variant_count; ++i) {
            for (uint32_t j = 0; j < i; ++j) {
                if (e->variants[i].tag != e->variants[j].tag) continue;
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, e->line, e->name,
                             "duplicate discriminant in enum with payloads", NULL);
                ok = 0;
                break;
            }
        }
    }
    return ok;
}

static uint64_t mir_type_est_bytes(const MirModule *m, const MirType *t, int depth) {
    if (!t || depth > 16) return 8;
    switch (t->kind) {
    case MIR_TY_VOID: return 0;
    case MIR_TY_BOOL: case MIR_TY_CHAR: case MIR_TY_I8: case MIR_TY_U8: return 1;
    case MIR_TY_I16: case MIR_TY_U16: case MIR_TY_F16: case MIR_TY_BF16: return 2;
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

static void check_nominal_value_type(const MirFunc *fn, const MirType *dst, const MirType *src,
                                     uint32_t line, MirDiagList *diags) {
    if (!dst || !src || dst->kind != src->kind || mir_types_equal(dst, src)) return;
    if (dst->kind == MIR_TY_STRUCT || dst->kind == MIR_TY_ENUM)
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, line, fn->name,
                     dst->kind == MIR_TY_STRUCT ? "cannot convert between distinct struct types"
                                                : "cannot convert between distinct enum types", NULL);
}

static int is_borrow_type(const MirType *type) {
    return type && (type->kind == MIR_TY_VIEW_REF || type->kind == MIR_TY_VIEW_SLICE);
}

static int path_crosses_readonly_view(const MirModule *m, const MirFunc *fn, const MirPath *path) {
    MirPath prefix = *path;
    for (uint32_t i = 0; i < path->proj_count; ++i) {
        prefix.proj_count = i;
        const MirType *type = mir_resolve_path_type(m, fn, &prefix);
        if (is_borrow_type(type) && type->access != MIR_ORIGIN_MUT) return 1;
        if (type && type->kind == MIR_TY_VIEW_REF && path->projs[i].kind == MIR_PROJ_INDEX &&
            is_borrow_type(type->inner) && type->inner->access != MIR_ORIGIN_MUT) return 1;
    }
    return 0;
}

static int takes_unaligned_packed_address(const MirModule *m, const MirFunc *fn, const MirPath *path) {
    MirPath prefix = *path;
    for (uint32_t i = 0; i < path->proj_count; ++i) {
        if (path->projs[i].kind != MIR_PROJ_FIELD) continue;
        prefix.proj_count = i;
        const MirType *parent = mir_resolve_path_type(m, fn, &prefix);
        while (parent && (parent->kind == MIR_TY_RAW_PTR || parent->kind == MIR_TY_VIEW_REF ||
                          parent->kind == MIR_TY_OWNER || parent->kind == MIR_TY_HEAP)) parent = parent->inner;
        const MirStruct *s = parent && parent->kind == MIR_TY_STRUCT ? mir_find_struct(m, parent->name) : NULL;
        if (!s || !s->is_c_layout || !s->is_packed) continue;
        const MirType *field = mir_resolve_path_type(m, fn, path);
        while (field && field->kind == MIR_TY_ARRAY) field = field->inner;
        if (field && field->kind != MIR_TY_I8 && field->kind != MIR_TY_U8 &&
            field->kind != MIR_TY_BOOL && field->kind != MIR_TY_CHAR) return 1;
    }
    return 0;
}

static void check_borrow_value_type(const MirFunc *fn, const MirType *dst, const MirType *src,
                                    uint32_t line, MirDiagList *diags) {
    if (!dst || !src) return;
    if (src->kind == MIR_TY_VIEW_REF && dst->kind != MIR_TY_VIEW_REF) {
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, line, fn->name,
                     "a borrowed pointer must keep its borrow and pointee type", NULL);
    } else if (is_borrow_type(dst) && (dst->kind != src->kind ||
               !mir_types_equal(dst->inner, src->inner) ||
               (dst->access == MIR_ORIGIN_MUT && src->access != MIR_ORIGIN_MUT))) {
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, line, fn->name,
                     "borrowed pointer or slice element type must match and access cannot be strengthened",
                     NULL);
    }
}

static void check_borrow_instruction(const MirModule *m, const MirFunc *fn,
                                     const MirInst *in, MirDiagList *diags) {
    const MirType *dst = in->dst_local < fn->local_count ? fn->locals[in->dst_local].type : NULL;
    const MirType *src = in->has_src_path ? mir_resolve_path_type(m, fn, &in->src_path) : NULL;
    int mut_borrow = in->op == MIR_OP_LOAN_MUT || in->op == MIR_OP_MUT_PAIR ||
                     (in->op == MIR_OP_SUBVIEW && is_borrow_type(dst) && dst->access == MIR_ORIGIN_MUT);
    if (mut_borrow && src &&
        ((is_borrow_type(src) && src->access != MIR_ORIGIN_MUT) ||
         path_crosses_readonly_view(m, fn, &in->src_path) ||
         fn->locals[in->src_path.root_local].is_const))
        mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                     "cannot create a mutable borrow of an immutable binding or view", NULL);
    if (in->op == MIR_OP_SUBVIEW || in->op == MIR_OP_LOAN_READ || in->op == MIR_OP_LOAN_MUT) {
        if (src && takes_unaligned_packed_address(m, fn, &in->src_path))
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                         "packed field cannot supply an aligned pointer", NULL);
        if (!is_borrow_type(dst) || !src) return;
        const MirType *container = src;
        if (src->kind == MIR_TY_VIEW_REF && dst->kind == MIR_TY_VIEW_SLICE)
            container = src->inner;
        if (!container) return;
        const MirType *elem = container;
        if (dst->kind == MIR_TY_VIEW_SLICE &&
            (container->kind == MIR_TY_ARRAY || container->kind == MIR_TY_VEC ||
             container->kind == MIR_TY_HEAP || container->kind == MIR_TY_OWNER ||
             container->kind == MIR_TY_VIEW_SLICE))
            elem = container->inner;
        if (dst->kind == MIR_TY_VIEW_REF && src->kind == MIR_TY_VIEW_REF)
            elem = src->inner;
        if (!mir_types_equal(dst->inner, elem))
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                         "borrowed pointer or slice element type must match its backing storage", NULL);
        if (mut_borrow && container != src && is_borrow_type(container) &&
            container->access != MIR_ORIGIN_MUT)
            mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                         "cannot create a mutable borrow of an immutable binding or view", NULL);
    } else if (in->op == MIR_OP_CAST) {
        check_borrow_value_type(fn, dst, src, in->line, diags);
    } else if (in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_POP ||
               in->op == MIR_OP_VEC_RESERVE || in->op == MIR_OP_VEC_CAPACITY) {
        int uses_dst = in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE;
        const MirPath *path = uses_dst ? &in->dst_path : &in->src_path;
        const MirType *vec = (uses_dst ? in->has_dst_path : in->has_src_path)
            ? mir_resolve_path_type(m, fn, path) : NULL;
        if (!vec || vec->kind != MIR_TY_VEC || !vec->inner || vec->inner->kind == MIR_TY_VOID) {
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                         "vec operation requires checked vector storage", NULL);
            return;
        }
        const MirLocal *local = &fn->locals[path->root_local];
        int read_only = local->is_const || mir_type_is_shared(m, local->type) ||
                        (local->is_param && local->param_mode == MIR_MODE_READ);
        if (in->op != MIR_OP_VEC_CAPACITY && (read_only || path_crosses_readonly_view(m, fn, path)))
            mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                         "cannot mutate a vec through an immutable binding or view", NULL);
        if (takes_unaligned_packed_address(m, fn, path))
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                         "packed field cannot supply aligned vec storage", NULL);
        if (in->op == MIR_OP_VEC_PUSH && !mir_types_equal(vec->inner, src))
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                         "the value passed to vec_push must match the vec element type", NULL);
        if (in->op == MIR_OP_VEC_PUSH && src && !mir_type_is_copy(m, src)) {
            const MirLocal *value = &fn->locals[in->src_path.root_local];
            if (value->is_const || (value->is_param && value->param_mode == MIR_MODE_READ) ||
                path_crosses_readonly_view(m, fn, &in->src_path))
                mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                             "cannot move a vec element argument from immutable storage", NULL);
        }
        if (in->op == MIR_OP_VEC_POP && !mir_types_equal(vec->inner, dst))
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                         "vec_pop result must match the vec element type", NULL);
        if (in->op == MIR_OP_VEC_RESERVE && (!src || src->kind != MIR_TY_I64 ||
            (in->dst_local != MIR_NO_LOCAL && (!dst || dst->kind != MIR_TY_BOOL))))
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                         "vec reserve needs an i64 capacity and an optional boolean result", NULL);
        if (in->op == MIR_OP_VEC_CAPACITY && (!dst || dst->kind != MIR_TY_I64))
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                         "vec capacity result must be i64", NULL);
        if (fn->is_pure && !fn->assurance.is_boundary &&
            in->op != MIR_OP_VEC_CAPACITY && (local->is_param || local->is_global))
            mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                         "pure function cannot mutate externally visible vector storage", NULL);
    } else if (in->op == MIR_OP_ENUM_CONSTRUCT && dst) {
        const MirEnum *en = dst->kind == MIR_TY_ENUM ? mir_find_enum(m, dst->name) : NULL;
        for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
            const MirType *payload = NULL;
            if (dst->kind == MIR_TY_OPTION || dst->kind == MIR_TY_RESULT)
                payload = in->variant_index ? dst->inner : dst->error;
            else if (en && in->variant_index < en->variant_count &&
                     ai < en->variants[in->variant_index].payload_count)
                payload = en->variants[in->variant_index].payload_types[ai];
            check_borrow_value_type(fn, payload, mir_resolve_path_type(m, fn, &in->args[ai].path),
                                    in->line, diags);
        }
    }
    if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT || in->op == MIR_OP_GLOBAL_STORE) &&
        in->has_dst_path && path_crosses_readonly_view(m, fn, &in->dst_path))
        mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                     "cannot write through a read-only view", NULL);
}

static int has_unmodeled_cleanup(const MirModule *m, const MirFunc *fn, TaintVisited *visited) {
    if (!fn || !taint_visited_add(visited, fn)) return 0;
    for (const MirStruct *s = m->structs; s; s = s->next)
        if (s->destructor && mir_func_may_drop_struct(m, fn, s)) return 1;
    for (uint32_t b = 0; b < fn->block_count; ++b) {
        for (uint32_t i = 0; i < fn->blocks[b].inst_count; ++i) {
            const MirInst *in = &fn->blocks[b].insts[i];
            if (in->op == MIR_OP_CALL && has_unmodeled_cleanup(m, mir_find_func(m, in->callee_name), visited)) return 1;
        }
    }
    return 0;
}

static int check_structure(const MirModule *m, const MirFunc *fn, MirDiagList *diags) {
    uint32_t before = diags ? diags->count : 0;
    check_c_signature(m, fn, diags);
    if (m->strict_cert || fn->requires_expr || fn->ensures_expr || fn->assurance.is_boundary || fn->assurance.is_secret ||
        fn->assurance.is_no_abort || fn->assurance.is_total || fn->assurance.is_noalloc || fn->is_pure) {
        const MirStruct *s = m->structs;
        while (s && !s->destructor) s = s->next;
        if (s) {
            TaintVisited visited = { .cap = 256 };
            visited.items = visited.inline_buf;
            if (has_unmodeled_cleanup(m, fn, &visited))
                mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                             "this assurance cannot verify implicit destructor calls", NULL);
            if (visited.heap_owned) free(visited.items);
        }
    }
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
    /* Reject inline asm in verified MIR functions (un-auditable by MIR/SMT/DIT). */
    if (fn->assurance.has_inline_asm) {
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                     "inline `asm { ... }` is forbidden in verified wky_mir functions",
                     "remove raw inline assembly from verified boundaries and @secret code");
    }
    /* @asm_verified requires a formal @ensures(...) contract so verified inline machine
     * bytes cannot smuggle unchecked code past specification verification. */
    if (fn->assurance.is_asm_verified && !fn->ensures_expr) {
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                     "@asm_verified function requires an explicit @ensures(...) specification",
                     "attach @requires(...) and @ensures(...) for Lean ISA proof obligation");
    }
    /* Reject `unsafe` blocks directly or transitively inside @secret functions (even at L0!). */
    if (fn->assurance.is_secret &&
        (fn->assurance.has_unsafe || fn->is_unsafe ||
         (mir_func_taint_mask(m, fn) & WKY_TAINT_UNSAFE) != 0)) {
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                     "@secret function forbids `unsafe` blocks or unsafe calls (directly or transitively)",
                     "use safe branchless Whisky operations inside @secret boundaries");
    }
    /* Reject direct or transitive module-global access inside @secret functions (covert exfil channel). */
    if (fn->assurance.is_secret && mir_func_has_global_access(m, fn)) {
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                     "@secret function cannot access or mutate module globals (directly or transitively)",
                     "pass secret data explicitly through verified parameters");
    }
    /* Reject direct or transitive thread_send inside @secret functions (channel exfiltration). */
    if (fn->assurance.is_secret && mir_func_has_thread_send(m, fn)) {
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                     "@secret function cannot perform thread_send (directly or transitively; secret channel exfiltration forbidden)",
                     "keep secret values strictly within constant-time boundaries");
    }
    /* Transitive fallible-allocation check: forbid direct OR transitive trapping allocations
     * under @fallible_alloc, @no_abort, or --verify-all (unless explicitly @abort_on_oom). */
    int require_fallible_alloc = (fn->assurance.is_fallible_alloc ||
                                  fn->assurance.is_no_abort ||
                                  m->verify_all) &&
                                 !fn->assurance.is_abort_on_oom;
    if (require_fallible_alloc && mir_func_has_trapping_alloc(m, fn)) {
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                     "trapping `own(n)` / `heap(n)` / `vec_push` / `shared` allocation or unchecked `vec_reserve` is forbidden under @fallible_alloc/@no_abort/--verify-all (directly or transitively)",
                     "use `try_own(n)` / `try_heap(n)` or `bool ok = vec_try_reserve(v, n);`, or opt out with @abort_on_oom");
    }
    /* Transitive @noalloc enforcement: direct or transitive heap allocation is strictly forbidden. */
    if (fn->assurance.is_spec_fn || fn->assurance.is_proof_fn) {
        if (fn->assurance.has_unsafe) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "`spec fn` / `proof fn` forbids `unsafe`", NULL);
        }
        if (mir_func_effect_mask(m, fn) != 0) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "`spec fn` / `proof fn` must be pure, allocation-free, sync-free, and FFI-free",
                         "remove side effects, heap allocations, global writes, or effectful calls");
        }
        if (mir_func_has_global_access(m, fn)) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "`spec fn` / `proof fn` cannot read or mutate module globals", NULL);
        }
    }
    if (fn->assurance.is_noalloc && (mir_func_effect_mask(m, fn) & WKY_EFF_ALLOC) != 0) {
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                     "`@noalloc` function directly or transitively allocates heap memory",
                     "remove heap allocations or drop @noalloc");
    }
    if (fn->assurance.is_noalloc) {
        TaintVisited visited = {0};
        visited.items = visited.inline_buf;
        visited.cap = sizeof(visited.inline_buf) / sizeof(*visited.inline_buf);
        const char *unknown = find_unknown_alloc_effect(m, fn, &visited);
        if (visited.heap_owned) free(visited.items);
        if (unknown) {
            char msg[256];
            snprintf(msg, sizeof(msg), "`@noalloc` cannot establish the allocation effect of '%s'", unknown);
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name, msg, NULL);
        }
    }
    if (fn->is_pure && !fn->assurance.is_boundary &&
        (mir_func_effect_mask(m, fn) & ~WKY_EFF_ALLOC) != 0) {
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                     "`pure` function may perform an externally visible write or call an effectful function", NULL);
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
        check_type_defined(m, lt, (uint32_t)fn->locals[i].decl_line, fn->name, diags, 0);
        check_cleanup_storage(m, lt, (uint32_t)fn->locals[i].decl_line, fn->name, diags);
        if ((fn->is_extern || fn->is_c_abi) && fn->locals[i].is_param && mir_type_has_destructor(m, lt))
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, (uint32_t)fn->locals[i].decl_line, fn->name,
                         "foreign calls cannot pass a Whisky destructor by value", NULL);
        if (!lt) {
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, (uint32_t)fn->locals[i].decl_line, fn->name,
                         "local has NULL type", NULL);
        } else if (!fn->is_unsafe && !fn->assurance.has_unsafe && !fn->is_extern && !fn->is_c_abi &&
                   (fn->assurance.is_boundary || fn->assurance.is_secret || m->strict_cert) &&
                   lt->kind == MIR_TY_RAW_PTR) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, (uint32_t)fn->locals[i].decl_line, fn->name,
                         "raw pointer type is forbidden inside @boundary/@secret/--strict-cert outside `unsafe`", NULL);
        } else if (lt->kind == MIR_TY_VEC && type_has_mut_view(m, lt->inner, 0)) {
            mir_diag_add(diags, MIR_ERR_ORIGIN_BOUNDARY, (uint32_t)fn->locals[i].decl_line, fn->name,
                         "vec(mut Elem) is forbidden; `view` containers are strictly read-only",
                         "store indices or use `with (mut v[i] as e)` / `v.pair(i, j)`");
        } else if (lt->kind == MIR_TY_HEAP && lt->inner && !mir_type_is_copy(m, lt->inner)) {
            mir_diag_add(diags, MIR_ERR_OWNERSHIP, (uint32_t)fn->locals[i].decl_line, fn->name,
                         "Heap<T> is strictly for boxing plain copyable values; use `unique struct` for owned aggregates",
                         NULL);
        }
    }
    check_type_defined(m, fn->ret_type, fn->line, fn->name, diags, 0);
    check_cleanup_storage(m, fn->ret_type, fn->line, fn->name, diags);
    if ((fn->is_extern || fn->is_c_abi) && mir_type_has_destructor(m, fn->ret_type))
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, fn->line, fn->name,
                     "foreign calls cannot return a Whisky destructor by value", NULL);
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            /* An ordinary `pure` function cannot modify caller-owned storage.
             * Verified boundaries model writes to their declared `mut`/`out`
             * parameters separately from effects on external memory. */
            if (fn->is_pure && !fn->assurance.is_boundary && in->has_dst_path &&
                in->dst_path.root_local < fn->local_count &&
                (in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT || in->op == MIR_OP_VEC_PUSH)) {
                const MirLocal *target = &fn->locals[in->dst_path.root_local];
                if (target->is_param && (target->param_mode == MIR_MODE_MUT || target->param_mode == MIR_MODE_OUT))
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "`pure` function may perform an externally visible write through a parameter", NULL);
            }
            if (fn->assurance.is_noalloc &&
                (in->op == MIR_OP_ALLOC || in->op == MIR_OP_VEC_NEW ||
                 in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE)) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                             "`@noalloc` function cannot allocate heap memory",
                             "remove heap allocation or drop @noalloc");
            }
            if (in->op == MIR_OP_FUNC_ADDR && in->callee_name) {
                /* Runtime-evaluable @requires/@inv route via checked entry wrapper;
                 * non-evaluable preconditions are rejected by contract_check.c. */
            }
            if (in->dst_local != MIR_NO_LOCAL && in->dst_local >= fn->local_count) {
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                             "instruction dst_local out of range", NULL);
            }
            if (in->has_dst_path) check_path_bounds(m, fn, &in->dst_path, in->line, "dst_path", diags);
            if (in->has_src_path) check_path_bounds(m, fn, &in->src_path, in->line, "src_path", diags);
            if (in->op == MIR_OP_FINISH_STRUCT) {
                const MirType *type = in->has_src_path ? mir_resolve_path_type(m, fn, &in->src_path) : NULL;
                const MirStruct *s = type && type->kind == MIR_TY_STRUCT ? mir_find_struct(m, type->name) : NULL;
                if (!s || (!s->destructor && !mir_struct_has_inv(m, s)) ||
                    in->dst_local != MIR_NO_LOCAL || in->src_path.proj_count)
                    mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                                 "invalid destructor or invariant activation", NULL);
            }
            if (in->has_src_path && (in->op == MIR_OP_MOVE || in->op == MIR_OP_FIELD_MOVE ||
                                     in->op == MIR_OP_DROP || in->op == MIR_OP_FREE))
                check_cleanup_partial_move(m, fn, &in->src_path, in->line, diags);
            if (in->op == MIR_OP_LOAD && in->has_src_path &&
                mir_type_contains_owner(m, mir_resolve_path_type(m, fn, &in->src_path)))
                mir_diag_add(diags, MIR_ERR_OWNERSHIP, in->line, fn->name,
                             "cannot copy an owning value; use move to transfer ownership", NULL);
            if (in->has_src_path &&
                (in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE || in->op == MIR_OP_FIELD_MOVE ||
                 in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT || in->op == MIR_OP_GLOBAL_STORE)) {
                const MirType *dst = in->has_dst_path ? mir_resolve_path_type(m, fn, &in->dst_path) :
                    in->dst_local < fn->local_count ? fn->locals[in->dst_local].type : NULL;
                const MirType *src = mir_resolve_path_type(m, fn, &in->src_path);
                check_nominal_value_type(fn, dst, src, in->line, diags);
                check_borrow_value_type(fn, dst, src, in->line, diags);
            }
            check_borrow_instruction(m, fn, in, diags);
            if (in->has_src2_path) check_path_bounds(m, fn, &in->src2_path, in->line, "src2_path", diags);
            for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                check_path_bounds(m, fn, &in->args[ai].path, in->line, "call arg", diags);
                if (in->args[ai].mode == MIR_MODE_TAKE)
                    check_cleanup_partial_move(m, fn, &in->args[ai].path, in->line, diags);
                for (uint32_t ci = 0; ci < in->args[ai].capture_root_count; ++ci) {
                    if (in->args[ai].capture_roots[ci] >= fn->local_count) {
                        mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                                     "callback capture root out of range", NULL);
                    }
                }
            }
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                for (uint32_t ai = 0; callee && ai < callee->param_count && ai < in->arg_count; ++ai) {
                    const MirType *actual = mir_resolve_path_type(m, fn, &in->args[ai].path);
                    check_nominal_value_type(fn, callee->params[ai].type, actual, in->line, diags);
                    check_borrow_value_type(fn, callee->params[ai].type, actual, in->line, diags);
                }
            }
            /* Hygiene: outside `unsafe`, casts are strictly scalar-to-scalar (prevents
             * origin / Shared<T> non-Send taint erasure via `(u64)slice` or `(u64)shared`). */
            if (in->op == MIR_OP_CAST && !fn->is_unsafe && !fn->assurance.has_unsafe &&
                in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count && in->has_src_path) {
                const MirType *st = mir_resolve_path_type(m, fn, &in->src_path);
                const MirType *dt = fn->locals[in->dst_local].type;
                if (st && dt && (!mir_type_is_scalar(st) || !mir_type_is_scalar(dt))) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "non-scalar cast (e.g., view/slice/Shared/struct to integer) is forbidden outside `unsafe`",
                                 "use scalar values or an explicit safe accessor instead of erasing ownership/origin types");
                }
            }
            /* Hygiene: @secret functions cannot read or write mutable module globals (covert channel). */
            if (fn->assurance.is_secret) {
                if (in->op == MIR_OP_GLOBAL_STORE ||
                    (in->has_src_path && in->src_path.root_local < fn->local_count &&
                     fn->locals[in->src_path.root_local].is_global) ||
                    (in->has_src2_path && in->src2_path.root_local < fn->local_count &&
                     fn->locals[in->src2_path.root_local].is_global)) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "@secret function cannot access or mutate module globals (side-channel/exfiltration forbidden)",
                                 "pass secret data explicitly through verified parameters");
                }
            }
            /* Hygiene: ghost expressions must be pure/erasable (no calls except verified `proof fn` lemmas,
             * no allocs, globals, sends, or sync). */
            int is_ghost_proof_call = (in->is_ghost && in->op == MIR_OP_CALL && in->callee_name &&
                                       mir_find_func(m, in->callee_name) &&
                                       mir_find_func(m, in->callee_name)->assurance.is_proof_fn);
            if (in->is_ghost && !is_ghost_proof_call &&
                (in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT ||
                 in->op == MIR_OP_GLOBAL_STORE || in->op == MIR_OP_SEND ||
                 in->op == MIR_OP_ALLOC || in->op == MIR_OP_VEC_NEW ||
                 in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE ||
                 in->op == MIR_OP_LOCK_ACQUIRE || in->op == MIR_OP_LOCK_RELEASE ||
                 in->op == MIR_OP_ATOMIC_STORE || in->op == MIR_OP_ATOMIC_CAS)) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                             "ghost computation cannot call functions, allocate, write globals, or perform sync/channel ops",
                             "keep ghost expressions pure and side-effect-free (or call an erased `proof fn` lemma)");
            }
            /* Hygiene: runtime non-ghost code cannot call erased `spec fn` / `proof fn` functions. */
            if (!in->is_ghost && !fn->assurance.is_spec_fn && !fn->assurance.is_proof_fn &&
                in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *cf = mir_find_func(m, in->callee_name);
                if (cf && (cf->assurance.is_spec_fn || cf->assurance.is_proof_fn)) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "erased `spec fn` / `proof fn` cannot be called from runtime code",
                                 "invoke `proof fn` lemmas via `ghost lemma(...);` or use `spec fn` in verification contexts");
                }
            }
            /* Hygiene: ghost data must not feed any executable instruction, call, store, send, or global. */
            if (!in->is_ghost) {
                int dst_ghost = (in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count &&
                                 fn->locals[in->dst_local].is_ghost);
                if (!dst_ghost) {
                    int g_leak = 0;
                    if (in->has_src_path && in->src_path.root_local < fn->local_count &&
                        fn->locals[in->src_path.root_local].is_ghost) g_leak = 1;
                    if (in->has_src2_path && in->src2_path.root_local < fn->local_count &&
                        fn->locals[in->src2_path.root_local].is_ghost) g_leak = 1;
                    for (uint32_t ai = 0; ai < in->arg_count && !g_leak; ++ai) {
                        if (in->args[ai].path.root_local < fn->local_count &&
                            fn->locals[in->args[ai].path.root_local].is_ghost) g_leak = 1;
                    }
                    if (g_leak) {
                        mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                     "ghost value cannot flow into runtime computation, calls, memory, globals, or channels",
                                     "keep ghost values strictly inside ghost bindings and verification clauses");
                    }
                }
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
            /* Hygiene: @fallible_alloc/@no_abort/--verify-all reject trapping own/heap/shared/vec_push allocations. */
            if ((fn->assurance.is_fallible_alloc || fn->assurance.is_no_abort || m->verify_all) &&
                !fn->assurance.is_abort_on_oom) {
                if (in->op == MIR_OP_VEC_PUSH) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "trapping `vec_push` is forbidden under @fallible_alloc/@no_abort/--verify-all",
                                 "pre-reserve with `bool ok = vec_try_reserve(v, n);` or opt out with @abort_on_oom");
                } else if (in->op == MIR_OP_ALLOC) {
                    int is_try = in->callee_name &&
                        (!strcmp(in->callee_name, "try_own") || !strcmp(in->callee_name, "try_heap"));
                    const MirType *dmt = (in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count)
                                             ? fn->locals[in->dst_local].type : NULL;
                    int is_rc = dmt && (dmt->kind == MIR_TY_SHARED || dmt->kind == MIR_TY_ATOMIC_SHARED);
                    if (!is_try || is_rc) {
                        mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                     "trapping `own(n)` / `heap(n)` / `shared` allocation is forbidden under @fallible_alloc/@no_abort/--verify-all",
                                     "use `try_own(n)` / `try_heap(n)` returning null on OOM or opt out with @abort_on_oom");
                    }
                }
            }
            /* Hygiene: @effects(pure) @boundary (or --strict-cert @pure) cannot allocate. */
            if (fn->assurance.is_pure && (fn->assurance.is_boundary || m->strict_cert) &&
                (in->op == MIR_OP_ALLOC || in->op == MIR_OP_VEC_NEW ||
                 in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE)) {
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
        } else if (t->kind == MIR_TERM_COND_BR && t->cond_local < fn->local_count &&
                   fn->locals[t->cond_local].is_ghost) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, t->line, fn->name,
                         "ghost value cannot control a runtime branch",
                         "use a non-ghost runtime condition for executable control flow");
        } else if (t->kind == MIR_TERM_RET || t->kind == MIR_TERM_FAULT_RET) {
            if (t->kind == MIR_TERM_FAULT_RET) {
                MirTypeKind rk = fn->ret_type ? fn->ret_type->kind : MIR_TY_VOID;
                if (rk != MIR_TY_RESULT && rk != MIR_TY_FAULT && rk != MIR_TY_I32) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, t->line, fn->name,
                                 "`return Err(...)` is only allowed in functions returning Result<T, E>, Fault<K>, or i32 status",
                                 "do not forge Err(...) to bypass contracts on non-error return types");
                }
            }
            if (t->has_ret_path) {
                check_path_bounds(m, fn, &t->ret_path, t->line, "ret_path", diags);
                check_cleanup_partial_move(m, fn, &t->ret_path, t->line, diags);
                const MirType *ret = mir_resolve_path_type(m, fn, &t->ret_path);
                check_nominal_value_type(fn, fn->ret_type, ret, t->line, diags);
                check_borrow_value_type(fn, fn->ret_type, ret, t->line, diags);
                if (t->kind == MIR_TERM_RET && t->ret_path.root_local < fn->local_count &&
                    fn->locals[t->ret_path.root_local].is_ghost &&
                    fn->ret_type && fn->ret_type->kind != MIR_TY_MATH_INT &&
                    fn->ret_type->kind != MIR_TY_MATH_REAL) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, t->line, fn->name,
                                 "ghost value cannot be returned as a runtime value", NULL);
                }
            } else if (fn->ret_type && (fn->ret_type->kind == MIR_TY_RESULT || fn->ret_type->kind == MIR_TY_OPTION)) {
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, t->line, fn->name,
                             "fallible function must return a value", NULL);
            }
        }
    }
    /* Interprocedural static @space(c1, c2, c0) enforcement against constant MIR_OP_ALLOC
     * bytes across `fn` and all transitive callees:
     *   heap_bytes <= c1 * logical_size + c2 * T_max + c0.
     * When logical_size is absent/0 (scalar-only params) or c1 == 0, direct + transitive
     * static allocations MUST NOT exceed c0 bytes (and cyclic/loop allocations fail closed)! */
    if (fn->assurance.has_space_bounds) {
        SpaceAcc sacc;
        memset(&sacc, 0, sizeof(sacc));
        const MirFunc *call_stack[64];
        space_alloc_dfs(m, fn, call_stack, 0, &sacc);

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
            if (sacc.overflow || sacc.bytes > fn->assurance.space_c0) {
                char msg[256];
                snprintf(msg, sizeof(msg),
                         "@space(%llu, %llu, %llu) violated: static heap allocations (direct + transitive) total %llu bytes > c0=%llu",
                         (unsigned long long)fn->assurance.space_c1,
                         (unsigned long long)fn->assurance.space_c2,
                         (unsigned long long)fn->assurance.space_c0,
                         (unsigned long long)sacc.bytes,
                         (unsigned long long)fn->assurance.space_c0);
                mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name, msg,
                             "reduce direct/transitive heap allocation size to stay within @space(c1, c2, c0)");
            }
            if (sacc.has_cycle && (mir_func_effect_mask(m, fn) & WKY_EFF_ALLOC) != 0) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                             "@space violated: unbounded recursive allocation cycle detected (fail-closed)",
                             "avoid recursion across allocating helpers inside @space-bounded functions");
            }
            if (sacc.has_dyn && (!has_logical_input || fn->assurance.space_c1 == 0)) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                             "@space forbids unbounded dynamic/loop heap allocation without logical_size scaling",
                             "use constant-bounded allocation <= c0 outside loops");
            }
        }
    }
    (void)m;
    return (diags ? diags->count : 0) == before;
}

int mir_verify_func(const MirModule *m, const MirFunc *fn, MirDiagList *diags) {
    MirDiagnostic *prev_tail = diags ? diags->tail : NULL;
    if (!check_structure(m, fn, diags)) {
        if (diags && fn->file) {
            for (MirDiagnostic *d = prev_tail ? prev_tail->next : diags->head; d; d = d->next)
                if (!d->file) d->file = fn->file;
        }
        return 0;
    }
    if (fn->is_extern) return 1;
    int ok_own = mir_check_ownership(m, fn, diags);
    int ok_org = mir_check_origins(m, fn, diags);
    if (diags && fn->file) {
        for (MirDiagnostic *d = prev_tail ? prev_tail->next : diags->head; d; d = d->next)
            if (!d->file) d->file = fn->file;
    }
    return ok_own && ok_org;
}

int mir_verify_module(MirModule *m, MirDiagList *diags) {
    int ok = 1;
    if (m->has_build_error) {
        mir_diag_add_span(diags, m->build_err_code ? m->build_err_code : MIR_ERR_STRUCTURAL,
                          m->build_err_line, m->build_err_col ? m->build_err_col : 1u,
                          0, 0, NULL,
                          m->build_err_fn ? m->build_err_fn : "<module>",
                          m->build_err_msg ? m->build_err_msg : "MIR build error", NULL);
        if (diags && diags->tail)
            diags->tail->file = m->build_err_file ? m->build_err_file : m->source_file;
        ok = 0;
    }
    if (!check_value_layouts(m, diags)) return 0;
    if (!check_enum_tags(m, diags)) ok = 0;
    if (!check_struct_laws(m, diags)) ok = 0;
    uint32_t before_cleanup = diags ? diags->count : 0;
    for (const MirStruct *s = m->structs; s; s = s->next) {
        if (s->destructor && (s->is_opaque || s->is_c_layout || s->is_c_union || s->is_view))
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, s->line, s->name,
                         "destructors require an owning Whisky struct", NULL);
        for (uint32_t i = 0; i < s->field_count; ++i) {
            check_cleanup_storage(m, s->fields[i].type, s->fields[i].line, s->name, diags);
            if ((s->is_c_layout || s->is_c_union) && mir_type_has_destructor(m, s->fields[i].type))
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, s->fields[i].line, s->name,
                             "foreign layout cannot contain a Whisky destructor", NULL);
        }
    }
    for (const MirEnum *e = m->enums; e; e = e->next)
        for (uint32_t i = 0; i < e->variant_count; ++i)
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j) {
                check_type_defined(m, e->variants[i].payload_types[j], e->line, e->name, diags, 0);
                check_cleanup_storage(m, e->variants[i].payload_types[j], e->line, e->name, diags);
            }
    for (const MirGlobal *g = m->globals; g; g = g->next) {
        check_type_defined(m, g->type, g->line, g->name, diags, 0);
        check_cleanup_storage(m, g->type, g->line, g->name, diags);
        if (mir_type_has_destructor(m, g->type))
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, g->line, g->name,
                         "global storage does not run Whisky destructors at program exit", NULL);
    }
    if (diags && diags->count != before_cleanup) ok = 0;
    for (MirFunc *fn = m->funcs; fn; fn = fn->next) {
        if (!mir_verify_func(m, fn, diags)) ok = 0;
        if (fn->is_extern) {
            fn->evidence.fallible_alloc = (fn->assurance.is_fallible_alloc || fn->assurance.is_noalloc)
                                              ? WKY_PROP_TRUSTED
                                              : WKY_PROP_UNRESOLVED;
        } else if (fn->assurance.is_abort_on_oom) {
            fn->evidence.fallible_alloc = WKY_PROP_NOT_APPLICABLE;
        } else {
            int req_fallible = (fn->assurance.is_fallible_alloc ||
                                fn->assurance.is_no_abort ||
                                m->verify_all);
            if (!req_fallible) {
                fn->evidence.fallible_alloc = WKY_PROP_NOT_REQUESTED;
            } else if (mir_func_has_trapping_alloc(m, fn)) {
                fn->evidence.fallible_alloc = WKY_PROP_FAILED;
            } else if (mir_func_has_unknown_alloc(m, fn)) {
                fn->evidence.fallible_alloc = WKY_PROP_UNRESOLVED;
            } else {
                fn->evidence.fallible_alloc = WKY_PROP_VERIFIED;
            }
        }
    }
    if (ok && !mir_check_raw_captures(m, diags)) ok = 0;
    return ok;
}
