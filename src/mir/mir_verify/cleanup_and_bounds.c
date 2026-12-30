#include "mir_verify_internal.h"

static int visit_value_layout(LayoutNode *nodes, uint32_t count, LayoutNode *node);
static uint64_t mir_type_est_bytes(const MirModule *m, const MirType *t, int depth);

int mir_type_is_scalar(const MirType *t) {
    if (!t) return 0;
    switch (t->kind) {
    case MIR_TY_BOOL:
    case MIR_TY_CHAR:
    case MIR_TY_I8:  case MIR_TY_I16: case MIR_TY_I32: case MIR_TY_I64: case MIR_TY_I128:
    case MIR_TY_U8:  case MIR_TY_U16: case MIR_TY_U32: case MIR_TY_U64: case MIR_TY_U128:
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

int mir_destructor_verified_for_caller(const MirModule *m, const MirFunc *caller, const MirFunc *dtor) {
    if (!m || !caller || !dtor || dtor->is_extern || dtor->assurance.is_draft) return 0;
    if (caller->assurance.is_secret) return 0;
    if ((m->strict_cert || m->verify_all || caller->assurance.is_no_abort ||
         caller->assurance.is_boundary || caller->requires_expr || caller->ensures_expr) &&
        !dtor->assurance.is_no_abort)
        return 0;
    if (caller->assurance.is_total && !dtor->assurance.is_total) return 0;
    if (caller->assurance.is_noalloc && !dtor->assurance.is_noalloc) return 0;
    if (caller->is_pure && !dtor->is_pure) return 0;
    return 1;
}

static int type_has_destructor_pred(const MirModule *m, const MirFunc *caller,
                                    const MirType *type, int check_impure,
                                    const MirType **parents, uint32_t depth) {
    if (!type || depth > 64) return 0;
    for (uint32_t i = 0; i < depth; ++i)
        if (parents[i] == type) return 0;
    parents[depth] = type;
    switch (type->kind) {
    case MIR_TY_ARRAY: case MIR_TY_VEC: case MIR_TY_OPTION:
        return type_has_destructor_pred(m, caller, type->inner, check_impure, parents, depth + 1);
    case MIR_TY_RESULT:
        return type_has_destructor_pred(m, caller, type->inner, check_impure, parents, depth + 1) ||
               type_has_destructor_pred(m, caller, type->error, check_impure, parents, depth + 1);
    case MIR_TY_STRUCT: {
        const MirStruct *s = mir_find_struct(m, type->name);
        if (s && s->destructor) {
            if (check_impure ? !s->destructor->is_pure
                             : !mir_destructor_verified_for_caller(m, caller, s->destructor))
                return 1;
        }
        for (uint32_t i = 0; s && i < s->field_count; ++i)
            if (type_has_destructor_pred(m, caller, s->fields[i].type, check_impure, parents, depth + 1))
                return 1;
        return 0;
    }
    case MIR_TY_ENUM: {
        const MirEnum *e = mir_find_enum(m, type->name);
        for (uint32_t i = 0; e && i < e->variant_count; ++i)
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j)
                if (type_has_destructor_pred(m, caller, e->variants[i].payload_types[j], check_impure, parents, depth + 1))
                    return 1;
        return 0;
    }
    default:
        return 0;
    }
}

int mir_type_has_unverified_destructor(const MirModule *m, const MirFunc *caller, const MirType *t) {
    const MirType *parents[65];
    return type_has_destructor_pred(m, caller, t, 0, parents, 0);
}

int mir_type_has_impure_destructor(const MirModule *m, const MirType *t) {
    const MirType *parents[65];
    return type_has_destructor_pred(m, NULL, t, 1, parents, 0);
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
            if (in->op == MIR_OP_VEC_EDIT && in->has_dst_path) {
                const MirType *vt = mir_resolve_path_type(m, fn, &in->dst_path);
                if (vt && mir_type_drops_struct(m, vt->inner, s)) return 1;
            }
            if (in->op == MIR_OP_SLICE_COPY) {
                const MirType *dt = in->has_dst_path ? mir_resolve_path_type(m, fn, &in->dst_path) : NULL;
                const MirType *st = in->has_src_path ? mir_resolve_path_type(m, fn, &in->src_path) : NULL;
                if ((dt && mir_type_drops_struct(m, dt->inner, s)) ||
                    (st && mir_type_drops_struct(m, st->inner, s))) return 1;
            }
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

void check_cleanup_storage(const MirModule *m, const MirType *type, uint32_t line,
                                  const char *name, MirDiagList *diags) {
    if (has_untracked_cleanup_storage(m, type, 0))
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, line, name,
                     "this storage cannot track destruction of its elements", "use vec<T> or an inline array");
}

void check_cleanup_partial_move(const MirModule *m, const MirFunc *fn, const MirPath *path,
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

int check_path_bounds(const MirModule *m, const MirFunc *fn, const MirPath *p, uint32_t line,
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
            if ((ty->kind == MIR_TY_ARRAY || ty->kind == MIR_TY_SIMD) && pr->index_expr.kind == MIR_SYM_CONST) {
                if (pr->index_expr.value < 0 || (uint64_t)pr->index_expr.value >= ty->array_len) {
                    char msg[256];
                    snprintf(msg, sizeof(msg),
                             "constant %s index %lld out of bounds for %s of length %llu",
                             ty->kind == MIR_TY_ARRAY ? "array" : "SIMD lane",
                             (long long)pr->index_expr.value, ty->kind == MIR_TY_ARRAY ? "fixed array" : "vector",
                             (unsigned long long)ty->array_len);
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


int taint_visited_add(TaintVisited *v, const MirFunc *fn) {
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

int mir_trust_runtime_builtin(const MirModule *mod, const MirFunc *fn) {
    if (!mod || !fn || !fn->is_runtime_builtin) return 0;
    if (mod->release_mode) return 1;
    /* The fixed-buffer printers are trusted I/O boundaries in whole-module
     * verification. Raw C strings and float formatting have additional risks. */
    return mod->verify_all && (fn->assurance.effect_mask & WKY_EFF_STDOUT) &&
           strcmp(fn->name, "__wky_print_cstr") && strncmp(fn->name, "__wky_print_f64", 15);
}

static uint32_t taint_dfs(const MirModule *m, const MirFunc *fn, TaintVisited *visited) {
    if (!fn || !taint_visited_add(visited, fn)) return 0;
    uint32_t t = 0;
    if (fn->assurance.is_draft) t |= WKY_TAINT_DRAFT;
    if ((fn->assurance.has_unverified_ffi || fn->is_extern) &&
        !mir_trust_runtime_builtin(m, fn))
        t |= WKY_TAINT_UNVERIFIED_FFI;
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

static uint32_t extern_inferred_effects(const MirFunc *fn) {
    if (!fn || !fn->is_extern) return 0u;
    if (fn->assurance.has_explicit_effects) return fn->assurance.effect_mask;
    if (fn->is_runtime_builtin) return fn->assurance.effect_mask;
    return fn->assurance.is_noalloc ? (WKY_EFF_ALL & ~WKY_EFF_ALLOC) : WKY_EFF_ALL;
}

static uint32_t callee_call_effects(const MirFunc *callee, const char *name) {
    uint32_t e = 0u;
    if (!name) return e;
    if (!strncmp(name, "wky_fs_", 7)) e |= WKY_EFF_FS | WKY_EFF_SYSCALL;
    else if (!strncmp(name, "wky_net_", 8)) e |= WKY_EFF_NET | WKY_EFF_SYSCALL;
    else if (!strncmp(name, "wky_proc_", 9)) e |= WKY_EFF_SYSCALL;
    else if (!strncmp(name, "wky_clock_", 10)) e |= WKY_EFF_CLOCK | WKY_EFF_SYSCALL;
    else if (!strcmp(name, "wky_mutex_lock") || !strcmp(name, "wky_mutex_lock_pair") ||
             !strcmp(name, "wky_mutex_wait") || !strcmp(name, "wky_shard_lock"))
        e |= WKY_EFF_SYNC | WKY_EFF_BLOCKING | WKY_EFF_SYSCALL;
    else if (!strncmp(name, "wky_mutex_", 10) || !strncmp(name, "wky_shard_", 10))
        e |= WKY_EFF_SYNC | WKY_EFF_SYSCALL;
    else if (!strcmp(name, "wky_chan_recv") || !strcmp(name, "wky_chan_send"))
        e |= WKY_EFF_SYNC | WKY_EFF_BLOCKING | WKY_EFF_SYSCALL;
    else if (!strncmp(name, "wky_chan_", 9))
        e |= WKY_EFF_SYNC | WKY_EFF_SYSCALL;
    else if (!strncmp(name, "wky_atomic_wait", 15))
        e |= WKY_EFF_SYNC | WKY_EFF_BLOCKING | WKY_EFF_SYSCALL;
    else if (!strncmp(name, "wky_atomic_notify", 17))
        e |= WKY_EFF_SYNC | WKY_EFF_SYSCALL;
    else if (!strcmp(name, "pthread_mutex_lock") || !strcmp(name, "pthread_cond_wait") ||
             !strcmp(name, "pthread_join"))
        e |= WKY_EFF_SYNC | WKY_EFF_BLOCKING | WKY_EFF_SYSCALL;
    else if (!strncmp(name, "pthread_", 8))
        e |= WKY_EFF_SYNC | WKY_EFF_SYSCALL;
    else if (!strcmp(name, "printf") || !strcmp(name, "puts") || !strcmp(name, "putchar"))
        e |= WKY_EFF_STDOUT | WKY_EFF_SYSCALL;
    else if (!strcmp(name, "open") || !strcmp(name, "read") ||
             !strcmp(name, "write") || !strcmp(name, "close"))
        e |= WKY_EFF_FS | WKY_EFF_SYSCALL;
    else if (!strcmp(name, "sleep") || !strcmp(name, "usleep") || !strcmp(name, "nanosleep"))
        e |= WKY_EFF_BLOCKING | WKY_EFF_SYSCALL;
    else if (!strcmp(name, "syscall") || !strcmp(name, "mmap") || !strcmp(name, "munmap"))
        e |= WKY_EFF_SYSCALL;
    if (callee && !callee->is_extern) return 0u;
    return e;
}

static int inst_touches_mutable_global(const MirFunc *fn, const MirInst *in) {
    if (in->op == MIR_OP_GLOBAL_STORE) return 1;
    if (in->has_dst_path && in->dst_path.root_local < fn->local_count &&
        fn->locals[in->dst_path.root_local].is_global &&
        !fn->locals[in->dst_path.root_local].is_const)
        return 1;
    if (in->has_src_path && in->src_path.root_local < fn->local_count &&
        fn->locals[in->src_path.root_local].is_global &&
        !fn->locals[in->src_path.root_local].is_const)
        return 1;
    if (in->has_src2_path && in->src2_path.root_local < fn->local_count &&
        fn->locals[in->src2_path.root_local].is_global &&
        !fn->locals[in->src2_path.root_local].is_const)
        return 1;
    for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
        if (in->args[ai].path.root_local < fn->local_count &&
            fn->locals[in->args[ai].path.root_local].is_global &&
            !fn->locals[in->args[ai].path.root_local].is_const)
            return 1;
    }
    return 0;
}

static int term_touches_mutable_global(const MirFunc *fn, const MirTerm *t) {
    if (t->kind == MIR_TERM_COND_BR && t->cond_local < fn->local_count &&
        fn->locals[t->cond_local].is_global && !fn->locals[t->cond_local].is_const)
        return 1;
    if ((t->kind == MIR_TERM_RET || t->kind == MIR_TERM_FAULT_RET) &&
        t->has_ret_path && t->ret_path.root_local < fn->local_count &&
        fn->locals[t->ret_path.root_local].is_global && !fn->locals[t->ret_path.root_local].is_const)
        return 1;
    return 0;
}

static uint32_t inst_direct_effects(const MirModule *m, const MirFunc *fn, const MirInst *in) {
    uint32_t e = 0u;
    if (inst_touches_mutable_global(fn, in)) e |= WKY_EFF_GLOBAL;
    if (in->op == MIR_OP_ALLOC || in->op == MIR_OP_VEC_NEW ||
        in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE ||
        (in->op == MIR_OP_VEC_EDIT && (in->int_imm & MIR_VEC_EDIT_KIND_MASK) != MIR_VEC_DRAIN) ||
        in->op == MIR_OP_FREEZE)
        e |= WKY_EFF_ALLOC;
    else if (in->op == MIR_OP_LOCK_ACQUIRE || in->op == MIR_OP_CHAN_RECV ||
             in->op == MIR_OP_TASK_SCOPE_JOIN || in->op == MIR_OP_ATOMIC_WAIT)
        e |= WKY_EFF_SYNC | WKY_EFF_BLOCKING | WKY_EFF_SYSCALL;
    else if (in->op == MIR_OP_SEND || in->op == MIR_OP_LOCK_RELEASE ||
             in->op == MIR_OP_TASK_SCOPE_BEGIN || in->op == MIR_OP_TASK_SPAWN ||
             in->op == MIR_OP_ATOMIC_NOTIFY)
        e |= WKY_EFF_SYNC | WKY_EFF_SYSCALL;
    else if (in->op == MIR_OP_ATOMIC_LOAD || in->op == MIR_OP_ATOMIC_STORE ||
             in->op == MIR_OP_ATOMIC_CAS || in->op == MIR_OP_ATOMIC_RMW ||
             in->op == MIR_OP_ATOMIC_FENCE ||
             in->op == MIR_OP_CANCEL_CHECK || in->op == MIR_OP_REQUEST_CANCEL)
        e |= WKY_EFF_SYNC;
    else if (in->op == MIR_OP_BOX_LAMBDA_NEW) {
        if (in->int_imm > 0) e |= WKY_EFF_ALLOC;
    } else if (in->op == MIR_OP_BOX_LAMBDA_CALL) {
        const MirType *ct = in->has_src_path ? mir_resolve_path_type(m, fn, &in->src_path) : NULL;
        if (ct && ct->kind == MIR_TY_BOX_LAMBDA && ct->has_effect_bound)
            e |= ct->effect_bound;
        else
            e |= WKY_EFF_FFI;
    } else if (in->op == MIR_OP_CALL_INDIRECT) {
        const MirType *ct = in->has_src_path ? mir_resolve_path_type(m, fn, &in->src_path) : NULL;
        if (ct && ct->kind == MIR_TY_CALLBACK && ct->has_effect_bound)
            e |= ct->effect_bound;
        else
            e |= WKY_EFF_FFI;
    } else if (in->op != MIR_OP_GLOBAL_STORE && writes_external_memory(m, fn, in)) {
        e |= WKY_EFF_FFI;
    }
    else if (in->op == MIR_OP_INTRINSIC && in->callee_name &&
             !strncmp(in->callee_name, "__wky_print_", 12))
        e |= WKY_EFF_STDOUT;
    return e;
}

static uint32_t effect_dfs(const MirModule *m, const MirFunc *fn, TaintVisited *visited) {
    if (!fn || !taint_visited_add(visited, fn)) return 0;
    uint32_t e = fn->is_extern ? extern_inferred_effects(fn)
                               : (fn->block_count == 0 ? fn->assurance.effect_mask : 0u);
    if (!m) return e;
    for (const MirStruct *s = m->structs; s; s = s->next)
        if (s->destructor && mir_func_may_drop_struct(m, fn, s)) e |= effect_dfs(m, s->destructor, visited);
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            e |= inst_direct_effects(m, fn, in);
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                if (callee) {
                    e |= effect_dfs(m, callee, visited);
                    if (callee->is_extern) e |= callee_call_effects(callee, in->callee_name);
                }
            }
        }
        if (term_touches_mutable_global(fn, &blk->term)) e |= WKY_EFF_GLOBAL;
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

static const char *eff_base_file(const MirModule *m) {
    const char *f = (m && m->source_file && m->source_file[0]) ? m->source_file : "<source>";
    const char *sl = strrchr(f, '/');
    return sl ? sl + 1 : f;
}

typedef struct {
    const char *caller;
    const char *target;
    uint32_t line;
} EffPathFrame;

static const char *describe_direct_inst_effect(const MirInst *in, uint32_t hit) {
    if (hit & WKY_EFF_GLOBAL) return "mutable global";
    if (hit & WKY_EFF_ALLOC) return in->callee_name ? in->callee_name : "allocation";
    if (hit & WKY_EFF_BLOCKING) {
        if (in->op == MIR_OP_LOCK_ACQUIRE) return "lock acquire";
        if (in->op == MIR_OP_CHAN_RECV) return "channel receive";
        if (in->op == MIR_OP_TASK_SCOPE_JOIN) return "task scope join";
        if (in->op == MIR_OP_ATOMIC_WAIT) return "atomic_wait";
        return in->callee_name ? in->callee_name : "blocking op";
    }
    if (hit & WKY_EFF_STDOUT) return in->callee_name ? in->callee_name : "stdout";
    if (hit & WKY_EFF_STDERR) return in->callee_name ? in->callee_name : "stderr";
    if (hit & WKY_EFF_FFI) return in->op == MIR_OP_CALL_INDIRECT ? "<indirect call>" : "raw memory write";
    if (hit & WKY_EFF_SYNC) return "sync op";
    return in->callee_name ? in->callee_name : "effectful op";
}

static int find_effect_path_dfs(const MirModule *m, const MirFunc *fn, uint32_t want_mask,
                                TaintVisited *visited, EffPathFrame *frames,
                                uint32_t depth, uint32_t max_depth, uint32_t *out_depth) {
    if (!fn || !want_mask || depth >= max_depth || !taint_visited_add(visited, fn)) return 0;
    const char *fname = fn->name ? fn->name : "<fn>";
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            uint32_t de = inst_direct_effects(m, fn, in);
            if ((de & want_mask) != 0) {
                frames[depth] = (EffPathFrame){ fname, describe_direct_inst_effect(in, de & want_mask), in->line };
                *out_depth = depth + 1;
                return 1;
            }
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                if (!callee) continue;
                uint32_t ce = callee->is_extern
                    ? (extern_inferred_effects(callee) | callee_call_effects(callee, in->callee_name))
                    : 0u;
                if (callee->is_extern && (ce & want_mask) != 0) {
                    frames[depth] = (EffPathFrame){ fname, in->callee_name, in->line };
                    *out_depth = depth + 1;
                    return 1;
                }
                if (!callee->is_extern) {
                    frames[depth] = (EffPathFrame){ fname, in->callee_name, in->line };
                    if (find_effect_path_dfs(m, callee, want_mask, visited, frames,
                                             depth + 1, max_depth, out_depth))
                        return 1;
                }
            }
        }
        if ((want_mask & WKY_EFF_GLOBAL) && term_touches_mutable_global(fn, &blk->term)) {
            frames[depth] = (EffPathFrame){ fname, "mutable global", blk->term.line };
            *out_depth = depth + 1;
            return 1;
        }
    }
    for (const MirStruct *s = m ? m->structs : NULL; s; s = s->next) {
        if (s->destructor && mir_func_may_drop_struct(m, fn, s)) {
            frames[depth] = (EffPathFrame){ fname, s->destructor->name ? s->destructor->name : "destroy", fn->line };
            if (find_effect_path_dfs(m, s->destructor, want_mask, visited, frames,
                                     depth + 1, max_depth, out_depth))
                return 1;
        }
    }
    return 0;
}

int mir_find_effect_path(const MirModule *m, const MirFunc *fn, uint32_t want_mask,
                         char *buf, size_t cap) {
    if (!buf || cap == 0) return 0;
    buf[0] = '\0';
    if (!m || !fn || !want_mask) return 0;
    TaintVisited visited = {0};
    visited.items = visited.inline_buf;
    visited.cap = sizeof(visited.inline_buf) / sizeof(*visited.inline_buf);
    EffPathFrame frames[32];
    uint32_t depth = 0;
    int found = find_effect_path_dfs(m, fn, want_mask, &visited, frames, 0, 32, &depth);
    if (visited.heap_owned) free(visited.items);
    if (!found || depth == 0) return 0;
    const char *file = eff_base_file(m);
    size_t pos = 0;
    for (uint32_t i = 0; i < depth && pos + 1 < cap; ++i) {
        pos += (size_t)snprintf(buf + pos, cap - pos,
                                "\n  %s calls %s    %s:%u",
                                frames[i].caller, frames[i].target, file, frames[i].line);
    }
    return 1;
}

const char *find_unknown_alloc_effect(const MirModule *m, const MirFunc *fn, TaintVisited *visited) {
    if (!fn || !taint_visited_add(visited, fn)) return NULL;
    if (fn->assurance.has_unverified_ffi &&
        !(fn->assurance.is_trusted_extern && fn->assurance.is_noalloc))
        return fn->name;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *block = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < block->inst_count; ++ii) {
            const MirInst *in = &block->insts[ii];
            if (in->op == MIR_OP_CALL_INDIRECT || in->op == MIR_OP_BOX_LAMBDA_CALL) {
                const MirType *ct = in->has_src_path ? mir_resolve_path_type(m, fn, &in->src_path) : NULL;
                if (ct && (ct->kind == MIR_TY_CALLBACK || ct->kind == MIR_TY_BOX_LAMBDA) &&
                    ct->has_effect_bound && !(ct->effect_bound & WKY_EFF_ALLOC))
                    continue;
                return "<indirect call>";
            }
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const char *name = find_unknown_alloc_effect(m, mir_find_func(m, in->callee_name), visited);
                if (name) return name;
            }
        }
    }
    return NULL;
}


/* Transitive check for trapping heap allocations (`own`/`heap`/`shared`/`vec_push`/unchecked `vec_reserve`) under @fallible_alloc. */
static int has_trapping_alloc_dfs(const MirModule *m, const MirFunc *fn, TaintVisited *visited,
                                  int allow_proved_vec_edit) {
    if (!fn || !taint_visited_add(visited, fn)) return 0;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_VEC_RESERVE && in->dst_local == MIR_NO_LOCAL) return 1;
            if (in->op == MIR_OP_VEC_PUSH && !allow_proved_vec_edit) return 1;
            if (in->op == MIR_OP_VEC_EDIT && in->dst_local == MIR_NO_LOCAL &&
                (in->int_imm & MIR_VEC_EDIT_KIND_MASK) != MIR_VEC_DRAIN &&
                !allow_proved_vec_edit) return 1;
            if (in->op == MIR_OP_BOX_LAMBDA_NEW && in->int_imm > 0) return 1;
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
                if (callee && has_trapping_alloc_dfs(m, callee, visited, allow_proved_vec_edit)) return 1;
            }
        }
    }
    return 0;
}

static int has_unknown_alloc_dfs(const MirModule *m, const MirFunc *fn, TaintVisited *visited) {
    if (!fn || !taint_visited_add(visited, fn)) return 0;
    if (fn->is_extern)
        return !(fn->assurance.is_noalloc || fn->assurance.is_fallible_alloc ||
                 mir_trust_runtime_builtin(m, fn));
    if (fn->assurance.has_unverified_ffi) return 1;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_CALL_INDIRECT || in->op == MIR_OP_BOX_LAMBDA_CALL) {
                const MirType *ct = in->has_src_path ? mir_resolve_path_type(m, fn, &in->src_path) : NULL;
                if (ct && (ct->kind == MIR_TY_CALLBACK || ct->kind == MIR_TY_BOX_LAMBDA) &&
                    ct->has_effect_bound && !(ct->effect_bound & WKY_EFF_ALLOC))
                    continue;
                return 1;
            }
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                if (!callee || has_unknown_alloc_dfs(m, callee, visited)) return 1;
            }
        }
    }
    return 0;
}

int mir_func_has_unknown_alloc(const MirModule *m, const MirFunc *fn) {
    TaintVisited visited;
    visited.items = visited.inline_buf;
    visited.count = 0;
    visited.cap = 256;
    visited.heap_owned = 0;
    int hit = has_unknown_alloc_dfs(m, fn, &visited);
    if (visited.heap_owned) free(visited.items);
    return hit;
}

int mir_func_has_trapping_alloc_ex(const MirModule *m, const MirFunc *fn, int allow_proved_vec_edit) {
    TaintVisited visited;
    visited.items = visited.inline_buf;
    visited.count = 0;
    visited.cap = 256;
    visited.heap_owned = 0;
    int hit = has_trapping_alloc_dfs(m, fn, &visited, allow_proved_vec_edit);
    if (visited.heap_owned) free(visited.items);
    return hit;
}

int mir_func_has_trapping_alloc(const MirModule *m, const MirFunc *fn) {
    return mir_func_has_trapping_alloc_ex(m, fn, 0);
}

/* Transitive check for mutable module-global access (forbidden in @secret). */
static int has_global_access_dfs_ex(const MirModule *m, const MirFunc *fn, int mutable_only, TaintVisited *visited) {
    if (!fn || !taint_visited_add(visited, fn)) return 0;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_GLOBAL_STORE) return 1;
            if (in->has_dst_path && in->dst_path.root_local < fn->local_count &&
                fn->locals[in->dst_path.root_local].is_global &&
                (!mutable_only || !fn->locals[in->dst_path.root_local].is_const))
                return 1;
            if (in->has_src_path && in->src_path.root_local < fn->local_count &&
                fn->locals[in->src_path.root_local].is_global &&
                (!mutable_only || !fn->locals[in->src_path.root_local].is_const))
                return 1;
            if (in->has_src2_path && in->src2_path.root_local < fn->local_count &&
                fn->locals[in->src2_path.root_local].is_global &&
                (!mutable_only || !fn->locals[in->src2_path.root_local].is_const))
                return 1;
            for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                if (in->args[ai].path.root_local < fn->local_count &&
                    fn->locals[in->args[ai].path.root_local].is_global &&
                    (!mutable_only || !fn->locals[in->args[ai].path.root_local].is_const))
                    return 1;
            }
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                if (callee && has_global_access_dfs_ex(m, callee, mutable_only, visited)) return 1;
            }
        }
        const MirTerm *t = &blk->term;
        if (t->kind == MIR_TERM_COND_BR && t->cond_local < fn->local_count &&
            fn->locals[t->cond_local].is_global &&
            (!mutable_only || !fn->locals[t->cond_local].is_const))
            return 1;
        if ((t->kind == MIR_TERM_RET || t->kind == MIR_TERM_FAULT_RET) &&
            t->has_ret_path && t->ret_path.root_local < fn->local_count &&
            fn->locals[t->ret_path.root_local].is_global &&
            (!mutable_only || !fn->locals[t->ret_path.root_local].is_const))
            return 1;
    }
    return 0;
}

int mir_func_has_global_access(const MirModule *m, const MirFunc *fn) {
    TaintVisited visited;
    visited.items = visited.inline_buf;
    visited.count = 0;
    visited.cap = 256;
    visited.heap_owned = 0;
    int hit = has_global_access_dfs_ex(m, fn, 0, &visited);
    if (visited.heap_owned) free(visited.items);
    return hit;
}

int mir_func_has_mutable_global_access(const MirModule *m, const MirFunc *fn) {
    TaintVisited visited;
    visited.items = visited.inline_buf;
    visited.count = 0;
    visited.cap = 256;
    visited.heap_owned = 0;
    int hit = has_global_access_dfs_ex(m, fn, 1, &visited);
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
            if (in->op == MIR_OP_SEND || in->op == MIR_OP_TASK_SPAWN ||
                in->op == MIR_OP_TASK_SCOPE_BEGIN || in->op == MIR_OP_CHAN_RECV) return 1;
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                if (callee && has_thread_send_dfs(m, callee, visited)) return 1;
            }
        }
    }
    return 0;
}

int mir_func_has_thread_send(const MirModule *m, const MirFunc *fn) {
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


void space_alloc_dfs(const MirModule *m, const MirFunc *fn,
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
            if (in->op == MIR_OP_BOX_LAMBDA_NEW && in->int_imm > 0) {
                if (in_loop < 0) in_loop = block_in_cfg_loop(fn, bi);
                if (in_loop) {
                    acc->has_dyn = 1;
                } else {
                    const MirType *st = in->has_src_path ? mir_resolve_path_type(m, fn, &in->src_path) : NULL;
                    uint64_t b = st ? mir_type_est_bytes(m, st, 0) : 8;
                    if (b == 0) b = 1;
                    if (acc->bytes > UINT64_MAX - b) acc->overflow = 1;
                    else acc->bytes += b;
                }
            }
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

int type_has_mut_view(const MirModule *m, const MirType *t, uint32_t depth) {
    if (!t || depth > 32) return 0;
    if ((t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_VIEW_SLICE || t->kind == MIR_TY_STRIDE) &&
        t->access == MIR_ORIGIN_MUT)
        return 1;
    if (t->kind == MIR_TY_VEC || t->kind == MIR_TY_ARRAY || t->kind == MIR_TY_OPTION ||
        t->kind == MIR_TY_HEAP || t->kind == MIR_TY_OWNER ||
        t->kind == MIR_TY_SHARED || t->kind == MIR_TY_ATOMIC_SHARED)
        return type_has_mut_view(m, t->inner, depth + 1);
    if (t->kind == MIR_TY_RESULT)
        return type_has_mut_view(m, t->inner, depth + 1) ||
               type_has_mut_view(m, t->error, depth + 1);
    if (t->kind == MIR_TY_STRUCT && m) {
        const MirStruct *s = mir_find_struct(m, t->name);
        for (uint32_t i = 0; s && i < s->field_count; ++i)
            if (type_has_mut_view(m, s->fields[i].type, depth + 1)) return 1;
    } else if (t->kind == MIR_TY_ENUM && m) {
        const MirEnum *e = mir_find_enum(m, t->name);
        for (uint32_t i = 0; e && i < e->variant_count; ++i)
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j)
                if (type_has_mut_view(m, e->variants[i].payload_types[j], depth + 1)) return 1;
    }
    return 0;
}

static int type_has_secret(const MirType *t, uint32_t depth) {
    if (!t || depth > 32) return 0;
    if (t->is_secret) return 1;
    return type_has_secret(t->inner, depth + 1) || type_has_secret(t->error, depth + 1);
}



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

int check_value_layouts(const MirModule *m, MirDiagList *diags) {
    uint32_t count = m->struct_count;
    for (const MirEnum *e = m->enums; e; e = e->next)
        if (e->type_param_count == 0) count++;
    if (!count) return 1;
    Arena work;
    arena_init(&work, 4096);
    LayoutNode *nodes = arena_alloc(&work, count * sizeof(*nodes));
    uint32_t i = 0;
    for (const MirStruct *s = m->structs; s; s = s->next) nodes[i++] = (LayoutNode){ .record = s };
    for (const MirEnum *e = m->enums; e; e = e->next)
        if (e->type_param_count == 0) nodes[i++] = (LayoutNode){ .tagged = e };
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
    case MIR_TY_I8: case MIR_TY_I16: case MIR_TY_I32: case MIR_TY_I64: case MIR_TY_I128:
    case MIR_TY_U8: case MIR_TY_U16: case MIR_TY_U32: case MIR_TY_U64: case MIR_TY_U128:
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

void check_c_signature(const MirModule *m, const MirFunc *fn, MirDiagList *diags) {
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

void check_type_defined(const MirModule *m, const MirType *t, uint32_t line,
                               const char *who, MirDiagList *diags, unsigned depth) {
    if (!t || depth > 64) return;
    switch (t->kind) {
    case MIR_TY_STRUCT:
        if (t->name && !mir_find_struct(m, t->name) && !mir_find_enum(m, t->name)) {
            char msg[256];
            snprintf(msg, sizeof(msg), "unknown type '%s'", t->name);
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, line, who ? who : "<module>", msg,
                         "declare the struct/enum/type alias or check spelling (use `auto` for type inference)");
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
    case MIR_TY_ARRAY: {
        uint64_t elem_bytes = mir_type_est_bytes(m, t->inner, 0);
        if (elem_bytes && t->array_len > (uint64_t)INT64_MAX / elem_bytes)
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, line, who, "fixed array storage size exceeds the supported size", NULL);
        check_type_defined(m, t->inner, line, who, diags, depth + 1);
        break;
    }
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

int check_struct_laws(const MirModule *m, MirDiagList *diags) {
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
            /* Read-only view law: forbid mut borrows stored inside `view struct`s.
             * Anonymous $$tuple pairs returned by `mut s.split_at`/`try_split_at` are not view structs;
             * outer named structs still recurse via type_has_mut_view and remain strictly read-only. */
            if (s->is_view && !s->is_lambda &&
                (!s->name || strncmp(s->name, "$$tuple$$", 9) != 0) &&
                type_has_mut_view(m, ft, 0)) {
                mir_diag_add(diags, MIR_ERR_ORIGIN_BOUNDARY, 0, s->name,
                             "view struct cannot contain `mut` borrowed fields (views are strictly read-only)",
                             "store immutable slices/refs or indices instead");
            }
            /* Secret ABI segregation: forbid mixing secret<T> inside public / @c_layout structs. */
            if (s->is_c_layout && type_has_secret(ft, 0)) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, 0, s->name,
                             "secret<T> fields cannot be mixed into @c_layout public ABI structs",
                             "segregate secret state into a dedicated private struct");
            }
        }
    }
    return (diags ? diags->count : 0) == before;
}

int check_enum_tags(const MirModule *m, MirDiagList *diags) {
    int ok = 1;
    for (const MirEnum *e = m->enums; e; e = e->next) {
        if (e->type_param_count > 0 || !e->has_payload) continue;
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
    case MIR_TY_BOX_LAMBDA: return 24;
    case MIR_TY_I128: case MIR_TY_U128: return 16;
    case MIR_TY_ATOMIC:
        return mir_type_est_bytes(m, t->inner, depth + 1);
    case MIR_TY_VIEW_SLICE: return 16;
    case MIR_TY_STRIDE: return 24;
    case MIR_TY_VEC: return 24;
    case MIR_TY_ARRAY: {
        uint64_t elem_bytes = mir_type_est_bytes(m, t->inner, depth + 1);
        uint64_t total;
        return __builtin_mul_overflow(t->array_len, elem_bytes, &total) ? UINT64_MAX : total;
    }
    case MIR_TY_STRUCT: {
        const MirStruct *s = t->name ? mir_find_struct(m, t->name) : NULL;
        if (!s || s->field_count == 0) return 8;
        uint64_t sum = 0;
        for (uint32_t i = 0; i < s->field_count; ++i)
            if (__builtin_add_overflow(sum, mir_type_est_bytes(m, s->fields[i].type, depth + 1), &sum))
                return UINT64_MAX;
        return sum ? sum : 8;
    }
    default: return 8;
    }
}

void check_nominal_value_type(const MirFunc *fn, const MirType *dst, const MirType *src,
                                     uint32_t line, MirDiagList *diags) {
    if (!dst || !src || mir_types_equal(dst, src)) return;
    if (dst->kind == MIR_TY_ARRAY || src->kind == MIR_TY_ARRAY) {
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, line, fn->name,
                     "fixed array length and element type must match", NULL);
        return;
    }
    if (dst->kind == MIR_TY_VEC || dst->kind == MIR_TY_OWNER) {
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, line, fn->name,
                     "container type and element type must match", NULL);
        return;
    }
    if (dst->kind != src->kind) {
        if (mir_type_is_scalar(dst) && mir_type_is_scalar(src) &&
            dst->kind != MIR_TY_ENUM && src->kind != MIR_TY_ENUM) return;
        char message[160];
        snprintf(message, sizeof(message), "cannot implicitly convert %s to %s",
                 mir_type_kind_name(src->kind), mir_type_kind_name(dst->kind));
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, line, fn->name, message, NULL);
        return;
    }
    if (dst->kind == MIR_TY_OPTION || dst->kind == MIR_TY_RESULT) {
        check_nominal_value_type(fn, dst->inner, src->inner, line, diags);
        if (dst->kind == MIR_TY_RESULT)
            check_nominal_value_type(fn, dst->error, src->error, line, diags);
        return;
    }
    if (dst->kind == MIR_TY_STRUCT || dst->kind == MIR_TY_ENUM)
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, line, fn->name,
                     dst->kind == MIR_TY_STRUCT ? "cannot convert between distinct struct types"
                                                : "cannot convert between distinct enum types", NULL);
}

int is_borrow_type(const MirType *type) {
    return type && (type->kind == MIR_TY_VIEW_REF || type->kind == MIR_TY_VIEW_SLICE || type->kind == MIR_TY_STRIDE);
}

int path_crosses_readonly_view(const MirModule *m, const MirFunc *fn, const MirPath *path) {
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

int takes_unaligned_packed_address(const MirModule *m, const MirFunc *fn, const MirPath *path) {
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

