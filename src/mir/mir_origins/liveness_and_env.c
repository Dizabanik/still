#include "mir_origins_internal.h"



OrigEnv oenv_clone(Arena *arena, const OrigEnv *src) {
    OrigEnv dst;
    uint32_t lc = src->local_count;
    dst.local_count = lc;
    dst.ref_origin = arena_alloc(arena, sizeof(*dst.ref_origin) * (lc ? lc : 1));
    dst.elem_origin = arena_alloc(arena, sizeof(*dst.elem_origin) * (lc ? lc : 1));
    dst.suspended_by = arena_alloc(arena, sizeof(*dst.suspended_by) * (lc ? lc : 1));
    dst.ended_loans = arena_alloc(arena, lc ? lc : 1);
    dst.loan_line = arena_alloc(arena, sizeof(*dst.loan_line) * (lc ? lc : 1));
    dst.loan_col = arena_alloc(arena, sizeof(*dst.loan_col) * (lc ? lc : 1));
    if (lc) {
        memcpy(dst.suspended_by, src->suspended_by, sizeof(*dst.suspended_by) * lc);
        memcpy(dst.ended_loans, src->ended_loans, lc);
        memcpy(dst.loan_line, src->loan_line, sizeof(*dst.loan_line) * lc);
        memcpy(dst.loan_col, src->loan_col, sizeof(*dst.loan_col) * lc);
    }
    for (uint32_t i = 0; i < lc; ++i) {
        mir_origin_set_init(&dst.ref_origin[i]);
        mir_origin_set_union(arena, &dst.ref_origin[i], &src->ref_origin[i]);
        mir_origin_set_init(&dst.elem_origin[i]);
        mir_origin_set_union(arena, &dst.elem_origin[i], &src->elem_origin[i]);
    }
    return dst;
}

int oenv_merge(Arena *arena, OrigEnv *dst, const OrigEnv *inc) {
    int changed = 0;
    for (uint32_t i = 0; i < dst->local_count; ++i) {
        changed |= mir_origin_set_union(arena, &dst->ref_origin[i], &inc->ref_origin[i]);
        changed |= mir_origin_set_union(arena, &dst->elem_origin[i], &inc->elem_origin[i]);
        unsigned char el = dst->ended_loans[i] & inc->ended_loans[i];
        if (el != dst->ended_loans[i]) { dst->ended_loans[i] = el; changed = 1; }
        /* Conservative join: if suspended on either path, treat as suspended. */
        if (dst->suspended_by[i] == MIR_NO_LOCAL && inc->suspended_by[i] != MIR_NO_LOCAL) {
            dst->suspended_by[i] = inc->suspended_by[i];
            changed = 1;
        }
    }
    return changed;
}

static void bitset_set(unsigned char *bs, uint32_t id) { bs[id >> 3] |= (unsigned char)(1u << (id & 7)); }
static int bitset_get(const unsigned char *bs, uint32_t id) { return (bs[id >> 3] >> (id & 7)) & 1; }

void inst_use_def(const MirInst *in, unsigned char *use, unsigned char *def, uint32_t lc) {
    if (in->has_src_path && in->src_path.root_local < lc) bitset_set(use, in->src_path.root_local);
    if (in->has_src2_path && in->src2_path.root_local < lc) bitset_set(use, in->src2_path.root_local);
    if ((in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE || in->op == MIR_OP_ORIGIN_JOIN ||
         in->op == MIR_OP_SLICE_COPY || in->op == MIR_OP_SLICE_FILL || in->op == MIR_OP_SLICE_SORT ||
         in->op == MIR_OP_VEC_EDIT || in->op == MIR_OP_SIMD_STORE || in->op == MIR_OP_SIMD_MASKED_STORE ||
         in->op == MIR_OP_SIMD_SCATTER ||
         in->dst_path.proj_count) &&
        in->has_dst_path && in->dst_path.root_local < lc)
        bitset_set(use, in->dst_path.root_local);
    if (in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT ||
        in->op == MIR_OP_BOX_LAMBDA_CALL ||
        in->op == MIR_OP_ENUM_CONSTRUCT || in->op == MIR_OP_SLICE_SUB || in->op == MIR_OP_SLICE_COPY ||
        in->op == MIR_OP_VEC_EDIT ||
        in->op == MIR_OP_INTRINSIC) {
        for (uint32_t i = 0; i < in->arg_count; ++i) {
            if (in->args[i].path.root_local < lc) bitset_set(use, in->args[i].path.root_local);
            for (uint32_t c = 0; c < in->args[i].capture_root_count; ++c)
                if (in->args[i].capture_roots[c] < lc) bitset_set(use, in->args[i].capture_roots[c]);
        }
    }
    if (in->op == MIR_OP_END_LOAN && in->dst_local < lc) {
        bitset_set(def, in->dst_local);
        return;
    }
    if (in->op == MIR_OP_END_SCOPE) return;
    if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT || in->op == MIR_OP_SLICE_SPLIT) &&
        in->has_dst_path && in->dst_path.proj_count == 0 && in->dst_path.root_local < lc) {
        bitset_set(def, in->dst_path.root_local);
    }
    if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
        in->op != MIR_OP_END_LOAN && in->op != MIR_OP_VEC_PUSH) {
        bitset_set(def, in->dst_local);
    }
}

void compute_live_out(Arena *arena, const MirFunc *fn,
                             unsigned char ***live_in_out, unsigned char ***live_out_out,
                             uint32_t bytes) {
    uint32_t bc = fn->block_count, lc = fn->local_count;
    unsigned char **live_in = arena_alloc(arena, sizeof(*live_in) * bc);
    unsigned char **live_out = arena_alloc(arena, sizeof(*live_out) * bc);
    for (uint32_t i = 0; i < bc; ++i) {
        live_in[i] = arena_alloc(arena, bytes);
        live_out[i] = arena_alloc(arena, bytes);
        memset(live_in[i], 0, bytes);
        memset(live_out[i], 0, bytes);
    }
    unsigned char *cur = arena_alloc(arena, bytes);
    unsigned char *use = arena_alloc(arena, bytes);
    unsigned char *def = arena_alloc(arena, bytes);
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int bi = (int)bc - 1; bi >= 0; --bi) {
            memset(cur, 0, bytes);
            const MirTerm *t = &fn->blocks[bi].term;
            if (t->kind == MIR_TERM_BR && t->target < bc) {
                for (uint32_t k = 0; k < bytes; ++k) cur[k] |= live_in[t->target][k];
            } else if (t->kind == MIR_TERM_COND_BR) {
                if (t->target < bc)
                    for (uint32_t k = 0; k < bytes; ++k) cur[k] |= live_in[t->target][k];
                if (t->else_target < bc)
                    for (uint32_t k = 0; k < bytes; ++k) cur[k] |= live_in[t->else_target][k];
            } else if ((t->kind == MIR_TERM_RET || t->kind == MIR_TERM_FAULT_RET) && t->has_ret_path) {
                if (t->ret_path.root_local < lc) bitset_set(cur, t->ret_path.root_local);
            }
            if (t->kind == MIR_TERM_RET || t->kind == MIR_TERM_FAULT_RET) {
                for (uint32_t p = 0; p < fn->param_count; ++p)
                    if (fn->params[p].mode == MIR_MODE_MUT) bitset_set(cur, fn->params[p].local_id);
            }
            if (t->kind == MIR_TERM_COND_BR && t->cond_local < lc) bitset_set(cur, t->cond_local);
            for (uint32_t k = 0; k < bytes; ++k) {
                if (live_out[bi][k] != cur[k]) { live_out[bi][k] = cur[k]; changed = 1; }
            }
            for (int ii = (int)fn->blocks[bi].inst_count - 1; ii >= 0; --ii) {
                memset(use, 0, bytes);
                memset(def, 0, bytes);
                inst_use_def(&fn->blocks[bi].insts[ii], use, def, lc);
                for (uint32_t k = 0; k < bytes; ++k)
                    cur[k] = (unsigned char)((cur[k] & ~def[k]) | use[k]);
            }
            for (uint32_t k = 0; k < bytes; ++k) {
                if (live_in[bi][k] != cur[k]) { live_in[bi][k] = cur[k]; changed = 1; }
            }
        }
    }
    *live_in_out = live_in;
    *live_out_out = live_out;
}

int paths_syntactically_overlap(const MirPath *a, const MirPath *b) {
    if (!a || !b || a->root_local != b->root_local) return 0;
    uint32_t common = a->proj_count < b->proj_count ? a->proj_count : b->proj_count;
    for (uint32_t i = 0; i < common; ++i) {
        const MirProj *pa = &a->projs[i], *pb = &b->projs[i];
        if (pa->kind == MIR_PROJ_FIELD && pb->kind == MIR_PROJ_FIELD &&
            pa->field_index != pb->field_index)
            return 0;
        if (pa->kind == MIR_PROJ_INDEX && pb->kind == MIR_PROJ_INDEX &&
            pa->index_expr.kind == MIR_SYM_CONST && pb->index_expr.kind == MIR_SYM_CONST &&
            pa->index_expr.value != pb->index_expr.value)
            return 0;
        if (pa->kind == MIR_PROJ_RANGE && pb->kind == MIR_PROJ_RANGE)
            return pa->index_expr.value < pb->range_end && pb->index_expr.value < pa->range_end;
        if (pa->kind == MIR_PROJ_RANGE && pb->kind == MIR_PROJ_INDEX && pb->index_expr.kind == MIR_SYM_CONST)
            return pa->index_expr.value <= pb->index_expr.value && pb->index_expr.value < pa->range_end;
        if (pb->kind == MIR_PROJ_RANGE && pa->kind == MIR_PROJ_INDEX && pa->index_expr.kind == MIR_SYM_CONST)
            return pb->index_expr.value <= pa->index_expr.value && pa->index_expr.value < pb->range_end;
        if (pa->kind != pb->kind) return 1;
    }
    return 1;
}

void collect_combined_origins(Arena *arena, const OrigEnv *env, uint32_t local_id,
                                     MirOriginSet *out) {
    mir_origin_set_init(out);
    if (local_id >= env->local_count) return;
    mir_origin_set_union(arena, out, &env->ref_origin[local_id]);
    mir_origin_set_union(arena, out, &env->elem_origin[local_id]);
}

int can_contain_raw_pointer(const MirModule *m, const MirType *type, unsigned depth) {
    if (!type) return 0;
    if (depth > 32) return 1;
    switch (type->kind) {
    case MIR_TY_RAW_PTR:
        return 1;
    case MIR_TY_ARRAY: case MIR_TY_OPTION: case MIR_TY_VEC:
    case MIR_TY_OWNER: case MIR_TY_HEAP: case MIR_TY_SHARED: case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_ATOMIC:
        return can_contain_raw_pointer(m, type->inner, depth + 1);
    case MIR_TY_RESULT:
        return can_contain_raw_pointer(m, type->inner, depth + 1) ||
               can_contain_raw_pointer(m, type->error, depth + 1);
    case MIR_TY_STRUCT: {
        const MirStruct *s = mir_find_struct(m, type->name);
        for (uint32_t i = 0; s && i < s->field_count; ++i)
            if (can_contain_raw_pointer(m, s->fields[i].type, depth + 1)) return 1;
        return 0;
    }
    case MIR_TY_ENUM: {
        const MirEnum *e = mir_find_enum(m, type->name);
        for (uint32_t i = 0; e && i < e->variant_count; ++i)
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j)
                if (can_contain_raw_pointer(m, e->variants[i].payload_types[j], depth + 1)) return 1;
        return 0;
    }
    default:
        return 0;
    }
}

int retains_origins(const MirModule *m, const MirType *type) {
    return mir_type_is_view(m, type) || can_contain_raw_pointer(m, type, 0);
}

int is_integer_storage(const MirType *type) {
    if (!type) return 0;
    switch (type->kind) {
    case MIR_TY_I8: case MIR_TY_I16: case MIR_TY_I32: case MIR_TY_I64: case MIR_TY_I128:
    case MIR_TY_U8: case MIR_TY_U16: case MIR_TY_U32: case MIR_TY_U64: case MIR_TY_U128:
        return 1;
    default:
        return 0;
    }
}

/* Two-slot propagation: any origin written into `dst_local` (via VEC_PUSH,
 * ORIGIN_JOIN, STORE, or holds()) flows into `elem_origin[dst_local]` AND back
 * into `elem_origin[root]` for EVERY mutable root in `ref_origin[dst_local]`
 * transitively! */
void propagate_elem_origin(Arena *arena, OrigEnv *env, uint32_t dst_local,
                                  const MirOriginSet *new_os) {
    if (dst_local >= env->local_count || new_os->count == 0) return;
    uint32_t lc = env->local_count;
    uint32_t *stack = arena_alloc(arena, sizeof(*stack) * lc);
    unsigned char *seen = arena_alloc(arena, lc);
    memset(seen, 0, lc);
    uint32_t sp = 0;
    stack[sp++] = dst_local;
    seen[dst_local] = 1;
    while (sp > 0) {
        uint32_t cur = stack[--sp];
        mir_origin_set_union(arena, &env->elem_origin[cur], new_os);
        for (uint32_t i = 0; i < env->ref_origin[cur].count; ++i) {
            const MirOrigin *o = &env->ref_origin[cur].items[i];
            if (o->access != MIR_ORIGIN_MUT || o->root_local >= lc) continue;
            if (!seen[o->root_local]) {
                seen[o->root_local] = 1;
                stack[sp++] = o->root_local;
            }
        }
    }
}

void check_not_suspended(const MirFunc *fn, const OrigEnv *env, uint32_t root_local,
                                uint32_t allowed_borrower, uint32_t line, uint32_t col,
                                MirDiagList *diags) {
    if (root_local >= env->local_count) return;
    uint32_t susp = env->suspended_by[root_local];
    if (susp != MIR_NO_LOCAL && susp != allowed_borrower) {
        char msg[256], smsg[192];
        const char *sname = susp < fn->local_count ? fn->locals[susp].name : "?";
        uint32_t sl = (susp < env->local_count && env->loan_line[susp])
                          ? env->loan_line[susp]
                          : (susp < fn->local_count && fn->locals[susp].decl_line > 0
                                 ? (uint32_t)fn->locals[susp].decl_line : 0);
        uint32_t sc = (susp < env->local_count && env->loan_col[susp])
                          ? env->loan_col[susp]
                          : (susp < fn->local_count && fn->locals[susp].decl_col > 0
                                 ? (uint32_t)fn->locals[susp].decl_col : 1);
        snprintf(msg, sizeof(msg),
                 "cannot access `%s` while suspended by scoped `mut` reborrow `%s`",
                 fn->locals[root_local].name, sname);
        snprintf(smsg, sizeof(smsg), "scoped `mut` reborrow `%s` created here", sname);
        mir_diag_add_span(diags, MIR_ERR_EXCLUSIVITY, line, col, sl, sc, smsg, fn->name, msg,
                          "use the inner `with (mut ... as name)` binding until its scope ends");
    }
}

int origin_set_has_alloc_origin(const MirOriginSet *os) {
    if (!os) return 0;
    for (uint32_t i = 0; i < os->count; ++i)
        if (os->items[i].is_alloc_origin) return 1;
    return 0;
}

static int enum_has_payload(const MirModule *m, const MirType *ty) {
    if (!m || !ty || ty->kind != MIR_TY_ENUM || !ty->name) return 1;
    const MirEnum *e = mir_find_enum(m, ty->name);
    if (!e) return 1;
    for (uint32_t i = 0; i < e->variant_count; ++i)
        if (e->variants[i].payload_count > 0) return 1;
    return 0;
}

int type_carries_alloc_origin(const MirModule *m, const MirType *ty) {
    if (!ty) return 0;
    switch (ty->kind) {
    case MIR_TY_ENUM:
        return enum_has_payload(m, ty);
    case MIR_TY_STRUCT:
    case MIR_TY_OPTION:
    case MIR_TY_RESULT:
    case MIR_TY_VEC:
    case MIR_TY_OWNER:
    case MIR_TY_HEAP:
    case MIR_TY_SHARED:
    case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_ATOMIC:
    case MIR_TY_VIEW_REF:
    case MIR_TY_VIEW_SLICE:
    case MIR_TY_RAW_PTR:
        return 1;
    default:
        return 0;
    }
}

static int is_arena_invalidate_name(const char *name) {
    if (!name) return 0;
    return !strcmp(name, "arena_buf_reset") ||
           !strcmp(name, "arena_grow_reset") ||
           !strcmp(name, "arena_grow_reset_free_all") ||
           !strcmp(name, "arena_grow_reset_free_all_in") ||
           !strcmp(name, "arena_grow_destroy") ||
           !strcmp(name, "arena_grow_destroy_in") ||
           !strcmp(name, "col_ctx_arena_reset") ||
           !strcmp(name, "col_ctx_destroy");
}

int is_arena_invalidate_fn(const MirModule *m, const MirFunc *callee) {
    if (!callee) return 0;
    if (is_arena_invalidate_name(callee->name)) return 1;
    if (!m || callee->is_extern) return 0;
    const MirFunc *queue[64];
    uint32_t qcnt = 0;
    queue[qcnt++] = callee;
    for (uint32_t qi = 0; qi < qcnt; ++qi) {
        const MirFunc *f = queue[qi];
        if (is_arena_invalidate_name(f->name)) return 1;
        for (uint32_t bi = 0; bi < f->block_count; ++bi) {
            const MirBlock *blk = &f->blocks[bi];
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                if (in->op != MIR_OP_CALL || !in->callee_name) continue;
                if (is_arena_invalidate_name(in->callee_name)) return 1;
                const MirFunc *sub = mir_find_func(m, in->callee_name);
                if (!sub || sub->is_extern) continue;
                int seen = 0;
                for (uint32_t k = 0; k < qcnt; ++k) if (queue[k] == sub) { seen = 1; break; }
                if (!seen && qcnt < 64u) queue[qcnt++] = sub;
            }
        }
    }
    return 0;
}

static void check_origin_set_lock(const MirFunc *fn, const OrigEnv *env, uint32_t holder,
                                  const MirOriginSet *os, const MirPath *target,
                                  int is_write, int is_reset, uint32_t line, uint32_t col,
                                  int *hit, MirDiagList *diags) {
    if (*hit) return;
    for (uint32_t oi = 0; oi < os->count; ++oi) {
        const MirOrigin *o = &os->items[oi];
        if (holder == target->root_local && o->root_local == holder && o->path.proj_count == 0)
            continue;
        if (!paths_syntactically_overlap(&o->path, target)) continue;
        if (o->is_alloc_origin) {
            if (!is_reset) continue;
            char msg[256], smsg[192];
            uint32_t sl = (holder < env->local_count && env->loan_line[holder])
                              ? env->loan_line[holder]
                              : (fn->locals[holder].decl_line > 0 ? (uint32_t)fn->locals[holder].decl_line : 0);
            uint32_t sc = (holder < env->local_count && env->loan_col[holder])
                              ? env->loan_col[holder]
                              : (fn->locals[holder].decl_col > 0 ? (uint32_t)fn->locals[holder].decl_col : 1);
            snprintf(msg, sizeof(msg),
                     "cannot reset/destroy/move arena `%s` while live binding `%s` still depends on this arena generation",
                     target->root_local < fn->local_count ? fn->locals[target->root_local].name : "?",
                     fn->locals[holder].name);
            snprintf(smsg, sizeof(smsg), "binding `%s` allocated/derived from `%s` here",
                     fn->locals[holder].name,
                     target->root_local < fn->local_count ? fn->locals[target->root_local].name : "?");
            mir_diag_add_span(diags, MIR_ERR_ORIGIN_LOCK, line, col, sl, sc, smsg, fn->name, msg,
                              "drop or finish using the binding before resetting/destroying the arena, or allocate it in an outer output arena");
            *hit = 1;
            return;
        }
        if (is_write || o->access == MIR_ORIGIN_MUT) {
            char msg[256], smsg[192];
            uint32_t sl = (holder < env->local_count && env->loan_line[holder])
                              ? env->loan_line[holder]
                              : (fn->locals[holder].decl_line > 0 ? (uint32_t)fn->locals[holder].decl_line : 0);
            uint32_t sc = (holder < env->local_count && env->loan_col[holder])
                              ? env->loan_col[holder]
                              : (fn->locals[holder].decl_col > 0 ? (uint32_t)fn->locals[holder].decl_col : 1);
            snprintf(msg, sizeof(msg),
                     "cannot %s `%s` while live binding `%s` holds %s origin from it",
                     is_write ? "mutate/move/drop" : "read",
                     target->root_local < fn->local_count ? fn->locals[target->root_local].name : "?",
                     fn->locals[holder].name,
                     o->access == MIR_ORIGIN_MUT ? "exclusive `mut`" : "read-only");
            snprintf(smsg, sizeof(smsg), "conflicting %s loan/binding `%s` declared here",
                     o->access == MIR_ORIGIN_MUT ? "exclusive `mut`" : "read-only",
                     fn->locals[holder].name);
            mir_diag_add_span(diags, MIR_ERR_ORIGIN_LOCK, line, col, sl, sc, smsg, fn->name, msg,
                              "drop or overwrite the view before conflicting access or scope exit");
            *hit = 1;
            return;
        }
    }
}

void check_lock_conflict_ex(const MirFunc *fn, const OrigEnv *env,
                                   const unsigned char *live_after,
                                   const MirPath *target, int is_write, int is_reset,
                                   uint32_t ignore_local, uint32_t line, uint32_t col,
                                   MirDiagList *diags) {
    int hit = 0;
    for (uint32_t v = 0; v < fn->local_count && !hit; ++v) {
        if (v == ignore_local || env->ended_loans[v]) continue;
        if (!bitset_get(live_after, v)) continue;
        check_origin_set_lock(fn, env, v, &env->ref_origin[v], target, is_write, is_reset, line, col, &hit, diags);
        check_origin_set_lock(fn, env, v, &env->elem_origin[v], target, is_write, is_reset, line, col, &hit, diags);
    }
}

void check_lock_conflict(const MirFunc *fn, const OrigEnv *env,
                                const unsigned char *live_after,
                                const MirPath *target, int is_write,
                                uint32_t ignore_local, uint32_t line, uint32_t col,
                                MirDiagList *diags) {
    check_lock_conflict_ex(fn, env, live_after, target, is_write, 0, ignore_local, line, col, diags);
}

static int names_global(const MirFunc *fn, const MirPath *path, const char *name) {
    return path->root_local < fn->local_count && fn->locals[path->root_local].is_global &&
           !strcmp(fn->locals[path->root_local].name, name);
}

static void add_callee(const MirFunc **visited, uint32_t *count, const MirFunc *callee) {
    if (!callee || callee->is_extern) return;
    uint32_t i = 0;
    while (i < *count && visited[i] != callee) ++i;
    if (i == *count) visited[(*count)++] = callee;
}

/* A callee uses its own local ID for a global. Compare the module names,
 * and follow internal calls so forwarding wrappers have the same effects. */
static int call_accesses_global(const MirModule *m, const MirFunc *callee, const char *name,
                                int writes_only, int stable_raw_slot, const MirFunc **visited) {
    if (!callee || callee->is_extern) return 0;
    uint32_t count = 1;
    visited[0] = callee;
    for (uint32_t i = 0; i < count; ++i) {
        const MirFunc *fn = visited[i];
        for (const MirStruct *s = m->structs; s; s = s->next)
            if (s->destructor && mir_func_may_drop_struct(m, fn, s)) add_callee(visited, &count, s->destructor);
        for (uint32_t b = 0; b < fn->block_count; ++b) {
            const MirBlock *block = &fn->blocks[b];
            if (!writes_only && block->term.has_ret_path &&
                names_global(fn, &block->term.ret_path, name)) return 1;
            for (uint32_t n = 0; n < block->inst_count; ++n) {
                const MirInst *in = &block->insts[n];
                if (in->has_dst_path && names_global(fn, &in->dst_path, name)) return 1;
                if (in->has_src_path && names_global(fn, &in->src_path, name) &&
                    (!writes_only || in->op == MIR_OP_MOVE || in->op == MIR_OP_FIELD_MOVE ||
                     in->op == MIR_OP_DROP || in->op == MIR_OP_FREE || in->op == MIR_OP_LOAN_MUT ||
                     in->op == MIR_OP_VEC_POP || in->op == MIR_OP_VEC_RESERVE || in->op == MIR_OP_MUT_PAIR)) return 1;
                if (!writes_only && in->has_src2_path && names_global(fn, &in->src2_path, name)) return 1;
                for (uint32_t a = 0; a < in->arg_count; ++a) {
                    const MirCallArg *arg = &in->args[a];
                    if (names_global(fn, &arg->path, name) &&
                        (!writes_only || arg->mode == MIR_MODE_MUT || arg->mode == MIR_MODE_TAKE ||
                         arg->mode == MIR_MODE_OUT)) return 1;
                }
                if ((in->op == MIR_OP_CALL_INDIRECT || in->op == MIR_OP_BOX_LAMBDA_CALL) && !stable_raw_slot) return 1;
                if (in->op != MIR_OP_CALL) continue;
                add_callee(visited, &count, mir_find_func(m, in->callee_name));
            }
        }
    }
    return 0;
}

void check_call_global_loans(Arena *arena, const MirModule *m, const MirFunc *fn,
                                    const MirInst *in, const MirFunc *callee, const OrigEnv *env,
                                    const unsigned char *live_after, MirDiagList *diags) {
    if ((callee && callee->is_extern) || !m->global_count) return;
    const MirFunc **visited = NULL;
    for (uint32_t v = 0; v < fn->local_count; ++v) {
        if (env->ended_loans[v] || (!env->ref_origin[v].count && !env->elem_origin[v].count)) continue;
        int live = bitset_get(live_after, v);
        for (uint32_t a = 0; a < in->arg_count && !live; ++a)
            live = in->args[a].path.root_local == v;
        if (!live) continue;
        MirOriginSet pending;
        collect_combined_origins(arena, env, v, &pending);
        for (uint32_t j = 0; j < pending.count; ++j) {
            MirOrigin origin = pending.items[j];
            if (origin.root_local >= fn->local_count) continue;
            if (!fn->locals[origin.root_local].is_global) {
                mir_origin_set_union(arena, &pending, &env->ref_origin[origin.root_local]);
                continue;
            }
            const char *global = fn->locals[origin.root_local].name;
            /* A native callback may receive the raw address of a fixed
             * global slot. Its contents can change, but its storage cannot
             * be released. Checked borrows are still checked independently. */
            int stable_raw_slot = !origin.path.proj_count &&
                fn->locals[v].type && fn->locals[v].type->kind == MIR_TY_RAW_PTR &&
                !mir_type_contains_owner(m, fn->locals[origin.root_local].type);
            if (!visited) visited = arena_alloc(arena, m->func_count * sizeof(*visited));
            int conflict = (in->op == MIR_OP_CALL_INDIRECT || in->op == MIR_OP_BOX_LAMBDA_CALL) ? !stable_raw_slot :
                call_accesses_global(m, callee, global, origin.access != MIR_ORIGIN_MUT, stable_raw_slot, visited);
            if (!conflict) continue;
            char message[256];
            snprintf(message, sizeof(message), "call may conflict with a live borrow of global `%s`", global);
            mir_diag_add_span(diags, MIR_ERR_REENTRANCY, in->line, in->col, env->loan_line[v],
                              env->loan_col[v], "borrow remains live across this call", fn->name, message, NULL);
            return;
        }
    }
}

void check_cleanup_global_loans(Arena *arena, const MirModule *m, const MirFunc *fn,
                                       const MirInst *in, const OrigEnv *env,
                                       const unsigned char *live_after, MirDiagList *diags) {
    const MirType *type = NULL;
    if (in->op == MIR_OP_END_SCOPE && in->dst_local < fn->local_count)
        type = fn->locals[in->dst_local].type;
    if ((in->op == MIR_OP_DROP || in->op == MIR_OP_FREE) && in->has_src_path)
        type = mir_resolve_path_type(m, fn, &in->src_path);
    if ((in->op == MIR_OP_REINIT || in->op == MIR_OP_GLOBAL_STORE ||
         (in->op == MIR_OP_STORE && in->has_dst_overwrite)) && in->has_dst_path)
        type = mir_resolve_path_type(m, fn, &in->dst_path);
    if (!type) return;
    for (const MirStruct *s = m->structs; s; s = s->next)
        if (s->destructor && mir_type_drops_struct(m, type, s))
            check_call_global_loans(arena, m, fn, in, s->destructor, env, live_after, diags);
}

int param_index_for_local(const MirFunc *fn, uint32_t local_id) {
    for (uint32_t i = 0; i < fn->param_count; ++i)
        if (fn->params[i].local_id == local_id) return (int)i;
    return -1;
}




const RawCapture *find_capture(const RawCapturePass *pass, const MirFunc *fn) {
    for (uint32_t i = 0; i < pass->count; ++i)
        if (pass->entries[i].fn == fn) return &pass->entries[i];
    return NULL;
}

void record_capture(RawCapturePass *pass, const MirFunc *fn, const MirInst *in,
                            const MirOriginSet *origins, unsigned char kind, const char *reason,
                            MirDiagList *diags) {
    for (uint32_t i = 0; i < origins->count; ++i) {
        uint32_t root = origins->items[i].root_local;
        if (root >= fn->local_count) continue;
        if (pass->summary) {
            int param = param_index_for_local(fn, root);
            if (param >= 0 && !(pass->summary->captures[param] & kind)) {
                pass->summary->captures[param] |= kind;
                pass->changed = 1;
            }
        } else if (kind != CAPTURE_UNKNOWN &&
                   (kind != CAPTURE_RETURN || !fn->locals[root].is_param) &&
                   (!fn->locals[root].is_global || origins->items[i].path.proj_count)) {
            char msg[256];
            snprintf(msg, sizeof(msg), "address of `%s` may escape %s", fn->locals[root].name, reason);
            mir_diag_add_span(diags, MIR_ERR_ORIGIN_ESCAPE, in->line, in->col, fn->locals[root].decl_line,
                              fn->locals[root].decl_col, "address originates here", fn->name, msg, NULL);
            return;
        }
    }
}

int copies_raw_memory(const MirFunc *fn) {
    return fn && fn->is_extern && (!strcmp(fn->name, "memcpy") || !strcmp(fn->name, "memmove"));
}

void transfer_raw_copy(Arena *arena, OrigEnv *env, const MirFunc *fn, const MirInst *in,
                              RawCapturePass *pass, int report, MirDiagList *diags) {
    if (in->arg_count < 2) return;
    const MirOriginSet *source = &env->ref_origin[in->args[1].path.root_local];
    const MirOriginSet *dest = &env->ref_origin[in->args[0].path.root_local];
    MirOriginSet content;
    mir_origin_set_init(&content);
    for (uint32_t i = 0; i < source->count; ++i) {
        uint32_t root = source->items[i].root_local;
        mir_origin_set_union(arena, &content, &env->elem_origin[root]);
        mir_origin_set_union(arena, &content, &env->ref_origin[root]);
    }
    int external = dest->count == 0;
    for (uint32_t i = 0; i < dest->count; ++i) {
        uint32_t root = dest->items[i].root_local;
        if (fn->locals[root].is_global || fn->locals[root].is_param) external = 1;
        else propagate_elem_origin(arena, env, root, &content);
    }
    if (report && external) record_capture(pass, fn, in, &content, CAPTURE_RETAIN, "through copied memory", diags);
}

static int carries_integer_origin(const MirModule *m, const MirType *type, unsigned depth) {
    if (!type || depth > 32) return 0;
    if (is_integer_storage(type)) return 1;
    if (type->kind == MIR_TY_ARRAY || type->kind == MIR_TY_OPTION || type->kind == MIR_TY_RESULT)
        return carries_integer_origin(m, type->inner, depth + 1) ||
               carries_integer_origin(m, type->error, depth + 1);
    if (type->kind == MIR_TY_STRUCT) {
        const MirStruct *s = mir_find_struct(m, type->name);
        for (uint32_t i = 0; s && i < s->field_count; ++i)
            if (carries_integer_origin(m, s->fields[i].type, depth + 1)) return 1;
    }
    if (type->kind == MIR_TY_ENUM) {
        const MirEnum *e = mir_find_enum(m, type->name);
        for (uint32_t v = 0; e && v < e->variant_count; ++v)
            for (uint32_t a = 0; a < e->variants[v].payload_count; ++a)
                if (carries_integer_origin(m, e->variants[v].payload_types[a], depth + 1)) return 1;
    }
    return 0;
}

int carries_address(const MirModule *m, const MirType *type) {
    return retains_origins(m, type) || carries_integer_origin(m, type, 0);
}

int value_path_has_origin(const MirModule *m, const MirFunc *fn, const MirPath *path) {
    if (!path->proj_count) return 1;
    const MirType *root = fn->locals[path->root_local].type;
    const MirType *value = mir_resolve_path_type(m, fn, path);
    if (retains_origins(m, value)) return 1;
    return carries_integer_origin(m, root, 0) && !can_contain_raw_pointer(m, root, 0) &&
           carries_integer_origin(m, value, 0);
}

void collect_value_origins(Arena *arena, const MirModule *m, const MirFunc *fn,
                                  const OrigEnv *env, const MirPath *path, MirOriginSet *out) {
    if (value_path_has_origin(m, fn, path)) {
        collect_combined_origins(arena, env, path->root_local, out);
        return;
    }
    /* A projected scalar is not the address used to read it. Its backing
     * storage can still hold address-derived data of its own. */
    mir_origin_set_init(out);
    mir_origin_set_union(arena, out, &env->elem_origin[path->root_local]);
    const MirOriginSet *ref = &env->ref_origin[path->root_local];
    for (uint32_t i = 0; i < ref->count; ++i)
        mir_origin_set_union(arena, out, &env->elem_origin[ref->items[i].root_local]);
}

uint32_t count_eligible_from_params(const MirModule *m, const MirFunc *fn,
                                           uint32_t *single_idx) {
    uint32_t count = 0;
    for (uint32_t i = 0; i < fn->param_count; ++i) {
        const MirParam *p = &fn->params[i];
        if (p->mode == MIR_MODE_READ || p->mode == MIR_MODE_MUT ||
            mir_type_is_view(m, p->type) || mir_type_contains_owner(m, p->type)) {
            if (single_idx) *single_idx = i;
            count++;
        }
    }
    return count;
}

int origin_allowed_by_from(const MirModule *m, const MirFunc *fn, const MirOrigin *o) {
    int pi = param_index_for_local(fn, o->root_local);
    if (pi < 0) return 0;
    if (fn->has_explicit_from) {
        for (uint32_t i = 0; i < fn->from_dep_count; ++i)
            if (fn->from_deps[i].param_index == (uint32_t)pi) return 1;
        return 0;
    }
    uint32_t single = 0;
    return count_eligible_from_params(m, fn, &single) == 1 && single == (uint32_t)pi;
}

int origin_allowed_by_holds(const MirFunc *fn, uint32_t dst_param,
                                   const MirOrigin *o, const OrigEnv *entry_env) {
    uint32_t dst_local = fn->params[dst_param].local_id;
    for (uint32_t i = 0; i < entry_env->elem_origin[dst_local].count; ++i)
        if (mir_origin_equal(&entry_env->elem_origin[dst_local].items[i], o)) return 1;
    for (uint32_t i = 0; i < entry_env->ref_origin[dst_local].count; ++i)
        if (mir_origin_equal(&entry_env->ref_origin[dst_local].items[i], o)) return 1;
    for (uint32_t i = 0; i < fn->holds_dep_count; ++i) {
        if (fn->holds_deps[i].dst_param != dst_param) continue;
        uint32_t src_local = fn->params[fn->holds_deps[i].src_param].local_id;
        if (o->root_local == src_local) return 1;
    }
    return 0;
}

