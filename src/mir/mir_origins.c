#include "still/mir.h"
#include <stdio.h>
#include <string.h>

/* Pure syntactic, decidable, monotone two-slot origin & borrow checker.
 * Zero SMT calls, zero slot(k) annotations, zero Vec<mut Elem>.
 *
 * Two-slot invariant per local `v`:
 *   - ref_origin[v]:  the root object(s) borrowed by `v` itself (e.g. `mut Vec<Tok> r` -> {outer}).
 *   - elem_origin[v]: the read-only origins stored inside `v` (e.g. views held inside `outer`).
 * Any `VEC_PUSH`, `ORIGIN_JOIN`, or `holds(dst <- src)` write through `dst` propagates
 * `elem_origin(src)` back into `elem_origin[root]` for EVERY `mut` root in `ref_origin[dst]`
 * transitively—eliminating dangling UAF escapes even after the `mut` borrow itself is dead. */
typedef struct {
    MirOriginSet *ref_origin;   /* length = local_count */
    MirOriginSet *elem_origin;  /* length = local_count */
    uint32_t *suspended_by;     /* root -> active `with (mut ... as name)` borrower or MIR_NO_LOCAL */
    unsigned char *ended_loans; /* length = local_count */
    uint32_t *loan_line;        /* source line where local's active loan/origin was created */
    uint32_t *loan_col;         /* source col where local's active loan/origin was created */
    uint32_t local_count;
} OrigEnv;

static OrigEnv oenv_clone(Arena *arena, const OrigEnv *src) {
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

static int oenv_merge(Arena *arena, OrigEnv *dst, const OrigEnv *inc) {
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

static void inst_use_def(const MirInst *in, unsigned char *use, unsigned char *def, uint32_t lc) {
    if (in->has_src_path && in->src_path.root_local < lc) bitset_set(use, in->src_path.root_local);
    if (in->has_src2_path && in->src2_path.root_local < lc) bitset_set(use, in->src2_path.root_local);
    if ((in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_ORIGIN_JOIN) &&
        in->has_dst_path && in->dst_path.root_local < lc)
        bitset_set(use, in->dst_path.root_local);
    if (in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT) {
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
    if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
        in->has_dst_path && in->dst_path.proj_count == 0 && in->dst_path.root_local < lc) {
        bitset_set(def, in->dst_path.root_local);
    }
    if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
        in->op != MIR_OP_END_LOAN && in->op != MIR_OP_VEC_PUSH) {
        bitset_set(def, in->dst_local);
    }
}

static void compute_live_out(Arena *arena, const MirFunc *fn,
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

static int paths_syntactically_overlap(const MirPath *a, const MirPath *b) {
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
    }
    return 1;
}

static void collect_combined_origins(Arena *arena, const OrigEnv *env, uint32_t local_id,
                                     MirOriginSet *out) {
    mir_origin_set_init(out);
    if (local_id >= env->local_count) return;
    mir_origin_set_union(arena, out, &env->ref_origin[local_id]);
    mir_origin_set_union(arena, out, &env->elem_origin[local_id]);
}

/* Two-slot propagation: any origin written into `dst_local` (via VEC_PUSH,
 * ORIGIN_JOIN, STORE, or holds()) flows into `elem_origin[dst_local]` AND back
 * into `elem_origin[root]` for EVERY mutable root in `ref_origin[dst_local]`
 * transitively! */
static void propagate_elem_origin(Arena *arena, OrigEnv *env, uint32_t dst_local,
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

static void check_not_suspended(const MirFunc *fn, const OrigEnv *env, uint32_t root_local,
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

static void check_origin_set_lock(const MirFunc *fn, const OrigEnv *env, uint32_t holder,
                                  const MirOriginSet *os, const MirPath *target,
                                  int is_write, uint32_t line, uint32_t col, int *hit,
                                  MirDiagList *diags) {
    if (*hit) return;
    for (uint32_t oi = 0; oi < os->count; ++oi) {
        const MirOrigin *o = &os->items[oi];
        if (holder == target->root_local && o->root_local == holder && o->path.proj_count == 0)
            continue;
        if (!paths_syntactically_overlap(&o->path, target)) continue;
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

static void check_lock_conflict(const MirFunc *fn, const OrigEnv *env,
                                const unsigned char *live_after,
                                const MirPath *target, int is_write,
                                uint32_t ignore_local, uint32_t line, uint32_t col,
                                MirDiagList *diags) {
    int hit = 0;
    for (uint32_t v = 0; v < fn->local_count && !hit; ++v) {
        if (v == ignore_local || env->ended_loans[v]) continue;
        if (!bitset_get(live_after, v)) continue;
        check_origin_set_lock(fn, env, v, &env->ref_origin[v], target, is_write, line, col, &hit, diags);
        check_origin_set_lock(fn, env, v, &env->elem_origin[v], target, is_write, line, col, &hit, diags);
    }
}

static int param_index_for_local(const MirFunc *fn, uint32_t local_id) {
    for (uint32_t i = 0; i < fn->param_count; ++i)
        if (fn->params[i].local_id == local_id) return (int)i;
    return -1;
}

static uint32_t count_eligible_from_params(const MirModule *m, const MirFunc *fn,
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

static int origin_allowed_by_from(const MirModule *m, const MirFunc *fn, const MirOrigin *o) {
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

static int origin_allowed_by_holds(const MirFunc *fn, uint32_t dst_param,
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

static void transfer_origin_block(Arena *arena, const MirModule *m, const MirFunc *fn,
                                  const MirBlock *blk, OrigEnv *env,
                                  const unsigned char *block_live_out, uint32_t bytes,
                                  const OrigEnv *entry_env,
                                  MirDiagList *diags, int emit_diags) {
    uint32_t lc = fn->local_count;
    unsigned char **live_after = arena_alloc(arena, sizeof(*live_after) * (blk->inst_count ? blk->inst_count : 1));
    unsigned char *cur = arena_alloc(arena, bytes);
    memcpy(cur, block_live_out, bytes);
    unsigned char *use = arena_alloc(arena, bytes);
    unsigned char *def = arena_alloc(arena, bytes);
    for (int ii = (int)blk->inst_count - 1; ii >= 0; --ii) {
        live_after[ii] = arena_alloc(arena, bytes);
        memcpy(live_after[ii], cur, bytes);
        memset(use, 0, bytes);
        memset(def, 0, bytes);
        inst_use_def(&blk->insts[ii], use, def, lc);
        for (uint32_t k = 0; k < bytes; ++k)
            cur[k] = (unsigned char)((cur[k] & ~def[k]) | use[k]);
    }

    for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
        const MirInst *in = &blk->insts[ii];
        const unsigned char *la = live_after[ii];
        switch (in->op) {
        case MIR_OP_NOP:
        case MIR_OP_CONST_INT:
        case MIR_OP_CONST_FLOAT:
        case MIR_OP_CONST_BOOL:
        case MIR_OP_CONST_NULL:
        case MIR_OP_ALLOC:
        case MIR_OP_VEC_NEW:
        case MIR_OP_FAULT_CREATE:
        case MIR_OP_LOOP_INDEX:
            if (in->dst_local != MIR_NO_LOCAL) {
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
                env->ended_loans[in->dst_local] = 0;
            }
            break;

        case MIR_OP_END_LOAN:
            if (in->dst_local < lc) {
                env->ended_loans[in->dst_local] = 1;
                for (uint32_t r = 0; r < lc; ++r)
                    if (env->suspended_by[r] == in->dst_local) env->suspended_by[r] = MIR_NO_LOCAL;
            }
            break;

        case MIR_OP_END_SCOPE:
            if (in->dst_local < lc) {
                /* Resume any outer `mut` binding suspended by this scoped borrower. */
                for (uint32_t r = 0; r < lc; ++r)
                    if (env->suspended_by[r] == in->dst_local) env->suspended_by[r] = MIR_NO_LOCAL;
                if (emit_diags) {
                    MirPath sp = mir_path_local(in->dst_local);
                    check_lock_conflict(fn, env, la, &sp, 1, in->dst_local, in->line, in->col, diags);
                }
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
                env->ended_loans[in->dst_local] = 1;
            }
            break;

        case MIR_OP_LOAN_READ:
        case MIR_OP_LOAN_MUT:
        case MIR_OP_SUBVIEW:
            if (in->has_src_path && in->dst_local != MIR_NO_LOCAL) {
                MirOriginAccess acc = (in->op == MIR_OP_LOAN_MUT) ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ;
                if (in->op == MIR_OP_SUBVIEW && fn->locals[in->dst_local].type &&
                    fn->locals[in->dst_local].type->access == MIR_ORIGIN_MUT &&
                    fn->locals[in->dst_local].type->kind != MIR_TY_STRUCT) {
                    acc = MIR_ORIGIN_MUT;
                }
                if (emit_diags) {
                    check_not_suspended(fn, env, in->src_path.root_local, in->dst_local, in->line, in->col, diags);
                    check_lock_conflict(fn, env, la, &in->src_path, acc == MIR_ORIGIN_MUT,
                                        in->dst_local, in->line, in->col, diags);
                }
                /* Two-slot setup:
                 * - ref_origin[dst] records the borrowed root (mut or read)
                 * - elem_origin[dst] inherits any element origins already in src! */
                MirOriginSet new_ref, new_elem;
                mir_origin_set_init(&new_ref);
                mir_origin_set_init(&new_elem);
                if (acc == MIR_ORIGIN_MUT) {
                    MirOrigin self_o = {
                        .root_local = in->src_path.root_local,
                        .access = MIR_ORIGIN_MUT,
                        .path = mir_path_clone(arena, &in->src_path)
                    };
                    mir_origin_set_add(arena, &new_ref, self_o);
                    /* Propagate element origins from src, keeping mut link alive! */
                    mir_origin_set_union(arena, &new_elem, &env->elem_origin[in->src_path.root_local]);
                    if (in->is_scoped_suspend && in->src_path.root_local < lc) {
                        env->suspended_by[in->src_path.root_local] = in->dst_local;
                    }
                } else {
                    MirOriginSet carried;
                    collect_combined_origins(arena, env, in->src_path.root_local, &carried);
                    if (carried.count > 0) {
                        for (uint32_t k = 0; k < carried.count; ++k) {
                            MirOrigin co = carried.items[k];
                            co.access = MIR_ORIGIN_READ;
                            mir_origin_set_add(arena, &new_ref, co);
                        }
                    } else {
                        MirOrigin o = {
                            .root_local = in->src_path.root_local,
                            .access = MIR_ORIGIN_READ,
                            .path = mir_path_clone(arena, &in->src_path)
                        };
                        mir_origin_set_add(arena, &new_ref, o);
                    }
                }
                env->ref_origin[in->dst_local] = new_ref;
                env->elem_origin[in->dst_local] = new_elem;
                env->loan_line[in->dst_local] = in->line;
                env->loan_col[in->dst_local] = in->col;
                env->ended_loans[in->dst_local] = 0;
            }
            break;

        case MIR_OP_MUT_PAIR:
            if (in->has_src_path && in->dst_local != MIR_NO_LOCAL) {
                if (emit_diags) {
                    check_not_suspended(fn, env, in->src_path.root_local, in->dst_local, in->line, in->col, diags);
                    check_lock_conflict(fn, env, la, &in->src_path, 1, in->dst_local, in->line, in->col, diags);
                }
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
                MirOrigin o = {
                    .root_local = in->src_path.root_local,
                    .access = MIR_ORIGIN_MUT,
                    .path = mir_path_clone(arena, &in->src_path)
                };
                mir_origin_set_add(arena, &env->ref_origin[in->dst_local], o);
                env->loan_line[in->dst_local] = in->line;
                env->loan_col[in->dst_local] = in->col;
                if (in->is_scoped_suspend && in->src_path.root_local < lc)
                    env->suspended_by[in->src_path.root_local] = in->dst_local;
                env->ended_loans[in->dst_local] = 0;
            }
            break;

        case MIR_OP_COPY:
        case MIR_OP_MOVE:
        case MIR_OP_FIELD_MOVE:
        case MIR_OP_LOAD:
            if (in->has_src_path && emit_diags) {
                check_not_suspended(fn, env, in->src_path.root_local, in->dst_local, in->line, in->col, diags);
                check_lock_conflict(fn, env, la, &in->src_path,
                                    in->op != MIR_OP_COPY && in->op != MIR_OP_LOAD,
                                    in->dst_local, in->line, in->col, diags);
            }
            if (in->dst_local != MIR_NO_LOCAL) {
                if (in->has_src_path && mir_type_is_view(m, fn->locals[in->dst_local].type)) {
                    mir_origin_set_init(&env->ref_origin[in->dst_local]);
                    mir_origin_set_init(&env->elem_origin[in->dst_local]);
                    mir_origin_set_union(arena, &env->ref_origin[in->dst_local],
                                         &env->ref_origin[in->src_path.root_local]);
                    mir_origin_set_union(arena, &env->elem_origin[in->dst_local],
                                         &env->elem_origin[in->src_path.root_local]);
                    env->loan_line[in->dst_local] = in->line;
                    env->loan_col[in->dst_local] = in->col;
                } else {
                    mir_origin_set_init(&env->ref_origin[in->dst_local]);
                    mir_origin_set_init(&env->elem_origin[in->dst_local]);
                }
                env->ended_loans[in->dst_local] = 0;
            }
            break;

        case MIR_OP_REINIT:
        case MIR_OP_STORE:
            if (in->has_dst_path && emit_diags) {
                check_not_suspended(fn, env, in->dst_path.root_local, MIR_NO_LOCAL, in->line, in->col, diags);
                check_lock_conflict(fn, env, la, &in->dst_path, 1,
                                    in->dst_path.proj_count == 0 ? in->dst_path.root_local : MIR_NO_LOCAL,
                                    in->line, in->col, diags);
            }
            if (in->has_dst_path) {
                uint32_t dl = in->dst_path.root_local;
                if (in->dst_path.proj_count == 0) {
                    /* Full overwrite narrows local origin sets (unless dst is a `mut` borrow). */
                    if (env->ref_origin[dl].count == 0 ||
                        (in->has_dst_overwrite && in->is_static_origin)) {
                        mir_origin_set_init(&env->ref_origin[dl]);
                        mir_origin_set_init(&env->elem_origin[dl]);
                        env->ended_loans[dl] = 0;
                    }
                }
                if (in->has_src_path && !in->is_static_origin) {
                    MirOriginSet src_os;
                    collect_combined_origins(arena, env, in->src_path.root_local, &src_os);
                    if (in->dst_path.proj_count == 0)
                        mir_origin_set_union(arena, &env->ref_origin[dl], &src_os);
                    else
                        propagate_elem_origin(arena, env, dl, &src_os);
                }
            }
            break;

        case MIR_OP_ORIGIN_JOIN:
            if (in->has_dst_path && in->has_src_path) {
                MirOriginSet src_os;
                collect_combined_origins(arena, env, in->src_path.root_local, &src_os);
                propagate_elem_origin(arena, env, in->dst_path.root_local, &src_os);
            }
            break;

        case MIR_OP_FREE:
        case MIR_OP_DROP:
            if (in->has_src_path && emit_diags) {
                check_not_suspended(fn, env, in->src_path.root_local, MIR_NO_LOCAL, in->line, in->col, diags);
                check_lock_conflict(fn, env, la, &in->src_path, 1,
                                    in->src_path.root_local, in->line, in->col, diags);
            }
            if (in->has_src_path && in->src_path.proj_count == 0) {
                mir_origin_set_init(&env->ref_origin[in->src_path.root_local]);
                mir_origin_set_init(&env->elem_origin[in->src_path.root_local]);
            }
            break;

        case MIR_OP_VEC_PUSH:
            if (in->has_dst_path && in->has_src_path) {
                uint32_t vec_id = in->dst_path.root_local;
                MirOriginSet elem_os;
                collect_combined_origins(arena, env, in->src_path.root_local, &elem_os);
                if (emit_diags) {
                    check_not_suspended(fn, env, vec_id, MIR_NO_LOCAL, in->line, in->col, diags);
                    /* Read-only view law: forbid pushing `mut` borrows into Vec! */
                    for (uint32_t k = 0; k < elem_os.count; ++k) {
                        uint32_t sl = (in->src_path.root_local < lc && env->loan_line[in->src_path.root_local])
                                          ? env->loan_line[in->src_path.root_local] : 0;
                        uint32_t sc = (in->src_path.root_local < lc && env->loan_col[in->src_path.root_local])
                                          ? env->loan_col[in->src_path.root_local] : 1;
                        if (elem_os.items[k].access == MIR_ORIGIN_MUT) {
                            mir_diag_add_span(diags, MIR_ERR_ORIGIN_BOUNDARY, in->line, in->col, sl, sc,
                                              "mutable borrow created here", fn->name,
                                              "Vec<mut Elem> is forbidden; `view` collections are strictly read-only",
                                              "store indices or use `with (mut v[i] as e)` / `v.pair(i, j)` for mutation");
                        }
                        /* Self-invalidating push check (also catches indirect mut borrow of target Vec!). */
                        if (paths_syntactically_overlap(&elem_os.items[k].path, &in->dst_path)) {
                            mir_diag_add_span(diags, MIR_ERR_ORIGIN_LOCK, in->line, in->col, sl, sc,
                                              "view of Vec created here", fn->name,
                                              "cannot push a view referencing its own target Vec",
                                              "pushing may reallocate and invalidate the borrowed element");
                        }
                        for (uint32_t rk = 0; rk < env->ref_origin[vec_id].count; ++rk) {
                            if (paths_syntactically_overlap(&elem_os.items[k].path,
                                                            &env->ref_origin[vec_id].items[rk].path)) {
                                mir_diag_add_span(diags, MIR_ERR_ORIGIN_LOCK, in->line, in->col, sl, sc,
                                                  "view created here", fn->name,
                                                  "cannot push a view referencing the underlying Vec through a `mut` borrow",
                                                  "pushing may reallocate and invalidate the borrowed element");
                            }
                        }
                    }
                    check_lock_conflict(fn, env, la, &in->dst_path, 1, vec_id, in->line, in->col, diags);
                }
                /* TWO-SLOT PROPAGATION: elem_os flows into BOTH vec_id AND any root borrowed mutably by vec_id! */
                propagate_elem_origin(arena, env, vec_id, &elem_os);
            }
            break;

        case MIR_OP_VEC_POP:
            /* Conservative: popping does NOT shrink elem_origin. */
            if (in->has_src_path && emit_diags) {
                check_not_suspended(fn, env, in->src_path.root_local, MIR_NO_LOCAL, in->line, in->col, diags);
                check_lock_conflict(fn, env, la, &in->src_path, 1, in->src_path.root_local, in->line, in->col, diags);
            }
            if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
                mir_origin_set_union(arena, &env->elem_origin[in->dst_local],
                                     &env->elem_origin[in->src_path.root_local]);
            }
            break;

        case MIR_OP_SEND:
        case MIR_OP_GLOBAL_STORE:
            if (in->has_src_path && emit_diags) {
                MirOriginSet src_os;
                collect_combined_origins(arena, env, in->src_path.root_local, &src_os);
                uint32_t sl = (in->src_path.root_local < lc && env->loan_line[in->src_path.root_local])
                                  ? env->loan_line[in->src_path.root_local]
                                  : (in->src_path.root_local < lc && fn->locals[in->src_path.root_local].decl_line > 0
                                         ? (uint32_t)fn->locals[in->src_path.root_local].decl_line : 0);
                uint32_t sc = (in->src_path.root_local < lc && env->loan_col[in->src_path.root_local])
                                  ? env->loan_col[in->src_path.root_local]
                                  : (in->src_path.root_local < lc && fn->locals[in->src_path.root_local].decl_col > 0
                                         ? (uint32_t)fn->locals[in->src_path.root_local].decl_col : 1);
                if (src_os.count > 0) {
                    mir_diag_add_span(diags, MIR_ERR_SEND_ORIGIN, in->line, in->col, sl, sc,
                                      "borrowed origin attached to value here", fn->name,
                                      in->op == MIR_OP_SEND
                                          ? "cannot send a `view` value with non-empty origins across threads"
                                          : "cannot store a `view` value with non-empty origins into a global",
                                      "globals and OS-thread channels require fully owned or POD values (origin == empty)");
                }
                if (in->op == MIR_OP_SEND && in->src_path.root_local < fn->local_count) {
                    const MirType *st = fn->locals[in->src_path.root_local].type;
                    if (st && !mir_type_is_send(m, st)) {
                        mir_diag_add_span(diags, MIR_ERR_SEND_ORIGIN, in->line, in->col, sl, sc,
                                          "non-Send binding declared here", fn->name,
                                          "cannot send non-thread-safe type (contains Shared<T>, view, or raw pointer) across OS threads",
                                          "use AtomicShared<T>, unique struct, or owned POD values for cross-thread sends");
                    }
                }
            }
            break;

        case MIR_OP_CALL:
        case MIR_OP_CALL_INDIRECT: {
            if (emit_diags) {
                for (uint32_t i = 0; i < in->arg_count; ++i) {
                    const MirCallArg *ai = &in->args[i];
                    check_not_suspended(fn, env, ai->path.root_local, MIR_NO_LOCAL, in->line, in->col, diags);
                    if (ai->mode == MIR_MODE_MUT || ai->mode == MIR_MODE_TAKE || ai->mode == MIR_MODE_OUT) {
                        check_lock_conflict(fn, env, la, &ai->path, 1,
                                            ai->mode == MIR_MODE_MUT ? ai->path.root_local : MIR_NO_LOCAL,
                                            in->line, in->col, diags);
                    } else {
                        check_lock_conflict(fn, env, la, &ai->path, 0, MIR_NO_LOCAL, in->line, in->col, diags);
                    }
                    /* Callback capture closure: check against active `mut`/`out` args
                     * AND their borrowed root origins! */
                    if (ai->mode == MIR_MODE_MUT || ai->mode == MIR_MODE_OUT) {
                        MirOriginSet a_orig;
                        collect_combined_origins(arena, env, ai->path.root_local, &a_orig);
                        for (uint32_t j = 0; j < in->arg_count; ++j) {
                            if (i == j || !in->args[j].is_callback_capture) continue;
                            for (uint32_t c = 0; c < in->args[j].capture_root_count; ++c) {
                                uint32_t cr = in->args[j].capture_roots[c];
                                MirPath cp = mir_path_local(cr);
                                if (paths_syntactically_overlap(&ai->path, &cp)) {
                                    mir_diag_add(diags, MIR_ERR_REENTRANCY, in->line, fn->name,
                                                 "callback captures a root under active `mut`/`out` loan",
                                                 "reentrant callback access is forbidden");
                                }
                                for (uint32_t k = 0; k < a_orig.count; ++k) {
                                    if (paths_syntactically_overlap(&a_orig.items[k].path, &cp)) {
                                        mir_diag_add(diags, MIR_ERR_REENTRANCY, in->line, fn->name,
                                                     "callback captures the backing root of an active `mut` loan",
                                                     "reentrant callback access is forbidden");
                                    }
                                }
                            }
                        }
                    }
                }
            }
            const MirFunc *callee = (in->op == MIR_OP_CALL) ? mir_find_func(m, in->callee_name) : NULL;
            if (callee) {
                /* Apply callee `holds(dst <- src)` with TWO-SLOT BACK-PROPAGATION! */
                for (uint32_t hi = 0; hi < callee->holds_dep_count; ++hi) {
                    const MirHoldsDep *hd = &callee->holds_deps[hi];
                    if (hd->dst_param >= in->arg_count || hd->src_param >= in->arg_count) continue;
                    const MirCallArg *dst_arg = &in->args[hd->dst_param];
                    const MirCallArg *src_arg = &in->args[hd->src_param];
                    MirOriginSet src_os;
                    collect_combined_origins(arena, env, src_arg->path.root_local, &src_os);
                    if (src_os.count == 0) {
                        MirOrigin o = {
                            .root_local = src_arg->path.root_local,
                            .access = MIR_ORIGIN_READ,
                            .path = mir_path_clone(arena, &src_arg->path)
                        };
                        mir_origin_set_add(arena, &src_os, o);
                    }
                    propagate_elem_origin(arena, env, dst_arg->path.root_local, &src_os);
                }
                /* Apply callee `from(...)` return origin propagation! */
                if (in->dst_local != MIR_NO_LOCAL && mir_type_is_view(m, callee->ret_type)) {
                    MirOriginSet ret_os;
                    mir_origin_set_init(&ret_os);
                    if (callee->has_explicit_from) {
                        for (uint32_t fi = 0; fi < callee->from_dep_count; ++fi) {
                            uint32_t pi = callee->from_deps[fi].param_index;
                            if (pi >= in->arg_count) continue;
                            const MirCallArg *pa = &in->args[pi];
                            MirOriginSet arg_os;
                            collect_combined_origins(arena, env, pa->path.root_local, &arg_os);
                            if (arg_os.count > 0) {
                                mir_origin_set_union(arena, &ret_os, &arg_os);
                            } else {
                                MirOrigin o = {
                                    .root_local = pa->path.root_local,
                                    .access = MIR_ORIGIN_READ,
                                    .path = mir_path_clone(arena, &pa->path)
                                };
                                mir_origin_set_add(arena, &ret_os, o);
                            }
                        }
                    } else {
                        uint32_t single = 0;
                        if (count_eligible_from_params(m, callee, &single) == 1 && single < in->arg_count) {
                            const MirCallArg *pa = &in->args[single];
                            MirOriginSet arg_os;
                            collect_combined_origins(arena, env, pa->path.root_local, &arg_os);
                            if (arg_os.count > 0) {
                                mir_origin_set_union(arena, &ret_os, &arg_os);
                            } else {
                                MirOrigin o = {
                                    .root_local = pa->path.root_local,
                                    .access = MIR_ORIGIN_READ,
                                    .path = mir_path_clone(arena, &pa->path)
                                };
                                mir_origin_set_add(arena, &ret_os, o);
                            }
                        } else if (emit_diags) {
                            mir_diag_add(diags, MIR_ERR_ORIGIN_BOUNDARY, in->line, fn->name,
                                         "callee returns a `view` with ambiguous origin dependencies",
                                         "declare `from(...)` on the callee signature");
                        }
                    }
                    env->ref_origin[in->dst_local] = ret_os;
                    mir_origin_set_init(&env->elem_origin[in->dst_local]);
                    env->ended_loans[in->dst_local] = 0;
                } else if (in->dst_local != MIR_NO_LOCAL) {
                    mir_origin_set_init(&env->ref_origin[in->dst_local]);
                    mir_origin_set_init(&env->elem_origin[in->dst_local]);
                }
            } else if (in->dst_local != MIR_NO_LOCAL) {
                if (emit_diags && mir_type_is_view(m, fn->locals[in->dst_local].type)) {
                    mir_diag_add(diags, MIR_ERR_ORIGIN_BOUNDARY, in->line, fn->name,
                                 "unknown callee returns a `view` value without declared origin contract",
                                 "declare callee signature with `from(...)`");
                }
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
            }
            break;
        }

        case MIR_OP_CHECKED_BINOP:
        case MIR_OP_WRAP_BINOP:
        case MIR_OP_CMP:
        case MIR_OP_CAST:
            if (in->dst_local != MIR_NO_LOCAL) {
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
            }
            break;

        case MIR_OP_LOCK_ACQUIRE:
        case MIR_OP_LOCK_RELEASE:
        case MIR_OP_ATOMIC_STORE:
            break;

        case MIR_OP_ATOMIC_LOAD:
        case MIR_OP_ATOMIC_CAS:
            if (in->dst_local != MIR_NO_LOCAL) {
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
            }
            break;

        case MIR_OP_ASSUME:
        case MIR_OP_GHOST:
        case MIR_OP_ASSERT:
        case MIR_OP_LINEARIZE:
            break;
        }
    }

    if (emit_diags && blk->term.kind == MIR_TERM_COND_BR && blk->term.cond_local < lc) {
        check_not_suspended(fn, env, blk->term.cond_local, MIR_NO_LOCAL, blk->term.line, blk->term.col, diags);
    }
    if (emit_diags && (blk->term.kind == MIR_TERM_RET || blk->term.kind == MIR_TERM_FAULT_RET)) {
        if (blk->term.has_ret_path) {
            check_not_suspended(fn, env, blk->term.ret_path.root_local,
                                MIR_NO_LOCAL, blk->term.line, blk->term.col, diags);
            MirOriginSet ret_os;
            collect_combined_origins(arena, env, blk->term.ret_path.root_local, &ret_os);
            for (uint32_t k = 0; k < ret_os.count; ++k) {
                const MirOrigin *o = &ret_os.items[k];
                int pi = param_index_for_local(fn, o->root_local);
                if (pi < 0) {
                    char msg[256], smsg[192];
                    uint32_t sl = o->root_local < lc && fn->locals[o->root_local].decl_line > 0
                                      ? (uint32_t)fn->locals[o->root_local].decl_line : 0;
                    uint32_t sc = o->root_local < lc && fn->locals[o->root_local].decl_col > 0
                                      ? (uint32_t)fn->locals[o->root_local].decl_col : 1;
                    snprintf(msg, sizeof(msg),
                             "returned view borrows from local `%s`, which dies at function exit",
                             fn->locals[o->root_local].name);
                    snprintf(smsg, sizeof(smsg), "local `%s` declared here", fn->locals[o->root_local].name);
                    mir_diag_add_span(diags, MIR_ERR_ORIGIN_ESCAPE, blk->term.line, blk->term.col,
                                      sl, sc, smsg, fn->name, msg,
                                      "return an owned value or borrow from a declared parameter");
                } else if (!origin_allowed_by_from(m, fn, o)) {
                    char msg[256], smsg[192];
                    uint32_t sl = fn->locals[o->root_local].decl_line > 0
                                      ? (uint32_t)fn->locals[o->root_local].decl_line : fn->line;
                    uint32_t sc = fn->locals[o->root_local].decl_col > 0
                                      ? (uint32_t)fn->locals[o->root_local].decl_col : 1;
                    snprintf(msg, sizeof(msg),
                             "returned view borrows from parameter `%s`, which is not permitted by `from(...)`",
                             fn->params[pi].name);
                    snprintf(smsg, sizeof(smsg), "parameter `%s` declared here", fn->params[pi].name);
                    mir_diag_add_span(diags, MIR_ERR_ORIGIN_BOUNDARY, blk->term.line, blk->term.col,
                                      sl, sc, smsg, fn->name, msg,
                                      "add the parameter to the function's `from(...)` contract");
                }
            }
        }
        /* Check every `mut` param's elem_origin against declared `holds(...)`. */
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if (fn->params[pi].mode != MIR_MODE_MUT) continue;
            uint32_t pl = fn->params[pi].local_id;
            for (uint32_t k = 0; k < env->elem_origin[pl].count; ++k) {
                const MirOrigin *o = &env->elem_origin[pl].items[k];
                if (!origin_allowed_by_holds(fn, pi, o, entry_env)) {
                    char msg[256];
                    snprintf(msg, sizeof(msg),
                             "mut parameter `%s` retains origin from `%s` without matching `holds(...)`",
                             fn->params[pi].name,
                             o->root_local < fn->local_count ? fn->locals[o->root_local].name : "?");
                    mir_diag_add(diags, MIR_ERR_ORIGIN_BOUNDARY, blk->term.line, fn->name, msg,
                                 "declare `holds(dst <- src)` for parameters stored into `mut` collections");
                }
            }
        }
    }
}

int mir_check_origins(const MirModule *m, const MirFunc *fn, MirDiagList *diags) {
    if (!fn->block_count) return 1;
    Arena work;
    arena_init(&work, 65536);
    uint32_t before = diags ? diags->count : 0;

    uint32_t bc = fn->block_count, lc = fn->local_count;
    uint32_t bytes = (lc + 7u) / 8u;
    if (!bytes) bytes = 1;

    unsigned char **live_in = NULL, **live_out = NULL;
    compute_live_out(&work, fn, &live_in, &live_out, bytes);

    OrigEnv entry;
    entry.local_count = lc;
    entry.ref_origin = arena_alloc(&work, sizeof(*entry.ref_origin) * (lc ? lc : 1));
    entry.elem_origin = arena_alloc(&work, sizeof(*entry.elem_origin) * (lc ? lc : 1));
    entry.suspended_by = arena_alloc(&work, sizeof(*entry.suspended_by) * (lc ? lc : 1));
    entry.ended_loans = arena_alloc(&work, lc ? lc : 1);
    entry.loan_line = arena_alloc(&work, sizeof(*entry.loan_line) * (lc ? lc : 1));
    entry.loan_col = arena_alloc(&work, sizeof(*entry.loan_col) * (lc ? lc : 1));
    if (lc) memset(entry.ended_loans, 0, lc);
    for (uint32_t i = 0; i < lc; ++i) {
        mir_origin_set_init(&entry.ref_origin[i]);
        mir_origin_set_init(&entry.elem_origin[i]);
        entry.suspended_by[i] = MIR_NO_LOCAL;
        entry.loan_line[i] = fn->locals[i].decl_line > 0 ? (uint32_t)fn->locals[i].decl_line : 0;
        entry.loan_col[i] = fn->locals[i].decl_col > 0 ? (uint32_t)fn->locals[i].decl_col : 1;
    }
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        const MirParam *p = &fn->params[pi];
        if (mir_type_is_view(m, p->type)) {
            MirOrigin o = {
                .root_local = p->local_id,
                .access = (p->mode == MIR_MODE_MUT) ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                .path = mir_path_local(p->local_id)
            };
            mir_origin_set_add(&work, &entry.ref_origin[p->local_id], o);
        }
    }

    OrigEnv *in_env = arena_alloc(&work, sizeof(*in_env) * bc);
    unsigned char *reached = arena_alloc(&work, bc);
    memset(reached, 0, bc);
    in_env[0] = oenv_clone(&work, &entry);
    reached[0] = 1;

    uint32_t qcap = bc * 8 + 16;
    uint32_t *queue = arena_alloc(&work, sizeof(*queue) * qcap);
    uint32_t qh = 0, qt = 0;
    queue[qt++] = 0;

    uint32_t max_steps = bc * 64 + 64;
    uint32_t steps = 0;
    while (qh != qt && steps < max_steps) {
        uint32_t bi = queue[qh++ % qcap];
        ++steps;
        OrigEnv out = oenv_clone(&work, &in_env[bi]);
        transfer_origin_block(&work, m, fn, &fn->blocks[bi], &out, live_out[bi], bytes,
                              &entry, diags, 0);
        const MirTerm *t = &fn->blocks[bi].term;
        uint32_t succs[2];
        uint32_t sc = 0;
        if (t->kind == MIR_TERM_BR && t->target < bc) succs[sc++] = t->target;
        else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < bc) succs[sc++] = t->target;
            if (t->else_target < bc) succs[sc++] = t->else_target;
        }
        for (uint32_t s = 0; s < sc; ++s) {
            uint32_t target = succs[s];
            OrigEnv edge = oenv_clone(&work, &out);
            if (!reached[target]) {
                in_env[target] = edge;
                reached[target] = 1;
                queue[qt++ % qcap] = target;
            } else if (oenv_merge(&work, &in_env[target], &edge)) {
                queue[qt++ % qcap] = target;
            }
        }
    }

    for (uint32_t bi = 0; bi < bc; ++bi) {
        if (!reached[bi]) continue;
        OrigEnv out = oenv_clone(&work, &in_env[bi]);
        transfer_origin_block(&work, m, fn, &fn->blocks[bi], &out, live_out[bi], bytes,
                              &entry, diags, 1);
    }

    arena_free(&work);
    return (diags ? diags->count : 0) == before;
}
