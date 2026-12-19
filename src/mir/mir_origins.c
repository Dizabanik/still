#include "still/mir.h"
#include <stdio.h>
#include <string.h>

typedef struct {
    MirPath path;
    int is_loop_injective;
    uint32_t induction_local;
    uint32_t block_id;
    uint32_t inst_id;
    uint32_t loan_block_id;
    uint32_t loan_inst_id;
} MutPushRec;

typedef struct {
    int valid;
    uint32_t block_id;
    uint32_t inst_id;
} LoanSite;

typedef struct {
    MutPushRec *items;
    uint32_t count;
    uint32_t cap;
} MutPushSet;

typedef struct {
    MirOriginSet *origins;          /* length = local_count */
    MutPushSet *mut_pushes;         /* length = local_count */
    LoanSite *loan_sites;           /* length = local_count */
    unsigned char *loop_induction;  /* length = local_count */
    unsigned char *ended_loans;     /* length = local_count */
    MirFact *facts;
    uint32_t local_count;
} OrigEnv;

static void push_rec_add(Arena *arena, MutPushSet *s, MutPushRec rec) {
    for (uint32_t i = 0; i < s->count; ++i) {
        if (s->items[i].is_loop_injective == rec.is_loop_injective &&
            s->items[i].induction_local == rec.induction_local &&
            s->items[i].block_id == rec.block_id &&
            s->items[i].inst_id == rec.inst_id &&
            s->items[i].loan_block_id == rec.loan_block_id &&
            s->items[i].loan_inst_id == rec.loan_inst_id &&
            mir_path_equal(&s->items[i].path, &rec.path)) return;
    }
    if (s->count == s->cap) {
        uint32_t next = s->cap ? s->cap * 2 : 4;
        MutPushRec *grown = arena_alloc(arena, sizeof(*grown) * next);
        if (s->count) memcpy(grown, s->items, sizeof(*grown) * s->count);
        s->items = grown;
        s->cap = next;
    }
    rec.path = mir_path_clone(arena, &rec.path);
    s->items[s->count++] = rec;
}

static int push_set_union(Arena *arena, MutPushSet *dst, const MutPushSet *src) {
    uint32_t before = dst->count;
    for (uint32_t i = 0; i < src->count; ++i) push_rec_add(arena, dst, src->items[i]);
    return dst->count != before;
}

static int fact_contains(const MirFact *list, const MirFact *f) {
    for (const MirFact *it = list; it; it = it->next) {
        if (it->kind != f->kind) continue;
        if (it->kind == MIR_FACT_ALL_DISTINCT) {
            if (it->local_id == f->local_id) return 1;
        } else if (mir_sym_equal(&it->lhs, &f->lhs) && mir_sym_equal(&it->rhs, &f->rhs)) {
            return 1;
        }
    }
    return 0;
}

static MirFact *facts_append(Arena *arena, MirFact *base, const MirFact *extra) {
    MirFact *head = base;
    for (const MirFact *it = extra; it; it = it->next) {
        if (fact_contains(head, it)) continue;
        MirFact *c = arena_alloc(arena, sizeof(*c));
        *c = *it;
        c->next = head;
        head = c;
    }
    return head;
}

static MirFact *facts_intersect(Arena *arena, const MirFact *a, const MirFact *b) {
    MirFact *out = NULL;
    for (const MirFact *it = a; it; it = it->next) {
        if (!fact_contains(b, it)) continue;
        MirFact *c = arena_alloc(arena, sizeof(*c));
        *c = *it;
        c->next = out;
        out = c;
    }
    return out;
}

static int facts_equal(const MirFact *a, const MirFact *b) {
    for (const MirFact *it = a; it; it = it->next)
        if (!fact_contains(b, it)) return 0;
    for (const MirFact *it = b; it; it = it->next)
        if (!fact_contains(a, it)) return 0;
    return 1;
}

static OrigEnv oenv_clone(Arena *arena, const OrigEnv *src) {
    OrigEnv dst;
    uint32_t lc = src->local_count;
    dst.local_count = lc;
    dst.facts = src->facts;
    dst.origins = arena_alloc(arena, sizeof(*dst.origins) * (lc ? lc : 1));
    dst.mut_pushes = arena_alloc(arena, sizeof(*dst.mut_pushes) * (lc ? lc : 1));
    dst.loan_sites = arena_alloc(arena, sizeof(*dst.loan_sites) * (lc ? lc : 1));
    dst.loop_induction = arena_alloc(arena, lc ? lc : 1);
    dst.ended_loans = arena_alloc(arena, lc ? lc : 1);
    if (lc) {
        memcpy(dst.loan_sites, src->loan_sites, sizeof(*dst.loan_sites) * lc);
        memcpy(dst.loop_induction, src->loop_induction, lc);
        memcpy(dst.ended_loans, src->ended_loans, lc);
    }
    for (uint32_t i = 0; i < lc; ++i) {
        mir_origin_set_init(&dst.origins[i]);
        mir_origin_set_union(arena, &dst.origins[i], &src->origins[i]);
        dst.mut_pushes[i] = (MutPushSet){0};
        push_set_union(arena, &dst.mut_pushes[i], &src->mut_pushes[i]);
    }
    return dst;
}

static int oenv_merge(Arena *arena, OrigEnv *dst, const OrigEnv *inc) {
    int changed = 0;
    for (uint32_t i = 0; i < dst->local_count; ++i) {
        changed |= mir_origin_set_union(arena, &dst->origins[i], &inc->origins[i]);
        changed |= push_set_union(arena, &dst->mut_pushes[i], &inc->mut_pushes[i]);
        unsigned char ind = dst->loop_induction[i] & inc->loop_induction[i];
        if (ind != dst->loop_induction[i]) { dst->loop_induction[i] = ind; changed = 1; }
        unsigned char el = dst->ended_loans[i] & inc->ended_loans[i];
        if (el != dst->ended_loans[i]) { dst->ended_loans[i] = el; changed = 1; }
        if (!dst->loan_sites[i].valid && inc->loan_sites[i].valid) {
            dst->loan_sites[i] = inc->loan_sites[i];
            changed = 1;
        } else if (dst->loan_sites[i].valid && inc->loan_sites[i].valid &&
                   (dst->loan_sites[i].block_id != inc->loan_sites[i].block_id ||
                    dst->loan_sites[i].inst_id != inc->loan_sites[i].inst_id)) {
            dst->loan_sites[i].valid = 0;
            changed = 1;
        }
    }
    MirFact *inter = facts_intersect(arena, dst->facts, inc->facts);
    if (!facts_equal(dst->facts, inter)) { dst->facts = inter; changed = 1; }
    return changed;
}

/* --- Backward liveness for NLL borrow-lock precision --- */
static void bitset_set(unsigned char *bs, uint32_t id) { bs[id >> 3] |= (unsigned char)(1u << (id & 7)); }
static int bitset_get(const unsigned char *bs, uint32_t id) { return (bs[id >> 3] >> (id & 7)) & 1; }

static void inst_use_def(const MirInst *in, unsigned char *use, unsigned char *def, uint32_t lc) {
    if (in->has_src_path && in->src_path.root_local < lc) bitset_set(use, in->src_path.root_local);
    if (in->has_src2_path && in->src2_path.root_local < lc) bitset_set(use, in->src2_path.root_local);
    if (in->op == MIR_OP_VEC_PUSH && in->has_dst_path && in->dst_path.root_local < lc)
        bitset_set(use, in->dst_path.root_local);
    if (in->op == MIR_OP_ORIGIN_JOIN && in->has_dst_path && in->dst_path.root_local < lc)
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
    if (in->op == MIR_OP_END_SCOPE) {
        return;
    }
    if (in->op == MIR_OP_STORE && in->has_dst_path && in->dst_path.proj_count == 0 &&
        in->dst_path.root_local < lc) {
        bitset_set(def, in->dst_path.root_local);
    }
    if (in->op == MIR_OP_REINIT && in->has_dst_path && in->dst_path.proj_count == 0 &&
        in->dst_path.root_local < lc) {
        bitset_set(def, in->dst_path.root_local);
    }
    if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
        in->op != MIR_OP_END_LOAN && in->op != MIR_OP_VEC_PUSH) {
        bitset_set(def, in->dst_local);
    }
}

static void compute_live_out(Arena *arena, const MirFunc *fn, unsigned char ***live_in_out,
                             unsigned char ***live_out_out, uint32_t bytes) {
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
            /* Mut parameters are implicitly live at function return for holds() checks. */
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
                for (uint32_t k = 0; k < bytes; ++k) {
                    cur[k] = (unsigned char)((cur[k] & ~def[k]) | use[k]);
                }
            }
            for (uint32_t k = 0; k < bytes; ++k) {
                if (live_in[bi][k] != cur[k]) { live_in[bi][k] = cur[k]; changed = 1; }
            }
        }
    }
    *live_in_out = live_in;
    *live_out_out = live_out;
}

static int path_is_loop_injective(const MirPath *p, const unsigned char *ind, uint32_t lc) {
    for (uint32_t i = 0; i < p->proj_count; ++i) {
        if (p->projs[i].kind != MIR_PROJ_INDEX) continue;
        const MirSymExpr *e = &p->projs[i].index_expr;
        if (e->kind == MIR_SYM_LOCAL && e->local_id < lc && ind[e->local_id]) return 1;
        if (e->kind == MIR_SYM_AFFINE && e->scale != 0 && e->local_id < lc && ind[e->local_id])
            return 1;
    }
    return 0;
}

static uint32_t path_induction_local(const MirPath *p, const unsigned char *ind, uint32_t lc) {
    for (uint32_t i = 0; i < p->proj_count; ++i) {
        if (p->projs[i].kind != MIR_PROJ_INDEX) continue;
        const MirSymExpr *e = &p->projs[i].index_expr;
        if ((e->kind == MIR_SYM_LOCAL || (e->kind == MIR_SYM_AFFINE && e->scale != 0)) &&
            e->local_id < lc && ind[e->local_id]) return e->local_id;
    }
    return MIR_NO_LOCAL;
}

/* Check whether a write/read on `target` violates any origin held by a live local.
 * When `is_loan_mut` is 1, a prior `mut` element pushed into a Vec from the EXACT
 * same loop-injective `LOAN_MUT` instruction site is disjoint across iterations. */
static int origin_disjoint_by_loop_loan(const OrigEnv *env, uint32_t vec_id,
                                        const MirOrigin *o, const MirPath *target,
                                        int is_loan_mut, uint32_t blk_id, uint32_t inst_id) {
    if (!is_loan_mut || o->access != MIR_ORIGIN_MUT) return 0;
    if (!path_is_loop_injective(target, env->loop_induction, env->local_count)) return 0;
    uint32_t ind = path_induction_local(target, env->loop_induction, env->local_count);
    const MutPushSet *ps = &env->mut_pushes[vec_id];
    if (ps->count == 0) return 0;
    for (uint32_t p = 0; p < ps->count; ++p) {
        const MutPushRec *rec = &ps->items[p];
        if (!mir_paths_may_overlap(&rec->path, target, env->facts)) continue;
        if (!(rec->is_loop_injective && rec->induction_local == ind &&
              rec->loan_block_id == blk_id && rec->loan_inst_id == inst_id &&
              mir_path_equal(&rec->path, target))) {
            return 0;
        }
    }
    return 1;
}

static void check_lock_conflict(const MirFunc *fn, const OrigEnv *env,
                                const unsigned char *live_after,
                                const MirPath *target, int is_write,
                                uint32_t ignore_local, uint32_t line,
                                int is_loan_mut, uint32_t blk_id, uint32_t inst_id,
                                MirDiagList *diags) {
    for (uint32_t v = 0; v < fn->local_count; ++v) {
        if (v == ignore_local || env->ended_loans[v]) continue;
        if (!bitset_get(live_after, v)) continue;
        const MirOriginSet *os = &env->origins[v];
        for (uint32_t oi = 0; oi < os->count; ++oi) {
            const MirOrigin *o = &os->items[oi];
            /* A view parameter's own abstract root origin represents the caller's
             * backing storage, not a second aliasing borrow locking itself. */
            if (v == target->root_local && o->root_local == v && o->path.proj_count == 0)
                continue;
            if (!mir_paths_may_overlap(&o->path, target, env->facts)) continue;
            if (origin_disjoint_by_loop_loan(env, v, o, target, is_loan_mut, blk_id, inst_id))
                continue;
            if (is_write || o->access == MIR_ORIGIN_MUT) {
                char msg[256];
                snprintf(msg, sizeof(msg),
                         "cannot %s `%s` while live view `%s` holds %s borrow from it",
                         is_write ? "mutate/move/drop" : "read",
                         target->root_local < fn->local_count ? fn->locals[target->root_local].name : "?",
                         fn->locals[v].name,
                         o->access == MIR_ORIGIN_MUT ? "exclusive `mut`" : "`read`");
                mir_diag_add(diags, MIR_ERR_ORIGIN_LOCK, line, fn->name, msg,
                             "drop or overwrite the view before conflicting access");
                return;
            }
        }
    }
}

static int field_origin_slot(const MirModule *m, const MirFunc *fn, const MirPath *p) {
    if (p->proj_count == 0) return -1;
    const MirType *t = fn->locals[p->root_local].type;
    for (uint32_t i = 0; i < p->proj_count && t; ++i) {
        if (p->projs[i].kind == MIR_PROJ_FIELD && t->kind == MIR_TY_STRUCT) {
            const MirStruct *st = mir_find_struct(m, t->name);
            if (!st || p->projs[i].field_index >= st->field_count) return -1;
            if (i + 1 == p->proj_count && st->fields[p->projs[i].field_index].origin_slot >= 0)
                return st->fields[p->projs[i].field_index].origin_slot;
            t = st->fields[p->projs[i].field_index].type;
        } else if (p->projs[i].kind == MIR_PROJ_INDEX) {
            t = t->inner;
        } else if (p->projs[i].kind == MIR_PROJ_DEREF) {
            t = t->inner;
        } else {
            return -1;
        }
    }
    return -1;
}

static void extract_path_origins(Arena *arena, const MirModule *m, const MirFunc *fn,
                                 const OrigEnv *env, const MirPath *src,
                                 MirOriginSet *out) {
    mir_origin_set_init(out);
    int slot = field_origin_slot(m, fn, src);
    const MirOriginSet *root_os = &env->origins[src->root_local];
    for (uint32_t i = 0; i < root_os->count; ++i) {
        const MirOrigin *o = &root_os->items[i];
        if (slot >= 0 && o->slot >= 0 && o->slot != slot) continue;
        mir_origin_set_add(arena, out, *o);
    }
}

static int param_index_for_local(const MirFunc *fn, uint32_t local_id) {
    for (uint32_t i = 0; i < fn->param_count; ++i) {
        if (fn->params[i].local_id == local_id) return (int)i;
    }
    return -1;
}

/* Eligible origin source params for single-input return inference. */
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

static int origin_allowed_by_from(const MirModule *m, const MirFunc *fn,
                                  const MirOrigin *o) {
    int pi = param_index_for_local(fn, o->root_local);
    if (pi < 0) return 0; /* local stack/owned root escaping! */
    if (fn->has_explicit_from) {
        for (uint32_t i = 0; i < fn->from_dep_count; ++i) {
            if (fn->from_deps[i].param_index != (uint32_t)pi) continue;
            if (fn->from_deps[i].ret_slot < 0 || o->slot < 0 ||
                fn->from_deps[i].ret_slot == o->slot) return 1;
        }
        return 0;
    }
    uint32_t single = 0;
    if (count_eligible_from_params(m, fn, &single) == 1 && single == (uint32_t)pi) {
        return 1;
    }
    return 0;
}

static int origin_allowed_by_holds(const MirFunc *fn, uint32_t dst_param,
                                   const MirOrigin *o, const OrigEnv *entry_env) {
    /* Already present on dst_param at entry. */
    uint32_t dst_local = fn->params[dst_param].local_id;
    for (uint32_t i = 0; i < entry_env->origins[dst_local].count; ++i) {
        if (mir_origin_equal(&entry_env->origins[dst_local].items[i], o)) return 1;
    }
    for (uint32_t i = 0; i < fn->holds_dep_count; ++i) {
        const MirHoldsDep *hd = &fn->holds_deps[i];
        if (hd->dst_param != dst_param) continue;
        uint32_t src_local = fn->params[hd->src_param].local_id;
        if (o->root_local == src_local && (hd->dst_slot < 0 || o->slot < 0 || hd->dst_slot == o->slot))
            return 1;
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
            if (in->dst_local != MIR_NO_LOCAL) {
                mir_origin_set_init(&env->origins[in->dst_local]);
                env->mut_pushes[in->dst_local] = (MutPushSet){0};
                env->ended_loans[in->dst_local] = 0;
            }
            break;

        case MIR_OP_LOOP_INDEX:
            if (in->dst_local != MIR_NO_LOCAL) {
                mir_origin_set_init(&env->origins[in->dst_local]);
                env->loop_induction[in->dst_local] = 1;
            }
            break;

        case MIR_OP_END_LOAN:
            if (in->dst_local < lc) env->ended_loans[in->dst_local] = 1;
            break;

        case MIR_OP_END_SCOPE:
            if (in->dst_local < lc) {
                if (emit_diags) {
                    MirPath sp = mir_path_local(in->dst_local);
                    check_lock_conflict(fn, env, la, &sp, 1, in->dst_local, in->line,
                                        0, blk->id, ii, diags);
                }
                mir_origin_set_init(&env->origins[in->dst_local]);
                env->mut_pushes[in->dst_local] = (MutPushSet){0};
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
                    check_lock_conflict(fn, env, la, &in->src_path, acc == MIR_ORIGIN_MUT,
                                        in->dst_local, in->line,
                                        in->op == MIR_OP_LOAN_MUT, blk->id, ii, diags);
                }
                MirOriginSet next;
                mir_origin_set_init(&next);
                /* If src itself carries origins (view-of-view), propagate them; otherwise borrow src. */
                MirOriginSet carried;
                extract_path_origins(arena, m, fn, env, &in->src_path, &carried);
                if (carried.count > 0) {
                    for (uint32_t k = 0; k < carried.count; ++k) {
                        MirOrigin co = carried.items[k];
                        if (acc == MIR_ORIGIN_MUT) co.access = MIR_ORIGIN_MUT;
                        if (fn->locals[in->dst_local].origin_slot >= 0)
                            co.slot = fn->locals[in->dst_local].origin_slot;
                        mir_origin_set_add(arena, &next, co);
                    }
                } else {
                    MirOrigin o = {
                        .root_local = in->src_path.root_local,
                        .access = acc,
                        .slot = fn->locals[in->dst_local].origin_slot,
                        .path = mir_path_clone(arena, &in->src_path)
                    };
                    mir_origin_set_add(arena, &next, o);
                }
                env->origins[in->dst_local] = next;
                env->ended_loans[in->dst_local] = 0;
                env->loan_sites[in->dst_local] = (LoanSite){ .valid = 1, .block_id = blk->id, .inst_id = ii };
            }
            break;

        case MIR_OP_COPY:
        case MIR_OP_MOVE:
        case MIR_OP_FIELD_MOVE:
        case MIR_OP_LOAD:
            if (in->has_src_path && emit_diags) {
                check_lock_conflict(fn, env, la, &in->src_path, in->op != MIR_OP_COPY && in->op != MIR_OP_LOAD,
                                    in->dst_local, in->line, 0, blk->id, ii, diags);
            }
            if (in->dst_local != MIR_NO_LOCAL) {
                if (in->has_src_path &&
                    mir_type_is_view(m, fn->locals[in->dst_local].type)) {
                    extract_path_origins(arena, m, fn, env, &in->src_path, &env->origins[in->dst_local]);
                    env->mut_pushes[in->dst_local] = (MutPushSet){0};
                    push_set_union(arena, &env->mut_pushes[in->dst_local],
                                   &env->mut_pushes[in->src_path.root_local]);
                    env->loan_sites[in->dst_local] = env->loan_sites[in->src_path.root_local];
                } else {
                    mir_origin_set_init(&env->origins[in->dst_local]);
                    env->mut_pushes[in->dst_local] = (MutPushSet){0};
                    env->loan_sites[in->dst_local] = (LoanSite){0};
                }
                env->ended_loans[in->dst_local] = 0;
            }
            break;

        case MIR_OP_REINIT:
        case MIR_OP_STORE:
            if (in->has_dst_path && emit_diags) {
                check_lock_conflict(fn, env, la, &in->dst_path, 1,
                                    in->dst_path.proj_count == 0 ? in->dst_path.root_local : MIR_NO_LOCAL,
                                    in->line, 0, blk->id, ii, diags);
            }
            if (in->has_dst_path) {
                uint32_t dl = in->dst_path.root_local;
                if (in->dst_path.proj_count == 0) {
                    /* Full overwrite narrows origin set (e.g., tokens = Vec::new())! */
                    mir_origin_set_init(&env->origins[dl]);
                    env->mut_pushes[dl] = (MutPushSet){0};
                    env->ended_loans[dl] = 0;
                }
                if (in->has_src_path && !in->is_static_origin) {
                    MirOriginSet src_os;
                    extract_path_origins(arena, m, fn, env, &in->src_path, &src_os);
                    int target_slot = field_origin_slot(m, fn, &in->dst_path);
                    for (uint32_t k = 0; k < src_os.count; ++k) {
                        MirOrigin o = src_os.items[k];
                        if (target_slot >= 0) o.slot = target_slot;
                        mir_origin_set_add(arena, &env->origins[dl], o);
                    }
                    push_set_union(arena, &env->mut_pushes[dl],
                                   &env->mut_pushes[in->src_path.root_local]);
                }
            }
            break;

        case MIR_OP_ORIGIN_JOIN:
            if (in->has_dst_path && in->has_src_path) {
                uint32_t dl = in->dst_path.root_local;
                MirOriginSet src_os;
                extract_path_origins(arena, m, fn, env, &in->src_path, &src_os);
                int target_slot = field_origin_slot(m, fn, &in->dst_path);
                if (src_os.count > 0) {
                    for (uint32_t k = 0; k < src_os.count; ++k) {
                        MirOrigin o = src_os.items[k];
                        if (target_slot >= 0) o.slot = target_slot;
                        mir_origin_set_add(arena, &env->origins[dl], o);
                    }
                }
            }
            break;

        case MIR_OP_FREE:
        case MIR_OP_DROP:
            if (in->has_src_path && emit_diags) {
                check_lock_conflict(fn, env, la, &in->src_path, 1,
                                    in->src_path.root_local, in->line, 0, blk->id, ii, diags);
            }
            if (in->has_src_path && in->src_path.proj_count == 0) {
                mir_origin_set_init(&env->origins[in->src_path.root_local]);
                env->mut_pushes[in->src_path.root_local] = (MutPushSet){0};
            }
            break;

        case MIR_OP_VEC_PUSH:
            if (in->has_dst_path && in->has_src_path) {
                uint32_t vec_id = in->dst_path.root_local;
                uint32_t elem_id = in->src_path.root_local;
                MirOriginSet elem_os;
                extract_path_origins(arena, m, fn, env, &in->src_path, &elem_os);
                if (emit_diags) {
                    /* No self-invalidating push: element origin must not overlap target vec. */
                    for (uint32_t k = 0; k < elem_os.count; ++k) {
                        if (mir_paths_may_overlap(&elem_os.items[k].path, &in->dst_path, env->facts)) {
                            mir_diag_add(diags, MIR_ERR_ORIGIN_LOCK, in->line, fn->name,
                                         "cannot push a view referencing its own target Vec",
                                         "pushing may reallocate and invalidate the borrowed element");
                        }
                    }
                    /* Lock conflict on target vec itself. */
                    check_lock_conflict(fn, env, la, &in->dst_path, 1, vec_id, in->line, 0, blk->id, ii, diags);
                }
                /* Disjointness check for Vec<mut Elem>. */
                for (uint32_t k = 0; k < elem_os.count; ++k) {
                    if (elem_os.items[k].access != MIR_ORIGIN_MUT) continue;
                    LoanSite ls = env->loan_sites[elem_id];
                    MutPushRec rec = {
                        .path = elem_os.items[k].path,
                        .is_loop_injective = path_is_loop_injective(&elem_os.items[k].path, env->loop_induction, lc),
                        .induction_local = path_induction_local(&elem_os.items[k].path, env->loop_induction, lc),
                        .block_id = blk->id,
                        .inst_id = ii,
                        .loan_block_id = ls.valid ? ls.block_id : UINT32_MAX,
                        .loan_inst_id = ls.valid ? ls.inst_id : UINT32_MAX
                    };
                    if (emit_diags) {
                        for (uint32_t p = 0; p < env->mut_pushes[vec_id].count; ++p) {
                            const MutPushRec *prev = &env->mut_pushes[vec_id].items[p];
                            /* Same loop-injective affine path from the same push site across
                             * distinct loop iterations is disjoint; two distinct pushes of buf[i]
                             * in the same iteration still collide! */
                            if (rec.is_loop_injective && prev->is_loop_injective &&
                                rec.induction_local == prev->induction_local &&
                                rec.block_id == prev->block_id &&
                                rec.inst_id == prev->inst_id &&
                                mir_path_equal(&rec.path, &prev->path)) {
                                continue;
                            }
                            if (mir_paths_may_overlap(&prev->path, &rec.path, env->facts)) {
                                mir_diag_add(diags, MIR_ERR_DISJOINTNESS, in->line, fn->name,
                                             "pushing `mut` view into Vec may alias an earlier `mut` element",
                                             "prove disjointness (constant index, `i != j`, loop induction, or distinct fields)");
                            }
                        }
                    }
                    push_rec_add(arena, &env->mut_pushes[vec_id], rec);
                }
                mir_origin_set_union(arena, &env->origins[vec_id], &elem_os);
                (void)elem_id;
            }
            break;

        case MIR_OP_VEC_POP:
            /* Intentionally conservative: popping does NOT shrink OriginSet. */
            if (in->has_src_path && emit_diags) {
                check_lock_conflict(fn, env, la, &in->src_path, 1,
                                    in->src_path.root_local, in->line, 0, blk->id, ii, diags);
            }
            if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                mir_origin_set_init(&env->origins[in->dst_local]);
                mir_origin_set_union(arena, &env->origins[in->dst_local],
                                     &env->origins[in->src_path.root_local]);
            }
            break;

        case MIR_OP_SEND:
        case MIR_OP_GLOBAL_STORE:
            if (in->has_src_path && emit_diags) {
                MirOriginSet src_os;
                extract_path_origins(arena, m, fn, env, &in->src_path, &src_os);
                if (src_os.count > 0) {
                    mir_diag_add(diags, MIR_ERR_SEND_ORIGIN, in->line, fn->name,
                                 in->op == MIR_OP_SEND
                                     ? "cannot send a `view` value with non-empty origins across threads"
                                     : "cannot store a `view` value with non-empty origins into a global",
                                 "globals and OS-thread channels require fully owned or POD values (origin == empty)");
                }
            }
            break;

        case MIR_OP_CALL:
        case MIR_OP_CALL_INDIRECT: {
            if (emit_diags) {
                for (uint32_t i = 0; i < in->arg_count; ++i) {
                    const MirCallArg *ai = &in->args[i];
                    if (ai->mode == MIR_MODE_MUT || ai->mode == MIR_MODE_TAKE) {
                        check_lock_conflict(fn, env, la, &ai->path, 1,
                                            ai->mode == MIR_MODE_MUT ? ai->path.root_local : MIR_NO_LOCAL,
                                            in->line, 0, blk->id, ii, diags);
                    } else {
                        check_lock_conflict(fn, env, la, &ai->path, 0, MIR_NO_LOCAL, in->line, 0, blk->id, ii, diags);
                    }
                }
            }
            const MirFunc *callee = (in->op == MIR_OP_CALL) ? mir_find_func(m, in->callee_name) : NULL;
            if (callee) {
                /* Apply callee `holds(dst <- src)` transitively! */
                for (uint32_t hi = 0; hi < callee->holds_dep_count; ++hi) {
                    const MirHoldsDep *hd = &callee->holds_deps[hi];
                    if (hd->dst_param >= in->arg_count || hd->src_param >= in->arg_count) continue;
                    const MirCallArg *dst_arg = &in->args[hd->dst_param];
                    const MirCallArg *src_arg = &in->args[hd->src_param];
                    MirOriginSet src_os;
                    extract_path_origins(arena, m, fn, env, &src_arg->path, &src_os);
                    if (src_os.count > 0) {
                        for (uint32_t k = 0; k < src_os.count; ++k) {
                            MirOrigin co = src_os.items[k];
                            if (hd->dst_slot >= 0) co.slot = hd->dst_slot;
                            mir_origin_set_add(arena, &env->origins[dst_arg->path.root_local], co);
                        }
                    } else {
                        MirOrigin o = {
                            .root_local = src_arg->path.root_local,
                            .access = (src_arg->mode == MIR_MODE_MUT) ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                            .slot = hd->dst_slot,
                            .path = mir_path_clone(arena, &src_arg->path)
                        };
                        mir_origin_set_add(arena, &env->origins[dst_arg->path.root_local], o);
                    }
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
                            extract_path_origins(arena, m, fn, env, &pa->path, &arg_os);
                            if (arg_os.count > 0) {
                                for (uint32_t k = 0; k < arg_os.count; ++k) {
                                    MirOrigin co = arg_os.items[k];
                                    if (callee->from_deps[fi].ret_slot >= 0)
                                        co.slot = callee->from_deps[fi].ret_slot;
                                    mir_origin_set_add(arena, &ret_os, co);
                                }
                            } else {
                                MirOrigin o = {
                                    .root_local = pa->path.root_local,
                                    .access = (pa->mode == MIR_MODE_MUT) ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                                    .slot = callee->from_deps[fi].ret_slot,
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
                            extract_path_origins(arena, m, fn, env, &pa->path, &arg_os);
                            if (arg_os.count > 0) {
                                mir_origin_set_union(arena, &ret_os, &arg_os);
                            } else {
                                MirOrigin o = {
                                    .root_local = pa->path.root_local,
                                    .access = (pa->mode == MIR_MODE_MUT) ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                                    .slot = -1,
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
                    env->origins[in->dst_local] = ret_os;
                    env->ended_loans[in->dst_local] = 0;
                } else if (in->dst_local != MIR_NO_LOCAL) {
                    mir_origin_set_init(&env->origins[in->dst_local]);
                }
            } else if (in->op == MIR_OP_CALL_INDIRECT && in->dst_local != MIR_NO_LOCAL &&
                       in->has_src_path && fn->locals[in->src_path.root_local].type &&
                       fn->locals[in->src_path.root_local].type->kind == MIR_TY_CALLBACK) {
                const MirType *ct = fn->locals[in->src_path.root_local].type;
                MirOriginSet ret_os;
                mir_origin_set_init(&ret_os);
                for (uint32_t fi = 0; fi < ct->cb_ret_from_count; ++fi) {
                    uint32_t pi = ct->cb_ret_from[fi];
                    if (pi >= in->arg_count) continue;
                    const MirCallArg *pa = &in->args[pi];
                    MirOriginSet arg_os;
                    extract_path_origins(arena, m, fn, env, &pa->path, &arg_os);
                    if (arg_os.count > 0) mir_origin_set_union(arena, &ret_os, &arg_os);
                    else {
                        MirOrigin o = {
                            .root_local = pa->path.root_local,
                            .access = (pa->mode == MIR_MODE_MUT) ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                            .slot = -1,
                            .path = mir_path_clone(arena, &pa->path)
                        };
                        mir_origin_set_add(arena, &ret_os, o);
                    }
                }
                env->origins[in->dst_local] = ret_os;
            } else if (in->dst_local != MIR_NO_LOCAL) {
                if (emit_diags && mir_type_is_view(m, fn->locals[in->dst_local].type)) {
                    mir_diag_add(diags, MIR_ERR_ORIGIN_BOUNDARY, in->line, fn->name,
                                 "unknown callee returns a `view` value without declared origin contract",
                                 "declare callee signature with `from(...)`");
                }
                mir_origin_set_init(&env->origins[in->dst_local]);
            }
            break;
        }

        case MIR_OP_ASSUME:
            if (in->fact) env->facts = facts_append(arena, env->facts, in->fact);
            break;

        case MIR_OP_CHECKED_BINOP:
        case MIR_OP_WRAP_BINOP:
        case MIR_OP_CMP:
        case MIR_OP_CAST:
            if (in->dst_local != MIR_NO_LOCAL) mir_origin_set_init(&env->origins[in->dst_local]);
            break;

        case MIR_OP_GHOST:
        case MIR_OP_ASSERT:
        case MIR_OP_LINEARIZE:
            break;
        }
    }

    if (emit_diags && (blk->term.kind == MIR_TERM_RET || blk->term.kind == MIR_TERM_FAULT_RET)) {
        /* 1. Verify returned value origins do not escape locals and satisfy `from(...)`. */
        if (blk->term.has_ret_path) {
            MirOriginSet ret_os;
            extract_path_origins(arena, m, fn, env, &blk->term.ret_path, &ret_os);
            for (uint32_t k = 0; k < ret_os.count; ++k) {
                const MirOrigin *o = &ret_os.items[k];
                int pi = param_index_for_local(fn, o->root_local);
                if (pi < 0) {
                    char msg[256];
                    snprintf(msg, sizeof(msg),
                             "returned view borrows from local `%s`, which dies at function exit",
                             fn->locals[o->root_local].name);
                    mir_diag_add(diags, MIR_ERR_ORIGIN_ESCAPE, blk->term.line, fn->name, msg,
                                 "return an owned value or borrow from a declared parameter");
                } else if (!origin_allowed_by_from(m, fn, o)) {
                    char msg[256];
                    snprintf(msg, sizeof(msg),
                             "returned view borrows from parameter `%s`, which is not permitted by `from(...)`",
                             fn->params[pi].name);
                    mir_diag_add(diags, MIR_ERR_ORIGIN_BOUNDARY, blk->term.line, fn->name, msg,
                                 "add the parameter to the function's `from(...)` contract");
                }
            }
        }
        /* 2. Verify every mut parameter only absorbed origins permitted by `holds(...)`. */
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if (fn->params[pi].mode != MIR_MODE_MUT) continue;
            uint32_t pl = fn->params[pi].local_id;
            for (uint32_t k = 0; k < env->origins[pl].count; ++k) {
                const MirOrigin *o = &env->origins[pl].items[k];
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
    entry.facts = NULL;
    entry.origins = arena_alloc(&work, sizeof(*entry.origins) * (lc ? lc : 1));
    entry.mut_pushes = arena_alloc(&work, sizeof(*entry.mut_pushes) * (lc ? lc : 1));
    entry.loan_sites = arena_alloc(&work, sizeof(*entry.loan_sites) * (lc ? lc : 1));
    entry.loop_induction = arena_alloc(&work, lc ? lc : 1);
    entry.ended_loans = arena_alloc(&work, lc ? lc : 1);
    if (lc) {
        memset(entry.loan_sites, 0, sizeof(*entry.loan_sites) * lc);
        memset(entry.loop_induction, 0, lc);
        memset(entry.ended_loans, 0, lc);
    }
    for (uint32_t i = 0; i < lc; ++i) {
        mir_origin_set_init(&entry.origins[i]);
        entry.mut_pushes[i] = (MutPushSet){0};
    }
    /* View parameters start with their own abstract parameter root origin so
     * transitive `holds` and `from` verification distinguish distinct params. */
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        const MirParam *p = &fn->params[pi];
        if (mir_type_is_view(m, p->type)) {
            MirOrigin o = {
                .root_local = p->local_id,
                .access = (p->mode == MIR_MODE_MUT) ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                .slot = p->type ? p->type->origin_slot : -1,
                .path = mir_path_local(p->local_id)
            };
            mir_origin_set_add(&work, &entry.origins[p->local_id], o);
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
        MirFact *ef[2] = { out.facts, out.facts };
        uint32_t sc = 0;
        if (t->kind == MIR_TERM_BR && t->target < bc) {
            succs[sc++] = t->target;
        } else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < bc) {
                ef[sc] = t->then_fact ? facts_append(&work, out.facts, t->then_fact) : out.facts;
                succs[sc++] = t->target;
            }
            if (t->else_target < bc) {
                ef[sc] = t->else_fact ? facts_append(&work, out.facts, t->else_fact) : out.facts;
                succs[sc++] = t->else_target;
            }
        }
        for (uint32_t s = 0; s < sc; ++s) {
            uint32_t target = succs[s];
            OrigEnv edge = oenv_clone(&work, &out);
            edge.facts = ef[s];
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
