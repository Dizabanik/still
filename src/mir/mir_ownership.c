#include "still/mir.h"
#include <stdio.h>
#include <string.h>

typedef enum {
    ST_UNINIT = 0,
    ST_LIVE = 1,
    ST_MOVED = 2,
    ST_PARTIAL = 3,
    ST_MAYBE_MOVED = 4
} LocState;

typedef struct {
    LocState state;
    MirPath *moved_paths;
    uint32_t moved_count;
    uint32_t moved_cap;
    uint32_t moved_line;
    uint32_t moved_col;
} OwnSlot;

typedef struct {
    OwnSlot *slots;
    uint32_t local_count;
    MirFact *facts;
} OwnEnv;

static void slot_add_moved(Arena *arena, OwnSlot *slot, const MirPath *p) {
    for (uint32_t i = 0; i < slot->moved_count; ++i) {
        if (mir_path_equal(&slot->moved_paths[i], p)) return;
    }
    if (slot->moved_count == slot->moved_cap) {
        uint32_t next = slot->moved_cap ? slot->moved_cap * 2 : 4;
        MirPath *grown = arena_alloc(arena, sizeof(*grown) * next);
        if (slot->moved_count) memcpy(grown, slot->moved_paths, sizeof(*grown) * slot->moved_count);
        slot->moved_paths = grown;
        slot->moved_cap = next;
    }
    slot->moved_paths[slot->moved_count++] = mir_path_clone(arena, p);
}

static void slot_remove_covered(OwnSlot *slot, const MirPath *reinit) {
    uint32_t out = 0;
    for (uint32_t i = 0; i < slot->moved_count; ++i) {
        if (!mir_path_is_prefix(reinit, &slot->moved_paths[i])) {
            slot->moved_paths[out++] = slot->moved_paths[i];
        }
    }
    slot->moved_count = out;
}

static OwnEnv env_clone(Arena *arena, const OwnEnv *src) {
    OwnEnv dst;
    dst.local_count = src->local_count;
    dst.facts = src->facts;
    dst.slots = arena_alloc(arena, sizeof(*dst.slots) * (src->local_count ? src->local_count : 1));
    for (uint32_t i = 0; i < src->local_count; ++i) {
        dst.slots[i].state = src->slots[i].state;
        dst.slots[i].moved_count = src->slots[i].moved_count;
        dst.slots[i].moved_cap = src->slots[i].moved_count;
        dst.slots[i].moved_line = src->slots[i].moved_line;
        dst.slots[i].moved_col = src->slots[i].moved_col;
        if (src->slots[i].moved_count) {
            dst.slots[i].moved_paths = arena_alloc(arena, sizeof(MirPath) * src->slots[i].moved_count);
            for (uint32_t j = 0; j < src->slots[i].moved_count; ++j)
                dst.slots[i].moved_paths[j] = mir_path_clone(arena, &src->slots[i].moved_paths[j]);
        } else {
            dst.slots[i].moved_paths = NULL;
        }
    }
    return dst;
}

static int fact_list_contains(const MirFact *list, const MirFact *f) {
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
        if (fact_list_contains(head, it)) continue;
        MirFact *copy = arena_alloc(arena, sizeof(*copy));
        *copy = *it;
        copy->next = head;
        head = copy;
    }
    return head;
}

static MirFact *facts_intersect(Arena *arena, const MirFact *a, const MirFact *b) {
    MirFact *out = NULL;
    for (const MirFact *it = a; it; it = it->next) {
        if (!fact_list_contains(b, it)) continue;
        MirFact *copy = arena_alloc(arena, sizeof(*copy));
        *copy = *it;
        copy->next = out;
        out = copy;
    }
    return out;
}

static int facts_equal(const MirFact *a, const MirFact *b) {
    for (const MirFact *it = a; it; it = it->next)
        if (!fact_list_contains(b, it)) return 0;
    for (const MirFact *it = b; it; it = it->next)
        if (!fact_list_contains(a, it)) return 0;
    return 1;
}

static int env_merge(Arena *arena, OwnEnv *dst, const OwnEnv *inc) {
    int changed = 0;
    for (uint32_t i = 0; i < dst->local_count; ++i) {
        OwnSlot *d = &dst->slots[i];
        const OwnSlot *s = &inc->slots[i];
        LocState prev = d->state;
        uint32_t prev_moved = d->moved_count;
        if (d->state == s->state && s->moved_count == 0) {
            if (!d->moved_line && s->moved_line) {
                d->moved_line = s->moved_line;
                d->moved_col = s->moved_col;
            }
            continue;
        }
        if (!d->moved_line && s->moved_line) {
            d->moved_line = s->moved_line;
            d->moved_col = s->moved_col;
        }

        if (d->state == ST_UNINIT || s->state == ST_UNINIT) {
            if (d->state != s->state) {
                d->state = (d->state == ST_LIVE || s->state == ST_LIVE ||
                            d->state == ST_PARTIAL || s->state == ST_PARTIAL)
                               ? ST_MAYBE_MOVED
                               : ST_UNINIT;
            }
        } else if (d->state == ST_MOVED || s->state == ST_MOVED) {
            d->state = (d->state == ST_MOVED && s->state == ST_MOVED) ? ST_MOVED : ST_MAYBE_MOVED;
        } else if (d->state == ST_MAYBE_MOVED || s->state == ST_MAYBE_MOVED) {
            d->state = ST_MAYBE_MOVED;
        } else if (d->state == ST_PARTIAL || s->state == ST_PARTIAL) {
            d->state = ST_PARTIAL;
        } else {
            d->state = ST_LIVE;
        }
        for (uint32_t j = 0; j < s->moved_count; ++j) {
            slot_add_moved(arena, d, &s->moved_paths[j]);
        }
        if (d->state != prev || d->moved_count != prev_moved) changed = 1;
    }
    MirFact *inter = facts_intersect(arena, dst->facts, inc->facts);
    if (!facts_equal(dst->facts, inter)) {
        dst->facts = inter;
        changed = 1;
    }
    return changed;
}

static int path_is_live(const OwnEnv *env, const MirPath *p, const MirFact *facts,
                        const char **reason) {
    if (p->root_local >= env->local_count) { *reason = "invalid local"; return 0; }
    const OwnSlot *s = &env->slots[p->root_local];
    if (s->state == ST_UNINIT) { *reason = "binding is uninitialized"; return 0; }
    if (s->state == ST_MOVED) { *reason = "owner has already been moved or freed"; return 0; }
    if (s->state == ST_MAYBE_MOVED) { *reason = "owner may have been moved or freed on another path"; return 0; }
    if (s->state == ST_PARTIAL) {
        if (p->proj_count == 0) {
            *reason = "cannot use whole struct while a field is moved out";
            return 0;
        }
        for (uint32_t i = 0; i < s->moved_count; ++i) {
            if (mir_paths_may_overlap(p, &s->moved_paths[i], facts)) {
                *reason = "field or element has been moved out";
                return 0;
            }
        }
    }
    return 1;
}

static void mark_moved_at(Arena *arena, OwnEnv *env, const MirPath *p, uint32_t line, uint32_t col) {
    OwnSlot *s = &env->slots[p->root_local];
    if (line) { s->moved_line = line; s->moved_col = col; }
    if (p->proj_count == 0) {
        s->state = ST_MOVED;
        s->moved_count = 0;
    } else {
        slot_add_moved(arena, s, p);
        if (s->state == ST_LIVE) s->state = ST_PARTIAL;
    }
}

static void mark_live(OwnEnv *env, const MirPath *p) {
    OwnSlot *s = &env->slots[p->root_local];
    if (p->proj_count == 0) {
        s->state = ST_LIVE;
        s->moved_count = 0;
    } else if (s->state == ST_PARTIAL) {
        slot_remove_covered(s, p);
        if (s->moved_count == 0) s->state = ST_LIVE;
    } else if (s->state == ST_UNINIT) {
        s->state = ST_PARTIAL;
    }
}

static const MirType *local_type(const MirFunc *fn, uint32_t local_id) {
    return local_id < fn->local_count ? fn->locals[local_id].type : NULL;
}

static int path_type_is_copy(const MirModule *m, const MirFunc *fn, const MirPath *p) {
    const MirType *t = local_type(fn, p->root_local);
    for (uint32_t i = 0; i < p->proj_count && t; ++i) {
        if (p->projs[i].kind == MIR_PROJ_FIELD) {
            if (t->kind != MIR_TY_STRUCT) return 0;
            const MirStruct *st = mir_find_struct(m, t->name);
            if (!st || p->projs[i].field_index >= st->field_count) return 0;
            t = st->fields[p->projs[i].field_index].type;
        } else if (p->projs[i].kind == MIR_PROJ_INDEX) {
            if (t->kind == MIR_TY_ARRAY || t->kind == MIR_TY_VEC || t->kind == MIR_TY_VIEW_SLICE)
                t = t->inner;
            else
                return 0;
        } else if (p->projs[i].kind == MIR_PROJ_DEREF) {
            if (t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_OWNER)
                t = t->inner;
            else
                return 0;
        }
    }
    return mir_type_is_copy(m, t);
}

static int is_read_only_param(const MirFunc *fn, uint32_t local_id) {
    if (!fn || local_id >= fn->local_count) return 0;
    const MirLocal *l = &fn->locals[local_id];
    return l->is_param && l->param_mode == MIR_MODE_READ;
}

static int check_require_live_col(const MirFunc *fn, const OwnEnv *env, const MirPath *p,
                                  uint32_t line, uint32_t col, MirDiagList *diags) {
    const char *reason = NULL;
    if (!path_is_live(env, p, env->facts, &reason)) {
        char msg[256], smsg[192];
        const char *lname = p->root_local < fn->local_count ? fn->locals[p->root_local].name : "?";
        uint32_t sl = 0, sc = 1;
        smsg[0] = '\0';
        if (p->root_local < env->local_count) {
            const OwnSlot *slot = &env->slots[p->root_local];
            if (slot->moved_line) {
                sl = slot->moved_line;
                sc = slot->moved_col ? slot->moved_col : 1;
                snprintf(smsg, sizeof(smsg), "`%s` was moved or freed here", lname);
            } else if (p->root_local < fn->local_count && fn->locals[p->root_local].decl_line > 0) {
                sl = (uint32_t)fn->locals[p->root_local].decl_line;
                sc = fn->locals[p->root_local].decl_col > 0 ? (uint32_t)fn->locals[p->root_local].decl_col : 1;
                snprintf(smsg, sizeof(smsg), "`%s` declared here", lname);
            }
        }
        snprintf(msg, sizeof(msg), "use of `%s` rejected: %s", lname, reason);
        mir_diag_add_span(diags, MIR_ERR_OWNERSHIP, line, col, sl, sc,
                          smsg[0] ? smsg : NULL, fn->name, msg,
                          "re-initialize moved fields or pass by immutable borrow (default) or `mut` before moving");
        return 0;
    }
    return 1;
}

static int check_require_live(const MirFunc *fn, const OwnEnv *env, const MirPath *p,
                              uint32_t line, MirDiagList *diags) {
    return check_require_live_col(fn, env, p, line, 0, diags);
}

static void transfer_block(Arena *arena, const MirModule *m, const MirFunc *fn,
                           const MirBlock *blk, OwnEnv *env, MirDiagList *diags, int emit_diags) {
    for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
        const MirInst *in = &blk->insts[ii];
        switch (in->op) {
        case MIR_OP_FINISH_STRUCT:
            if (in->has_src_path && emit_diags)
                check_require_live(fn, env, &in->src_path, in->line, diags);
            break;
        case MIR_OP_COUNT:
            break;
        case MIR_OP_NOP:
        case MIR_OP_CONST_INT:
        case MIR_OP_CONST_FLOAT:
        case MIR_OP_CONST_BOOL:
        case MIR_OP_CONST_NULL:
        case MIR_OP_CONST_STR:
        case MIR_OP_FUNC_ADDR:
        case MIR_OP_SIZEOF:
        case MIR_OP_ALLOC:
        case MIR_OP_VEC_NEW:
        case MIR_OP_FAULT_CREATE:
        case MIR_OP_LOOP_INDEX:
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_COPY:
            if (in->has_src_path) {
                if (emit_diags) check_require_live(fn, env, &in->src_path, in->line, diags);
                if (emit_diags && !path_type_is_copy(m, fn, &in->src_path)) {
                    char msg[256];
                    snprintf(msg, sizeof(msg), "cannot implicitly copy non-copyable binding `%s`",
                             fn->locals[in->src_path.root_local].name);
                    mir_diag_add(diags, MIR_ERR_OWNERSHIP, in->line, fn->name, msg,
                                 "use `move`/`take` or explicit `try_clone()`");
                }
            }
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_MOVE:
        case MIR_OP_FIELD_MOVE:
            if (in->has_src_path) {
                if (emit_diags) {
                    check_require_live_col(fn, env, &in->src_path, in->line, in->col, diags);
                    if (!path_type_is_copy(m, fn, &in->src_path) &&
                        is_read_only_param(fn, in->src_path.root_local)) {
                        mir_diag_add_span(diags, MIR_ERR_OWNERSHIP, in->line, in->col, 0, 0, NULL, fn->name,
                                          "cannot move out of immutable borrowed parameter",
                                          "declare the parameter with `take` to transfer ownership");
                    }
                }
                if (!path_type_is_copy(m, fn, &in->src_path)) {
                    mark_moved_at(arena, env, &in->src_path, in->line, in->col);
                }
            }
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_REINIT:
            if (in->has_src_path) {
                if (emit_diags) check_require_live_col(fn, env, &in->src_path, in->line, in->col, diags);
                if (!path_type_is_copy(m, fn, &in->src_path) &&
                    !(in->has_dst_path && mir_path_equal(&in->src_path, &in->dst_path))) {
                    mark_moved_at(arena, env, &in->src_path, in->line, in->col);
                }
            }
            if (in->has_dst_path) {
                if (emit_diags && is_read_only_param(fn, in->dst_path.root_local)) {
                    mir_diag_add_span(diags, MIR_ERR_EXCLUSIVITY, in->line, in->col, 0, 0, NULL, fn->name,
                                      "cannot mutate immutable borrowed parameter",
                                      "declare the parameter as `mut` to mutate through it");
                }
                mark_live(env, &in->dst_path);
            } else if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_FREE:
        case MIR_OP_DROP:
            if (in->has_src_path) {
                if (emit_diags) {
                    check_require_live_col(fn, env, &in->src_path, in->line, in->col, diags);
                    if (is_read_only_param(fn, in->src_path.root_local)) {
                        mir_diag_add_span(diags, MIR_ERR_OWNERSHIP, in->line, in->col, 0, 0, NULL, fn->name,
                                          "cannot free/release immutable borrowed parameter",
                                          "declare the parameter with `take` to consume it");
                    }
                }
                mark_moved_at(arena, env, &in->src_path, in->line, in->col);
            }
            break;

        case MIR_OP_LOAN_READ:
        case MIR_OP_LOAN_MUT:
        case MIR_OP_SUBVIEW:
        case MIR_OP_LOAD:
            if (in->has_src_path && emit_diags) {
                check_require_live_col(fn, env, &in->src_path, in->line, in->col, diags);
                /* Immutable Shared<T> / AtomicShared<T> and read-only params forbid mut loans! */
                if (in->op == MIR_OP_LOAN_MUT &&
                    mir_type_is_shared(m, local_type(fn, in->src_path.root_local))) {
                    mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                                 "shared<T>/atomic_shared<T> is strictly immutable; cannot borrow as `mut`",
                                 "use read-only access or an explicit synchronized wrapper");
                }
                if (in->op == MIR_OP_LOAN_MUT && is_read_only_param(fn, in->src_path.root_local)) {
                    mir_diag_add_span(diags, MIR_ERR_EXCLUSIVITY, in->line, in->col, 0, 0, NULL, fn->name,
                                      "cannot borrow immutable parameter as `mut`",
                                      "declare the parameter as `mut` to mutate it");
                }
            }
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_MUT_PAIR:
            if (in->has_src_path && emit_diags)
                check_require_live(fn, env, &in->src_path, in->line, diags);
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_STORE:
            if (in->has_src_path) {
                if (emit_diags) check_require_live_col(fn, env, &in->src_path, in->line, in->col, diags);
                if (!path_type_is_copy(m, fn, &in->src_path) &&
                    !(in->has_dst_path && mir_path_equal(&in->src_path, &in->dst_path))) {
                    mark_moved_at(arena, env, &in->src_path, in->line, in->col);
                }
            }
            if (in->has_dst_path) {
                if (emit_diags && is_read_only_param(fn, in->dst_path.root_local)) {
                    mir_diag_add_span(diags, MIR_ERR_EXCLUSIVITY, in->line, in->col, 0, 0, NULL, fn->name,
                                      "cannot mutate immutable borrowed parameter",
                                      "declare the parameter as `mut` to mutate through it");
                }
                if (emit_diags && in->dst_path.proj_count > 0 &&
                    mir_type_is_shared(m, local_type(fn, in->dst_path.root_local))) {
                    mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                                 "shared<T>/atomic_shared<T> is strictly immutable; cannot mutate through it",
                                 NULL);
                }
                mark_live(env, &in->dst_path);
            }
            break;

        case MIR_OP_ORIGIN_JOIN:
            if (in->has_src_path && emit_diags)
                check_require_live(fn, env, &in->src_path, in->line, diags);
            break;

        case MIR_OP_VEC_EDIT:
            if (emit_diags && in->has_dst_path)
                check_require_live(fn, env, &in->dst_path, in->line, diags);
            if (in->has_src_path) {
                if (emit_diags) {
                    check_require_live(fn, env, &in->src_path, in->line, diags);
                    if (in->has_dst_path &&
                        mir_paths_may_overlap(&in->dst_path, &in->src_path, env->facts))
                        mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                                     "vec edit source overlaps its destination", NULL);
                }
                if (!path_type_is_copy(m, fn, &in->src_path))
                    mark_moved_at(arena, env, &in->src_path, in->line, in->col);
            }
            for (uint32_t i = 0; emit_diags && i < in->arg_count; ++i)
                check_require_live(fn, env, &in->args[i].path, in->line, diags);
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_VEC_PUSH:
            if (in->has_dst_path && emit_diags)
                check_require_live(fn, env, &in->dst_path, in->line, diags);
            if (in->has_src_path) {
                if (emit_diags) check_require_live(fn, env, &in->src_path, in->line, diags);
                if (emit_diags && in->has_dst_path &&
                    mir_paths_may_overlap(&in->dst_path, &in->src_path, env->facts)) {
                    mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                                 "cannot push a value overlapping its target Vec", NULL);
                }
                if (!path_type_is_copy(m, fn, &in->src_path))
                    mark_moved_at(arena, env, &in->src_path, in->line, in->col);
            }
            break;

        case MIR_OP_VEC_RESERVE:
            if (emit_diags && in->has_dst_path)
                check_require_live(fn, env, &in->dst_path, in->line, diags);
            /* The capacity operand and optional result have ordinary value lifetimes. */
            /* fall through */
        case MIR_OP_VEC_POP:
            if (in->has_src_path && emit_diags)
                check_require_live(fn, env, &in->src_path, in->line, diags);
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_CHECKED_BINOP:
        case MIR_OP_WRAP_BINOP:
        case MIR_OP_CMP:
            if (in->has_src_path && emit_diags)
                check_require_live(fn, env, &in->src_path, in->line, diags);
            if (in->has_src2_path && emit_diags)
                check_require_live(fn, env, &in->src2_path, in->line, diags);
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_CAST:
        case MIR_OP_UNOP:
        case MIR_OP_ENUM_TAG:
        case MIR_OP_ENUM_PAYLOAD:
        case MIR_OP_SLICE_LEN:
        case MIR_OP_RANGE_GUARD:
        case MIR_OP_VEC_CAPACITY:
            if (in->has_src_path && emit_diags)
                check_require_live(fn, env, &in->src_path, in->line, diags);
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_SLICE_SUB:
            if (in->has_src_path && emit_diags)
                check_require_live(fn, env, &in->src_path, in->line, diags);
            if (in->has_src2_path && emit_diags)
                check_require_live(fn, env, &in->src2_path, in->line, diags);
            for (uint32_t ai = 0; ai < in->arg_count; ++ai)
                if (emit_diags) check_require_live(fn, env, &in->args[ai].path, in->line, diags);
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_SLICE_COPY:
        case MIR_OP_SLICE_FILL:
        case MIR_OP_SLICE_SORT:
            if (emit_diags && in->has_dst_path)
                check_require_live(fn, env, &in->dst_path, in->line, diags);
            if (in->has_src_path) {
                if (emit_diags) check_require_live(fn, env, &in->src_path, in->line, diags);
                if (in->op == MIR_OP_SLICE_COPY) {
                    const MirType *st = mir_resolve_path_type(m, fn, &in->src_path);
                    if (st && (st->kind == MIR_TY_ARRAY || st->kind == MIR_TY_VEC) &&
                        !mir_type_is_copy(m, st->inner))
                        mark_moved_at(arena, env, &in->src_path, in->line, in->col);
                }
            }
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_SLICE_COMPARE:
        case MIR_OP_SLICE_QUERY:
        case MIR_OP_SLICE_SPLIT:
            if (emit_diags && in->has_src_path)
                check_require_live(fn, env, &in->src_path, in->line, diags);
            if (emit_diags && in->has_src2_path)
                check_require_live(fn, env, &in->src2_path, in->line, diags);
            if (in->has_dst_path) mark_live(env, &in->dst_path);
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath first = mir_path_local(in->dst_local);
                mark_live(env, &first);
            }
            break;

        case MIR_OP_ENUM_CONSTRUCT:
        case MIR_OP_INTRINSIC:
            if (in->op == MIR_OP_INTRINSIC && in->callee_name &&
                !strcmp(in->callee_name, "__wky_forget") && in->has_src_path) {
                if (emit_diags) check_require_live(fn, env, &in->src_path, in->line, diags);
                if (!path_type_is_copy(m, fn, &in->src_path))
                    mark_moved_at(arena, env, &in->src_path, in->line, in->col);
                break;
            }
            for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                if (emit_diags) check_require_live(fn, env, &in->args[ai].path, in->line, diags);
                if (in->op == MIR_OP_ENUM_CONSTRUCT &&
                    !path_type_is_copy(m, fn, &in->args[ai].path)) {
                    if (emit_diags && is_read_only_param(fn, in->args[ai].path.root_local))
                        mir_diag_add_span(diags, MIR_ERR_OWNERSHIP, in->line, in->col, 0, 0, NULL,
                                          fn->name, "cannot move payload from an immutable borrowed parameter",
                                          "declare the parameter with `take` to consume it");
                    mark_moved_at(arena, env, &in->args[ai].path, in->line, in->col);
                }
            }
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_SEND:
        case MIR_OP_GLOBAL_STORE:
            if (in->has_src_path) {
                if (emit_diags) check_require_live_col(fn, env, &in->src_path, in->line, in->col, diags);
                if (!path_type_is_copy(m, fn, &in->src_path))
                    mark_moved_at(arena, env, &in->src_path, in->line, in->col);
            }
            if (in->op == MIR_OP_GLOBAL_STORE && in->has_dst_path)
                mark_live(env, &in->dst_path);
            break;

        case MIR_OP_BOX_LAMBDA_NEW:
            if (in->has_src_path) {
                if (emit_diags) check_require_live_col(fn, env, &in->src_path, in->line, in->col, diags);
                if (!path_type_is_copy(m, fn, &in->src_path))
                    mark_moved_at(arena, env, &in->src_path, in->line, in->col);
            }
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_CALL:
        case MIR_OP_CALL_INDIRECT:
        case MIR_OP_BOX_LAMBDA_CALL:
            if ((in->op == MIR_OP_CALL_INDIRECT || in->op == MIR_OP_BOX_LAMBDA_CALL) &&
                in->has_src_path && emit_diags) {
                check_require_live_col(fn, env, &in->src_path, in->line, in->col, diags);
            }
            if (in->op == MIR_OP_BOX_LAMBDA_CALL && in->has_src_path) {
                const MirType *bt = mir_resolve_path_type(m, fn, &in->src_path);
                int lkind = (bt && bt->kind == MIR_TY_BOX_LAMBDA) ? bt->lambda_kind : (int)in->int_imm;
                if (emit_diags && lkind == 1 && is_read_only_param(fn, in->src_path.root_local)) {
                    mir_diag_add_span(diags, MIR_ERR_EXCLUSIVITY, in->line, in->col, 0, 0, NULL, fn->name,
                                      "cannot invoke mutable box_lambda through immutable parameter",
                                      "declare the parameter as `mut`");
                }
                if (lkind == 2) {
                    if (emit_diags && is_read_only_param(fn, in->src_path.root_local)) {
                        mir_diag_add_span(diags, MIR_ERR_OWNERSHIP, in->line, in->col, 0, 0, NULL, fn->name,
                                          "cannot invoke `once` box_lambda through immutable parameter",
                                          "declare the parameter as `take`");
                    }
                    mark_moved_at(arena, env, &in->src_path, in->line, in->col);
                }
            }
            if (emit_diags) {
                for (uint32_t i = 0; i < in->arg_count; ++i) {
                    const MirCallArg *ai = &in->args[i];
                    /* `out` arguments may start uninitialized (caller-allocated slot). */
                    if (ai->mode != MIR_MODE_OUT)
                        check_require_live_col(fn, env, &ai->path, in->line, in->col, diags);
                    if ((ai->mode == MIR_MODE_MUT || ai->mode == MIR_MODE_OUT) &&
                        is_read_only_param(fn, ai->path.root_local)) {
                        mir_diag_add_span(diags, MIR_ERR_EXCLUSIVITY, in->line, in->col, 0, 0, NULL, fn->name,
                                          "cannot pass immutable borrowed parameter as `mut`/`out`",
                                          "declare the parameter as `mut`");
                    }
                    if (ai->mode == MIR_MODE_TAKE && !path_type_is_copy(m, fn, &ai->path) &&
                        is_read_only_param(fn, ai->path.root_local)) {
                        mir_diag_add_span(diags, MIR_ERR_OWNERSHIP, in->line, in->col, 0, 0, NULL, fn->name,
                                          "cannot pass immutable borrowed parameter as `take`",
                                          "declare the parameter as `take`");
                    }
                    if ((ai->mode == MIR_MODE_MUT || ai->mode == MIR_MODE_OUT) &&
                        mir_type_is_shared(m, local_type(fn, ai->path.root_local))) {
                        mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                                     "shared<T>/atomic_shared<T> is strictly immutable; cannot pass as `mut`/`out`",
                                     NULL);
                    }
                    for (uint32_t j = 0; j < in->arg_count; ++j) {
                        if (i == j) continue;
                        const MirCallArg *aj = &in->args[j];
                        if ((ai->mode == MIR_MODE_MUT || ai->mode == MIR_MODE_TAKE || ai->mode == MIR_MODE_OUT) &&
                            mir_paths_may_overlap(&ai->path, &aj->path, env->facts)) {
                            if (i < j || (aj->mode != MIR_MODE_MUT && aj->mode != MIR_MODE_TAKE && aj->mode != MIR_MODE_OUT)) {
                                char msg[256];
                                snprintf(msg, sizeof(msg),
                                         "overlapping arguments in call to `%s` violate exclusivity",
                                         in->callee_name ? in->callee_name : "<indirect>");
                                mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name, msg,
                                             "prove disjoint indices/fields or pass a single `mut` root");
                            }
                        }
                        if (ai->mode == MIR_MODE_MUT && aj->is_callback_capture) {
                            for (uint32_t c = 0; c < aj->capture_root_count; ++c) {
                                MirPath cap = mir_path_local(aj->capture_roots[c]);
                                if (mir_paths_may_overlap(&ai->path, &cap, env->facts)) {
                                    char msg[256];
                                    snprintf(msg, sizeof(msg),
                                             "callback captures `%s`, which overlaps active `mut` argument",
                                             fn->locals[cap.root_local].name);
                                    mir_diag_add(diags, MIR_ERR_REENTRANCY, in->line, fn->name, msg,
                                                 "reentrant callback access to an actively mutated root is forbidden");
                                }
                            }
                        }
                    }
                }
            }
            for (uint32_t i = 0; i < in->arg_count; ++i) {
                const MirType *at = mir_resolve_path_type(m, fn, &in->args[i].path);
                const MirStruct *ls = (at && at->kind == MIR_TY_STRUCT && at->name)
                                          ? mir_find_struct(m, at->name) : NULL;
                if (in->args[i].mode == MIR_MODE_TAKE &&
                    (!path_type_is_copy(m, fn, &in->args[i].path) || (ls && ls->is_lambda))) {
                    mark_moved_at(arena, env, &in->args[i].path, in->line, in->col);
                } else if (in->args[i].mode == MIR_MODE_OUT) {
                    mark_live(env, &in->args[i].path);
                }
            }
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_ASSUME:
            if (in->fact) env->facts = facts_append(arena, env->facts, in->fact);
            break;

        case MIR_OP_LOCK_ACQUIRE:
        case MIR_OP_LOCK_RELEASE:
            if (in->has_src_path && emit_diags)
                check_require_live(fn, env, &in->src_path, in->line, diags);
            break;

        case MIR_OP_ATOMIC_LOAD:
            if (in->has_src_path && emit_diags)
                check_require_live(fn, env, &in->src_path, in->line, diags);
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_ATOMIC_STORE:
            if (in->has_src_path && emit_diags)
                check_require_live(fn, env, &in->src_path, in->line, diags);
            if (in->has_dst_path) mark_live(env, &in->dst_path);
            break;

        case MIR_OP_ATOMIC_CAS:
            if (in->has_src_path && emit_diags)
                check_require_live(fn, env, &in->src_path, in->line, diags);
            if (in->has_src2_path && emit_diags)
                check_require_live(fn, env, &in->src2_path, in->line, diags);
            if (in->cas_has_expected_out && in->has_src_path)
                mark_live(env, &in->src_path);
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_ATOMIC_RMW:
            if (in->has_dst_path && emit_diags)
                check_require_live(fn, env, &in->dst_path, in->line, diags);
            if (in->has_src_path && emit_diags)
                check_require_live(fn, env, &in->src_path, in->line, diags);
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_ATOMIC_FENCE:
            break;

        case MIR_OP_ATOMIC_WAIT:
            if (in->has_src_path && emit_diags)
                check_require_live(fn, env, &in->src_path, in->line, diags);
            if (in->has_src2_path && emit_diags)
                check_require_live(fn, env, &in->src2_path, in->line, diags);
            break;

        case MIR_OP_ATOMIC_NOTIFY:
            if (in->has_src_path && emit_diags)
                check_require_live(fn, env, &in->src_path, in->line, diags);
            break;

        case MIR_OP_TASK_SCOPE_BEGIN:
        case MIR_OP_CANCEL_CHECK:
        case MIR_OP_CHAN_RECV:
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_TASK_SCOPE_JOIN:
            if (in->has_src_path && emit_diags)
                check_require_live_col(fn, env, &in->src_path, in->line, in->col, diags);
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_REQUEST_CANCEL:
            if (in->has_src_path && emit_diags)
                check_require_live_col(fn, env, &in->src_path, in->line, in->col, diags);
            break;

        case MIR_OP_FREEZE:
            if (in->has_src_path) {
                if (emit_diags) check_require_live_col(fn, env, &in->src_path, in->line, in->col, diags);
                if (!path_type_is_copy(m, fn, &in->src_path))
                    mark_moved_at(arena, env, &in->src_path, in->line, in->col);
            }
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;

        case MIR_OP_TASK_SPAWN:
            for (uint32_t i = 0; i < in->arg_count; ++i) {
                const MirCallArg *ai = &in->args[i];
                if (ai->mode != MIR_MODE_OUT && emit_diags)
                    check_require_live_col(fn, env, &ai->path, in->line, in->col, diags);
                if (ai->mode == MIR_MODE_TAKE && !path_type_is_copy(m, fn, &ai->path))
                    mark_moved_at(arena, env, &ai->path, in->line, in->col);
                else if (ai->mode == MIR_MODE_OUT)
                    mark_live(env, &ai->path);
            }
            break;

        case MIR_OP_END_LOAN:
        case MIR_OP_END_SCOPE:
        case MIR_OP_GHOST:
        case MIR_OP_ASSERT:
        case MIR_OP_LINEARIZE:
            break;

        case MIR_OP_SIMD_SPLAT:
        case MIR_OP_SIMD_IOTA:
        case MIR_OP_SIMD_LOAD:
        case MIR_OP_SIMD_MASKED_LOAD:
        case MIR_OP_SIMD_STORE:
        case MIR_OP_SIMD_MASKED_STORE:
        case MIR_OP_SIMD_BINOP:
        case MIR_OP_SIMD_CMP:
        case MIR_OP_SIMD_UNOP:
        case MIR_OP_SIMD_SELECT:
        case MIR_OP_SIMD_WIDE:
        case MIR_OP_SIMD_NARROW:
        case MIR_OP_SIMD_SHUFFLE:
        case MIR_OP_SIMD_TBL:
        case MIR_OP_SIMD_GATHER:
        case MIR_OP_SIMD_SCATTER:
        case MIR_OP_SIMD_REDUCE:
        case MIR_OP_SIMD_UNZIP:
        case MIR_OP_SIMD_TARGET_INTRIN:
            if (in->has_src_path && emit_diags)
                check_require_live_col(fn, env, &in->src_path, in->line, in->col, diags);
            if (in->has_src2_path && emit_diags)
                check_require_live_col(fn, env, &in->src2_path, in->line, in->col, diags);
            if (in->has_dst_path && emit_diags)
                check_require_live_col(fn, env, &in->dst_path, in->line, in->col, diags);
            if (in->dst_local != MIR_NO_LOCAL) {
                MirPath dst = mir_path_local(in->dst_local);
                mark_live(env, &dst);
            }
            break;
        }
    }

    if (emit_diags) {
        const MirTerm *t = &blk->term;
        if (t->kind == MIR_TERM_RET) {
            /* Definite initialization of every `out` parameter on normal returns! */
            for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                if (fn->params[pi].mode != MIR_MODE_OUT) continue;
                MirPath op = mir_path_local(fn->params[pi].local_id);
                const char *reason = NULL;
                if (!path_is_live(env, &op, env->facts, &reason)) {
                    char msg[256];
                    snprintf(msg, sizeof(msg),
                             "`out` parameter `%s` is not definitely initialized on normal return (%s)",
                             fn->params[pi].name, reason);
                    mir_diag_add(diags, MIR_ERR_OWNERSHIP, t->line, fn->name, msg,
                                 "assign to every `out` parameter before returning normally (or return an error/fault)");
                }
            }
        }
        if ((t->kind == MIR_TERM_RET || t->kind == MIR_TERM_FAULT_RET) && t->has_ret_path) {
            check_require_live(fn, env, &t->ret_path, t->line, diags);
        } else if (t->kind == MIR_TERM_COND_BR && t->cond_local < fn->local_count) {
            MirPath cp = mir_path_local(t->cond_local);
            check_require_live(fn, env, &cp, t->line, diags);
        }
    }
}

int mir_check_ownership(const MirModule *m, const MirFunc *fn, MirDiagList *diags) {
    if (!fn->block_count) return 1;
    Arena work;
    arena_init(&work, 32768);
    uint32_t before = diags ? diags->count : 0;

    uint32_t bc = fn->block_count;
    OwnEnv *in_env = arena_alloc(&work, sizeof(*in_env) * bc);
    unsigned char *reached = arena_alloc(&work, bc);
    memset(reached, 0, bc);

    /* Entry environment: non-`out` parameters start LIVE; `out` params & locals start UNINIT. */
    OwnEnv entry;
    entry.local_count = fn->local_count;
    entry.facts = NULL;
    entry.slots = arena_alloc(&work, sizeof(*entry.slots) * (fn->local_count ? fn->local_count : 1));
    memset(entry.slots, 0, sizeof(*entry.slots) * (fn->local_count ? fn->local_count : 1));
    for (uint32_t i = 0; i < fn->local_count; ++i) {
        if ((fn->locals[i].is_param && fn->locals[i].param_mode != MIR_MODE_OUT) ||
            fn->locals[i].is_global) {
            entry.slots[i].state = ST_LIVE;
        }
    }
    in_env[0] = entry;
    reached[0] = 1;

    uint32_t *queue = arena_alloc(&work, sizeof(*queue) * (bc * 8 + 16));
    uint32_t qh = 0, qt = 0;
    queue[qt++] = 0;

    /* Fixed-point propagation with a safety bound against degenerate graphs. */
    uint32_t max_steps = bc * 64 + 64;
    uint32_t steps = 0;
    while (qh != qt && steps < max_steps) {
        uint32_t bi = queue[qh++ % (bc * 8 + 16)];
        ++steps;
        OwnEnv out = env_clone(&work, &in_env[bi]);
        transfer_block(&work, m, fn, &fn->blocks[bi], &out, diags, 0);
        const MirTerm *t = &fn->blocks[bi].term;
        uint32_t succs[2];
        MirFact *edge_facts[2] = { out.facts, out.facts };
        uint32_t sc = 0;
        if (t->kind == MIR_TERM_BR && t->target < bc) {
            succs[sc++] = t->target;
        } else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < bc) {
                edge_facts[sc] = t->then_fact ? facts_append(&work, out.facts, t->then_fact) : out.facts;
                succs[sc++] = t->target;
            }
            if (t->else_target < bc) {
                edge_facts[sc] = t->else_fact ? facts_append(&work, out.facts, t->else_fact) : out.facts;
                succs[sc++] = t->else_target;
            }
        }
        for (uint32_t s = 0; s < sc; ++s) {
            uint32_t target = succs[s];
            OwnEnv edge = env_clone(&work, &out);
            edge.facts = edge_facts[s];
            if (!reached[target]) {
                in_env[target] = edge;
                reached[target] = 1;
                queue[qt++ % (bc * 8 + 16)] = target;
            } else if (env_merge(&work, &in_env[target], &edge)) {
                queue[qt++ % (bc * 8 + 16)] = target;
            }
        }
    }

    /* Final diagnostic pass on converged environments. */
    for (uint32_t bi = 0; bi < bc; ++bi) {
        if (!reached[bi]) continue;
        OwnEnv out = env_clone(&work, &in_env[bi]);
        transfer_block(&work, m, fn, &fn->blocks[bi], &out, diags, 1);
    }

    arena_free(&work);
    return (diags ? diags->count : 0) == before;
}
