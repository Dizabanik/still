#include "mir_origins_internal.h"

static int has_non_alloc_origin(const MirOriginSet *os) {
    for (uint32_t i = 0; i < os->count; ++i)
        if (!os->items[i].is_alloc_origin) return 1;
    return 0;
}

static int local_slice_constant(const MirFunc *fn, const MirBlock *block, uint32_t before,
                               const MirPath *path, int64_t *value) {
    if (path->proj_count || path->root_local >= fn->local_count || !fn->locals[path->root_local].is_temp)
        return 0;
    while (before) {
        const MirInst *inst = &block->insts[--before];
        if (inst->has_dst_path && inst->dst_path.root_local == path->root_local) return 0;
        if (inst->dst_local != path->root_local) continue;
        if (inst->op != MIR_OP_CONST_INT || inst->int_imm < 0) return 0;
        *value = inst->int_imm;
        return 1;
    }
    return 0;
}

static MirPath slice_origin_path(Arena *arena, const MirModule *m, const MirFunc *fn,
                                 const MirBlock *block, uint32_t pos) {
    const MirInst *inst = &block->insts[pos];
    MirPath path = inst->src_path;
    unsigned flags = (unsigned)inst->int_imm;
    if (flags & MIR_SLICE_CLAMP) return path;
    const MirType *base = mir_resolve_path_type(m, fn, &path);
    if (!base || (base->kind != MIR_TY_ARRAY && base->kind != MIR_TY_VIEW_SLICE && base->kind != MIR_TY_VEC))
        return path;
    int64_t lo = 0, hi = 0;
    if ((flags & MIR_SLICE_START) && !local_slice_constant(fn, block, pos, &inst->src2_path, &lo))
        return path;
    int from_end = flags & (MIR_SLICE_START_FROM_END | MIR_SLICE_END_FROM_END);
    if (from_end && (base->kind != MIR_TY_ARRAY || base->array_len > INT64_MAX)) return path;
    if (flags & MIR_SLICE_START_FROM_END) lo = (int64_t)base->array_len - lo;
    if (flags & MIR_SLICE_END) {
        if (!inst->arg_count || !local_slice_constant(fn, block, pos, &inst->args[0].path, &hi))
            return path;
        if (flags & MIR_SLICE_END_FROM_END) hi = (int64_t)base->array_len - hi;
        if ((flags & MIR_SLICE_COUNT) && __builtin_add_overflow(lo, hi, &hi)) return path;
        if ((flags & MIR_SLICE_INCLUSIVE) && __builtin_add_overflow(hi, (int64_t)1, &hi)) return path;
    } else {
        if (base->kind != MIR_TY_ARRAY || base->array_len > INT64_MAX) return path;
        hi = (int64_t)base->array_len;
    }
    return lo >= 0 && hi >= lo ? mir_path_range(arena, path, lo, hi) : path;
}

static int edit_reaches_caller_storage(const MirFunc *fn, const OrigEnv *env,
                                       uint32_t root, unsigned char *seen) {
    if (root >= fn->local_count || seen[root]) return 0;
    seen[root] = 1;
    const MirLocal *local = &fn->locals[root];
    if (local->is_global || (local->is_param && local->param_mode != MIR_MODE_TAKE)) return 1;
    const MirOriginSet *refs = &env->ref_origin[root];
    for (uint32_t i = 0; i < refs->count; ++i) {
        if (edit_reaches_caller_storage(fn, env, refs->items[i].root_local, seen)) return 1;
    }
    return 0;
}

static void check_pure_edit(Arena *arena, const MirFunc *fn, const OrigEnv *env,
                            uint32_t root, uint32_t line, MirDiagList *diags) {
    if (!fn->is_pure || fn->assurance.is_boundary) return;
    unsigned char *seen = arena_alloc(arena, fn->local_count);
    memset(seen, 0, fn->local_count);
    if (edit_reaches_caller_storage(fn, env, root, seen))
        mir_diag_add(diags, MIR_ERR_HYGIENE, line, fn->name,
                     "`pure` function may perform an externally visible write through a parameter or global", NULL);
}

static int tb_type_has_mut_view(const MirType *t, int depth) {
    if (!t || depth > 16) return 0;
    if ((t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_VIEW_SLICE || t->kind == MIR_TY_STRIDE) &&
        t->access == MIR_ORIGIN_MUT) return 1;
    if (t->kind == MIR_TY_OPTION) return tb_type_has_mut_view(t->inner, depth + 1);
    if (t->kind == MIR_TY_RESULT)
        return tb_type_has_mut_view(t->inner, depth + 1) || tb_type_has_mut_view(t->error, depth + 1);
    return 0;
}

static int tb_param_is_mut(const MirParam *p) {
    if (!p) return 0;
    if (p->mode == MIR_MODE_MUT) return 1;
    return p->type && (p->type->kind == MIR_TY_VIEW_REF || p->type->kind == MIR_TY_VIEW_SLICE ||
                       p->type->kind == MIR_TY_STRIDE) && p->type->access == MIR_ORIGIN_MUT;
}

void transfer_origin_block(Arena *arena, const MirModule *m, const MirFunc *fn,
                                  const MirBlock *blk, OrigEnv *env,
                                  const unsigned char *block_live_out, uint32_t bytes,
                                  const OrigEnv *entry_env,
                                  MirDiagList *diags, RawCapturePass *capture, int report) {
    int emit_diags = report && !capture;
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
        if (emit_diags && m->global_count)
            check_cleanup_global_loans(arena, m, fn, in, env, la, diags);
        switch (in->op) {
        case MIR_OP_NOP:
        case MIR_OP_RANGE_GUARD:
        case MIR_OP_FINISH_STRUCT:
        case MIR_OP_COUNT:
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
        case MIR_OP_SLICE_SUB:
            if (in->has_src_path && in->dst_local != MIR_NO_LOCAL) {
                MirPath origin_path = in->op == MIR_OP_SLICE_SUB
                    ? slice_origin_path(arena, m, fn, blk, ii) : in->src_path;
                MirOriginAccess acc = (in->op == MIR_OP_LOAN_MUT) ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ;
                if ((in->op == MIR_OP_SUBVIEW || in->op == MIR_OP_SLICE_SUB) && fn->locals[in->dst_local].type &&
                    fn->locals[in->dst_local].type->access == MIR_ORIGIN_MUT &&
                    fn->locals[in->dst_local].type->kind != MIR_TY_STRUCT) {
                    acc = MIR_ORIGIN_MUT;
                }
                if (emit_diags) {
                    check_not_suspended(fn, env, in->src_path.root_local, in->dst_local, in->line, in->col, diags);
                    check_lock_conflict(fn, env, la, &origin_path, acc == MIR_ORIGIN_MUT,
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
                        .path = origin_path
                    };
                    mir_origin_set_add(arena, &new_ref, self_o);
                    /* Propagate element origins from src, keeping mut link alive! */
                    mir_origin_set_union(arena, &new_elem, &env->elem_origin[in->src_path.root_local]);
                    if (in->is_scoped_suspend && in->src_path.root_local < lc) {
                        env->suspended_by[in->src_path.root_local] = in->dst_local;
                    }
                } else {
                    int slice_view = in->op == MIR_OP_SLICE_SUB && !(in->int_imm & MIR_SLICE_ELEMENT);
                    MirOriginSet carried;
                    if (slice_view) {
                        mir_origin_set_init(&carried);
                        if (in->src_path.root_local < lc)
                            mir_origin_set_union(arena, &carried, &env->ref_origin[in->src_path.root_local]);
                        mir_origin_set_union(arena, &new_elem, &env->elem_origin[in->src_path.root_local]);
                    } else {
                        collect_combined_origins(arena, env, in->src_path.root_local, &carried);
                    }
                    if (carried.count > 0) {
                        for (uint32_t k = 0; k < carried.count; ++k) {
                            MirOrigin co = carried.items[k];
                            co.access = MIR_ORIGIN_READ;
                            if (in->op == MIR_OP_SLICE_SUB && co.root_local == in->src_path.root_local &&
                                !co.path.proj_count && !co.is_alloc_origin)
                                co.path = origin_path;
                            mir_origin_set_add(arena, &new_ref, co);
                        }
                    }
                    uint32_t root = in->src_path.root_local;
                    const MirType *base = fn->locals[root].type;
                    const MirType *source = mir_resolve_path_type(m, fn, &in->src_path);
                    const MirType *dst = fn->locals[in->dst_local].type;
                    int option_payload = in->op == MIR_OP_LOAN_READ && dst && dst->kind == MIR_TY_OPTION &&
                        source && source->kind == MIR_TY_OPTION;
                    int from_mut_view = in->op == MIR_OP_SLICE_SUB && source &&
                        (source->kind == MIR_TY_VIEW_SLICE || source->kind == MIR_TY_VIEW_REF) &&
                        source->access == MIR_ORIGIN_MUT;
                    if (option_payload || from_mut_view || !carried.count || (!env->ref_origin[root].count &&
                        ((base && base->kind == MIR_TY_VEC) || (source && source->kind == MIR_TY_VEC)))) {
                        MirOrigin o = {
                            .root_local = in->src_path.root_local,
                            .access = MIR_ORIGIN_READ,
                            .path = origin_path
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

        case MIR_OP_SLICE_SPLIT:
            if (in->has_src_path && in->dst_local < lc &&
                (in->int_imm & (MIR_SLICE_TUPLE | MIR_SLICE_OPTION))) {
                uint32_t root = in->src_path.root_local;
                int optional = (in->int_imm & MIR_SLICE_OPTION) != 0;
                const MirType *dt = fn->locals[in->dst_local].type;
                const MirType *pt = optional && dt ? dt->inner : dt;
                const MirStruct *st = pt && pt->kind == MIR_TY_STRUCT ? mir_find_struct(m, pt->name) : NULL;
                MirOriginAccess access = (st && st->field_count == 2 && st->fields[0].type)
                    ? st->fields[0].type->access : MIR_ORIGIN_READ;
                if (emit_diags) {
                    check_not_suspended(fn, env, root, in->dst_local, in->line, in->col, diags);
                    check_lock_conflict(fn, env, la, &in->src_path, access == MIR_ORIGIN_MUT,
                                        in->dst_local, in->line, in->col, diags);
                }
                MirOriginSet origins;
                mir_origin_set_init(&origins);
                if (access == MIR_ORIGIN_READ) collect_combined_origins(arena, env, root, &origins);
                if (!origins.count || access == MIR_ORIGIN_MUT)
                    mir_origin_set_add(arena, &origins, (MirOrigin){
                        .root_local = root, .path = in->src_path, .access = access
                    });
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
                if (optional) {
                    env->elem_origin[in->dst_local] = origins;
                    mir_origin_set_union(arena, &env->elem_origin[in->dst_local], &env->elem_origin[root]);
                } else {
                    env->ref_origin[in->dst_local] = origins;
                    mir_origin_set_union(arena, &env->elem_origin[in->dst_local], &env->elem_origin[root]);
                }
                env->loan_line[in->dst_local] = in->line;
                env->loan_col[in->dst_local] = in->col;
                env->ended_loans[in->dst_local] = 0;
            } else if (in->has_src_path && in->has_dst_path && in->dst_local < lc && in->dst_path.root_local < lc) {
                uint32_t root = in->src_path.root_local;
                MirOriginAccess access = fn->locals[in->dst_local].type->access;
                if (emit_diags) {
                    check_not_suspended(fn, env, root, in->dst_local, in->line, in->col, diags);
                    check_lock_conflict(fn, env, la, &in->src_path, access == MIR_ORIGIN_MUT,
                                        in->dst_local, in->line, in->col, diags);
                }
                MirOriginSet origins;
                mir_origin_set_init(&origins);
                if (access == MIR_ORIGIN_READ) collect_combined_origins(arena, env, root, &origins);
                if (!origins.count || access == MIR_ORIGIN_MUT)
                    mir_origin_set_add(arena, &origins, (MirOrigin){
                        .root_local = root, .path = in->src_path, .access = access
                    });
                uint32_t results[] = {in->dst_local, in->dst_path.root_local};
                for (uint32_t i = 0; i < 2; ++i) {
                    uint32_t local = results[i];
                    env->ref_origin[local] = origins;
                    mir_origin_set_init(&env->elem_origin[local]);
                    mir_origin_set_union(arena, &env->elem_origin[local], &env->elem_origin[root]);
                    env->loan_line[local] = in->line;
                    env->loan_col[local] = in->col;
                    env->ended_loans[local] = 0;
                }
            }
            break;

        case MIR_OP_SLICE_COMPARE:
        case MIR_OP_SLICE_QUERY:
            if (emit_diags) {
                check_lock_conflict(fn, env, la, &in->src_path, 0, MIR_NO_LOCAL, in->line, in->col, diags);
                check_lock_conflict(fn, env, la, &in->src2_path, 0, MIR_NO_LOCAL, in->line, in->col, diags);
            }
            if (in->dst_local < lc) {
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
            }
            break;

        case MIR_OP_SLICE_COPY:
        case MIR_OP_SLICE_FILL:
        case MIR_OP_SLICE_SORT: {
            MirPath target = in->dst_path;
            if (in->has_dst_path) {
                OrigEnv writable = *env;
                if (in->op == MIR_OP_SLICE_COPY && in->arg_count && ii && blk->insts[ii - 1].op == MIR_OP_SLICE_SUB) {
                    target = slice_origin_path(arena, m, fn, blk, ii - 1);
                    writable.ended_loans = arena_alloc(arena, lc ? lc : 1);
                    memcpy(writable.ended_loans, env->ended_loans, lc);
                    writable.ended_loans[in->dst_path.root_local] = 1;
                    if (fn->locals[in->src_path.root_local].is_temp) {
                        /* Range assignment consumes its temporary source as part of the same copy. */
                        writable.ended_loans[in->src_path.root_local] = 1;
                    }
                }
                const MirType *src_ty = in->has_src_path ? mir_resolve_path_type(m, fn, &in->src_path) : NULL;
                int moves_src = in->op == MIR_OP_SLICE_COPY && src_ty &&
                    (src_ty->kind == MIR_TY_ARRAY || src_ty->kind == MIR_TY_VEC) &&
                    !mir_type_is_copy(m, src_ty->inner);
                if (emit_diags) {
                    check_pure_edit(arena, fn, env, target.root_local, in->line, diags);
                    check_not_suspended(fn, env, target.root_local, MIR_NO_LOCAL, in->line, in->col, diags);
                    check_lock_conflict(fn, &writable, la, &target, 1, MIR_NO_LOCAL, in->line, in->col, diags);
                    if (in->has_src_path)
                        check_lock_conflict(fn, env, la, &in->src_path, moves_src, MIR_NO_LOCAL, in->line, in->col, diags);
                }
                if (in->has_src_path && (in->op == MIR_OP_SLICE_COPY || in->op == MIR_OP_SLICE_FILL)) {
                    MirOriginSet src_os;
                    if (in->op == MIR_OP_SLICE_COPY) {
                        mir_origin_set_init(&src_os);
                        uint32_t sr = in->src_path.root_local;
                        if (sr < lc) mir_origin_set_union(arena, &src_os, &env->elem_origin[sr]);
                        if (sr < lc && fn->locals[sr].is_param && !src_os.count &&
                            src_ty && src_ty->inner && mir_type_is_view(m, src_ty->inner)) {
                            mir_origin_set_add(arena, &src_os, (MirOrigin){
                                .root_local = sr, .access = MIR_ORIGIN_READ, .path = mir_path_local(sr)
                            });
                        }
                    } else {
                        collect_combined_origins(arena, env, in->src_path.root_local, &src_os);
                    }
                    if (emit_diags) {
                        for (uint32_t k = 0; k < src_os.count; ++k) {
                            if (src_os.items[k].access == MIR_ORIGIN_MUT) {
                                mir_diag_add(diags, MIR_ERR_ORIGIN_BOUNDARY, in->line, fn->name,
                                             "range copy/fill forbids duplicating mutable borrows",
                                             "store immutable views or indices instead");
                                break;
                            }
                        }
                    }
                    if (src_os.count) propagate_elem_origin(arena, env, target.root_local, &src_os);
                }
            }
            if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
                env->ended_loans[in->dst_local] = 0;
            }
            break;
        }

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
                check_lock_conflict_ex(fn, env, la, &in->src_path,
                                       in->op != MIR_OP_COPY && in->op != MIR_OP_LOAD,
                                       in->op == MIR_OP_MOVE,
                                       in->dst_local, in->line, in->col, diags);
            }
            if (in->dst_local != MIR_NO_LOCAL) {
                int src_has_alloc = in->has_src_path && in->src_path.proj_count == 0 &&
                                    type_carries_alloc_origin(m, fn->locals[in->dst_local].type) &&
                                    (origin_set_has_alloc_origin(&env->ref_origin[in->src_path.root_local]) ||
                                     origin_set_has_alloc_origin(&env->elem_origin[in->src_path.root_local]));
                if (in->has_src_path &&
                    (retains_origins(m, fn->locals[in->dst_local].type) ||
                     src_has_alloc ||
                     (capture && carries_address(m, fn->locals[in->dst_local].type) &&
                      value_path_has_origin(m, fn, &in->src_path)) ||
                     (in->src_path.proj_count == 0 &&
                      is_integer_storage(fn->locals[in->src_path.root_local].type)))) {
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
                if (in->op == MIR_OP_MOVE && in->has_src_path && in->src_path.proj_count == 0 &&
                    in->src_path.root_local < lc && in->src_path.root_local != in->dst_local) {
                    uint32_t sl = in->src_path.root_local;
                    mir_origin_set_init(&env->ref_origin[sl]);
                    mir_origin_set_init(&env->elem_origin[sl]);
                    env->ended_loans[sl] = 1;
                }
            }
            break;

        case MIR_OP_REINIT:
        case MIR_OP_STORE:
            if (in->has_dst_path && emit_diags) {
                uint32_t root = in->dst_path.root_local;
                const MirLocal *target = &fn->locals[root];
                if (in->dst_path.proj_count && !target->is_param && target->type &&
                    (target->type->kind == MIR_TY_VIEW_SLICE || target->type->kind == MIR_TY_STRIDE))
                    check_pure_edit(arena, fn, env, root, in->line, diags);
                check_not_suspended(fn, env, in->dst_path.root_local, MIR_NO_LOCAL, in->line, in->col, diags);
                check_lock_conflict_ex(fn, env, la, &in->dst_path, 1,
                                       in->op == MIR_OP_REINIT && in->dst_path.proj_count == 0,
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
                    if (capture && report && in->dst_path.proj_count &&
                        fn->locals[dl].type && fn->locals[dl].type->kind == MIR_TY_RAW_PTR) {
                        const MirOriginSet *targets = &env->ref_origin[dl];
                        int external = targets->count == 0;
                        for (uint32_t t = 0; t < targets->count; ++t) {
                            const MirLocal *target = &fn->locals[targets->items[t].root_local];
                            external |= target->is_param || target->is_global;
                        }
                        if (external) record_capture(capture, fn, in, &src_os, CAPTURE_RETAIN, "through an indirect store", diags);
                    }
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
                check_lock_conflict_ex(fn, env, la, &in->src_path, 1, 1,
                                       in->src_path.root_local, in->line, in->col, diags);
            }
            if (in->has_src_path && in->src_path.proj_count == 0) {
                mir_origin_set_init(&env->ref_origin[in->src_path.root_local]);
                mir_origin_set_init(&env->elem_origin[in->src_path.root_local]);
            }
            break;

        case MIR_OP_VEC_EDIT: {
            unsigned kind = (unsigned)in->int_imm & MIR_VEC_EDIT_KIND_MASK;
            if (in->has_dst_path) {
                uint32_t root = in->dst_path.root_local;
                const MirType *vec_ty = mir_resolve_path_type(m, fn, &in->dst_path);
                int moves_src = kind != MIR_VEC_DRAIN && vec_ty && vec_ty->inner &&
                    !mir_type_is_copy(m, vec_ty->inner);
                if (emit_diags) {
                    check_pure_edit(arena, fn, env, root, in->line, diags);
                    check_not_suspended(fn, env, root, MIR_NO_LOCAL, in->line, in->col, diags);
                    check_lock_conflict(fn, env, la, &in->dst_path, 1, MIR_NO_LOCAL, in->line, in->col, diags);
                }
                if (in->has_src_path) {
                    MirOriginSet source, elem_os;
                    collect_combined_origins(arena, env, in->src_path.root_local, &source);
                    if (kind == MIR_VEC_INSERT) {
                        elem_os = source;
                    } else {
                        mir_origin_set_init(&elem_os);
                        uint32_t sr = in->src_path.root_local;
                        const MirType *st = mir_resolve_path_type(m, fn, &in->src_path);
                        if (sr < lc) mir_origin_set_union(arena, &elem_os, &env->elem_origin[sr]);
                        if (sr < lc && fn->locals[sr].is_param && !elem_os.count &&
                            st && st->inner && mir_type_is_view(m, st->inner)) {
                            mir_origin_set_add(arena, &elem_os, (MirOrigin){
                                .root_local = sr, .access = MIR_ORIGIN_READ, .path = mir_path_local(sr)
                            });
                        }
                    }
                    if (emit_diags) {
                        check_not_suspended(fn, env, in->src_path.root_local, MIR_NO_LOCAL, in->line, in->col, diags);
                        check_lock_conflict(fn, env, la, &in->src_path, moves_src, MIR_NO_LOCAL, in->line, in->col, diags);
                        int aliases = paths_syntactically_overlap(&in->dst_path, &in->src_path);
                        for (uint32_t j = 0; j < source.count; ++j) {
                            aliases |= paths_syntactically_overlap(&in->dst_path, &source.items[j].path);
                            for (uint32_t rk = 0; rk < env->ref_origin[root].count; ++rk)
                                aliases |= paths_syntactically_overlap(&source.items[j].path,
                                                                       &env->ref_origin[root].items[rk].path);
                        }
                        if (aliases)
                            mir_diag_add(diags, MIR_ERR_ORIGIN_LOCK, in->line, fn->name,
                                         "vec edit source borrows from its destination", NULL);
                        for (uint32_t k = 0; k < elem_os.count; ++k) {
                            if (elem_os.items[k].access == MIR_ORIGIN_MUT) {
                                mir_diag_add(diags, MIR_ERR_ORIGIN_BOUNDARY, in->line, fn->name,
                                             "vec edit forbids storing mutable borrows; `view` collections are strictly read-only",
                                             "store immutable views or indices instead");
                                break;
                            }
                        }
                    }
                    if (elem_os.count) propagate_elem_origin(arena, env, root, &elem_os);
                }
            }
            if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
                env->ended_loans[in->dst_local] = 0;
            }
            break;
        }

        case MIR_OP_VEC_PUSH:
            if (in->has_dst_path && in->has_src_path) {
                uint32_t vec_id = in->dst_path.root_local;
                MirOriginSet elem_os;
                collect_combined_origins(arena, env, in->src_path.root_local, &elem_os);
                if (emit_diags) {
                    check_not_suspended(fn, env, vec_id, MIR_NO_LOCAL, in->line, in->col, diags);
                    const MirType *element = mir_resolve_path_type(m, fn, &in->src_path);
                    check_not_suspended(fn, env, in->src_path.root_local, MIR_NO_LOCAL, in->line, in->col, diags);
                    check_lock_conflict(fn, env, la, &in->src_path, !mir_type_is_copy(m, element),
                                        MIR_NO_LOCAL, in->line, in->col, diags);
                    /* Read-only view law: forbid pushing `mut` borrows into Vec! */
                    for (uint32_t k = 0; k < elem_os.count; ++k) {
                        uint32_t sl = (in->src_path.root_local < lc && env->loan_line[in->src_path.root_local])
                                          ? env->loan_line[in->src_path.root_local] : 0;
                        uint32_t sc = (in->src_path.root_local < lc && env->loan_col[in->src_path.root_local])
                                          ? env->loan_col[in->src_path.root_local] : 1;
                        if (elem_os.items[k].access == MIR_ORIGIN_MUT) {
                            mir_diag_add_span(diags, MIR_ERR_ORIGIN_BOUNDARY, in->line, in->col, sl, sc,
                                              "mutable borrow created here", fn->name,
                                              "vec<mut Elem> is forbidden; `view` collections are strictly read-only",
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

        case MIR_OP_VEC_RESERVE:
            if (in->has_dst_path && emit_diags) {
                uint32_t root = in->dst_path.root_local;
                check_not_suspended(fn, env, root, MIR_NO_LOCAL, in->line, in->col, diags);
                check_lock_conflict(fn, env, la, &in->dst_path, 1, root, in->line, in->col, diags);
            }
            if (in->dst_local != MIR_NO_LOCAL) {
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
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
            if (in->op == MIR_OP_GLOBAL_STORE && in->has_dst_path && emit_diags)
                check_lock_conflict(fn, env, la, &in->dst_path, 1, MIR_NO_LOCAL, in->line, in->col, diags);
            if (capture && capture->summary && report && in->has_src_path) {
                MirOriginSet src;
                collect_combined_origins(arena, env, in->src_path.root_local, &src);
                record_capture(capture, fn, in, &src, CAPTURE_RETAIN, NULL, diags);
            }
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
                                          "cannot send non-thread-safe type (contains shared<T>, view, or raw pointer) across OS threads",
                                          "use atomic_shared<T>, unique struct, or owned POD values for cross-thread sends");
                    }
                }
            }
            break;

        case MIR_OP_BOX_LAMBDA_NEW:
            if (in->dst_local != MIR_NO_LOCAL) {
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
                env->ended_loans[in->dst_local] = 0;
                if (in->has_src_path && in->int_imm > 0) {
                    MirOriginSet origins;
                    collect_value_origins(arena, m, fn, env, &in->src_path, &origins);
                    mir_origin_set_union(arena, &env->ref_origin[in->dst_local], &origins);
                    env->loan_line[in->dst_local] = in->line;
                    env->loan_col[in->dst_local] = in->col;
                }
            }
            break;

        case MIR_OP_CALL:
        case MIR_OP_CALL_INDIRECT:
        case MIR_OP_BOX_LAMBDA_CALL: {
            const MirFunc *callee = (in->op == MIR_OP_CALL) ? mir_find_func(m, in->callee_name) : NULL;
            const RawCapture *effect = capture ? find_capture(capture, callee) : NULL;
            if (copies_raw_memory(callee))
                transfer_raw_copy(arena, env, fn, in, capture, capture && report, diags);
            if (capture && report) {
                for (uint32_t a = 0; effect && a < in->arg_count && a < callee->param_count; ++a) {
                    unsigned char flags = effect->captures[a];
                    if (!(flags & (CAPTURE_RETAIN | CAPTURE_UNKNOWN))) continue;
                    MirOriginSet origins;
                    collect_value_origins(arena, m, fn, env, &in->args[a].path, &origins);
                    char reason[192];
                    snprintf(reason, sizeof(reason), "through call to `%s`", callee->name);
                    if (flags & CAPTURE_RETAIN)
                        record_capture(capture, fn, in, &origins, CAPTURE_RETAIN, reason, diags);
                    if (flags & CAPTURE_UNKNOWN)
                        record_capture(capture, fn, in, &origins, CAPTURE_UNKNOWN, reason, diags);
                }
                if (capture->summary && (!callee || (callee->is_extern && !copies_raw_memory(callee) &&
                    !(callee->is_stdc_builtin && !strcmp(callee->name, "strlen"))))) {
                    for (uint32_t a = 0; a < in->arg_count; ++a) {
                        MirOriginSet origins;
                        collect_value_origins(arena, m, fn, env, &in->args[a].path, &origins);
                        record_capture(capture, fn, in, &origins, CAPTURE_UNKNOWN, NULL, diags);
                    }
                }
            }
            if (emit_diags) {
                check_call_global_loans(arena, m, fn, in, callee, env, la, diags);
                for (uint32_t i = 0; i < in->arg_count; ++i) {
                    const MirCallArg *ai = &in->args[i];
                    check_not_suspended(fn, env, ai->path.root_local, MIR_NO_LOCAL, in->line, in->col, diags);
                    if (ai->mode == MIR_MODE_MUT || ai->mode == MIR_MODE_TAKE || ai->mode == MIR_MODE_OUT) {
                        int is_res = (ai->mode == MIR_MODE_TAKE) ||
                                     (callee && is_arena_invalidate_fn(m, callee));
                        check_lock_conflict_ex(fn, env, la, &ai->path, 1, is_res,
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
            if (callee) {
                /* Apply callee `holds(dst <- src)` with TWO-SLOT BACK-PROPAGATION! */
                for (uint32_t hi = 0; hi < callee->holds_dep_count; ++hi) {
                    const MirHoldsDep *hd = &callee->holds_deps[hi];
                    if (hd->dst_param >= in->arg_count || hd->src_param >= in->arg_count) continue;
                    const MirCallArg *dst_arg = &in->args[hd->dst_param];
                    const MirCallArg *src_arg = &in->args[hd->src_param];
                    MirOriginSet src_os;
                    collect_combined_origins(arena, env, src_arg->path.root_local, &src_os);
                    const MirType *storage = mir_resolve_path_type(m, fn, &src_arg->path);
                    // A consumed argument can carry borrows, but its caller-side
                    // storage is not borrowed by the value moved into the callee.
                    if (callee->params[hd->src_param].mode != MIR_MODE_TAKE &&
                        (src_os.count == 0 || (storage && storage->kind == MIR_TY_VEC &&
                                               !env->ref_origin[src_arg->path.root_local].count))) {
                        MirOrigin o = {
                            .root_local = src_arg->path.root_local,
                            .access = MIR_ORIGIN_READ,
                            .path = mir_path_clone(arena, &src_arg->path)
                        };
                        mir_origin_set_add(arena, &src_os, o);
                    }
                    propagate_elem_origin(arena, env, dst_arg->path.root_local, &src_os);
                }
                /* Apply callee `from(...)` return origin propagation (views and allocator origins)! */
                if (in->dst_local != MIR_NO_LOCAL &&
                    (callee->has_explicit_from || mir_type_is_view(m, callee->ret_type))) {
                    MirOriginSet ret_os;
                    mir_origin_set_init(&ret_os);
                    int ret_is_alloc = !mir_type_is_view(m, callee->ret_type);
                    int ret_is_mut = tb_type_has_mut_view(callee->ret_type, 0);
                    if (callee->has_explicit_from) {
                        for (uint32_t fi = 0; fi < callee->from_dep_count; ++fi) {
                            uint32_t pi = callee->from_deps[fi].param_index;
                            if (pi >= in->arg_count) continue;
                            const MirCallArg *pa = &in->args[pi];
                            MirOriginSet arg_os;
                            collect_combined_origins(arena, env, pa->path.root_local, &arg_os);
                            for (uint32_t oi = 0; oi < arg_os.count; ++oi) {
                                MirOrigin ao = arg_os.items[oi];
                                if (ret_is_mut) ao.access = MIR_ORIGIN_MUT;
                                mir_origin_set_add(arena, &ret_os, ao);
                            }
                            const MirType *storage = mir_resolve_path_type(m, fn, &pa->path);
                            // An owner can contain borrowed elements and also be
                            // the backing allocation for the returned view.
                            if (ret_is_alloc || !arg_os.count ||
                                (mir_type_contains_owner(m, storage) &&
                                 !has_non_alloc_origin(&env->ref_origin[pa->path.root_local]))) {
                                MirOrigin o = {
                                    .root_local = pa->path.root_local,
                                    .access = ret_is_mut ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                                    .is_alloc_origin = ret_is_alloc,
                                    .path = mir_path_clone(arena, &pa->path)
                                };
                                mir_origin_set_add(arena, &ret_os, o);
                            }
                        }
                    } else {
                        uint32_t single = 0;
                        uint32_t eligible = count_eligible_from_params(m, callee, &single);
                        if (eligible == 1 && single < in->arg_count) {
                            const MirCallArg *pa = &in->args[single];
                            MirOriginSet arg_os;
                            collect_combined_origins(arena, env, pa->path.root_local, &arg_os);
                            for (uint32_t oi = 0; oi < arg_os.count; ++oi) {
                                MirOrigin ao = arg_os.items[oi];
                                if (ret_is_mut) ao.access = MIR_ORIGIN_MUT;
                                mir_origin_set_add(arena, &ret_os, ao);
                            }
                            const MirType *storage = mir_resolve_path_type(m, fn, &pa->path);
                            if (!arg_os.count || (mir_type_contains_owner(m, storage) &&
                                                  !has_non_alloc_origin(&env->ref_origin[pa->path.root_local]))) {
                                MirOrigin o = {
                                    .root_local = pa->path.root_local,
                                    .access = ret_is_mut ? MIR_ORIGIN_MUT : MIR_ORIGIN_READ,
                                    .path = mir_path_clone(arena, &pa->path)
                                };
                                mir_origin_set_add(arena, &ret_os, o);
                            }
                        } else if (emit_diags && (eligible || callee->is_extern)) {
                            mir_diag_add(diags, MIR_ERR_ORIGIN_BOUNDARY, in->line, fn->name,
                                         "callee returns a `view` with ambiguous origin dependencies",
                                         "declare `from(...)` on the callee signature");
                        }
                    }
                    env->ref_origin[in->dst_local] = ret_os;
                    mir_origin_set_init(&env->elem_origin[in->dst_local]);
                    env->loan_line[in->dst_local] = in->line;
                    env->loan_col[in->dst_local] = in->col;
                    env->ended_loans[in->dst_local] = 0;
                } else if (in->dst_local != MIR_NO_LOCAL) {
                    MirOriginSet raw_result;
                    mir_origin_set_init(&raw_result);
                    if (effect || can_contain_raw_pointer(m, callee->ret_type, 0)) {
                        for (uint32_t i = 0; i < in->arg_count; ++i) {
                            if (effect && (i >= callee->param_count || !(effect->captures[i] & CAPTURE_RETURN))) continue;
                            MirOriginSet arg_origins;
                            if (capture) collect_value_origins(arena, m, fn, env, &in->args[i].path, &arg_origins);
                            else collect_combined_origins(arena, env, in->args[i].path.root_local, &arg_origins);
                            mir_origin_set_union(arena, &raw_result, &arg_origins);
                        }
                    }
                    env->ref_origin[in->dst_local] = raw_result;
                    mir_origin_set_init(&env->elem_origin[in->dst_local]);
                    env->ended_loans[in->dst_local] = 0;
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
        case MIR_OP_UNOP:
        case MIR_OP_CAST:
            if (in->dst_local != MIR_NO_LOCAL) {
                MirOriginSet origins;
                mir_origin_set_init(&origins);
                if (in->has_src_path && in->src_path.proj_count == 0) {
                    const MirType *src = fn->locals[in->src_path.root_local].type;
                    if (is_integer_storage(src) || (in->op == MIR_OP_CAST && retains_origins(m, src)))
                        collect_combined_origins(arena, env, in->src_path.root_local, &origins);
                }
                if (in->has_src2_path && in->src2_path.proj_count == 0 &&
                    is_integer_storage(fn->locals[in->src2_path.root_local].type)) {
                    MirOriginSet rhs;
                    collect_combined_origins(arena, env, in->src2_path.root_local, &rhs);
                    mir_origin_set_union(arena, &origins, &rhs);
                }
                env->ref_origin[in->dst_local] = origins;
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
            }
            break;

        case MIR_OP_CMP:
        case MIR_OP_ENUM_TAG:
        case MIR_OP_SLICE_LEN:
        case MIR_OP_VEC_CAPACITY:
        case MIR_OP_INTRINSIC:
            if (emit_diags && in->has_src_path &&
                (in->op == MIR_OP_VEC_CAPACITY || in->op == MIR_OP_SLICE_LEN)) {
                check_not_suspended(fn, env, in->src_path.root_local, MIR_NO_LOCAL, in->line, in->col, diags);
                check_lock_conflict(fn, env, la, &in->src_path, 0, MIR_NO_LOCAL, in->line, in->col, diags);
            }
            if (in->dst_local != MIR_NO_LOCAL) {
                MirOriginSet result;
                mir_origin_set_init(&result);
                if (in->op == MIR_OP_INTRINSIC && in->arg_count > 0 &&
                    retains_origins(m, fn->locals[in->dst_local].type))
                    collect_combined_origins(arena, env, in->args[0].path.root_local, &result);
                env->ref_origin[in->dst_local] = result;
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
            }
            break;

        case MIR_OP_ENUM_CONSTRUCT:
            if (in->dst_local != MIR_NO_LOCAL) {
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    MirOriginSet aos;
                    collect_combined_origins(arena, env, in->args[ai].path.root_local, &aos);
                    mir_origin_set_union(arena, &env->elem_origin[in->dst_local], &aos);
                }
                env->ended_loans[in->dst_local] = 0;
            }
            break;

        case MIR_OP_ENUM_PAYLOAD:
            if (in->dst_local != MIR_NO_LOCAL) {
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
                if (in->has_src_path &&
                    (retains_origins(m, fn->locals[in->dst_local].type) ||
                     (type_carries_alloc_origin(m, fn->locals[in->dst_local].type) &&
                      (origin_set_has_alloc_origin(&env->ref_origin[in->src_path.root_local]) ||
                       origin_set_has_alloc_origin(&env->elem_origin[in->src_path.root_local]))))) {
                    mir_origin_set_union(arena, &env->ref_origin[in->dst_local],
                                         &env->ref_origin[in->src_path.root_local]);
                    mir_origin_set_union(arena, &env->elem_origin[in->dst_local],
                                         &env->elem_origin[in->src_path.root_local]);
                    env->loan_line[in->dst_local] = env->loan_line[in->src_path.root_local] ? env->loan_line[in->src_path.root_local] : in->line;
                    env->loan_col[in->dst_local] = env->loan_col[in->src_path.root_local] ? env->loan_col[in->src_path.root_local] : in->col;
                }
                env->ended_loans[in->dst_local] = 0;
            }
            break;

        case MIR_OP_LOCK_ACQUIRE:
        case MIR_OP_LOCK_RELEASE:
        case MIR_OP_ATOMIC_STORE:
        case MIR_OP_ATOMIC_FENCE:
        case MIR_OP_ATOMIC_WAIT:
        case MIR_OP_ATOMIC_NOTIFY:
            break;

        case MIR_OP_ATOMIC_LOAD:
        case MIR_OP_ATOMIC_CAS:
        case MIR_OP_ATOMIC_RMW:
        case MIR_OP_TASK_SCOPE_BEGIN:
        case MIR_OP_TASK_SCOPE_JOIN:
        case MIR_OP_CANCEL_CHECK:
        case MIR_OP_CHAN_RECV:
            if (in->dst_local != MIR_NO_LOCAL) {
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
            }
            break;

        case MIR_OP_REQUEST_CANCEL:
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
            if (emit_diags && in->has_dst_path &&
                (in->op == MIR_OP_SIMD_STORE || in->op == MIR_OP_SIMD_MASKED_STORE || in->op == MIR_OP_SIMD_SCATTER))
                check_lock_conflict(fn, env, la, &in->dst_path, 1, MIR_NO_LOCAL, in->line, in->col, diags);
            if (emit_diags && in->has_src_path &&
                (in->op == MIR_OP_SIMD_LOAD || in->op == MIR_OP_SIMD_MASKED_LOAD ||
                 in->op == MIR_OP_SIMD_GATHER || in->op == MIR_OP_SIMD_UNZIP))
                check_lock_conflict(fn, env, la, &in->src_path, 0, MIR_NO_LOCAL, in->line, in->col, diags);
            if (in->dst_local != MIR_NO_LOCAL) {
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
            }
            break;

        case MIR_OP_FREEZE:
            if (in->has_src_path && emit_diags) {
                MirOriginSet src_os;
                collect_combined_origins(arena, env, in->src_path.root_local, &src_os);
                if (src_os.count > 0) {
                    mir_diag_add(diags, MIR_ERR_SEND_ORIGIN, in->line, fn->name,
                                 "cannot freeze a value carrying borrowed view origins",
                                 "freeze only deeply owned or POD values (origin == empty)");
                }
                if (in->src_path.root_local < fn->local_count) {
                    const MirType *st = fn->locals[in->src_path.root_local].type;
                    if (st && !mir_type_is_send(m, st)) {
                        mir_diag_add(diags, MIR_ERR_SEND_ORIGIN, in->line, fn->name,
                                     "cannot freeze non-thread-safe type (contains shared<T>, view, or raw pointer)",
                                     "freeze only deeply immutable Send values");
                    }
                }
            }
            if (in->dst_local != MIR_NO_LOCAL) {
                mir_origin_set_init(&env->ref_origin[in->dst_local]);
                mir_origin_set_init(&env->elem_origin[in->dst_local]);
            }
            break;

        case MIR_OP_TASK_SPAWN:
            if (emit_diags) {
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    uint32_t rl = in->args[ai].path.root_local;
                    if (rl >= fn->local_count) continue;
                    const MirType *at = fn->locals[rl].type;
                    if (in->args[ai].mode != MIR_MODE_MUT && in->args[ai].mode != MIR_MODE_OUT) {
                        MirOriginSet arg_os;
                        collect_combined_origins(arena, env, rl, &arg_os);
                        if (arg_os.count > 0) {
                            mir_diag_add(diags, MIR_ERR_SEND_ORIGIN, in->line, fn->name,
                                         "cannot capture borrowed view with non-empty origins in spawned task",
                                         "transfer owned/frozen values or pass disjoint `mut` roots joined by tasks/parallel scope");
                        }
                        if (at && !mir_type_is_send(m, at)) {
                            mir_diag_add(diags, MIR_ERR_SEND_ORIGIN, in->line, fn->name,
                                         "cannot capture non-Send type (shared<T>, view, or raw pointer) in spawned task",
                                         "use atomic_shared<T> (via freeze()), unique struct, or POD values");
                        }
                    } else if (at && mir_type_is_shared(m, at)) {
                        mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                                     "cannot pass shared<T>/atomic_shared<T> as `mut` to spawned task",
                                     "pass immutable atomic_shared<T> by value or take");
                    }
                }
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
    if (capture && report && (blk->term.kind == MIR_TERM_RET || blk->term.kind == MIR_TERM_FAULT_RET) &&
        blk->term.has_ret_path && value_path_has_origin(m, fn, &blk->term.ret_path)) {
        MirOriginSet origins;
        collect_combined_origins(arena, env, blk->term.ret_path.root_local, &origins);
        MirInst ret = { .line = blk->term.line, .col = blk->term.col };
        record_capture(capture, fn, &ret, &origins, CAPTURE_RETURN, "through a return value", diags);
    }
    if (emit_diags && (blk->term.kind == MIR_TERM_RET || blk->term.kind == MIR_TERM_FAULT_RET)) {
        if (blk->term.has_ret_path) {
            check_not_suspended(fn, env, blk->term.ret_path.root_local,
                                MIR_NO_LOCAL, blk->term.line, blk->term.col, diags);
            MirOriginSet ret_os;
            collect_combined_origins(arena, env, blk->term.ret_path.root_local, &ret_os);
            for (uint32_t k = 0; k < ret_os.count; ++k) {
                const MirOrigin *o = &ret_os.items[k];
                /* Returning the address of a global slot from an unsafe
                 * function does not borrow from the function's stack. */
                if (o->root_local < lc && fn->locals[o->root_local].is_global &&
                    o->path.proj_count == 0 && fn->is_unsafe &&
                    fn->ret_type && fn->ret_type->kind == MIR_TY_RAW_PTR)
                    continue;
                if (o->root_local < lc && fn->locals[o->root_local].is_local_stack_only) {
                    mir_diag_add(diags, MIR_ERR_ORIGIN_ESCAPE, blk->term.line, fn->name,
                                 "cannot escape stack-only `local` binding from its declaring function",
                                 "copy the needed value out instead of returning a view/pointer to a `local` buffer");
                    continue;
                }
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
                } else if (tb_type_has_mut_view(fn->ret_type, 0) &&
                           !tb_param_is_mut(&fn->params[pi])) {
                    char msg[256];
                    snprintf(msg, sizeof(msg),
                             "cannot return mutable view derived from non-`mut` parameter `%s`",
                             fn->params[pi].name);
                    mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, blk->term.line, fn->name, msg,
                                 "declare the source parameter `mut`");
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

