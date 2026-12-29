#include "still/mir.h"
#include <string.h>

/* Post-verification drop elaboration: replaces MIR_OP_END_SCOPE markers and
 * function exits (RET / FAULT_RET) with explicit deterministic MIR_OP_DROP
 * instructions for every unmoved owning local (and borrowed-only locals are
 * never dropped).
 *
 * Because mir_to_llvm zero-initializes owning slots and clears source slots
 * on every move/take/drop, emitting MIR_OP_DROP for MAYBE_MOVED or PARTIAL
 * owners is leak-free and double-free-free (`free(NULL)` is a safe no-op,
 * and moved struct fields are already zeroed). */
typedef enum {
    DS_UNINIT = 0,
    DS_LIVE = 1,
    DS_MOVED = 2,
    DS_PARTIAL = 3,
    DS_MAYBE = 4
} DropState;

static int needs_drop(const MirModule *m, const MirFunc *fn, uint32_t id) {
    if (id >= fn->local_count) return 0;
    const MirLocal *l = &fn->locals[id];
    if (l->is_ghost || l->is_global || l->is_ref_slot) return 0;
    if (l->is_param && l->param_mode != MIR_MODE_TAKE) {
        if (l->param_mode != MIR_MODE_MUT && mir_type_is_torch_handle(l->type))
            return 1;
        return 0;
    }
    return mir_type_has_heap_drop(m, l->type);
}

static DropState join_state(DropState a, DropState b) {
    if (a == b) return a;
    if (a == DS_UNINIT) return b == DS_LIVE ? DS_MAYBE : (b == DS_MOVED ? DS_UNINIT : DS_MAYBE);
    if (b == DS_UNINIT) return a == DS_LIVE ? DS_MAYBE : (a == DS_MOVED ? DS_UNINIT : DS_MAYBE);
    if (a == DS_MAYBE || b == DS_MAYBE) return DS_MAYBE;
    if (a == DS_PARTIAL || b == DS_PARTIAL) return DS_PARTIAL;
    return DS_MAYBE; /* LIVE vs MOVED */
}

static void step_inst(const MirModule *m, const MirFunc *fn, const MirInst *in, DropState *st) {
    switch (in->op) {
    case MIR_OP_ALLOC:
    case MIR_OP_VEC_NEW:
    case MIR_OP_FAULT_CREATE:
        if (in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count)
            st[in->dst_local] = DS_LIVE;
        break;
    case MIR_OP_FINISH_STRUCT:
        if (in->has_src_path && in->src_path.root_local < fn->local_count)
            st[in->src_path.root_local] = DS_LIVE;
        break;
    case MIR_OP_MOVE:
    case MIR_OP_FIELD_MOVE:
        if (in->has_src_path && needs_drop(m, fn, in->src_path.root_local)) {
            if (in->src_path.proj_count == 0) st[in->src_path.root_local] = DS_MOVED;
            else if (st[in->src_path.root_local] == DS_LIVE) st[in->src_path.root_local] = DS_PARTIAL;
        }
        if (in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count &&
            needs_drop(m, fn, in->dst_local))
            st[in->dst_local] = DS_LIVE;
        break;
    case MIR_OP_COPY:
    case MIR_OP_LOAD:
    case MIR_OP_VEC_POP:
        if (in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count &&
            needs_drop(m, fn, in->dst_local))
            st[in->dst_local] = DS_LIVE;
        break;
    case MIR_OP_REINIT:
    case MIR_OP_STORE:
        if (in->has_src_path && needs_drop(m, fn, in->src_path.root_local) &&
            !mir_type_is_torch_handle(fn->locals[in->src_path.root_local].type) &&
            !(in->has_dst_path && mir_path_equal(&in->src_path, &in->dst_path))) {
            if (in->src_path.proj_count == 0) st[in->src_path.root_local] = DS_MOVED;
            else if (st[in->src_path.root_local] == DS_LIVE) st[in->src_path.root_local] = DS_PARTIAL;
        }
        if (in->has_dst_path && needs_drop(m, fn, in->dst_path.root_local)) {
            if (in->dst_path.proj_count == 0) st[in->dst_path.root_local] = DS_LIVE;
            else if (st[in->dst_path.root_local] == DS_UNINIT) st[in->dst_path.root_local] = DS_PARTIAL;
        }
        break;
    case MIR_OP_FREE:
    case MIR_OP_DROP:
        if (in->has_src_path && in->src_path.proj_count == 0 && in->src_path.root_local < fn->local_count)
            st[in->src_path.root_local] = DS_MOVED;
        break;
    case MIR_OP_INTRINSIC:
        if (in->callee_name && !strcmp(in->callee_name, "__wky_forget") &&
            in->has_src_path && in->src_path.proj_count == 0 &&
            in->src_path.root_local < fn->local_count)
            st[in->src_path.root_local] = DS_MOVED;
        else if (in->dst_local != MIR_NO_LOCAL && needs_drop(m, fn, in->dst_local))
            st[in->dst_local] = DS_LIVE;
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
        break;
    case MIR_OP_VEC_PUSH:
        if (in->has_src_path && needs_drop(m, fn, in->src_path.root_local) &&
            in->src_path.proj_count == 0)
            st[in->src_path.root_local] = DS_MOVED;
        break;
    case MIR_OP_SEND:
    case MIR_OP_FREEZE:
    case MIR_OP_GLOBAL_STORE:
        if (in->has_src_path && needs_drop(m, fn, in->src_path.root_local) &&
            in->src_path.proj_count == 0)
            st[in->src_path.root_local] = DS_MOVED;
        if (in->op == MIR_OP_FREEZE && in->dst_local != MIR_NO_LOCAL &&
            in->dst_local < fn->local_count && needs_drop(m, fn, in->dst_local))
            st[in->dst_local] = DS_LIVE;
        break;
    case MIR_OP_TASK_SPAWN:
        for (uint32_t i = 0; i < in->arg_count; ++i) {
            if (in->args[i].mode == MIR_MODE_TAKE &&
                in->args[i].path.proj_count == 0 &&
                needs_drop(m, fn, in->args[i].path.root_local) &&
                !mir_type_is_torch_handle(fn->locals[in->args[i].path.root_local].type)) {
                st[in->args[i].path.root_local] = DS_MOVED;
            }
        }
        break;
    case MIR_OP_BOX_LAMBDA_NEW:
        if (in->has_src_path && in->src_path.proj_count == 0 &&
            needs_drop(m, fn, in->src_path.root_local))
            st[in->src_path.root_local] = DS_MOVED;
        if (in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count &&
            needs_drop(m, fn, in->dst_local))
            st[in->dst_local] = DS_LIVE;
        break;
    case MIR_OP_CALL:
    case MIR_OP_CALL_INDIRECT:
    case MIR_OP_BOX_LAMBDA_CALL:
        if (in->op == MIR_OP_BOX_LAMBDA_CALL && in->int_imm == 2 &&
            in->has_src_path && in->src_path.proj_count == 0 &&
            in->src_path.root_local < fn->local_count)
            st[in->src_path.root_local] = DS_MOVED;
        for (uint32_t i = 0; i < in->arg_count; ++i) {
            if (in->args[i].mode == MIR_MODE_TAKE &&
                in->args[i].path.proj_count == 0 &&
                needs_drop(m, fn, in->args[i].path.root_local) &&
                !mir_type_is_torch_handle(fn->locals[in->args[i].path.root_local].type)) {
                st[in->args[i].path.root_local] = DS_MOVED;
            }
        }
        if (in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count &&
            needs_drop(m, fn, in->dst_local))
            st[in->dst_local] = DS_LIVE;
        break;
    case MIR_OP_ENUM_CONSTRUCT:
        for (uint32_t i = 0; i < in->arg_count; ++i) {
            if (in->args[i].path.proj_count == 0 &&
                needs_drop(m, fn, in->args[i].path.root_local)) {
                st[in->args[i].path.root_local] = DS_MOVED;
            }
        }
        if (in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count &&
            needs_drop(m, fn, in->dst_local))
            st[in->dst_local] = DS_LIVE;
        break;
    case MIR_OP_ENUM_PAYLOAD:
        if (in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count &&
            needs_drop(m, fn, in->dst_local))
            st[in->dst_local] = DS_LIVE;
        break;
    case MIR_OP_END_SCOPE:
        if (in->dst_local < fn->local_count && st[in->dst_local] != DS_UNINIT)
            st[in->dst_local] = DS_MOVED;
        break;
    default:
        break;
    }
}

static void elaborate_func(MirModule *m, MirFunc *fn) {
    if (fn->is_extern || !fn->block_count || !fn->local_count) return;
    Arena work;
    arena_init(&work, 16384);
    uint32_t bc = fn->block_count, lc = fn->local_count;
    DropState **in_st = arena_alloc(&work, sizeof(*in_st) * bc);
    unsigned char *reached = arena_alloc(&work, bc);
    memset(reached, 0, bc);
    for (uint32_t bi = 0; bi < bc; ++bi) {
        in_st[bi] = arena_alloc(&work, sizeof(DropState) * lc);
        memset(in_st[bi], 0, sizeof(DropState) * lc);
    }
    for (uint32_t i = 0; i < lc; ++i) {
        if (fn->locals[i].is_param && needs_drop(m, fn, i))
            in_st[0][i] = DS_LIVE;
    }
    reached[0] = 1;

    uint32_t qcap = bc + 1;
    uint32_t *queue = arena_alloc(&work, sizeof(*queue) * qcap);
    unsigned char *queued = arena_alloc(&work, bc);
    memset(queued, 0, bc);
    uint32_t qh = 0, qt = 0;
    queue[qt++] = 0;
    queued[0] = 1;
    DropState *cur = arena_alloc(&work, sizeof(DropState) * lc);
    while (qh != qt) {
        uint32_t bi = queue[qh];
        qh = (qh + 1) % qcap;
        queued[bi] = 0;
        memcpy(cur, in_st[bi], sizeof(DropState) * lc);
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii)
            step_inst(m, fn, &fn->blocks[bi].insts[ii], cur);
        const MirTerm *t = &fn->blocks[bi].term;
        uint32_t succs[2], sc = 0;
        if (t->kind == MIR_TERM_BR && t->target < bc) succs[sc++] = t->target;
        else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < bc) succs[sc++] = t->target;
            if (t->else_target < bc) succs[sc++] = t->else_target;
        }
        for (uint32_t s = 0; s < sc; ++s) {
            uint32_t tg = succs[s];
            int changed = !reached[tg];
            if (!reached[tg]) {
                memcpy(in_st[tg], cur, sizeof(DropState) * lc);
                reached[tg] = 1;
            } else {
                for (uint32_t i = 0; i < lc; ++i) {
                    DropState j = join_state(in_st[tg][i], cur[i]);
                    if (j != in_st[tg][i]) { in_st[tg][i] = j; changed = 1; }
                }
            }
            if (changed && !queued[tg]) {
                queue[qt] = tg;
                qt = (qt + 1) % qcap;
                queued[tg] = 1;
            }
        }
    }

    /* Rewrite each reachable block with explicit MIR_OP_DROP instructions. */
    for (uint32_t bi = 0; bi < bc; ++bi) {
        if (!reached[bi]) continue;
        MirBlock *blk = &fn->blocks[bi];
        memcpy(cur, in_st[bi], sizeof(DropState) * lc);

        /* Each input instruction can emit a drop plus the original. */
        uint32_t new_cap = 2 * blk->inst_count + lc + 1;
        MirInst *rewritten = arena_alloc(m->arena, sizeof(*rewritten) * new_cap);
        uint32_t rc = 0;

        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            MirInst in = blk->insts[ii];
            if (in.op == MIR_OP_END_SCOPE) {
                uint32_t id = in.dst_local;
                if (id < lc && needs_drop(m, fn, id) &&
                    cur[id] != DS_UNINIT && cur[id] != DS_MOVED) {
                    rewritten[rc++] = (MirInst){
                        .op = MIR_OP_DROP, .line = in.line,
                        .dst_local = MIR_NO_LOCAL,
                        .has_src_path = 1, .src_path = mir_path_local(id)
                    };
                    cur[id] = DS_MOVED;
                }
                continue;
            }
            /* Overwriting a live owner/Vec local frees its old payload first. */
            if (in.op == MIR_OP_STORE && in.has_dst_path && in.dst_path.proj_count == 0 &&
                needs_drop(m, fn, in.dst_path.root_local) &&
                !mir_type_is_torch_handle(fn->locals[in.dst_path.root_local].type) &&
                cur[in.dst_path.root_local] != DS_UNINIT &&
                cur[in.dst_path.root_local] != DS_MOVED &&
                !(in.has_src_path && in.src_path.root_local == in.dst_path.root_local)) {
                rewritten[rc++] = (MirInst){
                    .op = MIR_OP_DROP, .line = in.line,
                    .dst_local = MIR_NO_LOCAL,
                    .has_src_path = 1, .src_path = mir_path_local(in.dst_path.root_local)
                };
            }
            step_inst(m, fn, &in, cur);
            rewritten[rc++] = in;
        }

        if (blk->term.kind == MIR_TERM_RET || blk->term.kind == MIR_TERM_FAULT_RET) {
            uint32_t skip = MIR_NO_LOCAL;
            if (blk->term.has_ret_path) {
                if (blk->term.ret_path.proj_count == 0) {
                    skip = blk->term.ret_path.root_local;
                } else {
                    /* Returning a sub-field out of a local owning struct (e.g., `return pair.a;`):
                     * move the field into a fresh temp (zeroing the field in `pair`) so the
                     * subsequent DROP(pair) frees sibling fields (`pair.b`) without freeing
                     * the returned value or leaking siblings! */
                    uint32_t root = blk->term.ret_path.root_local;
                    if (needs_drop(m, fn, root)) {
                        const MirType *ft = fn->locals[root].type;
                        for (uint32_t pi = 0; pi < blk->term.ret_path.proj_count && ft; ++pi) {
                            const MirProj *pr = &blk->term.ret_path.projs[pi];
                            if (pr->kind == MIR_PROJ_FIELD && ft->kind == MIR_TY_STRUCT) {
                                const MirStruct *st = mir_find_struct(m, ft->name);
                                ft = (st && pr->field_index < st->field_count)
                                         ? st->fields[pr->field_index].type : NULL;
                            } else if (pr->kind == MIR_PROJ_INDEX || pr->kind == MIR_PROJ_DEREF) {
                                ft = ft->inner;
                            } else {
                                ft = NULL;
                            }
                        }
                        if (ft && mir_type_contains_owner(m, ft)) {
                            /* Extend locals cleanly via arena copy (preserve existing IDs). */
                            uint32_t tmp_id = fn->local_count;
                            MirLocal *grown = arena_alloc(m->arena, sizeof(*grown) * (tmp_id + 1));
                            memcpy(grown, fn->locals, sizeof(*grown) * tmp_id);
                            memset(&grown[tmp_id], 0, sizeof(*grown));
                            grown[tmp_id].id = tmp_id;
                            grown[tmp_id].name = "_ret_fld";
                            grown[tmp_id].type = (MirType *)ft;
                            grown[tmp_id].is_temp = 1;
                            grown[tmp_id].decl_line = (int)blk->term.line;
                            fn->locals = grown;
                            fn->local_count = tmp_id + 1;
                            fn->local_cap = tmp_id + 1;
                            rewritten[rc++] = (MirInst){
                                .op = MIR_OP_FIELD_MOVE, .line = blk->term.line,
                                .dst_local = tmp_id,
                                .has_src_path = 1, .src_path = blk->term.ret_path
                            };
                            blk->term.ret_path = mir_path_local(tmp_id);
                            skip = tmp_id;
                        } else {
                            skip = MIR_NO_LOCAL;
                        }
                    }
                }
            }
            /* Drop in reverse declaration order (LIFO). */
            for (int i = (int)lc - 1; i >= 0; --i) {
                uint32_t id = (uint32_t)i;
                if (id == skip) continue;
                if (!needs_drop(m, fn, id)) continue;
                if (cur[id] == DS_UNINIT || cur[id] == DS_MOVED) continue;
                rewritten[rc++] = (MirInst){
                    .op = MIR_OP_DROP, .line = blk->term.line,
                    .dst_local = MIR_NO_LOCAL,
                    .has_src_path = 1, .src_path = mir_path_local(id)
                };
                cur[id] = DS_MOVED;
            }
        }
        blk->insts = rewritten;
        blk->inst_count = rc;
        blk->inst_cap = new_cap;
    }
    arena_free(&work);
}

void mir_elaborate_drops(MirModule *m) {
    for (MirFunc *fn = m->funcs; fn; fn = fn->next) {
        elaborate_func(m, fn);
    }
}
