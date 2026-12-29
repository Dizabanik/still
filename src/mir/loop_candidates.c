#include "still/mir.h"
#include <stdio.h>
#include <string.h>

static uint32_t direct_local(int present, const MirPath *path) {
    return present && !path->proj_count ? path->root_local : MIR_NO_LOCAL;
}

static uint32_t loop_inst_destination(const MirInst *inst) {
    return inst->has_dst_path ? direct_local(1, &inst->dst_path) : inst->dst_local;
}

static const MirInst *loop_definition(const MirBlock *block, uint32_t before, uint32_t local) {
    if (local == MIR_NO_LOCAL) return NULL;
    while (before) {
        const MirInst *inst = &block->insts[--before];
        if (loop_inst_destination(inst) == local) return inst;
    }
    return NULL;
}

static const MirInst *loop_rhs(const MirBlock *block, uint32_t local) {
    const MirInst *assign = loop_definition(block, block->inst_count, local);
    if (!assign || (assign->op != MIR_OP_STORE && assign->op != MIR_OP_COPY &&
                    assign->op != MIR_OP_REINIT && assign->op != MIR_OP_LOOP_INDEX)) return NULL;
    return loop_definition(block, (uint32_t)(assign - block->insts),
                           direct_local(assign->has_src_path, &assign->src_path));
}

static int scalar_induction_kind(MirTypeKind kind) {
    return kind == MIR_TY_I8 || kind == MIR_TY_I16 || kind == MIR_TY_I32 || kind == MIR_TY_I64 ||
           kind == MIR_TY_U8 || kind == MIR_TY_U16 || kind == MIR_TY_U32 || kind == MIR_TY_U64;
}

int mir_infer_counted_loop(Arena *arena, const MirFunc *fn, uint32_t header, const unsigned char *in_loop,
                           const char **invariant, const char **decreases) {
    const MirBlock *head = &fn->blocks[header];
    if (!head->label || strcmp(head->label, "while_hdr") ||
        head->term.kind != MIR_TERM_COND_BR || head->term.target >= fn->block_count ||
        head->term.else_target >= fn->block_count || !in_loop[head->term.target] ||
        in_loop[head->term.else_target]) return 0;
    const MirInst *cmp = loop_definition(head, head->inst_count, head->term.cond_local);
    if (!cmp || cmp->op != MIR_OP_CMP || (cmp->sub_op != MIR_CMP_LT && cmp->sub_op != MIR_CMP_GT)) return 0;
    uint32_t index = direct_local(cmp->has_src_path, &cmp->src_path);
    uint32_t bound = direct_local(cmp->has_src2_path, &cmp->src2_path);
    if (index >= fn->local_count || bound >= fn->local_count || index == bound) return 0;
    const MirLocal *iv = &fn->locals[index], *end = &fn->locals[bound];
    int ascending = cmp->sub_op == MIR_CMP_LT;
    if (iv->is_temp || iv->is_param || iv->is_global || end->is_global ||
        !iv->type || !end->type || !iv->name || !scalar_induction_kind(iv->type->kind) ||
        iv->type->kind != end->type->kind) return 0;

    /* Check for a shared stride on every back edge. Entry, preservation
     * and ranking are still verifier obligations. */
    const MirInst *end_value = loop_definition(head, (uint32_t)(cmp - head->insts), bound);
    char literal[32];
    const char *limit = end->name;
    if (end_value && end_value->op == MIR_OP_CONST_INT && end_value->int_imm >= 0) {
        snprintf(literal, sizeof(literal), "%lld", (long long)end_value->int_imm);
        limit = literal;
    } else if (end->is_temp || !limit) return 0;
    int signed_index = iv->type->kind == MIR_TY_I8 || iv->type->kind == MIR_TY_I16 ||
        iv->type->kind == MIR_TY_I32 || iv->type->kind == MIR_TY_I64;
    if (signed_index && !end_value && !fn->requires_expr) return 0;
    unsigned entries = 0, backedges = 0;
    int64_t stride = 0;
    const MirInst *initial = NULL;
    for (uint32_t b = 0; b < fn->block_count; ++b) {
        const MirBlock *block = &fn->blocks[b];
        if (in_loop[b] && b != header && loop_definition(block, block->inst_count, bound)) return 0;
        const MirTerm *term = &block->term;
        int reaches = (term->kind == MIR_TERM_BR && term->target == header) ||
            (term->kind == MIR_TERM_COND_BR && (term->target == header || term->else_target == header));
        if (!reaches) continue;
        if (!in_loop[b]) {
            if (++entries != 1) return 0;
            initial = loop_rhs(block, index);
            continue;
        }
        ++backedges;
        const MirInst *step = loop_rhs(block, index);
        if (!step || step->op != MIR_OP_CHECKED_BINOP || step->sub_op != (ascending ? MIR_BIN_ADD : MIR_BIN_SUB) ||
            direct_local(step->has_src_path, &step->src_path) != index) return 0;
        const MirInst *one = loop_definition(block, (uint32_t)(step - block->insts),
                                              direct_local(step->has_src2_path, &step->src2_path));
        if (!one || one->op != MIR_OP_CONST_INT || one->int_imm < 1 ||
            (stride && stride != one->int_imm)) return 0;
        stride = one->int_imm;
    }
    if (!backedges || !initial || initial->op != MIR_OP_CONST_INT || initial->int_imm < 0) return 0;
    if (stride > 1 && (!end_value || end_value->op != MIR_OP_CONST_INT || end_value->int_imm < 0 ||
        end_value->int_imm % stride != initial->int_imm % stride)) return 0;
    size_t size = strlen(iv->name) * 3 + strlen(limit) * 2 + 160;
    char *inv = arena_alloc(arena, size);
    if (ascending)
        snprintf(inv, size, "%s >= %lld && %s <= %s", iv->name, (long long)initial->int_imm, iv->name, limit);
    else
        snprintf(inv, size, "%s >= %s && %s <= %lld && 0 <= %s", iv->name, limit, iv->name,
                 (long long)initial->int_imm, limit);
    if (stride > 1) {
        size_t used = strlen(inv);
        snprintf(inv + used, size - used, " && %s %% %lld == %lld", iv->name,
                 (long long)stride, (long long)(initial->int_imm % stride));
    }
    char *dec = arena_alloc(arena, size);
    snprintf(dec, size, "%s - %s", ascending ? limit : iv->name, ascending ? iv->name : limit);
    *invariant = inv;
    *decreases = dec;
    return 1;
}

static int indexed_array_path(const MirFunc *fn, const MirPath *path, uint32_t index) {
    return path->root_local < fn->local_count && path->proj_count == 1 &&
        path->projs[0].kind == MIR_PROJ_INDEX &&
        path->projs[0].index_expr.kind == MIR_SYM_LOCAL &&
        path->projs[0].index_expr.local_id == index &&
        fn->locals[path->root_local].type->kind == MIR_TY_ARRAY &&
        fn->locals[path->root_local].name && !fn->locals[path->root_local].is_temp &&
        !fn->locals[path->root_local].is_global;
}

const char *mir_loop_prefix_candidate(Arena *arena, const MirFunc *fn, uint32_t header,
                                      const unsigned char *in_loop) {
    if (!fn->ensures_expr || !strstr(fn->ensures_expr, "forall")) return NULL;
    const MirBlock *head = &fn->blocks[header];
    const MirInst *cmp = loop_definition(head, head->inst_count, head->term.cond_local);
    if (!cmp || cmp->sub_op != MIR_CMP_LT) return NULL;
    uint32_t iv = direct_local(cmp->has_src_path, &cmp->src_path);
    uint32_t body = head->term.target;
    if (iv >= fn->local_count || body >= fn->block_count) return NULL;
    const MirBlock *block = &fn->blocks[body];
    if (block->term.kind != MIR_TERM_BR || block->term.target != header) return NULL;

    const MirInst *entry = NULL;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *before = &fn->blocks[bi];
        if (!in_loop[bi] && before->term.kind == MIR_TERM_BR && before->term.target == header)
            entry = loop_rhs(before, iv);
    }
    if (!entry || entry->op != MIR_OP_CONST_INT || entry->int_imm != 0) return NULL;

    const MirInst *write = NULL;
    for (uint32_t i = 0; i < block->inst_count; ++i) {
        const MirInst *inst = &block->insts[i];
        if (inst->op == MIR_OP_CALL || inst->op == MIR_OP_CALL_INDIRECT || inst->op == MIR_OP_BOX_LAMBDA_CALL) return NULL;
        if (!inst->has_dst_path || !inst->dst_path.proj_count) continue;
        if (write || (inst->op != MIR_OP_STORE && inst->op != MIR_OP_REINIT) ||
            !indexed_array_path(fn, &inst->dst_path, iv)) return NULL;
        write = inst;
    }
    if (!write || !write->has_src_path) return NULL;
    const MirLocal *dst = &fn->locals[write->dst_path.root_local];
    if (!scalar_induction_kind(dst->type->inner->kind) || !strstr(fn->ensures_expr, dst->name)) return NULL;

    const MirPath *source = &write->src_path;
    const MirInst *term = loop_definition(block, (uint32_t)(write - block->insts),
                                          direct_local(1, source));
    if (term && term->op == MIR_OP_LOAD && term->has_src_path) source = &term->src_path;
    const char *index = fn->locals[iv].name;
    const char *binder = "_wky_prefix_index";
    for (uint32_t i = 0; i < fn->local_count; ++i)
        if (fn->locals[i].name && !strcmp(fn->locals[i].name, binder)) return NULL;
    const char *source_name = "";
    char literal[32] = "";
    int from_array = indexed_array_path(fn, source, iv);
    if (from_array) {
        if (source->root_local == write->dst_path.root_local) return NULL;
        source_name = fn->locals[source->root_local].name;
    } else if (term && term->op == MIR_OP_CONST_INT && term->int_imm >= 0) {
        snprintf(literal, sizeof(literal), "%lld", (long long)term->int_imm);
    } else return NULL;
    size_t size = strlen(index) + strlen(dst->name) + strlen(source_name) + strlen(literal) + 128;
    char *result = arena_alloc(arena, size);
    if (from_array)
        snprintf(result, size, "forall(%s in 0..%s) %s[%s] == %s[%s]",
                 binder, index, dst->name, binder, source_name, binder);
    else
        snprintf(result, size, "forall(%s in 0..%s) %s[%s] == %s",
                 binder, index, dst->name, binder, literal);
    return result;
}

static const char *search_partition_candidate(Arena *arena, const MirFunc *fn, const MirBlock *body,
                                              uint32_t slice, const char *lo, const char *hi) {
    if (!fn->requires_expr || !strstr(fn->requires_expr, "forall") ||
        !fn->ensures_expr || !strstr(fn->ensures_expr, "forall") ||
        body->term.kind != MIR_TERM_COND_BR) return NULL;
    const MirInst *cmp = loop_definition(body, body->inst_count, body->term.cond_local);
    if (!cmp || cmp->op != MIR_OP_CMP || (cmp->sub_op != MIR_CMP_LT && cmp->sub_op != MIR_CMP_LE))
        return NULL;
    uint32_t key = direct_local(cmp->has_src2_path, &cmp->src2_path);
    if (key >= fn->local_count || !fn->locals[key].is_param ||
        !fn->locals[key].name || !scalar_induction_kind(fn->locals[key].type->kind)) return NULL;
    const MirInst *read = loop_definition(body, (uint32_t)(cmp - body->insts),
                                         direct_local(cmp->has_src_path, &cmp->src_path));
    if (!read || read->op != MIR_OP_LOAD || !read->has_src_path || read->src_path.root_local != slice ||
        read->src_path.proj_count != 1 || read->src_path.projs[0].kind != MIR_PROJ_INDEX) return NULL;
    const MirLocal *items = &fn->locals[slice];
    if (!items->is_param || !items->type || items->type->kind != MIR_TY_VIEW_SLICE || !items->type->inner ||
        items->type->inner->kind != fn->locals[key].type->kind) return NULL;
    static const char binder[] = "_wky_partition_index";
    for (uint32_t i = 0; i < fn->local_count; ++i)
        if (fn->locals[i].name && !strcmp(fn->locals[i].name, binder)) return NULL;
    const char *key_name = fn->locals[key].name;
    int include_equal = cmp->sub_op == MIR_CMP_LE;
    static const char format[] = "forall(%s in 0..%s) %s[%s] %s %s && "
                                 "forall(%s in %s..%s.len) %s[%s] %s %s";
    size_t size = sizeof(format) + 4 * sizeof(binder) + strlen(lo) + strlen(hi) +
        3 * strlen(items->name) + 2 * strlen(key_name);
    char *result = arena_alloc(arena, size);
    snprintf(result, size, format, binder, lo, items->name, binder, include_equal ? "<=" : "<", key_name,
             binder, hi, items->name, items->name, binder, include_equal ? ">" : ">=", key_name);
    return result;
}

int mir_infer_interval_loop(Arena *arena, const MirFunc *fn, uint32_t header, const unsigned char *in_loop,
                             const char **invariant, const char **decreases, const char **refinement) {
    const MirBlock *head = &fn->blocks[header];
    if (!head->label || strcmp(head->label, "while_hdr") || head->term.kind != MIR_TERM_COND_BR ||
        head->term.target >= fn->block_count || head->term.else_target >= fn->block_count ||
        !in_loop[head->term.target] || in_loop[head->term.else_target]) return 0;
    const MirInst *cmp = loop_definition(head, head->inst_count, head->term.cond_local);
    if (!cmp || cmp->op != MIR_OP_CMP || cmp->sub_op != MIR_CMP_LT) return 0;
    uint32_t low = direct_local(cmp->has_src_path, &cmp->src_path);
    uint32_t high = direct_local(cmp->has_src2_path, &cmp->src2_path);
    if (low >= fn->local_count || high >= fn->local_count || low == high) return 0;
    const MirLocal *lo = &fn->locals[low], *hi = &fn->locals[high];
    if (!lo->name || !hi->name || lo->is_temp || hi->is_temp || lo->is_global || hi->is_global ||
        !scalar_induction_kind(lo->type->kind) || lo->type->kind != hi->type->kind) return 0;

    const MirBlock *entry = NULL;
    int writes_low = 0, writes_high = 0;
    for (uint32_t i = 0; i < fn->block_count; ++i) {
        const MirBlock *block = &fn->blocks[i];
        if (in_loop[i]) {
            if (i == header) continue;
            writes_low |= loop_definition(block, block->inst_count, low) != NULL;
            writes_high |= loop_definition(block, block->inst_count, high) != NULL;
        } else if (block->term.kind == MIR_TERM_BR && block->term.target == header) {
            if (entry) return 0;
            entry = block;
        }
    }
    if (!entry || !writes_low || !writes_high) return 0;
    const MirInst *first = loop_rhs(entry, low), *last = loop_rhs(entry, high);
    if (!first || first->op != MIR_OP_CONST_INT || first->int_imm != 0 || !last) return 0;

    char limit[256];
    uint32_t slice = MIR_NO_LOCAL;
    if (last->op == MIR_OP_CONST_INT && last->int_imm >= 0) {
        snprintf(limit, sizeof(limit), "%lld", (long long)last->int_imm);
    } else if (last->op == MIR_OP_SLICE_LEN) {
        slice = direct_local(last->has_src_path, &last->src_path);
        if (slice >= fn->local_count || !fn->locals[slice].name || fn->locals[slice].is_temp ||
            strlen(fn->locals[slice].name) > sizeof(limit) - sizeof(".len")) return 0;
        snprintf(limit, sizeof(limit), "%s.len", fn->locals[slice].name);
    } else return 0;

    size_t size = strlen(lo->name) * 2 + strlen(hi->name) * 2 + strlen(limit) + 32;
    char *inv = arena_alloc(arena, size);
    char *dec = arena_alloc(arena, size);
    snprintf(inv, size, "0 <= %s && %s <= %s && %s <= %s",
             lo->name, lo->name, hi->name, hi->name, limit);
    snprintf(dec, size, "%s - %s", hi->name, lo->name);
    *invariant = inv;
    *decreases = dec;
    if (refinement && slice != MIR_NO_LOCAL)
        *refinement = search_partition_candidate(arena, fn, &fn->blocks[head->term.target],
                                                 slice, lo->name, hi->name);
    return 1;
}
