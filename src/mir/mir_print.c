#include "still/mir.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    Arena *arena;
    char *buf;
    size_t len;
    size_t cap;
} Buf;

static void buf_init(Buf *b, Arena *arena) {
    b->arena = arena;
    b->cap = 1024;
    b->len = 0;
    b->buf = arena_alloc(arena, b->cap);
    b->buf[0] = '\0';
}

static void buf_grow(Buf *b, size_t extra) {
    if (b->len + extra + 1 <= b->cap) return;
    size_t next = b->cap * 2;
    while (next < b->len + extra + 1) next *= 2;
    char *grown = arena_alloc(b->arena, next);
    memcpy(grown, b->buf, b->len + 1);
    b->buf = grown;
    b->cap = next;
}

static void buf_printf(Buf *b, const char *fmt, ...) {
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int needed = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    if (needed < 0) {
        va_end(ap2);
        return;
    }
    buf_grow(b, (size_t)needed);
    vsnprintf(b->buf + b->len, (size_t)needed + 1, fmt, ap2);
    va_end(ap2);
    b->len += (size_t)needed;
}

static const char *mode_name(MirAccessMode mode) {
    switch (mode) {
    case MIR_MODE_COPY: return "copy";
    case MIR_MODE_READ: return "read";
    case MIR_MODE_MUT:  return "mut";
    case MIR_MODE_TAKE: return "take";
    case MIR_MODE_OUT:  return "out";
    }
    return "?";
}

static const char *access_name(MirOriginAccess a) {
    return a == MIR_ORIGIN_MUT ? "mut" : "read";
}

static const char *subop_name(MirSubOp op) {
    switch (op) {
    case MIR_BIN_ADD: return "add";
    case MIR_BIN_SUB: return "sub";
    case MIR_BIN_MUL: return "mul";
    case MIR_BIN_DIV: return "div";
    case MIR_BIN_MOD: return "mod";
    case MIR_BIN_AND: return "and";
    case MIR_BIN_OR:  return "or";
    case MIR_BIN_XOR: return "xor";
    case MIR_BIN_SHL: return "shl";
    case MIR_BIN_SHR: return "shr";
    case MIR_CMP_EQ:  return "eq";
    case MIR_CMP_NE:  return "ne";
    case MIR_CMP_LT:  return "lt";
    case MIR_CMP_LE:  return "le";
    case MIR_CMP_GT:  return "gt";
    case MIR_CMP_GE:  return "ge";
    case MIR_UN_NEG:  return "neg";
    case MIR_UN_NOT:  return "not";
    case MIR_UN_BNOT: return "bnot";
    }
    return "?";
}

static const char *opcode_name(MirOpcode op) {
    switch (op) {
    case MIR_OP_NOP:           return "nop";
    case MIR_OP_CONST_INT:     return "const_int";
    case MIR_OP_CONST_FLOAT:   return "const_float";
    case MIR_OP_CONST_BOOL:    return "const_bool";
    case MIR_OP_CONST_NULL:    return "const_null";
    case MIR_OP_CONST_STR:     return "const_str";
    case MIR_OP_COPY:          return "copy";
    case MIR_OP_MOVE:          return "move";
    case MIR_OP_FIELD_MOVE:    return "field_move";
    case MIR_OP_REINIT:        return "reinit";
    case MIR_OP_ALLOC:         return "alloc";
    case MIR_OP_FREE:          return "free";
    case MIR_OP_DROP:          return "drop";
    case MIR_OP_LOAN_READ:     return "loan_read";
    case MIR_OP_LOAN_MUT:      return "loan_mut";
    case MIR_OP_END_LOAN:      return "end_loan";
    case MIR_OP_SUBVIEW:       return "subview";
    case MIR_OP_ORIGIN_JOIN:   return "origin_join";
    case MIR_OP_VEC_NEW:       return "vec_new";
    case MIR_OP_VEC_PUSH:      return "vec_push";
    case MIR_OP_VEC_POP:       return "vec_pop";
    case MIR_OP_VEC_RESERVE:   return "vec_reserve";
    case MIR_OP_VEC_EDIT:      return "vec_edit";
    case MIR_OP_VEC_CAPACITY:  return "vec_capacity";
    case MIR_OP_LOAD:          return "load";
    case MIR_OP_STORE:         return "store";
    case MIR_OP_CHECKED_BINOP: return "checked_binop";
    case MIR_OP_WRAP_BINOP:    return "wrap_binop";
    case MIR_OP_UNOP:          return "unop";
    case MIR_OP_CMP:           return "cmp";
    case MIR_OP_CAST:          return "cast";
    case MIR_OP_FUNC_ADDR:     return "func_addr";
    case MIR_OP_SIZEOF:        return "sizeof";
    case MIR_OP_ENUM_CONSTRUCT:return "enum_construct";
    case MIR_OP_ENUM_TAG:      return "enum_tag";
    case MIR_OP_ENUM_PAYLOAD:  return "enum_payload";
    case MIR_OP_SLICE_LEN:     return "slice_len";
    case MIR_OP_SLICE_SUB:     return "slice_sub";
    case MIR_OP_SLICE_COPY:    return "slice_copy";
    case MIR_OP_SLICE_FILL:    return "slice_fill";
    case MIR_OP_SLICE_SPLIT:   return "slice_split";
    case MIR_OP_SLICE_COMPARE: return "slice_compare";
    case MIR_OP_SLICE_QUERY:   return "slice_query";
    case MIR_OP_SLICE_SORT:    return "slice_sort";
    case MIR_OP_RANGE_GUARD:   return "range_guard";
    case MIR_OP_INTRINSIC:     return "intrinsic";
    case MIR_OP_CALL:          return "call";
    case MIR_OP_CALL_INDIRECT: return "call_indirect";
    case MIR_OP_BOX_LAMBDA_NEW:return "box_lambda_new";
    case MIR_OP_BOX_LAMBDA_CALL:return "box_lambda_call";
    case MIR_OP_SEND:          return "send";
    case MIR_OP_GLOBAL_STORE:  return "global_store";
    case MIR_OP_LOOP_INDEX:    return "loop_index";
    case MIR_OP_GHOST:         return "ghost";
    case MIR_OP_ASSERT:        return "assert";
    case MIR_OP_ASSUME:        return "assume";
    case MIR_OP_LINEARIZE:     return "linearize";
    case MIR_OP_FAULT_CREATE:  return "fault_create";
    case MIR_OP_END_SCOPE:     return "end_scope";
    case MIR_OP_FINISH_STRUCT: return "finish_struct";
    case MIR_OP_MUT_PAIR:      return "mut_pair";
    case MIR_OP_LOCK_ACQUIRE:  return "lock_acquire";
    case MIR_OP_LOCK_RELEASE:  return "lock_release";
    case MIR_OP_ATOMIC_LOAD:   return "atomic_load";
    case MIR_OP_ATOMIC_STORE:  return "atomic_store";
    case MIR_OP_ATOMIC_CAS:    return "atomic_cas";
    case MIR_OP_ATOMIC_RMW:    return "atomic_rmw";
    case MIR_OP_ATOMIC_FENCE:  return "atomic_fence";
    case MIR_OP_ATOMIC_WAIT:   return "atomic_wait";
    case MIR_OP_ATOMIC_NOTIFY: return "atomic_notify";
    case MIR_OP_TASK_SCOPE_BEGIN: return "task_scope_begin";
    case MIR_OP_TASK_SPAWN:    return "task_spawn";
    case MIR_OP_TASK_SCOPE_JOIN: return "task_scope_join";
    case MIR_OP_CANCEL_CHECK:  return "cancel_check";
    case MIR_OP_REQUEST_CANCEL: return "request_cancel";
    case MIR_OP_CHAN_RECV:     return "chan_recv";
    case MIR_OP_FREEZE:        return "freeze";
    case MIR_OP_SIMD_SPLAT:    return "simd_splat";
    case MIR_OP_SIMD_IOTA:     return "simd_iota";
    case MIR_OP_SIMD_LOAD:     return "simd_load";
    case MIR_OP_SIMD_MASKED_LOAD: return "simd_masked_load";
    case MIR_OP_SIMD_STORE:    return "simd_store";
    case MIR_OP_SIMD_MASKED_STORE: return "simd_masked_store";
    case MIR_OP_SIMD_BINOP:    return "simd_binop";
    case MIR_OP_SIMD_CMP:      return "simd_cmp";
    case MIR_OP_SIMD_UNOP:     return "simd_unop";
    case MIR_OP_SIMD_SELECT:   return "simd_select";
    case MIR_OP_SIMD_WIDE:     return "simd_wide";
    case MIR_OP_SIMD_NARROW:   return "simd_narrow";
    case MIR_OP_SIMD_SHUFFLE:  return "simd_shuffle";
    case MIR_OP_SIMD_TBL:      return "simd_tbl";
    case MIR_OP_SIMD_GATHER:   return "simd_gather";
    case MIR_OP_SIMD_SCATTER:  return "simd_scatter";
    case MIR_OP_SIMD_REDUCE:   return "simd_reduce";
    case MIR_OP_SIMD_UNZIP:    return "simd_unzip";
    case MIR_OP_SIMD_TARGET_INTRIN: return "simd_target_intrin";
    case MIR_OP_COUNT:         break;
    }
    return "?";
}

static const char *mem_order_name(WkyMemOrder o) {
    switch (o) {
    case WKY_ORD_RELAXED: return "relaxed";
    case WKY_ORD_ACQUIRE: return "acquire";
    case WKY_ORD_RELEASE: return "release";
    case WKY_ORD_ACQ_REL: return "acq_rel";
    case WKY_ORD_SEQ_CST: return "seq_cst";
    }
    return "?";
}

static const char *progress_name(WkyProgressClass p) {
    switch (p) {
    case WKY_PROG_NONE:      return "none";
    case WKY_PROG_WAIT_FREE:        return "wait_free";
    case WKY_PROG_LOCK_FREE:        return "lock_free";
    case WKY_PROG_SHARDED:          return "sharded";
    case WKY_PROG_OBSTRUCTION_FREE: return "obstruction_free";
    }
    return "?";
}

static void print_type(Buf *b, const MirType *t) {
    if (!t) { buf_printf(b, "<null>"); return; }
    if (t->is_secret) buf_printf(b, "secret<");
    switch (t->kind) {
    case MIR_TY_OWNER:
        buf_printf(b, "owner<"); print_type(b, t->inner); buf_printf(b, ">"); break;
    case MIR_TY_HEAP:
        buf_printf(b, "heap<"); print_type(b, t->inner); buf_printf(b, ">"); break;
    case MIR_TY_SHARED:
        buf_printf(b, "shared<"); print_type(b, t->inner); buf_printf(b, ">"); break;
    case MIR_TY_ATOMIC_SHARED:
        buf_printf(b, "atomic_shared<"); print_type(b, t->inner); buf_printf(b, ">"); break;
    case MIR_TY_ATOMIC:
        buf_printf(b, "atomic<"); print_type(b, t->inner); buf_printf(b, ">"); break;
    case MIR_TY_VIEW_REF:
        buf_printf(b, "%s ref<", access_name(t->access)); print_type(b, t->inner); buf_printf(b, ">"); break;
    case MIR_TY_VIEW_SLICE:
        buf_printf(b, "%s slice<", access_name(t->access)); print_type(b, t->inner); buf_printf(b, ">"); break;
    case MIR_TY_VEC:
        buf_printf(b, "vec<"); print_type(b, t->inner); buf_printf(b, ">"); break;
    case MIR_TY_ARRAY:
        buf_printf(b, "[%llu]", (unsigned long long)t->array_len); print_type(b, t->inner); break;
    case MIR_TY_SIMD:
        print_type(b, t->inner); buf_printf(b, "x%llu", (unsigned long long)t->array_len); break;
    case MIR_TY_SIMD_MASK:
        buf_printf(b, "mask%llu", (unsigned long long)t->array_len); break;
    case MIR_TY_TENSOR:
        buf_printf(b, "tensor"); break;
    case MIR_TY_NN_MODULE:
        buf_printf(b, "nn_module<%s>", t->name ? t->name : "?"); break;
    case MIR_TY_OPTIM:
        buf_printf(b, "optim"); break;
    case MIR_TY_DATALOADER:
        buf_printf(b, "dataloader"); break;
    case MIR_TY_LR_SCHEDULER:
        buf_printf(b, "lr_scheduler"); break;
    case MIR_TY_GRAD_SCALER:
        buf_printf(b, "grad_scaler"); break;
    case MIR_TY_OPTION:
        buf_printf(b, "option<"); print_type(b, t->inner); buf_printf(b, ">"); break;
    case MIR_TY_RESULT:
        buf_printf(b, "result<"); print_type(b, t->inner); buf_printf(b, ", ");
        print_type(b, t->error); buf_printf(b, ">"); break;
    case MIR_TY_FAULT:
        buf_printf(b, "fault<%s>", t->name ? t->name : "?"); break;
    case MIR_TY_STRUCT:
    case MIR_TY_ENUM:
        buf_printf(b, "%s", t->name ? t->name : "?"); break;
    case MIR_TY_CALLBACK:
    case MIR_TY_BOX_LAMBDA:
        buf_printf(b, "%s(", t->kind == MIR_TY_BOX_LAMBDA ? "box_lambda" : "callback");
        for (uint32_t i = 0; i < t->cb_param_count; ++i) {
            if (i) buf_printf(b, ", ");
            buf_printf(b, "%s ", mode_name(t->cb_params[i].mode));
            print_type(b, t->cb_params[i].type);
        }
        buf_printf(b, ") -> ");
        print_type(b, t->cb_ret);
        if (t->cb_ret_from_count) {
            buf_printf(b, " from(");
            for (uint32_t i = 0; i < t->cb_ret_from_count; ++i) {
                if (i) buf_printf(b, ",");
                buf_printf(b, "%u", t->cb_ret_from[i]);
            }
            buf_printf(b, ")");
        }
        break;
    default:
        buf_printf(b, "%s", mir_type_kind_name(t->kind));
        break;
    }
    if (t->is_secret) buf_printf(b, ">");
}

static void print_sym(Buf *b, const MirSymExpr *e) {
    if (!e) { buf_printf(b, "?"); return; }
    switch (e->kind) {
    case MIR_SYM_CONST:
        buf_printf(b, "%lld", (long long)e->value); break;
    case MIR_SYM_LOCAL:
        buf_printf(b, "_%u", e->local_id); break;
    case MIR_SYM_AFFINE:
        buf_printf(b, "(%lld*_%u+%lld)", (long long)e->scale, e->local_id, (long long)e->value); break;
    case MIR_SYM_ADD_CONST:
        buf_printf(b, "("); print_sym(b, e->lhs); buf_printf(b, "+%lld)", (long long)e->value); break;
    case MIR_SYM_MUL_CONST:
        buf_printf(b, "("); print_sym(b, e->lhs); buf_printf(b, "*%lld)", (long long)e->scale); break;
    case MIR_SYM_UNKNOWN:
        buf_printf(b, "?"); break;
    }
}

static void print_path(Buf *b, const MirPath *p) {
    buf_printf(b, "_%u", p->root_local);
    for (uint32_t i = 0; i < p->proj_count; ++i) {
        const MirProj *pr = &p->projs[i];
        if (pr->kind == MIR_PROJ_FIELD) buf_printf(b, ".f%u", pr->field_index);
        else if (pr->kind == MIR_PROJ_INDEX) {
            buf_printf(b, "["); print_sym(b, &pr->index_expr); buf_printf(b, "]");
        } else buf_printf(b, ".*");
    }
}

static void print_fact(Buf *b, const MirFact *f) {
    for (; f; f = f->next) {
        if (f->kind == MIR_FACT_ALL_DISTINCT) {
            buf_printf(b, "all_distinct(_%u)", f->local_id);
        } else {
            const char *op = f->kind == MIR_FACT_NE ? "!=" : (f->kind == MIR_FACT_LT ? "<" : "<=");
            print_sym(b, &f->lhs); buf_printf(b, " %s ", op); print_sym(b, &f->rhs);
        }
        if (f->next) buf_printf(b, " && ");
    }
}

static void print_struct(Buf *b, const MirStruct *s) {
    buf_printf(b, "%s%sstruct %s",
               s->is_unique ? "unique " : "",
               s->is_view ? "view " : "",
               s->name);
    if (s->is_opaque) buf_printf(b, " [opaque]");
    if (s->is_c_layout) buf_printf(b, " [c_layout]");
    if (s->destructor) buf_printf(b, " @destroy(%s)", s->destructor->name);
    if (s->align_bytes) buf_printf(b, " @align(%u)", s->align_bytes);
    if (s->inv_expr) buf_printf(b, " @inv(%s)", s->inv_expr);
    buf_printf(b, " {\n");
    for (uint32_t i = 0; i < s->field_count; ++i) {
        buf_printf(b, "  f%u ", i);
        print_type(b, s->fields[i].type);
        buf_printf(b, " %s;\n", s->fields[i].name);
    }
    buf_printf(b, "}\n");
}

static void print_func_sig_into(Buf *b, const MirFunc *fn) {
    buf_printf(b, "%sfn %s(", fn->is_pub ? "pub " : "", fn->name);
    for (uint32_t i = 0; i < fn->param_count; ++i) {
        if (i) buf_printf(b, ", ");
        if (fn->params[i].mode == MIR_MODE_MUT) buf_printf(b, "mut ");
        else if (fn->params[i].mode == MIR_MODE_TAKE) buf_printf(b, "take ");
        else if (fn->params[i].mode == MIR_MODE_OUT) buf_printf(b, "out ");
        print_type(b, fn->params[i].type);
        buf_printf(b, " %s", fn->params[i].name);
    }
    buf_printf(b, ") -> ");
    print_type(b, fn->ret_type);
    if (fn->has_explicit_from) {
        buf_printf(b, " from(");
        for (uint32_t i = 0; i < fn->from_dep_count; ++i) {
            if (i) buf_printf(b, ", ");
            buf_printf(b, "%u", fn->from_deps[i].param_index);
        }
        buf_printf(b, ")");
    }
    for (uint32_t i = 0; i < fn->holds_dep_count; ++i) {
        buf_printf(b, " holds(%u<-%u)", fn->holds_deps[i].dst_param, fn->holds_deps[i].src_param);
    }
    const MirAssurance *a = &fn->assurance;
    buf_printf(b, " @assurance(b=%d,det=%d,tot=%d,pure=%d,noab=%d,falloc=%d,rb=%d,draft=%d,unsafe=%d,ffi=%d,nondet=%d,aoom=%d,c1=%llu,c2=%llu,c0=%llu,eff=0x%x",
               a->is_boundary, a->is_deterministic, a->is_total, a->is_pure,
               a->is_no_abort, a->is_fallible_alloc, a->is_strong_fault_rollback,
               a->is_draft, a->has_unsafe, a->has_unverified_ffi,
               a->is_nondeterministic, a->is_abort_on_oom,
               (unsigned long long)a->space_c1, (unsigned long long)a->space_c2,
               (unsigned long long)a->space_c0, a->effect_mask);
    if (a->is_noalloc) buf_printf(b, ",noalloc=1");
    if (fn->is_inline) buf_printf(b, ",inline=1");
    if (fn->is_cold) buf_printf(b, ",cold=1");
    if (fn->is_runtime_builtin) buf_printf(b, ",runtime_builtin=1");
    if (a->is_secret) buf_printf(b, ",secret=1");
    if (a->is_lemma) buf_printf(b, ",lemma=1");
    if (a->has_lemma_version)
        buf_printf(b, ",lver=%u.%u.%u", a->lemma_ver_major, a->lemma_ver_minor, a->lemma_ver_patch);
    if (a->fuel) buf_printf(b, ",fuel=%d", a->fuel);
    if (a->max_depth) buf_printf(b, ",maxdepth=%llu", a->max_depth);
    if (a->max_stack_bytes) buf_printf(b, ",maxstack=%llu", a->max_stack_bytes);
    if (a->logical_size_fn) buf_printf(b, ",lsize=%s", a->logical_size_fn);
    if (a->proof_shard) buf_printf(b, ",pshard=%s", a->proof_shard);
    if (a->has_lock_level) buf_printf(b, ",locklvl=%u", a->lock_level);
    if (a->linearizable_state) buf_printf(b, ",lin=%s", a->linearizable_state);
    if (a->progress_class != WKY_PROG_NONE) {
        buf_printf(b, ",prog=%s", progress_name(a->progress_class));
        if (a->progress_class == WKY_PROG_SHARDED)
            buf_printf(b, "(%llu)", (unsigned long long)a->progress_shards);
    }
    if (a->shard_struct_name) buf_printf(b, ",sstruct=%s", a->shard_struct_name);
    if (a->is_certified_binary) buf_printf(b, ",certbin=1");
    if (a->is_asm_verified && a->asm_verified_arch)
        buf_printf(b, ",asmv=%s:%s", a->asm_verified_arch, a->asm_verified_hex ? a->asm_verified_hex : "");
    if (a->experiment_expires) buf_printf(b, ",exp=%s", a->experiment_expires);
    buf_printf(b, ")");
    if (fn->requires_expr)   buf_printf(b, "\n  @requires(%s);", fn->requires_expr);
    if (fn->ensures_expr)    buf_printf(b, "\n  @ensures(%s);", fn->ensures_expr);
    if (fn->ensures_ok_expr) buf_printf(b, "\n  @ensures_ok(%s);", fn->ensures_ok_expr);
    if (fn->ensures_err_expr) buf_printf(b, "\n  @ensures_err(%s);", fn->ensures_err_expr);
    if (fn->inv_expr)        buf_printf(b, "\n  @inv(%s);", fn->inv_expr);
    if (fn->decreases_expr)  buf_printf(b, "\n  @decreases(%s);", fn->decreases_expr);
    if (fn->unique_mod_expr) buf_printf(b, "\n  @unique_mod(%s);", fn->unique_mod_expr);
    buf_printf(b, "\n");
}

static void print_func_into(Buf *b, const MirFunc *fn) {
    print_func_sig_into(b, fn);
    buf_printf(b, "{\n");
    for (uint32_t i = 0; i < fn->local_count; ++i) {
        const MirLocal *l = &fn->locals[i];
        buf_printf(b, "  local _%u (%s): ", l->id, l->name);
        print_type(b, l->type);
        if (l->is_param) buf_printf(b, " [param:%s]", mode_name(l->param_mode));
        if (l->is_ghost) buf_printf(b, " [ghost]");
        if (l->is_global) buf_printf(b, " [global]");
        buf_printf(b, ";\n");
    }
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        buf_printf(b, "  bb%u(%s):\n", blk->id, blk->label);
        if (blk->loop_invariant_expr)
            buf_printf(b, "    @invariant(%s);\n", blk->loop_invariant_expr);
        if (blk->loop_decreases_expr)
            buf_printf(b, "    @decreases(%s);\n", blk->loop_decreases_expr);
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            buf_printf(b, "    ");
            if (in->dst_local != MIR_NO_LOCAL) buf_printf(b, "_%u = ", in->dst_local);
            buf_printf(b, "%s", opcode_name(in->op));
            if (in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP ||
                in->op == MIR_OP_CMP || in->op == MIR_OP_UNOP)
                buf_printf(b, ".%s", subop_name(in->sub_op));
            if (in->op == MIR_OP_CALL || in->op == MIR_OP_FUNC_ADDR || in->op == MIR_OP_INTRINSIC ||
                in->op == MIR_OP_ALLOC)
                buf_printf(b, " %s", in->callee_name ? in->callee_name : "?");
            if (in->tensor_signature)
                buf_printf(b, " shape_signature=%s", in->tensor_signature->name);
            if (in->op == MIR_OP_CONST_STR)
                buf_printf(b, " len=%zu", in->str_len);
            if (in->op == MIR_OP_ENUM_CONSTRUCT || in->op == MIR_OP_ENUM_PAYLOAD)
                buf_printf(b, " v=%u f=%u", in->variant_index, in->field_index);
            if (in->op == MIR_OP_CAST && in->int_imm != MIR_CAST_PLAIN)
                buf_printf(b, " %s", in->int_imm == MIR_CAST_CHECKED ? "checked" : "lossy");
            if (in->has_dst_path) { buf_printf(b, " dst="); print_path(b, &in->dst_path); }
            if (in->has_src_path) { buf_printf(b, " src="); print_path(b, &in->src_path); }
            if (in->has_src2_path) { buf_printf(b, " src2="); print_path(b, &in->src2_path); }
            if (in->op == MIR_OP_CONST_INT && in->has_int_imm_hi)
                buf_printf(b, " imm128=0x%016llx%016llx",
                           (unsigned long long)in->int_imm_hi,
                           (unsigned long long)(uint64_t)in->int_imm);
            else if (in->op == MIR_OP_CONST_INT || in->op == MIR_OP_CONST_BOOL ||
                     (in->op == MIR_OP_ALLOC && !in->has_src_path))
                buf_printf(b, " imm=%lld", (long long)in->int_imm);
            if (in->op == MIR_OP_LOCK_ACQUIRE || in->op == MIR_OP_LOCK_RELEASE)
                buf_printf(b, " lvl=%u", in->lock_level);
            if (in->op == MIR_OP_ATOMIC_LOAD || in->op == MIR_OP_ATOMIC_STORE ||
                in->op == MIR_OP_ATOMIC_CAS || in->op == MIR_OP_ATOMIC_RMW ||
                in->op == MIR_OP_ATOMIC_FENCE || in->op == MIR_OP_ATOMIC_WAIT)
                buf_printf(b, " ord=%s", mem_order_name(in->mem_order));
            if (in->op == MIR_OP_ATOMIC_CAS && in->cas_has_expected_out)
                buf_printf(b, " fail=%s%s", mem_order_name(in->fail_order), in->is_weak_cas ? " [weak]" : "");
            if (in->op == MIR_OP_CONST_FLOAT)
                buf_printf(b, " fimm=%.17g", in->float_imm);
            if (in->is_static_origin) buf_printf(b, " [static]");
            if (in->is_ghost) buf_printf(b, " [ghost]");
            if (in->has_dst_overwrite) buf_printf(b, " [overwrite]");
            if (in->address_of_storage) buf_printf(b, " [address-of]");
            if (in->arg_count) {
                buf_printf(b, "(");
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    if (ai) buf_printf(b, ", ");
                    buf_printf(b, "%s ", mode_name(in->args[ai].mode));
                    print_path(b, &in->args[ai].path);
                    if (in->args[ai].capture_root_count) {
                        buf_printf(b, "{cap:");
                        for (uint32_t ci = 0; ci < in->args[ai].capture_root_count; ++ci) {
                            if (ci) buf_printf(b, ",");
                            buf_printf(b, "_%u", in->args[ai].capture_roots[ci]);
                        }
                        buf_printf(b, "}");
                    }
                }
                buf_printf(b, ")");
            }
            if (in->fact) { buf_printf(b, " fact("); print_fact(b, in->fact); buf_printf(b, ")"); }
            buf_printf(b, ";\n");
        }
        const MirTerm *t = &blk->term;
        switch (t->kind) {
        case MIR_TERM_BR:
            buf_printf(b, "    br bb%u;\n", t->target); break;
        case MIR_TERM_COND_BR:
            buf_printf(b, "    cond_br _%u ? bb%u : bb%u", t->cond_local, t->target, t->else_target);
            if (t->then_fact) { buf_printf(b, " then("); print_fact(b, t->then_fact); buf_printf(b, ")"); }
            if (t->else_fact) { buf_printf(b, " else("); print_fact(b, t->else_fact); buf_printf(b, ")"); }
            buf_printf(b, ";\n"); break;
        case MIR_TERM_RET:
            buf_printf(b, "    ret");
            if (t->has_ret_path) { buf_printf(b, " "); print_path(b, &t->ret_path); }
            buf_printf(b, ";\n"); break;
        case MIR_TERM_FAULT_RET:
            buf_printf(b, "    fault_ret");
            if (t->has_ret_path) { buf_printf(b, " "); print_path(b, &t->ret_path); }
            buf_printf(b, ";\n"); break;
        case MIR_TERM_UNREACHABLE:
            buf_printf(b, "    unreachable;\n"); break;
        case MIR_TERM_NONE:
            buf_printf(b, "    <missing_term>;\n"); break;
        }
    }
    buf_printf(b, "}\n");
}

char *mir_print_func(Arena *arena, const MirFunc *fn) {
    Buf b;
    buf_init(&b, arena);
    print_func_into(&b, fn);
    return b.buf;
}

char *mir_print_func_sig(Arena *arena, const MirFunc *fn) {
    Buf b;
    buf_init(&b, arena);
    print_func_sig_into(&b, fn);
    return b.buf;
}

char *mir_print_struct(Arena *arena, const MirStruct *s) {
    Buf b;
    buf_init(&b, arena);
    print_struct(&b, s);
    return b.buf;
}

char *mir_print_module(Arena *arena, const MirModule *m) {
    Buf b;
    buf_init(&b, arena);
    buf_printf(&b, "wky_mir v%u cpc=%s module %s pkg=%s spec=%d proof_only=%d\n",
               WKY_MIR_CHECKER_VERSION,
               WKY_CPC_TREE_SHA256,
               m->name ? m->name : "?",
               m->package_name ? m->package_name : "",
               m->is_spec_package,
               m->is_proof_only);
    /* Print structs in deterministic reverse-insert (declaration) order. */
    uint32_t sc = 0;
    for (MirStruct *s = m->structs; s; s = s->next) sc++;
    if (sc) {
        MirStruct **arr = arena_alloc(arena, sizeof(*arr) * sc);
        uint32_t idx = sc;
        for (MirStruct *s = m->structs; s; s = s->next) arr[--idx] = s;
        for (uint32_t i = 0; i < sc; ++i) print_struct(&b, arr[i]);
    }
    uint32_t fc = 0;
    for (MirFunc *fn = m->funcs; fn; fn = fn->next) fc++;
    if (fc) {
        MirFunc **arr = arena_alloc(arena, sizeof(*arr) * fc);
        uint32_t idx = fc;
        for (MirFunc *fn = m->funcs; fn; fn = fn->next) arr[--idx] = fn;
        for (uint32_t i = 0; i < fc; ++i) print_func_into(&b, arr[i]);
    }
    return b.buf;
}
