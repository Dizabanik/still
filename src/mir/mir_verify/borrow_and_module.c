#include "mir_verify_internal.h"

static int ffi_pointer_argument(const MirFunc *target, const MirType *param, const MirType *actual) {
    if (!param || param->kind != MIR_TY_RAW_PTR ||
        !actual || !actual->inner) return 0;
    if (actual->kind == MIR_TY_ARRAY && mir_types_equal(param->inner, actual->inner)) return 1;
    if (!target->is_extern) return 0;
    MirTypeKind kind = param->inner ? param->inner->kind : MIR_TY_VOID;
    if (actual->kind == MIR_TY_VIEW_SLICE &&
        (actual->inner->kind == MIR_TY_U8 || actual->inner->kind == MIR_TY_CHAR)) {
        return kind == MIR_TY_VOID || kind == MIR_TY_CHAR || kind == MIR_TY_U8 || kind == MIR_TY_I8;
    }
    return (actual->kind == MIR_TY_ARRAY || actual->kind == MIR_TY_OWNER || actual->kind == MIR_TY_HEAP) &&
        (kind == MIR_TY_VOID || mir_types_equal(param->inner, actual->inner));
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

static int sequence_scalar(const MirType *type) {
    return type && (type->kind == MIR_TY_BOOL || type->kind == MIR_TY_CHAR ||
                    (type->kind >= MIR_TY_I8 && type->kind <= MIR_TY_U128) ||
                    type->kind == MIR_TY_F32 || type->kind == MIR_TY_F64);
}

static int contiguous_value(const MirType *type) {
    return type && (type->kind == MIR_TY_VIEW_SLICE || type->kind == MIR_TY_ARRAY);
}

static int mir_ret_has_mut_view_bm(const MirModule *m, const MirType *t, int depth) {
    if (!t || depth > 16) return 0;
    if (is_borrow_type(t) && t->access == MIR_ORIGIN_MUT) return 1;
    if (t->kind == MIR_TY_OPTION) return mir_ret_has_mut_view_bm(m, t->inner, depth + 1);
    if (t->kind == MIR_TY_RESULT)
        return mir_ret_has_mut_view_bm(m, t->inner, depth + 1) ||
               mir_ret_has_mut_view_bm(m, t->error, depth + 1);
    return 0;
}

static int mir_param_allows_mut_ret(const MirParam *p) {
    if (!p) return 0;
    if (p->mode == MIR_MODE_MUT) return 1;
    return p->type && is_borrow_type(p->type) && p->type->access == MIR_ORIGIN_MUT;
}

static void check_borrow_instruction(const MirModule *m, const MirFunc *fn,
                                     const MirInst *in, MirDiagList *diags) {
    const MirType *dst = in->dst_local < fn->local_count ? fn->locals[in->dst_local].type : NULL;
    const MirType *src = in->has_src_path ? mir_resolve_path_type(m, fn, &in->src_path) : NULL;
    int simd_write = in->op == MIR_OP_SIMD_STORE || in->op == MIR_OP_SIMD_MASKED_STORE ||
        in->op == MIR_OP_SIMD_SCATTER;
    int simd_read = in->op == MIR_OP_SIMD_LOAD || in->op == MIR_OP_SIMD_MASKED_LOAD ||
        in->op == MIR_OP_SIMD_GATHER || in->op == MIR_OP_SIMD_UNZIP;
    if (simd_write || simd_read) {
        const MirPath *path = simd_write ? &in->dst_path : &in->src_path;
        const MirType *storage = (simd_write ? in->has_dst_path : in->has_src_path)
            ? mir_resolve_path_type(m, fn, path) : NULL;
        int read_ref = storage && storage->kind == MIR_TY_VIEW_REF && storage->access == MIR_ORIGIN_READ;
        if (storage && storage->kind == MIR_TY_VIEW_REF) storage = storage->inner;
        if (!storage || (storage->kind != MIR_TY_VIEW_SLICE && storage->kind != MIR_TY_ARRAY &&
                         storage->kind != MIR_TY_VEC)) {
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                         "SIMD memory operations require contiguous storage", NULL);
        } else if (simd_write && (path_crosses_readonly_view(m, fn, path) ||
                   read_ref || fn->locals[path->root_local].is_const ||
                   (fn->locals[path->root_local].is_param &&
                    fn->locals[path->root_local].param_mode == MIR_MODE_READ) ||
                   (storage->kind == MIR_TY_VIEW_SLICE && storage->access != MIR_ORIGIN_MUT))) {
            mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                         "cannot SIMD-store through an immutable binding or view", NULL);
        } else {
            const MirType *vector = simd_read ? dst : in->op == MIR_OP_SIMD_SCATTER
                ? (in->has_src2_path ? mir_resolve_path_type(m, fn, &in->src2_path) : NULL) : src;
            const MirType *lane = vector && vector->kind == MIR_TY_SIMD ? vector->inner : NULL;
            const MirType *element = storage->inner;
            int bytes = element && lane && (element->kind == MIR_TY_U8 || element->kind == MIR_TY_CHAR) &&
                (lane->kind == MIR_TY_U8 || lane->kind == MIR_TY_CHAR);
            if (!mir_types_equal(lane, element) && !bytes)
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                             "SIMD lanes must match the backing storage element type", NULL);
        }
    }
    const MirType *split_pair = (in->op == MIR_OP_SLICE_SPLIT && (in->int_imm & MIR_SLICE_OPTION))
        ? (dst && dst->kind == MIR_TY_OPTION ? dst->inner : NULL)
        : dst;
    const MirStruct *split_st = (in->op == MIR_OP_SLICE_SPLIT &&
                                 (in->int_imm & (MIR_SLICE_TUPLE | MIR_SLICE_OPTION)) &&
                                 split_pair && split_pair->kind == MIR_TY_STRUCT)
        ? mir_find_struct(m, split_pair->name) : NULL;
    int mut_borrow = in->op == MIR_OP_LOAN_MUT || in->op == MIR_OP_MUT_PAIR ||
                     ((in->op == MIR_OP_SUBVIEW || in->op == MIR_OP_SLICE_SUB || in->op == MIR_OP_SLICE_SPLIT) &&
                      ((is_borrow_type(dst) && dst->access == MIR_ORIGIN_MUT) ||
                       (in->op == MIR_OP_SLICE_SUB && (in->int_imm & MIR_SLICE_WRITE_TARGET)) ||
                       (split_st && split_st->field_count == 2 && split_st->fields[0].type &&
                        split_st->fields[0].type->access == MIR_ORIGIN_MUT)));
    if (mut_borrow && src &&
        ((is_borrow_type(src) && src->access != MIR_ORIGIN_MUT) ||
         path_crosses_readonly_view(m, fn, &in->src_path) ||
         ((in->op == MIR_OP_SLICE_SUB || in->op == MIR_OP_SLICE_SPLIT || in->op == MIR_OP_LOAN_MUT) &&
          fn->locals[in->src_path.root_local].is_param &&
          fn->locals[in->src_path.root_local].param_mode == MIR_MODE_READ) ||
         fn->locals[in->src_path.root_local].is_const))
        mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                     "cannot create a mutable borrow of an immutable binding or view", NULL);
    if (in->op == MIR_OP_SLICE_SPLIT) {
        const MirType *base = src && src->kind == MIR_TY_VIEW_REF ? src->inner : src;
        int optional = (in->int_imm & MIR_SLICE_OPTION) != 0;
        int tuple_out = optional || (in->int_imm & MIR_SLICE_TUPLE) != 0;
        if (tuple_out) {
            const MirType *pair = optional ? (dst && dst->kind == MIR_TY_OPTION ? dst->inner : NULL) : dst;
            const MirStruct *st = pair && pair->kind == MIR_TY_STRUCT ? mir_find_struct(m, pair->name) : NULL;
            const MirType *v0 = st && st->field_count == 2 ? st->fields[0].type : NULL;
            const MirType *v1 = st && st->field_count == 2 ? st->fields[1].type : NULL;
            if (!v0 || v0->kind != MIR_TY_VIEW_SLICE || !mir_types_equal(v0, v1) ||
                in->has_dst_path || !base || (base->kind != MIR_TY_VIEW_SLICE && base->kind != MIR_TY_ARRAY) ||
                !mir_types_equal(v0->inner, base->inner) || !in->has_src2_path ||
                takes_unaligned_packed_address(m, fn, &in->src_path) ||
                (mut_borrow && base->kind == MIR_TY_VIEW_SLICE && base->access != MIR_ORIGIN_MUT))
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                             "split_at needs a matching slice pair and compatible backing storage", NULL);
        } else {
            const MirType *second = in->has_dst_path ? mir_resolve_path_type(m, fn, &in->dst_path) : NULL;
            if (!dst || dst->kind != MIR_TY_VIEW_SLICE || !mir_types_equal(dst, second) ||
                in->dst_path.proj_count || in->dst_path.root_local == in->dst_local ||
                !base || (base->kind != MIR_TY_VIEW_SLICE && base->kind != MIR_TY_ARRAY) ||
                !mir_types_equal(dst->inner, base->inner) || !in->has_src2_path ||
                takes_unaligned_packed_address(m, fn, &in->src_path) ||
                (mut_borrow && base->kind == MIR_TY_VIEW_SLICE && base->access != MIR_ORIGIN_MUT))
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                             "split_at needs two matching slice bindings and compatible backing storage", NULL);
        }
    } else if (in->op == MIR_OP_SLICE_SUB) {
        const MirType *container = src && src->kind == MIR_TY_VIEW_REF ? src->inner : src;
        const MirType *slice = (in->int_imm & MIR_SLICE_OPTION) && dst && dst->kind == MIR_TY_OPTION
            ? dst->inner : dst;
        MirTypeKind slice_kind = (in->int_imm & MIR_SLICE_ELEMENT) ? MIR_TY_VIEW_REF :
                                 (in->int_imm & MIR_SLICE_STEP) ? MIR_TY_STRIDE : MIR_TY_VIEW_SLICE;
        int dyn_range = (in->int_imm & MIR_SLICE_DYN_RANGE) != 0;
        const MirType *rng_ty = (dyn_range && in->has_src2_path) ? mir_resolve_path_type(m, fn, &in->src2_path) : NULL;
        unsigned operand_count = dyn_range
            ? ((in->int_imm & MIR_SLICE_STEP) != 0)
            : (((in->int_imm & MIR_SLICE_END) != 0) + ((in->int_imm & MIR_SLICE_STEP) != 0));
        if (!slice || slice->kind != slice_kind ||
            !container ||
            (container->kind != MIR_TY_ARRAY && container->kind != MIR_TY_VIEW_SLICE &&
             container->kind != MIR_TY_VEC && container->kind != MIR_TY_RAW_PTR) ||
            !mir_types_equal(slice->inner, container->inner) ||
            takes_unaligned_packed_address(m, fn, &in->src_path) ||
            in->arg_count != operand_count ||
            (dyn_range ? (!rng_ty || rng_ty->kind != MIR_TY_STRUCT || !rng_ty->name || strcmp(rng_ty->name, "$$range") != 0)
                       : ((in->int_imm & MIR_SLICE_START) && !in->has_src2_path)) ||
            ((in->int_imm & MIR_SLICE_OPTION) && (!dst || dst->kind != MIR_TY_OPTION ||
                                                 slice->access != MIR_ORIGIN_READ)) ||
            (in->cast_type && (in->cast_type->kind != MIR_TY_ARRAY ||
                              !mir_types_equal(in->cast_type->inner, slice->inner))))
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                         "slice range must retain its backing element type and have valid endpoint operands", NULL);
        if (mut_borrow && container && container->kind == MIR_TY_VIEW_SLICE && container->access != MIR_ORIGIN_MUT)
            mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                         "cannot create a mutable borrow of an immutable binding or view", NULL);
    } else if (in->op == MIR_OP_SLICE_SORT) {
        const MirType *target = in->has_dst_path ? mir_resolve_path_type(m, fn, &in->dst_path) : NULL;
        if (!target || target->kind != MIR_TY_VIEW_SLICE || target->access != MIR_ORIGIN_MUT ||
            !sequence_scalar(target->inner) || target->is_secret || fn->assurance.is_secret)
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name, "sort needs a writable scalar slice", NULL);
    } else if (in->op == MIR_OP_SLICE_COMPARE || in->op == MIR_OP_SLICE_QUERY) {
        const MirType *rhs = in->has_src2_path ? mir_resolve_path_type(m, fn, &in->src2_path) : NULL;
        int lhs_seq = contiguous_value(src) || (src && src->kind == MIR_TY_STRIDE);
        int rhs_seq = contiguous_value(rhs) || (rhs && rhs->kind == MIR_TY_STRIDE);
        const MirType *element = lhs_seq ? src->inner : NULL;
        int compare = in->op == MIR_OP_SLICE_COMPARE;
        int substring = rhs && rhs->kind == MIR_TY_VIEW_SLICE && src && src->kind == MIR_TY_VIEW_SLICE &&
            element && (element->kind == MIR_TY_U8 || element->kind == MIR_TY_CHAR) &&
            mir_types_equal(element, rhs->inner);
        int result_ok = dst && (compare || in->int_imm == MIR_SLICE_CONTAINS ? dst->kind == MIR_TY_BOOL :
            in->int_imm == MIR_SLICE_COUNT_MATCHES ? dst->kind == MIR_TY_U64 :
            in->int_imm == MIR_SLICE_FIND && dst->kind == MIR_TY_OPTION &&
            dst->inner && dst->inner->kind == MIR_TY_I64);
        int operand_ok = compare ? rhs_seq && mir_types_equal(element, rhs->inner) &&
            in->sub_op >= MIR_CMP_EQ && in->sub_op <= MIR_CMP_GE &&
            (!in->int_imm || (in->sub_op == MIR_CMP_EQ && element && element->kind != MIR_TY_F32 &&
                              element->kind != MIR_TY_F64)) : substring || mir_types_equal(element, rhs);
        if (!sequence_scalar(element) || !operand_ok || !result_ok ||
            (!(compare && in->int_imm) && (fn->assurance.is_secret || (src && src->is_secret) ||
                                          (rhs && rhs->is_secret))))
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                         "invalid scalar slice comparison or query", NULL);
    } else if (in->op == MIR_OP_SLICE_COPY || in->op == MIR_OP_SLICE_FILL) {
        const MirType *target = in->has_dst_path ? mir_resolve_path_type(m, fn, &in->dst_path) : NULL;
        const MirType *element = target && (target->kind == MIR_TY_ARRAY ||
            target->kind == MIR_TY_VIEW_SLICE ||
            (in->op == MIR_OP_SLICE_FILL && target->kind == MIR_TY_STRIDE)) ? target->inner : NULL;
        const MirType *value = src;
        if (in->op == MIR_OP_SLICE_COPY)
            value = src && (src->kind == MIR_TY_ARRAY || src->kind == MIR_TY_VIEW_SLICE ||
                            src->kind == MIR_TY_VEC) ? src->inner : NULL;
        int is_copy = element && mir_type_is_copy(m, element);
        int has_mut = element && type_has_mut_view(m, element, 0);
        int non_copy_ok = in->op == MIR_OP_SLICE_COPY && src &&
            (src->kind == MIR_TY_ARRAY || src->kind == MIR_TY_VEC);
        if (!element || !value || !mir_types_equal(element, value) || has_mut ||
            (!is_copy && !non_copy_ok) ||
            (in->op == MIR_OP_SLICE_FILL &&
             ((target->kind != MIR_TY_VIEW_SLICE && target->kind != MIR_TY_STRIDE) ||
              target->access != MIR_ORIGIN_MUT)) ||
            (in->op == MIR_OP_SLICE_COPY && in->dst_local != MIR_NO_LOCAL &&
             (!dst || dst->kind != MIR_TY_OPTION || !dst->inner || dst->inner->kind != MIR_TY_I64))) {
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                         in->op == MIR_OP_SLICE_FILL
                             ? "range fill needs a Copy element type without mutable borrows"
                             : "range copy needs matching element types without mutable borrows, and non-Copy sources must be owning arrays or vecs",
                         NULL);
        } else if (in->op == MIR_OP_SLICE_COPY && !is_copy && in->has_src_path) {
            if (fn->locals[in->src_path.root_local].is_const ||
                (fn->locals[in->src_path.root_local].is_param &&
                 fn->locals[in->src_path.root_local].param_mode == MIR_MODE_READ) ||
                path_crosses_readonly_view(m, fn, &in->src_path))
                mir_diag_add(diags, MIR_ERR_OWNERSHIP, in->line, fn->name,
                             "cannot move non-Copy elements from an immutable binding or borrowed view", NULL);
            check_cleanup_partial_move(m, fn, &in->src_path, in->line, diags);
        }
    } else if (in->op == MIR_OP_RANGE_GUARD) {
        const MirType *base = src && src->kind == MIR_TY_VIEW_REF ? src->inner : src;
        const MirType *offset = in->has_src2_path ? mir_resolve_path_type(m, fn, &in->src2_path) : NULL;
        int valid = (in->int_imm & MIR_SLICE_UTF8) ? base && base->kind == MIR_TY_VIEW_SLICE &&
            base->inner && base->inner->kind == MIR_TY_U8 && offset && offset->kind == MIR_TY_I64 :
            src && src->kind == MIR_TY_BOOL;
        if (!valid || in->dst_local != MIR_NO_LOCAL || !in->str_imm)
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                         "range guard needs a boolean condition or a str and a byte index", NULL);
    } else if (in->op == MIR_OP_VEC_EDIT) {
        const MirType *vec = in->has_dst_path ? mir_resolve_path_type(m, fn, &in->dst_path) : NULL;
        unsigned kind = (unsigned)in->int_imm & MIR_VEC_EDIT_KIND_MASK;
        unsigned flags = (unsigned)in->int_imm >> MIR_VEC_EDIT_RANGE_SHIFT;
        int dyn_range = (flags & MIR_SLICE_DYN_RANGE) != 0;
        unsigned operands = dyn_range ? 1u :
            (unsigned)(((flags & MIR_SLICE_START) != 0) + ((flags & MIR_SLICE_END) != 0) + ((flags & MIR_SLICE_STEP) != 0));
        const MirType *rng_ty = (dyn_range && in->arg_count == 1) ? mir_resolve_path_type(m, fn, &in->args[0].path) : NULL;
        int dyn_ok = !dyn_range || (rng_ty && rng_ty->kind == MIR_TY_STRUCT && rng_ty->name && !strcmp(rng_ty->name, "$$range"));
        int is_copy = vec && vec->inner && mir_type_is_copy(m, vec->inner);
        int has_mut = vec && vec->inner && type_has_mut_view(m, vec->inner, 0);
        int source_ok = kind == MIR_VEC_DRAIN ? !in->has_src_path :
            vec && src && (kind == MIR_VEC_INSERT ? mir_types_equal(vec->inner, src) :
                (src->kind == MIR_TY_ARRAY || src->kind == MIR_TY_VEC ||
                 (is_copy && src->kind == MIR_TY_VIEW_SLICE)) &&
                mir_types_equal(vec->inner, src->inner));
        if (!vec || vec->kind != MIR_TY_VEC || !vec->inner || has_mut ||
            !source_ok || !dyn_ok || in->arg_count != operands ||
            (kind == MIR_VEC_INSERT && !(flags & MIR_SLICE_START)) ||
            (in->dst_local != MIR_NO_LOCAL &&
             (!dst || dst->kind != MIR_TY_OPTION || !dst->inner || dst->inner->kind != MIR_TY_I64))) {
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                         "vec edit needs matching element types without mutable borrows, and non-Copy extend/splice sources must be owning arrays or vecs",
                         NULL);
        } else if (!is_copy && kind != MIR_VEC_DRAIN && in->has_src_path) {
            if (fn->locals[in->src_path.root_local].is_const ||
                (fn->locals[in->src_path.root_local].is_param &&
                 fn->locals[in->src_path.root_local].param_mode == MIR_MODE_READ) ||
                path_crosses_readonly_view(m, fn, &in->src_path))
                mir_diag_add(diags, MIR_ERR_OWNERSHIP, in->line, fn->name,
                             "cannot move non-Copy elements from an immutable binding or borrowed view", NULL);
            check_cleanup_partial_move(m, fn, &in->src_path, in->line, diags);
        }
        if (vec && (fn->locals[in->dst_path.root_local].is_const ||
            (fn->locals[in->dst_path.root_local].is_param &&
             fn->locals[in->dst_path.root_local].param_mode == MIR_MODE_READ) ||
            path_crosses_readonly_view(m, fn, &in->dst_path)))
            mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                         "cannot edit a vec through an immutable binding or view", NULL);
    } else if (in->op == MIR_OP_SUBVIEW || in->op == MIR_OP_LOAN_READ || in->op == MIR_OP_LOAN_MUT) {
        if (src && takes_unaligned_packed_address(m, fn, &in->src_path))
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                         "packed field cannot supply an aligned pointer", NULL);
        if (in->op == MIR_OP_LOAN_READ && dst && dst->kind == MIR_TY_OPTION) {
            const MirType *ref = dst->inner;
            const MirType *pointee = ref && ref->kind == MIR_TY_VIEW_REF && ref->access == MIR_ORIGIN_READ
                ? ref->inner : NULL;
            int payload = src && src->kind == MIR_TY_OPTION && mir_types_equal(pointee, src->inner);
            int prefix = src && src->kind == MIR_TY_VIEW_SLICE && pointee &&
                pointee->kind == MIR_TY_ARRAY && mir_types_equal(pointee->inner, src->inner);
            const MirType *raw_src = in->has_src2_path ? mir_resolve_path_type(m, fn, &in->src2_path) : NULL;
            int raw_ptr = raw_src && raw_src->kind == MIR_TY_RAW_PTR &&
                raw_src->inner && (raw_src->inner->kind == MIR_TY_U64 || raw_src->inner->kind == MIR_TY_VOID) &&
                pointee != NULL;
            if (!payload && !prefix && !raw_ptr)
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                             "optional read borrow must match its source payload or slice element type", NULL);
            return;
        }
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
        if (dst->kind == MIR_TY_STRIDE && src->kind == MIR_TY_STRIDE)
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
            const MirType *actual = mir_resolve_path_type(m, fn, &in->args[ai].path);
            check_nominal_value_type(fn, payload, actual, in->line, diags);
            check_borrow_value_type(fn, payload, actual, in->line, diags);
        }
    }
    if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT || in->op == MIR_OP_GLOBAL_STORE) &&
        in->has_dst_path && path_crosses_readonly_view(m, fn, &in->dst_path))
        mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                     "cannot write through a read-only view", NULL);
}

static int has_unmodeled_cleanup(const MirModule *m, const MirFunc *root_fn,
                                 const MirFunc *fn, TaintVisited *visited) {
    if (!fn || !taint_visited_add(visited, fn)) return 0;
    for (const MirStruct *s = m->structs; s; s = s->next) {
        if (s->destructor && mir_func_may_drop_struct(m, fn, s)) {
            if (!mir_destructor_verified_for_caller(m, root_fn, s->destructor))
                return 1;
            if (has_unmodeled_cleanup(m, root_fn, s->destructor, visited))
                return 1;
        }
    }
    for (uint32_t b = 0; b < fn->block_count; ++b) {
        for (uint32_t i = 0; i < fn->blocks[b].inst_count; ++i) {
            const MirInst *in = &fn->blocks[b].insts[i];
            if (in->op == MIR_OP_CALL && has_unmodeled_cleanup(m, root_fn, mir_find_func(m, in->callee_name), visited)) return 1;
        }
    }
    return 0;
}

static void check_callback_effect_flow(const MirModule *m, const MirFunc *fn,
                                       const MirType *dst_ty, uint32_t src_eff,
                                       const MirFunc *origin_fn, uint32_t line,
                                       MirDiagList *diags) {
    if (!dst_ty || (dst_ty->kind != MIR_TY_CALLBACK && dst_ty->kind != MIR_TY_BOX_LAMBDA) ||
        !dst_ty->has_effect_bound) return;
    uint32_t eff_cmp = src_eff;
    if ((dst_ty->effect_bound & WKY_EFF_SYNC) != 0 && !fn->assurance.is_no_syscall)
        eff_cmp &= ~WKY_EFF_SYSCALL;
    uint32_t excess = eff_cmp & ~dst_ty->effect_bound;
    if (excess == 0) return;
    char bound_s[160], excess_s[160], trace[1024], msg[1536];
    mir_effect_mask_format(dst_ty->effect_bound, bound_s, sizeof(bound_s));
    mir_effect_mask_format(excess, excess_s, sizeof(excess_s));
    trace[0] = '\0';
    if (origin_fn)
        mir_find_effect_path(m, origin_fn, excess, trace, sizeof(trace));
    snprintf(msg, sizeof(msg),
             "callback expects @effects(%s) but value may perform (%s)%s",
             bound_s, excess_s, trace);
    mir_diag_add(diags, MIR_ERR_HYGIENE, line, fn->name, msg,
                 "pass a function whose effects stay within the callback bound");
}

static void check_callback_effect_bounds(const MirModule *m, const MirFunc *fn,
                                         MirDiagList *diags) {
    if (!m || !fn || fn->is_extern || !fn->local_count || !fn->block_count) return;
    int any_cb = (fn->ret_type && fn->ret_type->kind == MIR_TY_CALLBACK && fn->ret_type->has_effect_bound);
    for (uint32_t i = 0; !any_cb && i < fn->local_count; ++i)
        if (fn->locals[i].type && fn->locals[i].type->kind == MIR_TY_CALLBACK) any_cb = 1;
    if (!any_cb) {
        for (uint32_t bi = 0; !any_cb && bi < fn->block_count; ++bi) {
            const MirBlock *blk = &fn->blocks[bi];
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                if ((in->op == MIR_OP_CALL || in->op == MIR_OP_TASK_SPAWN) && in->callee_name) {
                    const MirFunc *c = mir_find_func(m, in->callee_name);
                    for (uint32_t ai = 0; c && ai < c->param_count; ++ai)
                        if (c->params[ai].type && c->params[ai].type->kind == MIR_TY_CALLBACK &&
                            c->params[ai].type->has_effect_bound) { any_cb = 1; break; }
                }
                if (any_cb) break;
            }
        }
    }
    if (!any_cb) return;

    uint32_t lc = fn->local_count;
    uint32_t *eff = calloc(lc, sizeof(*eff));
    const MirFunc **orig = calloc(lc, sizeof(*orig));
    if (!eff || !orig) { free(eff); free(orig); return; }

    for (uint32_t i = 0; i < lc; ++i) {
        if (fn->locals[i].is_param && fn->locals[i].type &&
            fn->locals[i].type->kind == MIR_TY_CALLBACK) {
            eff[i] = fn->locals[i].type->has_effect_bound
                         ? fn->locals[i].type->effect_bound : WKY_EFF_ALL;
        }
    }
    for (int pass = 0; pass < 8; ++pass) {
        int changed = 0;
        for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
            const MirBlock *blk = &fn->blocks[bi];
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                if (in->op == MIR_OP_FUNC_ADDR && in->dst_local < lc) {
                    const MirFunc *callee = in->callee_name ? mir_find_func(m, in->callee_name) : NULL;
                    uint32_t ce = callee ? mir_func_effect_mask(m, callee) : WKY_EFF_ALL;
                    if ((ce & ~eff[in->dst_local]) != 0 || (callee && !orig[in->dst_local])) {
                        eff[in->dst_local] |= ce;
                        if (callee) orig[in->dst_local] = callee;
                        changed = 1;
                    }
                } else if ((in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE || in->op == MIR_OP_LOAD) &&
                           in->dst_local < lc && in->has_src_path &&
                           fn->locals[in->dst_local].type &&
                           fn->locals[in->dst_local].type->kind == MIR_TY_CALLBACK) {
                    uint32_t se = WKY_EFF_ALL;
                    const MirFunc *so = NULL;
                    if (in->src_path.proj_count == 0 && in->src_path.root_local < lc) {
                        se = eff[in->src_path.root_local];
                        so = orig[in->src_path.root_local];
                    } else {
                        const MirType *st = mir_resolve_path_type(m, fn, &in->src_path);
                        if (st && st->kind == MIR_TY_CALLBACK && st->has_effect_bound)
                            se = st->effect_bound;
                    }
                    int grew = (se & ~eff[in->dst_local]) != 0;
                    if (grew || (so && !orig[in->dst_local])) {
                        eff[in->dst_local] |= se;
                        if (so && (grew || !orig[in->dst_local])) orig[in->dst_local] = so;
                        changed = 1;
                    }
                } else if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                           in->has_dst_path && in->dst_path.proj_count == 0 &&
                           in->dst_path.root_local < lc && in->has_src_path &&
                           fn->locals[in->dst_path.root_local].type &&
                           fn->locals[in->dst_path.root_local].type->kind == MIR_TY_CALLBACK) {
                    uint32_t dl = in->dst_path.root_local;
                    uint32_t se = WKY_EFF_ALL;
                    const MirFunc *so = NULL;
                    if (in->src_path.proj_count == 0 && in->src_path.root_local < lc) {
                        se = eff[in->src_path.root_local];
                        so = orig[in->src_path.root_local];
                    } else {
                        const MirType *st = mir_resolve_path_type(m, fn, &in->src_path);
                        if (st && st->kind == MIR_TY_CALLBACK && st->has_effect_bound)
                            se = st->effect_bound;
                    }
                    int grew = (se & ~eff[dl]) != 0;
                    if (grew || (so && !orig[dl])) {
                        eff[dl] |= se;
                        if (so && (grew || !orig[dl])) orig[dl] = so;
                        changed = 1;
                    }
                }
            }
        }
        if (!changed) break;
    }

    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT || in->op == MIR_OP_GLOBAL_STORE) &&
                in->has_dst_path && in->has_src_path) {
                const MirType *dt = mir_resolve_path_type(m, fn, &in->dst_path);
                if (dt && dt->kind == MIR_TY_CALLBACK && dt->has_effect_bound) {
                    uint32_t se = WKY_EFF_ALL;
                    const MirFunc *so = NULL;
                    if (in->src_path.proj_count == 0 && in->src_path.root_local < lc) {
                        se = eff[in->src_path.root_local];
                        so = orig[in->src_path.root_local];
                    } else {
                        const MirType *st = mir_resolve_path_type(m, fn, &in->src_path);
                        if (st && st->kind == MIR_TY_CALLBACK && st->has_effect_bound)
                            se = st->effect_bound;
                    }
                    check_callback_effect_flow(m, fn, dt, se, so, in->line, diags);
                }
            } else if ((in->op == MIR_OP_CALL || in->op == MIR_OP_TASK_SPAWN) && in->callee_name) {
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                for (uint32_t ai = 0; callee && ai < callee->param_count && ai < in->arg_count; ++ai) {
                    const MirType *pt = callee->params[ai].type;
                    if (!pt || pt->kind != MIR_TY_CALLBACK || !pt->has_effect_bound) continue;
                    const MirPath *ap = &in->args[ai].path;
                    uint32_t se = WKY_EFF_ALL;
                    const MirFunc *so = NULL;
                    if (ap->proj_count == 0 && ap->root_local < lc) {
                        se = eff[ap->root_local];
                        so = orig[ap->root_local];
                    } else {
                        const MirType *st = mir_resolve_path_type(m, fn, ap);
                        if (st && st->kind == MIR_TY_CALLBACK && st->has_effect_bound)
                            se = st->effect_bound;
                    }
                    check_callback_effect_flow(m, fn, pt, se, so, in->line, diags);
                }
            }
        }
        if (blk->term.kind == MIR_TERM_RET && blk->term.has_ret_path &&
            fn->ret_type && fn->ret_type->kind == MIR_TY_CALLBACK && fn->ret_type->has_effect_bound) {
            const MirPath *rp = &blk->term.ret_path;
            uint32_t se = WKY_EFF_ALL;
            const MirFunc *so = NULL;
            if (rp->proj_count == 0 && rp->root_local < lc) {
                se = eff[rp->root_local];
                so = orig[rp->root_local];
            }
            check_callback_effect_flow(m, fn, fn->ret_type, se, so, blk->term.line, diags);
        }
    }
    free(eff);
    free(orig);
}

static int math_fn_type_admissible(const MirModule *m, const MirType *t, int depth) {
    if (!t || depth > 16) return 0;
    if (t->access == MIR_ORIGIN_MUT) return 0;
    switch (t->kind) {
    case MIR_TY_VOID:
    case MIR_TY_BOOL:
    case MIR_TY_CHAR:
    case MIR_TY_I8: case MIR_TY_I16: case MIR_TY_I32: case MIR_TY_I64: case MIR_TY_I128:
    case MIR_TY_U8: case MIR_TY_U16: case MIR_TY_U32: case MIR_TY_U64: case MIR_TY_U128:
    case MIR_TY_F16: case MIR_TY_BF16: case MIR_TY_F32: case MIR_TY_F64:
        return 1;
    case MIR_TY_ARRAY:
    case MIR_TY_VIEW_SLICE:
    case MIR_TY_VIEW_REF:
    case MIR_TY_OPTION:
        return t->inner ? math_fn_type_admissible(m, t->inner, depth + 1) : 0;
    case MIR_TY_RESULT:
        return t->inner && t->error &&
               math_fn_type_admissible(m, t->inner, depth + 1) &&
               math_fn_type_admissible(m, t->error, depth + 1);
    case MIR_TY_STRUCT: {
        const MirStruct *st = t->name ? mir_find_struct(m, t->name) : NULL;
        if (!st || st->is_opaque || st->is_c_union || st->is_lambda || st->destructor) return 0;
        for (uint32_t i = 0; i < st->field_count; ++i)
            if (!math_fn_type_admissible(m, st->fields[i].type, depth + 1)) return 0;
        return 1;
    }
    case MIR_TY_ENUM: {
        const MirEnum *en = t->name ? mir_find_enum(m, t->name) : NULL;
        if (!en) return 0;
        for (uint32_t vi = 0; vi < en->variant_count; ++vi)
            for (uint32_t pi = 0; pi < en->variants[vi].payload_count; ++pi)
                if (!math_fn_type_admissible(m, en->variants[vi].payload_types[pi], depth + 1)) return 0;
        return 1;
    }
    default:
        /* Reject math_int, seq, vec, owner, shared, atomic, mutex, chan, raw ptr, tensor, box_lambda. */
        return 0;
    }
}

static int check_structure(const MirModule *m, const MirFunc *fn, MirDiagList *diags) {
    uint32_t before = diags ? diags->count : 0;
    check_c_signature(m, fn, diags);
    if (fn->is_inline && fn->is_cold) {
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                     "@inline and @cold cannot be combined on the same function",
                     "choose either @inline to force inlining or @cold to keep it out of line");
    }
    if (fn->is_inline) {
        int self_rec = 0;
        for (uint32_t b = 0; b < fn->block_count && !self_rec; ++b) {
            for (uint32_t i = 0; i < fn->blocks[b].inst_count; ++i) {
                const MirInst *in = &fn->blocks[b].insts[i];
                if (in->op == MIR_OP_CALL && in->callee_name &&
                    !strcmp(in->callee_name, fn->name)) {
                    self_rec = 1;
                    break;
                }
            }
        }
        if (self_rec) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "@inline function cannot be directly recursive",
                         "remove @inline or move recursion into a non-@inline helper");
        }
    }
    if (m->strict_cert || fn->requires_expr || fn->ensures_expr || fn->assurance.is_boundary || fn->assurance.is_secret ||
        fn->assurance.is_no_abort || fn->assurance.is_total || fn->assurance.is_noalloc || fn->is_pure) {
        const MirStruct *s = m->structs;
        while (s && !s->destructor) s = s->next;
        if (s) {
            TaintVisited visited = { .cap = 256 };
            visited.items = visited.inline_buf;
            if (has_unmodeled_cleanup(m, fn, fn, &visited))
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
                         "use fallible allocation returning fault<Oom>");
        }
        if (fn->assurance.is_boundary && fn->assurance.has_unsafe) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "@boundary cannot be marked unsafe under --strict-cert", NULL);
        }
    }
    /* Transitive @effects check: @boundary and explicit @effects(...) cannot call helpers with undeclared effects. */
    if (fn->assurance.is_boundary || fn->assurance.has_explicit_effects) {
        uint32_t teff = mir_func_effect_mask(m, fn);
        uint32_t eff_cmp = teff;
        if ((fn->assurance.effect_mask & WKY_EFF_SYNC) != 0 && !fn->assurance.is_no_syscall)
            eff_cmp &= ~WKY_EFF_SYSCALL;
        uint32_t undecl = eff_cmp & ~fn->assurance.effect_mask;
        if (undecl != 0) {
            char decl_s[160], actual_s[160], trace[1024], msg[1536];
            mir_effect_mask_format(fn->assurance.effect_mask, decl_s, sizeof(decl_s));
            mir_effect_mask_format(undecl, actual_s, sizeof(actual_s));
            mir_find_effect_path(m, fn, undecl, trace, sizeof(trace));
            snprintf(msg, sizeof(msg),
                     "%s `%s` declares @effects(%s) but transitively performs undeclared effects (%s)%s",
                     fn->assurance.is_boundary ? "@boundary" : "function",
                     fn->name ? fn->name : "?",
                     decl_s, actual_s, trace);
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name, msg,
                         "declare the required effects or remove the effectful call");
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
    int defer_vec_edit = m->verify_contracts && !fn->assurance.is_fallible_alloc &&
                         (fn->assurance.is_no_abort || m->verify_all);
    if (require_fallible_alloc && mir_func_has_trapping_alloc_ex(m, fn, defer_vec_edit)) {
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                     "trapping `own(n)` / `heap(n)` / `vec_push` / `shared` allocation or unchecked `vec_reserve` is forbidden under @fallible_alloc/@no_abort/--verify-all (directly or transitively)",
                     "use `try_own(n)` / `try_heap(n)` or `bool ok = vec_try_reserve(v, n);`, or opt out with @abort_on_oom");
    }
    /* Transitive @noalloc enforcement: direct or transitive heap allocation is strictly forbidden. */
    if (fn->assurance.has_lemma_version &&
        !fn->assurance.is_proof_fn && !fn->assurance.is_spec_fn && !fn->assurance.is_lemma) {
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                     "`@lemma_version` is only permitted on `proof fn`, `spec fn`, or `@lemma` declarations",
                     "mark the declaration as `proof fn`, `spec fn`, or `@lemma`");
    }
    if (m->is_proof_only &&
        !fn->assurance.is_proof_fn && !fn->assurance.is_spec_fn) {
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                     "`@proof_only` module forbids executable/extern runtime functions",
                     "convert to `proof fn` / `spec fn` or move into a runtime module");
    }
    if (!fn->assurance.is_spec_fn && !fn->assurance.is_proof_fn) {
        if (fn->ret_type && fn->ret_type->kind == MIR_TY_SEQ)
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "ghost type `seq<T>` is only allowed in `spec fn`, `proof fn`, or contract expressions",
                         "use a slice `[]T` or fixed array `[N]T` in runtime code");
        for (uint32_t pi = 0; pi < fn->param_count; ++pi)
            if (fn->params[pi].type && fn->params[pi].type->kind == MIR_TY_SEQ)
                mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                             "ghost type `seq<T>` is only allowed in `spec fn`, `proof fn`, or contract expressions",
                             "use a slice `[]T` or fixed array `[N]T` in runtime code");
        for (uint32_t li = 0; li < fn->local_count; ++li)
            if (fn->locals[li].type && fn->locals[li].type->kind == MIR_TY_SEQ)
                mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                             "ghost type `seq<T>` is only allowed in `spec fn`, `proof fn`, or contract expressions",
                             "use a slice `[]T` or fixed array `[N]T` in runtime code");
    }
    if (fn->assurance.is_math_fn) {
        if (fn->assurance.has_unsafe) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "`math fn` forbids `unsafe`", NULL);
        }
        if (fn->assurance.is_draft) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "`math fn` cannot be marked `@draft`", NULL);
        }
        if (!fn->ret_type || fn->ret_type->kind == MIR_TY_VOID ||
            !math_fn_type_admissible(m, fn->ret_type, 0)) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "`math fn` return type must be an immutable value type (no void, math_int, seq, vec, owner, shared, atomic, mutex, raw ptr, or closure)",
                         "return a scalar, value struct, enum, option, result, fixed array, or immutable slice");
        }
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT ||
                fn->params[pi].mode == MIR_MODE_TAKE) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                             "`math fn` parameters must be immutable (forbids mut/out/take)", NULL);
            }
            if (!math_fn_type_admissible(m, fn->params[pi].type, 0)) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                             "`math fn` parameter type must be an immutable value or read-only slice/ref",
                             "avoid mut views, math_int, vec, owner, shared, atomic, mutex, raw pointers, tensors, or closures");
            }
        }
        uint32_t mf_eff = mir_func_effect_mask(m, fn);
        if (mf_eff != 0) {
            char eff_s[160], trace[1024], msg[1280];
            mir_effect_mask_format(mf_eff, eff_s, sizeof(eff_s));
            mir_find_effect_path(m, fn, mf_eff, trace, sizeof(trace));
            snprintf(msg, sizeof(msg),
                     "`math fn` must be pure and deterministic, but performs (%s)%s",
                     eff_s, trace);
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name, msg,
                         "remove side effects, allocation, I/O, globals, locks, atomics, or effectful calls");
        }
        if (mir_func_has_global_access(m, fn)) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "`math fn` cannot read or mutate module globals", NULL);
        }
        for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
            for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
                const MirInst *in = &fn->blocks[bi].insts[ii];
                if (in->op == MIR_OP_CALL && in->callee_name) {
                    const MirFunc *cf = mir_find_func(m, in->callee_name);
                    if (!cf || !cf->assurance.is_math_fn || cf->is_extern) {
                        char msg[256];
                        snprintf(msg, sizeof(msg),
                                 "`math fn` can only call other `math fn` definitions (rejected call to '%s')",
                                 in->callee_name);
                        mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name, msg,
                                     "declare the helper as `math fn` so both execution and logic share its checked definition");
                    }
                } else if (in->op == MIR_OP_CALL_INDIRECT || in->op == MIR_OP_BOX_LAMBDA_CALL ||
                           in->op == MIR_OP_BOX_LAMBDA_NEW ||
                           in->op == MIR_OP_ALLOC || in->op == MIR_OP_VEC_NEW ||
                           in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE ||
                           in->op == MIR_OP_GLOBAL_STORE ||
                           in->op == MIR_OP_ATOMIC_LOAD || in->op == MIR_OP_ATOMIC_STORE ||
                           in->op == MIR_OP_ATOMIC_CAS || in->op == MIR_OP_ATOMIC_RMW ||
                           in->op == MIR_OP_ATOMIC_FENCE || in->op == MIR_OP_ATOMIC_WAIT ||
                           in->op == MIR_OP_ATOMIC_NOTIFY || in->op == MIR_OP_LOCK_ACQUIRE ||
                           in->op == MIR_OP_LOCK_RELEASE || in->op == MIR_OP_TASK_SCOPE_BEGIN ||
                           in->op == MIR_OP_TASK_SPAWN || in->op == MIR_OP_TASK_SCOPE_JOIN ||
                           in->op == MIR_OP_CHAN_RECV ||
                           in->op == MIR_OP_SEND) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "`math fn` forbids indirect calls, closures, inline asm, globals, allocation, and concurrency operations",
                                 "use only pure, deterministic expressions and calls to other `math fn` functions");
                }
            }
        }
    }
    if (fn->assurance.is_spec_fn || fn->assurance.is_proof_fn) {
        if (fn->assurance.has_unsafe) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "`spec fn` / `proof fn` forbids `unsafe`", NULL);
        }
        uint32_t sp_eff = mir_func_effect_mask(m, fn);
        if (sp_eff != 0) {
            char eff_s[160], trace[1024], msg[1280];
            mir_effect_mask_format(sp_eff, eff_s, sizeof(eff_s));
            mir_find_effect_path(m, fn, sp_eff, trace, sizeof(trace));
            snprintf(msg, sizeof(msg),
                     "`spec fn` / `proof fn` must be pure, but performs (%s)%s",
                     eff_s, trace);
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name, msg,
                         "remove side effects, heap allocations, global accesses, or effectful calls");
        }
        if (mir_func_has_global_access(m, fn)) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name,
                         "`spec fn` / `proof fn` cannot read or mutate module globals", NULL);
        }
    }
    if (fn->assurance.is_noalloc && (mir_func_effect_mask(m, fn) & WKY_EFF_ALLOC) != 0) {
        char trace[1024], msg[1280];
        mir_find_effect_path(m, fn, WKY_EFF_ALLOC, trace, sizeof(trace));
        snprintf(msg, sizeof(msg), "`%s` is @noalloc, but allocates%s",
                 fn->name ? fn->name : "?", trace);
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name, msg,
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
    if (fn->is_pure && !fn->assurance.is_boundary) {
        uint32_t peff = mir_func_effect_mask(m, fn) & ~WKY_EFF_ALLOC;
        if (peff != 0) {
            char eff_s[160], trace[1024], msg[1280];
            mir_effect_mask_format(peff, eff_s, sizeof(eff_s));
            mir_find_effect_path(m, fn, peff, trace, sizeof(trace));
            snprintf(msg, sizeof(msg),
                     "`pure` function `%s` performs forbidden effects (%s)%s",
                     fn->name ? fn->name : "?", eff_s, trace);
            mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name, msg, NULL);
        }
    }
    if ((fn->is_pure || (fn->assurance.has_explicit_effects && fn->assurance.is_pure)) &&
        mir_func_has_mutable_global_access(m, fn)) {
        char trace[1024], msg[1280];
        mir_find_effect_path(m, fn, WKY_EFF_GLOBAL, trace, sizeof(trace));
        snprintf(msg, sizeof(msg),
                 "`pure` function `%s` cannot read or mutate mutable module globals (directly or transitively)%s",
                 fn->name ? fn->name : "?", trace);
        mir_diag_add(diags, MIR_ERR_HYGIENE, fn->line, fn->name, msg,
                     "pass data as parameters or declare the global `const`");
    }
    for (uint32_t i = 0; i < fn->from_dep_count; ++i) {
        uint32_t pi = fn->from_deps[i].param_index;
        if (pi >= fn->param_count) {
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, fn->line, fn->name,
                         "`from(...)` references out-of-range parameter index", NULL);
        } else if (mir_ret_has_mut_view_bm(m, fn->ret_type, 0) &&
                   !mir_param_allows_mut_ret(&fn->params[pi])) {
            mir_diag_add(diags, MIR_ERR_ORIGIN_BOUNDARY, fn->line, fn->name,
                         "mutable returned view `from(...)` requires a `mut` parameter",
                         "mark the source parameter `mut`");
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
    if (!fn->is_extern && fn->block_count == 0 && !(fn->assurance.is_spec_fn && fn->spec_body_expr)) {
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
                         "vec<mut Elem> is forbidden; `view` containers are strictly read-only",
                         "store indices or use `with (mut v[i] as e)` / `v.pair(i, j)`");
        } else if (lt->kind == MIR_TY_HEAP && lt->inner && !mir_type_is_copy(m, lt->inner)) {
            mir_diag_add(diags, MIR_ERR_OWNERSHIP, (uint32_t)fn->locals[i].decl_line, fn->name,
                         "heap<T> is strictly for boxing plain copyable values; use `unique struct` for owned aggregates",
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
                 in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE ||
                 (in->op == MIR_OP_VEC_EDIT && (in->int_imm & MIR_VEC_EDIT_KIND_MASK) != MIR_VEC_DRAIN))) {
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
            if (in->op == MIR_OP_SLICE_COPY && in->has_dst_path) {
                const MirType *target = mir_resolve_path_type(m, fn, &in->dst_path);
                if (target && target->kind == MIR_TY_VIEW_SLICE) {
                    const MirInst *range = ii ? &blk->insts[ii - 1] : NULL;
                    if (!range || range->op != MIR_OP_SLICE_SUB || !(range->int_imm & MIR_SLICE_WRITE_TARGET) ||
                        range->dst_local != in->dst_path.root_local || in->dst_path.proj_count ||
                        in->arg_count != 1 || !mir_path_equal(&range->src_path, &in->args[0].path))
                        mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                                     "slice copy destination must be a checked writable range", NULL);
                }
            }
            if (in->op == MIR_OP_LOAD && in->has_src_path) {
                const MirType *st = mir_resolve_path_type(m, fn, &in->src_path);
                if (st && st->kind == MIR_TY_ATOMIC) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "non-atomic read of atomic<T> is forbidden",
                                 "use `.load([memory_order])`");
                } else if (mir_type_contains_owner(m, st)) {
                    mir_diag_add(diags, MIR_ERR_OWNERSHIP, in->line, fn->name,
                                 "cannot copy an owning value; use move to transfer ownership", NULL);
                }
            }
            if (in->op == MIR_OP_COPY && in->has_src_path) {
                const MirType *st = mir_resolve_path_type(m, fn, &in->src_path);
                if (st && st->kind == MIR_TY_ATOMIC) {
                    mir_diag_add(diags, MIR_ERR_OWNERSHIP, in->line, fn->name,
                                 "atomic<T> is non-copyable; borrow it by shared reference or move it explicitly", NULL);
                }
            }
            if (in->op == MIR_OP_STORE && in->has_dst_path) {
                const MirType *dt = mir_resolve_path_type(m, fn, &in->dst_path);
                if (dt && dt->kind == MIR_TY_ATOMIC) {
                    int is_init = (in->int_imm == 1 &&
                                   in->dst_path.root_local < fn->local_count &&
                                   fn->locals[in->dst_path.root_local].is_temp);
                    if (!is_init) {
                        mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                     "non-atomic write to atomic<T> is forbidden",
                                     "use `.store(value[, memory_order])` or `atomic_new(value)`");
                    }
                }
            }
            if (in->op == MIR_OP_ATOMIC_LOAD || in->op == MIR_OP_ATOMIC_WAIT) {
                if (in->mem_order == WKY_ORD_RELEASE || in->mem_order == WKY_ORD_ACQ_REL) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 in->op == MIR_OP_ATOMIC_WAIT
                                     ? "atomic.wait forbids release/acq_rel memory ordering"
                                     : "atomic.load forbids release/acq_rel memory ordering",
                                 "use relaxed, acquire, or seq_cst");
                }
            } else if (in->op == MIR_OP_ATOMIC_STORE) {
                if (in->mem_order == WKY_ORD_ACQUIRE || in->mem_order == WKY_ORD_ACQ_REL) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "atomic.store forbids acquire/acq_rel memory ordering",
                                 "use relaxed, release, or seq_cst");
                }
            } else if (in->op == MIR_OP_ATOMIC_FENCE) {
                if (in->mem_order == WKY_ORD_RELAXED) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "atomic_fence forbids relaxed memory ordering",
                                 "use acquire, release, acq_rel, or seq_cst");
                }
            } else if (in->op == MIR_OP_ATOMIC_CAS && in->atomic_from_typed) {
                WkyMemOrder s = in->mem_order, f = in->fail_order;
                int bad = (f == WKY_ORD_RELEASE || f == WKY_ORD_ACQ_REL) ||
                          (s == WKY_ORD_RELAXED && f != WKY_ORD_RELAXED) ||
                          (s == WKY_ORD_RELEASE && f != WKY_ORD_RELAXED) ||
                          (s == WKY_ORD_ACQUIRE && f != WKY_ORD_RELAXED && f != WKY_ORD_ACQUIRE) ||
                          (s == WKY_ORD_ACQ_REL && f != WKY_ORD_RELAXED && f != WKY_ORD_ACQUIRE);
                if (bad) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                                 "invalid compare_exchange failure memory ordering (cannot be release/acq_rel or stronger than success ordering)",
                                 "use relaxed, acquire (when success >= acquire), or seq_cst (when success == seq_cst)");
                }
            }
            if (in->has_src_path &&
                (in->op == MIR_OP_LOAD || in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE || in->op == MIR_OP_FIELD_MOVE ||
                 in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT || in->op == MIR_OP_GLOBAL_STORE)) {
                const MirType *dst = in->has_dst_path ? mir_resolve_path_type(m, fn, &in->dst_path) :
                    in->dst_local < fn->local_count ? fn->locals[in->dst_local].type : NULL;
                const MirType *src = mir_resolve_path_type(m, fn, &in->src_path);
                int is_atomic_init = (in->op == MIR_OP_STORE && in->int_imm == 1 &&
                                      dst && dst->kind == MIR_TY_ATOMIC && src &&
                                      in->dst_path.proj_count == 0 &&
                                      in->dst_path.root_local < fn->local_count &&
                                      fn->locals[in->dst_path.root_local].is_temp &&
                                      mir_types_equal(dst->inner, src));
                if (!is_atomic_init) {
                    check_nominal_value_type(fn, dst, src, in->line, diags);
                    check_borrow_value_type(fn, dst, src, in->line, diags);
                }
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
            if ((in->op == MIR_OP_CALL || in->op == MIR_OP_TASK_SPAWN) && in->callee_name) {
                const MirFunc *callee = mir_find_func(m, in->callee_name);
                for (uint32_t ai = 0; callee && ai < callee->param_count && ai < in->arg_count; ++ai) {
                    const MirType *actual = mir_resolve_path_type(m, fn, &in->args[ai].path);
                    if (actual && (actual->kind == MIR_TY_SHARED || actual->kind == MIR_TY_ATOMIC_SHARED) &&
                        (in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT)) {
                        mir_diag_add(diags, MIR_ERR_EXCLUSIVITY, in->line, fn->name,
                                     "shared<T>/atomic_shared<T> is strictly immutable; cannot pass as `mut`/`out`",
                                     NULL);
                    } else if (!ffi_pointer_argument(callee, callee->params[ai].type, actual)) {
                        check_nominal_value_type(fn, callee->params[ai].type, actual, in->line, diags);
                    }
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
                                 "non-scalar cast (e.g., view/slice/shared/struct to integer) is forbidden outside `unsafe`",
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
            /* Effect bounds on box_lambda<...> construction */
            if (in->op == MIR_OP_BOX_LAMBDA_NEW && in->has_src_path && in->dst_local < fn->local_count) {
                const MirType *dt = fn->locals[in->dst_local].type;
                if (dt && dt->kind == MIR_TY_BOX_LAMBDA && dt->has_effect_bound) {
                    const MirType *st = mir_resolve_path_type(m, fn, &in->src_path);
                    const MirFunc *target_fn = NULL;
                    if (in->int_imm == 0 && in->aux_name) {
                        target_fn = mir_find_func(m, in->aux_name);
                    } else if (st && st->kind == MIR_TY_STRUCT) {
                        const MirStruct *ls = mir_find_struct(m, st->name);
                        if (ls && ls->lambda_call_fn) target_fn = mir_find_func(m, ls->lambda_call_fn);
                    }
                    uint32_t se = target_fn ? mir_func_effect_mask(m, target_fn) : WKY_EFF_ALL;
                    check_callback_effect_flow(m, fn, dt, se, target_fn, in->line, diags);
                }
            }
            /* Hygiene: ghost expressions must be pure/erasable (no calls except verified `proof fn` lemmas,
             * no allocs, globals, sends, or sync). */
            int is_ghost_proof_call = (in->is_ghost && in->op == MIR_OP_CALL && in->callee_name &&
                                       mir_find_func(m, in->callee_name) &&
                                       mir_find_func(m, in->callee_name)->assurance.is_proof_fn);
            if (in->is_ghost && !is_ghost_proof_call &&
                (in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT ||
                 in->op == MIR_OP_BOX_LAMBDA_NEW || in->op == MIR_OP_BOX_LAMBDA_CALL ||
                 in->op == MIR_OP_GLOBAL_STORE || in->op == MIR_OP_SEND ||
                 in->op == MIR_OP_ALLOC || in->op == MIR_OP_VEC_NEW ||
                 in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE ||
                 in->op == MIR_OP_LOCK_ACQUIRE || in->op == MIR_OP_LOCK_RELEASE ||
                 in->op == MIR_OP_ATOMIC_STORE || in->op == MIR_OP_ATOMIC_CAS ||
                 in->op == MIR_OP_ATOMIC_RMW || in->op == MIR_OP_ATOMIC_FENCE ||
                 in->op == MIR_OP_ATOMIC_WAIT || in->op == MIR_OP_ATOMIC_NOTIFY ||
                 in->op == MIR_OP_TASK_SCOPE_BEGIN || in->op == MIR_OP_TASK_SPAWN ||
                 in->op == MIR_OP_TASK_SCOPE_JOIN || in->op == MIR_OP_CANCEL_CHECK ||
                 in->op == MIR_OP_REQUEST_CANCEL || in->op == MIR_OP_CHAN_RECV ||
                 in->op == MIR_OP_FREEZE)) {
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
                             "fault<K> cannot be forged outside the trusted runtime micro-shim", NULL);
            }
            /* Hygiene: @effects(pure) cannot perform sends, locks, atomics, or global stores. */
            if (fn->assurance.is_pure &&
                (in->op == MIR_OP_SEND || in->op == MIR_OP_GLOBAL_STORE ||
                 in->op == MIR_OP_LOCK_ACQUIRE || in->op == MIR_OP_LOCK_RELEASE ||
                 in->op == MIR_OP_ATOMIC_LOAD || in->op == MIR_OP_ATOMIC_STORE ||
                 in->op == MIR_OP_ATOMIC_CAS || in->op == MIR_OP_ATOMIC_RMW ||
                 in->op == MIR_OP_ATOMIC_FENCE || in->op == MIR_OP_ATOMIC_WAIT ||
                 in->op == MIR_OP_ATOMIC_NOTIFY || in->op == MIR_OP_TASK_SCOPE_BEGIN ||
                 in->op == MIR_OP_TASK_SPAWN || in->op == MIR_OP_TASK_SCOPE_JOIN ||
                 in->op == MIR_OP_CANCEL_CHECK || in->op == MIR_OP_REQUEST_CANCEL ||
                 in->op == MIR_OP_CHAN_RECV)) {
                mir_diag_add(diags, MIR_ERR_HYGIENE, in->line, fn->name,
                             "`@pure` function cannot perform thread sends, locks, atomics, or global writes",
                             "declare @effects(sync) on concurrent boundaries");
            }
            /* Hygiene: @fallible_alloc/@no_abort/--verify-all reject trapping own/heap/shared/vec_push allocations. */
            if ((fn->assurance.is_fallible_alloc || fn->assurance.is_no_abort || m->verify_all) &&
                !fn->assurance.is_abort_on_oom) {
                if (in->op == MIR_OP_VEC_PUSH &&
                    (fn->assurance.is_fallible_alloc || !m->verify_contracts)) {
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
                                 "`return err(...)` is only allowed in functions returning result<T, E>, fault<K>, or i32 status",
                                 "do not forge err(...) to bypass contracts on non-error return types");
                }
            }
            if (t->has_ret_path) {
                check_path_bounds(m, fn, &t->ret_path, t->line, "ret_path", diags);
                check_cleanup_partial_move(m, fn, &t->ret_path, t->line, diags);
                const MirType *ret = mir_resolve_path_type(m, fn, &t->ret_path);
                const MirType *expected = fn->ret_type;
                if (expected && expected->kind == MIR_TY_RESULT && ret && ret->kind != MIR_TY_RESULT)
                    expected = t->kind == MIR_TERM_FAULT_RET ? expected->error : expected->inner;
                check_nominal_value_type(fn, expected, ret, t->line, diags);
                check_borrow_value_type(fn, expected, ret, t->line, diags);
                if (t->kind == MIR_TERM_RET && t->ret_path.root_local < fn->local_count &&
                    fn->locals[t->ret_path.root_local].is_ghost &&
                    fn->ret_type && fn->ret_type->kind != MIR_TY_MATH_INT &&
                    fn->ret_type->kind != MIR_TY_MATH_REAL) {
                    mir_diag_add(diags, MIR_ERR_HYGIENE, t->line, fn->name,
                                 "ghost value cannot be returned as a runtime value", NULL);
                }
            } else if (fn->ret_type && fn->ret_type->kind != MIR_TY_VOID) {
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, t->line, fn->name,
                             fn->ret_type->kind == MIR_TY_RESULT || fn->ret_type->kind == MIR_TY_OPTION
                                 ? "fallible function must return a value"
                                 : "non-void function must return a value", NULL);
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
    check_callback_effect_bounds(m, fn, diags);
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
    int ok_simd = mir_verify_simd_func((MirModule *)m, (MirFunc *)fn, diags);
    if (diags && fn->file) {
        for (MirDiagnostic *d = prev_tail ? prev_tail->next : diags->head; d; d = d->next)
            if (!d->file) d->file = fn->file;
    }
    return ok_own && ok_org && ok_simd;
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
            if (s->fields[i].type && s->fields[i].type->kind == MIR_TY_ATOMIC &&
                !mir_type_is_atomic_value(s->fields[i].type->inner)) {
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, s->fields[i].line, s->name,
                             "atomic<T> only supports bool, i8..i64, u8..u64, and raw pointer types", NULL);
            }
            check_cleanup_storage(m, s->fields[i].type, s->fields[i].line, s->name, diags);
            if ((s->is_c_layout || s->is_c_union) && mir_type_has_destructor(m, s->fields[i].type))
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, s->fields[i].line, s->name,
                             "foreign layout cannot contain a Whisky destructor", NULL);
        }
    }
    for (const MirEnum *e = m->enums; e; e = e->next) {
        if (e->type_param_count > 0) continue;
        for (uint32_t i = 0; i < e->variant_count; ++i)
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j) {
                check_type_defined(m, e->variants[i].payload_types[j], e->line, e->name, diags, 0);
                check_cleanup_storage(m, e->variants[i].payload_types[j], e->line, e->name, diags);
            }
    }
    for (const MirGlobal *g = m->globals; g; g = g->next) {
        if (m->is_proof_only) {
            mir_diag_add(diags, MIR_ERR_HYGIENE, g->line, g->name,
                         "`@proof_only` module forbids module globals so the module remains 100% erasable",
                         "remove module globals or move them into a runtime module");
        }
        check_type_defined(m, g->type, g->line, g->name, diags, 0);
        check_cleanup_storage(m, g->type, g->line, g->name, diags);
        if (mir_type_has_destructor(m, g->type))
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, g->line, g->name,
                         "global storage does not run Whisky destructors at program exit", NULL);
    }
    if (diags && diags->count != before_cleanup) ok = 0;
    for (MirFunc *fn = m->funcs; fn; fn = fn->next) {
        if (fn->type_param_count > 0 &&
            (fn->assurance.is_spec_fn || (fn->assurance.is_proof_fn && fn->assurance.induction_param)))
            continue;
        if (!mir_verify_func(m, fn, diags)) ok = 0;
        if (fn->is_extern) {
            fn->evidence.fallible_alloc = (fn->assurance.is_fallible_alloc || fn->assurance.is_noalloc ||
                                           mir_trust_runtime_builtin(m, fn))
                                              ? WKY_PROP_TRUSTED
                                              : WKY_PROP_UNRESOLVED;
        } else if (fn->assurance.is_abort_on_oom) {
            fn->evidence.fallible_alloc = WKY_PROP_NOT_APPLICABLE;
        } else {
            int req_fallible = (fn->assurance.is_fallible_alloc ||
                                fn->assurance.is_no_abort ||
                                m->verify_all);
            int defer_vec_edit = m->verify_contracts && !fn->assurance.is_fallible_alloc &&
                                 (fn->assurance.is_no_abort || m->verify_all);
            if (!req_fallible) {
                fn->evidence.fallible_alloc = WKY_PROP_NOT_REQUESTED;
            } else if (mir_func_has_trapping_alloc_ex(m, fn, defer_vec_edit)) {
                fn->evidence.fallible_alloc = WKY_PROP_FAILED;
            } else if (mir_func_has_unknown_alloc(m, fn)) {
                fn->evidence.fallible_alloc = WKY_PROP_UNRESOLVED;
            } else {
                fn->evidence.fallible_alloc = (defer_vec_edit && mir_func_has_trapping_alloc(m, fn))
                    ? WKY_PROP_UNRESOLVED : WKY_PROP_VERIFIED;
            }
        }
    }
    if (ok && !mir_check_raw_captures(m, diags)) ok = 0;
    if (!mir_verify_tensor_shapes(m, diags)) ok = 0;
    return ok;
}
