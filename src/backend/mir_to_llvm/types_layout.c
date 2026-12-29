#include "mir_to_llvm_internal.h"

static uint64_t type_align_depth(MirCodegen *cg, const MirType *t, int depth);
static uint64_t type_size_depth(MirCodegen *cg, const MirType *t, int depth);

void set_err(char *err_buf, size_t err_cap, const char *msg) {
    if (err_buf && err_cap) snprintf(err_buf, err_cap, "%s", msg ? msg : "unknown error");
}

char *resolve_native_triple(const char *override_triple, char *err_buf, size_t err_cap) {
    char *raw = override_triple ? strdup(override_triple) : LLVMGetDefaultTargetTriple();
    if (override_triple || !raw) return raw;
#ifdef __APPLE__
    char product[64] = {0};
    size_t size = sizeof(product);
    const char *env_ver = getenv("MACOSX_DEPLOYMENT_TARGET");
    const char *version = env_ver;
    if (!version) {
        if (sysctlbyname("kern.osproductversion", product, &size, NULL, 0) != 0)
            return raw;
        version = product;
    }
    unsigned components[3] = {0};
    const char *part = version;
    int valid = (*part >= '0' && *part <= '9');
    for (unsigned i = 0; valid && i < 3; ++i) {
        if (*part < '0' || *part > '9') { valid = 0; break; }
        char *end = NULL;
        unsigned long value = strtoul(part, &end, 10);
        if (value > 999) { valid = 0; break; }
        components[i] = (unsigned)value;
        if (!*end) break;
        if (*end != '.' || i == 2) { valid = 0; break; }
        part = end + 1;
        if (!*part) { valid = 0; break; }
    }
    if (!valid || !components[0]) {
        if (env_ver) {
            set_err(err_buf, err_cap, "invalid macOS deployment version");
            free(raw);
            return NULL;
        }
        return raw;
    }
    if (!env_ver) components[2] = 0;
    const char *apple = strstr(raw, "-apple-");
    if (apple) {
        size_t arch_len = (size_t)(apple - raw);
        char *out = malloc(arch_len + 64);
        if (out) {
            snprintf(out, arch_len + 64, "%.*s-apple-macosx%u.%u.%u",
                     (int)arch_len, raw, components[0], components[1], components[2]);
            free(raw);
            return out;
        }
    }
#endif
    return raw;
}

static uint64_t align_up(uint64_t v, uint64_t a) {
    return a ? ((v + a - 1u) & ~(a - 1u)) : v;
}

LLVMTypeRef wky_cg_stride_type(MirCodegen *cg) {
    LLVMTypeRef members[] = {cg->ptr_ty, cg->i64_ty, cg->i64_ty};
    return LLVMStructTypeInContext(cg->ctx, members, 3, 0);
}

LLVMTypeRef wky_cg_slice_type(MirCodegen *cg) {
    LLVMTypeRef fields[2] = { cg->ptr_ty, cg->i64_ty };
    return LLVMStructTypeInContext(cg->ctx, fields, 2, 0);
}

LLVMTypeRef wky_cg_vec_type(MirCodegen *cg) {
    LLVMTypeRef fields[3] = { cg->ptr_ty, cg->i64_ty, cg->i64_ty };
    return LLVMStructTypeInContext(cg->ctx, fields, 3, 0);
}

LLVMTypeRef wky_cg_box_lambda_type(MirCodegen *cg) {
    LLVMTypeRef fields[3] = { cg->ptr_ty, cg->ptr_ty, cg->ptr_ty };
    return LLVMStructTypeInContext(cg->ctx, fields, 3, 0);
}

static LLVMTypeRef get_or_create_struct(MirCodegen *cg, const char *name) {
    LLVMTypeRef existing = LLVMGetTypeByName2(cg->ctx, name);
    if (existing) return existing;
    return LLVMStructCreateNamed(cg->ctx, name);
}

MirStructLayout *wky_cg_struct_layout(MirCodegen *cg, const char *name) {
    if (!name) return NULL;
    for (MirStructLayout *l = cg->struct_layouts; l; l = l->next)
        if (!strcmp(l->ms->name, name)) return l;
    return NULL;
}

MirEnumLayout *wky_cg_enum_layout(MirCodegen *cg, const char *name) {
    if (!name) return NULL;
    for (MirEnumLayout *l = cg->enum_layouts; l; l = l->next)
        if (!strcmp(l->en->name, name)) return l;
    return NULL;
}


static uint64_t type_align_depth(MirCodegen *cg, const MirType *t, int depth) {
    if (!t || depth > 32) return 1;
    switch (t->kind) {
    case MIR_TY_VOID: return 1;
    case MIR_TY_BOOL: case MIR_TY_CHAR: case MIR_TY_I8: case MIR_TY_U8: return 1;
    case MIR_TY_I16: case MIR_TY_U16: case MIR_TY_F16: case MIR_TY_BF16: return 2;
    case MIR_TY_I32: case MIR_TY_U32: case MIR_TY_F32: case MIR_TY_FAULT: return 4;
    case MIR_TY_I64: case MIR_TY_U64: case MIR_TY_F64:
    case MIR_TY_OWNER: case MIR_TY_HEAP: case MIR_TY_SHARED: case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_VIEW_REF: case MIR_TY_RAW_PTR: case MIR_TY_CALLBACK:
    case MIR_TY_VIEW_SLICE: case MIR_TY_STRIDE: case MIR_TY_VEC: case MIR_TY_BOX_LAMBDA:
    case MIR_TY_TENSOR: case MIR_TY_NN_MODULE: case MIR_TY_OPTIM: case MIR_TY_DATALOADER:
    case MIR_TY_LR_SCHEDULER: case MIR_TY_GRAD_SCALER:
        return 8;
    case MIR_TY_I128: case MIR_TY_U128:
        return 16;
    case MIR_TY_ENUM: {
        const MirEnum *e = mir_find_enum(cg->mir, t->name);
        return (e && e->has_payload) ? 8 : 4;
    }
    case MIR_TY_ARRAY:
        return type_align_depth(cg, t->inner, depth + 1);
    case MIR_TY_ATOMIC:
        return type_align_depth(cg, t->inner, depth + 1);
    case MIR_TY_SIMD:
    case MIR_TY_SIMD_MASK: {
        LLVMTypeRef vt = wky_cg_lower_type(cg, t);
        return LLVMTypeIsSized(vt) ? LLVMABIAlignmentOfType(cg->target_data, vt) : 16;
    }
    case MIR_TY_OPTION:
        return type_align_depth(cg, t->inner, depth + 1);
    case MIR_TY_RESULT: {
        uint64_t a1 = type_align_depth(cg, t->inner, depth + 1);
        uint64_t a2 = type_align_depth(cg, t->error, depth + 1);
        return a1 > a2 ? a1 : a2;
    }
    case MIR_TY_STRUCT: {
        MirStructLayout *lay = wky_cg_struct_layout(cg, t->name);
        if (lay) return lay->align;
        const MirStruct *s = mir_find_struct(cg->mir, t->name);
        if (!s || s->is_opaque) return 1;
        uint64_t max_a = 1;
        for (uint32_t i = 0; i < s->field_count; ++i) {
            uint64_t fa = s->is_packed ? 1u : type_align_depth(cg, s->fields[i].type, depth + 1);
            if (fa > max_a) max_a = fa;
        }
        if (s->align_bytes > max_a) max_a = s->align_bytes;
        return max_a;
    }
    default:
        return 8;
    }
}

static uint64_t type_size_depth(MirCodegen *cg, const MirType *t, int depth) {
    if (!t || depth > 32) return 0;
    switch (t->kind) {
    case MIR_TY_VOID: return 0;
    case MIR_TY_BOOL: case MIR_TY_CHAR: case MIR_TY_I8: case MIR_TY_U8: return 1;
    case MIR_TY_I16: case MIR_TY_U16: case MIR_TY_F16: case MIR_TY_BF16: return 2;
    case MIR_TY_I32: case MIR_TY_U32: case MIR_TY_F32: case MIR_TY_FAULT: return 4;
    case MIR_TY_I64: case MIR_TY_U64: case MIR_TY_F64:
    case MIR_TY_OWNER: case MIR_TY_HEAP: case MIR_TY_SHARED: case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_VIEW_REF: case MIR_TY_RAW_PTR: case MIR_TY_CALLBACK:
    case MIR_TY_TENSOR: case MIR_TY_NN_MODULE: case MIR_TY_OPTIM: case MIR_TY_DATALOADER:
    case MIR_TY_LR_SCHEDULER: case MIR_TY_GRAD_SCALER:
        return 8;
    case MIR_TY_I128: case MIR_TY_U128:
    case MIR_TY_VIEW_SLICE: return 16;
    case MIR_TY_STRIDE: return 24;
    case MIR_TY_VEC: return 24;
    case MIR_TY_BOX_LAMBDA: return 24;
    case MIR_TY_ARRAY:
        return t->array_len * type_size_depth(cg, t->inner, depth + 1);
    case MIR_TY_ATOMIC:
        return type_size_depth(cg, t->inner, depth + 1);
    case MIR_TY_SIMD:
    case MIR_TY_SIMD_MASK: {
        LLVMTypeRef vt = wky_cg_lower_type(cg, t);
        return LLVMTypeIsSized(vt) ? LLVMABISizeOfType(cg->target_data, vt) : 0;
    }
    case MIR_TY_ENUM: {
        MirEnumLayout *el = wky_cg_enum_layout(cg, t->name);
        if (el) return LLVMABISizeOfType(cg->target_data, el->llvm_ty);
        const MirEnum *e = mir_find_enum(cg->mir, t->name);
        if (!e || !e->has_payload) return 4;
        uint64_t max_p = 8;
        for (uint32_t i = 0; i < e->variant_count; ++i) {
            uint64_t off = 0, ma = 1;
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j) {
                uint64_t fs = type_size_depth(cg, e->variants[i].payload_types[j], depth + 1);
                uint64_t fa = type_align_depth(cg, e->variants[i].payload_types[j], depth + 1);
                off = align_up(off, fa) + fs;
                if (fa > ma) ma = fa;
            }
            uint64_t vs = align_up(off, ma);
            if (vs > max_p) max_p = vs;
        }
        return 8u + align_up(max_p, 8u);
    }
    case MIR_TY_OPTION:
    case MIR_TY_RESULT: {
        LLVMTypeRef ll = wky_cg_lower_type(cg, t);
        return LLVMABISizeOfType(cg->target_data, ll);
    }
    case MIR_TY_STRUCT: {
        MirStructLayout *lay = wky_cg_struct_layout(cg, t->name);
        if (lay) return lay->size;
        const MirStruct *s = mir_find_struct(cg->mir, t->name);
        if (!s || s->is_opaque) return 0;
        uint64_t off = 0, max_a = 1, max_sz = 0;
        for (uint32_t i = 0; i < s->field_count; ++i) {
            uint64_t fs = type_size_depth(cg, s->fields[i].type, depth + 1);
            uint64_t fa = s->is_packed ? 1u : type_align_depth(cg, s->fields[i].type, depth + 1);
            if (s->is_c_union) {
                if (fs > max_sz) max_sz = fs;
            } else {
                off = align_up(off, fa) + fs;
            }
            if (fa > max_a) max_a = fa;
        }
        if (s->align_bytes > max_a) max_a = s->align_bytes;
        return align_up(s->is_c_union ? max_sz : off + (s->destructor != NULL), max_a);
    }
    default:
        return 8;
    }
}

uint64_t wky_cg_type_size(MirCodegen *cg, const MirType *t) {
    return type_size_depth(cg, t, 0);
}

uint64_t wky_cg_type_align(MirCodegen *cg, const MirType *t) {
    uint64_t a = type_align_depth(cg, t, 0);
    return a ? a : 1;
}

static MirEnumLayout *define_enum_layout(MirCodegen *cg, const MirEnum *e) {
    MirEnumLayout *existing = wky_cg_enum_layout(cg, e->name);
    if (existing) return existing;
    MirEnumLayout *el = arena_alloc(cg->arena, sizeof(*el));
    memset(el, 0, sizeof(*el));
    el->en = e;
    if (!e->has_payload) {
        el->llvm_ty = cg->i32_ty;
        el->payload_words = 0;
    } else {
        uint64_t max_bytes = 8;
        for (uint32_t i = 0; i < e->variant_count; ++i) {
            uint64_t off = 0, ma = 1;
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j) {
                const MirType *type = e->variants[i].payload_types[j];
                (void)wky_cg_lower_type(cg, type);
                uint64_t fs = type_size_depth(cg, type, 0);
                uint64_t fa = type_align_depth(cg, type, 0);
                off = align_up(off, fa) + fs;
                if (fa > ma) ma = fa;
            }
            uint64_t vs = align_up(off, ma);
            if (vs > max_bytes) max_bytes = vs;
        }
        el->payload_words = (max_bytes + 7u) / 8u;
        if (el->payload_words == 0) el->payload_words = 1;
        LLVMTypeRef fields[2] = { cg->i64_ty, LLVMArrayType2(cg->i64_ty, el->payload_words) };
        el->llvm_ty = LLVMStructTypeInContext(cg->ctx, fields, 2, 0);
    }
    el->next = cg->enum_layouts;
    cg->enum_layouts = el;
    return el;
}

void define_enum_layouts(MirCodegen *cg) {
    for (const MirEnum *e = cg->mir->enums; e; e = e->next) {
        if (e->type_param_count > 0) continue;
        (void)define_enum_layout(cg, e);
    }
}

static void define_struct_body(MirCodegen *cg, const MirStruct *s) {
    if (!s || s->is_opaque || wky_cg_struct_layout(cg, s->name)) return;
    LLVMTypeRef st = get_or_create_struct(cg, s->name);
    for (uint32_t i = 0; i < s->field_count; ++i) (void)wky_cg_lower_type(cg, s->fields[i].type);
    MirStructLayout *lay = arena_alloc(cg->arena, sizeof(*lay));
    memset(lay, 0, sizeof(*lay));
    lay->ms = s;
    lay->llvm_ty = st;
    unsigned fc = s->field_count;
    lay->field_offsets = fc ? arena_alloc(cg->arena, sizeof(uint64_t) * fc) : NULL;
    lay->llvm_field_indices = fc ? arena_alloc(cg->arena, sizeof(uint32_t) * fc) : NULL;

    if (!fc) {
        if (LLVMIsOpaqueStruct(st)) LLVMStructSetBody(st, &cg->i8_ty, 1, 0);
        lay->align = s->align_bytes ? s->align_bytes : 1;
        lay->size = align_up(1, lay->align);
        lay->next = cg->struct_layouts;
        cg->struct_layouts = lay;
        return;
    }

    if (s->is_c_union) {
        uint64_t max_sz = 1, max_al = 1;
        for (unsigned i = 0; i < fc; ++i) {
            uint64_t fs = type_size_depth(cg, s->fields[i].type, 0);
            uint64_t fa = s->is_packed ? 1u : type_align_depth(cg, s->fields[i].type, 0);
            if (fs > max_sz) max_sz = fs;
            if (fa > max_al) max_al = fa;
            lay->field_offsets[i] = 0;
            lay->llvm_field_indices[i] = 0;
        }
        if (s->align_bytes > max_al) max_al = s->align_bytes;
        uint64_t total_sz = align_up(max_sz, max_al);
        lay->size = total_sz;
        lay->align = max_al;
        if (LLVMIsOpaqueStruct(st)) {
            LLVMTypeRef unit = (max_al >= 8) ? cg->i64_ty :
                               (max_al >= 4) ? cg->i32_ty :
                               (max_al >= 2) ? LLVMInt16TypeInContext(cg->ctx) : cg->i8_ty;
            uint64_t usz = (max_al >= 8) ? 8 : (max_al >= 4 ? 4 : (max_al >= 2 ? 2 : 1));
            uint64_t cnt = total_sz / usz;
            uint64_t rem = total_sz % usz;
            LLVMTypeRef elems[2];
            unsigned ec = 0;
            if (cnt) elems[ec++] = LLVMArrayType2(unit, cnt);
            if (rem) elems[ec++] = LLVMArrayType2(cg->i8_ty, rem);
            if (!ec) elems[ec++] = cg->i8_ty;
            LLVMStructSetBody(st, elems, ec, s->is_packed ? 1 : 0);
        }
        lay->next = cg->struct_layouts;
        cg->struct_layouts = lay;
        return;
    }

    /* Normal or @packed struct, with explicit padding when @align(N) exceeds LLVM natural alignment. */
    LLVMTypeRef *elems = arena_alloc(cg->arena, sizeof(*elems) * (fc * 2 + 2));
    unsigned ec = 0;
    uint64_t cur_off = 0, max_al = 1;
    int need_packed_ll = s->is_packed ? 1 : 0;
    /* Check if any field has alignment > natural LLVM ABI alignment (e.g. @align(32) nested struct). */
    for (unsigned i = 0; i < fc; ++i) {
        uint64_t fa = s->is_packed ? 1u : type_align_depth(cg, s->fields[i].type, 0);
        LLVMTypeRef ft = wky_cg_lower_type(cg, s->fields[i].type);
        if (LLVMGetTypeKind(ft) == LLVMVoidTypeKind) ft = cg->i8_ty;
        uint64_t nat_al = LLVMTypeIsSized(ft) ? LLVMABIAlignmentOfType(cg->target_data, ft) : 1;
        if (fa > nat_al) need_packed_ll = 1;
        if (fa > max_al) max_al = fa;
    }
    if (s->align_bytes > max_al) { max_al = s->align_bytes; need_packed_ll = 1; }

    if (need_packed_ll) {
        /* Emit exact byte-accurate layout using packed struct + explicit padding arrays! */
        for (unsigned i = 0; i < fc; ++i) {
            LLVMTypeRef ft = wky_cg_lower_type(cg, s->fields[i].type);
            if (LLVMGetTypeKind(ft) == LLVMVoidTypeKind) ft = cg->i8_ty;
            uint64_t fs = type_size_depth(cg, s->fields[i].type, 0);
            uint64_t fa = s->is_packed ? 1u : type_align_depth(cg, s->fields[i].type, 0);
            uint64_t aligned = align_up(cur_off, fa);
            if (aligned > cur_off) {
                elems[ec++] = LLVMArrayType2(cg->i8_ty, aligned - cur_off);
                cur_off = aligned;
            }
            lay->field_offsets[i] = cur_off;
            lay->llvm_field_indices[i] = ec;
            elems[ec++] = ft;
            uint64_t ll_sz = LLVMTypeIsSized(ft) ? LLVMABISizeOfType(cg->target_data, ft) : fs;
            cur_off += ll_sz;
        }
        if (s->destructor) {
            lay->destructor_flag_index = ec;
            elems[ec++] = cg->i8_ty;
            ++cur_off;
        }
        uint64_t total_sz = align_up(cur_off, max_al);
        if (total_sz > cur_off)
            elems[ec++] = LLVMArrayType2(cg->i8_ty, total_sz - cur_off);
        if (LLVMIsOpaqueStruct(st)) LLVMStructSetBody(st, elems, ec, 1);
        lay->size = total_sz;
        lay->align = max_al;
    } else {
        for (unsigned i = 0; i < fc; ++i) {
            LLVMTypeRef ft = wky_cg_lower_type(cg, s->fields[i].type);
            if (LLVMGetTypeKind(ft) == LLVMVoidTypeKind) ft = cg->i8_ty;
            uint64_t fs = type_size_depth(cg, s->fields[i].type, 0);
            uint64_t fa = type_align_depth(cg, s->fields[i].type, 0);
            cur_off = align_up(cur_off, fa);
            lay->field_offsets[i] = cur_off;
            lay->llvm_field_indices[i] = i;
            elems[i] = ft;
            cur_off += fs;
        }
        ec = fc;
        if (s->destructor) {
            lay->destructor_flag_index = ec;
            elems[ec++] = cg->i8_ty;
            ++cur_off;
        }
        if (LLVMIsOpaqueStruct(st)) LLVMStructSetBody(st, elems, ec, 0);
        lay->size = align_up(cur_off, max_al);
        lay->align = max_al;
    }
    lay->next = cg->struct_layouts;
    cg->struct_layouts = lay;
}

void define_struct_bodies(MirCodegen *cg) {
    /* Pass 1: forward declare all named structs. */
    for (const MirStruct *s = cg->mir->structs; s; s = s->next) {
        (void)get_or_create_struct(cg, s->name);
    }
    /* Pass 2: compute exact C11-compatible layout (handling @packed, @c_union, @align(N)). */
    /* Reverse-insert order = declaration order so nested struct dependencies resolve first! */
    uint32_t sc = 0;
    for (const MirStruct *s = cg->mir->structs; s; s = s->next) sc++;
    const MirStruct **ordered = sc ? arena_alloc(cg->arena, sizeof(*ordered) * sc) : NULL;
    { uint32_t i = sc; for (const MirStruct *s = cg->mir->structs; s; s = s->next) ordered[--i] = s; }

    for (uint32_t i = 0; i < sc; ++i) define_struct_body(cg, ordered[i]);
}

LLVMTypeRef wky_cg_lower_type(MirCodegen *cg, const MirType *t) {
    if (!t) return LLVMVoidTypeInContext(cg->ctx);
    switch (t->kind) {
    case MIR_TY_VOID:       return LLVMVoidTypeInContext(cg->ctx);
    case MIR_TY_BOOL:       return cg->i1_ty;
    case MIR_TY_CHAR:
    case MIR_TY_I8:
    case MIR_TY_U8:         return cg->i8_ty;
    case MIR_TY_I16:
    case MIR_TY_U16:        return LLVMInt16TypeInContext(cg->ctx);
    case MIR_TY_I32:
    case MIR_TY_U32:
    case MIR_TY_FAULT:      return cg->i32_ty;
    case MIR_TY_I64:
    case MIR_TY_U64:        return cg->i64_ty;
    case MIR_TY_I128:
    case MIR_TY_U128:       return LLVMInt128TypeInContext(cg->ctx);
    case MIR_TY_F16:        return LLVMHalfTypeInContext(cg->ctx);
    case MIR_TY_BF16:       return LLVMBFloatTypeInContext(cg->ctx);
    case MIR_TY_F32:        return LLVMFloatTypeInContext(cg->ctx);
    case MIR_TY_F64:        return LLVMDoubleTypeInContext(cg->ctx);
    case MIR_TY_OWNER:
    case MIR_TY_HEAP:
    case MIR_TY_SHARED:
    case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_VIEW_REF:
    case MIR_TY_RAW_PTR:
    case MIR_TY_CALLBACK:
    case MIR_TY_TENSOR:
    case MIR_TY_NN_MODULE:
    case MIR_TY_OPTIM:
    case MIR_TY_DATALOADER:
    case MIR_TY_LR_SCHEDULER:
    case MIR_TY_GRAD_SCALER:
        return cg->ptr_ty;
    case MIR_TY_VIEW_SLICE: return wky_cg_slice_type(cg);
    case MIR_TY_STRIDE: return wky_cg_stride_type(cg);
    case MIR_TY_VEC:        return wky_cg_vec_type(cg);
    case MIR_TY_BOX_LAMBDA: return wky_cg_box_lambda_type(cg);
    case MIR_TY_ATOMIC:
        if (t->inner && t->inner->kind == MIR_TY_BOOL) return cg->i8_ty;
        return t->inner ? wky_cg_lower_type(cg, t->inner) : cg->i64_ty;
    case MIR_TY_ARRAY: {
        LLVMTypeRef elem = wky_cg_lower_type(cg, t->inner);
        if (LLVMGetTypeKind(elem) == LLVMVoidTypeKind) elem = cg->i8_ty;
        return LLVMArrayType2(elem, t->array_len);
    }
    case MIR_TY_SIMD: {
        LLVMTypeRef elem = wky_cg_lower_type(cg, t->inner);
        if (LLVMGetTypeKind(elem) == LLVMVoidTypeKind) elem = cg->i8_ty;
        unsigned lanes = (unsigned)(t->array_len > 0 ? t->array_len : 4u);
        return LLVMVectorType(elem, lanes);
    }
    case MIR_TY_SIMD_MASK: {
        unsigned lanes = (unsigned)(t->array_len > 0 ? t->array_len : 4u);
        return LLVMVectorType(cg->i1_ty, lanes);
    }
    case MIR_TY_STRUCT:
        define_struct_body(cg, mir_find_struct(cg->mir, t->name));
        return get_or_create_struct(cg, t->name ? t->name : "anon");
    case MIR_TY_ENUM: {
        const MirEnum *e = mir_find_enum(cg->mir, t->name);
        return e ? define_enum_layout(cg, e)->llvm_ty : cg->i32_ty;
    }
    case MIR_TY_OPTION: {
        LLVMTypeRef inner = wky_cg_lower_type(cg, t->inner);
        if (LLVMGetTypeKind(inner) == LLVMVoidTypeKind) inner = cg->i8_ty;
        LLVMTypeRef fields[2] = { cg->i1_ty, inner };
        return LLVMStructTypeInContext(cg->ctx, fields, 2, 0);
    }
    case MIR_TY_RESULT: {
        LLVMTypeRef ok = wky_cg_lower_type(cg, t->inner);
        LLVMTypeRef er = wky_cg_lower_type(cg, t->error);
        if (LLVMGetTypeKind(ok) == LLVMVoidTypeKind) ok = cg->i8_ty;
        if (LLVMGetTypeKind(er) == LLVMVoidTypeKind) er = cg->i8_ty;
        LLVMTypeRef fields[3] = { cg->i1_ty, ok, er };
        return LLVMStructTypeInContext(cg->ctx, fields, 3, 0);
    }
    case MIR_TY_MATH_INT:
    case MIR_TY_MATH_REAL:
    case MIR_TY_GHOST_SET:
    case MIR_TY_GHOST_MAP:
    case MIR_TY_SEQ:
        return LLVMVoidTypeInContext(cg->ctx);
    }
    return cg->i64_ty;
}

int is_signed_mir_type(const MirType *t) {
    if (!t) return 1;
    switch (t->kind) {
    case MIR_TY_I8:
    case MIR_TY_I16:
    case MIR_TY_I32:
    case MIR_TY_I64:
    case MIR_TY_I128:
        return 1;
    default:
        return 0;
    }
}

int is_float_mir_type(const MirType *t) {
    return t && (t->kind == MIR_TY_F16 || t->kind == MIR_TY_BF16 ||
                 t->kind == MIR_TY_F32 || t->kind == MIR_TY_F64);
}

int is_llvm_fp(LLVMTypeKind k) {
    return k == LLVMHalfTypeKind || k == LLVMBFloatTypeKind ||
           k == LLVMFloatTypeKind || k == LLVMDoubleTypeKind;
}

int is_ptr_like_param(const MirType *t, MirAccessMode mode) {
    if (!t) return 0;
    if (mode == MIR_MODE_READ || mode == MIR_MODE_MUT || mode == MIR_MODE_OUT) return 1;
    return t->kind == MIR_TY_OWNER || t->kind == MIR_TY_HEAP ||
           t->kind == MIR_TY_SHARED || t->kind == MIR_TY_ATOMIC_SHARED ||
           t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_RAW_PTR;
}

int pass_by_ptr(const MirType *t, MirAccessMode mode) {
    if (!t) return 0;
    if (t->kind == MIR_TY_RAW_PTR && (mode == MIR_MODE_MUT || mode == MIR_MODE_OUT))
        return 1;
    if (t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_OWNER ||
        t->kind == MIR_TY_HEAP || t->kind == MIR_TY_SHARED ||
        t->kind == MIR_TY_ATOMIC_SHARED || t->kind == MIR_TY_RAW_PTR)
        return 0;
    return (mode == MIR_MODE_MUT || mode == MIR_MODE_OUT ||
            (mode == MIR_MODE_READ && (t->kind == MIR_TY_VEC || t->kind == MIR_TY_STRUCT || t->kind == MIR_TY_ATOMIC)) ||
            ((mode == MIR_MODE_READ || mode == MIR_MODE_COPY) && t->kind == MIR_TY_ARRAY));
}

int wky_cg_return_via_sret_type(MirCodegen *cg, const MirType *ret_type,
                                int is_extern, int is_c_abi, const char *name) {
    if (!ret_type || ret_type->kind == MIR_TY_VOID) return 0;
    if (is_extern || is_c_abi) return 0;
    if (name && (!strcmp(name, "main") || !strcmp(name, "__wky_globals_init"))) return 0;
    LLVMTypeRef rt = wky_cg_lower_type(cg, ret_type);
    LLVMTypeKind k = LLVMGetTypeKind(rt);
    if (k != LLVMStructTypeKind && k != LLVMArrayTypeKind) return 0;
    return LLVMABISizeOfType(cg->target_data, rt) > 64;
}

int wky_cg_return_via_sret(MirCodegen *cg, const MirFunc *fn) {
    if (!fn) return 0;
    return wky_cg_return_via_sret_type(cg, fn->ret_type, fn->is_extern, fn->is_c_abi, fn->name);
}

int wky_cg_pass_by_ptr(MirCodegen *cg, const MirType *t, MirAccessMode mode) {
    if (pass_by_ptr(t, mode)) return 1;
    if (cg && t && mode == MIR_MODE_COPY && t->kind == MIR_TY_STRUCT) {
        LLVMTypeRef lt = wky_cg_lower_type(cg, t);
        if (LLVMGetTypeKind(lt) == LLVMStructTypeKind && type_byte_size(cg, lt) > 64)
            return 1;
    }
    return 0;
}

uint64_t type_byte_size(MirCodegen *cg, LLVMTypeRef ty) {
    if (LLVMGetTypeKind(ty) == LLVMVoidTypeKind) return 1;
    uint64_t sz = LLVMABISizeOfType(cg->target_data, ty);
    return sz ? sz : 1;
}

void apply_fast_math(const MirFunc *fn, LLVMValueRef inst) {
    if (!fn || !fn->fp_permissions || !inst) return;
    LLVMFastMathFlags fl = LLVMFastMathNone;
    if (fn->fp_permissions & 1u) fl |= LLVMFastMathAllowContract;
    if (fn->fp_permissions & 2u) fl |= LLVMFastMathAllowReassoc;
    if (fn->fp_permissions & 4u) fl |= LLVMFastMathNoNaNs | LLVMFastMathNoInfs;
    LLVMSetFastMathFlags(inst, fl);
}

void declare_runtime_helpers(MirCodegen *cg) {
    cg->trap_fn = NULL;
    cg->null_cb_trap_fn = NULL;
    cg->abort_fn = NULL;
    cg->calloc_fn = LLVMGetNamedFunction(cg->mod, "calloc");
    if (!cg->calloc_fn) {
        LLVMTypeRef ps[2] = { cg->i64_ty, cg->i64_ty };
        cg->calloc_fn = LLVMAddFunction(cg->mod, "calloc", LLVMFunctionType(cg->ptr_ty, ps, 2, 0));
    }
    cg->realloc_fn = LLVMGetNamedFunction(cg->mod, "realloc");
    if (!cg->realloc_fn) {
        LLVMTypeRef ps[2] = { cg->ptr_ty, cg->i64_ty };
        cg->realloc_fn = LLVMAddFunction(cg->mod, "realloc", LLVMFunctionType(cg->ptr_ty, ps, 2, 0));
    }
    cg->free_fn = LLVMGetNamedFunction(cg->mod, "free");
    if (!cg->free_fn) {
        LLVMTypeRef ps[1] = { cg->ptr_ty };
        cg->free_fn = LLVMAddFunction(cg->mod, "free", LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), ps, 1, 0));
    }
}

LLVMValueRef get_rt_lock_fn(MirCodegen *cg, int is_acq) {
    LLVMValueRef *slot = is_acq ? &cg->lock_acq_fn : &cg->lock_rel_fn;
    if (*slot) return *slot;
    const char *nm = is_acq ? "wky_rt_lock_acquire" : "wky_rt_lock_release";
    *slot = LLVMGetNamedFunction(cg->mod, nm);
    if (!*slot) {
        LLVMTypeRef ps[3] = { cg->i32_ty, cg->i64_ty, cg->i32_ty };
        *slot = LLVMAddFunction(cg->mod, nm, LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), ps, 3, 0));
    }
    return *slot;
}

LLVMValueRef get_rt_send_u64_fn(MirCodegen *cg) {
    if (cg->send_u64_fn) return cg->send_u64_fn;
    cg->send_u64_fn = LLVMGetNamedFunction(cg->mod, "wky_rt_send_u64");
    if (!cg->send_u64_fn) {
        LLVMTypeRef ps[1] = { cg->i64_ty };
        cg->send_u64_fn = LLVMAddFunction(cg->mod, "wky_rt_send_u64",
                                          LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), ps, 1, 0));
    }
    return cg->send_u64_fn;
}

LLVMValueRef get_rt_conc_fn(MirCodegen *cg, const char *nm, LLVMTypeRef ret, LLVMTypeRef *ps, unsigned pc) {
    LLVMValueRef f = LLVMGetNamedFunction(cg->mod, nm);
    if (!f) f = LLVMAddFunction(cg->mod, nm, LLVMFunctionType(ret, ps, pc, 0));
    return f;
}

LLVMAtomicOrdering map_llvm_atomic_order(WkyMemOrder o) {
    switch (o) {
    case WKY_ORD_RELAXED: return LLVMAtomicOrderingMonotonic;
    case WKY_ORD_ACQUIRE: return LLVMAtomicOrderingAcquire;
    case WKY_ORD_RELEASE: return LLVMAtomicOrderingRelease;
    case WKY_ORD_ACQ_REL: return LLVMAtomicOrderingAcquireRelease;
    case WKY_ORD_SEQ_CST: return LLVMAtomicOrderingSequentiallyConsistent;
    }
    return LLVMAtomicOrderingSequentiallyConsistent;
}

LLVMAtomicOrdering map_llvm_cmpxchg_fail_order(WkyMemOrder o) {
    switch (o) {
    case WKY_ORD_SEQ_CST: return LLVMAtomicOrderingSequentiallyConsistent;
    case WKY_ORD_ACQ_REL:
    case WKY_ORD_ACQUIRE: return LLVMAtomicOrderingAcquire;
    default:              return LLVMAtomicOrderingMonotonic;
    }
}

LLVMValueRef make_const_cstr(MirCodegen *cg, const char *s, size_t len) {
    char nm[32];
    snprintf(nm, sizeof(nm), ".str.%u", cg->str_seq++);
    LLVMValueRef arr = LLVMConstStringInContext2(cg->ctx, s ? s : "", len, 0);
    LLVMValueRef g = LLVMAddGlobal(cg->mod, LLVMTypeOf(arr), nm);
    LLVMSetInitializer(g, arr);
    LLVMSetLinkage(g, LLVMPrivateLinkage);
    LLVMSetGlobalConstant(g, 1);
    LLVMSetUnnamedAddress(g, LLVMGlobalUnnamedAddr);
    return g;
}

static LLVMValueRef get_wky_trap_fn(MirCodegen *cg) {
    if (cg->trap_fn) return cg->trap_fn;
    cg->abort_fn = LLVMGetNamedFunction(cg->mod, "abort");
    if (!cg->abort_fn) {
        LLVMTypeRef aft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
        cg->abort_fn = LLVMAddFunction(cg->mod, "abort", aft);
        unsigned nr = LLVMGetEnumAttributeKindForName("noreturn", 8);
        LLVMAddAttributeAtIndex(cg->abort_fn, LLVMAttributeFunctionIndex,
                                LLVMCreateEnumAttribute(cg->ctx, nr, 0));
    }
    cg->trap_fn = LLVMGetNamedFunction(cg->mod, "wky_trap");
    if (!cg->trap_fn) {
        LLVMTypeRef ft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
        cg->trap_fn = LLVMAddFunction(cg->mod, "wky_trap", ft);
        LLVMSetLinkage(cg->trap_fn, LLVMInternalLinkage);
        unsigned nr = LLVMGetEnumAttributeKindForName("noreturn", 8);
        unsigned ni = LLVMGetEnumAttributeKindForName("noinline", 8);
        unsigned cold = LLVMGetEnumAttributeKindForName("cold", 4);
        unsigned nw = LLVMGetEnumAttributeKindForName("nounwind", 8);
        LLVMAddAttributeAtIndex(cg->trap_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, nr, 0));
        LLVMAddAttributeAtIndex(cg->trap_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, ni, 0));
        if (cold) LLVMAddAttributeAtIndex(cg->trap_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, cold, 0));
        LLVMAddAttributeAtIndex(cg->trap_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, nw, 0));
        LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(cg->builder);
        LLVMMetadataRef saved_dl = LLVMGetCurrentDebugLocation2(cg->builder);
        LLVMSetCurrentDebugLocation2(cg->builder, NULL);
        LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(cg->ctx, cg->trap_fn, "entry");
        LLVMPositionBuilderAtEnd(cg->builder, entry);
        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->abort_fn), cg->abort_fn, NULL, 0, "");
        LLVMBuildUnreachable(cg->builder);
        if (saved_bb) LLVMPositionBuilderAtEnd(cg->builder, saved_bb);
        if (saved_dl) LLVMSetCurrentDebugLocation2(cg->builder, saved_dl);
    }
    return cg->trap_fn;
}

LLVMValueRef get_null_cb_trap_fn(MirCodegen *cg) {
    if (cg->null_cb_trap_fn) return cg->null_cb_trap_fn;
    LLVMValueRef trap = get_wky_trap_fn(cg);
    LLVMTypeRef ft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
    cg->null_cb_trap_fn = LLVMAddFunction(cg->mod, "__wky_trap_null_callback", ft);
    LLVMSetLinkage(cg->null_cb_trap_fn, LLVMInternalLinkage);
    unsigned nr = LLVMGetEnumAttributeKindForName("noreturn", 8);
    LLVMAddAttributeAtIndex(cg->null_cb_trap_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, nr, 0));
    LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(cg->builder);
    LLVMMetadataRef saved_dl = LLVMGetCurrentDebugLocation2(cg->builder);
    LLVMSetCurrentDebugLocation2(cg->builder, NULL);
    LLVMPositionBuilderAtEnd(cg->builder, LLVMAppendBasicBlockInContext(cg->ctx, cg->null_cb_trap_fn, "entry"));
    LLVMValueRef wfn = LLVMGetNamedFunction(cg->mod, "write");
    if (!wfn) {
        LLVMTypeRef wps[3] = { cg->i32_ty, cg->ptr_ty, cg->i64_ty };
        wfn = LLVMAddFunction(cg->mod, "write", LLVMFunctionType(cg->i64_ty, wps, 3, 0));
    }
    const char *msg = "still runtime trap: null callback\n";
    LLVMValueRef ms = make_const_cstr(cg, msg, strlen(msg));
    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(wfn), wfn,
                   (LLVMValueRef[]){ LLVMConstInt(cg->i32_ty, 2, 0), ms, LLVMConstInt(cg->i64_ty, strlen(msg), 0) },
                   3, "");
    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(trap), trap, NULL, 0, "");
    LLVMBuildUnreachable(cg->builder);
    if (saved_bb) LLVMPositionBuilderAtEnd(cg->builder, saved_bb);
    if (saved_dl) LLVMSetCurrentDebugLocation2(cg->builder, saved_dl);
    return cg->null_cb_trap_fn;
}

void wky_cg_set_branch_weights(MirCodegen *cg, LLVMValueRef br, uint32_t true_w, uint32_t false_w) {
    if (!cg || !br || cg->mir->draft_mode) return;
    unsigned prof_k = LLVMGetMDKindIDInContext(cg->ctx, "prof", 4);
    LLVMValueRef md_ops[3] = {
        LLVMMDStringInContext(cg->ctx, "branch_weights", 14),
        LLVMConstInt(cg->i32_ty, true_w, 0),
        LLVMConstInt(cg->i32_ty, false_w, 0)
    };
    LLVMSetMetadata(br, prof_k, LLVMMDNodeInContext(cg->ctx, md_ops, 3));
}

void emit_trap_if_site_msg(MirCodegen *cg, LLVMValueRef fn, LLVMValueRef cond,
                                  LLVMMetadataRef site, const char *msg) {
    LLVMValueRef trap = get_wky_trap_fn(cg);
    LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(cg->ctx, fn, "trap");
    LLVMBasicBlockRef ok_bb = LLVMAppendBasicBlockInContext(cg->ctx, fn, "ok");
    LLVMValueRef br = LLVMBuildCondBr(cg->builder, cond, fail_bb, ok_bb);
    wky_cg_set_branch_weights(cg, br, 1, 100000);
    wky_mir_report_attach(cg, br, site);
    LLVMPositionBuilderAtEnd(cg->builder, fail_bb);
    if (msg && *msg) {
        LLVMValueRef wfn = LLVMGetNamedFunction(cg->mod, "write");
        if (!wfn) {
            LLVMTypeRef wps[3] = { cg->i32_ty, cg->ptr_ty, cg->i64_ty };
            wfn = LLVMAddFunction(cg->mod, "write", LLVMFunctionType(cg->i64_ty, wps, 3, 0));
        }
        size_t mlen = strlen(msg);
        LLVMValueRef ms = make_const_cstr(cg, msg, mlen);
        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(wfn), wfn,
                       (LLVMValueRef[]){ LLVMConstInt(cg->i32_ty, 2, 0), ms, LLVMConstInt(cg->i64_ty, mlen, 0) },
                       3, "");
    }
    LLVMValueRef tc = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(trap), trap, NULL, 0, "");
    wky_mir_report_attach(cg, tc, site);
    LLVMBuildUnreachable(cg->builder);
    LLVMPositionBuilderAtEnd(cg->builder, ok_bb);
}

static void emit_trap_if_site(MirCodegen *cg, LLVMValueRef fn, LLVMValueRef cond, LLVMMetadataRef site) {
    emit_trap_if_site_msg(cg, fn, cond, site, NULL);
}

void emit_trap_if(MirCodegen *cg, LLVMValueRef fn, LLVMValueRef cond) {
    emit_trap_if_site(cg, fn, cond, NULL);
}

int mir_local_const_in_block(const MirBlock *blk, uint32_t cur_ii,
                                    uint32_t lid, int64_t *val_out) {
    for (int k = (int)cur_ii - 1; k >= 0; --k) {
        const MirInst *p = &blk->insts[k];
        if (p->op == MIR_OP_CONST_INT && p->dst_local == lid) {
            if (p->has_int_imm_hi) return 0;
            *val_out = p->int_imm;
            return 1;
        }
        if (p->dst_local == lid ||
            ((p->op == MIR_OP_STORE || p->op == MIR_OP_REINIT) &&
             p->has_dst_path && p->dst_path.root_local == lid))
            return 0;
    }
    return 0;
}

LLVMValueRef build_entry_alloca(MirCodegen *cg, LLVMValueRef fn,
                                       LLVMTypeRef ty, const MirType *mty, const char *name) {
    LLVMBasicBlockRef saved = LLVMGetInsertBlock(cg->builder);
    LLVMMetadataRef saved_dl = LLVMGetCurrentDebugLocation2(cg->builder);
    LLVMSetCurrentDebugLocation2(cg->builder, NULL);
    LLVMBasicBlockRef entry = LLVMGetEntryBasicBlock(fn);
    LLVMValueRef first = LLVMGetFirstInstruction(entry);
    if (first) LLVMPositionBuilderBefore(cg->builder, first);
    else LLVMPositionBuilderAtEnd(cg->builder, entry);
    if (LLVMGetTypeKind(ty) == LLVMVoidTypeKind) ty = cg->i8_ty;
    LLVMValueRef slot = LLVMBuildAlloca(cg->builder, ty, name);
    if (mty) {
        uint64_t al = wky_cg_type_align(cg, mty);
        if (al > 1) LLVMSetAlignment(slot, (unsigned)al);
    }
    LLVMPositionBuilderAtEnd(cg->builder, saved);
    if (saved_dl) LLVMSetCurrentDebugLocation2(cg->builder, saved_dl);
    return slot;
}

LLVMValueRef eval_sym(MirCodegen *cg, const MirSymExpr *e, LLVMValueRef *slots,
                             const MirFunc *fn) {
    if (!e) return LLVMConstNull(cg->i64_ty);
    switch (e->kind) {
    case MIR_SYM_CONST:
        return LLVMConstInt(cg->i64_ty, (unsigned long long)e->value, 1);
    case MIR_SYM_LOCAL: {
        LLVMTypeRef lt = wky_cg_lower_type(cg, fn->locals[e->local_id].type);
        LLVMValueRef v = LLVMBuildLoad2(cg->builder, lt, slots[e->local_id], "idx");
        if (LLVMGetTypeKind(lt) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(lt) < 64)
            v = is_signed_mir_type(fn->locals[e->local_id].type)
                    ? LLVMBuildSExt(cg->builder, v, cg->i64_ty, "idxs")
                    : LLVMBuildZExt(cg->builder, v, cg->i64_ty, "idxz");
        return v;
    }
    case MIR_SYM_AFFINE: {
        LLVMTypeRef lt = wky_cg_lower_type(cg, fn->locals[e->local_id].type);
        LLVMValueRef v = LLVMBuildLoad2(cg->builder, lt, slots[e->local_id], "idx");
        if (LLVMGetTypeKind(lt) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(lt) < 64)
            v = is_signed_mir_type(fn->locals[e->local_id].type)
                    ? LLVMBuildSExt(cg->builder, v, cg->i64_ty, "idxs")
                    : LLVMBuildZExt(cg->builder, v, cg->i64_ty, "idxz");
        v = LLVMBuildMul(cg->builder, v, LLVMConstInt(cg->i64_ty, (unsigned long long)e->scale, 1), "scaled");
        return LLVMBuildAdd(cg->builder, v, LLVMConstInt(cg->i64_ty, (unsigned long long)e->value, 1), "aff");
    }
    case MIR_SYM_ADD_CONST: {
        LLVMValueRef lhs = eval_sym(cg, e->lhs, slots, fn);
        return LLVMBuildAdd(cg->builder, lhs, LLVMConstInt(cg->i64_ty, (unsigned long long)e->value, 1), "addc");
    }
    case MIR_SYM_MUL_CONST: {
        LLVMValueRef lhs = eval_sym(cg, e->lhs, slots, fn);
        return LLVMBuildMul(cg->builder, lhs, LLVMConstInt(cg->i64_ty, (unsigned long long)e->scale, 1), "mulc");
    }
    case MIR_SYM_UNKNOWN:
        return LLVMConstNull(cg->i64_ty);
    }
    return LLVMConstNull(cg->i64_ty);
}

