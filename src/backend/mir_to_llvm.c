#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#ifdef __APPLE__
#define _DARWIN_C_SOURCE
#endif
#include "backend/mir_backend_internal.h"
#include "still/contract_check.h"
#include "still/delta_expr.h"
#include "support/sha256.h"
#include "wky_runtime_bc.h"
#include <llvm-c/Analysis.h>
#include <llvm-c/BitReader.h>
#include <llvm-c/BitWriter.h>
#include <llvm-c/Error.h>
#include <llvm-c/Linker.h>
#include <llvm-c/Support.h>
#include <llvm-c/Target.h>
#include <llvm-c/Transforms/PassBuilder.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef __APPLE__
#include <sys/sysctl.h>
#endif

static void set_err(char *err_buf, size_t err_cap, const char *msg) {
    if (err_buf && err_cap) snprintf(err_buf, err_cap, "%s", msg ? msg : "unknown error");
}

static char *resolve_native_triple(const char *override_triple, char *err_buf, size_t err_cap) {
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

LLVMTypeRef wky_cg_slice_type(MirCodegen *cg) {
    LLVMTypeRef fields[2] = { cg->ptr_ty, cg->i64_ty };
    return LLVMStructTypeInContext(cg->ctx, fields, 2, 0);
}

LLVMTypeRef wky_cg_vec_type(MirCodegen *cg) {
    LLVMTypeRef fields[3] = { cg->ptr_ty, cg->i64_ty, cg->i64_ty };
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

static uint64_t type_size_depth(MirCodegen *cg, const MirType *t, int depth);
static uint64_t type_align_depth(MirCodegen *cg, const MirType *t, int depth);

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
    case MIR_TY_VIEW_SLICE: case MIR_TY_VEC:
        return 8;
    case MIR_TY_ENUM: {
        const MirEnum *e = mir_find_enum(cg->mir, t->name);
        return (e && e->has_payload) ? 8 : 4;
    }
    case MIR_TY_ARRAY:
        return type_align_depth(cg, t->inner, depth + 1);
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
        return 8;
    case MIR_TY_VIEW_SLICE: return 16;
    case MIR_TY_VEC: return 24;
    case MIR_TY_ARRAY:
        return t->array_len * type_size_depth(cg, t->inner, depth + 1);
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

static void define_enum_layouts(MirCodegen *cg) {
    for (const MirEnum *e = cg->mir->enums; e; e = e->next) (void)define_enum_layout(cg, e);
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

static void define_struct_bodies(MirCodegen *cg) {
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
    case MIR_TY_CALLBACK:   return cg->ptr_ty;
    case MIR_TY_VIEW_SLICE: return wky_cg_slice_type(cg);
    case MIR_TY_VEC:        return wky_cg_vec_type(cg);
    case MIR_TY_ARRAY: {
        LLVMTypeRef elem = wky_cg_lower_type(cg, t->inner);
        if (LLVMGetTypeKind(elem) == LLVMVoidTypeKind) elem = cg->i8_ty;
        return LLVMArrayType2(elem, t->array_len);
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
        return LLVMVoidTypeInContext(cg->ctx);
    }
    return cg->i64_ty;
}

static int is_signed_mir_type(const MirType *t) {
    if (!t) return 1;
    switch (t->kind) {
    case MIR_TY_I8:
    case MIR_TY_I16:
    case MIR_TY_I32:
    case MIR_TY_I64:
        return 1;
    default:
        return 0;
    }
}

static int is_float_mir_type(const MirType *t) {
    return t && (t->kind == MIR_TY_F16 || t->kind == MIR_TY_BF16 ||
                 t->kind == MIR_TY_F32 || t->kind == MIR_TY_F64);
}

static int is_llvm_fp(LLVMTypeKind k) {
    return k == LLVMHalfTypeKind || k == LLVMBFloatTypeKind ||
           k == LLVMFloatTypeKind || k == LLVMDoubleTypeKind;
}

static int is_ptr_like_param(const MirType *t, MirAccessMode mode) {
    if (!t) return 0;
    if (mode == MIR_MODE_READ || mode == MIR_MODE_MUT || mode == MIR_MODE_OUT) return 1;
    return t->kind == MIR_TY_OWNER || t->kind == MIR_TY_HEAP ||
           t->kind == MIR_TY_SHARED || t->kind == MIR_TY_ATOMIC_SHARED ||
           t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_RAW_PTR;
}

static int pass_by_ptr(const MirType *t, MirAccessMode mode) {
    if (!t) return 0;
    if (t->kind == MIR_TY_VIEW_REF || t->kind == MIR_TY_OWNER ||
        t->kind == MIR_TY_HEAP || t->kind == MIR_TY_SHARED ||
        t->kind == MIR_TY_ATOMIC_SHARED || t->kind == MIR_TY_RAW_PTR)
        return 0;
    return (mode == MIR_MODE_MUT || mode == MIR_MODE_OUT ||
            (mode == MIR_MODE_READ && (t->kind == MIR_TY_VEC || t->kind == MIR_TY_STRUCT)) ||
            ((mode == MIR_MODE_READ || mode == MIR_MODE_COPY) && t->kind == MIR_TY_ARRAY));
}

static uint64_t type_byte_size(MirCodegen *cg, LLVMTypeRef ty) {
    if (LLVMGetTypeKind(ty) == LLVMVoidTypeKind) return 1;
    uint64_t sz = LLVMABISizeOfType(cg->target_data, ty);
    return sz ? sz : 1;
}

static void apply_fast_math(const MirFunc *fn, LLVMValueRef inst) {
    if (!fn || !fn->fp_permissions || !inst) return;
    LLVMFastMathFlags fl = LLVMFastMathNone;
    if (fn->fp_permissions & 1u) fl |= LLVMFastMathAllowContract;
    if (fn->fp_permissions & 2u) fl |= LLVMFastMathAllowReassoc;
    if (fn->fp_permissions & 4u) fl |= LLVMFastMathNoNaNs | LLVMFastMathNoInfs;
    LLVMSetFastMathFlags(inst, fl);
}

static void declare_runtime_helpers(MirCodegen *cg) {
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

static LLVMValueRef get_rt_lock_fn(MirCodegen *cg, int is_acq) {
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

static LLVMValueRef get_rt_send_u64_fn(MirCodegen *cg) {
    if (cg->send_u64_fn) return cg->send_u64_fn;
    cg->send_u64_fn = LLVMGetNamedFunction(cg->mod, "wky_rt_send_u64");
    if (!cg->send_u64_fn) {
        LLVMTypeRef ps[1] = { cg->i64_ty };
        cg->send_u64_fn = LLVMAddFunction(cg->mod, "wky_rt_send_u64",
                                          LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), ps, 1, 0));
    }
    return cg->send_u64_fn;
}

static LLVMAtomicOrdering map_llvm_atomic_order(WkyMemOrder o) {
    switch (o) {
    case WKY_ORD_RELAXED: return LLVMAtomicOrderingMonotonic;
    case WKY_ORD_ACQUIRE: return LLVMAtomicOrderingAcquire;
    case WKY_ORD_RELEASE: return LLVMAtomicOrderingRelease;
    case WKY_ORD_ACQ_REL: return LLVMAtomicOrderingAcquireRelease;
    case WKY_ORD_SEQ_CST: return LLVMAtomicOrderingSequentiallyConsistent;
    }
    return LLVMAtomicOrderingSequentiallyConsistent;
}

static LLVMAtomicOrdering map_llvm_cmpxchg_fail_order(WkyMemOrder o) {
    switch (o) {
    case WKY_ORD_SEQ_CST: return LLVMAtomicOrderingSequentiallyConsistent;
    case WKY_ORD_ACQ_REL:
    case WKY_ORD_ACQUIRE: return LLVMAtomicOrderingAcquire;
    default:              return LLVMAtomicOrderingMonotonic;
    }
}

static LLVMValueRef make_const_cstr(MirCodegen *cg, const char *s, size_t len) {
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

static LLVMValueRef get_null_cb_trap_fn(MirCodegen *cg) {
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

static void emit_trap_if_site_msg(MirCodegen *cg, LLVMValueRef fn, LLVMValueRef cond,
                                  LLVMMetadataRef site, const char *msg) {
    LLVMValueRef trap = get_wky_trap_fn(cg);
    LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(cg->ctx, fn, "trap");
    LLVMBasicBlockRef ok_bb = LLVMAppendBasicBlockInContext(cg->ctx, fn, "ok");
    LLVMValueRef br = LLVMBuildCondBr(cg->builder, cond, fail_bb, ok_bb);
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

static void emit_trap_if(MirCodegen *cg, LLVMValueRef fn, LLVMValueRef cond) {
    emit_trap_if_site(cg, fn, cond, NULL);
}

static int mir_local_const_in_block(const MirBlock *blk, uint32_t cur_ii,
                                    uint32_t lid, int64_t *val_out) {
    for (int k = (int)cur_ii - 1; k >= 0; --k) {
        const MirInst *p = &blk->insts[k];
        if (p->op == MIR_OP_CONST_INT && p->dst_local == lid) {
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

static LLVMValueRef build_entry_alloca(MirCodegen *cg, LLVMValueRef fn,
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

static LLVMValueRef eval_sym(MirCodegen *cg, const MirSymExpr *e, LLVMValueRef *slots,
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

static LLVMValueRef resolve_path_addr_ex(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                                         const MirPath *p, const MirType **out_type,
                                         LLVMValueRef ll_fn, int proved_bounds,
                                         uint32_t line, uint32_t col) {
    const MirType *ty = fn->locals[p->root_local].type;
    LLVMValueRef addr = slots[p->root_local];
    for (uint32_t i = 0; i < p->proj_count; ++i) {
        const MirProj *pr = &p->projs[i];
        if (pr->kind == MIR_PROJ_FIELD) {
            while (ty && (ty->kind == MIR_TY_VIEW_REF || ty->kind == MIR_TY_OWNER ||
                          ty->kind == MIR_TY_HEAP || ty->kind == MIR_TY_RAW_PTR)) {
                addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "ptr_fld");
                ty = ty->inner;
            }
            const MirStruct *ms = (ty && ty->kind == MIR_TY_STRUCT) ? mir_find_struct(cg->mir, ty->name) : NULL;
            MirStructLayout *lay = ms ? wky_cg_struct_layout(cg, ms->name) : NULL;
            if (ms && ms->is_c_union) {
                /* Union members all reside at byte offset 0! */
            } else if (lay && pr->field_index < ms->field_count) {
                addr = LLVMBuildStructGEP2(cg->builder, lay->llvm_ty, addr,
                                           lay->llvm_field_indices[pr->field_index], "fld");
            } else {
                LLVMTypeRef st = wky_cg_lower_type(cg, ty);
                addr = LLVMBuildStructGEP2(cg->builder, st, addr, pr->field_index, "fld");
            }
            ty = (ms && pr->field_index < ms->field_count) ? ms->fields[pr->field_index].type : NULL;
        } else if (pr->kind == MIR_PROJ_INDEX) {
            LLVMValueRef idx = eval_sym(cg, &pr->index_expr, slots, fn);
            if (ty && ty->kind == MIR_TY_VIEW_REF && ty->inner) {
                addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "ref_arr");
                ty = ty->inner;
            }
            if (ty && ty->kind == MIR_TY_ARRAY) {
                int static_ok = (LLVMIsAConstantInt(idx) && LLVMConstIntGetZExtValue(idx) < ty->array_len);
                if (static_ok) {
                    (void)wky_mir_report_site(cg, fn->name, line, col, "bounds_check",
                                              "index out of bounds", "constant index proved within fixed array length");
                } else if (proved_bounds || cg->mir->bounds_check_mode < 0) {
                    (void)wky_mir_report_site(cg, fn->name, line, col, "bounds_check",
                                              "index out of bounds",
                                              proved_bounds ? "discharged by MIR/SMT contract verification" : "disabled by --bounds-check=never");
                } else {
                    LLVMMetadataRef site = wky_mir_report_site(cg, fn->name, line, col, "bounds_check",
                                                               "index out of bounds", NULL);
                    LLVMValueRef len_val = LLVMConstInt(cg->i64_ty, ty->array_len, 0);
                    LLVMValueRef oob = LLVMBuildICmp(cg->builder, LLVMIntUGE, idx, len_val, "aoob");
                    wky_mir_report_attach(cg, oob, site);
                    emit_trap_if_site_msg(cg, ll_fn, oob, site, "Whisky: trap: index out of bounds\n");
                }
                LLVMTypeRef at = wky_cg_lower_type(cg, ty);
                LLVMValueRef zero = LLVMConstNull(cg->i64_ty);
                LLVMValueRef idxs[2] = { zero, idx };
                addr = LLVMBuildGEP2(cg->builder, at, addr, idxs, 2, "aelem");
                ty = ty->inner;
            } else if (ty && ty->kind == MIR_TY_VEC) {
                LLVMTypeRef vt = wky_cg_vec_type(cg);
                LLVMValueRef data_ptr = LLVMBuildLoad2(cg->builder, cg->ptr_ty,
                    LLVMBuildStructGEP2(cg->builder, vt, addr, 0, "vdata_p"), "vdata");
                if (!proved_bounds && cg->mir->bounds_check_mode >= 0) {
                    LLVMMetadataRef site = wky_mir_report_site(cg, fn->name, line, col, "bounds_check",
                                                               "index out of bounds", NULL);
                    LLVMValueRef len_val = LLVMBuildLoad2(cg->builder, cg->i64_ty,
                        LLVMBuildStructGEP2(cg->builder, vt, addr, 1, "vlen_p"), "vlen");
                    LLVMValueRef oob = LLVMBuildICmp(cg->builder, LLVMIntUGE, idx, len_val, "voob");
                    wky_mir_report_attach(cg, oob, site);
                    emit_trap_if_site_msg(cg, ll_fn, oob, site, "Whisky: trap: index out of bounds\n");
                }
                LLVMTypeRef et = wky_cg_lower_type(cg, ty->inner);
                if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
                addr = LLVMBuildGEP2(cg->builder, et, data_ptr, &idx, 1, "velem");
                ty = ty->inner;
            } else if (ty && ty->kind == MIR_TY_VIEW_SLICE) {
                LLVMTypeRef st = wky_cg_slice_type(cg);
                LLVMValueRef data_ptr = LLVMBuildLoad2(cg->builder, cg->ptr_ty,
                    LLVMBuildStructGEP2(cg->builder, st, addr, 0, "sdata_p"), "sdata");
                if (!proved_bounds && cg->mir->bounds_check_mode >= 0) {
                    LLVMMetadataRef site = wky_mir_report_site(cg, fn->name, line, col, "bounds_check",
                                                               "index out of bounds", NULL);
                    LLVMValueRef len_val = LLVMBuildLoad2(cg->builder, cg->i64_ty,
                        LLVMBuildStructGEP2(cg->builder, st, addr, 1, "slen_p"), "slen");
                    LLVMValueRef oob = LLVMBuildICmp(cg->builder, LLVMIntUGE, idx, len_val, "soob");
                    wky_mir_report_attach(cg, oob, site);
                    emit_trap_if_site_msg(cg, ll_fn, oob, site, "Whisky: trap: slice index out of bounds\n");
                }
                LLVMTypeRef et = wky_cg_lower_type(cg, ty->inner);
                if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
                addr = LLVMBuildGEP2(cg->builder, et, data_ptr, &idx, 1, "selem");
                ty = ty->inner;
            } else if (ty && (ty->kind == MIR_TY_OWNER || ty->kind == MIR_TY_HEAP || ty->kind == MIR_TY_RAW_PTR)) {
                LLVMValueRef data_ptr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "optr");
                LLVMTypeRef et = wky_cg_lower_type(cg, ty->inner);
                if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
                addr = LLVMBuildGEP2(cg->builder, et, data_ptr, &idx, 1, "oelem");
                ty = ty->inner;
            }
        } else if (pr->kind == MIR_PROJ_DEREF) {
            addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "deref");
            if (ty) ty = ty->inner;
        }
    }
    if (out_type) *out_type = ty;
    return addr;
}

static LLVMValueRef resolve_path_addr(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                                      const MirPath *p, const MirType **out_type, LLVMValueRef ll_fn) {
    return resolve_path_addr_ex(cg, fn, slots, p, out_type, ll_fn, 0, 0, 0);
}

static LLVMValueRef load_path_ex(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                                 const MirPath *p, LLVMValueRef ll_fn, int proved_bounds,
                                 uint32_t line, uint32_t col) {
    const MirType *ty = NULL;
    LLVMValueRef addr = resolve_path_addr_ex(cg, fn, slots, p, &ty, ll_fn, proved_bounds, line, col);
    LLVMTypeRef lt = wky_cg_lower_type(cg, ty);
    if (LLVMGetTypeKind(lt) == LLVMVoidTypeKind) return LLVMConstNull(cg->i8_ty);
    return LLVMBuildLoad2(cg->builder, lt, addr, "ld");
}

static LLVMValueRef load_path(MirCodegen *cg, const MirFunc *fn, LLVMValueRef *slots,
                              const MirPath *p, LLVMValueRef ll_fn) {
    return load_path_ex(cg, fn, slots, p, ll_fn, 0, 0, 0);
}

static LLVMValueRef coerce_val(MirCodegen *cg, LLVMValueRef val, LLVMTypeRef dst_ty, int is_signed) {
    LLVMTypeRef src_ty = LLVMTypeOf(val);
    if (src_ty == dst_ty) return val;
    LLVMTypeKind sk = LLVMGetTypeKind(src_ty), dk = LLVMGetTypeKind(dst_ty);
    if (sk == LLVMIntegerTypeKind && dk == LLVMIntegerTypeKind) {
        unsigned sw = LLVMGetIntTypeWidth(src_ty), dw = LLVMGetIntTypeWidth(dst_ty);
        if (dw == 1) return LLVMBuildICmp(cg->builder, LLVMIntNE, val, LLVMConstNull(src_ty), "tobool");
        if (dw > sw) return is_signed ? LLVMBuildSExt(cg->builder, val, dst_ty, "sext")
                                      : LLVMBuildZExt(cg->builder, val, dst_ty, "zext");
        return LLVMBuildTrunc(cg->builder, val, dst_ty, "trunc");
    }
    if (sk == LLVMIntegerTypeKind && is_llvm_fp(dk))
        return is_signed ? LLVMBuildSIToFP(cg->builder, val, dst_ty, "sitofp")
                         : LLVMBuildUIToFP(cg->builder, val, dst_ty, "uitofp");
    if (is_llvm_fp(sk) && dk == LLVMIntegerTypeKind) {
        if (LLVMGetIntTypeWidth(dst_ty) == 1)
            return LLVMBuildFCmp(cg->builder, LLVMRealUNE, val, LLVMConstNull(src_ty), "fptobool");
        return is_signed ? LLVMBuildFPToSI(cg->builder, val, dst_ty, "fptosi")
                         : LLVMBuildFPToUI(cg->builder, val, dst_ty, "fptoui");
    }
    if (is_llvm_fp(sk) && is_llvm_fp(dk)) {
        unsigned sb = LLVMSizeOfTypeInBits(cg->target_data, src_ty);
        unsigned db = LLVMSizeOfTypeInBits(cg->target_data, dst_ty);
        if (db > sb) return LLVMBuildFPExt(cg->builder, val, dst_ty, "fpext");
        if (db < sb) return LLVMBuildFPTrunc(cg->builder, val, dst_ty, "fptrunc");
        /* f16 <-> bf16 via f32 */
        LLVMValueRef mid = LLVMBuildFPExt(cg->builder, val, LLVMFloatTypeInContext(cg->ctx), "fpmid");
        return LLVMBuildFPTrunc(cg->builder, mid, dst_ty, "fptr");
    }
    if (sk == LLVMPointerTypeKind && dk == LLVMIntegerTypeKind) {
        if (LLVMGetIntTypeWidth(dst_ty) == 1)
            return LLVMBuildIsNotNull(cg->builder, val, "pbool");
        return LLVMBuildPtrToInt(cg->builder, val, dst_ty, "p2i");
    }
    if (sk == LLVMIntegerTypeKind && dk == LLVMPointerTypeKind)
        return LLVMBuildIntToPtr(cg->builder, val, dst_ty, "i2p");
    /* String / slice `{ ptr, i64 }` coerced to raw `ptr` for C FFI or print runtime */
    if (sk == LLVMStructTypeKind && dk == LLVMPointerTypeKind &&
        LLVMCountStructElementTypes(src_ty) >= 1 &&
        LLVMGetTypeKind(LLVMStructGetTypeAtIndex(src_ty, 0)) == LLVMPointerTypeKind) {
        return LLVMBuildExtractValue(cg->builder, val, 0, "sl_ptr");
    }
    return val;
}

static LLVMValueRef emit_numeric_conversion(MirCodegen *cg, LLVMValueRef fn, LLVMValueRef value,
                                             const MirType *from, const MirType *to, int policy) {
    LLVMTypeRef src = LLVMTypeOf(value);
    LLVMTypeRef dst = wky_cg_lower_type(cg, to);
    int from_signed = is_signed_mir_type(from), to_signed = is_signed_mir_type(to);
    if (policy == MIR_CAST_CHECKED) {
        LLVMValueRef invalid;
        if (is_float_mir_type(from)) {
            unsigned bits = LLVMGetIntTypeWidth(dst) - (unsigned)to_signed;
            double limit = bits == 64 ? 0x1p64 : (double)(UINT64_C(1) << bits);
            LLVMTypeRef cmp_ty = LLVMDoubleTypeInContext(cg->ctx);
            LLVMValueRef v = coerce_val(cg, value, cmp_ty, 0);
            LLVMValueRef lower = LLVMConstReal(cmp_ty, to_signed ? -limit : 0.0);
            LLVMValueRef upper = LLVMConstReal(cmp_ty, limit);
            LLVMValueRef too_low = LLVMBuildFCmp(cg->builder, LLVMRealULT, v, lower, "conv_lt");
            LLVMValueRef too_high = LLVMBuildFCmp(cg->builder, LLVMRealOGE, v, upper, "conv_ge");
            invalid = LLVMBuildOr(cg->builder, too_low, too_high, "conv_outside");
        } else {
            /* An extra sign bit allows signed and unsigned 64-bit values
             * to be compared in the same mathematical range. */
            LLVMTypeRef wide = LLVMIntTypeInContext(cg->ctx, 65);
            LLVMValueRef wsrc = coerce_val(cg, value, wide, from_signed);
            LLVMValueRef converted = coerce_val(cg, value, dst, from_signed);
            LLVMValueRef wdst = coerce_val(cg, converted, wide, to_signed);
            invalid = LLVMBuildICmp(cg->builder, LLVMIntNE, wsrc, wdst, "conv_outside");
        }
        emit_trap_if_site_msg(cg, fn, invalid, NULL, "Whisky: trap: numeric conversion out of range\n");
    } else if (policy == MIR_CAST_LOSSY && is_float_mir_type(from)) {
        const char *name = to_signed ? "llvm.fptosi.sat" : "llvm.fptoui.sat";
        LLVMTypeRef types[] = { dst, src };
        LLVMValueRef intrinsic = LLVMGetIntrinsicDeclaration(cg->mod,
            LLVMLookupIntrinsicID(name, strlen(name)), types, 2);
        return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(intrinsic), intrinsic, &value, 1, "lossy_float");
    }
    return coerce_val(cg, value, dst, is_float_mir_type(from) ? to_signed : from_signed);
}

/* Grow only on success. A zero-sized element still needs a non-null
 * allocation, and all byte offsets must fit the signed address range. */
static LLVMValueRef emit_vec_reserve(MirCodegen *cg, LLVMValueRef ll_fn,
                                    LLVMValueRef vec_slot, const MirType *elem_type,
                                    LLVMValueRef requested) {
    LLVMTypeRef vt = wky_cg_vec_type(cg);
    uint64_t size = type_byte_size(cg, wky_cg_lower_type(cg, elem_type));
    if (!size) size = 1;
    LLVMValueRef data_p = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 0, "data_slot");
    LLVMValueRef cap_p = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 2, "capacity_slot");
    LLVMValueRef capacity = LLVMBuildLoad2(cg->builder, cg->i64_ty, cap_p, "capacity");
    LLVMBasicBlockRef start = LLVMGetInsertBlock(cg->builder);
    LLVMBasicBlockRef check = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "reserve_check");
    LLVMBasicBlockRef alloc = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "reserve_alloc");
    LLVMBasicBlockRef store = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "reserve_store");
    LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "reserve_done");
    LLVMBuildCondBr(cg->builder,
        LLVMBuildICmp(cg->builder, LLVMIntUGT, requested, capacity, "reserve_grow"), check, done);
    LLVMPositionBuilderAtEnd(cg->builder, check);
    LLVMValueRef limit = LLVMConstInt(cg->i64_ty, INT64_MAX / size, 0);
    LLVMBuildCondBr(cg->builder,
        LLVMBuildICmp(cg->builder, LLVMIntULE, requested, limit, "reserve_fits"), alloc, done);
    LLVMPositionBuilderAtEnd(cg->builder, alloc);
    LLVMValueRef bytes = LLVMBuildMul(cg->builder, requested, LLVMConstInt(cg->i64_ty, size, 0), "reserve_bytes");
    LLVMValueRef old_data = LLVMBuildLoad2(cg->builder, cg->ptr_ty, data_p, "old_data");
    LLVMValueRef data = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->realloc_fn),
                                      cg->realloc_fn, (LLVMValueRef[]){old_data, bytes}, 2, "reserved_data");
    LLVMBuildCondBr(cg->builder, LLVMBuildIsNull(cg->builder, data, "reserve_oom"), done, store);
    LLVMPositionBuilderAtEnd(cg->builder, store);
    LLVMBuildStore(cg->builder, data, data_p);
    LLVMBuildStore(cg->builder, requested, cap_p);
    LLVMBuildBr(cg->builder, done);
    LLVMPositionBuilderAtEnd(cg->builder, done);
    LLVMValueRef result = LLVMBuildPhi(cg->builder, cg->i1_ty, "reserved");
    LLVMValueRef yes = LLVMConstInt(cg->i1_ty, 1, 0);
    LLVMValueRef no = LLVMConstNull(cg->i1_ty);
    LLVMAddIncoming(result, (LLVMValueRef[]){yes, no, no, yes},
                    (LLVMBasicBlockRef[]){start, check, alloc, store}, 4);
    return result;
}

static void emit_vec_push(MirCodegen *cg, LLVMValueRef ll_fn, LLVMValueRef vec_slot,
                          const MirType *elem_mir_ty, LLVMValueRef elem_val) {
    LLVMTypeRef vt = wky_cg_vec_type(cg);
    LLVMTypeRef et = wky_cg_lower_type(cg, elem_mir_ty);
    if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
    uint64_t esize = type_byte_size(cg, et);
    if (!esize) esize = 1;

    LLVMValueRef data_p = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 0, "vdp");
    LLVMValueRef len_p  = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 1, "vlp");
    LLVMValueRef cap_p  = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 2, "vcp");

    LLVMValueRef len = LLVMBuildLoad2(cg->builder, cg->i64_ty, len_p, "len");
    LLVMValueRef cap = LLVMBuildLoad2(cg->builder, cg->i64_ty, cap_p, "cap");
    LLVMValueRef need_grow = LLVMBuildICmp(cg->builder, LLVMIntEQ, len, cap, "need_grow");

    LLVMBasicBlockRef grow_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_grow");
    LLVMBasicBlockRef store_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vec_store");
    LLVMBuildCondBr(cg->builder, need_grow, grow_bb, store_bb);

    LLVMPositionBuilderAtEnd(cg->builder, grow_bb);
    LLVMValueRef is_zero = LLVMBuildICmp(cg->builder, LLVMIntEQ, cap, LLVMConstNull(cg->i64_ty), "is0");
    LLVMValueRef doubled = LLVMBuildMul(cg->builder, cap, LLVMConstInt(cg->i64_ty, 2, 0), "cap2");
    LLVMValueRef new_cap = LLVMBuildSelect(cg->builder, is_zero, LLVMConstInt(cg->i64_ty, 8, 0), doubled, "new_cap");
    LLVMValueRef ov_cap = LLVMBuildICmp(cg->builder, LLVMIntULE, new_cap, cap, "cap_ov");
    LLVMValueRef cap_check = LLVMBuildAnd(cg->builder, LLVMBuildNot(cg->builder, is_zero, "nz"), ov_cap, "bad_cap");
    emit_trap_if(cg, ll_fn, cap_check);
    LLVMValueRef fits = LLVMConstInt(cg->i64_ty, INT64_MAX / esize, 0);
    emit_trap_if(cg, ll_fn, LLVMBuildICmp(cg->builder, LLVMIntUGT, new_cap, fits, "vec_capacity_overflow"));
    LLVMValueRef bytes = LLVMBuildMul(cg->builder, new_cap, LLVMConstInt(cg->i64_ty, esize, 0), "vec_bytes");
    LLVMValueRef old_ptr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, data_p, "old_ptr");
    LLVMValueRef new_ptr = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->realloc_fn),
        cg->realloc_fn, (LLVMValueRef[]){ old_ptr, bytes }, 2, "new_ptr");
    emit_trap_if(cg, ll_fn, LLVMBuildIsNull(cg->builder, new_ptr, "oom"));
    LLVMBuildStore(cg->builder, new_ptr, data_p);
    LLVMBuildStore(cg->builder, new_cap, cap_p);
    LLVMBuildBr(cg->builder, store_bb);

    LLVMPositionBuilderAtEnd(cg->builder, store_bb);
    LLVMValueRef data = LLVMBuildLoad2(cg->builder, cg->ptr_ty, data_p, "data");
    LLVMValueRef slot = LLVMBuildGEP2(cg->builder, et, data, &len, 1, "elem_slot");
    LLVMBuildStore(cg->builder, coerce_val(cg, elem_val, et, is_signed_mir_type(elem_mir_ty)), slot);
    LLVMBuildStore(cg->builder, LLVMBuildAdd(cg->builder, len, LLVMConstInt(cg->i64_ty, 1, 0), "nlen"), len_p);
}

static LLVMTypeRef enum_payload_type(MirCodegen *cg, const MirEnumVariant *variant) {
    LLVMTypeRef fields[16];
    for (uint32_t i = 0; i < variant->payload_count; ++i)
        fields[i] = wky_cg_lower_type(cg, variant->payload_types[i]);
    return LLVMStructTypeInContext(cg->ctx, fields, variant->payload_count, 0);
}

static void emit_drop_value(MirCodegen *cg, LLVMValueRef ll_fn,
                            LLVMValueRef addr, const MirType *ty, unsigned depth) {
    if (!ty || depth > 32) return;
    switch (ty->kind) {
    case MIR_TY_OWNER:
    case MIR_TY_HEAP: {
        LLVMValueRef p = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "drop_p");
        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->free_fn), cg->free_fn, &p, 1, "");
        LLVMBuildStore(cg->builder, LLVMConstNull(cg->ptr_ty), addr);
        break;
    }
    case MIR_TY_SHARED:
    case MIR_TY_ATOMIC_SHARED: {
        LLVMValueRef p = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "rc_p");
        LLVMValueRef is_null = LLVMBuildIsNull(cg->builder, p, "rc_null");
        LLVMBasicBlockRef dec_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "rc_dec");
        LLVMBasicBlockRef free_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "rc_free");
        LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "rc_done");
        LLVMBuildCondBr(cg->builder, is_null, done_bb, dec_bb);
        LLVMPositionBuilderAtEnd(cg->builder, dec_bb);
        LLVMValueRef next_rc;
        if (ty->kind == MIR_TY_ATOMIC_SHARED) {
            LLVMValueRef old = LLVMBuildAtomicRMW(cg->builder, LLVMAtomicRMWBinOpSub, p,
                LLVMConstInt(cg->i64_ty, 1, 0), LLVMAtomicOrderingAcquireRelease, 0);
            next_rc = LLVMBuildSub(cg->builder, old, LLVMConstInt(cg->i64_ty, 1, 0), "arc_rem");
        } else {
            LLVMValueRef cur = LLVMBuildLoad2(cg->builder, cg->i64_ty, p, "rc_cur");
            next_rc = LLVMBuildSub(cg->builder, cur, LLVMConstInt(cg->i64_ty, 1, 0), "rc_rem");
            LLVMBuildStore(cg->builder, next_rc, p);
        }
        LLVMBuildCondBr(cg->builder,
            LLVMBuildICmp(cg->builder, LLVMIntEQ, next_rc, LLVMConstNull(cg->i64_ty), "rc_zero"),
            free_bb, done_bb);
        LLVMPositionBuilderAtEnd(cg->builder, free_bb);
        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->free_fn), cg->free_fn, &p, 1, "");
        LLVMBuildBr(cg->builder, done_bb);
        LLVMPositionBuilderAtEnd(cg->builder, done_bb);
        LLVMBuildStore(cg->builder, LLVMConstNull(cg->ptr_ty), addr);
        break;
    }
    case MIR_TY_VEC: {
        LLVMTypeRef vt = wky_cg_vec_type(cg);
        LLVMValueRef dp = LLVMBuildStructGEP2(cg->builder, vt, addr, 0, "vdp");
        LLVMValueRef lp = LLVMBuildStructGEP2(cg->builder, vt, addr, 1, "vlp");
        LLVMValueRef data = LLVMBuildLoad2(cg->builder, cg->ptr_ty, dp, "vdrop_p");
        if (ty->inner && mir_type_contains_owner(cg->mir, ty->inner)) {
            LLVMValueRef len = LLVMBuildLoad2(cg->builder, cg->i64_ty, lp, "vdrop_len");
            LLVMTypeRef et = wky_cg_lower_type(cg, ty->inner);
            LLVMValueRef idx_slot = build_entry_alloca(cg, ll_fn, cg->i64_ty, NULL, "vdrop_i");
            LLVMBuildStore(cg->builder, LLVMConstNull(cg->i64_ty), idx_slot);
            LLVMBasicBlockRef hdr = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vdrop_hdr");
            LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vdrop_body");
            LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "vdrop_done");
            LLVMBuildBr(cg->builder, hdr);
            LLVMPositionBuilderAtEnd(cg->builder, hdr);
            LLVMValueRef iv = LLVMBuildLoad2(cg->builder, cg->i64_ty, idx_slot, "vi");
            LLVMBuildCondBr(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntULT, iv, len, "vmore"), body, done);
            LLVMPositionBuilderAtEnd(cg->builder, body);
            LLVMValueRef elem_addr = LLVMBuildGEP2(cg->builder, et, data, &iv, 1, "vdrop_el");
            emit_drop_value(cg, ll_fn, elem_addr, ty->inner, depth + 1);
            LLVMBuildStore(cg->builder, LLVMBuildAdd(cg->builder, iv, LLVMConstInt(cg->i64_ty, 1, 0), "vi1"), idx_slot);
            LLVMBuildBr(cg->builder, hdr);
            LLVMPositionBuilderAtEnd(cg->builder, done);
        }
        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->free_fn), cg->free_fn, &data, 1, "");
        LLVMBuildStore(cg->builder, LLVMConstNull(vt), addr);
        break;
    }
    case MIR_TY_STRUCT: {
        const MirStruct *st = mir_find_struct(cg->mir, ty->name);
        if (!st || st->is_c_union) break;
        MirStructLayout *lay = wky_cg_struct_layout(cg, st->name);
        LLVMTypeRef lt = lay ? lay->llvm_ty : wky_cg_lower_type(cg, ty);
        if (st->destructor) {
            LLVMValueRef flag = LLVMBuildStructGEP2(cg->builder, lt, addr, lay->destructor_flag_index, "cleanup_flag");
            LLVMValueRef active = LLVMBuildLoad2(cg->builder, cg->i8_ty, flag, "cleanup_active");
            LLVMBasicBlockRef run = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "cleanup_run");
            LLVMBasicBlockRef fields = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "cleanup_fields");
            LLVMBuildCondBr(cg->builder, LLVMBuildIsNotNull(cg->builder, active, "cleanup_needed"), run, fields);
            LLVMPositionBuilderAtEnd(cg->builder, run);
            LLVMBuildStore(cg->builder, LLVMConstNull(cg->i8_ty), flag);
            LLVMValueRef hook = LLVMGetNamedFunction(cg->mod, st->destructor->name);
            LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(hook), hook, &addr, 1, "");
            LLVMBuildBr(cg->builder, fields);
            LLVMPositionBuilderAtEnd(cg->builder, fields);
        }
        for (uint32_t i = st->field_count; i; --i) {
            uint32_t fi = i - 1;
            if (!mir_type_has_heap_drop(cg->mir, st->fields[fi].type)) continue;
            uint32_t lfi = lay ? lay->llvm_field_indices[fi] : fi;
            LLVMValueRef fa = LLVMBuildStructGEP2(cg->builder, lt, addr, lfi, "fdrop");
            emit_drop_value(cg, ll_fn, fa, st->fields[fi].type, depth + 1);
        }
        break;
    }
    case MIR_TY_ARRAY: {
        if (!ty->inner || !mir_type_contains_owner(cg->mir, ty->inner)) break;
        LLVMTypeRef at = wky_cg_lower_type(cg, ty);
        LLVMValueRef zero = LLVMConstNull(cg->i64_ty);
        for (uint64_t i = 0; i < ty->array_len; ++i) {
            LLVMValueRef idxs[2] = { zero, LLVMConstInt(cg->i64_ty, i, 0) };
            LLVMValueRef ea = LLVMBuildGEP2(cg->builder, at, addr, idxs, 2, "adrop");
            emit_drop_value(cg, ll_fn, ea, ty->inner, depth + 1);
        }
        break;
    }
    case MIR_TY_OPTION:
    case MIR_TY_RESULT:
    case MIR_TY_ENUM: {
        if (!mir_type_has_heap_drop(cg->mir, ty)) break;
        const MirEnum *en = ty->kind == MIR_TY_ENUM ? mir_find_enum(cg->mir, ty->name) : NULL;
        LLVMTypeRef layout = wky_cg_lower_type(cg, ty);
        LLVMTypeRef tag_ty = LLVMStructGetTypeAtIndex(layout, 0);
        LLVMValueRef tag_addr = LLVMBuildStructGEP2(cg->builder, layout, addr, 0, "drop_tag_p");
        LLVMValueRef tag = LLVMBuildLoad2(cg->builder, tag_ty, tag_addr, "drop_tag");
        LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "drop_done");
        uint32_t count = en ? en->variant_count : (ty->kind == MIR_TY_OPTION ? 1 : 2);
        LLVMValueRef dispatch = LLVMBuildSwitch(cg->builder, tag, done, count);
        for (uint32_t i = 0; i < count; ++i) {
            MirType *const *fields;
            LLVMValueRef payload_addr = addr;
            LLVMTypeRef payload_layout = layout;
            uint32_t first = 0, field_count = 1;
            int64_t variant_tag = i == 0 ? 1 : 0;
            MirType *payload = i == 0 ? ty->inner : ty->error;
            if (en) {
                const MirEnumVariant *variant = &en->variants[i];
                fields = variant->payload_types;
                variant_tag = variant->tag;
                field_count = variant->payload_count;
            } else {
                fields = &payload;
                first = i + 1;
            }
            int needs_drop = 0;
            for (uint32_t j = 0; j < field_count; ++j)
                needs_drop |= mir_type_has_heap_drop(cg->mir, fields[j]);
            if (!needs_drop) continue;
            LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "drop_payload");
            LLVMAddCase(dispatch, LLVMConstInt(tag_ty, (uint64_t)variant_tag, 1), body);
            LLVMPositionBuilderAtEnd(cg->builder, body);
            if (en) {
                payload_addr = LLVMBuildStructGEP2(cg->builder, layout, addr, 1, "drop_payload_p");
                payload_layout = enum_payload_type(cg, &en->variants[i]);
            }
            for (uint32_t j = 0; j < field_count; ++j) {
                if (!mir_type_has_heap_drop(cg->mir, fields[j])) continue;
                LLVMValueRef field = LLVMBuildStructGEP2(cg->builder, payload_layout, payload_addr,
                                                          first + j, "drop_field");
                emit_drop_value(cg, ll_fn, field, fields[j], depth + 1);
            }
            LLVMBuildBr(cg->builder, done);
        }
        LLVMPositionBuilderAtEnd(cg->builder, done);
        LLVMBuildStore(cg->builder, LLVMConstNull(layout), addr);
        break;
    }
    default:
        break;
    }
}

static void zero_if_owning(MirCodegen *cg, LLVMValueRef addr, const MirType *ty) {
    if (!ty || !mir_type_contains_owner(cg->mir, ty)) return;
    LLVMTypeRef lt = wky_cg_lower_type(cg, ty);
    if (LLVMGetTypeKind(lt) != LLVMVoidTypeKind)
        LLVMBuildStore(cg->builder, LLVMConstNull(lt), addr);
}

static LLVMValueRef emit_vec_pop(MirCodegen *cg, LLVMValueRef ll_fn, LLVMValueRef vec_slot,
                                 const MirType *elem_mir_ty) {
    LLVMTypeRef vt = wky_cg_vec_type(cg);
    LLVMTypeRef et = wky_cg_lower_type(cg, elem_mir_ty);
    if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
    LLVMValueRef data_p = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 0, "vdp");
    LLVMValueRef len_p  = LLVMBuildStructGEP2(cg->builder, vt, vec_slot, 1, "vlp");
    LLVMValueRef len = LLVMBuildLoad2(cg->builder, cg->i64_ty, len_p, "len");
    emit_trap_if(cg, ll_fn, LLVMBuildICmp(cg->builder, LLVMIntEQ, len, LLVMConstNull(cg->i64_ty), "empty"));
    LLVMValueRef nlen = LLVMBuildSub(cg->builder, len, LLVMConstInt(cg->i64_ty, 1, 0), "nlen");
    LLVMBuildStore(cg->builder, nlen, len_p);
    LLVMValueRef data = LLVMBuildLoad2(cg->builder, cg->ptr_ty, data_p, "data");
    LLVMValueRef slot = LLVMBuildGEP2(cg->builder, et, data, &nlen, 1, "pop_slot");
    return LLVMBuildLoad2(cg->builder, et, slot, "popped");
}

static void extract_slice_ptr_len(MirCodegen *cg, LLVMValueRef addr, const MirType *sty,
                                  LLVMValueRef *ptr_out, LLVMValueRef *len_out) {
    if (sty && sty->kind == MIR_TY_VIEW_REF && sty->inner) {
        addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "ref_sl");
        sty = sty->inner;
    }
    if (sty && sty->kind == MIR_TY_VIEW_SLICE) {
        LLVMTypeRef st = wky_cg_slice_type(cg);
        *ptr_out = LLVMBuildLoad2(cg->builder, cg->ptr_ty, LLVMBuildStructGEP2(cg->builder, st, addr, 0, "sp"), "sptr");
        *len_out = LLVMBuildLoad2(cg->builder, cg->i64_ty, LLVMBuildStructGEP2(cg->builder, st, addr, 1, "sl"), "slen");
    } else if (sty && sty->kind == MIR_TY_VEC) {
        LLVMTypeRef vt = wky_cg_vec_type(cg);
        *ptr_out = LLVMBuildLoad2(cg->builder, cg->ptr_ty, LLVMBuildStructGEP2(cg->builder, vt, addr, 0, "vp"), "vptr");
        *len_out = LLVMBuildLoad2(cg->builder, cg->i64_ty, LLVMBuildStructGEP2(cg->builder, vt, addr, 1, "vl"), "vlen");
    } else if (sty && sty->kind == MIR_TY_ARRAY) {
        *ptr_out = addr;
        *len_out = LLVMConstInt(cg->i64_ty, sty->array_len, 0);
    } else {
        *ptr_out = addr;
        *len_out = LLVMConstInt(cg->i64_ty, 0, 0);
    }
}

static LLVMValueRef emit_reduction_intrinsic(MirCodegen *cg, LLVMValueRef ll_fn,
                                             const char *op, const MirType *elem_ty,
                                             LLVMValueRef ptr0, LLVMValueRef len0,
                                             LLVMValueRef ptr1, LLVMValueRef len1,
                                             const MirType *ret_ty) {
    LLVMTypeRef et = wky_cg_lower_type(cg, elem_ty ? elem_ty : ret_ty);
    LLVMTypeRef rt = wky_cg_lower_type(cg, ret_ty);
    int is_fp = is_float_mir_type(elem_ty ? elem_ty : ret_ty);
    int is_sgn = is_signed_mir_type(elem_ty ? elem_ty : ret_ty);
    int is_dot = !strcmp(op, "dot");
    int keep_elem = !strcmp(op, "max") || !strcmp(op, "min");

    LLVMValueRef trip = len0;
    if (is_dot) {
        LLVMValueRef lt = LLVMBuildICmp(cg->builder, LLVMIntULT, len0, len1, "dlt");
        trip = LLVMBuildSelect(cg->builder, lt, len0, len1, "trip");
    }
    LLVMValueRef acc_slot = build_entry_alloca(cg, ll_fn, rt, NULL, "red_acc");
    LLVMValueRef idx_slot = build_entry_alloca(cg, ll_fn, cg->i64_ty, NULL, "red_i");
    LLVMBuildStore(cg->builder, LLVMConstNull(cg->i64_ty), idx_slot);

    LLVMBasicBlockRef hdr = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "red_hdr");
    LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "red_body");
    LLVMBasicBlockRef exit_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "red_exit");

    LLVMValueRef has_any = LLVMBuildICmp(cg->builder, LLVMIntUGT, trip, LLVMConstNull(cg->i64_ty), "has_any");
    if (keep_elem) {
        LLVMBasicBlockRef seed_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "red_seed");
        LLVMBuildStore(cg->builder, LLVMConstNull(rt), acc_slot);
        LLVMBuildCondBr(cg->builder, has_any, seed_bb, exit_bb);
        LLVMPositionBuilderAtEnd(cg->builder, seed_bb);
        LLVMValueRef e0 = LLVMBuildLoad2(cg->builder, et, ptr0, "e0");
        LLVMBuildStore(cg->builder, coerce_val(cg, e0, rt, is_sgn), acc_slot);
        LLVMBuildStore(cg->builder, LLVMConstInt(cg->i64_ty, 1, 0), idx_slot);
        LLVMBuildBr(cg->builder, hdr);
    } else {
        LLVMBuildStore(cg->builder, LLVMConstNull(rt), acc_slot);
        LLVMBuildCondBr(cg->builder, has_any, hdr, exit_bb);
    }

    LLVMPositionBuilderAtEnd(cg->builder, hdr);
    LLVMValueRef iv = LLVMBuildLoad2(cg->builder, cg->i64_ty, idx_slot, "ri");
    LLVMBuildCondBr(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntULT, iv, trip, "rc"), body, exit_bb);

    LLVMPositionBuilderAtEnd(cg->builder, body);
    LLVMValueRef acc = LLVMBuildLoad2(cg->builder, rt, acc_slot, "acc");
    LLVMValueRef ev = LLVMBuildLoad2(cg->builder, et, LLVMBuildGEP2(cg->builder, et, ptr0, &iv, 1, "ep"), "ev");
    LLVMValueRef ev_w = coerce_val(cg, ev, rt, is_sgn);
    LLVMValueRef next_acc = acc;
    if (is_dot) {
        LLVMValueRef fv = LLVMBuildLoad2(cg->builder, et, LLVMBuildGEP2(cg->builder, et, ptr1, &iv, 1, "fp"), "fv");
        LLVMValueRef fv_w = coerce_val(cg, fv, rt, is_sgn);
        if (is_fp) next_acc = LLVMBuildFAdd(cg->builder, acc, LLVMBuildFMul(cg->builder, ev_w, fv_w, "pr"), "da");
        else next_acc = LLVMBuildAdd(cg->builder, acc, LLVMBuildMul(cg->builder, ev_w, fv_w, "pr"), "da");
    } else if (!strcmp(op, "sum")) {
        next_acc = is_fp ? LLVMBuildFAdd(cg->builder, acc, ev_w, "sa") : LLVMBuildAdd(cg->builder, acc, ev_w, "sa");
    } else {
        int is_max = (op[1] == 'a');
        LLVMValueRef cmp = is_fp
            ? LLVMBuildFCmp(cg->builder, is_max ? LLVMRealOGT : LLVMRealOLT, ev_w, acc, "mc")
            : LLVMBuildICmp(cg->builder, is_sgn ? (is_max ? LLVMIntSGT : LLVMIntSLT)
                                                : (is_max ? LLVMIntUGT : LLVMIntULT), ev_w, acc, "mc");
        next_acc = LLVMBuildSelect(cg->builder, cmp, ev_w, acc, "mb");
    }
    LLVMBuildStore(cg->builder, next_acc, acc_slot);
    LLVMBuildStore(cg->builder, LLVMBuildAdd(cg->builder, iv, LLVMConstInt(cg->i64_ty, 1, 0), "ri1"), idx_slot);
    LLVMBuildBr(cg->builder, hdr);

    LLVMPositionBuilderAtEnd(cg->builder, exit_bb);
    return LLVMBuildLoad2(cg->builder, rt, acc_slot, "red_res");
}

static LLVMValueRef emit_sat_op(MirCodegen *cg, const char *op, const MirType *dmt,
                                LLVMValueRef l, LLVMValueRef r) {
    LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
    int sgn = is_signed_mir_type(dmt);
    unsigned bw = LLVMGetIntTypeWidth(dt);
    const char *kind = (op[0] == 'q') ? op + 1 : op + 4; /* "add"/"sub"/"mul" */
    if (!strcmp(kind, "add") || !strcmp(kind, "sub")) {
        char iname[32];
        snprintf(iname, sizeof(iname), "llvm.%c%s.sat", sgn ? 's' : 'u', kind);
        LLVMValueRef fn = LLVMGetIntrinsicDeclaration(cg->mod, LLVMLookupIntrinsicID(iname, strlen(iname)), &dt, 1);
        return LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(fn), fn, (LLVMValueRef[]){ l, r }, 2, "sat");
    }
    /* Saturating mul via overflow intrinsic + clamp! */
    const char *ovnm = sgn ? "llvm.smul.with.overflow" : "llvm.umul.with.overflow";
    LLVMValueRef ovfn = LLVMGetIntrinsicDeclaration(cg->mod, LLVMLookupIntrinsicID(ovnm, strlen(ovnm)), &dt, 1);
    LLVMValueRef pair = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ovfn), ovfn, (LLVMValueRef[]){ l, r }, 2, "smov");
    LLVMValueRef raw = LLVMBuildExtractValue(cg->builder, pair, 0, "smv");
    LLVMValueRef ov = LLVMBuildExtractValue(cg->builder, pair, 1, "smo");
    if (!sgn) return LLVMBuildSelect(cg->builder, ov, LLVMConstAllOnes(dt), raw, "usm");
    uint64_t smax_u = (bw >= 64) ? ((1ULL << 63) - 1ULL) : ((1ULL << (bw - 1)) - 1ULL);
    uint64_t smin_u = (bw >= 64) ? (1ULL << 63) : (1ULL << (bw - 1));
    LLVMValueRef diff_sgn = LLVMBuildICmp(cg->builder, LLVMIntSLT, LLVMBuildXor(cg->builder, l, r, "sx"), LLVMConstNull(dt), "neg");
    LLVMValueRef clamped = LLVMBuildSelect(cg->builder, diff_sgn, LLVMConstInt(dt, smin_u, 0), LLVMConstInt(dt, smax_u, 0), "scl");
    return LLVMBuildSelect(cg->builder, ov, clamped, raw, "ssm");
}

static LLVMTypeRef function_llvm_type(MirCodegen *cg, const MirFunc *fn) {
    LLVMTypeRef ret = wky_cg_lower_type(cg, fn->ret_type);
    LLVMTypeRef *params = fn->param_count ? calloc(fn->param_count, sizeof(*params)) : NULL;
    for (uint32_t i = 0; i < fn->param_count; ++i) {
        params[i] = pass_by_ptr(fn->params[i].type, fn->params[i].mode)
                        ? cg->ptr_ty
                        : wky_cg_lower_type(cg, fn->params[i].type);
    }
    LLVMTypeRef ft = LLVMFunctionType(ret, params, fn->param_count, fn->is_variadic ? 1 : 0);
    free(params);
    return ft;
}

static void attach_param_attrs(MirCodegen *cg, LLVMValueRef ll_fn, const MirFunc *fn) {
    unsigned nw = LLVMGetEnumAttributeKindForName("nounwind", 8);
    LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, nw, 0));
    if (!fn->is_extern && strcmp(fn->name, "__wky_globals_init") != 0)
        LLVMAddTargetDependentFunctionAttr(ll_fn, "wky.source", "true");
    if (cg->mir->sanitize_thread) {
        unsigned tsan_k = LLVMGetEnumAttributeKindForName("sanitize_thread", 15);
        if (tsan_k)
            LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, tsan_k, 0));
    }
    unsigned noalias_k = LLVMGetEnumAttributeKindForName("noalias", 7);
    unsigned readonly_k = LLVMGetEnumAttributeKindForName("readonly", 8);
    unsigned noundef_k = LLVMGetEnumAttributeKindForName("noundef", 7);
    unsigned signext_k = LLVMGetEnumAttributeKindForName("signext", 7);
    unsigned zeroext_k = LLVMGetEnumAttributeKindForName("zeroext", 7);
    if (fn->ret_type) {
        if (signext_k && (fn->ret_type->kind == MIR_TY_I8 || fn->ret_type->kind == MIR_TY_I16))
            LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeReturnIndex, LLVMCreateEnumAttribute(cg->ctx, signext_k, 0));
        else if (zeroext_k && (fn->ret_type->kind == MIR_TY_U8 || fn->ret_type->kind == MIR_TY_U16 ||
                               fn->ret_type->kind == MIR_TY_BOOL))
            LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeReturnIndex, LLVMCreateEnumAttribute(cg->ctx, zeroext_k, 0));
    }
    int is_sync_fn = (fn->assurance.effect_mask & WKY_EFF_SYNC) != 0;
    for (uint32_t i = 0; i < fn->param_count; ++i) {
        unsigned idx = i + 1;
        const MirParam *p = &fn->params[i];
        int is_ptr = pass_by_ptr(p->type, p->mode) || is_ptr_like_param(p->type, p->mode);
        if (!is_ptr) {
            LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, noundef_k, 0));
            if (p->type && signext_k && (p->type->kind == MIR_TY_I8 || p->type->kind == MIR_TY_I16))
                LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, signext_k, 0));
            else if (p->type && zeroext_k && (p->type->kind == MIR_TY_U8 || p->type->kind == MIR_TY_U16 ||
                                              p->type->kind == MIR_TY_BOOL))
                LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, zeroext_k, 0));
            continue;
        }
        LLVMTypeRef pt = LLVMTypeOf(LLVMGetParam(ll_fn, i));
        if (LLVMGetTypeKind(pt) != LLVMPointerTypeKind) continue;
        if ((p->mode == MIR_MODE_MUT || p->mode == MIR_MODE_TAKE || p->mode == MIR_MODE_OUT) && !is_sync_fn && !fn->is_c_abi) {
            LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, noalias_k, 0));
        } else if (p->mode == MIR_MODE_READ ||
                   (p->mode == MIR_MODE_COPY && p->type && p->type->kind == MIR_TY_ARRAY)) {
            LLVMAddAttributeAtIndex(ll_fn, idx, LLVMCreateEnumAttribute(cg->ctx, readonly_k, 0));
        }
    }
    if (fn->assurance.is_secret) {
        unsigned ni = LLVMGetEnumAttributeKindForName("noinline", 8);
        LLVMAddAttributeAtIndex(ll_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, ni, 0));
        LLVMAddTargetDependentFunctionAttr(ll_fn, "no-stack-coloring", "true");
        LLVMAddTargetDependentFunctionAttr(ll_fn, "disable-tail-calls", "true");
        const char *triple = LLVMGetTarget(cg->mod);
        if (triple && (!strncmp(triple, "arm64", 5) || !strncmp(triple, "aarch64", 7)))
            LLVMAddTargetDependentFunctionAttr(ll_fn, "target-features", "+dit");
        else if (triple && (!strncmp(triple, "x86_64", 6) || !strncmp(triple, "amd64", 5)))
            LLVMAddTargetDependentFunctionAttr(ll_fn, "target-features",
                                               "-avx512f,-avx512bw,-avx512cd,-avx512dq,-avx512vl");
    }
}

static int is_arm64_triple(const char *triple) {
    return triple && (!strncmp(triple, "arm64", 5) || !strncmp(triple, "aarch64", 7));
}

static int is_x86_64_triple(const char *triple) {
    return triple && (!strncmp(triple, "x86_64", 6) || !strncmp(triple, "amd64", 5));
}

static void emit_secret_entry_barrier_with_params(MirCodegen *cg, LLVMValueRef ll_fn,
                                                  const MirFunc *fn, LLVMValueRef *param_vals) {
    const char *triple = LLVMGetTarget(cg->mod);
    const char *asm_s = NULL;
    if (is_arm64_triple(triple)) asm_s = "msr DIT, #1\nisb";
    else if (is_x86_64_triple(triple)) asm_s = "lfence";
    else {
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) param_vals[pi] = LLVMGetParam(ll_fn, pi);
        return;
    }

    uint32_t idx_map[8];
    LLVMTypeRef arg_tys[8];
    LLVMValueRef arg_vals[8];
    uint32_t k = 0;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) param_vals[pi] = LLVMGetParam(ll_fn, pi);
    for (uint32_t pi = 0; pi < fn->param_count && k < 8; ++pi) {
        LLVMValueRef pv = param_vals[pi];
        LLVMTypeRef pt = LLVMTypeOf(pv);
        LLVMTypeKind tk = LLVMGetTypeKind(pt);
        if (tk != LLVMIntegerTypeKind && tk != LLVMPointerTypeKind) continue;
        if (tk == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(pt) < 32) continue;
        idx_map[k] = pi;
        arg_tys[k] = pt;
        arg_vals[k] = pv;
        k++;
    }
    int is_arm64 = is_arm64_triple(triple);
    static const char *const x86_regs64[6] = { "rdi", "rsi", "rdx", "rcx", "r8", "r9" };
    static const char *const x86_regs32[6] = { "edi", "esi", "edx", "ecx", "r8d", "r9d" };
    uint32_t max_abi = is_arm64 ? 8u : 6u;
    if (k > max_abi) k = max_abi;
    uint32_t pin_k = 0;
    for (uint32_t i = 0; i < k; ++i) {
        if (idx_map[i] != i) break;
        pin_k++;
    }
    k = pin_k;
    if (k == 0) {
        LLVMTypeRef void_fn = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
        const char *cons = "~{memory}";
        LLVMValueRef ia = LLVMGetInlineAsm(void_fn, (char *)asm_s, strlen(asm_s),
                                           (char *)cons, strlen(cons), 1, 0, LLVMInlineAsmDialectATT, 0);
        LLVMBuildCall2(cg->builder, void_fn, ia, NULL, 0, "");
        return;
    }
    char cons[384];
    size_t pos = 0;
    for (uint32_t i = 0; i < k; ++i) {
        int is32 = (LLVMGetTypeKind(arg_tys[i]) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(arg_tys[i]) == 32);
        if (is_arm64) pos += (size_t)snprintf(cons + pos, sizeof(cons) - pos, "%s={%c%u}", i ? "," : "", is32 ? 'w' : 'x', i);
        else pos += (size_t)snprintf(cons + pos, sizeof(cons) - pos, "%s={%s}", i ? "," : "", is32 ? x86_regs32[i] : x86_regs64[i]);
    }
    for (uint32_t i = 0; i < k; ++i) pos += (size_t)snprintf(cons + pos, sizeof(cons) - pos, ",%u", i);
    snprintf(cons + pos, sizeof(cons) - pos, ",~{memory}");

    LLVMTypeRef ret_ty = (k == 1) ? arg_tys[0] : LLVMStructTypeInContext(cg->ctx, arg_tys, k, 0);
    LLVMTypeRef ft = LLVMFunctionType(ret_ty, arg_tys, k, 0);
    LLVMValueRef ia = LLVMGetInlineAsm(ft, (char *)asm_s, strlen(asm_s), cons, strlen(cons), 1, 0, LLVMInlineAsmDialectATT, 0);
    LLVMValueRef res = LLVMBuildCall2(cg->builder, ft, ia, arg_vals, k, "sec_dit");
    if (k == 1) param_vals[idx_map[0]] = res;
    else for (uint32_t i = 0; i < k; ++i) param_vals[idx_map[i]] = LLVMBuildExtractValue(cg->builder, res, i, "sec_p");
}

static LLVMValueRef emit_secret_reg_scrub(MirCodegen *cg, LLVMTypeRef rt, LLVMValueRef rv) {
    const char *triple = LLVMGetTarget(cg->mod);
    int is_void = (LLVMGetTypeKind(rt) == LLVMVoidTypeKind);
    int is_scalar = !is_void && (LLVMGetTypeKind(rt) == LLVMIntegerTypeKind || LLVMGetTypeKind(rt) == LLVMPointerTypeKind);
    if (is_arm64_triple(triple)) {
        if (is_scalar) {
            int sub64 = (LLVMGetTypeKind(rt) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(rt) < 64);
            LLVMTypeRef ct = sub64 ? cg->i64_ty : rt;
            LLVMValueRef arg = sub64 ? LLVMBuildZExt(cg->builder, rv, ct, "scrub_zext") : rv;
            const char *asm_s =
                "mov x1, xzr\nmov x2, xzr\nmov x3, xzr\nmov x4, xzr\n"
                "mov x5, xzr\nmov x6, xzr\nmov x7, xzr\nmov x8, xzr\n"
                "mov x9, xzr\nmov x10, xzr\nmov x11, xzr\nmov x12, xzr\n"
                "mov x13, xzr\nmov x14, xzr\nmov x15, xzr\nmov x16, xzr\nmov x17, xzr\n"
                "movi v0.2d, #0\nmovi v1.2d, #0\nmovi v2.2d, #0\nmovi v3.2d, #0\n"
                "movi v4.2d, #0\nmovi v5.2d, #0\nmovi v6.2d, #0\nmovi v7.2d, #0";
            const char *cons =
                "={x0},0,~{x1},~{x2},~{x3},~{x4},~{x5},~{x6},~{x7},~{x8},"
                "~{x9},~{x10},~{x11},~{x12},~{x13},~{x14},~{x15},~{x16},~{x17},"
                "~{v0},~{v1},~{v2},~{v3},~{v4},~{v5},~{v6},~{v7},~{memory}";
            LLVMTypeRef ft = LLVMFunctionType(ct, &ct, 1, 0);
            LLVMValueRef ia = LLVMGetInlineAsm(ft, (char *)asm_s, strlen(asm_s), (char *)cons, strlen(cons), 1, 0, LLVMInlineAsmDialectATT, 0);
            LLVMValueRef r64 = LLVMBuildCall2(cg->builder, ft, ia, &arg, 1, "scrub_rv");
            return sub64 ? LLVMBuildTrunc(cg->builder, r64, rt, "scrub_trunc") : r64;
        } else {
            const char *asm_s =
                "mov x0, xzr\nmov x1, xzr\nmov x2, xzr\nmov x3, xzr\nmov x4, xzr\n"
                "mov x5, xzr\nmov x6, xzr\nmov x7, xzr\nmov x8, xzr\n"
                "mov x9, xzr\nmov x10, xzr\nmov x11, xzr\nmov x12, xzr\n"
                "mov x13, xzr\nmov x14, xzr\nmov x15, xzr\nmov x16, xzr\nmov x17, xzr\n"
                "movi v0.2d, #0\nmovi v1.2d, #0\nmovi v2.2d, #0\nmovi v3.2d, #0\n"
                "movi v4.2d, #0\nmovi v5.2d, #0\nmovi v6.2d, #0\nmovi v7.2d, #0";
            const char *cons =
                "~{x0},~{x1},~{x2},~{x3},~{x4},~{x5},~{x6},~{x7},~{x8},"
                "~{x9},~{x10},~{x11},~{x12},~{x13},~{x14},~{x15},~{x16},~{x17},"
                "~{v0},~{v1},~{v2},~{v3},~{v4},~{v5},~{v6},~{v7},~{memory}";
            LLVMTypeRef ft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
            LLVMValueRef ia = LLVMGetInlineAsm(ft, (char *)asm_s, strlen(asm_s), (char *)cons, strlen(cons), 1, 0, LLVMInlineAsmDialectATT, 0);
            LLVMBuildCall2(cg->builder, ft, ia, NULL, 0, "");
        }
    } else if (is_x86_64_triple(triple)) {
        if (is_scalar) {
            int sub64 = (LLVMGetTypeKind(rt) == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(rt) < 64);
            LLVMTypeRef ct = sub64 ? cg->i64_ty : rt;
            LLVMValueRef arg = sub64 ? LLVMBuildZExt(cg->builder, rv, ct, "scrub_zext") : rv;
            const char *asm_s =
                "xor %rcx, %rcx\nxor %rdx, %rdx\nxor %rsi, %rsi\nxor %rdi, %rdi\n"
                "xor %r8, %r8\nxor %r9, %r9\nxor %r10, %r10\nxor %r11, %r11\n"
                "pxor %xmm0, %xmm0\npxor %xmm1, %xmm1\npxor %xmm2, %xmm2\npxor %xmm3, %xmm3";
            const char *cons =
                "={rax},0,~{rcx},~{rdx},~{rsi},~{rdi},~{r8},~{r9},~{r10},~{r11},"
                "~{xmm0},~{xmm1},~{xmm2},~{xmm3},~{cc},~{memory}";
            LLVMTypeRef ft = LLVMFunctionType(ct, &ct, 1, 0);
            LLVMValueRef ia = LLVMGetInlineAsm(ft, (char *)asm_s, strlen(asm_s), (char *)cons, strlen(cons), 1, 0, LLVMInlineAsmDialectATT, 0);
            LLVMValueRef r64 = LLVMBuildCall2(cg->builder, ft, ia, &arg, 1, "scrub_rv");
            return sub64 ? LLVMBuildTrunc(cg->builder, r64, rt, "scrub_trunc") : r64;
        } else {
            const char *asm_s =
                "xor %rax, %rax\nxor %rcx, %rcx\nxor %rdx, %rdx\nxor %rsi, %rsi\nxor %rdi, %rdi\n"
                "xor %r8, %r8\nxor %r9, %r9\nxor %r10, %r10\nxor %r11, %r11\n"
                "pxor %xmm0, %xmm0\npxor %xmm1, %xmm1\npxor %xmm2, %xmm2\npxor %xmm3, %xmm3";
            const char *cons =
                "~{rax},~{rcx},~{rdx},~{rsi},~{rdi},~{r8},~{r9},~{r10},~{r11},"
                "~{xmm0},~{xmm1},~{xmm2},~{xmm3},~{cc},~{memory}";
            LLVMTypeRef ft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
            LLVMValueRef ia = LLVMGetInlineAsm(ft, (char *)asm_s, strlen(asm_s), (char *)cons, strlen(cons), 1, 0, LLVMInlineAsmDialectATT, 0);
            LLVMBuildCall2(cg->builder, ft, ia, NULL, 0, "");
        }
    }
    return rv;
}

static void synthesize_std_helpers(MirCodegen *cg) {
    /* __wky_std_eputs(ptr s) -> i64 */
    LLVMValueRef ep = LLVMGetNamedFunction(cg->mod, "__wky_std_eputs");
    if (ep && !LLVMCountBasicBlocks(ep)) {
        LLVMSetLinkage(ep, LLVMInternalLinkage);
        LLVMBuilderRef b = LLVMCreateBuilderInContext(cg->ctx);
        LLVMPositionBuilderAtEnd(b, LLVMAppendBasicBlockInContext(cg->ctx, ep, "entry"));
        LLVMValueRef sfn = LLVMGetNamedFunction(cg->mod, "strlen");
        if (!sfn) sfn = LLVMAddFunction(cg->mod, "strlen", LLVMFunctionType(cg->i64_ty, &cg->ptr_ty, 1, 0));
        LLVMValueRef wfn = LLVMGetNamedFunction(cg->mod, "write");
        if (!wfn) {
            LLVMTypeRef wps[3] = { cg->i32_ty, cg->ptr_ty, cg->i64_ty };
            wfn = LLVMAddFunction(cg->mod, "write", LLVMFunctionType(cg->i64_ty, wps, 3, 0));
        }
        LLVMValueRef s = LLVMGetParam(ep, 0);
        LLVMValueRef len = LLVMBuildCall2(b, LLVMGlobalGetValueType(sfn), sfn, &s, 1, "len");
        LLVMValueRef nw = LLVMBuildCall2(b, LLVMGlobalGetValueType(wfn), wfn,
                                         (LLVMValueRef[]){ LLVMConstInt(cg->i32_ty, 2, 0), s, len }, 3, "nw");
        LLVMBuildRet(b, nw);
        LLVMDisposeBuilder(b);
    }
    /* __wky_arg_count / __wky_arg_at */
    LLVMValueRef ac = LLVMGetNamedFunction(cg->mod, "__wky_arg_count");
    LLVMValueRef aa = LLVMGetNamedFunction(cg->mod, "__wky_arg_at");
    if (ac || aa) {
        LLVMValueRef g_argc = LLVMGetNamedGlobal(cg->mod, "__wky_argc");
        if (!g_argc) {
            g_argc = LLVMAddGlobal(cg->mod, cg->i32_ty, "__wky_argc");
            LLVMSetInitializer(g_argc, LLVMConstNull(cg->i32_ty));
            LLVMSetLinkage(g_argc, LLVMPrivateLinkage);
        }
        LLVMValueRef g_argv = LLVMGetNamedGlobal(cg->mod, "__wky_argv");
        if (!g_argv) {
            g_argv = LLVMAddGlobal(cg->mod, cg->ptr_ty, "__wky_argv");
            LLVMSetInitializer(g_argv, LLVMConstNull(cg->ptr_ty));
            LLVMSetLinkage(g_argv, LLVMPrivateLinkage);
        }
        if (ac && !LLVMCountBasicBlocks(ac)) {
            LLVMSetLinkage(ac, LLVMInternalLinkage);
            LLVMBuilderRef b = LLVMCreateBuilderInContext(cg->ctx);
            LLVMPositionBuilderAtEnd(b, LLVMAppendBasicBlockInContext(cg->ctx, ac, "entry"));
            LLVMBuildRet(b, LLVMBuildLoad2(b, cg->i32_ty, g_argc, "argc"));
            LLVMDisposeBuilder(b);
        }
        if (aa && !LLVMCountBasicBlocks(aa)) {
            LLVMSetLinkage(aa, LLVMInternalLinkage);
            LLVMBuilderRef saved = cg->builder;
            cg->builder = LLVMCreateBuilderInContext(cg->ctx);
            LLVMPositionBuilderAtEnd(cg->builder, LLVMAppendBasicBlockInContext(cg->ctx, aa, "entry"));
            LLVMValueRef idx = LLVMGetParam(aa, 0);
            LLVMValueRef cnt = LLVMBuildLoad2(cg->builder, cg->i32_ty, g_argc, "argc");
            emit_trap_if_site_msg(cg, aa, LLVMBuildICmp(cg->builder, LLVMIntUGE, idx, cnt, "arg_oob"),
                                  NULL, "Whisky: trap: argument index out of bounds\n");
            LLVMValueRef av = LLVMBuildLoad2(cg->builder, cg->ptr_ty, g_argv, "argv");
            LLVMValueRef sp = LLVMBuildGEP2(cg->builder, cg->ptr_ty, av, &idx, 1, "slot");
            LLVMValueRef s = LLVMBuildLoad2(cg->builder, cg->ptr_ty, sp, "arg");
            LLVMValueRef sfn = LLVMGetNamedFunction(cg->mod, "strlen");
            if (!sfn) sfn = LLVMAddFunction(cg->mod, "strlen", LLVMFunctionType(cg->i64_ty, &cg->ptr_ty, 1, 0));
            LLVMValueRef len = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(sfn), sfn, &s, 1, "alen");
            LLVMValueRef sl = LLVMConstNull(wky_cg_slice_type(cg));
            sl = LLVMBuildInsertValue(cg->builder, sl, s, 0, "a0");
            sl = LLVMBuildInsertValue(cg->builder, sl, len, 1, "a1");
            LLVMBuildRet(cg->builder, sl);
            LLVMDisposeBuilder(cg->builder);
            cg->builder = saved;
        }
    }
}

static int main_uses_string_views(const MirFunc *fn) {
    const MirType *argv = fn->param_count == 2 ? fn->params[1].type : NULL;
    return argv && argv->kind == MIR_TY_RAW_PTR && argv->inner && argv->inner->kind == MIR_TY_VIEW_SLICE;
}

static int main_needs_wrapper(const MirFunc *fn) {
    return fn->ret_type->kind != MIR_TY_I32 || main_uses_string_views(fn);
}

static void capture_process_arguments(MirCodegen *cg, LLVMValueRef entry) {
    LLVMValueRef g_argc = LLVMGetNamedGlobal(cg->mod, "__wky_argc");
    LLVMValueRef g_argv = LLVMGetNamedGlobal(cg->mod, "__wky_argv");
    if (g_argc) LLVMBuildStore(cg->builder, LLVMGetParam(entry, 0), g_argc);
    if (g_argv) LLVMBuildStore(cg->builder, LLVMGetParam(entry, 1), g_argv);
}

static void emit_main_wrapper(MirCodegen *cg, const MirFunc *fn) {
    LLVMValueRef user = LLVMGetNamedFunction(cg->mod, "main");
    LLVMSetValueName2(user, "wky_main", sizeof("wky_main") - 1);
    LLVMSetLinkage(user, LLVMInternalLinkage);
    LLVMTypeRef params[2] = { cg->i32_ty, cg->ptr_ty };
    LLVMTypeRef signature = LLVMFunctionType(cg->i32_ty, params, 2, 0);
    LLVMValueRef entry = LLVMAddFunction(cg->mod, "main", signature);
    LLVMBasicBlockRef start = LLVMAppendBasicBlockInContext(cg->ctx, entry, "entry");
    LLVMPositionBuilderAtEnd(cg->builder, start);
    LLVMSetCurrentDebugLocation2(cg->builder, NULL);
    capture_process_arguments(cg, entry);
    LLVMValueRef args[2] = { LLVMGetParam(entry, 0), LLVMGetParam(entry, 1) };
    if (main_uses_string_views(fn)) {
        LLVMTypeRef view_type = wky_cg_slice_type(cg);
        LLVMValueRef count = LLVMBuildZExt(cg->builder, args[0], cg->i64_ty, "argc64");
        LLVMValueRef views = LLVMBuildArrayAlloca(cg->builder, view_type, count, "argv_views");
        LLVMValueRef strlen_fn = LLVMGetNamedFunction(cg->mod, "strlen");
        if (!strlen_fn) strlen_fn = LLVMAddFunction(cg->mod, "strlen",
            LLVMFunctionType(cg->i64_ty, &cg->ptr_ty, 1, 0));
        LLVMBasicBlockRef loop = LLVMAppendBasicBlockInContext(cg->ctx, entry, "argv_loop");
        LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(cg->ctx, entry, "argv_body");
        LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(cg->ctx, entry, "argv_done");
        LLVMBuildBr(cg->builder, loop);
        LLVMPositionBuilderAtEnd(cg->builder, loop);
        LLVMValueRef i = LLVMBuildPhi(cg->builder, cg->i64_ty, "argv_i");
        LLVMValueRef zero = LLVMConstNull(cg->i64_ty);
        LLVMAddIncoming(i, &zero, &start, 1);
        LLVMBuildCondBr(cg->builder, LLVMBuildICmp(cg->builder, LLVMIntULT, i, count, "argv_more"), body, done);
        LLVMPositionBuilderAtEnd(cg->builder, body);
        LLVMValueRef arg_slot = LLVMBuildGEP2(cg->builder, cg->ptr_ty, args[1], &i, 1, "argv_slot");
        LLVMValueRef arg = LLVMBuildLoad2(cg->builder, cg->ptr_ty, arg_slot, "argv_data");
        LLVMValueRef len = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(strlen_fn), strlen_fn, &arg, 1, "argv_len");
        LLVMValueRef view = LLVMBuildInsertValue(cg->builder, LLVMConstNull(view_type), arg, 0, "view_data");
        view = LLVMBuildInsertValue(cg->builder, view, len, 1, "view_len");
        LLVMValueRef view_slot = LLVMBuildGEP2(cg->builder, view_type, views, &i, 1, "view_slot");
        LLVMBuildStore(cg->builder, view, view_slot);
        LLVMValueRef next = LLVMBuildAdd(cg->builder, i, LLVMConstInt(cg->i64_ty, 1, 0), "argv_next");
        LLVMBuildBr(cg->builder, loop);
        LLVMAddIncoming(i, &next, &body, 1);
        LLVMPositionBuilderAtEnd(cg->builder, done);
        args[1] = views;
    }
    LLVMValueRef result = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(user), user, args, fn->param_count, "");
    LLVMBuildRet(cg->builder, fn->ret_type->kind == MIR_TY_VOID ? LLVMConstNull(cg->i32_ty)
        : coerce_val(cg, result, cg->i32_ty, is_signed_mir_type(fn->ret_type)));
}

static LLVMValueRef get_wky_precond_trap_fn(MirCodegen *cg) {
    if (cg->precond_trap_fn) return cg->precond_trap_fn;
    LLVMValueRef ab = LLVMGetNamedFunction(cg->mod, "abort");
    if (!ab) {
        LLVMTypeRef aft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), NULL, 0, 0);
        ab = LLVMAddFunction(cg->mod, "abort", aft);
        unsigned nr = LLVMGetEnumAttributeKindForName("noreturn", 8);
        LLVMAddAttributeAtIndex(ab, LLVMAttributeFunctionIndex,
                                LLVMCreateEnumAttribute(cg->ctx, nr, 0));
    }
    LLVMTypeRef pts[2] = { cg->ptr_ty, cg->i64_ty };
    LLVMTypeRef ft = LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), pts, 2, 0);
    cg->precond_trap_fn = LLVMAddFunction(cg->mod, "__wky_precond_trap", ft);
    LLVMSetLinkage(cg->precond_trap_fn, LLVMInternalLinkage);
    unsigned nr = LLVMGetEnumAttributeKindForName("noreturn", 8);
    unsigned ni = LLVMGetEnumAttributeKindForName("noinline", 8);
    unsigned cold = LLVMGetEnumAttributeKindForName("cold", 4);
    unsigned nw = LLVMGetEnumAttributeKindForName("nounwind", 8);
    LLVMAddAttributeAtIndex(cg->precond_trap_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, nr, 0));
    LLVMAddAttributeAtIndex(cg->precond_trap_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, ni, 0));
    if (cold) LLVMAddAttributeAtIndex(cg->precond_trap_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, cold, 0));
    LLVMAddAttributeAtIndex(cg->precond_trap_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(cg->ctx, nw, 0));
    LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(cg->builder);
    LLVMMetadataRef saved_dl = LLVMGetCurrentDebugLocation2(cg->builder);
    LLVMSetCurrentDebugLocation2(cg->builder, NULL);
    LLVMPositionBuilderAtEnd(cg->builder, LLVMAppendBasicBlockInContext(cg->ctx, cg->precond_trap_fn, "entry"));
    LLVMValueRef wfn = LLVMGetNamedFunction(cg->mod, "write");
    if (!wfn) {
        LLVMTypeRef wps[3] = { cg->i32_ty, cg->ptr_ty, cg->i64_ty };
        wfn = LLVMAddFunction(cg->mod, "write", LLVMFunctionType(cg->i64_ty, wps, 3, 0));
    }
    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(wfn), wfn,
                   (LLVMValueRef[]){ LLVMConstInt(cg->i32_ty, 2, 0),
                                     LLVMGetParam(cg->precond_trap_fn, 0),
                                     LLVMGetParam(cg->precond_trap_fn, 1) },
                   3, "");
    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ab), ab, NULL, 0, "");
    LLVMBuildUnreachable(cg->builder);
    if (saved_bb) LLVMPositionBuilderAtEnd(cg->builder, saved_bb);
    if (saved_dl) LLVMSetCurrentDebugLocation2(cg->builder, saved_dl);
    return cg->precond_trap_fn;
}

static void emit_precond_trap_if(MirCodegen *cg, LLVMValueRef fn, LLVMValueRef cond, const char *msg) {
    LLVMValueRef pfn = get_wky_precond_trap_fn(cg);
    LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(cg->ctx, fn, "req_trap");
    LLVMBasicBlockRef ok_bb = LLVMAppendBasicBlockInContext(cg->ctx, fn, "req_ok");
    LLVMBuildCondBr(cg->builder, cond, fail_bb, ok_bb);
    LLVMPositionBuilderAtEnd(cg->builder, fail_bb);
    const char *m = (msg && *msg) ? msg : "Whisky: trap: precondition violated\n";
    size_t mlen = strlen(m);
    LLVMValueRef ms = make_const_cstr(cg, m, mlen);
    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(pfn), pfn,
                   (LLVMValueRef[]){ ms, LLVMConstInt(cg->i64_ty, mlen, 0) }, 2, "");
    LLVMBuildUnreachable(cg->builder);
    LLVMPositionBuilderAtEnd(cg->builder, ok_bb);
}

static int fn_has_inv_param_llvm(const MirModule *mod, const MirFunc *fn) {
    if (!mod || !fn) return 0;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (fn->params[pi].mode == MIR_MODE_OUT) continue;
        if (mir_type_has_inv(mod, fn->params[pi].type)) return 1;
    }
    return 0;
}

static int mir_func_needs_checked_entry(Arena *arena, const MirModule *mod, const MirFunc *fn) {
    if (!mod || !fn || fn->is_extern || !mod->contracts_verified ||
        mod->draft_mode || fn->assurance.is_draft)
        return 0;
    int has_check = (fn->requires_expr && fn->requires_expr[0]) || fn_has_inv_param_llvm(mod, fn);
    if (!has_check) return 0;
    return wky_mir_func_requires_is_runtime_evaluable(arena, mod, fn);
}

static char *make_proven_func_name(Arena *arena, const char *name) {
    size_t len = strlen(name) + sizeof("__wky_proven_");
    char *out = arena_alloc(arena, len);
    snprintf(out, len, "__wky_proven_%s", name);
    return out;
}

static LLVMTypeRef dx_sort_llvm_type(MirCodegen *cg, DxSort s) {
    if (s.kind == DX_SORT_BOOL) return cg->i1_ty;
    if (s.kind == DX_SORT_BV && s.width > 0) return LLVMIntTypeInContext(cg->ctx, s.width);
    return cg->i64_ty;
}

static LLVMValueRef resolve_dx_struct_addr(MirCodegen *cg, const DxNode *n,
                                           const MirFunc *fn,
                                           LLVMValueRef *param_addrs,
                                           const MirType **ty_out) {
    if (!n) return NULL;
    if (n->kind == DX_VAR) {
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if (fn->params[pi].name && !strcmp(fn->params[pi].name, n->name)) {
                const MirType *pt = fn->params[pi].type;
                LLVMValueRef addr = param_addrs[pi];
                if (pt && (pt->kind == MIR_TY_VIEW_REF || pt->kind == MIR_TY_OWNER || pt->kind == MIR_TY_HEAP)) {
                    addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "dx_deref");
                    pt = pt->inner;
                }
                if (ty_out) *ty_out = pt;
                return addr;
            }
        }
        return NULL;
    }
    if (n->kind == DX_FIELD) {
        const MirType *base_ty = NULL;
        LLVMValueRef base = resolve_dx_struct_addr(cg, n->lhs, fn, param_addrs, &base_ty);
        if (!base || !base_ty || base_ty->kind != MIR_TY_STRUCT || !base_ty->name) return NULL;
        const MirStruct *ms = mir_find_struct(cg->mir, base_ty->name);
        MirStructLayout *lay = wky_cg_struct_layout(cg, base_ty->name);
        if (!ms || !lay) return NULL;
        for (uint32_t fi = 0; fi < ms->field_count; ++fi) {
            if (ms->fields[fi].name && !strcmp(ms->fields[fi].name, n->field)) {
                const MirType *ft = ms->fields[fi].type;
                LLVMValueRef faddr = LLVMBuildStructGEP2(cg->builder, lay->llvm_ty, base,
                                                         lay->llvm_field_indices[fi], n->field);
                if (ft && (ft->kind == MIR_TY_VIEW_REF || ft->kind == MIR_TY_OWNER || ft->kind == MIR_TY_HEAP)) {
                    faddr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, faddr, "dx_fderef");
                    ft = ft->inner;
                }
                if (ty_out) *ty_out = ft;
                return faddr;
            }
        }
    }
    return NULL;
}

static LLVMValueRef eval_dx_llvm_ex(MirCodegen *cg, LLVMValueRef ll_fn,
                                    const DxNode *n, const MirFunc *fn,
                                    LLVMValueRef *param_addrs,
                                    const MirStruct *cur_struct,
                                    LLVMValueRef cur_struct_addr,
                                    const char *it_name, LLVMValueRef it_val) {
    if (!n) return LLVMConstNull(cg->i1_ty);
    switch (n->kind) {
    case DX_BOOL:
        return LLVMConstInt(cg->i1_ty, n->uval ? 1 : 0, 0);
    case DX_INT:
        return LLVMConstInt(dx_sort_llvm_type(cg, n->sort), n->uval, 0);
    case DX_VAR: {
        if (it_name && n->name && !strcmp(n->name, it_name) && it_val)
            return coerce_val(cg, it_val, dx_sort_llvm_type(cg, n->sort), n->sort.is_signed);
        if (cur_struct && cur_struct_addr) {
            MirStructLayout *lay = wky_cg_struct_layout(cg, cur_struct->name);
            if (lay) {
                for (uint32_t fi = 0; fi < cur_struct->field_count; ++fi) {
                    if (cur_struct->fields[fi].name && !strcmp(cur_struct->fields[fi].name, n->name)) {
                        LLVMValueRef faddr = LLVMBuildStructGEP2(cg->builder, lay->llvm_ty,
                                                                 cur_struct_addr,
                                                                 lay->llvm_field_indices[fi], n->name);
                        return LLVMBuildLoad2(cg->builder, dx_sort_llvm_type(cg, n->sort), faddr, n->name);
                    }
                }
            }
        }
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if (fn->params[pi].name && !strcmp(fn->params[pi].name, n->name)) {
                return LLVMBuildLoad2(cg->builder, dx_sort_llvm_type(cg, n->sort),
                                      param_addrs[pi], n->name);
            }
        }
        return LLVMConstNull(dx_sort_llvm_type(cg, n->sort));
    }
    case DX_FIELD: {
        const MirType *ft = NULL;
        LLVMValueRef faddr = resolve_dx_struct_addr(cg, n, fn, param_addrs, &ft);
        if (!faddr) return LLVMConstNull(dx_sort_llvm_type(cg, n->sort));
        return LLVMBuildLoad2(cg->builder, dx_sort_llvm_type(cg, n->sort), faddr, n->field);
    }
    case DX_INDEX:
        return LLVMConstNull(dx_sort_llvm_type(cg, n->sort));
    case DX_ITE: {
        LLVMValueRef cv = eval_dx_llvm_ex(cg, ll_fn, n->cond, fn, param_addrs, cur_struct, cur_struct_addr, it_name, it_val);
        LLVMBasicBlockRef tbb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "dx_ite_t");
        LLVMBasicBlockRef ebb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "dx_ite_e");
        LLVMBasicBlockRef mbb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "dx_ite_m");
        LLVMBuildCondBr(cg->builder, cv, tbb, ebb);
        LLVMPositionBuilderAtEnd(cg->builder, tbb);
        LLVMValueRef tv = eval_dx_llvm_ex(cg, ll_fn, n->lhs, fn, param_addrs, cur_struct, cur_struct_addr, it_name, it_val);
        LLVMBasicBlockRef tend = LLVMGetInsertBlock(cg->builder);
        LLVMBuildBr(cg->builder, mbb);
        LLVMPositionBuilderAtEnd(cg->builder, ebb);
        LLVMValueRef ev = eval_dx_llvm_ex(cg, ll_fn, n->rhs, fn, param_addrs, cur_struct, cur_struct_addr, it_name, it_val);
        LLVMBasicBlockRef eend = LLVMGetInsertBlock(cg->builder);
        LLVMBuildBr(cg->builder, mbb);
        LLVMPositionBuilderAtEnd(cg->builder, mbb);
        LLVMTypeRef rty = dx_sort_llvm_type(cg, n->sort);
        LLVMValueRef phi = LLVMBuildPhi(cg->builder, rty, "dx_ite");
        LLVMValueRef vals[2] = { tv, ev };
        LLVMBasicBlockRef bbs[2] = { tend, eend };
        LLVMAddIncoming(phi, vals, bbs, 2);
        return phi;
    }
    case DX_UNOP: {
        LLVMValueRef v = eval_dx_llvm_ex(cg, ll_fn, n->lhs, fn, param_addrs, cur_struct, cur_struct_addr, it_name, it_val);
        if (n->op == DOP_NOT || n->op == DOP_BNOT) return LLVMBuildNot(cg->builder, v, "dx_not");
        return LLVMBuildNeg(cg->builder, v, "dx_neg");
    }
    case DX_BINOP: {
        if (n->op == DOP_AND || n->op == DOP_OR) {
            LLVMValueRef lv = eval_dx_llvm_ex(cg, ll_fn, n->lhs, fn, param_addrs, cur_struct, cur_struct_addr, it_name, it_val);
            LLVMBasicBlockRef lhs_bb = LLVMGetInsertBlock(cg->builder);
            LLVMBasicBlockRef rhs_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "dx_rhs");
            LLVMBasicBlockRef merge_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "dx_merge");
            if (n->op == DOP_AND) LLVMBuildCondBr(cg->builder, lv, rhs_bb, merge_bb);
            else LLVMBuildCondBr(cg->builder, lv, merge_bb, rhs_bb);
            LLVMPositionBuilderAtEnd(cg->builder, rhs_bb);
            LLVMValueRef rv = eval_dx_llvm_ex(cg, ll_fn, n->rhs, fn, param_addrs, cur_struct, cur_struct_addr, it_name, it_val);
            LLVMBasicBlockRef rhs_end = LLVMGetInsertBlock(cg->builder);
            LLVMBuildBr(cg->builder, merge_bb);
            LLVMPositionBuilderAtEnd(cg->builder, merge_bb);
            LLVMValueRef phi = LLVMBuildPhi(cg->builder, cg->i1_ty, "dx_sc");
            LLVMValueRef short_v = LLVMConstInt(cg->i1_ty, n->op == DOP_AND ? 0 : 1, 0);
            LLVMValueRef vals[2] = { short_v, rv };
            LLVMBasicBlockRef bbs[2] = { lhs_bb, rhs_end };
            LLVMAddIncoming(phi, vals, bbs, 2);
            return phi;
        }
        LLVMValueRef lv = eval_dx_llvm_ex(cg, ll_fn, n->lhs, fn, param_addrs, cur_struct, cur_struct_addr, it_name, it_val);
        LLVMValueRef rv = eval_dx_llvm_ex(cg, ll_fn, n->rhs, fn, param_addrs, cur_struct, cur_struct_addr, it_name, it_val);
        if (n->op >= DOP_EQ && n->op <= DOP_GE) {
            if (n->lhs->sort.kind == DX_SORT_BOOL && n->rhs->sort.kind == DX_SORT_BOOL) {
                return LLVMBuildICmp(cg->builder, n->op == DOP_EQ ? LLVMIntEQ : LLVMIntNE, lv, rv, "dx_bcmp");
            }
            unsigned lw = LLVMGetIntTypeWidth(LLVMTypeOf(lv));
            unsigned rw = LLVMGetIntTypeWidth(LLVMTypeOf(rv));
            unsigned cw = lw > rw ? lw : rw;
            LLVMTypeRef cty = LLVMIntTypeInContext(cg->ctx, cw);
            int sgn = n->lhs->sort.is_signed || n->rhs->sort.is_signed;
            lv = coerce_val(cg, lv, cty, n->lhs->sort.is_signed);
            rv = coerce_val(cg, rv, cty, n->rhs->sort.is_signed);
            LLVMIntPredicate pred =
                n->op == DOP_EQ ? LLVMIntEQ :
                n->op == DOP_NE ? LLVMIntNE :
                n->op == DOP_LT ? (sgn ? LLVMIntSLT : LLVMIntULT) :
                n->op == DOP_LE ? (sgn ? LLVMIntSLE : LLVMIntULE) :
                n->op == DOP_GT ? (sgn ? LLVMIntSGT : LLVMIntUGT) :
                                  (sgn ? LLVMIntSGE : LLVMIntUGE);
            return LLVMBuildICmp(cg->builder, pred, lv, rv, "dx_cmp");
        }
        LLVMTypeRef rty = dx_sort_llvm_type(cg, n->sort);
        int sgn = n->sort.is_signed;
        lv = coerce_val(cg, lv, rty, n->lhs->sort.is_signed);
        rv = coerce_val(cg, rv, rty, n->rhs->sort.is_signed);
        switch (n->op) {
        case DOP_ADD:  return LLVMBuildAdd(cg->builder, lv, rv, "dx_add");
        case DOP_SUB:  return LLVMBuildSub(cg->builder, lv, rv, "dx_sub");
        case DOP_MUL:  return LLVMBuildMul(cg->builder, lv, rv, "dx_mul");
        case DOP_BOR:  return LLVMBuildOr(cg->builder, lv, rv, "dx_or");
        case DOP_BXOR: return LLVMBuildXor(cg->builder, lv, rv, "dx_xor");
        case DOP_BAND: return LLVMBuildAnd(cg->builder, lv, rv, "dx_and");
        case DOP_DIV:
        case DOP_MOD: {
            LLVMValueRef trap_c = LLVMBuildICmp(cg->builder, LLVMIntEQ, rv, LLVMConstNull(rty), "dx_div0");
            if (sgn) {
                unsigned bw = LLVMGetIntTypeWidth(rty);
                uint64_t min_u = (bw >= 64) ? (1ULL << 63) : (1ULL << (bw - 1));
                LLVMValueRef is_min = LLVMBuildICmp(cg->builder, LLVMIntEQ, lv, LLVMConstInt(rty, min_u, 0), "dx_min");
                LLVMValueRef is_m1 = LLVMBuildICmp(cg->builder, LLVMIntEQ, rv, LLVMConstAllOnes(rty), "dx_m1");
                trap_c = LLVMBuildOr(cg->builder, trap_c, LLVMBuildAnd(cg->builder, is_min, is_m1, "dx_dov"), "dx_dt");
            }
            emit_precond_trap_if(cg, ll_fn, trap_c, "Whisky: trap: invalid arithmetic in precondition\n");
            if (n->op == DOP_DIV) return sgn ? LLVMBuildSDiv(cg->builder, lv, rv, "dx_sdiv") : LLVMBuildUDiv(cg->builder, lv, rv, "dx_udiv");
            return sgn ? LLVMBuildSRem(cg->builder, lv, rv, "dx_srem") : LLVMBuildURem(cg->builder, lv, rv, "dx_urem");
        }
        case DOP_SHL:
        case DOP_SHR: {
            unsigned bw = LLVMGetIntTypeWidth(rty);
            LLVMValueRef soob = LLVMBuildICmp(cg->builder, LLVMIntUGE, rv, LLVMConstInt(rty, bw, 0), "dx_soob");
            emit_precond_trap_if(cg, ll_fn, soob, "Whisky: trap: shift out of range in precondition\n");
            if (n->op == DOP_SHL) return LLVMBuildShl(cg->builder, lv, rv, "dx_shl");
            return sgn ? LLVMBuildAShr(cg->builder, lv, rv, "dx_ashr") : LLVMBuildLShr(cg->builder, lv, rv, "dx_lshr");
        }
        default: break;
        }
        return LLVMConstNull(rty);
    }
    }
    return LLVMConstNull(cg->i1_ty);
}

static LLVMValueRef eval_dx_llvm(MirCodegen *cg, LLVMValueRef ll_fn,
                                 const DxNode *n, const MirFunc *fn,
                                 LLVMValueRef *param_addrs,
                                 const MirStruct *cur_struct,
                                 LLVMValueRef cur_struct_addr) {
    return eval_dx_llvm_ex(cg, ll_fn, n, fn, param_addrs, cur_struct, cur_struct_addr, NULL, NULL);
}

static void emit_refinement_check_llvm(MirCodegen *cg, LLVMValueRef ll_fn,
                                       const MirFunc *fn, const char *ref_name,
                                       LLVMValueRef val) {
    if (!ref_name || !val) return;
    const MirRefinement *rf = mir_find_refinement(cg->mir, ref_name);
    if (!rf || !rf->pred_expr || !rf->base_type) {
        emit_precond_trap_if(cg, ll_fn, LLVMConstInt(cg->i1_ty, 1, 0),
                             "Whisky: trap: unknown refinement predicate\n");
        return;
    }
    DxSort bs;
    if (!dx_sort_from_mir_type(rf->base_type, 0, &bs)) {
        emit_precond_trap_if(cg, ll_fn, LLVMConstInt(cg->i1_ty, 1, 0),
                             "Whisky: trap: uncheckable refinement predicate\n");
        return;
    }
    DxVar dv = { .name = "it", .sort = bs, .mir_type = rf->base_type };
    DxNode *pn = NULL;
    int esc = 0;
    char err[256] = "";
    if (!dx_parse_and_check(cg->arena, cg->mir, rf->pred_expr, &dv, 1, 0, 0, 1,
                            &pn, NULL, &esc, err, sizeof(err))) {
        emit_precond_trap_if(cg, ll_fn, LLVMConstInt(cg->i1_ty, 1, 0),
                             "Whisky: trap: uncheckable refinement predicate\n");
        return;
    }
    LLVMValueRef ok = eval_dx_llvm_ex(cg, ll_fn, pn, fn, NULL, NULL, NULL, "it", val);
    emit_precond_trap_if(cg, ll_fn, LLVMBuildNot(cg->builder, ok, "ref_fail"),
                         "Whisky: trap: refinement predicate violated\n");
}

static void emit_struct_inv_entry_checks(MirCodegen *cg, LLVMValueRef ll_fn,
                                         const MirFunc *fn, LLVMValueRef *param_addrs,
                                         LLVMValueRef addr, const MirType *ty, int depth) {
    if (!ty || depth > 32 || !mir_type_has_inv(cg->mir, ty)) return;
    if (ty->kind == MIR_TY_VIEW_REF || ty->kind == MIR_TY_OWNER || ty->kind == MIR_TY_HEAP) {
        LLVMValueRef inner_p = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "inv_deref");
        emit_struct_inv_entry_checks(cg, ll_fn, fn, param_addrs, inner_p, ty->inner, depth + 1);
        return;
    }
    if (ty->kind != MIR_TY_STRUCT || !ty->name) return;
    const MirStruct *ms = mir_find_struct(cg->mir, ty->name);
    if (!ms || ms->is_opaque) return;
    if (ms->inv_expr && ms->inv_expr[0]) {
        uint32_t vc = 0;
        DxVar *vars = ms->field_count ? arena_alloc(cg->arena, sizeof(*vars) * ms->field_count) : NULL;
        for (uint32_t fi = 0; fi < ms->field_count; ++fi) {
            DxSort fs;
            if (!dx_sort_from_mir_type(ms->fields[fi].type, 0, &fs)) continue;
            if (fs.kind != DX_SORT_BV && fs.kind != DX_SORT_BOOL && fs.kind != DX_SORT_FLOAT) continue;
            vars[vc++] = (DxVar){ .name = ms->fields[fi].name, .sort = fs, .mir_type = ms->fields[fi].type };
        }
        DxNode *inv_n = NULL;
        int esc = 0;
        char err[256] = "";
        if (dx_parse_and_check(cg->arena, cg->mir, ms->inv_expr, vars, vc, 0, 0, 1,
                               &inv_n, NULL, &esc, err, sizeof(err))) {
            LLVMValueRef ok = eval_dx_llvm(cg, ll_fn, inv_n, fn, param_addrs, ms, addr);
            emit_precond_trap_if(cg, ll_fn, LLVMBuildNot(cg->builder, ok, "inv_fail"),
                                 "Whisky: trap: struct invariant violated\n");
        } else {
            emit_precond_trap_if(cg, ll_fn, LLVMConstInt(cg->i1_ty, 1, 0),
                                 "Whisky: trap: uncheckable struct invariant\n");
        }
    }
    MirStructLayout *lay = wky_cg_struct_layout(cg, ms->name);
    if (!lay) return;
    for (uint32_t fi = 0; fi < ms->field_count; ++fi) {
        if (mir_type_has_inv(cg->mir, ms->fields[fi].type)) {
            LLVMValueRef faddr = LLVMBuildStructGEP2(cg->builder, lay->llvm_ty, addr,
                                                     lay->llvm_field_indices[fi], ms->fields[fi].name);
            emit_struct_inv_entry_checks(cg, ll_fn, fn, param_addrs, faddr,
                                         ms->fields[fi].type, depth + 1);
        }
    }
}

static int emit_checked_entry_wrapper(MirCodegen *cg, const MirFunc *fn, LLVMValueRef proven_fn,
                                      char *err_buf, size_t err_cap) {
    LLVMValueRef ll_fn = LLVMGetNamedFunction(cg->mod, fn->name);
    if (!ll_fn) return 1;
    LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "entry");
    LLVMPositionBuilderAtEnd(cg->builder, entry);
    LLVMSetCurrentDebugLocation2(cg->builder, NULL);

    if (!strcmp(fn->name, "main") && !main_needs_wrapper(fn) && LLVMCountParams(ll_fn) == 2)
        capture_process_arguments(cg, ll_fn);

    LLVMValueRef *raw_params = fn->param_count ? calloc(fn->param_count, sizeof(*raw_params)) : NULL;
    LLVMValueRef *param_addrs = fn->param_count ? calloc(fn->param_count, sizeof(*param_addrs)) : NULL;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        raw_params[pi] = LLVMGetParam(ll_fn, pi);
        if (pass_by_ptr(fn->params[pi].type, fn->params[pi].mode)) {
            param_addrs[pi] = raw_params[pi];
        } else {
            LLVMTypeRef pt = wky_cg_lower_type(cg, fn->params[pi].type);
            param_addrs[pi] = build_entry_alloca(cg, ll_fn, pt, fn->params[pi].type, fn->params[pi].name);
            if (LLVMGetTypeKind(pt) != LLVMVoidTypeKind)
                LLVMBuildStore(cg->builder, raw_params[pi], param_addrs[pi]);
        }
    }

    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (fn->params[pi].mode == MIR_MODE_OUT) continue;
        if (mir_type_has_inv(cg->mir, fn->params[pi].type))
            emit_struct_inv_entry_checks(cg, ll_fn, fn, param_addrs,
                                         param_addrs[pi], fn->params[pi].type, 0);
    }

    if (fn->requires_expr && fn->requires_expr[0]) {
        DxVar *vars = fn->param_count ? arena_alloc(cg->arena, sizeof(*vars) * fn->param_count) : NULL;
        uint32_t vc = 0;
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            DxSort ps;
            if (!dx_sort_from_mir_type(fn->params[pi].type, 0, &ps)) continue;
            if (ps.kind != DX_SORT_BV && ps.kind != DX_SORT_BOOL && ps.kind != DX_SORT_FLOAT) continue;
            vars[vc++] = (DxVar){ .name = fn->params[pi].name, .sort = ps, .mir_type = fn->params[pi].type };
        }
        DxNode *req_n = NULL;
        int esc = 0;
        char perr[256] = "";
        if (!dx_parse_and_check(cg->arena, cg->mir, fn->requires_expr, vars, vc, 0, 0, 1,
                                &req_n, NULL, &esc, perr, sizeof(perr))) {
            free(param_addrs);
            free(raw_params);
            snprintf(err_buf, err_cap, "cannot emit runtime check for '%s' @requires(%s): %s",
                     fn->name, fn->requires_expr, perr);
            return 0;
        }
        LLVMValueRef ok = eval_dx_llvm(cg, ll_fn, req_n, fn, param_addrs, NULL, NULL);
        emit_precond_trap_if(cg, ll_fn, LLVMBuildNot(cg->builder, ok, "req_fail"),
                             "Whisky: trap: precondition violated\n");
    }

    LLVMValueRef call = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(proven_fn),
                                       proven_fn, raw_params, fn->param_count, "");
    if (!fn->assurance.is_secret) LLVMSetTailCall(call, 1);
    LLVMTypeRef rt = LLVMGetReturnType(LLVMGlobalGetValueType(proven_fn));
    if (LLVMGetTypeKind(rt) == LLVMVoidTypeKind) LLVMBuildRetVoid(cg->builder);
    else LLVMBuildRet(cg->builder, call);

    free(param_addrs);
    free(raw_params);
    return 1;
}

static int mir_func_can_skip_entry_ref(const MirModule *mod, const MirFunc *fn) {
    if (!mod || !fn || mod->draft_mode || fn->assurance.is_draft ||
        !mod->contracts_verified || !fn->ret_refinement_proved ||
        fn->is_pub || fn->is_c_abi)
        return 0;
    for (const MirFunc *of = mod->funcs; of; of = of->next) {
        if (of->assurance.is_draft) return 0;
        for (uint32_t bi = 0; bi < of->block_count; ++bi) {
            const MirBlock *ob = &of->blocks[bi];
            for (uint32_t ii = 0; ii < ob->inst_count; ++ii) {
                const MirInst *oi = &ob->insts[ii];
                if (oi->op == MIR_OP_FUNC_ADDR && oi->callee_name && fn->name &&
                    !strcmp(oi->callee_name, fn->name))
                    return 0;
            }
        }
    }
    return 1;
}

static int lower_func_body(MirCodegen *cg, const MirFunc *fn, LLVMValueRef ll_fn,
                           int capture_args, char *err_buf, size_t err_cap) {
    if (!ll_fn || fn->is_extern) return 1;
    wky_mir_di_attach_func(cg, ll_fn, fn);
    LLVMBasicBlockRef *bbs = calloc(fn->block_count, sizeof(*bbs));
    for (uint32_t bi = 0; bi < fn->block_count; ++bi)
        bbs[bi] = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, fn->blocks[bi].label);
    LLVMPositionBuilderAtEnd(cg->builder, bbs[0]);
    wky_mir_di_set_loc(cg, ll_fn, fn->line, fn->col);

    /* If main() captures CLI args for std.process.arg_count/arg_at, store them first. */
    if (capture_args && !strcmp(fn->name, "main") && !main_needs_wrapper(fn) && LLVMCountParams(ll_fn) == 2)
        capture_process_arguments(cg, ll_fn);

    LLVMValueRef *param_vals = fn->param_count ? calloc(fn->param_count, sizeof(*param_vals)) : NULL;
    if (fn->assurance.is_secret) {
        emit_secret_entry_barrier_with_params(cg, ll_fn, fn, param_vals);
    } else {
        for (uint32_t pi = 0; pi < fn->param_count; ++pi)
            param_vals[pi] = LLVMGetParam(ll_fn, pi);
    }
    LLVMValueRef *slots = fn->local_count ? calloc(fn->local_count, sizeof(*slots)) : NULL;
    for (uint32_t i = 0; i < fn->local_count; ++i) {
        const MirLocal *l = &fn->locals[i];
        if (l->is_ghost) continue;
        LLVMTypeRef lt = wky_cg_lower_type(cg, l->type);
        if (l->is_param) {
            for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                if (fn->params[pi].local_id == i) {
                    LLVMValueRef pv = param_vals[pi];
                    if (pass_by_ptr(fn->params[pi].type, fn->params[pi].mode)) {
                        slots[i] = pv;
                    } else {
                        slots[i] = build_entry_alloca(cg, ll_fn, lt, l->type, l->name);
                        if (LLVMGetTypeKind(lt) != LLVMVoidTypeKind)
                            LLVMBuildStore(cg->builder, pv, slots[i]);
                    }
                    wky_mir_di_declare_local(cg, ll_fn, slots[i], l, pi + 1u);
                    break;
                }
            }
        } else if (l->is_global) {
            LLVMValueRef gv = l->name ? LLVMGetNamedGlobal(cg->mod, l->name) : NULL;
            if (gv) {
                slots[i] = gv;
            } else {
                slots[i] = build_entry_alloca(cg, ll_fn, lt, l->type, l->name);
                if (LLVMGetTypeKind(lt) != LLVMVoidTypeKind)
                    LLVMBuildStore(cg->builder, LLVMConstNull(lt), slots[i]);
            }
        } else {
            slots[i] = build_entry_alloca(cg, ll_fn, lt, l->type, l->name);
            if (LLVMGetTypeKind(lt) != LLVMVoidTypeKind)
                LLVMBuildStore(cg->builder, LLVMConstNull(lt), slots[i]);
            wky_mir_di_declare_local(cg, ll_fn, slots[i], l, 0);
        }
    }
    free(param_vals);

    /* Runtime refinement checks on non-out params for unverified, --draft, or public/C-ABI/address-taken entry points. */
    int skip_entry_ref = mir_func_can_skip_entry_ref(cg->mir, fn);
    if (!skip_entry_ref) {
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            if (fn->params[pi].mode == MIR_MODE_OUT || !fn->params[pi].refinement_name) continue;
            uint32_t lid = fn->params[pi].local_id;
            if (lid >= fn->local_count || !slots[lid]) continue;
            LLVMTypeRef pt = wky_cg_lower_type(cg, fn->params[pi].type);
            if (LLVMGetTypeKind(pt) != LLVMVoidTypeKind) {
                LLVMValueRef pv = LLVMBuildLoad2(cg->builder, pt, slots[lid], "ref_arg");
                emit_refinement_check_llvm(cg, ll_fn, fn, fn->params[pi].refinement_name, pv);
            }
        }
    }

    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        /* Block 0 may have been split by entry refinement checks (req_ok / dx_merge);
         * continue emitting its body at the current insert block. */
        if (bi != 0) LLVMPositionBuilderAtEnd(cg->builder, bbs[bi]);
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->is_ghost) continue;
            wky_mir_di_set_loc(cg, ll_fn, in->line ? in->line : fn->line, in->col);
            int proved_tf = (!cg->mir->draft_mode && !fn->assurance.is_draft &&
                             cg->mir->contracts_verified &&
                             (in->proof_flags & MIR_INSN_PROVED_TRAP_FREE)) ? 1 : 0;
            int allow_unchecked = (in->is_unchecked && !fn->assurance.is_no_abort &&
                                   !fn->assurance.is_boundary && !cg->mir->strict_cert) ? 1 : 0;

            switch (in->op) {
            case MIR_OP_NOP:
            case MIR_OP_END_LOAN:
            case MIR_OP_END_SCOPE:
            case MIR_OP_ORIGIN_JOIN:
            case MIR_OP_LOOP_INDEX:
            case MIR_OP_GHOST:
            case MIR_OP_ASSERT:
            case MIR_OP_ASSUME:
            case MIR_OP_LINEARIZE:
            case MIR_OP_COUNT:
                break;

            case MIR_OP_CONST_INT:
                if (in->dst_local != MIR_NO_LOCAL) {
                    LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    if (LLVMGetTypeKind(dt) == LLVMIntegerTypeKind)
                        LLVMBuildStore(cg->builder, LLVMConstInt(dt, (unsigned long long)in->int_imm, 1), slots[in->dst_local]);
                    else if (is_llvm_fp(LLVMGetTypeKind(dt)))
                        LLVMBuildStore(cg->builder, LLVMConstReal(dt, (double)in->int_imm), slots[in->dst_local]);
                    else if (LLVMGetTypeKind(dt) == LLVMPointerTypeKind && in->int_imm == 0)
                        LLVMBuildStore(cg->builder, LLVMConstNull(dt), slots[in->dst_local]);
                }
                break;

            case MIR_OP_CONST_BOOL:
                if (in->dst_local != MIR_NO_LOCAL)
                    LLVMBuildStore(cg->builder, LLVMConstInt(cg->i1_ty, in->int_imm ? 1 : 0, 0), slots[in->dst_local]);
                break;

            case MIR_OP_CONST_FLOAT:
                if (in->dst_local != MIR_NO_LOCAL) {
                    LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    if (is_llvm_fp(LLVMGetTypeKind(dt)))
                        LLVMBuildStore(cg->builder, LLVMConstReal(dt, in->float_imm), slots[in->dst_local]);
                }
                break;

            case MIR_OP_CONST_STR:
                if (in->dst_local != MIR_NO_LOCAL) {
                    LLVMValueRef gs = make_const_cstr(cg, in->str_imm ? in->str_imm : "", in->str_len);
                    if (fn->locals[in->dst_local].type->kind == MIR_TY_RAW_PTR) {
                        LLVMBuildStore(cg->builder, gs, slots[in->dst_local]);
                        break;
                    }
                    LLVMTypeRef st = wky_cg_slice_type(cg);
                    LLVMValueRef sl = LLVMConstNull(st);
                    sl = LLVMBuildInsertValue(cg->builder, sl, gs, 0, "str_p");
                    sl = LLVMBuildInsertValue(cg->builder, sl, LLVMConstInt(cg->i64_ty, in->str_len, 0), 1, "str_l");
                    LLVMBuildStore(cg->builder, sl, slots[in->dst_local]);
                }
                break;

            case MIR_OP_CONST_NULL:
            case MIR_OP_VEC_NEW:
                if (in->dst_local != MIR_NO_LOCAL) {
                    LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    if (LLVMGetTypeKind(dt) != LLVMVoidTypeKind)
                        LLVMBuildStore(cg->builder, LLVMConstNull(dt), slots[in->dst_local]);
                }
                break;

            case MIR_OP_FAULT_CREATE:
                if (in->dst_local != MIR_NO_LOCAL)
                    LLVMBuildStore(cg->builder, LLVMConstInt(cg->i32_ty, (unsigned long long)(in->int_imm ? in->int_imm : 1), 0),
                                   slots[in->dst_local]);
                break;

            case MIR_OP_FINISH_STRUCT: {
                const MirType *type = NULL;
                LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &type, ll_fn);
                MirStructLayout *lay = (type && type->name) ? wky_cg_struct_layout(cg, type->name) : NULL;
                if (lay && lay->ms && lay->ms->destructor) {
                    LLVMValueRef flag = LLVMBuildStructGEP2(cg->builder, lay->llvm_ty, addr,
                                                            lay->destructor_flag_index, "cleanup_flag");
                    LLVMBuildStore(cg->builder, LLVMConstInt(cg->i8_ty, 1, 0), flag);
                }
                break;
            }

            case MIR_OP_FUNC_ADDR:
                if (in->dst_local != MIR_NO_LOCAL && in->callee_name) {
                    const MirFunc *tf = mir_find_func(cg->mir, in->callee_name);
                    LLVMValueRef fa = tf ? wky_mir_cb_func_addr(cg, tf) : LLVMGetNamedFunction(cg->mod, in->callee_name);
                    if (fa) LLVMBuildStore(cg->builder, fa, slots[in->dst_local]);
                }
                break;

            case MIR_OP_SIZEOF:
                if (in->dst_local != MIR_NO_LOCAL) {
                    uint64_t val = 0;
                    if (in->int_imm == 0) {
                        val = wky_cg_type_size(cg, in->cast_type);
                    } else if (in->int_imm == 1) {
                        val = wky_cg_type_align(cg, in->cast_type);
                    } else if (in->int_imm == 2 && in->cast_type && in->cast_type->kind == MIR_TY_STRUCT && in->callee_name) {
                        MirStructLayout *lay = wky_cg_struct_layout(cg, in->cast_type->name);
                        if (lay) {
                            for (uint32_t fi = 0; fi < lay->ms->field_count; ++fi)
                                if (!strcmp(lay->ms->fields[fi].name, in->callee_name)) { val = lay->field_offsets[fi]; break; }
                        }
                    }
                    LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    LLVMBuildStore(cg->builder, LLVMConstInt(dt, val, 0), slots[in->dst_local]);
                }
                break;

            case MIR_OP_ENUM_CONSTRUCT:
                if (in->dst_local != MIR_NO_LOCAL) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
                    if (dmt && dmt->kind == MIR_TY_OPTION) {
                        LLVMValueRef v = LLVMConstNull(dt);
                        v = LLVMBuildInsertValue(cg->builder, v, LLVMConstInt(cg->i1_ty, in->int_imm ? 1 : 0, 0), 0, "ot");
                        if (in->int_imm && in->arg_count >= 1) {
                            const MirType *source_ty = NULL;
                            LLVMValueRef source = resolve_path_addr(cg, fn, slots, &in->args[0].path, &source_ty, ll_fn);
                            LLVMValueRef pv = LLVMBuildLoad2(cg->builder, wky_cg_lower_type(cg, source_ty), source, "payload");
                            LLVMTypeRef it = LLVMStructGetTypeAtIndex(dt, 1);
                            v = LLVMBuildInsertValue(cg->builder, v, coerce_val(cg, pv, it, is_signed_mir_type(dmt->inner)), 1, "ov");
                            zero_if_owning(cg, source, source_ty);
                        }
                        LLVMBuildStore(cg->builder, v, slots[in->dst_local]);
                    } else if (dmt && dmt->kind == MIR_TY_RESULT) {
                        LLVMValueRef v = LLVMConstNull(dt);
                        v = LLVMBuildInsertValue(cg->builder, v, LLVMConstInt(cg->i1_ty, in->int_imm ? 1 : 0, 0), 0, "rt");
                        if (in->arg_count >= 1) {
                            unsigned fi = in->int_imm ? 1u : 2u;
                            const MirType *pmt = in->int_imm ? dmt->inner : dmt->error;
                            const MirType *source_ty = NULL;
                            LLVMValueRef source = resolve_path_addr(cg, fn, slots, &in->args[0].path, &source_ty, ll_fn);
                            LLVMValueRef pv = LLVMBuildLoad2(cg->builder, wky_cg_lower_type(cg, source_ty), source, "payload");
                            LLVMTypeRef it = LLVMStructGetTypeAtIndex(dt, fi);
                            v = LLVMBuildInsertValue(cg->builder, v, coerce_val(cg, pv, it, is_signed_mir_type(pmt)), fi, "rv");
                            zero_if_owning(cg, source, source_ty);
                        }
                        LLVMBuildStore(cg->builder, v, slots[in->dst_local]);
                    } else if (dmt && dmt->kind == MIR_TY_ENUM) {
                        const MirEnum *en = mir_find_enum(cg->mir, dmt->name);
                        if (!en || !en->has_payload) {
                            LLVMBuildStore(cg->builder, LLVMConstInt(cg->i32_ty, (unsigned long long)in->int_imm, 1),
                                           slots[in->dst_local]);
                        } else {
                            LLVMBuildStore(cg->builder, LLVMConstNull(dt), slots[in->dst_local]);
                            LLVMValueRef tp = LLVMBuildStructGEP2(cg->builder, dt, slots[in->dst_local], 0, "etag_p");
                            LLVMBuildStore(cg->builder, LLVMConstInt(cg->i64_ty, (unsigned long long)in->int_imm, 1), tp);
                            if (in->variant_index < en->variant_count && in->arg_count > 0) {
                                const MirEnumVariant *ev = &en->variants[in->variant_index];
                                LLVMTypeRef pst = enum_payload_type(cg, ev);
                                LLVMValueRef pp = LLVMBuildStructGEP2(cg->builder, dt, slots[in->dst_local], 1, "epay");
                                for (uint32_t j = 0; j < ev->payload_count && j < in->arg_count; ++j) {
                                    const MirType *aty = NULL;
                                    LLVMValueRef aslot = resolve_path_addr(cg, fn, slots, &in->args[j].path, &aty, ll_fn);
                                    LLVMValueRef av = load_path(cg, fn, slots, &in->args[j].path, ll_fn);
                                    zero_if_owning(cg, aslot, aty);
                                    LLVMValueRef fp = LLVMBuildStructGEP2(cg->builder, pst, pp, j, "efld");
                                    LLVMBuildStore(cg->builder, coerce_val(cg, av, LLVMStructGetTypeAtIndex(pst, j),
                                                                        is_signed_mir_type(ev->payload_types[j])), fp);
                                }
                            }
                        }
                    }
                }
                break;

            case MIR_OP_ENUM_TAG:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *sty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &sty, ll_fn);
                    LLVMValueRef tag = LLVMConstNull(cg->i64_ty);
                    if (sty && (sty->kind == MIR_TY_OPTION || sty->kind == MIR_TY_RESULT)) {
                        LLVMTypeRef st = wky_cg_lower_type(cg, sty);
                        LLVMValueRef b = LLVMBuildLoad2(cg->builder, cg->i1_ty,
                                                        LLVMBuildStructGEP2(cg->builder, st, addr, 0, "tp"), "tb");
                        tag = LLVMBuildZExt(cg->builder, b, cg->i64_ty, "t64");
                    } else if (sty && sty->kind == MIR_TY_ENUM) {
                        const MirEnum *en = mir_find_enum(cg->mir, sty->name);
                        if (!en || !en->has_payload) {
                            LLVMValueRef t32 = LLVMBuildLoad2(cg->builder, cg->i32_ty, addr, "t32");
                            tag = LLVMBuildSExt(cg->builder, t32, cg->i64_ty, "t64");
                        } else {
                            LLVMTypeRef st = wky_cg_lower_type(cg, sty);
                            tag = LLVMBuildLoad2(cg->builder, cg->i64_ty,
                                                 LLVMBuildStructGEP2(cg->builder, st, addr, 0, "tp"), "t64");
                        }
                    }
                    LLVMBuildStore(cg->builder, tag, slots[in->dst_local]);
                }
                break;

            case MIR_OP_ENUM_PAYLOAD:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *sty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &sty, ll_fn);
                    LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    if (sty && sty->kind == MIR_TY_OPTION) {
                        LLVMTypeRef st = wky_cg_lower_type(cg, sty);
                        LLVMValueRef fp = LLVMBuildStructGEP2(cg->builder, st, addr, 1, "op");
                        LLVMValueRef v = LLVMBuildLoad2(cg->builder, LLVMStructGetTypeAtIndex(st, 1), fp, "ov");
                        zero_if_owning(cg, fp, sty->inner);
                        LLVMBuildStore(cg->builder, coerce_val(cg, v, dt, is_signed_mir_type(sty->inner)), slots[in->dst_local]);
                    } else if (sty && sty->kind == MIR_TY_RESULT) {
                        LLVMTypeRef st = wky_cg_lower_type(cg, sty);
                        unsigned fi = in->variant_index ? 1u : 2u;
                        LLVMValueRef fp = LLVMBuildStructGEP2(cg->builder, st, addr, fi, "rp");
                        LLVMValueRef v = LLVMBuildLoad2(cg->builder, LLVMStructGetTypeAtIndex(st, fi), fp, "rv");
                        const MirType *payload_ty = fi == 1 ? sty->inner : sty->error;
                        zero_if_owning(cg, fp, payload_ty);
                        LLVMBuildStore(cg->builder, coerce_val(cg, v, dt, is_signed_mir_type(payload_ty)), slots[in->dst_local]);
                    } else if (sty && sty->kind == MIR_TY_ENUM) {
                        const MirEnum *en = mir_find_enum(cg->mir, sty->name);
                        if (en && en->has_payload && in->variant_index < en->variant_count) {
                            const MirEnumVariant *ev = &en->variants[in->variant_index];
                            LLVMTypeRef pst = enum_payload_type(cg, ev);
                            LLVMTypeRef st = wky_cg_lower_type(cg, sty);
                            LLVMValueRef pp = LLVMBuildStructGEP2(cg->builder, st, addr, 1, "ep");
                            LLVMValueRef fp = LLVMBuildStructGEP2(cg->builder, pst, pp, in->field_index, "ef");
                            LLVMValueRef v = LLVMBuildLoad2(cg->builder, LLVMStructGetTypeAtIndex(pst, in->field_index), fp, "ev");
                            zero_if_owning(cg, fp, ev->payload_types[in->field_index]);
                            LLVMBuildStore(cg->builder, coerce_val(cg, v, dt, is_signed_mir_type(ev->payload_types[in->field_index])), slots[in->dst_local]);
                        }
                    }
                }
                break;

            case MIR_OP_SLICE_LEN:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *sty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &sty, ll_fn);
                    LLVMValueRef dp = NULL, ln = NULL;
                    extract_slice_ptr_len(cg, addr, sty, &dp, &ln);
                    LLVMBuildStore(cg->builder, ln, slots[in->dst_local]);
                }
                break;

            case MIR_OP_SLICE_SUB:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *sty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &sty, ll_fn);
                    LLVMValueRef base_ptr = NULL, base_len = NULL;
                    if (sty && sty->kind == MIR_TY_VIEW_REF && sty->inner &&
                        sty->inner->kind == MIR_TY_RAW_PTR) {
                        addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "slice_ref");
                        sty = sty->inner;
                    }
                    if (sty && sty->kind == MIR_TY_RAW_PTR) {
                        /* The caller supplies the extent in unsafe code. Check only
                         * that the range fits in the signed index representation. */
                        base_ptr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, addr, "slice_raw");
                        base_len = LLVMConstInt(cg->i64_ty, INT64_MAX, 0);
                    } else {
                        extract_slice_ptr_len(cg, addr, sty, &base_ptr, &base_len);
                    }
                    LLVMValueRef st_v = (in->int_imm & 1) && in->has_src2_path
                        ? coerce_val(cg, load_path(cg, fn, slots, &in->src2_path, ll_fn), cg->i64_ty, 1)
                        : LLVMConstNull(cg->i64_ty);
                    LLVMValueRef en_v = (in->int_imm & 2) && in->arg_count >= 1
                        ? coerce_val(cg, load_path(cg, fn, slots, &in->args[0].path, ll_fn), cg->i64_ty, 1)
                        : base_len;
                    LLVMValueRef bad_end = LLVMConstNull(cg->i1_ty);
                    if ((in->int_imm & 4) && (in->int_imm & 2)) {
                        bad_end = LLVMBuildICmp(cg->builder, LLVMIntUGE, en_v, base_len, "end_oob");
                        en_v = LLVMBuildAdd(cg->builder, en_v, LLVMConstInt(cg->i64_ty, 1, 0), "inc_end");
                    }
                    if (!proved_tf && !allow_unchecked && cg->mir->bounds_check_mode >= 0) {
                        LLVMValueRef c1 = LLVMBuildICmp(cg->builder, LLVMIntSLT, st_v, LLVMConstNull(cg->i64_ty), "sneg");
                        LLVMValueRef c2 = LLVMBuildICmp(cg->builder, LLVMIntSGT, st_v, en_v, "sgt");
                        LLVMValueRef c3 = LLVMBuildICmp(cg->builder, LLVMIntUGT, en_v, base_len, "egtl");
                        LLVMValueRef out_of_bounds = LLVMBuildOr(cg->builder,
                            LLVMBuildOr(cg->builder, c1, c2, "b1"),
                            LLVMBuildOr(cg->builder, c3, bad_end, "b2"), "soob");
                        emit_trap_if_site_msg(cg, ll_fn, out_of_bounds, NULL,
                                              "Whisky: trap: slice range out of bounds\n");
                    }
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    LLVMTypeRef et = (dmt && dmt->inner) ? wky_cg_lower_type(cg, dmt->inner) : cg->i8_ty;
                    if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
                    LLVMValueRef new_p = LLVMBuildGEP2(cg->builder, et, base_ptr, &st_v, 1, "subp");
                    LLVMValueRef new_l = LLVMBuildSub(cg->builder, en_v, st_v, "subl");
                    LLVMValueRef sl = LLVMConstNull(wky_cg_slice_type(cg));
                    sl = LLVMBuildInsertValue(cg->builder, sl, new_p, 0, "sl0");
                    sl = LLVMBuildInsertValue(cg->builder, sl, new_l, 1, "sl1");
                    LLVMBuildStore(cg->builder, sl, slots[in->dst_local]);
                }
                break;

            case MIR_OP_INTRINSIC:
                if (in->callee_name) {
                    if (!strcmp(in->callee_name, "__wky_slice_data") && in->arg_count >= 1 && in->dst_local != MIR_NO_LOCAL) {
                        const MirType *sty = NULL;
                        LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->args[0].path, &sty, ll_fn);
                        LLVMValueRef dp = NULL, ln = NULL;
                        extract_slice_ptr_len(cg, addr, sty, &dp, &ln);
                        LLVMBuildStore(cg->builder, dp, slots[in->dst_local]);
                    } else if (!strcmp(in->callee_name, "__wky_print_view") && in->arg_count >= 1) {
                        const MirType *sty = NULL;
                        LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->args[0].path, &sty, ll_fn);
                        LLVMValueRef dp = NULL, ln = NULL;
                        extract_slice_ptr_len(cg, addr, sty, &dp, &ln);
                        LLVMValueRef psfn = LLVMGetNamedFunction(cg->mod, "__wky_print_str");
                        if (!psfn) {
                            LLVMTypeRef ps[2] = { cg->ptr_ty, cg->i64_ty };
                            psfn = LLVMAddFunction(cg->mod, "__wky_print_str", LLVMFunctionType(LLVMVoidTypeInContext(cg->ctx), ps, 2, 0));
                        }
                        LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(psfn), psfn, (LLVMValueRef[]){ dp, ln }, 2, "");
                    } else if (!strcmp(in->callee_name, "__wky_str_cmp") && in->arg_count == 2 && in->dst_local != MIR_NO_LOCAL) {
                        const MirType *s0 = NULL, *s1 = NULL;
                        LLVMValueRef a0 = resolve_path_addr(cg, fn, slots, &in->args[0].path, &s0, ll_fn);
                        LLVMValueRef a1 = resolve_path_addr(cg, fn, slots, &in->args[1].path, &s1, ll_fn);
                        LLVMValueRef p0, l0, p1, l1;
                        extract_slice_ptr_len(cg, a0, s0, &p0, &l0);
                        extract_slice_ptr_len(cg, a1, s1, &p1, &l1);
                        LLVMValueRef shorter = LLVMBuildICmp(cg->builder, LLVMIntULT, l0, l1, "shorter");
                        LLVMValueRef prefix_len = LLVMBuildSelect(cg->builder, shorter, l0, l1, "prefix_len");
                        LLVMValueRef lengths_equal = LLVMBuildICmp(cg->builder, LLVMIntEQ, l0, l1, "same_length");
                        LLVMValueRef zero = LLVMConstNull(cg->i32_ty);
                        LLVMValueRef len_cmp = LLVMBuildSelect(cg->builder, shorter,
                            LLVMConstAllOnes(cg->i32_ty), LLVMConstInt(cg->i32_ty, 1, 0), "len_order");
                        len_cmp = LLVMBuildSelect(cg->builder, lengths_equal, zero, len_cmp, "len_cmp");
                        LLVMValueRef empty = LLVMBuildIsNull(cg->builder, prefix_len, "empty_prefix");
                        LLVMBasicBlockRef start_bb = LLVMGetInsertBlock(cg->builder);
                        LLVMBasicBlockRef cmp_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "str_cmp_prefix");
                        LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "str_cmp_done");
                        LLVMBuildCondBr(cg->builder, empty, done_bb, cmp_bb);
                        LLVMPositionBuilderAtEnd(cg->builder, cmp_bb);
                        LLVMValueRef mcfn = LLVMGetNamedFunction(cg->mod, "memcmp");
                        if (!mcfn) {
                            LLVMTypeRef params[3] = { cg->ptr_ty, cg->ptr_ty, cg->i64_ty };
                            mcfn = LLVMAddFunction(cg->mod, "memcmp", LLVMFunctionType(cg->i32_ty, params, 3, 0));
                        }
                        LLVMValueRef cmp = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(mcfn), mcfn,
                            (LLVMValueRef[]){ p0, p1, prefix_len }, 3, "prefix_cmp");
                        LLVMValueRef prefix_equal = LLVMBuildIsNull(cg->builder, cmp, "prefix_equal");
                        LLVMValueRef order = LLVMBuildSelect(cg->builder, prefix_equal, len_cmp, cmp, "str_order");
                        LLVMBuildBr(cg->builder, done_bb);
                        LLVMPositionBuilderAtEnd(cg->builder, done_bb);
                        LLVMValueRef result = LLVMBuildPhi(cg->builder, cg->i32_ty, "str_cmp");
                        LLVMAddIncoming(result, (LLVMValueRef[]){ len_cmp, order },
                                        (LLVMBasicBlockRef[]){ start_bb, cmp_bb }, 2);
                        LLVMBuildStore(cg->builder, result, slots[in->dst_local]);
                    } else if (!strcmp(in->callee_name, "__wky_ptr_diff") && in->arg_count == 2 &&
                               in->dst_local != MIR_NO_LOCAL) {
                        const MirType *pointer_ty = fn->locals[in->args[0].path.root_local].type;
                        LLVMTypeRef elem = wky_cg_lower_type(cg, pointer_ty->inner);
                        if (LLVMGetTypeKind(elem) == LLVMVoidTypeKind) elem = cg->i8_ty;
                        LLVMValueRef lhs = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
                        LLVMValueRef rhs = load_path(cg, fn, slots, &in->args[1].path, ll_fn);
                        LLVMBuildStore(cg->builder, LLVMBuildPtrDiff2(cg->builder, elem, lhs, rhs, "ptrdiff"),
                                       slots[in->dst_local]);
                    } else if ((!strcmp(in->callee_name, "__wky_ptr_add") || !strcmp(in->callee_name, "__wky_ptr_sub")) &&
                               in->arg_count == 2 && in->dst_local != MIR_NO_LOCAL) {
                        const MirType *dmt = fn->locals[in->dst_local].type;
                        LLVMTypeRef et = (dmt && dmt->inner) ? wky_cg_lower_type(cg, dmt->inner) : cg->i8_ty;
                        if (LLVMGetTypeKind(et) == LLVMVoidTypeKind) et = cg->i8_ty;
                        LLVMValueRef p = load_path(cg, fn, slots, &in->args[0].path, ll_fn);
                        LLVMValueRef off = coerce_val(cg, load_path(cg, fn, slots, &in->args[1].path, ll_fn), cg->i64_ty, 1);
                        if (!strcmp(in->callee_name, "__wky_ptr_sub"))
                            off = LLVMBuildNeg(cg->builder, off, "noff");
                        LLVMValueRef res = LLVMBuildGEP2(cg->builder, et, p, &off, 1, "pgep");
                        LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
                    } else if ((!strcmp(in->callee_name, "qadd") || !strcmp(in->callee_name, "qsub") || !strcmp(in->callee_name, "qmul") ||
                                !strcmp(in->callee_name, "sat_add") || !strcmp(in->callee_name, "sat_sub") || !strcmp(in->callee_name, "sat_mul")) &&
                               in->arg_count == 2 && in->dst_local != MIR_NO_LOCAL) {
                        const MirType *dmt = fn->locals[in->dst_local].type;
                        LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
                        LLVMValueRef l = coerce_val(cg, load_path(cg, fn, slots, &in->args[0].path, ll_fn), dt, is_signed_mir_type(dmt));
                        LLVMValueRef r = coerce_val(cg, load_path(cg, fn, slots, &in->args[1].path, ll_fn), dt, is_signed_mir_type(dmt));
                        LLVMBuildStore(cg->builder, emit_sat_op(cg, in->callee_name, dmt, l, r), slots[in->dst_local]);
                    } else if ((!strcmp(in->callee_name, "sum") || !strcmp(in->callee_name, "max") ||
                                !strcmp(in->callee_name, "min") || !strcmp(in->callee_name, "dot")) &&
                               in->arg_count >= 1 && in->dst_local != MIR_NO_LOCAL) {
                        const MirType *s0 = NULL, *s1 = NULL;
                        LLVMValueRef a0 = resolve_path_addr(cg, fn, slots, &in->args[0].path, &s0, ll_fn);
                        LLVMValueRef p0 = NULL, l0 = NULL, p1 = NULL, l1 = NULL;
                        extract_slice_ptr_len(cg, a0, s0, &p0, &l0);
                        if (in->arg_count >= 2) {
                            LLVMValueRef a1 = resolve_path_addr(cg, fn, slots, &in->args[1].path, &s1, ll_fn);
                            extract_slice_ptr_len(cg, a1, s1, &p1, &l1);
                        }
                        const MirType *unw = (s0 && s0->kind == MIR_TY_VIEW_REF && s0->inner) ? s0->inner : s0;
                        const MirType *et = unw ? unw->inner : NULL;
                        LLVMValueRef r = emit_reduction_intrinsic(cg, ll_fn, in->callee_name, et, p0, l0, p1, l1,
                                                                  fn->locals[in->dst_local].type);
                        LLVMBuildStore(cg->builder, r, slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_ALLOC:
                if (in->dst_local != MIR_NO_LOCAL) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    if (dmt && (dmt->kind == MIR_TY_SHARED || dmt->kind == MIR_TY_ATOMIC_SHARED)) {
                        LLVMTypeRef it = dmt->inner ? wky_cg_lower_type(cg, dmt->inner) : cg->i8_ty;
                        if (LLVMGetTypeKind(it) == LLVMVoidTypeKind) it = cg->i8_ty;
                        LLVMTypeRef rc_fields[2] = { cg->i64_ty, it };
                        LLVMTypeRef rc_ty = LLVMStructTypeInContext(cg->ctx, rc_fields, 2, 0);
                        uint64_t rsz = type_byte_size(cg, rc_ty);
                        LLVMValueRef mem = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->calloc_fn),
                            cg->calloc_fn, (LLVMValueRef[]){ LLVMConstInt(cg->i64_ty, 1, 0), LLVMConstInt(cg->i64_ty, rsz, 0) }, 2, "rc_alloc");
                        emit_trap_if(cg, ll_fn, LLVMBuildIsNull(cg->builder, mem, "oom"));
                        LLVMBuildStore(cg->builder, LLVMConstInt(cg->i64_ty, 1, 0), mem);
                        if (in->has_src_path) {
                            LLVMValueRef iv = coerce_val(cg, load_path(cg, fn, slots, &in->src_path, ll_fn), it, 0);
                            LLVMBuildStore(cg->builder, iv, LLVMBuildStructGEP2(cg->builder, rc_ty, mem, 1, "rc_val"));
                        }
                        LLVMBuildStore(cg->builder, mem, slots[in->dst_local]);
                        break;
                    }
                    LLVMTypeRef et = (dmt && dmt->inner) ? wky_cg_lower_type(cg, dmt->inner) : cg->i8_ty;
                    uint64_t esz = type_byte_size(cg, et);
                    LLVMValueRef count;
                    LLVMValueRef negative = LLVMConstNull(cg->i1_ty);
                    int fallible = in->callee_name &&
                        (!strcmp(in->callee_name, "try_own") || !strcmp(in->callee_name, "try_heap"));
                    if (in->has_src_path) {
                        LLVMValueRef raw = load_path(cg, fn, slots, &in->src_path, ll_fn);
                        const MirType *cmt = fn->locals[in->src_path.root_local].type;
                        if (is_signed_mir_type(cmt))
                            negative = LLVMBuildICmp(cg->builder, LLVMIntSLT, raw, LLVMConstNull(LLVMTypeOf(raw)), "neg_sz");
                        count = coerce_val(cg, raw, cg->i64_ty, is_signed_mir_type(cmt));
                    } else {
                        negative = LLVMConstInt(cg->i1_ty, in->int_imm < 0, 0);
                        count = LLVMConstInt(cg->i64_ty, (uint64_t)(in->int_imm > 0 ? in->int_imm : 1), 0);
                    }
                    LLVMValueRef mul_fn = LLVMGetIntrinsicDeclaration(
                        cg->mod, LLVMLookupIntrinsicID("llvm.umul.with.overflow", 23), &cg->i64_ty, 1);
                    LLVMValueRef ovp = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(mul_fn), mul_fn,
                        (LLVMValueRef[]){ count, LLVMConstInt(cg->i64_ty, esz, 0) }, 2, "aovp");
                    LLVMValueRef invalid = LLVMBuildOr(cg->builder, negative,
                        LLVMBuildExtractValue(cg->builder, ovp, 1, "aov"), "alloc_bad_size");
                    LLVMBasicBlockRef done = NULL;
                    if (fallible) {
                        LLVMBasicBlockRef alloc_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "try_alloc");
                        done = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "try_alloc_done");
                        LLVMBuildStore(cg->builder, LLVMConstNull(cg->ptr_ty), slots[in->dst_local]);
                        LLVMBuildCondBr(cg->builder, invalid, done, alloc_bb);
                        LLVMPositionBuilderAtEnd(cg->builder, alloc_bb);
                    } else {
                        emit_trap_if_site_msg(cg, ll_fn, invalid, NULL, "Whisky: trap: allocation size out of range\n");
                    }
                    LLVMValueRef mem = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(cg->calloc_fn),
                        cg->calloc_fn, (LLVMValueRef[]){ count, LLVMConstInt(cg->i64_ty, esz, 0) }, 2, "alloc");
                    if (!fallible)
                        emit_trap_if_site_msg(cg, ll_fn, LLVMBuildIsNull(cg->builder, mem, "oom"),
                                              NULL, "Whisky: trap: allocation failed\n");
                    LLVMBuildStore(cg->builder, mem, slots[in->dst_local]);
                    if (done) {
                        LLVMBuildBr(cg->builder, done);
                        LLVMPositionBuilderAtEnd(cg->builder, done);
                    }
                }
                break;

            case MIR_OP_FREE:
            case MIR_OP_DROP:
                if (in->has_src_path) {
                    const MirType *st = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &st, ll_fn);
                    emit_drop_value(cg, ll_fn, addr, st, 0);
                }
                break;

            case MIR_OP_COPY:
            case MIR_OP_LOAD:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    LLVMValueRef v = load_path_ex(cg, fn, slots, &in->src_path, ll_fn, proved_tf || allow_unchecked, in->line, in->col);
                    LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    if (LLVMGetTypeKind(dt) != LLVMVoidTypeKind) {
                        v = coerce_val(cg, v, dt, is_signed_mir_type(fn->locals[in->dst_local].type));
                        LLVMBuildStore(cg->builder, v, slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_MOVE:
            case MIR_OP_FIELD_MOVE:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *sty = NULL;
                    LLVMValueRef src_addr = resolve_path_addr_ex(cg, fn, slots, &in->src_path, &sty, ll_fn, proved_tf || allow_unchecked, in->line, in->col);
                    LLVMTypeRef slt = wky_cg_lower_type(cg, sty);
                    LLVMValueRef v = (LLVMGetTypeKind(slt) == LLVMVoidTypeKind) ? LLVMConstNull(cg->i8_ty)
                                     : LLVMBuildLoad2(cg->builder, slt, src_addr, "mv");
                    zero_if_owning(cg, src_addr, sty);
                    LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    if (LLVMGetTypeKind(dt) != LLVMVoidTypeKind) {
                        v = coerce_val(cg, v, dt, is_signed_mir_type(fn->locals[in->dst_local].type));
                        LLVMBuildStore(cg->builder, v, slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_REINIT:
            case MIR_OP_STORE:
            case MIR_OP_GLOBAL_STORE:
                if (in->has_dst_path && in->has_src_path) {
                    const MirType *dty = NULL, *sty = NULL;
                    LLVMValueRef src_addr = resolve_path_addr_ex(cg, fn, slots, &in->src_path, &sty, ll_fn, proved_tf || allow_unchecked, in->line, in->col);
                    LLVMTypeRef slt = wky_cg_lower_type(cg, sty);
                    LLVMValueRef v = (LLVMGetTypeKind(slt) == LLVMVoidTypeKind) ? LLVMConstNull(cg->i8_ty)
                                     : LLVMBuildLoad2(cg->builder, slt, src_addr, "sv");
                    LLVMValueRef dst_addr = resolve_path_addr_ex(cg, fn, slots, &in->dst_path, &dty, ll_fn, proved_tf || allow_unchecked, in->line, in->col);
                    if (!mir_path_equal(&in->src_path, &in->dst_path)) {
                        zero_if_owning(cg, src_addr, sty);
                        if ((in->op == MIR_OP_REINIT || in->op == MIR_OP_GLOBAL_STORE) &&
                            mir_type_has_heap_drop(cg->mir, dty))
                            emit_drop_value(cg, ll_fn, dst_addr, dty, 0);
                    }
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dty);
                    if (LLVMGetTypeKind(dt) != LLVMVoidTypeKind) {
                        v = coerce_val(cg, v, dt, is_signed_mir_type(dty));
                        LLVMBuildStore(cg->builder, v, dst_addr);
                    }
                }
                break;

            case MIR_OP_LOAN_READ:
            case MIR_OP_LOAN_MUT:
            case MIR_OP_SUBVIEW:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *sty = NULL;
                    LLVMValueRef src_addr = resolve_path_addr_ex(cg, fn, slots, &in->src_path, &sty, ll_fn, proved_tf || allow_unchecked, in->line, in->col);
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    if (dmt && (dmt->kind == MIR_TY_VIEW_REF || dmt->kind == MIR_TY_RAW_PTR)) {
                        if (!in->address_of_storage && sty && (sty->kind == MIR_TY_VIEW_REF || sty->kind == MIR_TY_RAW_PTR))
                            src_addr = LLVMBuildLoad2(cg->builder, cg->ptr_ty, src_addr, "ref_fwd");
                        LLVMBuildStore(cg->builder, src_addr, slots[in->dst_local]);
                    } else if (dmt && dmt->kind == MIR_TY_VIEW_SLICE) {
                        LLVMTypeRef st = wky_cg_slice_type(cg);
                        LLVMValueRef sl = LLVMConstNull(st);
                        if (sty && sty->kind == MIR_TY_VIEW_SLICE) {
                            sl = LLVMBuildLoad2(cg->builder, st, src_addr, "sdup");
                        } else if (sty && sty->kind == MIR_TY_VEC) {
                            LLVMTypeRef vt = wky_cg_vec_type(cg);
                            LLVMValueRef dp = LLVMBuildLoad2(cg->builder, cg->ptr_ty, LLVMBuildStructGEP2(cg->builder, vt, src_addr, 0, "vdp"), "vd");
                            LLVMValueRef ln = LLVMBuildLoad2(cg->builder, cg->i64_ty, LLVMBuildStructGEP2(cg->builder, vt, src_addr, 1, "vlp"), "vl");
                            sl = LLVMBuildInsertValue(cg->builder, sl, dp, 0, "s0");
                            sl = LLVMBuildInsertValue(cg->builder, sl, ln, 1, "s1");
                        } else if (sty && sty->kind == MIR_TY_ARRAY) {
                            sl = LLVMBuildInsertValue(cg->builder, sl, src_addr, 0, "s0");
                            sl = LLVMBuildInsertValue(cg->builder, sl, LLVMConstInt(cg->i64_ty, sty->array_len, 0), 1, "s1");
                        } else if (sty && (sty->kind == MIR_TY_OWNER || sty->kind == MIR_TY_HEAP)) {
                            LLVMValueRef p = LLVMBuildLoad2(cg->builder, cg->ptr_ty, src_addr, "op");
                            sl = LLVMBuildInsertValue(cg->builder, sl, p, 0, "s0");
                            sl = LLVMBuildInsertValue(cg->builder, sl, LLVMConstInt(cg->i64_ty, 1, 0), 1, "s1");
                        } else {
                            sl = LLVMBuildInsertValue(cg->builder, sl, src_addr, 0, "s0");
                            sl = LLVMBuildInsertValue(cg->builder, sl, LLVMConstInt(cg->i64_ty, 1, 0), 1, "s1");
                        }
                        LLVMBuildStore(cg->builder, sl, slots[in->dst_local]);
                    } else if (sty && dmt && mir_types_equal(sty, dmt)) {
                        LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
                        LLVMBuildStore(cg->builder, LLVMBuildLoad2(cg->builder, dt, src_addr, "sv"), slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_VEC_RESERVE: {
                const MirType *vt = NULL;
                LLVMValueRef slot = resolve_path_addr(cg, fn, slots, &in->dst_path, &vt, ll_fn);
                LLVMValueRef requested = load_path(cg, fn, slots, &in->src_path, ll_fn);
                LLVMValueRef ok = emit_vec_reserve(cg, ll_fn, slot, vt->inner, requested);
                if (in->dst_local != MIR_NO_LOCAL)
                    LLVMBuildStore(cg->builder, ok, slots[in->dst_local]);
                else
                    emit_trap_if(cg, ll_fn, LLVMBuildNot(cg->builder, ok, "reserve_failed"));
                break;
            }

            case MIR_OP_VEC_CAPACITY: {
                LLVMValueRef slot = resolve_path_addr(cg, fn, slots, &in->src_path, NULL, ll_fn);
                LLVMValueRef field = LLVMBuildStructGEP2(cg->builder, wky_cg_vec_type(cg), slot, 2, "capacity_slot");
                LLVMBuildStore(cg->builder, LLVMBuildLoad2(cg->builder, cg->i64_ty, field, "capacity"),
                               slots[in->dst_local]);
                break;
            }

            case MIR_OP_VEC_PUSH:
                if (in->has_dst_path && in->has_src_path) {
                    const MirType *vty = NULL, *esty = NULL;
                    LLVMValueRef vslot = resolve_path_addr(cg, fn, slots, &in->dst_path, &vty, ll_fn);
                    LLVMValueRef eslot = resolve_path_addr(cg, fn, slots, &in->src_path, &esty, ll_fn);
                    LLVMValueRef ev = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    zero_if_owning(cg, eslot, esty);
                    const MirType *et = (vty && vty->inner) ? vty->inner : fn->locals[in->src_path.root_local].type;
                    emit_vec_push(cg, ll_fn, vslot, et, ev);
                }
                break;

            case MIR_OP_VEC_POP:
                if (in->has_src_path) {
                    const MirType *vty = NULL;
                    LLVMValueRef vslot = resolve_path_addr(cg, fn, slots, &in->src_path, &vty, ll_fn);
                    const MirType *et = (vty && vty->inner) ? vty->inner :
                        (in->dst_local != MIR_NO_LOCAL ? fn->locals[in->dst_local].type : NULL);
                    LLVMValueRef val = emit_vec_pop(cg, ll_fn, vslot, et);
                    if (in->dst_local != MIR_NO_LOCAL) {
                        LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                        if (LLVMGetTypeKind(dt) != LLVMVoidTypeKind)
                            LLVMBuildStore(cg->builder, coerce_val(cg, val, dt, 0), slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_UNOP:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
                    LLVMValueRef sv = coerce_val(cg, load_path(cg, fn, slots, &in->src_path, ll_fn), dt, is_signed_mir_type(dmt));
                    LLVMValueRef res = sv;
                    if (in->sub_op == MIR_UN_NOT) res = LLVMBuildXor(cg->builder, sv, LLVMConstInt(cg->i1_ty, 1, 0), "lnot");
                    else if (in->sub_op == MIR_UN_BNOT) res = LLVMBuildNot(cg->builder, sv, "bnot");
                    else if (in->sub_op == MIR_UN_NEG)
                        res = is_float_mir_type(dmt) ? LLVMBuildFNeg(cg->builder, sv, "fneg")
                                                     : LLVMBuildNeg(cg->builder, sv, "neg");
                    LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
                }
                break;

            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path && in->has_src2_path) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dmt);
                    LLVMValueRef lhs = coerce_val(cg, load_path_ex(cg, fn, slots, &in->src_path, ll_fn, proved_tf || allow_unchecked, in->line, in->col), dt, is_signed_mir_type(dmt));
                    LLVMValueRef rhs = coerce_val(cg, load_path_ex(cg, fn, slots, &in->src2_path, ll_fn, proved_tf || allow_unchecked, in->line, in->col), dt, is_signed_mir_type(dmt));
                    LLVMValueRef res = NULL;
                    int sgn = is_signed_mir_type(dmt);
                    if (is_float_mir_type(dmt)) {
                        switch (in->sub_op) {
                        case MIR_BIN_ADD: res = LLVMBuildFAdd(cg->builder, lhs, rhs, "fadd"); break;
                        case MIR_BIN_SUB: res = LLVMBuildFSub(cg->builder, lhs, rhs, "fsub"); break;
                        case MIR_BIN_MUL: res = LLVMBuildFMul(cg->builder, lhs, rhs, "fmul"); break;
                        case MIR_BIN_DIV: res = LLVMBuildFDiv(cg->builder, lhs, rhs, "fdiv"); break;
                        case MIR_BIN_MOD: res = LLVMBuildFRem(cg->builder, lhs, rhs, "frem"); break;
                        default: res = lhs; break;
                        }
                        apply_fast_math(fn, res);
                    } else if (in->op == MIR_OP_CHECKED_BINOP && !allow_unchecked &&
                               (in->sub_op == MIR_BIN_ADD || in->sub_op == MIR_BIN_SUB || in->sub_op == MIR_BIN_MUL)) {
                        if (proved_tf) {
                            (void)wky_mir_report_site(cg, fn->name, in->line, in->col, "overflow_check",
                                                      "arithmetic overflow", "discharged by MIR/SMT contract verification");
                            if (in->sub_op == MIR_BIN_ADD)
                                res = sgn ? LLVMBuildNSWAdd(cg->builder, lhs, rhs, "add_nsw")
                                          : LLVMBuildNUWAdd(cg->builder, lhs, rhs, "add_nuw");
                            else if (in->sub_op == MIR_BIN_SUB)
                                res = sgn ? LLVMBuildNSWSub(cg->builder, lhs, rhs, "sub_nsw")
                                          : LLVMBuildNUWSub(cg->builder, lhs, rhs, "sub_nuw");
                            else
                                res = sgn ? LLVMBuildNSWMul(cg->builder, lhs, rhs, "mul_nsw")
                                          : LLVMBuildNUWMul(cg->builder, lhs, rhs, "mul_nuw");
                        } else {
                            LLVMMetadataRef site = wky_mir_report_site(cg, fn->name, in->line, in->col,
                                                                       "overflow_check", "arithmetic overflow", NULL);
                            const char *iname =
                                in->sub_op == MIR_BIN_ADD ? (sgn ? "llvm.sadd.with.overflow" : "llvm.uadd.with.overflow") :
                                in->sub_op == MIR_BIN_SUB ? (sgn ? "llvm.ssub.with.overflow" : "llvm.usub.with.overflow") :
                                                            (sgn ? "llvm.smul.with.overflow" : "llvm.umul.with.overflow");
                            LLVMValueRef ovfn = LLVMGetIntrinsicDeclaration(cg->mod, LLVMLookupIntrinsicID(iname, strlen(iname)), &dt, 1);
                            LLVMValueRef pair = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(ovfn), ovfn, (LLVMValueRef[]){ lhs, rhs }, 2, "ovp");
                            wky_mir_report_attach(cg, pair, site);
                            res = LLVMBuildExtractValue(cg->builder, pair, 0, "res");
                            LLVMValueRef ov = LLVMBuildExtractValue(cg->builder, pair, 1, "ov");
                            emit_trap_if_site_msg(cg, ll_fn, ov, site, "Whisky: trap: arithmetic overflow\n");
                        }
                    } else {
                        switch (in->sub_op) {
                        case MIR_BIN_ADD: res = LLVMBuildAdd(cg->builder, lhs, rhs, "add"); break;
                        case MIR_BIN_SUB: res = LLVMBuildSub(cg->builder, lhs, rhs, "sub"); break;
                        case MIR_BIN_MUL: res = LLVMBuildMul(cg->builder, lhs, rhs, "mul"); break;
                        case MIR_BIN_DIV:
                        case MIR_BIN_MOD: {
                            int is_div = (in->sub_op == MIR_BIN_DIV);
                            if (in->op == MIR_OP_CHECKED_BINOP && !proved_tf && !allow_unchecked) {
                                LLVMMetadataRef site = wky_mir_report_site(cg, fn->name, in->line, in->col,
                                                                           "div_check", is_div ? "division trap" : "modulo trap", NULL);
                                LLVMValueRef div0 = LLVMBuildICmp(cg->builder, LLVMIntEQ, rhs, LLVMConstNull(dt), is_div ? "div0" : "mod0");
                                LLVMValueRef trap_cond = div0;
                                if (sgn && LLVMGetTypeKind(dt) == LLVMIntegerTypeKind) {
                                    unsigned bw = LLVMGetIntTypeWidth(dt);
                                    uint64_t min_u = (bw >= 64) ? (1ULL << 63) : (1ULL << (bw - 1));
                                    LLVMValueRef is_min = LLVMBuildICmp(cg->builder, LLVMIntEQ, lhs, LLVMConstInt(dt, min_u, 0), "is_min");
                                    LLVMValueRef is_m1 = LLVMBuildICmp(cg->builder, LLVMIntEQ, rhs, LLVMConstAllOnes(dt), "is_m1");
                                    trap_cond = LLVMBuildOr(cg->builder, div0, LLVMBuildAnd(cg->builder, is_min, is_m1, "sdiv_ov"), "div_trap");
                                }
                                wky_mir_report_attach(cg, trap_cond, site);
                                char div_msg[512] = "";
                                if (cg->opts) {
                                    const char *tf = fn->file ? fn->file : (cg->mir->source_file ? cg->mir->source_file : "<wky>");
                                    snprintf(div_msg, sizeof(div_msg), "invalid integer division at %s:%u\n", tf, in->line);
                                }
                                emit_trap_if_site_msg(cg, ll_fn, trap_cond, site, div_msg[0] ? div_msg : NULL);
                            } else if (proved_tf) {
                                (void)wky_mir_report_site(cg, fn->name, in->line, in->col, "div_check",
                                                          is_div ? "division trap" : "modulo trap",
                                                          "discharged by MIR/SMT contract verification");
                            }
                            if (is_div) res = sgn ? LLVMBuildSDiv(cg->builder, lhs, rhs, "sdiv") : LLVMBuildUDiv(cg->builder, lhs, rhs, "udiv");
                            else res = sgn ? LLVMBuildSRem(cg->builder, lhs, rhs, "srem") : LLVMBuildURem(cg->builder, lhs, rhs, "urem");
                            break;
                        }
                        case MIR_BIN_AND: res = LLVMBuildAnd(cg->builder, lhs, rhs, "and"); break;
                        case MIR_BIN_OR:  res = LLVMBuildOr(cg->builder, lhs, rhs, "or"); break;
                        case MIR_BIN_XOR: res = LLVMBuildXor(cg->builder, lhs, rhs, "xor"); break;
                        case MIR_BIN_SHL:
                        case MIR_BIN_SHR: {
                            if (!proved_tf && !allow_unchecked && LLVMGetTypeKind(dt) == LLVMIntegerTypeKind) {
                                unsigned bw = LLVMGetIntTypeWidth(dt);
                                int64_t cval = 0;
                                int static_ok = (LLVMIsAConstantInt(rhs) && LLVMConstIntGetZExtValue(rhs) < bw) ||
                                    (in->src2_path.proj_count == 0 &&
                                     mir_local_const_in_block(blk, ii, in->src2_path.root_local, &cval) &&
                                     cval >= 0 && (uint64_t)cval < bw);
                                if (!static_ok) {
                                    LLVMValueRef sh_oob = LLVMBuildICmp(cg->builder, LLVMIntUGE, rhs, LLVMConstInt(dt, bw, 0), "sh_oob");
                                    emit_trap_if_site_msg(cg, ll_fn, sh_oob, NULL,
                                                          "Whisky: trap: shift count out of range\n");
                                }
                            }
                            if (in->sub_op == MIR_BIN_SHL) res = LLVMBuildShl(cg->builder, lhs, rhs, "shl");
                            else res = sgn ? LLVMBuildAShr(cg->builder, lhs, rhs, "ashr") : LLVMBuildLShr(cg->builder, lhs, rhs, "lshr");
                            break;
                        }
                        default: res = lhs; break;
                        }
                    }
                    LLVMBuildStore(cg->builder, res, slots[in->dst_local]);
                }
                break;

            case MIR_OP_CMP:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path && in->has_src2_path) {
                    const MirType *ltm = fn->locals[in->src_path.root_local].type;
                    LLVMValueRef lhs = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    LLVMValueRef rhs = coerce_val(cg, load_path(cg, fn, slots, &in->src2_path, ll_fn),
                                                  LLVMTypeOf(lhs), is_signed_mir_type(ltm));
                    LLVMValueRef cmp = NULL;
                    if (is_float_mir_type(ltm)) {
                        LLVMRealPredicate pred =
                            in->sub_op == MIR_CMP_EQ ? LLVMRealOEQ :
                            in->sub_op == MIR_CMP_NE ? LLVMRealUNE :
                            in->sub_op == MIR_CMP_LT ? LLVMRealOLT :
                            in->sub_op == MIR_CMP_LE ? LLVMRealOLE :
                            in->sub_op == MIR_CMP_GT ? LLVMRealOGT : LLVMRealOGE;
                        cmp = LLVMBuildFCmp(cg->builder, pred, lhs, rhs, "fcmp");
                    } else {
                        int sgn = is_signed_mir_type(ltm);
                        LLVMIntPredicate pred =
                            in->sub_op == MIR_CMP_EQ ? LLVMIntEQ :
                            in->sub_op == MIR_CMP_NE ? LLVMIntNE :
                            in->sub_op == MIR_CMP_LT ? (sgn ? LLVMIntSLT : LLVMIntULT) :
                            in->sub_op == MIR_CMP_LE ? (sgn ? LLVMIntSLE : LLVMIntULE) :
                            in->sub_op == MIR_CMP_GT ? (sgn ? LLVMIntSGT : LLVMIntUGT) :
                                                       (sgn ? LLVMIntSGE : LLVMIntUGE);
                        cmp = LLVMBuildICmp(cg->builder, pred, lhs, rhs, "icmp");
                    }
                    LLVMBuildStore(cg->builder, cmp, slots[in->dst_local]);
                }
                break;

            case MIR_OP_CAST:
                if (in->dst_local != MIR_NO_LOCAL && in->has_src_path) {
                    const MirType *dmt = fn->locals[in->dst_local].type;
                    const MirType *smt = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &smt, ll_fn);
                    LLVMTypeRef src_ty = wky_cg_lower_type(cg, smt);
                    LLVMValueRef v = LLVMGetTypeKind(src_ty) == LLVMVoidTypeKind ? LLVMConstNull(cg->i8_ty) :
                        LLVMBuildLoad2(cg->builder, src_ty, addr, "cast_source");
                    LLVMBuildStore(cg->builder, emit_numeric_conversion(cg, ll_fn, v, smt, dmt, (int)in->int_imm),
                                   slots[in->dst_local]);
                }
                break;

            case MIR_OP_CALL:
            case MIR_OP_CALL_INDIRECT: {
                const MirFunc *callee = (in->op == MIR_OP_CALL) ? mir_find_func(cg->mir, in->callee_name) : NULL;
                if (in->op == MIR_OP_CALL && !callee) {
                    char msg[256];
                    snprintf(msg, sizeof(msg), "undefined call target `%s`", in->callee_name ? in->callee_name : "?");
                    set_err(err_buf, err_cap, msg);
                    free(bbs); free(slots);
                    return 0;
                }
                const MirType *cb_ty = NULL;
                LLVMValueRef fn_val = NULL;
                if (callee) {
                    LLVMValueRef proven_val = NULL;
                    if (cg->mir->contracts_verified && !cg->mir->draft_mode &&
                        !fn->assurance.is_draft && (in->proof_flags & MIR_INSN_PROVED_REQUIRES)) {
                        char *pname = make_proven_func_name(cg->arena, callee->name);
                        proven_val = LLVMGetNamedFunction(cg->mod, pname);
                    }
                    fn_val = proven_val ? proven_val : LLVMGetNamedFunction(cg->mod, callee->name);
                } else {
                    cb_ty = (in->has_src_path && in->src_path.root_local < fn->local_count)
                                ? fn->locals[in->src_path.root_local].type : NULL;
                    fn_val = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    /* Null callback runtime check! */
                    LLVMValueRef is_null = LLVMBuildIsNull(cg->builder, fn_val, "cb_null");
                    LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "cb_null_trap");
                    LLVMBasicBlockRef ok_bb = LLVMAppendBasicBlockInContext(cg->ctx, ll_fn, "cb_ok");
                    LLVMBuildCondBr(cg->builder, is_null, fail_bb, ok_bb);
                    LLVMPositionBuilderAtEnd(cg->builder, fail_bb);
                    LLVMValueRef nct = get_null_cb_trap_fn(cg);
                    LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(nct), nct, NULL, 0, "");
                    LLVMBuildUnreachable(cg->builder);
                    LLVMPositionBuilderAtEnd(cg->builder, ok_bb);
                }
                LLVMValueRef *argv = in->arg_count ? calloc(in->arg_count, sizeof(*argv)) : NULL;
                LLVMTypeRef *arg_tys = in->arg_count ? calloc(in->arg_count, sizeof(*arg_tys)) : NULL;
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    const MirType *param_mty = NULL;
                    MirAccessMode param_mode = MIR_MODE_COPY;
                    if (callee && ai < callee->param_count) {
                        param_mty = callee->params[ai].type;
                        param_mode = callee->params[ai].mode;
                    } else if (cb_ty && cb_ty->kind == MIR_TY_CALLBACK && ai < cb_ty->cb_param_count) {
                        param_mty = cb_ty->cb_params[ai].type;
                        param_mode = cb_ty->cb_params[ai].mode;
                    }
                    const MirType *aty = NULL;
                    LLVMValueRef aslot = resolve_path_addr(cg, fn, slots, &in->args[ai].path, &aty, ll_fn);
                    if (param_mty && pass_by_ptr(param_mty, param_mode)) {
                        argv[ai] = aslot;
                    } else if (param_mty && param_mty->kind == MIR_TY_RAW_PTR && aty && aty->kind == MIR_TY_ARRAY) {
                        /* Array-to-pointer decay: [N]T -> T* */
                        argv[ai] = aslot;
                    } else {
                        LLVMTypeRef alt = wky_cg_lower_type(cg, aty);
                        LLVMValueRef av = (LLVMGetTypeKind(alt) == LLVMVoidTypeKind)
                            ? LLVMConstNull(cg->i8_ty) : LLVMBuildLoad2(cg->builder, alt, aslot, "arg");
                        if (in->args[ai].mode == MIR_MODE_TAKE) zero_if_owning(cg, aslot, aty);
                        if (param_mty) {
                            LLVMTypeRef pt = wky_cg_lower_type(cg, param_mty);
                            /* Fixed param coercion (including slice->ptr, int widen/trunc, float widen/trunc!) */
                            int sgn = is_float_mir_type(aty) ? is_signed_mir_type(param_mty) : is_signed_mir_type(aty);
                            av = coerce_val(cg, av, pt, sgn);
                        } else if (callee && callee->is_variadic) {
                            /* C variadic default argument promotions! */
                            LLVMTypeRef avt = LLVMTypeOf(av);
                            LLVMTypeKind avk = LLVMGetTypeKind(avt);
                            if (avk == LLVMStructTypeKind && LLVMCountStructElementTypes(avt) >= 1 &&
                                LLVMGetTypeKind(LLVMStructGetTypeAtIndex(avt, 0)) == LLVMPointerTypeKind) {
                                av = LLVMBuildExtractValue(cg->builder, av, 0, "va_ptr");
                            } else if (avk == LLVMFloatTypeKind || avk == LLVMHalfTypeKind || avk == LLVMBFloatTypeKind) {
                                av = LLVMBuildFPExt(cg->builder, av, LLVMDoubleTypeInContext(cg->ctx), "va_fp");
                            } else if (avk == LLVMIntegerTypeKind && LLVMGetIntTypeWidth(avt) < 32) {
                                av = is_signed_mir_type(aty)
                                         ? LLVMBuildSExt(cg->builder, av, cg->i32_ty, "va_si")
                                         : LLVMBuildZExt(cg->builder, av, cg->i32_ty, "va_ui");
                            }
                        }
                        argv[ai] = av;
                    }
                    arg_tys[ai] = LLVMTypeOf(argv[ai]);
                }
                LLVMValueRef res = NULL;
                if (callee) {
                    res = LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(fn_val), fn_val, argv, in->arg_count, "");
                } else if (cb_ty && cb_ty->kind == MIR_TY_CALLBACK) {
                    res = wky_mir_cb_emit_call(cg, ll_fn, cb_ty, fn_val, argv, in->arg_count);
                } else {
                    LLVMTypeRef ft = LLVMFunctionType(
                        wky_cg_lower_type(cg, in->dst_local != MIR_NO_LOCAL ? fn->locals[in->dst_local].type : NULL),
                        arg_tys, in->arg_count, 0);
                    res = LLVMBuildCall2(cg->builder, ft, fn_val, argv, in->arg_count, "");
                }
                free(arg_tys);
                free(argv);
                if (in->dst_local != MIR_NO_LOCAL && res && LLVMGetTypeKind(LLVMTypeOf(res)) != LLVMVoidTypeKind) {
                    LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    if (LLVMGetTypeKind(dt) != LLVMVoidTypeKind)
                        LLVMBuildStore(cg->builder, coerce_val(cg, res, dt, is_signed_mir_type(fn->locals[in->dst_local].type)),
                                       slots[in->dst_local]);
                }
                break;
            }

            case MIR_OP_MUT_PAIR:
                if (in->has_src_path && in->has_src2_path) {
                    LLVMValueRef iv = load_path(cg, fn, slots, &in->src2_path, ll_fn);
                    MirPath jp = mir_path_local((uint32_t)in->int_imm);
                    LLVMValueRef jv = load_path(cg, fn, slots, &jp, ll_fn);
                    iv = coerce_val(cg, iv, LLVMTypeOf(jv), 0);
                    if (!proved_tf)
                        emit_trap_if(cg, ll_fn, LLVMBuildICmp(cg->builder, LLVMIntEQ, iv, jv, "pair_eq"));
                    if (in->dst_local != MIR_NO_LOCAL) {
                        LLVMValueRef base = resolve_path_addr_ex(cg, fn, slots, &in->src_path, NULL, ll_fn, proved_tf, in->line, in->col);
                        LLVMBuildStore(cg->builder, base, slots[in->dst_local]);
                    }
                }
                break;

            case MIR_OP_LOCK_ACQUIRE:
            case MIR_OP_LOCK_RELEASE: {
                LLVMValueRef rfn = get_rt_lock_fn(cg, in->op == MIR_OP_LOCK_ACQUIRE);
                LLVMValueRef lvl_v = LLVMConstInt(cg->i32_ty, in->lock_level, 0);
                LLVMValueRef sh_v = LLVMConstNull(cg->i64_ty);
                LLVMValueRef is_sh = LLVMConstInt(cg->i32_ty, in->has_src_path ? 1u : 0u, 0);
                if (in->has_src_path)
                    sh_v = coerce_val(cg, load_path(cg, fn, slots, &in->src_path, ll_fn), cg->i64_ty, 0);
                LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(rfn), rfn,
                               (LLVMValueRef[]){ lvl_v, sh_v, is_sh }, 3, "");
                break;
            }

            case MIR_OP_ATOMIC_LOAD:
                if (in->has_src_path && in->dst_local != MIR_NO_LOCAL) {
                    const MirType *sty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->src_path, &sty, ll_fn);
                    LLVMTypeRef lt = wky_cg_lower_type(cg, sty ? sty : fn->locals[in->dst_local].type);
                    if (LLVMGetTypeKind(lt) == LLVMVoidTypeKind) lt = cg->i64_ty;
                    LLVMValueRef ld = LLVMBuildLoad2(cg->builder, lt, addr, "at_ld");
                    LLVMSetOrdering(ld, map_llvm_atomic_order(in->mem_order));
                    LLVMSetAlignment(ld, (unsigned)type_byte_size(cg, lt));
                    LLVMTypeRef dt = wky_cg_lower_type(cg, fn->locals[in->dst_local].type);
                    LLVMBuildStore(cg->builder, coerce_val(cg, ld, dt, is_signed_mir_type(sty)), slots[in->dst_local]);
                }
                break;

            case MIR_OP_ATOMIC_STORE:
                if (in->has_dst_path && in->has_src_path) {
                    const MirType *dty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->dst_path, &dty, ll_fn);
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dty);
                    if (LLVMGetTypeKind(dt) == LLVMVoidTypeKind) dt = cg->i64_ty;
                    LLVMValueRef val = coerce_val(cg, load_path(cg, fn, slots, &in->src_path, ll_fn), dt, is_signed_mir_type(dty));
                    LLVMValueRef st = LLVMBuildStore(cg->builder, val, addr);
                    LLVMSetOrdering(st, map_llvm_atomic_order(in->mem_order));
                    LLVMSetAlignment(st, (unsigned)type_byte_size(cg, dt));
                }
                break;

            case MIR_OP_ATOMIC_CAS:
                if (in->has_dst_path && in->has_src_path && in->has_src2_path) {
                    const MirType *dty = NULL;
                    LLVMValueRef addr = resolve_path_addr(cg, fn, slots, &in->dst_path, &dty, ll_fn);
                    LLVMTypeRef dt = wky_cg_lower_type(cg, dty);
                    if (LLVMGetTypeKind(dt) == LLVMVoidTypeKind) dt = cg->i64_ty;
                    LLVMValueRef exp = coerce_val(cg, load_path(cg, fn, slots, &in->src_path, ll_fn), dt, is_signed_mir_type(dty));
                    LLVMValueRef des = coerce_val(cg, load_path(cg, fn, slots, &in->src2_path, ll_fn), dt, is_signed_mir_type(dty));
                    LLVMValueRef pair = LLVMBuildAtomicCmpXchg(
                        cg->builder, addr, exp, des,
                        map_llvm_atomic_order(in->mem_order), map_llvm_cmpxchg_fail_order(in->mem_order), 0);
                    LLVMSetAlignment(pair, (unsigned)type_byte_size(cg, dt));
                    if (in->dst_local != MIR_NO_LOCAL)
                        LLVMBuildStore(cg->builder, LLVMBuildExtractValue(cg->builder, pair, 1, "cas_ok"), slots[in->dst_local]);
                }
                break;

            case MIR_OP_SEND: {
                LLVMValueRef sfn = get_rt_send_u64_fn(cg);
                LLVMValueRef sv = LLVMConstNull(cg->i64_ty);
                if (in->has_src_path) {
                    sv = load_path(cg, fn, slots, &in->src_path, ll_fn);
                    LLVMTypeKind k = LLVMGetTypeKind(LLVMTypeOf(sv));
                    if (k == LLVMIntegerTypeKind) sv = coerce_val(cg, sv, cg->i64_ty, 0);
                    else if (k == LLVMPointerTypeKind) sv = LLVMBuildPtrToInt(cg->builder, sv, cg->i64_ty, "send_p2i");
                    else sv = LLVMConstNull(cg->i64_ty);
                }
                LLVMBuildCall2(cg->builder, LLVMGlobalGetValueType(sfn), sfn, &sv, 1, "");
                break;
            }
            }
            /* Emit runtime refinement check on writes to refined locals unless proved & not --draft. */
            int proved_ref = (!cg->mir->draft_mode && !fn->assurance.is_draft &&
                              cg->mir->contracts_verified &&
                              (in->proof_flags & MIR_INSN_PROVED_REFINEMENT)) ? 1 : 0;
            if (!proved_ref && in->op != MIR_OP_NOP && in->op != MIR_OP_END_SCOPE &&
                in->op != MIR_OP_END_LOAN && in->op != MIR_OP_ORIGIN_JOIN &&
                in->op != MIR_OP_LOOP_INDEX && in->op != MIR_OP_GHOST &&
                in->op != MIR_OP_ASSERT && in->op != MIR_OP_ASSUME &&
                in->op != MIR_OP_LINEARIZE && in->op != MIR_OP_COUNT) {
                uint32_t rdst = MIR_NO_LOCAL;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < fn->local_count)
                    rdst = in->dst_local;
                else if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT || in->op == MIR_OP_GLOBAL_STORE) &&
                         in->has_dst_path && in->dst_path.proj_count == 0 &&
                         in->dst_path.root_local < fn->local_count)
                    rdst = in->dst_path.root_local;
                if (rdst != MIR_NO_LOCAL && fn->locals[rdst].refinement_name && slots[rdst]) {
                    LLVMTypeRef rt = wky_cg_lower_type(cg, fn->locals[rdst].type);
                    if (LLVMGetTypeKind(rt) != LLVMVoidTypeKind) {
                        LLVMValueRef rv_check = LLVMBuildLoad2(cg->builder, rt, slots[rdst], "ref_chk");
                        emit_refinement_check_llvm(cg, ll_fn, fn, fn->locals[rdst].refinement_name, rv_check);
                    }
                }
                if ((in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT) && in->args) {
                    for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                        if (in->args[ai].mode != MIR_MODE_MUT && in->args[ai].mode != MIR_MODE_OUT) continue;
                        if (in->args[ai].path.proj_count != 0) continue;
                        uint32_t alid = in->args[ai].path.root_local;
                        if (alid >= fn->local_count || !fn->locals[alid].refinement_name || !slots[alid]) continue;
                        LLVMTypeRef art = wky_cg_lower_type(cg, fn->locals[alid].type);
                        if (LLVMGetTypeKind(art) != LLVMVoidTypeKind) {
                            LLVMValueRef av_check = LLVMBuildLoad2(cg->builder, art, slots[alid], "ref_arg_post");
                            emit_refinement_check_llvm(cg, ll_fn, fn, fn->locals[alid].refinement_name, av_check);
                        }
                    }
                }
            }
        }

        const MirTerm *t = &blk->term;
        wky_mir_di_set_loc(cg, ll_fn, t->line ? t->line : fn->line, t->col);
        switch (t->kind) {
        case MIR_TERM_BR:
            LLVMBuildBr(cg->builder, bbs[t->target]);
            break;
        case MIR_TERM_COND_BR: {
            LLVMValueRef cond = LLVMBuildLoad2(cg->builder, cg->i1_ty, slots[t->cond_local], "cond");
            LLVMBuildCondBr(cg->builder, cond, bbs[t->target], bbs[t->else_target]);
            break;
        }
        case MIR_TERM_RET:
        case MIR_TERM_FAULT_RET: {
            LLVMTypeRef rt = wky_cg_lower_type(cg, fn->ret_type);
            LLVMValueRef rv = NULL;
            if (LLVMGetTypeKind(rt) != LLVMVoidTypeKind) {
                if (t->has_ret_path) {
                    rv = load_path(cg, fn, slots, &t->ret_path, ll_fn);
                    rv = coerce_val(cg, rv, rt, is_signed_mir_type(fn->ret_type));
                } else {
                    rv = LLVMConstNull(rt);
                }
                if (t->kind == MIR_TERM_RET && fn->ret_refinement &&
                    !(!cg->mir->draft_mode && !fn->assurance.is_draft &&
                      cg->mir->contracts_verified && fn->ret_refinement_proved)) {
                    emit_refinement_check_llvm(cg, ll_fn, fn, fn->ret_refinement, rv);
                }
            }
            if (fn->assurance.is_secret) {
                for (uint32_t si = 0; si < fn->local_count; ++si) {
                    if (!slots[si] || fn->locals[si].is_ghost || fn->locals[si].is_global) continue;
                    if (fn->locals[si].is_param && pass_by_ptr(fn->locals[si].type, fn->locals[si].param_mode)) continue;
                    LLVMTypeRef lt = wky_cg_lower_type(cg, fn->locals[si].type);
                    if (LLVMGetTypeKind(lt) == LLVMVoidTypeKind) continue;
                    LLVMValueRef zv = LLVMBuildStore(cg->builder, LLVMConstNull(lt), slots[si]);
                    LLVMSetVolatile(zv, 1);
                }
                rv = emit_secret_reg_scrub(cg, rt, rv);
            }
            if (LLVMGetTypeKind(rt) == LLVMVoidTypeKind) LLVMBuildRetVoid(cg->builder);
            else LLVMBuildRet(cg->builder, rv);
            break;
        }
        case MIR_TERM_UNREACHABLE:
        case MIR_TERM_NONE:
            LLVMBuildUnreachable(cg->builder);
            break;
        }
    }

    free(bbs);
    free(slots);
    return 1;
}

void wky_cg_match_module_target(MirCodegen *cg, LLVMModuleRef linked) {
    LLVMSetTarget(linked, LLVMGetTarget(cg->mod));
    LLVMSetDataLayout(linked, LLVMGetDataLayoutStr(cg->mod));
}

static int link_embedded_io_runtime(MirCodegen *cg, char *err_buf, size_t err_cap) {
    int needed = cg->mir->uses_print;
    if (!needed) {
        for (LLVMValueRef f = LLVMGetFirstFunction(cg->mod); f; f = LLVMGetNextFunction(f)) {
            const char *nm = LLVMGetValueName(f);
            if (nm && !strncmp(nm, "__wky_print_", 12) && !LLVMCountBasicBlocks(f)) {
                needed = 1;
                break;
            }
        }
    }
    if (!needed) return 1;
    if (cg->opts && cg->opts->runtime_external) return 1;
    LLVMMemoryBufferRef buf = LLVMCreateMemoryBufferWithMemoryRange(
        (const char *)wky_runtime_bc, sizeof(wky_runtime_bc), "wky_runtime.bc", 0);
    LLVMModuleRef rt_mod = NULL;
    if (LLVMParseBitcodeInContext2(cg->ctx, buf, &rt_mod)) {
        LLVMDisposeMemoryBuffer(buf);
        set_err(err_buf, err_cap, "failed to parse embedded wky_runtime bitcode");
        return 0;
    }
    LLVMDisposeMemoryBuffer(buf);
    wky_cg_match_module_target(cg, rt_mod);
    /* Record defined symbol names from rt_mod BEFORE linking so we can internalize
     * them AFTER LLVMLinkModules2 (internalizing before linking prevents LLVM from
     * resolving external declarations in cg->mod against rt_mod definitions). */
    const char *rt_fns[64];
    size_t rt_fn_cnt = 0;
    const char *rt_globs[64];
    size_t rt_glob_cnt = 0;
    for (LLVMValueRef f = LLVMGetFirstFunction(rt_mod); f; f = LLVMGetNextFunction(f)) {
        if (LLVMCountBasicBlocks(f) && rt_fn_cnt < 64)
            rt_fns[rt_fn_cnt++] = arena_strdup(cg->arena, LLVMGetValueName(f));
    }
    for (LLVMValueRef g = LLVMGetFirstGlobal(rt_mod); g; g = LLVMGetNextGlobal(g)) {
        if (LLVMGetInitializer(g) && rt_glob_cnt < 64)
            rt_globs[rt_glob_cnt++] = arena_strdup(cg->arena, LLVMGetValueName(g));
    }
    if (LLVMLinkModules2(cg->mod, rt_mod)) {
        set_err(err_buf, err_cap, "failed to link embedded wky_runtime bitcode");
        return 0;
    }
    for (size_t i = 0; i < rt_fn_cnt; ++i) {
        LLVMValueRef f = LLVMGetNamedFunction(cg->mod, rt_fns[i]);
        if (f && LLVMCountBasicBlocks(f)) LLVMSetLinkage(f, LLVMInternalLinkage);
    }
    for (size_t i = 0; i < rt_glob_cnt; ++i) {
        LLVMValueRef g = LLVMGetNamedGlobal(cg->mod, rt_globs[i]);
        if (g && LLVMGetInitializer(g)) LLVMSetLinkage(g, LLVMInternalLinkage);
    }
    return 1;
}

static int link_native_bitcode_files(MirCodegen *cg, char *err_buf, size_t err_cap) {
    if (!cg->opts || !cg->opts->native_bitcode_count) return 1;
    for (size_t i = 0; i < cg->opts->native_bitcode_count; ++i) {
        const char *path = cg->opts->native_bitcode[i];
        LLVMMemoryBufferRef bytes = NULL;
        LLVMModuleRef lmod = NULL;
        char *lerr = NULL;
        if (LLVMCreateMemoryBufferWithContentsOfFile(path, &bytes, &lerr)) {
            snprintf(err_buf, err_cap, "cannot read native bitcode '%s': %s", path, lerr ? lerr : "?");
            if (lerr) LLVMDisposeMessage(lerr);
            return 0;
        }
        LLVMBool bad = LLVMParseBitcodeInContext2(cg->ctx, bytes, &lmod);
        LLVMDisposeMemoryBuffer(bytes);
        if (bad) {
            snprintf(err_buf, err_cap, "cannot parse native bitcode '%s'", path);
            return 0;
        }
        char *actual = LLVMNormalizeTargetTriple(LLVMGetTarget(lmod));
        char *expected = LLVMNormalizeTargetTriple(LLVMGetTarget(cg->mod));
        int same = !strcmp(actual, expected);
        const char *aos = strstr(actual, "-apple-macosx"), *eos = strstr(expected, "-apple-macosx");
        if (!same && aos && eos && (aos - actual) == (eos - expected) &&
            !memcmp(actual, expected, (size_t)(aos - actual))) {
            unsigned fm[3] = {0}, to[3] = {0};
            sscanf(aos + sizeof("-apple-macosx") - 1, "%u.%u.%u", &fm[0], &fm[1], &fm[2]);
            sscanf(eos + sizeof("-apple-macosx") - 1, "%u.%u.%u", &to[0], &to[1], &to[2]);
            same = fm[0] && (fm[0] < to[0] || (fm[0] == to[0] && (fm[1] < to[1] || (fm[1] == to[1] && fm[2] <= to[2]))));
        }
        if (!same) {
            snprintf(err_buf, err_cap, "native bitcode '%s' targets '%s'; expected '%s'", path, actual, expected);
            LLVMDisposeMessage(actual);
            LLVMDisposeMessage(expected);
            LLVMDisposeModule(lmod);
            return 0;
        }
        LLVMDisposeMessage(actual);
        LLVMDisposeMessage(expected);
        const char *layout = LLVMGetDataLayoutStr(lmod);
        if (!*layout || LLVMPointerSize(LLVMGetModuleDataLayout(lmod)) != LLVMPointerSize(cg->target_data) ||
            LLVMByteOrder(LLVMGetModuleDataLayout(lmod)) != LLVMByteOrder(cg->target_data)) {
            snprintf(err_buf, err_cap, "native bitcode '%s' has an incompatible data layout", path);
            LLVMDisposeModule(lmod);
            return 0;
        }
        wky_cg_match_module_target(cg, lmod);
        for (LLVMValueRef f = LLVMGetFirstFunction(lmod); f; f = LLVMGetNextFunction(f)) {
            if (!LLVMCountBasicBlocks(f)) continue;
            LLVMValueRef prior = LLVMGetNamedFunction(cg->mod, LLVMGetValueName(f));
            if (prior && !LLVMCountBasicBlocks(prior) &&
                (LLVMGlobalGetValueType(prior) != LLVMGlobalGetValueType(f) ||
                 LLVMGetFunctionCallConv(prior) != LLVMGetFunctionCallConv(f))) {
                snprintf(err_buf, err_cap, "native bitcode '%s' disagrees with declaration of '%s'",
                         path, LLVMGetValueName(f));
                LLVMDisposeModule(lmod);
                return 0;
            }
        }
        if (LLVMLinkModules2(cg->mod, lmod)) {
            snprintf(err_buf, err_cap, "cannot link native bitcode '%s'", path);
            return 0;
        }
    }
    return 1;
}

static void emit_global_ctors_if_needed(MirCodegen *cg) {
    LLVMValueRef ginit = LLVMGetNamedFunction(cg->mod, "__wky_globals_init");
    if (!ginit || !LLVMCountBasicBlocks(ginit)) return;
    LLVMTypeRef entry_fields[3] = { cg->i32_ty, cg->ptr_ty, cg->ptr_ty };
    LLVMTypeRef entry_ty = LLVMStructTypeInContext(cg->ctx, entry_fields, 3, 0);
    LLVMValueRef entry_vals[3] = { LLVMConstInt(cg->i32_ty, 65535, 0), ginit, LLVMConstNull(cg->ptr_ty) };
    LLVMValueRef elem = LLVMConstStructInContext(cg->ctx, entry_vals, 3, 0);
    LLVMValueRef arr = LLVMConstArray2(entry_ty, &elem, 1);
    LLVMValueRef ctors = LLVMAddGlobal(cg->mod, LLVMTypeOf(arr), "llvm.global_ctors");
    LLVMSetInitializer(ctors, arr);
    LLVMSetLinkage(ctors, LLVMAppendingLinkage);
}

static void emit_test_runner_if_needed(MirCodegen *cg) {
    if (!cg->mir->test_mode) return;
    LLVMValueRef user_main = LLVMGetNamedFunction(cg->mod, "main");
    if (user_main) {
        LLVMSetValueName2(user_main, "__wky_user_main", sizeof("__wky_user_main") - 1);
        LLVMSetLinkage(user_main, LLVMInternalLinkage);
    }
    LLVMTypeRef main_ty = LLVMFunctionType(cg->i32_ty, NULL, 0, 0);
    LLVMValueRef main_fn = LLVMAddFunction(cg->mod, "main", main_ty);
    LLVMBuilderRef b = LLVMCreateBuilderInContext(cg->ctx);
    LLVMPositionBuilderAtEnd(b, LLVMAppendBasicBlockInContext(cg->ctx, main_fn, "entry"));
    LLVMValueRef pfn = LLVMGetNamedFunction(cg->mod, "printf");
    if (!pfn) pfn = LLVMAddFunction(cg->mod, "printf", LLVMFunctionType(cg->i32_ty, &cg->ptr_ty, 1, 1));
    LLVMValueRef fail_slot = LLVMBuildAlloca(b, cg->i32_ty, "fails");
    LLVMBuildStore(b, LLVMConstNull(cg->i32_ty), fail_slot);

    /* Reverse order = declaration order */
    uint32_t fc = 0;
    for (const MirFunc *fn = cg->mir->funcs; fn; fn = fn->next) fc++;
    const MirFunc **farr = fc ? arena_alloc(cg->arena, sizeof(*farr) * fc) : NULL;
    { uint32_t i = fc; for (const MirFunc *fn = cg->mir->funcs; fn; fn = fn->next) farr[--i] = fn; }

    LLVMValueRef fmt_pass = make_const_cstr(cg, "  PASS %s\n", 10);
    LLVMValueRef fmt_fail = make_const_cstr(cg, "  FAIL %s\n", 10);
    LLVMValueRef fmt_skip = make_const_cstr(cg, "  SKIP %s\n", 10);

    for (uint32_t i = 0; i < fc; ++i) {
        const MirFunc *fn = farr[i];
        if (!fn->is_test || fn->is_extern) continue;
        LLVMValueRef nm = make_const_cstr(cg, fn->name, strlen(fn->name));
        if (fn->is_ignored) {
            LLVMBuildCall2(b, LLVMGlobalGetValueType(pfn), pfn, (LLVMValueRef[]){ fmt_skip, nm }, 2, "");
            continue;
        }
        LLVMValueRef tf = LLVMGetNamedFunction(cg->mod, fn->name);
        if (!tf) continue;
        LLVMTypeRef tft = LLVMGlobalGetValueType(tf);
        LLVMValueRef r = LLVMBuildCall2(b, tft, tf, NULL, 0, "");
        LLVMTypeRef rt = LLVMGetReturnType(tft);
        if (LLVMGetTypeKind(rt) == LLVMVoidTypeKind) {
            LLVMBuildCall2(b, LLVMGlobalGetValueType(pfn), pfn, (LLVMValueRef[]){ fmt_pass, nm }, 2, "");
        } else {
            LLVMValueRef ok = LLVMBuildICmp(b, LLVMIntEQ, r, LLVMConstNull(rt), "tok");
            LLVMBasicBlockRef pbb = LLVMAppendBasicBlockInContext(cg->ctx, main_fn, "tpass");
            LLVMBasicBlockRef fbb = LLVMAppendBasicBlockInContext(cg->ctx, main_fn, "tfail");
            LLVMBasicBlockRef nbb = LLVMAppendBasicBlockInContext(cg->ctx, main_fn, "tnext");
            LLVMBuildCondBr(b, ok, pbb, fbb);
            LLVMPositionBuilderAtEnd(b, pbb);
            LLVMBuildCall2(b, LLVMGlobalGetValueType(pfn), pfn, (LLVMValueRef[]){ fmt_pass, nm }, 2, "");
            LLVMBuildBr(b, nbb);
            LLVMPositionBuilderAtEnd(b, fbb);
            LLVMBuildCall2(b, LLVMGlobalGetValueType(pfn), pfn, (LLVMValueRef[]){ fmt_fail, nm }, 2, "");
            LLVMValueRef fc_v = LLVMBuildLoad2(b, cg->i32_ty, fail_slot, "fc");
            LLVMBuildStore(b, LLVMBuildAdd(b, fc_v, LLVMConstInt(cg->i32_ty, 1, 0), "fc1"), fail_slot);
            LLVMBuildBr(b, nbb);
            LLVMPositionBuilderAtEnd(b, nbb);
        }
    }
    LLVMValueRef fails = LLVMBuildLoad2(b, cg->i32_ty, fail_slot, "fails_out");
    LLVMBuildRet(b, LLVMBuildSelect(b, LLVMBuildICmp(b, LLVMIntNE, fails, LLVMConstNull(cg->i32_ty), "anyf"),
                                    LLVMConstInt(cg->i32_ty, 1, 0), LLVMConstNull(cg->i32_ty), "rc"));
    LLVMDisposeBuilder(b);
}

static int lower_module_into_cg(MirCodegen *cg, char *err_buf, size_t err_cap) {
    declare_runtime_helpers(cg);
    define_struct_bodies(cg);
    define_enum_layouts(cg);
    wky_mir_di_init(cg, cg->opts && cg->opts->source_file ? cg->opts->source_file : cg->mir->source_file);

    /* Globals */
    for (const MirGlobal *g = cg->mir->globals; g; g = g->next) {
        if (!g->name || LLVMGetNamedGlobal(cg->mod, g->name)) continue;
        LLVMTypeRef gt = wky_cg_lower_type(cg, g->type);
        if (LLVMGetTypeKind(gt) == LLVMVoidTypeKind) gt = cg->i64_ty;
        LLVMValueRef gv = LLVMAddGlobal(cg->mod, gt, g->name);
        uint64_t al = wky_cg_type_align(cg, g->type);
        if (al > 1) LLVMSetAlignment(gv, (unsigned)al);
        LLVMValueRef init = LLVMConstNull(gt);
        if (g->init_kind == 1 && LLVMGetTypeKind(gt) == LLVMIntegerTypeKind)
            init = LLVMConstInt(gt, (unsigned long long)g->init_int, 1);
        else if (g->init_kind == 2 && is_llvm_fp(LLVMGetTypeKind(gt)))
            init = LLVMConstReal(gt, g->init_float);
        else if (g->init_kind == 3 && LLVMGetTypeKind(gt) == LLVMPointerTypeKind) {
            init = make_const_cstr(cg, g->init_str ? g->init_str : "", g->init_str_len);
        } else if (g->init_kind == 3 && g->type && g->type->kind == MIR_TY_VIEW_SLICE) {
            LLVMValueRef cs = make_const_cstr(cg, g->init_str ? g->init_str : "", g->init_str_len);
            LLVMValueRef vals[2] = { cs, LLVMConstInt(cg->i64_ty, g->init_str_len, 0) };
            init = LLVMConstStructInContext(cg->ctx, vals, 2, 0);
        }
        LLVMSetInitializer(gv, init);
        /* Non-folded constants are written once by __wky_globals_init. */
        if (g->is_const && g->init_kind != 0) LLVMSetGlobalConstant(gv, 1);
        LLVMSetLinkage(gv, g->is_pub ? LLVMExternalLinkage : LLVMInternalLinkage);
    }

    int needs_cli_args = (mir_find_func(cg->mir, "__wky_arg_count") != NULL ||
                          mir_find_func(cg->mir, "__wky_arg_at") != NULL);

    /* Pre-declare all functions (erasing spec fn / proof fn completely). */
    for (const MirFunc *fn = cg->mir->funcs; fn; fn = fn->next) {
        if (fn->assurance.is_spec_fn || fn->assurance.is_proof_fn) continue;
        if (LLVMGetNamedFunction(cg->mod, fn->name)) continue;
        LLVMTypeRef ft;
        if (!strcmp(fn->name, "main") && fn->param_count == 0 && needs_cli_args &&
            !main_needs_wrapper(fn)) {
            LLVMTypeRef mps[2] = { cg->i32_ty, cg->ptr_ty };
            ft = LLVMFunctionType(wky_cg_lower_type(cg, fn->ret_type), mps, 2, 0);
        } else {
            ft = function_llvm_type(cg, fn);
        }
        LLVMValueRef ll_fn = LLVMAddFunction(cg->mod, fn->name, ft);
        LLVMSetLinkage(ll_fn, (fn->is_pub || fn->is_extern || !strcmp(fn->name, "main"))
                                  ? LLVMExternalLinkage : LLVMInternalLinkage);
        attach_param_attrs(cg, ll_fn, fn);
        if (mir_func_needs_checked_entry(cg->arena, cg->mir, fn)) {
            char *pname = make_proven_func_name(cg->arena, fn->name);
            LLVMValueRef p_fn = LLVMAddFunction(cg->mod, pname, ft);
            LLVMSetLinkage(p_fn, LLVMPrivateLinkage);
            attach_param_attrs(cg, p_fn, fn);
        }
    }
    synthesize_std_helpers(cg);

    for (const MirFunc *fn = cg->mir->funcs; fn; fn = fn->next) {
        if (fn->assurance.is_spec_fn || fn->assurance.is_proof_fn) continue;
        if (mir_func_needs_checked_entry(cg->arena, cg->mir, fn)) {
            char *pname = make_proven_func_name(cg->arena, fn->name);
            LLVMValueRef p_fn = LLVMGetNamedFunction(cg->mod, pname);
            if (!lower_func_body(cg, fn, p_fn, 0, err_buf, err_cap)) return 0;
            if (!emit_checked_entry_wrapper(cg, fn, p_fn, err_buf, err_cap)) return 0;
        } else {
            LLVMValueRef ll_fn = LLVMGetNamedFunction(cg->mod, fn->name);
            if (!lower_func_body(cg, fn, ll_fn, 1, err_buf, err_cap)) return 0;
        }
    }

    const MirFunc *main_fn = mir_find_func(cg->mir, "main");
    if (!cg->mir->test_mode && main_fn && !main_fn->is_extern && main_needs_wrapper(main_fn))
        emit_main_wrapper(cg, main_fn);
    emit_global_ctors_if_needed(cg);
    emit_test_runner_if_needed(cg);
    wky_mir_di_finalize(cg);

    if (!link_embedded_io_runtime(cg, err_buf, err_cap)) return 0;

    char *verify_err = NULL;
    if (LLVMVerifyModule(cg->mod, LLVMReturnStatusAction, &verify_err)) {
        set_err(err_buf, err_cap, verify_err);
        LLVMDisposeMessage(verify_err);
        return 0;
    }
    if (verify_err) LLVMDisposeMessage(verify_err);
    return 1;
}

LLVMModuleRef wky_mir_to_llvm(const MirModule *m, LLVMContextRef ctx,
                              const char *target_triple,
                              char *err_buf, size_t err_cap) {
    LLVMInitializeNativeTarget();
    LLVMInitializeNativeAsmPrinter();
    LLVMInitializeNativeAsmParser();
    char *triple = resolve_native_triple(target_triple, err_buf, err_cap);
    if (!triple) return NULL;
    LLVMTargetRef target = NULL;
    char *target_err = NULL;
    if (LLVMGetTargetFromTriple(triple, &target, &target_err)) {
        set_err(err_buf, err_cap, target_err);
        LLVMDisposeMessage(target_err);
        free(triple);
        return NULL;
    }
    LLVMTargetMachineRef tm = LLVMCreateTargetMachine(
        target, triple, "generic", "", LLVMCodeGenLevelDefault, LLVMRelocPIC, LLVMCodeModelDefault);
    LLVMTargetDataRef td = LLVMCreateTargetDataLayout(tm);
    LLVMModuleRef mod = LLVMModuleCreateWithNameInContext(m->name ? m->name : "wky_mir", ctx);
    LLVMSetTarget(mod, triple);
    LLVMSetModuleDataLayout(mod, td);
    free(triple);

    Arena local_arena;
    arena_init(&local_arena, 65536);
    MirCodegen cg = {
        .arena = &local_arena, .mir = m, .opts = NULL, .ctx = ctx, .mod = mod,
        .builder = LLVMCreateBuilderInContext(ctx), .target_data = td,
        .ptr_ty = LLVMPointerTypeInContext(ctx, 0),
        .i1_ty = LLVMInt1TypeInContext(ctx), .i8_ty = LLVMInt8TypeInContext(ctx),
        .i32_ty = LLVMInt32TypeInContext(ctx), .i64_ty = LLVMInt64TypeInContext(ctx)
    };
    int ok = lower_module_into_cg(&cg, err_buf, err_cap);
    if (ok) ok = wky_mir_emit_c_abi(&cg, err_buf, err_cap);
    LLVMDisposeBuilder(cg.builder);
    LLVMDisposeTargetData(td);
    LLVMDisposeTargetMachine(tm);
    arena_free(&local_arena);
    if (!ok) {
        LLVMDisposeModule(mod);
        return NULL;
    }
    return mod;
}

int wky_mir_optimize_and_emit(LLVMModuleRef mod, int opt_level,
                              const char *ir_path, const char *obj_path,
                              char *err_buf, size_t err_cap) {
    LLVMInitializeNativeTarget();
    LLVMInitializeNativeAsmPrinter();
    LLVMInitializeNativeAsmParser();
    const char *triple = LLVMGetTarget(mod);
    LLVMTargetRef target = NULL;
    char *target_err = NULL;
    if (LLVMGetTargetFromTriple(triple, &target, &target_err)) {
        set_err(err_buf, err_cap, target_err);
        LLVMDisposeMessage(target_err);
        return 0;
    }
    LLVMCodeGenOptLevel cg_opt = opt_level <= 0 ? LLVMCodeGenLevelNone :
                                 opt_level == 1 ? LLVMCodeGenLevelLess :
                                 opt_level == 2 ? LLVMCodeGenLevelDefault : LLVMCodeGenLevelAggressive;
    LLVMTargetMachineRef tm = LLVMCreateTargetMachine(
        target, triple, "generic", "", cg_opt, LLVMRelocPIC, LLVMCodeModelDefault);
    if (opt_level > 0 && !getenv("STILL_NO_OPT")) {
        const char *pipe = opt_level == 1 ? "default<O1>" :
                           opt_level == 2 ? "default<O2>" : "default<O3>";
        LLVMPassBuilderOptionsRef opts = LLVMCreatePassBuilderOptions();
        LLVMErrorRef err = LLVMRunPasses(mod, pipe, tm, opts);
        LLVMDisposePassBuilderOptions(opts);
        if (err) {
            char *msg = LLVMGetErrorMessage(err);
            set_err(err_buf, err_cap, msg);
            LLVMDisposeErrorMessage(msg);
            LLVMDisposeTargetMachine(tm);
            return 0;
        }
    }
    if (ir_path) {
        char *io_err = NULL;
        if (LLVMPrintModuleToFile(mod, ir_path, &io_err)) {
            set_err(err_buf, err_cap, io_err);
            LLVMDisposeMessage(io_err);
            LLVMDisposeTargetMachine(tm);
            return 0;
        }
    }
    if (obj_path) {
        char *emit_err = NULL;
        if (LLVMTargetMachineEmitToFile(tm, mod, (char *)obj_path, LLVMObjectFile, &emit_err)) {
            set_err(err_buf, err_cap, emit_err);
            LLVMDisposeMessage(emit_err);
            LLVMDisposeTargetMachine(tm);
            return 0;
        }
    }
    LLVMDisposeTargetMachine(tm);
    return 1;
}

int wky_mir_emit_all(const MirModule *m, const WkyEmitOpts *opts,
                     char *target_out, size_t target_cap,
                     char *err_buf, size_t err_cap) {
    LLVMInitializeNativeTarget();
    LLVMInitializeNativeAsmPrinter();
    LLVMInitializeNativeAsmParser();
    char *triple = resolve_native_triple((opts && opts->target_triple) ? opts->target_triple : NULL, err_buf, err_cap);
    if (!triple) return 0;
    LLVMTargetRef target = NULL;
    char *target_err = NULL;
    if (LLVMGetTargetFromTriple(triple, &target, &target_err)) {
        set_err(err_buf, err_cap, target_err);
        LLVMDisposeMessage(target_err);
        free(triple);
        return 0;
    }
    int opt_level = opts ? opts->opt_level : 2;
    LLVMCodeGenOptLevel cg_opt = opt_level <= 0 ? LLVMCodeGenLevelNone :
                                 opt_level == 1 ? LLVMCodeGenLevelLess :
                                 opt_level == 2 ? LLVMCodeGenLevelDefault : LLVMCodeGenLevelAggressive;
    LLVMTargetMachineRef tm = LLVMCreateTargetMachine(
        target, triple, "generic", "", cg_opt, LLVMRelocPIC, LLVMCodeModelDefault);
    LLVMTargetDataRef td = LLVMCreateTargetDataLayout(tm);
    LLVMContextRef ctx = LLVMContextCreate();
    LLVMModuleRef mod = LLVMModuleCreateWithNameInContext(m->name ? m->name : "wky_mir", ctx);
    LLVMSetTarget(mod, triple);
    LLVMSetModuleDataLayout(mod, td);
    if (target_out && target_cap) snprintf(target_out, target_cap, "%s", triple);
    free(triple);

    Arena local_arena;
    arena_init(&local_arena, 65536);
    MirCodegen cg = {
        .arena = &local_arena, .mir = m, .opts = opts, .ctx = ctx, .mod = mod,
        .builder = LLVMCreateBuilderInContext(ctx), .target_data = td,
        .ptr_ty = LLVMPointerTypeInContext(ctx, 0),
        .i1_ty = LLVMInt1TypeInContext(ctx), .i8_ty = LLVMInt8TypeInContext(ctx),
        .i32_ty = LLVMInt32TypeInContext(ctx), .i64_ty = LLVMInt64TypeInContext(ctx)
    };

    int ok = lower_module_into_cg(&cg, err_buf, err_cap);
    if (ok && opts && opts->check_only) goto cleanup;

    if (ok) ok = wky_mir_emit_c_abi(&cg, err_buf, err_cap);
    if (ok) ok = link_native_bitcode_files(&cg, err_buf, err_cap);
    if (!ok) goto cleanup;

    MirOptSnapshot *report_before = wky_mir_report_snapshot(&cg);
    char pipeline[256] = "";
    if (!getenv("STILL_NO_OPT")) {
        if (opts && opts->pgo_gen) strcat(pipeline, "pgo-instr-gen,instrprof,");
        else if (opts && opts->pgo_use) {
            char pgo_opt[1024];
            snprintf(pgo_opt, sizeof(pgo_opt), "-pgo-test-profile-file=%s", opts->pgo_use);
            const char *pgo_argv[] = { "still", pgo_opt };
            LLVMParseCommandLineOptions(2, pgo_argv, "");
            strcat(pipeline, "pgo-instr-use,");
        }
        if (opt_level == 1) strcat(pipeline, "default<O1>");
        else if (opt_level == 2) strcat(pipeline, "default<O2>");
        else if (opt_level >= 3) strcat(pipeline, "default<O3>");
        if (opts && (opts->enable_lto || opt_level >= 3)) {
            char lbuf[32];
            snprintf(lbuf, sizeof(lbuf), "%slto<O%d>", *pipeline ? "," : "", opt_level > 0 ? opt_level : 2);
            strcat(pipeline, lbuf);
        }
        if (*pipeline) {
            LLVMPassBuilderOptionsRef popts = LLVMCreatePassBuilderOptions();
            LLVMErrorRef perr = LLVMRunPasses(mod, pipeline, tm, popts);
            LLVMDisposePassBuilderOptions(popts);
            if (perr) {
                char *msg = LLVMGetErrorMessage(perr);
                set_err(err_buf, err_cap, msg);
                LLVMDisposeErrorMessage(msg);
                ok = 0;
                goto cleanup;
            }
        }
    }

    if (opts && opts->opt_report_path) {
        if (!wky_mir_report_write(&cg, report_before,
                                  *pipeline ? pipeline : (getenv("STILL_NO_OPT") ? "disabled by STILL_NO_OPT" : "O0"),
                                  err_buf, err_cap)) {
            ok = 0;
            goto cleanup;
        }
    }
    if (opts && opts->c_header_path) {
        if (!wky_mir_emit_c_header(&cg, opts->c_header_path, err_buf, err_cap)) {
            ok = 0;
            goto cleanup;
        }
    }
    if (opts && opts->interface_path) {
        if (!wky_mir_emit_interface(&cg, opts->interface_path, err_buf, err_cap)) {
            ok = 0;
            goto cleanup;
        }
    }
    if (opts && (opts->bc_path || opts->emit_hash)) {
        LLVMMemoryBufferRef mb = LLVMWriteBitcodeToMemoryBuffer(mod);
        if (!mb) {
            set_err(err_buf, err_cap, "error serializing bitcode");
            ok = 0;
            goto cleanup;
        }
        const char *bdata = LLVMGetBufferStart(mb);
        size_t blen = LLVMGetBufferSize(mb);
        if (opts->bc_path) {
            FILE *bf = fopen(opts->bc_path, "wb");
            if (!bf || (blen && fwrite(bdata, 1, blen, bf) != blen) || fclose(bf) != 0) {
                if (bf) fclose(bf);
                LLVMDisposeMemoryBuffer(mb);
                set_err(err_buf, err_cap, "error writing bitcode");
                ok = 0;
                goto cleanup;
            }
        }
        if (opts->emit_hash) {
            char hex[65];
            still_sha256_hex((const unsigned char *)bdata, blen, hex);
            printf("hash: %s\n", hex);
        }
        LLVMDisposeMemoryBuffer(mb);
    }
    if (opts && opts->ir_path) {
        char *io_err = NULL;
        if (LLVMPrintModuleToFile(mod, opts->ir_path, &io_err)) {
            char msg[512];
            snprintf(msg, sizeof(msg), "error writing IR '%s': %s", opts->ir_path, io_err ? io_err : "I/O error");
            set_err(err_buf, err_cap, msg);
            LLVMDisposeMessage(io_err);
            ok = 0;
            goto cleanup;
        }
    }
    if (opts && opts->obj_path) {
        char *eerr = NULL;
        if (LLVMTargetMachineEmitToFile(tm, mod, (char *)opts->obj_path, LLVMObjectFile, &eerr)) {
            char msg[512];
            snprintf(msg, sizeof(msg), "error writing object '%s': %s", opts->obj_path, eerr ? eerr : "I/O error");
            set_err(err_buf, err_cap, msg);
            LLVMDisposeMessage(eerr);
            ok = 0;
            goto cleanup;
        }
    }

cleanup:
    LLVMDisposeBuilder(cg.builder);
    LLVMDisposeTargetData(td);
    LLVMDisposeTargetMachine(tm);
    LLVMDisposeModule(mod);
    LLVMContextDispose(ctx);
    arena_free(&local_arena);
    return ok;
}
