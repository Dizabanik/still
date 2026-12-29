#include "backend/mir_backend_internal.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef STILL_VERSION
#define STILL_VERSION "0.1.0"
#endif

static LLVMMetadataRef di_file_for(MirCodegen *cg, const char *path) {
    if (!path || !*path) return cg->di_file;
    const char *slash = strrchr(path, '/');
    const char *base = slash ? slash + 1 : path;
    size_t dlen = slash ? (size_t)(slash - path) : 1;
    const char *dir = slash ? path : ".";
    if (slash == path) dlen = 1;
    return LLVMDIBuilderCreateFile(cg->di_builder, base, strlen(base), dir, dlen);
}

void wky_mir_di_init(MirCodegen *cg, const char *source_file) {
    if (!cg->mir->debug_build) return;
    cg->di_builder = LLVMCreateDIBuilder(cg->mod);
    const char *src = source_file ? source_file : (cg->mir->source_file ? cg->mir->source_file : "<wky>");
    cg->di_file = di_file_for(cg, src);
    const char *producer = "still " STILL_VERSION;
    LLVMDIBuilderCreateCompileUnit(
        cg->di_builder, LLVMDWARFSourceLanguageC11, cg->di_file,
        producer, strlen(producer),
        (cg->opts && cg->opts->opt_level > 0) ? 1 : 0,
        "", 0, 0, "", 0, LLVMDWARFEmissionFull, 0, 0, 0, "", 0, "", 0);
    LLVMAddModuleFlag(cg->mod, LLVMModuleFlagBehaviorWarning,
                      "Debug Info Version", strlen("Debug Info Version"),
                      LLVMValueAsMetadata(LLVMConstInt(cg->i32_ty, 3, 0)));
    LLVMAddModuleFlag(cg->mod, LLVMModuleFlagBehaviorWarning,
                      "Dwarf Version", strlen("Dwarf Version"),
                      LLVMValueAsMetadata(LLVMConstInt(cg->i32_ty, 4, 0)));
}

void wky_mir_di_finalize(MirCodegen *cg) {
    if (!cg->di_builder) return;
    LLVMDIBuilderFinalize(cg->di_builder);
    LLVMDisposeDIBuilder(cg->di_builder);
    cg->di_builder = NULL;
}

static LLVMMetadataRef di_cached(MirCodegen *cg, const char *key) {
    for (MirDebugTypeEntry *e = cg->di_types; e; e = e->next)
        if (!strcmp(e->key, key)) return e->md;
    return NULL;
}

static MirDebugTypeEntry *di_cache_put(MirCodegen *cg, const char *key, LLVMMetadataRef md) {
    MirDebugTypeEntry *e = arena_alloc(cg->arena, sizeof(*e));
    e->key = arena_strdup(cg->arena, key);
    e->md = md;
    e->next = cg->di_types;
    cg->di_types = e;
    return e;
}

static LLVMMetadataRef di_scalar(MirCodegen *cg, const char *name, uint64_t bits, unsigned enc) {
    char key[64];
    snprintf(key, sizeof(key), "prim.%s", name);
    LLVMMetadataRef ex = di_cached(cg, key);
    if (ex) return ex;
    LLVMMetadataRef md = LLVMDIBuilderCreateBasicType(cg->di_builder, name, strlen(name), bits, enc, 0);
    di_cache_put(cg, key, md);
    return md;
}

static const char *di_type_display(MirCodegen *cg, const MirType *t, int depth) {
    if (!t || depth > 12) return "void";
    switch (t->kind) {
    case MIR_TY_VOID: return "void";
    case MIR_TY_BOOL: return "bool";
    case MIR_TY_CHAR: return "char";
    case MIR_TY_I8: return "i8";
    case MIR_TY_I16: return "i16";
    case MIR_TY_I32: return "i32";
    case MIR_TY_I64: return "i64";
    case MIR_TY_U8: return "u8";
    case MIR_TY_U16: return "u16";
    case MIR_TY_U32: return "u32";
    case MIR_TY_U64: return "u64";
    case MIR_TY_I128: return "i128";
    case MIR_TY_U128: return "u128";
    case MIR_TY_F16: return "f16";
    case MIR_TY_BF16: return "bf16";
    case MIR_TY_F32: return "f32";
    case MIR_TY_F64: return "f64";
    case MIR_TY_STRUCT:
    case MIR_TY_ENUM:
        return t->name ? t->name : "record";
    case MIR_TY_VIEW_SLICE: {
        const char *in = di_type_display(cg, t->inner, depth + 1);
        size_t n = strlen(in) + 4;
        char *b = arena_alloc(cg->arena, n);
        snprintf(b, n, "[]%s", in);
        return b;
    }
    case MIR_TY_VEC: {
        const char *in = di_type_display(cg, t->inner, depth + 1);
        size_t n = strlen(in) + 8;
        char *b = arena_alloc(cg->arena, n);
        snprintf(b, n, "vec<%s>", in);
        return b;
    }
    case MIR_TY_OPTION: {
        const char *in = di_type_display(cg, t->inner, depth + 1);
        size_t n = strlen(in) + 10;
        char *b = arena_alloc(cg->arena, n);
        snprintf(b, n, "option<%s>", in);
        return b;
    }
    case MIR_TY_RESULT: {
        const char *ok = di_type_display(cg, t->inner, depth + 1);
        const char *er = di_type_display(cg, t->error, depth + 1);
        size_t n = strlen(ok) + strlen(er) + 12;
        char *b = arena_alloc(cg->arena, n);
        snprintf(b, n, "result<%s,%s>", ok, er);
        return b;
    }
    case MIR_TY_HEAP:
    case MIR_TY_OWNER: {
        const char *in = di_type_display(cg, t->inner, depth + 1);
        const char *p = (t->kind == MIR_TY_HEAP) ? "heap" : "owner";
        size_t n = strlen(p) + strlen(in) + 4;
        char *b = arena_alloc(cg->arena, n);
        snprintf(b, n, "%s<%s>", p, in);
        return b;
    }
    case MIR_TY_ARRAY: {
        const char *in = di_type_display(cg, t->inner, depth + 1);
        size_t n = strlen(in) + 32;
        char *b = arena_alloc(cg->arena, n);
        snprintf(b, n, "[%llu]%s", (unsigned long long)t->array_len, in);
        return b;
    }
    case MIR_TY_VIEW_REF:
    case MIR_TY_RAW_PTR: {
        const char *in = di_type_display(cg, t->inner, depth + 1);
        size_t n = strlen(in) + 4;
        char *b = arena_alloc(cg->arena, n);
        snprintf(b, n, "%s*", in);
        return b;
    }
    default:
        return mir_type_kind_name(t->kind);
    }
}

static LLVMMetadataRef di_type(MirCodegen *cg, const MirType *t);

static LLVMMetadataRef di_ptr_to(MirCodegen *cg, LLVMMetadataRef pointee) {
    uint64_t pbits = LLVMPointerSize(cg->target_data) * 8u;
    unsigned palign = LLVMABIAlignmentOfType(cg->target_data, cg->ptr_ty) * 8u;
    return LLVMDIBuilderCreatePointerType(cg->di_builder, pointee, pbits, palign, 0, "", 0);
}

static LLVMMetadataRef di_struct(MirCodegen *cg, const char *name) {
    if (!name) return NULL;
    char key[256];
    snprintf(key, sizeof(key), "struct.%s", name);
    LLVMMetadataRef ex = di_cached(cg, key);
    if (ex) return ex;
    const MirStruct *ms = mir_find_struct(cg->mir, name);
    if (!ms || ms->is_opaque) return NULL;
    MirStructLayout *lay = wky_cg_struct_layout(cg, name);
    if (!lay) return NULL;
    uint64_t sz_bits = lay->size * 8u;
    unsigned al_bits = (unsigned)(lay->align * 8u);
    unsigned tag = ms->is_c_union ? 0x17u : 0x13u; /* DW_TAG_union_type / DW_TAG_structure_type */
    LLVMMetadataRef fwd = LLVMDIBuilderCreateReplaceableCompositeType(
        cg->di_builder, tag, name, strlen(name), cg->di_file, cg->di_file,
        ms->line, 0, sz_bits, al_bits, LLVMDIFlagZero, key, strlen(key));
    MirDebugTypeEntry *ent = di_cache_put(cg, key, fwd);

    LLVMMetadataRef *members = arena_alloc(cg->arena, sizeof(*members) * (ms->field_count ? ms->field_count : 1));
    for (uint32_t i = 0; i < ms->field_count; ++i) {
        LLVMMetadataRef ft = di_type(cg, ms->fields[i].type);
        if (!ft) ft = di_scalar(cg, "u8", 8, 0x07);
        uint64_t fsz = wky_cg_type_size(cg, ms->fields[i].type) * 8u;
        unsigned fal = ms->is_packed ? 8u : (unsigned)(wky_cg_type_align(cg, ms->fields[i].type) * 8u);
        uint64_t foff = ms->is_c_union ? 0u : (lay->field_offsets[i] * 8u);
        members[i] = LLVMDIBuilderCreateMemberType(
            cg->di_builder, fwd, ms->fields[i].name, strlen(ms->fields[i].name),
            cg->di_file, ms->fields[i].line ? ms->fields[i].line : ms->line,
            fsz, fal, foff, ms->fields[i].is_pub ? LLVMDIFlagPublic : LLVMDIFlagPrivate, ft);
    }
    LLVMMetadataRef full = ms->is_c_union
        ? LLVMDIBuilderCreateUnionType(cg->di_builder, cg->di_file, name, strlen(name),
                                       cg->di_file, ms->line, sz_bits, al_bits,
                                       LLVMDIFlagZero, members, ms->field_count, 0, key, strlen(key))
        : LLVMDIBuilderCreateStructType(cg->di_builder, cg->di_file, name, strlen(name),
                                        cg->di_file, ms->line, sz_bits, al_bits,
                                        LLVMDIFlagZero, NULL, members, ms->field_count,
                                        0, NULL, key, strlen(key));
    ent->md = full;
    LLVMMetadataReplaceAllUsesWith(fwd, full);
    return full;
}

static LLVMMetadataRef di_enum(MirCodegen *cg, const char *name) {
    if (!name) return di_scalar(cg, "i32", 32, 0x05);
    char key[256];
    snprintf(key, sizeof(key), "enum.%s", name);
    LLVMMetadataRef ex = di_cached(cg, key);
    if (ex) return ex;
    const MirEnum *en = mir_find_enum(cg->mir, name);
    if (!en) return di_scalar(cg, "i32", 32, 0x05);
    MirEnumLayout *lay = wky_cg_enum_layout(cg, name);
    uint64_t tag_bits = en->has_payload ? 64u : 32u;
    LLVMMetadataRef base_i = en->has_payload ? di_scalar(cg, "i64", 64, 0x05)
                                             : di_scalar(cg, "i32", 32, 0x05);
    LLVMMetadataRef *enums = arena_alloc(cg->arena, sizeof(*enums) * (en->variant_count ? en->variant_count : 1));
    uint32_t payload_vars = 0;
    for (uint32_t i = 0; i < en->variant_count; ++i) {
        enums[i] = LLVMDIBuilderCreateEnumerator(cg->di_builder, en->variants[i].name,
                                                 strlen(en->variants[i].name), en->variants[i].tag, 0);
        if (en->variants[i].payload_count > 0) payload_vars++;
    }
    char tag_nm[256];
    snprintf(tag_nm, sizeof(tag_nm), "%s.Tag", name);
    LLVMMetadataRef tag_di = LLVMDIBuilderCreateEnumerationType(
        cg->di_builder, cg->di_file, tag_nm, strlen(tag_nm), cg->di_file, en->line,
        tag_bits, (unsigned)tag_bits, enums, en->variant_count, base_i);
    if (!en->has_payload || !lay) {
        di_cache_put(cg, key, tag_di);
        return tag_di;
    }

    uint64_t sz_bits = LLVMABISizeOfType(cg->target_data, lay->llvm_ty) * 8u;
    unsigned al_bits = LLVMABIAlignmentOfType(cg->target_data, lay->llvm_ty) * 8u;
    LLVMMetadataRef fwd = LLVMDIBuilderCreateReplaceableCompositeType(
        cg->di_builder, 0x13u, name, strlen(name), cg->di_file, cg->di_file,
        en->line, 0, sz_bits, al_bits, LLVMDIFlagZero, key, strlen(key));
    MirDebugTypeEntry *ent = di_cache_put(cg, key, fwd);

    LLVMTypeRef pay_ll = LLVMStructGetTypeAtIndex(lay->llvm_ty, 1);
    uint64_t pay_bits = LLVMABISizeOfType(cg->target_data, pay_ll) * 8u;
    unsigned pay_al = LLVMABIAlignmentOfType(cg->target_data, pay_ll) * 8u;
    LLVMMetadataRef *umems = arena_alloc(cg->arena, sizeof(*umems) * (payload_vars ? payload_vars : 1));
    uint32_t ui = 0;
    for (uint32_t i = 0; i < en->variant_count; ++i) {
        const MirEnumVariant *v = &en->variants[i];
        if (!v->payload_count) continue;
        LLVMTypeRef flls[16];
        for (uint32_t j = 0; j < v->payload_count; ++j)
            flls[j] = wky_cg_lower_type(cg, v->payload_types[j]);
        LLVMTypeRef vll = LLVMStructTypeInContext(cg->ctx, flls, v->payload_count, 0);
        uint64_t vbits = LLVMABISizeOfType(cg->target_data, vll) * 8u;
        unsigned val = LLVMABIAlignmentOfType(cg->target_data, vll) * 8u;
        char vnm[256];
        snprintf(vnm, sizeof(vnm), "%s::%s", name, v->name);
        LLVMMetadataRef *vfields = arena_alloc(cg->arena, sizeof(*vfields) * v->payload_count);
        for (uint32_t j = 0; j < v->payload_count; ++j) {
            char fnm[16];
            snprintf(fnm, sizeof(fnm), "_%u", j);
            LLVMMetadataRef ft = di_type(cg, v->payload_types[j]);
            if (!ft) ft = di_scalar(cg, "u64", 64, 0x07);
            vfields[j] = LLVMDIBuilderCreateMemberType(
                cg->di_builder, cg->di_file, fnm, strlen(fnm), cg->di_file, en->line,
                LLVMSizeOfTypeInBits(cg->target_data, flls[j]),
                LLVMABIAlignmentOfType(cg->target_data, flls[j]) * 8u,
                LLVMOffsetOfElement(cg->target_data, vll, j) * 8u, LLVMDIFlagZero, ft);
        }
        LLVMMetadataRef vdi = LLVMDIBuilderCreateStructType(
            cg->di_builder, cg->di_file, vnm, strlen(vnm), cg->di_file, en->line,
            vbits, val, LLVMDIFlagZero, NULL, vfields, v->payload_count, 0, NULL, "", 0);
        umems[ui++] = LLVMDIBuilderCreateMemberType(
            cg->di_builder, cg->di_file, v->name, strlen(v->name), cg->di_file, en->line,
            vbits, val, 0, LLVMDIFlagZero, vdi);
    }
    char unm[256];
    snprintf(unm, sizeof(unm), "%s.Payload", name);
    LLVMMetadataRef pay_di = LLVMDIBuilderCreateUnionType(
        cg->di_builder, cg->di_file, unm, strlen(unm), cg->di_file, en->line,
        pay_bits, pay_al, LLVMDIFlagZero, umems, ui, 0, "", 0);

    LLVMMetadataRef top_mems[2] = {
        LLVMDIBuilderCreateMemberType(cg->di_builder, fwd, "tag", 3, cg->di_file, en->line,
                                      64, 64, 0, LLVMDIFlagZero, tag_di),
        LLVMDIBuilderCreateMemberType(cg->di_builder, fwd, "payload", 7, cg->di_file, en->line,
                                      pay_bits, pay_al, LLVMOffsetOfElement(cg->target_data, lay->llvm_ty, 1) * 8u,
                                      LLVMDIFlagZero, pay_di)
    };
    LLVMMetadataRef full = LLVMDIBuilderCreateStructType(
        cg->di_builder, cg->di_file, name, strlen(name), cg->di_file, en->line,
        sz_bits, al_bits, LLVMDIFlagZero, NULL, top_mems, 2, 0, NULL, key, strlen(key));
    ent->md = full;
    LLVMMetadataReplaceAllUsesWith(fwd, full);
    return full;
}

static LLVMMetadataRef di_aggregate(MirCodegen *cg, const char *key, const char *display,
                                    LLVMTypeRef ll, const char **names, LLVMMetadataRef *types,
                                    unsigned count) {
    LLVMMetadataRef ex = di_cached(cg, key);
    if (ex) return ex;
    uint64_t sz = LLVMABISizeOfType(cg->target_data, ll) * 8u;
    unsigned al = LLVMABIAlignmentOfType(cg->target_data, ll) * 8u;
    LLVMMetadataRef fwd = LLVMDIBuilderCreateReplaceableCompositeType(
        cg->di_builder, 0x13u, display, strlen(display), cg->di_file, cg->di_file,
        0, 0, sz, al, LLVMDIFlagZero, key, strlen(key));
    MirDebugTypeEntry *ent = di_cache_put(cg, key, fwd);
    LLVMMetadataRef *mems = arena_alloc(cg->arena, sizeof(*mems) * (count ? count : 1));
    for (unsigned i = 0; i < count; ++i) {
        LLVMTypeRef fll = LLVMStructGetTypeAtIndex(ll, i);
        mems[i] = LLVMDIBuilderCreateMemberType(
            cg->di_builder, fwd, names[i], strlen(names[i]), cg->di_file, 0,
            LLVMSizeOfTypeInBits(cg->target_data, fll),
            LLVMABIAlignmentOfType(cg->target_data, fll) * 8u,
            LLVMOffsetOfElement(cg->target_data, ll, i) * 8u, LLVMDIFlagZero, types[i]);
    }
    LLVMMetadataRef full = LLVMDIBuilderCreateStructType(
        cg->di_builder, cg->di_file, display, strlen(display), cg->di_file, 0,
        sz, al, LLVMDIFlagZero, NULL, mems, count, 0, NULL, key, strlen(key));
    ent->md = full;
    LLVMMetadataReplaceAllUsesWith(fwd, full);
    return full;
}

static LLVMMetadataRef di_type(MirCodegen *cg, const MirType *t) {
    if (!cg->di_builder || !t) return NULL;
    switch (t->kind) {
    case MIR_TY_VOID: return NULL;
    case MIR_TY_BOOL: return di_scalar(cg, "bool", 1, 0x02);
    case MIR_TY_CHAR: return di_scalar(cg, "char", 8, 0x08);
    case MIR_TY_I8:   return di_scalar(cg, "i8", 8, 0x05);
    case MIR_TY_U8:   return di_scalar(cg, "u8", 8, 0x07);
    case MIR_TY_I16:  return di_scalar(cg, "i16", 16, 0x05);
    case MIR_TY_U16:  return di_scalar(cg, "u16", 16, 0x07);
    case MIR_TY_I32:  return di_scalar(cg, "i32", 32, 0x05);
    case MIR_TY_U32:  return di_scalar(cg, "u32", 32, 0x07);
    case MIR_TY_I64:  return di_scalar(cg, "i64", 64, 0x05);
    case MIR_TY_U64:  return di_scalar(cg, "u64", 64, 0x07);
    case MIR_TY_I128: return di_scalar(cg, "i128", 128, 0x05);
    case MIR_TY_U128: return di_scalar(cg, "u128", 128, 0x07);
    case MIR_TY_F16:  return di_scalar(cg, "f16", 16, 0x04);
    case MIR_TY_BF16: return di_scalar(cg, "bf16", 16, 0x04);
    case MIR_TY_F32:  return di_scalar(cg, "f32", 32, 0x04);
    case MIR_TY_F64:  return di_scalar(cg, "f64", 64, 0x04);
    case MIR_TY_FAULT:return di_scalar(cg, "i32", 32, 0x05);
    case MIR_TY_STRUCT: return di_struct(cg, t->name);
    case MIR_TY_ENUM:   return di_enum(cg, t->name);
    case MIR_TY_OWNER:
    case MIR_TY_HEAP:
    case MIR_TY_SHARED:
    case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_VIEW_REF:
    case MIR_TY_RAW_PTR:
        return di_ptr_to(cg, t->inner ? di_type(cg, t->inner) : di_scalar(cg, "u8", 8, 0x07));
    case MIR_TY_ATOMIC:
        return t->inner ? di_type(cg, t->inner) : di_scalar(cg, "u64", 64, 0x07);
    case MIR_TY_VIEW_SLICE: {
        const char *disp = di_type_display(cg, t, 0);
        char key[256];
        snprintf(key, sizeof(key), "slice.%s", disp);
        LLVMMetadataRef el = t->inner ? di_type(cg, t->inner) : di_scalar(cg, "u8", 8, 0x07);
        const char *ns[2] = { "data", "len" };
        LLVMMetadataRef ts[2] = { di_ptr_to(cg, el), di_scalar(cg, "i64", 64, 0x05) };
        return di_aggregate(cg, key, disp, wky_cg_slice_type(cg), ns, ts, 2);
    }
    case MIR_TY_VEC: {
        const char *disp = di_type_display(cg, t, 0);
        char key[256];
        snprintf(key, sizeof(key), "vec.%s", disp);
        LLVMMetadataRef el = t->inner ? di_type(cg, t->inner) : di_scalar(cg, "u8", 8, 0x07);
        LLVMMetadataRef i64 = di_scalar(cg, "i64", 64, 0x05);
        const char *ns[3] = { "data", "len", "cap" };
        LLVMMetadataRef ts[3] = { di_ptr_to(cg, el), i64, i64 };
        return di_aggregate(cg, key, disp, wky_cg_vec_type(cg), ns, ts, 3);
    }
    case MIR_TY_OPTION: {
        const char *disp = di_type_display(cg, t, 0);
        char key[256];
        snprintf(key, sizeof(key), "opt.%s", disp);
        LLVMMetadataRef el = t->inner ? di_type(cg, t->inner) : di_scalar(cg, "u8", 8, 0x07);
        if (!el) el = di_scalar(cg, "u8", 8, 0x07);
        const char *ns[2] = { "is_some", "value" };
        LLVMMetadataRef ts[2] = { di_scalar(cg, "bool", 1, 0x02), el };
        return di_aggregate(cg, key, disp, wky_cg_lower_type(cg, t), ns, ts, 2);
    }
    case MIR_TY_RESULT: {
        const char *disp = di_type_display(cg, t, 0);
        char key[256];
        snprintf(key, sizeof(key), "res.%s", disp);
        LLVMMetadataRef ok = t->inner ? di_type(cg, t->inner) : di_scalar(cg, "u8", 8, 0x07);
        LLVMMetadataRef er = t->error ? di_type(cg, t->error) : di_scalar(cg, "u8", 8, 0x07);
        if (!ok) ok = di_scalar(cg, "u8", 8, 0x07);
        if (!er) er = di_scalar(cg, "u8", 8, 0x07);
        const char *ns[3] = { "is_ok", "ok", "err" };
        LLVMMetadataRef ts[3] = { di_scalar(cg, "bool", 1, 0x02), ok, er };
        return di_aggregate(cg, key, disp, wky_cg_lower_type(cg, t), ns, ts, 3);
    }
    case MIR_TY_ARRAY: {
        LLVMTypeRef ll = wky_cg_lower_type(cg, t);
        LLVMMetadataRef el = t->inner ? di_type(cg, t->inner) : di_scalar(cg, "u8", 8, 0x07);
        if (!el) el = di_scalar(cg, "u8", 8, 0x07);
        LLVMMetadataRef sub = LLVMDIBuilderGetOrCreateSubrange(cg->di_builder, 0, (int64_t)t->array_len);
        return LLVMDIBuilderCreateArrayType(
            cg->di_builder, LLVMABISizeOfType(cg->target_data, ll) * 8u,
            LLVMABIAlignmentOfType(cg->target_data, ll) * 8u, el, &sub, 1);
    }
    case MIR_TY_CALLBACK: {
        unsigned cnt = t->cb_param_count + 1u;
        LLVMMetadataRef *ps = arena_alloc(cg->arena, sizeof(*ps) * cnt);
        ps[0] = t->cb_ret ? di_type(cg, t->cb_ret) : NULL;
        for (uint32_t i = 0; i < t->cb_param_count; ++i)
            ps[i + 1] = di_type(cg, t->cb_params[i].type);
        LLVMMetadataRef sub = LLVMDIBuilderCreateSubroutineType(cg->di_builder, cg->di_file, ps, cnt, 0);
        return di_ptr_to(cg, sub);
    }
    default:
        return NULL;
    }
}

void wky_mir_di_attach_func(MirCodegen *cg, LLVMValueRef ll_fn, const MirFunc *fn) {
    if (!cg->di_builder || !ll_fn || !fn || fn->is_extern) return;
    unsigned line = fn->line ? fn->line : 1u;
    unsigned pcnt = fn->param_count + 1u;
    LLVMMetadataRef *ps = arena_alloc(cg->arena, sizeof(*ps) * pcnt);
    ps[0] = di_type(cg, fn->ret_type);
    for (uint32_t i = 0; i < fn->param_count; ++i)
        ps[i + 1] = di_type(cg, fn->params[i].type);
    LLVMMetadataRef sub_ty = LLVMDIBuilderCreateSubroutineType(cg->di_builder, cg->di_file, ps, pcnt, 0);
    LLVMMetadataRef sp = LLVMDIBuilderCreateFunction(
        cg->di_builder, cg->di_file, fn->name, strlen(fn->name), fn->name, strlen(fn->name),
        cg->di_file, line, sub_ty,
        (!fn->is_pub && strcmp(fn->name, "main") != 0) ? 1 : 0,
        1, line, LLVMDIFlagZero, (cg->opts && cg->opts->opt_level > 0) ? 1 : 0);
    if (sp) LLVMSetSubprogram(ll_fn, sp);
}

void wky_mir_di_set_loc(MirCodegen *cg, LLVMValueRef ll_fn, uint32_t line, uint32_t col) {
    if (!cg->di_builder || !ll_fn) return;
    LLVMMetadataRef sp = LLVMGetSubprogram(ll_fn);
    if (!sp) {
        LLVMSetCurrentDebugLocation2(cg->builder, NULL);
        return;
    }
    LLVMMetadataRef loc = LLVMDIBuilderCreateDebugLocation(
        cg->ctx, line ? line : 1u, col, sp, NULL);
    LLVMSetCurrentDebugLocation2(cg->builder, loc);
}

void wky_mir_di_declare_local(MirCodegen *cg, LLVMValueRef ll_fn, LLVMValueRef slot,
                              const MirLocal *loc, unsigned arg_num) {
    if (!cg->di_builder || !ll_fn || !slot || !loc || loc->is_temp || loc->is_ghost || loc->is_global) return;
    LLVMMetadataRef sp = LLVMGetSubprogram(ll_fn);
    if (!sp) return;
    LLVMMetadataRef dt = di_type(cg, loc->type);
    if (!dt) return;
    unsigned ln = loc->decl_line > 0 ? (unsigned)loc->decl_line : 1u;
    LLVMMetadataRef var = arg_num
        ? LLVMDIBuilderCreateParameterVariable(cg->di_builder, sp, loc->name, strlen(loc->name),
                                               arg_num, cg->di_file, ln, dt, 1, LLVMDIFlagZero)
        : LLVMDIBuilderCreateAutoVariable(cg->di_builder, sp, loc->name, strlen(loc->name),
                                          cg->di_file, ln, dt, 1, LLVMDIFlagZero, 0);
    LLVMMetadataRef dl = LLVMDIBuilderCreateDebugLocation(cg->ctx, ln, loc->decl_col > 0 ? (unsigned)loc->decl_col : 0u, sp, NULL);
    LLVMDIBuilderInsertDeclareRecordAtEnd(cg->di_builder, slot, var,
        LLVMDIBuilderCreateExpression(cg->di_builder, NULL, 0), dl, LLVMGetInsertBlock(cg->builder));
}
