#include "backend/internal.h"

// Debug-info emission for source functions, line locations and typed storage.

void still_di_init(StillCompiler *c, const char *source_filename) {
	if (!c->debug_build)
		return;
	c->di_builder = LLVMCreateDIBuilder(c->module);

	// Split the source path into directory + basename for DIFile.
	const char *slash = strrchr(source_filename, '/');
	char dir[1024] = ".", name[512];
	if (slash) {
		size_t dl = (size_t)(slash - source_filename);
		if (dl >= sizeof(dir))
			dl = sizeof(dir) - 1;
		memcpy(dir, source_filename, dl);
		dir[dl] = '\0';
		snprintf(name, sizeof(name), "%s", slash + 1);
	} else {
		snprintf(name, sizeof(name), "%s", source_filename);
	}

	c->di_file = LLVMDIBuilderCreateFile(
		c->di_builder, name, strlen(name), dir, strlen(dir));

	const char *producer = "still " STILL_VERSION;
	LLVMDIBuilderCreateCompileUnit(
		c->di_builder, LLVMDWARFSourceLanguageC11, c->di_file, producer,
		strlen(producer), 0 /* isOptimized */, "", 0, 0 /* RuntimeVer */,
		"" /* SplitName */, 0, LLVMDWARFEmissionFull, 0,
		0 /* SplitDebugInlining */, 0 /* DebugInfoForProfiling */,
		"" /* SysRoot */, 0, "" /* SDK */, 0);

	c->di_line = 0;

	// The C API doesn't add these itself; without them llvm-dis/tools drop
	// the metadata as "invalid version (0)".
	LLVMAddModuleFlag(c->module, LLVMModuleFlagBehaviorWarning,
					  "Debug Info Version", strlen("Debug Info Version"),
					  LLVMValueAsMetadata(LLVMConstInt(
						  LLVMInt32TypeInContext(c->context), 3, 0)));
	LLVMAddModuleFlag(c->module, LLVMModuleFlagBehaviorWarning,
					  "Dwarf Version", strlen("Dwarf Version"),
					  LLVMValueAsMetadata(LLVMConstInt(
						  LLVMInt32TypeInContext(c->context), 4, 0)));
}

void still_di_finalize(StillCompiler *c) {
	if (!c->di_builder)
		return;
	LLVMDIBuilderFinalize(c->di_builder);
}

typedef struct DebugTypeEntry {
    const char *key;
    LLVMMetadataRef metadata;
    struct DebugTypeEntry *next;
} DebugTypeEntry;

static LLVMMetadataRef di_type(StillCompiler *c, Type *type);

static LLVMMetadataRef di_cached(StillCompiler *c, const char *key) {
    for (DebugTypeEntry *entry = c->debug_types; entry; entry = entry->next)
        if (!strcmp(entry->key, key)) return entry->metadata;
    return NULL;
}

static DebugTypeEntry *di_cache_put(StillCompiler *c, const char *key, LLVMMetadataRef metadata) {
    DebugTypeEntry *entry = arena_alloc(c->arena, sizeof(*entry));
    entry->key = arena_strdup(c->arena, key);
    entry->metadata = metadata;
    entry->next = c->debug_types;
    c->debug_types = entry;
    return entry;
}

static const char *di_type_name(StillCompiler *c, Type *t, unsigned depth) {
    t = wky_resolve_type(c, t);
    if (!t) return "void";
    if (depth >= 16) return "...";
    switch (t->kind) {
    case TYPE_VOID: return "void";
    case TYPE_BOOL: return "bool";
    case TYPE_CHAR: return "char";
    case TYPE_I8: return "i8";
    case TYPE_U8: return "u8";
    case TYPE_I16: return "i16";
    case TYPE_U16: return "u16";
    case TYPE_I32: return "i32";
    case TYPE_U32: return "u32";
    case TYPE_I64: return "i64";
    case TYPE_U64: return "u64";
    case TYPE_F16: return "f16";
    case TYPE_BF16: return "bf16";
    case TYPE_F32: return "f32";
    case TYPE_F64: return "f64";
    case TYPE_ARENA: return "arena";
    case TYPE_HANDLE: return "handle";
    case TYPE_RESOURCE: return "resource";
    case TYPE_SET: return "set";
    case TYPE_STRUCT:
    case TYPE_ENUM:
        return t->name ? t->name : "record";
    case TYPE_OWNER:
    case TYPE_REF:
    case TYPE_CHAN:
    case TYPE_OPTION: {
        const char *prefix = t->kind == TYPE_OWNER ? "owner" :
                             t->kind == TYPE_REF ? "ref" :
                             t->kind == TYPE_CHAN ? "chan" : "option";
        const char *inner = di_type_name(c, t->inner, depth + 1);
        size_t len = strlen(prefix) + strlen(inner) + 3;
        char *buf = arena_alloc(c->arena, len);
        snprintf(buf, len, "%s<%s>", prefix, inner);
        return buf;
    }
    case TYPE_RESULT: {
        const char *ok = di_type_name(c, t->inner, depth + 1);
        const char *err = di_type_name(c, t->error, depth + 1);
        size_t len = strlen(ok) + strlen(err) + 11;
        char *buf = arena_alloc(c->arena, len);
        snprintf(buf, len, "result<%s,%s>", ok, err);
        return buf;
    }
    case TYPE_SLICE: {
        const char *inner = di_type_name(c, t->inner, depth + 1);
        size_t len = strlen(inner) + 3;
        char *buf = arena_alloc(c->arena, len);
        snprintf(buf, len, "[]%s", inner);
        return buf;
    }
    case TYPE_ARRAY: {
        const char *inner = di_type_name(c, t->inner, depth + 1);
        size_t len = strlen(inner) + 32;
        char *buf = arena_alloc(c->arena, len);
        snprintf(buf, len, "[%ld]%s", t->array_len, inner);
        return buf;
    }
    case TYPE_PTR:
    case TYPE_AMP: {
        const char *inner = di_type_name(c, t->inner, depth + 1);
        size_t len = strlen(inner) + 2;
        char *buf = arena_alloc(c->arena, len);
        snprintf(buf, len, "%s*", inner);
        return buf;
    }
    case TYPE_INTERFACE_BOX:
    case TYPE_INTERFACE_VIEW: {
        const char *prefix = t->kind == TYPE_INTERFACE_BOX ? "dyn" : "view";
        const char *name = t->name ? t->name : "interface";
        size_t len = strlen(prefix) + strlen(name) + 4;
        for (int i = 0; i < t->argument_count; ++i)
            len += strlen(di_type_name(c, t->arguments[i], depth + 1)) + 2;
        char *buf = arena_alloc(c->arena, len);
        char *end = buf + snprintf(buf, len, "%s<%s", prefix, name);
        for (int i = 0; i < t->argument_count; ++i)
            end += snprintf(end, len - (size_t)(end - buf), ",%s",
                            di_type_name(c, t->arguments[i], depth + 1));
        snprintf(end, len - (size_t)(end - buf), ">");
        return buf;
    }
    default:
        return "value";
    }
}

static LLVMMetadataRef file_metadata(StillCompiler *c, const char *path) {
    if (!path) return c->di_file;
    const char *slash = strrchr(path,'/');
    const char *name = slash ? slash+1 : path;
    return LLVMDIBuilderCreateFile(c->di_builder,name,strlen(name),
        slash ? path : ".",slash ? (size_t)(slash-path) : 1);
}

static LLVMMetadataRef opaque_type(StillCompiler *c, Type *type, LLVMTypeRef llvm) {
    if (!LLVMTypeIsSized(llvm)) return NULL;
    const char *name = wky_type_key(c,type);
    return LLVMDIBuilderCreateBasicType(c->di_builder,name,strlen(name),
        LLVMSizeOfTypeInBits(c->target_data,llvm),0x07,0);
}

static LLVMMetadataRef di_scalar(StillCompiler *c, const char *name, uint64_t bits, unsigned encoding) {
    return LLVMDIBuilderCreateBasicType(c->di_builder, name, strlen(name), bits, encoding, 0);
}

static LLVMMetadataRef di_void_ptr(StillCompiler *c) {
    LLVMTypeRef pointer = LLVMPointerTypeInContext(c->context, 0);
    return LLVMDIBuilderCreatePointerType(c->di_builder, NULL,
        LLVMPointerSize(c->target_data) * 8,
        LLVMABIAlignmentOfType(c->target_data, pointer) * 8, 0, "", 0);
}

static LLVMMetadataRef di_member(StillCompiler *c, LLVMMetadataRef scope, const char *name,
                                 LLVMMetadataRef file, unsigned line, LLVMTypeRef aggregate,
                                 unsigned index, LLVMMetadataRef type, LLVMDIFlags flags) {
    LLVMTypeRef field_ll = LLVMStructGetTypeAtIndex(aggregate, index);
    uint64_t size_bits = LLVMSizeOfTypeInBits(c->target_data, field_ll);
    unsigned align_bits = LLVMIsPackedStruct(aggregate) ? 8 :
        LLVMABIAlignmentOfType(c->target_data, field_ll) * 8;
    uint64_t offset_bits = LLVMOffsetOfElement(c->target_data, aggregate, index) * 8;
    return LLVMDIBuilderCreateMemberType(c->di_builder, scope, name, strlen(name),
        file, line, size_bits, align_bits, offset_bits, flags, type);
}

static LLVMMetadataRef di_aggregate(StillCompiler *c, const char *key, const char *name,
                                    LLVMTypeRef llvm, const char **names,
                                    LLVMMetadataRef *types, unsigned count) {
    LLVMMetadataRef existing = di_cached(c, key);
    if (existing) return existing;
    uint64_t size_bits = LLVMABISizeOfType(c->target_data, llvm) * 8;
    unsigned align_bits = LLVMABIAlignmentOfType(c->target_data, llvm) * 8;
    LLVMMetadataRef forward = LLVMDIBuilderCreateReplaceableCompositeType(
        c->di_builder, 0x13, name, strlen(name), c->di_file, c->di_file, 0, 0,
        size_bits, align_bits, LLVMDIFlagZero, key, strlen(key));
    DebugTypeEntry *entry = di_cache_put(c, key, forward);
    LLVMMetadataRef *members = arena_alloc(c->arena, (count ? count : 1) * sizeof(*members));
    for (unsigned i = 0; i < count; ++i)
        members[i] = di_member(c, forward, names[i], c->di_file, 0, llvm, i, types[i], LLVMDIFlagZero);
    LLVMMetadataRef full = LLVMDIBuilderCreateStructType(c->di_builder, c->di_file,
        name, strlen(name), c->di_file, 0, size_bits, align_bits, LLVMDIFlagZero,
        NULL, members, count, 0, NULL, key, strlen(key));
    entry->metadata = full;
    LLVMMetadataReplaceAllUsesWith(forward, full);
    return full;
}

static LLVMMetadataRef di_managed_ref(StillCompiler *c, Type *t, LLVMTypeRef llvm) {
    const char *key = wky_type_key(c, t);
    LLVMMetadataRef existing = di_cached(c, key);
    if (existing) return existing;
    const char *name = di_type_name(c, t, 0);
    LLVMMetadataRef u64 = di_scalar(c, "u64", 64, 0x07);
    const char *names[4] = {"descriptor", "generation", "offset", "extent"};
    LLVMMetadataRef types[4] = {di_void_ptr(c), u64, u64, u64};
    return di_aggregate(c, key, name, llvm, names, types, 4);
}

static LLVMMetadataRef di_enum_type(StillCompiler *c, Type *t) {
    t = wky_concrete_type(c, t);
    ASTNode *en = wky_tagged_decl(c, t);
    if (!en || !en->data.enum_decl.name) return NULL;
    const char *name = en->data.enum_decl.name;
    size_t key_len = strlen(name) + 6;
    char *key = arena_alloc(c->arena, key_len);
    snprintf(key, key_len, "enum.%s", name);
    LLVMMetadataRef existing = di_cached(c, key);
    if (existing) return existing;
    LLVMTypeRef llvm = get_llvm_type(c, t);
    if (!llvm || !LLVMTypeIsSized(llvm)) return NULL;
    const char *path = c->source_filename;
    int line = 0;
    if (en->line > 0) still_diag_location(en->line, &path, &line);
    LLVMMetadataRef file = file_metadata(c, path);
    const char *display = di_type_name(c, t, 0);
    uint64_t size_bits = LLVMABISizeOfType(c->target_data, llvm) * 8;
    unsigned align_bits = LLVMABIAlignmentOfType(c->target_data, llvm) * 8;
    LLVMMetadataRef forward = LLVMDIBuilderCreateReplaceableCompositeType(
        c->di_builder, 0x13, display, strlen(display), file, file, (unsigned)line, 0,
        size_bits, align_bits, LLVMDIFlagZero, key, strlen(key));
    DebugTypeEntry *entry = di_cache_put(c, key, forward);

    unsigned variant_count = 0, payload_variants = 0;
    for (EnumVariant *v = en->data.enum_decl.variants; v; v = v->next) {
        ++variant_count;
        if (v->payload_count > 0) ++payload_variants;
    }
    LLVMMetadataRef i64_di = di_scalar(c, "i64", 64, 0x05);
    LLVMMetadataRef *enumerators = arena_alloc(c->arena, (variant_count ? variant_count : 1) * sizeof(*enumerators));
    unsigned vi = 0;
    for (EnumVariant *v = en->data.enum_decl.variants; v; v = v->next)
        enumerators[vi++] = LLVMDIBuilderCreateEnumerator(c->di_builder, v->name, strlen(v->name), v->tag, 0);
    size_t tag_name_len = strlen(display) + 5;
    char *tag_name = arena_alloc(c->arena, tag_name_len);
    snprintf(tag_name, tag_name_len, "%s.Tag", display);
    LLVMMetadataRef tag_di = LLVMDIBuilderCreateEnumerationType(
        c->di_builder, file, tag_name, strlen(tag_name), file, (unsigned)line,
        64, 64, enumerators, variant_count, i64_di);

    LLVMTypeRef payload_ll = LLVMStructGetTypeAtIndex(llvm, 1);
    uint64_t payload_bits = LLVMABISizeOfType(c->target_data, payload_ll) * 8;
    unsigned payload_align = LLVMABIAlignmentOfType(c->target_data, payload_ll) * 8;
    LLVMMetadataRef payload_di;
    if (payload_variants > 0) {
        LLVMMetadataRef *union_members = arena_alloc(c->arena, payload_variants * sizeof(*union_members));
        unsigned ui = 0;
        for (EnumVariant *v = en->data.enum_decl.variants; v; v = v->next) {
            if (v->payload_count <= 0) continue;
            LLVMTypeRef field_lls[16];
            for (int j = 0; j < v->payload_count; ++j)
                field_lls[j] = get_llvm_type(c, v->payload_types[j]);
            LLVMTypeRef variant_ll = LLVMStructTypeInContext(c->context, field_lls, (unsigned)v->payload_count, 0);
            uint64_t v_bits = LLVMABISizeOfType(c->target_data, variant_ll) * 8;
            unsigned v_align = LLVMABIAlignmentOfType(c->target_data, variant_ll) * 8;
            size_t vname_len = strlen(display) + strlen(v->name) + 3;
            char *vname = arena_alloc(c->arena, vname_len);
            snprintf(vname, vname_len, "%s::%s", display, v->name);
            LLVMMetadataRef *vfields = arena_alloc(c->arena, (unsigned)v->payload_count * sizeof(*vfields));
            for (int j = 0; j < v->payload_count; ++j) {
                char fname[16];
                snprintf(fname, sizeof(fname), "_%d", j);
                LLVMMetadataRef ftype = di_type(c, v->payload_types[j]);
                if (!ftype) ftype = opaque_type(c, v->payload_types[j], field_lls[j]);
                vfields[j] = di_member(c, file, fname, file, (unsigned)line, variant_ll, (unsigned)j, ftype, LLVMDIFlagZero);
            }
            LLVMMetadataRef variant_di = LLVMDIBuilderCreateStructType(
                c->di_builder, file, vname, strlen(vname), file, (unsigned)line,
                v_bits, v_align, LLVMDIFlagZero, NULL, vfields, (unsigned)v->payload_count,
                0, NULL, "", 0);
            union_members[ui++] = LLVMDIBuilderCreateMemberType(
                c->di_builder, file, v->name, strlen(v->name), file, (unsigned)line,
                v_bits, v_align, 0, LLVMDIFlagZero, variant_di);
        }
        size_t uname_len = strlen(display) + 9;
        char *uname = arena_alloc(c->arena, uname_len);
        snprintf(uname, uname_len, "%s.Payload", display);
        payload_di = LLVMDIBuilderCreateUnionType(
            c->di_builder, file, uname, strlen(uname), file, (unsigned)line,
            payload_bits, payload_align, LLVMDIFlagZero, union_members, payload_variants,
            0, "", 0);
    } else {
        LLVMMetadataRef range = LLVMDIBuilderGetOrCreateSubrange(c->di_builder, 0, (int64_t)LLVMGetArrayLength(payload_ll));
        payload_di = LLVMDIBuilderCreateArrayType(c->di_builder, payload_bits, payload_align, i64_di, &range, 1);
    }

    LLVMMetadataRef members[2] = {
        di_member(c, forward, "tag", file, (unsigned)line, llvm, 0, tag_di, LLVMDIFlagZero),
        di_member(c, forward, "payload", file, (unsigned)line, llvm, 1, payload_di, LLVMDIFlagZero),
    };
    LLVMMetadataRef full = LLVMDIBuilderCreateStructType(
        c->di_builder, file, display, strlen(display), file, (unsigned)line,
        size_bits, align_bits, LLVMDIFlagZero, NULL, members, 2, 0, NULL, key, strlen(key));
    entry->metadata = full;
    LLVMMetadataReplaceAllUsesWith(forward, full);
    return full;
}

static LLVMMetadataRef di_callback_type(StillCompiler *c, Type *t) {
    unsigned count = (unsigned)t->argument_count + 1;
    LLVMMetadataRef *params = arena_alloc(c->arena, count * sizeof(*params));
    LLVMMetadataRef ret = di_type(c, t->inner);
    params[0] = ret ? ret : di_scalar(c, "void", 0, 0x07);
    for (int i = 0; i < t->argument_count; ++i) {
        LLVMMetadataRef arg = di_type(c, t->arguments[i]);
        params[i + 1] = arg ? arg : di_scalar(c, "void", 0, 0x07);
    }
    LLVMMetadataRef sub = LLVMDIBuilderCreateSubroutineType(c->di_builder, c->di_file, params, count, 0);
    LLVMTypeRef pointer = LLVMPointerTypeInContext(c->context, 0);
    return LLVMDIBuilderCreatePointerType(c->di_builder, sub,
        LLVMPointerSize(c->target_data) * 8,
        LLVMABIAlignmentOfType(c->target_data, pointer) * 8, 0, "", 0);
}

static LLVMMetadataRef struct_type(StillCompiler *c, LLVMTypeRef llvm) {
    if (LLVMIsOpaqueStruct(llvm)) return NULL;
    StructDef *structure = find_struct_def_pub(c,llvm);
    if (!structure) return NULL;
    if (structure->debug_type) return structure->debug_type;
    ASTNode *declaration = structure->declaration;
    const char *path = c->source_filename;
    int line = 0;
    if (declaration->line > 0) still_diag_location(declaration->line,&path,&line);
    LLVMMetadataRef file = file_metadata(c,path);
    const char *name = structure->name;
    size_t length = strlen(name);
    uint64_t size = LLVMABISizeOfType(c->target_data,llvm)*8;
    unsigned alignment = wky_struct_alignment(c,structure)*8;
    int is_union = declaration->data.struct_decl.is_c_union;
    // DW_TAG_union_type (0x17) or DW_TAG_structure_type (0x13). A temporary
    // lets pointer members refer back to the same final type.
    LLVMMetadataRef forward = LLVMDIBuilderCreateReplaceableCompositeType(
        c->di_builder,is_union ? 0x17 : 0x13,name,length,file,file,(unsigned)line,0,size,alignment,
        LLVMDIFlagZero,name,length);
    structure->debug_type = forward;
    unsigned count = (unsigned)structure->field_count;
    unsigned has_active = !is_union && declaration->data.struct_decl.destructor &&
        LLVMCountStructElementTypes(llvm) == count + 1;
    unsigned total = count + has_active;
    LLVMMetadataRef *fields = arena_alloc(c->arena,(total ? total : 1)*sizeof(*fields));
    for (unsigned i=0; i<count; ++i) {
        StructField *field = &structure->fields[i];
        LLVMMetadataRef type = di_type(c,field->ast_type);
        if (!type) type = opaque_type(c,field->ast_type,field->type);
        int field_line = line;
        const char *field_path = path;
        if (field->declaration->line > 0) still_diag_location(field->declaration->line,&field_path,&field_line);
        fields[i] = LLVMDIBuilderCreateMemberType(c->di_builder,forward,field->name,strlen(field->name),
            file_metadata(c,field_path),(unsigned)field_line,LLVMSizeOfTypeInBits(c->target_data,field->type),
            LLVMIsPackedStruct(llvm) ? 8 : LLVMABIAlignmentOfType(c->target_data,field->type)*8,
            is_union ? 0 : LLVMOffsetOfElement(c->target_data,llvm,field->llvm_index)*8,
            field->declaration->is_pub ? LLVMDIFlagPublic : LLVMDIFlagPrivate,type);
    }
    if (has_active) {
        LLVMMetadataRef active_di = di_scalar(c, "u8", 8, 0x07);
        fields[count] = di_member(c, forward, "__wky_active", file, (unsigned)line, llvm, count,
            active_di, LLVMDIFlagArtificial | LLVMDIFlagPrivate);
    }
    LLVMMetadataRef full = is_union ?
        LLVMDIBuilderCreateUnionType(c->di_builder,file,name,length,file,(unsigned)line,
            size,alignment,LLVMDIFlagZero,fields,total,0,name,length) :
        LLVMDIBuilderCreateStructType(c->di_builder,file,name,length,file,(unsigned)line,
            size,alignment,LLVMDIFlagZero,NULL,fields,total,0,NULL,name,length);
    structure->debug_type = full;
    LLVMMetadataReplaceAllUsesWith(forward,full);
    return full;
}

// Map a Whisky type to a DWARF type descriptor. Basic ints/floats/pointers
// cover the common cases; anything else falls back to void so emission
// never fails.
static LLVMMetadataRef di_type(StillCompiler *c, Type *t) {
	if (!c->di_builder)
		return NULL;
	t = wky_resolve_type(c,t);
	if (!t)
		return NULL;
    if (t->kind == TYPE_STRUCT && t->name) {
        LLVMTypeRef llvm = LLVMGetTypeByName(c->module,t->name);
        return llvm ? struct_type(c,llvm) : NULL;
    }
    if (wky_is_tagged(t)) return di_enum_type(c, t);
    if (wky_is_managed(t)) return di_managed_ref(c, t, get_llvm_type(c, t));
    if (t->kind == TYPE_SLICE) {
        LLVMTypeRef llvm = get_llvm_type(c, t);
        const char *key = wky_type_key(c, t);
        LLVMMetadataRef existing = di_cached(c, key);
        if (existing) return existing;
        LLVMMetadataRef elem = di_type(c, t->inner);
        LLVMTypeRef pointer = LLVMPointerTypeInContext(c->context, 0);
        LLVMMetadataRef data_ptr = LLVMDIBuilderCreatePointerType(c->di_builder,
            elem ? elem : di_scalar(c, "u8", 8, 0x07),
            LLVMPointerSize(c->target_data) * 8,
            LLVMABIAlignmentOfType(c->target_data, pointer) * 8, 0, "", 0);
        const char *names[2] = {"data", "len"};
        LLVMMetadataRef types[2] = {data_ptr, di_scalar(c, "i64", 64, 0x05)};
        return di_aggregate(c, key, di_type_name(c, t, 0), llvm, names, types, 2);
    }
    if (t->kind == TYPE_INTERFACE_BOX || t->kind == TYPE_INTERFACE_VIEW) {
        LLVMTypeRef llvm = get_llvm_type(c, t);
        const char *key = wky_type_key(c, t);
        LLVMMetadataRef existing = di_cached(c, key);
        if (existing) return existing;
        Type ref_ast = {.kind = t->kind == TYPE_INTERFACE_BOX ? TYPE_OWNER : TYPE_REF};
        const char *names[2] = {"reference", "vtable"};
        LLVMMetadataRef types[2] = {di_managed_ref(c, &ref_ast, LLVMStructGetTypeAtIndex(llvm, 0)),
                                    di_void_ptr(c)};
        return di_aggregate(c, key, di_type_name(c, t, 0), llvm, names, types, 2);
    }
    if (t->kind == TYPE_CHAN) {
        LLVMTypeRef llvm = get_llvm_type(c, t);
        const char *key = wky_type_key(c, t);
        LLVMMetadataRef existing = di_cached(c, key);
        if (existing) return existing;
        Type buf_ast = {.kind = TYPE_OWNER, .inner = t->inner};
        LLVMMetadataRef i64 = di_scalar(c, "i64", 64, 0x05);
        const char *names[6] = {"buffer", "cap", "head", "count", "mask", "closed"};
        LLVMMetadataRef types[6] = {
            di_managed_ref(c, &buf_ast, LLVMStructGetTypeAtIndex(llvm, 0)),
            i64, i64, i64, i64, di_scalar(c, "bool", 1, 0x02)
        };
        return di_aggregate(c, key, di_type_name(c, t, 0), llvm, names, types, 6);
    }
    if (t->kind == TYPE_SET) {
        LLVMTypeRef llvm = get_llvm_type(c, t);
        const char *key = wky_type_key(c, t);
        LLVMMetadataRef existing = di_cached(c, key);
        if (existing) return existing;
        LLVMTypeRef pointer = LLVMPointerTypeInContext(c->context, 0);
        LLVMMetadataRef buf_ptr = LLVMDIBuilderCreatePointerType(c->di_builder,
            di_scalar(c, "i32", 32, 0x05),
            LLVMPointerSize(c->target_data) * 8,
            LLVMABIAlignmentOfType(c->target_data, pointer) * 8, 0, "", 0);
        LLVMMetadataRef i64 = di_scalar(c, "i64", 64, 0x05);
        const char *names[3] = {"buf", "len", "cap"};
        LLVMMetadataRef types[3] = {buf_ptr, i64, i64};
        return di_aggregate(c, key, "set", llvm, names, types, 3);
    }
    if (t->kind == TYPE_CALLBACK) return di_callback_type(c, t);
    if (t->kind == TYPE_ARRAY) {
        LLVMTypeRef llvm = get_llvm_type(c,t);
        LLVMMetadataRef element = di_type(c,t->inner);
        if (!element) element = opaque_type(c,t->inner,LLVMGetElementType(llvm));
        LLVMMetadataRef range = LLVMDIBuilderGetOrCreateSubrange(c->di_builder,0,t->array_len);
        return LLVMDIBuilderCreateArrayType(c->di_builder,LLVMABISizeOfType(c->target_data,llvm)*8,
            LLVMABIAlignmentOfType(c->target_data,llvm)*8,element,&range,1);
    }

	uint64_t size = 0;
	const char *dn = NULL;
	switch (t->kind) {
	case TYPE_VOID:
		return NULL; // callers substitute the subroutine-type fallback
	case TYPE_BOOL:
		size = 1;
		dn = "bool";
		break;
	case TYPE_CHAR:
	case TYPE_U8:
		size = 8;
		dn = t->kind == TYPE_CHAR ? "char" : "u8";
		break;
	case TYPE_I8:
		size = 8;
		dn = "i8";
		break;
	case TYPE_I16:
		size = 16;
		dn = "i16";
		break;
	case TYPE_U16:
		size = 16;
		dn = "u16";
		break;
	case TYPE_I32:
		size = 32;
		dn = "i32";
		break;
	case TYPE_U32:
		size = 32;
		dn = "u32";
		break;
	case TYPE_I64:
		size = 64;
		dn = "i64";
		break;
	case TYPE_U64:
		size = 64;
		dn = "u64";
		break;
	case TYPE_F16:
		size = 16;
		dn = "f16";
		break;
	case TYPE_BF16:
		size = 16;
		dn = "bf16";
		break;
	case TYPE_F32:
		size = 32;
		dn = "f32";
		break;
	case TYPE_F64:
		size = 64;
		dn = "f64";
		break;
	default:
		break;
	}

	if (dn) {
		unsigned enc = (t->kind == TYPE_F16 || t->kind == TYPE_BF16 ||
						t->kind == TYPE_F32 || t->kind == TYPE_F64)
						   ? 0x04 /* DW_ATE_float */
						   : (t->kind == TYPE_BOOL ? 0x02 /* DW_ATE_boolean */
												   : 0x05 /* DW_ATE_signed */);
		if (dn[0] == 'u' && dn[1] >= '0' && dn[1] <= '9')
			enc = 0x07; // DW_ATE_unsigned
		if (t->kind == TYPE_CHAR)
			enc = 0x08; // DW_ATE_unsigned_char
		return LLVMDIBuilderCreateBasicType(c->di_builder, dn, strlen(dn),
											size, enc, 0);
	}

	if ((t->kind == TYPE_PTR || t->kind == TYPE_AMP) && c->di_file) {
		LLVMMetadataRef pointee =
			t->inner ? di_type(c, t->inner) : NULL;
		if (!pointee) {
			// Pointer to unknown -> i8*.
			pointee = LLVMDIBuilderCreateBasicType(
				c->di_builder, "i8", 2, 8, 0x07 /* DW_ATE_unsigned */, 0);
		}
        LLVMTypeRef pointer = LLVMPointerTypeInContext(c->context,0);
		return LLVMDIBuilderCreatePointerType(c->di_builder,pointee,
            LLVMPointerSize(c->target_data)*8,LLVMABIAlignmentOfType(c->target_data,pointer)*8,0,"",0);
	}

	return NULL;
}

LLVMMetadataRef still_di_subprogram(StillCompiler *c, const char *name,
								   unsigned line, ASTNode *fn_node) {
	if (!c->di_builder)
		return NULL;
	const char *source_file=c->source_filename;
	int original;
	still_diag_location((int)line,&source_file,&original);
	line=(unsigned)original;
    LLVMMetadataRef file = file_metadata(c,source_file);

	// Subroutine type: return type followed by parameter types (the C API
	// wants them all in one array, void return included as the first slot).
	Type *ret_ast =
		fn_node->data.func.ret_type
			? fn_node->data.func.ret_type
			: NULL;

	LLVMMetadataRef params[17]; // ret + up to 16 params
	unsigned pcount = 0;

	LLVMMetadataRef ret_di = NULL;
	if (!fn_node->data.func.is_drip)
		ret_di = di_type(c, ret_ast);
	if (!ret_di) {
		ret_di = LLVMDIBuilderCreateBasicType(
			c->di_builder, "void", 4, 0, 0x07 /* DW_ATE_unsigned */, 0);
	}
	params[pcount++] = ret_di;

	for (ASTNode *a = fn_node->data.func.args; a && pcount < 17;
		 a = a->next) {
		LLVMMetadataRef pdi = di_type(c, a->data_type);
		if (!pdi)
			pdi = LLVMDIBuilderCreateBasicType(c->di_builder, "void", 4, 0,
											   0x07 /* DW_ATE_unsigned */, 0);
		params[pcount++] = pdi;
	}

	LLVMMetadataRef ty = LLVMDIBuilderCreateSubroutineType(
		c->di_builder, file, params, pcount, 0);

	LLVMMetadataRef sp = LLVMDIBuilderCreateFunction(
		c->di_builder, file, name, strlen(name), name, strlen(name),
		file, line, ty, 1 /* IsLocalToUnit */, 1 /* IsDefinition */,
		line /* ScopeLine */, LLVMDIFlagZero, 0 /* IsOptimized */);
	return sp;
}

// Create the DISubprogram for a function and attach it to the LLVM func
// that is currently being emitted (c->current_func).
void still_di_attach_subprogram(StillCompiler *c, const char *name,
							   ASTNode *fn_node) {
	if (!c->di_builder)
		return;
	LLVMMetadataRef sp =
		still_di_subprogram(c, name, fn_node->line > 0 ? fn_node->line : 1,
						   fn_node);
	if (sp)
		LLVMSetSubprogram(c->current_func, sp);
}

// Attach a source location to whatever instruction the builder emits next.
void still_di_set_location(StillCompiler *c, int line) {
	if (line>0) c->source_line=line;
	if (!c->di_builder || !c->current_func || line <= 0)
		return;
	LLVMMetadataRef scope = LLVMGetSubprogram(c->current_func);
	if (!scope) {
		LLVMSetCurrentDebugLocation2(c->builder,NULL);
		return;
	}
	const char *file=c->source_filename;
	still_diag_location(line,&file,&line);
	c->di_line = line;
	LLVMMetadataRef loc = LLVMDIBuilderCreateDebugLocation(
		c->context, line, 0, scope, NULL);
	LLVMSetCurrentDebugLocation2(c->builder, loc);
}

void still_di_local(StillCompiler *c, ASTNode *declaration, LLVMValueRef slot, unsigned argument) {
    if (!c->di_builder || !c->current_func || declaration->data.var_decl.is_orbit) return;
    LLVMMetadataRef scope = LLVMGetSubprogram(c->current_func);
    if (!scope) return;
    LLVMMetadataRef type = di_type(c,declaration->data_type);
    if (!type) return;
    const char *name = declaration->data.var_decl.name;
    const char *path = c->source_filename;
    int line = c->di_line;
    if (declaration->line > 0) still_diag_location(declaration->line,&path,&line);
    LLVMMetadataRef file = file_metadata(c,path);
    LLVMMetadataRef variable = argument ?
        LLVMDIBuilderCreateParameterVariable(c->di_builder,scope,name,strlen(name),argument,file,
            (unsigned)line,type,1,LLVMDIFlagZero) :
        LLVMDIBuilderCreateAutoVariable(c->di_builder,scope,name,strlen(name),file,(unsigned)line,
            type,1,LLVMDIFlagZero,0);
    LLVMMetadataRef where = LLVMDIBuilderCreateDebugLocation(c->context,(unsigned)line,0,scope,NULL);
    LLVMDIBuilderInsertDeclareRecordAtEnd(c->di_builder,slot,variable,
        LLVMDIBuilderCreateExpression(c->di_builder,NULL,0),where,LLVMGetInsertBlock(c->builder));
}
