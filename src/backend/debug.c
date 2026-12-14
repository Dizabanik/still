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

static LLVMMetadataRef di_type(StillCompiler *c, Type *type);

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

static LLVMMetadataRef struct_type(StillCompiler *c, LLVMTypeRef llvm) {
    StructDef *structure = find_struct_def_pub(c,llvm);
    if (!structure) return NULL;
    if (structure->debug_type) return structure->debug_type;
    ASTNode *declaration = structure->declaration;
    const char *path = c->source_filename;
    int line;
    still_diag_location(declaration->line,&path,&line);
    LLVMMetadataRef file = file_metadata(c,path);
    const char *name = structure->name;
    size_t length = strlen(name);
    uint64_t size = LLVMABISizeOfType(c->target_data,llvm)*8;
    unsigned alignment = LLVMABIAlignmentOfType(c->target_data,llvm)*8;
    // DW_TAG_structure_type. A temporary lets pointer members refer back
    // to the same final type, including across mutually recursive records.
    LLVMMetadataRef forward = LLVMDIBuilderCreateReplaceableCompositeType(
        c->di_builder,0x13,name,length,file,file,(unsigned)line,0,size,alignment,
        LLVMDIFlagZero,name,length);
    structure->debug_type = forward;
    unsigned count = (unsigned)structure->field_count;
    LLVMMetadataRef *fields = arena_alloc(c->arena,(count ? count : 1)*sizeof(*fields));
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
            LLVMOffsetOfElement(c->target_data,llvm,i)*8,
            field->declaration->is_pub ? LLVMDIFlagPublic : LLVMDIFlagPrivate,type);
    }
    LLVMMetadataRef full = LLVMDIBuilderCreateStructType(c->di_builder,file,name,length,file,(unsigned)line,
        size,alignment,LLVMDIFlagZero,NULL,fields,count,0,NULL,name,length);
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
