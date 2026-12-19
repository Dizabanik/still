#include "backend/internal.h"
#include <llvm-c/BitReader.h>
#include <llvm-c/Linker.h>
#include <llvm-c/Error.h>
#include <wky_runtime_bc.h>
/* The runtimes and C adapters all use the host ABI. Reconcile descriptive
 * metadata if one was compiled against a different SDK. */
void wky_match_linked_module_target(StillCompiler *c,LLVMModuleRef runtime) {
	LLVMSetTarget(runtime,LLVMGetTarget(c->module));
	LLVMSetModuleDataLayout(runtime,c->target_data);
	LLVMMetadataRef sdk=LLVMGetModuleFlag(c->module,"SDK Version",11);
	if (!sdk) return;
	unsigned count=LLVMGetNamedMetadataNumOperands(runtime,"llvm.module.flags");
	LLVMValueRef *flags=malloc((count ? count : 1)*sizeof(*flags));
	LLVMGetNamedMetadataOperands(runtime,"llvm.module.flags",flags);
	for (unsigned i=0; i<count; ++i) {
		if (LLVMGetMDNodeNumOperands(flags[i])!=3) continue;
		LLVMValueRef operands[3]; LLVMGetMDNodeOperands(flags[i],operands);
		unsigned size; const char *name=LLVMGetMDString(operands[1],&size);
		if (name && size==11 && !memcmp(name,"SDK Version",11))
			LLVMReplaceMDNodeOperandWith(flags[i],2,sdk);
	}
	free(flags);
}
#include "wky_memory_bc.h"
#include "wky_memory_metrics_bc.h"

// Runtime-initialized globals can't emit their wky_globals_init body during
// pass 3 -- user functions don't exist yet, so a call like `let g = make();`
// would fail to resolve its callee. Pass 3 records them here; the bodies are
// emitted after all functions are generated.
typedef struct PendingGlobalInit {
	ASTNode *decl;
	LLVMValueRef global;
	LLVMTypeRef g_type;
	struct PendingGlobalInit *next;
} PendingGlobalInit;

static void emit_runtime_global_inits(StillCompiler *c,
									  PendingGlobalInit *pending,
									  LLVMValueRef *init_fn,
									  LLVMTypeRef *init_fn_type);

// Lower a top-level `let x = ...;` / `[N]i32 arr = {...};` declaration into a
// module-level global. Constant initializers become LLVM constants (zero
// runtime cost, folded into every use); anything else gets queued for the
// synthesized `wky_globals_init` called by the entry point or native loader.
static int type_needs_runtime_global_init(StillCompiler *c, LLVMTypeRef type) {
	while (LLVMGetTypeKind(type) == LLVMArrayTypeKind)
		type = LLVMGetElementType(type);
	if (LLVMGetTypeKind(type) != LLVMStructTypeKind)
		return 0;
	StructDef *sd = find_struct_def_pub(c, type);
	if (!sd)
		return 0;
	if (sd->declaration->data.struct_decl.is_c_union)
		return 1;
	for (int i = 0; i < sd->field_count; ++i) {
		if (sd->fields[i].llvm_index != (unsigned)i ||
			type_needs_runtime_global_init(c, sd->fields[i].type))
			return 1;
	}
	return 0;
}

static unsigned type_explicit_align(StillCompiler *c, LLVMTypeRef type) {
	while (LLVMGetTypeKind(type) == LLVMArrayTypeKind)
		type = LLVMGetElementType(type);
	if (LLVMGetTypeKind(type) == LLVMStructTypeKind) {
		StructDef *sd = find_struct_def_pub(c, type);
		if (sd && sd->declaration->data.struct_decl.align_bytes > 16)
			return (unsigned)sd->declaration->data.struct_decl.align_bytes;
	}
	return 16;
}

static void codegen_global_decl(StillCompiler *c, ASTNode *n,
                                PendingGlobalInit **pending) {
    wky_check_value_type(c,n,n->data_type);
    if (n->data.var_decl.is_orbit) wky_check_orbit(c,n);
	LLVMTypeRef g_type = get_llvm_type(c, n->data_type);

	// Propagate the declared type to a struct/array literal initializer so
	// BOTH the const-eval path and the runtime path see the right layout.
	if (n->data.var_decl.init && n->data.var_decl.init->type == NODE_STRUCT_LITERAL &&
		!n->data.var_decl.init->data_type)
		n->data.var_decl.init->data_type = n->data_type;

	LLVMValueRef init_const = NULL;
	int needs_runtime_init = 0;
    if (!n->data.var_decl.init && wky_struct_destructor(c,n->data_type)) {
        unsigned count = LLVMCountStructElementTypes(g_type);
        LLVMValueRef *fields = arena_alloc(c->arena,count * sizeof(*fields));
        for (unsigned i = 0; i + 1 < count; ++i)
            fields[i] = LLVMConstNull(LLVMStructGetTypeAtIndex(g_type,i));
        fields[count-1] = LLVMConstInt(LLVMInt8TypeInContext(c->context),1,0);
        init_const = LLVMConstNamedStruct(g_type,fields,count);
    }
	if (n->data.var_decl.init) {
		if (type_needs_runtime_global_init(c, g_type) || wky_value_contains_lifecycle(c,n->data_type) || !global_init_is_constant(c, n->data.var_decl.init))
			needs_runtime_init = 1;
		else
			init_const = const_eval_global_init(c, n->data.var_decl.init,
												g_type, n->data_type);
		if (!needs_runtime_init && !init_const) {
			still_error(STILL_E_SEMANTIC, n, "global initializer is not a valid constant (overflow or invalid operation)");
			exit(1);
		}
	}

	LLVMValueRef global =
		LLVMAddGlobal(c->module, g_type, n->data.var_decl.name);
	LLVMSetInitializer(global,
					   init_const ? init_const : LLVMConstNull(g_type));
	// Whole-program model: every global lives and dies inside this module.
	// Internal linkage lets LLVM see that -- and on Mach-O it decides where
	// zero storage goes: external globals land in __DATA,__common, which
	// costs real time at first touch for huge arrays; internal ones get
	// proper .zerofill __DATA,__bss, same as static C.
	LLVMSetLinkage(global, LLVMInternalLinkage);
	LLVMSetAlignment(global, type_explicit_align(c, g_type));

	// `const x = ...` at file scope: the value never changes, so say so.
	// This lets the optimizer fold loads and keep the global in registers.
	if (n->data.var_decl.is_const && !n->data.var_decl.is_orbit && !needs_runtime_init &&
        !wky_contains_managed(c,n->data_type,1))
		LLVMSetGlobalConstant(global, 1);

	// Register so function bodies resolve the name to this storage.
	scope_push(c, n->data.var_decl.name, global, g_type, n);
	if (n->data.var_decl.needs_stack_identity) {
		Type ref_ast = {.kind = TYPE_REF};
		LLVMTypeRef ref_ll = get_llvm_type(c, &ref_ast);
		size_t id_len = strlen(n->data.var_decl.name) + sizeof("__wky_stack_id.");
		char *id_name = arena_alloc(c->arena, id_len);
		snprintf(id_name, id_len, "__wky_stack_id.%s", n->data.var_decl.name);
		LLVMValueRef id = LLVMAddGlobal(c->module, ref_ll, id_name);
		LLVMSetInitializer(id, LLVMConstNull(ref_ll));
		LLVMSetLinkage(id, LLVMInternalLinkage);
		c->scope_stack->stack_identity = id;
	}

	if (needs_runtime_init) {
		PendingGlobalInit *p = arena_alloc(c->arena, sizeof(PendingGlobalInit));
		p->decl = n;
		p->global = global;
		p->g_type = g_type;
		p->next = *pending;
		*pending = p;
	}
}

// Emit wky_globals_init after all user functions exist, so initializers may
// call any of them. Declaration order is preserved by walking the pending
// list back to front.
static void emit_runtime_global_inits(StillCompiler *c,
									  PendingGlobalInit *pending,
									  LLVMValueRef *init_fn,
									  LLVMTypeRef *init_fn_type) {
	if (!pending)
		return;

	// Reverse into source order.
	PendingGlobalInit *rev = NULL;
	for (PendingGlobalInit *p = pending; p; p = p->next) {
		PendingGlobalInit *cell =
			arena_alloc(c->arena, sizeof(PendingGlobalInit));
		*cell = *p;
		cell->next = rev;
		rev = cell;
	}

	*init_fn_type = LLVMFunctionType(LLVMVoidTypeInContext(c->context), NULL,
									 0, 0);
	*init_fn = LLVMAddFunction(c->module, "wky_globals_init", *init_fn_type);
	LLVMSetLinkage(*init_fn,LLVMInternalLinkage);
	unsigned nw_id = LLVMGetEnumAttributeKindForName("nounwind", 8);
	LLVMAddAttributeAtIndex(*init_fn, LLVMAttributeFunctionIndex,
							LLVMCreateEnumAttribute(c->context, nw_id, 0));
	LLVMPositionBuilderAtEnd(c->builder,
							 wky_append_block(*init_fn, "entry"));

	LLVMValueRef saved_func = c->current_func;
	LLVMTypeRef saved_ret = c->current_ret_type;
	Type *saved_ret_node=c->current_ret_node_type;
	DeferFrame *saved_defers=c->defer_stack;
	c->current_func = *init_fn;
	c->current_ret_type = LLVMVoidTypeInContext(c->context);
	c->current_ret_node_type=arena_alloc(c->arena,sizeof(Type));
	c->current_ret_node_type->kind=TYPE_VOID;
	c->defer_stack=NULL;

	for (PendingGlobalInit *p = rev; p; p = p->next) {
		ASTNode *n = p->decl;
		LLVMValueRef val = codegen_expr(c, n->data.var_decl.init);
		val = coerce_value(c, val, n->data.var_decl.init->data_type,
						   p->g_type, n->data_type);
		LLVMValueRef store = LLVMBuildStore(c->builder, val, p->global);
		attach_tbaa(c, store, p->g_type);
	}

	if (!LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(c->builder)))
		LLVMBuildRetVoid(c->builder);

	c->current_func = saved_func;
	c->current_ret_type = saved_ret;
	c->current_ret_node_type=saved_ret_node;
	c->defer_stack=saved_defers;
}

unsigned wky_struct_alignment(StillCompiler *c, StructDef *structure) {
    unsigned align = LLVMABIAlignmentOfType(c->target_data, structure->type);
    unsigned explicit_align = (unsigned)structure->declaration->data.struct_decl.align_bytes;
    return explicit_align > align ? explicit_align : align;
}

static unsigned field_alignment(StillCompiler *c, ASTNode *root, Type *ft, LLVMTypeRef ll, int packed) {
    if (packed) return 1u;
    unsigned align = LLVMABIAlignmentOfType(c->target_data, ll);
    ft = wky_resolve_type(c, ft);
    while (ft && ft->kind == TYPE_ARRAY) ft = wky_resolve_type(c, ft->inner);
    if (ft && ft->kind == TYPE_STRUCT && ft->name) {
        for (ASTNode *dep = root->next; dep; dep = dep->next)
            if (dep->type == NODE_STRUCT_DECL && !strcmp(dep->data.struct_decl.name, ft->name) &&
                (unsigned)dep->data.struct_decl.align_bytes > align)
                align = (unsigned)dep->data.struct_decl.align_bytes;
    }
    return align;
}

static void emit_struct_body(StillCompiler *c, ASTNode *root, ASTNode *scanner) {
    if (scanner->type != NODE_STRUCT_DECL || scanner->data.struct_decl.is_opaque)
        return;
    LLVMTypeRef struct_t = LLVMGetTypeByName(c->module, scanner->data.struct_decl.name);
    if (!struct_t || !LLVMIsOpaqueStruct(struct_t)) return;
    int field_count = 0;
    for (ASTNode *f = scanner->data.struct_decl.fields; f; f = f->next) field_count++;
    LLVMTypeRef *field_types = arena_alloc(c->arena, sizeof(LLVMTypeRef) * (field_count ? field_count : 1));
    unsigned *llvm_indices = NULL;
    int idx = 0;
    for (ASTNode *f = scanner->data.struct_decl.fields; f; f = f->next) {
        Type *ft = wky_resolve_type(c, f->data_type);
        while (ft && ft->kind == TYPE_ARRAY) ft = wky_resolve_type(c, ft->inner);
        if (ft && ft->kind == TYPE_STRUCT && ft->name) {
            for (ASTNode *dep = root->next; dep; dep = dep->next)
                if (dep->type == NODE_STRUCT_DECL && !strcmp(dep->data.struct_decl.name, ft->name))
                    emit_struct_body(c, root, dep);
        }
        field_types[idx++] = get_llvm_type(c, f->data_type);
    }
    int is_packed = scanner->data.struct_decl.is_packed;
    int align_bytes = scanner->data.struct_decl.align_bytes;
    if (scanner->data.struct_decl.is_c_union) {
        uint64_t max_size = 0;
        unsigned max_align = 1u;
        int fi = 0;
        llvm_indices = arena_alloc(c->arena, sizeof(unsigned) * (field_count ? field_count : 1));
        for (ASTNode *f = scanner->data.struct_decl.fields; f; f = f->next, ++fi) {
            uint64_t fs = LLVMABISizeOfType(c->target_data, field_types[fi]);
            unsigned fa = field_alignment(c, root, f->data_type, field_types[fi], is_packed);
            if (fs > max_size) max_size = fs;
            if (fa > max_align) max_align = fa;
            llvm_indices[fi] = 0;
        }
        if (align_bytes > (int)max_align) max_align = (unsigned)align_bytes;
        uint64_t total = max_size ? ((max_size + max_align - 1) / max_align) * max_align : 0;
        unsigned unit = max_align >= 8 ? 8u : max_align >= 4 ? 4u : max_align >= 2 ? 2u : 1u;
        LLVMTypeRef unit_ty = LLVMIntTypeInContext(c->context, unit * 8u);
        LLVMTypeRef backing = LLVMArrayType(unit_ty, (unsigned)(total / unit));
        LLVMStructSetBody(struct_t, &backing, 1, is_packed);
        if (max_align > LLVMABIAlignmentOfType(c->target_data, struct_t))
            scanner->data.struct_decl.align_bytes = (int)max_align;
    } else {
        LLVMTypeRef *elem_types = arena_alloc(c->arena, sizeof(LLVMTypeRef) * ((size_t)field_count * 2u + 2u));
        llvm_indices = arena_alloc(c->arena, sizeof(unsigned) * (field_count ? field_count : 1));
        unsigned max_align = 1u;
        int llvm_count = 0;
        uint64_t offset = 0;
        int fi = 0;
        for (ASTNode *f = scanner->data.struct_decl.fields; f; f = f->next, ++fi) {
            LLVMTypeRef ft_ll = field_types[fi];
            unsigned fa = field_alignment(c, root, f->data_type, ft_ll, is_packed);
            unsigned ll_align = is_packed ? 1u : LLVMABIAlignmentOfType(c->target_data, ft_ll);
            uint64_t aligned_off = fa > 1u ? ((offset + fa - 1u) / fa) * fa : offset;
            uint64_t ll_off = ll_align > 1u ? ((offset + ll_align - 1u) / ll_align) * ll_align : offset;
            if (!is_packed && aligned_off > ll_off) {
                elem_types[llvm_count++] = LLVMArrayType(LLVMInt8TypeInContext(c->context),
                                                         (unsigned)(aligned_off - offset));
                offset = aligned_off;
            } else {
                offset = ll_off;
            }
            llvm_indices[fi] = (unsigned)llvm_count;
            elem_types[llvm_count++] = ft_ll;
            offset += LLVMABISizeOfType(c->target_data, ft_ll);
            if (fa > max_align) max_align = fa;
        }
        if (align_bytes > (int)max_align) max_align = (unsigned)align_bytes;
        if (scanner->data.struct_decl.destructor)
            elem_types[llvm_count++] = LLVMInt8TypeInContext(c->context);
        if (max_align > 1u && !scanner->data.struct_decl.destructor) {
            LLVMTypeRef probe = LLVMStructTypeInContext(c->context, elem_types, (unsigned)llvm_count, is_packed);
            uint64_t natural = LLVMABISizeOfType(c->target_data, probe);
            uint64_t rem = natural % (uint64_t)max_align;
            if (rem != 0)
                elem_types[llvm_count++] = LLVMArrayType(LLVMInt8TypeInContext(c->context),
                                                         (unsigned)((uint64_t)max_align - rem));
        }
        LLVMStructSetBody(struct_t, elem_types, (unsigned)llvm_count, is_packed);
        if (max_align > LLVMABIAlignmentOfType(c->target_data, struct_t))
            scanner->data.struct_decl.align_bytes = (int)max_align;
    }
    register_struct(c, scanner, struct_t, llvm_indices);
}

static void register_global_hook(StillCompiler *c, const char *list, LLVMValueRef function) {
    LLVMTypeRef i32 = LLVMInt32TypeInContext(c->context);
    LLVMTypeRef pointer = LLVMPointerTypeInContext(c->context,0);
    LLVMValueRef items[] = {LLVMConstInt(i32,65535,0),function,LLVMConstNull(pointer)};
    LLVMValueRef entry = LLVMConstStructInContext(c->context,items,3,0);
    LLVMTypeRef type = LLVMTypeOf(entry);
    LLVMValueRef global = LLVMAddGlobal(c->module,LLVMArrayType(type,1),list);
    LLVMSetInitializer(global,LLVMConstArray(type,&entry,1));
    LLVMSetLinkage(global,LLVMAppendingLinkage);
}

static void register_enum_constructor(StillCompiler *c, LLVMValueRef fn, ASTNode *en,
                                     EnumVariant *variant, Type *type) {
	ASTNode *decl = arena_alloc(c->arena, sizeof(*decl));
	decl->type = NODE_FUNC_DECL;
	decl->line = en->line;
	decl->data.func.name = arena_strdup(c->arena, LLVMGetValueName(fn));
	decl->data.func.ret_type = type;
	decl->data.func.is_pure = decl->data.func.is_noalloc = 1;
	ASTNode **tail = &decl->data.func.args;
	for (int i=0; i<variant->payload_count; ++i) {
		ASTNode *arg = arena_alloc(c->arena, sizeof(*arg));
		arg->type = NODE_VAR_DECL;
		arg->data_type = variant->payload_types[i];
		char name[24]; snprintf(name,sizeof(name),"payload%d",i);
		arg->data.var_decl.name = arena_strdup(c->arena,name);
		*tail = arg; tail = &arg->next;
	}
	FunctionSignature *sig = arena_alloc(c->arena, sizeof(*sig));
	sig->function = fn; sig->declaration = decl;
	sig->next = c->function_signatures; c->function_signatures = sig;
	LLVMAddTargetDependentFunctionAttr(fn,"wky.pure","true");
	LLVMAddTargetDependentFunctionAttr(fn,"wky.noalloc","true");
}

static int has_type_parameter(Type *type) {
    return type && ((type->kind==TYPE_STRUCT && type->name && !strcmp(type->name,"T")) ||
        has_type_parameter(type->inner) || has_type_parameter(type->error));
}

static int reserved_symbol(const char *name) {
    return name && (!strncmp(name,"__wky_", sizeof("__wky_") - 1) || !strcmp(name,"wky_trap") ||
        !strcmp(name,"wky_main") || !strcmp(name,"wky_globals_init"));
}
static void emit_enum_constructors(StillCompiler *c, ASTNode *en) {
	const char *enum_name = en->data.enum_decl.name;
	Type *en_type = arena_alloc(c->arena,sizeof(*en_type));
	en_type->kind = TYPE_ENUM;
	en_type->name = (char *)enum_name;
	LLVMTypeRef llvm_en_type = get_llvm_type(c, en_type);

	for (EnumVariant *ev = en->data.enum_decl.variants; ev; ev = ev->next) {
		size_t length = strlen(enum_name) + strlen(ev->name) + 2;
		char *mangled = arena_alloc(c->arena, length);
		snprintf(mangled, length, "%s_%s", enum_name, ev->name);
        if (reserved_symbol(mangled) || reserved_symbol(ev->name)) {
            still_error(STILL_E_TYPE,en,"enum constructor name is reserved for compiler runtime symbols");
            exit(1);
        }

		LLVMTypeRef param_ts[16];
		for (int i = 0; i < ev->payload_count; i++) {
			param_ts[i] = get_llvm_type(c, ev->payload_types[i]);
		}
		LLVMTypeRef fn_t = LLVMFunctionType(llvm_en_type, param_ts, ev->payload_count, 0);

		// Emit qualified constructor: Shape_Circle
		LLVMValueRef fn = LLVMGetNamedFunction(c->module, mangled);
		if (!fn) {
			fn = LLVMAddFunction(c->module, mangled, fn_t);
			register_enum_constructor(c,fn,en,ev,en_type);
			LLVMSetLinkage(fn, LLVMInternalLinkage);
			unsigned ai_id = LLVMGetEnumAttributeKindForName("alwaysinline", 12);
			LLVMAddAttributeAtIndex(fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(c->context, ai_id, 0));

			LLVMBasicBlockRef prev_bb = LLVMGetInsertBlock(c->builder);
			LLVMBasicBlockRef entry = wky_append_block(fn, "entry");
			LLVMPositionBuilderAtEnd(c->builder, entry);

			LLVMValueRef alloca_s = LLVMBuildAlloca(c->builder, llvm_en_type, "enum_val");
			LLVMBuildStore(c->builder,LLVMConstNull(llvm_en_type),alloca_s);
			LLVMValueRef tag_ptr = LLVMBuildStructGEP2(c->builder, llvm_en_type, alloca_s, 0, "tag_ptr");
			LLVMBuildStore(c->builder, LLVMConstInt(LLVMInt64TypeInContext(c->context), (unsigned long long)ev->tag, 0), tag_ptr);

			if (ev->payload_count > 0) {
				LLVMValueRef payload_ptr = LLVMBuildStructGEP2(c->builder, llvm_en_type, alloca_s, 1, "payload_raw");
				LLVMTypeRef payload_struct_t = LLVMStructTypeInContext(c->context, param_ts, ev->payload_count, 0);
				LLVMValueRef typed_payload = LLVMBuildPointerCast(c->builder, payload_ptr,
					LLVMPointerType(payload_struct_t, 0), "typed_payload");
				for (int i = 0; i < ev->payload_count; i++) {
					LLVMValueRef param_val = LLVMGetParam(fn, i);
					LLVMValueRef fld_ptr = LLVMBuildStructGEP2(c->builder, payload_struct_t, typed_payload, i, "fld_ptr");
					LLVMBuildStore(c->builder, param_val, fld_ptr);
				}
			}

			LLVMValueRef res = LLVMBuildLoad2(c->builder, llvm_en_type, alloca_s, "res");
			LLVMBuildRet(c->builder, res);
			if (prev_bb)
				LLVMPositionBuilderAtEnd(c->builder, prev_bb);
		}

		// Also emit unqualified alias if not already defined
		LLVMValueRef bare_fn = LLVMGetNamedFunction(c->module, ev->name);
		if (!bare_fn) {
			bare_fn = LLVMAddFunction(c->module, ev->name, fn_t);
			register_enum_constructor(c,bare_fn,en,ev,en_type);
			LLVMSetLinkage(bare_fn, LLVMInternalLinkage);
			unsigned ai_id = LLVMGetEnumAttributeKindForName("alwaysinline", 12);
			LLVMAddAttributeAtIndex(bare_fn, LLVMAttributeFunctionIndex, LLVMCreateEnumAttribute(c->context, ai_id, 0));

			LLVMBasicBlockRef prev_bb = LLVMGetInsertBlock(c->builder);
			LLVMBasicBlockRef entry = wky_append_block(bare_fn, "entry");
			LLVMPositionBuilderAtEnd(c->builder, entry);

			LLVMValueRef alloca_s = LLVMBuildAlloca(c->builder, llvm_en_type, "enum_val");
			LLVMBuildStore(c->builder,LLVMConstNull(llvm_en_type),alloca_s);
			LLVMValueRef tag_ptr = LLVMBuildStructGEP2(c->builder, llvm_en_type, alloca_s, 0, "tag_ptr");
			LLVMBuildStore(c->builder, LLVMConstInt(LLVMInt64TypeInContext(c->context), (unsigned long long)ev->tag, 0), tag_ptr);

			if (ev->payload_count > 0) {
				LLVMValueRef payload_ptr = LLVMBuildStructGEP2(c->builder, llvm_en_type, alloca_s, 1, "payload_raw");
				LLVMTypeRef payload_struct_t = LLVMStructTypeInContext(c->context, param_ts, ev->payload_count, 0);
				LLVMValueRef typed_payload = LLVMBuildPointerCast(c->builder, payload_ptr,
					LLVMPointerType(payload_struct_t, 0), "typed_payload");
				for (int i = 0; i < ev->payload_count; i++) {
					LLVMValueRef param_val = LLVMGetParam(bare_fn, i);
					LLVMValueRef fld_ptr = LLVMBuildStructGEP2(c->builder, payload_struct_t, typed_payload, i, "fld_ptr");
					LLVMBuildStore(c->builder, param_val, fld_ptr);
				}
			}

			LLVMValueRef res = LLVMBuildLoad2(c->builder, llvm_en_type, alloca_s, "res");
			LLVMBuildRet(c->builder, res);
			if (prev_bb)
				LLVMPositionBuilderAtEnd(c->builder, prev_bb);
		}
	}
}

void still_compile(StillCompiler *c, ASTNode *root) {
	c->program_root = root; // comptime fn lookup
    ASTNode *cur = root->next;
    for (ASTNode *n=cur; n; n=n->next) {
        const char *name=n->type==NODE_FUNC_DECL ? n->data.func.name :
            n->type==NODE_EXTERN_FN ? n->data.extern_fn.name :
            n->type==NODE_VAR_DECL ? n->data.var_decl.name : NULL;
        if (reserved_symbol(name)) {
            still_error(STILL_E_TYPE,n,"name is reserved for compiler runtime symbols");
            exit(1);
        }
    }

	// Pass 1: Forward-declare named structs + register aliases. Aliases are
	// resolved lazily through resolve_alias_type, so we only need to track
	// the target Type* here.
	for (ASTNode *scanner = cur; scanner; scanner = scanner->next) {
		if (scanner->type == NODE_STRUCT_DECL) {
			if (!LLVMGetTypeByName(c->module, scanner->data.struct_decl.name))
				LLVMStructCreateNamed(c->context,
									  scanner->data.struct_decl.name);
		}
		if (scanner->type == NODE_ALIAS)
			register_alias(c, scanner->data.alias.name, scanner->data_type);
	}

	wky_validate_structs(c,root);
	// Pass 2: Define struct bodies + populate the field table in one go.
	for (ASTNode *scanner = cur; scanner; scanner = scanner->next) {
		if (scanner->type == NODE_STRUCT_DECL)
			emit_struct_body(c, root, scanner);
	}

	// Pass 2.5: Emit enum types and constructor functions
	for (ASTNode *scanner = cur; scanner; scanner = scanner->next) {
		if (scanner->type == NODE_ENUM_DECL) {
			emit_enum_constructors(c, scanner);
		}
	}

	// Function overloading: find bare names declared more than once so
	// those functions emit under mangled symbols and call sites resolve
	// by argument type. Runs before emission so codegen_func_decl sees it.
	collect_overloads(c, cur);
	collect_impl_methods(c, cur);
	// Pass 3: Globals first (function bodies may reference them), then
	// functions. Constant-initialized globals are done here; runtime-
	// initialized ones are queued and emitted after all functions exist so
	// their initializers can call any user function.
	LLVMValueRef globals_init_fn = NULL;
	LLVMTypeRef globals_init_type = NULL;
	PendingGlobalInit *pending_inits = NULL;

	for (ASTNode *scanner = cur; scanner; scanner = scanner->next) {
		if (scanner->type == NODE_VAR_DECL)
			codegen_global_decl(c, scanner, &pending_inits);
		else if (scanner->type == NODE_IMPL_BLOCK) {
			for (ASTNode *m = scanner->data.impl.methods; m; m = m->next) {
				if (m->type == NODE_VAR_DECL)
					codegen_global_decl(c, m, &pending_inits);
			}
		}
	}

	// Snapshot the file-level scope (globals) so coroutine bodies can
	// reference them without seeing the spawning function's locals.
	c->global_scope = c->scope_stack;

	// Generic detection (IDEAS 2.2): a fn whose return or param type
	// mentions `T` (a single-uppercase-letter "struct" type) is generic.
	// Such fns are registered here and instantiated per call site with a
	// mangled name -- no IR is emitted for the template itself.
	unsigned function_count=0;
	for (ASTNode *g=cur; g; g=g->next) {
		if (g->type==NODE_FUNC_DECL) ++function_count;
		if (g->type==NODE_IMPL_BLOCK)
			for (ASTNode *m=g->data.impl.methods; m; m=m->next) if (m->type==NODE_FUNC_DECL) ++function_count;
	}
	c->generic_fns=arena_alloc(c->arena,sizeof(ASTNode*)*(function_count ? function_count : 1));
	c->test_fns=arena_alloc(c->arena,sizeof(ASTNode*)*(function_count ? function_count : 1));
	for (ASTNode *g = cur; g; g = g->next) {
		if (g->type != NODE_FUNC_DECL)
			continue;
		int is_generic=has_type_parameter(g->data.func.ret_type);
		for (ASTNode *a=g->data.func.args; a && !is_generic; a=a->next)
			is_generic=has_type_parameter(a->data_type);
		if (is_generic)
			c->generic_fns[c->generic_fn_count++] = g;
	}

	ASTNode *first_declaration=cur;
	for (int pass=0; pass<2; ++pass) {
	c->declaration_phase=pass==0;
	cur=first_declaration;
	while (cur) {
		if (cur->type == NODE_EXTERN_FN) {
			if (pass) { cur=cur->next; continue; }
			if (!strncmp(cur->data.extern_fn.name, "__wky_mem_", sizeof("__wky_mem_") - 1) ||
				wky_contains_managed(c, cur->data.extern_fn.ret_type, 0)) {
				still_error(STILL_E_TYPE, cur, "extern declarations cannot expose managed representations");
				exit(1);
			}
			for (ASTNode *a = cur->data.extern_fn.args; a; a = a->next)
				if (wky_contains_managed(c, a->data_type, 0)) {
					still_error(STILL_E_TYPE, a, "extern parameters cannot expose managed representations");
					exit(1);
				}
            int c_abi = wky_validate_c_abi(c,cur);
			// Keep the Whisky signature for call checking. The ABI pass
			// replaces adapted declarations with their native bridges.
			LLVMTypeRef ret_t = LLVMInt32TypeInContext(c->context);
			if (cur->data.extern_fn.ret_type)
				ret_t = get_llvm_type(c, cur->data.extern_fn.ret_type);
			int argc = 0;
			for (ASTNode *a = cur->data.extern_fn.args; a; a = a->next)
				argc++;
			LLVMTypeRef *params =
				arena_alloc(c->arena, sizeof(LLVMTypeRef) * (argc > 0 ? argc : 1));
			int pi = 0;
			for (ASTNode *a = cur->data.extern_fn.args; a; a = a->next)
				params[pi++] = get_llvm_type(c, a->data_type);
			LLVMTypeRef fn_t =
				LLVMFunctionType(ret_t, params, (unsigned)argc,
								 (int)cur->data.extern_fn.is_variadic);
            LLVMValueRef existing = LLVMGetNamedFunction(c->module,cur->data.extern_fn.name);
            if (existing && (c_abi || wky_is_c_abi_import(existing))) {
                still_error(STILL_E_SCOPE,cur,"duplicate native function '%s'",cur->data.extern_fn.name);
                exit(1);
            }
			LLVMValueRef fn =
				LLVMAddFunction(c->module, cur->data.extern_fn.name, fn_t);
            if (c_abi) {
                LLVMAddTargetDependentFunctionAttr(fn,"wky.c_import","true");
                unsigned index = 0;
                for (ASTNode *arg = cur->data.extern_fn.args; arg; arg = arg->next) {
                    const char *name = arg->data.var_decl.name;
                    LLVMSetValueName2(LLVMGetParam(fn,index++),name,strlen(name));
                }
            }
			// A declared-but-never-called extern costs nothing; marking
			// nounwind lets the optimizer treat calls as leaf ops.
			const char *nw = "nounwind";
			LLVMAddAttributeAtIndex(fn, LLVMAttributeFunctionIndex,
									LLVMCreateEnumAttribute(
										c->context,
										LLVMGetEnumAttributeKindForName(
											nw, strlen(nw)),
										0));
			cur = cur->next;
			continue;
		}
		if (cur->type == NODE_FUNC_DECL) {
            if (!pass && cur->data.func.is_c_abi) wky_validate_c_abi(c,cur);
			// Generic fn: registered earlier, instantiated at call sites.
			int skip_generic = 0;
			for (int gi3 = 0; gi3 < c->generic_fn_count; gi3++)
				if (c->generic_fns[gi3] == cur)
					skip_generic = 1;
			if (skip_generic) {
				cur = cur->next;
				continue;
			}
			if (!c->declaration_phase && cur->data.func.is_test)
				c->test_fns[c->test_fn_count++] = cur;
			codegen_func_decl(c, cur, NULL);
		} else if (cur->type == NODE_IMPL_BLOCK) {
			for (ASTNode *method = cur->data.impl.methods; method;
				 method = method->next) {
				if (method->type == NODE_FUNC_DECL)
					codegen_func_decl(c, method, cur->data.impl.struct_name);
			}
		}
		cur = cur->next;
	}
	}
	c->declaration_phase=0;

	emit_runtime_global_inits(c, pending_inits, &globals_init_fn,
							  &globals_init_type);


	// Test mode: synthesize wky__run_all_tests() -- calls each @test fn
	// in order, prints PASS/FAIL, returns the failure count. @main then
	// calls the runner instead of user main; exit code is the failures.
	if (c->test_mode && c->test_fn_count > 0) {
		LLVMTypeRef i32_t = LLVMInt32TypeInContext(c->context);
		LLVMTypeRef i8ptr =
			LLVMPointerType(LLVMInt8TypeInContext(c->context), 0);
		LLVMTypeRef printf_t = LLVMFunctionType(
			i32_t, (LLVMTypeRef[]){i8ptr}, 1, 1);
		LLVMValueRef printf_fn = LLVMGetNamedFunction(c->module, "printf");
		if (!printf_fn)
			printf_fn = LLVMAddFunction(c->module, "printf", printf_t);

		LLVMTypeRef runner_t = LLVMFunctionType(i32_t, NULL, 0, 0);
		LLVMValueRef runner =
			LLVMAddFunction(c->module, "wky__run_all_tests", runner_t);
		LLVMBasicBlockRef rb = wky_append_block(runner, "entry");
		LLVMPositionBuilderAtEnd(c->builder, rb);

		for (int ti = 0; ti < c->test_fn_count; ti++) {
			ASTNode *tf = c->test_fns[ti];
			// The LLVM function name is what codegen_func_decl created;
			// find it by source name (methods are mangled, tests never are).
			LLVMValueRef tfn = LLVMGetNamedFunction(
				c->module, tf->data.func.name);
			if (!tfn || tf->data.func.is_ignored)
				continue;
			const char *nm = tf->data.func.name;
			LLVMBuildCall2(c->builder, LLVMGlobalGetValueType(tfn), tfn,
						   NULL, 0, "");
			char fmtbuf[64];
			snprintf(fmtbuf, sizeof(fmtbuf),
					 "PASS %s\n", nm);
			if (getenv("STILL_NO_PRINTF"))
				continue;
			// LLVMBuildGlobalStringPtr is the same path user string
			// literals take: it creates a properly-typed private constant
			// and folds to i8* without any manual GEP arithmetic.
			LLVMValueRef fmt_ptr =
				LLVMBuildGlobalStringPtr(c->builder, fmtbuf, "passmsg");
			LLVMBuildCall2(c->builder, printf_t, printf_fn,
						   (LLVMValueRef[]){fmt_ptr}, 1, "");
		}
		LLVMBuildRet(c->builder,
					 LLVMConstInt(LLVMInt32TypeInContext(c->context), 0, 0));
	}

	// If user `main` was renamed wky_main (any signature that isn't
	// exactly (i32 argc, ptr argv)), synthesize the real entry point:
	//   i32 @main(i32 argc, ptr argv) { return wky_main(); }
	LLVMValueRef renamed = LLVMGetNamedFunction(c->module, "wky_main");
	LLVMValueRef test_runner =
		c->test_mode ? LLVMGetNamedFunction(c->module,
											"wky__run_all_tests")
					 : NULL;
	int wrapper_handled_globals_init = 0;
	if (c->test_mode && test_runner && !renamed) {
		// Tests without a user main: entry calls the runner directly.
		LLVMTypeRef i32_t = LLVMInt32TypeInContext(c->context);
		LLVMTypeRef i8ptr =
			LLVMPointerType(LLVMInt8TypeInContext(c->context), 0);
		LLVMValueRef wrapper = LLVMAddFunction(
			c->module, "main",
			LLVMFunctionType(i32_t, (LLVMTypeRef[]){i32_t, i8ptr}, 2, 0));
		LLVMBasicBlockRef bb = wky_append_block(wrapper, "entry");
		LLVMPositionBuilderAtEnd(c->builder, bb);
		if (globals_init_fn) {
			LLVMBuildCall2(c->builder, globals_init_type, globals_init_fn,
						   NULL, 0, "");
			wrapper_handled_globals_init = 1;
		}
		LLVMBuildCall2(c->builder, LLVMGlobalGetValueType(test_runner),
					   test_runner, NULL, 0, "");
		if (c->uses_print) {
			LLVMValueRef flush_fn1 = declare_wky_runtime_fn(c, "__wky_flush");
			if (flush_fn1)
				LLVMBuildCall2(c->builder, LLVMGlobalGetValueType(flush_fn1), flush_fn1, NULL, 0, "");
		}
		LLVMBuildRet(c->builder,
					 LLVMConstInt(LLVMInt32TypeInContext(c->context), 0, 0));
	} else if (renamed) {
		LLVMTypeRef i32_t = LLVMInt32TypeInContext(c->context);
		LLVMTypeRef i8ptr =
			LLVMPointerType(LLVMInt8TypeInContext(c->context), 0);
		LLVMTypeRef params[] = {i32_t, i8ptr};
		LLVMTypeRef main_t = LLVMFunctionType(i32_t, params, 2, 0);
		LLVMValueRef wrapper = LLVMAddFunction(c->module, "main", main_t);
		LLVMBasicBlockRef bb = wky_append_block(wrapper, "entry");
		LLVMPositionBuilderAtEnd(c->builder, bb);
		// The globals-init injection below targets @main's entry; build the
		// call AFTER positioning so it lands inside this new block.
		if (globals_init_fn) {
			LLVMBuildCall2(c->builder, globals_init_type, globals_init_fn,
						   NULL, 0, "");
			wrapper_handled_globals_init = 1;
		}
		LLVMValueRef result;
		if (test_runner) {
			result = LLVMBuildCall2(c->builder, LLVMGlobalGetValueType(test_runner),
				test_runner, NULL, 0, "tests_result");
		} else {
			LLVMValueRef args[] = {LLVMGetParam(wrapper, 0), LLVMGetParam(wrapper, 1)};
			unsigned argc = LLVMCountParams(renamed);
			if (argc == 2 && c->main_argv_views) {
				LLVMTypeRef i64_t = LLVMInt64TypeInContext(c->context);
				LLVMTypeRef view_t = LLVMStructTypeInContext(c->context, (LLVMTypeRef[]){i8ptr, i64_t}, 2, 0);
				LLVMValueRef count = LLVMBuildZExt(c->builder, args[0], i64_t, "argc64");
				LLVMValueRef views = LLVMBuildArrayAlloca(c->builder, view_t, count, "argv_views");
				LLVMBasicBlockRef start = LLVMGetInsertBlock(c->builder);
				LLVMBasicBlockRef loop = wky_append_block(wrapper, "argv_loop");
				LLVMBasicBlockRef body = wky_append_block(wrapper, "argv_body");
				LLVMBasicBlockRef done = wky_append_block(wrapper, "argv_done");
				LLVMBuildBr(c->builder, loop);
				LLVMPositionBuilderAtEnd(c->builder, loop);
				LLVMValueRef idx = LLVMBuildPhi(c->builder, i64_t, "argv_i");
				LLVMValueRef zero = LLVMConstNull(i64_t);
				LLVMAddIncoming(idx, &zero, &start, 1);
				LLVMBuildCondBr(c->builder, LLVMBuildICmp(c->builder, LLVMIntULT, idx, count, "argv_more"), body, done);
				LLVMPositionBuilderAtEnd(c->builder, body);
				LLVMValueRef slot = LLVMBuildGEP2(c->builder, i8ptr, args[1], &idx, 1, "arg_slot");
				LLVMValueRef str = LLVMBuildLoad2(c->builder, i8ptr, slot, "arg");
				LLVMValueRef lenfn = LLVMGetNamedFunction(c->module, "strlen");
				if (!lenfn) lenfn = LLVMAddFunction(c->module, "strlen", LLVMFunctionType(i64_t, &i8ptr, 1, 0));
				LLVMValueRef len = LLVMBuildCall2(c->builder, LLVMGlobalGetValueType(lenfn), lenfn, &str, 1, "arg_len");
				LLVMValueRef view = LLVMBuildInsertValue(c->builder, LLVMGetUndef(view_t), str, 0, "arg_data");
				view = LLVMBuildInsertValue(c->builder, view, len, 1, "arg_view");
				LLVMValueRef dest = LLVMBuildGEP2(c->builder, view_t, views, &idx, 1, "view_slot");
				LLVMBuildStore(c->builder, view, dest);
				LLVMValueRef next = LLVMBuildAdd(c->builder, idx, LLVMConstInt(i64_t, 1, 0), "argv_next");
				LLVMBuildBr(c->builder, loop);
				LLVMAddIncoming(idx, &next, &body, 1);
				LLVMPositionBuilderAtEnd(c->builder, done);
				args[1] = views;
			}
			result = LLVMBuildCall2(c->builder, LLVMGlobalGetValueType(renamed), renamed, args, argc, "");
		}
		if (c->uses_print) {
			LLVMValueRef flush_fn2 = declare_wky_runtime_fn(c, "__wky_flush");
			if (flush_fn2)
				LLVMBuildCall2(c->builder, LLVMGlobalGetValueType(flush_fn2), flush_fn2, NULL, 0, "");
		}
		LLVMBuildRet(c->builder, LLVMGetTypeKind(LLVMTypeOf(result)) == LLVMVoidTypeKind ? LLVMConstNull(i32_t) : coerce_value(c, result, c->main_ret_ast, i32_t, NULL));
	}

	// Capture OS argc/argv for std.process.arg_count/arg_at. If a user
	// main has the (i32, ptr) shape its params ARE the entry's; otherwise
	// the synthesized wrapper receives them. Either way the values live in
	// @main's first two params (or don't exist -> globals stay null and
	// arg_count() returns 0).
	{
		LLVMValueRef main_fn = LLVMGetNamedFunction(c->module, "main");
		if (main_fn && LLVMCountBasicBlocks(main_fn) && LLVMCountParams(main_fn) >= 2) {
			LLVMTypeRef i32_t = LLVMInt32TypeInContext(c->context);
			LLVMTypeRef i8t =
				LLVMInt8TypeInContext(c->context);
			LLVMValueRef argc_g = LLVMGetNamedGlobal(c->module,
													 "__wky_argc");
			if (!argc_g) {
				argc_g = LLVMAddGlobal(c->module, i32_t, "__wky_argc");
				LLVMSetInitializer(argc_g, LLVMConstNull(i32_t));
				LLVMSetLinkage(argc_g, LLVMPrivateLinkage);
			}
			LLVMValueRef argv_g = LLVMGetNamedGlobal(c->module,
													 "__wky_argv");
			if (!argv_g) {
				argv_g = LLVMAddGlobal(
					c->module, LLVMPointerType(LLVMPointerType(i8t, 0), 0),
					"__wky_argv");
				LLVMSetInitializer(
					argv_g,
					LLVMConstNull(LLVMPointerType(
						LLVMPointerType(i8t, 0), 0)));
				LLVMSetLinkage(argv_g, LLVMPrivateLinkage);
			}
			LLVMBasicBlockRef entry = LLVMGetEntryBasicBlock(main_fn);
			LLVMBuilderRef tmp = LLVMCreateBuilderInContext(c->context);
			LLVMValueRef first = LLVMGetFirstInstruction(entry);
			if (first)
				LLVMPositionBuilderBefore(tmp, first);
			else
				LLVMPositionBuilderAtEnd(tmp, entry);
			LLVMBuildStore(tmp, LLVMGetParam(main_fn, 0), argc_g);
			LLVMBuildStore(tmp, LLVMGetParam(main_fn, 1), argv_g);
			LLVMDisposeBuilder(tmp);
		}
	}

	// Inject a call to wky_globals_init at the top of main() so runtime-
	// initialized globals are ready before any user code runs. Constant-
	// initialized globals need no call at all. (Skipped when the synthesized
	// wky_main wrapper already emitted the call -- it would run twice.)
	if (globals_init_fn && !wrapper_handled_globals_init) {
		LLVMValueRef main_fn = LLVMGetNamedFunction(c->module, "main");
		if (main_fn && LLVMCountBasicBlocks(main_fn)) {
			LLVMBasicBlockRef entry = LLVMGetEntryBasicBlock(main_fn);
			LLVMBuilderRef tmp = LLVMCreateBuilderInContext(c->context);
			LLVMValueRef first = LLVMGetFirstInstruction(entry);
			if (first)
				LLVMPositionBuilderBefore(tmp, first);
			else
				LLVMPositionBuilderAtEnd(tmp, entry);
			LLVMBuildCall2(tmp, globals_init_type, globals_init_fn, NULL, 0,
						   "");
			LLVMDisposeBuilder(tmp);
		} else register_global_hook(c,"llvm.global_ctors",globals_init_fn);
	}

	int owned_globals=0;
	for (Scope *s=c->global_scope; s; s=s->next)
		if (s->stack_identity || (s->node && (wky_contains_managed(c,s->node->data_type,1) ||
		    (s->node->data_type && s->node->data_type->kind==TYPE_HANDLE)))) owned_globals=1;
	if (owned_globals) {
		LLVMBasicBlockRef saved_block=LLVMGetInsertBlock(c->builder);
		LLVMValueRef saved_func=c->current_func;
		LLVMTypeRef cleanup_type=LLVMFunctionType(LLVMVoidTypeInContext(c->context),NULL,0,0);
		LLVMValueRef cleanup=LLVMAddFunction(c->module,"__wky_globals_drop",cleanup_type);
		LLVMSetLinkage(cleanup,LLVMInternalLinkage); c->current_func=cleanup;
		LLVMPositionBuilderAtEnd(c->builder,wky_append_block(cleanup,"entry"));
		for (Scope *s=c->global_scope; s; s=s->next) {
			if (s->stack_identity) wky_memory_cleanup(c,s->stack_identity,0);
			if (s->node && (wky_contains_managed(c,s->node->data_type,1) ||
			    (s->node->data_type && s->node->data_type->kind==TYPE_HANDLE)))
				wky_memory_cleanup_value(c,s->val,s->node->data_type);
		}
		LLVMBuildRetVoid(c->builder); c->current_func=saved_func;
		LLVMPositionBuilderAtEnd(c->builder,saved_block);
		LLVMValueRef entry_fn=LLVMGetNamedFunction(c->module,"main");
		if (entry_fn && LLVMCountBasicBlocks(entry_fn)) {
			LLVMTypeRef pointer=LLVMPointerTypeInContext(c->context,0);
			LLVMTypeRef atexit_type=LLVMFunctionType(LLVMInt32TypeInContext(c->context),&pointer,1,0);
			LLVMValueRef atexit_fn=LLVMGetNamedFunction(c->module,"atexit");
			if (!atexit_fn) atexit_fn=LLVMAddFunction(c->module,"atexit",atexit_type);
			LLVMBuilderRef entry_builder=LLVMCreateBuilderInContext(c->context);
			LLVMPositionBuilderBefore(entry_builder,LLVMGetFirstInstruction(LLVMGetEntryBasicBlock(entry_fn)));
			LLVMBuildCall2(entry_builder,atexit_type,atexit_fn,&cleanup,1,"register_global_cleanup");
			LLVMDisposeBuilder(entry_builder);
		} else register_global_hook(c,"llvm.global_dtors",cleanup);
	}
	if (c->uses_memory && !c->runtime_external) {
		LLVMMemoryBufferRef memory = LLVMCreateMemoryBufferWithMemoryRange(
			(const char *)(c->memory_metrics ? wky_memory_metrics_bc : wky_memory_bc),
			c->memory_metrics ? wky_memory_metrics_bc_len : wky_memory_bc_len, "wky_memory", 0);
		LLVMModuleRef runtime = NULL;
		if (LLVMParseBitcodeInContext2(c->context, memory, &runtime)) {
			still_diag_error_at(STILL_E_SEMANTIC, c->source_filename, NULL, 0,
				"could not link the managed-memory runtime");
			exit(1);
		}
		wky_match_linked_module_target(c,runtime);
		if (LLVMLinkModules2(c->module,runtime)) {
			still_diag_error_at(STILL_E_SEMANTIC,c->source_filename,NULL,0,"could not link the managed-memory runtime");
			exit(1);
		}
		LLVMDisposeMemoryBuffer(memory);
	}
	if (c->uses_print && !c->runtime_external) {
		LLVMMemoryBufferRef rt_mem = LLVMCreateMemoryBufferWithMemoryRange(
			(const char *)wky_runtime_bc, wky_runtime_bc_len, "wky_runtime", 0);
		LLVMModuleRef rt_mod = NULL;
		if (!LLVMParseBitcodeInContext2(c->context, rt_mem, &rt_mod)) {
			wky_match_linked_module_target(c,rt_mod);
			LLVMLinkModules2(c->module, rt_mod);
		}
        LLVMDisposeMemoryBuffer(rt_mem);
    }
    /* Reserved compiler helpers have no external callers. Internal linkage
     * enables specialization and removes unused runtime entry points while
     * public source functions retain their ABI. */
    for (LLVMValueRef fn=LLVMGetFirstFunction(c->module); fn; fn=LLVMGetNextFunction(fn)) {
        if (LLVMCountBasicBlocks(fn) && !strncmp(LLVMGetValueName(fn),"__wky_", sizeof("__wky_") - 1) &&
            !LLVMGetStringAttributeAtIndex(fn,LLVMAttributeFunctionIndex,"wky.source", sizeof("wky.source") - 1))
            LLVMSetLinkage(fn,LLVMInternalLinkage);
    }
}
