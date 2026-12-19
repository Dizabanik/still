#include "backend/internal.h"

static int kind_is_signed_int(TypeKind k);

// Returns 1 if integer types are signed, 0 otherwise (including for floats,
// which carry their own sign via IEEE semantics and don't need a separate
// is_signed flag for div purposes).
static int kind_is_signed_int(TypeKind k) {
	switch (k) {
	case TYPE_I8:
	case TYPE_I16:
	case TYPE_I32:
	case TYPE_I64:
		return 1;
	default:
		return 0;
	}
}

int type_is_signed(StillCompiler *c, Type *t) {
	if (!t)
		return 0;
	// Inside an instantiated generic, sign comes from the concrete type.
	if (c->generic_instantiating && t->kind == TYPE_STRUCT && t->name) {
		for (int gi = 0; gi < c->generic_param_count; gi++) {
			if (strcmp(c->generic_param_names[gi], t->name) == 0)
				return type_is_signed(c, c->generic_param_types[gi]);
		}
	}
	return kind_is_signed_int(wky_resolve_type(c, t)->kind);
}

ASTNode *find_enum_decl(StillCompiler *c, const char *name) {
	if (!name || !c || !c->program_root)
		return NULL;
	for (ASTNode *s = c->program_root->next; s; s = s->next) {
		if (s->type == NODE_ENUM_DECL && s->data.enum_decl.name &&
			strcmp(s->data.enum_decl.name, name) == 0)
			return s;
	}
	for (ASTNode *s=c->builtin_tagged_types; s; s=s->next)
		if (!strcmp(s->data.enum_decl.name,name)) return s;
	return NULL;
}

EnumVariant *find_enum_variant(ASTNode *enum_decl, const char *variant_name) {
	if (!enum_decl || !variant_name)
		return NULL;
	for (EnumVariant *v = enum_decl->data.enum_decl.variants; v; v = v->next) {
		if (strcmp(v->name, variant_name) == 0)
			return v;
	}
	return NULL;
}

int get_enum_max_payload_words(StillCompiler *c, const char *name) {
	ASTNode *en = find_enum_decl(c, name);
	if (!en)
		return 1;
	uint64_t max_bytes = 0;
	for (EnumVariant *v = en->data.enum_decl.variants; v; v = v->next) {
		LLVMTypeRef fields[16];
		for (int i = 0; i < v->payload_count; i++) {
			Type *pt = v->payload_types[i];
			fields[i] = get_llvm_type(c, pt);
			if (!LLVMTypeIsSized(fields[i])) {
				still_error(STILL_E_TYPE, en, "enum payload must have a finite, known layout");
				exit(1);
			}
		}
		LLVMTypeRef payload = LLVMStructTypeInContext(c->context, fields, v->payload_count, 0);
		uint64_t bytes = LLVMABISizeOfType(c->target_data, payload);
		if (bytes > max_bytes) max_bytes = bytes;
	}
	if (max_bytes > (uint64_t)INT32_MAX * 8) {
		still_error(STILL_E_TYPE, en, "enum payload layout is too large");
		exit(1);
	}
	return max_bytes ? (int)((max_bytes + 7) / 8) : 1;
}

// Map a Type* to an LLVMTypeRef. Sets t->is_signed as a side effect for
// integer kinds (so callers can read sign without re-checking the kind).
LLVMTypeRef get_llvm_type(StillCompiler *c, Type *t) {
	if (!t)
		return LLVMInt32TypeInContext(c->context);
	Type *resolved = wky_resolve_type(c, t);
	if (resolved != t) {
		// Generic ASTs are reused by later specializations. Never overwrite T
		// with the first instance's concrete type.
		if (c->generic_instantiating) return get_llvm_type(c,resolved);
		*t = *resolved;
	}
    if ((t->kind == TYPE_SLICE ||
		 t->kind == TYPE_PTR || t->kind == TYPE_AMP) && !t->borrowed && wky_contains_managed(c, t->inner, 1)) {
		still_diag_error_at(STILL_E_TYPE, c->source_filename, NULL, 0,
			"owners cannot be embedded in unmanaged storage");
		exit(1);
	}

	switch (t->kind) {
    case TYPE_CALLBACK:
        if (!wky_validate_c_callback(c,t)) {
            still_diag_error_at(STILL_E_TYPE,c->source_filename,NULL,c->source_line,
                               "callback signatures require C scalars, C pointers, callbacks or complete @c_layout records");
            exit(1);
        }
        return LLVMPointerTypeInContext(c->context,0);
    case TYPE_INTERFACE_VIEW:
    case TYPE_INTERFACE_BOX: {
        Type descriptor = {.kind = TYPE_REF};
        LLVMTypeRef fields[] = {get_llvm_type(c,&descriptor), LLVMPointerTypeInContext(c->context,0)};
        return LLVMStructTypeInContext(c->context,fields,2,0);
    }
	case TYPE_OWNER:
	case TYPE_REF:
	case TYPE_HANDLE:
	case TYPE_RESOURCE:
	case TYPE_ARENA: {
		LLVMTypeRef i64 = LLVMInt64TypeInContext(c->context);
		LLVMTypeRef fields[] = {LLVMPointerTypeInContext(c->context, 0), i64, i64, i64};
		return LLVMStructTypeInContext(c->context, fields, 4, 0);
	}
	case TYPE_VOID:
		t->is_signed = 0;
		return LLVMVoidTypeInContext(c->context);
	case TYPE_BOOL:
		t->is_signed = 0;
		return LLVMInt1TypeInContext(c->context);
	case TYPE_CHAR:
		t->is_signed = 0;
		return LLVMInt8TypeInContext(c->context);
	case TYPE_I8:
	case TYPE_U8:
		t->is_signed = kind_is_signed_int(t->kind);
		return LLVMInt8TypeInContext(c->context);
	case TYPE_I16:
	case TYPE_U16:
		t->is_signed = kind_is_signed_int(t->kind);
		return LLVMInt16TypeInContext(c->context);
	case TYPE_I32:
	case TYPE_U32:
		t->is_signed = kind_is_signed_int(t->kind);
		return LLVMInt32TypeInContext(c->context);
	case TYPE_I64:
	case TYPE_U64:
		t->is_signed = kind_is_signed_int(t->kind);
		return LLVMInt64TypeInContext(c->context);
	case TYPE_F16:
		t->is_signed = 1; // IEEE float, signed-ness per op
		return LLVMHalfTypeInContext(c->context);
	case TYPE_BF16:
		t->is_signed = 1;
		return LLVMBFloatTypeInContext(c->context);
	case TYPE_F32:
		t->is_signed = 1; // IEEE float, signed-ness per op
		return LLVMFloatTypeInContext(c->context);
	case TYPE_F64:
		t->is_signed = 1;
		return LLVMDoubleTypeInContext(c->context);

	case TYPE_PTR: {
		t->is_signed = 0;
		// LLVM pointers are opaque. Preserve the source pointee for operations
		// that require a complete layout, such as a load or pointer arithmetic.
		return LLVMPointerTypeInContext(c->context,0);
	}

	case TYPE_AMP: {
		// `&x` produces a pointer to the pointee's value type, same as TYPE_PTR
		// in Whisky's memory model.
		LLVMTypeRef inner = t->inner ? get_llvm_type(c, t->inner)
									 : LLVMInt8TypeInContext(c->context);
		t->is_signed = 0;
		return LLVMPointerType(inner, 0);
	}

	case TYPE_ARRAY: {
		LLVMTypeRef elem = get_llvm_type(c, t->inner);
		t->is_signed = 0;
		return LLVMArrayType(elem, (unsigned)t->array_len);
	}

	case TYPE_SET: {
		// Fixed representation: { i32* buf, i64 len, i64 cap }.
		// Note: only i32 elements are supported (matching the rest of the
		// codebase's set literal codegen). Generic set<T> would need a
		// different shape.
		LLVMTypeRef elems[] = {
			LLVMPointerType(LLVMInt32TypeInContext(c->context), 0),
			LLVMInt64TypeInContext(c->context),
			LLVMInt64TypeInContext(c->context)};
		t->is_signed = 0;
		return LLVMStructTypeInContext(c->context, elems, 3, 0);
	}

	case TYPE_CHAN:
		// chan<T> is a buffered ring: { T* buf, i64 cap, i64 head,
		// i64 count, i64 mask }. `cap` is the user-visible capacity (the
		// blocking threshold), `head` is a monotonic counter, and `mask`
		// is alloc-1 where alloc is the power-of-two slot count actually
		// allocated (>= cap) -- indexing is head & mask, never urem.
		// Single-threaded cooperative semantics -- blocking ops yield via
		// coro suspends, so no atomics or locks exist in the generated
		// code.
		t->is_signed = 0;
		{
			LLVMTypeRef elem = t->inner ? get_llvm_type(c, t->inner)
										: LLVMInt8TypeInContext(c->context);
			LLVMTypeRef i64t = LLVMInt64TypeInContext(c->context);
			(void)elem;
			Type buffer={.kind=TYPE_OWNER,.inner=t->inner};
			LLVMTypeRef fields[] = {get_llvm_type(c,&buffer), i64t, i64t,
								i64t, i64t,LLVMInt1TypeInContext(c->context)};
			return LLVMStructTypeInContext(c->context, fields, 6, 0);
		}

	case TYPE_SLICE:
		// []T is a fat pointer { T* data, i64 len }: a view with no
		// ownership and no capacity. Passed by value like a C struct;
		// bounds-checked on index by default.
		t->is_signed = 0;
		{
			LLVMTypeRef elem = t->inner ? get_llvm_type(c, t->inner)
										: LLVMInt8TypeInContext(c->context);
			LLVMTypeRef fields[] = {LLVMPointerType(elem, 0),
									LLVMInt64TypeInContext(c->context)};
			LLVMTypeRef st = LLVMStructTypeInContext(c->context, fields, 2, 0);
			return st;
		}

	case TYPE_STRUCT: {
		// Generic instantiation (IDEAS 2.2): a bare type-param reference
		// resolves through the active instantiation map.
		if (c->generic_instantiating && t->name) {
			for (int gi = 0; gi < c->generic_param_count; gi++) {
				if (strcmp(c->generic_param_names[gi], t->name) == 0)
					return get_llvm_type(c, c->generic_param_types[gi]);
			}
		}
		// Follow alias chains first: `alias Bar = Foo` means a value of
		// declared type Bar is laid out exactly like Foo.
		Type *alias_target = resolve_alias_type(c, t->name);
		if (alias_target)
			return get_llvm_type(c, alias_target);

		// Already-declared struct in the module -> reuse.
		LLVMTypeRef struct_t = LLVMGetTypeByName(c->module, t->name);
		if (struct_t && LLVMIsOpaqueStruct(struct_t)) {
			for (ASTNode *node = c->program_root->next; node; node = node->next) {
				if (node->type == NODE_STRUCT_DECL && node->data.struct_decl.is_opaque &&
				    !strcmp(node->data.struct_decl.name,t->name)) {
					still_diag_error_at(STILL_E_TYPE,c->source_filename,NULL,c->source_line,
					                   "opaque C struct '%s' requires a pointer",t->name);
					exit(1);
				}
			}
		}
		if (struct_t)
			return struct_t;

		// Forward reference or typo: create a named opaque placeholder so
		// the verifier can still produce a precise diagnostic. (Previously
		// this branch silently succeeded with a phantom struct, which made
		// typos turn into segfaults at runtime.)
		return LLVMStructCreateNamed(c->context, t->name);
	}

	case TYPE_ALIAS: {
		// Resolve via registry; fall back to opaque placeholder on miss.
		Type *alias_target = resolve_alias_type(c, t->name);
		if (alias_target)
			return get_llvm_type(c, alias_target);
		return LLVMInt32TypeInContext(c->context);
	}

	case TYPE_OPTION: case TYPE_RESULT:
		t=wky_concrete_type(c,t);
		wky_tagged_decl(c,t);
		// fall through to the same tagged-union ABI as user enums
	case TYPE_ENUM: {
		if (!t->name)
			return LLVMInt64TypeInContext(c->context);
		size_t name_size=strlen(t->name)+6;
		char *enum_struct_name=arena_alloc(c->arena,name_size);
		snprintf(enum_struct_name,name_size,"enum.%s",t->name);
		LLVMTypeRef enum_t = LLVMGetTypeByName(c->module, enum_struct_name);
		if (enum_t)
			return enum_t;
		enum_t = LLVMStructCreateNamed(c->context, enum_struct_name);
		int max_words = get_enum_max_payload_words(c, t->name);
		LLVMTypeRef fields[2];
		fields[0] = LLVMInt64TypeInContext(c->context); // tag
		fields[1] = LLVMArrayType(LLVMInt64TypeInContext(c->context), max_words > 0 ? max_words : 1);
		LLVMStructSetBody(enum_t, fields, 2, 0);
		return enum_t;
	}

	default:
		// An unknown TypeKind is a compiler bug -- refuse to silently
		// emit i32 (which previously caused miscompiles).
		still_diag_error_at(STILL_E_SEMANTIC, "<wky>", NULL, 0,
					   "unknown TypeKind %d in get_llvm_type", // internal
				  t->kind);
		exit(1);
	}
}
