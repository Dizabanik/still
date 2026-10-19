#include "backend/internal.h"

static StructDef *find_struct_def(StillCompiler *c, LLVMTypeRef struct_type);
static int promoted_one_hop(StillCompiler *c, LLVMTypeRef struct_type,
							const char *field, int *out_mid,
							int *out_field);
static int promoted_deep(StillCompiler *c, LLVMTypeRef struct_type,
						 const char *field, int *out_mid, int *out_field,
						 int depth);

// --- Type Registries ---
// Heads of singly-linked lists; both live on the StillCompiler struct so each
// compiler owns its own. Nodes are arena-allocated.
void register_alias(StillCompiler *c, const char *name, Type *target) {
	AliasDef *ad = arena_alloc(c->arena, sizeof(AliasDef));
	ad->name = arena_strdup(c->arena, name);
	ad->target = target;
	ad->next = c->alias_defs;
	c->alias_defs = ad;
}

Type *resolve_alias_type(StillCompiler *c, const char *name) {
	for (AliasDef *cur = c->alias_defs; cur; cur = cur->next) {
		if (strcmp(cur->name, name) == 0)
			return cur->target;
	}
	return NULL;
}

Type *wky_resolve_type(StillCompiler *c, Type *type) {
	if (!type) return NULL;
	Type *start = type;
	for (unsigned depth = 0; type && depth < 64; ++depth) {
		Type *next = NULL;
		if ((type->kind == TYPE_STRUCT || type->kind == TYPE_ALIAS) && type->name) {
			if (c->generic_instantiating) {
				for (int i = 0; i < c->generic_param_count; ++i)
					if (!strcmp(type->name, c->generic_param_names[i])) next = c->generic_param_types[i];
			}
			if (!next) next = resolve_alias_type(c, type->name);
		}
		if (!next) return type;
		type = next;
	}
	still_diag_error_at(STILL_E_TYPE, c->source_filename, NULL, 0,
		"cyclic or excessively deep type alias `%s`", start && start->name ? start->name : "?");
	exit(1);
}

Type *wky_concrete_type(StillCompiler *c, Type *type) {
	type=wky_resolve_type(c,type);
	if (!type) return type;
	Type *inner=wky_concrete_type(c,type->inner);
	Type *error=wky_concrete_type(c,type->error);
	if (inner==type->inner && error==type->error) return type;
	Type *result=arena_alloc(c->arena,sizeof(*result));
	*result=*type; result->inner=inner; result->error=error;
	return result;
}

// Register a struct by name and LLVMTypeRef. Populates the field table from
// the AST field list (so callers don't need a separate "fill" pass that can
// disagree with what `register_struct` already saw).
void register_struct(StillCompiler *c, const char *name, LLVMTypeRef type,
					 ASTNode *fields) {
	StructDef *sd = arena_alloc(c->arena, sizeof(StructDef));
	sd->name = arena_strdup(c->arena, name);
	sd->type = type;
	sd->field_count = 0;
	sd->next = c->struct_defs;
	c->struct_defs = sd;

	int idx = 0;
	for (ASTNode *f = fields; f && idx < 64; f = f->next) {
		sd->fields[idx].name = arena_strdup(c->arena, f->data.var_decl.name);
		sd->fields[idx].type = get_llvm_type(c, f->data_type);
		sd->fields[idx].ast_type = wky_concrete_type(c,f->data_type);
		sd->fields[idx].default_expr =
			f->data.var_decl.field_default;
		idx++;
	}
	sd->field_count = idx;
}

// Locate the StructDef whose LLVM type matches `struct_type` (pointer
// identity on LLVMTypeRef, since each named struct has a unique handle).
static StructDef *find_struct_def(StillCompiler *c, LLVMTypeRef struct_type) {
	for (StructDef *sd = c->struct_defs; sd; sd = sd->next) {
		if (sd->type == struct_type)
			return sd;
	}
	return NULL;
}

StructDef *find_struct_def_pub(StillCompiler *c, LLVMTypeRef struct_type) {
	return find_struct_def(c, struct_type);
}

// Struct-embedding promotion (IDEAS 3): ONE hop. When `field` names no
// direct field of `struct_type`, find the first direct embedded-struct
// field whose own surface declares it. *out_mid gets the embedded field's
// index, *out_field the member's index inside it. Direct fields always win
// (callers check first); shallowest embedded match wins (Go's depth rule).
static int promoted_one_hop(StillCompiler *c, LLVMTypeRef struct_type,
							const char *field, int *out_mid,
							int *out_field) {
	StructDef *sd = find_struct_def(c, struct_type);
	if (!sd)
		return 0;
	for (int i = 0; i < sd->field_count; i++) {
		if (LLVMGetTypeKind(sd->fields[i].type) != LLVMStructTypeKind)
			continue;
		StructDef *inner_sd = find_struct_def(c, sd->fields[i].type);
		if (!inner_sd)
			continue;
		for (int j = 0; j < inner_sd->field_count; j++) {
			if (strcmp(inner_sd->fields[j].name, field) == 0) {
				*out_mid = i;
				*out_field = j;
				return 1;
			}
		}
	}
	return 0;
}

// One hop at this level: direct surface of any direct embedded struct.
// Shallowest-first search over the whole embed tree. Returns the FIRST HOP
// (this level's embedded field index); the access site loops, re-resolving
// from the new container until the member is direct there.
static int promoted_deep(StillCompiler *c, LLVMTypeRef struct_type,
						 const char *field, int *out_mid, int *out_field,
						 int depth) {
	if (depth > 16)
		return 0;
	if (promoted_one_hop(c, struct_type, field, out_mid, out_field))
		return 1;
	StructDef *sd = find_struct_def(c, struct_type);
	if (!sd)
		return 0;
	for (int i = 0; i < sd->field_count; i++) {
		if (LLVMGetTypeKind(sd->fields[i].type) != LLVMStructTypeKind)
			continue;
		int m2, f2;
		if (promoted_deep(c, sd->fields[i].type, field, &m2, &f2,
						  depth + 1)) {
			*out_mid = i;
			*out_field = -1; // signal: descend, not done
			return 1;
		}
	}
	return 0;
}

int try_promoted_field(StillCompiler *c, LLVMTypeRef struct_type,
					   const char *field, int *out_mid, int *out_field) {
	return promoted_deep(c, struct_type, field, out_mid, out_field, 0);
}

// True when `struct_type` has a direct field named `field`. Promotion never
// shadows real members.
int has_direct_field(StillCompiler *c, LLVMTypeRef struct_type,
					 const char *field) {
	StructDef *sd = find_struct_def(c, struct_type);
	if (!sd)
		return 0;
	for (int i = 0; i < sd->field_count; i++) {
		if (strcmp(sd->fields[i].name, field) == 0)
			return 1;
		if (field && field[0] >= '0' && field[0] <= '9') {
			char alt[32];
			snprintf(alt, sizeof(alt), "_%s", field);
			if (strcmp(sd->fields[i].name, alt) == 0)
				return 1;
		}
	}
	if (field && field[0] >= '0' && field[0] <= '9') {
		int idx = atoi(field);
		if (idx >= 0 && idx < sd->field_count)
			return 1;
	}
	return 0;
}

// Name of the field at `index` in `struct_type`.
const char *sd_field_name(StillCompiler *c, LLVMTypeRef struct_type,
						  int index) {
	StructDef *sd = find_struct_def(c, struct_type);
	if (!sd || index < 0 || index >= sd->field_count)
		return "";
	return sd->fields[index].name;
}

// Resolve the struct type of an indexing base (`g[i]`): the parser stamps
// data_type on computed bases but leaves plain VAR_REFs to scope lookup.
Type *index_base_struct_type(StillCompiler *c, ASTNode *obj) {
	Type *bt = obj->data_type;
	if (!bt && obj->type == NODE_VAR_REF) {
		Scope *bs = scope_find(c, obj->data.var_ref.name);
		if (bs && bs->node)
			bt = bs->node->data_type;
	}
	if (bt && bt->kind == TYPE_STRUCT && bt->name && strlen(bt->name) > 1)
		return bt;
	return NULL;
}

int get_field_index(StillCompiler *c, LLVMTypeRef struct_type,
					const char *field_name) {
	StructDef *sd = find_struct_def(c, struct_type);
	if (!sd) {
		char *name = LLVMPrintTypeToString(struct_type);
		still_diag_error_at(STILL_E_SEMANTIC, "<wky>", NULL, 0,
					   "unknown struct type in get_field_index "
					   "(type=%s, field=%s)", // internal
					   name, field_name);
		LLVMDisposeMessage(name);
		exit(1);
	}
	for (int i = 0; i < sd->field_count; i++) {
		if (strcmp(sd->fields[i].name, field_name) == 0)
			return i;
		if (field_name && field_name[0] >= '0' && field_name[0] <= '9') {
			char alt[32];
			snprintf(alt, sizeof(alt), "_%s", field_name);
			if (strcmp(sd->fields[i].name, alt) == 0)
				return i;
		}
	}
	if (field_name && field_name[0] >= '0' && field_name[0] <= '9') {
		int idx = atoi(field_name);
		if (idx >= 0 && idx < sd->field_count)
			return idx;
	}
	still_diag_error_at(STILL_E_MEMBER, c->source_filename, NULL, 0,
				   "no field `%s` on struct", // internal
				   field_name);
	exit(1);
}

LLVMTypeRef get_field_type(StillCompiler *c, LLVMTypeRef struct_type,
						   const char *field_name) {
	StructDef *sd = find_struct_def(c, struct_type);
	if (!sd) {
		still_diag_error_at(STILL_E_SEMANTIC, "<wky>", NULL, 0,
					   "unknown struct type in get_field_type"); // internal
		exit(1);
	}
	for (int i = 0; i < sd->field_count; i++) {
		if (strcmp(sd->fields[i].name, field_name) == 0)
			return sd->fields[i].type;
		if (field_name && field_name[0] >= '0' && field_name[0] <= '9') {
			char alt[32];
			snprintf(alt, sizeof(alt), "_%s", field_name);
			if (strcmp(sd->fields[i].name, alt) == 0)
				return sd->fields[i].type;
		}
	}
	if (field_name && field_name[0] >= '0' && field_name[0] <= '9') {
		int idx = atoi(field_name);
		if (idx >= 0 && idx < sd->field_count)
			return sd->fields[idx].type;
	}
	still_diag_error_at(STILL_E_MEMBER, c->source_filename, NULL, 0,
				   "no field `%s` on struct", // internal
				   field_name);
	exit(1);
}
