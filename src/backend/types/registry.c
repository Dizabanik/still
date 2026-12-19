#include "backend/internal.h"

static StructDef *find_struct_def(StillCompiler *c, LLVMTypeRef struct_type);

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
	int args_changed=0;
	Type **arguments=type->arguments;
	for (int i=0; i<type->argument_count; ++i) {
		Type *resolved=wky_concrete_type(c,type->arguments[i]);
		if (resolved!=type->arguments[i]) {
			if (!args_changed) {
				arguments=arena_alloc(c->arena,(size_t)type->argument_count*sizeof(*arguments));
				memcpy(arguments,type->arguments,(size_t)type->argument_count*sizeof(*arguments));
				args_changed=1;
			}
			arguments[i]=resolved;
		}
	}
	if (inner==type->inner && error==type->error && !args_changed) return type;
	Type *result=arena_alloc(c->arena,sizeof(*result));
	*result=*type; result->inner=inner; result->error=error; result->arguments=arguments;
	return result;
}

// Register a struct by name and LLVMTypeRef. Populates the field table from
// the AST field list (so callers don't need a separate "fill" pass that can
// disagree with what `register_struct` already saw).
void register_struct(StillCompiler *c, ASTNode *declaration, LLVMTypeRef type, const unsigned *llvm_indices) {
    ASTNode *fields = declaration->data.struct_decl.fields;
	StructDef *sd = arena_alloc(c->arena, sizeof(StructDef));
	sd->name = declaration->data.struct_decl.name;
    sd->declaration = declaration;
	sd->type = type;
	sd->field_count = 0;
	sd->next = c->struct_defs;
	c->struct_defs = sd;

	int idx = 0;
	for (ASTNode *f = fields; f; f = f->next) ++sd->field_count;
	sd->fields = arena_alloc(c->arena, sizeof(*sd->fields) * (sd->field_count ? sd->field_count : 1));
	for (ASTNode *f = fields; f; f = f->next) {
		sd->fields[idx].name = arena_strdup(c->arena, f->data.var_decl.name);
		sd->fields[idx].type = get_llvm_type(c, f->data_type);
		sd->fields[idx].ast_type = wky_concrete_type(c,f->data_type);
		sd->fields[idx].default_expr =
			f->data.var_decl.field_default;
		sd->fields[idx].declaration = f;
		sd->fields[idx].llvm_index = llvm_indices ? llvm_indices[idx] : (unsigned)idx;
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

static ASTNode *member_structure(void *context, const char *name) {
    StillCompiler *c=context;
    Type query={.kind=TYPE_STRUCT,.name=(char*)name};
    Type *type=wky_resolve_type(c,&query);
    if (!type || type->kind!=TYPE_STRUCT || !type->name) return NULL;
    for (ASTNode *node=c->program_root->next; node; node=node->next)
        if (node->type==NODE_STRUCT_DECL && !strcmp(node->data.struct_decl.name,type->name)) return node;
    return NULL;
}

int try_promoted_field(StillCompiler *c, LLVMTypeRef type,
    const char *name, int *out_mid, int *out_field) {
    StructDef *definition=find_struct_def(c,type);
    if (!definition) return 0;
    WkyMemberPath path=wky_resolve_member(c->arena,c,member_structure,NULL,definition->name,name,0);
    if (path.matches>1) { still_error(STILL_E_MEMBER,NULL,"ambiguous promoted field `%s`",name); exit(1); }
    if (!path.matches || path.depth<2) return 0;
    *out_mid=get_field_index(c,type,path.fields[0]->data.var_decl.name);
    *out_field=path.depth==2 ? get_field_index(c,definition->fields[*out_mid].type,name) : -1;
    return 1;
}

void wky_check_field_access(StillCompiler *c, ASTNode *node) {
    Type *type=wky_expr_type(c,node->data.member_access.object);
    while (type && (type->kind==TYPE_PTR || type->kind==TYPE_AMP)) type=wky_resolve_type(c,type->inner);
    if (!type || type->kind!=TYPE_STRUCT || !type->name || !member_structure(c,type->name)) return;
    WkyMemberPath path=wky_resolve_member(c->arena,c,member_structure,NULL,type->name,node->data.member_access.member,0);
    if (path.matches>1) { still_error(STILL_E_MEMBER,node,"ambiguous promoted field `%s`",node->data.member_access.member); exit(1); }
    if (!path.matches) { still_error(STILL_E_MEMBER,node,"no field `%s` on struct `%s`",node->data.member_access.member,type->name); exit(1); }
    ASTNode *object=node->data.member_access.object;
    for (unsigned i=0; i<path.depth; ++i) {
        if (!wky_member_visible(path.fields[i],node->module_name)) {
            still_error(STILL_E_SCOPE,node,"private field `%s`",path.fields[i]->data.var_decl.name); exit(1);
        }
        if (i+1<path.depth) {
            ASTNode *hop=arena_alloc(c->arena,sizeof(*hop)); *hop=*node; hop->next=NULL;
            hop->data.member_access.object=object;
            hop->data.member_access.member=path.fields[i]->data.var_decl.name;
            hop->data_type=path.fields[i]->data_type; object=hop;
        }
    }
    node->data.member_access.object=object;
    node->data_type=path.member->data_type;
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
Type *index_base_struct_type(StillCompiler *c, ASTNode *object) {
    Type *type = wky_expr_type(c, object);
    return type && type->kind == TYPE_STRUCT && type->name ? type : NULL;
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
