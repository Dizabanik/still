#include "internal.h"

static ASTNode *parser_struct_lookup(void *context, const char *name) {
    Parser *p = context;
    for (int i = 0; i < p->struct_name_count; ++i)
        if (!strcmp(p->struct_names[i], name)) return p->struct_nodes[i];
    for (int i = 0; i < p->generic_struct_count; ++i)
        if (!strcmp(p->generic_structs[i].name, name)) return p->generic_structs[i].node;
    return NULL;
}

static ASTNode *parser_function_lookup(void *context, const char *type, const char *member) {
    Parser *p = context;
    parser_require_impls(p, type);
    char *name = parser_qualified_name(p, type, "__", member);
    for (int i=p->fn_sig_count-1; i>=0; --i)
        if (!strcmp(p->fn_sigs[i].name,name) && p->fn_sigs[i].declaration)
            return p->fn_sigs[i].declaration;
    return NULL;
}

static WkyMemberPath parser_member_path(Parser *p, Type *type, const char *name, int method) {
    WkyMemberPath path = {0};
    if (!type || type->kind != TYPE_STRUCT || !type->name) return path;
    path = wky_resolve_member(p->arena, p, parser_struct_lookup, parser_function_lookup, type->name, name, method);
    if (path.matches > 1) parser_report_error(p, "ambiguous promoted %s '%s' on struct '%s'", method ? "method" : "field", name, type->name);
    if (path.matches == 1 && !p->declarations_only) {
        for (unsigned i = 0; i < path.depth; ++i)
            if (!wky_member_visible(path.fields[i], p->cur_module))
                parser_report_error(p, "private field '%s' on struct '%s'", path.fields[i]->data.var_decl.name, type->name);
        if (!method && !wky_member_visible(path.member, p->cur_module))
            parser_report_error(p, "private %s '%s' on struct '%s'", method ? "method" : "field", name, type->name);
    }
    return path;
}

ASTNode *parser_field_access(Parser *p, ASTNode *node) {
    node->module_name=p->cur_module;
    Type *type = parser_deduce_node_type(p, node->data.member_access.object);
    while (type && (type->kind == TYPE_PTR || type->kind == TYPE_AMP)) type = type->inner;
    if (!type || type->kind != TYPE_STRUCT || !parser_struct_lookup(p, type->name)) return node;
    WkyMemberPath path = parser_member_path(p, type, node->data.member_access.member, 0);
    if (!path.matches) {
        parser_report_error_code(p, STILL_E_MEMBER, "no field '%s' on struct '%s'", node->data.member_access.member, type->name);
        return node;
    }
    if (path.matches != 1) return node;
    ASTNode *object = node->data.member_access.object;
    for (unsigned i = 0; i + 1 < path.depth; ++i) {
        ASTNode *hop = arena_alloc(p->arena, sizeof(*hop));
        *hop = *node; hop->next = NULL;
        hop->data.member_access.object = object;
        hop->data.member_access.member = path.fields[i]->data.var_decl.name;
        hop->data_type = path.fields[i]->data_type;
        object = hop;
    }
    node->data.member_access.object = object;
    node->data_type = path.member->data_type;
    return node;
}

// Returns 1 if the upcoming '{ ... }' looks like a struct literal.
// Returns 0 if it looks like a block code.
// True when `name` resolves to a variable whose declared type is a
// @soa-marked struct.
int parser_is_soa_struct_var(Parser *p, const char *name) {
	ASTNode *decl = parser_find_decl(p, name);
	if (!decl || !decl->data_type ||
		decl->data_type->kind != TYPE_STRUCT || !decl->data_type->name)
		return 0;
	for (int i = 0; i < p->soa_count; i++)
		if (strcmp(p->soa_structs[i], decl->data_type->name) == 0)
			return 1;
	return 0;
}

// Declared type of field `field` on struct `sname` (parse-time view of the
// struct registry; NULL when either is unknown). Powers member-chain
// receiver typing for method calls (`d.Base.who()`).
Type *parser_find_field_type(Parser *p, Type *struct_t, const char *field) {
    WkyMemberPath path = parser_member_path(p, struct_t, field, 0);
    return path.matches == 1 ? path.member->data_type : NULL;
}

// Type for a struct declared in this program: TYPE_STRUCT carrying the name.
Type *parser_find_struct_type_by_name(Parser *p, const char *name) {
	for (int si = 0; si < p->struct_name_count; si++) {
		if (strcmp(p->struct_names[si], name) == 0) {
			Type *t = arena_alloc(p->arena, sizeof(Type));
			t->kind = TYPE_STRUCT;
			t->name = p->struct_names[si];
			return t;
		}
	}
	for (int gi = 0; gi < p->generic_struct_count; gi++) {
		if (strcmp(p->generic_structs[gi].name, name) == 0) {
			Type *t = arena_alloc(p->arena, sizeof(Type));
			t->kind = TYPE_STRUCT;
			t->name = p->generic_structs[gi].name;
			return t;
		}
	}
	return NULL;
}

int parser_fn_sig_known(Parser *p, const char *name) {
	for (int k = p->fn_sig_count - 1; k >= 0; k--)
		if (strcmp(p->fn_sigs[k].name, name) == 0)
			return 1;
	return 0;
}

// Keep the resolved field nodes intact so long/deep embedding paths cannot
// be truncated while serializing and reparsing a dotted string.
WkyMemberPath parser_promoted_method_path(Parser *p, const char *outer, const char *method) {
    Type type = {.kind = TYPE_STRUCT, .name = (char *)outer};
    return parser_member_path(p,&type,method,1);
}
