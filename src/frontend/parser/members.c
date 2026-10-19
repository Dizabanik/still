#include "internal.h"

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

// Struct embedding (IDEAS 3): find a direct field of struct `sname` whose
// name is `field`. Returns the embedded FIELD's declaring node or NULL.



// Declared type of field `field` on struct `sname` (parse-time view of the
// struct registry; NULL when either is unknown). Powers member-chain
// receiver typing for method calls (`d.Base.who()`).
Type *parser_find_field_type(Parser *p, Type *struct_t, const char *field) {
	if (!struct_t || struct_t->kind != TYPE_STRUCT || !struct_t->name || !field)
		return NULL;
	char alt_field[32] = {0};
	if (field[0] >= '0' && field[0] <= '9') {
		snprintf(alt_field, sizeof(alt_field), "_%s", field);
	}
	for (int si = 0; si < p->struct_name_count; si++) {
		if (strcmp(p->struct_names[si], struct_t->name) != 0)
			continue;
		for (ASTNode *f = p->struct_nodes[si]->data.struct_decl.fields; f;
			 f = f->next) {
			if (strcmp(f->data.var_decl.name, field) == 0 ||
				(alt_field[0] && strcmp(f->data.var_decl.name, alt_field) == 0))
				return f->data_type;
		}
		break;
	}
	return NULL;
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

// Struct-embedding method promotion (IDEAS 3): when `outer` declares no
// method `m`, search its direct embedded structs -- and theirs, depth-first
// (shallowest wins, Go's rule). On success writes the declaring struct's
// name into out_struct and the EMBEDDING FIELD PATH into out_path
// ("Mid" or "Mid.Inner"); the caller rewrites the receiver to obj.<path>.
int parser_promoted_method_lookup(Parser *p, const char *outer,
								  const char *method, int depth,
								  char *out_struct, size_t ssz,
								  char *out_path, size_t psz) {
	if (depth > 8)
		return 0;
	for (int si = 0; si < p->struct_name_count; si++) {
		if (strcmp(p->struct_names[si], outer) != 0)
			continue;
		ASTNode *st = p->struct_nodes[si];
		for (ASTNode *f = st->data.struct_decl.fields; f; f = f->next) {
			if (!f->data_type || f->data_type->kind != TYPE_STRUCT ||
				!f->data_type->name)
				continue;
			const char *ename = f->data_type->name;
			char qual[256];
			snprintf(qual, sizeof(qual), "%s__%s", ename, method);
			if (parser_fn_sig_known(p, qual)) {
				snprintf(out_struct, ssz, "%s", ename);
				snprintf(out_path, psz, "%s", f->data.var_decl.name);
				return 1;
			}
			if (parser_promoted_method_lookup(p, ename, method, depth + 1,
									   out_struct, ssz, out_path + 0,
									   psz)) {
				// Prepend this hop: path becomes "<f>.<inner path>".
				char tail[256];
				snprintf(tail, sizeof(tail), "%s", out_path);
				snprintf(out_path, psz, "%s.%s", f->data.var_decl.name,
						 tail);
				return 1;
			}
		}
		break;
	}
	return 0;
}
