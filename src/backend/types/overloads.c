#include "backend/internal.h"

static char *overload_mangled_name(StillCompiler *c, const char *bare, ASTNode *args);

// --- Function overloading --------------------------------------------

// Structural type equality for overload resolution: kinds must match,
// element/inner types recursively.
int wky_types_same(Type *a, Type *b) {
	while (a && b) {
		if (a->kind != b->kind)
			return 0;
		if (a->kind==TYPE_RESULT && !wky_types_same(a->error,b->error)) return 0;
        if (a->kind == TYPE_STRUCT || a->kind == TYPE_ALIAS || a->kind == TYPE_ENUM ||
			a->kind == TYPE_CHAN) {
			const char *an = a->name, *bn = b->name;
			if (an != bn && (!an || !bn || strcmp(an, bn) != 0))
				return 0;
			// Structs/chans have no further structure to compare here;
			// the name is the identity.
            return a->kind == TYPE_STRUCT || a->kind == TYPE_ALIAS || a->kind == TYPE_ENUM
					   ? 1
					   : wky_types_same(a->inner, b->inner);
		}
		if (a->kind == TYPE_ARRAY && a->array_len != b->array_len)
			return 0;
		a = a->inner;
		b = b->inner;
	}
	return a == b; // both NULL ends the walk
}

// Build `bare__t1_t2` from declared param types. Result is arena-owned.
static char *overload_mangled_name(StillCompiler *c, const char *bare, ASTNode *args) {
    size_t need=strlen(bare)+4;
    for (ASTNode *arg=args; arg; arg=arg->next) need+=strlen(wky_type_key(c,arg->data_type))+1;
    char *out=arena_alloc(c->arena,need), *end=out;
    end+=sprintf(end,"%s__",bare);
    for (ASTNode *arg=args; arg; arg=arg->next) end+=sprintf(end,"%s_",wky_type_key(c,arg->data_type));
    return out;
}

// Pass over all decls: register every NODE_FUNC_DECL whose bare name is
// declared more than once (with distinct param lists). Called before the
// emission walk so codegen_func_decl can rename overloads on the way by.
void collect_overloads(StillCompiler *c, ASTNode *root) {
	// Count decls per bare name.
	struct { const char *name; int count; } names[64];
	int nn = 0;
	for (ASTNode *g = root; g; g = g->next) {
		if (g->type != NODE_FUNC_DECL || !g->data.func.name)
			continue;
		int found = 0;
		for (int i = 0; i < nn; i++) {
			if (strcmp(names[i].name, g->data.func.name) == 0) {
				names[i].count++;
				found = 1;
				break;
			}
		}
		if (!found && nn < 64) {
			names[nn].name = g->data.func.name;
			names[nn].count = 1;
			nn++;
		}
	}
	// Register every fn sharing an overloaded name.
	for (ASTNode *g = root; g; g = g->next) {
		if (g->type != NODE_FUNC_DECL || !g->data.func.name)
			continue;
		int dup = 0;
		for (int i = 0; i < nn; i++)
			if (strcmp(names[i].name, g->data.func.name) == 0 &&
				names[i].count > 1)
				dup = 1;
		if (!dup || c->overload_fn_count >= 64)
			continue;
		int np = 0;
		for (ASTNode *a = g->data.func.args; a; a = a->next)
			np++;
		struct OverloadFn *of = &c->overload_fns[c->overload_fn_count];
		of->bare = g->data.func.name;
		of->decl = g;
		of->mangled =
			overload_mangled_name(c, g->data.func.name, g->data.func.args);
		of->nparams = np;
		of->params = arena_alloc(c->arena,
								 sizeof(Type *) * (np > 0 ? np : 1));
		int pi2 = 0;
		for (ASTNode *a = g->data.func.args; a; a = a->next)
			of->params[pi2++] = a->data_type;
		c->overload_fn_count++;
	}
	// Record which bare names are overloaded for cheap call-site checks.
	for (int i = 0; i < nn && c->overload_name_count < 32; i++) {
		if (names[i].count > 1)
			c->overload_names[c->overload_name_count++] =
				(char *)names[i].name;
	}
}

// Pre-register every impl method as "Struct__method" so bodies can check
// method existence regardless of emission order (operator overloading,
// self_index). Also fills the overload registry's needs.
void collect_impl_methods(StillCompiler *c, ASTNode *root) {
	for (ASTNode *g = root; g; g = g->next) {
		if (g->type != NODE_IMPL_BLOCK ||
			c->impl_method_count >= 256)
			continue;
		for (ASTNode *m = g->data.impl.methods; m; m = m->next) {
			if (m->type != NODE_FUNC_DECL || !m->data.func.name)
				continue;
			if (c->impl_method_count >= 256)
				break;
			// Impl methods are stored under their MANGLED name
			// (`Grid__self_index_set`) -- the parser prefixes the struct
			// when it builds the decl, matching how they're emitted.
			c->impl_methods[c->impl_method_count++] =
				arena_strdup(c->arena, m->data.func.name);
		}
	}
}

int impl_has_method(StillCompiler *c, const char *struct_name,
					const char *method) {
	if (!struct_name)
		return 0;
	char buf[256];
	snprintf(buf, sizeof(buf), "%s__%s", struct_name, method);
	for (int i = 0; i < c->impl_method_count; i++)
		if (strcmp(c->impl_methods[i], buf) == 0)
			return 1;
	return 0;
}

// Is this bare name part of an overload set?
int is_overloaded_name(StillCompiler *c, const char *bare) {
	for (int i = 0; i < c->overload_name_count; i++)
		if (strcmp(c->overload_names[i], bare) == 0)
			return 1;
	return 0;
}

// Find the overload whose param list matches the given argument types
// exactly. Returns the mangled symbol or NULL. Ambiguity reports and exits.
const char *resolve_overload(StillCompiler *c, ASTNode *call,
							 const char *bare, ASTNode *args) {
	Type *argt[16];
	int na = 0;
	for (ASTNode *a = args; a; a = a->next, na++) {
		Type *at = a->data_type;
		if (!at && a->type == NODE_VAR_REF) {
			Scope *sv = scope_find(c, a->data.var_ref.name);
			if (sv && sv->node && sv->node->data_type)
				at = sv->node->data_type;
		}
		argt[na] = at;
	}
	struct OverloadFn *match = NULL;
	int matches = 0;
	for (int i = 0; i < c->overload_fn_count; i++) {
		struct OverloadFn *of = &c->overload_fns[i];
		if (strcmp(of->bare, bare) != 0)
			continue;
		if (of->nparams != na)
			continue;
		int ok = 1;
		for (int pi = 0; pi < na && ok; pi++) {
			if (!of->params[pi] || !argt[pi] ||
				!wky_types_same(of->params[pi], argt[pi]))
				ok = 0;
		}
		if (!ok)
			continue;
		match = of;
		matches++;
	}
	if (matches == 1)
		return match->mangled;
	if (matches > 1) {
		still_error(STILL_E_TYPE, call, "ambiguous call to `%s`: %d overloads "
			  "match these argument types", bare, matches);
		exit(1);
	}
	return NULL;
}

// Count arguments at a call node (helper for overload diagnostics).
int resolve_overload_arg_count(ASTNode *call) {
	int na = 0;
	for (ASTNode *a = call->data.call.args; a; a = a->next)
		na++;
	return na;
}
