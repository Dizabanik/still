#include "backend/internal.h"

FunctionSignature *wky_source_signature(StillCompiler *c, LLVMValueRef function) {
    for (FunctionSignature *signature = c->function_signatures; signature; signature = signature->next)
        if (signature->function == function) return signature;
    return NULL;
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
static ASTNode **all_functions(StillCompiler *c, ASTNode *root, size_t *count) {
    size_t total=0;
    for (ASTNode *n=root; n; n=n->next) {
        if (n->type==NODE_FUNC_DECL) ++total;
        if (n->type==NODE_IMPL_BLOCK)
            for (ASTNode *m=n->data.impl.methods; m; m=m->next)
                if (m->type==NODE_FUNC_DECL) ++total;
    }
    ASTNode **functions=arena_alloc(c->arena,sizeof(*functions)*(total ? total : 1));
    size_t i=0;
    for (ASTNode *n=root; n; n=n->next) {
        if (n->type==NODE_FUNC_DECL) functions[i++]=n;
        if (n->type==NODE_IMPL_BLOCK)
            for (ASTNode *m=n->data.impl.methods; m; m=m->next)
                if (m->type==NODE_FUNC_DECL) functions[i++]=m;
    }
    *count=total; return functions;
}

static int compare_function_names(const void *left, const void *right) {
    ASTNode *a=*(ASTNode *const*)left, *b=*(ASTNode *const*)right;
    int names=strcmp(a->data.func.name,b->data.func.name);
    if (names) return names;
    return (a->declaration_offset>b->declaration_offset)-(a->declaration_offset<b->declaration_offset);
}

void collect_overloads(StillCompiler *c, ASTNode *root) {
    size_t count=0;
    ASTNode **functions=all_functions(c,root,&count);
    qsort(functions,count,sizeof(*functions),compare_function_names);
    c->overload_fns=arena_alloc(c->arena,sizeof(*c->overload_fns)*(count ? count : 1));
    c->overload_names=arena_alloc(c->arena,sizeof(char*)*(count ? count : 1));
    for (size_t begin=0; begin<count;) {
        size_t end=begin+1;
        while (end<count && !strcmp(functions[begin]->data.func.name,functions[end]->data.func.name)) ++end;
        if (end-begin<2) { begin=end; continue; }
        c->overload_names[c->overload_name_count++]=functions[begin]->data.func.name;
        for (size_t i=begin; i<end; ++i) {
            ASTNode *function=functions[i];
            for (size_t j=begin; j<i; ++j) {
                ASTNode *a=function->data.func.args, *b=functions[j]->data.func.args;
                while (a && b && wky_types_same(wky_concrete_type(c,a->data_type),wky_concrete_type(c,b->data_type))) { a=a->next; b=b->next; }
                if (!a && !b) { still_error(STILL_E_SCOPE,function,"duplicate function signature `%s`",function->data.func.name); exit(1); }
            }
            struct OverloadFn *entry=&c->overload_fns[c->overload_fn_count++];
            entry->bare=function->data.func.name; entry->decl=function;
            entry->mangled=overload_mangled_name(c,entry->bare,function->data.func.args);
            for (ASTNode *a=function->data.func.args; a; a=a->next) ++entry->nparams;
            entry->params=arena_alloc(c->arena,sizeof(Type*)*(entry->nparams ? entry->nparams : 1));
            int index=0;
            for (ASTNode *a=function->data.func.args; a; a=a->next) entry->params[index++]=wky_concrete_type(c,a->data_type);
        }
        begin=end;
    }
}

void collect_impl_methods(StillCompiler *c, ASTNode *root) {
    size_t count=0;
    for (ASTNode *node=root; node; node=node->next)
        if (node->type==NODE_IMPL_BLOCK)
            for (ASTNode *method=node->data.impl.methods; method; method=method->next)
                if (method->type==NODE_FUNC_DECL) ++count;
    c->impl_methods=arena_alloc(c->arena,sizeof(char*)*(count ? count : 1));
    for (ASTNode *node=root; node; node=node->next)
        if (node->type==NODE_IMPL_BLOCK)
            for (ASTNode *method=node->data.impl.methods; method; method=method->next)
                if (method->type==NODE_FUNC_DECL)
                    c->impl_methods[c->impl_method_count++]=method->data.func.name;
}

int impl_has_method(StillCompiler *c, const char *struct_name,
					const char *method) {
	if (!struct_name)
		return 0;
	size_t length=strlen(struct_name);
	for (int i = 0; i < c->impl_method_count; i++)
		if (!strncmp(c->impl_methods[i],struct_name,length) &&
			c->impl_methods[i][length]=='_' && c->impl_methods[i][length+1]=='_' &&
			!strcmp(c->impl_methods[i]+length+2,method))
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
    int count=0;
    for (ASTNode *a=args; a; a=a->next) ++count;
    struct OverloadFn *match=NULL;
    int matches=0, best_cost=1000000;
    for (int i=0; i<c->overload_fn_count; ++i) {
        struct OverloadFn *entry=&c->overload_fns[i];
        if (strcmp(entry->bare,bare) || entry->nparams!=count) continue;
        ASTNode *position=args, *formal=entry->decl->data.func.args;
        int cost=0, ok=1;
        for (int j=0; j<count && ok; ++j,formal=formal->next) {
            ASTNode *argument=NULL;
            for (ASTNode *a=args; a; a=a->next)
                if (a->has_arg_label && !strcmp(a->arg_label,formal->data.var_decl.name)) { argument=a; break; }
            if (!argument) {
                while (position && position->has_arg_label) position=position->next;
                argument=position; if (position) position=position->next;
            }
            Type *actual=wky_concrete_type(c,wky_expr_type(c,argument));
            Type *expected=entry->params[j];
            if (actual && expected && wky_types_same(actual,expected)) continue;
            if (actual && expected && expected->kind==TYPE_PTR && wky_types_same(actual,expected->inner)) { ++cost; continue; }
            ok=0;
        }
        if (ok && cost<best_cost) { match=entry; best_cost=cost; matches=1; }
        else if (ok && cost==best_cost) ++matches;
    }
    if (matches==1) return match->mangled;
    if (matches>1) { still_error(STILL_E_TYPE,call,"ambiguous call to `%s`",bare); exit(1); }
    return NULL;
}

// Count arguments at a call node (helper for overload diagnostics).
int resolve_overload_arg_count(ASTNode *call) {
	int na = 0;
	for (ASTNode *a = call->data.call.args; a; a = a->next)
		na++;
	return na;
}
