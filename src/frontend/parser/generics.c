#include "internal.h"

__attribute__((unused)) static char *parser_instantiate_struct_if_needed_single(Parser *p, const char *gen_name,
												 Type *concrete);

ASTNode *parser_clone_and_subst_node(Parser *p, ASTNode *src, int param_count,
                                     char **params, Type **concretes,
                                     const char *gen_struct, const char *inst_struct) {
    ASTNode *clone=wky_clone_ast(p->arena,src,param_count,params,concretes,gen_struct,inst_struct);
    if (src && src->type==NODE_FUNC_DECL && src->data.func.body_tokens && !src->data.func.body) {
        ParserBody *body=arena_alloc(p->arena,sizeof(*body));
        body->origin=src; body->parameter_count=param_count;
        body->parameters=arena_alloc(p->arena,sizeof(char*)*(param_count ? param_count : 1));
        body->concretes=arena_alloc(p->arena,sizeof(Type*)*(param_count ? param_count : 1));
        if (param_count) {
            memcpy(body->parameters,params,sizeof(char*)*param_count);
            memcpy(body->concretes,concretes,sizeof(Type*)*param_count);
        }
        body->generic_struct=gen_struct; body->instance_struct=inst_struct;
        clone->data.func.body_tokens=body;
    }
    return clone;
}

const char *parser_type_to_suffix(Arena *arena, Type *t) {
	if (!t)
		return "unknown";
	switch (t->kind) {
	case TYPE_VOID: return "void";
	case TYPE_BOOL: return "bool";
	case TYPE_CHAR: return "char";
	case TYPE_I8:   return "i8";
	case TYPE_U8:   return "u8";
	case TYPE_I16:  return "i16";
	case TYPE_U16:  return "u16";
	case TYPE_I32:  return "i32";
	case TYPE_U32:  return "u32";
	case TYPE_I64:  return "i64";
	case TYPE_U64:  return "u64";
	case TYPE_F16:  return "f16";
	case TYPE_BF16: return "bf16";
	case TYPE_F32:  return "f32";
	case TYPE_F64:  return "f64";
	case TYPE_STRUCT:
	case TYPE_ENUM:
	case TYPE_ALIAS:
		return t->name ? t->name : "struct";
	case TYPE_HANDLE: return "handle";
	case TYPE_ARENA: return "arena";
	case TYPE_OWNER: case TYPE_REF: case TYPE_CHAN: case TYPE_OPTION: case TYPE_RESULT: {
		const char *in=parser_type_to_suffix(arena,t->inner);
		const char *error=t->error ? parser_type_to_suffix(arena,t->error) : "";
		size_t len=strlen(in)+strlen(error)+64;
		char *buf=arena_alloc(arena,len);
		snprintf(buf,len,"k%d_i%zu_%s_e%zu_%s",t->kind,strlen(in),in,strlen(error),error);
		return buf;
	}
	case TYPE_PTR: {
		const char *in = parser_type_to_suffix(arena, t->inner);
		size_t len = strlen(in) + 5;
		char *buf = arena_alloc(arena, len);
		snprintf(buf, len, "%s_ptr", in);
		return buf;
	}
	case TYPE_AMP: {
		const char *in = parser_type_to_suffix(arena, t->inner);
		size_t len = strlen(in) + 5;
		char *buf = arena_alloc(arena, len);
		snprintf(buf, len, "%s_ref", in);
		return buf;
	}
	case TYPE_SLICE: {
		const char *in = parser_type_to_suffix(arena, t->inner);
		size_t len = strlen(in) + 7;
		char *buf = arena_alloc(arena, len);
		snprintf(buf, len, "%s_slice", in);
		return buf;
	}
	case TYPE_ARRAY: {
		const char *in = parser_type_to_suffix(arena, t->inner);
		size_t len = strlen(in) + 24;
		char *buf = arena_alloc(arena, len);
		snprintf(buf, len, "%s_arr%ld", in, t->array_len);
		return buf;
	}
	default:
		return "val";
	}
}

char *parser_instantiation_name(Parser *p, const char *name, Type **types, int count) {
    const char **suffixes=arena_alloc(p->arena,sizeof(*suffixes)*(count ? count : 1));
    size_t length=strlen(name)+1;
    for (int i=0; i<count; ++i) {
        suffixes[i]=types[i] ? parser_type_to_suffix(p->arena,types[i]) : "val";
        size_t extra=strlen(suffixes[i])+2;
        if (length>SIZE_MAX-extra) { fputs("still: type name size overflow\n",stderr); exit(1); }
        length+=extra;
    }
    char *result=arena_alloc(p->arena,length), *end=result;
    end+=sprintf(end,"%s",name);
    for (int i=0; i<count; ++i) end+=sprintf(end,"%s%s",i ? "_" : "__",suffixes[i]);
    return result;
}

Type *parser_get_or_create_tuple_type(Parser *p, Type **types, int count) {
	if (count == 0) {
		Type *t = arena_alloc(p->arena, sizeof(Type));
		t->kind = TYPE_VOID;
		return t;
	}
	char *name = parser_instantiation_name(p,"tuple",types,count);
	for (int i = 0; i < p->struct_name_count; i++) {
		if (strcmp(p->struct_names[i], name) == 0) {
			Type *t = arena_alloc(p->arena, sizeof(Type));
			t->kind = TYPE_STRUCT;
			t->name = name;
			return t;
		}
	}

	ASTNode *st = arena_alloc(p->arena, sizeof(ASTNode));
	st->type = NODE_STRUCT_DECL;
	st->data.struct_decl.name = name;
	st->is_pub = 1;
	st->module_name = p->cur_module;

	ASTNode *f_head = NULL;
	ASTNode **f_tail = &f_head;
	for (int i = 0; i < count; i++) {
		ASTNode *f = arena_alloc(p->arena, sizeof(ASTNode));
		f->type = NODE_VAR_DECL;
		char fld_name[32];
		snprintf(fld_name, sizeof(fld_name), "_%d", i);
		f->data.var_decl.name = arena_strdup(p->arena, fld_name);
		f->data_type = types[i];
		f->is_pub = 1;
		f->module_name = p->cur_module;
		*f_tail = f;
		f_tail = &f->next;
	}
	st->data.struct_decl.fields = f_head;

	if (PARSER_STRUCTS(p)) {
		p->struct_names[p->struct_name_count] = name;
		p->struct_nodes[p->struct_name_count] = st;
		p->struct_name_count++;
	}

	if (p->prog_tail && *p->prog_tail) {
		**p->prog_tail = st;
		*p->prog_tail = &st->next;
	}

	Type *t = arena_alloc(p->arena, sizeof(Type));
	t->kind = TYPE_STRUCT;
	t->name = name;
	return t;
}

Type *parser_clone_and_subst_type(Arena *arena, Type *src, int param_count,
								   char **params, Type **concretes,
								   const char *gen_struct,
								   const char *inst_struct) {
	if (!src)
		return NULL;
	if (src->kind == TYPE_STRUCT && src->name) {
		for (int i = 0; i < param_count; i++) {
			if (params && params[i] && concretes && concretes[i] && strcmp(src->name, params[i]) == 0)
				return concretes[i];
		}
		if (gen_struct && inst_struct && strcmp(src->name, gen_struct) == 0) {
			Type *res = arena_alloc(arena, sizeof(Type));
			*res = *src;
			res->kind = TYPE_STRUCT;
			res->name = arena_strdup(arena, inst_struct);
			return res;
		}
	}
	Type *dst = arena_alloc(arena, sizeof(Type));
	*dst = *src;
	dst->name = src->name ? arena_strdup(arena, src->name) : NULL;
	dst->inner = parser_clone_and_subst_type(arena, src->inner, param_count, params,
									  concretes, gen_struct, inst_struct);
	dst->error=parser_clone_and_subst_type(arena,src->error,param_count,params,concretes,gen_struct,inst_struct);
	return dst;
}

char *parser_instantiate_struct_if_needed(Parser *p, const char *gen_name,
										  Type **concretes, int concrete_count) {
	if (!gen_name || !concretes || concrete_count <= 0)
		return (char *)gen_name;

	int g_idx = -1;
	for (int i = 0; i < p->generic_struct_count; i++) {
		if (strcmp(p->generic_structs[i].name, gen_name) == 0) {
			g_idx = i;
			break;
		}
	}
	if (g_idx < 0)
		return (char *)gen_name;

	int nparams = p->generic_structs[g_idx].type_param_count;
	if (nparams <= 0) nparams = 1;
    if (concrete_count!=nparams) { parser_report_error_code(p,STILL_E_ARITY,"generic struct '%s' expects %d type arguments, got %d",gen_name,nparams,concrete_count); return (char*)gen_name; }
	char **params = p->generic_structs[g_idx].type_params;

	for (int ci = 0; ci < concrete_count; ci++) {
		if (concretes[ci] && concretes[ci]->kind == TYPE_STRUCT && concretes[ci]->name) {
			for (int pi = 0; pi < nparams; pi++) {
				if (params[pi] && strcmp(concretes[ci]->name, params[pi]) == 0)
					return (char *)gen_name;
			}
		}
	}

	char *inst_name = parser_instantiation_name(p,gen_name,concretes,concrete_count);

	for (int i = 0; i < p->struct_name_count; i++) {
		if (strcmp(p->struct_names[i], inst_name) == 0)
			return inst_name;
	}

	if (wky_parser_reserve(p, (void **)&p->generic_structs[g_idx].instantiations, &p->generic_structs[g_idx].instantiations_capacity, p->generic_structs[g_idx].inst_count + 1, sizeof(Type *)) && wky_parser_reserve(p, (void **)&p->generic_structs[g_idx].instantiations_multi, &p->generic_structs[g_idx].instantiations_multi_capacity, p->generic_structs[g_idx].inst_count + 1, sizeof(Type *[8]))) {
		int ic = p->generic_structs[g_idx].inst_count;
		p->generic_structs[g_idx].instantiations[ic] = concretes[0];
		for (int ci = 0; ci < concrete_count && ci < 8; ci++) {
			p->generic_structs[g_idx].instantiations_multi[ic][ci] = concretes[ci];
		}
		p->generic_structs[g_idx].inst_count++;
	}

	ASTNode *tmpl = p->generic_structs[g_idx].node;
	ASTNode *inst_fields = NULL;
	ASTNode **f_tail = &inst_fields;
	for (ASTNode *f = tmpl->data.struct_decl.fields; f; f = f->next) {
		ASTNode *cf = arena_alloc(p->arena, sizeof(ASTNode));
		*cf = *f; cf->next = NULL;
		cf->data.var_decl.name = f->data.var_decl.name;
		cf->data_type = parser_clone_and_subst_type(p->arena, f->data_type, nparams,
											 params, concretes, gen_name, inst_name);
		cf->data.var_decl.field_default = parser_clone_and_subst_node(p, f->data.var_decl.field_default, nparams, params, concretes, gen_name, inst_name);
		cf->is_pub = f->is_pub;
		cf->module_name = f->module_name;
		*f_tail = cf;
		f_tail = &cf->next;
	}

	ASTNode *st = arena_alloc(p->arena, sizeof(ASTNode));
	st->type = NODE_STRUCT_DECL;
	st->data.struct_decl.name = inst_name;
	st->data.struct_decl.fields = inst_fields;
	st->data.struct_decl.is_soa = tmpl->data.struct_decl.is_soa;
	st->is_pub = tmpl->is_pub;
	st->module_name = tmpl->module_name;

	if (PARSER_STRUCTS(p)) {
		p->struct_names[p->struct_name_count] = inst_name;
		p->struct_nodes[p->struct_name_count] = st;
		p->struct_name_count++;
	}

	if (p->prog_tail && *p->prog_tail) {
		**p->prog_tail = st;
		*p->prog_tail = &st->next;
	}

	for (int gi = 0; gi < p->generic_impl_count; gi++) {
		if (strcmp(p->generic_impls[gi].struct_name, gen_name) != 0)
			continue;
		ASTNode *impl_node = p->generic_impls[gi].node;
		int iparam_count = p->generic_impls[gi].type_param_count;
		if (iparam_count <= 0) iparam_count = 1;
		if (iparam_count!=nparams) {
			parser_report_error_code(p,STILL_E_ARITY,"generic impl type parameters must match struct '%s'",gen_name);
			return inst_name;
		}
		char **iparams = p->generic_impls[gi].type_params;

		ASTNode *inst_methods = NULL;
		ASTNode **m_tail = &inst_methods;
		for (ASTNode *m = impl_node->data.impl.methods; m; m = m->next) {
			ASTNode *cm = parser_clone_and_subst_node(p, m, iparam_count, iparams, concretes,
											   gen_name, inst_name);
			*m_tail = cm;
			m_tail = &cm->next;

			parser_register_impl_member(p,cm);
		}

		ASTNode *ib = arena_alloc(p->arena, sizeof(ASTNode));
		ib->type = NODE_IMPL_BLOCK;
		ib->data.impl.struct_name = inst_name;
		ib->data.impl.methods = inst_methods;
		ib->is_pub = impl_node->is_pub;
		ib->module_name = impl_node->module_name;

		if (p->prog_tail && *p->prog_tail) {
			**p->prog_tail = ib;
			*p->prog_tail = &ib->next;
		}
	}

	return inst_name;
}

__attribute__((unused)) static char *parser_instantiate_struct_if_needed_single(Parser *p, const char *gen_name,
												 Type *concrete) {
	Type *arr[1] = { concrete };
	return parser_instantiate_struct_if_needed(p, gen_name, arr, 1);
}
