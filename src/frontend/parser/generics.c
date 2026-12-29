#include "internal.h"

/* Keep parameter names lexical. A concrete struct named T remains a
 * nominal type when it is outside a generic declaration. */
int parser_type_parameter_index(Parser *p, const char *name) {
    for (int i = 0; i < p->type_parameter_count; ++i)
        if (!strcmp(p->type_parameters[i], name)) return i;
    return -1;
}

Type *parser_type_binding(Parser *p, const char *name) {
    if (!p->type_bindings) return NULL;
    int index = parser_type_parameter_index(p, name);
    return index < 0 ? NULL : p->type_bindings[index];
}

/* Self-delimiting keys distinguish a named type from a pointer, distinguish
 * tuple/struct identities, and cannot collide with a source identifier. */
static char *type_key(Arena *arena, Type *type) {
    if (!type) return "";
    const char *name = type->name ? type->name : "";
    const char *inner = type_key(arena, type->inner);
    const char *error = type_key(arena, type->error);
    const char *value_key = type->value_expr ? type->value_expr->key : "";
    size_t size = strlen(name) + strlen(inner) + strlen(error) + strlen(value_key) + 128;
    const char **arguments = NULL;
    if (type->argument_count) {
        arguments = arena_alloc(arena,type->argument_count * sizeof(*arguments));
        for (int i = 0; i < type->argument_count; ++i) {
            arguments[i] = type_key(arena,type->arguments[i]);
            size += strlen(arguments[i]) + 32;
        }
    }
    char *key = arena_alloc(arena, size);
    int borrow = (type->kind == TYPE_PTR || type->kind == TYPE_AMP) && type->borrowed;
    int access = (type->kind == TYPE_REF || type->kind == TYPE_SLICE || type->kind == TYPE_STRIDE) ? type->origin_access : 0;
    char *tail = key + sprintf(key,"%d_%d_%d_%d_%d_%d_%u_%llu_%zu_%s_%ld_%zu_%s_%zu_%s_%s",
                               type->kind, borrow, access, !!type->is_secret,
                               !!type->has_effect_bound, type->effect_bound,
                               !!type->is_const_param, (unsigned long long)type->const_val,
                               strlen(name), name, type->array_len,
                               strlen(value_key), value_key,
                               strlen(inner), inner, error);
    for (int i = 0; i < type->argument_count; ++i)
        tail += sprintf(tail,"_t%d_%zu_%s",
                        type->kind == TYPE_CALLBACK ? type->fn_param_modes[i] : 0,
                        strlen(arguments[i]),arguments[i]);
    return key;
}

char *parser_instance_name(Parser *p, const char *name, Type **types, int count) {
    const char *keys[16];
    size_t size = strlen(name) + 3;
    for (int i = 0; i < count; ++i) {
        keys[i] = type_key(p->arena, types[i]);
        size += strlen(keys[i]) + 24;
    }
    char *result = arena_alloc(p->arena, size), *end = result;
    end += sprintf(end, "%s$$", name);
    for (int i = 0; i < count; ++i) end += sprintf(end, "%zu_%s", strlen(keys[i]), keys[i]);
    return result;
}

static Type *symbolic_application(Parser *, char *, Type **, int);

Type *parser_get_or_create_tuple_type(Parser *p, Type **types, int count) {
	if (count == 0) {
		Type *t = arena_alloc(p->arena, sizeof(Type));
		t->kind = TYPE_VOID;
		return t;
	}
	if (p->reading_interface || (p->type_parameter_count && !p->type_bindings))
        return symbolic_application(p, "$$tuple", types, count);
    char *name = parser_instance_name(p,"$$tuple",types,count);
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

Type *parser_get_or_create_range_type(Parser *p) {
	static const char *const field_names[4] = {"_start", "_end", "_step", "_flags"};
	static const TypeKind field_kinds[4] = {TYPE_I64, TYPE_I64, TYPE_I64, TYPE_U64};
	char *name = arena_strdup(p->arena, "$$range");
	for (int i = 0; i < p->struct_name_count; i++) {
		if (strcmp(p->struct_names[i], name) == 0) {
			Type *t = arena_alloc(p->arena, sizeof(Type));
			t->kind = TYPE_STRUCT;
			t->name = name;
			t->is_range = 1;
			return t;
		}
	}
	ASTNode *st = arena_alloc(p->arena, sizeof(ASTNode));
	st->type = NODE_STRUCT_DECL;
	st->data.struct_decl.name = name;
	st->is_pub = 1;
	st->module_name = p->cur_module;
	ASTNode *f_head = NULL, **f_tail = &f_head;
	for (int i = 0; i < 4; i++) {
		Type *ft = arena_alloc(p->arena, sizeof(Type));
		ft->kind = field_kinds[i];
		ASTNode *f = arena_alloc(p->arena, sizeof(ASTNode));
		f->type = NODE_VAR_DECL;
		f->data.var_decl.name = arena_strdup(p->arena, field_names[i]);
		f->data_type = ft;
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
	t->is_range = 1;
	return t;
}

Type *parser_clone_and_subst_type(Arena *arena, Type *src, int param_count,
								   char **params, Type **concretes,
								   const char *gen_struct,
								   const char *inst_struct) {
	if (!src)
		return NULL;
	if (src->kind == TYPE_STRUCT && src->name && !src->argument_count) {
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
    if (src->argument_count) {
        dst->arguments = arena_alloc(arena, sizeof(Type *) * src->argument_count);
        for (int i = 0; i < src->argument_count; ++i)
            dst->arguments[i] = parser_clone_and_subst_type(arena, src->arguments[i], param_count,
                params, concretes, gen_struct, inst_struct);
    }
	return dst;
}


static void append_declaration(Parser *p, ASTNode *node) {
    **p->prog_tail = node;
    *p->prog_tail = &node->next;
}

static ParserGenericStruct *generic_structure(Parser *p, const char *name) {
    for (int i = 0; i < p->generic_struct_count; ++i)
        if (!strcmp(p->generic_structs[i].name, name)) return &p->generic_structs[i];
    return NULL;
}

static ParserGenericEnum *generic_enum(Parser *p, const char *name) {
    for (int i = 0; i < p->generic_enum_count; ++i)
        if (!strcmp(p->generic_enums[i].name, name)) return &p->generic_enums[i];
    return NULL;
}

Type **parser_type_arguments(Parser *p, Type *type, const char *template, int count) {
    if (!type || type->kind != TYPE_STRUCT || !type->name) return NULL;
    if (!strcmp(template, "$$tuple")) {
        for (int i = 0; i < p->struct_name_count; ++i) {
            if (strcmp(p->struct_names[i], type->name) || strncmp(type->name, "$$tuple$$", sizeof("$$tuple$$") - 1)) continue;
            Type **result = arena_alloc(p->arena, sizeof(*result) * count);
            int found = 0;
            for (ASTNode *field = p->struct_nodes[i]->data.struct_decl.fields; field; field = field->next) {
                if (found == count) return NULL;
                result[found++] = field->data_type;
            }
            return found == count ? result : NULL;
        }
        return NULL;
    }
    if (type->argument_count == count && !strcmp(type->name, template)) return type->arguments;
    ParserGenericStruct *generic = generic_structure(p, template);
    if (!generic || generic->type_param_count != count) return NULL;
    for (int i = 0; i < generic->inst_count; ++i)
        if (!strcmp(generic->instances[i].name, type->name)) return generic->instances[i].arguments;
    return NULL;
}

Type *parser_specialize_type(Parser *p, Type *type) {
    if (!type) return NULL;
    if (type->kind == TYPE_STRUCT && type->name && !type->argument_count) {
        Type *binding = parser_type_binding(p, type->name);
        if (binding) return binding;
    }
    if (type->argument_count) {
        Type *arguments[16];
        for (int i = 0; i < type->argument_count; ++i)
            arguments[i] = parser_specialize_type(p, type->arguments[i]);
        if (type->kind == TYPE_INTERFACE_BOX || type->kind == TYPE_INTERFACE_VIEW ||
            type->kind == TYPE_CALLBACK || type->kind == TYPE_BOX_LAMBDA) {
            Type *copy = arena_alloc(p->arena,sizeof(*copy));
            *copy = *type;
            copy->inner = parser_specialize_type(p,type->inner);
            copy->arguments = arena_alloc(p->arena,type->argument_count * sizeof(*copy->arguments));
            memcpy(copy->arguments,arguments,type->argument_count * sizeof(*copy->arguments));
            return copy;
        }
        if (!strcmp(type->name, "$$tuple"))
            return parser_get_or_create_tuple_type(p, arguments, type->argument_count);
        return parser_apply_type(p, type->name, arguments, type->argument_count);
    }
    Type *inner = parser_specialize_type(p, type->inner), *error = parser_specialize_type(p, type->error);
    if (type->kind == TYPE_ALIAS && type->inner)
        return parser_associated_type(p, inner, type->name);
    if (type->value_expr) {
        uint64_t value;
        if (parser_value_evaluate(p, type->value_expr, &value)) {
            Type *copy = arena_alloc(p->arena, sizeof(*copy));
            *copy = *type;
            copy->inner = inner;
            copy->error = error;
            copy->value_expr = NULL;
            if (type->is_const_param) copy->const_val = value;
            else if (type->kind == TYPE_ARRAY) copy->array_len = parser_value_size(p, type->value_expr);
            else if (type->kind == TYPE_SIMD) {
                switch (inner->kind) {
                case TYPE_I8: case TYPE_U8: case TYPE_I16: case TYPE_U16: case TYPE_I32: case TYPE_U32:
                case TYPE_I64: case TYPE_U64: case TYPE_F32: case TYPE_F64:
                    break;
                default:
                    parser_report_error_code(p, STILL_E_TYPE, "unsupported SIMD element type");
                }
                if (value != 2 && value != 4 && value != 8 && value != 16 && value != 32 && value != 64)
                    parser_report_error_code(p, STILL_E_TYPE, "SIMD lanes must be one of 2, 4, 8, 16, 32, or 64");
                copy->array_len = (long)value;
            }
            return copy;
        }
    }
    if (inner == type->inner && error == type->error) return type;
    Type *copy = arena_alloc(p->arena, sizeof(*copy));
    *copy = *type;
    copy->inner = inner;
    copy->error = error;
    return copy;
}

static Type *symbolic_application(Parser *p, char *name, Type **arguments, int count) {
    Type *type = arena_alloc(p->arena, sizeof(*type));
    type->kind = generic_enum(p, name) ? TYPE_ENUM : TYPE_STRUCT;
    type->name = name;
    type->argument_count = count;
    type->arguments = arena_alloc(p->arena, sizeof(Type *) * count);
    memcpy(type->arguments, arguments, sizeof(Type *) * count);
    return type;
}

static Type *apply_generic_enum(Parser *p, ParserGenericEnum *ge, char *name, Type **arguments, int count) {
    Type *type = arena_alloc(p->arena, sizeof(*type));
    *type = (Type){.kind = TYPE_ENUM, .name = name};
    if (count != ge->type_param_count) {
        parser_report_error_code(p, STILL_E_ARITY, "generic enum '%s' expects %d type arguments, got %d",
                                 name, ge->type_param_count, count);
        return type;
    }
    for (int i = 0; i < count; ++i) {
        if (arguments[i]->is_const_param) {
            parser_report_error_code(p, STILL_E_TYPE, "generic argument %d of enum '%s' must be a type",
                                     i + 1, name);
            return type;
        }
    }
    if ((p->reading_interface || (p->type_parameter_count && !p->type_bindings)) && count)
        return symbolic_application(p, name, arguments, count);
    for (int i = 0; i < ge->inst_count; ++i) {
        ParserEnumInstance *inst = &ge->instances[i];
        int j = 0;
        while (j < count && wky_types_same(arguments[j], inst->arguments[j])) ++j;
        if (j == count) {
            type->name = inst->name;
            return type;
        }
    }
    char *key = parser_instance_name(p, name, arguments, count);
    type->name = key;
    if (p->specialization_depth >= 64 || strlen(key) > 16384) {
        parser_report_error_code(p, STILL_E_TYPE, "generic specialization of enum '%s' grows without a finite limit", name);
        return type;
    }
    ASTNode *template = ge->node;
    if (!template) {
        parser_report_error_code(p, STILL_E_TYPE, "generic enum '%s' must finish its declaration before use", name);
        return type;
    }
    unsigned saved_values = p->value_parameters;
    char **saved_parameters = p->type_parameters;
    Type **saved_bindings = p->type_bindings;
    int saved_count = p->type_parameter_count;
    p->type_parameters = ge->type_params;
    p->type_bindings = arguments;
    p->type_parameter_count = count;
    p->value_parameters = 0;

    /* Forward-register instance before specializing variant payloads for recursion. */
    int en_slot = -1;
    if (PARSER_GROW(p, enums, p->enum_count + 1)) {
        en_slot = p->enum_count++;
        p->enums[en_slot].name = key;
        p->enums[en_slot].variants = NULL;
        p->enums[en_slot].variant_count = 0;
        p->enums[en_slot].node = NULL;
    }
    wky_parser_reserve(p, (void **)&ge->instances, &ge->instances_capacity,
                       ge->inst_count + 1, sizeof(*ge->instances));
    ParserEnumInstance *inst = &ge->instances[ge->inst_count++];
    inst->name = key;
    memcpy(inst->arguments, arguments, sizeof(Type *) * count);

    ASTNode *en = arena_alloc(p->arena, sizeof(*en));
    *en = *template;
    en->next = NULL;
    en->data.enum_decl.name = key;
    en->data.enum_decl.type_param = NULL;
    en->data.enum_decl.type_param_count = 0;
    en->data.enum_decl.fields = NULL;
    en->data.enum_decl.variants = NULL;

    Type *inst_t = arena_alloc(p->arena, sizeof(*inst_t));
    inst_t->kind = TYPE_ENUM;
    inst_t->name = key;

    ++p->specialization_depth;
    EnumVariant *vhead = NULL, **vtail = &vhead;
    ASTNode *fhead = NULL, **ftail = &fhead;
    for (EnumVariant *sv = template->data.enum_decl.variants; sv && !p->had_error; sv = sv->next) {
        EnumVariant *dv = arena_alloc(p->arena, sizeof(*dv));
        *dv = *sv;
        dv->next = NULL;
        for (int pi = 0; pi < sv->payload_count; ++pi)
            dv->payload_types[pi] = parser_specialize_type(p, sv->payload_types[pi]);
        *vtail = dv;
        vtail = &dv->next;

        char *full_name = parser_qualified_name(p, key, "_", dv->name);
        if (PARSER_GROW(p, fn_sigs, p->fn_sig_count + 1)) {
            p->fn_sigs[p->fn_sig_count].name = arena_strdup(p->arena, full_name);
            p->fn_sigs[p->fn_sig_count].ret = inst_t;
            p->fn_sigs[p->fn_sig_count].nparams = dv->payload_count;
            p->fn_sig_count++;
        }
        if (dv->payload_count == 0) {
            Type *i32_t = arena_alloc(p->arena, sizeof(Type));
            i32_t->kind = TYPE_I32;
            ASTNode *lit = arena_alloc(p->arena, sizeof(ASTNode));
            lit->type = NODE_LITERAL;
            lit->data_type = i32_t;
            lit->data.literal.i_val = dv->tag;
            lit->data.literal.i64_val = dv->tag;
            ASTNode *mdecl = arena_alloc(p->arena, sizeof(ASTNode));
            mdecl->type = NODE_VAR_DECL;
            mdecl->data.var_decl.name = arena_strdup(p->arena, full_name);
            mdecl->data.var_decl.init = lit;
            mdecl->data.var_decl.is_const = 1;
            mdecl->data_type = i32_t;
            if (PARSER_GROW(p, decls, p->decl_count + 1)) {
                p->decls[p->decl_count].name = mdecl->data.var_decl.name;
                p->decls[p->decl_count].node = mdecl;
                p->decl_count++;
            }
            *ftail = mdecl;
            ftail = &mdecl->next;
            append_declaration(p, mdecl);
        }
    }
    --p->specialization_depth;

    en->data.enum_decl.variants = vhead;
    en->data.enum_decl.fields = fhead;
    if (en_slot >= 0) {
        p->enums[en_slot].variants = vhead;
        p->enums[en_slot].variant_count = en->data.enum_decl.variant_count;
        p->enums[en_slot].node = en;
    }
    append_declaration(p, en);

    p->type_parameters = saved_parameters;
    p->type_bindings = saved_bindings;
    p->type_parameter_count = saved_count;
    p->value_parameters = saved_values;
    return type;
}

Type *parser_apply_type(Parser *p, char *name, Type **arguments, int count) {
    ParserGenericEnum *ge = generic_enum(p, name);
    if (ge) return apply_generic_enum(p, ge, name, arguments, count);
    ParserGenericStruct *generic = generic_structure(p, name);
    Type *type = arena_alloc(p->arena, sizeof(*type));
    *type = (Type){.kind = TYPE_STRUCT, .name = name};
    if (p->had_error) return type;
    if (generic && count != generic->type_param_count) {
        parser_report_error_code(p, STILL_E_ARITY, "generic struct '%s' expects %d type arguments, got %d",
                                 name, generic->type_param_count, count);
        return type;
    }
    if (generic) {
        for (int i = 0; i < count; ++i) {
            int value_expected = !!(generic->node->data.struct_decl.value_parameters & (1u << i));
            if (value_expected != arguments[i]->is_const_param) {
                parser_report_error_code(p, STILL_E_TYPE, "generic argument %d of '%s' must be a %s",
                    i + 1, name, value_expected ? "compile-time u64 value" : "type");
                return type;
            }
        }
    }
    if ((p->reading_interface || (p->type_parameter_count && !p->type_bindings)) && count)
        return symbolic_application(p, name, arguments, count);
    if (!generic) {
        parser_report_error_code(p, STILL_E_TYPE, "unknown generic struct '%s'", name);
        return type;
    }
    for (int i = 0; i < generic->inst_count; ++i) {
        ParserStructInstance *instance = &generic->instances[i];
        int j = 0;
        while (j < count && wky_types_same(arguments[j], instance->arguments[j])) ++j;
        if (j == count) {
            type->name = instance->name;
            return type;
        }
    }
    char *key = parser_instance_name(p, name, arguments, count);
    type->name = key;

    if (p->specialization_depth >= 64 || strlen(key) > 16384) {
        parser_report_error_code(p, STILL_E_TYPE, "generic specialization of '%s' grows without a finite limit", name);
        return type;
    }
    ASTNode *template = generic->node;
    if (!template->data.struct_decl.fields && !template->data.struct_decl.is_complete) {
        parser_report_error_code(p, STILL_E_TYPE, "generic struct '%s' must finish its declaration before use", name);
        return type;
    }

    unsigned saved_values = p->value_parameters;
    char **saved_parameters = p->type_parameters;
    Type **saved_bindings = p->type_bindings;
    int saved_count = p->type_parameter_count;
    p->type_parameters = generic->type_params;
    p->type_bindings = arguments;
    p->type_parameter_count = count;
    p->value_parameters = template->data.struct_decl.value_parameters;

    int align = template->data.struct_decl.align_bytes;
    if (parser_check_value_constraints(p, template->data.struct_decl.value_constraints, key) &&
        template->data.struct_decl.align_parameter) {
        Type *binding = parser_type_binding(p, template->data.struct_decl.align_parameter);
        uint64_t value = binding ? binding->const_val : 0;
        if (!value || value > 4096 || (value & (value - 1)))
            parser_report_error_code(p, STILL_E_TYPE, "@align for '%s' must be a power of two between 1 and 4096", key);
        else align = (int)value;
    }
    if (p->had_error) {
        p->type_parameters = saved_parameters;
        p->type_bindings = saved_bindings;
        p->type_parameter_count = saved_count;
        p->value_parameters = saved_values;
        return type;
    }

    /* Register the identity before its fields so a recursive pointer can
     * reference this instance. By-value cycles are checked before LLVM. */
    PARSER_GROW(p, struct_names, p->struct_name_count + 1);
    PARSER_GROW(p, struct_nodes, p->struct_name_count + 1);
    ASTNode *structure = arena_alloc(p->arena, sizeof(*structure));
    *structure = *template;
    structure->data.struct_decl.name = key;
    structure->data.struct_decl.type_param_count = 0;
    structure->data.struct_decl.align_bytes = align;
    structure->data.struct_decl.inv_expr = parser_specialize_contract(p, template->data.struct_decl.inv_expr);
    structure->data.struct_decl.fields = NULL;
    p->struct_names[p->struct_name_count] = key;
    p->struct_nodes[p->struct_name_count++] = structure;
    append_declaration(p, structure);

    wky_parser_reserve(p, (void **)&generic->instances, &generic->instances_capacity,
                       generic->inst_count + 1, sizeof(*generic->instances));
    ParserStructInstance *instance = &generic->instances[generic->inst_count++];
    instance->name = key;
    memcpy(instance->arguments, arguments, sizeof(Type *) * count);

    ++p->specialization_depth;
    ASTNode **tail = &structure->data.struct_decl.fields;
    for (ASTNode *field = template->data.struct_decl.fields; field && !p->had_error; field = field->next) {
        ASTNode *copy = arena_alloc(p->arena, sizeof(*copy));
        *copy = *field;
        copy->next = NULL;
        copy->data_type = parser_specialize_type(p, field->data_type);
        *tail = copy;
        tail = &copy->next;
    }
    for (ASTNode *field = structure->data.struct_decl.fields; field && !p->had_error; field = field->next)
        if (field->data.var_decl.default_tokens)
            field->data.var_decl.field_default = parser_read_field_default(p, field->data.var_decl.default_tokens);
    --p->specialization_depth;
    p->type_parameters = saved_parameters;
    p->type_bindings = saved_bindings;
    p->type_parameter_count = saved_count;
    p->value_parameters = saved_values;
    return type;
}

void parser_require_impls(Parser *p, const char *name) {
    const char *separator = strstr(name, "$$");
    if (!separator || separator == name || p->had_error) return;
    size_t prefix = (size_t)(separator - name);
    ParserGenericStruct *generic = NULL;
    for (int i = 0; i < p->generic_struct_count; ++i)
        if (strlen(p->generic_structs[i].name) == prefix && !strncmp(name, p->generic_structs[i].name, prefix)) {
            generic = &p->generic_structs[i];
            break;
        }
    if (!generic) return;
    int index = 0;
    while (index < generic->inst_count && strcmp(generic->instances[index].name, name)) ++index;
    if (index == generic->inst_count || generic->instances[index].impls_seen == p->generic_impl_count) return;
    if (p->specialization_depth >= 64) {
        parser_report_error_code(p, STILL_E_TYPE, "generic impl specialization exceeds the compiler limit");
        return;
    }
    int updated = 0;
    ++p->specialization_depth;
    while (generic->instances[index].impls_seen < p->generic_impl_count && !p->had_error) {
        ParserGenericImpl *impl = &p->generic_impls[generic->instances[index].impls_seen++];
        if (strcmp(impl->struct_name, generic->name)) continue;
        if (impl->type_param_count != generic->type_param_count) {
            parser_report_error_code(p, STILL_E_ARITY, "generic impl type parameters must match struct '%s'", generic->name);
            break;
        }
        // The vector can grow while specializing the signature.
        Type **arguments = arena_alloc(p->arena, sizeof(Type *) * impl->type_param_count);
        memcpy(arguments, generic->instances[index].arguments, sizeof(Type *) * impl->type_param_count);
        if (!parser_requirements_apply(p, impl->node->data.impl.requirements, arguments)) continue;
        if (++p->impl_requests > 4096) {
            parser_report_error_code(p, STILL_E_TYPE, "generic impl specialization exceeds the compiler limit");
            break;
        }
        parser_replay_impl(p, impl->node, generic->name, (char *)name, arguments);
        updated = 1;
    }
    --p->specialization_depth;
    if (updated && !p->had_error)
        for (int i = 0; i < p->generic_impl_count; ++i)
            if (p->generic_impls[i].node->data.impl.is_specialization &&
                !strcmp(p->generic_impls[i].struct_name,generic->name)) {
                parser_merge_specialization(p,name);
                break;
            }
}

void parser_require_lifecycle(Parser *p, const char *name) {
    const char *separator = strstr(name,"$$");
    if (!separator || separator == name) return;
    size_t length = (size_t)(separator - name);
    for (int i = 0; i < p->generic_impl_count; ++i) {
        ParserGenericImpl *impl = &p->generic_impls[i];
        if (strlen(impl->struct_name) != length || strncmp(impl->struct_name,name,length)) continue;
        for (ASTNode *member = impl->node->data.impl.methods; member; member = member->next)
            if (member->type == NODE_FUNC_DECL && member->data.func.is_destructor) {
                parser_require_impls(p,name);
                return;
            }
    }
}
