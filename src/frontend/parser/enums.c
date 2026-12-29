#include "internal.h"

int parser_is_enum_name(Parser *p, const char *name) {
	if (!name) return 0;
	for (int i = 0; i < p->enum_count; i++) {
		if (p->enums[i].name && strcmp(p->enums[i].name, name) == 0)
			return 1;
	}
	return 0;
}

int parser_is_generic_enum_name(Parser *p, const char *name) {
	if (!name) return 0;
	for (int i = 0; i < p->generic_enum_count; i++) {
		if (p->generic_enums[i].name && strcmp(p->generic_enums[i].name, name) == 0)
			return 1;
	}
	return 0;
}

EnumVariant *parser_find_enum_variant_in_parser(Parser *p, const char *enum_name, const char *variant_name) {
	if (!variant_name) return NULL;
	for (int i = 0; i < p->enum_count; i++) {
		if (enum_name && p->enums[i].name && strcmp(p->enums[i].name, enum_name) != 0)
			continue;
		for (EnumVariant *ev = p->enums[i].variants; ev; ev = ev->next) {
			if (ev->name && strcmp(ev->name, variant_name) == 0)
				return ev;
		}
	}
	return NULL;
}

const char *parser_find_enum_name_by_variant(Parser *p, const char *variant_name) {
	if (!variant_name) return NULL;
	for (int i = 0; i < p->enum_count; i++) {
		for (EnumVariant *ev = p->enums[i].variants; ev; ev = ev->next) {
			if (ev->name && strcmp(ev->name, variant_name) == 0)
				return p->enums[i].name;
		}
	}
	return NULL;
}

// `enum Name { A, B = 5, C }` -- a scoped set of i32 constants. Members
// desugar to plain `const i32 Name_member = v;` declarations, so codegen
// needs no new machinery: they fold like any other const, work as array
// lengths, and cost nothing at runtime. Auto-increment continues from the
// last explicit value (C rules).
void parser_enum(Parser *p, ASTNode ***tail) {
	const char *module = p->cur_module;
	parser_advance(p); // eat `enum`
	char *name = p->cur.text;
	parser_consume(p, TOK_IDENTIFIER, "Expected enum name");
	char *type_params[8] = {0};
	unsigned value_parameters = 0;
	int type_param_count = (p->cur.type == TOK_LANGLE)
		? parser_generic_parameters(p, type_params, &value_parameters, "generic enums support up to 8 type parameters")
		: 0;
	if (value_parameters) {
		parser_report_error_code(p, STILL_E_TYPE, "generic enum '%s' does not support compile-time value parameters", name);
		return;
	}
	parser_consume(p, TOK_LBRACE, "Expected '{' after enum name");

	long next_value = 0;
	ASTNode *fields_head = NULL;
	ASTNode **fields_tail = &fields_head;
	ASTNode ***outer_tail = tail; // keep the program-chain handle handy

	EnumVariant *variants_head = NULL;
	EnumVariant **variants_tail = &variants_head;
	int variant_count = 0;

	Type *en_t = arena_alloc(p->arena, sizeof(Type));
	en_t->kind = TYPE_ENUM;
	en_t->name = name;

	/* Forward-register enum name so recursive payloads like `owner<IntList>` or
	 * `owner<List<T>>` resolve as TYPE_ENUM. */
	int en_slot = -1;
	int ge_slot = -1;
	char **saved_tp = p->type_parameters;
	Type **saved_tb = p->type_bindings;
	int saved_tpc = p->type_parameter_count;
	unsigned saved_vp = p->value_parameters;
	if (type_param_count > 0) {
		if (PARSER_GROW(p, generic_enums, p->generic_enum_count + 1)) {
			ge_slot = p->generic_enum_count++;
			memset(&p->generic_enums[ge_slot], 0, sizeof(p->generic_enums[ge_slot]));
			p->generic_enums[ge_slot].name = name;
			p->generic_enums[ge_slot].type_param = type_params[0];
			p->generic_enums[ge_slot].type_param_count = type_param_count;
			for (int tpi = 0; tpi < type_param_count; tpi++)
				p->generic_enums[ge_slot].type_params[tpi] = type_params[tpi];
		}
		p->type_parameters = type_params;
		p->type_bindings = NULL;
		p->type_parameter_count = type_param_count;
		p->value_parameters = 0;
	} else if (PARSER_GROW(p, enums, p->enum_count + 1)) {
		en_slot = p->enum_count++;
		p->enums[en_slot].name = name;
		p->enums[en_slot].variants = NULL;
		p->enums[en_slot].variant_count = 0;
		p->enums[en_slot].node = NULL;
	}

	while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
		int is_from = 0;
		int attr_list = 0;
		while (!p->had_error && parser_next_attr(p, &attr_list)) {
			if (!strcmp(p->cur.text, "from")) {
				is_from = 1;
				parser_advance(p);
			} else {
				parser_report_error_code(p, STILL_E_TYPE,
					"unsupported attribute '@%s' on enum variant", p->cur.text);
				return;
			}
		}
		char *member = p->cur.text;
		parser_consume(p, TOK_IDENTIFIER, "Expected enum member name");

		Type *payload_types[16];
		char *payload_names[16];
		int payload_count = 0;

		if (p->cur.type == TOK_LPAREN) {
			parser_advance(p); // eat '('
			while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
				Type *pt = parser_type(p);
				char *pname = NULL;
				if (p->cur.type == TOK_IDENTIFIER) {
					pname = p->cur.text;
					parser_advance(p);
				}
				if (payload_count == 16) { parser_report_error_code(p,STILL_E_ARITY,"enum variants support up to 16 payload fields"); break; }
				payload_types[payload_count] = pt;
				payload_names[payload_count] = pname;
				payload_count++;
				if (p->cur.type == TOK_COMMA)
					parser_advance(p);
				else
					break;
			}
			parser_consume(p, TOK_RPAREN, "Expected ')' after variant payload");
		}
		if (is_from) {
			if (payload_count != 1) {
				parser_report_error_code(p, STILL_E_TYPE,
					"@from variant '%s.%s' must have exactly one payload field", name, member);
				return;
			}
			for (EnumVariant *prev = variants_head; prev; prev = prev->next) {
				if (prev->is_from && prev->payload_count == 1 &&
				    wky_types_same(prev->payload_types[0], payload_types[0])) {
					parser_report_error_code(p, STILL_E_TYPE,
						"duplicate @from variant for the same source type in enum '%s' ('%s' and '%s')",
						name, prev->name, member);
					return;
				}
			}
		}

		long value = next_value;
		if (p->cur.type == TOK_ASSIGN) {
			parser_advance(p);
			int negative = 0;
			if (p->cur.type == TOK_MINUS) {
				negative = 1;
				parser_advance(p);
			}
			if (p->cur.type != TOK_INT_LIT) {
				parser_report_error(p, "Enum member value must be an integer literal");
				if (p->cur.type != TOK_COMMA && p->cur.type != TOK_RBRACE)
					parser_advance(p);
				value = next_value;
			} else {
				value = atol(p->cur.text);
				if (negative)
					value = -value;
				parser_advance(p);
			}
		}
		next_value = value + 1;

		char *full_name=parser_qualified_name(p,name,"_",member);

		// Record EnumVariant
		EnumVariant *ev = arena_alloc(p->arena, sizeof(EnumVariant));
		ev->name = member;
		ev->tag = (int)value;
		ev->payload_count = payload_count;
		ev->is_from = is_from;
		for (int i = 0; i < payload_count; i++) {
			ev->payload_types[i] = payload_types[i];
			ev->payload_names[i] = payload_names[i];
		}
		*variants_tail = ev;
		variants_tail = &ev->next;
		variant_count++;

		// Register constructor signatures (concrete enums only; generic enums emit per instantiation).
		if (type_param_count == 0) {
			if (PARSER_GROW(p, fn_sigs, p->fn_sig_count + 1)) {
				p->fn_sigs[p->fn_sig_count].name = arena_strdup(p->arena, full_name);
				p->fn_sigs[p->fn_sig_count].ret = en_t;
				p->fn_sigs[p->fn_sig_count].nparams = payload_count;
				p->fn_sig_count++;
			}
			if (PARSER_GROW(p, fn_sigs, p->fn_sig_count + 1)) {
				p->fn_sigs[p->fn_sig_count].name = arena_strdup(p->arena, member);
				p->fn_sigs[p->fn_sig_count].ret = en_t;
				p->fn_sigs[p->fn_sig_count].nparams = payload_count;
				p->fn_sig_count++;
			}
		}

		if (payload_count == 0 && type_param_count == 0) {
			Type *i32_t = arena_alloc(p->arena, sizeof(Type));
			i32_t->kind = TYPE_I32;

			ASTNode *lit = arena_alloc(p->arena, sizeof(ASTNode));
			lit->type = NODE_LITERAL;
			lit->data_type = i32_t;
			lit->data.literal.i_val = (int)value;
			lit->data.literal.i64_val = value;

			ASTNode *member_decl = arena_alloc(p->arena, sizeof(ASTNode));
			member_decl->type = NODE_VAR_DECL;
			member_decl->data.var_decl.name =
				arena_alloc(p->arena, strlen(full_name) + 1);
			strcpy(member_decl->data.var_decl.name, full_name);
			member_decl->data.var_decl.init = lit;
			member_decl->data.var_decl.is_const = 1;
			member_decl->data_type = i32_t;

			if (PARSER_GROW(p,decls,p->decl_count+1)) {
				p->decls[p->decl_count].name = member_decl->data.var_decl.name;
				p->decls[p->decl_count].node = member_decl;
				p->decl_count++;
			}

			*fields_tail = member_decl;
			fields_tail = &member_decl->next;

			**outer_tail = member_decl;
			*outer_tail = &member_decl->next;
		}

		if (p->cur.type == TOK_COMMA)
			parser_advance(p);
		else
			break;
	}
	parser_consume(p, TOK_RBRACE, "Expected '}' after enum members");
	if (p->cur.type == TOK_SEMICOLON)
		parser_advance(p);

	p->type_parameters = saved_tp;
	p->type_bindings = saved_tb;
	p->type_parameter_count = saved_tpc;
	p->value_parameters = saved_vp;

	ASTNode *en = arena_alloc(p->arena, sizeof(ASTNode));
	en->type = NODE_ENUM_DECL;
	en->module_name = module;
	en->data.enum_decl.name = name;
	en->data.enum_decl.fields = fields_head;
	en->data.enum_decl.variants = variants_head;
	en->data.enum_decl.variant_count = variant_count;
	en->data.enum_decl.type_param = type_param_count ? type_params[0] : NULL;
	en->data.enum_decl.type_param_count = type_param_count;
	for (int tpi = 0; tpi < type_param_count; tpi++)
		en->data.enum_decl.type_params[tpi] = type_params[tpi];

	if (ge_slot >= 0) {
		p->generic_enums[ge_slot].variants = variants_head;
		p->generic_enums[ge_slot].variant_count = variant_count;
		p->generic_enums[ge_slot].node = en;
	}
	if (en_slot >= 0) {
		p->enums[en_slot].variants = variants_head;
		p->enums[en_slot].variant_count = variant_count;
		p->enums[en_slot].node = en;
	}

	**outer_tail = en;
	*outer_tail = &en->next;
}
