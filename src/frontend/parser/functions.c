#include "internal.h"

void parser_function(Parser *p, ASTNode ***tail, char *prefix, int is_pub) {
	Token declaration=p->cur;
	// Attributes directly above `fn` attach to it: @test, @ignore.
	int attr_is_test = 0;
	int attr_is_ignored = 0;
	int attr_noalloc = 0;
	int attr_nocapture = 0;
	int attr_unsafe=0;
    int constructor = 0, destructor = 0, c_abi = 0;
	unsigned fp_permissions = 0;
	while (p->cur.type == TOK_ATTRIBUTE) {
		if (strcmp(p->cur.text, "test") == 0)
			attr_is_test = 1;
		else if (strcmp(p->cur.text, "ignore") == 0)
			attr_is_ignored = 1;
		else if (strcmp(p->cur.text, "noalloc") == 0)
			attr_noalloc = 1;
		else if (strcmp(p->cur.text,"nocapture")==0)
			attr_nocapture=1;
		else if (!strcmp(p->cur.text,"unsafe")) attr_unsafe=1;
        else if (!strcmp(p->cur.text,"construct")) constructor=1;
        else if (!strcmp(p->cur.text,"destroy")) destructor=1;
        else if (!strcmp(p->cur.text,"c_abi")) c_abi=1;
		else if (strcmp(p->cur.text, "fp_contract") == 0)
			fp_permissions |= 1;
		else if (strcmp(p->cur.text, "fp_reassoc") == 0)
			fp_permissions |= 2;
		else if (strcmp(p->cur.text, "fp_finite") == 0)
			fp_permissions |= 4;
		else {
			parser_report_error(p, "Unknown function attribute");
			return;
		}
		parser_advance(p);
	}
	if (p->cur.type == TOK_PUB) { is_pub = 1; parser_advance(p); }
	int is_pure = (p->cur.type == TOK_PURE);
	if (is_pure)
		parser_advance(p);
	if (p->cur.type==TOK_IDENTIFIER && !strcmp(p->cur.text,"unsafe")) { attr_unsafe=1; parser_advance(p); }
	parser_consume(p, TOK_FN, "Expected 'fn'");

    char **parameters = NULL;
    int parameter_count = 0;
    if (!prefix && parser_keyword(p, "generic")) {
        parser_advance(p);
        parser_consume(p, TOK_LPAREN, "Expected '(' after generic");
        parameters = arena_alloc(p->arena, 8 * sizeof(*parameters));
        do {
            if (p->cur.type == TOK_COMMA) parser_advance(p);
            if (parameter_count == 8) {
                parser_report_error_code(p, STILL_E_ARITY, "generic functions support up to eight type parameters");
                break;
            }
            char *name = p->cur.text;
            parser_consume(p, TOK_IDENTIFIER, "Expected generic type parameter");
            for (int i = 0; i < parameter_count; ++i)
                if (!strcmp(parameters[i], name)) parser_report_error_code(p, STILL_E_SCOPE, "duplicate type parameter '%s'", name);
            parameters[parameter_count++] = name;
        } while (!p->had_error && p->cur.type == TOK_COMMA);
        parser_consume(p, TOK_RPAREN, "Expected ')' after generic parameters");
        p->type_parameters = parameters;
        p->type_parameter_count = parameter_count;
    }

	int is_drip = (p->cur.type == TOK_DRIP);
	if (is_drip)
		parser_advance(p);

	Type *ret_type = NULL;
	if (p->cur.type == TOK_LPAREN) {
		Lexer temp = *p->lexer;
		Token t = lexer_next(&temp);
		int depth = 1;
		int is_tuple_ret = 0;
		while (t.type != TOK_EOF) {
			if (t.type == TOK_LPAREN) depth++;
			else if (t.type == TOK_RPAREN) {
				depth--;
				if (depth == 0) {
					Token after = lexer_next(&temp);
					if (after.type == TOK_IDENTIFIER || parser_is_ident_like(after.type)) {
						is_tuple_ret = 1;
					}
					break;
				}
			}
			t = lexer_next(&temp);
		}
		if (is_tuple_ret) {
			ret_type = parser_type(p);
		}
	} else if (parser_is_type_token(p->cur.type)) {
		Token next = lexer_peek(p->lexer);
		if (p->cur.type == TOK_LBRACKET || next.type == TOK_STAR || next.type == TOK_AMP || next.type == TOK_LANGLE || next.type == TOK_COLON ||
			next.type == TOK_IDENTIFIER || parser_is_ident_like(next.type)) {
			ret_type = parser_type(p);
		} else if (next.type == TOK_LPAREN) {
			Lexer look = *p->lexer;
			lexer_next(&look);
			int depth = 1;
			Token token = lexer_next(&look);
			int starts_receiver = prefix && token.type == TOK_IDENTIFIER && !strcmp(token.text, "self");
			TokenType previous = TOK_LPAREN;
			while (token.type != TOK_EOF && token.type != TOK_LBRACE &&
				token.type != TOK_SEMICOLON && token.type != TOK_ERROR) {
				// A parameter label distinguishes "fn create(T x) Box(T)"
				// from a type-first return header. Empty lists are parameters.
				if (depth == 1 && (token.type == TOK_IDENTIFIER || parser_is_ident_like(token.type)) &&
					(parser_is_type_token(previous) || previous == TOK_STAR || previous == TOK_AMP ||
					 previous == TOK_RPAREN || previous == TOK_RBRACKET || previous == TOK_RANGLE || previous == TOK_SHR))
					break;
				if (token.type == TOK_LPAREN) ++depth;
				if (token.type == TOK_RPAREN && --depth == 0) break;
				previous = token.type;
				token = lexer_next(&look);
			}
			if (!depth && previous != TOK_LPAREN && !starts_receiver) {
				token = lexer_next(&look);
				while (token.type == TOK_COLON && lexer_peek(&look).type == TOK_COLON) {
					lexer_next(&look);
					lexer_next(&look); // projected type name
					token = lexer_next(&look);
				}
				while (token.type == TOK_STAR || token.type == TOK_AMP) token = lexer_next(&look);
				if ((token.type == TOK_IDENTIFIER || parser_is_ident_like(token.type)) &&
					lexer_next(&look).type == TOK_LPAREN) ret_type = parser_type(p);
			}
		}
	}
	char *func_name = p->cur.text;
	if (prefix) {
		size_t len = strlen(prefix) + strlen(func_name) + 4;
		char *mangled = arena_alloc(p->arena, len);
		snprintf(mangled, len, "%s__%s", prefix, func_name);
		func_name = mangled;
	}
	if (parser_is_ident_like(p->cur.type))
		parser_advance(p);
	else
		parser_consume(p, TOK_IDENTIFIER, "Expected func name");
	parser_consume(p, TOK_LPAREN, "Expected '('");

	ASTNode *args_head = NULL;
	ASTNode **args_tail = &args_head;
	int has_receiver = 0;
	while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
		Type *arg_type = NULL;
		char *arg_name = NULL;
		int borrowed = p->cur.type == TOK_ATTRIBUTE && !strcmp(p->cur.text,"borrow");
		if (borrowed) parser_advance(p);

		// The impl header supplies the nominal type of `self`, even when
		// the struct is declared later. The declaration pass validates it.
		if (p->cur.type == TOK_IDENTIFIER && prefix &&
			strcmp(p->cur.text, "self") == 0) {
			if (args_head) {
				parser_report_error(p, "the self receiver must be the first parameter");
				return;
			}
			has_receiver = 1;
			parser_advance(p); // 'self'
			int by_ptr = (p->cur.type == TOK_STAR);
			if (by_ptr)
				parser_advance(p);
			Type *st = arena_alloc(p->arena, sizeof(*st));
			st->kind = TYPE_STRUCT;
			st->name = prefix;
			Type *t;
			if (by_ptr) {
				// Pointer receiver: TYPE_PTR -> struct type.
				t = arena_alloc(p->arena, sizeof(Type));
				t->kind = TYPE_PTR;
				t->borrowed = borrowed || !attr_unsafe;
				t->name = NULL;
				t->inner = st;
			} else {
				t = st;
			}
			arg_type = t;
			arg_name = "self";
			// Optional explicit alias (`self* v`): renames the binding so
			// bodies can keep C-style `v->x` spellings.
			if (p->cur.type == TOK_IDENTIFIER &&
				lexer_peek(p->lexer).type != TOK_DOT) {
				arg_name = p->cur.text;
				parser_advance(p);
			}
		} else if (p->cur.type == TOK_IDENTIFIER &&
				   lexer_peek(p->lexer).type == TOK_COLON && !parser_peek_projection(p)) {
			parser_report_declaration_style_error(p);
			return;
		} else if (parser_is_type_token(p->cur.type) || p->cur.type == TOK_LPAREN) {
			arg_type = parser_type(p);
			arg_name = p->cur.text;
			parser_consume(p, TOK_IDENTIFIER, "Arg name");
		} else {
			parser_report_error(p, "Expected 'Type name' parameter");
			return;
		}
		if (borrowed) {
			if (arg_type->kind != TYPE_PTR || !arg_type->inner || arg_type->inner->kind != TYPE_STRUCT ||
			    is_drip || c_abi) {
				parser_report_error_code(p,STILL_E_TYPE,"@borrow requires a struct pointer in a Whisky function");
				return;
			}
			arg_type->borrowed = 1;
		}

		ASTNode *arg = arena_alloc(p->arena, sizeof(ASTNode));
		for (ASTNode *previous=args_head; previous; previous=previous->next)
			if (!strcmp(previous->data.var_decl.name,arg_name)) {
				parser_report_error_code(p,STILL_E_SCOPE,"duplicate parameter '%s'",arg_name); return;
			}
		arg->type = NODE_VAR_DECL;
		arg->data.var_decl.name = arg_name;
		arg->data_type = arg_type;
		*args_tail = arg;
		args_tail = &arg->next;
		if (p->cur.type == TOK_COMMA)
			parser_advance(p);
	}

	parser_consume(p, TOK_RPAREN, "Expected ')'");

	if (!ret_type) {
		if (p->cur.type == TOK_ARROW) {
			parser_advance(p);
			ret_type = parser_type(p);
		} else if (p->cur.type == TOK_LPAREN) {
			ret_type = parser_type(p);
		} else if (parser_is_type_token(p->cur.type) && p->cur.type != TOK_LBRACE && p->cur.type != TOK_SEMICOLON) {
			ret_type = parser_type(p);
		}
	}

    TypeRequirement *requirements = parameter_count ? parser_type_requirements(p, parameters, parameter_count) : NULL;

	if (!ret_type) { ret_type=arena_alloc(p->arena,sizeof(*ret_type)); ret_type->kind=TYPE_I32; }
	ASTNode *fn_node = arena_alloc(p->arena, sizeof(ASTNode));
	fn_node->type = NODE_FUNC_DECL;
	fn_node->line = declaration.line;
	fn_node->declaration_offset = declaration.pos + 1;
	fn_node->data.func.is_pure = is_pure;
	fn_node->data.func.is_unsafe=attr_unsafe;
	fn_node->data.func.is_drip = is_drip;
	fn_node->data.func.is_test = attr_is_test;
	fn_node->data.func.is_ignored = attr_is_ignored;
	fn_node->data.func.is_noalloc = attr_noalloc;
	fn_node->data.func.is_nocapture = attr_nocapture;
	fn_node->data.func.fp_permissions = fp_permissions;
	fn_node->data.func.name = func_name;
	fn_node->data.func.ret_type = ret_type;
	fn_node->data.func.args = args_head;
	fn_node->data.func.has_receiver = has_receiver ||
		(prefix && args_head && !strcmp(args_head->data.var_decl.name,"self"));
    if ((constructor || destructor) && (!prefix || p->reading_interface || (constructor && destructor) ||
        is_drip || attr_is_test || (destructor && (attr_unsafe || is_pure || ret_type->kind != TYPE_VOID ||
            !args_head || args_head->next || !args_head->data_type->borrowed ||
            args_head->data_type->kind != TYPE_PTR || !has_receiver)))) {
        parser_report_error_code(p, STILL_E_TYPE,
            "lifecycle hooks require a constructor or safe void destructor with only self* in a struct impl");
        return;
    }
    if (constructor && (args_head && fn_node->data.func.has_receiver)) {
        parser_report_error_code(p, STILL_E_TYPE, "constructor must be an associated function");
        return;
    }
    fn_node->data.func.is_constructor = constructor;
    fn_node->data.func.is_destructor = destructor;
    if (c_abi && (!is_pub || prefix || p->reading_interface || parameter_count || is_drip || attr_is_test ||
        !strcmp(func_name,"main"))) {
        parser_report_error_code(p, STILL_E_TYPE, "@c_abi requires a public, concrete top-level function other than main");
        return;
    }
    fn_node->data.func.is_c_abi = c_abi;

	if (is_drip && (p->reading_interface || (args_head && args_head->data_type->borrowed))) {
		parser_report_error(p,"coroutines require a checked ref receiver instead of borrowing self* across suspension");
		return;
	}
	fn_node->is_pub = is_pub;
	fn_node->module_name = p->cur_module;
	if (p->reading_interface) {
		parser_consume(p, TOK_SEMICOLON, "Expected ';' after interface method signature");
		**tail = fn_node;
		*tail = &fn_node->next;
		return;
	}
    if (parameters) {
        if (is_drip || attr_is_test) {
            parser_report_error_code(p, STILL_E_TYPE, "explicit generic functions cannot be coroutine or test entry points");
            return;
        }
        fn_node->data.func.type_params = parameters;
        fn_node->data.func.type_param_count = parameter_count;
        fn_node->data.func.requirements = requirements;
        parser_defer_body(p, fn_node);
        PARSER_GROW(p, generic_functions, p->generic_function_count + 1);
        p->generic_functions[p->generic_function_count++] = fn_node;
        p->type_parameters = NULL;
        p->type_parameter_count = 0;
        return;
    }

	// Record the signature BEFORE parsing the body so recursive
	// `let x = name(...)` calls inside infer the declared return type.
	// Generic templates (return type is a bare `T`) are excluded: their
	// concrete type only exists per instantiation.
	if (PARSER_GROW(p, fn_sigs, p->fn_sig_count + 1) && (ret_type || is_drip)) {
		int np = 0;
		for (ASTNode *a = args_head; a; a = a->next)
			np++;
		p->fn_sigs[p->fn_sig_count].name = func_name;
	p->fn_sigs[p->fn_sig_count].ret = ret_type;
	if (is_drip) {
		Type *handle=arena_alloc(p->arena,sizeof(*handle)); handle->kind=TYPE_HANDLE;
		p->fn_sigs[p->fn_sig_count].ret=handle;
	}
	p->fn_sigs[p->fn_sig_count].parameters = args_head;
	p->fn_sigs[p->fn_sig_count].declaration = fn_node;
		p->fn_sigs[p->fn_sig_count].nparams = np;
		p->fn_sig_count++;
	}
	int file_declarations=p->decl_count;
	// Register parameters so member/index typing (`argv[0].len`) can see
	// their declared types.
	for (ASTNode *a = args_head; a; a = a->next) {
		if (PARSER_GROW(p, decls, p->decl_count + 1)) {
			p->decls[p->decl_count].name = a->data.var_decl.name;
			p->decls[p->decl_count].node = a;
			p->decl_count++;
		}
	}
	if (PARSER_GROW(p, decls, p->decl_count + 1)) {
		p->decls[p->decl_count].name = func_name;
		p->decls[p->decl_count].node = fn_node;
		p->decl_count++;
	}
	if (p->declarations_only) parser_defer_body(p,fn_node);
	else fn_node->data.func.body = parser_block(p);
	p->decl_count=file_declarations;
	if (PARSER_GROW(p, decls, p->decl_count + 1)) {
		p->decls[p->decl_count].name=func_name;
		p->decls[p->decl_count++].node=fn_node;
	}
	**tail = fn_node;
	*tail = &fn_node->next;
}
