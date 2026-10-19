#include "internal.h"

void parser_function(Parser *p, ASTNode ***tail, char *prefix, int is_pub) {
	// Attributes directly above `fn` attach to it: @test, @ignore.
	int attr_is_test = 0;
	int attr_is_ignored = 0;
	int attr_noalloc = 0;
	int attr_nocapture = 0;
	int attr_unsafe=0;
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
		if (p->cur.type == TOK_LBRACKET || next.type == TOK_STAR || next.type == TOK_AMP || next.type == TOK_LANGLE ||
			next.type == TOK_IDENTIFIER || parser_is_ident_like(next.type)) {
			ret_type = parser_type(p);
		} else if (next.type == TOK_LPAREN) {
			int is_gen_struct = 0;
			for (int gi = 0; gi < p->generic_struct_count; gi++) {
				if (strcmp(p->generic_structs[gi].name, p->cur.text) == 0) {
					is_gen_struct = 1;
					break;
				}
			}
			if (is_gen_struct) {
				Lexer temp = *p->lexer;
				lexer_next(&temp); // eat '('
				int depth = 1;
				int is_gen_ret = 0;
				Token t = lexer_next(&temp);
				while (t.type != TOK_EOF) {
					if (t.type == TOK_LPAREN) depth++;
					else if (t.type == TOK_RPAREN) {
						depth--;
						if (depth == 0) {
							Token after = lexer_next(&temp);
							if (after.type == TOK_IDENTIFIER || parser_is_ident_like(after.type)) {
								Token after2 = lexer_next(&temp);
								if (after2.type == TOK_LPAREN) {
									is_gen_ret = 1;
								}
							}
							break;
						}
					}
					t = lexer_next(&temp);
				}
				if (is_gen_ret) {
					ret_type = parser_type(p);
				}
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
	while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
		Type *arg_type = NULL;
		char *arg_name = NULL;

		// `self` receiver: bare `self` takes the impl struct by value,
		// `self*` by pointer. The parameter is materialized under the name
		// "self" so bodies read like Rust (`self.age`, `self->age`) with
		// zero ABI difference from an explicit first parameter -- call-site
		// injection already handles exactly this shape.
		if (p->cur.type == TOK_IDENTIFIER && prefix &&
			strcmp(p->cur.text, "self") == 0) {
			parser_advance(p); // 'self'
			int by_ptr = (p->cur.type == TOK_STAR);
			if (by_ptr)
				parser_advance(p);
			Type *st = parser_find_struct_type_by_name(p, prefix);
			if (!st) {
				parser_report_error(p, "`self` used outside of an impl block");
				return;
			}
			Type *t;
			if (by_ptr) {
				// Pointer receiver: TYPE_PTR -> struct type.
				t = arena_alloc(p->arena, sizeof(Type));
				t->kind = TYPE_PTR;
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
				   lexer_peek(p->lexer).type == TOK_COLON) {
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

		ASTNode *arg = arena_alloc(p->arena, sizeof(ASTNode));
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

	ASTNode *fn_node = arena_alloc(p->arena, sizeof(ASTNode));
	fn_node->type = NODE_FUNC_DECL;
	fn_node->line = p->prev.line; // `fn` keyword line, for debug info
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
	fn_node->is_pub = is_pub;
	fn_node->module_name = p->cur_module;
	// Record the signature BEFORE parsing the body so recursive
	// `let x = name(...)` calls inside infer the declared return type.
	// Generic templates (return type is a bare `T`) are excluded: their
	// concrete type only exists per instantiation.
	if (p->fn_sig_count < 512 && (ret_type || is_drip)) {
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
		p->fn_sigs[p->fn_sig_count].nparams = np;
		p->fn_sig_count++;
	}
	int file_declarations=p->decl_count;
	// Register parameters so member/index typing (`argv[0].len`) can see
	// their declared types.
	for (ASTNode *a = args_head; a; a = a->next) {
		if (p->decl_count < 1024) {
			p->decls[p->decl_count].name = a->data.var_decl.name;
			p->decls[p->decl_count].node = a;
			p->decl_count++;
		}
	}
	if (p->decl_count < 1024) {
		p->decls[p->decl_count].name = func_name;
		p->decls[p->decl_count].node = fn_node;
		p->decl_count++;
	}
	fn_node->data.func.body = parser_block(p);
	p->decl_count=file_declarations;
	if (p->decl_count<1024) {
		p->decls[p->decl_count].name=func_name;
		p->decls[p->decl_count++].node=fn_node;
	}
	**tail = fn_node;
	*tail = &fn_node->next;
}
