#include "internal.h"

static int parser_generic_type_decl_follows(Lexer *lexer, TokenType opening);

void parser_register_dependencies(Parser *p, ASTNode *expr,
								  ASTNode *orbit_node) {
	if (!expr)
		return;
	if (expr->type == NODE_VAR_REF) {
		ASTNode *src = parser_find_decl(p, expr->data.var_ref.name);
		if (src) {
			Dependency *dep = arena_alloc(p->arena, sizeof(Dependency));
			dep->dependent_node = orbit_node;
			dep->logic_expr = orbit_node->data.var_decl.init;
			dep->next = src->dependents;
			src->dependents = dep;
		}
	}
	if (expr->type == NODE_BINARY_OP) {
		parser_register_dependencies(p, expr->data.bin_op.left, orbit_node);
		parser_register_dependencies(p, expr->data.bin_op.right, orbit_node);
	}
}

ASTNode *parser_destructuring_let(Parser *p) {
	parser_consume(p, TOK_AUTO, "Expected 'auto'");
	char *named_struct = NULL;
	int is_tuple = 0;

	if (p->cur.type == TOK_LPAREN) {
		is_tuple = 1;
		parser_advance(p);
	} else if (p->cur.type == TOK_IDENTIFIER) {
		named_struct = p->cur.text;
		parser_advance(p);
		parser_consume(p, TOK_LBRACE, "Expected '{' after struct name in destructuring auto");
	} else if (p->cur.type == TOK_LBRACE) {
		parser_advance(p);
	} else {
		parser_report_error(p, "Expected '{' or '(' after 'auto'");
		return NULL;
	}

	struct {
		char *field_name;
		char *var_name;
	} items[32];
	int item_count = 0;

	if (is_tuple) {
		while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
			char *vname = p->cur.text;
			parser_consume(p, TOK_IDENTIFIER, "Expected variable name in tuple destructuring");
			if (p->cur.type == TOK_COLON) {
				parser_report_declaration_style_error(p);
				return NULL;
			}
			if (item_count == 32) { parser_report_error_code(p,STILL_E_ARITY,"destructuring supports up to 32 bindings"); return NULL; }
			items[item_count].field_name = NULL;
			items[item_count].var_name = vname;
			item_count++;
			if (p->cur.type == TOK_COMMA)
				parser_advance(p);
			else
				break;
		}
		parser_consume(p, TOK_RPAREN, "Expected ')' in tuple destructuring");
	} else {
		while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
			char *fname = p->cur.text;
			parser_consume(p, TOK_IDENTIFIER, "Expected field name in struct destructuring");
			char *vname = fname;
			if (p->cur.type == TOK_COLON) {
				parser_advance(p);
				// A colon in a struct pattern renames a field, like a
				// struct literal label; the binding's type is inferred.
				vname = p->cur.text;
				parser_consume(p, TOK_IDENTIFIER, "Expected binding name after field label");
				if (p->cur.type == TOK_COLON) {
					parser_report_declaration_style_error(p);
					return NULL;
				}
			}
			if (item_count == 32) { parser_report_error_code(p,STILL_E_ARITY,"destructuring supports up to 32 bindings"); return NULL; }
			items[item_count].field_name = fname;
			items[item_count].var_name = vname;
			item_count++;
			if (p->cur.type == TOK_COMMA)
				parser_advance(p);
			else
				break;
		}
		parser_consume(p, TOK_RBRACE, "Expected '}' in struct destructuring");
	}

	parser_consume(p, TOK_ASSIGN, "Expected '=' in destructuring auto");
	ASTNode *rhs = parser_expr(p);
	parser_consume(p, TOK_SEMICOLON, "Expected ';' after destructuring auto");

	if (rhs && rhs->type == NODE_SLICE_SPLIT && !rhs->data.slice_split.is_fallible) {
		if (!is_tuple || item_count != 2 || !strcmp(items[0].var_name, items[1].var_name)) {
			parser_report_error_code(p, STILL_E_TYPE, "split_at needs two distinct tuple bindings");
			return NULL;
		}
		Type *elem_view = rhs->data.slice_split.view_type ? rhs->data.slice_split.view_type : rhs->data_type;
		ASTNode **bindings[] = {&rhs->data.slice_split.left, &rhs->data.slice_split.right};
		for (int i = 0; i < 2; ++i) {
			ASTNode *decl = arena_alloc(p->arena, sizeof(*decl));
			decl->type = NODE_VAR_DECL;
			decl->line = rhs->line;
			decl->data.var_decl.name = items[i].var_name;
			decl->data_type = elem_view;
			*bindings[i] = decl;
			PARSER_GROW(p, decls, p->decl_count + 1);
			p->decls[p->decl_count++] = (ParserDeclaration){items[i].var_name, decl};
		}
		return rhs;
	}

	static int s_destruct_id = 0;
	char tmp_name[64];
	snprintf(tmp_name, sizeof(tmp_name), "__destruct_%d", ++s_destruct_id);
	char *tmp_var = arena_strdup(p->arena, tmp_name);

	Type *st_type = NULL;
	if (named_struct) {
		st_type = parser_find_struct_type_by_name(p, named_struct);
	}
	if (!st_type && rhs->data_type) {
		st_type = rhs->data_type;
	}
	if (!st_type && rhs->type == NODE_VAR_REF) {
		ASTNode *rdecl = parser_find_decl(p, rhs->data.var_ref.name);
		if (rdecl && rdecl->data_type)
			st_type = rdecl->data_type;
	}
	if (!st_type) {
		st_type = parser_deduce_node_type(p, rhs);
	}
	if (st_type && !rhs->data_type) {
		rhs->data_type = st_type;
	}

	ASTNode *tmp_decl = arena_alloc(p->arena, sizeof(ASTNode));
	tmp_decl->type = NODE_VAR_DECL;
	tmp_decl->data.var_decl.name = tmp_var;
	tmp_decl->data.var_decl.init = rhs;
	tmp_decl->data.var_decl.is_const = 0;
	tmp_decl->data.var_decl.is_orbit = 0;
	tmp_decl->data_type = rhs->data_type ? rhs->data_type : st_type;

	if (PARSER_GROW(p, decls, p->decl_count + 1)) {
		p->decls[p->decl_count].name = tmp_var;
		p->decls[p->decl_count].node = tmp_decl;
		p->decl_count++;
	}

	ASTNode *head = tmp_decl;
	ASTNode *cur = head;

	for (int i = 0; i < item_count; i++) {
		ASTNode *tmp_ref = arena_alloc(p->arena, sizeof(ASTNode));
		tmp_ref->type = NODE_VAR_REF;
		tmp_ref->data.var_ref.name = tmp_var;
		tmp_ref->data_type = tmp_decl->data_type;

		ASTNode *val_expr = NULL;
		const char *fld = items[i].field_name;

		if (is_tuple && !fld) {
			if (st_type && st_type->kind == TYPE_STRUCT && st_type->name) {
				for (int si = 0; si < p->struct_name_count; si++) {
					if (strcmp(p->struct_names[si], st_type->name) == 0) {
						ASTNode *f = p->struct_nodes[si]->data.struct_decl.fields;
						for (int fi = 0; fi < i && f; fi++)
							f = f->next;
						if (f)
							fld = f->data.var_decl.name;
						break;
					}
				}
				if (!fld) {
					char num_buf[16];
					snprintf(num_buf, sizeof(num_buf), "_%d", i);
					fld = arena_strdup(p->arena, num_buf);
				}
			}
		}

		if (fld) {
			ASTNode *mem = arena_alloc(p->arena, sizeof(ASTNode));
			mem->type = NODE_MEMBER_ACCESS;
			mem->data.member_access.object = tmp_ref;
			mem->data.member_access.member = (char *)fld;
			if (st_type)
				mem->data_type = parser_find_field_type(p, st_type, fld);
			val_expr = parser_field_access(p, mem);
		} else {
			ASTNode *idx = arena_alloc(p->arena, sizeof(ASTNode));
			idx->type = NODE_LITERAL;
			idx->data_type = arena_alloc(p->arena, sizeof(Type));
			idx->data_type->kind = TYPE_I32;
			idx->data.literal.i_val = i;
			idx->data.literal.i64_val = i;

			ASTNode *arr_idx = arena_alloc(p->arena, sizeof(ASTNode));
			arr_idx->type = NODE_INDEX;
			arr_idx->data.index.object = tmp_ref;
			arr_idx->data.index.index = idx;
			if (st_type && (st_type->kind == TYPE_ARRAY || st_type->kind == TYPE_SLICE))
				arr_idx->data_type = st_type->inner;
			val_expr = arr_idx;
		}

		ASTNode *var_node = arena_alloc(p->arena, sizeof(ASTNode));
		var_node->type = NODE_VAR_DECL;
		var_node->data.var_decl.name = items[i].var_name;
		var_node->data.var_decl.init = val_expr;
		var_node->data.var_decl.is_const = 0;
		var_node->data.var_decl.is_orbit = 0;
		var_node->data_type = val_expr->data_type;

		if (PARSER_GROW(p, decls, p->decl_count + 1)) {
			p->decls[p->decl_count].name = items[i].var_name;
			p->decls[p->decl_count].node = var_node;
			p->decl_count++;
		}

		cur->next = var_node;
		cur = var_node;
	}

	return head;
}

// Inspect only tokens: speculative type parsing can instantiate structs and
// mutate the declaration table. Stop at statement boundaries on malformed input.
int parser_peek_projection(Parser *p) {
	Lexer look = *p->lexer;
	return lexer_next(&look).type == TOK_COLON && lexer_next(&look).type == TOK_COLON;
}

static int parser_generic_type_decl_follows(Lexer *lexer, TokenType opening) {
	Lexer look = *lexer;
	lexer_next(&look); // '<' or '(' after the type name
	int depth = 1;
	for (;;) {
		Token token = lexer_next(&look);
		if (token.type == TOK_EOF || token.type == TOK_ERROR ||
			token.type == TOK_SEMICOLON || token.type == TOK_LBRACE ||
			token.type == TOK_RBRACE)
			return 0;
		if (token.type == opening) depth++;
		else if (token.type == (opening == TOK_LANGLE ? TOK_RANGLE : TOK_RPAREN)) depth--;
		else if (opening == TOK_LANGLE && token.type == TOK_SHR) depth -= 2;
		else if (opening == TOK_LANGLE && token.type == TOK_REQ) return 0;
		if (depth < 0) return 0;
		if (depth == 0) {
			Token after = lexer_next(&look);
			// Named struct instances share parse_type's postfix handling.
			return after.type == TOK_IDENTIFIER || after.type == TOK_MUT ||
				after.type == TOK_STAR || after.type == TOK_AMP || after.type == TOK_LBRACKET ||
				(after.type == TOK_COLON && lexer_peek(&look).type == TOK_COLON);
		}
	}
}

static int look_past_array_length(Lexer *look, Token token) {
    unsigned depth = 0;
    for (; token.type != TOK_EOF; token = lexer_next(look)) {
        switch (token.type) {
        case TOK_RBRACKET: return depth == 0;
        case TOK_LPAREN: ++depth; break;
        case TOK_RPAREN: if (!depth) return 0; --depth; break;
        case TOK_INT_LIT: case TOK_IDENTIFIER: case TOK_DOT: case TOK_COLON:
        case TOK_PLUS: case TOK_MINUS: case TOK_STAR: case TOK_SLASH: case TOK_PERCENT:
            break;
        default:
            if (!depth || !parser_is_type_token(token.type)) return 0;
            break;
        }
    }
    return 0;
}

// One declaration lookahead for locals, globals and optional const/orbit
// type prefixes. A managed type is contextual: `owner < count;` stays an
// expression, while `owner<ref<T>> items` is a declaration.
int parser_is_c_style_declaration(Parser *p) {
	if (p->cur.type == TOK_MUT) {
		Token nx = lexer_peek(p->lexer);
		if (nx.type == TOK_LBRACKET || nx.type == TOK_STR ||
		    (nx.type == TOK_IDENTIFIER && (!strcmp(nx.text, "ref") || !strcmp(nx.text, "stride"))))
			return 1;
	}
	if (p->cur.type == TOK_LBRACKET) {
		Lexer look = *p->lexer;
		if (!look_past_array_length(&look, lexer_next(&look))) return 0;
		Token element = lexer_next(&look);
		return parser_is_type_token(element.type) || element.type == TOK_LPAREN;
	}
	if (p->cur.type == TOK_LPAREN) {
		Lexer look = *p->lexer;
		int depth = 1, tuple = 0;
		for (;;) {
			Token token = lexer_next(&look);
			if (token.type == TOK_EOF || token.type == TOK_ERROR ||
				token.type == TOK_SEMICOLON || token.type == TOK_LBRACE ||
				token.type == TOK_RBRACE)
				return 0;
			if (token.type == TOK_LPAREN) depth++;
			else if (token.type == TOK_RPAREN && --depth == 0) {
				Token after = lexer_next(&look);
				return tuple && (after.type == TOK_IDENTIFIER || after.type == TOK_STAR || after.type == TOK_AMP);
			} else if (token.type == TOK_COMMA) tuple = 1;
		}
	}
	if (p->cur.type == TOK_ATTRIBUTE && !strcmp(p->cur.text, "effects")) return 1;
	if (parser_is_tensor_type_decl(p)) return 1;
	if (!parser_is_type_token(p->cur.type)) return 0;
	Token name = p->cur;
	Lexer after_name = *p->lexer;
	parser_import_reference(p, &name, &after_name, 0);
	Token next = lexer_peek(&after_name);
	if (next.type == TOK_COLON) return parser_peek_projection(p);
	if (next.type == TOK_IDENTIFIER || next.type == TOK_STAR) return 1;
	if (next.type == TOK_AMP) {
		// A bound value followed by '&' is a bitwise expression, not
		// a named reference type. Builtins cannot be value names.
		ASTNode *bound = p->cur.type == TOK_IDENTIFIER ? parser_find_decl(p, name.text) : NULL;
		return !bound || bound->type != NODE_VAR_DECL;
	}
	if (p->cur.type != TOK_IDENTIFIER) return next.type == TOK_LBRACKET;
	if (next.type == TOK_LANGLE &&
		(!strcmp(name.text, "owner") || !strcmp(name.text, "ref") || !strcmp(name.text, "simd") || !strcmp(name.text, "stride") ||
		 !strcmp(name.text, "heap") ||
		 !strcmp(name.text, "shared") || !strcmp(name.text, "atomic_shared") ||
		 !strcmp(name.text, "frozen") || !strcmp(name.text, "atomic") || !strcmp(name.text, "mutex") ||
		 !strcmp(name.text, "secret") || !strcmp(name.text, "vec") ||
		 !strcmp(name.text, "seq") ||
		 !strcmp(name.text, "chan") || !strcmp(name.text,"dyn") || !strcmp(name.text,"view") ||
		 !strcmp(name.text,"option") || !strcmp(name.text,"result") ||
		 !strcmp(name.text,"callback") || !strcmp(name.text,"box_lambda")))
		return parser_generic_type_decl_follows(&after_name, TOK_LANGLE);
	if (next.type == TOK_LANGLE) {
		if (parser_is_generic_enum_name(p, name.text))
			return parser_generic_type_decl_follows(&after_name, TOK_LANGLE);
		for (int i = 0; i < p->generic_struct_count; i++)
			if (!strcmp(p->generic_structs[i].name, name.text))
				return parser_generic_type_decl_follows(&after_name, TOK_LANGLE);
	}
	if (next.type == TOK_LBRACKET) {
		Lexer look = after_name;
		lexer_next(&look);
		if (!look_past_array_length(&look, lexer_next(&look))) return 0;
		Token after = lexer_next(&look);
		return after.type == TOK_IDENTIFIER || after.type == TOK_STAR || after.type == TOK_AMP;
	}
	return 0;
}

void parser_const_decl(Parser *p, ASTNode ***tail, const char *prefix,
							 int is_pub) {
	parser_consume(p, TOK_CONST, "Expected 'const'");
	Type *type = NULL;
	if (parser_is_c_style_declaration(p)) type = parser_type(p);
	char *cname = p->cur.text;
	parser_consume(p, TOK_IDENTIFIER, "Expected const identifier");
	if (p->cur.type == TOK_COLON) {
		parser_report_declaration_style_error(p);
		return;
	}
	parser_consume(p, TOK_ASSIGN, "Expected '='");
	ASTNode *init = parser_expr(p);
	parser_consume(p, TOK_SEMICOLON, "Expected ';'");

	char *mangled = cname;
	if (prefix) {
		size_t len = strlen(prefix) + strlen(cname) + 4;
		char *buf = arena_alloc(p->arena, len);
		snprintf(buf, len, "%s__%s", prefix, cname);
		mangled = buf;
	}

	if (!type && init && init->data_type)
		type = init->data_type;
	if (!type) {
		type = arena_alloc(p->arena, sizeof(Type));
		type->kind = TYPE_I32;
	}

	ASTNode *node = arena_alloc(p->arena, sizeof(ASTNode));
	node->type = NODE_VAR_DECL;
	node->data.var_decl.name = mangled;
	node->data.var_decl.init = init;
	node->data.var_decl.is_const = 1;
	node->data.var_decl.is_orbit = 0;
	node->data_type = type;
	node->is_pub = is_pub;
	node->module_name = p->cur_module;

	if (prefix) parser_register_impl_member(p,node);
	else if (PARSER_GROW(p, decls, p->decl_count + 1)) {
		p->decls[p->decl_count].name = mangled;
		p->decls[p->decl_count].node = node;
		p->decl_count++;
	}

	**tail = node;
	*tail = &node->next;
}

// for-loop init clause: a variable declaration or an expression statement.
// Both consume their own trailing ';' (the for-parser consumes it only for
// an empty init, keeping "p is past the first ';'" invariant afterwards).
ASTNode *parser_var_or_expr_no_semi(Parser *p) {
	return parser_statement(p);
}

// token is an assignment operator, build NODE_ASSIGN (desugaring compound
// ops to binops). Consumes the trailing ';' only when requested -- for
// clauses are terminated by ';' / ')' respectively.
ASTNode *parser_expr_stmt_tail(Parser *p, ASTNode *expr,
									 int need_semi) {
	if (p->cur.type == TOK_ASSIGN || p->cur.type == TOK_PLUS_EQ ||
		p->cur.type == TOK_MINUS_EQ || p->cur.type == TOK_STAR_EQ ||
		p->cur.type == TOK_SLASH_EQ || p->cur.type == TOK_PERCENT_EQ ||
		p->cur.type == TOK_AND_EQ || p->cur.type == TOK_OR_EQ ||
		p->cur.type == TOK_XOR_EQ || p->cur.type == TOK_SHL_EQ ||
		p->cur.type == TOK_SHR_EQ) {
		int op = p->cur.type;
		parser_advance(p); // Eat '=' / '+=' / '-=' / '*=' / '/=' / '%='

		// Validate LHS is an L-Value
		if (expr->type != NODE_VAR_REF && expr->type != NODE_MEMBER_ACCESS &&
			expr->type != NODE_INDEX && expr->type != NODE_SLICE_INDEX &&
			expr->type != NODE_DEREF) {
			parser_report_error(p,
						 "Invalid assignment target. Must be variable, field, "
						 "element or dereference.");
		}
		if (expr->type == NODE_VAR_REF) {
			ASTNode *decl = parser_find_decl(p, expr->data.var_ref.name);
			if (decl && (decl->type == NODE_CONST_DECL ||
			    (decl->type == NODE_VAR_DECL && (decl->data.var_decl.is_const || decl->data.var_decl.is_orbit))))
				parser_report_error_code(p, STILL_E_TYPE, "cannot assign to immutable binding '%s'", expr->data.var_ref.name);
		}
		if (p->active_lambda)
			parser_lambda_check_capture_mut(p, expr);

		ASTNode *assign = arena_alloc(p->arena, sizeof(ASTNode));
		assign->type = NODE_ASSIGN;
		assign->data.assign.target = expr;

		ASTNode *value = parser_expr(p);
		if (op == TOK_ASSIGN) {
			assign->data.assign.value = value;
		} else {
			// Desugar `x += v` into `x = x + v`. The codegen re-evaluates the
			// target address once, so this stays a single store.
			int bin_op;
			switch (op) {
			case TOK_PLUS_EQ:
				bin_op = TOK_PLUS;
				break;
			case TOK_MINUS_EQ:
				bin_op = TOK_MINUS;
				break;
			case TOK_STAR_EQ:
				bin_op = TOK_STAR;
				break;
			case TOK_SLASH_EQ:
				bin_op = TOK_SLASH;
				break;
			case TOK_PERCENT_EQ:
				bin_op = TOK_PERCENT;
				break;
			case TOK_AND_EQ:
				bin_op = TOK_AMP;
				break;
			case TOK_OR_EQ:
				bin_op = TOK_PIPE;
				break;
			case TOK_XOR_EQ:
				bin_op = TOK_CARET;
				break;
			case TOK_SHL_EQ:
				bin_op = TOK_SHL;
				break;
			case TOK_SHR_EQ:
				bin_op = TOK_SHR;
				break;
			default:
				bin_op = TOK_SLASH;
				break;
			}
			// Operator overloading applies to compound assigns too:
			// `v1 += v2` rewrites to Vec2__self_add(v1, v2) when defined.
			ASTNode *ov =
				parser_try_op_overload(p, bin_op, expr, value);
			if (ov) {
				assign->data.assign.value = ov;
				if (need_semi)
					parser_consume(p, TOK_SEMICOLON, "Expected ';'");
				return assign;
			}
			ASTNode *bin = arena_alloc(p->arena, sizeof(ASTNode));
			bin->type = NODE_BINARY_OP;
			bin->data.bin_op.op = bin_op;
			bin->data.bin_op.left = expr;
			bin->data.bin_op.right = value;
			bin->data_type = expr->data_type;
			assign->data.assign.value = bin;
		}
		if (need_semi)
			parser_consume(p, TOK_SEMICOLON, "Expected ';'");
		return assign;
	}
	if (need_semi == 1 || (need_semi == 2 && p->cur.type != TOK_RBRACE))
		parser_consume(p, TOK_SEMICOLON, "Expected ';'");
	return expr;
}


ASTNode *parser_variables_statement(Parser *p, int stmt_line, int is_c_style_decl) {
		int is_orbit = (p->cur.type == TOK_ORBIT);
		int is_const = (p->cur.type == TOK_CONST);
		int is_let = (p->cur.type == TOK_AUTO);

		Type *type = NULL;
		if (is_c_style_decl) {
			type = parser_type(p);
		} else {
			parser_advance(p); // step over let/const/orbit itself
			if (parser_is_c_style_declaration(p)) {
				if (is_let) {
					parser_report_declaration_style_error(p);
					return NULL;
				}
				type = parser_type(p);
			}
		}

        Type *declared_type=type;
        ASTNode *head=NULL, **tail=&head;
        do {
            type=declared_type; // each inferred declarator gets its own type
            char *name=p->cur.text;
            parser_consume(p,TOK_IDENTIFIER,"Expected variable name");
            if (p->cur.type==TOK_COLON) { parser_report_declaration_style_error(p); return NULL; }
            ASTNode *init=NULL;
            if (is_orbit) {
                parser_consume(p,TOK_COLON_ASSIGN,"Expected ':=' for orbit");
                init=parser_expr(p);
            } else if (p->cur.type==TOK_ASSIGN) {
                parser_advance(p);
                if (p->cur.type==TOK_IDENTIFIER && !strcmp(p->cur.text,"comptime") &&
                    lexer_peek(p->lexer).type!=TOK_COLON_ASSIGN) parser_advance(p);
                init=parser_expr(p);
            }
            if ((is_let || is_const) && !init) {
                parser_report_error(p,"inferred and const declarations require an initializer"); return NULL;
            }
            if (type && init && init->type==NODE_CALL && !init->data_type) init->data_type=type;
            if (!type && init && init->type == NODE_RANGE) type = parser_get_or_create_range_type(p);
            if (!type) type=parser_deduce_node_type(p,init);
            if (!type) {
                type=arena_alloc(p->arena,sizeof(*type)); type->kind=TYPE_U32;
            }
            ASTNode *node=arena_alloc(p->arena,sizeof(*node));
            node->type=NODE_VAR_DECL; node->line=stmt_line;
            node->module_name=p->cur_module;
            node->data.var_decl.name=name; node->data.var_decl.init=init;
            node->data.var_decl.is_orbit=is_orbit; node->data.var_decl.is_const=is_const;
            node->data_type=type;
            PARSER_GROW(p,decls,p->decl_count+1);
            p->decls[p->decl_count].name=name; p->decls[p->decl_count++].node=node;
            if (is_orbit) parser_register_dependencies(p,init,node);
            *tail=node; tail=&node->next;
            if (p->cur.type!=TOK_COMMA) break;
            parser_advance(p);
        } while (!p->had_error);
        parser_consume(p,TOK_SEMICOLON,"Expected ';'");
        return head;
	}
