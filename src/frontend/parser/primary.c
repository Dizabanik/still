#include "internal.h"

__attribute__((unused)) __attribute__((unused)) static ASTNode *parser_recv(Parser *p);

// Prefix channel receive: `<-ch` yields the next element.
__attribute__((unused)) __attribute__((unused)) static ASTNode *parser_recv(Parser *p) {
	parser_consume(p, TOK_RECV, "<-");
	ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
	n->type = NODE_RECV;
	n->data.recv.chan = parser_unary(p);
	if (!n->data_type) {
		// Stamp from the channel's element type when the operand names one.
		Type *ct = n->data.recv.chan->data_type;
		n->data_type = ct ? ct->inner : NULL;
	}
	return n;
}

ASTNode *parser_primary(Parser *p) {
	ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
	n->line=p->cur.line; n->column=(int)p->cur.posA; n->span_length=(int)p->cur.len;
    if ((parser_keyword(p,"alignof") || parser_keyword(p,"offsetof")) &&
        lexer_peek(p->lexer).type == TOK_LPAREN) {
        n->type = NODE_SIZEOF;
        n->module_name = p->cur_module;
        n->data.size_of.measure_alignment = !strcmp(p->cur.text,"alignof");
        parser_advance(p);
        parser_advance(p);
        n->data.size_of.type_val = parser_type(p);
        if (!n->data.size_of.measure_alignment) {
            parser_consume(p,TOK_COMMA,"Expected ',' after offsetof type");
            n->data.size_of.layout_field = p->cur.text;
            parser_consume(p,TOK_IDENTIFIER,"Expected field name");
        }
        parser_consume(p,TOK_RPAREN,"Expected ')' after layout query");
        n->data_type = arena_alloc(p->arena,sizeof(*n->data_type));
        n->data_type->kind = TYPE_I32;
        return n;
    }
	if (p->cur.type == TOK_INT_LIT) {
		n->type = NODE_LITERAL;
		n->data_type = arena_alloc(p->arena, sizeof(Type));
		// strtoull + range check, not atoi: atoi silently truncates
		// `4000000000` to garbage and even wraps negatives. Literals type
		// by value like C: i32 when it fits, then u32, u64, and finally an
		// error only past UINT64_MAX -- `i64 x = 10000000000` must work.
		// Radix prefixes (0x/0b/0o) are stripped first; embedded '_'
		// separators are ignored.
		char digits[160];
		const char *dtxt = p->cur.text;
		int base = 10;
		if (dtxt[0] == '0' && (dtxt[1] == 'x' || dtxt[1] == 'X')) {
			base = 16;
			dtxt += 2;
		} else if (dtxt[0] == '0' &&
				   (dtxt[1] == 'b' || dtxt[1] == 'B')) {
			base = 2;
			dtxt += 2;
		} else if (dtxt[0] == '0' &&
				   (dtxt[1] == 'o' || dtxt[1] == 'O')) {
			base = 8;
			dtxt += 2;
		}
		size_t dn = 0;
		for (const char *q = dtxt; *q && dn < sizeof(digits) - 1; q++)
			if (*q != '_')
				digits[dn++] = *q;
		digits[dn] = '\0';
		unsigned __int128 max128 = ~((unsigned __int128)0);
		unsigned __int128 i128_max = max128 >> 1;
		unsigned __int128 v = 0;
		int overflow = (dn == 0);
		for (size_t di = 0; di < dn; ++di) {
			unsigned ch = (unsigned char)digits[di];
			unsigned dig = 99;
			if (ch >= '0' && ch <= '9') dig = ch - '0';
			else if (ch >= 'a' && ch <= 'f') dig = 10u + (ch - 'a');
			else if (ch >= 'A' && ch <= 'F') dig = 10u + (ch - 'A');
			if (dig >= (unsigned)base) { overflow = 1; break; }
			if (v > (max128 - dig) / (unsigned)base) { overflow = 1; break; }
			v = v * (unsigned)base + dig;
		}
		n->data.literal.u128_val = v;
		n->data.literal.is_u128 = 0;
		if (overflow) {
			parser_report_error(p, "Integer literal out of range for u128");
			n->data_type->kind = TYPE_I64;
			n->data.literal.i64_val = 0;
			n->data.literal.u128_val = 0;
		} else if (v <= (unsigned __int128)INT32_MAX) {
			n->data_type->kind = TYPE_I32;
			n->data.literal.i64_val = (long long)v;
		} else if (v <= (unsigned __int128)UINT32_MAX) {
			n->data_type->kind = TYPE_U32;
			n->data.literal.i64_val = (long long)v;
		} else if (v <= (unsigned __int128)INT64_MAX) {
			n->data_type->kind = TYPE_I64;
			n->data.literal.i64_val = (long long)v;
		} else if (v <= (unsigned __int128)UINT64_MAX) {
			// Fits only in 64 bits unsigned.
			n->data_type->kind = TYPE_U64;
			n->data.literal.i64_val = (long long)(uint64_t)v;
		} else if (v <= i128_max) {
			n->data_type->kind = TYPE_I128;
			n->data.literal.i64_val = (long long)(uint64_t)v;
			n->data.literal.is_u128 = 1;
		} else {
			n->data_type->kind = TYPE_U128;
			n->data.literal.i64_val = (long long)(uint64_t)v;
			n->data.literal.is_u128 = 1;
		}
		n->data.literal.i_val = (int)n->data.literal.i64_val;
		parser_advance(p);
	} else if (p->cur.type == TOK_FLOAT_LIT) {
		n->type = NODE_LITERAL;
		n->data_type = arena_alloc(p->arena, sizeof(Type));
		// Suffix wins (1.5f32 is exactly f32); unsuffixed defaults to f64
		// so plain numeric code keeps C's default precision.
		switch (p->cur.float_suffix) {
		case 1: n->data_type->kind = TYPE_F16; break;
		case 2: n->data_type->kind = TYPE_F32; break;
		case 4: n->data_type->kind = TYPE_BF16; break;
		default: n->data_type->kind = TYPE_F64; break;
		}
		n->data.literal.f_val = strtod(p->cur.text, NULL);
		parser_advance(p);
	} else if (p->cur.type == TOK_STRING_LIT) {
		n->type = NODE_STRING_LIT;
		n->data.str_lit.s_val = p->cur.text;
		n->data.str_lit.len = p->cur.string_len;
		n->data.str_lit.source_offsets=p->cur.string_offsets;
		// A string literal IS a str: a fat {ptr,len} view over the
		// constant's bytes (IDEAS 3). The storage keeps a trailing NUL so
		// decaying to char* at C boundaries stays valid. len/data members,
		// content comparison, concat and indexing all come free with the
		// slice representation.
		Type *ch = arena_alloc(p->arena, sizeof(Type));
		ch->kind = TYPE_U8;
		Type *st = arena_alloc(p->arena, sizeof(Type));
		st->kind = TYPE_SLICE;
		st->inner = ch;
		st->is_text = 1;
		n->data_type = st;
		parser_advance(p);
	} else if (p->cur.type == TOK_TRUE) {
		n->type = NODE_LITERAL;
		n->data_type = parser_bool_result_type(p);
		n->data.literal.i_val = 1;
		n->data.literal.i64_val = 1;
		parser_advance(p);
	} else if (p->cur.type == TOK_FALSE) {
		n->type = NODE_LITERAL;
		n->data_type = parser_bool_result_type(p);
		n->data.literal.i_val = 0;
		n->data.literal.i64_val = 0;
		parser_advance(p);
	} else if (p->cur.type == TOK_SIZEOF) {
		parser_advance(p);
		parser_consume(p, TOK_LPAREN, "Expected '(' after sizeof");

		Type *t_val = NULL;
		ASTNode *ctx = NULL;

		// A declared value wins over the type spelling in sizeof(value).
		// Anonymous applications can also name a type without evaluating it.
		if (parser_is_type_token(p->cur.type) && p->cur.type != TOK_IDENTIFIER) {
			t_val = parser_type(p);
		} else if (p->cur.type == TOK_IDENTIFIER) {
            Token name = p->cur;
            Lexer look = *p->lexer;
            parser_import_reference(p, &name, &look, 0);
			Token next = lexer_peek(&look);
            ASTNode *binding = parser_find_decl(p,p->cur.text);
            int bound_value = parser_is_value_parameter(p, p->cur.text) ||
                (binding && (binding->type == NODE_VAR_DECL || binding->type == NODE_CONST_DECL));
            int generic_type = 0;
            if (next.type == TOK_LANGLE) {
                if (!strcmp(p->cur.text, "vec") || parser_is_generic_enum_name(p, name.text)) generic_type = 1;
                for (int i = 0; !generic_type && i < p->generic_struct_count; ++i)
                    if (!strcmp(p->generic_structs[i].name,name.text)) { generic_type=1; break; }
            }
			if (!bound_value && (next.type == TOK_RPAREN || next.type == TOK_STAR || generic_type || parser_peek_projection(p)))
				t_val = parser_type(p);
			else
				ctx = parser_expr(p);
		} else {
			// Expression
			ctx = parser_expr(p);
		}

		parser_consume(p, TOK_RPAREN, "Expected ')'");

		n->type = NODE_SIZEOF;
		n->data.size_of.type_val = t_val;
		n->data.size_of.value = ctx;
		// The RESULT of sizeof is a u32/u64 literal (constant folded usually,
		// or computed) We'll set type as U32 for now
		n->data_type = arena_alloc(p->arena, sizeof(Type));
		n->data_type->kind = TYPE_U32;

	} else if (p->cur.type == TOK_GRIND) {
		parser_advance(p);
		return parser_grind(p);
	} else if (p->cur.type == TOK_LBRACKET) {
		if (parser_looks_like_lambda(p))
			return parser_lambda(p);
		/* Python-style list literal `[a, b, c]` (e.g. `torch.tensor([[1.0, 2.0], [3.0, 4.0]])`). */
		n->type = NODE_STRUCT_LITERAL;
		n->module_name = p->cur_module;
		n->data.struct_lit.items = NULL;
		parser_advance(p); /* '[' */
		StructInitItem **itail = &n->data.struct_lit.items;
		while (!p->had_error && p->cur.type != TOK_RBRACKET && p->cur.type != TOK_EOF) {
			StructInitItem *it = arena_alloc(p->arena, sizeof(*it));
			it->value = parser_expr(p);
			*itail = it;
			itail = &it->next;
			if (p->cur.type == TOK_COMMA) parser_advance(p);
			else break;
		}
		parser_consume(p, TOK_RBRACKET, "Expected ']' after list literal");
		return n;
	} else if (p->cur.type == TOK_LBRACE) {
		// A '{' directly after '=' (or ',' / '(' / ':' / a cast type) can
		// only be an array/struct literal -- statement blocks never appear
		// there. This makes single-element literals `{ 42 }` work.
		int value_position = (p->prev.type == TOK_ASSIGN ||
							  p->prev.type == TOK_COLON_ASSIGN ||
							  p->prev.type == TOK_COMMA ||
							  p->prev.type == TOK_COLON ||
							  p->prev.type == TOK_LPAREN ||
                              p->prev.type == TOK_LBRACE);
		if (value_position || parser_peek_is_struct_literal(p)) {
			return parser_struct_literal(p);
		} else {
			return parser_block(p);
		}
	} else if (p->cur.type == TOK_MATCH) {
		return parser_match(p);
	} else if (p->cur.type == TOK_IF) {
		parser_advance(p);
		parser_consume(p, TOK_LPAREN, "Expected '(' after 'if'");
		ASTNode *cond = parser_expr(p);
		parser_consume(p, TOK_RPAREN, "Expected ')' after condition");
		int saved_vb = p->in_value_block;
		int branch_decls = p->decl_count;
		p->in_value_block = 1;
		ASTNode *then_b = (p->cur.type == TOK_LBRACE) ? parser_block(p) : parser_expr(p);
		p->decl_count = branch_decls;
		parser_consume(p, TOK_ELSE, "if expression requires an 'else' branch");
		ASTNode *else_b = NULL;
		if (p->cur.type == TOK_IF || p->cur.type != TOK_LBRACE)
			else_b = parser_expr(p);
		else
			else_b = parser_block(p);
		p->decl_count = branch_decls;
		p->in_value_block = saved_vb;
		n->type = NODE_IF;
		n->data.if_stmt.cond = cond;
		n->data.if_stmt.then_block = then_b;
		n->data.if_stmt.else_block = else_b;
		Type *tt = parser_deduce_node_type(p, then_b);
		Type *et = parser_deduce_node_type(p, else_b);
		n->data_type = parser_unify_types(p, tt, et);
		return n;
	} else if (p->cur.type == TOK_IDENTIFIER) {
        Type *value = parser_type_binding(p, p->cur.text);
        if (value && value->is_const_param && !value->value_expr) {
            n->type = NODE_LITERAL;
            n->data_type = arena_alloc(p->arena, sizeof(*n->data_type));
            n->data_type->kind = TYPE_U64;
            n->data.literal.i64_val = (long long)value->const_val;
            n->data.literal.i_val = (int)value->const_val;
            parser_advance(p);
            return n;
        }
        ASTNode *binding = parser_find_decl(p, p->cur.text);
        int local_value = binding && (binding->type == NODE_VAR_DECL || binding->type == NODE_CONST_DECL) &&
            (!binding->module_name || !p->cur_module || !strcmp(binding->module_name, p->cur_module));
        const char *import_module = local_value ? NULL : parser_import_reference(p, &p->cur, p->lexer, 1);
        if (!local_value && !import_module && !p->had_error)
            parser_check_unqualified_import(p, p->cur.text);
        n->data.var_ref.import_module = import_module;
		char *id_name = p->cur.text;
		EnumVariant *ev = parser_find_enum_variant_in_parser(p, NULL, id_name);
		Token next_tok = lexer_peek(p->lexer);
		if (ev && ev->payload_count == 0 && next_tok.type != TOK_LPAREN && !parser_find_decl(p, id_name)) {
			parser_advance(p); // eat identifier
			ASTNode *call = arena_alloc(p->arena, sizeof(ASTNode));
			call->type = NODE_CALL;
			call->line = p->prev.line;
			ASTNode *callee = arena_alloc(p->arena, sizeof(ASTNode));
			callee->type = NODE_VAR_REF;
			callee->data.var_ref.name = id_name;
			call->data.call.callee = callee;
			call->data.call.args = NULL;
			const char *ename = parser_find_enum_name_by_variant(p, id_name);
			Type *en_t = arena_alloc(p->arena, sizeof(Type));
			en_t->kind = TYPE_ENUM;
			en_t->name = (char *)ename;
			call->data_type = en_t;
			return call;
		}
		if ((!strcmp(id_name, "narrow") || !strcmp(id_name, "narrow_sat") ||
		     !strcmp(id_name, "unzip2") || !strcmp(id_name, "unzip3")) &&
		    lexer_peek(p->lexer).type == TOK_LANGLE) {
			parser_advance(p); // eat builtin name
			parser_consume(p, TOK_LANGLE, "Expected '<'");
			Type *targ = parser_type(p);
			parser_consume_type_end(p);
			n->type = NODE_VAR_REF;
			n->data.var_ref.name = id_name;
			n->data_type = targ;
			return n;
		}
		int is_gen = parser_is_generic_enum_name(p, id_name);
		for (int gi = 0; !is_gen && gi < p->generic_struct_count; gi++) {
			if (strcmp(p->generic_structs[gi].name, id_name) == 0) {
				is_gen = 1;
				break;
			}
		}
		if (is_gen && lexer_peek(p->lexer).type == TOK_LANGLE) {
			Lexer temp = *p->lexer;
			lexer_next(&temp); // eat '<'
			Token t = lexer_next(&temp);
			if (parser_is_type_token(t.type) || t.type == TOK_LPAREN || t.type == TOK_LBRACKET || t.type == TOK_INT_LIT) {
				parser_advance(p); // eat generic struct name
				Type *concretes[8];
				int concrete_count = parser_generic_arguments(p, concretes, "generic structs support up to 8 type arguments");
				Type *instance = parser_apply_type(p, id_name, concretes, concrete_count);
				n->type = NODE_VAR_REF;
				n->data.var_ref.name = instance->name;
				n->line = p->prev.line;
				n->data_type = instance;
				return n;
			}
		}
        if (next_tok.type == TOK_LANGLE) {
            for (int i = 0; i < p->generic_function_count; ++i) {
                ASTNode *function = p->generic_functions[i];
                if (strcmp(function->data.func.name, id_name) ||
                    (!function->data.func.value_parameters)) continue;
                Lexer look = *p->lexer;
                lexer_next(&look);
                unsigned depth = 1;
                Token token;
                while (depth && (token = lexer_next(&look)).type != TOK_EOF) {
                    if (token.type == TOK_LANGLE) ++depth;
                    else if (token.type == TOK_RANGLE) --depth;
                    else if (token.type == TOK_SHR) { if (depth < 2) break; depth -= 2; }
                    else if (token.type == TOK_SEMICOLON || token.type == TOK_LBRACE) break;
                }
                if (!depth && lexer_next(&look).type == TOK_LPAREN) {
                    parser_advance(p);
                    n->type = NODE_VAR_REF;
                    n->data.var_ref.name = id_name;
                    n->data.var_ref.generic_arguments = arena_alloc(p->arena, 8 * sizeof(Type *));
                    n->data.var_ref.generic_argument_count = parser_generic_arguments(p, n->data.var_ref.generic_arguments, "generic calls support up to eight explicit arguments");
                    return n;
                }
                break;
            }
        }

		n->type = NODE_VAR_REF;
		n->data.var_ref.name = p->cur.text;
        if (p->concrete_self && !strcmp(n->data.var_ref.name, p->generic_self) &&
            (next_tok.type == TOK_DOT || next_tok.type == TOK_LBRACE))
            n->data.var_ref.name = p->concrete_self;
		ASTNode *bound_decl = parser_find_decl(p, p->cur.text);
		if (p->active_lambda && !import_module) {
			ASTNode *cap_rw = parser_try_rewrite_lambda_capture_ref(p, p->cur.text, p->cur.line);
			if (cap_rw) {
				parser_advance(p);
				return cap_rw;
			}
		}
		if (bound_decl && (bound_decl->type == NODE_VAR_DECL || bound_decl->type == NODE_CONST_DECL))
			n->data_type = bound_decl->data_type;
		n->line = p->cur.line; // diagnostics: undefined-variable carets
		parser_advance(p);
	} else if (p->cur.type == TOK_LPAREN) {
		// [FIX] Use lookahead to distinguish Cast vs Grouping
		if (parser_is_likely_cast(p)) {
			// --- Parse as CAST ---
			parser_advance(p); // eat '('
			Type *cast_type = parser_type(p);
			parser_consume(p, TOK_RPAREN, "Expected ')' after cast type");

			// [CHANGE] Use parse_unary to allow casting things like *ptr
			ASTNode *val = parser_unary(p);

			// Rewrite 'n' as a CAST node
			n->type = NODE_CAST;
			n->data_type = cast_type;
			n->data.cast.val = val;
			return n;
		} else {
			// --- Parse as GROUPING or TUPLE ---
			parser_advance(p); // eat '('
			if (p->cur.type == TOK_RPAREN) {
				parser_advance(p);
				Type *u_type = parser_get_or_create_tuple_type(p, NULL, 0);
				ASTNode *lit = arena_alloc(p->arena, sizeof(ASTNode));
				lit->type = NODE_STRUCT_LITERAL;
				lit->data_type = u_type;
				lit->data.struct_lit.items = NULL;
				return lit;
			}
			ASTNode *first_expr = parser_expr(p);
			if (p->cur.type == TOK_COMMA) {
				StructInitItem *items_head = arena_alloc(p->arena, sizeof(StructInitItem));
				items_head->field_name = arena_strdup(p->arena, "_0");
				items_head->value = first_expr;
				items_head->spread_from = NULL;
				items_head->next = NULL;
				StructInitItem **items_tail = &items_head->next;

				Type *types[16];
				int elem_count = 1;
				types[0] = parser_deduce_node_type(p, first_expr);

				parser_advance(p); // eat ','
				while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
					ASTNode *elem_expr = parser_expr(p);
					StructInitItem *item = arena_alloc(p->arena, sizeof(StructInitItem));
					char fld[32];
					snprintf(fld, sizeof(fld), "_%d", elem_count);
					item->field_name = arena_strdup(p->arena, fld);
					item->value = elem_expr;
					item->spread_from = NULL;
					item->next = NULL;
					*items_tail = item;
					items_tail = &item->next;

					if (elem_count == 16) { parser_report_error_code(p,STILL_E_ARITY,"tuple literals support up to 16 elements"); break; }
					types[elem_count++] = parser_deduce_node_type(p, elem_expr);

					if (p->cur.type == TOK_COMMA)
						parser_advance(p);
					else
						break;
				}
				parser_consume(p, TOK_RPAREN, "Expected ')' after tuple elements");

				int all_typed = 1;
				for (int i = 0; i < elem_count; i++) {
					if (!types[i]) { all_typed = 0; break; }
				}
				Type *tup_type = NULL;
				if (all_typed) {
					tup_type = parser_get_or_create_tuple_type(p, types, elem_count);
				}

				ASTNode *tup_node = arena_alloc(p->arena, sizeof(ASTNode));
				tup_node->type = NODE_STRUCT_LITERAL;
				tup_node->data_type = tup_type;
				tup_node->data.struct_lit.items = items_head;
				return tup_node;
			}
			parser_consume(p, TOK_RPAREN, "Expected ')'");
			return first_expr;
		}
	} else if (p->cur.type == TOK_ASM) {
		// asm { "instructions" : "constraints" }; -- inline asm, last
		// resort. The template is emitted verbatim; `$N` refers to the
		// operands in LLVM's syntax. v1 has no operand plumbing: the
		// block is a side-effecting barrier.
		parser_advance(p);
		n->type = NODE_ASM;
		parser_consume(p, TOK_LBRACE, "Expected '{' after asm");
		if (p->cur.type != TOK_STRING_LIT)
			parser_report_error(p, "Expected instruction string");
		char *tmpl = p->cur.text;
		parser_advance(p);
		while (p->cur.type == TOK_STRING_LIT) {
			// Adjacent string literals concatenate (multi-line asm).
			size_t len = strlen(tmpl) + strlen(p->cur.text) + 2;
			char *joined = arena_alloc(p->arena, len);
			snprintf(joined, len, "%s\n%s", tmpl, p->cur.text);
			tmpl = joined;
			parser_advance(p);
		}
		char *constraints = NULL;
		if (p->cur.type == TOK_COLON) {
			parser_advance(p);
			if (p->cur.type != TOK_STRING_LIT)
				parser_report_error(p, "Expected constraint string");
			constraints = p->cur.text;
			parser_advance(p);
		}
		parser_consume(p, TOK_RBRACE, "Expected '}' to close asm");
		n->data.asm_block.asm_template = tmpl;
		n->data.asm_block.constraints = constraints;
	} else if (p->cur.type == TOK_BREW) {
		parser_advance(p);
		n->type = NODE_BREW;
		int saved_declarations=p->decl_count;
		parser_consume(p, TOK_LBRACE, "{");
		ASTNode *body = arena_alloc(p->arena, sizeof(ASTNode));
		body->type = NODE_BLOCK;
		ASTNode **tail = &body->data.block.stmts;
		while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
			*tail = parser_statement(p);
			while (*tail)
				tail = &(*tail)->next;
		}
		parser_consume(p, TOK_RBRACE, "}");
		p->decl_count=saved_declarations;
		n->data.brew.body = body;
		n->data_type = arena_alloc(p->arena, sizeof(Type));
		n->data_type->kind = TYPE_HANDLE;
	} else if (p->cur.type == TOK_SIP) {
		parser_advance(p);
		parser_consume(p, TOK_LPAREN, "(");
		n->type = NODE_SIP;
		n->data.sip.handle = parser_expr(p);
		parser_consume(p, TOK_RPAREN, ")");
	} else {
		parser_report_error(p, "Unexpected token in expression: %s", p->cur.text);
		n->type = NODE_LITERAL;
		n->data.literal.i_val = 0;
		n->data.literal.i64_val = 0;
		parser_advance(p);
	}
	return n;
}
