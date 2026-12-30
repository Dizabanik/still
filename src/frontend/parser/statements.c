#include "internal.h"

static ASTNode *parser_statement_inner(Parser *p, int stmt_line);

static Type *parser_mutex_payload(Parser *p, Type *type) {
    if (!type || type->kind != TYPE_STRUCT || !type->name || strncmp(type->name, "wky_mutex$$", 11))
        return NULL;
    for (int i = 0; i < p->struct_name_count; ++i) {
        if (strcmp(type->name, p->struct_names[i])) continue;
        ASTNode *handle = p->struct_nodes[i]->data.struct_decl.fields;
        return handle && handle->next ? handle->next->data_type : NULL;
    }
    return NULL;
}

ASTNode *parser_block(Parser *p) {
	int saved_declarations=p->decl_count;
	parser_consume(p, TOK_LBRACE, "Expected '{'");
	ASTNode *block = arena_alloc(p->arena, sizeof(ASTNode));
	block->type = NODE_BLOCK;
	ASTNode **tail = &block->data.block.stmts;
	while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
		ASTNode *s = parser_statement(p);
		if (p->in_value_block && p->cur.type == TOK_RBRACE && s &&
		    p->prev.type != TOK_SEMICOLON &&
		    s->type != NODE_ASSIGN && s->type != NODE_VAR_DECL &&
		    s->type != NODE_CONST_DECL && s->type != NODE_RETURN &&
		    s->type != NODE_BREAK && s->type != NODE_CONTINUE &&
		    s->type != NODE_DEFER && s->type != NODE_ERRDEFER &&
		    s->type != NODE_WHILE && s->type != NODE_FOR &&
		    s->type != NODE_BATCH && s->type != NODE_WITH_MUT &&
		    s->type != NODE_LOCK && s->type != NODE_TASKS &&
		    s->type != NODE_GO && s->type != NODE_HOOK_STMT &&
		    s->type != NODE_INFER && s->type != NODE_STEP_BLOCK &&
		    s->type != NODE_FOR_SIMD && s->type != NODE_FOR_DATA &&
		    s->type != NODE_SWITCH && s->type != NODE_IF &&
		    s->type != NODE_MATCH && s->type != NODE_BLOCK &&
		    s->type != NODE_ALIAS) {
			block->data.block.tail_expr = s;
			break;
		}
		*tail = s;
		while (*tail)
			tail = &(*tail)->next;
	}
	parser_consume(p, TOK_RBRACE, "Expected '}'");
	p->decl_count=saved_declarations;
	return block;
}

ASTNode *parser_grind(Parser *p) {
	parser_consume(p, TOK_LBRACE, "Expected '{' after grind");
	parser_consume(p, TOK_RETURN, "Grind expects return");
	ASTNode *val = parser_expr(p);
	parser_consume(p, TOK_SEMICOLON, ";");
	parser_consume(p, TOK_RBRACE, "}");
	if (val->type == NODE_BINARY_OP &&
		val->data.bin_op.left->type == NODE_LITERAL &&
		val->data.bin_op.right->type == NODE_LITERAL) {
		long long l = val->data.bin_op.left->data.literal.i64_val;
		long long r = val->data.bin_op.right->data.literal.i64_val;
		long long res = 0;
		if (val->data.bin_op.op == TOK_STAR)
			res = l * r;
		else if (val->data.bin_op.op == TOK_PLUS)
			res = l + r;
		else if (val->data.bin_op.op == TOK_MINUS)
			res = l - r;
		else if (val->data.bin_op.op == TOK_SLASH)
			res = r != 0 ? l / r : 0;
		ASTNode *folded = arena_alloc(p->arena, sizeof(ASTNode));
		folded->type = NODE_LITERAL;
		folded->data.literal.i64_val = res;
		folded->data.literal.i_val = (int)res;
		folded->data_type = val->data_type;
		return folded;
	}
	return val;
}

ASTNode *parser_statement(Parser *p) {
	if (p->recursion_depth >= 128) {
		parser_report_error_code(p, STILL_E_ARITY, "statement nesting depth limit (128) exceeded");
		return NULL;
	}
	p->recursion_depth++;
	int saved_declarations=p->decl_count;
	int stmt_line = p->cur.line;
	int column=(int)p->cur.posA, length=(int)p->cur.len;
	ASTNode *result = parser_statement_inner(p, stmt_line);
	p->recursion_depth--;
	// Stamp every statement with its starting line -- debug locations and
	// runtime diagnostics read this.
	if (result && result->line == 0)
		result->line = stmt_line;
	if (result && !result->column) { result->column=column; result->span_length=length; }
	if (result && (result->type==NODE_IF || result->type==NODE_FOR || result->type==NODE_WHILE || result->type==NODE_BATCH))
		p->decl_count=saved_declarations;
	return result;
}

static void skip_comptime_block(Parser *p) {
    parser_consume(p, TOK_LBRACE, "Expected '{' for comptime branch");
    unsigned depth = 1;
    while (depth && !p->had_error && p->cur.type != TOK_EOF) {
        if (p->cur.type == TOK_LBRACE) ++depth;
        else if (p->cur.type == TOK_RBRACE) --depth;
        parser_advance(p);
    }
    if (depth && !p->had_error) parser_report_error(p, "Expected '}' after comptime branch");
}

static ASTNode *parser_comptime_if(Parser *p) {
    parser_advance(p);
    parser_consume(p, TOK_IF, "Expected 'if' after comptime");
    parser_consume(p, TOK_LPAREN, "Expected '(' after comptime if");
    ValueConstraint *predicate = parser_value_constraint(p);
    parser_consume(p, TOK_RPAREN, "Expected ')' after comptime condition");
    int choose;
    if (p->had_error || !parser_evaluate_value_constraint(p, predicate, &choose)) {
        if (!p->had_error) parser_report_error_code(p, STILL_E_TYPE, "comptime if requires a concrete value condition");
        return NULL;
    }
    ASTNode *result = NULL;
    if (choose) result = parser_block(p);
    else skip_comptime_block(p);
    if (p->cur.type == TOK_ELSE) {
        parser_advance(p);
        if (choose) skip_comptime_block(p);
        else result = parser_block(p);
    }
    if (!result) {
        result = arena_alloc(p->arena, sizeof(*result));
        result->type = NODE_BLOCK;
    }
    return result;
}

static ASTNode *parser_statement_inner(Parser *p, int stmt_line) {
	(void)stmt_line;
    if (parser_keyword(p, "comptime") && lexer_peek(p->lexer).type == TOK_IF) {
        return parser_comptime_if(p);
    }
	if (p->cur.type == TOK_ERROR) {
		parser_synchronize(p);
		return NULL;
	}
	// A case/default label terminates the enclosing switch body's statement
	// list -- it belongs to parse_switch, not to whatever statement loop is
	// running. Returning NULL here lets every body loop stop cleanly.
	if (p->cur.type == TOK_CASE ||
	    (p->cur.type == TOK_DEFAULT && lexer_peek(p->lexer).type == TOK_COLON))
		return NULL;
	if (p->cur.type == TOK_DEFAULT)
		return parser_torch_default(p);
	if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "ein") &&
	    lexer_peek(p->lexer).type == TOK_IDENTIFIER)
		return parser_ein_stmt(p);
	if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "infer") &&
	    lexer_peek(p->lexer).type == TOK_LPAREN)
		return parser_infer_stmt(p);
	if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "hook")) {
		Token nx = lexer_peek(p->lexer);
		if (nx.type == TOK_IDENTIFIER &&
		    (!strcmp(nx.text, "before") || !strcmp(nx.text, "after") || !strcmp(nx.text, "grad")))
			return parser_hook_stmt(p);
	}

	int is_c_style_decl = parser_is_c_style_declaration(p);
	if (is_c_style_decl && parser_keyword(p, "type")) {
		Lexer la = *p->lexer;
		Token t1 = lexer_next(&la);
		Token t2 = lexer_next(&la);
		if (t1.type == TOK_IDENTIFIER && t2.type == TOK_ASSIGN)
			is_c_style_decl = 0;
	}

	if (p->cur.type == TOK_IDENTIFIER &&
		(!strcmp(p->cur.text, "stable") || !strcmp(p->cur.text, "try_stable")) &&
		lexer_peek(p->lexer).type == TOK_LPAREN) {
		ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
		n->type = NODE_STABLE;
		n->data.stable.optional = !strcmp(p->cur.text, "try_stable");
		n->line = p->cur.line;
		parser_advance(p);
		parser_consume(p, TOK_LPAREN, "Expected '(' after stable");
		n->data.stable.reference = parser_expr(p);
		int declarations = p->decl_count;
		if (p->cur.type == TOK_COMMA) {
			parser_advance(p);
			ASTNode *binding = arena_alloc(p->arena,sizeof(*binding));
			binding->type = NODE_VAR_DECL;
			binding->line = p->cur.line;
			binding->data.var_decl.name = p->cur.text;
			binding->data.var_decl.is_const = 1;
			binding->data_type = arena_alloc(p->arena,sizeof(Type));
			binding->data_type->kind = TYPE_PTR;
			binding->data_type->inner = arena_alloc(p->arena,sizeof(Type));
			binding->data_type->inner->kind = TYPE_VOID;
			parser_consume(p,TOK_IDENTIFIER,"Expected a name for the pinned resource address");
			n->data.stable.binding = binding;
			PARSER_GROW(p,decls,p->decl_count+1);
			p->decls[p->decl_count++] = (ParserDeclaration){binding->data.var_decl.name,binding};
		}
		parser_consume(p, TOK_RPAREN, "Expected ')' after stable reference");
		n->data.stable.body = parser_block(p);
		p->decl_count = declarations;
		if (n->data.stable.optional && p->cur.type == TOK_ELSE) {
			parser_advance(p);
			n->data.stable.otherwise = parser_block(p);
		}
		return n;
	}
	if (p->cur.type == TOK_IDENTIFIER &&
		(!strcmp(p->cur.text, "unchecked") || !strcmp(p->cur.text,"unsafe")) &&
		lexer_peek(p->lexer).type == TOK_LBRACE) {
		// unchecked { ... } (IDEAS 2.3): no bounds checks are generated
		// inside, even in debug builds. Contextual keyword -- user code
		// can still name a variable `unchecked`.
		ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
		n->type = !strcmp(p->cur.text,"unsafe") ? NODE_UNSAFE_BLOCK : NODE_UNCHECKED_BLOCK;
		int saved_declarations=p->decl_count;
		parser_advance(p);
		parser_consume(p, TOK_LBRACE, "Expected '{' after unchecked");
		n->data.block.stmts = NULL;
		if (p->cur.type != TOK_RBRACE) {
			// Reuse parse_block's loop via a synthetic block body.
			ASTNode *body = arena_alloc(p->arena, sizeof(ASTNode));
			body->type = NODE_BLOCK;
			body->data.block.stmts = NULL;
			ASTNode **tail = &body->data.block.stmts;
			while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
				*tail = parser_statement(p);
				while (*tail)
					tail = &(*tail)->next;
			}
			n->data.block.stmts = body;
		}
		parser_consume(p, TOK_RBRACE, "Expected '}' to close unchecked");
		p->decl_count=saved_declarations;
		return n;
	}
	if (p->cur.type == TOK_IDENTIFIER &&
		(!strcmp(p->cur.text, "tasks") || !strcmp(p->cur.text, "parallel")) &&
		lexer_peek(p->lexer).type == TOK_LBRACE) {
		int is_par = !strcmp(p->cur.text, "parallel");
		ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
		n->type = NODE_TASKS;
		n->line = p->cur.line;
		n->data.tasks.is_parallel = is_par;
		n->data.tasks.stack_bytes = 0;
		parser_advance(p);
		n->data.tasks.body = parser_block(p);
		return n;
	}
	if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "go")) {
		Lexer la = *p->lexer;
		Token nxt = lexer_next(&la);
		if (nxt.type == TOK_IDENTIFIER) {
			ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
			n->type = NODE_GO;
			n->line = p->cur.line;
			parser_advance(p);
			n->data.go_stmt.call = parser_expr(p);
			parser_consume(p, TOK_SEMICOLON, "Expected ';' after go statement");
			return n;
		}
	}
	if (p->cur.type == TOK_ASM) {
		// Statement-level asm: `asm { "..." : "..." }` with no trailing
		// ';' required (block form, like IDEAS 2.8 shows). The expression
		// branch in parse_unary still covers asm in value position.
		ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
		parser_advance(p);
		n->type = NODE_ASM;
		parser_consume(p, TOK_LBRACE, "Expected '{' after asm");
		if (p->cur.type != TOK_STRING_LIT)
			parser_report_error(p, "Expected instruction string");
		char *tmpl = p->cur.text;
		parser_advance(p);
		while (p->cur.type == TOK_STRING_LIT) {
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
		return n;
	}
	if (p->cur.type == TOK_AUTO) {
		Lexer temp = *p->lexer;
		Token t1 = lexer_next(&temp);
		if (t1.type == TOK_LBRACE) {
			return parser_destructuring_let(p);
		}
		if (t1.type == TOK_LPAREN) {
			int depth = 1;
			Token t = lexer_next(&temp);
			while (t.type != TOK_EOF) {
				if (t.type == TOK_LPAREN) depth++;
				else if (t.type == TOK_RPAREN) {
					depth--;
					if (depth == 0) {
						Token after = lexer_next(&temp);
						if (after.type == TOK_ASSIGN) {
							return parser_destructuring_let(p);
						}
						break;
					}
				}
				t = lexer_next(&temp);
			}
		}
		if (t1.type == TOK_IDENTIFIER) {
			Token t2 = lexer_next(&temp);
			if (t2.type == TOK_LBRACE) {
				return parser_destructuring_let(p);
			}
		}
	}
	if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "ghost")) {
		Parser saved = *p;
		Lexer saved_lex = *p->lexer;
		parser_advance(p);
		int g_cstyle = parser_is_c_style_declaration(p);
		if (p->cur.type != TOK_ERROR && (p->cur.type == TOK_AUTO || g_cstyle)) {
			ASTNode *g = parser_variables_statement(p, stmt_line, g_cstyle);
			for (ASTNode *it = g; it; it = it->next)
				it->data.var_decl.is_ghost = 1;
			return g;
		}
		if (p->cur.type == TOK_IDENTIFIER && lexer_peek(p->lexer).type == TOK_LPAREN) {
			ASTNode *call = parser_expr(p);
			if (call && call->type == NODE_CALL) {
				call->data.call.is_ghost = 1;
				parser_consume(p, TOK_SEMICOLON, "Expected ';' after ghost proof call");
				return call;
			}
		}
		*p = saved;
		*p->lexer = saved_lex;
	}
	if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "local")) {
		Parser saved = *p;
		Lexer saved_lex = *p->lexer;
		parser_advance(p);
		int l_cstyle = parser_is_c_style_declaration(p);
		if (p->cur.type != TOK_ERROR && (p->cur.type == TOK_AUTO || l_cstyle)) {
			ASTNode *lv = parser_variables_statement(p, stmt_line, l_cstyle);
			for (ASTNode *it = lv; it; it = it->next)
				it->data.var_decl.is_local_stack_only = 1;
			return lv;
		}
		*p = saved;
		*p->lexer = saved_lex;
	}
	if (p->cur.type == TOK_AUTO || p->cur.type == TOK_CONST ||
		p->cur.type == TOK_ORBIT || is_c_style_decl) { return parser_variables_statement(p, stmt_line, is_c_style_decl); }
	if (p->cur.type == TOK_RETURN) {
		parser_advance(p);
		ASTNode *ret = arena_alloc(p->arena, sizeof(ASTNode));
		ret->type = NODE_RETURN;
		ret->data.ret_stmt.expr =
			(p->cur.type == TOK_SEMICOLON) ? NULL : parser_expr(p);
		if (p->active_lambda) {
			Type *rt = ret->data.ret_stmt.expr
			               ? parser_deduce_node_type(p, ret->data.ret_stmt.expr)
			               : NULL;
			if (!rt && ret->data.ret_stmt.expr) rt = ret->data.ret_stmt.expr->data_type;
			parser_note_lambda_return(p, rt, ret->data.ret_stmt.expr == NULL);
		}
		parser_consume(p, TOK_SEMICOLON, "Expected ';'");
		return ret;
	}
	if (p->cur.type == TOK_IF) { return parser_if_statement(p); }
	if (p->cur.type == TOK_WHILE) { return parser_while_statement(p); }
	if (p->cur.type == TOK_MATCH) {
		return parser_match(p);
	}
	if (p->cur.type == TOK_FOR) { return parser_for_statement(p); }
	if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "par") &&
	    lexer_peek(p->lexer).type == TOK_FOR) {
		parser_advance(p); // 'par'
		ASTNode *fl = parser_for_statement(p);
		if (fl && fl->type == NODE_FOR) {
			/* Convert range `par for (i in lo..hi)` to NODE_BATCH with is_parallel = 1. */
			ASTNode *bn = arena_alloc(p->arena, sizeof(*bn));
			bn->type = NODE_BATCH;
			bn->line = fl->line;
			bn->data.batch.is_parallel = 1;
			bn->data.batch.iterator_var = (fl->data.for_stmt.init && fl->data.for_stmt.init->type == NODE_VAR_DECL)
			                                  ? fl->data.for_stmt.init->data.var_decl.name : NULL;
			ASTNode *rn = arena_alloc(p->arena, sizeof(*rn));
			rn->type = NODE_RANGE;
			rn->data.range.left = (fl->data.for_stmt.init && fl->data.for_stmt.init->type == NODE_VAR_DECL)
			                          ? fl->data.for_stmt.init->data.var_decl.init : NULL;
			rn->data.range.right = (fl->data.for_stmt.cond && fl->data.for_stmt.cond->type == NODE_BINARY_OP)
			                           ? fl->data.for_stmt.cond->data.bin_op.right : NULL;
			rn->data.range.is_inclusive = (fl->data.for_stmt.cond && fl->data.for_stmt.cond->type == NODE_BINARY_OP &&
			                               fl->data.for_stmt.cond->data.bin_op.op == TOK_LEQ);
			bn->data.batch.collection = rn;
			bn->data.batch.body = fl->data.for_stmt.body;
			return bn;
		}
		if (fl && fl->type == NODE_BATCH) fl->data.batch.is_parallel = 1;
		return fl;
	}
	if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "lock") &&
	    lexer_peek(p->lexer).type == TOK_LPAREN) {
		parser_advance(p); // 'lock'
		parser_consume(p, TOK_LPAREN, "Expected '(' after 'lock'");
		ASTNode *ma = parser_expr(p);
		if (!(p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "as"))) {
			parser_report_error(p, "Expected 'as' in `lock (mutex as name)`");
			return NULL;
		}
		parser_advance(p); // 'as'
		char *ba = p->cur.text;
		parser_consume(p, TOK_IDENTIFIER, "Expected binding name after 'as'");
		ASTNode *mb = NULL;
		char *bb = NULL;
		if (p->cur.type == TOK_COMMA) {
			parser_advance(p);
			mb = parser_expr(p);
			if (!(p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "as"))) {
				parser_report_error(p, "Expected 'as' in dual `lock (a as x, b as y)`");
				return NULL;
			}
			parser_advance(p);
			bb = p->cur.text;
			parser_consume(p, TOK_IDENTIFIER, "Expected binding name after 'as'");
		}
		parser_consume(p, TOK_RPAREN, "Expected ')' after lock clause");
		int saved_decls = p->decl_count;
		Type *ta = ma->data_type ? ma->data_type : parser_deduce_node_type(p, ma);
		Type *dta = parser_mutex_payload(p, ta);
		ASTNode *da = arena_alloc(p->arena, sizeof(*da));
		da->type = NODE_VAR_DECL; da->line = stmt_line; da->data.var_decl.name = ba;
		da->data_type = dta ? dta : ta;
		PARSER_GROW(p, decls, p->decl_count + 1);
		p->decls[p->decl_count++] = (ParserDeclaration){ ba, da };
		if (mb && bb) {
			Type *tb = mb->data_type ? mb->data_type : parser_deduce_node_type(p, mb);
			Type *dtb = parser_mutex_payload(p, tb);
			ASTNode *db = arena_alloc(p->arena, sizeof(*db));
			db->type = NODE_VAR_DECL; db->line = stmt_line; db->data.var_decl.name = bb;
			db->data_type = dtb ? dtb : tb;
			PARSER_GROW(p, decls, p->decl_count + 1);
			p->decls[p->decl_count++] = (ParserDeclaration){ bb, db };
		}
		ASTNode *when_cond = NULL;
		if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "when")) {
			parser_advance(p);
			parser_consume(p, TOK_LPAREN, "Expected '(' after 'when'");
			when_cond = parser_expr(p);
			parser_consume(p, TOK_RPAREN, "Expected ')' after when condition");
		}
		ASTNode *body = parser_block(p);
		p->decl_count = saved_decls;
		ASTNode *ln = arena_alloc(p->arena, sizeof(*ln));
		ln->type = NODE_LOCK;
		ln->line = stmt_line;
		ln->data.lock_stmt.mutex_a = ma;
		ln->data.lock_stmt.bind_a = ba;
		ln->data.lock_stmt.mutex_b = mb;
		ln->data.lock_stmt.bind_b = bb;
		ln->data.lock_stmt.when_cond = when_cond;
		ln->data.lock_stmt.body = body;
		return ln;
	}
	if (p->cur.type == TOK_SWITCH) { return parser_switch_statement(p); }
	if (p->cur.type == TOK_BREAK) {
		parser_advance(p);
		parser_consume(p, TOK_SEMICOLON, "Expected ';' after 'break'");
		ASTNode *brk = arena_alloc(p->arena, sizeof(ASTNode));
		brk->type = NODE_BREAK;
		return brk;
	}
	if (p->cur.type == TOK_CONTINUE) {
		parser_advance(p);
		parser_consume(p, TOK_SEMICOLON, "Expected ';' after 'continue'");
		ASTNode *cont = arena_alloc(p->arena, sizeof(ASTNode));
		cont->type = NODE_CONTINUE;
		return cont;
	}
	if (p->cur.type == TOK_BATCH) { return parser_batch_statement(p); }
	if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "errdefer") &&
	    (lexer_peek(p->lexer).type == TOK_LBRACE || lexer_peek(p->lexer).type == TOK_IDENTIFIER ||
	     lexer_peek(p->lexer).type == TOK_RETURN)) {
		parser_advance(p);
		ASTNode *ed = arena_alloc(p->arena, sizeof(ASTNode));
		ed->type = NODE_ERRDEFER;
		ed->line = stmt_line;
		ed->data.errdefer.stmt = parser_statement(p);
		return ed;
	}
	if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "with") &&
	    lexer_peek(p->lexer).type == TOK_LPAREN) {
		parser_advance(p); // 'with'
		parser_consume(p, TOK_LPAREN, "Expected '(' after 'with'");
		parser_consume(p, TOK_MUT, "Expected 'mut' in scoped projection `with (mut expr as name)`");
		ASTNode *proj_expr = parser_expr(p);
		if (!(p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "as"))) {
			parser_report_error(p, "Expected 'as' in `with (mut expr as name)`");
			return NULL;
		}
		parser_advance(p); // 'as'
		char *bname = p->cur.text;
		parser_consume(p, TOK_IDENTIFIER, "Expected binding name after 'as'");
		parser_consume(p, TOK_RPAREN, "Expected ')' after `with (mut expr as name)`");
		int saved_decls = p->decl_count;
		ASTNode *bind = arena_alloc(p->arena, sizeof(ASTNode));
		bind->type = NODE_VAR_DECL;
		bind->line = stmt_line;
		bind->data.var_decl.name = bname;
		Type *bt = proj_expr->data_type ? proj_expr->data_type : parser_deduce_node_type(p, proj_expr);
		bind->data_type = bt;
		PARSER_GROW(p, decls, p->decl_count + 1);
		p->decls[p->decl_count++] = (ParserDeclaration){ bname, bind };
		ASTNode *body = parser_block(p);
		p->decl_count = saved_decls;
		ASTNode *wn = arena_alloc(p->arena, sizeof(ASTNode));
		wn->type = NODE_WITH_MUT;
		wn->line = stmt_line;
		wn->data.with_mut.expr = proj_expr;
		wn->data.with_mut.name = bname;
		wn->data.with_mut.body = body;
		return wn;
	}
	if (p->cur.type == TOK_DEFER) {
		parser_advance(p);
		ASTNode *captures = NULL;
		ASTNode **cap_tail = &captures;
		if (p->cur.type == TOK_LPAREN) {
			parser_advance(p); // eat '('
			while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
				char *cname = p->cur.text;
				parser_consume(p, TOK_IDENTIFIER, "Expected variable name in defer capture list");
				ASTNode *cnode = arena_alloc(p->arena, sizeof(ASTNode));
				cnode->type = NODE_VAR_DECL;
				cnode->data.var_decl.name = cname;
				*cap_tail = cnode;
				cap_tail = &cnode->next;
				if (p->cur.type == TOK_COMMA)
					parser_advance(p);
				else
					break;
			}
			parser_consume(p, TOK_RPAREN, "Expected ')' after defer capture list");
		}
		ASTNode *defer = arena_alloc(p->arena, sizeof(ASTNode));
		defer->type = NODE_DEFER;
		defer->data.defer.captures = captures;
		defer->data.defer.stmt = parser_statement(p);
		return defer;
	}
	if (p->cur.type == TOK_DROP) {
		parser_advance(p);
		ASTNode *drop = arena_alloc(p->arena, sizeof(ASTNode));
		drop->type = NODE_DROP;
		drop->data.drop.val = parser_expr(p);
		parser_consume(p, TOK_SEMICOLON, ";");
		return drop;
	}
	if (p->cur.type == TOK_IDENTIFIER &&
		strcmp(p->cur.text, "select") == 0 &&
		lexer_peek(p->lexer).type == TOK_LBRACE) {
		// select { case v = <- ch: ... ... default: ... } (IDEAS 3).
		// Polls each channel in order; first ready case runs. With no
		// ready case and no default, yields (drop{}) and re-polls --
		// cooperative blocking, zero atomics on the single thread.
		parser_advance(p); // 'select' (contextual keyword)
		parser_consume(p, TOK_LBRACE, "{");
		ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
		n->type = NODE_SELECT;
		struct SelectCase *head = NULL, **tail = &head;
		while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
			if (p->cur.type == TOK_DEFAULT) {
				parser_advance(p);
				parser_consume(p, TOK_COLON, ":");
				n->data.select_stmt.has_default = 1;
				n->data.select_stmt.default_body =
					parser_block(p);
				continue;
			}
			int case_is_kw = p->cur.type == TOK_CASE ||
							 (p->cur.type == TOK_IDENTIFIER &&
							  strcmp(p->cur.text, "case") == 0);
			if (!case_is_kw) {
				parser_report_error(p,
							 "Expected 'case' or 'default' in select");
				break;
			}
			parser_advance(p); // 'case'
			char *var_name = NULL;
			Type *var_t = NULL;
			if (p->cur.type == TOK_IDENTIFIER &&
				strcmp(p->cur.text, "default") != 0) {
				var_name = p->cur.text;
				parser_advance(p);
			} else {
				parser_report_error(p, "Expected variable name in select case");
			}
			// `v = <- ch` or `v := <- ch`
			if (p->cur.type == TOK_COLON_ASSIGN) {
				parser_advance(p);
			} else if (p->cur.type == TOK_ASSIGN) {
				parser_advance(p);
			} else {
				parser_report_error(p, "Expected '=' in select case");
			}
			parser_consume(p, TOK_RECV, "Expected '<-' in select case");
			ASTNode *chan_expr = parser_expr(p);
			parser_consume(p, TOK_COLON, ":");
			// Bare channel names arrive untyped here (globals are not in
			// p->decls); resolve against the symbol table so codegen's
			// chan<T> assertion holds. Same fallback NODE_RECV uses.
			if (!chan_expr->data_type &&
				chan_expr->type == NODE_VAR_REF) {
				for (int di = 0; di < p->decl_count; di++) {
					if (strcmp(p->decls[di].name,
							   chan_expr->data.var_ref.name) == 0 &&
						p->decls[di].node->data_type) {
						chan_expr->data_type =
							p->decls[di].node->data_type;
						break;
					}
				}
			}
			struct SelectCase *cs =
				arena_alloc(p->arena, sizeof(struct SelectCase));
			cs->chan = chan_expr;
			cs->next = NULL;
			// Bind the received value as a fresh const-like decl.
			if (var_name) {
				Type *ct =
					chan_expr->data_type ? chan_expr->data_type->inner
										 : NULL;
				ASTNode *vd =
					arena_alloc(p->arena, sizeof(ASTNode));
				vd->type = NODE_VAR_DECL;
				vd->data.var_decl.name = var_name;
				vd->data_type = ct;
				var_t = ct;
				cs->var_decl = vd;
			} else {
				cs->var_decl = NULL;
			}
            int saved_case_decls=p->decl_count;
            if (cs->var_decl && PARSER_GROW(p, decls, p->decl_count + 1)) {
                p->decls[p->decl_count].name=var_name;
                p->decls[p->decl_count++].node=cs->var_decl;
            }
            cs->body=parser_block(p);
            p->decl_count=saved_case_decls;
			(void)var_t;
			*tail = cs;
			tail = &cs->next;
		}
		parser_consume(p, TOK_RBRACE, "}");
		n->data.select_stmt.cases = head;
		return n;
	}
	if (p->cur.type == TOK_FILTER) {
		parser_advance(p);
		ASTNode *filt = arena_alloc(p->arena, sizeof(ASTNode));
		filt->type = NODE_FILTER;
		filt->data.filter.try_block = parser_block(p);
		parser_consume(p, TOK_DREGS, "Expected 'dregs'");
		parser_consume(p, TOK_LPAREN, "(");
		if (parser_is_c_style_declaration(p))
			filt->data.filter.err_type = parser_type(p);
		filt->data.filter.err_var = p->cur.text;
		parser_consume(p, TOK_IDENTIFIER, "err var");
		// Typed payload: `dregs (ParseErr e)`; a bare `(e)` uses i32.
		if (p->cur.type == TOK_COLON) {
			parser_report_declaration_style_error(p);
			return NULL;
		}
		parser_consume(p, TOK_RPAREN, ")");
        int catch_declarations=p->decl_count;
        ASTNode *error_binding=arena_alloc(p->arena,sizeof(*error_binding));
        error_binding->type=NODE_VAR_DECL;
        error_binding->data.var_decl.name=filt->data.filter.err_var;
        error_binding->data_type=filt->data.filter.err_type;
        if (!error_binding->data_type) {
            error_binding->data_type=arena_alloc(p->arena,sizeof(Type));
            error_binding->data_type->kind=TYPE_I32;
        }
        if (PARSER_GROW(p,decls,p->decl_count+1)) {
            p->decls[p->decl_count].name=filt->data.filter.err_var;
            p->decls[p->decl_count++].node=error_binding;
        }
		filt->data.filter.err_binding = error_binding;
		filt->data.filter.catch_block = parser_block(p);
        p->decl_count=catch_declarations;
		return filt;
	}
	if (p->cur.type == TOK_PRESS) {
		parser_advance(p);
		char *name = p->cur.text;
		parser_consume(p, TOK_IDENTIFIER, "Name");
		parser_consume(p, TOK_ASSIGN, "=");
		ASTNode *target = parser_expr(p);
		parser_consume(p, TOK_SEMICOLON, ";");
		ASTNode *press = arena_alloc(p->arena, sizeof(ASTNode));
		press->type = NODE_PRESS;
		press->data.press.name = name;
		press->data.press.target = target;
		return press;
	}
	if (p->cur.type == TOK_ALIAS ||
	    (parser_keyword(p, "type") && lexer_peek(p->lexer).type == TOK_IDENTIFIER)) {
		parser_advance(p);
		char *name = p->cur.text;
		parser_consume(p, TOK_IDENTIFIER, "Alias/type name");
		parser_consume(p, TOK_ASSIGN, "=");

		Type *target_type = parser_type(p);
		char *ref_expr = NULL;
		if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "where")) {
			size_t ws = p->lexer->pos;
			/* Advance past `where` and capture raw predicate until `;` at paren depth 0. */
			const char *src = p->lexer->src;
			size_t len = p->lexer->len;
			int depth = 0;
			size_t pe = ws;
			while (pe < len) {
				char ch = src[pe];
				if (ch == '(' || ch == '[' || ch == '{') depth++;
				else if ((ch == ')' || ch == ']' || ch == '}') && depth > 0) depth--;
				else if (ch == ';' && depth == 0) break;
				else if (ch == '\n') { p->lexer->line++; p->lexer->posL = pe + 1; }
				pe++;
			}
			size_t s = ws, e = pe;
			while (s < e && (src[s] == ' ' || src[s] == '\t' || src[s] == '\r' || src[s] == '\n')) s++;
			while (e > s && (src[e - 1] == ' ' || src[e - 1] == '\t' || src[e - 1] == '\r' || src[e - 1] == '\n')) e--;
			ref_expr = arena_alloc(p->arena, (e > s ? e - s : 0) + 1);
			if (e > s) memcpy(ref_expr, src + s, e - s);
			ref_expr[e > s ? e - s : 0] = '\0';
			p->lexer->pos = pe;
			p->lexer->posA = pe;
			parser_advance(p);
			if (target_type) {
				Type *copied = arena_alloc(p->arena, sizeof(*copied));
				*copied = *target_type;
				copied->refinement_name = name;
				target_type = copied;
			}
		}

		parser_consume(p, TOK_SEMICOLON, ";");
		ASTNode *alias = arena_alloc(p->arena, sizeof(ASTNode));
		alias->type = NODE_ALIAS;
		alias->line = stmt_line;
		alias->data.alias.name = name;
		alias->data.alias.refinement_expr = ref_expr;
		alias->data_type = target_type;
		if (PARSER_GROW(p,aliases,p->alias_count+1)) {
			p->aliases[p->alias_count].name = name;
			p->aliases[p->alias_count++].type = target_type;
		}

		return alias;
	}
	if (p->cur.type == TOK_LBRACE)
		return parser_block(p);
	ASTNode *expr = parser_expr(p);
	return parser_expr_stmt_tail(p, expr, p->in_value_block ? 2 : 1);
}
