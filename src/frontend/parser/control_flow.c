#include "internal.h"


ASTNode *parser_if_statement(Parser *p) {
		parser_advance(p);
		parser_consume(p, TOK_LPAREN, "Expected '(' after 'if'");
		ASTNode *cond = parser_expr(p);
		parser_consume(p, TOK_RPAREN, "Expected ')' after condition");

		int branch_declarations=p->decl_count;
		ASTNode *then_block = parser_statement(p);
		p->decl_count=branch_declarations;
		ASTNode *else_block = NULL;

		if (p->cur.type == TOK_ELSE) {
			parser_advance(p);
			else_block = parser_statement(p);
			p->decl_count=branch_declarations;
		}

		ASTNode *node = arena_alloc(p->arena, sizeof(ASTNode));
		node->type = NODE_IF;
		node->data.if_stmt.cond = cond;
		node->data.if_stmt.then_block = then_block;
		node->data.if_stmt.else_block = else_block;
		return node;
	}

static int is_loop_clause_kw(const char *s) {
	return s && (!strcmp(s, "invariant") || !strcmp(s, "decreases"));
}

static void parser_parse_loop_contracts(Parser *p, const char **inv_out, const char **dec_out,
                                        int allow_bare) {
		int in_attr_list = 0;
		while (!p->had_error) {
			if (parser_next_attr(p, &in_attr_list)) {
				if (p->cur.text && !strcmp(p->cur.text, "invariant")) {
					parser_advance(p);
					char *expr = parser_capture_attr_expr(p);
					*inv_out = parser_conjoin_expr(p->arena, *inv_out, expr);
				} else if (p->cur.text && !strcmp(p->cur.text, "decreases")) {
					parser_advance(p);
					char *expr = parser_capture_attr_expr(p);
					if (expr && *expr) *dec_out = expr;
				} else {
					parser_report_error(p, "Unknown loop attribute '@%s' (expected @invariant or @decreases)",
					                    p->cur.text ? p->cur.text : "");
					break;
				}
				continue;
			}
			if (p->cur.type == TOK_AT) {
				Token nx = lexer_peek(p->lexer);
				if (nx.type == TOK_IDENTIFIER && nx.text &&
				    (!strcmp(nx.text, "invariant") || !strcmp(nx.text, "decreases"))) {
					parser_advance(p);
					const char *kw = p->cur.text;
					parser_advance(p);
					char *expr = parser_capture_attr_expr(p);
					if (!strcmp(kw, "invariant"))
						*inv_out = parser_conjoin_expr(p->arena, *inv_out, expr);
					else if (expr && *expr)
						*dec_out = expr;
					in_attr_list = 1;
					continue;
				}
				break;
			}
			if (allow_bare && p->cur.type == TOK_IDENTIFIER &&
			           is_loop_clause_kw(p->cur.text)) {
				const char *kw = p->cur.text;
				parser_advance(p);
				char *expr = parser_capture_bare_clause(p, 0, is_loop_clause_kw);
				if (!strcmp(kw, "invariant"))
					*inv_out = parser_conjoin_expr(p->arena, *inv_out, expr);
				else if (expr && *expr)
					*dec_out = expr;
			} else {
				break;
			}
		}
	}

static ASTNode *parser_loop_body(Parser *p, const char **inv_out, const char **dec_out) {
		parser_parse_loop_contracts(p, inv_out, dec_out, 1);
		int saved_declarations = p->decl_count;
		parser_consume(p, TOK_LBRACE, "Expected '{'");
		parser_parse_loop_contracts(p, inv_out, dec_out, 0);
		ASTNode *block = arena_alloc(p->arena, sizeof(ASTNode));
		block->type = NODE_BLOCK;
		ASTNode **tail = &block->data.block.stmts;
		while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
			*tail = parser_statement(p);
			while (*tail)
				tail = &(*tail)->next;
		}
		parser_consume(p, TOK_RBRACE, "Expected '}'");
		p->decl_count = saved_declarations;
		return block;
	}

ASTNode *parser_while_statement(Parser *p) {
		parser_advance(p);
		parser_consume(p, TOK_LPAREN, "(");
		ASTNode *cond = parser_expr(p);
		parser_consume(p, TOK_RPAREN, ")");
		const char *inv_expr = NULL, *dec_expr = NULL;
		ASTNode *body = parser_loop_body(p, &inv_expr, &dec_expr);
		ASTNode *loop = arena_alloc(p->arena, sizeof(ASTNode));
		loop->type = NODE_WHILE;
		loop->data.while_stmt.cond = cond;
		loop->data.while_stmt.body = body;
		loop->data.while_stmt.invariant_expr = parser_specialize_contract(p, inv_expr);
		loop->data.while_stmt.decreases_expr = parser_specialize_contract(p, dec_expr);
		return loop;
	}

static Type *iteration_sequence_type(Parser *p, ASTNode *expression) {
	Type *type = parser_deduce_node_type(p, expression);
	if (type && (type->kind == TYPE_REF || type->kind == TYPE_AMP)) type = type->inner;
	return type && (type->kind == TYPE_ARRAY || type->kind == TYPE_SLICE ||
	                type->kind == TYPE_STRIDE || type->kind == TYPE_VEC) ? type : NULL;
}

static void parser_bind_iteration(Parser *p, char *name, Type *type) {
	ASTNode *decl = arena_alloc(p->arena, sizeof(*decl));
	decl->type = NODE_VAR_DECL;
	decl->data.var_decl.name = name;
	decl->data_type = type;
	PARSER_GROW(p, decls, p->decl_count + 1);
	p->decls[p->decl_count++] = (ParserDeclaration){name, decl};
}

int parser_struct_has_method(Parser *p, const char *struct_name, const char *method_name, int nparams) {
	if (!struct_name || !method_name) return 0;
	parser_require_impls(p, struct_name);
	size_t sl = strlen(struct_name), ml = strlen(method_name);
	char *mangled = arena_alloc(p->arena, sl + ml + 3);
	memcpy(mangled, struct_name, sl);
	mangled[sl] = '_';
	mangled[sl + 1] = '_';
	memcpy(mangled + sl + 2, method_name, ml + 1);
	for (int i = p->fn_sig_count - 1; i >= 0; --i) {
		ParserSignature *sig = &p->fn_sigs[i];
		if (strcmp(sig->name, mangled) == 0 && (nparams < 0 || sig->nparams == nparams))
			return 1;
	}
	return 0;
}

static Type *lookup_next_item_type(Parser *p, const char *struct_name) {
	if (!struct_name) return NULL;
	parser_require_impls(p, struct_name);
	size_t sl = strlen(struct_name);
	char *mangled = arena_alloc(p->arena, sl + 7);
	memcpy(mangled, struct_name, sl);
	memcpy(mangled + sl, "__next", 7);
	for (int i = p->fn_sig_count - 1; i >= 0; --i) {
		ParserSignature *sig = &p->fn_sigs[i];
		if (strcmp(sig->name, mangled) != 0 || sig->nparams != 1) continue;
		if (sig->ret && sig->ret->kind == TYPE_OPTION && sig->ret->inner)
			return sig->ret->inner;
	}
	return NULL;
}

static Type *lookup_iter_method_type(Parser *p, const char *struct_name) {
	if (!struct_name) return NULL;
	parser_require_impls(p, struct_name);
	size_t sl = strlen(struct_name);
	char *mangled = arena_alloc(p->arena, sl + 7);
	memcpy(mangled, struct_name, sl);
	memcpy(mangled + sl, "__iter", 7);
	for (int i = p->fn_sig_count - 1; i >= 0; --i) {
		ParserSignature *sig = &p->fn_sigs[i];
		if (strcmp(sig->name, mangled) != 0 || sig->nparams != 1) continue;
		if (sig->ret && sig->ret->kind == TYPE_STRUCT && sig->ret->name)
			return sig->ret;
	}
	return NULL;
}

Type *parser_iter_item_type(Parser *p, Type *t, int *needs_dot_iter) {
	if (needs_dot_iter) *needs_dot_iter = 0;
	if (!t) return NULL;
	if (t->kind == TYPE_REF || t->kind == TYPE_AMP) t = t->inner;
	if (!t || t->kind != TYPE_STRUCT || !t->name) return NULL;
	Type *direct = lookup_next_item_type(p, t->name);
	if (direct) return direct;
	Type *it_ty = lookup_iter_method_type(p, t->name);
	if (it_ty) {
		Type *item = lookup_next_item_type(p, it_ty->name);
		if (item) {
			if (needs_dot_iter) *needs_dot_iter = 1;
			return item;
		}
	}
	return NULL;
}

static ASTNode *build_iter_protocol_loop(Parser *p, ASTNode *src_expr, Type *src_type,
                                         int needs_dot_iter, Type *item_type,
                                         char *first_var, char *second_var, ASTNode *body, int line) {
	static unsigned long long iter_seq = 0;
	unsigned long long id = iter_seq++;
	char it_buf[64];
	snprintf(it_buf, sizeof(it_buf), "__wky_it_%llu", id);
	char *it_name = arena_strdup(p->arena, it_buf);

	ASTNode *init_expr = src_expr;
	Type *iter_struct_type = src_type;
	if (iter_struct_type && (iter_struct_type->kind == TYPE_REF || iter_struct_type->kind == TYPE_AMP))
		iter_struct_type = iter_struct_type->inner;
	if (needs_dot_iter) {
		Type *it_ret = lookup_iter_method_type(p, iter_struct_type->name);
		size_t sl = strlen(iter_struct_type->name);
		char *mangled = arena_alloc(p->arena, sl + 7);
		memcpy(mangled, iter_struct_type->name, sl);
		memcpy(mangled + sl, "__iter", 7);
		ASTNode *callee = arena_alloc(p->arena, sizeof(*callee));
		callee->type = NODE_VAR_REF;
		callee->line = line;
		callee->data.var_ref.name = mangled;
		ASTNode *icall = arena_alloc(p->arena, sizeof(*icall));
		icall->type = NODE_CALL;
		icall->line = line;
		icall->data.call.callee = callee;
		src_expr->next = NULL;
		icall->data.call.args = src_expr;
		icall->data_type = it_ret;
		init_expr = icall;
		iter_struct_type = it_ret;
	}

	ASTNode *it_decl = arena_alloc(p->arena, sizeof(*it_decl));
	it_decl->type = NODE_VAR_DECL;
	it_decl->line = line;
	it_decl->data.var_decl.name = it_name;
	it_decl->data.var_decl.init = init_expr;
	it_decl->data_type = iter_struct_type;

	/* _it.next() */
	size_t isl = strlen(iter_struct_type->name);
	char *next_mangled = arena_alloc(p->arena, isl + 7);
	memcpy(next_mangled, iter_struct_type->name, isl);
	memcpy(next_mangled + isl, "__next", 7);
	ASTNode *it_ref = arena_alloc(p->arena, sizeof(*it_ref));
	it_ref->type = NODE_VAR_REF;
	it_ref->line = line;
	it_ref->data.var_ref.name = it_name;
	it_ref->data_type = iter_struct_type;
	ASTNode *next_callee = arena_alloc(p->arena, sizeof(*next_callee));
	next_callee->type = NODE_VAR_REF;
	next_callee->line = line;
	next_callee->data.var_ref.name = next_mangled;
	ASTNode *next_call = arena_alloc(p->arena, sizeof(*next_call));
	next_call->type = NODE_CALL;
	next_call->line = line;
	next_call->data.call.callee = next_callee;
	next_call->data.call.args = it_ref;
	Type *opt_t = arena_alloc(p->arena, sizeof(*opt_t));
	opt_t->kind = TYPE_OPTION;
	opt_t->inner = item_type;
	next_call->data_type = opt_t;

	ASTNode *some_body = body;
	char *bind_name = first_var;
	if (second_var) {
		char p_buf[64];
		snprintf(p_buf, sizeof(p_buf), "__wky_ip_%llu", id);
		bind_name = arena_strdup(p->arena, p_buf);
		Type **fields = parser_type_arguments(p, item_type, "$$tuple", 2);
		ASTNode *p0_ref = arena_alloc(p->arena, sizeof(*p0_ref));
		p0_ref->type = NODE_VAR_REF;
		p0_ref->line = line;
		p0_ref->data.var_ref.name = bind_name;
		p0_ref->data_type = item_type;
		ASTNode *m0 = arena_alloc(p->arena, sizeof(*m0));
		m0->type = NODE_MEMBER_ACCESS;
		m0->line = line;
		m0->data.member_access.object = p0_ref;
		m0->data.member_access.member = "_0";
		m0->data_type = fields[0];
		ASTNode *d0 = arena_alloc(p->arena, sizeof(*d0));
		d0->type = NODE_VAR_DECL;
		d0->line = line;
		d0->data.var_decl.name = first_var;
		d0->data.var_decl.init = m0;
		d0->data_type = fields[0];

		ASTNode *p1_ref = arena_alloc(p->arena, sizeof(*p1_ref));
		p1_ref->type = NODE_VAR_REF;
		p1_ref->line = line;
		p1_ref->data.var_ref.name = bind_name;
		p1_ref->data_type = item_type;
		ASTNode *m1 = arena_alloc(p->arena, sizeof(*m1));
		m1->type = NODE_MEMBER_ACCESS;
		m1->line = line;
		m1->data.member_access.object = p1_ref;
		m1->data.member_access.member = "_1";
		m1->data_type = fields[1];
		ASTNode *d1 = arena_alloc(p->arena, sizeof(*d1));
		d1->type = NODE_VAR_DECL;
		d1->line = line;
		d1->data.var_decl.name = second_var;
		d1->data.var_decl.init = m1;
		d1->data_type = fields[1];

		d0->next = d1;
		d1->next = body;
		some_body = arena_alloc(p->arena, sizeof(*some_body));
		some_body->type = NODE_BLOCK;
		some_body->line = line;
		some_body->data.block.stmts = d0;
	}

	ASTNode *bdecl = arena_alloc(p->arena, sizeof(*bdecl));
	bdecl->type = NODE_VAR_DECL;
	bdecl->line = line;
	bdecl->data.var_decl.name = bind_name;
	bdecl->data_type = item_type;

	ASTNode *arm_some = arena_alloc(p->arena, sizeof(*arm_some));
	arm_some->type = NODE_MATCH_ARM;
	arm_some->line = line;
	arm_some->data.match_arm.variant_name = "some";
	arm_some->data.match_arm.bindings = bdecl;
	arm_some->data.match_arm.body = some_body;

	ASTNode *brk = arena_alloc(p->arena, sizeof(*brk));
	brk->type = NODE_BREAK;
	brk->line = line;
	ASTNode *arm_none = arena_alloc(p->arena, sizeof(*arm_none));
	arm_none->type = NODE_MATCH_ARM;
	arm_none->line = line;
	arm_none->data.match_arm.variant_name = "none";
	arm_none->data.match_arm.body = brk;
	arm_some->next = arm_none;

	ASTNode *mnode = arena_alloc(p->arena, sizeof(*mnode));
	mnode->type = NODE_MATCH;
	mnode->line = line;
	mnode->data.match_stmt.target = next_call;
	mnode->data.match_stmt.arms = arm_some;

	ASTNode *wbody = arena_alloc(p->arena, sizeof(*wbody));
	wbody->type = NODE_BLOCK;
	wbody->line = line;
	wbody->data.block.stmts = mnode;

	ASTNode *cond = arena_alloc(p->arena, sizeof(*cond));
	cond->type = NODE_LITERAL;
	cond->line = line;
	cond->data.literal.i_val = 1;
	cond->data.literal.i64_val = 1;
	cond->data_type = parser_bool_result_type(p);

	ASTNode *wloop = arena_alloc(p->arena, sizeof(*wloop));
	wloop->type = NODE_WHILE;
	wloop->line = line;
	wloop->data.while_stmt.cond = cond;
	wloop->data.while_stmt.body = wbody;

	it_decl->next = wloop;
	ASTNode *outer = arena_alloc(p->arena, sizeof(*outer));
	outer->type = NODE_BLOCK;
	outer->line = line;
	outer->data.block.stmts = it_decl;
	return outer;
}

static ASTNode *parser_tuple_iteration(Parser *p, int has_paren) {
	parser_advance(p);
	char *first = p->cur.text;
	parser_consume(p, TOK_IDENTIFIER, "Expected first iteration binding");
	parser_consume(p, TOK_COMMA, "Expected ',' between iteration bindings");
	char *second = p->cur.text;
	parser_consume(p, TOK_IDENTIFIER, "Expected second iteration binding");
	parser_consume(p, TOK_RPAREN, "Expected ')' after iteration bindings");
	parser_consume(p, TOK_IN, "Expected 'in'");
	ASTNode *call = parser_expr(p);
	if (has_paren) parser_consume(p, TOK_RPAREN, "Expected ')'");
	ASTNode *callee = call && call->type == NODE_CALL ? call->data.call.callee : NULL;
	const char *name = callee && callee->type == NODE_VAR_REF ? callee->data.var_ref.name : "";
	int kind = !strcmp(name, "enumerate") ? WKY_ITER_ENUMERATE : !strcmp(name, "zip") ? WKY_ITER_ZIP :
	           !strcmp(name, "zip_shortest") ? WKY_ITER_ZIP_SHORTEST : WKY_ITER_PLAIN;
	ASTNode *left = callee ? call->data.call.args : NULL;
	ASTNode *right = left ? left->next : NULL;
	Type *left_type = NULL, *right_type = NULL;
	if (!kind && !strcmp(first, second)) {
		parser_report_error_code(p, STILL_E_TYPE, "tuple iteration needs distinct bindings");
		return NULL;
	}
	if (!kind) {
		Type *pair_type = parser_deduce_node_type(p, call);
		Type **fields = pair_type ? parser_type_arguments(p, pair_type, "$$tuple", 2) : NULL;
		if (fields) {
			Type *f0 = fields[0], *f1 = fields[1];
			if (f0 && (f0->kind == TYPE_REF || f0->kind == TYPE_AMP)) f0 = f0->inner;
			if (f1 && (f1->kind == TYPE_REF || f1->kind == TYPE_AMP)) f1 = f1->inner;
			if (f0 && f1 &&
			    (f0->kind == TYPE_ARRAY || f0->kind == TYPE_SLICE || f0->kind == TYPE_VEC || f0->kind == TYPE_STRIDE) &&
			    (f1->kind == TYPE_ARRAY || f1->kind == TYPE_SLICE || f1->kind == TYPE_VEC || f1->kind == TYPE_STRIDE)) {
				kind = WKY_ITER_ZIP_PAIR;
				left = call;
				right = NULL;
				left_type = f0;
				right_type = f1;
			}
		}
		if (!kind) {
			int needs_dot_iter = 0;
			Type *src_ty = parser_deduce_node_type(p, call);
			Type *item_ty = parser_iter_item_type(p, src_ty, &needs_dot_iter);
			Type **tfields = item_ty ? parser_type_arguments(p, item_ty, "$$tuple", 2) : NULL;
			if (tfields) {
				int outer = p->decl_count;
				parser_bind_iteration(p, first, tfields[0]);
				parser_bind_iteration(p, second, tfields[1]);
				const char *invariant = NULL, *decreases = NULL;
				ASTNode *body = parser_loop_body(p, &invariant, &decreases);
				p->decl_count = outer;
				return build_iter_protocol_loop(p, call, src_ty, needs_dot_iter, item_ty, first, second, body, call->line);
			}
			parser_report_error_code(p, STILL_E_TYPE,
				"tuple iteration needs distinct bindings and enumerate(s), zip(a, b), zip_shortest(a, b), a sequence pair, or a tuple iterator");
			return NULL;
		}
	} else {
		if (!left || (kind == WKY_ITER_ENUMERATE ? right != NULL : !right || right->next) ||
		    !strcmp(first, second)) {
			parser_report_error_code(p, STILL_E_TYPE,
				"tuple iteration needs distinct bindings and enumerate(s), zip(a, b) or zip_shortest(a, b)");
			return NULL;
		}
		left_type = iteration_sequence_type(p, left);
		right_type = right ? iteration_sequence_type(p, right) : NULL;
		if (!left_type || (right && !right_type)) {
			parser_report_error_code(p, STILL_E_TYPE, "tuple iteration needs arrays, slices or vecs");
			return NULL;
		}
	}
	Type *index = arena_alloc(p->arena, sizeof(*index));
	index->kind = TYPE_I64;
	int outer = p->decl_count;
	parser_bind_iteration(p, first, kind == WKY_ITER_ENUMERATE ? index : left_type->inner);
	parser_bind_iteration(p, second, kind == WKY_ITER_ENUMERATE ? left_type->inner : right_type->inner);
	const char *invariant = NULL, *decreases = NULL;
	ASTNode *body = parser_loop_body(p, &invariant, &decreases);
	p->decl_count = outer;
	ASTNode *loop = arena_alloc(p->arena, sizeof(*loop));
	loop->type = NODE_BATCH;
	loop->line = call->line;
	loop->data.batch.iterator_var = first;
	loop->data.batch.second_var = second;
	loop->data.batch.sequence_kind = kind;
	loop->data.batch.collection = left;
	loop->data.batch.second_collection = right;
	loop->data.batch.body = body;
	return loop;
}

ASTNode *parser_for_statement(Parser *p) {
		parser_advance(p);
		int has_paren = 0;
		int is_for_in = 0;

		if (p->cur.type == TOK_LPAREN) {
			Lexer temp = *p->lexer;
			int depth = 0;
			Token t = lexer_next(&temp);
			while (t.type != TOK_EOF && t.type != TOK_LBRACE) {
				if (t.type == TOK_SEMICOLON && depth == 0) break;
				if (t.type == TOK_LPAREN || t.type == TOK_LBRACKET) depth++;
				else if ((t.type == TOK_RPAREN || t.type == TOK_RBRACKET) && depth > 0) depth--;
				else if (t.type == TOK_IN && depth == 0) {
					has_paren = 1;
					is_for_in = 1;
					break;
				}
				t = lexer_next(&temp);
			}
		} else {
			is_for_in = 1;
		}

		if (is_for_in) {
			if (has_paren)
				parser_advance(p); // eat '('
			if (p->cur.type == TOK_LPAREN) return parser_tuple_iteration(p, has_paren);
			int iter_mode = 0;
			Type *iter_type = NULL;
			if (p->cur.type == TOK_AUTO) {
				parser_advance(p); // optional 'auto'
			} else if (p->cur.type == TOK_MUT) {
				iter_mode = 2;
				parser_advance(p);
			} else if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "take") &&
			           lexer_peek(p->lexer).type != TOK_IN) {
				iter_mode = 3;
				parser_advance(p);
			}
			// Optional explicit element type before variable name (e.g. `for (mut u32 x in mut v)`).
			if (p->cur.type != TOK_IN && parser_is_type_token(p->cur.type)) {
				Lexer la = *p->lexer;
				Token nxt = lexer_next(&la);
				if (nxt.type != TOK_IN && nxt.type != TOK_COMMA) {
					iter_type = parser_type(p);
				}
			}
			char *iter = p->cur.text;
			parser_consume(p, TOK_IDENTIFIER, "Expected loop variable name");
			// `for (x, y in data)` dataloader iteration or tail-safe SIMD loop `for (u8xN chunk, live in text)`
			if (p->cur.type == TOK_COMMA) {
				if (iter_type && iter_type->kind == TYPE_SIMD) {
					parser_advance(p);
					char *live_name = p->cur.text;
					parser_consume(p, TOK_IDENTIFIER, "Expected live mask variable name after ','");
					parser_consume(p, TOK_IN, "Expected 'in'");
					ASTNode *src_expr = parser_expr(p);
					if (has_paren)
						parser_consume(p, TOK_RPAREN, "Expected ')'");
					int outer_decls = p->decl_count;
					ASTNode *chunk_decl = arena_alloc(p->arena, sizeof(ASTNode));
					chunk_decl->type = NODE_VAR_DECL;
					chunk_decl->data.var_decl.name = iter;
					chunk_decl->data_type = iter_type;
					ASTNode *live_decl = arena_alloc(p->arena, sizeof(ASTNode));
					live_decl->type = NODE_VAR_DECL;
					live_decl->data.var_decl.name = live_name;
					live_decl->data_type = parser_simd_make_type(p, TYPE_BOOL, iter_type->array_len, iter_type->is_native_simd, 1);
					if (PARSER_GROW(p, decls, p->decl_count + 2)) {
						p->decls[p->decl_count].name = iter;
						p->decls[p->decl_count].node = chunk_decl;
						p->decl_count++;
						p->decls[p->decl_count].name = live_name;
						p->decls[p->decl_count].node = live_decl;
						p->decl_count++;
					}
					const char *inv_expr = NULL, *dec_expr = NULL;
					ASTNode *body = parser_loop_body(p, &inv_expr, &dec_expr);
					p->decl_count = outer_decls;
					ASTNode *fs = arena_alloc(p->arena, sizeof(ASTNode));
					fs->type = NODE_FOR_SIMD;
					fs->line = p->prev.line;
					fs->data.for_simd.vec_type = iter_type;
					fs->data.for_simd.chunk_name = iter;
					fs->data.for_simd.live_name = live_name;
					fs->data.for_simd.src_expr = src_expr;
					fs->data.for_simd.body = body;
					return fs;
				}
				parser_advance(p);
				char *var_y = p->cur.text;
				parser_consume(p, TOK_IDENTIFIER, "Expected second loop variable name after ','");
				parser_consume(p, TOK_IN, "Expected 'in'");
				ASTNode *loader_expr = parser_expr(p);
				if (has_paren)
					parser_consume(p, TOK_RPAREN, "Expected ')'");
				p->uses_torch = 1;
				int outer_decls = p->decl_count;
				ASTNode *dx = arena_alloc(p->arena, sizeof(ASTNode));
				dx->type = NODE_VAR_DECL;
				dx->data.var_decl.name = iter;
				dx->data_type = parser_torch_make_type(p, TYPE_TENSOR, NULL);
				ASTNode *dy = arena_alloc(p->arena, sizeof(ASTNode));
				dy->type = NODE_VAR_DECL;
				dy->data.var_decl.name = var_y;
				dy->data_type = parser_torch_make_type(p, TYPE_TENSOR, NULL);
				if (PARSER_GROW(p, decls, p->decl_count + 2)) {
					p->decls[p->decl_count++] = (ParserDeclaration){ iter, dx };
					p->decls[p->decl_count++] = (ParserDeclaration){ var_y, dy };
				}
				const char *inv_expr = NULL, *dec_expr = NULL;
				ASTNode *body = parser_loop_body(p, &inv_expr, &dec_expr);
				p->decl_count = outer_decls;
				ASTNode *fd = arena_alloc(p->arena, sizeof(ASTNode));
				fd->type = NODE_FOR_DATA;
				fd->line = p->prev.line;
				fd->data.for_data.var_x = iter;
				fd->data.for_data.var_y = var_y;
				fd->data.for_data.loader = loader_expr;
				fd->data.for_data.body = body;
				return fd;
			}
			parser_consume(p, TOK_IN, "Expected 'in'");
			int coll_mode = 0;
			if (p->cur.type == TOK_MUT) {
				coll_mode = 2;
				parser_advance(p);
			} else if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "take")) {
				coll_mode = 3;
				parser_advance(p);
			}
			if (iter_mode != coll_mode) {
				parser_report_error_code(p, STILL_E_TYPE,
					"for-in loop mode mismatch: pair 'mut x in mut c' or 'take x in take c'");
				return NULL;
			}
			ASTNode *iter_expr = parser_expr(p);
			int sequence_kind = WKY_ITER_PLAIN;
			ASTNode *iter_parameter = NULL;
			if (iter_expr && iter_expr->type == NODE_RANGE && !iter_expr->data.range.step &&
			    p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "step")) {
				parser_advance(p);
				iter_expr->data.range.step = parser_expr(p);
			}
			if (iter_expr && iter_expr->type == NODE_RANGE &&
			    (iter_expr->data.range.step || iter_expr->data.range.has_length ||
			     !iter_expr->data.range.right ||
			     (iter_type && iter_type->kind == TYPE_U64) ||
			     (iter_expr->data.range.left && iter_expr->data.range.left->type == NODE_FROM_END) ||
			     (iter_expr->data.range.right && iter_expr->data.range.right->type == NODE_FROM_END)))
				sequence_kind = WKY_ITER_STEPPED_RANGE;
			if (iter_expr && iter_expr->type != NODE_RANGE) {
				Type *rt = parser_deduce_node_type(p, iter_expr);
				if (rt && rt->is_range) {
					if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "step")) {
						parser_advance(p);
						ASTNode *wrap = arena_alloc(p->arena, sizeof(*wrap));
						wrap->type = NODE_RANGE;
						wrap->line = iter_expr->line;
						wrap->data.range.left = iter_expr;
						wrap->data.range.step = parser_expr(p);
						iter_expr = wrap;
					}
					sequence_kind = WKY_ITER_STEPPED_RANGE;
				}
			}
			ASTNode *callee = iter_expr && iter_expr->type == NODE_CALL ? iter_expr->data.call.callee : NULL;
			if (callee && callee->type == NODE_MEMBER_ACCESS) {
				ASTNode *base = callee->data.member_access.object;
				Type *type = iteration_sequence_type(p, base);
				const char *method = callee->data.member_access.member;
				if (type && (!strcmp(method, "chunks") || !strcmp(method, "windows"))) {
					iter_parameter = iter_expr->data.call.args;
					if (!iter_parameter || iter_parameter->next) {
						parser_report_error_code(p, STILL_E_TYPE, "chunks and windows expect one size");
						return NULL;
					}
					sequence_kind = !strcmp(method, "chunks") ? WKY_ITER_CHUNKS : WKY_ITER_WINDOWS;
					iter_type = arena_alloc(p->arena, sizeof(*iter_type));
					iter_type->kind = TYPE_SLICE;
					iter_type->inner = type->inner;
					iter_type->is_text = type->is_text;
					iter_expr = base;
				}
			}
			if (has_paren)
				parser_consume(p, TOK_RPAREN, "Expected ')'");
			int batch_outer_decls = p->decl_count;
			if (sequence_kind) {
				if (iter_mode) {
					parser_report_error_code(p, STILL_E_TYPE, "range adapters use read-only iteration bindings");
					return NULL;
				}
				if (!iter_type) {
					iter_type = arena_alloc(p->arena, sizeof(*iter_type));
					iter_type->kind = TYPE_I64;
				}
				parser_bind_iteration(p, iter, iter_type);
			}
			int proto_needs_iter = 0;
			Type *proto_src_type = NULL;
			Type *proto_item_type = NULL;
			if (iter_expr && iter_expr->type != NODE_RANGE && !sequence_kind && !iter_type) {
				Type *col_t = parser_deduce_node_type(p, iter_expr);
				if (col_t && col_t->kind == TYPE_NN_MODULE) {
					Type *elem_t = NULL;
					if (iter_expr->type == NODE_VAR_REF) {
						ASTNode *fd = parser_find_decl(p, iter_expr->data.var_ref.name);
						if (fd && fd->type == NODE_VAR_DECL && fd->data.var_decl.model_elem_type)
							elem_t = fd->data.var_decl.model_elem_type;
					} else if (iter_expr->type == NODE_MEMBER_ACCESS && iter_expr->data.member_access.object) {
						Type *ot = parser_deduce_node_type(p, iter_expr->data.member_access.object);
						if (ot && ot->kind == TYPE_NN_MODULE && ot->name) {
							ASTNode *fd = parser_model_find_field(p, ot->name, iter_expr->data.member_access.member);
							if (fd && fd->data.var_decl.model_elem_type) elem_t = fd->data.var_decl.model_elem_type;
						}
					}
					if (!elem_t) elem_t = parser_torch_make_type(p, TYPE_NN_MODULE, NULL);
					iter_type = elem_t;
					ASTNode *bdecl = arena_alloc(p->arena, sizeof(ASTNode));
					bdecl->type = NODE_VAR_DECL;
					bdecl->line = p->prev.line;
					bdecl->data.var_decl.name = iter;
					bdecl->data_type = elem_t;
					if (PARSER_GROW(p, decls, p->decl_count + 1))
						p->decls[p->decl_count++] = (ParserDeclaration){ iter, bdecl };
				} else {
					Type *it_item = parser_iter_item_type(p, col_t, &proto_needs_iter);
					if (it_item) {
						proto_src_type = col_t;
						proto_item_type = it_item;
						parser_bind_iteration(p, iter, it_item);
					}
				}
			} else if (iter_expr && iter_expr->type != NODE_RANGE && !sequence_kind && iter_type) {
				Type *col_t = parser_deduce_node_type(p, iter_expr);
				Type *it_item = parser_iter_item_type(p, col_t, &proto_needs_iter);
				if (it_item) {
					proto_src_type = col_t;
					proto_item_type = it_item;
					parser_bind_iteration(p, iter, iter_type);
				}
			}
			const char *inv_expr = NULL, *dec_expr = NULL;
			ASTNode *body = parser_loop_body(p, &inv_expr, &dec_expr);
			p->decl_count = batch_outer_decls;

			if (proto_item_type) {
				if (iter_mode != 0) {
					parser_report_error_code(p, STILL_E_TYPE,
						"iterator protocol loops use read-only bindings (for (x in it))");
					return NULL;
				}
				return build_iter_protocol_loop(p, iter_expr, proto_src_type, proto_needs_iter,
				                                proto_item_type, iter, NULL, body, iter_expr->line);
			}

			if (iter_expr && iter_expr->type == NODE_RANGE && !sequence_kind) {
				if (iter_mode != 0) {
					parser_report_error_code(p, STILL_E_TYPE,
						"mut/take loop modes require a collection, not a range");
					return NULL;
				}
				ASTNode *start = iter_expr->data.range.left;
				ASTNode *end = iter_expr->data.range.right;
				int is_inc = iter_expr->data.range.is_inclusive;

				if (!start) {
					start = arena_alloc(p->arena, sizeof(ASTNode));
					start->type = NODE_LITERAL;
					start->data.literal.i_val = 0;
					start->data.literal.i64_val = 0;
					Type *i64_t = arena_alloc(p->arena, sizeof(Type));
					i64_t->kind = TYPE_I64;
					start->data_type = i64_t;
				}

				Type *idx_type = start->data_type ? start->data_type
								: (end && end->data_type ? end->data_type : NULL);
				if (start->type == NODE_LITERAL && start->data.literal.i64_val >= 0 &&
				    end && end->data_type &&
				    (end->data_type->kind == TYPE_I64 || end->data_type->kind == TYPE_U64 ||
				     end->data_type->kind == TYPE_I128 || end->data_type->kind == TYPE_U128) &&
				    (!idx_type || (idx_type->kind != TYPE_U64 && idx_type->kind != TYPE_I64 &&
				                   idx_type->kind != TYPE_I128 && idx_type->kind != TYPE_U128))) {
					idx_type = end->data_type;
				}
				if (!idx_type) {
					idx_type = arena_alloc(p->arena, sizeof(Type));
					idx_type->kind = TYPE_I64;
				}

				ASTNode *init = arena_alloc(p->arena, sizeof(ASTNode));
				init->type = NODE_VAR_DECL;
				init->data.var_decl.name = iter;
				init->data.var_decl.init = start;
				init->data.var_decl.is_const = 0;
				init->data_type = idx_type;

				ASTNode *iter_ref = arena_alloc(p->arena, sizeof(ASTNode));
				iter_ref->type = NODE_VAR_REF;
				iter_ref->data.var_ref.name = iter;
				iter_ref->data_type = idx_type;

				ASTNode *cond = arena_alloc(p->arena, sizeof(ASTNode));
				cond->type = NODE_BINARY_OP;
				cond->data.bin_op.op = is_inc ? TOK_LEQ : TOK_LANGLE;
				cond->data.bin_op.left = iter_ref;
				cond->data.bin_op.right = end;
				cond->data_type = parser_bool_result_type(p);

				ASTNode *step_ref = arena_alloc(p->arena, sizeof(ASTNode));
				step_ref->type = NODE_VAR_REF;
				step_ref->data.var_ref.name = iter;
				step_ref->data_type = idx_type;

				ASTNode *one_lit = arena_alloc(p->arena, sizeof(ASTNode));
				one_lit->type = NODE_LITERAL;
				one_lit->data.literal.i_val = 1;
				one_lit->data.literal.i64_val = 1;
				one_lit->data_type = idx_type;

				ASTNode *add_one = arena_alloc(p->arena, sizeof(ASTNode));
				add_one->type = NODE_BINARY_OP;
				add_one->data.bin_op.op = TOK_PLUS;
				add_one->data.bin_op.left = step_ref;
				add_one->data.bin_op.right = one_lit;
				add_one->data_type = idx_type;

				ASTNode *step = arena_alloc(p->arena, sizeof(ASTNode));
				step->type = NODE_ASSIGN;
				step->data.assign.target = step_ref;
				step->data.assign.value = add_one;

				ASTNode *loop = arena_alloc(p->arena, sizeof(ASTNode));
				loop->type = NODE_FOR;
				loop->data.for_stmt.init = init;
				loop->data.for_stmt.cond = cond;
				loop->data.for_stmt.step = step;
				loop->data.for_stmt.body = body;
				loop->data.for_stmt.invariant_expr = parser_specialize_contract(p, inv_expr);
				loop->data.for_stmt.decreases_expr = parser_specialize_contract(p, dec_expr);
				loop->data.for_stmt.is_inclusive_range = is_inc;
				return loop;
			} else {
				ASTNode *batch = arena_alloc(p->arena, sizeof(ASTNode));
				batch->type = NODE_BATCH;
				batch->data.batch.iterator_var = iter;
				batch->data.batch.iter_mode = iter_mode;
				batch->data.batch.coll_mode = coll_mode;
				batch->data.batch.iter_type = iter_type;
				batch->data.batch.sequence_kind = sequence_kind;
				batch->data.batch.parameter = iter_parameter;
				batch->data.batch.collection = iter_expr;
				batch->data.batch.body = body;
				return batch;
			}
		}

		parser_consume(p, TOK_LPAREN, "(");
		// for init; cond; step { body } -- any clause may be empty.
		// Declarations and expression statements consume their own ';' via
		// parse_statement/parse_expr_stmt_tail; an empty init consumes it
		// here. After this block p->cur is always just past the first ';'.
		ASTNode *init = NULL;
		if (p->cur.type != TOK_SEMICOLON) {
			init = parser_var_or_expr_no_semi(p);
		} else
			parser_consume(p, TOK_SEMICOLON, ";");

		ASTNode *cond = NULL;
		if (p->cur.type != TOK_SEMICOLON)
			cond = parser_expr(p);
		parser_consume(p, TOK_SEMICOLON, "Expected ';' after for condition");

		ASTNode *step = NULL;
		if (p->cur.type != TOK_RPAREN)
			step = parser_expr_stmt_tail(p, parser_expr(p), 0);
		parser_consume(p, TOK_RPAREN, ")");

		const char *inv_expr = NULL, *dec_expr = NULL;
		ASTNode *body = parser_loop_body(p, &inv_expr, &dec_expr);

		ASTNode *loop = arena_alloc(p->arena, sizeof(ASTNode));
		loop->type = NODE_FOR;
		loop->data.for_stmt.init = init;
		loop->data.for_stmt.cond = cond;
		loop->data.for_stmt.step = step;
		loop->data.for_stmt.body = body;
		loop->data.for_stmt.invariant_expr = parser_specialize_contract(p, inv_expr);
		loop->data.for_stmt.decreases_expr = parser_specialize_contract(p, dec_expr);
		return loop;
	}

ASTNode *parser_switch_statement(Parser *p) {
		parser_advance(p);
		parser_consume(p, TOK_LPAREN, "(");
		ASTNode *value = parser_expr(p);
		parser_consume(p, TOK_RPAREN, ")");
		parser_consume(p, TOK_LBRACE, "Expected '{' after switch value");

		ASTNode *cases_head = NULL;
		ASTNode **cases_tail = &cases_head;

		int seen_default = 0;
		while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
			int case_line = p->cur.line; // `case`/`default` keyword line
			int is_default = 0;
			ASTNode *case_expr = NULL;
			if (p->cur.type == TOK_CASE) {
				parser_advance(p);
				case_expr = parser_expr(p);
			} else if (p->cur.type == TOK_DEFAULT) {
				parser_advance(p);
				is_default = 1;
				if (seen_default)
					parser_report_error(p, "Duplicate 'default' in switch");
				seen_default = 1;
			} else {
				parser_report_error(p,
							 "Expected 'case' or 'default' inside switch");
				break;
			}
			parser_consume(p, TOK_COLON, "Expected ':' after case label");

			// Body: statements until the next case/default/close. C
			// fallthrough semantics come free -- consecutive cases just run
			// into each other because we don't emit anything between them.
			ASTNode *body_head = NULL;
			ASTNode **body_tail = &body_head;
			while (p->cur.type != TOK_CASE && p->cur.type != TOK_DEFAULT &&
				   p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
				ASTNode *s = parser_statement(p);
				if (!s)
					break;
				*body_tail = s;
				while (*body_tail)
					body_tail = &(*body_tail)->next;
			}

			ASTNode *cs = arena_alloc(p->arena, sizeof(ASTNode));
			cs->type = NODE_CASE;
			cs->line = case_line;
			cs->data.case_stmt.expr = case_expr;
			// Wrap the statement chain in a NODE_BLOCK: codegen_stmt
			// dispatches one node at a time, and only NODE_BLOCK iterates.
			ASTNode *body_block = arena_alloc(p->arena, sizeof(ASTNode));
			body_block->type = NODE_BLOCK;
			body_block->data.block.stmts = body_head;
			cs->data.case_stmt.body = body_block;

			*cases_tail = cs;
			cases_tail = &cs->next;
			(void)is_default; // default == NULL expr
		}
		parser_consume(p, TOK_RBRACE, "Expected '}' to close switch");

		ASTNode *sw = arena_alloc(p->arena, sizeof(ASTNode));
		sw->type = NODE_SWITCH;
		sw->data.switch_stmt.value = value;
		sw->data.switch_stmt.cases = cases_head;
		return sw;
	}

ASTNode *parser_batch_statement(Parser *p) {
		parser_advance(p);
		parser_consume(p, TOK_LPAREN, "(");
		char *iter = p->cur.text;
		parser_consume(p, TOK_IDENTIFIER, "Expected iterator var");
		parser_consume(p, TOK_IN, "Expected 'in'");
		ASTNode *coll = parser_expr(p);
		parser_consume(p, TOK_RPAREN, ")");
		ASTNode *batch = arena_alloc(p->arena, sizeof(ASTNode));
		batch->type = NODE_BATCH;
		batch->data.batch.iterator_var = iter;
		batch->data.batch.collection = coll;
		batch->data.batch.body = parser_block(p);
		return batch;
	}
