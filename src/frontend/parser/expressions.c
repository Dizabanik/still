#include "internal.h"

static ASTNode *parser_unary_inner(Parser *p);
static ASTNode *parser_binop_rhs(Parser *p, int expr_prec, ASTNode *lhs);

// 2. Implement parse_unary
ASTNode *parser_unary(Parser *p) {
	if (p->recursion_depth >= 128) {
		parser_report_error_code(p, STILL_E_ARITY, "expression nesting depth limit (128) exceeded");
		return NULL;
	}
	p->recursion_depth++;
	Token start=p->cur;
	ASTNode *node;
	node=parser_unary_inner(p);
	p->recursion_depth--;
	if (node && (start.type==TOK_STAR || start.type==TOK_AMP || start.type==TOK_MINUS ||
		start.type==TOK_BANG || start.type==TOK_TILDE || start.type==TOK_DOTDOT ||
		start.type==TOK_DOTDOTEQ || start.type==TOK_RECV)) {
		node->line=start.line; node->column=(int)start.posA; node->span_length=(int)start.len;
	}
	return node;
}

static ASTNode *parser_unary_inner(Parser *p) {
	if (p->cur.type == TOK_CARET) {
		ASTNode *bound = arena_alloc(p->arena, sizeof(*bound));
		bound->type = NODE_FROM_END;
		bound->line = p->cur.line;
		parser_advance(p);
		ASTNode *inner = parser_unary(p);
		if (!inner) return NULL;
		bound->data.deref.expr = parser_binop_rhs(p, 4, inner);
		bound->data_type = bound->data.deref.expr ? bound->data.deref.expr->data_type : NULL;
		return bound;
	}
	if (p->cur.type == TOK_MUT) {
		parser_advance(p);
		ASTNode *view = parser_unary(p);
		if (!view) return NULL;
		if (view->type == NODE_SLICE_INDEX || view->type == NODE_SLICE_SPLIT) {
			view->arg_mode = 2;
			if (view->type == NODE_SLICE_SPLIT && view->data.slice_split.view_type) {
				Type *mv = arena_alloc(p->arena, sizeof(*mv));
				*mv = *view->data.slice_split.view_type;
				mv->origin_access = 2;
				view->data.slice_split.view_type = mv;
				Type *pair = parser_get_or_create_tuple_type(p, (Type *[]){mv, mv}, 2);
				if (view->data.slice_split.is_fallible) {
					Type *opt = arena_alloc(p->arena, sizeof(*opt));
					opt->kind = TYPE_OPTION;
					opt->inner = pair;
					view->data_type = opt;
				} else {
					view->data_type = pair;
				}
			} else if (view->data_type) {
				view->data_type->origin_access = 2;
			}
			return view;
		}
		if (view->type == NODE_INDEX || view->type == NODE_MEMBER_ACCESS ||
		    view->type == NODE_VAR_REF || view->type == NODE_DEREF) {
			Type *vt = view->data_type ? view->data_type : parser_deduce_node_type(p, view);
			if (view->type == NODE_VAR_REF && vt &&
			    (vt->kind == TYPE_SLICE || vt->kind == TYPE_STRIDE || vt->kind == TYPE_REF) &&
			    vt->origin_access == 2) {
				view->arg_mode = 2;
				return view;
			}
			ASTNode *amp = arena_alloc(p->arena, sizeof(*amp));
			amp->type = NODE_AMP;
			amp->line = view->line;
			amp->column = view->column;
			amp->arg_mode = 2;
			amp->data.deref.expr = view;
			if (vt) {
				Type *rt = arena_alloc(p->arena, sizeof(*rt));
				memset(rt, 0, sizeof(*rt));
				rt->kind = TYPE_REF;
				rt->origin_access = 2;
				rt->inner = vt;
				amp->data_type = rt;
			}
			return amp;
		}
		parser_report_error_code(p, STILL_E_TYPE,
			"'mut' expression needs a slice range or addressable lvalue");
		return view;
	}
	if (p->cur.type == TOK_DOTDOT || p->cur.type == TOK_DOTDOTEQ) {
		int is_inc = (p->cur.type == TOK_DOTDOTEQ);
		parser_advance(p);
		ASTNode *rnode = arena_alloc(p->arena, sizeof(ASTNode));
		rnode->type = NODE_RANGE;
		rnode->data.range.left = NULL;
		if (p->cur.type != TOK_RBRACKET && p->cur.type != TOK_RPAREN && p->cur.type != TOK_COMMA &&
		    p->cur.type != TOK_SEMICOLON && p->cur.type != TOK_RBRACE &&
		    !(p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "step")))
			rnode->data.range.right = parser_binop_rhs(p, 4, parser_unary(p));
		if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "step")) {
			parser_advance(p);
			rnode->data.range.step = parser_binop_rhs(p, 4, parser_unary(p));
		}
		rnode->data.range.is_inclusive = is_inc;
		rnode->data_type = rnode->data.range.right ? rnode->data.range.right->data_type : NULL;
		return rnode;
	}
	// Prefix channel receive: `<-ch` yields the next element (IDEAS 3).
	if (p->cur.type == TOK_RECV) {
		parser_advance(p);
		ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
		n->type = NODE_RECV;
		n->data.recv.chan = parser_unary(p);
		if (!n->data.recv.chan) return NULL;
		Type *ct = n->data.recv.chan->data_type;
		n->data_type = (ct && ct->inner) ? ct->inner : NULL;
		return n;
	}
	if (p->cur.type == TOK_STAR) {
		parser_advance(p); // Eat '*'
		ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
		n->type = NODE_DEREF;
		n->data.deref.expr = parser_unary(p); // Recurse for **ptr
		if (!n->data.deref.expr) return NULL;

		// Type Inference: If expr is T*, this node is T
		if (n->data.deref.expr->data_type &&
			(n->data.deref.expr->data_type->kind == TYPE_PTR ||
			 n->data.deref.expr->data_type->kind == TYPE_OWNER ||
			 n->data.deref.expr->data_type->kind == TYPE_REF)) {
			n->data_type = n->data.deref.expr->data_type->inner;
		}
		return n;
	} else if (p->cur.type == TOK_AMP) {
		parser_advance(p); // Eat '&'
		ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
		n->type = NODE_AMP;
		n->data.deref.expr = parser_unary(p); // Recurse for &&var
		if (!n->data.deref.expr) return NULL;

		Type *inner = n->data.deref.expr->data_type;
		if (inner) {
			Type *ptr = arena_alloc(p->arena, sizeof(Type));
			ptr->kind = TYPE_PTR;
			ptr->inner = inner;
			ptr->borrowed = 1;
			n->data_type = ptr;
		}
		return n;
	} else if (p->cur.type == TOK_MINUS || p->cur.type == TOK_BANG ||
			   p->cur.type == TOK_TILDE) {
		// Unary minus / logical not / bitwise not. Desugared to binary ops
		// so codegen needs no new node kinds: -x => 0 - x, !x => x == 0,
		// ~x => x ^ all-ones.
		int op = p->cur.type;
		int operator_line = p->cur.line;
		parser_advance(p);
		ASTNode *operand = parser_unary(p);
		if (!operand) return NULL;
		if (op == TOK_MINUS && operand->type == NODE_LITERAL && operand->data_type &&
			(operand->data_type->kind == TYPE_F16 || operand->data_type->kind == TYPE_BF16 ||
			 operand->data_type->kind == TYPE_F32 || operand->data_type->kind == TYPE_F64)) {
			operand->data.literal.f_val = -operand->data.literal.f_val;
			return operand;
		}

		if (op == TOK_MINUS && operand->type == NODE_LITERAL &&
			operand->data_type &&
			(operand->data_type->kind == TYPE_U32 ||
			 operand->data_type->kind == TYPE_U64) &&
			operand->data.literal.i64_val != 0 &&
			(uint64_t)operand->data.literal.i64_val <= (uint64_t)INT64_MAX + 1u) {
			// Negative int literal: fold to a signed literal directly
			// instead of `0 - x` (which would keep u32 typing and turn
			// shifts/comparisons unsigned). u64-typed literals (2147483648
			// and up) become i64 so -2147483648 keeps its sign.
			unsigned __int128 mag = (unsigned __int128)(uint64_t)operand->data.literal.i64_val;
			long long neg = (long long)(0 - mag);
			operand->data.literal.i64_val = neg;
			operand->data.literal.u128_val = (unsigned __int128)(__int128)neg;
			operand->data.literal.is_u128 = 0;
			operand->data.literal.i_val = (int)neg;
			operand->data_type = arena_alloc(p->arena, sizeof(Type));
			operand->data_type->kind =
				neg < INT32_MIN ? TYPE_I64 : TYPE_I32;
			return operand;
		}
		if (op == TOK_MINUS && operand->type == NODE_LITERAL &&
			operand->data_type &&
			operand->data_type->kind == TYPE_U128 &&
			operand->data.literal.u128_val == ((unsigned __int128)1 << 127)) {
			unsigned __int128 min128 = (unsigned __int128)1 << 127;
			operand->data.literal.u128_val = min128;
			operand->data.literal.i64_val = (long long)(uint64_t)min128;
			operand->data.literal.is_u128 = 1;
			operand->data.literal.i_val = 0;
			operand->data_type = arena_alloc(p->arena, sizeof(Type));
			operand->data_type->kind = TYPE_I128;
			return operand;
		}

		ASTNode *uov = parser_try_unary_op_overload(p, op, operand);
		if (uov)
			return uov;

		if (op == TOK_TILDE) {
			// ~x => x ^ (-1): all-ones of the operand's width. The literal
			// carries the operand type so the folder handles it at comptime.
			// -1 stored as i64_val keeps every bit set at any width.
			// Bare var refs carry no parse-time type: resolve from the decl
			// table now or `let v = ~x;` infers u32 and truncates.
			if (!operand->data_type &&
				operand->type == NODE_VAR_REF) {
				ASTNode *decl = parser_find_decl(p,
					operand->data.var_ref.name);
				if (decl && decl->data_type)
					operand->data_type = decl->data_type;
			}
			ASTNode *ones = arena_alloc(p->arena, sizeof(ASTNode));
			ones->type = NODE_LITERAL;
			ones->data.literal.i_val = -1;
			ones->data.literal.i64_val = -1;
			if (operand->data_type &&
				(operand->data_type->kind == TYPE_I128 ||
				 operand->data_type->kind == TYPE_U128)) {
				ones->data.literal.u128_val = ~((unsigned __int128)0);
				ones->data.literal.is_u128 = 1;
			}
			ones->data_type = operand->data_type;

			ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
			n->type = NODE_BINARY_OP;
			n->data.bin_op.op = TOK_CARET;
			n->line = operator_line;
			n->data.bin_op.left = operand; // note: operand on the LEFT
			n->data.bin_op.right = ones;
			n->data_type = operand->data_type;
			return n;
		}

		ASTNode *zero = arena_alloc(p->arena, sizeof(ASTNode));
		zero->type = NODE_LITERAL;
		zero->data.literal.i_val = 0;
		zero->data.literal.i64_val = 0;
		zero->data_type = operand->data_type;

		ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
		n->type = NODE_BINARY_OP;
		n->data.bin_op.op = (op == TOK_MINUS) ? TOK_MINUS : TOK_ISEQ;
		n->data.bin_op.unary_negation = op == TOK_MINUS;
		n->line = operator_line;
		n->data.bin_op.left = zero;
		n->data.bin_op.right = operand;
		n->data_type = (op == TOK_MINUS) ? operand->data_type
										 : parser_bool_result_type(p);
		return n;
	}
	return parser_postfix(p); // Fall through to postfix/primary
}

static ASTNode *parser_binop_rhs(Parser *p, int expr_prec, ASTNode *lhs) {
	while (1) {
		int tok_prec = -1;
		if (p->cur.type == TOK_ANDAND)
			tok_prec = 3;
		if (p->cur.type == TOK_OROR)
			tok_prec = 2;
		if (p->cur.type == TOK_DOTDOT || p->cur.type == TOK_DOTDOTEQ || p->cur.type == TOK_DOTDOTPLUS)
			tok_prec = 3;
		if (p->cur.type == TOK_PIPE_GT)
			tok_prec = 2;
		if (p->cur.type == TOK_PIPE)
			tok_prec = 4; // bitwise: | < ^ < & < compare (C convention)
		if (p->cur.type == TOK_CARET)
			tok_prec = 6;
		if (p->cur.type == TOK_AMP)
			tok_prec = 7;
		if (p->cur.type == TOK_PLUS || p->cur.type == TOK_MINUS ||
		    p->cur.type == TOK_PLUS_PCT || p->cur.type == TOK_MINUS_PCT ||
		    p->cur.type == TOK_PLUS_PIPE || p->cur.type == TOK_MINUS_PIPE)
			tok_prec = 10;
		if (p->cur.type == TOK_SHL || p->cur.type == TOK_SHR)
			tok_prec = 9; // below +/-, above & (C convention)
		if (p->cur.type == TOK_STAR || p->cur.type == TOK_SLASH ||
			p->cur.type == TOK_PERCENT || p->cur.type == TOK_STAR_PCT ||
			p->cur.type == TOK_STAR_PIPE || p->cur.type == TOK_AT)
			tok_prec = 20;
		if (p->cur.type == TOK_LANGLE || p->cur.type == TOK_RANGLE ||
			p->cur.type == TOK_ISEQ || p->cur.type == TOK_NOTEQ ||
			p->cur.type == TOK_LEQ || p->cur.type == TOK_REQ || p->cur.type == TOK_IN)
			tok_prec = 5;
		if (p->cur.type == TOK_RECV && lhs) {
			// `ch <- v` channel send: the RECV token in operator position
			// after an expression is the send arrow.
			parser_advance(p);
			ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
			n->type = NODE_SEND;
			n->data.send.chan = lhs;
			n->data.send.value = parser_expr(p);
			return n;
		}
		if (p->cur.type == TOK_ELSE) {
			Token nxt = lexer_peek(p->lexer);
			if (nxt.type == TOK_LPAREN || nxt.type == TOK_LBRACE)
				tok_prec = 1;
		}
		if (p->cur.type == TOK_QUESTION)
			tok_prec = 1; // ternary: lowest, checked below
		if (tok_prec < expr_prec)
			return lhs;
		if (p->cur.type == TOK_ELSE) {
			Token else_tok = p->cur;
			parser_advance(p);
			char *bind_name = NULL;
			int has_binding = 0;
			if (p->cur.type == TOK_LPAREN) {
				parser_advance(p);
				bind_name = p->cur.text;
				parser_consume(p, TOK_IDENTIFIER, "Expected error binding name inside else (...)");
				parser_consume(p, TOK_RPAREN, "Expected ')' after else binding name");
				has_binding = 1;
			}
			if (p->cur.type != TOK_LBRACE) {
				parser_report_error(p, "Expected '{' for else block");
				return lhs;
			}
			ASTNode *else_body = parser_block(p);
			ASTNode *eu = arena_alloc(p->arena, sizeof(ASTNode));
			eu->type = NODE_ELSE_UNWRAP;
			eu->line = else_tok.line;
			eu->column = (int)else_tok.posA;
			eu->span_length = (int)else_tok.len;
			eu->data.else_unwrap.expr = lhs;
			eu->data.else_unwrap.bind_name = bind_name;
			eu->data.else_unwrap.has_binding = has_binding;
			eu->data.else_unwrap.else_body = else_body;
			Type *lt = parser_deduce_node_type(p, lhs);
			if (lt && (lt->kind == TYPE_RESULT || lt->kind == TYPE_OPTION))
				eu->data_type = lt->inner;
			lhs = eu;
			continue;
		}
		// Ternary: lowest precedence, right-associative. `a ? b : c ? d
		// : e` parses as `a ? b : (c ? d : e)` -- the else branch is
		// itself parsed as a full expression.
		if (p->cur.type == TOK_QUESTION) {
			parser_advance(p);
			ASTNode *then_expr = parser_expr(p);
			parser_consume(p, TOK_COLON, "Expected ':' in ternary");
			ASTNode *else_expr = parser_expr(p);
			ASTNode *ternary = arena_alloc(p->arena, sizeof(ASTNode));
			ternary->type = NODE_TERNARY;
			ternary->data.ternary.cond = lhs;
			ternary->data.ternary.then_expr = then_expr;
			ternary->data.ternary.else_expr = else_expr;
			// The ternary's type is its arms' type (they must agree);
			// without this, `let s = c ? "a" : "b"` inferred u32 and the
			// {ptr,len} view failed every later coercion.
			ternary->data_type = then_expr->data_type
									 ? then_expr->data_type
									 : else_expr->data_type;
			lhs = ternary;
			continue;
		}
		int op = p->cur.type;
		int operator_line = p->cur.line;
		int operator_column=(int)p->cur.posA,operator_length=(int)p->cur.len;
		parser_advance(p);
		// Precedence climbing: parse the RHS with strictly higher
		// precedence so `a - b - c` groups left and `a || b == c` binds
		// the comparison into the RHS of ||.
		ASTNode *rhs = NULL;
		if (op == TOK_DOTDOT && (p->cur.type == TOK_RBRACKET || p->cur.type == TOK_RPAREN ||
								 (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "step")) ||
								 p->cur.type == TOK_SEMICOLON || p->cur.type == TOK_COMMA)) {
			rhs = NULL;
		} else {
			rhs = parser_binop_rhs(p, tok_prec + 1, parser_unary(p));
		}
		if (op == TOK_PIPE_GT) {
			ASTNode *call = NULL;
			if (rhs && rhs->type == NODE_CALL) {
				call = rhs;
				lhs->next = call->data.call.args;
				call->data.call.args = lhs;
			} else {
				call = arena_alloc(p->arena, sizeof(*call));
				call->type = NODE_CALL;
				call->line = operator_line;
				call->column = operator_column;
				call->span_length = operator_length;
				call->data.call.callee = rhs;
				lhs->next = NULL;
				call->data.call.args = lhs;
			}
			const char *cname = (call->data.call.callee && call->data.call.callee->type == NODE_VAR_REF)
			                        ? call->data.call.callee->data.var_ref.name : NULL;
			int is_pipe_comb = cname && (!strcmp(cname, "map") || !strcmp(cname, "keep") ||
			                             !strcmp(cname, "fold") || !strcmp(cname, "scan") ||
			                             !strcmp(cname, "zip") || !strcmp(cname, "all") ||
			                             !strcmp(cname, "any") || !strcmp(cname, "map_reuse") ||
			                             !strcmp(cname, "par_fold"));
			if (is_pipe_comb) {
				for (ASTNode *a = call->data.call.args; a; a = a->next) {
					if (a->type == NODE_LAMBDA && a->data.lambda.call_fn_name) {
						for (int pi = 0; pi < p->pending_lambda_count; ++pi) {
							ASTNode *pd = p->pending_lambda_decls[pi];
							if (pd && pd->type == NODE_FUNC_DECL && pd->data.func.name &&
							    !strcmp(pd->data.func.name, a->data.lambda.call_fn_name)) {
								pd->data.func.is_pipeline_fused = 1;
							}
						}
					}
				}
				if (!strcmp(cname, "all") || !strcmp(cname, "any")) {
					call->data_type = parser_bool_result_type(p);
				} else if (!strcmp(cname, "keep")) {
					call->data_type = parser_deduce_node_type(p, lhs);
				} else if (!strcmp(cname, "fold") && call->data.call.args && call->data.call.args->next) {
					call->data_type = parser_deduce_node_type(p, call->data.call.args->next);
				} else if (!strcmp(cname, "par_fold") && call->data.call.args && call->data.call.args->next) {
					call->data_type = parser_deduce_node_type(p, call->data.call.args->next);
				} else if (!strcmp(cname, "map_reuse")) {
					call->data_type = parser_deduce_node_type(p, lhs);
				} else if (!strcmp(cname, "map") && call->data.call.args && call->data.call.args->next &&
				           call->data.call.args->next->type == NODE_LAMBDA) {
					Type *rt = call->data.call.args->next->data.lambda.ret_type;
					if (rt) {
						Type *sl = arena_alloc(p->arena, sizeof(*sl));
						sl->kind = TYPE_SLICE;
						sl->inner = rt;
						call->data_type = sl;
					}
				} else if (!strcmp(cname, "scan") && call->data.call.args &&
				           call->data.call.args->next && call->data.call.args->next->next &&
				           call->data.call.args->next->next->next) {
					call->data_type = parser_deduce_node_type(p, call->data.call.args->next->next->next);
				}
				if ((!strcmp(cname, "fold") || !strcmp(cname, "scan")) &&
				    p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "invariant")) {
					parser_advance(p);
					parser_consume(p, TOK_LPAREN, "Expected '(' after pipeline 'invariant'");
					char *acc_nm = p->cur.text;
					parser_consume(p, TOK_IDENTIFIER, "Expected accumulator name in pipeline invariant");
					parser_consume(p, TOK_COMMA, "Expected ',' in pipeline invariant");
					char *seen_nm = p->cur.text;
					parser_consume(p, TOK_IDENTIFIER, "Expected ghost prefix 'seen' name in pipeline invariant");
					parser_consume(p, TOK_RPAREN, "Expected ')' after pipeline invariant binders");
					parser_consume(p, TOK_FAT_ARROW, "Expected '=>' after pipeline invariant binders");
					size_t cap = 128, len = 0;
					char *buf = malloc(cap);
					int pd = 0, bd = 0, cnt = 0;
					TokenType prev_ty = TOK_EOF;
					if (buf) buf[0] = '\0';
					while (buf && !p->had_error && p->cur.type != TOK_EOF) {
						if (pd == 0 && bd == 0 &&
						    (p->cur.type == TOK_SEMICOLON || p->cur.type == TOK_RBRACE ||
						     p->cur.type == TOK_PIPE_GT || p->cur.type == TOK_COMMA ||
						     p->cur.type == TOK_RPAREN))
							break;
						const char *tx = p->cur.text ? p->cur.text : "";
						size_t tl = strlen(tx);
						int sp = (cnt > 0 && prev_ty != TOK_DOT && prev_ty != TOK_LPAREN &&
						          prev_ty != TOK_LBRACKET && p->cur.type != TOK_DOT &&
						          p->cur.type != TOK_RPAREN && p->cur.type != TOK_LBRACKET &&
						          p->cur.type != TOK_RBRACKET && p->cur.type != TOK_COMMA);
						while (len + (size_t)sp + tl + 1 >= cap) {
							cap *= 2;
							char *g = realloc(buf, cap);
							if (!g) { free(buf); buf = NULL; break; }
							buf = g;
						}
						if (!buf) break;
						if (sp) buf[len++] = ' ';
						memcpy(buf + len, tx, tl);
						len += tl;
						buf[len] = '\0';
						if (p->cur.type == TOK_LPAREN) pd++;
						else if (p->cur.type == TOK_RPAREN && pd > 0) pd--;
						else if (p->cur.type == TOK_LBRACKET) bd++;
						else if (p->cur.type == TOK_RBRACKET && bd > 0) bd--;
						prev_ty = p->cur.type;
						cnt++;
						parser_advance(p);
					}
					if (buf) {
						call->data.call.pipe_inv_acc = arena_strdup(p->arena, acc_nm);
						call->data.call.pipe_inv_seen = arena_strdup(p->arena, seen_nm);
						call->data.call.pipe_inv_expr = arena_strdup(p->arena, buf);
						free(buf);
					}
				}
			}
			lhs = call;
			continue;
		}
		if (op == TOK_DOTDOT || op == TOK_DOTDOTEQ || op == TOK_DOTDOTPLUS) {
			ASTNode *rnode = arena_alloc(p->arena, sizeof(ASTNode));
			rnode->type = NODE_RANGE;
			rnode->data.range.left = lhs;
			rnode->data.range.right = rhs;
			rnode->data.range.is_inclusive = (op == TOK_DOTDOTEQ);
			rnode->data.range.has_length = (op == TOK_DOTDOTPLUS);
			if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "step")) {
				parser_advance(p);
				rnode->data.range.step = parser_binop_rhs(p, 4, parser_unary(p));
			}
			rnode->data_type = lhs ? lhs->data_type : (rhs ? rhs->data_type : NULL);
			lhs = rnode;
		} else {
			// Whitelisted operator overloading (IDEAS 1.1): a struct with
			// the matching self_* method turns the binop into that call.
			ASTNode *ov = parser_try_op_overload(p, op, lhs, rhs);
			if (ov) {
				lhs = ov; // becomes the LHS of any following operator
				continue;
			}
			ASTNode *bin = arena_alloc(p->arena, sizeof(ASTNode));
			bin->type = NODE_BINARY_OP;
			bin->line = operator_line;
			bin->column=operator_column; bin->span_length=operator_length;
			bin->data.bin_op.op = op;
			bin->data.bin_op.left = lhs;
			bin->data.bin_op.right = rhs;
			switch (op) {
			case TOK_IN:
				bin->data_type = parser_bool_result_type(p);
				break;
			case TOK_LANGLE: case TOK_RANGLE: case TOK_LEQ:
			case TOK_REQ: case TOK_ISEQ: case TOK_NOTEQ:
			case TOK_ANDAND: case TOK_OROR: {
				Type *lbt = parser_deduce_node_type(p, lhs);
				Type *rbt = parser_deduce_node_type(p, rhs);
				if ((lbt && lbt->kind == TYPE_SIMD) || (rbt && rbt->kind == TYPE_SIMD)) {
					Type *vt = (lbt && lbt->kind == TYPE_SIMD) ? lbt : rbt;
					bin->data_type = parser_simd_make_type(p, TYPE_BOOL, vt->array_len, vt->is_native_simd, 1);
				} else if ((lbt && lbt->kind == TYPE_SIMD_MASK) || (rbt && rbt->kind == TYPE_SIMD_MASK)) {
					Type *mt = (lbt && lbt->kind == TYPE_SIMD_MASK) ? lbt : rbt;
					bin->data_type = parser_simd_make_type(p, TYPE_BOOL, mt->array_len, mt->is_native_simd, 1);
				} else if ((lbt && lbt->kind == TYPE_TENSOR) || (rbt && rbt->kind == TYPE_TENSOR)) {
					bin->data_type = parser_torch_make_type(p, TYPE_TENSOR, NULL);
				} else {
					bin->data_type = parser_bool_result_type(p);
				}
				break;
			}
			default:
				{
					Type *base_type=parser_deduce_node_type(p,lhs);
					Type *rhs_type=parser_deduce_node_type(p,rhs);
					if (base_type && base_type->kind == TYPE_SIMD) {
						bin->data_type = base_type;
						break;
					}
					if (rhs_type && rhs_type->kind == TYPE_SIMD) {
						bin->data_type = rhs_type;
						break;
					}
					if (op == TOK_AT ||
					    (base_type && base_type->kind == TYPE_TENSOR) ||
					    (rhs_type && rhs_type->kind == TYPE_TENSOR)) {
						bin->data_type = parser_torch_make_type(p, TYPE_TENSOR, NULL);
						break;
					}
					if (base_type && base_type->kind == TYPE_SIMD_MASK) {
						bin->data_type = base_type;
						break;
					}
					if (op==TOK_PLUS && base_type && (base_type->kind==TYPE_OWNER || base_type->kind==TYPE_REF)) {
						Type *view=arena_alloc(p->arena,sizeof(*view)); *view=*base_type; view->kind=TYPE_REF;
						bin->data_type=view;
						break;
					}
				}
				// Arithmetic/bitwise: promote to the wider operand type.
				// Shifts take their width from the LHS only.
				if (op == TOK_SHL || op == TOK_SHR)
					bin->data_type = lhs->data_type;
				else
					bin->data_type =
						parser_unify_types(p, lhs->data_type, rhs->data_type);
				break;
			}
			lhs = bin;
		}
	}
}

ASTNode *parser_expr(Parser *p) {
	ASTNode *lhs = parser_unary(p); // Changed from parse_postfix(p)
	if (!lhs) return NULL;
	return parser_binop_rhs(p, 0, lhs);
}
