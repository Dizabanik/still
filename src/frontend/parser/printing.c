#include "internal.h"

static ASTNode *parser_make_call_node(Parser *p, int line, const char *fn_name, ASTNode *args);
static ASTNode *parser_make_str_lit_node(Parser *p, int line, const char *s);
static ASTNode *parser_make_i64_lit_node(Parser *p, int line, int64_t val);
static ASTNode *parser_make_int_lit_node(Parser *p, int line, int val);
static ASTNode *parser_make_char_lit_node(Parser *p, int line, char c);
static void parser_append_print_stmt(ASTNode **head, ASTNode ***tail, ASTNode *node);
static void parser_append_print_str_lit(Parser *p, int line, ASTNode **head, ASTNode ***tail, const char *str, size_t len);
static void parser_append_print_expr(Parser *p, int line, ASTNode **head, ASTNode ***tail, ASTNode *arg, const char *spec);
static void parser_append_print_nl(Parser *p, int line, ASTNode **head, ASTNode ***tail);

static ASTNode *parser_make_call_node(Parser *p, int line, const char *fn_name, ASTNode *args) {
	ASTNode *callee = arena_alloc(p->arena, sizeof(ASTNode));
	callee->type = NODE_VAR_REF;
	callee->line = line;
	callee->data.var_ref.name = arena_strdup(p->arena, fn_name);

	ASTNode *call = arena_alloc(p->arena, sizeof(ASTNode));
	call->type = NODE_CALL;
	call->line = line;
	call->data.call.callee = callee;
	call->data.call.args = args;
	call->data.call.compiler_generated = 1;
	Type *void_t = arena_alloc(p->arena, sizeof(Type));
	void_t->kind = TYPE_VOID;
	call->data_type = void_t;
	call->next = NULL;
	return call;
}

void parser_pack_format_args(Parser *p, ASTNode *call) {
    if (call->type != NODE_CALL || !call->data.call.callee ||
        call->data.call.callee->type != NODE_VAR_REF ||
        strcmp(call->data.call.callee->data.var_ref.name, "format"))
        return;
    ASTNode *pattern = call->data.call.args;
    if (!pattern || !pattern->next) return;
    ASTNode *declaration = parser_find_decl(p, "format");
    if (!declaration || !declaration->module_name || strcmp(declaration->module_name, "std.text"))
        return;
    Type *element = parser_find_struct_type_by_name(p, "format_arg");
    if (!element) return;
    ASTNode *arg = pattern->next;
    Type *actual = parser_deduce_node_type(p, arg);
    if (!arg->next && actual && (actual->kind == TYPE_ARRAY || actual->kind == TYPE_SLICE ||
        actual->kind == TYPE_VEC) && actual->inner && actual->inner->kind == TYPE_STRUCT &&
        actual->inner->name && !strcmp(actual->inner->name, "format_arg"))
        return;

    ASTNode *array = arena_alloc(p->arena, sizeof(*array));
    array->type = NODE_STRUCT_LITERAL;
    array->line = pattern->line;
    array->column = arg->column;
    array->module_name = p->cur_module;
    Type *array_type = arena_alloc(p->arena, sizeof(*array_type));
    array_type->kind = TYPE_ARRAY;
    array_type->inner = element;
    array->data_type = array_type;
    StructInitItem **tail = &array->data.struct_lit.items;
    while (arg) {
        ASTNode *next = arg->next;
        arg->next = NULL;
        if (arg->has_arg_label || arg->arg_mode) {
            parser_report_error_code(p, STILL_E_TYPE, "format values are positional and borrowed for the call");
            return;
        }
        StructInitItem *item = arena_alloc(p->arena, sizeof(*item));
        item->value = parser_make_call_node(p, arg->line, "format_value", arg);
        item->value->data_type = element;
        item->value->data.call.compiler_generated = 0;
        *tail = item;
        tail = &item->next;
        ++array_type->array_len;
        arg = next;
    }
    pattern->next = array;
}

static ASTNode *parser_make_str_lit_node(Parser *p, int line, const char *s) {
	ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
	n->type = NODE_STRING_LIT;
	n->line = line;
	n->data.str_lit.s_val = arena_strdup(p->arena, s);
	n->data.str_lit.len = strlen(s);
	Type *ch = arena_alloc(p->arena, sizeof(Type));
	ch->kind = TYPE_U8;
	Type *st = arena_alloc(p->arena, sizeof(Type));
	st->kind = TYPE_SLICE;
	st->inner = ch;
	n->data_type = st;
	n->next = NULL;
	return n;
}

static ASTNode *parser_make_i64_lit_node(Parser *p, int line, int64_t val) {
	ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
	n->type = NODE_LITERAL;
	n->line = line;
	n->data.literal.i_val = (int)val;
	n->data.literal.i64_val = val;
	Type *t = arena_alloc(p->arena, sizeof(Type));
	t->kind = TYPE_I64;
	t->is_signed = 1;
	n->data_type = t;
	n->next = NULL;
	return n;
}

static ASTNode *parser_make_int_lit_node(Parser *p, int line, int val) {
	ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
	n->type = NODE_LITERAL;
	n->line = line;
	n->data.literal.i_val = val;
	n->data.literal.i64_val = (int64_t)val;
	Type *t = arena_alloc(p->arena, sizeof(Type));
	t->kind = TYPE_I32;
	t->is_signed = 1;
	n->data_type = t;
	n->next = NULL;
	return n;
}

static ASTNode *parser_make_char_lit_node(Parser *p, int line, char c) {
	ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
	n->type = NODE_LITERAL;
	n->line = line;
	n->data.literal.i_val = (int)c;
	n->data.literal.i64_val = (int64_t)c;
	Type *t = arena_alloc(p->arena, sizeof(Type));
	t->kind = TYPE_CHAR;
	n->data_type = t;
	n->next = NULL;
	return n;
}

static void parser_append_print_stmt(ASTNode **head, ASTNode ***tail, ASTNode *node) {
	if (!node) return;
	node->next = NULL;
	**tail = node;
	*tail = &node->next;
}

static void parser_append_print_str_lit(Parser *p, int line, ASTNode **head, ASTNode ***tail, const char *str, size_t len) {
	if (len == 0) return;
	char *s = arena_alloc(p->arena, len + 1);
	memcpy(s, str, len);
	s[len] = '\0';
	ASTNode *s_node = parser_make_str_lit_node(p, line, "");
	s_node->data.str_lit.s_val = s;
	s_node->data.str_lit.len = len;
	ASTNode *len_node = parser_make_i64_lit_node(p, line, (int64_t)len);
	s_node->next = len_node;
	ASTNode *call = parser_make_call_node(p, line, "__wky_print_str", s_node);
	parser_append_print_stmt(head, tail, call);
}

static void parser_append_print_expr(Parser *p, int line, ASTNode **head, ASTNode ***tail, ASTNode *arg, const char *spec) {
	if (!arg) return;
	arg->next = NULL;
	Type *t = parser_deduce_node_type(p, arg);
	while (t && t->kind == TYPE_ALIAS && t->inner) t = t->inner;

	if (spec && *spec) {
		if (*spec == '%') spec++;
		if (strcmp(spec, "x") == 0 || strcmp(spec, "X") == 0) {
			int is_upper = (strcmp(spec, "X") == 0);
			ASTNode *up_node = parser_make_int_lit_node(p, line, is_upper);
			arg->next = up_node;
			const char *hfn = (t && (t->kind == TYPE_I128 || t->kind == TYPE_U128))
				? "__wky_print_hex128" : "__wky_print_hex";
			ASTNode *call = parser_make_call_node(p, line, hfn, arg);
			parser_append_print_stmt(head, tail, call);
			return;
		}
		const char *dot = strchr(spec, '.');
		if (dot || spec[strlen(spec)-1] == 'f') {
			int prec = 6;
			if (dot) prec = atoi(dot + 1);
			else prec = atoi(spec);
			ASTNode *p_node = parser_make_int_lit_node(p, line, prec);
			arg->next = p_node;
			ASTNode *call = parser_make_call_node(p, line, "__wky_print_f64_prec", arg);
			parser_append_print_stmt(head, tail, call);
			return;
		}
		int slen = (int)strlen(spec);
		if (slen > 1 && (spec[slen-1] == 'd' || spec[slen-1] == 'u')) {
			char pad = ' ';
			int width = 0;
			if (spec[0] == '0') {
				pad = '0';
				width = atoi(spec + 1);
			} else {
				width = atoi(spec);
			}
			ASTNode *w_node = parser_make_int_lit_node(p, line, width);
			ASTNode *pad_node = parser_make_char_lit_node(p, line, pad);
			arg->next = w_node;
			w_node->next = pad_node;
			const char *pfn = (t && t->kind == TYPE_U128) ? "__wky_print_pad_u128"
			                : (t && t->kind == TYPE_I128) ? "__wky_print_pad_i128"
			                : "__wky_print_pad_i64";
			ASTNode *call = parser_make_call_node(p, line, pfn, arg);
			parser_append_print_stmt(head, tail, call);
			return;
		}
	}

	if (t) {
		switch (t->kind) {
		case TYPE_BOOL: {
			ASTNode *call = parser_make_call_node(p, line, "__wky_print_bool", arg);
			parser_append_print_stmt(head, tail, call);
			return;
		}
		case TYPE_CHAR: {
			ASTNode *call = parser_make_call_node(p, line, "__wky_print_char", arg);
			parser_append_print_stmt(head, tail, call);
			return;
		}
		case TYPE_U8:
		case TYPE_U16:
		case TYPE_U32:
		case TYPE_U64: {
			ASTNode *call = parser_make_call_node(p, line, "__wky_print_u64", arg);
			parser_append_print_stmt(head, tail, call);
			return;
		}
		case TYPE_U128: {
			ASTNode *call = parser_make_call_node(p, line, "__wky_print_u128", arg);
			parser_append_print_stmt(head, tail, call);
			return;
		}
		case TYPE_I8:
		case TYPE_I16:
		case TYPE_I32:
		case TYPE_I64: {
			ASTNode *call = parser_make_call_node(p, line, "__wky_print_i64", arg);
			parser_append_print_stmt(head, tail, call);
			return;
		}
		case TYPE_I128: {
			ASTNode *call = parser_make_call_node(p, line, "__wky_print_i128", arg);
			parser_append_print_stmt(head, tail, call);
			return;
		}
		case TYPE_F16:
		case TYPE_BF16:
		case TYPE_F32:
		case TYPE_F64: {
			ASTNode *call = parser_make_call_node(p, line, "__wky_print_f64", arg);
			parser_append_print_stmt(head, tail, call);
			return;
		}
		case TYPE_SLICE:
		case TYPE_ARRAY: {
			if (t->inner && (t->inner->kind == TYPE_U8 || t->inner->kind == TYPE_CHAR)) {
				ASTNode *call = parser_make_call_node(p, line, "__wky_print_view", arg);
				parser_append_print_stmt(head, tail, call);
				return;
			}
			break;
		}
		case TYPE_PTR:
		case TYPE_AMP: {
			if (t->inner && (t->inner->kind == TYPE_U8 || t->inner->kind == TYPE_CHAR)) {
				ASTNode *call = parser_make_call_node(p, line, "__wky_print_cstr", arg);
				parser_append_print_stmt(head, tail, call);
				return;
			}
			break;
		}
		default:
			break;
		}
	}

	if (arg->type == NODE_STRING_LIT) {
		ASTNode *call = parser_make_call_node(p, line, "__wky_print_cstr", arg);
		parser_append_print_stmt(head, tail, call);
		return;
	}

	ASTNode *call = parser_make_call_node(p, line, "__wky_print_i64", arg);
	parser_append_print_stmt(head, tail, call);
}

static void parser_append_print_nl(Parser *p, int line, ASTNode **head, ASTNode ***tail) {
	ASTNode *call = parser_make_call_node(p, line, "__wky_print_nl", NULL);
	parser_append_print_stmt(head, tail, call);
}

void parser_desugar_print_call(Parser *p, ASTNode *call, ASTNode *head, int is_println) {
	p->uses_print = 1;
	ASTNode *stmts_head = NULL;
	ASTNode **stmts_tail = &stmts_head;

	// Case 1: no arguments: println() or print()
	if (!head) {
		if (is_println) parser_append_print_nl(p, call->line, &stmts_head, &stmts_tail);
		call->type = NODE_BLOCK;
		call->data.block.stmts = stmts_head;
		Type *ret_t = arena_alloc(p->arena, sizeof(Type));
		ret_t->kind = TYPE_I32;
		call->data_type = ret_t;
		return;
	}

	// Case 2: first argument is NOT a string literal
	if (head->type != NODE_STRING_LIT) {
		parser_append_print_expr(p, call->line, &stmts_head, &stmts_tail, head, NULL);
		for (ASTNode *extra = head->next; extra; extra = extra->next) {
			parser_append_print_expr(p, call->line, &stmts_head, &stmts_tail, extra, NULL);
		}
		if (is_println) parser_append_print_nl(p, call->line, &stmts_head, &stmts_tail);
		call->type = NODE_BLOCK;
		call->data.block.stmts = stmts_head;
		Type *ret_t = arena_alloc(p->arena, sizeof(Type));
		ret_t->kind = TYPE_I32;
		call->data_type = ret_t;
		return;
	}

	// Case 3: first argument is a string literal.
	const char *s = head->data.str_lit.s_val;
	size_t slen = head->data.str_lit.len;

	int has_interp = 0;
	for (size_t ci = 0; ci < slen; ci++) {
		if (s[ci] == '{' && (ci + 1 >= slen || s[ci+1] != '{')) {
			has_interp = 1;
			break;
		}
	}

	if (has_interp) {
		char *lit_buf = arena_alloc(p->arena, slen + 1);
		size_t lit_len = 0;
		size_t i = 0;
		while (i < slen) {
			if (s[i] == '{') {
				if (i + 1 < slen && s[i+1] == '{') {
					lit_buf[lit_len++] = '{';
					i += 2;
				} else {
					if (lit_len > 0) {
						parser_append_print_str_lit(p, call->line, &stmts_head, &stmts_tail, lit_buf, lit_len);
						lit_len = 0;
					}
					i++; // skip '{'
					size_t start = i;
					int depth = 1;
					char in_quote = 0;
					while (i < slen && depth > 0) {
						if (in_quote) {
							if (s[i] == '\\' && i + 1 < slen) {
								i += 2;
								continue;
							}
							if (s[i] == in_quote) in_quote = 0;
						} else {
							if (s[i] == '"' || s[i] == '\'') in_quote = s[i];
							else if (s[i] == '{') depth++;
							else if (s[i] == '}') {
								depth--;
								if (depth == 0) break;
							}
						}
						i++;
					}
					if (depth > 0) {
						parser_report_error(p, "Unclosed '{' in string interpolation");
						break;
					}
					size_t end = i;
					if (i < slen && s[i] == '}') i++;

					size_t content_len = end - start;
					char *content = arena_alloc(p->arena, content_len + 1);
					memcpy(content, s + start, content_len);
					content[content_len] = '\0';

					char *spec = NULL;
					int sub_depth = 0;
					char sub_quote = 0;
					int colon_idx = -1;
					for (size_t ci = 0; ci < content_len; ci++) {
						if (sub_quote) {
							if (content[ci] == '\\' && ci + 1 < content_len) { ci++; continue; }
							if (content[ci] == sub_quote) sub_quote = 0;
						} else {
							if (content[ci] == '"' || content[ci] == '\'') sub_quote = content[ci];
							else if (content[ci] == '(' || content[ci] == '[' || content[ci] == '{') sub_depth++;
							else if (content[ci] == ')' || content[ci] == ']' || content[ci] == '}') sub_depth--;
							else if (content[ci] == ':' && sub_depth == 0) {
								colon_idx = (int)ci;
								break;
							}
						}
					}

					char *expr_str = NULL;
					if (colon_idx >= 0) {
						expr_str = arena_alloc(p->arena, colon_idx + 1);
						memcpy(expr_str, content, colon_idx);
						expr_str[colon_idx] = '\0';
						spec = content + colon_idx + 1;
					} else {
						expr_str = content;
					}

					size_t leading=0;
					while (*expr_str == ' ' || *expr_str == '\t' || *expr_str == '\r' || *expr_str == '\n') { expr_str++; ++leading; }
					size_t eslen = strlen(expr_str);
					while (eslen > 0 && (expr_str[eslen-1] == ' ' || expr_str[eslen-1] == '\t' || expr_str[eslen-1] == '\r' || expr_str[eslen-1] == '\n')) {
						expr_str[--eslen] = '\0';
					}

					if (eslen == 0) {
						parser_report_error(p, "Empty expression in string interpolation");
					} else {
						Lexer *original_lexer=p->lexer;
						Token original_current=p->cur, original_previous=p->prev;
						const char *original_module=p->cur_module;
						Lexer sub_lex;
						lexer_init(&sub_lex, expr_str, p->arena, p->lexer->filename);
						sub_lex.source_offsets=head->data.str_lit.source_offsets ?
							head->data.str_lit.source_offsets+start+leading : NULL;
						p->lexer = &sub_lex;
						p->cur = lexer_next(&sub_lex);
						ASTNode *arg_node = parser_expr(p);
						p->lexer=original_lexer; p->cur=original_current; p->prev=original_previous; p->cur_module=original_module;

						parser_append_print_expr(p, call->line, &stmts_head, &stmts_tail, arg_node, spec);
					}
				}
			} else if (s[i] == '}') {
				if (i + 1 < slen && s[i+1] == '}') {
					lit_buf[lit_len++] = '}';
					i += 2;
				} else {
					lit_buf[lit_len++] = s[i++];
				}
			} else {
				lit_buf[lit_len++] = s[i++];
			}
		}
		if (lit_len > 0) {
			parser_append_print_str_lit(p, call->line, &stmts_head, &stmts_tail, lit_buf, lit_len);
			lit_len = 0;
		}

		for (ASTNode *extra = head->next; extra; extra = extra->next) {
			parser_append_print_expr(p, call->line, &stmts_head, &stmts_tail, extra, NULL);
		}
		if (is_println) {
			parser_append_print_nl(p, call->line, &stmts_head, &stmts_tail);
		}
		call->type = NODE_BLOCK;
		call->data.block.stmts = stmts_head;
		Type *ret_t = arena_alloc(p->arena, sizeof(Type));
		ret_t->kind = TYPE_I32;
		call->data_type = ret_t;
		return;
	}

	// No interpolation syntax in string literal
	if (head->next != NULL) {
		int has_pct = 0;
		for (size_t ci = 0; ci < slen; ci++) {
			if (s[ci] == '%') { has_pct = 1; break; }
		}
		if (has_pct) {
			// Keep printf fallback for legacy %-style format strings
			ASTNode *new_callee = arena_alloc(p->arena, sizeof(ASTNode));
			new_callee->type = NODE_VAR_REF;
			new_callee->data.var_ref.name = arena_strdup(p->arena, "printf");
			call->data.call.callee = new_callee;
			Type *ret_t = arena_alloc(p->arena, sizeof(Type));
			ret_t->kind = TYPE_I32;
			call->data_type = ret_t;

			size_t cap = slen + 16;
			char *fmt_buf = arena_alloc(p->arena, cap);
			memcpy(fmt_buf, s, slen);
			size_t fmt_len = slen;
			if (is_println) fmt_buf[fmt_len++] = '\n';
			fmt_buf[fmt_len] = '\0';
			ASTNode *fmt_node = parser_make_str_lit_node(p, call->line, fmt_buf);
			fmt_node->next = head->next;
			call->data.call.args = fmt_node;
			return;
		} else {
			parser_append_print_str_lit(p, call->line, &stmts_head, &stmts_tail, s, slen);
			for (ASTNode *extra = head->next; extra; extra = extra->next) {
				parser_append_print_expr(p, call->line, &stmts_head, &stmts_tail, extra, NULL);
			}
			if (is_println) parser_append_print_nl(p, call->line, &stmts_head, &stmts_tail);
			call->type = NODE_BLOCK;
			call->data.block.stmts = stmts_head;
			Type *ret_t = arena_alloc(p->arena, sizeof(Type));
			ret_t->kind = TYPE_I32;
			call->data_type = ret_t;
			return;
		}
	} else {
		// Single plain string literal, e.g. println("hello world")
		parser_append_print_str_lit(p, call->line, &stmts_head, &stmts_tail, s, slen);
		if (is_println) parser_append_print_nl(p, call->line, &stmts_head, &stmts_tail);
		call->type = NODE_BLOCK;
		call->data.block.stmts = stmts_head;
		Type *ret_t = arena_alloc(p->arena, sizeof(Type));
		ret_t->kind = TYPE_I32;
		call->data_type = ret_t;
		return;
	}
}
