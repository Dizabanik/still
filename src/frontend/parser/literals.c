#include "internal.h"

int parser_peek_is_struct_literal(Parser *p) {
	Lexer temp = *p->lexer; // Clone lexer state to peek without consuming

	// We assume current token is '{'. Skip it.
	Token t = lexer_next(&temp);

	// Case 1: Empty {} -> Ambiguous, default to Block (or empty struct?)
	// In Whisky, empty blocks are common, empty structs less so.
	if (t.type == TOK_RBRACE)
		return 0;

	// Case 2: Designated Initializer: { .field = ... }
	if (t.type == TOK_DOT)
		return 1;

	// Case 3: Scan for separator
	// If we find a comma (,) before a semicolon (;), it is a Struct Literal.
	// If we find a semicolon (;) first, it is a Block.
	int depth = 1;
	while (t.type != TOK_EOF && depth > 0) {
		if (t.type == TOK_LBRACE)
			depth++;
		if (t.type == TOK_RBRACE) {
			depth--;
			if (depth == 0)
				break;
		}

		if (depth == 1) {
			if (t.type == TOK_COLON)
				return 1; // Found colon at top level -> Struct
			if (t.type == TOK_COMMA)
				return 1; // Found comma at top level -> Struct
			if (t.type == TOK_SEMICOLON)
				return 0; // Found semicolon -> Block
			// If we see keywords like 'return', 'auto', 'while', it's a block
			if (t.type == TOK_RETURN || t.type == TOK_AUTO ||
				t.type == TOK_WHILE)
				return 0;
		}
		t = lexer_next(&temp);
	}

	// Fallback: If we scanned the whole thing and found neither,
	// it's a single expression { expr }. treat as Block (Expression Block)
	// or Struct? Let's default to Block for { 1 } grouping behavior.
	return 0;
}

// ---------------------------------------------------------
// 2. STRUCT LITERAL PARSER
// ---------------------------------------------------------
ASTNode *parser_struct_literal(Parser *p) {
	ASTNode *n = arena_alloc(p->arena, sizeof(ASTNode));
	n->type = NODE_STRUCT_LITERAL;
	n->module_name = p->cur_module;
	n->line=p->cur.line; n->column=(int)p->cur.posA; n->span_length=(int)p->cur.len;
	n->data_type = NULL; // Type is usually inferred from context (assignment)

	parser_consume(p, TOK_LBRACE, "Expected '{'");

	StructInitItem *head = NULL;
	StructInitItem **tail = &head;

	while (!p->had_error && p->cur.type != TOK_RBRACE && p->cur.type != TOK_EOF) {
		StructInitItem *item = arena_alloc(p->arena, sizeof(StructInitItem));
		item->field_name = NULL;
		item->spread_from = NULL;
		item->is_shorthand = 0;

		// `..base` spread (IDEAS 1.3): remaining fields copy from `base`.
		if (p->cur.type == TOK_DOTDOT) {
			parser_advance(p);
			if (p->cur.type == TOK_DOT) {
				item->is_sequence_spread = 1;
				parser_advance(p);
			}
			item->spread_from = parser_expr(p);
			item->next = NULL;
			*tail = item;
			tail = &item->next;
			if (p->cur.type == TOK_COMMA)
				parser_advance(p);
			else if (p->cur.type != TOK_RBRACE)
				parser_report_error(p,
							 "Expected ',' or '}' in struct literal");
			continue;
		}

		// Handle Designated Init: .age = 10
		if (p->cur.type == TOK_DOT) {
			parser_advance(p);
			item->field_name = p->cur.text;
			if (parser_is_ident_like(p->cur.type))
				parser_advance(p);
			else
				parser_consume(p, TOK_IDENTIFIER, "Expected field name");
			parser_consume(p, TOK_ASSIGN, "Expected '='");
			item->value = parser_expr(p);
		} else if (parser_is_ident_like(p->cur.type) &&
				   lexer_peek(p->lexer).type == TOK_COLON) {
			item->field_name = p->cur.text;
			parser_advance(p);
			parser_consume(p, TOK_COLON, "Expected ':'");
			item->value = parser_expr(p);
		} else if (parser_is_ident_like(p->cur.type) &&
				   lexer_peek(p->lexer).type == TOK_ASSIGN) {
			item->field_name = p->cur.text;
			parser_advance(p);
			parser_consume(p, TOK_ASSIGN, "Expected '='");
			item->value = parser_expr(p);
		} else if (parser_is_ident_like(p->cur.type) &&
				   (lexer_peek(p->lexer).type == TOK_COMMA ||
					lexer_peek(p->lexer).type == TOK_RBRACE)) {
			// Field-init shorthand: `Vec { x, y }` means `.x = x, .y = y`
			// -- the identifier names the field AND supplies the value.
			item->field_name = p->cur.text;
			item->is_shorthand = 1;
			item->value = parser_expr(p);
		} else {
			item->value = parser_expr(p);
		}

		item->next = NULL;
		*tail = item;
		tail = &item->next;

		if (p->cur.type == TOK_COMMA) {
			parser_advance(p);
		} else if (p->cur.type == TOK_SEMICOLON && head == item && !item->field_name) {
			parser_advance(p);
			n->data.struct_lit.repeat_count = parser_expr(p);
			break;
		} else if (p->cur.type != TOK_RBRACE) {
			parser_report_error(p, "Expected ',' or '}' in struct literal");
			break;
		}
	}
	parser_consume(p, TOK_RBRACE, "Expected '}'");
	n->data.struct_lit.items = head;
	return n;
}
