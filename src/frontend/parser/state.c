#include "internal.h"

static char *source_line_text(Parser *p) {
	if (p->lexer->source_offsets) return still_diag_line(p->cur.line);
	const char *src = p->lexer->src;
	size_t pos = p->cur.pos;

	// Move to the start of the current line
	size_t start = pos;
	while (start > 0 && src[start - 1] != '\n') {
		start--;
	}

	// Move to the end of the current line
	size_t end = pos;
	while (src[end] != '\n' && src[end] != '\0') {
		end++;
	}

	size_t len = end - start;

	char *ret = malloc(len + 1);
	memcpy(ret, src + start, len);
	ret[len] = '\0';

	return ret;
}

static void parser_report_error_v(Parser *p, int code, const char *fmt, va_list args) {
	if (!parser_mark_error(p))
		return;
	char buffer[256];
	vsnprintf(buffer, sizeof(buffer), fmt, args);
	char *lT = source_line_text(p);
	still_diag_error(code, p->lexer->filename, lT, p->cur.line,
				p->cur.posA, p->cur.len > 0 ? p->cur.len : 1, "%s", buffer);
	free(lT);
}
void parser_report_error(Parser *p, const char *fmt, ...) {
	va_list args;
	va_start(args,fmt);
	parser_report_error_v(p,STILL_E_PARSE,fmt,args);
	va_end(args);
}
void parser_report_error_code(Parser *p, int code, const char *fmt, ...) {
	va_list args;
	va_start(args,fmt);
	parser_report_error_v(p,code,fmt,args);
	va_end(args);
}

void parser_report_declaration_style_error(Parser *p) {
	parser_report_error(p, "Explicit types precede names: use 'Type name' or 'let name = value' for inference");
}

void parser_synchronize(Parser *p) {
	p->panic_mode = 0;
	while (p->cur.type != TOK_EOF) {
		if (p->prev.type == TOK_SEMICOLON)
			return;
		switch (p->cur.type) {
		case TOK_FN:
		case TOK_AUTO:
		case TOK_CONST:
		case TOK_EXTERN:
		case TOK_ASM:
		case TOK_STRUCT:
		case TOK_IMPL:
		case TOK_IF:
		case TOK_WHILE:
		case TOK_RETURN:
		case TOK_CASE:	  // switch labels own their bodies
		case TOK_DEFAULT: // -- don't skip past them during recovery
			return;
		default:;
		}
		p->cur = lexer_next(p->lexer);
	}
}

void parser_init(Parser *p, Lexer *l, Arena *a) {
	memset(p, 0, sizeof(Parser));
	p->lexer = l;
	p->arena = a;
	p->cur = lexer_next(l);
	p->had_error = l->had_error;
	p->panic_mode = 0;
	p->decl_count = 0;
	p->fn_sig_count = 0;
	p->soa_count = 0;
	p->struct_name_count = 0;
	p->cur_module = p->cur.filename ? p->cur.filename : l->filename;
	p->generic_struct_count = 0;
	p->generic_enum_count = 0;
	p->generic_impl_count = 0;
	p->prog_tail = NULL;
}

int parser_is_likely_cast(Parser *p) {
	// Lookahead logic:
	// Case 1: (Primitive) -> e.g. (u64)
	// Case 2: (Ident)     -> e.g. (User)
	// Case 3: (Ident*)    -> e.g. (User*)

	Lexer temp = *p->lexer; // Clone lexer state
	Token t1 = lexer_next(&temp);

	// Primitive types are definitely casts
	if (t1.type >= TOK_VOID && t1.type <= TOK_F64)
		return 1;

	// Identifier types are ambiguous: (x) could be cast (Type) or grouping
	// (var)
	if (t1.type == TOK_IDENTIFIER) {
		if (parser_is_value_parameter(p, t1.text)) return 0;
		ASTNode *binding=parser_find_decl(p,t1.text);
		if (binding && (binding->type==NODE_VAR_DECL || binding->type==NODE_CONST_DECL)) return 0;
		parser_import_reference(p, &t1, &temp, 0);
		Token t2 = lexer_next(&temp);
		// If followed by ')' it's likely a type cast: (User).
		// If followed by '*' AND another identifier/')' it's a pointer
		// cast: (User*) -- `(v * 3)` has an INT literal after the star,
		// which can only be multiplication.
		if (t2.type == TOK_RPAREN) {
			return 1;
		}
		if (t2.type == TOK_STAR) {
			Token t3 = lexer_next(&temp);
			// `(User*)`: the star closes the paren. `(v * 3)`: an operand
			// follows the star, so it's multiplication.
			return t3.type == TOK_RPAREN;
		}
	}
	return 0;
}
