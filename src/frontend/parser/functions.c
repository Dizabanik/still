#include "internal.h"

int parser_effective_parameter_mode(const ASTNode *param, const Type *type) {
	if (param->data.var_decl.access_mode) return param->data.var_decl.access_mode;
	if (type && (type->borrowed ||
	    ((type->kind == TYPE_REF || type->kind == TYPE_SLICE) && type->origin_access == 2))) return 2;
	return 0;
}

/* Capture raw balanced text inside `@attr(...)` straight from the lexer buffer
 * so SMT/delta-check parses the exact source contract expression. */
static int is_fn_clause_kw(const char *s) {
	if (!s) return 0;
	return !strcmp(s, "requires") || !strcmp(s, "ensures") ||
	       !strcmp(s, "ensures_ok") || !strcmp(s, "ensures_err") ||
	       !strcmp(s, "decreases") || !strcmp(s, "uses") ||
	       !strcmp(s, "may_diverge") || !strcmp(s, "from") ||
	       !strcmp(s, "holds") || !strcmp(s, "where") || !strcmp(s, "ok") || !strcmp(s, "err");
}

const char *parser_conjoin_expr(Arena *arena, const char *prev, const char *next) {
	if (!next || !*next) return prev;
	if (!prev || !*prev) return next;
	size_t n = strlen(prev) + strlen(next) + 10;
	char *joined = arena_alloc(arena, n);
	snprintf(joined, n, "(%s) && (%s)", prev, next);
	return joined;
}

static int is_tight_after(TokenType t) {
	return t == TOK_DOT || t == TOK_LPAREN || t == TOK_LBRACKET;
}

static int is_tight_before(TokenType t) {
	return t == TOK_DOT || t == TOK_RPAREN || t == TOK_LBRACKET ||
	       t == TOK_RBRACKET || t == TOK_COMMA;
}

char *parser_capture_bare_clause(Parser *p, int stop_at_semi, int (*is_clause_kw)(const char *)) {
	size_t cap = 128, len = 0;
	char *buf = malloc(cap);
	if (!buf) { parser_report_error(p, "out of memory capturing contract clause"); return NULL; }
	buf[0] = '\0';
	int paren = 0, bracket = 0, count = 0;
	TokenType prev_ty = TOK_EOF;
	while (!p->had_error && p->cur.type != TOK_EOF) {
		if (paren == 0 && bracket == 0) {
			if (p->cur.type == TOK_LBRACE || p->cur.type == TOK_ATTRIBUTE) break;
			if (p->cur.type == TOK_SEMICOLON || p->cur.type == TOK_ASSIGN) break;
			if (stop_at_semi && p->cur.type == TOK_RBRACE) break;
			if (is_clause_kw && p->cur.type == TOK_IDENTIFIER && is_clause_kw(p->cur.text)) break;
		}
		const char *tx = p->cur.text ? p->cur.text : "";
		size_t tl = strlen(tx);
		int need_sp = (count > 0 && !is_tight_after(prev_ty) && !is_tight_before(p->cur.type) &&
		               !(prev_ty == TOK_PLUS && p->cur.type == TOK_PLUS));
		if (len + (size_t)need_sp + tl + 1 > cap) {
			while (len + (size_t)need_sp + tl + 1 > cap) cap *= 2;
			char *nb = realloc(buf, cap);
			if (!nb) { free(buf); parser_report_error(p, "out of memory capturing contract clause"); return NULL; }
			buf = nb;
		}
		if (need_sp) buf[len++] = ' ';
		memcpy(buf + len, tx, tl);
		len += tl;
		buf[len] = '\0';
		if (p->cur.type == TOK_LPAREN) paren++;
		else if (p->cur.type == TOK_RPAREN && paren > 0) paren--;
		else if (p->cur.type == TOK_LBRACKET) bracket++;
		else if (p->cur.type == TOK_RBRACKET && bracket > 0) bracket--;
		prev_ty = p->cur.type;
		count++;
		parser_advance(p);
	}
	if (paren != 0 || bracket != 0) {
		free(buf);
		parser_report_error(p, "unbalanced parentheses or brackets in contract clause");
		return NULL;
	}
	if (count == 0) {
		free(buf);
		parser_report_error(p, "expected expression in contract clause");
		return NULL;
	}
	char *res = arena_strdup(p->arena, buf);
	free(buf);
	return res;
}

char *parser_capture_attr_expr(Parser *p) {
	if (p->cur.type != TOK_LPAREN) {
		parser_report_error(p, "Expected '(' after attribute name");
		return NULL;
	}
	size_t start = p->lexer->pos;
	int depth = 1;
	size_t end = start;
	const char *src = p->lexer->src;
	size_t len = p->lexer->len;
	while (depth > 0 && p->lexer->pos < len) {
		char ch = src[p->lexer->pos++];
		if (ch == '\n') { p->lexer->line++; p->lexer->posL = p->lexer->pos; }
		else if (ch == '"') {
			while (p->lexer->pos < len && src[p->lexer->pos] != '"') {
				if (src[p->lexer->pos] == '\\' && p->lexer->pos + 1 < len) p->lexer->pos++;
				p->lexer->pos++;
			}
			if (p->lexer->pos < len) p->lexer->pos++;
		} else if (ch == '(') depth++;
		else if (ch == ')') {
			depth--;
			if (depth == 0) { end = p->lexer->pos - 1; break; }
		}
	}
	if (depth != 0) {
		parser_report_error(p, "Unterminated '(' in attribute");
		return NULL;
	}
	p->lexer->posA = p->lexer->pos;
	while (start < end && (src[start] == ' ' || src[start] == '\t' || src[start] == '\n' || src[start] == '\r')) start++;
	while (end > start && (src[end - 1] == ' ' || src[end - 1] == '\t' || src[end - 1] == '\n' || src[end - 1] == '\r')) end--;
	size_t n = end - start;
	char *out = arena_alloc(p->arena, n + 1);
	if (n) memcpy(out, src + start, n);
	out[n] = '\0';
	/* Advance past the raw body + closing ')' so p->cur is the next token. */
	p->lexer->attr_paren_depth = 0;
	p->lexer->in_attr_header = 0;
	p->lexer->attr_after_item = 1;
	p->lexer->expect_attr_name = 0;
	p->lexer->prev_ends_expr = 0;
	parser_advance(p);
	return out;
}

unsigned parser_parse_effects_mask_ex(const char *raw, const char **bad_tok_out, size_t *bad_len_out) {
	unsigned mask = 0;
	if (bad_tok_out) *bad_tok_out = NULL;
	if (bad_len_out) *bad_len_out = 0;
	if (!raw || !*raw) return 0;
	const char *s = raw;
	while (*s) {
		while (*s == ' ' || *s == '\t' || *s == ',') s++;
		if (!*s) break;
		const char *start = s;
		while (*s && *s != ' ' && *s != '\t' && *s != ',') s++;
		size_t n = (size_t)(s - start);
		if (n == 4 && !strncmp(start, "none", 4)) mask |= 0u;
		else if (n == 4 && !strncmp(start, "pure", 4)) mask |= 0u;
		else if (n == 5 && !strncmp(start, "alloc", 5)) mask |= 1u << 0;
		else if (n == 6 && !strncmp(start, "stdout", 6)) mask |= 1u << 1;
		else if (n == 6 && !strncmp(start, "stderr", 6)) mask |= 1u << 2;
		else if (n == 2 && !strncmp(start, "fs", 2)) mask |= 1u << 3;
		else if (n == 3 && !strncmp(start, "net", 3)) mask |= 1u << 4;
		else if (n == 2 && !strncmp(start, "io", 2))
			mask |= (1u << 1) | (1u << 2) | (1u << 3) | (1u << 4);
		else if (n == 5 && !strncmp(start, "clock", 5)) mask |= 1u << 5;
		else if (n == 7 && !strncmp(start, "metrics", 7)) mask |= 1u << 6;
		else if (n == 3 && !strncmp(start, "ffi", 3)) mask |= 1u << 7;
		else if ((n == 4 && !strncmp(start, "sync", 4)) ||
		         (n == 11 && !strncmp(start, "concurrency", 11))) mask |= 1u << 8;
		else if (n == 7 && !strncmp(start, "syscall", 7)) mask |= 1u << 9;
		else if (n == 8 && !strncmp(start, "blocking", 8)) mask |= 1u << 10;
		else if (n == 6 && !strncmp(start, "global", 6)) mask |= 1u << 11;
		else if (bad_tok_out && !*bad_tok_out) {
			*bad_tok_out = start;
			if (bad_len_out) *bad_len_out = n;
		}
	}
	return mask;
}

static int parse_progress_attr(const char *raw, int *cls_out, unsigned long long *shards_out) {
	*cls_out = 0;
	*shards_out = 0;
	if (!raw || !*raw) return 0;
	if (!strcmp(raw, "wait_free")) { *cls_out = 1; return 1; }
	if (!strcmp(raw, "lock_free")) { *cls_out = 2; return 1; }
	if (!strcmp(raw, "obstruction_free")) { *cls_out = 4; return 1; }
	if (!strncmp(raw, "sharded", 7)) {
		const char *lp = strchr(raw + 7, '(');
		const char *rp = lp ? strchr(lp + 1, ')') : NULL;
		if (!lp || !rp) return 0;
		unsigned long long k = 0;
		if (sscanf(lp + 1, "%llu", &k) != 1 || k < 2 || k > 4096) return 0;
		*cls_out = 3;
		*shards_out = k;
		return 1;
	}
	return 0;
}

static int parse_space_triple(const char *raw, unsigned long long *c1,
                              unsigned long long *c2, unsigned long long *c0) {
	if (!raw) return 0;
	return sscanf(raw, "%llu , %llu , %llu", c1, c2, c0) == 3;
}

static const char *parse_experiment_expires(Arena *arena, const char *raw) {
	if (!raw) return NULL;
	const char *eq = strchr(raw, '=');
	const char *q1 = eq ? strchr(eq, '"') : strchr(raw, '"');
	if (!q1) return NULL;
	q1++;
	const char *q2 = strchr(q1, '"');
	if (!q2 || (size_t)(q2 - q1) != 10) return NULL;
	if (q1[4] != '-' || q1[7] != '-') return NULL;
	char *out = arena_alloc(arena, 11);
	memcpy(out, q1, 10);
	out[10] = '\0';
	return out;
}

static int parse_asm_verified_attr(Arena *arena, const char *raw,
                                   const char **arch_out, const char **hex_out) {
	if (!raw) return 0;
	const char *comma = strchr(raw, ',');
	if (!comma) return 0;
	const char *as = raw;
	while (as < comma && (*as == ' ' || *as == '\t' || *as == '"')) as++;
	const char *ae = comma;
	while (ae > as && (ae[-1] == ' ' || ae[-1] == '\t' || ae[-1] == '"')) ae--;
	size_t alen = (size_t)(ae - as);
	const char *arch = NULL;
	if (alen == 5 && !strncmp(as, "arm64", 5)) arch = "arm64";
	else if (alen == 6 && !strncmp(as, "x86_64", 6)) arch = "x86_64";
	else return 0;
	const char *hs = comma + 1;
	size_t rlen = strlen(hs);
	char *buf = arena_alloc(arena, rlen + 1);
	size_t n = 0;
	for (const char *q = hs; *q; ++q) {
		if (*q == ' ' || *q == '\t' || *q == '"' || *q == '_' || *q == '\n' || *q == '\r')
			continue;
		unsigned char c = (unsigned char)*q;
		if (c >= '0' && c <= '9') buf[n++] = (char)c;
		else if (c >= 'a' && c <= 'f') buf[n++] = (char)c;
		else if (c >= 'A' && c <= 'F') buf[n++] = (char)(c - 'A' + 'a');
		else return 0;
	}
	buf[n] = '\0';
	if (n == 0 || (n & 1u) != 0) return 0;
	if (!strcmp(arch, "arm64") && ((n / 2u) % 4u) != 0) return 0;
	*arch_out = arch;
	*hex_out = buf;
	return 1;
}

void parser_function(Parser *p, ASTNode ***tail, char *prefix, int is_pub) {
	Token declaration=p->cur;
	// Attributes directly above `fn` attach to it: @test, @ignore.
	int attr_is_test = 0;
	int attr_is_ignored = 0;
	int attr_noalloc = 0;
	int attr_nocapture = 0;
	int attr_inline = 0;
	int attr_cold = 0;
	int attr_unsafe=0;
    int constructor = 0, destructor = 0, c_abi = 0;
	unsigned fp_permissions = 0;
	int attr_boundary = 0, attr_draft = 0, attr_total = 0, attr_partial = 0;
	int attr_det = 0, attr_nondet = 0, attr_no_abort = 0;
	int attr_fallible_alloc = 0, attr_abort_on_oom = 0, attr_strong_rb = 0;
	int attr_has_space = 0, attr_has_effects = 0;
	unsigned attr_effect_mask = 0;
	unsigned long long attr_c1 = 0, attr_c2 = 0, attr_c0 = 0;
	const char *attr_expires = NULL, *attr_req = NULL, *attr_ens = NULL;
	const char *attr_ens_ok = NULL, *attr_ens_err = NULL;
	const char *attr_inv = NULL, *attr_dec = NULL, *attr_umod = NULL;
	const char *attr_lsize = NULL, *attr_proof_shard = NULL;
	const char *attr_induction_param = NULL;
	int attr_secret = 0, attr_lemma = 0, attr_fuel = 0, attr_contract_v2 = 0;
	int attr_has_lver = 0;
	unsigned attr_lver_maj = 0, attr_lver_min = 0, attr_lver_pat = 0;
	unsigned long long attr_max_stack = 0, attr_max_depth = 0;
	int attr_has_lock_level = 0, attr_progress_class = 0;
	unsigned attr_lock_level = 0;
	unsigned long long attr_progress_shards = 0;
	const char *attr_linearizable = NULL, *attr_shard_struct = NULL;
	int attr_no_blocking = 0, attr_no_syscall = 0, attr_has_bounded_steps = 0;
	unsigned long long attr_bounded_steps = 0;
	int attr_generic_proof = 0;
	int attr_certified_binary = 0, attr_asm_verified = 0, attr_kernel = 0;
	const char *attr_asm_arch = NULL, *attr_asm_hex = NULL;
	const char *attr_target_feature = NULL;
	int in_attr_list = 0;
	while (!p->had_error && parser_next_attr(p, &in_attr_list)) {
		if (strcmp(p->cur.text, "test") == 0)
			attr_is_test = 1;
		else if (strcmp(p->cur.text, "ignore") == 0)
			attr_is_ignored = 1;
		else if (strcmp(p->cur.text, "noalloc") == 0)
			attr_noalloc = 1;
		else if (strcmp(p->cur.text,"nocapture")==0)
			attr_nocapture=1;
		else if (strcmp(p->cur.text, "inline") == 0)
			attr_inline = 1;
		else if (strcmp(p->cur.text, "cold") == 0)
			attr_cold = 1;
		else if (!strcmp(p->cur.text,"unsafe")) attr_unsafe=1;
        else if (!strcmp(p->cur.text,"construct")) constructor=1;
        else if (!strcmp(p->cur.text,"destroy")) destructor=1;
        else if (!strcmp(p->cur.text,"c_abi")) c_abi=1;
		else if (!strcmp(p->cur.text,"boundary")) attr_boundary=1;
		else if (!strcmp(p->cur.text,"draft")) attr_draft=1;
		else if (!strcmp(p->cur.text,"total")) attr_total=1;
		else if (!strcmp(p->cur.text,"partial")) attr_partial=1;
		else if (!strcmp(p->cur.text,"deterministic")) attr_det=1;
		else if (!strcmp(p->cur.text,"nondeterministic")) attr_nondet=1;
		else if (!strcmp(p->cur.text,"no_abort")) attr_no_abort=1;
		else if (!strcmp(p->cur.text,"verify_generic")) attr_generic_proof=1;
		else if (!strcmp(p->cur.text,"fallible_alloc")) attr_fallible_alloc=1;
		else if (!strcmp(p->cur.text,"abort_on_oom")) attr_abort_on_oom=1;
		else if (!strcmp(p->cur.text,"strong_fault_rollback")) attr_strong_rb=1;
		else if (!strcmp(p->cur.text,"requires")) {
			parser_advance(p); attr_req = parser_capture_attr_expr(p); continue;
		} else if (!strcmp(p->cur.text,"ensures")) {
			parser_advance(p); attr_ens = parser_capture_attr_expr(p); continue;
		} else if (!strcmp(p->cur.text,"ensures_ok")) {
			parser_advance(p); attr_ens_ok = parser_capture_attr_expr(p); continue;
		} else if (!strcmp(p->cur.text,"ensures_err")) {
			parser_advance(p); attr_ens_err = parser_capture_attr_expr(p); continue;
		} else if (!strcmp(p->cur.text,"inv")) {
			parser_advance(p); attr_inv = parser_capture_attr_expr(p); continue;
		} else if (!strcmp(p->cur.text,"decreases")) {
			parser_advance(p); attr_dec = parser_capture_attr_expr(p); continue;
		} else if (!strcmp(p->cur.text,"unique_mod")) {
			parser_advance(p); attr_umod = parser_capture_attr_expr(p); continue;
		} else if (!strcmp(p->cur.text,"secret")) attr_secret=1;
		else if (!strcmp(p->cur.text,"kernel")) { attr_kernel=1; p->uses_torch=1; }
		else if (!strcmp(p->cur.text,"target")) {
			parser_advance(p);
			char *raw = parser_capture_attr_expr(p);
			const char *s = raw;
			while (s && (*s == ' ' || *s == '\t')) s++;
			if (s && *s == '"') s++;
			size_t len = s ? strlen(s) : 0;
			while (len > 0 && (s[len - 1] == ' ' || s[len - 1] == '\t' || s[len - 1] == '"')) len--;
			if (!s || len == 0) {
				parser_report_error_code(p, STILL_E_TYPE,
					"@target requires a feature string (\"neon\", \"sse4.2\", \"avx2\", \"avx512f\")");
				return;
			}
			char *feat = arena_alloc(p->arena, len + 1);
			memcpy(feat, s, len);
			feat[len] = '\0';
			attr_target_feature = feat;
			continue;
		} else if (!strcmp(p->cur.text,"contract_v2")) attr_contract_v2=1;
		else if (!strcmp(p->cur.text,"lemma")) attr_lemma=1;
		else if (!strcmp(p->cur.text,"lemma_version")) {
			parser_advance(p);
			char *raw = parser_capture_attr_expr(p);
			const char *vs = raw;
			while (vs && (*vs == ' ' || *vs == '\t')) vs++;
			int quoted = 0;
			if (vs && *vs == '"') { quoted = 1; vs++; }
			unsigned mj = 0, mn = 0, pt = 0;
			int consumed = 0;
			if (!vs || sscanf(vs, "%u.%u.%u%n", &mj, &mn, &pt, &consumed) != 3) {
				parser_report_error_code(p, STILL_E_TYPE,
					"@lemma_version requires SemVer \"MAJOR.MINOR.PATCH\"");
				return;
			}
			const char *tail = vs + consumed;
			if (quoted) {
				if (*tail != '"') {
					parser_report_error_code(p, STILL_E_TYPE,
						"@lemma_version closing quote missing");
					return;
				}
				tail++;
			}
			while (*tail == ' ' || *tail == '\t') tail++;
			if (*tail != '\0') {
				parser_report_error_code(p, STILL_E_TYPE,
					"@lemma_version has unexpected trailing characters");
				return;
			}
			attr_has_lver = 1;
			attr_lver_maj = mj;
			attr_lver_min = mn;
			attr_lver_pat = pt;
			continue;
		}
		else if (!strcmp(p->cur.text,"fuel")) {
			parser_advance(p);
			char *raw = parser_capture_attr_expr(p);
			if (!raw || sscanf(raw, "%d", &attr_fuel) != 1 || attr_fuel < 0 || attr_fuel > 8) {
				parser_report_error_code(p, STILL_E_TYPE, "@fuel requires an integer between 0 and 8");
				return;
			}
			continue;
		} else if (!strcmp(p->cur.text,"max_depth")) {
			parser_advance(p);
			char *raw = parser_capture_attr_expr(p);
			if (!raw || sscanf(raw, "%llu", &attr_max_depth) != 1 || attr_max_depth == 0) {
				parser_report_error_code(p, STILL_E_TYPE, "@max_depth requires a positive integer");
				return;
			}
			continue;
		} else if (!strcmp(p->cur.text,"logical_size")) {
			parser_advance(p);
			attr_lsize = parser_capture_attr_expr(p);
			continue;
		} else if (!strcmp(p->cur.text,"induction")) {
			parser_advance(p);
			char *raw = parser_capture_attr_expr(p);
			while (raw && (*raw == ' ' || *raw == '\t')) raw++;
			size_t rl = raw ? strlen(raw) : 0;
			while (rl > 0 && (raw[rl - 1] == ' ' || raw[rl - 1] == '\t')) rl--;
			if (!raw || rl == 0) {
				parser_report_error_code(p, STILL_E_TYPE, "@induction requires a parameter name");
				return;
			}
			char *nm = arena_alloc(p->arena, rl + 1);
			memcpy(nm, raw, rl);
			nm[rl] = '\0';
			attr_induction_param = nm;
			continue;
		} else if (!strcmp(p->cur.text,"proof_shard")) {
			parser_advance(p);
			attr_proof_shard = parser_capture_attr_expr(p);
			continue;
		} else if (!strcmp(p->cur.text,"lock_level")) {
			parser_advance(p);
			char *raw = parser_capture_attr_expr(p);
			unsigned lvl = 0;
			if (!raw || sscanf(raw, "%u", &lvl) != 1 || lvl < 1 || lvl > 64) {
				parser_report_error_code(p, STILL_E_TYPE, "@lock_level requires an integer between 1 and 64");
				return;
			}
			attr_has_lock_level = 1;
			attr_lock_level = lvl;
			continue;
		} else if (!strcmp(p->cur.text,"linearizable")) {
			parser_advance(p);
			attr_linearizable = parser_capture_attr_expr(p);
			if (!attr_linearizable || !*attr_linearizable) {
				parser_report_error_code(p, STILL_E_TYPE, "@linearizable requires an abstract state name");
				return;
			}
			continue;
		} else if (!strcmp(p->cur.text,"progress")) {
			parser_advance(p);
			char *raw = parser_capture_attr_expr(p);
			if (!parse_progress_attr(raw, &attr_progress_class, &attr_progress_shards)) {
				parser_report_error_code(p, STILL_E_TYPE,
					"@progress requires wait_free, lock_free, obstruction_free, or sharded(K) with 2 <= K <= 4096");
				return;
			}
			continue;
		} else if (!strcmp(p->cur.text,"sharded")) {
			parser_advance(p);
			char *raw = parser_capture_attr_expr(p);
			unsigned long long k = 0;
			if (!raw || sscanf(raw, "%llu", &k) != 1 || k < 2 || k > 4096) {
				parser_report_error_code(p, STILL_E_TYPE,
					"@sharded requires an integer shard count K with 2 <= K <= 4096");
				return;
			}
			attr_progress_class = 3;
			attr_progress_shards = k;
			continue;
		} else if (!strcmp(p->cur.text,"no_blocking")) {
			attr_no_blocking = 1;
		} else if (!strcmp(p->cur.text,"no_syscall")) {
			attr_no_syscall = 1;
		} else if (!strcmp(p->cur.text,"bounded_steps")) {
			parser_advance(p);
			char *raw = parser_capture_attr_expr(p);
			if (!raw || sscanf(raw, "%llu", &attr_bounded_steps) != 1 || attr_bounded_steps == 0) {
				parser_report_error_code(p, STILL_E_TYPE,
					"@bounded_steps requires a positive integer bound");
				return;
			}
			attr_has_bounded_steps = 1;
			continue;
		} else if (!strcmp(p->cur.text,"shard_struct")) {
			parser_advance(p);
			attr_shard_struct = parser_capture_attr_expr(p);
			if (!attr_shard_struct || !*attr_shard_struct) {
				parser_report_error_code(p, STILL_E_TYPE, "@shard_struct requires a struct name");
				return;
			}
			continue;
		} else if (!strcmp(p->cur.text,"certified_binary")) {
			attr_certified_binary = 1;
		} else if (!strcmp(p->cur.text,"asm_verified")) {
			parser_advance(p);
			char *raw = parser_capture_attr_expr(p);
			if (!parse_asm_verified_attr(p->arena, raw, &attr_asm_arch, &attr_asm_hex)) {
				parser_report_error_code(p, STILL_E_TYPE,
					"@asm_verified requires (arm64|x86_64, \"<hex-machine-bytes>\")");
				return;
			}
			attr_asm_verified = 1;
			continue;
		} else if (!strcmp(p->cur.text,"max_stack")) {
			parser_advance(p);
			char *raw = parser_capture_attr_expr(p);
			if (!raw || sscanf(raw, "%llu", &attr_max_stack) != 1 || attr_max_stack == 0) {
				parser_report_error_code(p, STILL_E_TYPE, "@max_stack requires a positive byte count");
				return;
			}
			continue;
		} else if (!strcmp(p->cur.text,"effects")) {
			parser_advance(p);
			char *raw = parser_capture_attr_expr(p);
			const char *bad = NULL;
			size_t bad_len = 0;
			unsigned m = parser_parse_effects_mask_ex(raw, &bad, &bad_len);
			if (bad) {
				parser_report_error_code(p, STILL_E_TYPE,
					"unknown effect '%.*s' in `@effects(...)`", (int)bad_len, bad);
				return;
			}
			attr_has_effects = 1;
			attr_effect_mask = m;
			continue;
		} else if (!strcmp(p->cur.text,"space")) {
			parser_advance(p);
			char *raw = parser_capture_attr_expr(p);
			if (!parse_space_triple(raw, &attr_c1, &attr_c2, &attr_c0)) {
				parser_report_error_code(p, STILL_E_TYPE, "@space requires (c1, c2, c0) integers");
				return;
			}
			attr_has_space = 1;
			continue;
		} else if (!strcmp(p->cur.text,"experiment")) {
			parser_advance(p);
			char *raw = parser_capture_attr_expr(p);
			attr_expires = parse_experiment_expires(p->arena, raw);
			if (!attr_expires) {
				parser_report_error_code(p, STILL_E_TYPE, "@experiment requires expires = \"YYYY-MM-DD\"");
				return;
			}
			continue;
		}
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
	int is_spec_fn = 0, is_proof_fn = 0, is_math_fn = 0;
	if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "spec") && lexer_peek(p->lexer).type == TOK_FN) {
		is_spec_fn = 1; is_pure = 1; attr_total = 1; attr_noalloc = 1;
		parser_advance(p);
	} else if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "proof") && lexer_peek(p->lexer).type == TOK_FN) {
		is_proof_fn = 1; is_pure = 1; attr_total = 1; attr_noalloc = 1; attr_lemma = 1;
		parser_advance(p);
	} else if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "math") && lexer_peek(p->lexer).type == TOK_FN) {
		is_math_fn = 1; is_pure = 1; attr_total = 1; attr_noalloc = 1;
		parser_advance(p);
	}
	if (p->cur.type==TOK_IDENTIFIER && !strcmp(p->cur.text,"unsafe")) { attr_unsafe=1; parser_advance(p); }
	parser_consume(p, TOK_FN, "Expected 'fn'");

    char **parameters = NULL;
    int parameter_count = 0;
    unsigned value_parameters = 0;
    if (!prefix && p->cur.type == TOK_LANGLE) {
        parameters = arena_alloc(p->arena, 8 * sizeof(*parameters));
        parameter_count = parser_generic_parameters(p, parameters, &value_parameters, "generic functions support up to eight type parameters");
        p->type_parameters = parameters;
        p->type_parameter_count = parameter_count;
        p->value_parameters = value_parameters;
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
	} else if (parser_starts_mut_view_type(p)) {
		ret_type = parser_type(p);
	} else if (parser_is_type_token(p->cur.type)) {
		Token next = lexer_peek(p->lexer);
		if (p->cur.type == TOK_LBRACKET || next.type == TOK_STAR || next.type == TOK_AMP || next.type == TOK_LANGLE || next.type == TOK_COLON || next.type == TOK_DOT ||
			next.type == TOK_IDENTIFIER || parser_is_ident_like(next.type) ||
			(next.type == TOK_LBRACKET && parser_is_tensor_type_decl(p))) {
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
	typedef struct { const char *dst; const char *src; } PendingHolds;
	PendingHolds pending_holds[32];
	int pending_holds_count = 0;
	while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
		Type *arg_type = NULL;
		char *arg_name = NULL;
		int borrowed = p->cur.type == TOK_ATTRIBUTE && !strcmp(p->cur.text,"borrow");
		if (borrowed) parser_advance(p);
		int access_mode = 0;
		if (p->cur.type == TOK_MUT ||
		    (p->cur.type == TOK_IDENTIFIER &&
		     (!strcmp(p->cur.text, "read") || !strcmp(p->cur.text, "take") || !strcmp(p->cur.text, "out")))) {
			Lexer la = *p->lexer;
			Token t1 = lexer_next(&la);
			if (parser_is_type_token(t1.type) || t1.type == TOK_LPAREN) {
				Token t2 = lexer_next(&la);
				int looks_like_type = (t1.type != TOK_IDENTIFIER) ||
					(t2.type == TOK_IDENTIFIER || t2.type == TOK_LANGLE ||
					 t2.type == TOK_LBRACKET || t2.type == TOK_STAR ||
					 t2.type == TOK_AMP || t2.type == TOK_LPAREN);
				if (looks_like_type) {
					if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "read")) {
						parser_report_error_code(p, STILL_E_TYPE,
							"immutable read-only is now the silent default; remove the 'read' keyword");
						return;
					}
					access_mode = (p->cur.type == TOK_MUT) ? 2 :
					              (!strcmp(p->cur.text, "take") ? 3 : 4);
					parser_advance(p);
				}
			}
		}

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
		} else if (parser_is_type_token(p->cur.type) || p->cur.type == TOK_LPAREN ||
		           (p->cur.type == TOK_ATTRIBUTE && !strcmp(p->cur.text, "effects"))) {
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
		arg->data.var_decl.access_mode = access_mode;
		if (access_mode == 2 && (arg_type->kind == TYPE_REF || arg_type->kind == TYPE_SLICE) &&
		    !arg_type->origin_access) arg_type->origin_access = 2;
		arg->data_type = arg_type;
		if (p->cur.type == TOK_ASSIGN) {
			parser_advance(p);
			arg->data.var_decl.default_expr = parser_expr(p);
		}
		*args_tail = arg;
		args_tail = &arg->next;
		/* Optional parameter-inline `holds(src1, src2)` (e.g., `mut vec<TokenView> out holds(src)`). */
		if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "holds") &&
		    lexer_peek(p->lexer).type == TOK_LPAREN) {
			parser_advance(p);
			parser_advance(p);
			while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
				char *src_name = p->cur.text;
				parser_consume(p, TOK_IDENTIFIER, "Expected source parameter name in holds(...)");
				if (pending_holds_count >= 32) {
					parser_report_error_code(p, STILL_E_ARITY, "function supports at most 32 holds(...) entries");
					return;
				}
				pending_holds[pending_holds_count++] = (PendingHolds){ arg_name, src_name };
				if (p->cur.type == TOK_COMMA) parser_advance(p);
				else break;
			}
			parser_consume(p, TOK_RPAREN, "Expected ')' after holds(...)");
		}
		if (p->cur.type == TOK_COMMA)
			parser_advance(p);
	}

	parser_consume(p, TOK_RPAREN, "Expected ')'");

    for (ASTNode *arg = args_head; arg && !p->had_error; arg = arg->next) {
        if (parser_is_value_parameter(p, arg->data.var_decl.name))
            parser_report_error_code(p, STILL_E_SCOPE, "parameter '%s' shadows a compile-time value", arg->data.var_decl.name);
    }

	if (!ret_type) {
		if (p->cur.type == TOK_ARROW) {
			parser_advance(p);
			ret_type = parser_type(p);
		} else if (p->cur.type == TOK_LPAREN) {
			ret_type = parser_type(p);
		} else if (parser_starts_mut_view_type(p)) {
			ret_type = parser_type(p);
		} else if (parser_is_type_token(p->cur.type) && p->cur.type != TOK_LBRACE && p->cur.type != TOK_SEMICOLON) {
			Token next = lexer_peek(p->lexer);
			int is_origin_clause = p->cur.type == TOK_IDENTIFIER &&
				is_fn_clause_kw(p->cur.text) &&
				(next.type == TOK_LPAREN || (strcmp(p->cur.text, "from") && strcmp(p->cur.text, "holds")));
			if (!is_origin_clause)
				ret_type = parser_type(p);
		}
	}

	/* Optional boundary origin clauses: `from(a, b)` and `holds(dst <- src)`. */
	typedef struct { const char *name; } PendingFrom;
	PendingFrom pending_from[32];
	int pending_from_count = 0;
	int has_explicit_from = 0;
	while (!p->had_error && p->cur.type == TOK_IDENTIFIER &&
	       (!strcmp(p->cur.text, "from") || !strcmp(p->cur.text, "holds")) &&
	       lexer_peek(p->lexer).type == TOK_LPAREN) {
		int is_from = !strcmp(p->cur.text, "from");
		parser_advance(p);
		parser_advance(p);
		if (is_from) {
			has_explicit_from = 1;
			while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
				char *pname = p->cur.text;
				parser_consume(p, TOK_IDENTIFIER, "Expected parameter name in from(...)");
				if (pending_from_count >= 32) {
					parser_report_error_code(p, STILL_E_ARITY, "function supports at most 32 from(...) entries");
					return;
				}
				pending_from[pending_from_count++] = (PendingFrom){ pname };
				if (p->cur.type == TOK_COMMA) parser_advance(p);
				else break;
			}
			parser_consume(p, TOK_RPAREN, "Expected ')' after from(...)");
		} else {
			while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
				char *dst_name = p->cur.text;
				parser_consume(p, TOK_IDENTIFIER, "Expected destination parameter name in holds(...)");
				parser_consume(p, TOK_RECV, "Expected '<-' in holds(dst <- src)");
				char *src_name = p->cur.text;
				parser_consume(p, TOK_IDENTIFIER, "Expected source parameter name in holds(...)");
				if (pending_holds_count >= 32) {
					parser_report_error_code(p, STILL_E_ARITY, "function supports at most 32 holds(...) entries");
					return;
				}
				pending_holds[pending_holds_count++] = (PendingHolds){ dst_name, src_name };
				if (p->cur.type == TOK_COMMA) parser_advance(p);
				else break;
			}
			parser_consume(p, TOK_RPAREN, "Expected ')' after holds(...)");
		}
	}

    ValueConstraint *value_constraints = NULL;
    TypeRequirement *requirements = parameter_count ?
        parser_type_requirements(p, parameters, parameter_count, &value_constraints) : NULL;

	/* Phase 3.3: bare contextual contract clauses lowering to the exact same MirFunc fields. */
	while (!p->had_error && p->cur.type == TOK_IDENTIFIER && is_fn_clause_kw(p->cur.text) &&
	       strcmp(p->cur.text, "from") != 0 && strcmp(p->cur.text, "holds") != 0 &&
	       strcmp(p->cur.text, "where") != 0) {
		const char *kw = p->cur.text;
		parser_advance(p);
		if (!strcmp(kw, "may_diverge")) {
			attr_partial = 1;
		} else if (!strcmp(kw, "uses")) {
			char *raw = parser_capture_bare_clause(p, 0, is_fn_clause_kw);
			if (raw) {
				const char *bad = NULL; size_t bad_len = 0;
				unsigned m = parser_parse_effects_mask_ex(raw, &bad, &bad_len);
				if (bad) {
					parser_report_error_code(p, STILL_E_TYPE,
						"unknown effect '%.*s' in `uses` clause", (int)bad_len, bad);
					return;
				}
				attr_has_effects = 1;
				attr_effect_mask |= m;
			}
		} else if (!strcmp(kw, "requires")) {
			char *raw = parser_capture_bare_clause(p, 0, is_fn_clause_kw);
			attr_req = parser_conjoin_expr(p->arena, attr_req, raw);
		} else if (!strcmp(kw, "ensures")) {
			if (p->cur.type == TOK_IDENTIFIER &&
			    (!strcmp(p->cur.text, "ok") || !strcmp(p->cur.text, "err")) &&
			    lexer_peek(p->lexer).type == TOK_FAT_ARROW) {
				int is_ok = !strcmp(p->cur.text, "ok");
				parser_advance(p); // Ok/Err
				parser_advance(p); // =>
				char *raw = parser_capture_bare_clause(p, 0, is_fn_clause_kw);
				if (is_ok) attr_ens_ok = parser_conjoin_expr(p->arena, attr_ens_ok, raw);
				else attr_ens_err = parser_conjoin_expr(p->arena, attr_ens_err, raw);
			} else {
				char *raw = parser_capture_bare_clause(p, 0, is_fn_clause_kw);
				attr_ens = parser_conjoin_expr(p->arena, attr_ens, raw);
			}
			attr_contract_v2 = 1;
		} else if ((!strcmp(kw, "ok") || !strcmp(kw, "err")) && p->cur.type == TOK_FAT_ARROW) {
			int is_ok = !strcmp(kw, "ok");
			parser_advance(p); // =>
			char *raw = parser_capture_bare_clause(p, 0, is_fn_clause_kw);
			if (is_ok) attr_ens_ok = parser_conjoin_expr(p->arena, attr_ens_ok, raw);
			else attr_ens_err = parser_conjoin_expr(p->arena, attr_ens_err, raw);
			attr_contract_v2 = 1;
		} else if (!strcmp(kw, "ensures_ok")) {
			char *raw = parser_capture_bare_clause(p, 0, is_fn_clause_kw);
			attr_ens_ok = parser_conjoin_expr(p->arena, attr_ens_ok, raw);
			attr_contract_v2 = 1;
		} else if (!strcmp(kw, "ensures_err")) {
			char *raw = parser_capture_bare_clause(p, 0, is_fn_clause_kw);
			attr_ens_err = parser_conjoin_expr(p->arena, attr_ens_err, raw);
			attr_contract_v2 = 1;
		} else if (!strcmp(kw, "decreases")) {
			char *raw = parser_capture_bare_clause(p, 0, is_fn_clause_kw);
			if (raw && *raw) attr_dec = raw;
		}
	}

    if (parameter_count && parser_keyword(p, "where")) {
        if (requirements || value_constraints)
            parser_report_error_code(p, STILL_E_TYPE, "duplicate generic where clause");
        else requirements = parser_type_requirements(p, parameters, parameter_count, &value_constraints);
    }
    parser_validate_value_constraints(p, value_constraints, parameter_count);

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
	fn_node->data.func.is_inline = attr_inline;
	fn_node->data.func.is_cold = attr_cold;
	fn_node->data.func.fp_permissions = fp_permissions;
	fn_node->data.func.target_feature = attr_target_feature;
	fn_node->data.func.is_boundary = attr_boundary;
	fn_node->data.func.is_draft = attr_draft;
	fn_node->data.func.is_total = attr_total;
	fn_node->data.func.is_partial = attr_partial;
	fn_node->data.func.is_deterministic = attr_det;
	fn_node->data.func.is_nondeterministic = attr_nondet;
	fn_node->data.func.is_no_abort = attr_no_abort;
	fn_node->data.func.is_fallible_alloc = attr_fallible_alloc;
	fn_node->data.func.is_abort_on_oom = attr_abort_on_oom;
	fn_node->data.func.is_strong_fault_rollback = attr_strong_rb;
	fn_node->data.func.has_space_bounds = attr_has_space;
	fn_node->data.func.space_c1 = attr_c1;
	fn_node->data.func.space_c2 = attr_c2;
	fn_node->data.func.space_c0 = attr_c0;
	fn_node->data.func.has_explicit_effects = attr_has_effects;
	fn_node->data.func.effect_mask = attr_effect_mask;
	fn_node->data.func.experiment_expires = attr_expires;
	fn_node->data.func.requires_expr = attr_req;
	fn_node->data.func.ensures_expr = attr_ens;
	fn_node->data.func.ensures_ok_expr = attr_ens_ok;
	fn_node->data.func.ensures_err_expr = attr_ens_err;
	fn_node->data.func.inv_expr = attr_inv;
	fn_node->data.func.decreases_expr = attr_dec;
	fn_node->data.func.unique_mod_expr = attr_umod;
	fn_node->data.func.is_secret = attr_secret;
	fn_node->data.func.max_stack_bytes = attr_max_stack;
	fn_node->data.func.is_lemma = attr_lemma;
	fn_node->data.func.is_spec_fn = is_spec_fn;
	fn_node->data.func.is_proof_fn = is_proof_fn;
	fn_node->data.func.is_math_fn = is_math_fn;
	fn_node->data.func.induction_param = attr_induction_param;
	fn_node->data.func.has_lemma_version = attr_has_lver;
	fn_node->data.func.lemma_ver_major = attr_lver_maj;
	fn_node->data.func.lemma_ver_minor = attr_lver_min;
	fn_node->data.func.lemma_ver_patch = attr_lver_pat;
	fn_node->data.func.is_contract_v2 = attr_contract_v2;
	fn_node->data.func.fuel = attr_fuel;
	fn_node->data.func.max_depth = attr_max_depth;
	fn_node->data.func.logical_size_fn = attr_lsize;
	fn_node->data.func.proof_shard = attr_proof_shard;
	fn_node->data.func.has_lock_level = attr_has_lock_level;
	fn_node->data.func.lock_level = attr_lock_level;
	fn_node->data.func.linearizable_state = attr_linearizable;
	fn_node->data.func.progress_class = attr_progress_class;
	fn_node->data.func.progress_shards = attr_progress_shards;
	fn_node->data.func.shard_struct_name = attr_shard_struct;
	fn_node->data.func.is_no_blocking = attr_no_blocking;
	fn_node->data.func.is_no_syscall = attr_no_syscall;
	fn_node->data.func.has_bounded_steps = attr_has_bounded_steps;
	fn_node->data.func.bounded_steps = attr_bounded_steps;
	fn_node->data.func.is_certified_binary = attr_certified_binary;
	fn_node->data.func.is_asm_verified = attr_asm_verified;
	fn_node->data.func.asm_verified_arch = attr_asm_arch;
	fn_node->data.func.asm_verified_hex = attr_asm_hex;
	fn_node->data.func.is_kernel = attr_kernel;
	fn_node->data.func.name = func_name;
	fn_node->data.func.ret_type = ret_type;
	fn_node->data.func.args = args_head;
	fn_node->data.func.has_explicit_from = has_explicit_from;
	if (pending_from_count) {
		fn_node->data.func.from_deps = arena_alloc(p->arena, sizeof(AstFromDep) * (size_t)pending_from_count);
		for (int fi = 0; fi < pending_from_count; ++fi) {
			int found = -1, pi = 0;
			for (ASTNode *a = args_head; a; a = a->next, ++pi)
				if (!strcmp(a->data.var_decl.name, pending_from[fi].name)) { found = pi; break; }
			if (found < 0) {
				parser_report_error_code(p, STILL_E_SCOPE, "unknown parameter '%s' in from(...)", pending_from[fi].name);
				return;
			}
			fn_node->data.func.from_deps[fi] = (AstFromDep){ found };
		}
		fn_node->data.func.from_dep_count = pending_from_count;
	}
	if (pending_holds_count) {
		fn_node->data.func.holds_deps = arena_alloc(p->arena, sizeof(AstHoldsDep) * (size_t)pending_holds_count);
		for (int hi = 0; hi < pending_holds_count; ++hi) {
			int dst_i = -1, src_i = -1, pi = 0;
			for (ASTNode *a = args_head; a; a = a->next, ++pi) {
				if (!strcmp(a->data.var_decl.name, pending_holds[hi].dst)) dst_i = pi;
				if (!strcmp(a->data.var_decl.name, pending_holds[hi].src)) src_i = pi;
			}
			if (dst_i < 0 || src_i < 0) {
				parser_report_error_code(p, STILL_E_SCOPE, "unknown parameter in holds(...)");
				return;
			}
			fn_node->data.func.holds_deps[hi] = (AstHoldsDep){ dst_i, src_i };
		}
		fn_node->data.func.holds_dep_count = pending_holds_count;
	}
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
	if (attr_inline && attr_cold) {
		parser_report_error_code(p, STILL_E_TYPE, "@inline and @cold cannot be combined on the same function");
		return;
	}
	if ((attr_inline || attr_cold) && p->reading_interface) {
		parser_report_error_code(p, STILL_E_TYPE, "@inline and @cold cannot be applied to interface method declarations");
		return;
	}
	if ((attr_inline || attr_cold) && (is_spec_fn || is_proof_fn)) {
		parser_report_error_code(p, STILL_E_TYPE, "@inline and @cold cannot be applied to spec or proof functions");
		return;
	}
	if (attr_inline) {
		if (attr_secret) {
			parser_report_error_code(p, STILL_E_TYPE, "@inline cannot be combined with @secret; secret functions must remain isolated (noinline)");
			return;
		}
		if (attr_boundary) {
			parser_report_error_code(p, STILL_E_TYPE, "@inline cannot be combined with @boundary");
			return;
		}
		if (c_abi) {
			parser_report_error_code(p, STILL_E_TYPE, "@inline cannot be combined with @c_abi");
			return;
		}
		if (attr_is_test) {
			parser_report_error_code(p, STILL_E_TYPE, "@inline cannot be applied to @test functions");
			return;
		}
		if (is_drip) {
			parser_report_error_code(p, STILL_E_TYPE, "@inline cannot be applied to coroutines");
			return;
		}
		if (!prefix && !strcmp(func_name, "main")) {
			parser_report_error_code(p, STILL_E_TYPE, "@inline cannot be applied to main");
			return;
		}
	}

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
    if (attr_generic_proof && (!parameters || !value_parameters)) {
        parser_report_error_code(p, STILL_E_TYPE, "@verify_generic requires compile-time value parameters");
        return;
    }
    int is_symbolic_ind_template = (parameters && (is_spec_fn || (is_proof_fn && attr_induction_param)));
    if (parameters && !is_symbolic_ind_template) {
        if (is_drip || attr_is_test) {
            parser_report_error_code(p, STILL_E_TYPE, "explicit generic functions cannot be coroutine or test entry points");
            return;
        }
        fn_node->data.func.type_params = parameters;
        fn_node->data.func.type_param_count = parameter_count;
        fn_node->data.func.requirements = requirements;
        fn_node->data.func.value_parameters = value_parameters;
        fn_node->data.func.verify_generic = attr_generic_proof;
        fn_node->data.func.value_constraints = value_constraints;
        parser_defer_body(p, fn_node);
        PARSER_GROW(p, generic_functions, p->generic_function_count + 1);
        p->generic_functions[p->generic_function_count++] = fn_node;
        p->type_parameters = NULL;
        p->type_parameter_count = 0;
        p->value_parameters = 0;
        return;
    }
    if (is_symbolic_ind_template) {
        fn_node->data.func.type_params = parameters;
        fn_node->data.func.type_param_count = parameter_count;
        fn_node->data.func.requirements = requirements;
        fn_node->data.func.value_parameters = value_parameters;
        fn_node->data.func.value_constraints = value_constraints;
    }

	// Record the signature BEFORE parsing the body so recursive
	// `let x = name(...)` calls inside infer the declared return type.
	// Generic templates (return type is a bare `T`) are excluded: their
	// concrete type only exists per instantiation.
	if (!parameters && PARSER_GROW(p, fn_sigs, p->fn_sig_count + 1) && (ret_type || is_drip)) {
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
	int prev_fn_floor = p->fn_decl_floor;
	p->fn_decl_floor = file_declarations;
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
	else if (is_math_fn && p->cur.type == TOK_ASSIGN) {
		parser_advance(p);
		int saved_vb = p->in_value_block;
		p->in_value_block = 1;
		ASTNode *expr = parser_expr(p);
		p->in_value_block = saved_vb;
		parser_consume(p, TOK_SEMICOLON, "Expected ';' after expression-body math fn");
		ASTNode *ret_n = arena_alloc(p->arena, sizeof(*ret_n));
		ret_n->type = NODE_RETURN;
		ret_n->line = fn_node->line;
		ret_n->data.ret_stmt.expr = expr;
		ASTNode *blk = arena_alloc(p->arena, sizeof(*blk));
		blk->type = NODE_BLOCK;
		blk->line = fn_node->line;
		blk->data.block.stmts = ret_n;
		fn_node->data.func.body = blk;
	} else if (is_math_fn) {
		int saved_vb = p->in_value_block;
		p->in_value_block = 1;
		fn_node->data.func.body = parser_block(p);
		p->in_value_block = saved_vb;
	} else if (is_spec_fn && p->cur.type == TOK_ASSIGN) {
		parser_advance(p);
		const char *src = p->lexer->src;
		size_t start = p->cur.pos, end = start;
		int pd = 0, bd = 0;
		while (!p->had_error && p->cur.type != TOK_EOF) {
			if (p->cur.type == TOK_SEMICOLON && pd == 0 && bd == 0) { end = p->cur.pos; break; }
			if (p->cur.type == TOK_LPAREN) pd++;
			else if (p->cur.type == TOK_RPAREN && pd > 0) pd--;
			else if (p->cur.type == TOK_LBRACKET) bd++;
			else if (p->cur.type == TOK_RBRACKET && bd > 0) bd--;
			parser_advance(p);
		}
		if (end >= start && end <= p->lexer->len) {
			while (start < end && (src[start] == ' ' || src[start] == '\t' || src[start] == '\r' || src[start] == '\n')) start++;
			while (end > start && (src[end - 1] == ' ' || src[end - 1] == '\t' || src[end - 1] == '\r' || src[end - 1] == '\n')) end--;
			char *raw = arena_alloc(p->arena, (end - start) + 1);
			if (end > start) memcpy(raw, src + start, end - start);
			raw[end - start] = '\0';
			fn_node->data.func.spec_body_expr = raw;
		}
		parser_consume(p, TOK_SEMICOLON, "Expected ';' after expression-body spec fn");
	} else fn_node->data.func.body = parser_block(p);
	p->decl_count=file_declarations;
	p->fn_decl_floor = prev_fn_floor;
	if (is_symbolic_ind_template) {
		p->type_parameters = NULL;
		p->type_parameter_count = 0;
		p->value_parameters = 0;
	}
	if (PARSER_GROW(p, decls, p->decl_count + 1)) {
		p->decls[p->decl_count].name=func_name;
		p->decls[p->decl_count++].node=fn_node;
	}
	**tail = fn_node;
	*tail = &fn_node->next;
}
