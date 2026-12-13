#include "internal.h"

static const char *parser_op_method_name(int op);
static Type *parser_operand_struct_type(Parser *p, ASTNode *e);

// --- Operator overloading (IDEAS 1.1) --------------------------------
// Whitelisted operators map to fixed impl method names: `+` -> self_add,
// `-` (binary) -> self_sub, unary `-` -> self_neg, `*` -> self_mul,
// `/` -> self_div, `==`/`!=`/`<`/`<=`/`>`/`>=` -> self_eq/self_ne/
// self_lt/self_le/self_gt/self_ge. No free-form symbols; numeric
// primitives never participate.
static const char *parser_op_method_name(int op) {
	switch (op) {
	case TOK_PLUS: return "self_add";
	case TOK_MINUS: return "self_sub";
	case TOK_STAR: return "self_mul";
	case TOK_SLASH: return "self_div";
	case TOK_PERCENT: return "self_mod";
	case TOK_AMP: return "self_bitand";
	case TOK_PIPE: return "self_bitor";
	case TOK_CARET: return "self_bitxor";
	case TOK_SHL: return "self_shl";
	case TOK_SHR: return "self_shr";
	case TOK_ISEQ: return "self_eq";
	case TOK_NOTEQ: return "self_ne";
	case TOK_LANGLE: return "self_lt";
	case TOK_LEQ: return "self_le";
	case TOK_RANGLE: return "self_gt";
	case TOK_REQ: return "self_ge";
	default: return NULL;
	}
}

// The struct type of an expression operand, or NULL. Bare var refs and
// member accesses resolve through the decl table; single-letter names are
// generic parameters ("T"), never operator-overload receivers.
static Type *parser_operand_struct_type(Parser *p, ASTNode *e) {
	if (!e)
		return NULL;
	Type *t = e->data_type;
	if (!t && e->type == NODE_VAR_REF) {
		ASTNode *decl = parser_find_decl(p, e->data.var_ref.name);
		if (decl && decl->data_type)
			t = decl->data_type;
	}
	if (!t) {
		t = parser_deduce_node_type(p, e);
	}
	if (!t || t->kind != TYPE_STRUCT || !t->name || strlen(t->name) <= 1)
		return NULL;
	return t;
}

ASTNode *parser_try_unary_op_overload(Parser *p, int op, ASTNode *operand) {
	const char *method = NULL;
	if (op == TOK_MINUS) method = "self_neg";
	else if (op == TOK_TILDE) method = "self_bitnot";
	else if (op == TOK_BANG) method = "self_not";
	if (!method) return NULL;
	Type *ot = parser_operand_struct_type(p, operand);
	if (!ot) return NULL;
	char mangled[256];
	snprintf(mangled, sizeof(mangled), "%s__%s", ot->name, method);
	if (!parser_fn_sig_known(p, mangled)) return NULL;
	ASTNode *call = arena_alloc(p->arena, sizeof(ASTNode));
	call->type = NODE_CALL;
	call->line = operand->line;
	call->module_name = p->cur_module;
	ASTNode *callee = arena_alloc(p->arena, sizeof(ASTNode));
	callee->type = NODE_VAR_REF;
	callee->data.var_ref.name = arena_strdup(p->arena, mangled);
	call->data.call.callee = callee;
	operand->next = NULL;
	call->data.call.args = operand;
	for (int k = p->fn_sig_count - 1; k >= 0; k--) {
		if (strcmp(p->fn_sigs[k].name, mangled) == 0) {
			call->data_type = p->fn_sigs[k].ret;
			break;
		}
	}
	if (!call->data_type) {
		call->data_type = (op == TOK_BANG) ? parser_bool_result_type(p) : ot;
	}
	return call;
}

// If either operand is a struct providing the whitelisted operator method,
// rewrite `l OP r` into a direct call of that method. Returns the call node
// or NULL to keep the ordinary binop.
ASTNode *parser_try_op_overload(Parser *p, int op, ASTNode *lhs,
								ASTNode *rhs) {
	const char *method = parser_op_method_name(op);
	if (!method)
		return NULL;

	// LHS receiver first (`v1 + v2` calls Vec2__self_add(v1, v2)); a bare
	// scalar on the left with an overloaded right (`2 * v`) falls back to
	// the right side's method -- the method still takes both operands.
	Type *lt = parser_operand_struct_type(p, lhs);
	Type *rt = rhs ? parser_operand_struct_type(p, rhs) : NULL;
	Type *recv = lt ? lt : rt;
	if (!recv)
		return NULL;
	// Both overloaded but different structs: ambiguity is the user's to
	// resolve by defining exactly one; prefer LHS when both match.
	char mangled[256];
	snprintf(mangled, sizeof(mangled), "%s__%s", recv->name, method);
	if (!parser_fn_sig_known(p, mangled)) {
		if (op == TOK_PERCENT) {
			snprintf(mangled, sizeof(mangled), "%s__self_rem", recv->name);
		}
		if (!parser_fn_sig_known(p, mangled)) {
			if (!lt && rt) {
				snprintf(mangled, sizeof(mangled), "%s__%s", rt->name,
						 method);
				if (!parser_fn_sig_known(p, mangled) && op == TOK_PERCENT) {
					snprintf(mangled, sizeof(mangled), "%s__self_rem", rt->name);
				}
				if (!parser_fn_sig_known(p, mangled))
					return NULL;
			} else {
				return NULL;
			}
		}
	}

	// Build `Struct__method(lhs, rhs)` as an ordinary call node.
	ASTNode *call = arena_alloc(p->arena, sizeof(ASTNode));
	call->type = NODE_CALL;
	call->line = lhs->line;
	call->module_name = p->cur_module;
	ASTNode *callee = arena_alloc(p->arena, sizeof(ASTNode));
	callee->type = NODE_VAR_REF;
	callee->data.var_ref.name = arena_strdup(p->arena, mangled);
	call->data.call.callee = callee;
	lhs->next = rhs;
	rhs->next = NULL;
	call->data.call.args = lhs;
	// Result type: comparisons yield bool; others come from the sig.
	for (int k = p->fn_sig_count - 1; k >= 0; k--) {
		if (strcmp(p->fn_sigs[k].name, mangled) == 0) {
			if (p->fn_sigs[k].ret &&
				p->fn_sigs[k].ret->kind == TYPE_STRUCT &&
				p->fn_sigs[k].ret->name &&
				strlen(p->fn_sigs[k].ret->name) == 1) {
				// Generic template: leave untyped for codegen inference.
				return call;
			}
			call->data_type = p->fn_sigs[k].ret;
			break;
		}
	}
	if (!call->data_type)
		call->data_type =
			(op == TOK_ISEQ || op == TOK_NOTEQ || op == TOK_LANGLE ||
			 op == TOK_LEQ || op == TOK_RANGLE || op == TOK_REQ)
				? parser_bool_result_type(p)
				: recv;
	return call;
}
