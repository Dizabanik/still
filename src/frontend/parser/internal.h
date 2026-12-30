#ifndef STILL_PARSER_INTERNAL_H
#define STILL_PARSER_INTERNAL_H

#include "still/parser.h"
#include "still/members.h"
#include "still/diagnostics.h"
#include "timbr.h"
#include <errno.h>
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// Private parser interface. Only cross-module operations belong here.
typedef struct ParserBody {
    Lexer lexer;
    Token current, previous;
    const char *module;
    char **parameters;
    Type **concretes;
    const char *generic_struct;
    char *instance_struct;
    int parameter_count;
    unsigned value_parameters, specialization_depth;
    struct { const char *param_name; const char *target_fn_name; } fn_substs[8];
    int fn_subst_count;
    ParserLambdaSubst lambda_substs[8];
    int lambda_subst_count;
} ParserBody;
int parser_generic_parameters(Parser *, char **names, unsigned *values, const char *arity_error);
Type *parser_value_argument(Parser *);
ValueExpr *parser_value_expression(Parser *);
int parser_value_evaluate(Parser *, const ValueExpr *, uint64_t *);
long parser_value_size(Parser *, const ValueExpr *);
ValueConstraint *parser_value_constraint(Parser *);
int parser_evaluate_value_constraint(Parser *, const ValueConstraint *, int *);
void parser_validate_value_constraints(Parser *, const ValueConstraint *, int);
int parser_check_value_constraints(Parser *, const ValueConstraint *, const char *instance);
const char *parser_specialize_contract(Parser *, const char *);
int parser_is_value_parameter(Parser *, const char *);
int parser_generic_arguments(Parser *, Type **arguments, const char *arity_error);
void parser_read_impl_members(Parser *p, char *name, ASTNode ***tail);
int parser_keyword(Parser *p, const char *word);
void parser_interface(Parser *p, int is_pub);
TypeRequirement *parser_type_requirements(Parser *p, char **parameters, int count, ValueConstraint **values);
void parser_impl_contract(Parser *p, ASTNode *block);
char *parser_capture_attr_expr(Parser *p);
unsigned parser_parse_effects_mask_ex(const char *raw, const char **bad_tok_out, size_t *bad_len_out);
char *parser_capture_bare_clause(Parser *p, int stop_at_semi, int (*is_clause_kw)(const char *));
const char *parser_conjoin_expr(Arena *arena, const char *prev, const char *next);
int parser_effective_parameter_mode(const ASTNode *param, const Type *type);
int parser_requirements_include(TypeRequirement *all, TypeRequirement *required);
int parser_requirements_apply(Parser *p, TypeRequirement *requirements, Type **arguments);
int parser_requirements_apply_fn(Parser *p, TypeRequirement *requirements, Type **arguments, ASTNode *function);
void parser_validate_requirements(Parser *p, TypeRequirement *requirements, const char *module);
void parser_specialize_call(Parser *p, ASTNode *call);
int parser_interface_call(Parser *p, ASTNode *call, ASTNode *callee, ASTNode *args);
void parser_validate_generic_functions(Parser *p);
ASTNode *parser_instantiate_function(Parser *p, ASTNode *function, Type **bindings);
Type *parser_specialize_type(Parser *p, Type *type);
Type **parser_type_arguments(Parser *p, Type *type, const char *template, int count);
char *parser_instance_name(Parser *p, const char *name, Type **types, int count);

Type *parser_associated_type(Parser *p, Type *receiver, const char *member);
void parser_validate_interfaces(Parser *p);
void parser_note_interface_type(Parser *p, Type *type);
void parser_defer_body(Parser *p, ASTNode *function);
void *parser_save_input(Parser *p);
ASTNode *parser_read_field_default(Parser *p, void *saved);
void parser_materialize_body(Parser *p, ASTNode *function);
void parser_materialize_program(Parser *p, ASTNode *program);
void parser_validate_declarations(Parser *p, ASTNode *program);
void parser_report_error(Parser *p, const char *fmt, ...);
void parser_report_error_code(Parser *p, int code, const char *fmt, ...);
void parser_report_declaration_style_error(Parser *p);
void parser_synchronize(Parser *p);
int parser_is_likely_cast(Parser *p);
Type *parser_apply_type(Parser *p, char *name, Type **arguments, int count);
int parser_type_parameter_index(Parser *p, const char *name);
Type *parser_type_binding(Parser *p, const char *name);
int parser_peek_projection(Parser *p);
void parser_merge_specialization(Parser *p, const char *name);
void parser_require_lifecycle(Parser *p, const char *name);
void parser_require_impls(Parser *p, const char *name);
Type *parser_iter_item_type(Parser *p, Type *t, int *needs_dot_iter);
int parser_struct_has_method(Parser *p, const char *struct_name, const char *method_name, int nparams);
void parser_replay_impl(Parser *p, ASTNode *template, const char *generic_name, char *instance, Type **arguments);
int parser_is_enum_name(Parser *p, const char *name);
int parser_is_generic_enum_name(Parser *p, const char *name);
EnumVariant *parser_find_enum_variant_in_parser(Parser *p, const char *enum_name, const char *variant_name);
const char *parser_find_enum_name_by_variant(Parser *p, const char *variant_name);
Type *parser_type(Parser *p);
void parser_consume_type_end(Parser *p);
int parser_parse_simd_type_name(const char *name, TypeKind *elem_out, long *lanes_out,
                                int *is_native_out, int *is_mask_out);
Type *parser_simd_make_type(Parser *p, TypeKind elem, long lanes, int is_native, int is_mask);
Type *parser_bool_result_type(Parser *p);
ASTNode *parser_try_unary_op_overload(Parser *p, int op, ASTNode *operand);
ASTNode *parser_try_op_overload(Parser *p, int op, ASTNode *lhs,
								ASTNode *rhs);
Type *parser_unify_types(Parser *p, Type *a, Type *b);
ASTNode *parser_unary(Parser *p);
int parser_is_soa_struct_var(Parser *p, const char *name);
Type *parser_find_field_type(Parser *p, Type *struct_t, const char *field);
Type *parser_find_struct_type_by_name(Parser *p, const char *name);
void parser_pack_format_args(Parser *p, ASTNode *call);
Type *parser_get_or_create_tuple_type(Parser *p, Type **types, int count);
Type *parser_get_or_create_range_type(Parser *p);
Type *parser_clone_and_subst_type(Arena *arena, Type *src, int param_count,
								   char **params, Type **concretes,
								   const char *gen_struct,
								   const char *inst_struct);
int parser_fn_sig_known(Parser *p, const char *name);
WkyMemberPath parser_promoted_method_path(Parser *p, const char *outer, const char *method);
char *parser_qualified_name(Parser *p, const char *left, const char *separator, const char *right);
void parser_register_impl_member(Parser *p, ASTNode *member);
ASTNode *parser_associated_constant(Parser *p, const char *name);
int parser_peek_is_struct_literal(Parser *p);
ASTNode *parser_struct_literal(Parser *p);
ASTNode *parser_primary(Parser *p);
Type *parser_deduce_node_type(Parser *p, ASTNode *n);
int parser_select_signature(Parser *p, const char *name, ASTNode *arguments, const char *module);
Type *parser_call_return_type(Parser *p,int signature,ASTNode *arguments);
void parser_desugar_print_call(Parser *p, ASTNode *call, ASTNode *head, int is_println);
ASTNode *parser_postfix(Parser *p);
ASTNode *parser_expr(Parser *p);
ASTNode *parser_block(Parser *p);
void parser_register_dependencies(Parser *p, ASTNode *expr,
								  ASTNode *orbit_node);
ASTNode *parser_grind(Parser *p);
ASTNode *parser_destructuring_let(Parser *p);
int parser_is_c_style_declaration(Parser *p);
void parser_const_decl(Parser *p, ASTNode ***tail, const char *prefix,
							 int is_pub);
ASTNode *parser_statement(Parser *p);
ASTNode *parser_match(Parser *p);
ASTNode *parser_var_or_expr_no_semi(Parser *p);
ASTNode *parser_expr_stmt_tail(Parser *p, ASTNode *expr,
									 int need_semi);
void parser_function(Parser *p, ASTNode ***tail, char *prefix, int is_pub);
void parser_enum(Parser *p, ASTNode ***tail);

// Token and registry helpers stay inline on the parser hot path.
static inline bool parser_mark_error(Parser *p) {
	if (p->panic_mode)
		return false;
	p->panic_mode = 1;
	p->had_error = 1;
	return true;
}

static inline void parser_advance(Parser *p) {
	p->prev = p->cur;
	p->cur = lexer_next(p->lexer);
	if (p->cur.filename)
		p->cur_module = p->cur.filename;
	if (p->cur.type == TOK_ERROR)
		parser_mark_error(p);
}

static inline void parser_consume(Parser *p, TokenType t, const char *err) {
	if (p->cur.type == t)
		parser_advance(p);
	else
		parser_report_error(p, err);
}

static inline ASTNode *parser_find_decl(Parser *p, const char *name) {
	for (int i = p->decl_count - 1; i >= 0; i--) {
		if (strcmp(p->decls[i].name, name) == 0)
			return p->decls[i].node;
	}
	return NULL;
}

static inline int parser_is_type_token(TokenType t) {
	return (t >= TOK_VOID && t <= TOK_F64) || t == TOK_IDENTIFIER ||
		   t == TOK_LBRACKET; // [N]T arrays and []T slices
}

static inline int parser_starts_mut_view_type(Parser *p) {
	if (p->cur.type != TOK_MUT) return 0;
	Token nx = lexer_peek(p->lexer);
	return nx.type == TOK_LBRACKET || nx.type == TOK_STR ||
	       (nx.type == TOK_IDENTIFIER &&
	        (!strcmp(nx.text, "ref") || !strcmp(nx.text, "stride")));
}

static inline int parser_is_ident_like(TokenType t) {
	return t == TOK_IDENTIFIER || t == TOK_DROP ||
		   t == TOK_PRESS || t == TOK_FILTER || t == TOK_BREW ||
		   t == TOK_SIP || t == TOK_ALIAS;
}

static inline int parser_next_attr(Parser *p, int *in_attr_list) {
	if (*in_attr_list) {
		if (p->cur.type == TOK_COMMA) {
			parser_advance(p);
			if (p->cur.type != TOK_IDENTIFIER && !parser_is_ident_like(p->cur.type)) {
				parser_report_error(p, "Expected attribute name after ','");
				*in_attr_list = 0;
				return 0;
			}
			return 1;
		}
		*in_attr_list = 0;
	}
	if (p->cur.type == TOK_ATTRIBUTE) {
		*in_attr_list = 1;
		return 1;
	}
	return 0;
}

ASTNode *parser_variables_statement(Parser *p, int stmt_line, int is_c_style_decl);

ASTNode *parser_if_statement(Parser *p);

ASTNode *parser_while_statement(Parser *p);

ASTNode *parser_for_statement(Parser *p);

ASTNode *parser_switch_statement(Parser *p);

ASTNode *parser_batch_statement(Parser *p);

ASTNode *parser_field_access(Parser *p, ASTNode *node);

/* PyTorch syntax helpers (src/frontend/parser/torch_parse.c). */
int parser_is_torch_alias(Parser *p, const char *name, const char **full_out);
ASTNode *parser_torch_import(Parser *p);
void parser_module_import(Parser *p, int selective);
void parser_bind_file_import(Parser *p, const char *owner, const char *path);
const char *parser_import_reference(Parser *p, Token *token, Lexer *lexer, int report);
void parser_check_unqualified_import(Parser *p, const char *name);
ASTNode *parser_torch_default(Parser *p);
void parser_model_decl(Parser *p, ASTNode ***tail, int is_pub);
ASTNode *parser_ein_stmt(Parser *p);
ASTNode *parser_step_block_body(Parser *p);
ASTNode *parser_infer_stmt(Parser *p);
ASTNode *parser_hook_stmt(Parser *p);
ASTNode *parser_find_model_decl(Parser *p, const char *name);
ASTNode *parser_model_find_field(Parser *p, const char *model_name, const char *field_name);
int parser_model_has_method(Parser *p, const char *model_name, const char *method_name, const char **owner_out);
Type *parser_tensor_type(Parser *p);
int parser_is_tensor_type_decl(Parser *p);
int parser_is_model_name(Parser *p, const char *name);
Type *parser_torch_make_type(Parser *p, TypeKind kind, const char *name);

/* Lambda helpers (src/frontend/parser/lambdas.c). */
int parser_looks_like_lambda(Parser *p);
ASTNode *parser_lambda(Parser *p);
Type *parser_parse_box_lambda_type(Parser *p, int has_effects, unsigned effect_mask);
int parser_parse_lambda_bound(Parser *p, TypeRequirement *req, int has_effects, unsigned effect_mask);
int parser_is_lambda_struct_name(Parser *p, const char *name, ASTNode **decl_out);
ASTNode *parser_try_rewrite_lambda_capture_ref(Parser *p, const char *name, int line);
void parser_note_lambda_return(Parser *p, Type *t, int is_void);
ASTNode *parser_try_rewrite_lambda_call(Parser *p, ASTNode *callee, ASTNode *args, int line);
void parser_flush_pending_lambdas(Parser *p);
ASTNode *parser_lambda_struct_decl(Parser *p, const char *name);
int parser_lambda_satisfies_bound(Parser *p, Type *actual, TypeRequirement *required,
                                  Type **bindings, ASTNode *function);
int parser_lambda_infer_from_bound(Parser *p, ASTNode *function, Type *actual,
                                   TypeRequirement *req, Type **bindings);
int parser_lambda_check_capture_mut(Parser *p, ASTNode *target);
const char *parser_make_lambda_bound_wrapper(Parser *p, ASTNode *lsd, int req_kind,
                                             int has_eff, unsigned eff_mask);
ASTNode *parser_make_fn_lambda_wrapper(Parser *p, const char *fn_name, int req_kind,
                                       int has_eff, unsigned eff_mask, int line);

#endif
