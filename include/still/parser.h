#ifndef STILL_PARSER_H
#define STILL_PARSER_H
#include "still/ast.h"
#include "still/lexer.h"

typedef struct {
	Lexer *lexer;
	Arena *arena;
	Token cur;
	Token prev;
	int had_error;
	int panic_mode;

	// Scoped Symbol Tracking for Parsing (Simplified)
	struct {
		char *name;
		ASTNode *node;
	} decls[1024];
	int decl_count;
	struct { char *name; Type *type; } aliases[128];
	int alias_count;

	// Function signatures seen so far (name -> declared return type +
	// parameter count). Lets a `let x = f(...)` infer the call's type at
	// parse time; NULL ret entries (void/unknown) fall back to the old
	// behavior. nparams drives method-call receiver injection: inject iff
	// params == explicit args + 1.
	struct {
		char *name;
		Type *ret;
		ASTNode *parameters;
		int nparams;
	} fn_sigs[512];
	int fn_sig_count;

	// Names of `@soa` structs (IDEAS 2.7): indexing a value of such a
	// struct type rewrites member access to per-field array access
	// (ps[i].x -> ps.x[i]), turning AoS-style code into SoA memory layout.
	char *soa_structs[64];
	int soa_count;

	// Declared struct names: `ParseErr { .code = 1 }` in expression position
	// is a struct literal when ParseErr names one of these. Without the
	// registry, `{` after an identifier has no way to know it's not a block.
	// nodes[i] is the NODE_STRUCT_DECL, kept for embedding promotion
	// (IDEAS 3): method lookup falls back through embedded fields.
	char *struct_names[128];
	ASTNode *struct_nodes[128];
	int struct_name_count;

	const char *cur_module;

	struct {
		char *name;
		char *type_param;
		char *type_params[8];
		int type_param_count;
		ASTNode *node;
		Type *instantiations[32]; // for 1-param compat
		Type *instantiations_multi[32][8];
		int inst_count;
	} generic_structs[32];
	int generic_struct_count;

	struct {
		char *struct_name;
		char *type_param;
		char *type_params[8];
		int type_param_count;
		ASTNode *node;
	} generic_impls[32];
	int generic_impl_count;

	struct {
		char *name;
		EnumVariant *variants;
		int variant_count;
		ASTNode *node;
	} enums[64];
	int enum_count;

	ASTNode ***prog_tail;
	int uses_print;
} Parser;

void parser_init(Parser *p, Lexer *l, Arena *a);
ASTNode *parse_program(Parser *p);

#endif
