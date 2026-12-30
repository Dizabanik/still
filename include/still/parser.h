#ifndef STILL_PARSER_H
#define STILL_PARSER_H
#include "still/ast.h"
#include "still/lexer.h"

typedef struct { char *name; ASTNode *node; } ParserDeclaration;
typedef struct { char *name; Type *type; } ParserAlias;
typedef struct {
    char *name; Type *ret; ASTNode *parameters; ASTNode *declaration; int nparams;
} ParserSignature;
typedef struct {
    char *name;
    Type *arguments[8];
    int impls_seen;
} ParserStructInstance;
typedef struct {
    char *name, *type_param, *type_params[8]; int type_param_count;
    ASTNode *node;
    ParserStructInstance *instances;
    int inst_count, instances_capacity;
} ParserGenericStruct;
typedef struct {
    char *struct_name, *type_param, *type_params[8]; int type_param_count; ASTNode *node;
} ParserGenericImpl;
typedef struct {
    ASTNode *template;
    ASTNode *function;
    Type **arguments;
    uint32_t erased_fn_params_mask;
    uint32_t lambda_param_mask;
    int lambda_param_kinds[32];
} ParserFunctionInstance;

typedef struct ParserLambdaCapture {
    const char *name;
    const char *field_name;
    LambdaCaptureKind kind;
    Type *type;
    int is_mutable_val;
} ParserLambdaCapture;

typedef struct ParserLambdaSubst {
    const char *param_name;
    const char *struct_name;
    const char *call_fn;
    int req_kind;
    int actual_kind;
} ParserLambdaSubst;

typedef struct ParserLambdaScope {
    struct ParserLambdaScope *prev;
    int decl_floor;
    int is_mutable;
    int is_once;
    int lambda_kind;
    const char *self_name;
    const char *struct_name;
    ParserLambdaCapture *captures;
    int capture_count;
    int capture_cap;
    Type *ret_types[16];
    int ret_type_count;
    int has_void_return;
} ParserLambdaScope;
typedef struct {
    char *name;
    Type *arguments[8];
} ParserEnumInstance;
typedef struct {
    char *name, *type_param, *type_params[8]; int type_param_count;
    EnumVariant *variants; int variant_count;
    ASTNode *node;
    ParserEnumInstance *instances;
    int inst_count, instances_capacity;
} ParserGenericEnum;
typedef struct { char *name; EnumVariant *variants; int variant_count; ASTNode *node; } ParserEnum;
typedef struct {
    char *name;
    ASTNode *members;
    const char *module;
    int is_pub;
} ParserInterface;

typedef struct {
    const char *owner, *module, *local, *member;
    int opens_module;
} ParserImport;

typedef struct Parser {
	Lexer *lexer;
	Arena *arena;
	Token cur;
	Token prev;
	int had_error;
	int panic_mode;

	// Scoped Symbol Tracking for Parsing (Simplified)
    ParserDeclaration *decls; int decl_count, decls_capacity;
    ParserAlias *aliases; int alias_count, aliases_capacity;
    ParserSignature *fn_sigs; int fn_sig_count, fn_sigs_capacity;
    ParserDeclaration *associated_constants; int associated_constant_count, associated_constants_capacity;

	// Names of `@soa` structs (IDEAS 2.7): indexing a value of such a
	// struct type rewrites member access to per-field array access
	// (ps[i].x -> ps.x[i]), turning AoS-style code into SoA memory layout.
	char **soa_structs; int soa_structs_capacity;
	int soa_count;

	// Declared struct names: `ParseErr { .code = 1 }` in expression position
	// is a struct literal when ParseErr names one of these. Without the
	// registry, `{` after an identifier has no way to know it's not a block.
	// nodes[i] is the NODE_STRUCT_DECL, kept for embedding promotion
	// (IDEAS 3): method lookup falls back through embedded fields.
	char **struct_names; int struct_names_capacity;
	ASTNode **struct_nodes; int struct_nodes_capacity;
	int struct_name_count;

	const char *cur_module;
    ParserImport *imports; int imports_count, imports_capacity;

    ParserGenericStruct *generic_structs; int generic_struct_count, generic_structs_capacity;
    ParserGenericEnum *generic_enums; int generic_enum_count, generic_enums_capacity;
    ParserGenericImpl *generic_impls; int generic_impl_count, generic_impls_capacity;
    ParserEnum *enums; int enum_count, enums_capacity;
    int declarations_only;
    char **type_parameters;
    Type **type_bindings;
    int type_parameter_count;
    unsigned value_parameters;
    const char *generic_self;
    char *concrete_self;
    unsigned specialization_depth, impl_requests;
    ParserInterface *interfaces;
    int interface_count, interfaces_capacity;
    ASTNode **checked_impls;
    int checked_impl_count, checked_impls_capacity;
    ASTNode **generic_functions;
    int generic_function_count, generic_functions_capacity;
    ParserFunctionInstance *function_instances;
    int function_instance_count, function_instances_capacity;
    struct ParserInterfaceTypeUse *interface_type_uses;
    int reading_interface;
    ASTNode *active_impl;

	ASTNode *program;
	ASTNode ***prog_tail;
	int uses_print;
	int uses_torch;
	struct { char *alias; char *full_path; } torch_aliases[32];
	int torch_alias_count;
	char **model_names; int model_names_capacity;
	int model_count;
	Type *bool_type;
	int lambda_counter;
	ParserLambdaScope *active_lambda;
	ASTNode **pending_lambda_decls;
	int pending_lambda_count, pending_lambda_decls_capacity;
	int in_lambda_var_decl_rhs;
	int fn_decl_floor;
	int in_value_block;
	int recursion_depth;
	ParserLambdaSubst *active_lambda_substs;
	int active_lambda_subst_count;
} Parser;

int wky_parser_reserve(Parser *p, void **data, int *capacity, int need, size_t element_size);
#define PARSER_GROW(p, field, need) wky_parser_reserve((p), (void **)&(p)->field, &(p)->field##_capacity, (need), sizeof(*(p)->field))
#define PARSER_STRUCTS(p) (PARSER_GROW(p, struct_names, (p)->struct_name_count + 1) && PARSER_GROW(p, struct_nodes, (p)->struct_name_count + 1))

void parser_init(Parser *p, Lexer *l, Arena *a);
ASTNode *parse_program(Parser *p);
ASTNode *parser_generic_proof_function(Parser *p, const ASTNode *function);

#endif
