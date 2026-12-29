#ifndef STILL_AST_H
#define STILL_AST_H

#include "still/arena.h"
#include <stdint.h>

// --- TYPES ---
typedef enum {
	TYPE_VOID,
	TYPE_BOOL,
	TYPE_CHAR,
	TYPE_I8,
	TYPE_I16,
	TYPE_I32,
	TYPE_I64,
	TYPE_U8,
	TYPE_U16,
	TYPE_U32,
	TYPE_U64,
	TYPE_I128,
	TYPE_U128,
	TYPE_F16,
	TYPE_BF16,
	TYPE_F32,
	TYPE_F64,
	TYPE_ARRAY,
	TYPE_HANDLE,
	TYPE_STRUCT,
	TYPE_ALIAS,
	TYPE_PTR,
	TYPE_AMP,
	TYPE_SLICE,
	TYPE_STRIDE,
	TYPE_CHAN,
	TYPE_ENUM,
	TYPE_OWNER,
	TYPE_REF,
	TYPE_ARENA,
	TYPE_OPTION,
	TYPE_RESULT,
	TYPE_RESOURCE,
	TYPE_INTERFACE_BOX,
	TYPE_INTERFACE_VIEW,
	TYPE_CALLBACK,
	TYPE_BOX_LAMBDA,
	TYPE_VEC,
	TYPE_HEAP,
	TYPE_SHARED,
	TYPE_ATOMIC_SHARED,
	TYPE_ATOMIC,
	TYPE_SEQ,
	TYPE_SIMD,
	TYPE_SIMD_MASK,
	TYPE_TENSOR,
	TYPE_NN_MODULE,
	TYPE_OPTIM,
	TYPE_DATALOADER,
	TYPE_LR_SCHEDULER,
	TYPE_GRAD_SCALER
} TypeKind;

typedef enum {
    VALUE_LITERAL, VALUE_PARAMETER, VALUE_ASSOCIATED, VALUE_ALIGNOF,
    VALUE_ADD, VALUE_SUB, VALUE_MUL, VALUE_DIV, VALUE_REM
} ValueExprKind;

typedef struct ValueExpr {
    ValueExprKind kind;
    uint64_t value;
    const char *key;
    const char *qualifier, *member;
    struct Type *type;
    struct ValueExpr *left, *right;
} ValueExpr;

typedef struct ValueConstraint {
    ValueExpr *left, *right;
    const char *operator;
    const char *file;
    int line;
    struct ValueConstraint *next;
} ValueConstraint;

typedef struct Type {
	TypeKind kind;
	int borrowed; // compiler-checked, non-escaping pointer to one live value
	int origin_access; // 0 = unspecified (silent read-only), 2 = mut
	int is_secret;     // 1 when wrapped in Secret<T>
	int is_text;       // str spelling of a byte view, for UTF-8 slicing
	int is_range;      // range spelling of a reusable pair of bounds
	int is_signed; // 1 for signed integer/float (i8/16/32/64, f32/f64),
				   // 0 for unsigned integer (u8/16/32/64), bool, char, void,
				   // and any other kind. Conservatively defaults to 0.
	struct Type *inner; // For set<T>, T* or [N]T; the element type of []T
	struct Type *error; // Error payload of result<T, E>
	char *name;			// For struct/alias/enum names
	long array_len;		// For [N]T fixed-size arrays or SIMD lane count
	int is_native_simd; // 1 for `xN` / `maskN` native target-width vectors
	ValueExpr *value_expr;   // Symbolic size or compile-time value argument
	int is_const_param;     // 1 when this Type carries a compile-time value argument
	uint64_t const_val;     // Concrete generic value
	int is_math_int;        // 1 for `math_int` specification integer
	const char *refinement_name; // e.g. "Price" for `type Price = u64 where it > 0;`
	struct Type **arguments; // unresolved arguments of a generic struct application
	int argument_count;
	int has_effect_bound;
	unsigned effect_bound;
	int fn_param_modes[16];
	int lambda_kind; /* 0 = read, 1 = mut, 2 = once (for TYPE_BOX_LAMBDA) */
	/* PyTorch tensor shape metadata (optional; checked statically when present). */
	int has_tensor_shape;
	int shape_rank;
	int64_t shape_dims[8];       /* >= 0 concrete dim, -1 symbolic/dynamic */
	const char *shape_syms[8];   /* symbolic axis name (e.g., "B") or NULL */
	const char *shape_tuple_var; /* tuple shape variable name (e.g., "s" in tensor[s]) */
} Type;

typedef struct TypeRequirement {
    const char *interface_name;
    int parameter;
    int is_fn_bound;
    int is_lambda_bound;
    int lambda_kind; /* 0 = read, 1 = mut, 2 = once */
    int lambda_has_effects;
    unsigned lambda_effect_mask;
    Type *fn_ret;
    Type *fn_params[16];
    int fn_param_modes[16];
    int fn_param_count;
    struct TypeRequirement *next;
} TypeRequirement;

typedef enum {
    LAMBDA_CAP_COPY = 0,
    LAMBDA_CAP_REF  = 1,
    LAMBDA_CAP_MUT  = 2,
    LAMBDA_CAP_TAKE = 3,
    LAMBDA_CAP_INIT = 4
} LambdaCaptureKind;

typedef struct LambdaCapture {
    char *name;
    LambdaCaptureKind kind;
    struct ASTNode *init_expr;
    Type *type;
    struct LambdaCapture *next;
} LambdaCapture;

typedef struct AstFromDep {
	int param_index;
} AstFromDep;

typedef struct AstHoldsDep {
	int dst_param;
	int src_param;
} AstHoldsDep;

typedef struct EnumVariant {
	char *name;
	int tag;
	Type *payload_types[16];
	char *payload_names[16];
	int payload_count;
	int is_from;
	struct EnumVariant *next;
} EnumVariant;

typedef struct StructInitItem {
	char *field_name; // NULL if positional
	int is_shorthand; // bare identifier; positional when contextualized as an array
	struct ASTNode *value;
	// `..base` spread: copy remaining fields from this expression. The
	// item carrying it is ignored as a value source.
	struct ASTNode *spread_from;
	int is_sequence_spread;
	struct StructInitItem *next;
} StructInitItem;

enum {
    WKY_ITER_PLAIN,
    WKY_ITER_ENUMERATE,
    WKY_ITER_ZIP,
    WKY_ITER_ZIP_SHORTEST,
    WKY_ITER_CHUNKS,
    WKY_ITER_WINDOWS,
    WKY_ITER_STEPPED_RANGE,
    WKY_ITER_ZIP_PAIR,
};

// --- NODES ---
typedef enum {
	NODE_PROGRAM,
	NODE_FUNC_DECL,
	NODE_STRUCT_DECL,
	NODE_ENUM_DECL,
	NODE_IMPL_BLOCK,
	NODE_BLOCK,
	NODE_VAR_DECL,
	NODE_CONST_DECL,
	NODE_ASSIGN,
	NODE_RETURN,
	NODE_BINARY_OP,
	NODE_TERNARY,
	NODE_LITERAL,
	NODE_STRING_LIT,
	NODE_VAR_REF,
	NODE_MEMBER_ACCESS,
	NODE_INDEX,
	NODE_CALL,
	NODE_BREW,
	NODE_SIP,
	NODE_DRIP,
	NODE_DROP,
	NODE_IF,
	NODE_WHILE,
	NODE_FOR,
	NODE_BREAK,
	NODE_CONTINUE,
	NODE_SWITCH,
	NODE_CASE,
	NODE_BATCH,
	NODE_DEFER,
	NODE_FILTER,
	NODE_PRESS,
	NODE_ALIAS,
	NODE_EXTERN_FN,
	NODE_ASM,
	NODE_UNCHECKED_BLOCK,
	NODE_UNSAFE_BLOCK,
	NODE_STABLE,
	NODE_SEND,
	NODE_RECV,
	NODE_SELECT,
	NODE_SIZEOF,
	NODE_CAST,
	NODE_IMPORT,
	NODE_MATCH,
	NODE_MATCH_ARM,
	NODE_RANGE,
	NODE_SLICE_INDEX,
	NODE_FROM_END,
	NODE_SLICE_SPLIT,
	NODE_ELSE_UNWRAP,

	// --- Internal / Lowering ---
	NODE_STRUCT_LITERAL,
	NODE_DEREF,
	NODE_AMP,
	NODE_ERRDEFER,
	NODE_WITH_MUT,
	NODE_TASKS,
	NODE_GO,
	NODE_LOCK,
	NODE_SIMD_SHUFFLE,
	NODE_FOR_SIMD,
	NODE_TORCH_DEFAULT,
	NODE_MODEL_DECL,
	NODE_EIN,
	NODE_INFER,
	NODE_STEP_BLOCK,
	NODE_FOR_DATA,
	NODE_MODEL_LIST_COMP,
	NODE_HOOK_STMT,
	NODE_LAMBDA
} NodeType;

typedef struct ASTNode ASTNode;

typedef struct Dependency {
	struct ASTNode *dependent_node;
	struct ASTNode *logic_expr;
	struct Dependency *next;
} Dependency;

struct ASTNode {
	NodeType type;
	Type *data_type;
	Dependency *dependents;
	int line; // source line, stamped by the parser where it matters
	int column, span_length;
			  // (diagnostics: traps, runtime errors)
	// Call-site named-argument label (`f(x: 1)`) and access mode (`mut`/`take`/`out`).
	// Live OUTSIDE the data union to avoid aliasing var_decl/literal fields.
	char *arg_label;
	int has_arg_label;
	int arg_mode; // 0 = silent read/copy, 2 = mut, 3 = take, 4 = out
	int is_pub;
	int is_embedded;
	int is_proof_only;
	int uses_torch;
	size_t declaration_offset;
	const char *module_name;

	union {
		struct { ASTNode *reference, *body, *otherwise, *binding; int optional; } stable;
		struct {
			ASTNode *stmts;
			ASTNode *tail_expr;
		} block;
		struct {
			char *name;
			ASTNode *args;
			ASTNode *body;
			Type *ret_type;
			int is_pure;
			int is_unsafe;
			int is_drip;
			int is_test;   // @test attribute
			int is_ignored; // @ignore
			int is_noalloc;
			int is_nocapture;
			int is_inline;
			int is_cold;
			unsigned fp_permissions; // 1 contraction, 2 reassociation, 4 finite-only
			const char *target_feature; // @target("avx2"|"avx512f"|"neon"|"sse4.2")
			void *body_tokens; // declaration pass: saved parser input for lazy generic bodies
            char **type_params;
            TypeRequirement *requirements;
            ValueConstraint *value_constraints;
            unsigned value_parameters;
            int verify_generic;
            int type_param_count;
			int has_receiver;
			int is_constructor, is_destructor;
			int is_c_abi;
			int storage_effect; // 0 unknown, 1 preserves allocations, 2 may invalidate
			AstFromDep *from_deps;
			int from_dep_count;
			int has_explicit_from;
			AstHoldsDep *holds_deps;
			int holds_dep_count;
			/* Phase 1: @boundary Assurance Tuple & formal contract clauses */
			int is_boundary;
			int is_draft;
			int is_total;
			int is_partial;
			int is_deterministic;
			int is_nondeterministic;
			int is_no_abort;
			int is_fallible_alloc;
			int is_abort_on_oom;
			int is_strong_fault_rollback;
			int has_space_bounds;
			unsigned long long space_c1, space_c2, space_c0;
			int has_explicit_effects;
			unsigned effect_mask;
			const char *experiment_expires; /* "YYYY-MM-DD" or NULL */
			const char *requires_expr;
			const char *ensures_expr;
			const char *ensures_ok_expr;
			const char *ensures_err_expr;
			const char *inv_expr;
			const char *decreases_expr;
			const char *spec_body_expr;
			/* Phase 2: Genesis uniqueness, CT secret, and post-O3 stack ceiling */
			const char *unique_mod_expr;
			int is_secret;
			unsigned long long max_stack_bytes;
			int is_lemma;
			int is_spec_fn;
			int is_proof_fn;
			int is_math_fn;
			int is_pipeline_fused;
			const char *induction_param;
			int has_lemma_version;
			unsigned lemma_ver_major, lemma_ver_minor, lemma_ver_patch;
			int is_contract_v2;
			int fuel;
			unsigned long long max_depth;
			const char *logical_size_fn;
			const char *proof_shard;
			/* Phase 4: Hardened OS-thread concurrency */
			int has_lock_level;
			unsigned lock_level;
			const char *linearizable_state;
			int progress_class;       /* 0=none, 1=wait_free, 2=lock_free, 3=sharded, 4=obstruction_free */
			unsigned long long progress_shards;
			const char *shard_struct_name;
			int is_no_blocking;
			int is_no_syscall;
			int has_bounded_steps;
			unsigned long long bounded_steps;
			/* Phase 5: Lean-verified backend (@certified_binary) & @asm_verified */
			int is_certified_binary;
			int is_asm_verified;
			const char *asm_verified_arch;  /* "arm64" or "x86_64" */
			const char *asm_verified_hex;   /* normalized lowercase hex machine bytes */
			int is_kernel;                  /* @kernel scalar function auto-fused over tensors */
			int is_override;                /* model method marked `override` */
		} func;
		struct {
			char *name;
			ASTNode *fields;
            ASTNode *destructor;
			int is_complete; // fields are available to specialization
			int is_c_layout, is_packed, is_opaque, is_c_union;
			int is_view; // `view struct`: strictly read-only origin-bearing aggregate
			int is_unique; // `unique struct` / `resource struct`: move-only deterministic ownership
			int is_lambda; // anonymous closure struct `$$lambda_N`
			int lambda_kind; // 0 = read, 1 = mut, 2 = once
			int lambda_has_mut_borrow;
			char *lambda_call_fn;
			char *lambda_box_call;
			char *lambda_box_drop;
			char *lambda_cb_fn;
			const char *inv_expr; // optional `@inv(...)` refined-type invariant
			int align_bytes;
			const char *align_parameter;
			ValueConstraint *value_constraints;
			unsigned value_parameters;
			int is_soa; // @soa: fields stored as parallel arrays
			char *type_param; // e.g. "T" for generic struct Box(T) (points to type_params[0])
			char *type_params[8];
			int type_param_count;
		} struct_decl;
		struct {
			char *name;
			ASTNode *fields; // NODE_VAR_DECL chain: one i32 const per member
			EnumVariant *variants;
			int variant_count;
			char *type_param;
			char *type_params[8];
			int type_param_count;
		} enum_decl;
		struct {
			struct ASTNode *val;
		} cast;
		struct {
			char *struct_name;
			ASTNode *methods;
			void *member_tokens; // retained generic impl input
			const char *interface_name;
            int is_specialization;
			TypeRequirement *requirements;
			unsigned value_parameters;
			char *type_param; // e.g. "T" for generic impl Box(T) (points to type_params[0])
			char *type_params[8];
			int type_param_count;
		} impl;
		struct {
			char *name;
			ASTNode *init;
			int is_orbit;
			int is_slice_pattern_rest;
			int is_const;
			int is_ghost;
			int is_local_stack_only;
			int needs_stack_identity;
			int access_mode;   // 0 = silent read/copy, 2 = mut, 3 = take, 4 = out
			// Struct FIELD default value (`f32 zoom = 1.0;` in a struct
			// body). NULL for ordinary locals; only fields carry one.
			ASTNode *field_default;
			void *default_tokens; // parser input for specializing a generic field default
			ASTNode *default_expr; // default parameter value (e.g. `u64 hidden = 512`)
			int model_field_kind;  // 0 = auto/submodule, 1 = param, 2 = buffer, 3 = cache, 4 = seq list, 5 = list comp, 6 = module dict
			int is_override;       // model field marked `override`
			Type *model_elem_type; // element module type for `blocks = [for i in 0..n: Block(dim)]`
		} var_decl;
		struct {
			struct ASTNode *target;
			struct ASTNode *value;
		} assign;
		struct {
			StructInitItem *items;
			ASTNode *repeat_count;
		} struct_lit;
		struct {
			int op;
			int unary_negation;
			ASTNode *left, *right;
		} bin_op;
		struct {
			ASTNode *cond, *then_expr, *else_expr;
		} ternary;
		struct {
			struct ASTNode *value; // Optional expr
			struct Type *type_val; // Optional type
            const char *layout_field;
            int measure_alignment;
		} size_of;
		struct {
			int i_val;      // legacy small value; i64_val is authoritative for <= 64-bit
			long long i64_val;
			unsigned __int128 u128_val;
			int is_u128;
			double f_val;
		} literal;
		struct {
			char *s_val;
			size_t len;
			size_t *source_offsets;
		} str_lit;
		struct {
			char *name;
			const char *import_module;
			Type **generic_arguments;
			int generic_argument_count;
		} var_ref;
		struct {
			ASTNode *object;
			char *member;
		} member_access;
		struct {
			ASTNode *object;
			ASTNode *index;
			char *overload_name;
			char *setter_name;
		} index;
		struct {
			ASTNode *callee;
			ASTNode *args;
			int compiler_generated;
			int is_ghost;
            ASTNode *interface_method;
            ASTNode **interface_methods;
            int interface_method_count;
			const char *pipe_inv_acc;
			const char *pipe_inv_seen;
			const char *pipe_inv_expr;
		} call;
		struct {
			ASTNode *body;
		} brew;
		struct {
			ASTNode *handle;
		} sip;
		struct {
			ASTNode *val;
		} drop;
		struct {
			ASTNode *cond, *then_block, *else_block;
		} if_stmt;
		struct {
			ASTNode *cond, *body;
			const char *invariant_expr;
			const char *decreases_expr;
		} while_stmt;
		struct {
			ASTNode *init;   // may be NULL
			ASTNode *cond;   // may be NULL = true
			ASTNode *step;   // may be NULL; expression statement (e.g. `i += 1`)
			ASTNode *body;
			const char *invariant_expr;
			const char *decreases_expr;
			int is_inclusive_range;
		} for_stmt;
		struct {
			ASTNode *value;      // switched-on expression
			ASTNode *cases;      // NODE_CASE chain, in source order
		} switch_stmt;
		struct {
			ASTNode *expr;       // case value (const); NULL for default
			ASTNode *body;       // stmts run when matched (fallthrough = C)
		} case_stmt;
		struct {
			char *iterator_var;
			char *second_var;
			int iter_mode;       // 0 = read/copy, 2 = mut, 3 = take
			int coll_mode;       // 0 = read/copy, 2 = mut, 3 = take
			int is_parallel;     // 1 for `par for (i in lo..hi)`
			int sequence_kind;
			Type *iter_type;     // optional explicit element type
			ASTNode *collection;
			ASTNode *second_collection;
			ASTNode *parameter;
			ASTNode *body;
		} batch;
		struct {
			ASTNode *stmt;
			ASTNode *captures; // chain of NODE_VAR_DECL for captured variables
		} defer;
		struct {
			ASTNode *try_block;
			char *err_var;
			ASTNode *err_binding;
			ASTNode *catch_block;
			Type *err_type; // payload type (`dregs (ParseErr e)`); NULL = i32
		} filter;
		struct {
			char *name;
			ASTNode *target;
		} press;
		struct {
			char *name;
			Type *target_type;
			const char *refinement_expr;
		} alias;
		struct {
			ASTNode *chan;
			ASTNode *value;
		} send;
		struct {
			ASTNode *chan;
		} recv;
		struct {
			struct SelectCase {
				ASTNode *var_decl; // NODE_VAR_DECL binding the received value (may be NULL)
				ASTNode *chan;     // channel to receive from
				ASTNode *body;
				struct SelectCase *next;
			} *cases;   // first ready wins; round-robin poll
			int has_default;
			ASTNode *default_body;
		} select_stmt;
		struct {
			struct ASTNode *expr;
		} deref;
		struct {
			char *lib_name;
			char *import_alias;
		} import;
		struct {
			char *name;       // extern fn name (the C symbol)
			Type *ret_type;   // declared return type
			ASTNode *args;    // NODE_VAR_DECL chain: name + data_type
			int is_variadic;
			int is_c_abi;
			int is_trusted;
			int is_no_abort;
			int is_total;
			int is_noalloc;
			int is_fallible_alloc;
			int has_explicit_effects;
			unsigned effect_mask;
			unsigned long long max_depth;
			char *requires_expr;
			char *ensures_expr;
			char *ensures_ok_expr;
			char *ensures_err_expr;
		} extern_fn;
		struct {
			char *asm_template;   // instruction string(s)
			char *constraints;    // LLVM inline asm constraints, may be NULL
			ASTNode *outputs;     // unused v1 (r constraint form later)
		} asm_block;
		struct {
			ASTNode *expr;
		} ret_stmt;
		struct {
			ASTNode *left;
			ASTNode *right;
			ASTNode *step;
			int is_inclusive; // 1 for ..=, 0 for ..
			int has_length;
		} range;
		struct {
			ASTNode *target;
			ASTNode *arms; // NODE_MATCH_ARM chain
		} match_stmt;
		struct {
			char *enum_name;
			char *variant_name;
			ASTNode *bindings;
			int is_else;
			int is_slice_pattern;
			unsigned slice_fixed_count;
			int slice_has_rest;
			ASTNode *body;
		} match_arm;
		struct {
			ASTNode *object;
			ASTNode *start;
			ASTNode *end;
			ASTNode *step;
			ASTNode *range_value;
			int is_inclusive;
			int has_length;
			int get_range, get_element, clamp_range;
		} slice_index;
		struct {
			ASTNode *object, *index;
			ASTNode *left, *right;
			int is_fallible;
			Type *view_type;
		} slice_split;
		struct {
			ASTNode *stmt;
		} errdefer;
		struct {
			ASTNode *expr;
			char *name;
			ASTNode *body;
		} with_mut;
		struct {
			ASTNode *body;
			int is_parallel;
			unsigned long long stack_bytes;
		} tasks;
		struct {
			ASTNode *mutex_a;
			char *bind_a;
			ASTNode *mutex_b;
			char *bind_b;
			ASTNode *when_cond;
			ASTNode *body;
		} lock_stmt;
		struct {
			ASTNode *call;
		} go_stmt;
		struct {
			ASTNode *target;
			ASTNode *target2;       /* optional second vector for (a, b)[...] */
			int is_slice;           /* 1 for v[::-1], v[::2], v[1::2] */
			int slice_start;        /* 0 or 1 */
			int slice_step;         /* -1 or 2 */
			int is_lambda;          /* 1 for v[i => expr] */
			char *lambda_param;
			ASTNode *lambda_body;
			int32_t indices[64];
			int index_count;
		} simd_shuffle;
		struct {
			Type *vec_type;
			char *chunk_name;
			char *live_name;
			ASTNode *src_expr;
			ASTNode *body;
		} for_simd;
		struct {
			const char *device;
			const char *dtype;
		} torch_default;
		struct {
			char *name;
			ASTNode *params;
			ASTNode *fields;
			ASTNode *methods;
			char *base_name;
			ASTNode *base_args;
			int base_is_builtin;
			char *base_builtin_alias;
			char *base_builtin_fn;
		} model_decl;
		struct {
			char *lhs_name;
			char *lhs_spec;
			ASTNode *rhs1;
			char *rhs1_spec;
			ASTNode *rhs2;
			char *rhs2_spec;
			int is_assign;
		} ein_stmt;
		struct {
			ASTNode *models;
			ASTNode *body;
		} infer_stmt;
		struct {
			ASTNode *optim;
			ASTNode *body;
		} step_block;
		struct {
			char *var_x;
			char *var_y;
			ASTNode *loader;
			ASTNode *body;
		} for_data;
		struct {
			char *var_name;
			ASTNode *lo_expr;
			ASTNode *hi_expr;
			ASTNode *elem_expr;
		} model_list_comp;
		struct {
			int hook_kind; /* 0=before, 1=after, 2=grad */
			ASTNode *target;
			int is_wildcard;
			char *params[3];
			int param_count;
			ASTNode *body;
		} hook_stmt;
		struct {
			ASTNode *expr;
			char *bind_name;
			int has_binding;
			ASTNode *else_body;
		} else_unwrap;
		struct {
			char *struct_name;
			char *call_fn_name;
			char *box_call_name;
			char *box_drop_name;
			char *cb_fn_name;
			LambdaCapture *captures;
			int capture_count;
			ASTNode *args;
			Type *ret_type;
			int is_mutable;
			int is_once;
			int lambda_kind; /* 0 = read, 1 = mut, 2 = once */
			int has_explicit_effects;
			unsigned effect_mask;
			int is_noalloc;
			int is_no_abort;
			int is_total;
			const char *requires_expr;
			const char *ensures_expr;
			ASTNode *body;
		} lambda;
	} data;

	ASTNode *next;
};

int wky_types_same(Type *a, Type *b);

/* Clone an AST specialization without mutating its template. Linked child
 * lists and dependency edges preserve shared node identity. Strings are
 * immutable arena bytes; types and mutable nodes belong to the new instance. */
ASTNode *wky_clone_ast(Arena *, ASTNode *, int parameter_count, char **parameters,
                        Type **concretes, const char *generic_struct, const char *instance_struct);
#endif
