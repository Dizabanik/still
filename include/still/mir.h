#ifndef STILL_MIR_H
#define STILL_MIR_H

#include "still/arena.h"
#include <stddef.h>
#include <stdint.h>

/* Canonical version pinned into every Boundary Assurance Record and Merkle
 * shard hash. Bump whenever MIR semantics, canonical printing, or verifier
 * rules change. Also binds the pinned cvc5 CPC Eunoia signature tree digest
 * (Cpc.eo + all 35 transitively included .eo files) into CheckerVersionID. */
#define WKY_MIR_CHECKER_VERSION 41u
#define WKY_SEMANTIC_EDITION    "2026.1"
#define WKY_CPC_SIG_SHA256  "d13767eb873649c9f40482c99242c42081cf25308962f11c1981ce8e878770ad"
#define WKY_CPC_TREE_SHA256 "1ec032a5f706e5a19789ce8681d78a1f86f633dd923ef04e56e00f4a73fa140c"

typedef struct MirModule MirModule;
typedef struct MirFunc MirFunc;
typedef struct MirBlock MirBlock;
typedef struct MirType MirType;
typedef struct MirStruct MirStruct;
typedef struct MirField MirField;
typedef struct MirEnum MirEnum;
typedef struct MirEnumVariant MirEnumVariant;
typedef struct MirLocal MirLocal;
typedef struct MirParam MirParam;
typedef struct MirInst MirInst;
typedef struct MirPath MirPath;
typedef struct MirOrigin MirOrigin;
typedef struct MirOriginSet MirOriginSet;
typedef struct MirDiagnostic MirDiagnostic;
typedef struct MirDiagList MirDiagList;
typedef struct DxNode DxNode;

/* --- Access modes & origins --- */
typedef enum {
    MIR_MODE_COPY = 0,
    MIR_MODE_READ = 1,
    MIR_MODE_MUT  = 2,
    MIR_MODE_TAKE = 3,
    MIR_MODE_OUT  = 4
} MirAccessMode;

typedef enum {
    MIR_ORIGIN_READ = 0,
    MIR_ORIGIN_MUT  = 1
} MirOriginAccess;

/* --- Types (LLVM-free, flat canonical representation) --- */
typedef enum {
    MIR_TY_VOID = 0,
    MIR_TY_BOOL,
    MIR_TY_CHAR,
    MIR_TY_I8,
    MIR_TY_I16,
    MIR_TY_I32,
    MIR_TY_I64,
    MIR_TY_U8,
    MIR_TY_U16,
    MIR_TY_U32,
    MIR_TY_U64,
    MIR_TY_I128,
    MIR_TY_U128,
    MIR_TY_F16,
    MIR_TY_BF16,
    MIR_TY_F32,
    MIR_TY_F64,
    MIR_TY_MATH_INT,     /* unbounded ghost integer for specs/contracts */
    MIR_TY_MATH_REAL,    /* unbounded ghost real for specs/contracts */
    MIR_TY_OWNER,        /* legacy owner<T> (rejected in wky_mir; use unique struct / Heap<T>) */
    MIR_TY_HEAP,         /* explicit Heap<T> box for plain copyable values */
    MIR_TY_SHARED,       /* immutable single-thread RC Shared<T> */
    MIR_TY_ATOMIC_SHARED,/* immutable thread-safe AtomicShared<T> */
    MIR_TY_ATOMIC,       /* first-class opaque non-copyable shareable atomic<T> */
    MIR_TY_VIEW_REF,     /* borrowed reference to inner (access = READ/MUT) */
    MIR_TY_VIEW_SLICE,   /* borrowed slice { ptr, len } (access = READ/MUT) */
    MIR_TY_STRIDE,       /* borrowed strided view { ptr, len, step } */
    MIR_TY_ARRAY,        /* fixed-size [N]inner */
    MIR_TY_VEC,          /* owned growable vec(inner) (origin-polymorphic) */
    MIR_TY_STRUCT,       /* named struct (may be declared `view struct`) */
    MIR_TY_ENUM,         /* named tagged union / enum */
    MIR_TY_OPTION,       /* option<inner> */
    MIR_TY_RESULT,       /* result<inner, error> */
    MIR_TY_FAULT,        /* sealed unforgeable Fault<K> */
    MIR_TY_CALLBACK,     /* function pointer with explicit mode & from deps */
    MIR_TY_BOX_LAMBDA,   /* type-erased heap-boxed closure { fn_ptr, drop_ptr, env_ptr } */
    MIR_TY_RAW_PTR,      /* unsafe-only raw pointer */
    MIR_TY_GHOST_SET,    /* ghost mathematical container */
    MIR_TY_GHOST_MAP,    /* ghost mathematical map */
    MIR_TY_SEQ,          /* ghost mathematical sequence seq<T> */
    MIR_TY_SIMD,         /* fixed/native-width SIMD lane vector <L x T> */
    MIR_TY_SIMD_MASK,    /* SIMD predicate vector <L x i1> */
    MIR_TY_TENSOR,       /* refcounted LibTorch tensor handle */
    MIR_TY_NN_MODULE,    /* refcounted LibTorch nn::Module / model handle */
    MIR_TY_OPTIM,        /* refcounted LibTorch Optimizer handle */
    MIR_TY_DATALOADER,   /* refcounted LibTorch DataLoader handle */
    MIR_TY_LR_SCHEDULER, /* refcounted LibTorch LR scheduler handle */
    MIR_TY_GRAD_SCALER   /* refcounted LibTorch AMP GradScaler handle */
} MirTypeKind;

typedef struct MirCallbackParam {
    MirType *type;
    MirAccessMode mode;
} MirCallbackParam;

struct MirType {
    MirTypeKind kind;
    MirOriginAccess access;     /* for VIEW_REF / VIEW_SLICE */
    int is_view;                /* 1 if directly or transitively origin-bearing */
    int is_secret;              /* 1 if Secret<T> tainted */
    const char *name;           /* STRUCT / ENUM / FAULT tag name */
    uint64_t array_len;         /* for MIR_TY_ARRAY / MIR_TY_SIMD / MIR_TY_SIMD_MASK */
    int is_native_simd;         /* 1 if originally spelled xN / maskN */
    MirType *inner;             /* element / pointee / ok payload */
    MirType *error;             /* err payload for RESULT */
    /* For MIR_TY_CALLBACK */
    MirCallbackParam *cb_params;
    uint32_t cb_param_count;
    MirType *cb_ret;
    uint32_t *cb_ret_from;      /* parameter indices returning origin */
    uint32_t cb_ret_from_count;
    int has_effect_bound;
    uint32_t effect_bound;
    int lambda_kind;            /* 0 = read, 1 = mut, 2 = once (for MIR_TY_BOX_LAMBDA) */
    /* Canonical structural type ID assigned per module (0 = unassigned) */
    uint32_t type_id;
    /* Optional PyTorch tensor shape metadata */
    int has_tensor_shape;
    int shape_rank;
    int64_t shape_dims[8];
    const char *shape_syms[8];
    const char *shape_tuple_var;
};

struct MirField {
    const char *name;
    MirType *type;
    int is_pub;
    uint32_t line;
};

struct MirStruct {
    const char *name;
    const MirFunc *destructor;
    MirField *fields;
    uint32_t field_count;
    int is_view;                /* strictly read-only origin-bearing aggregate */
    int is_unique;              /* `unique struct` / `resource struct`: move-only deterministic ownership */
    int is_lambda;              /* anonymous closure struct `$$lambda_N` */
    int lambda_kind;            /* 0 = read, 1 = mut, 2 = once */
    int lambda_has_mut_borrow;  /* 1 if any capture is `[mut x]` */
    const char *lambda_call_fn; /* direct call target `$$lambda_N__call` */
    const char *lambda_box_call;/* boxed call trampoline `$$lambda_N__box_call` */
    const char *lambda_box_drop;/* boxed drop trampoline `$$lambda_N__box_drop` */
    const char *lambda_cb_fn;   /* non-capturing C callback trampoline `$$lambda_N__cb` */
    const char *inv_expr;       /* optional `@inv(...)` refined-type invariant */
    DxNode *inv_ast;            /* canonical typed invariant AST */
    int inv_ast_mode;           /* -1 uncompiled, 0 BV, 1 math_int */
    int is_opaque;              /* opaque handle module */
    int is_c_layout;
    int is_packed;
    int is_c_union;
    int is_pub;
    uint32_t line;
    uint32_t align_bytes;       /* explicit @align(N) requirement (0 = natural) */
    uint32_t struct_id;
    struct MirStruct *next;
};

struct MirEnumVariant {
    const char *name;
    int64_t tag;
    MirType *payload_types[16];
    uint32_t payload_count;
    int is_from;
};

struct MirEnum {
    const char *name;
    MirEnumVariant *variants;
    uint32_t variant_count;
    int has_payload;
    int is_pub;
    uint32_t line;
    const char *type_params[8];
    uint32_t type_param_count;
    struct MirEnum *next;
};

/* --- Symbolic expressions for path disjointness & loop induction --- */
typedef enum {
    MIR_SYM_CONST = 0,
    MIR_SYM_LOCAL,              /* runtime/induction integer local */
    MIR_SYM_ADD_CONST,          /* lhs + offset (signed 64-bit) */
    MIR_SYM_MUL_CONST,          /* lhs * factor (non-zero) */
    MIR_SYM_AFFINE,             /* scale * local + offset */
    MIR_SYM_UNKNOWN
} MirSymKind;

typedef struct MirSymExpr {
    MirSymKind kind;
    int64_t value;              /* const value or offset */
    int64_t scale;              /* for MUL_CONST / AFFINE */
    uint32_t local_id;          /* for LOCAL / AFFINE */
    const struct MirSymExpr *lhs;
} MirSymExpr;

/* Projection path rooted at a local variable. */
typedef enum {
    MIR_PROJ_FIELD = 0,
    MIR_PROJ_INDEX = 1,
    MIR_PROJ_DEREF = 2,
    MIR_PROJ_RANGE = 3          /* internal origin paths only */
} MirProjKind;

typedef struct MirProj {
    MirProjKind kind;
    uint32_t field_index;       /* for MIR_PROJ_FIELD */
    MirSymExpr index_expr;      /* for MIR_PROJ_INDEX */
    int64_t range_end;         /* for MIR_PROJ_RANGE, with start in index_expr.value */
} MirProj;

struct MirPath {
    uint32_t root_local;        /* index into MirFunc.locals */
    MirProj *projs;
    uint32_t proj_count;
};

/* --- Facts / assumptions for path & index disjointness --- */
typedef enum {
    MIR_FACT_NE = 0,            /* a != b */
    MIR_FACT_LT = 1,            /* a < b */
    MIR_FACT_LE = 2,            /* a <= b */
    MIR_FACT_ALL_DISTINCT = 3   /* all_distinct(array_local) */
} MirFactKind;

typedef struct MirFact {
    MirFactKind kind;
    MirSymExpr lhs;
    MirSymExpr rhs;
    uint32_t local_id;          /* for MIR_FACT_ALL_DISTINCT */
    struct MirFact *next;
} MirFact;

/* --- Monotone origin sets (read-only merged; two-slot tracked in orig env) --- */
struct MirOrigin {
    uint32_t root_local;
    MirOriginAccess access;
    int is_alloc_origin;        /* 1 if derived from `from(allocator)` (conflicts with reset/destroy/move) */
    MirPath path;               /* exact/symbolic path on root_local */
};

struct MirOriginSet {
    MirOrigin *items;
    uint32_t count;
    uint32_t capacity;
};

/* --- Boundary origin & assurance metadata --- */
typedef struct MirFromDep {
    uint32_t param_index;       /* index into MirFunc.params */
} MirFromDep;

typedef struct MirHoldsDep {
    uint32_t dst_param;         /* mut collection/view parameter receiving origins */
    uint32_t src_param;         /* owner/borrowed/view parameter supplying origins */
} MirHoldsDep;

typedef enum {
    WKY_PROG_NONE             = 0,
    WKY_PROG_WAIT_FREE        = 1,
    WKY_PROG_LOCK_FREE        = 2,
    WKY_PROG_SHARDED          = 3,
    WKY_PROG_OBSTRUCTION_FREE = 4
} WkyProgressClass;

typedef enum {
    MIR_RMW_ADD = 0,
    MIR_RMW_SUB,
    MIR_RMW_AND,
    MIR_RMW_OR,
    MIR_RMW_XOR,
    MIR_RMW_XCHG,
    MIR_RMW_MIN,
    MIR_RMW_MAX
} MirAtomicRmwOp;

typedef enum {
    WKY_ORD_RELAXED = 0,
    WKY_ORD_ACQUIRE = 1,
    WKY_ORD_RELEASE = 2,
    WKY_ORD_ACQ_REL = 3,
    WKY_ORD_SEQ_CST = 4
} WkyMemOrder;

typedef struct MirAssurance {
    int is_boundary;
    int is_deterministic;
    int is_total;
    int has_explicit_total;
    int is_partial;
    int is_pure;
    int is_noalloc;
    int is_no_abort;
    int is_fallible_alloc;
    int is_strong_fault_rollback;
    int is_draft;
    int has_unsafe;
    int has_inline_asm;
    int has_unverified_ffi;
    int is_trusted_extern;
    int is_nondeterministic;
    int is_abort_on_oom;
    int has_explicit_effects;
    int has_space_bounds;
    int is_secret;
    int is_lemma;
    int is_spec_fn;
    int is_proof_fn;
    int is_math_fn;
    int is_pipeline_fused;
    const char *induction_param;
    int has_lemma_version;
    uint32_t lemma_ver_major;
    uint32_t lemma_ver_minor;
    uint32_t lemma_ver_patch;
    int is_contract_v2;
    int fuel;
    unsigned long long max_depth;
    unsigned long long max_stack_bytes;
    const char *logical_size_fn;
    const char *proof_shard;        /* e.g. "lean" for @proof_shard(lean) */
    const char *experiment_expires; /* "YYYY-MM-DD" or NULL */
    uint64_t space_c1;
    uint64_t space_c2;
    uint64_t space_c0;
    uint32_t effect_mask;       /* bitmask of WKY_EFF_* */
    /* Phase 4: OS-thread concurrency assurance */
    int has_lock_level;
    uint32_t lock_level;
    const char *linearizable_state;
    WkyProgressClass progress_class;
    uint64_t progress_shards;
    const char *shard_struct_name;
    int is_no_blocking;
    int is_no_syscall;
    int has_bounded_steps;
    uint64_t bounded_steps;
    /* Phase 5: Verified backend wky-vcc & @asm_verified escape valve */
    int is_certified_binary;
    int is_asm_verified;
    const char *asm_verified_arch;
    const char *asm_verified_hex;
} MirAssurance;

enum {
    WKY_TAINT_NONE           = 0u,
    WKY_TAINT_DRAFT          = 1u << 0,
    WKY_TAINT_UNVERIFIED_FFI = 1u << 1,
    WKY_TAINT_UNSAFE         = 1u << 2,
    WKY_TAINT_ABORT_ON_OOM   = 1u << 3
};

enum {
    WKY_EFF_PURE     = 0u,
    WKY_EFF_ALLOC    = 1u << 0,
    WKY_EFF_STDOUT   = 1u << 1,
    WKY_EFF_STDERR   = 1u << 2,
    WKY_EFF_FS       = 1u << 3,
    WKY_EFF_NET      = 1u << 4,
    WKY_EFF_CLOCK    = 1u << 5,
    WKY_EFF_METRICS  = 1u << 6,
    WKY_EFF_FFI      = 1u << 7,
    WKY_EFF_SYNC     = 1u << 8,
    WKY_EFF_SYSCALL  = 1u << 9,
    WKY_EFF_BLOCKING = 1u << 10,
    WKY_EFF_GLOBAL   = 1u << 11,
    WKY_EFF_IO       = (WKY_EFF_FS | WKY_EFF_NET | WKY_EFF_STDOUT | WKY_EFF_STDERR),
    WKY_EFF_ALL      = 0x0FFFu
};

/* --- Instructions --- */
typedef enum {
    MIR_OP_NOP = 0,
    MIR_OP_CONST_INT,
    MIR_OP_CONST_FLOAT,
    MIR_OP_CONST_BOOL,
    MIR_OP_CONST_NULL,
    MIR_OP_CONST_STR,           /* NUL-terminated string literal -> read slice<u8> (origin==empty) */
    MIR_OP_COPY,                /* bitwise copy of copyable value */
    MIR_OP_MOVE,                /* move whole owner/value from src_path to dst */
    MIR_OP_FIELD_MOVE,          /* partial move of field src_path to dst */
    MIR_OP_REINIT,              /* re-initialize moved local or field dst_path */
    MIR_OP_ALLOC,               /* allocation -> dst; callee_name distinguishes trapping and try variants */
    MIR_OP_FREE,                /* explicit free of owner src_path */
    MIR_OP_DROP,                /* deterministic drop of owner/view src_path */
    MIR_OP_LOAN_READ,           /* borrow src_path read-only -> dst */
    MIR_OP_LOAN_MUT,            /* borrow src_path exclusively -> dst */
    MIR_OP_END_LOAN,            /* explicit NLL loan end on dst local */
    MIR_OP_SUBVIEW,             /* project view/slice from src_path -> dst */
    MIR_OP_ORIGIN_JOIN,         /* merge origin(src) into origin(dst_path) */
    MIR_OP_VEC_NEW,             /* empty origin-polymorphic Vec -> dst */
    MIR_OP_VEC_PUSH,            /* push src (may be view!) into mut dst vec */
    MIR_OP_VEC_POP,             /* pop from mut vec (does NOT shrink origins!) */
    MIR_OP_VEC_RESERVE,         /* mut dst_path, requested capacity in src_path, optional bool dst */
    MIR_OP_VEC_EDIT,            /* replace a contiguous range in a vec of Copy values */
    MIR_OP_VEC_CAPACITY,        /* read vec capacity -> dst_local */
    MIR_OP_LOAD,                /* load value at src_path -> dst */
    MIR_OP_STORE,               /* store src into dst_path (overwrites!) */
    MIR_OP_CHECKED_BINOP,       /* checked +, -, *, /, % */
    MIR_OP_WRAP_BINOP,          /* wrapping +, -, *, bitwise */
    MIR_OP_UNOP,                /* unary -, !, ~ */
    MIR_OP_CMP,                 /* comparison -> bool */
    MIR_OP_CAST,                /* numeric cast */
    MIR_OP_FUNC_ADDR,           /* function pointer value &fn -> dst_local */
    MIR_OP_SIZEOF,              /* sizeof/alignof/offsetof type query -> dst_local */
    MIR_OP_ENUM_CONSTRUCT,      /* construct enum / option / result variant -> dst_local */
    MIR_OP_ENUM_TAG,            /* extract integer tag of enum / option / result -> dst_local */
    MIR_OP_ENUM_PAYLOAD,        /* extract payload field of enum / option / result -> dst_local */
    MIR_OP_SLICE_LEN,           /* .len of slice / vec / array -> dst_local */
    MIR_OP_SLICE_SUB,           /* subslice obj[start..end] -> dst_local */
    MIR_OP_SLICE_COPY,          /* overlap-safe copy between contiguous ranges */
    MIR_OP_SLICE_FILL,          /* fill a writable range with a Copy value */
    MIR_OP_SLICE_SPLIT,         /* checked partition into two disjoint slice locals */
    MIR_OP_SLICE_COMPARE,       /* scalar element equality or lexicographic comparison */
    MIR_OP_SLICE_QUERY,         /* first matching index, count or membership */
    MIR_OP_SLICE_SORT,          /* in-place non-allocating sort of scalar elements */
    MIR_OP_RANGE_GUARD,         /* trap unless the boolean source is true */
    MIR_OP_INTRINSIC,           /* compiler intrinsic (qadd/qsub/qmul/sum/max/min/dot/...) */
    MIR_OP_CALL,                /* direct call to callee_name */
    MIR_OP_CALL_INDIRECT,       /* indirect call through callback local */
    MIR_OP_BOX_LAMBDA_NEW,      /* box closure/fn into MIR_TY_BOX_LAMBDA (callee_name=box_call, aux_name=box_drop, int_imm=env_size) */
    MIR_OP_BOX_LAMBDA_CALL,     /* call MIR_TY_BOX_LAMBDA at src_path with args -> dst_local */
    MIR_OP_SEND,                /* send value across OS thread channel (origin==empty) */
    MIR_OP_GLOBAL_STORE,        /* store into global (origin==empty) */
    MIR_OP_LOOP_INDEX,          /* declare fresh induction var in [lo, hi) */
    MIR_OP_GHOST,               /* ghost computation (erased before LLVM) */
    MIR_OP_ASSERT,              /* verification condition / contract check */
    MIR_OP_ASSUME,              /* path-condition / branch assumption */
    MIR_OP_LINEARIZE,           /* concurrency linearization marker */
    MIR_OP_FAULT_CREATE,        /* sealed runtime-only Fault<K> constructor */
    MIR_OP_END_SCOPE,           /* lexical scope exit marker -> auto-drop / resume suspended loan */
    MIR_OP_MUT_PAIR,            /* scoped disjoint pair projection arr.pair(i, j) */
    MIR_OP_LOCK_ACQUIRE,        /* acquire lock at lock_level (optional shard index in src_path) */
    MIR_OP_LOCK_RELEASE,        /* release lock at lock_level (optional shard index in src_path) */
    MIR_OP_ATOMIC_LOAD,         /* atomic load from src_path with mem_order -> dst_local */
    MIR_OP_ATOMIC_STORE,        /* atomic store src_path into dst_path with mem_order */
    MIR_OP_ATOMIC_CAS,          /* atomic CAS on dst_path (expected=src_path, desired=src2_path) -> bool dst_local */
    MIR_OP_ATOMIC_RMW,          /* atomic RMW rmw_op on dst_path with operand src_path -> old dst_local */
    MIR_OP_ATOMIC_FENCE,        /* atomic memory fence with mem_order */
    MIR_OP_ATOMIC_WAIT,         /* atomic wait on src_path while == src2_path with mem_order */
    MIR_OP_ATOMIC_NOTIFY,       /* atomic notify on src_path (int_imm: 0=one, 1=all) */
    MIR_OP_FINISH_STRUCT,       /* src_path is a completed struct with a destructor or @inv */
    /* Phase 6: Structured concurrency */
    MIR_OP_TASK_SCOPE_BEGIN,    /* open structured task scope -> opaque ptr dst_local (int_imm=stack_bytes) */
    MIR_OP_TASK_SPAWN,          /* spawn direct call callee_name(args...) in scope src_path */
    MIR_OP_TASK_SCOPE_JOIN,     /* join all children in scope src_path -> optional i32 dst_local */
    MIR_OP_CANCEL_CHECK,        /* read cooperative cancellation flag -> bool dst_local */
    MIR_OP_REQUEST_CANCEL,      /* trigger cooperative cancellation with i32 code src_path */
    MIR_OP_CHAN_RECV,           /* blocking cancel-aware recv on default channel -> u64 dst_local */
    MIR_OP_FREEZE,              /* deeply freeze sendable value src_path -> AtomicShared<T> dst_local */
    /* First-class safe SIMD */
    MIR_OP_SIMD_SPLAT,          /* broadcast scalar src_path -> SIMD dst_local */
    MIR_OP_SIMD_IOTA,           /* iota start..start+L -> SIMD dst_local (int_imm=start) */
    MIR_OP_SIMD_LOAD,           /* checked load L lanes from slice/array src_path at offset src2_path */
    MIR_OP_SIMD_MASKED_LOAD,    /* masked load L lanes (zero passthru) from src_path at src2_path, mask=args[0] */
    MIR_OP_SIMD_STORE,          /* checked store SIMD src_path into slice/array dst_path at src2_path */
    MIR_OP_SIMD_MASKED_STORE,   /* masked store SIMD src_path into slice/array dst_path under mask src2_path */
    MIR_OP_SIMD_BINOP,          /* lane-wise binop sub_op (int_imm: 0=chk,1=wrap,2=sat) */
    MIR_OP_SIMD_CMP,            /* lane-wise cmp sub_op -> mask dst_local */
    MIR_OP_SIMD_UNOP,           /* lane-wise unop sub_op (NEG/BNOT/NOT) */
    MIR_OP_SIMD_SELECT,         /* blend mask=args[0] ? src_path : src2_path */
    MIR_OP_SIMD_WIDE,           /* widen lanes (u8->u16, i8->i16, ..., f32->f64) */
    MIR_OP_SIMD_NARROW,         /* narrow lanes (int_imm: 0=checked, 1=saturating) */
    MIR_OP_SIMD_SHUFFLE,        /* constant permutation (simd_lanes[0..simd_lane_count]), optional src2_path */
    MIR_OP_SIMD_TBL,            /* lane-wise table lookup src_path[src2_path] (SIMD index, bounds-checked) */
    MIR_OP_SIMD_GATHER,         /* lane-wise checked gather from slice/array src_path[src2_path] */
    MIR_OP_SIMD_SCATTER,        /* lane-wise checked scatter dst_path[src_path] = src2_path (ascending lanes) */
    MIR_OP_SIMD_REDUCE,         /* reduction sub_op (MIR_SIMD_RED_*) on src_path -> scalar dst_local */
    MIR_OP_SIMD_UNZIP,          /* deinterleave int_imm(2/3) component variant_index from src_path at src2_path */
    MIR_OP_SIMD_TARGET_INTRIN,  /* target-gated intrinsic callee_name (@target required) */
    MIR_OP_COUNT
} MirOpcode;

typedef enum {
    MIR_SIMD_RED_SUM = 0,
    MIR_SIMD_RED_MAX,
    MIR_SIMD_RED_MIN,
    MIR_SIMD_RED_ANY,
    MIR_SIMD_RED_ALL,
    MIR_SIMD_RED_FIRST,
    MIR_SIMD_RED_COUNT,
    MIR_SIMD_RED_BITS
} MirSimdRedOp;

typedef enum {
    MIR_BIN_ADD = 0,
    MIR_BIN_SUB,
    MIR_BIN_MUL,
    MIR_BIN_DIV,
    MIR_BIN_MOD,
    MIR_BIN_AND,
    MIR_BIN_OR,
    MIR_BIN_XOR,
    MIR_BIN_SHL,
    MIR_BIN_SHR,
    MIR_CMP_EQ,
    MIR_CMP_NE,
    MIR_CMP_LT,
    MIR_CMP_LE,
    MIR_CMP_GT,
    MIR_CMP_GE,
    MIR_UN_NEG,
    MIR_UN_NOT,
    MIR_UN_BNOT
} MirSubOp;

#define MIR_NO_LOCAL UINT32_MAX

typedef struct MirCallArg {
    MirPath path;
    MirAccessMode mode;
    int is_callback_capture;
    uint32_t *capture_roots;    /* roots captured by a callback arg */
    uint32_t capture_root_count;
} MirCallArg;

/* Per-instruction proof flags:
 * - PROVED_* set ONLY by contract_check.c when discharged.
 * - OPT_TRAP_FREE set ONLY by sound mir_range_opt.c at -O2/-O3 (never --draft). */
enum {
    MIR_INSN_PROVED_TRAP_FREE  = 1u << 0,
    MIR_INSN_PROVED_REQUIRES   = 1u << 1,
    MIR_INSN_PROVED_REFINEMENT = 1u << 2,
    MIR_INSN_OPT_TRAP_FREE     = 1u << 3
};

/* Numeric conversion policy in MIR_OP_CAST.int_imm. A plain cast is
 * also used for internal arithmetic promotions. */
enum {
    MIR_CAST_PLAIN = 0,
    MIR_CAST_CHECKED = 1,
    MIR_CAST_LOSSY = 2
};

enum {
    MIR_SLICE_START = 1u << 0,
    MIR_SLICE_END = 1u << 1,
    MIR_SLICE_INCLUSIVE = 1u << 2,
    MIR_SLICE_START_FROM_END = 1u << 3,
    MIR_SLICE_END_FROM_END = 1u << 4,
    MIR_SLICE_COUNT = 1u << 5,
    MIR_SLICE_UTF8 = 1u << 6,
    MIR_SLICE_OPTION = 1u << 7,
    MIR_SLICE_CLAMP = 1u << 8,
    MIR_SLICE_ELEMENT = 1u << 9,
    MIR_SLICE_WRITE_TARGET = 1u << 10,
    MIR_SLICE_STEP = 1u << 11,
    MIR_SLICE_UNSIGNED_START = 1u << 12,
    MIR_SLICE_UNSIGNED_END = 1u << 13,
    MIR_SLICE_TUPLE = 1u << 14,
    MIR_SLICE_DYN_RANGE = 1u << 15,
};

enum {
    MIR_SLICE_FIND,
    MIR_SLICE_COUNT_MATCHES,
    MIR_SLICE_CONTAINS,
};

enum {
    MIR_VEC_DRAIN,
    MIR_VEC_SPLICE,
    MIR_VEC_INSERT,
    MIR_VEC_EXTEND,
    MIR_VEC_EDIT_KIND_MASK = 3,
    MIR_VEC_EDIT_RANGE_SHIFT = 2,
};

struct MirInst {
    MirOpcode op;
    MirSubOp sub_op;
    uint32_t line;
    uint32_t col;               /* 1-based source column (0 if unavailable) */
    uint32_t proof_flags;       /* MIR_INSN_PROVED_TRAP_FREE — NEVER set under --draft or unverified builds */
    uint32_t dst_local;         /* MIR_NO_LOCAL if none */
    MirPath dst_path;           /* used by REINIT / STORE / VEC_PUSH / ORIGIN_JOIN */
    MirPath src_path;           /* primary source path */
    MirPath src2_path;          /* secondary source path (BINOP/CMP/LOOP_INDEX hi) */
    int64_t int_imm;
    uint64_t int_imm_hi;        /* high 64 bits for 128-bit CONST_INT when has_int_imm_hi != 0 */
    int has_int_imm_hi;
    double float_imm;
    const char *str_imm;
    size_t str_len;
    uint32_t variant_index;
    uint32_t field_index;
    int is_unchecked;           /* inside `unchecked { ... }` block (never allowed under @no_abort) */
    int is_ghost;
    int is_static_origin;       /* CONST_NULL / string literal: origin = empty */
    int has_dst_path;
    int has_src_path;
    int has_src2_path;
    int has_dst_overwrite;      /* 1 when dst_local is fully replaced */
    int is_scoped_suspend;      /* 1 when LOAN_MUT suspends src_path root for `with` block */
    int address_of_storage;     /* Explicit `&place`, including the address of a raw pointer slot */
    uint32_t lock_level;        /* for LOCK_ACQUIRE / LOCK_RELEASE (1..64) */
    WkyMemOrder mem_order;      /* for ATOMIC_LOAD / STORE / CAS / RMW / FENCE / WAIT */
    WkyMemOrder fail_order;     /* failure ordering for ATOMIC_CAS */
    int is_weak_cas;            /* 1 for compare_exchange_weak */
    int cas_has_expected_out;   /* 1 when CAS writes observed value back to mut expected (src_path) on failure */
    int atomic_from_typed;      /* 1 when lowered from first-class atomic<T> method */
    MirAtomicRmwOp rmw_op;      /* for MIR_OP_ATOMIC_RMW */
    MirType *cast_type;
    const char *callee_name;    /* for MIR_OP_CALL */
    const char *aux_name;       /* for MIR_OP_BOX_LAMBDA_NEW drop trampoline */
    const MirFunc *tensor_signature; /* Known Whisky signature for Torch forward dispatch. */
    MirCallArg *args;
    uint32_t arg_count;
    int32_t *simd_lanes;        /* constant shuffle permutation indices */
    uint32_t simd_lane_count;
    MirFact *fact;              /* for MIR_OP_ASSUME */
};

/* --- Terminators --- */
typedef enum {
    MIR_TERM_NONE = 0,
    MIR_TERM_BR,
    MIR_TERM_COND_BR,
    MIR_TERM_RET,
    MIR_TERM_FAULT_RET,
    MIR_TERM_UNREACHABLE
} MirTermKind;

typedef struct MirTerm {
    MirTermKind kind;
    uint32_t line;
    uint32_t col;
    uint32_t cond_local;        /* for COND_BR */
    uint32_t target;            /* BR / then block */
    uint32_t else_target;       /* COND_BR else block */
    int has_ret_path;
    MirPath ret_path;           /* RET / FAULT_RET */
    MirFact *then_fact;         /* refined fact on then edge (e.g. i != j) */
    MirFact *else_fact;         /* refined fact on else edge */
} MirTerm;

struct MirBlock {
    uint32_t id;
    const char *label;
    const char *loop_invariant_expr;
    const char *loop_decreases_expr;
    DxNode *loop_inv_ast;       /* canonical typed loop invariant AST */
    DxNode *loop_dec_ast;       /* canonical typed loop decreases AST */
    int loop_ast_mode;          /* -1 uncompiled, 0 BV, 1 math_int */
    MirInst *insts;
    uint32_t inst_count;
    uint32_t inst_cap;
    MirTerm term;
};

/* --- Locals, params, functions, modules --- */
struct MirLocal {
    uint32_t id;
    const char *name;
    MirType *type;
    const char *refinement_name;
    MirAccessMode param_mode;   /* for params; MIR_MODE_COPY for non-params */
    int is_param;
    int is_ghost;
    int is_local_stack_only;
    int is_ref_slot;
    int is_temp;
    int is_global;
    int is_const;
    int decl_line;
    int decl_col;
    /* Optimization-only range summaries for non-escaping fixed local arrays
     * (populated strictly by mir_range_opt at -O2+ when !draft_mode). */
    uint8_t has_opt_elem_range;
    int64_t opt_elem_lo;
    int64_t opt_elem_hi;
    uint8_t opt_field_range_mask;
    int64_t opt_field_lo[4];
    int64_t opt_field_hi[4];
};

struct MirParam {
    uint32_t local_id;
    const char *name;
    MirType *type;
    const char *refinement_name;
    MirAccessMode mode;
};

/* Distinct per-property verification statuses (never collapsed to a single bool). */
typedef enum {
    WKY_PROP_NOT_REQUESTED = 0,
    WKY_PROP_NOT_APPLICABLE = 1,
    WKY_PROP_VERIFIED = 2,
    WKY_PROP_TRUSTED = 3,
    WKY_PROP_UNSUPPORTED = 4,
    WKY_PROP_UNRESOLVED = 5,
    WKY_PROP_FAILED = 6
} WkyPropStatus;

typedef struct WkyFuncEvidence {
    WkyPropStatus no_abort;
    WkyPropStatus total;
    WkyPropStatus fallible_alloc;
    WkyPropStatus contracts;
    WkyPropStatus depth;
    WkyPropStatus concurrency;
    WkyPropStatus vir_cpc;
    WkyPropStatus asm_gate;
} WkyFuncEvidence;

typedef struct MirGenericFunction {
    const char *name, *file;
    uint32_t line;
    unsigned parameter_count, value_parameters;
    const char *parameters[8];
    const struct ValueConstraint *value_constraints;
    int is_pub;
    int is_library;
    uint32_t instance_count;
    int proved_all;
    char proof_digest[65];
    struct MirGenericFunction *next;
} MirGenericFunction;

typedef struct WkyInferredCallSite {
    const char *caller_name;
    const char *callee_name;
    uint32_t line;
    uint32_t col;
    uint32_t block_id;
    uint32_t inst_idx;
    const char *cond_expr;
    const char *state_note;
    int discharged;
    int is_external_or_unproved;
} WkyInferredCallSite;

typedef struct WkyInferredSummary {
    int is_candidate;
    int has_inferred_req;
    const char *inferred_req;
    const char *inferred_req_reason;
    const char *inferred_req_hint;
    const char *inferred_req_chain;
    int req_is_inhabited;
    int has_inferred_ens;
    const char *inferred_ens;
    int verified_under_req;
    int all_callers_discharged;
    int guards_retained;
    uint32_t caller_count;
    uint32_t discharged_count;
    const char *writes_desc;
    const char *guard_reason;
    const char *root_status;
    unsigned char *saved_cand_proved;
    uint32_t saved_inst_count;
    char proof_digest[65];
    const char *proved_callees[16];
    uint32_t proved_callee_count;
} WkyInferredSummary;

struct MirFunc {
    const char *name;
    const char *file;
    uint32_t line;
    uint32_t col;
    int is_pub;
    int is_extern;
    int is_variadic;
    int is_c_abi;
    int is_test;
    int is_ignored;
    int is_inline;
    int is_cold;
    int lean_term_proved;       /* nested/complex recursion termination proved via Lean 4 kernel */
    unsigned fp_permissions;    /* 1=contract, 2=reassoc, 4=finite-only */
    int is_unsafe;
    int is_pure;
    int is_noalloc;
    MirAssurance assurance;
    int is_nocapture;
    int is_stdc_builtin;
    int is_runtime_builtin;     /* Compiler-generated extern trusted by release policy. */
    int has_receiver;
    MirType *ret_type;
    const char *ret_refinement;
    int ret_refinement_proved;
    MirParam *params;
    uint32_t param_count;
    MirLocal *locals;
    uint32_t local_count;
    uint32_t local_cap;
    MirBlock *blocks;
    uint32_t block_count;
    uint32_t block_cap;
    /* Explicit boundary origin contracts */
    MirFromDep *from_deps;
    uint32_t from_dep_count;
    int has_explicit_from;
    MirHoldsDep *holds_deps;
    uint32_t holds_dep_count;
        /* Formal contract clauses (canonical raw expressions for SMT/delta-check) */
    const char *requires_expr;
    const char *ensures_expr;
    const char *ensures_ok_expr;
    const char *ensures_err_expr;
    const char *inv_expr;
    const char *decreases_expr;
    const char *spec_body_expr;
    const char *unique_mod_expr; /* "OkEq" or observer expr over `ret` */
    /* Canonical typed contract ASTs compiled once per arithmetic mode. */
    DxNode *req_ast;
    DxNode *ens_ast;
    DxNode *ens_ok_ast;
    DxNode *ens_err_ast;
    int contracts_ast_mode;     /* -1 uncompiled, 0 BV, 1 math_int */
    WkyFuncEvidence evidence;   /* per-property verification evidence (replaces sole is_verified) */
    int math_fn_admitted;       /* 1 ONLY after math fn passes purity, totality & trap-freedom checks */
    WkyInferredSummary *inferred_summary; /* verified private-helper summary (never alters public requires) */
    char proof_digest[65];      /* SHA-256 of verification evidence (empty if unverified) */
    int depth_bound_proved;     /* transient flag set ONLY when @max_depth(K) is formally discharged */
    const char *target_feature; /* @target("avx2"|"avx512f"|"neon"|"sse4.2") */
    int is_kernel;              /* @kernel scalar function fused over tensors */
    const MirGenericFunction *generic_template;
    uint64_t generic_values[8];
    const char *type_params[8];
    uint32_t type_param_count;
    /* Per-function inferred/verified facts for diagnostics */
    struct MirFunc *next;
};

/* --- Diagnostics (structured, never calls exit() inside src/mir/) --- */
typedef enum {
    MIR_ERR_STRUCTURAL = 1,
    MIR_ERR_OWNERSHIP,
    MIR_ERR_EXCLUSIVITY,
    MIR_ERR_ORIGIN_ESCAPE,
    MIR_ERR_ORIGIN_LOCK,
    MIR_ERR_ORIGIN_BOUNDARY,
    MIR_ERR_DISJOINTNESS,
    MIR_ERR_REENTRANCY,
    MIR_ERR_SEND_ORIGIN,
    MIR_ERR_HYGIENE,
    MIR_ERR_CONCURRENCY
} MirDiagCode;

typedef struct MirGlobal {
    const char *name;
    MirType *type;
    uint32_t line;
    int is_const;
    int is_pub;
    int init_kind;              /* 0=zero, 1=int, 2=float, 3=str */
    int64_t init_int;
    uint64_t init_int_hi;
    int has_init_int_hi;
    double init_float;
    const char *init_str;
    size_t init_str_len;
    struct MirGlobal *next;
} MirGlobal;

typedef struct MirRefinement {
    const char *name;
    MirType *base_type;
    const char *pred_expr;
    uint32_t line;
    struct MirRefinement *next;
} MirRefinement;

enum {
    WKY_LEAN_FALLBACK_OFF = 0,
    WKY_LEAN_FALLBACK_AUTO = 1,
    WKY_LEAN_FALLBACK_REQUIRE = 2
};

struct MirModule {
    Arena *arena;
    const char *name;
    const char *source_file;    /* primary .wky source path for diagnostics & Lean provenance */
    const char *package_name;
    int is_spec_package;
    int is_proof_only;
    int strict_cert;            /* enforce hard anti-gaming rules in mir_verify */
    int release_mode;           /* --release: strict_cert + verify_all + no cache + full policy gate */
    const char *target_abi;     /* optional target triple/ABI identity pinned into cache & manifest */
    const char *target_simd_feature; /* optional --simd-target override (neon|sse4.2|avx2|avx512f) */
    uint32_t target_simd_bytes; /* resolved native vector byte width (16, 32, or 64) */
    int verify_all;             /* treat all non-extern functions as @no_abort (+ @total unless @partial) */
    int verify_contracts;       /* contract_check will run on this module */
    int lean_fallback_mode;     /* 0=off, 1=auto (nested rec -> Lean 4), 2=require (all @induction/rec -> Lean 4) */
    const char *lean_fallback_cache_dir;
    const char *lean_fallback_proof;
    int lean_fallback_no_cache;
    const char *source_path;    /* primary source path for companion <stem>.proof.lean discovery */
    int explain_facts;          /* emit inferred-fact provenance diagnostics */
    int explain_contracts;      /* emit interprocedural summary & versioned call-site report */
    int reinstate_checks;       /* differential test mode: ignore proof flags & emit every check */
    WkyInferredCallSite *inferred_calls;
    uint32_t inferred_call_count;
    uint32_t inferred_call_cap;
    int draft_mode;             /* --draft CLI flag: disables trap elision & nsw/nuw unconditionally */
    int forbid_entry_traps;     /* Phase 2.1: reject any wrapper reaching __wky_precond_trap */
    int contracts_verified;     /* 1 ONLY after wky_verify_module_contracts returns WKY_CONTRACT_OK */
    int sanitize_thread;        /* attach LLVM sanitize_thread attribute for TSan */
    int uses_print;             /* 1 if print/println runtime helpers are called */
    int uses_torch;             /* 1 if program imports/uses PyTorch runtime (libwky_torch) */
    int runtime_external;       /* --runtime-mode=external */
    int debug_build;            /* -g DWARF debug info */
    int test_mode;              /* --test runner synthesis */
    int bounds_check_mode;      /* 2=safe (default), 1=always, -1=never */
    uint32_t cur_build_col;     /* transient parser column while lowering AST -> MIR */
    int emitting_ghost;         /* transient flag: tag newly created temps/insts as ghost */
    const char *cur_build_file; /* transient resolved file while lowering AST -> MIR */
    const char *today_iso;      /* "YYYY-MM-DD" for @experiment expiration checks */
    MirGlobal *globals;
    uint32_t global_count;
    MirStruct *structs;
    uint32_t struct_count;
    MirEnum *enums;
    uint32_t enum_count;
    MirRefinement *refinements;
    uint32_t refinement_count;
    MirFunc *funcs;
    uint32_t func_count;
    MirGenericFunction *generic_functions;
    uint32_t generic_func_template_count;
    uint32_t generic_struct_template_count;
    uint32_t next_type_id;
    int has_build_error;
    MirDiagCode build_err_code;
    uint32_t build_err_line;
    uint32_t build_err_col;
    const char *build_err_file;
    const char *build_err_fn;
    const char *build_err_msg;
};

struct MirDiagnostic {
    MirDiagCode code;
    uint32_t line;
    uint32_t col;
    uint32_t secondary_line;
    uint32_t secondary_col;
    const char *file;
    const char *func_name;
    const char *message;
    const char *secondary_msg;
    const char *note;
    struct MirDiagnostic *next;
};

struct MirDiagList {
    Arena *arena;
    MirDiagnostic *head;
    MirDiagnostic *tail;
    uint32_t count;
};

/* --- Core constructors & helpers (mir_core.c) --- */
MirModule *mir_module_new(Arena *arena, const char *name);
MirType *mir_type_prim(MirModule *m, MirTypeKind kind);
MirType *mir_type_owner(MirModule *m, MirType *inner);
MirType *mir_type_heap(MirModule *m, MirType *inner);
MirType *mir_type_shared(MirModule *m, MirType *inner, int is_atomic);
MirType *mir_type_atomic(MirModule *m, MirType *inner);
int mir_type_is_atomic_value(const MirType *t);
int mir_type_is_shareable(const MirModule *m, const MirType *t);
int mir_type_contains_atomic(const MirModule *m, const MirType *t);
int mir_type_size_lock_free(const MirType *t);
MirType *mir_type_view_ref(MirModule *m, MirOriginAccess access, MirType *inner);
MirType *mir_type_view_slice(MirModule *m, MirOriginAccess access, MirType *inner);
MirType *mir_type_stride(MirModule *m, MirOriginAccess access, MirType *inner);
MirType *mir_type_vec(MirModule *m, MirType *inner);
MirType *mir_type_array(MirModule *m, MirType *inner, uint64_t len);
MirType *mir_type_simd(MirModule *m, MirType *elem, uint64_t lanes, int is_native);
MirType *mir_type_simd_mask(MirModule *m, uint64_t lanes, int is_native);
MirType *mir_type_torch_handle(MirModule *m, MirTypeKind kind, const char *name);
int mir_type_is_torch_handle(const MirType *t);
int mir_verify_tensor_shapes(MirModule *m, MirDiagList *diags);
uint32_t wky_simd_native_bytes(const char *target_feature, const char *target_triple);
void wky_set_simd_target_feature(const char *feat);
const char *wky_get_simd_target_feature(void);
int mir_verify_simd_func(MirModule *m, MirFunc *fn, MirDiagList *diags);
MirType *mir_type_option(MirModule *m, MirType *inner);
MirType *mir_type_result(MirModule *m, MirType *ok, MirType *err);
MirType *mir_type_fault(MirModule *m, const char *kind_name);
MirType *mir_type_struct(MirModule *m, const char *name, int is_view);
MirType *mir_type_callback(MirModule *m, MirCallbackParam *params, uint32_t count,
                           MirType *ret, uint32_t *ret_from, uint32_t ret_from_count);
MirType *mir_type_box_lambda(MirModule *m, MirCallbackParam *params, uint32_t count,
                             MirType *ret, int lambda_kind, int has_effect_bound,
                             uint32_t effect_bound);
MirStruct *mir_add_struct(MirModule *m, const char *name, int is_view, int is_unique,
                          MirField *fields, uint32_t field_count);
MirStruct *mir_find_struct(const MirModule *m, const char *name);
MirRefinement *mir_add_refinement(MirModule *m, const char *name, MirType *base_type,
                                  const char *pred_expr, uint32_t line);
MirRefinement *mir_find_refinement(const MirModule *m, const char *name);
MirEnum *mir_add_enum(MirModule *m, const char *name, MirEnumVariant *variants,
                      uint32_t variant_count, int is_pub, uint32_t line);
MirEnum *mir_find_enum(const MirModule *m, const char *name);
MirEnumVariant *mir_find_enum_variant(const MirEnum *e, const char *variant_name);
void mir_compute_struct_flags(MirModule *m);
int mir_type_is_view(const MirModule *m, const MirType *t);
int mir_type_is_owner(const MirModule *m, const MirType *t);
int mir_type_is_unique(const MirModule *m, const MirType *t);
int mir_type_has_heap_drop(const MirModule *m, const MirType *t);
int mir_type_has_destructor(const MirModule *m, const MirType *t);
int mir_destructor_verified_for_caller(const MirModule *m, const MirFunc *caller, const MirFunc *dtor);
int mir_type_has_unverified_destructor(const MirModule *m, const MirFunc *caller, const MirType *t);
int mir_type_has_impure_destructor(const MirModule *m, const MirType *t);
int mir_type_drops_struct(const MirModule *m, const MirType *type, const MirStruct *s);
int mir_struct_has_inv(const MirModule *m, const MirStruct *s);
int mir_type_has_inv(const MirModule *m, const MirType *type);
int mir_module_has_inv(const MirModule *m);
int mir_func_may_drop_struct(const MirModule *m, const MirFunc *fn, const MirStruct *s);
const MirType *mir_resolve_path_type(const MirModule *m, const MirFunc *fn, const MirPath *path);
int mir_type_is_shared(const MirModule *m, const MirType *t);
int mir_type_is_send(const MirModule *m, const MirType *t);
int mir_type_is_copy(const MirModule *m, const MirType *t);
int mir_type_contains_owner(const MirModule *m, const MirType *t);
int mir_has_incomplete_generic_coverage(const MirModule *module);
int mir_infer_counted_loop(Arena *, const MirFunc *, uint32_t header, const unsigned char *in_loop,
                           const char **invariant, const char **decreases);
int mir_infer_interval_loop(Arena *, const MirFunc *, uint32_t header, const unsigned char *in_loop,
                             const char **invariant, const char **decreases, const char **refinement);
const char *mir_loop_prefix_candidate(Arena *, const MirFunc *, uint32_t header,
                                      const unsigned char *in_loop);
int mir_types_equal(const MirType *a, const MirType *b);
int mir_callback_sig_equal(const MirType *a, const MirType *b);
const char *mir_type_kind_name(MirTypeKind kind);
const char *wky_prop_status_str(WkyPropStatus status);

MirFunc *mir_add_func(MirModule *m, const char *name, MirType *ret_type, uint32_t line);
MirFunc *mir_find_func(const MirModule *m, const char *name);
uint32_t mir_add_local(MirModule *m, MirFunc *fn, const char *name, MirType *type,
                       int is_param, MirAccessMode mode, int decl_line);
uint32_t mir_add_block(MirModule *m, MirFunc *fn, const char *label);
MirInst *mir_emit(MirModule *m, MirFunc *fn, uint32_t block_id, MirInst inst);
void mir_set_from_deps(MirModule *m, MirFunc *fn, const MirFromDep *deps, uint32_t count);
void mir_set_holds_deps(MirModule *m, MirFunc *fn, const MirHoldsDep *deps, uint32_t count);

MirPath mir_path_local(uint32_t local_id);
MirPath mir_path_field(Arena *arena, MirPath base, uint32_t field_index);
MirPath mir_path_index(Arena *arena, MirPath base, MirSymExpr idx);
MirPath mir_path_range(Arena *arena, MirPath base, int64_t start, int64_t end);
MirPath mir_path_deref(Arena *arena, MirPath base);
int mir_path_equal(const MirPath *a, const MirPath *b);
int mir_path_is_prefix(const MirPath *prefix, const MirPath *full);
MirPath mir_path_clone(Arena *arena, const MirPath *src);

MirSymExpr mir_sym_const(int64_t v);
MirSymExpr mir_sym_local(uint32_t local_id);
MirSymExpr mir_sym_affine(uint32_t local_id, int64_t scale, int64_t offset);
MirSymExpr mir_sym_unknown(void);
int mir_sym_equal(const MirSymExpr *a, const MirSymExpr *b);

void mir_origin_set_init(MirOriginSet *s);
int mir_origin_set_add(Arena *arena, MirOriginSet *s, MirOrigin o);
int mir_origin_set_union(Arena *arena, MirOriginSet *dst, const MirOriginSet *src);
int mir_origin_equal(const MirOrigin *a, const MirOrigin *b);

void mir_diag_init(MirDiagList *list, Arena *arena);
void mir_diag_add(MirDiagList *list, MirDiagCode code, uint32_t line,
                  const char *func_name, const char *message, const char *note);
void mir_diag_add_span(MirDiagList *list, MirDiagCode code,
                       uint32_t line, uint32_t col,
                       uint32_t secondary_line, uint32_t secondary_col,
                       const char *secondary_msg,
                       const char *func_name, const char *message, const char *note);

/* --- Symbolic disjointness (mir_disjoint.c) --- */
/* Returns: 1 = proved disjoint, 0 = proved overlapping, -1 = unknown. */
int mir_sym_prove_ne(const MirSymExpr *a, const MirSymExpr *b, const MirFact *facts);
int mir_paths_disjoint(const MirPath *a, const MirPath *b, const MirFact *facts);
int mir_paths_may_overlap(const MirPath *a, const MirPath *b, const MirFact *facts);

/* --- Canonical printing, hashing & taint (mir_print.c, mir_hash.c) --- */
int mir_trust_runtime_builtin(const MirModule *mod, const MirFunc *fn);
uint32_t mir_func_taint_mask(const MirModule *m, const MirFunc *fn);
uint32_t mir_func_effect_mask(const MirModule *m, const MirFunc *fn);
void mir_effect_mask_format(uint32_t mask, char *buf, size_t cap);
int mir_find_effect_path(const MirModule *m, const MirFunc *fn, uint32_t want_mask,
                         char *buf, size_t cap);
char *mir_print_module(Arena *arena, const MirModule *m);
char *mir_print_func(Arena *arena, const MirFunc *fn);
char *mir_print_func_sig(Arena *arena, const MirFunc *fn);
char *mir_print_struct(Arena *arena, const MirStruct *s);
void mir_hash_func(const MirModule *m, const MirFunc *fn, char out_hex[65]);
void mir_hash_module(const MirModule *m, char out_hex[65]);

/* --- Verification & drop-elaboration passes --- */
int mir_check_ownership(const MirModule *m, const MirFunc *fn, MirDiagList *diags);
int mir_check_origins(const MirModule *m, const MirFunc *fn, MirDiagList *diags);
int mir_check_raw_captures(const MirModule *m, MirDiagList *diags);
int mir_verify_func(const MirModule *m, const MirFunc *fn, MirDiagList *diags);
int mir_verify_module(MirModule *m, MirDiagList *diags);
/* Run AFTER mir_verify_module: converts live/partial/maybe-moved END_SCOPE
 * and RET/FAULT_RET exits into deterministic MIR_OP_DROP instructions. */
void mir_elaborate_drops(MirModule *m);
void mir_range_opt(MirModule *m);

#endif
