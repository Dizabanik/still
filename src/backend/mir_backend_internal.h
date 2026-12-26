#ifndef STILL_MIR_BACKEND_INTERNAL_H
#define STILL_MIR_BACKEND_INTERNAL_H

#include "still/mir_to_llvm.h"
#include "still/diagnostics.h"
#include <llvm-c/DebugInfo.h>
#include <llvm-c/Target.h>
#include <stdint.h>

typedef struct MirStructLayout {
    uint32_t destructor_flag_index;
    const MirStruct *ms;
    LLVMTypeRef llvm_ty;
    uint64_t size;
    uint64_t align;
    uint64_t *field_offsets;
    uint32_t *llvm_field_indices;
    struct MirStructLayout *next;
} MirStructLayout;

typedef struct MirEnumLayout {
    const MirEnum *en;
    LLVMTypeRef llvm_ty;
    uint64_t payload_words;
    struct MirEnumLayout *next;
} MirEnumLayout;

typedef struct MirDebugTypeEntry {
    const char *key;
    LLVMMetadataRef md;
    struct MirDebugTypeEntry *next;
} MirDebugTypeEntry;

typedef struct MirSiteFacts {
    unsigned instructions;
    unsigned branches;
    unsigned calls;
    const char *condition;
} MirSiteFacts;

typedef struct MirOptSite {
    unsigned id;
    const char *function;
    const char *kind;
    const char *detail;
    const char *omission;
    const char *file;
    uint32_t line;
    uint32_t col;
    MirSiteFacts before;
    MirSiteFacts after;
    struct MirOptSite *next;
} MirOptSite;

typedef struct MirAdaptedCb {
    const MirType *type;
    uint64_t id;
    const char *helper_name;
    const char *tramp_name;
    LLVMValueRef tramp_fn;
    LLVMTypeRef tramp_type;
    LLVMValueRef tramp_sret_fn;
    LLVMTypeRef tramp_sret_type;
    struct MirAdaptedCb *next;
} MirAdaptedCb;

typedef struct MirCodegen {
    Arena *arena;
    const MirModule *mir;
    const WkyEmitOpts *opts;
    LLVMContextRef ctx;
    LLVMModuleRef mod;
    LLVMBuilderRef builder;
    LLVMTargetDataRef target_data;
    LLVMTypeRef ptr_ty;
    LLVMTypeRef i1_ty;
    LLVMTypeRef i8_ty;
    LLVMTypeRef i32_ty;
    LLVMTypeRef i64_ty;
    LLVMValueRef trap_fn;
    LLVMValueRef precond_trap_fn;
    LLVMValueRef null_cb_trap_fn;
    LLVMValueRef abort_fn;
    LLVMValueRef calloc_fn;
    LLVMValueRef realloc_fn;
    LLVMValueRef free_fn;
    LLVMValueRef lock_acq_fn;
    LLVMValueRef lock_rel_fn;
    LLVMValueRef send_u64_fn;
    MirStructLayout *struct_layouts;
    MirEnumLayout *enum_layouts;
    MirAdaptedCb *adapted_cbs;
    /* DWARF (-g) state */
    LLVMDIBuilderRef di_builder;
    LLVMMetadataRef di_file;
    MirDebugTypeEntry *di_types;
    /* Optimization report state */
    MirOptSite *opt_sites;
    unsigned opt_site_count;
    unsigned str_seq;
    int in_secret_fn;
} MirCodegen;

/* Type & layout helpers in mir_to_llvm.c shared across backend modules */
LLVMTypeRef wky_cg_lower_type(MirCodegen *cg, const MirType *t);
MirStructLayout *wky_cg_struct_layout(MirCodegen *cg, const char *name);
MirEnumLayout *wky_cg_enum_layout(MirCodegen *cg, const char *name);
uint64_t wky_cg_type_size(MirCodegen *cg, const MirType *t);
uint64_t wky_cg_type_align(MirCodegen *cg, const MirType *t);
LLVMTypeRef wky_cg_slice_type(MirCodegen *cg);
LLVMTypeRef wky_cg_vec_type(MirCodegen *cg);
int wky_cg_return_via_sret_type(MirCodegen *cg, const MirType *ret_type,
                                int is_extern, int is_c_abi, const char *name);
int wky_cg_return_via_sret(MirCodegen *cg, const MirFunc *fn);
int wky_cg_pass_by_ptr(MirCodegen *cg, const MirType *t, MirAccessMode mode);
void wky_cg_match_module_target(MirCodegen *cg, LLVMModuleRef linked);

/* DWARF debug info (mir_debug.c) */
void wky_mir_di_init(MirCodegen *cg, const char *source_file);
void wky_mir_di_finalize(MirCodegen *cg);
void wky_mir_di_attach_func(MirCodegen *cg, LLVMValueRef ll_fn, const MirFunc *fn);
void wky_mir_di_set_loc(MirCodegen *cg, LLVMValueRef ll_fn, uint32_t line, uint32_t col);
void wky_mir_di_declare_local(MirCodegen *cg, LLVMValueRef ll_fn, LLVMValueRef slot,
                              const MirLocal *loc, unsigned arg_num);

/* C11 ABI bridge & --emit-c-header (mir_c_abi.c) */
int wky_mir_cb_needs_adapter(MirCodegen *cg, const MirType *cb_ty);
LLVMValueRef wky_mir_cb_emit_call(MirCodegen *cg, LLVMValueRef ll_fn, const MirType *cb_ty,
                                  LLVMValueRef target, LLVMValueRef *argv, unsigned argc);
LLVMValueRef wky_mir_cb_emit_call_ex(MirCodegen *cg, LLVMValueRef ll_fn, const MirType *cb_ty,
                                     LLVMValueRef target, LLVMValueRef *argv, unsigned argc,
                                     LLVMValueRef sret_dst);
LLVMValueRef wky_mir_cb_func_addr(MirCodegen *cg, const MirFunc *fn);
int wky_mir_emit_c_abi(MirCodegen *cg, char *err_buf, size_t err_cap);
int wky_mir_emit_c_header(MirCodegen *cg, const char *path, char *err_buf, size_t err_cap);

/* Optimization report & --emit-interface (mir_report.c) */
typedef struct MirOptSnapshot MirOptSnapshot;
LLVMMetadataRef wky_mir_report_site(MirCodegen *cg, const char *func_name,
                                    uint32_t line, uint32_t col,
                                    const char *kind, const char *detail,
                                    const char *omission);
void wky_mir_report_attach(MirCodegen *cg, LLVMValueRef inst, LLVMMetadataRef site);
MirOptSnapshot *wky_mir_report_snapshot(MirCodegen *cg);
int wky_mir_report_write(MirCodegen *cg, MirOptSnapshot *before, const char *pipeline,
                         char *err_buf, size_t err_cap);
int wky_mir_emit_interface(MirCodegen *cg, const char *path, char *err_buf, size_t err_cap);

#endif
