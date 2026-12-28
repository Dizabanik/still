#ifndef STILL_MIR_TO_LLVM_H
#define STILL_MIR_TO_LLVM_H

#include "still/mir.h"
#include <llvm-c/Core.h>
#include <llvm-c/TargetMachine.h>
#include <stddef.h>

typedef struct WkyEmitOpts {
    int opt_level;                  /* 0..3 (default 2) */
    int enable_lto;
    int internalize_exe;            /* standalone executable: internalize non-main, non-@c_abi symbols */
    int emit_hash;
    int runtime_external;           /* --runtime-mode=external */
    int check_only;                 /* --check: verify IR only, emit zero files */
    const char *target_triple;      /* NULL = host triple */
    const char *target_cpu;         /* NULL = "generic", "native" = host CPU, or explicit LLVM CPU */
    const char *pgo_gen;
    const char *pgo_use;
    const char *ir_path;
    const char *bc_path;
    const char *obj_path;
    const char *published_obj_path; /* final name when obj_path is private to the linker */
    const char *c_header_path;
    const char *interface_path;
    const char *opt_report_path;
    const char *executable_path;    /* for collision check only */
    const char *deps_path;          /* for collision check only */
    const char *source_file;
    const char *source_hash_hex;
    char **import_deps;
    size_t import_dep_count;
    const char **native_bitcode;
    size_t native_bitcode_count;
} WkyEmitOpts;

/* Lower a verified wky_mir module directly to descriptor-free LLVM 21 IR:
 *   - unique struct / Heap<T> / owner<T> -> raw ptr / value (deterministic drop)
 *   - vec(T)      -> { ptr, i64 len, i64 cap } (deterministic growable buffer)
 *   - read ref    -> readonly ptr (never noalias across shared reads)
 *   - mut/out ref -> noalias ptr (soundly guaranteed by mir_ownership/mir_origins)
 *   - read/mut [] -> { ptr, i64 len }
 *   - ghost/proof -> erased to zero instructions
 *
 * Returns a newly created LLVMModuleRef on success, or NULL on error (writing
 * a concise message into err_buf). Caller disposes the module and context. */
LLVMModuleRef wky_mir_to_llvm(const MirModule *m, LLVMContextRef ctx,
                              const char *target_triple,
                              char *err_buf, size_t err_cap);

/* Verify, optimize (opt_level 0..3), and optionally emit IR (.ll) and/or a
 * native object file (.o). Returns 1 on success, 0 on failure. */
int wky_mir_optimize_and_emit(LLVMModuleRef mod, int opt_level,
                              const char *ir_path, const char *obj_path,
                              char *err_buf, size_t err_cap);

/* Unified default Whisky compilation backend: lowers MirModule -> LLVM IR
 * (with optional DWARF -g, !wky.site report tags, embedded wky_runtime,
 * C11 @c_abi adapters, native bitcode linking, optimization, --emit-c-header,
 * --emit-interface, --optimization-report, .bc/.ll/.o, and --emit-hash).
 * Writes normalized target triple into target_out (if non-NULL).
 * Returns 1 on success, 0 on error. */
int wky_mir_emit_all(const MirModule *m, const WkyEmitOpts *opts,
                     char *target_out, size_t target_cap,
                     char *err_buf, size_t err_cap);

#endif
