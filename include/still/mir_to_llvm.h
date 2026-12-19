#ifndef STILL_MIR_TO_LLVM_H
#define STILL_MIR_TO_LLVM_H

#include "still/mir.h"
#include <llvm-c/Core.h>
#include <llvm-c/TargetMachine.h>

/* Lower a verified wky_mir module directly to descriptor-free LLVM 21 IR:
 *   - owner<T>    -> raw ptr (deterministic malloc/free)
 *   - Vec<T>      -> { ptr, i64 len, i64 cap } (deterministic growable buffer)
 *   - read ref    -> readonly ptr (never noalias across shared reads)
 *   - mut ref     -> noalias ptr (soundly guaranteed by mir_ownership/mir_origins)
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

#endif
