#ifndef STILL_MIR_BUILD_H
#define STILL_MIR_BUILD_H

#include "still/arena.h"
#include "still/ast.h"
#include "still/mir.h"

/* Lower a parsed Whisky AST into flat typed wky_mir without touching LLVM.
 * Unrecognized or legacy AST forms emit structured MIR_ERR_STRUCTURAL
 * diagnostics rather than aborting. */
MirModule *mir_build_from_ast(Arena *arena, const char *module_name,
                              ASTNode *root, MirDiagList *diags);

#endif
