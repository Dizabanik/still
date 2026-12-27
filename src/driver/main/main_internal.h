#pragma once
/* Auto-split internal header for src/driver/main.c (verbatim declarations). */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif

#include "still/arena.h"
#include "still/diagnostics.h"
#include "still/alethe_carcara.h"
#include "still/asm_gate.h"
#include "still/concurrency_check.h"
#include "still/contract_check.h"
#include "still/delta_check.h"
#include "still/genesis_check.h"
#include "still/lean_export.h"
#include "still/mesi_meter.h"
#include "still/driver.h"
#include "still/lexer.h"
#include "still/mir.h"
#include "still/mir_build.h"
#include "still/mir_interp.h"
#include "still/mir_to_llvm.h"
#include "still/package.h"
#include "still/parser.h"
#include "still/qed_leaf.h"
#include "still/release_manifest.h"
#include "still/spec_binder.h"
#include "still/vir.h"
#include "support/sha256.h"
#include <timbr.h>
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <spawn.h>
#include <sys/wait.h>
#include <sys/stat.h>
#include <unistd.h>
#include <errno.h>
#include <limits.h>

extern char **environ;

/* Cross-unit internal linkage declarations. */
int archive_object(const char *obj_path,const char *output);
void emit_verify_diag_json(const char *category, const char *code_str,
                                  const char *file, uint32_t line, uint32_t col,
                                  const char *func_name, const char *message,
                                  const char *counterexample, const char *hint,
                                  const char *sec_file, uint32_t sec_line, uint32_t sec_col,
                                  const char *sec_msg);
void emit_verify_diag_json_ex(const char *category, const char *outcome_category,
                                     const char *code_str,
                                     const char *file, uint32_t line, uint32_t col,
                                     const char *func_name, const char *message,
                                     const char *counterexample, const char *hint,
                                     const char *sec_file, uint32_t sec_line, uint32_t sec_col,
                                     const char *sec_msg);
int link_object(const char *obj_path,const char *output,int lto,int profile,const char *target,
                       char **link_inputs,int link_input_count,char **link_flags,
                       int link_flag_count,int link_cxx,int shared);
int verify_generic_templates(Arena *arena, MirModule *module, Parser *parser);
void load_generic_metadata(Arena *arena, MirModule *module, const Parser *parser);
MirModule *load_and_build_mir(Arena *a, const char *path, int strict_cert,
                                     const char *today_iso, MirDiagList *diags);
const char *mir_diag_code_str(MirDiagCode code, const char *message);
int mir_module_has_contract_annotations(const MirModule *m);
int mir_module_has_secret(const MirModule *m);
void parse_loc_prefix(const char *msg, uint32_t *line_out, uint32_t *col_out);
void print_source_line_snippet(FILE *out, const char *file_path,
                                      uint32_t line, uint32_t col);
char *resolve_manifest_rel(Arena *arena, const char *manifest_path, const char *rel);
int run_migrate_contracts(const char *src_path, const MirModule *mir);
int same_file(const char *left, const char *right);
void usage(const char *prog);
int verify_spec_package_for_impl(Arena *a, const char *impl_manifest,
                                        const WkyPackage *impl_pkg,
                                        char spec_hash_out[65]);
