#pragma once
/* Auto-split internal header for src/verify/qed_leaf.c (verbatim declarations). */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#ifndef PATH_MAX
#define PATH_MAX 4096
#endif

#include "still/qed_leaf.h"
#include "still/alethe_carcara.h"
#include "still/driver.h"
#include "support/sha256.h"
#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;

/* Cross-unit internal linkage declarations. */
void attach_wky_provenance(const WkyQedConfig *cfg, const char *raw_out,
                                  WkyQedReport *rep, char *err_buf, size_t err_cap);
int contains_challenge_namespace_shadow(const char *text);
int contains_forbidden_attr(const char *text);
int contains_forbidden_import(const char *text);
int contains_forbidden_option(const char *text);
int contains_word(const char *text, const char *word);
int copy_file_ro(const char *src, const char *dst);
void copy_helper_oleans_rec(const char *src_root, const char *rel,
                                   const char *dst_root,
                                   const char *excl1, const char *excl2);
void derive_mod_from_path(const char *path, char *out, size_t cap);
int file_sha256_hex(const char *path, char out_hex[65]);
int has_suffix(const char *s, const char *sfx);
int module_to_relpath(const char *mod, const char *ext, char *out, size_t cap);
void rm_rf_dir(const char *path);
int run_checker_cmd(char *const argv[], char *out, size_t out_cap);
int run_checker_cmd_cwd(char *const argv[], const char *cwd,
                               const char *lean_path_env,
                               char *out, size_t out_cap);
int run_checker_cmd_env(char *const argv[], const char *lean_path_env,
                               char *out, size_t out_cap);
int run_cmd_stdout_to_file_env(char *const argv[], const char *lean_path_env,
                                      const char *out_path,
                                      char *err_out, size_t err_cap);
int scan_challenge_sha256_headers(const char *raw, const char *expected_hex,
                                         int *lock_count_out, int *mismatch_out,
                                         int *hidden_in_block_out, int *after_code_out);
char *strip_lean_comments_and_strings(const char *src);
int tool_exists(const char *name);
WkyQedStatus verify_axioms_report(const char *path, char *err_buf, size_t err_cap);
int verify_pins_file(const char *pins_path, uint32_t *count_out,
                            char *err_buf, size_t err_cap);
