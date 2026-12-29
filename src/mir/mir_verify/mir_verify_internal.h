#pragma once
/* Auto-split internal header for src/mir/mir_verify.c (verbatim declarations). */


#include "still/mir.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const MirFunc **items;
    const MirFunc *inline_buf[256];
    uint32_t count;
    uint32_t cap;
    int heap_owned;
} TaintVisited;
typedef struct {
    uint64_t bytes;
    int overflow;
    int has_dyn;
    int has_cycle;
} SpaceAcc;
typedef struct {
    const MirStruct *record;
    const MirEnum *tagged;
    unsigned char state; /* 0 unvisited, 1 active, 2 complete */
} LayoutNode;

/* Cross-unit internal linkage declarations. */
void check_c_signature(const MirModule *m, const MirFunc *fn, MirDiagList *diags);
void check_cleanup_partial_move(const MirModule *m, const MirFunc *fn, const MirPath *path,
                                       uint32_t line, MirDiagList *diags);
void check_cleanup_storage(const MirModule *m, const MirType *type, uint32_t line,
                                  const char *name, MirDiagList *diags);
int check_enum_tags(const MirModule *m, MirDiagList *diags);
void check_nominal_value_type(const MirFunc *fn, const MirType *dst, const MirType *src,
                                     uint32_t line, MirDiagList *diags);
int check_path_bounds(const MirModule *m, const MirFunc *fn, const MirPath *p, uint32_t line,
                             const char *what, MirDiagList *diags);
int check_struct_laws(const MirModule *m, MirDiagList *diags);
void check_type_defined(const MirModule *m, const MirType *t, uint32_t line,
                               const char *who, MirDiagList *diags, unsigned depth);
int check_value_layouts(const MirModule *m, MirDiagList *diags);
const char *find_unknown_alloc_effect(const MirModule *m, const MirFunc *fn, TaintVisited *visited);
int is_borrow_type(const MirType *type);
uint32_t mir_func_effect_mask(const MirModule *m, const MirFunc *fn);
int mir_func_has_global_access(const MirModule *m, const MirFunc *fn);
int mir_func_has_mutable_global_access(const MirModule *m, const MirFunc *fn);
int mir_func_has_thread_send(const MirModule *m, const MirFunc *fn);
int mir_func_has_trapping_alloc(const MirModule *m, const MirFunc *fn);
int mir_func_has_trapping_alloc_ex(const MirModule *m, const MirFunc *fn, int allow_proved_vec_edit);
int mir_func_has_unknown_alloc(const MirModule *m, const MirFunc *fn);
int mir_func_may_drop_struct(const MirModule *m, const MirFunc *fn, const MirStruct *s);
uint32_t mir_func_taint_mask(const MirModule *m, const MirFunc *fn);
const MirType *mir_resolve_path_type(const MirModule *m, const MirFunc *fn, const MirPath *p);
int mir_type_is_scalar(const MirType *t);
int path_crosses_readonly_view(const MirModule *m, const MirFunc *fn, const MirPath *path);
void space_alloc_dfs(const MirModule *m, const MirFunc *fn,
                            const MirFunc **stack, uint32_t depth, SpaceAcc *acc);
int taint_visited_add(TaintVisited *v, const MirFunc *fn);
int takes_unaligned_packed_address(const MirModule *m, const MirFunc *fn, const MirPath *path);
int type_has_mut_view(const MirModule *m, const MirType *t, uint32_t depth);
