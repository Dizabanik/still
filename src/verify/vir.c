#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/vir.h"
#include "still/alethe_carcara.h"
#include "still/delta_expr.h"
#include "support/sha256.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

const char *vir_ob_kind_name(VirObKind k) {
    switch (k) {
    case VIR_OB_OVERFLOW:      return "overflow";
    case VIR_OB_UNDERFLOW:     return "underflow";
    case VIR_OB_DIV0:          return "div0";
    case VIR_OB_INT_MIN_DIV:   return "int_min_div";
    case VIR_OB_SHIFT_OOB:     return "shift_oob";
    case VIR_OB_CAST_RANGE:    return "cast_range";
    case VIR_OB_ENSURES:       return "ensures";
    case VIR_OB_FAULT_ENSURES: return "fault_ensures";
    case VIR_OB_REQUIRES:      return "requires";
    case VIR_OB_INV_INIT:      return "inv_init";
    case VIR_OB_INV_PRESERVE:  return "inv_preserve";
    case VIR_OB_TERMINATION:   return "termination";
    case VIR_OB_BOUNDS:        return "bounds";
    case VIR_OB_DEPTH:         return "max_depth";
    case VIR_OB_REFINEMENT:    return "refinement";
    case VIR_OB_STRUCT_INV:    return "struct_inv";
    }
    return "unknown";
}

const char *vir_validate_status_name(VirValidateStatus st) {
    switch (st) {
    case VIR_VAL_OK:                    return "ok";
    case VIR_VAL_MISSING_OB:            return "missing_obligation";
    case VIR_VAL_DUPLICATE_OB:          return "duplicate_obligation";
    case VIR_VAL_SUBSTITUTED_OB:        return "substituted_obligation";
    case VIR_VAL_PREDICATE_MISMATCH:    return "predicate_mismatch";
    case VIR_VAL_PATH_COND_MISMATCH:    return "path_cond_mismatch";
    case VIR_VAL_STATE_MISMATCH:        return "state_mismatch";
    case VIR_VAL_UNAPPROVED_ASSUMPTION: return "unapproved_assumption";
    case VIR_VAL_STALE_EVIDENCE:        return "stale_evidence";
    case VIR_VAL_UNRESOLVED_OB:         return "unresolved_obligation";
    }
    return "unknown";
}

static char *vir_fmt(Arena *arena, const char *fmt, ...) {
    char stack[512];
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(stack, sizeof(stack), fmt, ap);
    va_end(ap);
    if (n < 0) { va_end(ap2); return arena_strdup(arena, ""); }
    if ((size_t)n < sizeof(stack)) { va_end(ap2); return arena_strdup(arena, stack); }
    char *buf = arena_alloc(arena, (size_t)n + 1);
    vsnprintf(buf, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    return buf;
}

static int mir_func_may_fault(const MirFunc *fn) {
    if (!fn || fn->is_extern) return 1;
    if (fn->ret_type && (fn->ret_type->kind == MIR_TY_RESULT || fn->ret_type->kind == MIR_TY_FAULT))
        return 1;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi)
        if (fn->blocks[bi].term.kind == MIR_TERM_FAULT_RET) return 1;
    return 0;
}

static int vir_scalar_info_ex(const MirType *ty, uint32_t *width_out, int *signed_out,
                              int *is_bool_out, int *is_float_out) {
    if (!ty) return 0;
    if (is_bool_out) *is_bool_out = 0;
    if (is_float_out) *is_float_out = 0;
    switch (ty->kind) {
    case MIR_TY_BOOL:
        if (width_out) *width_out = 1;
        if (signed_out) *signed_out = 0;
        if (is_bool_out) *is_bool_out = 1;
        return 1;
    case MIR_TY_I8:   if (width_out) *width_out = 8;  if (signed_out) *signed_out = 1; return 1;
    case MIR_TY_I16:  if (width_out) *width_out = 16; if (signed_out) *signed_out = 1; return 1;
    case MIR_TY_I32:  if (width_out) *width_out = 32; if (signed_out) *signed_out = 1; return 1;
    case MIR_TY_I64:  if (width_out) *width_out = 64; if (signed_out) *signed_out = 1; return 1;
    case MIR_TY_U8:
    case MIR_TY_CHAR: if (width_out) *width_out = 8;  if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_U16:  if (width_out) *width_out = 16; if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_U32:  if (width_out) *width_out = 32; if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_U64:  if (width_out) *width_out = 64; if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_F16:
    case MIR_TY_BF16:
        if (width_out) *width_out = 16;
        if (signed_out) *signed_out = 1;
        if (is_float_out) *is_float_out = 1;
        return 1;
    case MIR_TY_F32:
        if (width_out) *width_out = 32;
        if (signed_out) *signed_out = 1;
        if (is_float_out) *is_float_out = 1;
        return 1;
    case MIR_TY_F64:
        if (width_out) *width_out = 64;
        if (signed_out) *signed_out = 1;
        if (is_float_out) *is_float_out = 1;
        return 1;
    default: return 0;
    }
}

static int vir_scalar_info(const MirType *ty, uint32_t *width_out, int *signed_out, int *is_bool_out) {
    return vir_scalar_info_ex(ty, width_out, signed_out, is_bool_out, NULL);
}

#define VIR_SCALAR_ARR_MAX 16u

static int vir_struct_info(const MirModule *mod, const MirType *ty, const MirStruct **st_out) {
    if (!mod || !ty || ty->kind != MIR_TY_STRUCT || !ty->name) return 0;
    const MirStruct *st = mir_find_struct(mod, ty->name);
    if (!st || st->is_opaque || st->field_count == 0 || st->field_count > VIR_SCALAR_ARR_MAX) return 0;
    for (uint32_t fi = 0; fi < st->field_count; ++fi) {
        if (!vir_scalar_info_ex(st->fields[fi].type, NULL, NULL, NULL, NULL)) return 0;
    }
    if (st_out) *st_out = st;
    return 1;
}

static int vir_array_info(const MirType *ty, uint64_t *len_out, uint32_t *ew_out, int *esgn_out, int *ebool_out) {
    if (!ty || ty->kind != MIR_TY_ARRAY || !ty->inner || ty->array_len == 0) return 0;
    if (!vir_scalar_info(ty->inner, ew_out, esgn_out, ebool_out)) return 0;
    if (len_out) *len_out = ty->array_len;
    return 1;
}

static int vir_static_call_depth(const MirModule *mod, const MirFunc *fn,
                                 const MirFunc **stack, uint32_t depth,
                                 unsigned long long *max_out) {
    for (uint32_t i = 0; i < depth; ++i)
        if (stack[i] == fn) return 0;
    stack[depth] = fn;
    unsigned long long cur = 1;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
            const MirInst *in = &fn->blocks[bi].insts[ii];
            if (in->op != MIR_OP_CALL || !in->callee_name) continue;
            const MirFunc *c = mir_find_func(mod, in->callee_name);
            if (!c) continue;
            unsigned long long sub = 0;
            if (!vir_static_call_depth(mod, c, stack, depth + 1, &sub)) return 0;
            if (sub + 1 > cur) cur = sub + 1;
        }
    }
    *max_out = cur;
    return 1;
}

static void int_bounds_signed(uint32_t w, int64_t *lo, int64_t *hi) {
    if (w == 8)       { *lo = INT8_MIN;  *hi = INT8_MAX;  }
    else if (w == 16) { *lo = INT16_MIN; *hi = INT16_MAX; }
    else if (w == 32) { *lo = INT32_MIN; *hi = INT32_MAX; }
    else              { *lo = INT64_MIN; *hi = INT64_MAX; }
}

static uint64_t int_max_unsigned(uint32_t w) {
    if (w == 8)  return UINT8_MAX;
    if (w == 16) return UINT16_MAX;
    if (w == 32) return UINT32_MAX;
    return UINT64_MAX;
}

static const char *smt_int_lit(Arena *arena, int64_t v) {
    if (v >= 0) return vir_fmt(arena, "%lld", (long long)v);
    if (v == INT64_MIN) return arena_strdup(arena, "(- 9223372036854775808)");
    return vir_fmt(arena, "(- %lld)", (long long)(-v));
}

static const char *smt_uint_lit(Arena *arena, uint64_t v) {
    return vir_fmt(arena, "%llu", (unsigned long long)v);
}

void vir_compute_func_mir_sha256(Arena *arena, const MirFunc *fn, char out_hex[65]) {
    char *mir_txt = mir_print_func(arena, fn);
    char *sig_txt = mir_print_func_sig(arena, fn);
    size_t sl = strlen(sig_txt), ml = strlen(mir_txt);
    char *buf = malloc(sl + ml + 32);
    if (!buf) { memset(out_hex, '0', 64); out_hex[64] = '\0'; return; }
    int hdr = snprintf(buf, sl + ml + 32, "wky_vir_mir v%u\n", WKY_MIR_CHECKER_VERSION);
    memcpy(buf + hdr, sig_txt, sl);
    memcpy(buf + hdr + sl, mir_txt, ml);
    still_sha256_hex((const unsigned char *)buf, (size_t)hdr + sl + ml, out_hex);
    free(buf);
}

typedef struct {
    const char *sym;
    uint32_t width;
    int is_signed;
    int is_bool;
    int is_float;
    int is_array;
    int is_scalar_arr;
    int is_struct;
    const MirStruct *st;
    uint64_t array_len;
    const char *elems[VIR_SCALAR_ARR_MAX];
    int valid;
} VirVal;

static const char *vir_arr_sort_str(Arena *arena, uint32_t ew, int ebool) {
    return vir_fmt(arena, "(Array (_ BitVec 64) %s)",
                   ebool ? "Bool" : vir_fmt(arena, "(_ BitVec %u)", ew));
}

static int vir_proj_idx64(Arena *arena, const MirSymExpr *ix, uint32_t lc,
                          const VirVal *vals, const char **out_idx64) {
    if (!ix) return 0;
    if (ix->kind == MIR_SYM_CONST && ix->value >= 0) {
        *out_idx64 = vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)ix->value);
        return 1;
    }
    if (ix->kind == MIR_SYM_LOCAL && ix->local_id < lc &&
        vals[ix->local_id].valid && !vals[ix->local_id].is_array && !vals[ix->local_id].is_bool) {
        uint32_t w = vals[ix->local_id].width;
        if (w == 64) *out_idx64 = vals[ix->local_id].sym;
        else if (w < 64) *out_idx64 = vir_fmt(arena, "((_ zero_extend %u) %s)", 64u - w, vals[ix->local_id].sym);
        else return 0;
        return 1;
    }
    return 0;
}

typedef struct {
    uint32_t from_bb;
    const char *pc;
    uint32_t assume;
    VirVal *vals;
} VirEdge;

typedef struct {
    VirObligation *items;
    uint32_t count;
    uint32_t cap;
} VirObVec;

static void virobvec_push(VirObVec *v, VirObligation ob) {
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2 : 16;
        VirObligation *ni = realloc(v->items, sizeof(*ni) * nc);
        if (!ni) abort();
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->count++] = ob;
}

typedef struct {
    const char **items;
    uint32_t count;
    uint32_t cap;
} StrArr;

static void strarr_push(StrArr *v, const char *s) {
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2 : 32;
        const char **ni = realloc(v->items, sizeof(*ni) * nc);
        if (!ni) abort();
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->count++] = s;
}

static void compute_state_digest(uint32_t lc, const VirVal *entry_vals, const VirVal *cur_vals,
                                 char out_hex[65]) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) { memset(out_hex, '0', 64); out_hex[64] = '\0'; return; }
    for (uint32_t i = 0; i < lc; ++i) {
        fprintf(f, "e%u:%d:%u:%d:%d:%s|", i, entry_vals[i].valid, entry_vals[i].width,
                entry_vals[i].is_signed, entry_vals[i].is_bool,
                entry_vals[i].valid ? entry_vals[i].sym : "-");
    }
    fputc('\n', f);
    for (uint32_t i = 0; i < lc; ++i) {
        fprintf(f, "c%u:%d:%u:%d:%d:%s|", i, cur_vals[i].valid, cur_vals[i].width,
                cur_vals[i].is_signed, cur_vals[i].is_bool,
                cur_vals[i].valid ? cur_vals[i].sym : "-");
    }
    fclose(f);
    still_sha256_hex((const unsigned char *)buf, sz, out_hex);
    free(buf);
}

/* --- Natural-loop analysis (dominators + backedges + mod_locals) --- */
typedef struct {
    uint32_t header_bb;
    unsigned char *in_loop;    /* [nb] */
    unsigned char *mod_locals; /* [lc] */
    const char *inv_expr;
    const char *dec_expr;
    const char *entry_dec_smt;
    int dec_checked;
} VirLoop;

static int vir_struct_has_inv(const MirStruct *st) {
    return st && st->inv_expr && st->inv_expr[0];
}

static int vir_build_ref_pred(Arena *arena, const MirModule *mod, const char *ref_name,
                              const VirVal *v, VirArithMode mode,
                              const char **pred_out, char *err_buf, size_t err_cap) {
    const MirRefinement *rf = mir_find_refinement(mod, ref_name);
    if (!rf || !rf->pred_expr || !rf->base_type) {
        snprintf(err_buf, err_cap, "vir: unknown refinement type '%s' (fail-closed)", ref_name ? ref_name : "?");
        return 0;
    }
    if (!v || !v->valid || v->is_float || v->is_array || v->is_struct) {
        snprintf(err_buf, err_cap, "vir: cannot check refinement '%s' on unmodeled/non-scalar value", ref_name);
        return 0;
    }
    DxSort bs;
    if (!dx_sort_from_mir_type(rf->base_type, mode == VIR_ARITH_MATH_INT, &bs)) {
        snprintf(err_buf, err_cap, "vir: unsupported refinement base type for '%s'", ref_name);
        return 0;
    }
    DxVar dv = { .name = "it", .sort = bs, .mir_type = rf->base_type };
    DxNode *pn = NULL; int esc = 0;
    if (!dx_parse_and_check(arena, mod, rf->pred_expr, &dv, 1, mode == VIR_ARITH_MATH_INT, 0, 1,
                            &pn, NULL, &esc, err_buf, err_cap))
        return 0;
    DxNode nd = { .kind = DX_VAR, .name = v->sym, .is_raw_smt = 1, .sort = bs };
    DxSubst sub = { .name = "it", .expr = &nd };
    char *buf = NULL; size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return 0;
    dx_emit_smt(f, pn, "v_", &sub, 1);
    fclose(f);
    *pred_out = arena_strdup(arena, buf);
    free(buf);
    return 1;
}

static int vir_build_struct_inv_pred(Arena *arena, const MirModule *mod, const MirStruct *st,
                                     const VirVal *v, VirArithMode mode,
                                     const char **pred_out, char *err_buf, size_t err_cap) {
    if (!vir_struct_has_inv(st)) { *pred_out = NULL; return 1; }
    if (!v || !v->valid || !v->is_struct || !v->st) {
        snprintf(err_buf, err_cap, "vir: cannot check struct @inv on unmodeled '%s'", st->name ? st->name : "?");
        return 0;
    }
    DxVar *vars = arena_alloc(arena, sizeof(*vars) * st->field_count);
    DxSubst *subs = arena_alloc(arena, sizeof(*subs) * st->field_count);
    DxNode *nds = arena_alloc(arena, sizeof(*nds) * st->field_count);
    uint32_t vc = 0;
    for (uint32_t fi = 0; fi < st->field_count; ++fi) {
        DxSort fs;
        if (!dx_sort_from_mir_type(st->fields[fi].type, mode == VIR_ARITH_MATH_INT, &fs)) continue;
        if (!v->elems[fi]) {
            snprintf(err_buf, err_cap, "vir: uninitialized field '%s.%s' checking @inv",
                     st->name ? st->name : "?", st->fields[fi].name ? st->fields[fi].name : "?");
            return 0;
        }
        vars[vc] = (DxVar){ .name = st->fields[fi].name, .sort = fs, .mir_type = st->fields[fi].type };
        nds[vc] = (DxNode){ .kind = DX_VAR, .name = v->elems[fi], .is_raw_smt = 1, .sort = fs };
        subs[vc] = (DxSubst){ .name = st->fields[fi].name, .expr = &nds[vc] };
        vc++;
    }
    DxNode *in_ = NULL; int esc = 0;
    if (!dx_parse_and_check(arena, mod, st->inv_expr, vars, vc, mode == VIR_ARITH_MATH_INT, 0, 1,
                            &in_, NULL, &esc, err_buf, err_cap))
        return 0;
    char *buf = NULL; size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return 0;
    dx_emit_smt(f, in_, "v_", subs, vc);
    fclose(f);
    *pred_out = arena_strdup(arena, buf);
    free(buf);
    return 1;
}

static int vir_struct_all_fields_valid(const VirVal *v) {
    if (!v || !v->is_struct || !v->st) return 0;
    for (uint32_t fi = 0; fi < v->st->field_count; ++fi)
        if (!v->elems[fi]) return 0;
    return 1;
}

static void vir_try_synth_canon_for(Arena *arena, const MirFunc *fn, VirLoop *lp) {
    if (!fn || !lp || (lp->inv_expr && lp->inv_expr[0])) return;
    uint32_t lc = fn->local_count, nb = fn->block_count;
    const MirBlock *hb = &fn->blocks[lp->header_bb];
    if (hb->term.kind != MIR_TERM_COND_BR) return;
    uint32_t body_bb = hb->term.target;
    if (body_bb >= nb || !lp->in_loop[body_bb] || body_bb == lp->header_bb) return;
    if (hb->term.else_target < nb && lp->in_loop[hb->term.else_target]) return;
    /* Follow linear body chain (handles both 1-block `while` and 2-block `for_body -> for_step`). */
    uint32_t chain[8]; uint32_t chain_cnt = 0;
    uint32_t cur_b = body_bb;
    while (cur_b != lp->header_bb) {
        if (cur_b >= nb || !lp->in_loop[cur_b] || chain_cnt >= 8u) return;
        for (uint32_t k = 0; k < chain_cnt; ++k) if (chain[k] == cur_b) return;
        chain[chain_cnt++] = cur_b;
        const MirTerm *bt = &fn->blocks[cur_b].term;
        if (bt->kind != MIR_TERM_BR) return;
        cur_b = bt->target;
    }
    if (chain_cnt == 0) return;
    uint32_t in_cnt_tot = 1u + chain_cnt;
    uint32_t loop_tot = 0;
    for (uint32_t b = 0; b < nb; ++b) if (lp->in_loop[b]) loop_tot++;
    if (loop_tot != in_cnt_tot) return;
    const MirInst *cmp_in = NULL;
    for (uint32_t ii = 0; ii < hb->inst_count; ++ii) {
        const MirInst *in = &hb->insts[ii];
        if (in->op == MIR_OP_CMP && in->dst_local == hb->term.cond_local &&
            in->has_src_path && in->has_src2_path &&
            in->src_path.proj_count == 0 && in->src2_path.proj_count == 0 &&
            (in->sub_op == MIR_CMP_LT || in->sub_op == MIR_CMP_LE ||
             in->sub_op == MIR_CMP_GT || in->sub_op == MIR_CMP_GE))
            cmp_in = in;
    }
    if (!cmp_in) return;
    uint32_t iv = cmp_in->src_path.root_local, hi = cmp_in->src2_path.root_local;
    if (iv >= lc || hi >= lc || !lp->mod_locals[iv] || lp->mod_locals[hi]) return;
    if (!fn->locals[iv].name || !fn->locals[hi].name || fn->locals[iv].is_temp || fn->locals[hi].is_temp) return;
    int asc = (cmp_in->sub_op == MIR_CMP_LT || cmp_in->sub_op == MIR_CMP_LE);
    int64_t step = 0;
    uint32_t acc_lids[8]; int64_t acc_deltas[8]; uint32_t acc_cnt = 0;
    int64_t tmp_const[256]; unsigned char tmp_is_c[256];
    memset(tmp_is_c, 0, sizeof(tmp_is_c));
    for (uint32_t ci = 0; ci < chain_cnt; ++ci) {
        const MirBlock *bb = &fn->blocks[chain[ci]];
        for (uint32_t ii = 0; ii < bb->inst_count; ++ii) {
            const MirInst *in = &bb->insts[ii];
            if (in->op == MIR_OP_CONST_INT && in->dst_local < 256u) {
                tmp_const[in->dst_local] = in->int_imm; tmp_is_c[in->dst_local] = 1;
            } else if ((in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP) &&
                       (in->sub_op == MIR_BIN_ADD || in->sub_op == MIR_BIN_SUB) &&
                       in->has_src_path && in->has_src2_path &&
                       in->src_path.proj_count == 0 && in->src2_path.proj_count == 0 &&
                       in->src2_path.root_local < 256u && tmp_is_c[in->src2_path.root_local]) {
                uint32_t base = in->src_path.root_local;
                int64_t d = (in->sub_op == MIR_BIN_ADD) ? tmp_const[in->src2_path.root_local]
                                                        : -tmp_const[in->src2_path.root_local];
                uint32_t dst = in->dst_local;
                if (ii + 1 < bb->inst_count && bb->insts[ii + 1].op == MIR_OP_STORE &&
                    bb->insts[ii + 1].has_dst_path && bb->insts[ii + 1].dst_path.proj_count == 0 &&
                    bb->insts[ii + 1].has_src_path && bb->insts[ii + 1].src_path.proj_count == 0 &&
                    bb->insts[ii + 1].src_path.root_local == dst) {
                    dst = bb->insts[ii + 1].dst_path.root_local;
                }
                if (dst == iv && base == iv) {
                    if (step != 0) return;
                    step = d;
                } else if (dst == base && dst < lc && fn->locals[dst].name && !fn->locals[dst].is_temp &&
                           dst != iv && acc_cnt < 8u && d != 0) {
                    acc_lids[acc_cnt] = dst; acc_deltas[acc_cnt] = d; acc_cnt++;
                }
            }
        }
    }
    if ((asc && step != 1) || (!asc && step != -1)) return;
    uint32_t pre_bb = UINT32_MAX;
    for (uint32_t p = 0; p < nb; ++p) {
        if (lp->in_loop[p]) continue;
        const MirTerm *pt = &fn->blocks[p].term;
        if ((pt->kind == MIR_TERM_BR && pt->target == lp->header_bb) ||
            (pt->kind == MIR_TERM_COND_BR && (pt->target == lp->header_bb || pt->else_target == lp->header_bb))) {
            if (pre_bb != UINT32_MAX) return;
            pre_bb = p;
        }
    }
    if (pre_bb == UINT32_MAX) return;
    int64_t pre_c[256]; unsigned char pre_is_c[256];
    memset(pre_is_c, 0, sizeof(pre_is_c));
    const MirBlock *pb = &fn->blocks[pre_bb];
    int has_loop_index_marker = 0;
    for (uint32_t ii = 0; ii < pb->inst_count; ++ii) {
        const MirInst *in = &pb->insts[ii];
        if (in->op == MIR_OP_LOOP_INDEX && in->dst_local == iv) {
            has_loop_index_marker = 1;
        } else if (in->op == MIR_OP_CONST_INT && in->dst_local < 256u) {
            pre_c[in->dst_local] = in->int_imm; pre_is_c[in->dst_local] = 1;
        } else if ((in->op == MIR_OP_STORE || in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE) &&
                   in->has_src_path && in->src_path.proj_count == 0 && in->src_path.root_local < 256u) {
            uint32_t dl = (in->op == MIR_OP_STORE && in->has_dst_path && in->dst_path.proj_count == 0)
                              ? in->dst_path.root_local : in->dst_local;
            if (dl < 256u) { pre_is_c[dl] = pre_is_c[in->src_path.root_local]; pre_c[dl] = pre_c[in->src_path.root_local]; }
        }
    }
    if (!has_loop_index_marker || iv >= 256u || !pre_is_c[iv]) return;
    int64_t lo = pre_c[iv];
    char inv[1024];
    int pos = 0;
    const char *ivn = fn->locals[iv].name, *hin = fn->locals[hi].name;
    if (asc) pos = snprintf(inv, sizeof(inv), "%lld <= %s && %s <= %s", (long long)lo, ivn, ivn, hin);
    else pos = snprintf(inv, sizeof(inv), "%s <= %s && %s <= %lld", hin, ivn, ivn, (long long)lo);
    for (uint32_t k = 0; k < acc_cnt && (size_t)pos + 64 < sizeof(inv); ++k) {
        if (acc_lids[k] >= 256u || !pre_is_c[acc_lids[k]]) continue;
        int64_t a0 = pre_c[acc_lids[k]], d = acc_deltas[k];
        const char *an = fn->locals[acc_lids[k]].name;
        const char *diff = asc ? vir_fmt(arena, "(%s - %lld)", ivn, (long long)lo)
                               : vir_fmt(arena, "(%lld - %s)", (long long)lo, ivn);
        if (d == 1) pos += snprintf(inv + pos, sizeof(inv) - (size_t)pos, " && %s == %lld + %s", an, (long long)a0, diff);
        else if (d == -1) pos += snprintf(inv + pos, sizeof(inv) - (size_t)pos, " && %s == %lld - %s", an, (long long)a0, diff);
        else if (d > 0) pos += snprintf(inv + pos, sizeof(inv) - (size_t)pos, " && %s == %lld + %lld * %s", an, (long long)a0, (long long)d, diff);
        else pos += snprintf(inv + pos, sizeof(inv) - (size_t)pos, " && %s == %lld - %lld * %s", an, (long long)a0, (long long)(-d), diff);
    }
    lp->inv_expr = arena_strdup(arena, inv);
    lp->dec_expr = asc ? vir_fmt(arena, "%s - %s", hin, ivn) : vir_fmt(arena, "%s - %s", ivn, hin);
}

static void find_vir_loops(Arena *arena, const MirFunc *fn, VirLoop **loops_out, uint32_t *cnt_out) {
    uint32_t nb = fn->block_count, lc = fn->local_count;
    *loops_out = NULL; *cnt_out = 0;
    if (nb == 0) return;

    /* Iterative dominator sets: dom[b * nb + d] = 1 iff d dominates b. */
    unsigned char *dom = calloc((size_t)nb * nb, 1);
    for (uint32_t b = 0; b < nb; ++b) {
        if (b == 0) dom[0 * nb + 0] = 1;
        else memset(dom + (size_t)b * nb, 1, nb);
    }
    int changed = 1;
    while (changed) {
        changed = 0;
        for (uint32_t b = 1; b < nb; ++b) {
            unsigned char *cur = calloc(nb, 1);
            int has_pred = 0;
            for (uint32_t p = 0; p < nb; ++p) {
                const MirTerm *t = &fn->blocks[p].term;
                int edge = (t->kind == MIR_TERM_BR && t->target == b) ||
                           (t->kind == MIR_TERM_COND_BR && (t->target == b || t->else_target == b));
                if (!edge) continue;
                if (!has_pred) { memcpy(cur, dom + (size_t)p * nb, nb); has_pred = 1; }
                else {
                    for (uint32_t d = 0; d < nb; ++d) cur[d] &= dom[(size_t)p * nb + d];
                }
            }
            if (has_pred) cur[b] = 1;
            else memset(cur, 0, nb);
            if (memcmp(cur, dom + (size_t)b * nb, nb) != 0) {
                memcpy(dom + (size_t)b * nb, cur, nb);
                changed = 1;
            }
            free(cur);
        }
    }

    VirLoop *loops = NULL;
    uint32_t lcnt = 0;
    for (uint32_t u = 0; u < nb; ++u) {
        const MirTerm *t = &fn->blocks[u].term;
        uint32_t succ[2]; uint32_t ns = 0;
        if (t->kind == MIR_TERM_BR && t->target < nb) succ[ns++] = t->target;
        else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < nb) succ[ns++] = t->target;
            if (t->else_target < nb && t->else_target != t->target) succ[ns++] = t->else_target;
        }
        for (uint32_t s = 0; s < ns; ++s) {
            uint32_t h = succ[s];
            if (!dom[(size_t)u * nb + h]) continue; /* not a backedge */
            int idx = -1;
            for (uint32_t li = 0; li < lcnt; ++li)
                if (loops[li].header_bb == h) { idx = (int)li; break; }
            if (idx < 0) {
                VirLoop *nl = arena_alloc(arena, sizeof(VirLoop) * (lcnt + 1));
                if (lcnt) memcpy(nl, loops, sizeof(VirLoop) * lcnt);
                loops = nl;
                idx = (int)lcnt++;
                memset(&loops[idx], 0, sizeof(VirLoop));
                loops[idx].header_bb = h;
                loops[idx].in_loop = arena_alloc(arena, nb);
                memset(loops[idx].in_loop, 0, nb);
                loops[idx].in_loop[h] = 1;
                loops[idx].mod_locals = lc ? arena_alloc(arena, lc) : NULL;
                if (lc) memset(loops[idx].mod_locals, 0, lc);
                loops[idx].inv_expr = fn->blocks[h].loop_invariant_expr;
                loops[idx].dec_expr = fn->blocks[h].loop_decreases_expr;
            }
            /* Reverse DFS from u stopping at h. */
            uint32_t *stk = malloc(sizeof(uint32_t) * nb);
            uint32_t sp = 0;
            if (!loops[idx].in_loop[u]) { loops[idx].in_loop[u] = 1; stk[sp++] = u; }
            while (sp > 0) {
                uint32_t cur = stk[--sp];
                for (uint32_t p = 0; p < nb; ++p) {
                    const MirTerm *pt = &fn->blocks[p].term;
                    int edge = (pt->kind == MIR_TERM_BR && pt->target == cur) ||
                               (pt->kind == MIR_TERM_COND_BR && (pt->target == cur || pt->else_target == cur));
                    if (edge && !loops[idx].in_loop[p]) {
                        loops[idx].in_loop[p] = 1;
                        stk[sp++] = p;
                    }
                }
            }
            free(stk);
        }
    }
    free(dom);

    /* Compute mod_locals for every loop. */
    for (uint32_t li = 0; li < lcnt; ++li) {
        for (uint32_t b = 0; b < nb; ++b) {
            if (!loops[li].in_loop[b]) continue;
            const MirBlock *blk = &fn->blocks[b];
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                if (in->is_ghost) continue;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    loops[li].mod_locals[in->dst_local] = 1;
                if (in->has_dst_path && in->dst_path.root_local < lc)
                    loops[li].mod_locals[in->dst_path.root_local] = 1;
                if (in->op == MIR_OP_CALL) {
                    for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                        if ((in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT) &&
                            in->args[ai].path.root_local < lc)
                            loops[li].mod_locals[in->args[ai].path.root_local] = 1;
                    }
                }
            }
        }
    }
    for (uint32_t i = 0; i < lcnt; ++i)
        vir_try_synth_canon_for(arena, fn, &loops[i]);
    *loops_out = loops;
    *cnt_out = lcnt;
}

static int find_loop_by_header(const VirLoop *loops, uint32_t lcnt, uint32_t b) {
    for (uint32_t i = 0; i < lcnt; ++i)
        if (loops[i].header_bb == b) return (int)i;
    return -1;
}

static int find_backedge_loop(const VirLoop *loops, uint32_t lcnt, uint32_t from, uint32_t to) {
    for (uint32_t i = 0; i < lcnt; ++i)
        if (loops[i].header_bb == to && loops[i].in_loop[from]) return (int)i;
    return -1;
}

/* Topological ordering ignoring loop backedges. */
static int topo_with_loops(const MirFunc *fn, const VirLoop *loops, uint32_t lcnt,
                           uint32_t *order_out, uint32_t *n_out,
                           char *err_buf, size_t err_cap) {
    uint32_t nb = fn->block_count;
    if (nb == 0) { *n_out = 0; return 1; }
    unsigned char *color = calloc(nb, 1);
    uint32_t *sb = malloc(sizeof(uint32_t) * nb);
    uint32_t *ss = malloc(sizeof(uint32_t) * nb);
    uint32_t *post = malloc(sizeof(uint32_t) * nb);
    if (!color || !sb || !ss || !post) {
        free(color); free(sb); free(ss); free(post);
        snprintf(err_buf, err_cap, "vir: out of memory in CFG walk");
        return 0;
    }
    uint32_t sp = 0, pn = 0;
    sb[sp] = 0; ss[sp] = 0; color[0] = 1; sp++;
    while (sp > 0) {
        uint32_t b = sb[sp - 1], s = ss[sp - 1];
        const MirTerm *t = &fn->blocks[b].term;
        uint32_t succ[2]; uint32_t ns = 0;
        if (t->kind == MIR_TERM_BR && t->target < nb) succ[ns++] = t->target;
        else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < nb) succ[ns++] = t->target;
            if (t->else_target < nb && t->else_target != t->target) succ[ns++] = t->else_target;
        }
        if (s < ns) {
            ss[sp - 1] = s + 1;
            uint32_t nxt = succ[s];
            if (find_backedge_loop(loops, lcnt, b, nxt) >= 0) continue;
            if (color[nxt] == 1) {
                free(color); free(sb); free(ss); free(post);
                snprintf(err_buf, err_cap, "vir: irreducible CFG cycle/loop in '%s' (unsupported)", fn->name);
                return 0;
            }
            if (color[nxt] == 0) {
                color[nxt] = 1; sb[sp] = nxt; ss[sp] = 0; sp++;
            }
        } else {
            color[b] = 2; post[pn++] = b; sp--;
        }
    }
    for (uint32_t i = 0; i < pn; ++i) order_out[i] = post[pn - 1 - i];
    *n_out = pn;
    free(color); free(sb); free(ss); free(post);
    return 1;
}

/* Reachability check for direct and mutual recursion in the module call graph. */
static int can_reach_func(const MirModule *mod, const MirFunc *start, const MirFunc *target,
                          const MirFunc **seen, uint32_t *seen_cnt, uint32_t seen_cap) {
    if (!mod || !start || !target) return 0;
    for (uint32_t i = 0; i < *seen_cnt; ++i)
        if (seen[i] == start) return 0;
    if (*seen_cnt < seen_cap) seen[(*seen_cnt)++] = start;
    for (uint32_t bi = 0; bi < start->block_count; ++bi) {
        const MirBlock *blk = &start->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op != MIR_OP_CALL || !in->callee_name) continue;
            const MirFunc *c = mir_find_func(mod, in->callee_name);
            if (!c) continue;
            if (c == target) return 1;
            if (can_reach_func(mod, c, target, seen, seen_cnt, seen_cap)) return 1;
        }
    }
    return 0;
}

static int vir_is_recursive_edge(const MirModule *mod, const MirFunc *caller, const MirFunc *callee) {
    if (!caller || !callee) return 0;
    if (caller == callee) return 1;
    uint32_t nf = 0;
    for (const MirFunc *f = mod->funcs; f; f = f->next) nf++;
    const MirFunc **seen = calloc(nf ? nf : 1, sizeof(*seen));
    uint32_t sc = 0;
    int r = can_reach_func(mod, callee, caller, seen, &sc, nf);
    free(seen);
    return r;
}

static const char *vir_bv_sort(Arena *arena, uint32_t w, int is_bool) {
    return is_bool ? arena_strdup(arena, "Bool") : vir_fmt(arena, "(_ BitVec %u)", w);
}

static const char *vir_sort_str(Arena *arena, VirArithMode mode, uint32_t w, int is_bool) {
    if (is_bool) return arena_strdup(arena, "Bool");
    return (mode == VIR_ARITH_MATH_INT) ? arena_strdup(arena, "Int") : vir_bv_sort(arena, w, 0);
}

static const char *vir_const_str(Arena *arena, VirArithMode mode, int64_t val, uint32_t w, int is_signed) {
    if (mode == VIR_ARITH_MATH_INT) {
        if (is_signed) return smt_int_lit(arena, val);
        uint64_t uv = (uint64_t)val;
        if (w < 64) uv &= ((1ULL << w) - 1ULL);
        return smt_uint_lit(arena, uv);
    }
    uint64_t uv = (uint64_t)val;
    if (w < 64) uv &= ((1ULL << w) - 1ULL);
    return vir_fmt(arena, "(_ bv%llu %u)", (unsigned long long)uv, w);
}

static int vir_op_is_math_int_ok(MirOpcode op, MirSubOp sub) {
    if (op == MIR_OP_WRAP_BINOP) return 0;
    if (op == MIR_OP_UNOP && sub == MIR_UN_BNOT) return 0;
    if (op == MIR_OP_CHECKED_BINOP &&
        (sub == MIR_BIN_AND || sub == MIR_BIN_OR || sub == MIR_BIN_XOR ||
         sub == MIR_BIN_SHL || sub == MIR_BIN_SHR))
        return 0;
    return 1;
}

static const char *const *vir_clone_elems(Arena *arena, const VirVal *v) {
    if (!v || !v->is_scalar_arr || v->array_len == 0 || v->array_len > VIR_SCALAR_ARR_MAX) return NULL;
    const char **cp = arena_alloc(arena, sizeof(*cp) * v->array_len);
    for (uint64_t k = 0; k < v->array_len; ++k) cp[k] = v->elems[k];
    return cp;
}

static int build_env_subst_ex(Arena *arena, const MirFunc *fn, const VirVal *vals,
                              int include_all_locals,
                              const char *ret_sym, int has_ret,
                              const char *const *post_syms,
                              const VirVal *post_vals,
                              VirArithMode mode,
                              DxVar **vars_out, uint32_t *vc_out,
                              DxSubst **subs_out, uint32_t *sc_out) {
    uint32_t lc = fn->local_count;
    uint32_t cap = fn->param_count * (2u + VIR_SCALAR_ARR_MAX * 2u) +
                   (include_all_locals ? lc * (1u + VIR_SCALAR_ARR_MAX) : 0u) +
                   (has_ret ? 1u : 0u) + 8u;
    DxVar *vars = arena_alloc(arena, sizeof(*vars) * cap);
    DxSubst *subs = arena_alloc(arena, sizeof(*subs) * cap);
    uint32_t vc = 0, sc = 0;
    int force_int = (mode == VIR_ARITH_MATH_INT);

    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        DxSort ds;
        if (!dx_sort_from_mir_type(fn->params[pi].type, force_int, &ds)) continue;
        vars[vc++] = (DxVar){ .name = fn->params[pi].name, .sort = ds, .mir_type = fn->params[pi].type };
        uint32_t lid = fn->params[pi].local_id;
        if (lid < lc && vals && vals[lid].valid) {
            DxNode *nd = arena_alloc(arena, sizeof(*nd));
            memset(nd, 0, sizeof(*nd));
            nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = vals[lid].sym; nd->sort = ds;
            if (vals[lid].is_scalar_arr) {
                nd->arr_elems = vir_clone_elems(arena, &vals[lid]);
                nd->arr_len = vals[lid].array_len;
            }
            subs[sc++] = (DxSubst){ .name = fn->params[pi].name, .expr = nd };
            if (vals[lid].is_struct && vals[lid].st) {
                for (uint32_t fi = 0; fi < vals[lid].st->field_count; ++fi) {
                    DxSort fs;
                    if (!dx_sort_from_mir_type(vals[lid].st->fields[fi].type, force_int, &fs)) continue;
                    DxNode *fnd = arena_alloc(arena, sizeof(*fnd));
                    memset(fnd, 0, sizeof(*fnd));
                    fnd->kind = DX_VAR; fnd->is_raw_smt = 1; fnd->name = vals[lid].elems[fi]; fnd->sort = fs;
                    subs[sc++] = (DxSubst){
                        .name = vir_fmt(arena, "%s__%s", fn->params[pi].name, vals[lid].st->fields[fi].name),
                        .expr = fnd
                    };
                }
            }
        }
        if (post_syms && post_syms[pi]) {
            DxNode *nd = arena_alloc(arena, sizeof(*nd));
            memset(nd, 0, sizeof(*nd));
            nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = post_syms[pi]; nd->sort = ds;
            if (post_vals && lid < lc && post_vals[lid].is_scalar_arr) {
                nd->arr_elems = vir_clone_elems(arena, &post_vals[lid]);
                nd->arr_len = post_vals[lid].array_len;
            }
            subs[sc++] = (DxSubst){ .name = vir_fmt(arena, "post_%s", fn->params[pi].name), .expr = nd };
            if (post_vals && lid < lc && post_vals[lid].is_struct && post_vals[lid].st) {
                for (uint32_t fi = 0; fi < post_vals[lid].st->field_count; ++fi) {
                    DxSort fs;
                    if (!dx_sort_from_mir_type(post_vals[lid].st->fields[fi].type, force_int, &fs)) continue;
                    DxNode *fnd = arena_alloc(arena, sizeof(*fnd));
                    memset(fnd, 0, sizeof(*fnd));
                    fnd->kind = DX_VAR; fnd->is_raw_smt = 1; fnd->name = post_vals[lid].elems[fi]; fnd->sort = fs;
                    subs[sc++] = (DxSubst){
                        .name = vir_fmt(arena, "post_%s__%s", fn->params[pi].name, post_vals[lid].st->fields[fi].name),
                        .expr = fnd
                    };
                }
            }
        }
    }
    if (include_all_locals && vals) {
        for (uint32_t li = 0; li < lc; ++li) {
            const MirLocal *loc = &fn->locals[li];
            if (!loc->name || loc->is_temp || !vals[li].valid) continue;
            int dup = 0;
            for (uint32_t k = 0; k < vc; ++k) if (!strcmp(vars[k].name, loc->name)) { dup = 1; break; }
            if (dup) continue;
            DxSort ds;
            if (!dx_sort_from_mir_type(loc->type, force_int, &ds)) continue;
            vars[vc++] = (DxVar){ .name = loc->name, .sort = ds, .mir_type = loc->type };
            DxNode *nd = arena_alloc(arena, sizeof(*nd));
            memset(nd, 0, sizeof(*nd));
            nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = vals[li].sym; nd->sort = ds;
            if (vals[li].is_scalar_arr) {
                nd->arr_elems = vir_clone_elems(arena, &vals[li]);
                nd->arr_len = vals[li].array_len;
            }
            subs[sc++] = (DxSubst){ .name = loc->name, .expr = nd };
            if (vals[li].is_struct && vals[li].st) {
                for (uint32_t fi = 0; fi < vals[li].st->field_count; ++fi) {
                    DxSort fs;
                    if (!dx_sort_from_mir_type(vals[li].st->fields[fi].type, force_int, &fs)) continue;
                    DxNode *fnd = arena_alloc(arena, sizeof(*fnd));
                    memset(fnd, 0, sizeof(*fnd));
                    fnd->kind = DX_VAR; fnd->is_raw_smt = 1; fnd->name = vals[li].elems[fi]; fnd->sort = fs;
                    subs[sc++] = (DxSubst){
                        .name = vir_fmt(arena, "%s__%s", loc->name, vals[li].st->fields[fi].name),
                        .expr = fnd
                    };
                }
            }
        }
    }
    if (has_ret && fn->ret_type && fn->ret_type->kind != MIR_TY_VOID) {
        DxSort rs;
        if (dx_sort_from_mir_type(fn->ret_type, force_int, &rs)) {
            vars[vc++] = (DxVar){ .name = "ret", .sort = rs, .mir_type = fn->ret_type };
            DxNode *nd = arena_alloc(arena, sizeof(*nd));
            memset(nd, 0, sizeof(*nd));
            nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = ret_sym; nd->sort = rs;
            subs[sc++] = (DxSubst){ .name = "ret", .expr = nd };
        }
    }
    *vars_out = vars; *vc_out = vc;
    *subs_out = subs; *sc_out = sc;
    return 1;
}

static int build_env_subst(Arena *arena, const MirFunc *fn, const VirVal *vals,
                           int include_all_locals,
                           const char *ret_sym, int has_ret,
                           const char *const *post_syms,
                           VirArithMode mode,
                           DxVar **vars_out, uint32_t *vc_out,
                           DxSubst **subs_out, uint32_t *sc_out) {
    return build_env_subst_ex(arena, fn, vals, include_all_locals, ret_sym, has_ret,
                              post_syms, NULL, mode, vars_out, vc_out, subs_out, sc_out);
}

static char *vir_dx_to_str(Arena *arena, const DxNode *n, const DxSubst *subs, uint32_t sc) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return arena_strdup(arena, "false");
    dx_emit_smt(f, n, "v_", subs, sc);
    fclose(f);
    char *res = arena_strdup(arena, buf);
    free(buf);
    return res;
}

/* Measure expression lifted to signed 66-bit BV (in BV mode) or Int (in MATH_INT mode)
 * so unsigned u64 differences never wrap. */
static char *vir_dx_to_measure_str(Arena *arena, VirArithMode mode,
                                   const DxNode *n, const DxSubst *subs, uint32_t sc) {
    if (mode == VIR_ARITH_MATH_INT) return vir_dx_to_str(arena, n, subs, sc);
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return arena_strdup(arena, "(_ bv0 66)");
    dx_emit_smt_measure66(f, n, "v_", subs, sc);
    fclose(f);
    char *res = arena_strdup(arena, buf);
    free(buf);
    return res;
}

static const char *measure_ge0(Arena *arena, VirArithMode mode, const char *m) {
    return (mode == VIR_ARITH_MATH_INT)
               ? vir_fmt(arena, "(>= %s 0)", m)
               : vir_fmt(arena, "(bvsge %s (_ bv0 66))", m);
}

static const char *measure_lt(Arena *arena, VirArithMode mode, const char *next_m, const char *cur_m) {
    return (mode == VIR_ARITH_MATH_INT)
               ? vir_fmt(arena, "(< %s %s)", next_m, cur_m)
               : vir_fmt(arena, "(bvslt %s %s)", next_m, cur_m);
}

static void add_ob(Arena *arena, VirObVec *obs, const MirFunc *fn, const char mir_sha[65],
                   uint32_t bi, uint32_t ii, MirOpcode op, MirSubOp sub,
                   uint32_t width, int is_signed, uint32_t line, uint32_t col,
                   VirObKind kind, const char *operands_sig, const char *pc,
                   const VirVal *entry_vals, const VirVal *cur_vals,
                   const char *pred, uint32_t assume_mask) {
    VirObligation ob;
    memset(&ob, 0, sizeof(ob));
    ob.oid = vir_fmt(arena, "%s:bb%u:i%u:%s", fn->name, bi, ii, vir_ob_kind_name(kind));
    ob.kind = kind;
    ob.block_id = bi;
    ob.inst_idx = ii;
    ob.op = op;
    ob.sub_op = sub;
    ob.bit_width = width;
    ob.is_signed = is_signed;
    ob.line = line;
    ob.col = col;
    ob.operands_sig = arena_strdup(arena, operands_sig ? operands_sig : "");
    ob.path_cond = arena_strdup(arena, pc ? pc : "true");
    compute_state_digest(fn->local_count, entry_vals, cur_vals, ob.state_digest);
    ob.predicate = arena_strdup(arena, pred);
    ob.assumption_mask = assume_mask;
    ob.decl_limit = 0;
    memcpy(ob.mir_sha256, mir_sha, 65);
    ob.status = VIR_OB_UNRESOLVED;
    virobvec_push(obs, ob);
}

static void add_ob_lim(Arena *arena, VirObVec *obs, uint32_t decl_limit,
                       const MirFunc *fn, const char mir_sha[65],
                       uint32_t bi, uint32_t ii, MirOpcode op, MirSubOp sub,
                       uint32_t width, int is_signed, uint32_t line, uint32_t col,
                       VirObKind kind, const char *operands_sig, const char *pc,
                       const VirVal *entry_vals, const VirVal *cur_vals,
                       const char *pred, uint32_t assume_mask) {
    add_ob(arena, obs, fn, mir_sha, bi, ii, op, sub, width, is_signed, line, col,
           kind, operands_sig, pc, entry_vals, cur_vals, pred, assume_mask);
    if (obs->count > 0) obs->items[obs->count - 1].decl_limit = decl_limit;
}

static void push_vir_edge(Arena *arena, VirEdge **arr, uint32_t *cnt, uint32_t *cap,
                          uint32_t dst, uint32_t from_bb, const char *pc, uint32_t assume,
                          uint32_t lc, const VirVal *vals) {
    if (cnt[dst] == cap[dst]) {
        uint32_t nc = cap[dst] ? cap[dst] * 2 : 4;
        VirEdge *ne = arena_alloc(arena, sizeof(*ne) * nc);
        if (cnt[dst]) memcpy(ne, arr[dst], sizeof(*ne) * cnt[dst]);
        arr[dst] = ne;
        cap[dst] = nc;
    }
    VirVal *snap = lc ? arena_alloc(arena, sizeof(*snap) * lc) : NULL;
    if (lc) memcpy(snap, vals, sizeof(*snap) * lc);
    arr[dst][cnt[dst]++] = (VirEdge){ .from_bb = from_bb, .pc = pc, .assume = assume, .vals = snap };
}

static int check_no_ghost_leak(const MirFunc *fn, const MirInst *in, uint32_t lc,
                               char *err_buf, size_t err_cap) {
    if (in->is_ghost) return 1;
    int dst_ghost = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc && fn->locals[in->dst_local].is_ghost);
    if (dst_ghost) return 1;
    if (in->has_src_path && in->src_path.root_local < lc && fn->locals[in->src_path.root_local].is_ghost) {
        snprintf(err_buf, err_cap, "vir: ghost local '%s' leaked into executable op in '%s'",
                 fn->locals[in->src_path.root_local].name ? fn->locals[in->src_path.root_local].name : "?", fn->name);
        return 0;
    }
    if (in->has_src2_path && in->src2_path.root_local < lc && fn->locals[in->src2_path.root_local].is_ghost) {
        snprintf(err_buf, err_cap, "vir: ghost local '%s' leaked into executable op in '%s'",
                 fn->locals[in->src2_path.root_local].name ? fn->locals[in->src2_path.root_local].name : "?", fn->name);
        return 0;
    }
    if (in->op == MIR_OP_CALL) {
        for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
            if (in->args[ai].path.root_local < lc && fn->locals[in->args[ai].path.root_local].is_ghost) {
                snprintf(err_buf, err_cap, "vir: ghost local '%s' leaked into call arg in '%s'",
                         fn->locals[in->args[ai].path.root_local].name ? fn->locals[in->args[ai].path.root_local].name : "?", fn->name);
                return 0;
            }
        }
    }
    return 1;
}

/* =========================================================================
 * Primary Lowering Pass (vir_lower_func -> VirFunc + SMT decls + VirObs)
 * ========================================================================= */
int vir_lower_func(Arena *arena, const MirModule *mod, const MirFunc *fn,
                   VirArithMode mode, VirFunc *out_vf, char *err_buf, size_t err_cap) {
    if (!mod || !fn || fn->is_extern || fn->block_count == 0) {
        snprintf(err_buf, err_cap, "vir: function '%s' has no MIR body", fn ? fn->name : "?");
        return 0;
    }
    uint32_t lc = fn->local_count, nb = fn->block_count;
    int uses_arrays = 0;
    for (uint32_t li = 0; li < lc; ++li) {
        uint32_t w = 0; int sgn = 0, ib = 0, isf = 0; uint64_t al = 0;
        const MirStruct *st = NULL;
        if (fn->locals[li].is_global) {
            snprintf(err_buf, err_cap, "vir: global '%s' unsupported in M2 subset",
                     fn->locals[li].name ? fn->locals[li].name : "?");
            return 0;
        }
        if (vir_array_info(fn->locals[li].type, &al, &w, &sgn, &ib)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir: fixed array '%s' requires VIR_ARITH_BV (QF_ABV)",
                         fn->locals[li].name ? fn->locals[li].name : "?");
                return 0;
            }
            if (al > VIR_SCALAR_ARR_MAX) uses_arrays = 1;
        } else if (vir_struct_info(mod, fn->locals[li].type, &st)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir: struct '%s' requires VIR_ARITH_BV",
                         fn->locals[li].name ? fn->locals[li].name : "?");
                return 0;
            }
        } else if (!vir_scalar_info_ex(fn->locals[li].type, &w, &sgn, &ib, &isf)) {
            snprintf(err_buf, err_cap, "vir: non-scalar local '%s' unsupported in M2 subset",
                     fn->locals[li].name ? fn->locals[li].name : "?");
            return 0;
        } else if (isf && mode == VIR_ARITH_MATH_INT) {
            snprintf(err_buf, err_cap, "vir: floating-point local '%s' requires VIR_ARITH_BV",
                     fn->locals[li].name ? fn->locals[li].name : "?");
            return 0;
        }
    }
    int depth_acyclic = 1;
    if (fn->assurance.max_depth > 0) {
        uint32_t nf = 0; for (const MirFunc *f = mod->funcs; f; f = f->next) nf++;
        const MirFunc **stk = calloc(nf ? nf + 1 : 1, sizeof(*stk));
        unsigned long long dmax = 0;
        depth_acyclic = vir_static_call_depth(mod, fn, stk, 0, &dmax);
        free(stk);
        if (depth_acyclic && dmax > fn->assurance.max_depth) {
            snprintf(err_buf, err_cap,
                     "vir: '%s' static call depth %llu exceeds @max_depth(%llu)",
                     fn->name, dmax, fn->assurance.max_depth);
            return 0;
        }
        if (!depth_acyclic && (!fn->decreases_expr || !fn->decreases_expr[0] ||
                               strchr(fn->decreases_expr, ',') != NULL)) {
            snprintf(err_buf, err_cap,
                     "vir: '%s' recursive @max_depth(%llu) requires a single integer @decreases(...)",
                     fn->name, fn->assurance.max_depth);
            return 0;
        }
        if (!depth_acyclic && fn->assurance.max_depth < 2u) {
            snprintf(err_buf, err_cap,
                     "vir: '%s' recursive @max_depth(%llu) requires at least 2 live frames",
                     fn->name, fn->assurance.max_depth);
            return 0;
        }
        if (!depth_acyclic && fn->assurance.max_depth > (1ULL << 62)) {
            snprintf(err_buf, err_cap,
                     "vir: '%s' recursive @max_depth(%llu) exceeds 62-bit measure bound",
                     fn->name, fn->assurance.max_depth);
            return 0;
        }
    }

    VirLoop *loops = NULL; uint32_t lcnt = 0;
    find_vir_loops(arena, fn, &loops, &lcnt);
    for (uint32_t i = 0; i < lcnt; ++i) {
        if (!loops[i].inv_expr || !loops[i].inv_expr[0]) {
            snprintf(err_buf, err_cap, "vir: loop at bb%u in '%s' requires explicit @invariant(...)",
                     loops[i].header_bb, fn->name);
            return 0;
        }
    }
    uint32_t *order = arena_alloc(arena, sizeof(uint32_t) * nb);
    uint32_t n_ord = 0;
    if (!topo_with_loops(fn, loops, lcnt, order, &n_ord, err_buf, err_cap)) return 0;

    char mir_sha[65];
    vir_compute_func_mir_sha256(arena, fn, mir_sha);
    StrArr decls = {0};
    VirObVec obs = {0};
    uint32_t seq = 0, aseq = 0;
    uint32_t base_assume = fn->requires_expr ? VIR_ASSUME_REQUIRES : VIR_ASSUME_NONE;

    VirVal *entry_vals = lc ? arena_alloc(arena, sizeof(*entry_vals) * lc) : NULL;
    if (lc) memset(entry_vals, 0, sizeof(*entry_vals) * lc);
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        uint32_t lid = fn->params[pi].local_id, w = 0; int sgn = 0, ib = 0, isf = 0; uint64_t al = 0;
        const MirStruct *st = NULL;
        const char *ps = vir_fmt(arena, "v_%s", fn->params[pi].name);
        if (lid < lc && vir_array_info(fn->params[pi].type, &al, &w, &sgn, &ib)) {
            if (al <= VIR_SCALAR_ARR_MAX) {
                VirVal av = { .sym = ps, .width = w, .is_signed = sgn, .is_bool = ib,
                              .is_array = 1, .is_scalar_arr = 1, .array_len = al, .valid = 1 };
                for (uint64_t k = 0; k < al; ++k) {
                    av.elems[k] = vir_fmt(arena, "%s__el%llu", ps, (unsigned long long)k);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                av.elems[k], vir_sort_str(arena, mode, w, ib)));
                }
                entry_vals[lid] = av;
            } else {
                entry_vals[lid] = (VirVal){ .sym = ps, .width = w, .is_signed = sgn, .is_bool = ib,
                                            .is_array = 1, .array_len = al, .valid = 1 };
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ps, vir_arr_sort_str(arena, w, ib)));
            }
            continue;
        }
        if (lid < lc && vir_struct_info(mod, fn->params[pi].type, &st)) {
            VirVal sv = { .sym = ps, .is_struct = 1, .st = st, .valid = 1 };
            for (uint32_t fi = 0; fi < st->field_count; ++fi) {
                uint32_t fw = 0; int fsgn = 0, fib = 0, fisf = 0;
                vir_scalar_info_ex(st->fields[fi].type, &fw, &fsgn, &fib, &fisf);
                sv.elems[fi] = vir_fmt(arena, "%s__%s", ps, st->fields[fi].name);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                            sv.elems[fi], vir_sort_str(arena, mode, fw, fib)));
            }
            entry_vals[lid] = sv;
            if (fn->params[pi].mode != MIR_MODE_OUT && vir_struct_has_inv(st)) {
                const char *ipred = NULL;
                if (!vir_build_struct_inv_pred(arena, mod, st, &sv, mode, &ipred, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                if (ipred) {
                    strarr_push(&decls, vir_fmt(arena, "(assert %s)", ipred));
                    base_assume |= VIR_ASSUME_STRUCT_INV;
                }
            }
            continue;
        }
        if (lid >= lc || !vir_scalar_info_ex(fn->params[pi].type, &w, &sgn, &ib, &isf)) {
            free(decls.items); free(obs.items);
            snprintf(err_buf, err_cap, "vir: unsupported param in '%s'", fn->name);
            return 0;
        }
        entry_vals[lid] = (VirVal){ .sym = ps, .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ps, vir_sort_str(arena, mode, w, ib)));
        if (mode == VIR_ARITH_MATH_INT && !ib) {
            if (sgn) {
                int64_t lo, hi; int_bounds_signed(w, &lo, &hi);
                strarr_push(&decls, vir_fmt(arena, "(assert (and (<= %s %s) (<= %s %s)))",
                                            smt_int_lit(arena, lo), ps, ps, smt_int_lit(arena, hi)));
            } else {
                strarr_push(&decls, vir_fmt(arena, "(assert (and (<= 0 %s) (<= %s %s)))",
                                            ps, ps, smt_uint_lit(arena, int_max_unsigned(w))));
            }
        }
        if (fn->params[pi].mode != MIR_MODE_OUT && fn->params[pi].refinement_name) {
            const char *rpred = NULL;
            if (!vir_build_ref_pred(arena, mod, fn->params[pi].refinement_name, &entry_vals[lid],
                                    mode, &rpred, err_buf, err_cap)) {
                free(decls.items); free(obs.items); return 0;
            }
            strarr_push(&decls, vir_fmt(arena, "(assert %s)", rpred));
            base_assume |= VIR_ASSUME_REFINEMENT;
        }
    }

    if (fn->requires_expr && fn->requires_expr[0]) {
        DxVar *rv = NULL; DxSubst *rs = NULL; uint32_t rvc = 0, rsc = 0;
        build_env_subst(arena, fn, entry_vals, 0, NULL, 0, NULL, mode, &rv, &rvc, &rs, &rsc);
        DxNode *req = (fn->contracts_ast_mode == (mode == VIR_ARITH_MATH_INT) && fn->req_ast)
                          ? fn->req_ast : NULL;
        int esc = 0;
        if (!req && !dx_parse_and_check(arena, mod, fn->requires_expr, rv, rvc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &req, NULL, &esc, err_buf, err_cap)) {
            free(decls.items); free(obs.items);
            return 0;
        }
        DxDefinedOb *rdefs = NULL; uint32_t rdcnt = 0;
        dx_collect_definedness(arena, req, "v_", rs, rsc, "true", &rdefs, &rdcnt);
        for (uint32_t di = 0; di < rdcnt; ++di) {
            VirObKind dk = !strcmp(rdefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                         : (!strcmp(rdefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, 0, 1000u + di, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                   fn->line, fn->col, dk, vir_fmt(arena, "req_def=%u", di),
                   rdefs[di].guard_smt, entry_vals, entry_vals, rdefs[di].smt_pred, VIR_ASSUME_NONE);
        }
        strarr_push(&decls, vir_fmt(arena, "(assert %s)", vir_dx_to_str(arena, req, rs, rsc)));
    }
    uint32_t req_decl_count = decls.count;

    /* Entry snapshot of recursive @decreases measure before any mutation! */
    const char *fn_entry_dec = NULL;
    if (fn->decreases_expr && fn->decreases_expr[0]) {
        DxVar *dv = NULL; DxSubst *ds = NULL; uint32_t dvc = 0, dsc = 0;
        build_env_subst(arena, fn, entry_vals, 0, NULL, 0, NULL, mode, &dv, &dvc, &ds, &dsc);
        DxNode *dn = NULL; int esc = 0;
        if (!dx_parse_and_check(arena, mod, fn->decreases_expr, dv, dvc,
                                mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap)) {
            free(decls.items); free(obs.items);
            return 0;
        }
        fn_entry_dec = vir_dx_to_measure_str(arena, mode, dn, ds, dsc);
    }
    if (!depth_acyclic && fn->assurance.max_depth > 0 && fn_entry_dec) {
        unsigned long long kb = fn->assurance.max_depth;
        const char *pred = (mode == VIR_ARITH_MATH_INT)
            ? vir_fmt(arena, "(and (<= 0 %s) (< %s %llu))", fn_entry_dec, fn_entry_dec, kb)
            : vir_fmt(arena, "(and (bvsge %s (_ bv0 66)) (bvslt %s (_ bv%llu 66)))", fn_entry_dec, fn_entry_dec, kb);
        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, 0, 0, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
               fn->line, fn->col, VIR_OB_DEPTH,
               vir_fmt(arena, "max_depth=%llu,measure=%s", kb, fn->decreases_expr),
               "true", entry_vals, entry_vals, pred, base_assume);
    }

    VirEdge **in_edges = arena_alloc(arena, sizeof(*in_edges) * nb);
    uint32_t *in_cnt = arena_alloc(arena, sizeof(*in_cnt) * nb);
    uint32_t *in_cap = arena_alloc(arena, sizeof(*in_cap) * nb);
    memset(in_edges, 0, sizeof(*in_edges) * nb);
    memset(in_cnt, 0, sizeof(*in_cnt) * nb);
    memset(in_cap, 0, sizeof(*in_cap) * nb);

    for (uint32_t oi = 0; oi < n_ord; ++oi) {
        uint32_t bi = order[oi];
        const MirBlock *blk = &fn->blocks[bi];
        VirVal *vals = lc ? arena_alloc(arena, sizeof(*vals) * lc) : NULL;
        if (lc) memset(vals, 0, sizeof(*vals) * lc);
        const char *pc = "true";
        uint32_t pc_assume = base_assume;

        if (bi == 0) {
            if (lc) memcpy(vals, entry_vals, sizeof(*vals) * lc);
        } else if (in_cnt[bi] == 0) {
            continue;
        } else if (in_cnt[bi] == 1) {
            pc = in_edges[bi][0].pc;
            pc_assume = in_edges[bi][0].assume;
            if (lc) memcpy(vals, in_edges[bi][0].vals, sizeof(*vals) * lc);
        } else {
            uint32_t ec = in_cnt[bi];
            pc_assume = base_assume;
            for (uint32_t e = 0; e < ec; ++e) pc_assume |= in_edges[bi][e].assume;
            const char *pnm = vir_fmt(arena, "_pc_b%u", bi);
            char *pb = NULL; size_t psz = 0;
            FILE *pf = open_memstream(&pb, &psz);
            fprintf(pf, "(define-fun %s () Bool (or", pnm);
            for (uint32_t e = 0; e < ec; ++e) fprintf(pf, " %s", in_edges[bi][e].pc);
            fputs("))", pf);
            fclose(pf);
            strarr_push(&decls, arena_strdup(arena, pb));
            free(pb);
            pc = pnm;

            for (uint32_t li = 0; li < lc; ++li) {
                int all_ok = 1, same = 1;
                VirVal first = in_edges[bi][0].vals[li];
                for (uint32_t e = 0; e < ec; ++e) {
                    VirVal ev = in_edges[bi][e].vals[li];
                    if (!ev.valid || ev.width != first.width ||
                        ev.is_signed != first.is_signed || ev.is_bool != first.is_bool ||
                        ev.is_array != first.is_array || ev.array_len != first.array_len) {
                        all_ok = 0; break;
                    }
                    if (strcmp(ev.sym, first.sym) != 0) same = 0;
                }
                if (!all_ok) continue;
                if (same) {
                    vals[li] = first;
                } else if (first.is_scalar_arr || first.is_struct) {
                    VirVal mv = first;
                    mv.sym = vir_fmt(arena, "_s%u", seq++);
                    uint64_t fcnt = first.is_struct ? (uint64_t)first.st->field_count : first.array_len;
                    for (uint64_t k = 0; k < fcnt; ++k) {
                        int esame = 1;
                        for (uint32_t e = 1; e < ec; ++e) {
                            const char *ek = in_edges[bi][e].vals[li].elems[k];
                            if (!ek || !first.elems[k] || strcmp(ek, first.elems[k]) != 0) { esame = 0; break; }
                        }
                        if (esame) { mv.elems[k] = first.elems[k]; continue; }
                        int all_set = (first.elems[k] != NULL);
                        for (uint32_t e = 1; e < ec && all_set; ++e)
                            if (!in_edges[bi][e].vals[li].elems[k]) all_set = 0;
                        if (!all_set) { mv.elems[k] = NULL; continue; }
                        uint32_t fw = first.width; int fib = first.is_bool;
                        if (first.is_struct) vir_scalar_info_ex(first.st->fields[k].type, &fw, NULL, &fib, NULL);
                        const char *en = vir_fmt(arena, "_ae%u", aseq++);
                        char *mb = NULL; size_t msz = 0;
                        FILE *mf = open_memstream(&mb, &msz);
                        fprintf(mf, "(define-fun %s () %s ", en, vir_sort_str(arena, mode, fw, fib));
                        for (uint32_t e = 0; e + 1 < ec; ++e)
                            fprintf(mf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].elems[k]);
                        fputs(in_edges[bi][ec - 1].vals[li].elems[k], mf);
                        for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', mf);
                        fputc(')', mf);
                        fclose(mf);
                        strarr_push(&decls, arena_strdup(arena, mb));
                        free(mb);
                        mv.elems[k] = en;
                    }
                    vals[li] = mv;
                } else {
                    const char *mn = vir_fmt(arena, "_s%u", seq++);
                    char *mb = NULL; size_t msz = 0;
                    FILE *mf = open_memstream(&mb, &msz);
                    fprintf(mf, "(define-fun %s () %s ", mn,
                            first.is_array ? vir_arr_sort_str(arena, first.width, first.is_bool)
                                           : vir_sort_str(arena, mode, first.width, first.is_bool));
                    for (uint32_t e = 0; e + 1 < ec; ++e)
                        fprintf(mf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].sym);
                    fputs(in_edges[bi][ec - 1].vals[li].sym, mf);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', mf);
                    fputc(')', mf);
                    fclose(mf);
                    strarr_push(&decls, arena_strdup(arena, mb));
                    free(mb);
                    vals[li] = (VirVal){ .sym = mn, .width = first.width, .is_signed = first.is_signed,
                                         .is_bool = first.is_bool, .is_array = first.is_array,
                                         .array_len = first.array_len, .valid = 1 };
                }
            }
        }

        /* Loop header entry: verify @invariant holds initially, havoc mod_locals,
         * assume @invariant, and snapshot header @decreases measure. */
        int hdr_li = find_loop_by_header(loops, lcnt, bi);
        if (hdr_li >= 0) {
            VirLoop *lp = &loops[hdr_li];
            DxVar *iv = NULL; DxSubst *is = NULL; uint32_t ivc = 0, isc = 0;
            build_env_subst(arena, fn, vals, 1, NULL, 0, NULL, mode, &iv, &ivc, &is, &isc);
            DxNode *inv_n = NULL; int esc = 0;
            if (!dx_parse_and_check(arena, mod, lp->inv_expr, iv, ivc,
                                    mode == VIR_ARITH_MATH_INT, 0, 1, &inv_n, NULL, &esc, err_buf, err_cap)) {
                free(decls.items); free(obs.items); return 0;
            }
            DxDefinedOb *ldefs = NULL; uint32_t ldcnt = 0;
            dx_collect_definedness(arena, inv_n, "v_", is, isc, "true", &ldefs, &ldcnt);
            for (uint32_t di = 0; di < ldcnt; ++di) {
                VirObKind dk = !strcmp(ldefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                             : (!strcmp(ldefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                const char *gpc = (!strcmp(ldefs[di].guard_smt, "true"))
                                      ? pc : vir_fmt(arena, "(and %s %s)", pc, ldefs[di].guard_smt);
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, 500u + di, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                       blk->term.line, blk->term.col, dk, vir_fmt(arena, "inv_def=%u", di),
                       gpc, entry_vals, vals, ldefs[di].smt_pred, pc_assume);
            }
            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, 0, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                   blk->term.line, blk->term.col, VIR_OB_INV_INIT, lp->inv_expr, pc,
                   entry_vals, vals, vir_dx_to_str(arena, inv_n, is, isc), pc_assume);

            /* Havoc loop-modified locals while preserving untouched frame locals! */
            for (uint32_t li = 0; li < lc; ++li) {
                if (!lp->mod_locals[li]) continue;
                uint32_t w = 0; int sgn = 0, ib = 0, isf = 0; uint64_t alen = 0;
                const MirStruct *st = NULL;
                int is_arr = vir_array_info(fn->locals[li].type, &alen, &w, &sgn, &ib);
                int is_st = (!is_arr && vir_struct_info(mod, fn->locals[li].type, &st));
                if (!is_arr && !is_st) vir_scalar_info_ex(fn->locals[li].type, &w, &sgn, &ib, &isf);
                const char *hv = vir_fmt(arena, "_lhv%u", seq++);
                if (is_arr && alen <= VIR_SCALAR_ARR_MAX) {
                    VirVal av = { .sym = hv, .width = w, .is_signed = sgn, .is_bool = ib,
                                  .is_array = 1, .is_scalar_arr = 1, .array_len = alen, .valid = 1 };
                    for (uint64_t k = 0; k < alen; ++k) {
                        av.elems[k] = vir_fmt(arena, "%s__el%llu", hv, (unsigned long long)k);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                    av.elems[k], vir_sort_str(arena, mode, w, ib)));
                    }
                    vals[li] = av;
                    continue;
                }
                if (is_st) {
                    VirVal sv = { .sym = hv, .is_struct = 1, .st = st, .valid = 1 };
                    for (uint32_t fi = 0; fi < st->field_count; ++fi) {
                        uint32_t fw = 0; int fib = 0;
                        vir_scalar_info_ex(st->fields[fi].type, &fw, NULL, &fib, NULL);
                        sv.elems[fi] = vir_fmt(arena, "%s__%s", hv, st->fields[fi].name);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                    sv.elems[fi], vir_sort_str(arena, mode, fw, fib)));
                    }
                    vals[li] = sv;
                    if (vir_struct_has_inv(st)) {
                        const char *ipred = NULL;
                        if (!vir_build_struct_inv_pred(arena, mod, st, &sv, mode, &ipred, err_buf, err_cap)) {
                            free(decls.items); free(obs.items); return 0;
                        }
                        if (ipred) {
                            strarr_push(&decls, vir_fmt(arena, "(assert (=> %s %s))", pc, ipred));
                            pc_assume |= VIR_ASSUME_STRUCT_INV;
                        }
                    }
                    continue;
                }
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", hv,
                                            is_arr ? vir_arr_sort_str(arena, w, ib)
                                                   : vir_sort_str(arena, mode, w, ib)));
                if (mode == VIR_ARITH_MATH_INT && !ib && !is_arr) {
                    if (sgn) {
                        int64_t lo, hi; int_bounds_signed(w, &lo, &hi);
                        strarr_push(&decls, vir_fmt(arena, "(assert (and (<= %s %s) (<= %s %s)))",
                                                    smt_int_lit(arena, lo), hv, hv, smt_int_lit(arena, hi)));
                    } else {
                        strarr_push(&decls, vir_fmt(arena, "(assert (and (<= 0 %s) (<= %s %s)))",
                                                    hv, hv, smt_uint_lit(arena, int_max_unsigned(w))));
                    }
                }
                vals[li] = (VirVal){ .sym = hv, .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf,
                                     .is_array = is_arr, .array_len = alen, .valid = 1 };
            }

            DxVar *hv_v = NULL; DxSubst *hv_s = NULL; uint32_t hvc = 0, hsc = 0;
            build_env_subst(arena, fn, vals, 1, NULL, 0, NULL, mode, &hv_v, &hvc, &hv_s, &hsc);
            DxNode *inv_h = NULL;
            if (!dx_parse_and_check(arena, mod, lp->inv_expr, hv_v, hvc,
                                    mode == VIR_ARITH_MATH_INT, 0, 1, &inv_h, NULL, &esc, err_buf, err_cap)) {
                free(decls.items); free(obs.items); return 0;
            }
            const char *hpc = vir_fmt(arena, "_linv%u", seq++);
            strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Bool (and %s %s))",
                                        hpc, pc, vir_dx_to_str(arena, inv_h, hv_s, hsc)));
            pc = hpc;
            pc_assume |= VIR_ASSUME_LOOP_INV;

            if (lp->dec_expr && lp->dec_expr[0]) {
                DxNode *dn = NULL;
                if (!dx_parse_and_check(arena, mod, lp->dec_expr, hv_v, hvc,
                                        mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                lp->entry_dec_smt = vir_dx_to_measure_str(arena, mode, dn, hv_s, hsc);
                lp->dec_checked = 1;
            } else if (fn->assurance.is_total) {
                free(decls.items); free(obs.items);
                snprintf(err_buf, err_cap, "vir: total loop at bb%u in '%s' requires @decreases(...)", bi, fn->name);
                return 0;
            }
        }

        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            int is_ghost_proof = (in->is_ghost && in->op == MIR_OP_CALL && in->callee_name &&
                                  mir_find_func(mod, in->callee_name) &&
                                  mir_find_func(mod, in->callee_name)->assurance.is_proof_fn);
            if (in->is_ghost && !is_ghost_proof) continue;
            if (!is_ghost_proof && !check_no_ghost_leak(fn, in, lc, err_buf, err_cap)) {
                free(decls.items); free(obs.items); return 0;
            }
            if (in->op == MIR_OP_FINISH_STRUCT) {
                uint32_t sl = (in->has_src_path && in->src_path.proj_count == 0) ? in->src_path.root_local : in->dst_local;
                if (sl < lc && vals[sl].is_struct && vir_struct_has_inv(vals[sl].st)) {
                    const char *ipred = NULL;
                    if (!vir_build_struct_inv_pred(arena, mod, vals[sl].st, &vals[sl], mode, &ipred, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    if (ipred)
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_STRUCT_INV, vals[sl].st->name, pc,
                               entry_vals, vals, ipred, pc_assume);
                }
                continue;
            }
            int is_fld_load = ((in->op == MIR_OP_LOAD || in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE) &&
                               in->has_src_path && in->src_path.proj_count == 1 &&
                               in->src_path.projs[0].kind == MIR_PROJ_FIELD);
            int is_fld_store = ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                                in->has_dst_path && in->dst_path.proj_count == 1 &&
                                in->dst_path.projs[0].kind == MIR_PROJ_FIELD);
            int is_idx_load = (in->op == MIR_OP_LOAD && in->has_src_path &&
                               in->src_path.proj_count == 1 &&
                               in->src_path.projs[0].kind == MIR_PROJ_INDEX);
            int is_idx_store = ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                                in->has_dst_path && in->dst_path.proj_count == 1 &&
                                in->dst_path.projs[0].kind == MIR_PROJ_INDEX);
            if (!is_idx_load && !is_fld_load && in->has_src_path && in->src_path.proj_count > 0) goto unsupp;
            if (in->has_src2_path && in->src2_path.proj_count > 0) goto unsupp;
            if (!is_idx_store && !is_fld_store && in->has_dst_path && in->dst_path.proj_count > 0) goto unsupp;
            if (is_fld_load) {
                uint32_t sl = in->src_path.root_local, fi = in->src_path.projs[0].field_index;
                if (in->dst_local >= lc || sl >= lc || !vals[sl].is_struct || !vals[sl].st ||
                    fi >= vals[sl].st->field_count || !vals[sl].elems[fi]) goto unsupp;
                uint32_t fw = 0; int fsgn = 0, fib = 0, fisf = 0;
                vir_scalar_info_ex(vals[sl].st->fields[fi].type, &fw, &fsgn, &fib, &fisf);
                vals[in->dst_local] = (VirVal){ .sym = vals[sl].elems[fi], .width = fw,
                                                .is_signed = fsgn, .is_bool = fib, .is_float = fisf, .valid = 1 };
                if (fn->locals[in->dst_local].refinement_name) {
                    const char *rpred = NULL;
                    if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_local].refinement_name,
                                            &vals[in->dst_local], mode, &rpred, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, fw, fsgn,
                           in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_local].refinement_name,
                           pc, entry_vals, vals, rpred, pc_assume);
                }
                continue;
            }
            if (is_fld_store) {
                uint32_t dl = in->dst_path.root_local, fi = in->dst_path.projs[0].field_index;
                const MirStruct *st = NULL;
                if (dl >= lc || !vir_struct_info(mod, fn->locals[dl].type, &st) ||
                    fi >= st->field_count || !in->has_src_path || in->src_path.root_local >= lc ||
                    !vals[in->src_path.root_local].valid) goto unsupp;
                if (!vals[dl].is_struct) {
                    vals[dl] = (VirVal){ .sym = vir_fmt(arena, "_st%u", seq++),
                                         .is_struct = 1, .st = st, .valid = 1 };
                }
                vals[dl].elems[fi] = vals[in->src_path.root_local].sym;
                continue;
            }
            if (is_idx_load) {
                uint32_t al = in->src_path.root_local;
                if (in->dst_local >= lc || al >= lc || !vals[al].valid || !vals[al].is_array) goto unsupp;
                const char *idx64 = NULL;
                if (!vir_proj_idx64(arena, &in->src_path.projs[0].index_expr, lc, vals, &idx64)) goto unsupp;
                const char *bsig = vir_fmt(arena, "arr=%s[%llu],idx=%s",
                                           vals[al].sym, (unsigned long long)vals[al].array_len, idx64);
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals,
                       vir_fmt(arena, "(bvult %s (_ bv%llu 64))", idx64, (unsigned long long)vals[al].array_len),
                       pc_assume);
                const char *rs = NULL;
                if (vals[al].is_scalar_arr) {
                    const MirSymExpr *ix = &in->src_path.projs[0].index_expr;
                    if (ix->kind == MIR_SYM_CONST && ix->value >= 0 && (uint64_t)ix->value < vals[al].array_len) {
                        rs = vals[al].elems[(uint64_t)ix->value];
                    } else {
                        rs = vir_fmt(arena, "_s%u", seq++);
                        char *eb = NULL; size_t esz = 0;
                        FILE *ef = open_memstream(&eb, &esz);
                        fprintf(ef, "(define-fun %s () %s ", rs,
                                vir_sort_str(arena, mode, vals[al].width, vals[al].is_bool));
                        for (uint64_t k = 0; k + 1 < vals[al].array_len; ++k)
                            fprintf(ef, "(ite (= %s (_ bv%llu 64)) %s ",
                                    idx64, (unsigned long long)k, vals[al].elems[k]);
                        fputs(vals[al].elems[vals[al].array_len - 1], ef);
                        for (uint64_t k = 0; k + 1 < vals[al].array_len; ++k) fputc(')', ef);
                        fputc(')', ef);
                        fclose(ef);
                        strarr_push(&decls, arena_strdup(arena, eb));
                        free(eb);
                    }
                } else {
                    rs = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (select %s %s))",
                                                rs, vir_sort_str(arena, mode, vals[al].width, vals[al].is_bool),
                                                vals[al].sym, idx64));
                }
                vals[in->dst_local] = (VirVal){ .sym = rs, .width = vals[al].width,
                                                .is_signed = vals[al].is_signed, .is_bool = vals[al].is_bool, .valid = 1 };
                continue;
            }
            if (is_idx_store) {
                uint32_t al = in->dst_path.root_local;
                if (al >= lc || !vals[al].valid || !vals[al].is_array ||
                    !in->has_src_path || in->src_path.root_local >= lc || !vals[in->src_path.root_local].valid)
                    goto unsupp;
                const char *idx64 = NULL;
                if (!vir_proj_idx64(arena, &in->dst_path.projs[0].index_expr, lc, vals, &idx64)) goto unsupp;
                const char *bsig = vir_fmt(arena, "arr=%s[%llu],idx=%s",
                                           vals[al].sym, (unsigned long long)vals[al].array_len, idx64);
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals,
                       vir_fmt(arena, "(bvult %s (_ bv%llu 64))", idx64, (unsigned long long)vals[al].array_len),
                       pc_assume);
                const char *ns = vir_fmt(arena, "_s%u", seq++);
                if (vals[al].is_scalar_arr) {
                    const MirSymExpr *ix = &in->dst_path.projs[0].index_expr;
                    const char *vsym = vals[in->src_path.root_local].sym;
                    if (ix->kind == MIR_SYM_CONST && ix->value >= 0 && (uint64_t)ix->value < vals[al].array_len) {
                        vals[al].elems[(uint64_t)ix->value] = vsym;
                    } else {
                        for (uint64_t k = 0; k < vals[al].array_len; ++k) {
                            const char *en = vir_fmt(arena, "_ae%u", aseq++);
                            strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (ite (= %s (_ bv%llu 64)) %s %s))",
                                                        en, vir_sort_str(arena, mode, vals[al].width, vals[al].is_bool),
                                                        idx64, (unsigned long long)k, vsym, vals[al].elems[k]));
                            vals[al].elems[k] = en;
                        }
                    }
                    vals[al].sym = ns;
                } else {
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (store %s %s %s))",
                                                ns, vir_arr_sort_str(arena, vals[al].width, vals[al].is_bool),
                                                vals[al].sym, idx64, vals[in->src_path.root_local].sym));
                    vals[al].sym = ns;
                }
                continue;
            }

            switch (in->op) {
            case MIR_OP_NOP:
            case MIR_OP_END_SCOPE:
            case MIR_OP_LOOP_INDEX:
                break;

            case MIR_OP_CONST_FLOAT: {
                if (in->dst_local >= lc || mode == VIR_ARITH_MATH_INT) goto unsupp;
                uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                if (!vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &sgn, &ib, &isf) || !isf) goto unsupp;
                const char *fs = vir_fmt(arena, "_fl%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec %u))", fs, w));
                vals[in->dst_local] = (VirVal){ .sym = fs, .width = w, .is_signed = sgn, .is_float = 1, .valid = 1 };
                break;
            }
            case MIR_OP_CONST_INT: {
                if (in->dst_local >= lc) goto unsupp;
                uint32_t w = 0; int sgn = 0, ib = 0;
                vir_scalar_info(fn->locals[in->dst_local].type, &w, &sgn, &ib);
                vals[in->dst_local] = (VirVal){
                    .sym = ib ? (in->int_imm ? "true" : "false")
                              : vir_const_str(arena, mode, in->int_imm, w, sgn),
                    .width = w, .is_signed = sgn, .is_bool = ib, .valid = 1
                };
                if (fn->locals[in->dst_local].refinement_name) {
                    const char *rpred = NULL;
                    if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_local].refinement_name,
                                            &vals[in->dst_local], mode, &rpred, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, w, sgn,
                           in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_local].refinement_name,
                           pc, entry_vals, vals, rpred, pc_assume);
                }
                break;
            }
            case MIR_OP_CONST_BOOL:
                if (in->dst_local >= lc) goto unsupp;
                vals[in->dst_local] = (VirVal){
                    .sym = in->int_imm ? "true" : "false",
                    .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1
                };
                break;

            case MIR_OP_COPY:
            case MIR_OP_MOVE:
            case MIR_OP_LOAD:
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc || !vals[in->src_path.root_local].valid) goto unsupp;
                vals[in->dst_local] = vals[in->src_path.root_local];
                if (fn->locals[in->dst_local].refinement_name) {
                    const char *rpred = NULL;
                    if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_local].refinement_name,
                                            &vals[in->dst_local], mode, &rpred, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD,
                           vals[in->dst_local].width, vals[in->dst_local].is_signed,
                           in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_local].refinement_name,
                           pc, entry_vals, vals, rpred, pc_assume);
                }
                break;

            case MIR_OP_STORE:
                if (!in->has_dst_path || in->dst_path.root_local >= lc ||
                    !in->has_src_path || in->src_path.root_local >= lc || !vals[in->src_path.root_local].valid) goto unsupp;
                vals[in->dst_path.root_local] = vals[in->src_path.root_local];
                if (fn->locals[in->dst_path.root_local].refinement_name) {
                    const char *rpred = NULL;
                    if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_path.root_local].refinement_name,
                                            &vals[in->dst_path.root_local], mode, &rpred, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD,
                           vals[in->dst_path.root_local].width, vals[in->dst_path.root_local].is_signed,
                           in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_path.root_local].refinement_name,
                           pc, entry_vals, vals, rpred, pc_assume);
                }
                break;

            case MIR_OP_UNOP: {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc || !vals[in->src_path.root_local].valid) goto unsupp;
                if (mode == VIR_ARITH_MATH_INT && !vir_op_is_math_int_ok(in->op, in->sub_op)) goto unsupp;
                VirVal sv = vals[in->src_path.root_local];
                const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                if (sv.is_float) {
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec %u))", res_sym, sv.width));
                    vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = sv.width, .is_signed = 1, .is_float = 1, .valid = 1 };
                    break;
                }
                const char *expr = (in->sub_op == MIR_UN_NOT && sv.is_bool) ? vir_fmt(arena, "(not %s)", sv.sym)
                                 : (in->sub_op == MIR_UN_BNOT && !sv.is_bool) ? vir_fmt(arena, "(bvnot %s)", sv.sym)
                                 : (in->sub_op == MIR_UN_NEG && !sv.is_bool) ? (mode == VIR_ARITH_MATH_INT ? vir_fmt(arena, "(- %s)", sv.sym) : vir_fmt(arena, "(bvneg %s)", sv.sym))
                                 : NULL;
                if (!expr) goto unsupp;
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s %s)",
                                            res_sym, vir_sort_str(arena, mode, sv.width, sv.is_bool), expr));
                vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = sv.width, .is_signed = sv.is_signed, .is_bool = sv.is_bool, .valid = 1 };
                break;
            }

            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP: {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc) goto unsupp;
                if (mode == VIR_ARITH_MATH_INT && !vir_op_is_math_int_ok(in->op, in->sub_op)) goto unsupp;
                VirVal lv = vals[in->src_path.root_local], rv = vals[in->src2_path.root_local];
                if (!lv.valid || !rv.valid || lv.is_bool || rv.is_bool || lv.width != rv.width) goto unsupp;
                if (lv.is_float || rv.is_float) {
                    if (mode == VIR_ARITH_MATH_INT) goto unsupp;
                    const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec %u))", res_sym, lv.width));
                    vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = lv.width, .is_signed = 1, .is_float = 1, .valid = 1 };
                    break;
                }
                uint32_t w = lv.width; int sgn = lv.is_signed;
                const char *opsig = vir_fmt(arena, "lhs=%s:%c%u,rhs=%s:%c%u",
                                            lv.sym, sgn ? 'i' : 'u', w, rv.sym, rv.is_signed ? 'i' : 'u', w);
                const char *expr = NULL;
                uint32_t ob_assume = pc_assume;
                int is_chk = (in->op == MIR_OP_CHECKED_BINOP);

                if (mode == VIR_ARITH_MATH_INT) {
                    int64_t slo = 0, shi = 0; int_bounds_signed(w, &slo, &shi);
                    uint64_t uhi = int_max_unsigned(w);
                    if (in->sub_op == MIR_BIN_ADD) {
                        expr = vir_fmt(arena, "(+ %s %s)", lv.sym, rv.sym);
                        if (is_chk) {
                            const char *pred = sgn
                                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", smt_int_lit(arena, slo), expr, expr, smt_int_lit(arena, shi))
                                : vir_fmt(arena, "(<= %s %s)", expr, smt_uint_lit(arena, uhi));
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                                   in->line, in->col, VIR_OB_OVERFLOW, opsig, pc, entry_vals, vals, pred, ob_assume);
                        }
                    } else if (in->sub_op == MIR_BIN_SUB) {
                        expr = vir_fmt(arena, "(- %s %s)", lv.sym, rv.sym);
                        if (is_chk) {
                            const char *pred = sgn
                                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", smt_int_lit(arena, slo), expr, expr, smt_int_lit(arena, shi))
                                : vir_fmt(arena, "(>= %s 0)", expr);
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                                   in->line, in->col, sgn ? VIR_OB_OVERFLOW : VIR_OB_UNDERFLOW, opsig, pc, entry_vals, vals, pred, ob_assume);
                        }
                    } else if (in->sub_op == MIR_BIN_MUL) {
                        expr = vir_fmt(arena, "(* %s %s)", lv.sym, rv.sym);
                        if (is_chk) {
                            const char *pred = sgn
                                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", smt_int_lit(arena, slo), expr, expr, smt_int_lit(arena, shi))
                                : vir_fmt(arena, "(<= %s %s)", expr, smt_uint_lit(arena, uhi));
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                                   in->line, in->col, VIR_OB_OVERFLOW, opsig, pc, entry_vals, vals, pred, ob_assume);
                        }
                    } else if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
                        if (sgn) {
                            snprintf(err_buf, err_cap,
                                     "vir: signed div/mod in '%s' bb%u:i%u requires VIR_ARITH_BV (Euclidean Int div/mod differs from truncating machine semantics)",
                                     fn->name, bi, ii);
                            free(decls.items); free(obs.items); return 0;
                        }
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_DIV0, opsig, pc, entry_vals, vals,
                               vir_fmt(arena, "(distinct %s 0)", rv.sym), ob_assume);
                        expr = vir_fmt(arena, "(%s %s %s)", in->sub_op == MIR_BIN_DIV ? "div" : "mod", lv.sym, rv.sym);
                    } else goto unsupp;
                } else {
                    const char *bop = NULL;
                    switch (in->sub_op) {
                    case MIR_BIN_ADD: bop = "bvadd"; break;
                    case MIR_BIN_SUB: bop = "bvsub"; break;
                    case MIR_BIN_MUL: bop = "bvmul"; break;
                    case MIR_BIN_DIV: bop = sgn ? "bvsdiv" : "bvudiv"; break;
                    case MIR_BIN_MOD: bop = sgn ? "bvsrem" : "bvurem"; break;
                    case MIR_BIN_AND: bop = "bvand"; break;
                    case MIR_BIN_OR:  bop = "bvor";  break;
                    case MIR_BIN_XOR: bop = "bvxor"; break;
                    case MIR_BIN_SHL: bop = "bvshl"; break;
                    case MIR_BIN_SHR: bop = sgn ? "bvashr" : "bvlshr"; break;
                    default: goto unsupp;
                    }
                    if (is_chk && in->sub_op == MIR_BIN_ADD) {
                        const char *pred = sgn
                            ? vir_fmt(arena, "(and (=> (and (bvslt %s (_ bv0 %u)) (bvslt %s (_ bv0 %u))) (bvslt (bvadd %s %s) (_ bv0 %u))) (=> (and (bvsge %s (_ bv0 %u)) (bvsge %s (_ bv0 %u))) (bvsge (bvadd %s %s) (_ bv0 %u))))",
                                      lv.sym, w, rv.sym, w, lv.sym, rv.sym, w, lv.sym, w, rv.sym, w, lv.sym, rv.sym, w)
                            : vir_fmt(arena, "(bvuge (bvadd %s %s) %s)", lv.sym, rv.sym, lv.sym);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_OVERFLOW, opsig, pc, entry_vals, vals, pred, ob_assume);
                    } else if (is_chk && in->sub_op == MIR_BIN_SUB) {
                        const char *pred = sgn
                            ? vir_fmt(arena, "(and (=> (and (bvslt %s (_ bv0 %u)) (bvsge %s (_ bv0 %u))) (bvslt (bvsub %s %s) (_ bv0 %u))) (=> (and (bvsge %s (_ bv0 %u)) (bvslt %s (_ bv0 %u))) (bvsge (bvsub %s %s) (_ bv0 %u))))",
                                      lv.sym, w, rv.sym, w, lv.sym, rv.sym, w, lv.sym, w, rv.sym, w, lv.sym, rv.sym, w)
                            : vir_fmt(arena, "(bvuge %s %s)", lv.sym, rv.sym);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, sgn ? VIR_OB_OVERFLOW : VIR_OB_UNDERFLOW, opsig, pc, entry_vals, vals, pred, ob_assume);
                    } else if (is_chk && in->sub_op == MIR_BIN_MUL) {
                        const char *ext = sgn ? "sign" : "zero";
                        const char *pred = vir_fmt(arena, "(= (bvmul ((_ %s_extend %u) %s) ((_ %s_extend %u) %s)) ((_ %s_extend %u) (bvmul %s %s)))",
                                                   ext, w, lv.sym, ext, w, rv.sym, ext, w, lv.sym, rv.sym);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_OVERFLOW, opsig, pc, entry_vals, vals, pred, ob_assume);
                    } else if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_DIV0, opsig, pc, entry_vals, vals,
                               vir_fmt(arena, "(distinct %s (_ bv0 %u))", rv.sym, w), ob_assume);
                        if (sgn) {
                            uint64_t sbit = (w == 64) ? (1ULL << 63) : (1ULL << (w - 1));
                            uint64_t none = (w == 64) ? UINT64_MAX : ((1ULL << w) - 1ULL);
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                                   in->line, in->col, VIR_OB_INT_MIN_DIV, opsig, pc, entry_vals, vals,
                                   vir_fmt(arena, "(not (and (= %s (_ bv%llu %u)) (= %s (_ bv%llu %u))))",
                                           lv.sym, (unsigned long long)sbit, w, rv.sym, (unsigned long long)none, w), ob_assume);
                        } else if (in->sub_op == MIR_BIN_MOD) {
                            strarr_push(&decls, vir_fmt(arena, "(assert (=> (distinct %s (_ bv0 %u)) (bvult (bvurem %s %s) %s)))",
                                                        rv.sym, w, lv.sym, rv.sym, rv.sym));
                            pc_assume |= VIR_ASSUME_EUCLID_UMOD;
                        }
                    } else if (in->sub_op == MIR_BIN_SHL || in->sub_op == MIR_BIN_SHR) {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_SHIFT_OOB, opsig, pc, entry_vals, vals,
                               vir_fmt(arena, "(bvult %s (_ bv%u %u))", rv.sym, w, w), ob_assume);
                    }
                    expr = vir_fmt(arena, "(%s %s %s)", bop, lv.sym, rv.sym);
                }

                const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s %s)",
                                            res_sym, vir_sort_str(arena, mode, w, 0), expr));
                vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = w, .is_signed = sgn, .is_bool = 0, .valid = 1 };
                break;
            }

            case MIR_OP_CMP: {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc) goto unsupp;
                VirVal lv = vals[in->src_path.root_local], rv = vals[in->src2_path.root_local];
                if (!lv.valid || !rv.valid || lv.width != rv.width || lv.is_bool != rv.is_bool) goto unsupp;
                if (lv.is_float || rv.is_float) {
                    const char *cs = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s Bool)", cs));
                    vals[in->dst_local] = (VirVal){ .sym = cs, .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                    break;
                }
                const char *cop = NULL;
                if (mode == VIR_ARITH_MATH_INT || lv.is_bool) {
                    switch (in->sub_op) {
                    case MIR_CMP_EQ: cop = "="; break;
                    case MIR_CMP_NE: cop = "distinct"; break;
                    case MIR_CMP_LT: cop = "<"; break;
                    case MIR_CMP_LE: cop = "<="; break;
                    case MIR_CMP_GT: cop = ">"; break;
                    case MIR_CMP_GE: cop = ">="; break;
                    default: goto unsupp;
                    }
                } else {
                    switch (in->sub_op) {
                    case MIR_CMP_EQ: cop = "="; break;
                    case MIR_CMP_NE: cop = "distinct"; break;
                    case MIR_CMP_LT: cop = lv.is_signed ? "bvslt" : "bvult"; break;
                    case MIR_CMP_LE: cop = lv.is_signed ? "bvsle" : "bvule"; break;
                    case MIR_CMP_GT: cop = lv.is_signed ? "bvsgt" : "bvugt"; break;
                    case MIR_CMP_GE: cop = lv.is_signed ? "bvsge" : "bvuge"; break;
                    default: goto unsupp;
                    }
                }
                const char *cs = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Bool (%s %s %s))", cs, cop, lv.sym, rv.sym));
                vals[in->dst_local] = (VirVal){ .sym = cs, .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                break;
            }

            case MIR_OP_CAST: {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc) goto unsupp;
                VirVal sv = vals[in->src_path.root_local];
                uint32_t dw = 0; int dsgn = 0, dib = 0, disf = 0;
                if (!sv.valid || sv.is_bool || !vir_scalar_info_ex(fn->locals[in->dst_local].type, &dw, &dsgn, &dib, &disf) || dib) goto unsupp;
                if (sv.is_float != disf) {
                    snprintf(err_buf, err_cap, "vir: float<->int conversion in '%s' bb%u:i%u is unsupported (fail-closed)", fn->name, bi, ii);
                    free(decls.items); free(obs.items); return 0;
                }
                if (sv.is_float && disf) {
                    const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec %u))", res_sym, dw));
                    vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = dw, .is_signed = 1, .is_float = 1, .valid = 1 };
                    break;
                }
                const char *opsig = vir_fmt(arena, "src=%s:%c%u->%c%u",
                                            sv.sym, sv.is_signed ? 'i' : 'u', sv.width, dsgn ? 'i' : 'u', dw);
                const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                if (mode == VIR_ARITH_MATH_INT) {
                    if (in->int_imm == MIR_CAST_CHECKED) {
                        const char *pred = NULL;
                        if (dsgn) {
                            int64_t lo, hi; int_bounds_signed(dw, &lo, &hi);
                            pred = vir_fmt(arena, "(and (<= %s %s) (<= %s %s))",
                                           smt_int_lit(arena, lo), sv.sym, sv.sym, smt_int_lit(arena, hi));
                        } else {
                            pred = vir_fmt(arena, "(and (<= 0 %s) (<= %s %s))",
                                           sv.sym, sv.sym, smt_uint_lit(arena, int_max_unsigned(dw)));
                        }
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, dw, dsgn,
                               in->line, in->col, VIR_OB_CAST_RANGE, opsig, pc, entry_vals, vals, pred, pc_assume);
                    }
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Int %s)", res_sym, sv.sym));
                } else {
                    const char *ce = (dw == sv.width) ? sv.sym
                                   : (dw > sv.width) ? vir_fmt(arena, "((_ %s_extend %u) %s)", sv.is_signed ? "sign" : "zero", dw - sv.width, sv.sym)
                                                     : vir_fmt(arena, "((_ extract %u 0) %s)", dw - 1, sv.sym);
                    if (in->int_imm == MIR_CAST_CHECKED) {
                        uint32_t ww = (dw > sv.width ? dw : sv.width) + 1;
                        const char *lw = vir_fmt(arena, "((_ %s_extend %u) %s)", sv.is_signed ? "sign" : "zero", ww - sv.width, sv.sym);
                        const char *rw = vir_fmt(arena, "((_ %s_extend %u) %s)", dsgn ? "sign" : "zero", ww - dw, ce);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, dw, dsgn,
                               in->line, in->col, VIR_OB_CAST_RANGE, opsig, pc, entry_vals, vals,
                               vir_fmt(arena, "(= %s %s)", lw, rw), pc_assume);
                    }
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec %u) %s)", res_sym, dw, ce));
                }
                vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = dw, .is_signed = dsgn, .is_bool = 0, .valid = 1 };
                break;
            }

            case MIR_OP_CALL: {
                const MirFunc *callee = in->callee_name ? mir_find_func(mod, in->callee_name) : NULL;
                if (!callee || callee->is_extern || in->arg_count != callee->param_count) goto unsupp;
                VirVal *pre_args = callee->param_count ? arena_alloc(arena, sizeof(VirVal) * callee->param_count) : NULL;
                for (uint32_t ai = 0; ai < callee->param_count; ++ai) {
                    if (in->args[ai].path.proj_count > 0 || in->args[ai].path.root_local >= lc ||
                        !vals[in->args[ai].path.root_local].valid) goto unsupp;
                    if (vals[in->args[ai].path.root_local].is_array && !vals[in->args[ai].path.root_local].is_scalar_arr) goto unsupp;
                    pre_args[ai] = vals[in->args[ai].path.root_local];
                }
                /* Build callee pre-state substitution (scalars, scalarized arrays, flattened structs). */
                DxVar *cv = arena_alloc(arena, sizeof(DxVar) * (callee->param_count + 2));
                DxSubst *cs = arena_alloc(arena, sizeof(DxSubst) * (callee->param_count * (2u + VIR_SCALAR_ARR_MAX * 2u) + 4u));
                uint32_t cvc = 0, csc = 0;
                for (uint32_t ai = 0; ai < callee->param_count; ++ai) {
                    DxSort ds;
                    if (!dx_sort_from_mir_type(callee->params[ai].type, mode == VIR_ARITH_MATH_INT, &ds)) goto unsupp;
                    cv[cvc++] = (DxVar){ .name = callee->params[ai].name, .sort = ds, .mir_type = callee->params[ai].type };
                    DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                    nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = pre_args[ai].sym; nd->sort = ds;
                    if (pre_args[ai].is_scalar_arr) {
                        nd->arr_elems = vir_clone_elems(arena, &pre_args[ai]);
                        nd->arr_len = pre_args[ai].array_len;
                    }
                    cs[csc++] = (DxSubst){ .name = callee->params[ai].name, .expr = nd };
                    if (pre_args[ai].is_struct && pre_args[ai].st) {
                        for (uint32_t fi = 0; fi < pre_args[ai].st->field_count; ++fi) {
                            DxSort fs;
                            if (!dx_sort_from_mir_type(pre_args[ai].st->fields[fi].type, mode == VIR_ARITH_MATH_INT, &fs) ||
                                !pre_args[ai].elems[fi]) continue;
                            DxNode *fnd = arena_alloc(arena, sizeof(*fnd)); memset(fnd, 0, sizeof(*fnd));
                            fnd->kind = DX_VAR; fnd->is_raw_smt = 1; fnd->name = pre_args[ai].elems[fi]; fnd->sort = fs;
                            cs[csc++] = (DxSubst){
                                .name = vir_fmt(arena, "%s__%s", callee->params[ai].name, pre_args[ai].st->fields[fi].name),
                                .expr = fnd
                            };
                        }
                        if (callee->params[ai].mode != MIR_MODE_OUT && vir_struct_has_inv(pre_args[ai].st)) {
                            const char *ipred = NULL;
                            if (!vir_build_struct_inv_pred(arena, mod, pre_args[ai].st, &pre_args[ai], mode, &ipred, err_buf, err_cap)) {
                                free(decls.items); free(obs.items); return 0;
                            }
                            if (ipred)
                                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                                       in->line, in->col, VIR_OB_STRUCT_INV, pre_args[ai].st->name, pc,
                                       entry_vals, vals, ipred, pc_assume);
                        }
                    }
                    if (callee->params[ai].mode != MIR_MODE_OUT && callee->params[ai].refinement_name) {
                        const char *rpred = NULL;
                        if (!vir_build_ref_pred(arena, mod, callee->params[ai].refinement_name,
                                                &pre_args[ai], mode, &rpred, err_buf, err_cap)) {
                            free(decls.items); free(obs.items); return 0;
                        }
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD,
                               pre_args[ai].width, pre_args[ai].is_signed, in->line, in->col,
                               VIR_OB_REFINEMENT, callee->params[ai].refinement_name, pc,
                               entry_vals, vals, rpred, pc_assume);
                    }
                }
                const char *call_sig = vir_fmt(arena, "callee=%s,argc=%u", callee->name, callee->param_count);
                if (callee->requires_expr && callee->requires_expr[0]) {
                    DxNode *rn = NULL; int esc = 0;
                    if (!dx_parse_and_check(arena, mod, callee->requires_expr, cv, cvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &rn, NULL, &esc, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                           in->line, in->col, VIR_OB_REQUIRES, call_sig, pc, entry_vals, vals,
                           vir_dx_to_str(arena, rn, cs, csc), pc_assume);
                }
                int is_rec = (!is_ghost_proof && vir_is_recursive_edge(mod, fn, callee));
                int rec_ok = 1;
                if (is_rec) {
                    if (!fn_entry_dec || !callee->decreases_expr || !callee->decreases_expr[0]) {
                        rec_ok = 0;
                        free(decls.items); free(obs.items);
                        snprintf(err_buf, err_cap, "vir: recursive call to '%s' in '%s' requires @decreases(...)", callee->name, fn->name);
                        return 0;
                    }
                    DxNode *cdn = NULL; int esc = 0;
                    if (!dx_parse_and_check(arena, mod, callee->decreases_expr, cv, cvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 0, &cdn, NULL, &esc, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    const char *next_m = vir_dx_to_measure_str(arena, mode, cdn, cs, csc);
                    const char *term_pred = vir_fmt(arena, "(and %s (and %s %s))",
                                                    measure_ge0(arena, mode, fn_entry_dec),
                                                    measure_ge0(arena, mode, next_m),
                                                    measure_lt(arena, mode, next_m, fn_entry_dec));
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                           in->line, in->col, VIR_OB_TERMINATION, call_sig, pc, entry_vals, vals,
                           term_pred, pc_assume);
                }
                const char *ret_sym = NULL;
                if (!is_ghost_proof && in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                    const MirStruct *rst = NULL;
                    if (vir_struct_info(mod, fn->locals[in->dst_local].type, &rst)) {
                        ret_sym = vir_fmt(arena, "_cr%u", seq++);
                        VirVal rv_s = { .sym = ret_sym, .is_struct = 1, .st = rst, .valid = 1 };
                        for (uint32_t fi = 0; fi < rst->field_count; ++fi) {
                            uint32_t fw = 0; int fib = 0;
                            vir_scalar_info_ex(rst->fields[fi].type, &fw, NULL, &fib, NULL);
                            rv_s.elems[fi] = vir_fmt(arena, "%s__%s", ret_sym, rst->fields[fi].name);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                        rv_s.elems[fi], vir_sort_str(arena, mode, fw, fib)));
                        }
                        vals[in->dst_local] = rv_s;
                        if (vir_struct_has_inv(rst)) {
                            const char *ipred = NULL;
                            if (!vir_build_struct_inv_pred(arena, mod, rst, &rv_s, mode, &ipred, err_buf, err_cap)) {
                                free(decls.items); free(obs.items); return 0;
                            }
                            if (ipred) {
                                strarr_push(&decls, vir_fmt(arena, "(assert (=> %s %s))", pc, ipred));
                                pc_assume |= VIR_ASSUME_STRUCT_INV;
                            }
                        }
                    } else if (vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &sgn, &ib, &isf)) {
                        ret_sym = vir_fmt(arena, "_cr%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ret_sym, vir_sort_str(arena, mode, w, ib)));
                        vals[in->dst_local] = (VirVal){ .sym = ret_sym, .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
                        if (rec_ok && callee && !callee->is_extern && !callee->assurance.is_draft &&
                            callee->ret_refinement) {
                            const char *rpred = NULL;
                            if (!vir_build_ref_pred(arena, mod, callee->ret_refinement, &vals[in->dst_local],
                                                    mode, &rpred, err_buf, err_cap)) {
                                free(decls.items); free(obs.items); return 0;
                            }
                            if (rpred) {
                                strarr_push(&decls, vir_fmt(arena, "(assert (=> %s %s))", pc, rpred));
                                pc_assume |= VIR_ASSUME_REFINEMENT;
                            }
                        }
                    } else goto unsupp;
                }
                if (!is_ghost_proof) {
                    for (uint32_t ai = 0; ai < callee->param_count; ++ai) {
                        if (callee->params[ai].mode != MIR_MODE_MUT && callee->params[ai].mode != MIR_MODE_OUT) continue;
                        uint32_t rl = in->args[ai].path.root_local;
                        const char *hv = vir_fmt(arena, "_chv%u", seq++);
                        DxSort ds;
                        dx_sort_from_mir_type(callee->params[ai].type, mode == VIR_ARITH_MATH_INT, &ds);
                        if (vals[rl].is_scalar_arr) {
                            VirVal av = vals[rl]; av.sym = hv;
                            for (uint64_t k = 0; k < av.array_len; ++k) {
                                av.elems[k] = vir_fmt(arena, "%s__el%llu", hv, (unsigned long long)k);
                                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                            av.elems[k], vir_sort_str(arena, mode, av.width, av.is_bool)));
                            }
                            vals[rl] = av;
                            DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                            nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = hv; nd->sort = ds;
                            nd->arr_elems = vir_clone_elems(arena, &av); nd->arr_len = av.array_len;
                            cs[csc++] = (DxSubst){ .name = vir_fmt(arena, "post_%s", callee->params[ai].name), .expr = nd };
                        } else if (vals[rl].is_struct && vals[rl].st) {
                            VirVal sv = vals[rl]; sv.sym = hv;
                            for (uint32_t fi = 0; fi < sv.st->field_count; ++fi) {
                                uint32_t fw = 0; int fib = 0;
                                vir_scalar_info_ex(sv.st->fields[fi].type, &fw, NULL, &fib, NULL);
                                sv.elems[fi] = vir_fmt(arena, "%s__%s", hv, sv.st->fields[fi].name);
                                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                            sv.elems[fi], vir_sort_str(arena, mode, fw, fib)));
                                DxSort fs;
                                if (dx_sort_from_mir_type(sv.st->fields[fi].type, mode == VIR_ARITH_MATH_INT, &fs)) {
                                    DxNode *fnd = arena_alloc(arena, sizeof(*fnd)); memset(fnd, 0, sizeof(*fnd));
                                    fnd->kind = DX_VAR; fnd->is_raw_smt = 1; fnd->name = sv.elems[fi]; fnd->sort = fs;
                                    cs[csc++] = (DxSubst){
                                        .name = vir_fmt(arena, "post_%s__%s", callee->params[ai].name, sv.st->fields[fi].name),
                                        .expr = fnd
                                    };
                                }
                            }
                            vals[rl] = sv;
                            if (vir_struct_has_inv(sv.st)) {
                                const char *ipred = NULL;
                                if (!vir_build_struct_inv_pred(arena, mod, sv.st, &sv, mode, &ipred, err_buf, err_cap)) {
                                    free(decls.items); free(obs.items); return 0;
                                }
                                if (ipred) {
                                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s %s))", pc, ipred));
                                    pc_assume |= VIR_ASSUME_STRUCT_INV;
                                }
                            }
                        } else {
                            uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                            vir_scalar_info_ex(fn->locals[rl].type, &w, &sgn, &ib, &isf);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", hv, vir_sort_str(arena, mode, w, ib)));
                            vals[rl] = (VirVal){ .sym = hv, .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
                            if (rec_ok && !callee->is_extern && !callee->assurance.is_draft &&
                                callee->params[ai].refinement_name) {
                                const char *rpred = NULL;
                                if (!vir_build_ref_pred(arena, mod, callee->params[ai].refinement_name, &vals[rl],
                                                        mode, &rpred, err_buf, err_cap)) {
                                    free(decls.items); free(obs.items); return 0;
                                }
                                if (rpred) {
                                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s %s))", pc, rpred));
                                    pc_assume |= VIR_ASSUME_REFINEMENT;
                                }
                            }
                            DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                            nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = hv; nd->sort = ds;
                            cs[csc++] = (DxSubst){ .name = vir_fmt(arena, "post_%s", callee->params[ai].name), .expr = nd };
                        }
                    }
                }
                if (rec_ok && callee->ensures_expr && callee->ensures_expr[0]) {
                    if (ret_sym && callee->ret_type && callee->ret_type->kind != MIR_TY_VOID) {
                        DxSort rs;
                        dx_sort_from_mir_type(callee->ret_type, mode == VIR_ARITH_MATH_INT, &rs);
                        cv[cvc++] = (DxVar){ .name = "ret", .sort = rs, .mir_type = callee->ret_type };
                        DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                        nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = ret_sym; nd->sort = rs;
                        cs[csc++] = (DxSubst){ .name = "ret", .expr = nd };
                    }
                    DxNode *en = NULL; int esc = 0;
                    if (!dx_parse_and_check(arena, mod, callee->ensures_expr, cv, cvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &en, NULL, &esc, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s %s))", pc, vir_dx_to_str(arena, en, cs, csc)));
                    pc_assume |= VIR_ASSUME_CALLEE_ENSURES;
                }
                if (rec_ok && callee->ensures_ok_expr && callee->ensures_ok_expr[0] &&
                    !mir_func_may_fault(callee)) {
                    if (!callee->ensures_expr && ret_sym && callee->ret_type && callee->ret_type->kind != MIR_TY_VOID) {
                        DxSort rs;
                        dx_sort_from_mir_type(callee->ret_type, mode == VIR_ARITH_MATH_INT, &rs);
                        cv[cvc++] = (DxVar){ .name = "ret", .sort = rs, .mir_type = callee->ret_type };
                        DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                        nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = ret_sym; nd->sort = rs;
                        cs[csc++] = (DxSubst){ .name = "ret", .expr = nd };
                    }
                    DxNode *okn = NULL; int esc = 0;
                    if (!dx_parse_and_check(arena, mod, callee->ensures_ok_expr, cv, cvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &okn, NULL, &esc, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s %s))", pc, vir_dx_to_str(arena, okn, cs, csc)));
                    pc_assume |= VIR_ASSUME_CALLEE_ENSURES;
                }
                break;
            }

            default:
            unsupp:
                snprintf(err_buf, err_cap, "vir: unsupported opcode %d in '%s' bb%u:i%u (line %u)",
                         (int)in->op, fn->name, bi, ii, in->line);
                free(decls.items); free(obs.items);
                return 0;
            }
        }

        const MirTerm *t = &blk->term;
        if (t->kind == MIR_TERM_RET) {
            int has_ret = (t->has_ret_path && t->ret_path.proj_count == 0 && t->ret_path.root_local < lc);
            if (has_ret && fn->locals[t->ret_path.root_local].is_ghost) {
                snprintf(err_buf, err_cap, "vir: ghost local returned from '%s'", fn->name);
                free(decls.items); free(obs.items); return 0;
            }
            if (has_ret && fn->ret_refinement) {
                const char *rpred = NULL;
                if (!vir_build_ref_pred(arena, mod, fn->ret_refinement, &vals[t->ret_path.root_local],
                                        mode, &rpred, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 200u, MIR_OP_NOP, MIR_BIN_ADD,
                       vals[t->ret_path.root_local].width, vals[t->ret_path.root_local].is_signed,
                       t->line, t->col, VIR_OB_REFINEMENT, fn->ret_refinement, pc, entry_vals, vals,
                       rpred, pc_assume);
            }
            if (has_ret && vals[t->ret_path.root_local].is_struct && vir_struct_has_inv(vals[t->ret_path.root_local].st)) {
                const char *ipred = NULL;
                if (!vir_build_struct_inv_pred(arena, mod, vals[t->ret_path.root_local].st,
                                               &vals[t->ret_path.root_local], mode, &ipred, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                if (ipred)
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 201u, MIR_OP_NOP, MIR_BIN_ADD,
                           0, 0, t->line, t->col, VIR_OB_STRUCT_INV, vals[t->ret_path.root_local].st->name,
                           pc, entry_vals, vals, ipred, pc_assume);
            }
            for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                uint32_t lid = fn->params[pi].local_id;
                if (lid < lc && vals[lid].is_struct && vir_struct_has_inv(vals[lid].st)) {
                    const char *ipred = NULL;
                    if (!vir_build_struct_inv_pred(arena, mod, vals[lid].st, &vals[lid], mode, &ipred, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    if (ipred)
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 210u + pi, MIR_OP_NOP, MIR_BIN_ADD,
                               0, 0, t->line, t->col, VIR_OB_STRUCT_INV, vals[lid].st->name,
                               pc, entry_vals, vals, ipred, pc_assume);
                }
            }
            if (fn->ensures_expr && fn->ensures_expr[0]) {
                int valid_ret = (has_ret && vals[t->ret_path.root_local].valid);
                const char *rsym = valid_ret ? vals[t->ret_path.root_local].sym : NULL;
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && vals[fn->params[pi].local_id].valid)
                        post_syms[pi] = vals[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_ex(arena, fn, entry_vals, 0, rsym, valid_ret, post_syms, vals, mode, &ev, &evc, &es, &esc);
                DxNode *ens = (fn->contracts_ast_mode == (mode == VIR_ARITH_MATH_INT) && fn->ens_ast)
                                  ? fn->ens_ast : NULL;
                int esc_err = 0;
                if (!ens && !dx_parse_and_check(arena, mod, fn->ensures_expr, ev, evc,
                                                mode == VIR_ARITH_MATH_INT, 0, 1, &ens, NULL, &esc_err, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                DxDefinedOb *edefs = NULL; uint32_t edcnt = 0;
                dx_collect_definedness(arena, ens, "v_", es, esc, "true", &edefs, &edcnt);
                for (uint32_t di = 0; di < edcnt; ++di) {
                    VirObKind dk = !strcmp(edefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                                 : (!strcmp(edefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                    const char *gpc = (!strcmp(edefs[di].guard_smt, "true"))
                                          ? pc : vir_fmt(arena, "(and %s %s)", pc, edefs[di].guard_smt);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 100u + di, MIR_OP_NOP, MIR_BIN_ADD,
                           0, 0, t->line, t->col, dk, vir_fmt(arena, "ens_def=%u", di),
                           gpc, entry_vals, vals, edefs[di].smt_pred, pc_assume);
                }
                const char *opsig = valid_ret ? vir_fmt(arena, "ret=%s", rsym) : "ret=void";
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count, MIR_OP_NOP, MIR_BIN_ADD,
                       valid_ret ? vals[t->ret_path.root_local].width : 0,
                       valid_ret ? vals[t->ret_path.root_local].is_signed : 0,
                       t->line, t->col, VIR_OB_ENSURES, opsig, pc, entry_vals, vals,
                       vir_dx_to_str(arena, ens, es, esc), pc_assume);
            }
            if (fn->ensures_ok_expr && fn->ensures_ok_expr[0]) {
                int valid_ret = (has_ret && vals[t->ret_path.root_local].valid);
                const char *rsym = valid_ret ? vals[t->ret_path.root_local].sym : NULL;
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && vals[fn->params[pi].local_id].valid)
                        post_syms[pi] = vals[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_ex(arena, fn, entry_vals, 0, rsym, valid_ret, post_syms, vals, mode, &ev, &evc, &es, &esc);
                DxNode *ens_ok = NULL; int esc_err = 0;
                if (!dx_parse_and_check(arena, mod, fn->ensures_ok_expr, ev, evc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &ens_ok, NULL, &esc_err, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                const char *opsig = valid_ret ? vir_fmt(arena, "ok_ret=%s", rsym) : "ok_ret=void";
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 1u, MIR_OP_NOP, MIR_BIN_ADD,
                       valid_ret ? vals[t->ret_path.root_local].width : 0,
                       valid_ret ? vals[t->ret_path.root_local].is_signed : 0,
                       t->line, t->col, VIR_OB_ENSURES, opsig, pc, entry_vals, vals,
                       vir_dx_to_str(arena, ens_ok, es, esc), pc_assume);
            }
        } else if (t->kind == MIR_TERM_FAULT_RET) {
            for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                uint32_t lid = fn->params[pi].local_id;
                if (lid < lc && vals[lid].is_struct && vir_struct_has_inv(vals[lid].st)) {
                    const char *ipred = NULL;
                    if (!vir_build_struct_inv_pred(arena, mod, vals[lid].st, &vals[lid], mode, &ipred, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    if (ipred)
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 210u + pi, MIR_OP_NOP, MIR_BIN_ADD,
                               0, 0, t->line, t->col, VIR_OB_STRUCT_INV, vals[lid].st->name,
                               pc, entry_vals, vals, ipred, pc_assume);
                }
            }
            if (fn->assurance.is_strong_fault_rollback) {
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    if (fn->params[pi].mode != MIR_MODE_MUT) continue;
                    uint32_t lid = fn->params[pi].local_id;
                    if (lid >= lc || !entry_vals[lid].valid || !vals[lid].valid) {
                        free(decls.items); free(obs.items);
                        snprintf(err_buf, err_cap, "vir: unmodeled rollback param '%s' in '%s'", fn->params[pi].name, fn->name);
                        return 0;
                    }
                    if (vals[lid].is_struct && vals[lid].st) {
                        if (!vir_struct_all_fields_valid(&vals[lid])) {
                            free(decls.items); free(obs.items);
                            snprintf(err_buf, err_cap, "vir: uninitialized field in rollback struct '%s'", fn->params[pi].name);
                            return 0;
                        }
                        for (uint32_t fi = 0; fi < vals[lid].st->field_count; ++fi) {
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + pi * 32u + fi, MIR_OP_NOP, MIR_BIN_ADD,
                                   0, 0, t->line, t->col, VIR_OB_FAULT_ENSURES,
                                   vir_fmt(arena, "rollback=%s.%s", fn->params[pi].name, vals[lid].st->fields[fi].name),
                                   pc, entry_vals, vals,
                                   vir_fmt(arena, "(= %s %s)", vals[lid].elems[fi], entry_vals[lid].elems[fi]), pc_assume);
                        }
                    } else if (vals[lid].is_scalar_arr) {
                        for (uint64_t k = 0; k < vals[lid].array_len; ++k) {
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + pi * 32u + (uint32_t)k, MIR_OP_NOP, MIR_BIN_ADD,
                                   vals[lid].width, vals[lid].is_signed, t->line, t->col, VIR_OB_FAULT_ENSURES,
                                   vir_fmt(arena, "rollback=%s[%llu]", fn->params[pi].name, (unsigned long long)k),
                                   pc, entry_vals, vals,
                                   vir_fmt(arena, "(= %s %s)", vals[lid].elems[k], entry_vals[lid].elems[k]), pc_assume);
                        }
                    } else {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + pi, MIR_OP_NOP, MIR_BIN_ADD,
                               vals[lid].width, vals[lid].is_signed, t->line, t->col, VIR_OB_FAULT_ENSURES,
                               vir_fmt(arena, "rollback=%s", fn->params[pi].name), pc, entry_vals, vals,
                               vir_fmt(arena, "(= %s %s)", vals[lid].sym, entry_vals[lid].sym), pc_assume);
                    }
                }
            }
            if (fn->ensures_err_expr && fn->ensures_err_expr[0]) {
                int has_ret = (t->has_ret_path && t->ret_path.proj_count == 0 && t->ret_path.root_local < lc);
                int valid_ret = (has_ret && vals[t->ret_path.root_local].valid);
                const char *rsym = valid_ret ? vals[t->ret_path.root_local].sym : NULL;
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && vals[fn->params[pi].local_id].valid)
                        post_syms[pi] = vals[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_ex(arena, fn, entry_vals, 0, rsym, valid_ret, post_syms, vals, mode, &ev, &evc, &es, &esc);
                DxNode *ens_err = NULL; int esc_err = 0;
                if (!dx_parse_and_check(arena, mod, fn->ensures_err_expr, ev, evc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &ens_err, NULL, &esc_err, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                const char *opsig = valid_ret ? vir_fmt(arena, "err_ret=%s", rsym) : "err_ret=void";
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + fn->param_count, MIR_OP_NOP, MIR_BIN_ADD,
                       valid_ret ? vals[t->ret_path.root_local].width : 0,
                       valid_ret ? vals[t->ret_path.root_local].is_signed : 0,
                       t->line, t->col, VIR_OB_FAULT_ENSURES, opsig, pc, entry_vals, vals,
                       vir_dx_to_str(arena, ens_err, es, esc), pc_assume);
            }
        } else if (t->kind == MIR_TERM_BR && t->target < nb) {
            int be_li = find_backedge_loop(loops, lcnt, bi, t->target);
            if (be_li >= 0) {
                VirLoop *blp = &loops[be_li];
                DxVar *bv = NULL; DxSubst *bs = NULL; uint32_t bvc = 0, bsc = 0;
                build_env_subst(arena, fn, vals, 1, NULL, 0, NULL, mode, &bv, &bvc, &bs, &bsc);
                DxNode *inv_b = NULL; int esc = 0;
                if (!dx_parse_and_check(arena, mod, blp->inv_expr, bv, bvc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &inv_b, NULL, &esc, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                       t->line, t->col, VIR_OB_INV_PRESERVE, blp->inv_expr, pc,
                       entry_vals, vals, vir_dx_to_str(arena, inv_b, bs, bsc), pc_assume);
                if (blp->dec_checked && blp->dec_expr) {
                    DxNode *dn = NULL;
                    if (!dx_parse_and_check(arena, mod, blp->dec_expr, bv, bvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    const char *next_m = vir_dx_to_measure_str(arena, mode, dn, bs, bsc);
                    const char *pred = vir_fmt(arena, "(and %s (and %s %s))",
                                               measure_ge0(arena, mode, blp->entry_dec_smt),
                                               measure_ge0(arena, mode, next_m),
                                               measure_lt(arena, mode, next_m, blp->entry_dec_smt));
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_SUB, 0, 0,
                           t->line, t->col, VIR_OB_TERMINATION, blp->dec_expr, pc,
                           entry_vals, vals, pred, pc_assume);
                }
            } else {
                push_vir_edge(arena, in_edges, in_cnt, in_cap, t->target, bi, pc, pc_assume, lc, vals);
            }
        } else if (t->kind == MIR_TERM_COND_BR && t->cond_local < lc && vals[t->cond_local].valid && vals[t->cond_local].is_bool) {
            if (fn->locals[t->cond_local].is_ghost) {
                snprintf(err_buf, err_cap, "vir: ghost local controls branch in '%s'", fn->name);
                free(decls.items); free(obs.items); return 0;
            }
            const char *tpc = vir_fmt(arena, "_e%u", seq++);
            const char *epc = vir_fmt(arena, "_e%u", seq++);
            strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Bool (and %s %s))", tpc, pc, vals[t->cond_local].sym));
            strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Bool (and %s (not %s)))", epc, pc, vals[t->cond_local].sym));
            uint32_t tgts[2] = { t->target, t->else_target };
            const char *conds[2] = { tpc, epc };
            for (int k = 0; k < 2; ++k) {
                uint32_t d = tgts[k];
                if (d >= nb) continue;
                int be_li = find_backedge_loop(loops, lcnt, bi, d);
                if (be_li >= 0) {
                    VirLoop *blp = &loops[be_li];
                    DxVar *bv = NULL; DxSubst *bs = NULL; uint32_t bvc = 0, bsc = 0;
                    build_env_subst(arena, fn, vals, 1, NULL, 0, NULL, mode, &bv, &bvc, &bs, &bsc);
                    DxNode *inv_b = NULL; int esc = 0;
                    if (!dx_parse_and_check(arena, mod, blp->inv_expr, bv, bvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &inv_b, NULL, &esc, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                           t->line, t->col, VIR_OB_INV_PRESERVE, blp->inv_expr, conds[k],
                           entry_vals, vals, vir_dx_to_str(arena, inv_b, bs, bsc), pc_assume | VIR_ASSUME_BRANCH_COND);
                    if (blp->dec_checked && blp->dec_expr) {
                        DxNode *dn = NULL;
                        if (!dx_parse_and_check(arena, mod, blp->dec_expr, bv, bvc,
                                                mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap)) {
                            free(decls.items); free(obs.items); return 0;
                        }
                        const char *next_m = vir_dx_to_measure_str(arena, mode, dn, bs, bsc);
                        const char *pred = vir_fmt(arena, "(and %s (and %s %s))",
                                                   measure_ge0(arena, mode, blp->entry_dec_smt),
                                                   measure_ge0(arena, mode, next_m),
                                                   measure_lt(arena, mode, next_m, blp->entry_dec_smt));
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_SUB, 0, 0,
                               t->line, t->col, VIR_OB_TERMINATION, blp->dec_expr, conds[k],
                               entry_vals, vals, pred, pc_assume | VIR_ASSUME_BRANCH_COND);
                    }
                } else {
                    push_vir_edge(arena, in_edges, in_cnt, in_cap, d, bi, conds[k],
                                  pc_assume | VIR_ASSUME_BRANCH_COND, lc, vals);
                }
            }
        } else if (t->kind != MIR_TERM_UNREACHABLE) {
            snprintf(err_buf, err_cap, "vir: unsupported terminator %d in '%s' bb%u", (int)t->kind, fn->name, bi);
            free(decls.items); free(obs.items); return 0;
        }
    }

    if (out_vf) {
        memset(out_vf, 0, sizeof(*out_vf));
        out_vf->name = arena_strdup(arena, fn->name);
        out_vf->mode = mode;
        out_vf->uses_arrays = uses_arrays;
        out_vf->ssa_count = seq;
        memcpy(out_vf->mir_sha256, mir_sha, 65);
        out_vf->decls = arena_alloc(arena, sizeof(const char *) * (decls.count ? decls.count : 1));
        if (decls.count) memcpy(out_vf->decls, decls.items, sizeof(const char *) * decls.count);
        out_vf->decl_count = decls.count;
        out_vf->req_decl_count = req_decl_count;
        out_vf->obs = arena_alloc(arena, sizeof(VirObligation) * (obs.count ? obs.count : 1));
        if (obs.count) memcpy(out_vf->obs, obs.items, sizeof(VirObligation) * obs.count);
        out_vf->ob_count = obs.count;
    }
    free(decls.items); free(obs.items);
    return 1;
}

/* =========================================================================
 * Independent Expected-Obligation Extractor (intentionally separate from
 * vir_lower_func so dropped/altered rules inside lowering are caught).
 * ========================================================================= */
static const char *indep_arith_pred(Arena *arena, VirArithMode mode,
                                    MirSubOp sub, uint32_t w, int sgn,
                                    const char *ls, const char *rs,
                                    uint32_t src_w, int src_sgn,
                                    VirObKind kind) {
    if (mode == VIR_ARITH_MATH_INT) {
        int64_t slo = 0, shi = 0; int_bounds_signed(w, &slo, &shi);
        uint64_t uhi = int_max_unsigned(w);
        if (kind == VIR_OB_DIV0) return vir_fmt(arena, "(distinct %s 0)", rs);
        if (kind == VIR_OB_UNDERFLOW) return vir_fmt(arena, "(>= (- %s %s) 0)", ls, rs);
        if (kind == VIR_OB_OVERFLOW) {
            const char *aop = (sub == MIR_BIN_ADD) ? "+" : (sub == MIR_BIN_SUB) ? "-" : "*";
            const char *ex = vir_fmt(arena, "(%s %s %s)", aop, ls, rs);
            return sgn
                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", smt_int_lit(arena, slo), ex, ex, smt_int_lit(arena, shi))
                : vir_fmt(arena, "(<= %s %s)", ex, smt_uint_lit(arena, uhi));
        }
        if (kind == VIR_OB_CAST_RANGE) {
            (void)src_w; (void)src_sgn;
            return sgn
                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", smt_int_lit(arena, slo), ls, ls, smt_int_lit(arena, shi))
                : vir_fmt(arena, "(and (<= 0 %s) (<= %s %s))", ls, ls, smt_uint_lit(arena, uhi));
        }
        return NULL;
    }
    if (kind == VIR_OB_DIV0) return vir_fmt(arena, "(distinct %s (_ bv0 %u))", rs, w);
    if (kind == VIR_OB_INT_MIN_DIV) {
        uint64_t sbit = (w == 64) ? (1ULL << 63) : (1ULL << (w - 1));
        uint64_t none = (w == 64) ? UINT64_MAX : ((1ULL << w) - 1ULL);
        return vir_fmt(arena, "(not (and (= %s (_ bv%llu %u)) (= %s (_ bv%llu %u))))",
                       ls, (unsigned long long)sbit, w, rs, (unsigned long long)none, w);
    }
    if (kind == VIR_OB_SHIFT_OOB) return vir_fmt(arena, "(bvult %s (_ bv%u %u))", rs, w, w);
    if (kind == VIR_OB_UNDERFLOW) return vir_fmt(arena, "(bvuge %s %s)", ls, rs);
    if (kind == VIR_OB_OVERFLOW) {
        if (sub == MIR_BIN_ADD)
            return sgn
                ? vir_fmt(arena, "(and (=> (and (bvslt %s (_ bv0 %u)) (bvslt %s (_ bv0 %u))) (bvslt (bvadd %s %s) (_ bv0 %u))) (=> (and (bvsge %s (_ bv0 %u)) (bvsge %s (_ bv0 %u))) (bvsge (bvadd %s %s) (_ bv0 %u))))",
                          ls, w, rs, w, ls, rs, w, ls, w, rs, w, ls, rs, w)
                : vir_fmt(arena, "(bvuge (bvadd %s %s) %s)", ls, rs, ls);
        if (sub == MIR_BIN_SUB && sgn)
            return vir_fmt(arena, "(and (=> (and (bvslt %s (_ bv0 %u)) (bvsge %s (_ bv0 %u))) (bvslt (bvsub %s %s) (_ bv0 %u))) (=> (and (bvsge %s (_ bv0 %u)) (bvslt %s (_ bv0 %u))) (bvsge (bvsub %s %s) (_ bv0 %u))))",
                           ls, w, rs, w, ls, rs, w, ls, w, rs, w, ls, rs, w);
        if (sub == MIR_BIN_MUL) {
            const char *ext = sgn ? "sign" : "zero";
            return vir_fmt(arena, "(= (bvmul ((_ %s_extend %u) %s) ((_ %s_extend %u) %s)) ((_ %s_extend %u) (bvmul %s %s)))",
                           ext, w, ls, ext, w, rs, ext, w, ls, rs);
        }
    }
    if (kind == VIR_OB_CAST_RANGE) {
        const char *ce = (w == src_w) ? ls
                       : (w > src_w) ? vir_fmt(arena, "((_ %s_extend %u) %s)", src_sgn ? "sign" : "zero", w - src_w, ls)
                                     : vir_fmt(arena, "((_ extract %u 0) %s)", w - 1, ls);
        uint32_t ww = (w > src_w ? w : src_w) + 1;
        const char *lw = vir_fmt(arena, "((_ %s_extend %u) %s)", src_sgn ? "sign" : "zero", ww - src_w, ls);
        const char *rw = vir_fmt(arena, "((_ %s_extend %u) %s)", sgn ? "sign" : "zero", ww - w, ce);
        return vir_fmt(arena, "(= %s %s)", lw, rw);
    }
    return NULL;
}

int vir_extract_expected_obligations(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                     VirArithMode mode, VirObligation **expected_out,
                                     uint32_t *count_out, char *err_buf, size_t err_cap) {
    if (!mod || !fn || fn->is_extern || fn->block_count == 0) {
        snprintf(err_buf, err_cap, "vir-indep: invalid function");
        return 0;
    }
    uint32_t lc = fn->local_count, nb = fn->block_count;
    for (uint32_t li = 0; li < lc; ++li) {
        uint32_t w = 0; int s = 0, b = 0, isf = 0; uint64_t al = 0;
        const MirStruct *st = NULL;
        if (fn->locals[li].is_global) {
            snprintf(err_buf, err_cap, "vir-indep: global unsupported"); return 0;
        }
        if (vir_array_info(fn->locals[li].type, &al, &w, &s, &b)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir-indep: array requires BV/ABV"); return 0;
            }
        } else if (vir_struct_info(mod, fn->locals[li].type, &st)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir-indep: struct requires BV"); return 0;
            }
        } else if (!vir_scalar_info_ex(fn->locals[li].type, &w, &s, &b, &isf)) {
            snprintf(err_buf, err_cap, "vir-indep: non-scalar/global local unsupported");
            return 0;
        } else if (isf && mode == VIR_ARITH_MATH_INT) {
            snprintf(err_buf, err_cap, "vir-indep: float requires BV"); return 0;
        }
    }
    int depth_acyclic = 1;
    if (fn->assurance.max_depth > 0) {
        uint32_t nf = 0; for (const MirFunc *f = mod->funcs; f; f = f->next) nf++;
        const MirFunc **stk = calloc(nf ? nf + 1 : 1, sizeof(*stk));
        unsigned long long dmax = 0;
        depth_acyclic = vir_static_call_depth(mod, fn, stk, 0, &dmax);
        free(stk);
        if (depth_acyclic && dmax > fn->assurance.max_depth) {
            snprintf(err_buf, err_cap, "vir-indep: max_depth exceeded"); return 0;
        }
        if (!depth_acyclic && (!fn->decreases_expr || !fn->decreases_expr[0] ||
                               strchr(fn->decreases_expr, ',') != NULL ||
                               fn->assurance.max_depth < 2u ||
                               fn->assurance.max_depth > (1ULL << 62))) {
            snprintf(err_buf, err_cap, "vir-indep: recursive max_depth invalid"); return 0;
        }
    }
    VirLoop *loops = NULL; uint32_t lcnt = 0;
    find_vir_loops(arena, fn, &loops, &lcnt);
    for (uint32_t i = 0; i < lcnt; ++i) {
        if (!loops[i].inv_expr || !loops[i].inv_expr[0]) {
            snprintf(err_buf, err_cap, "vir-indep: loop missing @invariant");
            return 0;
        }
    }
    uint32_t *order = arena_alloc(arena, sizeof(uint32_t) * nb);
    uint32_t n_ord = 0;
    if (!topo_with_loops(fn, loops, lcnt, order, &n_ord, err_buf, err_cap)) return 0;

    char mir_sha[65];
    vir_compute_func_mir_sha256(arena, fn, mir_sha);
    uint32_t base_assume = fn->requires_expr ? VIR_ASSUME_REQUIRES : VIR_ASSUME_NONE;

    VirVal *entry_env = lc ? arena_alloc(arena, sizeof(*entry_env) * lc) : NULL;
    if (lc) memset(entry_env, 0, sizeof(*entry_env) * lc);
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        uint32_t lid = fn->params[pi].local_id, w = 0; int s = 0, b = 0, isf = 0; uint64_t al = 0;
        const MirStruct *st = NULL;
        const char *ps = vir_fmt(arena, "v_%s", fn->params[pi].name);
        if (lid < lc && vir_array_info(fn->params[pi].type, &al, &w, &s, &b)) {
            VirVal av = { .sym = ps, .width = w, .is_signed = s, .is_bool = b,
                          .is_array = 1, .is_scalar_arr = (al <= VIR_SCALAR_ARR_MAX),
                          .array_len = al, .valid = 1 };
            if (av.is_scalar_arr) {
                for (uint64_t k = 0; k < al; ++k)
                    av.elems[k] = vir_fmt(arena, "%s__el%llu", ps, (unsigned long long)k);
            }
            entry_env[lid] = av;
            continue;
        }
        if (lid < lc && vir_struct_info(mod, fn->params[pi].type, &st)) {
            VirVal sv = { .sym = ps, .is_struct = 1, .st = st, .valid = 1 };
            for (uint32_t fi = 0; fi < st->field_count; ++fi)
                sv.elems[fi] = vir_fmt(arena, "%s__%s", ps, st->fields[fi].name);
            entry_env[lid] = sv;
            if (fn->params[pi].mode != MIR_MODE_OUT && vir_struct_has_inv(st))
                base_assume |= VIR_ASSUME_STRUCT_INV;
            continue;
        }
        if (lid >= lc || !vir_scalar_info_ex(fn->params[pi].type, &w, &s, &b, &isf)) {
            snprintf(err_buf, err_cap, "vir-indep: unsupported param"); return 0;
        }
        entry_env[lid] = (VirVal){ .sym = ps, .width = w, .is_signed = s, .is_bool = b, .is_float = isf, .valid = 1 };
        if (fn->params[pi].mode != MIR_MODE_OUT && fn->params[pi].refinement_name)
            base_assume |= VIR_ASSUME_REFINEMENT;
    }
    const char *fn_entry_dec = NULL;
    if (fn->decreases_expr && fn->decreases_expr[0]) {
        DxVar *dv = NULL; DxSubst *ds = NULL; uint32_t dvc = 0, dsc = 0;
        build_env_subst(arena, fn, entry_env, 0, NULL, 0, NULL, mode, &dv, &dvc, &ds, &dsc);
        DxNode *dn = NULL; int esc = 0;
        if (!dx_parse_and_check(arena, mod, fn->decreases_expr, dv, dvc,
                                mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap))
            return 0;
        fn_entry_dec = vir_dx_to_measure_str(arena, mode, dn, ds, dsc);
    }

    VirObVec exp = {0};
    if (fn->requires_expr && fn->requires_expr[0]) {
        DxVar *rv = NULL; DxSubst *rs = NULL; uint32_t rvc = 0, rsc = 0;
        build_env_subst(arena, fn, entry_env, 0, NULL, 0, NULL, mode, &rv, &rvc, &rs, &rsc);
        DxNode *req = (fn->contracts_ast_mode == (mode == VIR_ARITH_MATH_INT) && fn->req_ast)
                          ? fn->req_ast : NULL;
        int esc = 0;
        if (!req && !dx_parse_and_check(arena, mod, fn->requires_expr, rv, rvc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &req, NULL, &esc, err_buf, err_cap))
            return 0;
        DxDefinedOb *rdefs = NULL; uint32_t rdcnt = 0;
        dx_collect_definedness(arena, req, "v_", rs, rsc, "true", &rdefs, &rdcnt);
        for (uint32_t di = 0; di < rdcnt; ++di) {
            VirObKind dk = !strcmp(rdefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                         : (!strcmp(rdefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
            add_ob(arena, &exp, fn, mir_sha, 0, 1000u + di, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                   fn->line, fn->col, dk, vir_fmt(arena, "req_def=%u", di),
                   rdefs[di].guard_smt, entry_env, entry_env, rdefs[di].smt_pred, VIR_ASSUME_NONE);
        }
    }
    if (!depth_acyclic && fn->assurance.max_depth > 0 && fn_entry_dec) {
        unsigned long long kb = fn->assurance.max_depth;
        const char *pred = (mode == VIR_ARITH_MATH_INT)
            ? vir_fmt(arena, "(and (<= 0 %s) (< %s %llu))", fn_entry_dec, fn_entry_dec, kb)
            : vir_fmt(arena, "(and (bvsge %s (_ bv0 66)) (bvslt %s (_ bv%llu 66)))", fn_entry_dec, fn_entry_dec, kb);
        add_ob(arena, &exp, fn, mir_sha, 0, 0, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
               fn->line, fn->col, VIR_OB_DEPTH,
               vir_fmt(arena, "max_depth=%llu,measure=%s", kb, fn->decreases_expr),
               "true", entry_env, entry_env, pred, base_assume);
    }

    VirEdge **preds = arena_alloc(arena, sizeof(*preds) * nb);
    uint32_t *pcnt = arena_alloc(arena, sizeof(*pcnt) * nb);
    uint32_t *pcap = arena_alloc(arena, sizeof(*pcap) * nb);
    memset(preds, 0, sizeof(*preds) * nb);
    memset(pcnt, 0, sizeof(*pcnt) * nb);
    memset(pcap, 0, sizeof(*pcap) * nb);

    uint32_t seq = 0, aseq = 0;

    for (uint32_t oi = 0; oi < n_ord; ++oi) {
        uint32_t bi = order[oi];
        const MirBlock *blk = &fn->blocks[bi];
        VirVal *env = lc ? arena_alloc(arena, sizeof(*env) * lc) : NULL;
        if (lc) memset(env, 0, sizeof(*env) * lc);
        const char *pc = "true";
        uint32_t assume = base_assume;

        if (bi == 0) {
            if (lc) memcpy(env, entry_env, sizeof(*env) * lc);
        } else if (pcnt[bi] == 0) {
            continue;
        } else if (pcnt[bi] == 1) {
            pc = preds[bi][0].pc;
            assume = preds[bi][0].assume;
            if (lc) memcpy(env, preds[bi][0].vals, sizeof(*env) * lc);
        } else {
            pc = vir_fmt(arena, "_pc_b%u", bi);
            assume = base_assume;
            for (uint32_t e = 0; e < pcnt[bi]; ++e) assume |= preds[bi][e].assume;
            for (uint32_t li = 0; li < lc; ++li) {
                int ok = 1, same = 1;
                VirVal f = preds[bi][0].vals[li];
                for (uint32_t e = 0; e < pcnt[bi]; ++e) {
                    VirVal ev = preds[bi][e].vals[li];
                    if (!ev.valid || ev.width != f.width || ev.is_signed != f.is_signed ||
                        ev.is_bool != f.is_bool || ev.is_array != f.is_array || ev.array_len != f.array_len) {
                        ok = 0; break;
                    }
                    if (strcmp(ev.sym, f.sym) != 0) same = 0;
                }
                if (!ok) continue;
                if (same) {
                    env[li] = f;
                } else if (f.is_scalar_arr || f.is_struct) {
                    VirVal mv = f;
                    mv.sym = vir_fmt(arena, "_s%u", seq++);
                    uint64_t fcnt = f.is_struct ? (uint64_t)f.st->field_count : f.array_len;
                    for (uint64_t k = 0; k < fcnt; ++k) {
                        int esame = 1;
                        for (uint32_t e = 1; e < pcnt[bi]; ++e) {
                            const char *ek = preds[bi][e].vals[li].elems[k];
                            if (!ek || !f.elems[k] || strcmp(ek, f.elems[k]) != 0) { esame = 0; break; }
                        }
                        if (esame) { mv.elems[k] = f.elems[k]; continue; }
                        int all_set = (f.elems[k] != NULL);
                        for (uint32_t e = 1; e < pcnt[bi] && all_set; ++e)
                            if (!preds[bi][e].vals[li].elems[k]) all_set = 0;
                        mv.elems[k] = all_set ? vir_fmt(arena, "_ae%u", aseq++) : NULL;
                    }
                    env[li] = mv;
                } else {
                    env[li] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                        .width = f.width, .is_signed = f.is_signed, .is_bool = f.is_bool,
                                        .is_array = f.is_array, .array_len = f.array_len, .valid = 1 };
                }
            }
        }

        int hdr_li = find_loop_by_header(loops, lcnt, bi);
        if (hdr_li >= 0) {
            VirLoop *lp = &loops[hdr_li];
            DxVar *iv = NULL; DxSubst *is = NULL; uint32_t ivc = 0, isc = 0;
            build_env_subst(arena, fn, env, 1, NULL, 0, NULL, mode, &iv, &ivc, &is, &isc);
            DxNode *in_ = NULL; int esc = 0;
            if (!dx_parse_and_check(arena, mod, lp->inv_expr, iv, ivc,
                                    mode == VIR_ARITH_MATH_INT, 0, 1, &in_, NULL, &esc, err_buf, err_cap)) {
                free(exp.items); return 0;
            }
            DxDefinedOb *ldefs = NULL; uint32_t ldcnt = 0;
            dx_collect_definedness(arena, in_, "v_", is, isc, "true", &ldefs, &ldcnt);
            for (uint32_t di = 0; di < ldcnt; ++di) {
                VirObKind dk = !strcmp(ldefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                             : (!strcmp(ldefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                const char *gpc = (!strcmp(ldefs[di].guard_smt, "true"))
                                      ? pc : vir_fmt(arena, "(and %s %s)", pc, ldefs[di].guard_smt);
                add_ob(arena, &exp, fn, mir_sha, bi, 500u + di, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                       blk->term.line, blk->term.col, dk, vir_fmt(arena, "inv_def=%u", di),
                       gpc, entry_env, env, ldefs[di].smt_pred, assume);
            }
            add_ob(arena, &exp, fn, mir_sha, bi, 0, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                   blk->term.line, blk->term.col, VIR_OB_INV_INIT, lp->inv_expr, pc,
                   entry_env, env, vir_dx_to_str(arena, in_, is, isc), assume);
            for (uint32_t li = 0; li < lc; ++li) {
                if (!lp->mod_locals[li]) continue;
                uint32_t w = 0; int s = 0, b = 0, isf = 0; uint64_t alen = 0;
                const MirStruct *st = NULL;
                int is_arr = vir_array_info(fn->locals[li].type, &alen, &w, &s, &b);
                int is_st = (!is_arr && vir_struct_info(mod, fn->locals[li].type, &st));
                if (!is_arr && !is_st) vir_scalar_info_ex(fn->locals[li].type, &w, &s, &b, &isf);
                const char *hv = vir_fmt(arena, "_lhv%u", seq++);
                if (is_st) {
                    VirVal sv = { .sym = hv, .is_struct = 1, .st = st, .valid = 1 };
                    for (uint32_t fi = 0; fi < st->field_count; ++fi)
                        sv.elems[fi] = vir_fmt(arena, "%s__%s", hv, st->fields[fi].name);
                    env[li] = sv;
                    if (vir_struct_has_inv(st)) assume |= VIR_ASSUME_STRUCT_INV;
                    continue;
                }
                VirVal av = { .sym = hv, .width = w, .is_signed = s, .is_bool = b, .is_float = isf,
                              .is_array = is_arr, .is_scalar_arr = (is_arr && alen <= VIR_SCALAR_ARR_MAX),
                              .array_len = alen, .valid = 1 };
                if (av.is_scalar_arr) {
                    for (uint64_t k = 0; k < alen; ++k)
                        av.elems[k] = vir_fmt(arena, "%s__el%llu", hv, (unsigned long long)k);
                }
                env[li] = av;
            }
            pc = vir_fmt(arena, "_linv%u", seq++);
            assume |= VIR_ASSUME_LOOP_INV;
            if (lp->dec_expr && lp->dec_expr[0]) {
                DxVar *hv_v = NULL; DxSubst *hv_s = NULL; uint32_t hvc = 0, hsc = 0;
                build_env_subst(arena, fn, env, 1, NULL, 0, NULL, mode, &hv_v, &hvc, &hv_s, &hsc);
                DxNode *dn = NULL;
                if (!dx_parse_and_check(arena, mod, lp->dec_expr, hv_v, hvc,
                                        mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                lp->entry_dec_smt = vir_dx_to_measure_str(arena, mode, dn, hv_s, hsc);
                lp->dec_checked = 1;
            } else if (fn->assurance.is_total) {
                free(exp.items);
                snprintf(err_buf, err_cap, "vir-indep: total loop missing @decreases");
                return 0;
            }
        }

        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            int is_ghost_proof = (in->is_ghost && in->op == MIR_OP_CALL && in->callee_name &&
                                  mir_find_func(mod, in->callee_name) &&
                                  mir_find_func(mod, in->callee_name)->assurance.is_proof_fn);
            if (in->is_ghost && !is_ghost_proof) continue;
            if (!is_ghost_proof && !check_no_ghost_leak(fn, in, lc, err_buf, err_cap)) { free(exp.items); return 0; }
            if (in->op == MIR_OP_FINISH_STRUCT) {
                uint32_t sl = (in->has_src_path && in->src_path.proj_count == 0) ? in->src_path.root_local : in->dst_local;
                if (sl < lc && env[sl].is_struct && vir_struct_has_inv(env[sl].st)) {
                    const char *ipred = NULL;
                    if (!vir_build_struct_inv_pred(arena, mod, env[sl].st, &env[sl], mode, &ipred, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    if (ipred)
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_STRUCT_INV, env[sl].st->name, pc,
                               entry_env, env, ipred, assume);
                }
                continue;
            }
            int fld_ld = ((in->op == MIR_OP_LOAD || in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE) &&
                          in->has_src_path && in->src_path.proj_count == 1 &&
                          in->src_path.projs[0].kind == MIR_PROJ_FIELD);
            int fld_st = ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                          in->has_dst_path && in->dst_path.proj_count == 1 &&
                          in->dst_path.projs[0].kind == MIR_PROJ_FIELD);
            int idx_ld = (in->op == MIR_OP_LOAD && in->has_src_path &&
                          in->src_path.proj_count == 1 &&
                          in->src_path.projs[0].kind == MIR_PROJ_INDEX);
            int idx_st = ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                          in->has_dst_path && in->dst_path.proj_count == 1 &&
                          in->dst_path.projs[0].kind == MIR_PROJ_INDEX);
            if ((!idx_ld && !fld_ld && in->has_src_path && in->src_path.proj_count > 0) ||
                (in->has_src2_path && in->src2_path.proj_count > 0) ||
                (!idx_st && !fld_st && in->has_dst_path && in->dst_path.proj_count > 0)) {
                free(exp.items); snprintf(err_buf, err_cap, "vir-indep: projection unsupported"); return 0;
            }
            if (fld_ld) {
                uint32_t sl = in->src_path.root_local, fi = in->src_path.projs[0].field_index;
                if (in->dst_local >= lc || sl >= lc || !env[sl].is_struct || !env[sl].st ||
                    fi >= env[sl].st->field_count || !env[sl].elems[fi]) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad field load"); return 0;
                }
                uint32_t fw = 0; int fsgn = 0, fib = 0, fisf = 0;
                vir_scalar_info_ex(env[sl].st->fields[fi].type, &fw, &fsgn, &fib, &fisf);
                env[in->dst_local] = (VirVal){ .sym = env[sl].elems[fi], .width = fw,
                                               .is_signed = fsgn, .is_bool = fib, .is_float = fisf, .valid = 1 };
                if (fn->locals[in->dst_local].refinement_name) {
                    const char *rpred = NULL;
                    if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_local].refinement_name,
                                            &env[in->dst_local], mode, &rpred, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, fw, fsgn,
                           in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_local].refinement_name,
                           pc, entry_env, env, rpred, assume);
                }
                continue;
            }
            if (fld_st) {
                uint32_t dl = in->dst_path.root_local, fi = in->dst_path.projs[0].field_index;
                const MirStruct *st = NULL;
                if (dl >= lc || !vir_struct_info(mod, fn->locals[dl].type, &st) ||
                    fi >= st->field_count || !in->has_src_path || in->src_path.root_local >= lc ||
                    !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad field store"); return 0;
                }
                if (!env[dl].is_struct) {
                    env[dl] = (VirVal){ .sym = vir_fmt(arena, "_st%u", seq++),
                                        .is_struct = 1, .st = st, .valid = 1 };
                }
                env[dl].elems[fi] = env[in->src_path.root_local].sym;
                continue;
            }
            if (idx_ld) {
                uint32_t al = in->src_path.root_local;
                const char *idx64 = NULL;
                if (in->dst_local >= lc || al >= lc || !env[al].valid || !env[al].is_array ||
                    !vir_proj_idx64(arena, &in->src_path.projs[0].index_expr, lc, env, &idx64)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad array load"); return 0;
                }
                const char *bsig = vir_fmt(arena, "arr=%s[%llu],idx=%s",
                                           env[al].sym, (unsigned long long)env[al].array_len, idx64);
                add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                       vir_fmt(arena, "(bvult %s (_ bv%llu 64))", idx64, (unsigned long long)env[al].array_len), assume);
                if (env[al].is_scalar_arr && in->src_path.projs[0].index_expr.kind == MIR_SYM_CONST &&
                    in->src_path.projs[0].index_expr.value >= 0 &&
                    (uint64_t)in->src_path.projs[0].index_expr.value < env[al].array_len) {
                    env[in->dst_local] = (VirVal){ .sym = env[al].elems[(uint64_t)in->src_path.projs[0].index_expr.value],
                                                   .width = env[al].width, .is_signed = env[al].is_signed,
                                                   .is_bool = env[al].is_bool, .valid = 1 };
                } else {
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                   .width = env[al].width, .is_signed = env[al].is_signed,
                                                   .is_bool = env[al].is_bool, .valid = 1 };
                }
                continue;
            }
            if (idx_st) {
                uint32_t al = in->dst_path.root_local;
                const char *idx64 = NULL;
                if (al >= lc || !env[al].valid || !env[al].is_array ||
                    !in->has_src_path || in->src_path.root_local >= lc || !env[in->src_path.root_local].valid ||
                    !vir_proj_idx64(arena, &in->dst_path.projs[0].index_expr, lc, env, &idx64)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad array store"); return 0;
                }
                const char *bsig = vir_fmt(arena, "arr=%s[%llu],idx=%s",
                                           env[al].sym, (unsigned long long)env[al].array_len, idx64);
                add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                       vir_fmt(arena, "(bvult %s (_ bv%llu 64))", idx64, (unsigned long long)env[al].array_len), assume);
                const char *ns = vir_fmt(arena, "_s%u", seq++);
                if (env[al].is_scalar_arr) {
                    const MirSymExpr *ix = &in->dst_path.projs[0].index_expr;
                    if (ix->kind == MIR_SYM_CONST && ix->value >= 0 && (uint64_t)ix->value < env[al].array_len)
                        env[al].elems[(uint64_t)ix->value] = env[in->src_path.root_local].sym;
                    else
                        for (uint64_t k = 0; k < env[al].array_len; ++k)
                            env[al].elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                }
                env[al].sym = ns;
                continue;
            }
            if (in->op == MIR_OP_NOP || in->op == MIR_OP_END_SCOPE || in->op == MIR_OP_LOOP_INDEX) continue;
            if (in->op == MIR_OP_CONST_FLOAT) {
                uint32_t w = 0; int s = 0, b = 0, isf = 0;
                if (in->dst_local >= lc || mode == VIR_ARITH_MATH_INT ||
                    !vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &s, &b, &isf) || !isf) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad const float"); return 0;
                }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_fl%u", seq++),
                                               .width = w, .is_signed = s, .is_float = 1, .valid = 1 };
            } else if (in->op == MIR_OP_CONST_INT || in->op == MIR_OP_CONST_BOOL) {
                if (in->dst_local >= lc) { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad dst"); return 0; }
                uint32_t w = 0; int s = 0, b = 0;
                vir_scalar_info(fn->locals[in->dst_local].type, &w, &s, &b);
                env[in->dst_local] = (VirVal){
                    .sym = (in->op == MIR_OP_CONST_BOOL || b) ? (in->int_imm ? "true" : "false")
                                                              : vir_const_str(arena, mode, in->int_imm, w, s),
                    .width = w, .is_signed = s, .is_bool = (in->op == MIR_OP_CONST_BOOL) ? 1 : b, .valid = 1
                };
                if (in->op == MIR_OP_CONST_INT && fn->locals[in->dst_local].refinement_name) {
                    const char *rpred = NULL;
                    if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_local].refinement_name,
                                            &env[in->dst_local], mode, &rpred, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, w, s,
                           in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_local].refinement_name,
                           pc, entry_env, env, rpred, assume);
                }
            } else if (in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE || in->op == MIR_OP_LOAD) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc || !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad copy/load"); return 0;
                }
                env[in->dst_local] = env[in->src_path.root_local];
                if (fn->locals[in->dst_local].refinement_name) {
                    const char *rpred = NULL;
                    if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_local].refinement_name,
                                            &env[in->dst_local], mode, &rpred, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD,
                           env[in->dst_local].width, env[in->dst_local].is_signed,
                           in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_local].refinement_name,
                           pc, entry_env, env, rpred, assume);
                }
            } else if (in->op == MIR_OP_STORE) {
                if (!in->has_dst_path || in->dst_path.root_local >= lc || !in->has_src_path || in->src_path.root_local >= lc || !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad store"); return 0;
                }
                env[in->dst_path.root_local] = env[in->src_path.root_local];
                if (fn->locals[in->dst_path.root_local].refinement_name) {
                    const char *rpred = NULL;
                    if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_path.root_local].refinement_name,
                                            &env[in->dst_path.root_local], mode, &rpred, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD,
                           env[in->dst_path.root_local].width, env[in->dst_path.root_local].is_signed,
                           in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_path.root_local].refinement_name,
                           pc, entry_env, env, rpred, assume);
                }
            } else if (in->op == MIR_OP_UNOP) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc || !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad unop"); return 0;
                }
                VirVal sv = env[in->src_path.root_local];
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                               .width = sv.width, .is_signed = sv.is_signed, .is_bool = sv.is_bool,
                                               .is_float = sv.is_float, .valid = 1 };
            } else if (in->op == MIR_OP_CMP) {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad cmp"); return 0;
                }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                               .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
            } else if (in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP) {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc ||
                    !env[in->src_path.root_local].valid || !env[in->src2_path.root_local].valid ||
                    (mode == VIR_ARITH_MATH_INT && !vir_op_is_math_int_ok(in->op, in->sub_op))) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad binop"); return 0;
                }
                VirVal lv = env[in->src_path.root_local], rv = env[in->src2_path.root_local];
                if (lv.is_float || rv.is_float) {
                    if (mode == VIR_ARITH_MATH_INT) { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: float in math_int"); return 0; }
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                   .width = lv.width, .is_signed = 1, .is_float = 1, .valid = 1 };
                    continue;
                }
                uint32_t w = lv.width; int sgn = lv.is_signed;
                const char *opsig = vir_fmt(arena, "lhs=%s:%c%u,rhs=%s:%c%u",
                                            lv.sym, sgn ? 'i' : 'u', w, rv.sym, rv.is_signed ? 'i' : 'u', w);
                int chk = (in->op == MIR_OP_CHECKED_BINOP);
                if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
                    if (mode == VIR_ARITH_MATH_INT && sgn) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: signed div/mod unsupported in MATH_INT"); return 0;
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                           VIR_OB_DIV0, opsig, pc, entry_env, env,
                           indep_arith_pred(arena, mode, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, VIR_OB_DIV0), assume);
                    if (sgn) {
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                               VIR_OB_INT_MIN_DIV, opsig, pc, entry_env, env,
                               indep_arith_pred(arena, mode, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, VIR_OB_INT_MIN_DIV), assume);
                    } else if (mode == VIR_ARITH_BV && in->sub_op == MIR_BIN_MOD) {
                        assume |= VIR_ASSUME_EUCLID_UMOD;
                    }
                } else if (chk && in->sub_op == MIR_BIN_ADD) {
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                           VIR_OB_OVERFLOW, opsig, pc, entry_env, env,
                           indep_arith_pred(arena, mode, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, VIR_OB_OVERFLOW), assume);
                } else if (chk && in->sub_op == MIR_BIN_SUB) {
                    VirObKind k = sgn ? VIR_OB_OVERFLOW : VIR_OB_UNDERFLOW;
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                           k, opsig, pc, entry_env, env,
                           indep_arith_pred(arena, mode, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, k), assume);
                } else if (chk && in->sub_op == MIR_BIN_MUL) {
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                           VIR_OB_OVERFLOW, opsig, pc, entry_env, env,
                           indep_arith_pred(arena, mode, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, VIR_OB_OVERFLOW), assume);
                } else if (mode == VIR_ARITH_BV && (in->sub_op == MIR_BIN_SHL || in->sub_op == MIR_BIN_SHR)) {
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                           VIR_OB_SHIFT_OOB, opsig, pc, entry_env, env,
                           indep_arith_pred(arena, mode, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, VIR_OB_SHIFT_OOB), assume);
                }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                               .width = w, .is_signed = sgn, .is_bool = 0, .valid = 1 };
            } else if (in->op == MIR_OP_CAST) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc || !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad cast"); return 0;
                }
                VirVal sv = env[in->src_path.root_local];
                uint32_t dw = 0; int dsgn = 0, dib = 0, disf = 0;
                if (sv.is_bool || !vir_scalar_info_ex(fn->locals[in->dst_local].type, &dw, &dsgn, &dib, &disf) || dib) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: non-int cast"); return 0;
                }
                if (sv.is_float != disf) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: float<->int cast unsupported"); return 0;
                }
                if (sv.is_float && disf) {
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                   .width = dw, .is_signed = 1, .is_float = 1, .valid = 1 };
                    continue;
                }
                if (in->int_imm == MIR_CAST_CHECKED) {
                    const char *opsig = vir_fmt(arena, "src=%s:%c%u->%c%u",
                                                sv.sym, sv.is_signed ? 'i' : 'u', sv.width, dsgn ? 'i' : 'u', dw);
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, dw, dsgn, in->line, in->col,
                           VIR_OB_CAST_RANGE, opsig, pc, entry_env, env,
                           indep_arith_pred(arena, mode, in->sub_op, dw, dsgn, sv.sym, NULL, sv.width, sv.is_signed, VIR_OB_CAST_RANGE), assume);
                }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                               .width = dw, .is_signed = dsgn, .is_bool = 0, .valid = 1 };
            } else if (in->op == MIR_OP_CALL) {
                const MirFunc *callee = in->callee_name ? mir_find_func(mod, in->callee_name) : NULL;
                if (!callee || callee->is_extern || in->arg_count != callee->param_count) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: unsupported call"); return 0;
                }
                DxVar *cv = arena_alloc(arena, sizeof(DxVar) * (callee->param_count + 2));
                DxSubst *cs = arena_alloc(arena, sizeof(DxSubst) * (callee->param_count * (2u + VIR_SCALAR_ARR_MAX * 2u) + 4u));
                uint32_t cvc = 0, csc = 0;
                for (uint32_t ai = 0; ai < callee->param_count; ++ai) {
                    if (in->args[ai].path.proj_count > 0 || in->args[ai].path.root_local >= lc ||
                        !env[in->args[ai].path.root_local].valid) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad call arg"); return 0;
                    }
                    VirVal av = env[in->args[ai].path.root_local];
                    if (av.is_array && !av.is_scalar_arr) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: non-scalar array call arg"); return 0;
                    }
                    DxSort ds;
                    if (!dx_sort_from_mir_type(callee->params[ai].type, mode == VIR_ARITH_MATH_INT, &ds)) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: non-scalar call arg"); return 0;
                    }
                    cv[cvc++] = (DxVar){ .name = callee->params[ai].name, .sort = ds, .mir_type = callee->params[ai].type };
                    DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                    nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = av.sym; nd->sort = ds;
                    if (av.is_scalar_arr) {
                        nd->arr_elems = vir_clone_elems(arena, &av);
                        nd->arr_len = av.array_len;
                    }
                    cs[csc++] = (DxSubst){ .name = callee->params[ai].name, .expr = nd };
                    if (av.is_struct && av.st) {
                        for (uint32_t fi = 0; fi < av.st->field_count; ++fi) {
                            DxSort fs;
                            if (!dx_sort_from_mir_type(av.st->fields[fi].type, mode == VIR_ARITH_MATH_INT, &fs) ||
                                !av.elems[fi]) continue;
                            DxNode *fnd = arena_alloc(arena, sizeof(*fnd)); memset(fnd, 0, sizeof(*fnd));
                            fnd->kind = DX_VAR; fnd->is_raw_smt = 1; fnd->name = av.elems[fi]; fnd->sort = fs;
                            cs[csc++] = (DxSubst){
                                .name = vir_fmt(arena, "%s__%s", callee->params[ai].name, av.st->fields[fi].name),
                                .expr = fnd
                            };
                        }
                        if (callee->params[ai].mode != MIR_MODE_OUT && vir_struct_has_inv(av.st)) {
                            const char *ipred = NULL;
                            if (!vir_build_struct_inv_pred(arena, mod, av.st, &av, mode, &ipred, err_buf, err_cap)) {
                                free(exp.items); return 0;
                            }
                            if (ipred)
                                add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                                       in->line, in->col, VIR_OB_STRUCT_INV, av.st->name, pc,
                                       entry_env, env, ipred, assume);
                        }
                    }
                    if (callee->params[ai].mode != MIR_MODE_OUT && callee->params[ai].refinement_name) {
                        const char *rpred = NULL;
                        if (!vir_build_ref_pred(arena, mod, callee->params[ai].refinement_name,
                                                &av, mode, &rpred, err_buf, err_cap)) {
                            free(exp.items); return 0;
                        }
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD,
                               av.width, av.is_signed, in->line, in->col,
                               VIR_OB_REFINEMENT, callee->params[ai].refinement_name, pc,
                               entry_env, env, rpred, assume);
                    }
                }
                const char *call_sig = vir_fmt(arena, "callee=%s,argc=%u", callee->name, callee->param_count);
                if (callee->requires_expr && callee->requires_expr[0]) {
                    DxNode *rn = NULL; int esc = 0;
                    if (!dx_parse_and_check(arena, mod, callee->requires_expr, cv, cvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &rn, NULL, &esc, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                           in->line, in->col, VIR_OB_REQUIRES, call_sig, pc, entry_env, env,
                           vir_dx_to_str(arena, rn, cs, csc), assume);
                }
                int is_rec = (!is_ghost_proof && vir_is_recursive_edge(mod, fn, callee));
                if (is_rec) {
                    if (!fn_entry_dec || !callee->decreases_expr || !callee->decreases_expr[0]) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: recursive call missing @decreases"); return 0;
                    }
                    DxNode *cdn = NULL; int esc = 0;
                    if (!dx_parse_and_check(arena, mod, callee->decreases_expr, cv, cvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 0, &cdn, NULL, &esc, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    const char *next_m = vir_dx_to_measure_str(arena, mode, cdn, cs, csc);
                    const char *term_pred = vir_fmt(arena, "(and %s (and %s %s))",
                                                    measure_ge0(arena, mode, fn_entry_dec),
                                                    measure_ge0(arena, mode, next_m),
                                                    measure_lt(arena, mode, next_m, fn_entry_dec));
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                           in->line, in->col, VIR_OB_TERMINATION, call_sig, pc, entry_env, env,
                           term_pred, assume);
                }
                if (!is_ghost_proof && in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    uint32_t w = 0; int s = 0, b = 0, isf = 0;
                    const MirStruct *rst = NULL;
                    if (vir_struct_info(mod, fn->locals[in->dst_local].type, &rst)) {
                        const char *rsym = vir_fmt(arena, "_cr%u", seq++);
                        VirVal rv_s = { .sym = rsym, .is_struct = 1, .st = rst, .valid = 1 };
                        for (uint32_t fi = 0; fi < rst->field_count; ++fi)
                            rv_s.elems[fi] = vir_fmt(arena, "%s__%s", rsym, rst->fields[fi].name);
                        env[in->dst_local] = rv_s;
                        if (vir_struct_has_inv(rst)) assume |= VIR_ASSUME_STRUCT_INV;
                    } else if (vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &s, &b, &isf)) {
                        env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_cr%u", seq++),
                                                       .width = w, .is_signed = s, .is_bool = b, .is_float = isf, .valid = 1 };
                        if (!callee->is_extern && !callee->assurance.is_draft && callee->ret_refinement)
                            assume |= VIR_ASSUME_REFINEMENT;
                    } else {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: non-scalar call return"); return 0;
                    }
                }
                if (!is_ghost_proof) {
                    for (uint32_t ai = 0; ai < callee->param_count; ++ai) {
                        if (callee->params[ai].mode != MIR_MODE_MUT && callee->params[ai].mode != MIR_MODE_OUT) continue;
                        uint32_t rl = in->args[ai].path.root_local;
                        const char *hv = vir_fmt(arena, "_chv%u", seq++);
                        if (env[rl].is_scalar_arr) {
                            VirVal av = env[rl]; av.sym = hv;
                            for (uint64_t k = 0; k < av.array_len; ++k)
                                av.elems[k] = vir_fmt(arena, "%s__el%llu", hv, (unsigned long long)k);
                            env[rl] = av;
                        } else if (env[rl].is_struct && env[rl].st) {
                            VirVal sv = env[rl]; sv.sym = hv;
                            for (uint32_t fi = 0; fi < sv.st->field_count; ++fi)
                                sv.elems[fi] = vir_fmt(arena, "%s__%s", hv, sv.st->fields[fi].name);
                            env[rl] = sv;
                            if (vir_struct_has_inv(sv.st)) assume |= VIR_ASSUME_STRUCT_INV;
                        } else {
                            uint32_t w = 0; int s = 0, b = 0, isf = 0;
                            vir_scalar_info_ex(fn->locals[rl].type, &w, &s, &b, &isf);
                            env[rl] = (VirVal){ .sym = hv, .width = w, .is_signed = s, .is_bool = b, .is_float = isf, .valid = 1 };
                            if (!callee->is_extern && !callee->assurance.is_draft && callee->params[ai].refinement_name)
                                assume |= VIR_ASSUME_REFINEMENT;
                        }
                    }
                }
                if ((callee->ensures_expr && callee->ensures_expr[0]) ||
                    (callee->ensures_ok_expr && callee->ensures_ok_expr[0] && !mir_func_may_fault(callee)))
                    assume |= VIR_ASSUME_CALLEE_ENSURES;
            } else {
                free(exp.items); snprintf(err_buf, err_cap, "vir-indep: unsupported opcode %d", (int)in->op); return 0;
            }
        }

        const MirTerm *t = &blk->term;
        if (t->kind == MIR_TERM_RET) {
            int has_ret = (t->has_ret_path && t->ret_path.proj_count == 0 && t->ret_path.root_local < lc);
            if (has_ret && fn->locals[t->ret_path.root_local].is_ghost) {
                free(exp.items); snprintf(err_buf, err_cap, "vir-indep: ghost return"); return 0;
            }
            if (has_ret && fn->ret_refinement) {
                const char *rpred = NULL;
                if (!vir_build_ref_pred(arena, mod, fn->ret_refinement, &env[t->ret_path.root_local],
                                        mode, &rpred, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 200u, MIR_OP_NOP, MIR_BIN_ADD,
                       env[t->ret_path.root_local].width, env[t->ret_path.root_local].is_signed,
                       t->line, t->col, VIR_OB_REFINEMENT, fn->ret_refinement, pc, entry_env, env,
                       rpred, assume);
            }
            if (has_ret && env[t->ret_path.root_local].is_struct && vir_struct_has_inv(env[t->ret_path.root_local].st)) {
                const char *ipred = NULL;
                if (!vir_build_struct_inv_pred(arena, mod, env[t->ret_path.root_local].st,
                                               &env[t->ret_path.root_local], mode, &ipred, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                if (ipred)
                    add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 201u, MIR_OP_NOP, MIR_BIN_ADD,
                           0, 0, t->line, t->col, VIR_OB_STRUCT_INV, env[t->ret_path.root_local].st->name,
                           pc, entry_env, env, ipred, assume);
            }
            for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                uint32_t lid = fn->params[pi].local_id;
                if (lid < lc && env[lid].is_struct && vir_struct_has_inv(env[lid].st)) {
                    const char *ipred = NULL;
                    if (!vir_build_struct_inv_pred(arena, mod, env[lid].st, &env[lid], mode, &ipred, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    if (ipred)
                        add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 210u + pi, MIR_OP_NOP, MIR_BIN_ADD,
                               0, 0, t->line, t->col, VIR_OB_STRUCT_INV, env[lid].st->name,
                               pc, entry_env, env, ipred, assume);
                }
            }
            if (fn->ensures_expr && fn->ensures_expr[0]) {
                int vr = (has_ret && env[t->ret_path.root_local].valid);
                const char *rsym = vr ? env[t->ret_path.root_local].sym : NULL;
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && env[fn->params[pi].local_id].valid)
                        post_syms[pi] = env[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_ex(arena, fn, entry_env, 0, rsym, vr, post_syms, env, mode, &ev, &evc, &es, &esc);
                DxNode *ens = (fn->contracts_ast_mode == (mode == VIR_ARITH_MATH_INT) && fn->ens_ast)
                                  ? fn->ens_ast : NULL;
                int esc_err = 0;
                if (!ens && !dx_parse_and_check(arena, mod, fn->ensures_expr, ev, evc,
                                                mode == VIR_ARITH_MATH_INT, 0, 1, &ens, NULL, &esc_err, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                DxDefinedOb *edefs = NULL; uint32_t edcnt = 0;
                dx_collect_definedness(arena, ens, "v_", es, esc, "true", &edefs, &edcnt);
                for (uint32_t di = 0; di < edcnt; ++di) {
                    VirObKind dk = !strcmp(edefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                                 : (!strcmp(edefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                    const char *gpc = (!strcmp(edefs[di].guard_smt, "true"))
                                          ? pc : vir_fmt(arena, "(and %s %s)", pc, edefs[di].guard_smt);
                    add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 100u + di, MIR_OP_NOP, MIR_BIN_ADD,
                           0, 0, t->line, t->col, dk, vir_fmt(arena, "ens_def=%u", di),
                           gpc, entry_env, env, edefs[di].smt_pred, assume);
                }
                add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count, MIR_OP_NOP, MIR_BIN_ADD,
                       vr ? env[t->ret_path.root_local].width : 0,
                       vr ? env[t->ret_path.root_local].is_signed : 0,
                       t->line, t->col, VIR_OB_ENSURES, vr ? vir_fmt(arena, "ret=%s", rsym) : "ret=void",
                       pc, entry_env, env, vir_dx_to_str(arena, ens, es, esc), assume);
            }
            if (fn->ensures_ok_expr && fn->ensures_ok_expr[0]) {
                int vr = (has_ret && env[t->ret_path.root_local].valid);
                const char *rsym = vr ? env[t->ret_path.root_local].sym : NULL;
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && env[fn->params[pi].local_id].valid)
                        post_syms[pi] = env[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_ex(arena, fn, entry_env, 0, rsym, vr, post_syms, env, mode, &ev, &evc, &es, &esc);
                DxNode *ens_ok = NULL; int esc_err = 0;
                if (!dx_parse_and_check(arena, mod, fn->ensures_ok_expr, ev, evc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &ens_ok, NULL, &esc_err, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 1u, MIR_OP_NOP, MIR_BIN_ADD,
                       vr ? env[t->ret_path.root_local].width : 0,
                       vr ? env[t->ret_path.root_local].is_signed : 0,
                       t->line, t->col, VIR_OB_ENSURES, vr ? vir_fmt(arena, "ok_ret=%s", rsym) : "ok_ret=void",
                       pc, entry_env, env, vir_dx_to_str(arena, ens_ok, es, esc), assume);
            }
        } else if (t->kind == MIR_TERM_FAULT_RET) {
            for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                uint32_t lid = fn->params[pi].local_id;
                if (lid < lc && env[lid].is_struct && vir_struct_has_inv(env[lid].st)) {
                    const char *ipred = NULL;
                    if (!vir_build_struct_inv_pred(arena, mod, env[lid].st, &env[lid], mode, &ipred, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    if (ipred)
                        add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 210u + pi, MIR_OP_NOP, MIR_BIN_ADD,
                               0, 0, t->line, t->col, VIR_OB_STRUCT_INV, env[lid].st->name,
                               pc, entry_env, env, ipred, assume);
                }
            }
            if (fn->assurance.is_strong_fault_rollback) {
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    if (fn->params[pi].mode != MIR_MODE_MUT) continue;
                    uint32_t lid = fn->params[pi].local_id;
                    if (lid >= lc || !entry_env[lid].valid || !env[lid].valid) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: unmodeled rollback"); return 0;
                    }
                    if (env[lid].is_struct && env[lid].st) {
                        if (!vir_struct_all_fields_valid(&env[lid])) {
                            free(exp.items); snprintf(err_buf, err_cap, "vir-indep: uninitialized rollback field"); return 0;
                        }
                        for (uint32_t fi = 0; fi < env[lid].st->field_count; ++fi) {
                            add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + pi * 32u + fi, MIR_OP_NOP, MIR_BIN_ADD,
                                   0, 0, t->line, t->col, VIR_OB_FAULT_ENSURES,
                                   vir_fmt(arena, "rollback=%s.%s", fn->params[pi].name, env[lid].st->fields[fi].name),
                                   pc, entry_env, env,
                                   vir_fmt(arena, "(= %s %s)", env[lid].elems[fi], entry_env[lid].elems[fi]), assume);
                        }
                    } else if (env[lid].is_scalar_arr) {
                        for (uint64_t k = 0; k < env[lid].array_len; ++k) {
                            add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + pi * 32u + (uint32_t)k, MIR_OP_NOP, MIR_BIN_ADD,
                                   env[lid].width, env[lid].is_signed, t->line, t->col, VIR_OB_FAULT_ENSURES,
                                   vir_fmt(arena, "rollback=%s[%llu]", fn->params[pi].name, (unsigned long long)k),
                                   pc, entry_env, env,
                                   vir_fmt(arena, "(= %s %s)", env[lid].elems[k], entry_env[lid].elems[k]), assume);
                        }
                    } else {
                        add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + pi, MIR_OP_NOP, MIR_BIN_ADD,
                               env[lid].width, env[lid].is_signed, t->line, t->col, VIR_OB_FAULT_ENSURES,
                               vir_fmt(arena, "rollback=%s", fn->params[pi].name), pc, entry_env, env,
                               vir_fmt(arena, "(= %s %s)", env[lid].sym, entry_env[lid].sym), assume);
                    }
                }
            }
            if (fn->ensures_err_expr && fn->ensures_err_expr[0]) {
                int has_ret = (t->has_ret_path && t->ret_path.proj_count == 0 && t->ret_path.root_local < lc);
                int vr = (has_ret && env[t->ret_path.root_local].valid);
                const char *rsym = vr ? env[t->ret_path.root_local].sym : NULL;
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && env[fn->params[pi].local_id].valid)
                        post_syms[pi] = env[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_ex(arena, fn, entry_env, 0, rsym, vr, post_syms, env, mode, &ev, &evc, &es, &esc);
                DxNode *ens_err = NULL; int esc_err = 0;
                if (!dx_parse_and_check(arena, mod, fn->ensures_err_expr, ev, evc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &ens_err, NULL, &esc_err, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + fn->param_count, MIR_OP_NOP, MIR_BIN_ADD,
                       vr ? env[t->ret_path.root_local].width : 0,
                       vr ? env[t->ret_path.root_local].is_signed : 0,
                       t->line, t->col, VIR_OB_FAULT_ENSURES, vr ? vir_fmt(arena, "err_ret=%s", rsym) : "err_ret=void",
                       pc, entry_env, env, vir_dx_to_str(arena, ens_err, es, esc), assume);
            }
        } else if (t->kind == MIR_TERM_BR && t->target < nb) {
            int be_li = find_backedge_loop(loops, lcnt, bi, t->target);
            if (be_li >= 0) {
                VirLoop *blp = &loops[be_li];
                DxVar *bv = NULL; DxSubst *bs = NULL; uint32_t bvc = 0, bsc = 0;
                build_env_subst(arena, fn, env, 1, NULL, 0, NULL, mode, &bv, &bvc, &bs, &bsc);
                DxNode *ib_ = NULL; int esc = 0;
                if (!dx_parse_and_check(arena, mod, blp->inv_expr, bv, bvc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &ib_, NULL, &esc, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                       t->line, t->col, VIR_OB_INV_PRESERVE, blp->inv_expr, pc,
                       entry_env, env, vir_dx_to_str(arena, ib_, bs, bsc), assume);
                if (blp->dec_checked && blp->dec_expr) {
                    DxNode *dn = NULL;
                    if (!dx_parse_and_check(arena, mod, blp->dec_expr, bv, bvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    const char *next_m = vir_dx_to_measure_str(arena, mode, dn, bs, bsc);
                    add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_SUB, 0, 0,
                           t->line, t->col, VIR_OB_TERMINATION, blp->dec_expr, pc, entry_env, env,
                           vir_fmt(arena, "(and %s (and %s %s))",
                                   measure_ge0(arena, mode, blp->entry_dec_smt),
                                   measure_ge0(arena, mode, next_m),
                                   measure_lt(arena, mode, next_m, blp->entry_dec_smt)), assume);
                }
            } else {
                push_vir_edge(arena, preds, pcnt, pcap, t->target, bi, pc, assume, lc, env);
            }
        } else if (t->kind == MIR_TERM_COND_BR && t->cond_local < lc && env[t->cond_local].valid) {
            if (fn->locals[t->cond_local].is_ghost) {
                free(exp.items); snprintf(err_buf, err_cap, "vir-indep: ghost branch"); return 0;
            }
            const char *tpc = vir_fmt(arena, "_e%u", seq++);
            const char *epc = vir_fmt(arena, "_e%u", seq++);
            const char *conds[2] = { tpc, epc };
            uint32_t tgts[2] = { t->target, t->else_target };
            for (int k = 0; k < 2; ++k) {
                uint32_t d = tgts[k];
                if (d >= nb) continue;
                int be_li = find_backedge_loop(loops, lcnt, bi, d);
                if (be_li >= 0) {
                    VirLoop *blp = &loops[be_li];
                    DxVar *bv = NULL; DxSubst *bs = NULL; uint32_t bvc = 0, bsc = 0;
                    build_env_subst(arena, fn, env, 1, NULL, 0, NULL, mode, &bv, &bvc, &bs, &bsc);
                    DxNode *ib_ = NULL; int esc = 0;
                    if (!dx_parse_and_check(arena, mod, blp->inv_expr, bv, bvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &ib_, NULL, &esc, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                           t->line, t->col, VIR_OB_INV_PRESERVE, blp->inv_expr, conds[k],
                           entry_env, env, vir_dx_to_str(arena, ib_, bs, bsc), assume | VIR_ASSUME_BRANCH_COND);
                    if (blp->dec_checked && blp->dec_expr) {
                        DxNode *dn = NULL;
                        if (!dx_parse_and_check(arena, mod, blp->dec_expr, bv, bvc,
                                                mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap)) {
                            free(exp.items); return 0;
                        }
                        const char *next_m = vir_dx_to_measure_str(arena, mode, dn, bs, bsc);
                        add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_SUB, 0, 0,
                               t->line, t->col, VIR_OB_TERMINATION, blp->dec_expr, conds[k], entry_env, env,
                               vir_fmt(arena, "(and %s (and %s %s))",
                                       measure_ge0(arena, mode, blp->entry_dec_smt),
                                       measure_ge0(arena, mode, next_m),
                                       measure_lt(arena, mode, next_m, blp->entry_dec_smt)), assume | VIR_ASSUME_BRANCH_COND);
                    }
                } else {
                    push_vir_edge(arena, preds, pcnt, pcap, d, bi, conds[k], assume | VIR_ASSUME_BRANCH_COND, lc, env);
                }
            }
        }
    }

    *expected_out = arena_alloc(arena, sizeof(VirObligation) * (exp.count ? exp.count : 1));
    if (exp.count) memcpy(*expected_out, exp.items, sizeof(VirObligation) * exp.count);
    *count_out = exp.count;
    free(exp.items);
    return 1;
}

VirValidateStatus vir_validate_manifest(const VirObligation *expected,
                                        uint32_t expected_count,
                                        const VirObligation *emitted,
                                        uint32_t emitted_count,
                                        const char expected_mir_sha256[65],
                                        int require_discharged,
                                        char *err_buf, size_t err_cap) {
    unsigned char *matched = expected_count ? calloc(expected_count, 1) : NULL;
    for (uint32_t i = 0; i < emitted_count; ++i) {
        if (!emitted[i].oid) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: emitted obligation %u has null oid", i);
            return VIR_VAL_SUBSTITUTED_OB;
        }
        for (uint32_t j = i + 1; j < emitted_count; ++j) {
            if (emitted[j].oid && strcmp(emitted[i].oid, emitted[j].oid) == 0) {
                free(matched);
                snprintf(err_buf, err_cap, "vir manifest: duplicate obligation '%s'", emitted[i].oid);
                return VIR_VAL_DUPLICATE_OB;
            }
        }
    }
    for (uint32_t i = 0; i < emitted_count; ++i) {
        const VirObligation *em = &emitted[i];
        int found = -1;
        for (uint32_t k = 0; k < expected_count; ++k)
            if (strcmp(em->oid, expected[k].oid) == 0) { found = (int)k; break; }
        if (found < 0) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: unexpected/substituted obligation '%s'", em->oid);
            return VIR_VAL_SUBSTITUTED_OB;
        }
        const VirObligation *ex = &expected[found];
        matched[found] = 1;
        if ((em->assumption_mask & ~VIR_ASSUME_ALLOWED_MASK) != 0 ||
            (em->assumption_mask & ~ex->assumption_mask) != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' uses unapproved assumption mask 0x%x (expected <= 0x%x)",
                     em->oid, em->assumption_mask, ex->assumption_mask);
            return VIR_VAL_UNAPPROVED_ASSUMPTION;
        }
        if (expected_mir_sha256 && expected_mir_sha256[0] &&
            strncmp(em->mir_sha256, expected_mir_sha256, 64) != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' has stale MIR digest (proof evidence does not match current MIR)",
                     em->oid);
            return VIR_VAL_STALE_EVIDENCE;
        }
        if (em->kind != ex->kind || em->block_id != ex->block_id || em->inst_idx != ex->inst_idx ||
            em->op != ex->op || em->sub_op != ex->sub_op || em->bit_width != ex->bit_width ||
            em->is_signed != ex->is_signed ||
            strcmp(em->operands_sig ? em->operands_sig : "", ex->operands_sig ? ex->operands_sig : "") != 0) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: obligation '%s' substituted operation/operands metadata", em->oid);
            return VIR_VAL_SUBSTITUTED_OB;
        }
        if (strcmp(em->path_cond ? em->path_cond : "", ex->path_cond ? ex->path_cond : "") != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' path condition mismatch (got '%s', expected '%s')",
                     em->oid, em->path_cond ? em->path_cond : "", ex->path_cond ? ex->path_cond : "");
            return VIR_VAL_PATH_COND_MISMATCH;
        }
        if (strncmp(em->state_digest, ex->state_digest, 64) != 0) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: obligation '%s' entry/current state digest mismatch", em->oid);
            return VIR_VAL_STATE_MISMATCH;
        }
        if (strcmp(em->predicate ? em->predicate : "", ex->predicate ? ex->predicate : "") != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' predicate mismatch (got '%s', expected '%s')",
                     em->oid, em->predicate ? em->predicate : "", ex->predicate ? ex->predicate : "");
            return VIR_VAL_PREDICATE_MISMATCH;
        }
        if (require_discharged &&
            (em->status != VIR_OB_VERIFIED_CPC_ETHOS || !em->proof_digest[0])) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: obligation '%s' is not independently discharged (status=%d)",
                     em->oid, (int)em->status);
            return VIR_VAL_UNRESOLVED_OB;
        }
    }
    for (uint32_t k = 0; k < expected_count; ++k) {
        if (!matched[k]) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: missing required obligation '%s'", expected[k].oid);
            return VIR_VAL_MISSING_OB;
        }
    }
    free(matched);
    return VIR_VAL_OK;
}

static const char *vir_select_logic_lim(const VirFunc *vf, uint32_t dlim, const char *extra_pred) {
    if (vf->mode != VIR_ARITH_MATH_INT)
        return vf->uses_arrays ? "QF_ABV" : "QF_BV";
    if (extra_pred && (strstr(extra_pred, "(* ") || strstr(extra_pred, "(div ") || strstr(extra_pred, "(mod ")))
        return "QF_NIA";
    uint32_t n = dlim <= vf->decl_count ? dlim : vf->decl_count;
    for (uint32_t i = 0; i < n; ++i) {
        const char *d = vf->decls[i];
        if (d && (strstr(d, "(* ") || strstr(d, "(div ") || strstr(d, "(mod ")))
            return "QF_NIA";
    }
    return "QF_LIA";
}

static const char *vir_select_logic(const VirFunc *vf, const char *extra_pred) {
    return vir_select_logic_lim(vf, vf->decl_count, extra_pred);
}

char *vir_emit_smt2_obligation(Arena *arena, const VirFunc *vf, const VirObligation *ob) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return arena_strdup(arena, "");
    uint32_t dlim = (ob->decl_limit > 0 && ob->decl_limit <= vf->decl_count) ? ob->decl_limit : vf->decl_count;
    if (ob->assumption_mask == VIR_ASSUME_NONE && ob->inst_idx >= 1000u && vf->req_decl_count > 0)
        dlim = vf->req_decl_count - 1u; /* check @requires definedness BEFORE asserting @requires */
    fprintf(f, "(set-logic %s)\n", vir_select_logic_lim(vf, dlim, ob->predicate));
    for (uint32_t i = 0; i < dlim; ++i)
        fprintf(f, "%s\n", vf->decls[i]);
    fprintf(f, "(assert (and %s (not %s)))\n(check-sat)\n", ob->path_cond, ob->predicate);
    fclose(f);
    char *out = arena_strdup(arena, buf);
    free(buf);
    return out;
}

int vir_verify_func_strict(Arena *arena, const MirModule *mod, const MirFunc *fn,
                           VirArithMode mode, const char *cpc_sig_path,
                           VirFunc *out_vf, char *err_buf, size_t err_cap) {
    VirFunc vf = {0};
    if (!vir_lower_func(arena, mod, fn, mode, &vf, err_buf, err_cap)) return 0;

    VirObligation *expected = NULL;
    uint32_t expected_cnt = 0;
    if (!vir_extract_expected_obligations(arena, mod, fn, mode, &expected, &expected_cnt, err_buf, err_cap))
        return 0;

    VirValidateStatus vs = vir_validate_manifest(expected, expected_cnt, vf.obs, vf.ob_count,
                                                 vf.mir_sha256, 0, err_buf, err_cap);
    if (vs != VIR_VAL_OK) return 0;

    /* §3.2 Contradictory precondition check: prove @requires is NOT identically false! */
    if (fn->requires_expr && fn->requires_expr[0]) {
        char *buf = NULL; size_t sz = 0;
        FILE *sf = open_memstream(&buf, &sz);
        if (sf) {
            fprintf(sf, "(set-logic %s)\n", vir_select_logic(&vf, NULL));
            for (uint32_t i = 0; i < vf.req_decl_count; ++i)
                fprintf(sf, "%s\n", vf.decls[i]);
            fputs("(check-sat)\n", sf);
            fclose(sf);
            WkyAletheReport srep = {0};
            char serr[512] = "";
            WkyAletheStatus sst = wky_cvc5_cpc_prove_and_check(arena, buf, cpc_sig_path, 1, &srep, serr, sizeof(serr));
            free(buf);
            if (sst == WKY_ALETHE_OK) {
                snprintf(err_buf, err_cap,
                         "vir: [contradictory_assumptions] '%s' has contradictory/unsatisfiable @requires(%s) (certified unsat)",
                         fn->name, fn->requires_expr);
                if (out_vf) *out_vf = vf;
                return 0;
            }
            if (sst != WKY_ALETHE_SAT) {
                const char *cat = (strstr(serr, "timed out") || strstr(serr, "timeout") || strstr(serr, "unknown"))
                                      ? "solver_limit" : "invalid_certificate";
                snprintf(err_buf, err_cap,
                         "vir: [%s] '%s' could not verify @requires(%s) satisfiability (fail-closed): %s",
                         cat, fn->name, fn->requires_expr, serr);
                if (out_vf) *out_vf = vf;
                return 0;
            }
        }
    }

    for (uint32_t i = 0; i < vf.ob_count; ++i) {
        VirObligation *ob = &vf.obs[i];
        char *smt = vir_emit_smt2_obligation(arena, &vf, ob);
        WkyAletheReport rep = {0};
        char cerr[512] = "";
        WkyAletheStatus st = wky_cvc5_cpc_prove_and_check(arena, smt, cpc_sig_path, 1, &rep, cerr, sizeof(cerr));
        if (st == WKY_ALETHE_OK) {
            ob->status = VIR_OB_VERIFIED_CPC_ETHOS;
            still_sha256_hex((const unsigned char *)smt, strlen(smt), ob->proof_digest);
        } else if (st == WKY_ALETHE_SAT) {
            ob->status = VIR_OB_REFUTED;
            snprintf(err_buf, err_cap, "vir: [false_claim] obligation '%s' refuted (abstract sat model): %s", ob->oid, ob->predicate);
            if (out_vf) *out_vf = vf;
            return 0;
        } else if (strstr(cerr, "timed out") || strstr(cerr, "timeout")) {
            ob->status = VIR_OB_TIMEOUT_UNRESOLVED;
            snprintf(err_buf, err_cap, "vir: [solver_limit] obligation '%s' unresolved (timeout): %s", ob->oid, cerr);
            if (out_vf) *out_vf = vf;
            return 0;
        } else {
            ob->status = VIR_OB_UNKNOWN_UNRESOLVED;
            snprintf(err_buf, err_cap, "vir: [invalid_certificate] obligation '%s' unresolved: %s", ob->oid, cerr);
            if (out_vf) *out_vf = vf;
            return 0;
        }
    }

    vs = vir_validate_manifest(expected, expected_cnt, vf.obs, vf.ob_count,
                               vf.mir_sha256, 1, err_buf, err_cap);
    if (vs == VIR_VAL_OK && fn->assurance.max_depth > 0)
        vf.depth_bound_proved = 1;
    if (out_vf) *out_vf = vf;
    return vs == VIR_VAL_OK;
}
