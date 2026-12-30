#include "vir_internal.h"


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

char *vir_fmt(Arena *arena, const char *fmt, ...) {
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

int wkyvir_mir_func_may_fault(const MirFunc *fn) {
    if (!fn || fn->is_extern) return 1;
    if (fn->ret_type && (fn->ret_type->kind == MIR_TY_RESULT || fn->ret_type->kind == MIR_TY_FAULT))
        return 1;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi)
        if (fn->blocks[bi].term.kind == MIR_TERM_FAULT_RET) return 1;
    return 0;
}

int vir_scalar_info_ex(const MirType *ty, uint32_t *width_out, int *signed_out,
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
    case MIR_TY_I128: if (width_out) *width_out = 128; if (signed_out) *signed_out = 1; return 1;
    case MIR_TY_U8:
    case MIR_TY_CHAR: if (width_out) *width_out = 8;  if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_U16:  if (width_out) *width_out = 16; if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_U32:  if (width_out) *width_out = 32; if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_U64:  if (width_out) *width_out = 64; if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_U128: if (width_out) *width_out = 128; if (signed_out) *signed_out = 0; return 1;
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

int vir_scalar_info(const MirType *ty, uint32_t *width_out, int *signed_out, int *is_bool_out) {
    return vir_scalar_info_ex(ty, width_out, signed_out, is_bool_out, NULL);
}


int vir_struct_info(const MirModule *mod, const MirType *ty, const MirStruct **st_out) {
    if (!mod || !ty || ty->kind != MIR_TY_STRUCT || !ty->name) return 0;
    const MirStruct *st = mir_find_struct(mod, ty->name);
    if (!st || st->is_opaque || st->field_count == 0 || st->field_count > VIR_SCALAR_ARR_MAX) return 0;
    for (uint32_t fi = 0; fi < st->field_count; ++fi) {
        if (!vir_scalar_info_ex(st->fields[fi].type, NULL, NULL, NULL, NULL)) return 0;
    }
    if (st_out) *st_out = st;
    return 1;
}

int vir_array_info(const MirType *ty, uint64_t *len_out, uint32_t *ew_out, int *esgn_out, int *ebool_out) {
    if (!ty || ty->kind != MIR_TY_ARRAY || !ty->inner || ty->array_len == 0) return 0;
    if (!vir_scalar_info(ty->inner, ew_out, esgn_out, ebool_out)) return 0;
    if (len_out) *len_out = ty->array_len;
    return 1;
}

int vir_slice_info(const MirType *ty, uint32_t *ew_out, int *esgn_out, int *ebool_out) {
    if (!ty || ty->kind != MIR_TY_VIEW_SLICE || !ty->inner) return 0;
    return vir_scalar_info(ty->inner, ew_out, esgn_out, ebool_out);
}

int vir_vec_info(const MirType *ty, uint32_t *ew_out, int *esgn_out, int *ebool_out) {
    if (!ty || ty->kind != MIR_TY_VEC || !ty->inner) return 0;
    return vir_scalar_info(ty->inner, ew_out, esgn_out, ebool_out);
}

int vir_res_payload_ok(const MirModule *mod, const MirType *ty, VirArithMode mode) {
    uint32_t w = 0; int s = 0, b = 0, isf = 0; uint64_t al = 0;
    const MirStruct *st = NULL;
    if (!ty) return 0;
    if (vir_scalar_info_ex(ty, &w, &s, &b, &isf) && !isf) return 1;
    if (mode == VIR_ARITH_MATH_INT) return 0;
    if (vir_struct_info(mod, ty, &st)) return 1;
    if (vir_array_info(ty, &al, &w, &s, &b)) return 1;
    if (vir_slice_info(ty, &w, &s, &b)) return 1;
    return 0;
}

int vir_res_ty_supported(const MirModule *mod, const MirType *ty, VirArithMode mode) {
    return ty && ty->kind == MIR_TY_RESULT &&
           vir_res_payload_ok(mod, ty->inner, mode) &&
           vir_res_payload_ok(mod, ty->error, mode);
}

int vir_opt_ty_supported(const MirModule *mod, const MirType *ty, VirArithMode mode) {
    (void)mod; (void)mode;
    uint32_t w = 0; int s = 0, b = 0, isf = 0;
    return ty && ty->kind == MIR_TY_OPTION &&
           vir_scalar_info_ex(ty->inner, &w, &s, &b, &isf) && !isf;
}

int vir_static_call_depth(const MirModule *mod, const MirFunc *fn,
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

void int_bounds_signed(uint32_t w, int64_t *lo, int64_t *hi) {
    if (w == 8)       { *lo = INT8_MIN;  *hi = INT8_MAX;  }
    else if (w == 16) { *lo = INT16_MIN; *hi = INT16_MAX; }
    else if (w == 32) { *lo = INT32_MIN; *hi = INT32_MAX; }
    else              { *lo = INT64_MIN; *hi = INT64_MAX; }
}

uint64_t int_max_unsigned(uint32_t w) {
    if (w == 8)  return UINT8_MAX;
    if (w == 16) return UINT16_MAX;
    if (w == 32) return UINT32_MAX;
    return UINT64_MAX;
}

const char *smt_int_lit(Arena *arena, int64_t v) {
    if (v >= 0) return vir_fmt(arena, "%lld", (long long)v);
    if (v == INT64_MIN) return arena_strdup(arena, "(- 9223372036854775808)");
    return vir_fmt(arena, "(- %lld)", (long long)(-v));
}

const char *smt_uint_lit(Arena *arena, uint64_t v) {
    return vir_fmt(arena, "%llu", (unsigned long long)v);
}

const char *vir_smt_signed_min(Arena *arena, uint32_t w) {
    if (w == 128u) return arena_strdup(arena, "(- 170141183460469231731687303715884105728)");
    int64_t lo = 0, hi = 0;
    int_bounds_signed(w, &lo, &hi);
    return smt_int_lit(arena, lo);
}

const char *vir_smt_signed_max(Arena *arena, uint32_t w) {
    if (w == 128u) return arena_strdup(arena, "170141183460469231731687303715884105727");
    int64_t lo = 0, hi = 0;
    int_bounds_signed(w, &lo, &hi);
    return smt_int_lit(arena, hi);
}

const char *vir_smt_unsigned_max(Arena *arena, uint32_t w) {
    if (w == 128u) return arena_strdup(arena, "340282366920938463463374607431768211455");
    return smt_uint_lit(arena, int_max_unsigned(w));
}

const char *vir_bv_min_signed_str(Arena *arena, uint32_t w) {
    if (w == 128u) return arena_strdup(arena, "(_ bv170141183460469231731687303715884105728 128)");
    uint64_t sbit = (w == 64u) ? (1ULL << 63) : (1ULL << (w - 1u));
    return vir_fmt(arena, "(_ bv%llu %u)", (unsigned long long)sbit, w);
}

const char *vir_bv_all_ones_str(Arena *arena, uint32_t w) {
    if (w == 128u) return arena_strdup(arena, "(_ bv340282366920938463463374607431768211455 128)");
    uint64_t none = (w == 64u) ? UINT64_MAX : ((1ULL << w) - 1ULL);
    return vir_fmt(arena, "(_ bv%llu %u)", (unsigned long long)none, w);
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


const char *vir_arr_sort_str(Arena *arena, uint32_t ew, int ebool) {
    return vir_fmt(arena, "(Array (_ BitVec 64) %s)",
                   ebool ? "Bool" : vir_fmt(arena, "(_ BitVec %u)", ew));
}

int vir_proj_idx64(Arena *arena, const MirSymExpr *ix, uint32_t lc,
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



void virobvec_push(VirObVec *v, VirObligation ob) {
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2 : 16;
        VirObligation *ni = realloc(v->items, sizeof(*ni) * nc);
        if (!ni) abort();
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->count++] = ob;
}


void strarr_push(StrArr *v, const char *s) {
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2 : 32;
        const char **ni = realloc(v->items, sizeof(*ni) * nc);
        if (!ni) abort();
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->count++] = s;
}

void compute_state_digest(uint32_t lc, const VirVal *entry_vals, const VirVal *cur_vals,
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


int vir_struct_has_inv(const MirStruct *st) {
    return st && st->inv_expr && st->inv_expr[0];
}

int vir_build_ref_pred(Arena *arena, const MirModule *mod, const char *ref_name,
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

int vir_build_struct_inv_pred(Arena *arena, const MirModule *mod, const MirStruct *st,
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

int vir_struct_all_fields_valid(const VirVal *v) {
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
            if (in->op == MIR_OP_CONST_INT && !in->has_int_imm_hi && in->dst_local < 256u) {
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
        } else if (in->op == MIR_OP_CONST_INT && !in->has_int_imm_hi && in->dst_local < 256u) {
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

void find_vir_loops(Arena *arena, const MirFunc *fn, VirLoop **loops_out, uint32_t *cnt_out) {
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
    for (uint32_t i = 0; i < lcnt; ++i) {
        VirLoop *loop = &loops[i];
        if (!loop->inv_expr && !loop->dec_expr &&
            !mir_infer_counted_loop(arena, fn, loop->header_bb, loop->in_loop, &loop->inv_expr, &loop->dec_expr))
            mir_infer_interval_loop(arena, fn, loop->header_bb, loop->in_loop, &loop->inv_expr, &loop->dec_expr, NULL);
    }
    *loops_out = loops;
    *cnt_out = lcnt;
}

int find_loop_by_header(const VirLoop *loops, uint32_t lcnt, uint32_t b) {
    for (uint32_t i = 0; i < lcnt; ++i)
        if (loops[i].header_bb == b) return (int)i;
    return -1;
}

int wkyvir_find_backedge_loop(const VirLoop *loops, uint32_t lcnt, uint32_t from, uint32_t to) {
    for (uint32_t i = 0; i < lcnt; ++i)
        if (loops[i].header_bb == to && loops[i].in_loop[from]) return (int)i;
    return -1;
}

/* Topological ordering ignoring loop backedges. */
int topo_with_loops(const MirFunc *fn, const VirLoop *loops, uint32_t lcnt,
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
            if (wkyvir_find_backedge_loop(loops, lcnt, b, nxt) >= 0) continue;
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

int vir_is_recursive_edge(const MirModule *mod, const MirFunc *caller, const MirFunc *callee) {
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

const char *vir_sort_str(Arena *arena, VirArithMode mode, uint32_t w, int is_bool) {
    if (is_bool) return arena_strdup(arena, "Bool");
    return (mode == VIR_ARITH_MATH_INT) ? arena_strdup(arena, "Int") : vir_bv_sort(arena, w, 0);
}

const char *vir_const_str(Arena *arena, VirArithMode mode, int64_t val, uint32_t w, int is_signed) {
    if (mode == VIR_ARITH_MATH_INT) {
        if (is_signed) return smt_int_lit(arena, val);
        uint64_t uv = (uint64_t)val;
        if (w < 64) uv &= ((1ULL << w) - 1ULL);
        return smt_uint_lit(arena, uv);
    }
    if (w == 128u && is_signed && val < 0) {
        unsigned __int128 uv = (unsigned __int128)(__int128)val;
        char buf[48]; char *p = buf + sizeof(buf) - 1; *p = '\0';
        while (uv > 0) { *--p = (char)('0' + (uv % 10u)); uv /= 10u; }
        return vir_fmt(arena, "(_ bv%s 128)", p);
    }
    uint64_t uv = (uint64_t)val;
    if (w < 64) uv &= ((1ULL << w) - 1ULL);
    return vir_fmt(arena, "(_ bv%llu %u)", (unsigned long long)uv, w);
}

const char *vir_const_str_inst(Arena *arena, VirArithMode mode, const MirInst *in, uint32_t w, int is_signed) {
    if (!in || !in->has_int_imm_hi)
        return vir_const_str(arena, mode, in ? in->int_imm : 0, w, is_signed);
    unsigned __int128 uv = (((unsigned __int128)in->int_imm_hi) << 64) |
                           (unsigned __int128)(uint64_t)in->int_imm;
    if (mode == VIR_ARITH_MATH_INT) {
        int neg = is_signed && ((uv >> 127) != 0);
        unsigned __int128 mag = neg ? (((unsigned __int128)0) - uv) : uv;
        char buf[48]; char *p = buf + sizeof(buf) - 1; *p = '\0';
        if (mag == 0) *--p = '0';
        else while (mag > 0) { *--p = (char)('0' + (mag % 10u)); mag /= 10u; }
        return neg ? vir_fmt(arena, "(- %s)", p) : arena_strdup(arena, p);
    }
    char buf[48]; char *p = buf + sizeof(buf) - 1; *p = '\0';
    if (uv == 0) *--p = '0';
    else while (uv > 0) { *--p = (char)('0' + (uv % 10u)); uv /= 10u; }
    return vir_fmt(arena, "(_ bv%s %u)", p, w);
}

int vir_op_is_math_int_ok(MirOpcode op, MirSubOp sub) {
    if (op == MIR_OP_WRAP_BINOP) return 0;
    if (op == MIR_OP_UNOP && sub == MIR_UN_BNOT) return 0;
    if (op == MIR_OP_CHECKED_BINOP &&
        (sub == MIR_BIN_AND || sub == MIR_BIN_OR || sub == MIR_BIN_XOR ||
         sub == MIR_BIN_SHL || sub == MIR_BIN_SHR))
        return 0;
    return 1;
}

const char *const *vir_clone_elems(Arena *arena, const VirVal *v) {
    if (!v || !v->is_scalar_arr || v->array_len == 0 || v->array_len > VIR_SCALAR_ARR_MAX) return NULL;
    const char **cp = arena_alloc(arena, sizeof(*cp) * v->array_len);
    for (uint64_t k = 0; k < v->array_len; ++k) cp[k] = v->elems[k];
    return cp;
}

const char *vir_bv_coerce(Arena *arena, const VirVal *v, uint32_t dst_w, int dst_bool) {
    if (!v || !v->valid || v->is_float || v->is_array || v->is_slice || v->is_struct || v->is_result || v->is_option)
        return NULL;
    if (dst_bool) return v->is_bool ? v->sym : NULL;
    if (v->is_bool) return NULL;
    if (v->width == dst_w) return v->sym;
    if (v->width < dst_w)
        return vir_fmt(arena, "((_ %s %u) %s)", v->is_signed ? "sign_extend" : "zero_extend",
                       dst_w - v->width, v->sym);
    return vir_fmt(arena, "((_ extract %u 0) %s)", dst_w - 1u, v->sym);
}

const char *vir_slice_endpoint64(Arena *arena, const VirVal *vals, uint32_t lc, const MirPath *p) {
    if (!p || p->proj_count > 0 || p->root_local >= lc || !vals[p->root_local].valid) return NULL;
    const VirVal *v = &vals[p->root_local];
    if (v->is_bool || v->is_float || v->is_array || v->is_slice || v->is_struct || v->is_result || v->is_option)
        return NULL;
    if (v->width == 64u) return v->sym;
    if (v->width < 64u)
        return vir_fmt(arena, "((_ %s %u) %s)", v->is_signed ? "sign_extend" : "zero_extend",
                       64u - v->width, v->sym);
    return vir_fmt(arena, "((_ extract 63 0) %s)", v->sym);
}

static const char *vir_slice_clamp64(Arena *arena, const char *val, const char *limit, int is_unsigned) {
    const char *zero = "(_ bv0 64)";
    if (is_unsigned)
        return vir_fmt(arena, "(ite (bvugt %s %s) %s %s)", val, limit, limit, val);
    return vir_fmt(arena, "(ite (bvslt %s %s) %s (ite (bvsgt %s %s) %s %s))",
                   val, zero, zero, val, limit, limit, val);
}

int vir_resolve_dyn_range(Arena *arena, const VirVal *vals, uint32_t lc, const MirPath *rng_path,
                          const char *base, int is_clamp, int is_vec,
                          const char **lo_out, const char **end_out,
                          const char **bounds_out, const char **has_step_out,
                          const char **step_out, const char **removed_out) {
    if (!rng_path || rng_path->proj_count > 0 || rng_path->root_local >= lc || !base) return 0;
    const VirVal *rv = &vals[rng_path->root_local];
    if (!rv->valid || !rv->is_struct || !rv->st || rv->st->field_count < 4) return 0;
    for (uint32_t fi = 0; fi < 4; ++fi)
        if (!rv->elems[fi] || !rv->elems[fi][0]) return 0;
    const char *zero = "(_ bv0 64)";
    const char *one = "(_ bv1 64)";
    const char *rs = rv->elems[0], *re = rv->elems[1], *rstep = rv->elems[2], *rf = rv->elems[3];
    const char *has_s = vir_fmt(arena, "(not (= (bvand %s (_ bv%u 64)) %s))", rf, MIR_SLICE_START, zero);
    const char *has_e = vir_fmt(arena, "(not (= (bvand %s (_ bv%u 64)) %s))", rf, MIR_SLICE_END, zero);
    const char *s_rel = vir_fmt(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_s, rf, MIR_SLICE_START_FROM_END, zero);
    const char *e_rel = vir_fmt(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_e, rf, MIR_SLICE_END_FROM_END, zero);
    const char *is_inc = vir_fmt(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_e, rf, MIR_SLICE_INCLUSIVE, zero);
    const char *is_cnt = vir_fmt(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_e, rf, MIR_SLICE_COUNT, zero);
    const char *has_step = vir_fmt(arena, "(not (= (bvand %s (_ bv%u 64)) %s))", rf, MIR_SLICE_STEP, zero);
    const char *non_unit_step = vir_fmt(arena, "(and %s (not (= %s %s)))", has_step, rstep, one);
    const char *zero_step = vir_fmt(arena, "(and %s (= %s %s))", has_step, rstep, zero);
    const char *u_lo = vir_fmt(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_s, rf, MIR_SLICE_UNSIGNED_START, zero);
    const char *u_hi = vir_fmt(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_e, rf, MIR_SLICE_UNSIGNED_END, zero);
    const char *lo0 = vir_fmt(arena, "(ite %s %s %s)", has_s, rs, zero);
    const char *hi0 = vir_fmt(arena, "(ite %s %s %s)", has_e, re, base);
    const char *s_ok = vir_fmt(arena, "(=> %s (bvule %s %s))", s_rel, lo0, base);
    const char *s_off = is_clamp
        ? vir_fmt(arena, "(ite %s %s %s)", u_lo, vir_slice_clamp64(arena, lo0, base, 1), vir_slice_clamp64(arena, lo0, base, 0))
        : lo0;
    const char *lo = vir_fmt(arena, "(ite %s (bvsub %s %s) %s)", s_rel, base, s_off, lo0);
    const char *u_lo_abs = vir_fmt(arena, "(and %s (not %s))", u_lo, s_rel);
    const char *e_ok = vir_fmt(arena, "(=> %s (bvule %s %s))", e_rel, hi0, base);
    const char *hi_abs = is_clamp
        ? vir_fmt(arena, "(ite %s (ite (and (not %s) (bvslt %s %s)) %s (ite (ite %s (bvugt %s %s) (bvsgt %s %s)) (_ bv18446744073709551615 64) (bvsub %s %s))) %s)",
                  e_rel, u_hi, hi0, zero, base, u_hi, hi0, base, hi0, base, base, hi0, hi0)
        : vir_fmt(arena, "(ite %s (bvsub %s %s) %s)", e_rel, base, hi0, hi0);
    const char *u_hi_abs = vir_fmt(arena, "(and %s (not %s))", u_hi, e_rel);
    if (is_clamp) {
        lo = vir_fmt(arena, "(ite %s %s %s)", u_lo_abs, vir_slice_clamp64(arena, lo, base, 1), vir_slice_clamp64(arena, lo, base, 0));
        const char *avail = vir_fmt(arena, "(bvsub %s %s)", base, lo);
        const char *hi_cnt = vir_fmt(arena, "(bvadd %s (ite %s %s %s))", lo, u_hi_abs,
                                     vir_slice_clamp64(arena, hi_abs, avail, 1), vir_slice_clamp64(arena, hi_abs, avail, 0));
        const char *below = vir_fmt(arena, "(ite %s (bvult %s %s) (bvslt %s %s))", u_hi_abs, hi_abs, base, hi_abs, base);
        const char *hi_adj = vir_fmt(arena, "(ite (and %s %s) (bvadd %s %s) %s)", is_inc, below, hi_abs, one, hi_abs);
        const char *hi_rng = vir_fmt(arena, "(ite %s %s %s)", u_hi_abs,
                                     vir_slice_clamp64(arena, hi_adj, base, 1), vir_slice_clamp64(arena, hi_adj, base, 0));
        hi_rng = vir_fmt(arena, "(ite (bvult %s %s) %s %s)", hi_rng, lo, lo, hi_rng);
        *lo_out = lo;
        *end_out = vir_fmt(arena, "(ite %s %s %s)", is_cnt, hi_cnt, hi_rng);
        *bounds_out = is_vec == 1 ? vir_fmt(arena, "(not %s)", non_unit_step)
                    : is_vec == 2 ? vir_fmt(arena, "(not %s)", zero_step) : "true";
    } else {
        const char *avail = vir_fmt(arena, "(bvsub %s %s)", base, lo);
        const char *cnt_ok = vir_fmt(arena, "(bvule %s %s)", hi_abs, avail);
        const char *inc_ok = vir_fmt(arena, "(and (bvult %s %s) (bvule %s %s))", hi_abs, base, lo, hi_abs);
        const char *exc_ok = vir_fmt(arena, "(and (bvule %s %s) (bvule %s %s))", hi_abs, base, lo, hi_abs);
        const char *hi_ok = vir_fmt(arena, "(ite %s %s (ite %s %s %s))", is_cnt, cnt_ok, is_inc, inc_ok, exc_ok);
        const char *end_v = vir_fmt(arena, "(ite %s (bvadd %s %s) (ite %s (bvadd %s %s) %s))",
                                    is_cnt, lo, hi_abs, is_inc, hi_abs, one, hi_abs);
        const char *b = vir_fmt(arena, "(and %s %s (bvule %s %s) %s)", s_ok, e_ok, lo, base, hi_ok);
        *lo_out = lo;
        *end_out = end_v;
        *bounds_out = is_vec == 1 ? vir_fmt(arena, "(and %s (not %s))", b, non_unit_step)
                    : is_vec == 2 ? vir_fmt(arena, "(and %s (not %s))", b, zero_step) : b;
    }
    if (removed_out) {
        const char *span = vir_fmt(arena, "(bvsub %s %s)", *end_out, *lo_out);
        const char *mag = vir_fmt(arena, "(ite (bvslt %s %s) (bvneg %s) %s)", rstep, zero, rstep, rstep);
        const char *safe_mag = vir_fmt(arena, "(ite (= %s %s) %s %s)", mag, zero, one, mag);
        const char *strided = vir_fmt(arena, "(ite (= %s %s) %s (bvadd %s (bvudiv (bvsub %s %s) %s)))",
                                      span, zero, zero, one, span, one, safe_mag);
        *removed_out = vir_fmt(arena, "(ite %s %s %s)", non_unit_step, strided, span);
    }
    if (has_step_out) *has_step_out = non_unit_step;
    if (step_out) *step_out = rstep;
    return 1;
}

int vir_resolve_slice_sub_bounds(Arena *arena, const MirInst *in, const VirVal *vals, uint32_t lc,
                                 const char *base, const char **lo_out, const char **len_out,
                                 const char **bounds_out, char *err_buf, size_t err_cap) {
    unsigned flags = (unsigned)in->int_imm;
    if (flags & (MIR_SLICE_STEP | MIR_SLICE_UTF8 | MIR_SLICE_OPTION)) {
        snprintf(err_buf, err_cap, "vir: unsupported slice_sub flags 0x%x (fail-closed)", flags);
        return 0;
    }
    const char *zero = "(_ bv0 64)";
    const char *lo = NULL, *end = NULL, *bounds = NULL;
    if (flags & MIR_SLICE_DYN_RANGE) {
        const char *dhstep = NULL;
        if (!in->has_src2_path ||
            !vir_resolve_dyn_range(arena, vals, lc, &in->src2_path, base,
                                   (flags & MIR_SLICE_CLAMP) != 0, 0,
                                   &lo, &end, &bounds, &dhstep, NULL, NULL)) {
            snprintf(err_buf, err_cap, "vir: unmodeled dynamic range in slice_sub");
            return 0;
        }
        bounds = vir_fmt(arena, "(and %s (not %s))", bounds, dhstep);
    } else {
        int unsigned_lo = (flags & MIR_SLICE_UNSIGNED_START) != 0;
        int unsigned_hi = (flags & MIR_SLICE_UNSIGNED_END) != 0;
        lo = (flags & MIR_SLICE_START)
            ? (in->has_src2_path ? vir_slice_endpoint64(arena, vals, lc, &in->src2_path) : NULL)
            : zero;
        const char *hi = (flags & MIR_SLICE_END)
            ? (in->arg_count >= 1 ? vir_slice_endpoint64(arena, vals, lc, &in->args[0].path) : NULL)
            : base;
        if (!lo || !hi) {
            snprintf(err_buf, err_cap, "vir: unmodeled slice_sub endpoint");
            return 0;
        }
        const char *lo_ok = "true", *hi_ok = "true";
        int inclusive = (flags & (MIR_SLICE_INCLUSIVE | MIR_SLICE_END)) ==
                        (MIR_SLICE_INCLUSIVE | MIR_SLICE_END);
        if (flags & MIR_SLICE_START_FROM_END) {
            lo_ok = vir_fmt(arena, "(bvule %s %s)", lo, base);
            const char *offset = (flags & MIR_SLICE_CLAMP) ? vir_slice_clamp64(arena, lo, base, unsigned_lo) : lo;
            lo = vir_fmt(arena, "(bvsub %s %s)", base, offset);
            unsigned_lo = 0;
        }
        if (flags & MIR_SLICE_END_FROM_END) {
            hi_ok = vir_fmt(arena, "(bvule %s %s)", hi, base);
            const char *from_end = vir_fmt(arena, "(bvsub %s %s)", base, hi);
            if (flags & MIR_SLICE_CLAMP) {
                const char *below = unsigned_hi ? "false" : vir_fmt(arena, "(bvslt %s %s)", hi, zero);
                hi = vir_fmt(arena, "(ite %s %s (ite (%s %s %s) (_ bv18446744073709551615 64) %s))",
                             below, base, unsigned_hi ? "bvugt" : "bvsgt", hi, base, from_end);
            } else {
                hi = from_end;
            }
            unsigned_hi = 0;
        }
        if (flags & MIR_SLICE_CLAMP) {
            lo = vir_slice_clamp64(arena, lo, base, unsigned_lo);
            if (flags & MIR_SLICE_COUNT) {
                const char *available = vir_fmt(arena, "(bvsub %s %s)", base, lo);
                end = vir_fmt(arena, "(bvadd %s %s)", lo, vir_slice_clamp64(arena, hi, available, unsigned_hi));
            } else {
                if (inclusive)
                    hi = vir_fmt(arena, "(ite (%s %s %s) (bvadd %s (_ bv1 64)) %s)",
                                 unsigned_hi ? "bvult" : "bvslt", hi, base, hi, hi);
                hi = vir_slice_clamp64(arena, hi, base, unsigned_hi);
                end = vir_fmt(arena, "(ite (bvult %s %s) %s %s)", hi, lo, lo, hi);
            }
            bounds = "true";
        } else if (flags & MIR_SLICE_COUNT) {
            bounds = vir_fmt(arena, "(and %s (bvule %s %s) (bvule %s (bvsub %s %s)))",
                             lo_ok, lo, base, hi, base, lo);
            end = vir_fmt(arena, "(bvadd %s %s)", lo, hi);
        } else {
            bounds = vir_fmt(arena, "(and %s %s (bvule %s %s) (%s %s %s))",
                             lo_ok, hi_ok, lo, hi, inclusive ? "bvult" : "bvule", hi, base);
            end = inclusive ? vir_fmt(arena, "(bvadd %s (_ bv1 64))", hi) : hi;
        }
    }
    const char *length = (!strcmp(lo, zero) && !strcmp(end, base))
        ? base : vir_fmt(arena, "(bvsub %s %s)", end, lo);
    if (in->cast_type)
        bounds = vir_fmt(arena, "(and %s (= %s (_ bv%llu 64)))",
                         bounds, length, (unsigned long long)in->cast_type->array_len);
    *lo_out = lo;
    *len_out = length;
    *bounds_out = bounds;
    return 1;
}

int vir_resolve_vec_edit_bounds(Arena *arena, const MirInst *in, const VirVal *vals, uint32_t lc,
                                const char *vlen, const char *vcap, const char *added,
                                unsigned kind, unsigned flags,
                                const char **lo_out, const char **hi_out,
                                const char **step_out, const char **has_step_out,
                                const char **new_len_out, const char **bounds_out,
                                const char **fits_cap_out) {
    if (!vlen || !vcap || !added) return 0;
    const char *zero = "(_ bv0 64)";
    const char *one = "(_ bv1 64)";
    const char *lo = NULL, *hi = NULL, *step_s = NULL, *has_step = "false", *bounds = NULL, *rem = NULL;
    if (flags & MIR_SLICE_DYN_RANGE) {
        const char *drem = NULL;
        if (in->arg_count != 1 ||
            !vir_resolve_dyn_range(arena, vals, lc, &in->args[0].path, vlen, 0,
                                   kind == MIR_VEC_DRAIN ? 2 : 1,
                                   &lo, &hi, &bounds, &has_step, &step_s, &drem))
            return 0;
        rem = (kind == MIR_VEC_DRAIN && drem)
            ? vir_fmt(arena, "(bvsub %s %s)", vlen, drem)
            : vir_fmt(arena, "(bvsub %s (bvsub %s %s))", vlen, hi, lo);
    } else {
        unsigned next_arg = 0;
        lo = (flags & MIR_SLICE_START) && next_arg < in->arg_count
            ? vir_slice_endpoint64(arena, vals, lc, &in->args[next_arg++].path)
            : (kind == MIR_VEC_EXTEND ? vlen : zero);
        hi = (flags & MIR_SLICE_END) && next_arg < in->arg_count
            ? vir_slice_endpoint64(arena, vals, lc, &in->args[next_arg++].path)
            : vlen;
        if (flags & MIR_SLICE_STEP) {
            if (next_arg >= in->arg_count) return 0;
            step_s = vir_slice_endpoint64(arena, vals, lc, &in->args[next_arg++].path);
            if (!step_s) return 0;
            has_step = vir_fmt(arena, "(not (= %s %s))", step_s, one);
        }
        if (!lo || !hi) return 0;
        const char *ok_parts = "true";
        if (flags & MIR_SLICE_START_FROM_END) {
            ok_parts = vir_fmt(arena, "(and %s (bvule %s %s))", ok_parts, lo, vlen);
            lo = vir_fmt(arena, "(bvsub %s %s)", vlen, lo);
        }
        if (flags & MIR_SLICE_END_FROM_END) {
            ok_parts = vir_fmt(arena, "(and %s (bvule %s %s))", ok_parts, hi, vlen);
            hi = vir_fmt(arena, "(bvsub %s %s)", vlen, hi);
        }
        if (kind == MIR_VEC_INSERT) hi = lo;
        if (flags & MIR_SLICE_COUNT) {
            ok_parts = vir_fmt(arena, "(and %s (bvule %s %s) (bvule %s (bvsub %s %s)))",
                               ok_parts, lo, vlen, hi, vlen, lo);
            hi = vir_fmt(arena, "(bvadd %s %s)", lo, hi);
        } else if ((flags & (MIR_SLICE_INCLUSIVE | MIR_SLICE_END)) == (MIR_SLICE_INCLUSIVE | MIR_SLICE_END)) {
            ok_parts = vir_fmt(arena, "(and %s (bvult %s %s) (bvule %s %s))",
                               ok_parts, hi, vlen, lo, hi);
            hi = vir_fmt(arena, "(bvadd %s %s)", hi, one);
        }
        if (step_s) {
            if (kind == MIR_VEC_DRAIN) {
                const char *step_nz = vir_fmt(arena, "(distinct %s %s)", step_s, zero);
                const char *abs_step = vir_fmt(arena, "(ite (bvslt %s %s) (bvneg %s) %s)", step_s, zero, step_s, step_s);
                const char *span = vir_fmt(arena, "(bvsub %s %s)", hi, lo);
                const char *removed = vir_fmt(arena, "(ite (= %s %s) %s (bvadd %s (bvudiv (bvsub %s %s) %s)))",
                                              lo, hi, zero, one, span, one, abs_step);
                ok_parts = vir_fmt(arena, "(and %s %s)", ok_parts, step_nz);
                rem = vir_fmt(arena, "(bvsub %s %s)", vlen, removed);
            } else {
                ok_parts = vir_fmt(arena, "(and %s (= %s %s))", ok_parts, step_s, one);
            }
        }
        bounds = vir_fmt(arena, "(and %s (bvule %s %s) (bvule %s %s))",
                         ok_parts, lo, hi, hi, vlen);
        if (!rem) rem = vir_fmt(arena, "(bvsub %s (bvsub %s %s))", vlen, hi, lo);
    }
    const char *new_len = (kind == MIR_VEC_DRAIN) ? rem : vir_fmt(arena, "(bvadd %s %s)", rem, added);
    const char *fits_cap = vir_fmt(arena, "(and %s (bvule %s %s))", bounds, new_len, vcap);
    *lo_out = lo; *hi_out = hi;
    *step_out = step_s; *has_step_out = has_step;
    *new_len_out = new_len; *bounds_out = bounds;
    *fits_cap_out = fits_cap;
    return 1;
}

