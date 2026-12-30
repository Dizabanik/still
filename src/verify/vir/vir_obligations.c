#include "vir_internal.h"

int build_env_subst_res(Arena *arena, const MirFunc *fn, const VirVal *vals,
                        int include_all_locals,
                        const char *ret_sym, int has_ret,
                        const MirType *ret_ty_override,
                        const char *const *post_syms,
                        const VirVal *post_vals,
                        VirArithMode mode,
                        DxVar **vars_out, uint32_t *vc_out,
                        DxSubst **subs_out, uint32_t *sc_out) {
    uint32_t lc = fn->local_count;
    uint32_t cap = fn->param_count * (2u + VIR_SCALAR_ARR_MAX * 2u) +
                   (include_all_locals ? lc * (1u + VIR_SCALAR_ARR_MAX) : 0u) +
                   (has_ret ? 2u : 0u) + 8u;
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
    const MirType *eff_ret = ret_ty_override ? ret_ty_override : fn->ret_type;
    if (eff_ret && eff_ret->kind == MIR_TY_RESULT) eff_ret = eff_ret->inner;
    if (has_ret && eff_ret && eff_ret->kind != MIR_TY_VOID) {
        DxSort rs;
        if (dx_sort_from_mir_type(eff_ret, force_int, &rs)) {
            int p_has_ret = 0;
            for (uint32_t pi2 = 0; pi2 < fn->param_count; ++pi2)
                if (fn->params[pi2].name && !strcmp(fn->params[pi2].name, "ret")) p_has_ret = 1;
            if (!p_has_ret) vars[vc++] = (DxVar){ .name = "ret", .sort = rs, .mir_type = eff_ret };
            vars[vc++] = (DxVar){ .name = "return", .sort = rs, .mir_type = eff_ret };
            DxNode *nd = arena_alloc(arena, sizeof(*nd));
            memset(nd, 0, sizeof(*nd));
            nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = ret_sym; nd->sort = rs;
            if (!p_has_ret) subs[sc++] = (DxSubst){ .name = "ret", .expr = nd };
            subs[sc++] = (DxSubst){ .name = "return", .expr = nd };
        }
    }
    *vars_out = vars; *vc_out = vc;
    *subs_out = subs; *sc_out = sc;
    return 1;
}

int build_env_subst_ex(Arena *arena, const MirFunc *fn, const VirVal *vals,
                       int include_all_locals,
                       const char *ret_sym, int has_ret,
                       const char *const *post_syms,
                       const VirVal *post_vals,
                       VirArithMode mode,
                       DxVar **vars_out, uint32_t *vc_out,
                       DxSubst **subs_out, uint32_t *sc_out) {
    return build_env_subst_res(arena, fn, vals, include_all_locals, ret_sym, has_ret,
                               NULL, post_syms, post_vals, mode, vars_out, vc_out, subs_out, sc_out);
}

int build_env_subst(Arena *arena, const MirFunc *fn, const VirVal *vals,
                           int include_all_locals,
                           const char *ret_sym, int has_ret,
                           const char *const *post_syms,
                           VirArithMode mode,
                           DxVar **vars_out, uint32_t *vc_out,
                           DxSubst **subs_out, uint32_t *sc_out) {
    return build_env_subst_ex(arena, fn, vals, include_all_locals, ret_sym, has_ret,
                              post_syms, NULL, mode, vars_out, vc_out, subs_out, sc_out);
}

char *vir_dx_to_str(Arena *arena, const DxNode *n, const DxSubst *subs, uint32_t sc) {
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
char *vir_dx_to_measure_str(Arena *arena, VirArithMode mode,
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

const char *measure_ge0(Arena *arena, VirArithMode mode, const char *m) {
    return (mode == VIR_ARITH_MATH_INT)
               ? vir_fmt(arena, "(>= %s 0)", m)
               : vir_fmt(arena, "(bvsge %s (_ bv0 66))", m);
}

const char *measure_lt(Arena *arena, VirArithMode mode, const char *next_m, const char *cur_m) {
    return (mode == VIR_ARITH_MATH_INT)
               ? vir_fmt(arena, "(< %s %s)", next_m, cur_m)
               : vir_fmt(arena, "(bvslt %s %s)", next_m, cur_m);
}

void add_ob(Arena *arena, VirObVec *obs, const MirFunc *fn, const char mir_sha[65],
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

void add_ob_lim(Arena *arena, VirObVec *obs, uint32_t decl_limit,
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

void push_vir_edge(Arena *arena, VirEdge **arr, uint32_t *cnt, uint32_t *cap,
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

int check_no_ghost_leak(const MirFunc *fn, const MirInst *in, uint32_t lc,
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

