#include "vir_internal.h"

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
            if (vir_array_info(fn->locals[li].type, &al, &w, &s, &b)) {
                if (mode == VIR_ARITH_MATH_INT) {
                    snprintf(err_buf, err_cap, "vir-indep: array global requires BV"); return 0;
                }
            } else if (!vir_scalar_info_ex(fn->locals[li].type, &w, &s, &b, &isf) || isf) {
                snprintf(err_buf, err_cap, "vir-indep: non-scalar global unsupported"); return 0;
            }
            continue;
        }
        if (vir_array_info(fn->locals[li].type, &al, &w, &s, &b)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir-indep: array requires BV/ABV"); return 0;
            }
        } else if (vir_slice_info(fn->locals[li].type, &w, &s, &b) ||
                   vir_vec_info(fn->locals[li].type, &w, &s, &b)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir-indep: slice/vec requires BV/ABV"); return 0;
            }
        } else if (vir_struct_info(mod, fn->locals[li].type, &st)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir-indep: struct requires BV"); return 0;
            }
        } else if (vir_res_ty_supported(mod, fn->locals[li].type, mode)) {
            /* Scalar or non-scalar (struct/array/slice) result<T, E>. */
        } else if (vir_opt_ty_supported(mod, fn->locals[li].type, mode)) {
            /* Scalar option<T>. */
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
        if (lid < lc && (vir_slice_info(fn->params[pi].type, &w, &s, &b) ||
                         vir_vec_info(fn->params[pi].type, &w, &s, &b))) {
            int is_v = (fn->params[pi].type->kind == MIR_TY_VEC);
            entry_env[lid] = (VirVal){ .sym = ps, .width = w, .is_signed = s, .is_bool = b,
                                       .is_slice = 1, .is_vec = is_v,
                                       .slice_len = vir_fmt(arena, "%s__len", ps),
                                       .slice_base = "(_ bv0 64)",
                                       .vec_cap = is_v ? vir_fmt(arena, "%s__cap", ps) : NULL,
                                       .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
            continue;
        }
        if (lid >= lc || !vir_scalar_info_ex(fn->params[pi].type, &w, &s, &b, &isf)) {
            snprintf(err_buf, err_cap, "vir-indep: unsupported param"); return 0;
        }
        entry_env[lid] = (VirVal){ .sym = ps, .width = w, .is_signed = s, .is_bool = b, .is_float = isf, .valid = 1 };
        if (fn->params[pi].mode != MIR_MODE_OUT && fn->params[pi].refinement_name)
            base_assume |= VIR_ASSUME_REFINEMENT;
    }
    for (uint32_t li = 0; li < lc; ++li) {
        if (!fn->locals[li].is_global || entry_env[li].valid) continue;
        uint32_t w = 0; int s = 0, b = 0, isf = 0; uint64_t al = 0;
        const char *gs = vir_fmt(arena, "g_%u", li);
        if (vir_array_info(fn->locals[li].type, &al, &w, &s, &b)) {
            VirVal av = { .sym = gs, .width = w, .is_signed = s, .is_bool = b,
                          .is_array = 1, .is_scalar_arr = (al <= VIR_SCALAR_ARR_MAX),
                          .array_len = al, .valid = 1 };
            if (av.is_scalar_arr)
                for (uint64_t k = 0; k < al; ++k)
                    av.elems[k] = vir_fmt(arena, "%s__el%llu", gs, (unsigned long long)k);
            entry_env[li] = av;
        } else if (vir_scalar_info_ex(fn->locals[li].type, &w, &s, &b, &isf)) {
            entry_env[li] = (VirVal){ .sym = gs, .width = w, .is_signed = s, .is_bool = b, .valid = 1 };
        }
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
                        ev.is_bool != f.is_bool || ev.is_array != f.is_array || ev.array_len != f.array_len ||
                        ev.is_slice != f.is_slice || ev.is_vec != f.is_vec ||
                        ev.is_result != f.is_result || ev.is_option != f.is_option) {
                        ok = 0; break;
                    }
                    if (strcmp(ev.sym, f.sym) != 0) same = 0;
                    if (f.is_slice && (!ev.slice_len || !f.slice_len || strcmp(ev.slice_len, f.slice_len) != 0 ||
                                       !ev.slice_base || !f.slice_base || strcmp(ev.slice_base, f.slice_base) != 0))
                        same = 0;
                    if (f.is_vec && (!ev.vec_cap || !f.vec_cap || strcmp(ev.vec_cap, f.vec_cap) != 0))
                        same = 0;
                    if ((f.is_result || f.is_option) &&
                        ((ev.res_ok == NULL) != (f.res_ok == NULL) ||
                         (ev.res_ok && f.res_ok && strcmp(ev.res_ok, f.res_ok) != 0) ||
                         (ev.res_err == NULL) != (f.res_err == NULL) ||
                         (ev.res_err && f.res_err && strcmp(ev.res_err, f.res_err) != 0)))
                        same = 0;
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
                } else if (f.is_result || f.is_option) {
                    VirVal mv = f;
                    mv.sym = vir_fmt(arena, "_s%u", seq++);
                    const MirType *rty = (li < lc) ? fn->locals[li].type : NULL;
                    uint32_t ow = 0, ew = 0; int osgn = 0, ob = 0, esgn = 0, eb = 0;
                    int has_oty = (rty && (rty->kind == MIR_TY_RESULT || rty->kind == MIR_TY_OPTION) &&
                                   vir_scalar_info_ex(rty->inner, &ow, &osgn, &ob, NULL));
                    int has_ety = (rty && rty->kind == MIR_TY_RESULT && vir_scalar_info_ex(rty->error, &ew, &esgn, &eb, NULL));
                    int any_ok = 0, any_err = 0;
                    for (uint32_t e = 0; e < pcnt[bi]; ++e) {
                        if (preds[bi][e].vals[li].res_ok) any_ok = 1;
                        if (preds[bi][e].vals[li].res_err) any_err = 1;
                    }
                    if (any_ok && has_oty) {
                        mv.res_ok = vir_fmt(arena, "_ae%u", aseq++);
                        mv.ok_w = ow; mv.ok_sgn = osgn; mv.ok_bool = ob;
                    } else mv.res_ok = NULL;
                    if (any_err && has_ety) {
                        mv.res_err = vir_fmt(arena, "_ae%u", aseq++);
                        mv.err_w = ew; mv.err_sgn = esgn; mv.err_bool = eb;
                    } else mv.res_err = NULL;
                    env[li] = mv;
                } else if (f.is_slice) {
                    VirVal mv = f;
                    mv.sym = vir_fmt(arena, "_s%u", seq++);
                    mv.slice_len = vir_fmt(arena, "_ae%u", aseq++);
                    mv.slice_base = vir_fmt(arena, "_ae%u", aseq++);
                    uint32_t ssrc = f.slice_src_local;
                    for (uint32_t e = 1; e < pcnt[bi]; ++e)
                        if (preds[bi][e].vals[li].slice_src_local != ssrc) { ssrc = MIR_NO_LOCAL; break; }
                    mv.slice_src_local = ssrc;
                    if (f.is_vec) mv.vec_cap = vir_fmt(arena, "_ae%u", aseq++);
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
                if (in->dst_local >= lc || al >= lc || !env[al].valid || (!env[al].is_array && !env[al].is_slice) ||
                    !vir_proj_idx64(arena, &in->src_path.projs[0].index_expr, lc, env, &idx64)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad array load"); return 0;
                }
                if (env[al].is_slice) {
                    const char *bsig = vir_fmt(arena, "slice=%s[%s],idx=%s", env[al].sym, env[al].slice_len, idx64);
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                           vir_fmt(arena, "(bvult %s %s)", idx64, env[al].slice_len), assume);
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                   .width = env[al].width, .is_signed = env[al].is_signed,
                                                   .is_bool = env[al].is_bool, .valid = 1 };
                    continue;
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
                if (al >= lc || !env[al].valid || (!env[al].is_array && !env[al].is_slice) ||
                    !in->has_src_path || in->src_path.root_local >= lc || !env[in->src_path.root_local].valid ||
                    !vir_proj_idx64(arena, &in->dst_path.projs[0].index_expr, lc, env, &idx64)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad array store"); return 0;
                }
                if (env[al].is_slice) {
                    const char *bsig = vir_fmt(arena, "slice=%s[%s],idx=%s", env[al].sym, env[al].slice_len, idx64);
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                           vir_fmt(arena, "(bvult %s %s)", idx64, env[al].slice_len), assume);
                    env[al].sym = vir_fmt(arena, "_s%u", seq++);
                    continue;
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
            } else if (in->op == MIR_OP_CONST_NULL) {
                const MirStruct *nst = NULL;
                if (in->dst_local >= lc) { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad null"); return 0; }
                if (vir_struct_info(mod, fn->locals[in->dst_local].type, &nst)) {
                    VirVal sv = { .sym = vir_fmt(arena, "_s%u", seq++), .is_struct = 1, .st = nst, .valid = 1 };
                    for (uint32_t fi = 0; fi < nst->field_count; ++fi) {
                        uint32_t fw = 0; int fib = 0;
                        vir_scalar_info_ex(nst->fields[fi].type, &fw, NULL, &fib, NULL);
                        sv.elems[fi] = fib ? "false"
                            : (mode == VIR_ARITH_MATH_INT ? "0" : vir_fmt(arena, "(_ bv0 %u)", fw));
                    }
                    env[in->dst_local] = sv;
                } else {
                    uint32_t w = 0; int sgn = 0, ib = 0;
                    if (!vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &sgn, &ib, NULL)) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad null type"); return 0;
                    }
                    env[in->dst_local] = (VirVal){
                        .sym = ib ? "false" : (mode == VIR_ARITH_MATH_INT ? "0" : vir_fmt(arena, "(_ bv0 %u)", w)),
                        .width = w, .is_signed = sgn, .is_bool = ib, .valid = 1
                    };
                }
            } else if (in->op == MIR_OP_CONST_INT || in->op == MIR_OP_CONST_BOOL) {
                if (in->dst_local >= lc) { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad dst"); return 0; }
                uint32_t w = 0; int s = 0, b = 0;
                vir_scalar_info(fn->locals[in->dst_local].type, &w, &s, &b);
                env[in->dst_local] = (VirVal){
                    .sym = (in->op == MIR_OP_CONST_BOOL || b) ? (in->int_imm ? "true" : "false")
                                                              : vir_const_str_inst(arena, mode, in, w, s),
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
            } else if (in->op == MIR_OP_STORE || in->op == MIR_OP_GLOBAL_STORE) {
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
            } else if (in->op == MIR_OP_SLICE_LEN) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice len"); return 0;
                }
                VirVal sv = env[in->src_path.root_local];
                if (sv.is_slice && sv.slice_len)
                    env[in->dst_local] = (VirVal){ .sym = sv.slice_len, .width = 64, .is_signed = 1, .valid = 1 };
                else if (sv.is_array)
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)sv.array_len),
                                                   .width = 64, .is_signed = 1, .valid = 1 };
                else { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice len target"); return 0; }
            } else if (in->op == MIR_OP_SLICE_SUB) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: unsupported slice sub"); return 0;
                }
                uint32_t src_l = in->src_path.root_local;
                VirVal sv = env[src_l];
                if (!sv.is_slice && !sv.is_array) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: slice sub non-sequence"); return 0;
                }
                const char *arr_s = sv.sym;
                const char *base_len = sv.is_slice ? sv.slice_len
                    : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)sv.array_len);
                if (sv.is_array && sv.is_scalar_arr) arr_s = vir_fmt(arena, "_s%u", seq++);
                const char *lo = NULL, *nl_raw = NULL, *bpred = NULL;
                if (!vir_resolve_slice_sub_bounds(arena, in, env, lc, base_len, &lo, &nl_raw, &bpred, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                const char *bsig = vir_fmt(arena, "sub=%s[%s,len=%s],base=%s", arr_s, lo, nl_raw, base_len);
                add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env, bpred, assume);
                const char *nb_s = vir_fmt(arena, "_s%u", seq++);
                const char *nl_s = vir_fmt(arena, "_s%u", seq++);
                env[in->dst_local] = (VirVal){ .sym = arr_s, .width = sv.width, .is_signed = sv.is_signed,
                                               .is_bool = sv.is_bool, .is_slice = 1, .slice_len = nl_s,
                                               .slice_base = nb_s, .slice_src_local = src_l,
                                               .sub_lo = lo, .valid = 1 };
            } else if (in->op == MIR_OP_SLICE_FILL) {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc ||
                    !env[in->dst_path.root_local].valid || !env[in->dst_path.root_local].is_slice ||
                    !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice fill"); return 0;
                }
                uint32_t dl = in->dst_path.root_local;
                VirVal dsv = env[dl];
                if (!vir_bv_coerce(arena, &env[in->src_path.root_local], dsv.width, dsv.is_bool)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice fill value"); return 0;
                }
                const char *na = vir_fmt(arena, "_s%u", seq++);
                env[dl].sym = na;
                if (dsv.slice_src_local != MIR_NO_LOCAL && dsv.slice_src_local < lc && env[dsv.slice_src_local].valid) {
                    uint32_t bl = dsv.slice_src_local;
                    if (env[bl].is_scalar_arr)
                        for (uint64_t k = 0; k < env[bl].array_len; ++k) env[bl].elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                    env[bl].sym = na;
                }
            } else if (in->op == MIR_OP_SLICE_COPY) {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc ||
                    !env[in->dst_path.root_local].valid || !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice copy"); return 0;
                }
                uint32_t dl = in->dst_path.root_local, sl = in->src_path.root_local;
                VirVal dsv = env[dl], ssv = env[sl];
                if (!dsv.is_slice || (!ssv.is_slice && !ssv.is_array) || dsv.width != ssv.width || dsv.is_bool != ssv.is_bool) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice copy types"); return 0;
                }
                const char *dlen = dsv.slice_len;
                const char *slen = ssv.is_slice ? ssv.slice_len
                    : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)ssv.array_len);
                if (ssv.is_array && ssv.is_scalar_arr) (void)aseq++;
                int fallible_cp = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc);
                if (!fallible_cp) {
                    const char *bsig = vir_fmt(arena, "copy_dst=%s,src=%s", dlen, slen);
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                           vir_fmt(arena, "(= %s %s)", dlen, slen), assume);
                }
                const char *na = vir_fmt(arena, "_s%u", seq++);
                env[dl].sym = na;
                uint32_t bl = (dsv.slice_src_local != MIR_NO_LOCAL && dsv.slice_src_local < lc)
                    ? dsv.slice_src_local
                    : (in->arg_count >= 1 && in->args[0].path.proj_count == 0 && in->args[0].path.root_local < lc
                       ? in->args[0].path.root_local : MIR_NO_LOCAL);
                if (bl != MIR_NO_LOCAL && env[bl].valid) {
                    if (env[bl].is_scalar_arr)
                        for (uint64_t k = 0; k < env[bl].array_len; ++k) env[bl].elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                    env[bl].sym = na;
                }
                if (fallible_cp) {
                    const char *tag = vir_fmt(arena, "_s%u", seq++);
                    env[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1, .is_option = 1,
                                                   .res_ok = dlen, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                }
            } else if (in->op == MIR_OP_SLICE_SORT) {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !env[in->dst_path.root_local].valid || !env[in->dst_path.root_local].is_slice) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice sort"); return 0;
                }
                uint32_t dl = in->dst_path.root_local;
                VirVal dsv = env[dl];
                const char *na = vir_fmt(arena, "_s%u", seq++);
                env[dl].sym = na;
                if (dsv.slice_src_local != MIR_NO_LOCAL && dsv.slice_src_local < lc && env[dsv.slice_src_local].valid) {
                    uint32_t bl = dsv.slice_src_local;
                    if (env[bl].is_scalar_arr)
                        for (uint64_t k = 0; k < env[bl].array_len; ++k) env[bl].elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                    env[bl].sym = na;
                }
            } else if (in->op == MIR_OP_SLICE_COMPARE) {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.proj_count > 0 || in->src2_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc ||
                    !env[in->src_path.root_local].valid || !env[in->src2_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice compare"); return 0;
                }
                VirVal lv = env[in->src_path.root_local], rv = env[in->src2_path.root_local];
                if ((!lv.is_slice && !lv.is_array) || (!rv.is_slice && !rv.is_array) ||
                    lv.width != rv.width || lv.is_bool != rv.is_bool) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice compare types"); return 0;
                }
                if (lv.is_array && lv.is_scalar_arr) (void)aseq++;
                if (rv.is_array && rv.is_scalar_arr) (void)aseq++;
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                               .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
            } else if (in->op == MIR_OP_SLICE_QUERY) {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.proj_count > 0 || in->src2_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc ||
                    !env[in->src_path.root_local].valid || !env[in->src2_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice query"); return 0;
                }
                VirVal sv = env[in->src_path.root_local];
                if ((!sv.is_slice && !sv.is_array) ||
                    !vir_bv_coerce(arena, &env[in->src2_path.root_local], sv.width, sv.is_bool)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice query types"); return 0;
                }
                if (sv.is_array && sv.is_scalar_arr) (void)aseq++;
                if (in->int_imm == MIR_SLICE_CONTAINS) {
                    const char *csym = vir_fmt(arena, "_s%u", seq++);
                    (void)aseq++;
                    env[in->dst_local] = (VirVal){ .sym = csym, .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                } else if (in->int_imm == MIR_SLICE_FIND) {
                    const char *tsym = vir_fmt(arena, "_s%u", seq++);
                    const char *isym = vir_fmt(arena, "_ae%u", aseq++);
                    env[in->dst_local] = (VirVal){ .sym = tsym, .width = 64, .is_signed = 1, .is_option = 1,
                                                   .res_ok = isym, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                } else if (in->int_imm == MIR_SLICE_COUNT_MATCHES) {
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                   .width = 64, .is_signed = 0, .valid = 1 };
                } else {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice query kind"); return 0;
                }
            } else if (in->op == MIR_OP_VEC_EDIT) {
                unsigned kind = (unsigned)in->int_imm & MIR_VEC_EDIT_KIND_MASK;
                unsigned flags = (unsigned)in->int_imm >> MIR_VEC_EDIT_RANGE_SHIFT;
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !env[in->dst_path.root_local].is_vec) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec edit"); return 0;
                }
                uint32_t vl = in->dst_path.root_local;
                VirVal vv = env[vl];
                const char *added = NULL;
                if (kind == MIR_VEC_DRAIN) added = "(_ bv0 64)";
                else if (kind == MIR_VEC_INSERT) {
                    if (!in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc ||
                        !vir_bv_coerce(arena, &env[in->src_path.root_local], vv.width, vv.is_bool)) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec insert"); return 0;
                    }
                    added = "(_ bv1 64)";
                } else if (kind == MIR_VEC_EXTEND || kind == MIR_VEC_SPLICE) {
                    if (!in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec splice src"); return 0;
                    }
                    VirVal ssv = env[in->src_path.root_local];
                    if (!ssv.valid || (!ssv.is_slice && !ssv.is_array) ||
                        ssv.width != vv.width || ssv.is_bool != vv.is_bool) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec splice types"); return 0;
                    }
                    added = ssv.is_slice ? ssv.slice_len
                        : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)ssv.array_len);
                    if (ssv.is_array && ssv.is_scalar_arr) (void)aseq++;
                } else {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec edit kind"); return 0;
                }
                const char *lo = NULL, *hi = NULL, *step_s = NULL, *has_step = NULL;
                const char *new_len_expr = NULL, *bounds = NULL, *fits_cap = NULL;
                if (!vir_resolve_vec_edit_bounds(arena, in, env, lc, vv.slice_len, vv.vec_cap, added,
                                                 kind, flags, &lo, &hi, &step_s, &has_step,
                                                 &new_len_expr, &bounds, &fits_cap)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec edit range"); return 0;
                }
                int fallible = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc);
                if (!fallible) {
                    const char *bsig = vir_fmt(arena, "vec_edit=%s:k%u:f%u", vv.sym, kind, flags);
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                           (kind == MIR_VEC_DRAIN) ? bounds : fits_cap, assume);
                } else if (kind != MIR_VEC_DRAIN) {
                    (void)aseq++;
                }
                const char *na = vir_fmt(arena, "_s%u", seq++);
                const char *nl = vir_fmt(arena, "_s%u", seq++);
                const char *nc = (fallible && kind != MIR_VEC_DRAIN) ? vir_fmt(arena, "_s%u", seq++) : vv.vec_cap;
                if (fallible && kind != MIR_VEC_DRAIN) (void)aseq++;
                env[vl].sym = na; env[vl].slice_len = nl; env[vl].vec_cap = nc;
                if (fallible) {
                    const char *tag = vir_fmt(arena, "_s%u", seq++);
                    env[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1, .is_option = 1,
                                                   .res_ok = new_len_expr, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                }
            } else if (in->op == MIR_OP_VEC_NEW) {
                uint32_t ew = 0; int es = 0, eb = 0;
                if (in->dst_local >= lc || !vir_vec_info(fn->locals[in->dst_local].type, &ew, &es, &eb)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec new"); return 0;
                }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++), .width = ew, .is_signed = es,
                                               .is_bool = eb, .is_slice = 1, .is_vec = 1,
                                               .slice_len = "(_ bv0 64)", .slice_base = "(_ bv0 64)",
                                               .vec_cap = "(_ bv0 64)", .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
            } else if (in->op == MIR_OP_VEC_CAPACITY) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || !env[in->src_path.root_local].is_vec) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec cap"); return 0;
                }
                env[in->dst_local] = (VirVal){ .sym = env[in->src_path.root_local].vec_cap,
                                               .width = 64, .is_signed = 1, .valid = 1 };
            } else if (in->op == MIR_OP_VEC_RESERVE) {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !env[in->dst_path.root_local].is_vec || !in->has_src_path || in->src_path.root_local >= lc ||
                    !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec reserve"); return 0;
                }
                env[in->dst_path.root_local].vec_cap = vir_fmt(arena, "_s%u", seq++);
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    env[in->dst_local] = (VirVal){ .sym = "true", .width = 1, .is_bool = 1, .valid = 1 };
            } else if (in->op == MIR_OP_VEC_PUSH) {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !env[in->dst_path.root_local].is_vec || !in->has_src_path || in->src_path.root_local >= lc ||
                    !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec push"); return 0;
                }
                uint32_t vl = in->dst_path.root_local;
                const char *olen = env[vl].slice_len;
                add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_OVERFLOW, vir_fmt(arena, "vec_push=%s", olen), pc,
                       entry_env, env, vir_fmt(arena, "(bvult %s (_ bv18446744073709551615 64))", olen), assume);
                env[vl].sym = vir_fmt(arena, "_s%u", seq++);
                env[vl].slice_len = vir_fmt(arena, "_s%u", seq++);
                env[vl].vec_cap = vir_fmt(arena, "_s%u", seq++);
            } else if (in->op == MIR_OP_VEC_POP) {
                if (!in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc ||
                    !env[in->src_path.root_local].is_vec) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec pop"); return 0;
                }
                uint32_t vl = in->src_path.root_local;
                const char *olen = env[vl].slice_len;
                add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_SUB, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, vir_fmt(arena, "vec_pop=%s", olen), pc,
                       entry_env, env, vir_fmt(arena, "(bvugt %s (_ bv0 64))", olen), assume);
                const char *nl = vir_fmt(arena, "_s%u", seq++);
                const char *ev = vir_fmt(arena, "_s%u", seq++);
                env[vl].slice_len = nl;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    env[in->dst_local] = (VirVal){ .sym = ev, .width = env[vl].width,
                                                   .is_signed = env[vl].is_signed, .is_bool = env[vl].is_bool, .valid = 1 };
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
                if (lv.is_bool && rv.is_bool) {
                    if (in->op != MIR_OP_WRAP_BINOP ||
                        (in->sub_op != MIR_BIN_AND && in->sub_op != MIR_BIN_OR && in->sub_op != MIR_BIN_XOR)) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad bool binop"); return 0;
                    }
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                   .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                    continue;
                }
                if (lv.is_bool || rv.is_bool) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: mismatched bool binop"); return 0;
                }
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
                    (callee->ensures_ok_expr && callee->ensures_ok_expr[0] && !wkyvir_mir_func_may_fault(callee)))
                    assume |= VIR_ASSUME_CALLEE_ENSURES;
            } else if (in->op == MIR_OP_ENUM_CONSTRUCT) {
                const MirType *dt = (in->dst_local < lc) ? fn->locals[in->dst_local].type : NULL;
                if (in->dst_local >= lc || in->variant_index > 1 || !dt) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad enum construct"); return 0;
                }
                if (dt->kind == MIR_TY_OPTION) {
                    const char *tag_s = (mode == VIR_ARITH_MATH_INT)
                        ? (in->variant_index == 1 ? "1" : "0")
                        : (in->variant_index == 1 ? "(_ bv1 64)" : "(_ bv0 64)");
                    VirVal ov = { .sym = tag_s, .width = 64, .is_signed = 1, .is_option = 1, .valid = 1 };
                    if (in->variant_index == 1) {
                        if (in->arg_count != 1 || in->args[0].path.proj_count > 0 ||
                            in->args[0].path.root_local >= lc || !env[in->args[0].path.root_local].valid) {
                            free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad option some"); return 0;
                        }
                        VirVal pv = env[in->args[0].path.root_local];
                        VirVal *pvc = arena_alloc(arena, sizeof(VirVal)); *pvc = pv;
                        ov.res_ok = pv.sym; ov.ok_w = pv.width; ov.ok_sgn = pv.is_signed; ov.ok_bool = pv.is_bool;
                        ov.ok_val = pvc;
                    } else if (in->arg_count != 0) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad option none"); return 0;
                    }
                    env[in->dst_local] = ov;
                    continue;
                }
                if (in->arg_count != 1 || dt->kind != MIR_TY_RESULT ||
                    in->args[0].path.proj_count > 0 || in->args[0].path.root_local >= lc ||
                    !env[in->args[0].path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad result construct"); return 0;
                }
                VirVal pv = env[in->args[0].path.root_local];
                if (pv.is_result || pv.is_option) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: nested result payload"); return 0;
                }
                const char *tag_s = (mode == VIR_ARITH_MATH_INT)
                    ? (in->variant_index == 1 ? "1" : "0")
                    : (in->variant_index == 1 ? "(_ bv1 64)" : "(_ bv0 64)");
                VirVal rv = { .sym = tag_s, .width = 64, .is_signed = 1, .is_result = 1, .valid = 1 };
                VirVal *pvc = arena_alloc(arena, sizeof(VirVal));
                *pvc = pv;
                if (in->variant_index == 1) {
                    rv.res_ok = pv.sym; rv.ok_w = pv.width; rv.ok_sgn = pv.is_signed; rv.ok_bool = pv.is_bool;
                    rv.ok_val = pvc;
                } else {
                    rv.res_err = pv.sym; rv.err_w = pv.width; rv.err_sgn = pv.is_signed; rv.err_bool = pv.is_bool;
                    rv.err_val = pvc;
                }
                env[in->dst_local] = rv;
            } else if (in->op == MIR_OP_ENUM_TAG) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || !env[in->src_path.root_local].valid ||
                    (!env[in->src_path.root_local].is_result && !env[in->src_path.root_local].is_option)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad enum tag"); return 0;
                }
                env[in->dst_local] = (VirVal){ .sym = env[in->src_path.root_local].sym,
                                               .width = 64, .is_signed = 1, .valid = 1 };
            } else if (in->op == MIR_OP_ENUM_PAYLOAD) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || in->variant_index > 1 ||
                    !env[in->src_path.root_local].valid ||
                    (!env[in->src_path.root_local].is_result && !env[in->src_path.root_local].is_option)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad enum payload"); return 0;
                }
                VirVal sv = env[in->src_path.root_local];
                if (in->variant_index == 1 && sv.ok_val)
                    env[in->dst_local] = *sv.ok_val;
                else if (in->variant_index == 1 && sv.res_ok)
                    env[in->dst_local] = (VirVal){ .sym = sv.res_ok, .width = sv.ok_w,
                                                   .is_signed = sv.ok_sgn, .is_bool = sv.ok_bool, .valid = 1 };
                else if (in->variant_index == 0 && sv.is_result && sv.err_val)
                    env[in->dst_local] = *sv.err_val;
                else if (in->variant_index == 0 && sv.is_result && sv.res_err)
                    env[in->dst_local] = (VirVal){ .sym = sv.res_err, .width = sv.err_w,
                                                   .is_signed = sv.err_sgn, .is_bool = sv.err_bool, .valid = 1 };
                else {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: missing result payload"); return 0;
                }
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
                build_env_subst_res_val(arena, fn, entry_env, 0, rsym, vr,
                                        vr ? &env[t->ret_path.root_local] : NULL, NULL,
                                        post_syms, env, mode, &ev, &evc, &es, &esc);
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
                int is_res_r = (vr && env[t->ret_path.root_local].is_result);
                if (is_res_r && !env[t->ret_path.root_local].res_ok) {
                    /* Guaranteed err(...) return; skip @ensures_ok. */
                } else {
                    const char *rsym = is_res_r ? env[t->ret_path.root_local].res_ok
                                                : (vr ? env[t->ret_path.root_local].sym : NULL);
                    const char *use_pc = is_res_r
                        ? vir_fmt(arena, "(and %s (= %s %s))", pc, env[t->ret_path.root_local].sym,
                                  mode == VIR_ARITH_MATH_INT ? "1" : "(_ bv1 64)")
                        : pc;
                    const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                        post_syms[pi] = NULL;
                        if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                            fn->params[pi].local_id < lc && env[fn->params[pi].local_id].valid)
                            post_syms[pi] = env[fn->params[pi].local_id].sym;
                    }
                    DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                    const VirVal *rval_p = is_res_r ? env[t->ret_path.root_local].ok_val
                                                    : (vr ? &env[t->ret_path.root_local] : NULL);
                    build_env_subst_res_val(arena, fn, entry_env, 0, rsym, vr, rval_p, NULL,
                                            post_syms, env, mode, &ev, &evc, &es, &esc);
                    DxNode *ens_ok = NULL; int esc_err = 0;
                    if (!dx_parse_and_check(arena, mod, fn->ensures_ok_expr, ev, evc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &ens_ok, NULL, &esc_err, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 1u, MIR_OP_NOP, MIR_BIN_ADD,
                           is_res_r ? env[t->ret_path.root_local].ok_w : (vr ? env[t->ret_path.root_local].width : 0),
                           is_res_r ? env[t->ret_path.root_local].ok_sgn : (vr ? env[t->ret_path.root_local].is_signed : 0),
                           t->line, t->col, VIR_OB_ENSURES, vr ? vir_fmt(arena, "ok_ret=%s", rsym) : "ok_ret=void",
                           use_pc, entry_env, env, vir_dx_to_str(arena, ens_ok, es, esc), assume);
                }
            }
            if (has_ret && env[t->ret_path.root_local].is_result &&
                env[t->ret_path.root_local].res_err &&
                fn->ensures_err_expr && fn->ensures_err_expr[0]) {
                VirVal rv = env[t->ret_path.root_local];
                const char *use_pc = vir_fmt(arena, "(and %s (= %s %s))", pc, rv.sym,
                                             mode == VIR_ARITH_MATH_INT ? "0" : "(_ bv0 64)");
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && env[fn->params[pi].local_id].valid)
                        post_syms[pi] = env[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_res_val(arena, fn, entry_env, 0, rv.res_err, 1, rv.err_val,
                                        (fn->ret_type && fn->ret_type->kind == MIR_TY_RESULT) ? fn->ret_type->error : NULL,
                                        post_syms, env, mode, &ev, &evc, &es, &esc);
                DxNode *ens_err = NULL; int esc_err = 0;
                if (!dx_parse_and_check(arena, mod, fn->ensures_err_expr, ev, evc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &ens_err, NULL, &esc_err, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 2u, MIR_OP_NOP, MIR_BIN_ADD,
                       rv.err_w, rv.err_sgn, t->line, t->col, VIR_OB_FAULT_ENSURES,
                       vir_fmt(arena, "err_ret=%s", rv.res_err), use_pc, entry_env, env,
                       vir_dx_to_str(arena, ens_err, es, esc), assume);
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
                int is_res_r = (vr && env[t->ret_path.root_local].is_result);
                const char *rsym = is_res_r ? env[t->ret_path.root_local].res_err
                                            : (vr ? env[t->ret_path.root_local].sym : NULL);
                if (is_res_r && !rsym) vr = 0;
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && env[fn->params[pi].local_id].valid)
                        post_syms[pi] = env[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_res(arena, fn, entry_env, 0, rsym, vr,
                                    (fn->ret_type && fn->ret_type->kind == MIR_TY_RESULT) ? fn->ret_type->error : NULL,
                                    post_syms, env, mode, &ev, &evc, &es, &esc);
                DxNode *ens_err = NULL; int esc_err = 0;
                if (!dx_parse_and_check(arena, mod, fn->ensures_err_expr, ev, evc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &ens_err, NULL, &esc_err, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + fn->param_count, MIR_OP_NOP, MIR_BIN_ADD,
                       is_res_r ? env[t->ret_path.root_local].err_w : (vr ? env[t->ret_path.root_local].width : 0),
                       is_res_r ? env[t->ret_path.root_local].err_sgn : (vr ? env[t->ret_path.root_local].is_signed : 0),
                       t->line, t->col, VIR_OB_FAULT_ENSURES, vr ? vir_fmt(arena, "err_ret=%s", rsym) : "err_ret=void",
                       pc, entry_env, env, vir_dx_to_str(arena, ens_err, es, esc), assume);
            }
        } else if (t->kind == MIR_TERM_BR && t->target < nb) {
            int be_li = wkyvir_find_backedge_loop(loops, lcnt, bi, t->target);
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
                int be_li = wkyvir_find_backedge_loop(loops, lcnt, bi, d);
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

