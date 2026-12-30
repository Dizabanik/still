#include "vir_internal.h"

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
            if (vir_array_info(fn->locals[li].type, &al, &w, &sgn, &ib)) {
                if (mode == VIR_ARITH_MATH_INT) {
                    snprintf(err_buf, err_cap, "vir: array global '%s' requires VIR_ARITH_BV",
                             fn->locals[li].name ? fn->locals[li].name : "?");
                    return 0;
                }
                if (al > VIR_SCALAR_ARR_MAX) uses_arrays = 1;
            } else if (!vir_scalar_info_ex(fn->locals[li].type, &w, &sgn, &ib, &isf) || isf) {
                snprintf(err_buf, err_cap, "vir: non-scalar global '%s' unsupported in VIR",
                         fn->locals[li].name ? fn->locals[li].name : "?");
                return 0;
            }
            continue;
        }
        if (vir_array_info(fn->locals[li].type, &al, &w, &sgn, &ib)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir: fixed array '%s' requires VIR_ARITH_BV (QF_ABV)",
                         fn->locals[li].name ? fn->locals[li].name : "?");
                return 0;
            }
            if (al > VIR_SCALAR_ARR_MAX) uses_arrays = 1;
        } else if (vir_slice_info(fn->locals[li].type, &w, &sgn, &ib) ||
                   vir_vec_info(fn->locals[li].type, &w, &sgn, &ib)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir: slice/vec '%s' requires VIR_ARITH_BV (QF_ABV)",
                         fn->locals[li].name ? fn->locals[li].name : "?");
                return 0;
            }
            uses_arrays = 1;
        } else if (vir_struct_info(mod, fn->locals[li].type, &st)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir: struct '%s' requires VIR_ARITH_BV",
                         fn->locals[li].name ? fn->locals[li].name : "?");
                return 0;
            }
        } else if (vir_res_ty_supported(mod, fn->locals[li].type, mode)) {
            uint32_t rw = 0; int rs = 0, rb = 0; uint64_t ral = 0;
            if (vir_slice_info(fn->locals[li].type->inner, &rw, &rs, &rb) ||
                vir_slice_info(fn->locals[li].type->error, &rw, &rs, &rb) ||
                (vir_array_info(fn->locals[li].type->inner, &ral, &rw, &rs, &rb) && ral > VIR_SCALAR_ARR_MAX) ||
                (vir_array_info(fn->locals[li].type->error, &ral, &rw, &rs, &rb) && ral > VIR_SCALAR_ARR_MAX))
                uses_arrays = 1;
        } else if (vir_opt_ty_supported(mod, fn->locals[li].type, mode)) {
            /* Scalar option<T> (used by find, try_copy_from, try_insert/drain/splice/extend). */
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
    struct { const char *prev_arr, *next_arr, *lo_sym, *hi_sym; int is_full; const char *full_len; } *sp_edges = NULL;
    uint32_t sp_cnt = 0, sp_cap = 0;
    struct { const char *arr_sym, *len_sym, *needle_sym, *res_sym, *pc_sym; int is_contains; int is_find; } *sc_snaps = NULL;
    uint32_t sc_cnt = 0, sc_cap = 0;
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
        if (lid < lc && (vir_slice_info(fn->params[pi].type, &w, &sgn, &ib) ||
                         vir_vec_info(fn->params[pi].type, &w, &sgn, &ib))) {
            int is_v = (fn->params[pi].type->kind == MIR_TY_VEC);
            const char *lsym = vir_fmt(arena, "%s__len", ps);
            const char *csym = is_v ? vir_fmt(arena, "%s__cap", ps) : NULL;
            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ps, vir_arr_sort_str(arena, w, ib)));
            strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", lsym));
            strarr_push(&decls, vir_fmt(arena, "(assert (bvsge %s (_ bv0 64)))", lsym));
            if (is_v) {
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", csym));
                strarr_push(&decls, vir_fmt(arena, "(assert (bvuge %s %s))", csym, lsym));
            }
            entry_vals[lid] = (VirVal){ .sym = ps, .width = w, .is_signed = sgn, .is_bool = ib,
                                        .is_slice = 1, .is_vec = is_v, .slice_len = lsym,
                                        .slice_base = "(_ bv0 64)", .vec_cap = csym,
                                        .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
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
                strarr_push(&decls, vir_fmt(arena, "(assert (and (<= %s %s) (<= %s %s)))",
                                            vir_smt_signed_min(arena, w), ps, ps, vir_smt_signed_max(arena, w)));
            } else {
                strarr_push(&decls, vir_fmt(arena, "(assert (and (<= 0 %s) (<= %s %s)))",
                                            ps, ps, vir_smt_unsigned_max(arena, w)));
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
    for (uint32_t li = 0; li < lc; ++li) {
        if (!fn->locals[li].is_global || entry_vals[li].valid) continue;
        uint32_t w = 0; int sgn = 0, ib = 0, isf = 0; uint64_t al = 0;
        const char *gs = vir_fmt(arena, "g_%u", li);
        if (vir_array_info(fn->locals[li].type, &al, &w, &sgn, &ib)) {
            if (al <= VIR_SCALAR_ARR_MAX) {
                VirVal av = { .sym = gs, .width = w, .is_signed = sgn, .is_bool = ib,
                              .is_array = 1, .is_scalar_arr = 1, .array_len = al, .valid = 1 };
                for (uint64_t k = 0; k < al; ++k) {
                    av.elems[k] = vir_fmt(arena, "%s__el%llu", gs, (unsigned long long)k);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                av.elems[k], vir_sort_str(arena, mode, w, ib)));
                }
                entry_vals[li] = av;
            } else {
                entry_vals[li] = (VirVal){ .sym = gs, .width = w, .is_signed = sgn, .is_bool = ib,
                                           .is_array = 1, .array_len = al, .valid = 1 };
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", gs, vir_arr_sort_str(arena, w, ib)));
            }
        } else if (vir_scalar_info_ex(fn->locals[li].type, &w, &sgn, &ib, &isf)) {
            entry_vals[li] = (VirVal){ .sym = gs, .width = w, .is_signed = sgn, .is_bool = ib, .valid = 1 };
            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", gs, vir_sort_str(arena, mode, w, ib)));
            if (mode == VIR_ARITH_MATH_INT && !ib) {
                if (sgn)
                    strarr_push(&decls, vir_fmt(arena, "(assert (and (<= %s %s) (<= %s %s)))",
                                                vir_smt_signed_min(arena, w), gs, gs, vir_smt_signed_max(arena, w)));
                else
                    strarr_push(&decls, vir_fmt(arena, "(assert (and (<= 0 %s) (<= %s %s)))",
                                                gs, gs, vir_smt_unsigned_max(arena, w)));
            }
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
                        ev.is_array != first.is_array || ev.array_len != first.array_len ||
                        ev.is_slice != first.is_slice || ev.is_vec != first.is_vec ||
                        ev.is_result != first.is_result || ev.is_option != first.is_option) {
                        all_ok = 0; break;
                    }
                    if (strcmp(ev.sym, first.sym) != 0) same = 0;
                    if (first.is_slice && (!ev.slice_len || !first.slice_len || strcmp(ev.slice_len, first.slice_len) != 0 ||
                                           !ev.slice_base || !first.slice_base || strcmp(ev.slice_base, first.slice_base) != 0))
                        same = 0;
                    if (first.is_vec && (!ev.vec_cap || !first.vec_cap || strcmp(ev.vec_cap, first.vec_cap) != 0))
                        same = 0;
                    if ((first.is_result || first.is_option) &&
                        ((ev.res_ok == NULL) != (first.res_ok == NULL) ||
                         (ev.res_ok && first.res_ok && strcmp(ev.res_ok, first.res_ok) != 0) ||
                         (ev.res_err == NULL) != (first.res_err == NULL) ||
                         (ev.res_err && first.res_err && strcmp(ev.res_err, first.res_err) != 0)))
                        same = 0;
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
                } else if (first.is_result || first.is_option) {
                    VirVal mv = first;
                    const char *tname = vir_fmt(arena, "_s%u", seq++);
                    char *tb = NULL; size_t tsz = 0;
                    FILE *tf = open_memstream(&tb, &tsz);
                    fprintf(tf, "(define-fun %s () %s ", tname, vir_sort_str(arena, mode, 64, 0));
                    for (uint32_t e = 0; e + 1 < ec; ++e)
                        fprintf(tf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].sym);
                    fputs(in_edges[bi][ec - 1].vals[li].sym, tf);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', tf);
                    fputc(')', tf);
                    fclose(tf);
                    strarr_push(&decls, arena_strdup(arena, tb));
                    free(tb);
                    mv.sym = tname;
                    const MirType *rty = (li < lc) ? fn->locals[li].type : NULL;
                    uint32_t ow = 0, ew = 0; int osgn = 0, ob = 0, esgn = 0, eb = 0;
                    int has_oty = (rty && (rty->kind == MIR_TY_RESULT || rty->kind == MIR_TY_OPTION) &&
                                   vir_scalar_info_ex(rty->inner, &ow, &osgn, &ob, NULL));
                    int has_ety = (rty && rty->kind == MIR_TY_RESULT && vir_scalar_info_ex(rty->error, &ew, &esgn, &eb, NULL));
                    int any_ok = 0, any_err = 0;
                    for (uint32_t e = 0; e < ec; ++e) {
                        if (in_edges[bi][e].vals[li].res_ok) any_ok = 1;
                        if (in_edges[bi][e].vals[li].res_err) any_err = 1;
                    }
                    if (any_ok && has_oty) {
                        const char *def_ok = ob ? "false" : (mode == VIR_ARITH_MATH_INT ? "0" : vir_fmt(arena, "(_ bv0 %u)", ow));
                        const char *on = vir_fmt(arena, "_ae%u", aseq++);
                        char *obuf = NULL; size_t osz = 0;
                        FILE *of = open_memstream(&obuf, &osz);
                        fprintf(of, "(define-fun %s () %s ", on, vir_sort_str(arena, mode, ow, ob));
                        for (uint32_t e = 0; e + 1 < ec; ++e) {
                            const char *ak = in_edges[bi][e].vals[li].res_ok;
                            fprintf(of, "(ite %s %s ", in_edges[bi][e].pc, ak ? ak : def_ok);
                        }
                        const char *lk = in_edges[bi][ec - 1].vals[li].res_ok;
                        fputs(lk ? lk : def_ok, of);
                        for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', of);
                        fputc(')', of);
                        fclose(of);
                        strarr_push(&decls, arena_strdup(arena, obuf));
                        free(obuf);
                        mv.res_ok = on; mv.ok_w = ow; mv.ok_sgn = osgn; mv.ok_bool = ob;
                    } else mv.res_ok = NULL;
                    if (any_err && has_ety) {
                        const char *def_er = eb ? "false" : (mode == VIR_ARITH_MATH_INT ? "0" : vir_fmt(arena, "(_ bv0 %u)", ew));
                        const char *en = vir_fmt(arena, "_ae%u", aseq++);
                        char *ebuf = NULL; size_t esz = 0;
                        FILE *ef = open_memstream(&ebuf, &esz);
                        fprintf(ef, "(define-fun %s () %s ", en, vir_sort_str(arena, mode, ew, eb));
                        for (uint32_t e = 0; e + 1 < ec; ++e) {
                            const char *ak = in_edges[bi][e].vals[li].res_err;
                            fprintf(ef, "(ite %s %s ", in_edges[bi][e].pc, ak ? ak : def_er);
                        }
                        const char *lk = in_edges[bi][ec - 1].vals[li].res_err;
                        fputs(lk ? lk : def_er, ef);
                        for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', ef);
                        fputc(')', ef);
                        fclose(ef);
                        strarr_push(&decls, arena_strdup(arena, ebuf));
                        free(ebuf);
                        mv.res_err = en; mv.err_w = ew; mv.err_sgn = esgn; mv.err_bool = eb;
                    } else mv.res_err = NULL;
                    vals[li] = mv;
                } else if (first.is_slice) {
                    VirVal mv = first;
                    const char *mn = vir_fmt(arena, "_s%u", seq++);
                    const char *ml = vir_fmt(arena, "_ae%u", aseq++);
                    const char *mb = vir_fmt(arena, "_ae%u", aseq++);
                    char *buf = NULL; size_t sz = 0; FILE *mf = open_memstream(&buf, &sz);
                    fprintf(mf, "(define-fun %s () %s ", mn, vir_arr_sort_str(arena, first.width, first.is_bool));
                    for (uint32_t e = 0; e + 1 < ec; ++e) fprintf(mf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].sym);
                    fputs(in_edges[bi][ec - 1].vals[li].sym, mf);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', mf);
                    fputc(')', mf); fclose(mf); strarr_push(&decls, arena_strdup(arena, buf)); free(buf);
                    buf = NULL; sz = 0; mf = open_memstream(&buf, &sz);
                    fprintf(mf, "(define-fun %s () (_ BitVec 64) ", ml);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fprintf(mf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].slice_len);
                    fputs(in_edges[bi][ec - 1].vals[li].slice_len, mf);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', mf);
                    fputc(')', mf); fclose(mf); strarr_push(&decls, arena_strdup(arena, buf)); free(buf);
                    buf = NULL; sz = 0; mf = open_memstream(&buf, &sz);
                    fprintf(mf, "(define-fun %s () (_ BitVec 64) ", mb);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fprintf(mf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].slice_base);
                    fputs(in_edges[bi][ec - 1].vals[li].slice_base, mf);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', mf);
                    fputc(')', mf); fclose(mf); strarr_push(&decls, arena_strdup(arena, buf)); free(buf);
                    mv.sym = mn; mv.slice_len = ml; mv.slice_base = mb;
                    uint32_t ssrc = first.slice_src_local;
                    for (uint32_t e = 1; e < ec; ++e)
                        if (in_edges[bi][e].vals[li].slice_src_local != ssrc) { ssrc = MIR_NO_LOCAL; break; }
                    mv.slice_src_local = ssrc;
                    if (first.is_vec) {
                        const char *mc = vir_fmt(arena, "_ae%u", aseq++);
                        buf = NULL; sz = 0; mf = open_memstream(&buf, &sz);
                        fprintf(mf, "(define-fun %s () (_ BitVec 64) ", mc);
                        for (uint32_t e = 0; e + 1 < ec; ++e) fprintf(mf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].vec_cap);
                        fputs(in_edges[bi][ec - 1].vals[li].vec_cap, mf);
                        for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', mf);
                        fputc(')', mf); fclose(mf); strarr_push(&decls, arena_strdup(arena, buf)); free(buf);
                        mv.vec_cap = mc;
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
                        strarr_push(&decls, vir_fmt(arena, "(assert (and (<= %s %s) (<= %s %s)))",
                                                    vir_smt_signed_min(arena, w), hv, hv, vir_smt_signed_max(arena, w)));
                    } else {
                        strarr_push(&decls, vir_fmt(arena, "(assert (and (<= 0 %s) (<= %s %s)))",
                                                    hv, hv, vir_smt_unsigned_max(arena, w)));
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
                if (in->dst_local >= lc || al >= lc || !vals[al].valid || (!vals[al].is_array && !vals[al].is_slice)) goto unsupp;
                const char *idx64 = NULL;
                if (!vir_proj_idx64(arena, &in->src_path.projs[0].index_expr, lc, vals, &idx64)) goto unsupp;
                if (vals[al].is_slice) {
                    const char *bsig = vir_fmt(arena, "slice=%s[%s],idx=%s", vals[al].sym, vals[al].slice_len, idx64);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals,
                           vir_fmt(arena, "(bvult %s %s)", idx64, vals[al].slice_len), pc_assume);
                    const char *rs = vir_fmt(arena, "_s%u", seq++);
                    const char *eff = (vals[al].slice_base && strcmp(vals[al].slice_base, "(_ bv0 64)") != 0)
                        ? vir_fmt(arena, "(bvadd %s %s)", vals[al].slice_base, idx64) : idx64;
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (select %s %s))",
                                                rs, vir_sort_str(arena, mode, vals[al].width, vals[al].is_bool),
                                                vals[al].sym, eff));
                    vals[in->dst_local] = (VirVal){ .sym = rs, .width = vals[al].width,
                                                    .is_signed = vals[al].is_signed, .is_bool = vals[al].is_bool, .valid = 1 };
                    continue;
                }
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
                if (al >= lc || !vals[al].valid || (!vals[al].is_array && !vals[al].is_slice) ||
                    !in->has_src_path || in->src_path.root_local >= lc || !vals[in->src_path.root_local].valid)
                    goto unsupp;
                const char *idx64 = NULL;
                if (!vir_proj_idx64(arena, &in->dst_path.projs[0].index_expr, lc, vals, &idx64)) goto unsupp;
                if (vals[al].is_slice) {
                    const char *bsig = vir_fmt(arena, "slice=%s[%s],idx=%s", vals[al].sym, vals[al].slice_len, idx64);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals,
                           vir_fmt(arena, "(bvult %s %s)", idx64, vals[al].slice_len), pc_assume);
                    const char *ns = vir_fmt(arena, "_s%u", seq++);
                    const char *eff = (vals[al].slice_base && strcmp(vals[al].slice_base, "(_ bv0 64)") != 0)
                        ? vir_fmt(arena, "(bvadd %s %s)", vals[al].slice_base, idx64) : idx64;
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (store %s %s %s))",
                                                ns, vir_arr_sort_str(arena, vals[al].width, vals[al].is_bool),
                                                vals[al].sym, eff, vals[in->src_path.root_local].sym));
                    vals[al].sym = ns;
                    continue;
                }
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
                              : vir_const_str_inst(arena, mode, in, w, sgn),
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

            case MIR_OP_CONST_NULL: {
                const MirStruct *nst = NULL;
                if (in->dst_local >= lc) goto unsupp;
                if (vir_struct_info(mod, fn->locals[in->dst_local].type, &nst)) {
                    VirVal sv = { .sym = vir_fmt(arena, "_s%u", seq++), .is_struct = 1, .st = nst, .valid = 1 };
                    for (uint32_t fi = 0; fi < nst->field_count; ++fi) {
                        uint32_t fw = 0; int fib = 0;
                        vir_scalar_info_ex(nst->fields[fi].type, &fw, NULL, &fib, NULL);
                        sv.elems[fi] = fib ? "false"
                            : (mode == VIR_ARITH_MATH_INT ? "0" : vir_fmt(arena, "(_ bv0 %u)", fw));
                    }
                    vals[in->dst_local] = sv;
                } else {
                    uint32_t w = 0; int sgn = 0, ib = 0;
                    if (!vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &sgn, &ib, NULL)) goto unsupp;
                    vals[in->dst_local] = (VirVal){
                        .sym = ib ? "false" : (mode == VIR_ARITH_MATH_INT ? "0" : vir_fmt(arena, "(_ bv0 %u)", w)),
                        .width = w, .is_signed = sgn, .is_bool = ib, .valid = 1
                    };
                }
                break;
            }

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

            case MIR_OP_GLOBAL_STORE:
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

            case MIR_OP_SLICE_LEN:
                if (in->dst_local < lc && in->has_src_path && in->src_path.proj_count == 0 &&
                    in->src_path.root_local < lc && vals[in->src_path.root_local].valid) {
                    VirVal sv = vals[in->src_path.root_local];
                    if (sv.is_slice && sv.slice_len)
                        vals[in->dst_local] = (VirVal){ .sym = sv.slice_len, .width = 64, .is_signed = 1, .valid = 1 };
                    else if (sv.is_array)
                        vals[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)sv.array_len),
                                                        .width = 64, .is_signed = 1, .valid = 1 };
                    else goto unsupp;
                } else goto unsupp;
                break;

            case MIR_OP_SLICE_SUB: {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || !vals[in->src_path.root_local].valid)
                    goto unsupp;
                uint32_t src_l = in->src_path.root_local;
                VirVal sv = vals[src_l];
                if (!sv.is_slice && !sv.is_array) goto unsupp;
                const char *arr_s = sv.sym;
                const char *base_len = sv.is_slice ? sv.slice_len
                    : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)sv.array_len);
                const char *base_off = sv.is_slice && sv.slice_base ? sv.slice_base : "(_ bv0 64)";
                if (sv.is_array && sv.is_scalar_arr) {
                    const char *base_a = vir_fmt(arena, "_ae%u", aseq++);
                    arr_s = vir_fmt(arena, "_s%u", seq++);
                    const char *z = sv.is_bool ? "false" : vir_fmt(arena, "(_ bv0 %u)", sv.width);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", base_a, vir_arr_sort_str(arena, sv.width, sv.is_bool)));
                    char *ab = NULL; size_t asz = 0;
                    FILE *af = open_memstream(&ab, &asz);
                    fprintf(af, "(define-fun %s () %s ", arr_s, vir_arr_sort_str(arena, sv.width, sv.is_bool));
                    for (uint64_t k = 0; k < sv.array_len; ++k) fputs("(store ", af);
                    fputs(base_a, af);
                    for (uint64_t k = 0; k < sv.array_len; ++k)
                        fprintf(af, " (_ bv%llu 64) %s)", (unsigned long long)k,
                                sv.elems[k] ? sv.elems[k] : z);
                    fputc(')', af);
                    fclose(af);
                    strarr_push(&decls, arena_strdup(arena, ab));
                    free(ab);
                    uses_arrays = 1;
                }
                const char *lo = NULL, *nl_raw = NULL, *bpred = NULL;
                if (!vir_resolve_slice_sub_bounds(arena, in, vals, lc, base_len,
                                                  &lo, &nl_raw, &bpred, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                const char *bsig = vir_fmt(arena, "sub=%s[%s,len=%s],base=%s", arr_s, lo, nl_raw, base_len);
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals, bpred, pc_assume);
                const char *nb_s = vir_fmt(arena, "_s%u", seq++);
                const char *nl_s = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (bvadd %s %s))",
                                            nb_s, base_off, lo));
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) %s)", nl_s, nl_raw));
                int is_full = (!strcmp(base_off, "(_ bv0 64)") && !strcmp(lo, "(_ bv0 64)") && !strcmp(nl_raw, base_len));
                vals[in->dst_local] = (VirVal){ .sym = arr_s, .width = sv.width, .is_signed = sv.is_signed,
                                                .is_bool = sv.is_bool, .is_slice = 1, .slice_len = nl_s,
                                                .slice_base = nb_s, .slice_src_local = src_l,
                                                .sub_lo = lo, .is_full_sub = is_full, .valid = 1 };
                break;
            }

            case MIR_OP_SLICE_FILL: {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc ||
                    !vals[in->dst_path.root_local].valid || !vals[in->src_path.root_local].valid)
                    goto unsupp;
                uint32_t dl = in->dst_path.root_local;
                VirVal dsv = vals[dl];
                if (!dsv.is_slice) goto unsupp;
                const char *vs = vir_bv_coerce(arena, &vals[in->src_path.root_local], dsv.width, dsv.is_bool);
                if (!vs) goto unsupp;
                const char *f_lo = dsv.slice_base ? dsv.slice_base : "(_ bv0 64)";
                const char *f_hi = !strcmp(f_lo, "(_ bv0 64)")
                    ? dsv.slice_len : vir_fmt(arena, "(bvadd %s %s)", f_lo, dsv.slice_len);
                const char *na = vir_fmt(arena, "_s%u", seq++);
                const char *asort = vir_arr_sort_str(arena, dsv.width, dsv.is_bool);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", na, asort));
                strarr_push(&decls, vir_fmt(arena,
                    "(assert (=> %s (forall ((_vk (_ BitVec 64))) (= (select %s _vk) "
                    "(ite (and (bvule %s _vk) (bvult _vk %s)) %s (select %s _vk))))))",
                    pc, na, f_lo, f_hi, vs, dsv.sym));
                uses_arrays = 1;
                vals[dl].sym = na;
                if (dsv.slice_src_local != MIR_NO_LOCAL && dsv.slice_src_local < lc &&
                    vals[dsv.slice_src_local].valid) {
                    uint32_t bl = dsv.slice_src_local;
                    if (vals[bl].is_scalar_arr) {
                        for (uint64_t k = 0; k < vals[bl].array_len; ++k) {
                            const char *en = vir_fmt(arena, "_ae%u", aseq++);
                            const char *ok_e = vals[bl].elems[k] ? vals[bl].elems[k] : vs;
                            strarr_push(&decls, vir_fmt(arena,
                                "(define-fun %s () %s (ite (and (bvule %s (_ bv%llu 64)) (bvult (_ bv%llu 64) %s)) %s %s))",
                                en, vir_sort_str(arena, mode, vals[bl].width, vals[bl].is_bool),
                                f_lo, (unsigned long long)k, (unsigned long long)k, f_hi, vs, ok_e));
                            vals[bl].elems[k] = en;
                        }
                    }
                    vals[bl].sym = na;
                }
                break;
            }

            case MIR_OP_SLICE_COPY: {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc ||
                    !vals[in->dst_path.root_local].valid || !vals[in->src_path.root_local].valid)
                    goto unsupp;
                uint32_t dl = in->dst_path.root_local, sl = in->src_path.root_local;
                VirVal dsv = vals[dl], ssv = vals[sl];
                if (!dsv.is_slice || (!ssv.is_slice && !ssv.is_array)) goto unsupp;
                if (dsv.width != ssv.width || dsv.is_bool != ssv.is_bool) goto unsupp;
                const char *dlen = dsv.slice_len;
                const char *slen = ssv.is_slice ? ssv.slice_len
                    : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)ssv.array_len);
                const char *sbase = ssv.is_slice && ssv.slice_base ? ssv.slice_base : "(_ bv0 64)";
                const char *src_arr = ssv.sym;
                if (ssv.is_array && ssv.is_scalar_arr) {
                    const char *base_a = vir_fmt(arena, "_ae%u", aseq++);
                    src_arr = vir_fmt(arena, "_ae%u", aseq++);
                    const char *z = ssv.is_bool ? "false" : vir_fmt(arena, "(_ bv0 %u)", ssv.width);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", base_a, vir_arr_sort_str(arena, ssv.width, ssv.is_bool)));
                    char *ab = NULL; size_t asz = 0;
                    FILE *af = open_memstream(&ab, &asz);
                    fprintf(af, "(define-fun %s () %s ", src_arr, vir_arr_sort_str(arena, ssv.width, ssv.is_bool));
                    for (uint64_t k = 0; k < ssv.array_len; ++k) fputs("(store ", af);
                    fputs(base_a, af);
                    for (uint64_t k = 0; k < ssv.array_len; ++k)
                        fprintf(af, " (_ bv%llu 64) %s)", (unsigned long long)k,
                                ssv.elems[k] ? ssv.elems[k] : z);
                    fputc(')', af);
                    fclose(af);
                    strarr_push(&decls, arena_strdup(arena, ab));
                    free(ab);
                }
                int fallible_cp = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc);
                const char *eq_len = vir_fmt(arena, "(= %s %s)", dlen, slen);
                if (!fallible_cp) {
                    const char *bsig = vir_fmt(arena, "copy_dst=%s,src=%s", dlen, slen);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals, eq_len, pc_assume);
                }
                const char *f_lo = dsv.slice_base ? dsv.slice_base : "(_ bv0 64)";
                const char *f_hi = !strcmp(f_lo, "(_ bv0 64)")
                    ? dlen : vir_fmt(arena, "(bvadd %s %s)", f_lo, dlen);
                const char *na = vir_fmt(arena, "_s%u", seq++);
                const char *asort = vir_arr_sort_str(arena, dsv.width, dsv.is_bool);
                const char *cond_cp = fallible_cp
                    ? vir_fmt(arena, "(and %s (and (bvule %s _vk) (bvult _vk %s)))", eq_len, f_lo, f_hi)
                    : vir_fmt(arena, "(and (bvule %s _vk) (bvult _vk %s))", f_lo, f_hi);
                const char *sk = vir_fmt(arena, "(bvadd %s (bvsub _vk %s))", sbase, f_lo);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", na, asort));
                strarr_push(&decls, vir_fmt(arena,
                    "(assert (=> %s (forall ((_vk (_ BitVec 64))) (= (select %s _vk) (ite %s (select %s %s) (select %s _vk))))))",
                    pc, na, cond_cp, src_arr, sk, dsv.sym));
                uses_arrays = 1;
                vals[dl].sym = na;
                uint32_t bl = (dsv.slice_src_local != MIR_NO_LOCAL && dsv.slice_src_local < lc)
                    ? dsv.slice_src_local
                    : (in->arg_count >= 1 && in->args[0].path.proj_count == 0 && in->args[0].path.root_local < lc
                       ? in->args[0].path.root_local : MIR_NO_LOCAL);
                if (bl != MIR_NO_LOCAL && vals[bl].valid) {
                    if (vals[bl].is_scalar_arr) {
                        for (uint64_t k = 0; k < vals[bl].array_len; ++k) {
                            const char *en = vir_fmt(arena, "_ae%u", aseq++);
                            const char *ek_s = vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)k);
                            const char *old_e = vals[bl].elems[k] ? vals[bl].elems[k]
                                : vir_fmt(arena, "(select %s %s)", dsv.sym, ek_s);
                            const char *ck = fallible_cp
                                ? vir_fmt(arena, "(and %s (and (bvule %s %s) (bvult %s %s)))", eq_len, f_lo, ek_s, ek_s, f_hi)
                                : vir_fmt(arena, "(and (bvule %s %s) (bvult %s %s))", f_lo, ek_s, ek_s, f_hi);
                            const char *srk = vir_fmt(arena, "(bvadd %s (bvsub %s %s))", sbase, ek_s, f_lo);
                            strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (ite %s (select %s %s) %s))",
                                                        en, vir_sort_str(arena, mode, vals[bl].width, vals[bl].is_bool),
                                                        ck, src_arr, srk, old_e));
                            vals[bl].elems[k] = en;
                        }
                    }
                    vals[bl].sym = na;
                }
                if (fallible_cp) {
                    const char *tag = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite %s (_ bv1 64) (_ bv0 64)))",
                                                tag, eq_len));
                    vals[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1, .is_option = 1,
                                                    .res_ok = dlen, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                }
                break;
            }

            case MIR_OP_SLICE_SORT: {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !vals[in->dst_path.root_local].valid)
                    goto unsupp;
                uint32_t dl = in->dst_path.root_local;
                VirVal dsv = vals[dl];
                if (!dsv.is_slice) goto unsupp;
                const char *f_lo = dsv.slice_base ? dsv.slice_base : "(_ bv0 64)";
                const char *f_hi = !strcmp(f_lo, "(_ bv0 64)")
                    ? dsv.slice_len : vir_fmt(arena, "(bvadd %s %s)", f_lo, dsv.slice_len);
                const char *na = vir_fmt(arena, "_s%u", seq++);
                const char *asort = vir_arr_sort_str(arena, dsv.width, dsv.is_bool);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", na, asort));
                strarr_push(&decls, vir_fmt(arena,
                    "(assert (=> %s (forall ((_vk (_ BitVec 64))) (=> (or (bvult _vk %s) (bvuge _vk %s)) (= (select %s _vk) (select %s _vk))))))",
                    pc, f_lo, f_hi, na, dsv.sym));
                if (dsv.is_bool) {
                    strarr_push(&decls, vir_fmt(arena,
                        "(assert (=> %s (forall ((_vk (_ BitVec 64))) (=> (and (bvule %s _vk) (bvult (bvadd _vk (_ bv1 64)) %s) (bvult _vk %s)) (=> (select %s _vk) (select %s (bvadd _vk (_ bv1 64))))))))",
                        pc, f_lo, f_hi, f_hi, na, na));
                } else {
                    strarr_push(&decls, vir_fmt(arena,
                        "(assert (=> %s (forall ((_vk (_ BitVec 64))) (=> (and (bvule %s _vk) (bvult (bvadd _vk (_ bv1 64)) %s) (bvult _vk %s)) (%s (select %s _vk) (select %s (bvadd _vk (_ bv1 64))))))))",
                        pc, f_lo, f_hi, f_hi, dsv.is_signed ? "bvsle" : "bvule", na, na));
                }
                if (sp_cnt == sp_cap) {
                    sp_cap = sp_cap ? sp_cap * 2u : 8u;
                    void *np = arena_alloc(arena, sizeof(*sp_edges) * sp_cap);
                    if (sp_cnt) memcpy(np, sp_edges, sizeof(*sp_edges) * sp_cnt);
                    sp_edges = np;
                }
                sp_edges[sp_cnt].prev_arr = dsv.sym;
                sp_edges[sp_cnt].next_arr = na;
                sp_edges[sp_cnt].lo_sym = f_lo;
                sp_edges[sp_cnt].hi_sym = f_hi;
                sp_edges[sp_cnt].is_full = dsv.is_full_sub;
                sp_edges[sp_cnt].full_len = (dsv.is_full_sub && dsv.slice_src_local != MIR_NO_LOCAL &&
                                             dsv.slice_src_local < lc && vals[dsv.slice_src_local].is_slice)
                    ? vals[dsv.slice_src_local].slice_len
                    : (dsv.is_full_sub && dsv.slice_src_local != MIR_NO_LOCAL &&
                       dsv.slice_src_local < lc && vals[dsv.slice_src_local].is_array
                       ? vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)vals[dsv.slice_src_local].array_len)
                       : dsv.slice_len);
                sp_cnt++;
                uses_arrays = 1;
                vals[dl].sym = na;
                if (dsv.slice_src_local != MIR_NO_LOCAL && dsv.slice_src_local < lc &&
                    vals[dsv.slice_src_local].valid) {
                    uint32_t bl = dsv.slice_src_local;
                    if (vals[bl].is_scalar_arr) {
                        for (uint64_t k = 0; k < vals[bl].array_len; ++k) {
                            const char *en = vir_fmt(arena, "_ae%u", aseq++);
                            strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (select %s (_ bv%llu 64)))",
                                                        en, vir_sort_str(arena, mode, vals[bl].width, vals[bl].is_bool),
                                                        na, (unsigned long long)k));
                            vals[bl].elems[k] = en;
                        }
                    }
                    vals[bl].sym = na;
                }
                break;
            }

            case MIR_OP_SLICE_COMPARE: {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.proj_count > 0 || in->src2_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc)
                    goto unsupp;
                VirVal lv = vals[in->src_path.root_local], rv = vals[in->src2_path.root_local];
                if (!lv.valid || !rv.valid || (!lv.is_slice && !lv.is_array) || (!rv.is_slice && !rv.is_array))
                    goto unsupp;
                if (lv.width != rv.width || lv.is_bool != rv.is_bool) goto unsupp;
                const char *ll = lv.is_slice ? lv.slice_len : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)lv.array_len);
                const char *rl = rv.is_slice ? rv.slice_len : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)rv.array_len);
                const char *lb = lv.is_slice && lv.slice_base ? lv.slice_base : "(_ bv0 64)";
                const char *rb = rv.is_slice && rv.slice_base ? rv.slice_base : "(_ bv0 64)";
                const char *la = lv.sym, *ra = rv.sym;
                if (lv.is_array && lv.is_scalar_arr) {
                    const char *base_a = vir_fmt(arena, "_ae%u", aseq++);
                    la = vir_fmt(arena, "_ae%u", aseq++);
                    const char *z = lv.is_bool ? "false" : vir_fmt(arena, "(_ bv0 %u)", lv.width);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", base_a, vir_arr_sort_str(arena, lv.width, lv.is_bool)));
                    char *ab = NULL; size_t asz = 0; FILE *af = open_memstream(&ab, &asz);
                    fprintf(af, "(define-fun %s () %s ", la, vir_arr_sort_str(arena, lv.width, lv.is_bool));
                    for (uint64_t k = 0; k < lv.array_len; ++k) fputs("(store ", af);
                    fputs(base_a, af);
                    for (uint64_t k = 0; k < lv.array_len; ++k)
                        fprintf(af, " (_ bv%llu 64) %s)", (unsigned long long)k, lv.elems[k] ? lv.elems[k] : z);
                    fputc(')', af); fclose(af); strarr_push(&decls, arena_strdup(arena, ab)); free(ab);
                }
                if (rv.is_array && rv.is_scalar_arr) {
                    const char *base_a = vir_fmt(arena, "_ae%u", aseq++);
                    ra = vir_fmt(arena, "_ae%u", aseq++);
                    const char *z = rv.is_bool ? "false" : vir_fmt(arena, "(_ bv0 %u)", rv.width);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", base_a, vir_arr_sort_str(arena, rv.width, rv.is_bool)));
                    char *ab = NULL; size_t asz = 0; FILE *af = open_memstream(&ab, &asz);
                    fprintf(af, "(define-fun %s () %s ", ra, vir_arr_sort_str(arena, rv.width, rv.is_bool));
                    for (uint64_t k = 0; k < rv.array_len; ++k) fputs("(store ", af);
                    fputs(base_a, af);
                    for (uint64_t k = 0; k < rv.array_len; ++k)
                        fprintf(af, " (_ bv%llu 64) %s)", (unsigned long long)k, rv.elems[k] ? rv.elems[k] : z);
                    fputc(')', af); fclose(af); strarr_push(&decls, arena_strdup(arena, ab)); free(ab);
                }
                const char *ak = !strcmp(lb, "(_ bv0 64)") ? "_vk" : vir_fmt(arena, "(bvadd %s _vk)", lb);
                const char *bk = !strcmp(rb, "(_ bv0 64)") ? "_vk" : vir_fmt(arena, "(bvadd %s _vk)", rb);
                const char *eq_pred = vir_fmt(arena, "(and (= %s %s) (forall ((_vk (_ BitVec 64))) (=> (bvult _vk %s) (= (select %s %s) (select %s %s)))))",
                                              ll, rl, ll, la, ak, ra, bk);
                const char *csym = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s Bool)", csym));
                if (in->int_imm != 0 || in->sub_op == MIR_CMP_EQ) {
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s (= %s %s)))", pc, csym, eq_pred));
                } else if (in->sub_op == MIR_CMP_NE) {
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s (= %s (not %s))))", pc, csym, eq_pred));
                } else {
                    int rev = (in->sub_op == MIR_CMP_GT || in->sub_op == MIR_CMP_GE);
                    int inc = (in->sub_op == MIR_CMP_LE || in->sub_op == MIR_CMP_GE);
                    const char *x_a = rev ? ra : la, *x_b = rev ? rb : lb, *x_l = rev ? rl : ll;
                    const char *y_a = rev ? la : ra, *y_b = rev ? lb : rb, *y_l = rev ? ll : rl;
                    const char *xp = !strcmp(x_b, "(_ bv0 64)") ? "_vp" : vir_fmt(arena, "(bvadd %s _vp)", x_b);
                    const char *yp = !strcmp(y_b, "(_ bv0 64)") ? "_vp" : vir_fmt(arena, "(bvadd %s _vp)", y_b);
                    const char *xk = !strcmp(x_b, "(_ bv0 64)") ? "_vk" : vir_fmt(arena, "(bvadd %s _vk)", x_b);
                    const char *yk = !strcmp(y_b, "(_ bv0 64)") ? "_vk" : vir_fmt(arena, "(bvadd %s _vk)", y_b);
                    const char *el_lt = lv.is_bool
                        ? vir_fmt(arena, "(and (not (select %s %s)) (select %s %s))", x_a, xp, y_a, yp)
                        : vir_fmt(arena, "(%s (select %s %s) (select %s %s))", lv.is_signed ? "bvslt" : "bvult", x_a, xp, y_a, yp);
                    const char *lt_pred = vir_fmt(arena,
                        "(exists ((_vp (_ BitVec 64))) (and (bvule _vp %s) (bvule _vp %s) "
                        "(forall ((_vk (_ BitVec 64))) (=> (bvult _vk _vp) (= (select %s %s) (select %s %s)))) "
                        "(or (and (= _vp %s) (bvult _vp %s)) (and (bvult _vp %s) (bvult _vp %s) %s))))",
                        x_l, y_l, x_a, xk, y_a, yk, x_l, y_l, x_l, y_l, el_lt);
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s (= %s %s)))",
                                                pc, csym, inc ? vir_fmt(arena, "(or %s %s)", lt_pred, eq_pred) : lt_pred));
                }
                uses_arrays = 1;
                vals[in->dst_local] = (VirVal){ .sym = csym, .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                break;
            }

            case MIR_OP_SLICE_QUERY: {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.proj_count > 0 || in->src2_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc)
                    goto unsupp;
                VirVal sv = vals[in->src_path.root_local];
                if (!sv.valid || (!sv.is_slice && !sv.is_array) || !vals[in->src2_path.root_local].valid)
                    goto unsupp;
                const char *needle = vir_bv_coerce(arena, &vals[in->src2_path.root_local], sv.width, sv.is_bool);
                if (!needle) goto unsupp;
                const char *slen = sv.is_slice ? sv.slice_len : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)sv.array_len);
                const char *b0 = sv.is_slice && sv.slice_base ? sv.slice_base : "(_ bv0 64)";
                const char *arr = sv.sym;
                if (sv.is_array && sv.is_scalar_arr) {
                    const char *base_a = vir_fmt(arena, "_ae%u", aseq++);
                    arr = vir_fmt(arena, "_ae%u", aseq++);
                    const char *z = sv.is_bool ? "false" : vir_fmt(arena, "(_ bv0 %u)", sv.width);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", base_a, vir_arr_sort_str(arena, sv.width, sv.is_bool)));
                    char *ab = NULL; size_t asz = 0; FILE *af = open_memstream(&ab, &asz);
                    fprintf(af, "(define-fun %s () %s ", arr, vir_arr_sort_str(arena, sv.width, sv.is_bool));
                    for (uint64_t k = 0; k < sv.array_len; ++k) fputs("(store ", af);
                    fputs(base_a, af);
                    for (uint64_t k = 0; k < sv.array_len; ++k)
                        fprintf(af, " (_ bv%llu 64) %s)", (unsigned long long)k, sv.elems[k] ? sv.elems[k] : z);
                    fputc(')', af); fclose(af); strarr_push(&decls, arena_strdup(arena, ab)); free(ab);
                }
                const char *ak = !strcmp(b0, "(_ bv0 64)") ? "_vk" : vir_fmt(arena, "(bvadd %s _vk)", b0);
                const char *f_hi = !strcmp(b0, "(_ bv0 64)") ? slen : vir_fmt(arena, "(bvadd %s %s)", b0, slen);
                uses_arrays = 1;
                if (in->int_imm == MIR_SLICE_CONTAINS) {
                    const char *csym = vir_fmt(arena, "_s%u", seq++);
                    const char *wsym = vir_fmt(arena, "_ae%u", aseq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s Bool)", csym));
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", wsym));
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> (and %s %s) (and (bvult %s %s) (= (select %s %s) %s))))",
                                                pc, csym, wsym, slen, arr,
                                                !strcmp(b0, "(_ bv0 64)") ? wsym : vir_fmt(arena, "(bvadd %s %s)", b0, wsym),
                                                needle));
                    strarr_push(&decls, vir_fmt(arena, "(assert (forall ((_vk (_ BitVec 64))) (=> (and %s (not %s) (bvult _vk %s)) (not (= (select %s %s) %s)))))",
                                                pc, csym, slen, arr, ak, needle));
                    const char *cur_a = arr;
                    for (uint32_t d = 0; d < 16 && cur_a; ++d) {
                        for (uint32_t si = 0; si < sc_cnt; ++si) {
                            if (sc_snaps[si].is_contains && !strcmp(sc_snaps[si].arr_sym, cur_a) &&
                                !strcmp(sc_snaps[si].len_sym, slen) && !strcmp(sc_snaps[si].needle_sym, needle))
                                strarr_push(&decls, vir_fmt(arena, "(assert (=> (and %s %s) (= %s %s)))",
                                                            pc, sc_snaps[si].pc_sym, csym, sc_snaps[si].res_sym));
                        }
                        const char *prev_a = NULL;
                        for (uint32_t pi = 0; pi < sp_cnt; ++pi) {
                            if (!strcmp(sp_edges[pi].next_arr, cur_a) &&
                                ((!strcmp(sp_edges[pi].lo_sym, b0) && !strcmp(sp_edges[pi].hi_sym, f_hi)) ||
                                 (sp_edges[pi].is_full && !strcmp(b0, "(_ bv0 64)") && !strcmp(sp_edges[pi].full_len, slen)))) {
                                prev_a = sp_edges[pi].prev_arr; break;
                            }
                        }
                        cur_a = prev_a;
                    }
                    if (sc_cnt == sc_cap) {
                        sc_cap = sc_cap ? sc_cap * 2u : 8u;
                        void *np = arena_alloc(arena, sizeof(*sc_snaps) * sc_cap);
                        if (sc_cnt) memcpy(np, sc_snaps, sizeof(*sc_snaps) * sc_cnt);
                        sc_snaps = np;
                    }
                    sc_snaps[sc_cnt].arr_sym = arr; sc_snaps[sc_cnt].len_sym = slen;
                    sc_snaps[sc_cnt].needle_sym = needle; sc_snaps[sc_cnt].res_sym = csym;
                    sc_snaps[sc_cnt].pc_sym = pc; sc_snaps[sc_cnt].is_contains = 1; sc_snaps[sc_cnt].is_find = 0;
                    sc_cnt++;
                    vals[in->dst_local] = (VirVal){ .sym = csym, .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                } else if (in->int_imm == MIR_SLICE_FIND) {
                    const char *tsym = vir_fmt(arena, "_s%u", seq++);
                    const char *isym = vir_fmt(arena, "_ae%u", aseq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", tsym));
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", isym));
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s (or (= %s (_ bv0 64)) (= %s (_ bv1 64)))))",
                                                pc, tsym, tsym));
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> (and %s (= %s (_ bv1 64))) (and (bvult %s %s) (= (select %s %s) %s))))",
                                                pc, tsym, isym, slen, arr,
                                                !strcmp(b0, "(_ bv0 64)") ? isym : vir_fmt(arena, "(bvadd %s %s)", b0, isym),
                                                needle));
                    strarr_push(&decls, vir_fmt(arena, "(assert (forall ((_vk (_ BitVec 64))) (=> (and %s (= %s (_ bv1 64)) (bvult _vk %s)) (not (= (select %s %s) %s)))))",
                                                pc, tsym, isym, arr, ak, needle));
                    strarr_push(&decls, vir_fmt(arena, "(assert (forall ((_vk (_ BitVec 64))) (=> (and %s (= %s (_ bv0 64)) (bvult _vk %s)) (not (= (select %s %s) %s)))))",
                                                pc, tsym, slen, arr, ak, needle));
                    const char *cur_a = arr;
                    for (uint32_t d = 0; d < 16 && cur_a; ++d) {
                        for (uint32_t si = 0; si < sc_cnt; ++si) {
                            if (sc_snaps[si].is_find && !strcmp(sc_snaps[si].arr_sym, cur_a) &&
                                !strcmp(sc_snaps[si].len_sym, slen) && !strcmp(sc_snaps[si].needle_sym, needle))
                                strarr_push(&decls, vir_fmt(arena, "(assert (=> (and %s %s) (= %s %s)))",
                                                            pc, sc_snaps[si].pc_sym, tsym, sc_snaps[si].res_sym));
                        }
                        const char *prev_a = NULL;
                        for (uint32_t pi = 0; pi < sp_cnt; ++pi) {
                            if (!strcmp(sp_edges[pi].next_arr, cur_a) &&
                                ((!strcmp(sp_edges[pi].lo_sym, b0) && !strcmp(sp_edges[pi].hi_sym, f_hi)) ||
                                 (sp_edges[pi].is_full && !strcmp(b0, "(_ bv0 64)") && !strcmp(sp_edges[pi].full_len, slen)))) {
                                prev_a = sp_edges[pi].prev_arr; break;
                            }
                        }
                        cur_a = prev_a;
                    }
                    if (sc_cnt == sc_cap) {
                        sc_cap = sc_cap ? sc_cap * 2u : 8u;
                        void *np = arena_alloc(arena, sizeof(*sc_snaps) * sc_cap);
                        if (sc_cnt) memcpy(np, sc_snaps, sizeof(*sc_snaps) * sc_cnt);
                        sc_snaps = np;
                    }
                    sc_snaps[sc_cnt].arr_sym = arr; sc_snaps[sc_cnt].len_sym = slen;
                    sc_snaps[sc_cnt].needle_sym = needle; sc_snaps[sc_cnt].res_sym = tsym;
                    sc_snaps[sc_cnt].pc_sym = pc; sc_snaps[sc_cnt].is_contains = 0; sc_snaps[sc_cnt].is_find = 1;
                    sc_cnt++;
                    vals[in->dst_local] = (VirVal){ .sym = tsym, .width = 64, .is_signed = 1, .is_option = 1,
                                                    .res_ok = isym, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                } else if (in->int_imm == MIR_SLICE_COUNT_MATCHES) {
                    const char *cnts = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", cnts));
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s (bvule %s %s)))", pc, cnts, slen));
                    strarr_push(&decls, vir_fmt(arena, "(assert (forall ((_vk (_ BitVec 64))) (=> (and %s (= %s (_ bv0 64)) (bvult _vk %s)) (not (= (select %s %s) %s)))))",
                                                pc, cnts, slen, arr, ak, needle));
                    const char *cur_a = arr;
                    for (uint32_t d = 0; d < 16 && cur_a; ++d) {
                        for (uint32_t si = 0; si < sc_cnt; ++si) {
                            if (!sc_snaps[si].is_contains && !sc_snaps[si].is_find &&
                                !strcmp(sc_snaps[si].arr_sym, cur_a) &&
                                !strcmp(sc_snaps[si].len_sym, slen) && !strcmp(sc_snaps[si].needle_sym, needle))
                                strarr_push(&decls, vir_fmt(arena, "(assert (=> (and %s %s) (= %s %s)))",
                                                            pc, sc_snaps[si].pc_sym, cnts, sc_snaps[si].res_sym));
                        }
                        const char *prev_a = NULL;
                        for (uint32_t pi = 0; pi < sp_cnt; ++pi) {
                            if (!strcmp(sp_edges[pi].next_arr, cur_a) &&
                                ((!strcmp(sp_edges[pi].lo_sym, b0) && !strcmp(sp_edges[pi].hi_sym, f_hi)) ||
                                 (sp_edges[pi].is_full && !strcmp(b0, "(_ bv0 64)") && !strcmp(sp_edges[pi].full_len, slen)))) {
                                prev_a = sp_edges[pi].prev_arr; break;
                            }
                        }
                        cur_a = prev_a;
                    }
                    if (sc_cnt == sc_cap) {
                        sc_cap = sc_cap ? sc_cap * 2u : 8u;
                        void *np = arena_alloc(arena, sizeof(*sc_snaps) * sc_cap);
                        if (sc_cnt) memcpy(np, sc_snaps, sizeof(*sc_snaps) * sc_cnt);
                        sc_snaps = np;
                    }
                    sc_snaps[sc_cnt].arr_sym = arr; sc_snaps[sc_cnt].len_sym = slen;
                    sc_snaps[sc_cnt].needle_sym = needle; sc_snaps[sc_cnt].res_sym = cnts;
                    sc_snaps[sc_cnt].pc_sym = pc; sc_snaps[sc_cnt].is_contains = 0; sc_snaps[sc_cnt].is_find = 0;
                    sc_cnt++;
                    vals[in->dst_local] = (VirVal){ .sym = cnts, .width = 64, .is_signed = 0, .valid = 1 };
                } else goto unsupp;
                break;
            }

            case MIR_OP_VEC_EDIT: {
                unsigned kind = (unsigned)in->int_imm & MIR_VEC_EDIT_KIND_MASK;
                unsigned flags = (unsigned)in->int_imm >> MIR_VEC_EDIT_RANGE_SHIFT;
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !vals[in->dst_path.root_local].is_vec) goto unsupp;
                uint32_t vl = in->dst_path.root_local;
                VirVal vv = vals[vl];
                const char *added = NULL, *ins_v = NULL, *src_arr = NULL, *src_base = "(_ bv0 64)";
                if (kind == MIR_VEC_DRAIN) {
                    added = "(_ bv0 64)";
                } else if (kind == MIR_VEC_INSERT) {
                    if (!in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc) goto unsupp;
                    ins_v = vir_bv_coerce(arena, &vals[in->src_path.root_local], vv.width, vv.is_bool);
                    if (!ins_v) goto unsupp;
                    added = "(_ bv1 64)";
                } else if (kind == MIR_VEC_EXTEND || kind == MIR_VEC_SPLICE) {
                    if (!in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc) goto unsupp;
                    VirVal ssv = vals[in->src_path.root_local];
                    if (!ssv.valid || (!ssv.is_slice && !ssv.is_array) ||
                        ssv.width != vv.width || ssv.is_bool != vv.is_bool) goto unsupp;
                    added = ssv.is_slice ? ssv.slice_len
                        : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)ssv.array_len);
                    src_base = ssv.is_slice && ssv.slice_base ? ssv.slice_base : "(_ bv0 64)";
                    src_arr = ssv.sym;
                    if (ssv.is_array && ssv.is_scalar_arr) {
                        const char *base_a = vir_fmt(arena, "_ae%u", aseq++);
                        src_arr = vir_fmt(arena, "_ae%u", aseq++);
                        const char *z = ssv.is_bool ? "false" : vir_fmt(arena, "(_ bv0 %u)", ssv.width);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", base_a, vir_arr_sort_str(arena, ssv.width, ssv.is_bool)));
                        char *ab = NULL; size_t asz = 0; FILE *af = open_memstream(&ab, &asz);
                        fprintf(af, "(define-fun %s () %s ", src_arr, vir_arr_sort_str(arena, ssv.width, ssv.is_bool));
                        for (uint64_t k = 0; k < ssv.array_len; ++k) fputs("(store ", af);
                        fputs(base_a, af);
                        for (uint64_t k = 0; k < ssv.array_len; ++k)
                            fprintf(af, " (_ bv%llu 64) %s)", (unsigned long long)k, ssv.elems[k] ? ssv.elems[k] : z);
                        fputc(')', af); fclose(af); strarr_push(&decls, arena_strdup(arena, ab)); free(ab);
                    }
                } else goto unsupp;
                const char *lo = NULL, *hi = NULL, *step_s = NULL, *has_step = NULL;
                const char *new_len_expr = NULL, *bounds = NULL, *fits_cap = NULL;
                if (!vir_resolve_vec_edit_bounds(arena, in, vals, lc, vv.slice_len, vv.vec_cap, added,
                                                 kind, flags, &lo, &hi, &step_s, &has_step,
                                                 &new_len_expr, &bounds, &fits_cap))
                    goto unsupp;
                int fallible = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc);
                const char *ok_sym = bounds;
                if (!fallible) {
                    const char *pred = (kind == MIR_VEC_DRAIN) ? bounds : fits_cap;
                    const char *bsig = vir_fmt(arena, "vec_edit=%s:k%u:f%u", vv.sym, kind, flags);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals, pred, pc_assume);
                } else if (kind != MIR_VEC_DRAIN) {
                    const char *ov = vir_fmt(arena, "_ae%u", aseq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s Bool)", ov));
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s (and %s (bvule %s (_ bv9223372036854775807 64)))))",
                                                ov, bounds, new_len_expr));
                    ok_sym = ov;
                }
                const char *na = vir_fmt(arena, "_s%u", seq++);
                const char *nl = vir_fmt(arena, "_s%u", seq++);
                const char *nc = (fallible && kind != MIR_VEC_DRAIN) ? vir_fmt(arena, "_s%u", seq++) : vv.vec_cap;
                const char *asort = vir_arr_sort_str(arena, vv.width, vv.is_bool);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", na, asort));
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) %s)",
                                            nl, fallible ? vir_fmt(arena, "(ite %s %s %s)", ok_sym, new_len_expr, vv.slice_len) : new_len_expr));
                if (fallible && kind != MIR_VEC_DRAIN) {
                    const char *gc = vir_fmt(arena, "_ae%u", aseq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", gc));
                    strarr_push(&decls, vir_fmt(arena, "(assert (bvuge %s %s))", gc, new_len_expr));
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite %s (ite (bvugt %s %s) %s %s) %s))",
                                                nc, ok_sym, new_len_expr, vv.vec_cap, gc, vv.vec_cap, vv.vec_cap));
                }
                const char *eff_pc = fallible ? vir_fmt(arena, "(and %s %s)", pc, ok_sym) : pc;
                if (kind == MIR_VEC_DRAIN && step_s) {
                    const char *zero = "(_ bv0 64)", *one = "(_ bv1 64)";
                    const char *neg = vir_fmt(arena, "(bvslt %s %s)", step_s, zero);
                    const char *mag = vir_fmt(arena, "(ite %s (bvneg %s) %s)", neg, step_s, step_s);
                    const char *smag = vir_fmt(arena, "(ite (= %s %s) %s %s)", mag, zero, one, mag);
                    const char *sm1 = vir_fmt(arena, "(ite (bvugt %s %s) (bvsub %s %s) %s)", smag, one, smag, one, one);
                    const char *span = vir_fmt(arena, "(bvsub %s %s)", hi, lo);
                    const char *rem_cnt = vir_fmt(arena, "(ite (= %s %s) %s (bvadd %s (bvudiv (bvsub %s %s) %s)))",
                                                  lo, hi, zero, one, span, one, smag);
                    const char *kept_mid = vir_fmt(arena, "(bvsub %s %s)", span, rem_cnt);
                    const char *koff = vir_fmt(arena, "(bvsub _vk %s)", lo);
                    const char *pos_idx = vir_fmt(arena, "(bvadd %s (bvadd (bvmul (bvudiv %s %s) %s) (bvadd (bvurem %s %s) %s)))",
                                                  lo, koff, sm1, smag, koff, sm1, one);
                    const char *rem0 = vir_fmt(arena, "(bvurem (bvsub (bvsub %s %s) %s) %s)", hi, one, lo, smag);
                    const char *km = vir_fmt(arena, "(bvsub %s %s)", koff, rem0);
                    const char *neg_idx = vir_fmt(arena, "(ite (bvult %s %s) (bvadd %s %s) (bvadd (bvadd (bvadd %s %s) %s) (bvadd (bvmul (bvudiv %s %s) %s) (bvurem %s %s))))",
                                                  koff, rem0, lo, koff, lo, rem0, one, km, sm1, smag, km, sm1);
                    const char *s_idx = vir_fmt(arena, "(ite %s %s %s)", neg, neg_idx, pos_idx);
                    const char *mid_hi = vir_fmt(arena, "(bvadd %s %s)", lo, kept_mid);
                    const char *strided_val = vir_fmt(arena, "(ite (bvult _vk %s) (select %s _vk) (ite (bvult _vk %s) (select %s %s) (select %s (bvadd %s (bvsub _vk %s)))))",
                                                      lo, vv.sym, mid_hi, vv.sym, s_idx, vv.sym, hi, mid_hi);
                    const char *contig_val = vir_fmt(arena, "(ite (bvult _vk %s) (select %s _vk) (select %s (bvadd %s (bvsub _vk %s))))",
                                                     lo, vv.sym, vv.sym, hi, lo);
                    const char *body_v = strcmp(has_step, "false") == 0 ? contig_val
                        : vir_fmt(arena, "(ite %s %s %s)", has_step, strided_val, contig_val);
                    strarr_push(&decls, vir_fmt(arena,
                        "(assert (forall ((_vk (_ BitVec 64))) (=> (and %s (bvult _vk %s)) (= (select %s _vk) %s))))",
                        eff_pc, new_len_expr, na, body_v));
                } else {
                    const char *lo_plus_add = vir_fmt(arena, "(bvadd %s %s)", lo, added);
                    const char *mid_v = ins_v ? ins_v
                        : (src_arr ? vir_fmt(arena, "(select %s (bvadd %s (bvsub _vk %s)))", src_arr, src_base, lo)
                                   : vir_fmt(arena, "(select %s _vk)", vv.sym));
                    const char *suf_v = vir_fmt(arena, "(select %s (bvadd %s (bvsub _vk %s)))", vv.sym, hi, lo_plus_add);
                    strarr_push(&decls, vir_fmt(arena,
                        "(assert (forall ((_vk (_ BitVec 64))) (=> (and %s (bvult _vk %s)) (= (select %s _vk) "
                        "(ite (bvult _vk %s) (select %s _vk) (ite (bvult _vk %s) %s %s))))))",
                        eff_pc, new_len_expr, na, lo, vv.sym, lo_plus_add, mid_v, suf_v));
                }
                if (fallible)
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> (and %s (not %s)) (= %s %s)))", pc, ok_sym, na, vv.sym));
                uses_arrays = 1;
                vals[vl].sym = na; vals[vl].slice_len = nl; vals[vl].vec_cap = nc;
                if (fallible) {
                    const char *tag = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite %s (_ bv1 64) (_ bv0 64)))",
                                                tag, ok_sym));
                    vals[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1, .is_option = 1,
                                                    .res_ok = new_len_expr, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                }
                break;
            }

            case MIR_OP_VEC_NEW: {
                uint32_t ew = 0; int es = 0, eb = 0;
                if (in->dst_local >= lc || !vir_vec_info(fn->locals[in->dst_local].type, &ew, &es, &eb)) goto unsupp;
                const char *vs = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", vs, vir_arr_sort_str(arena, ew, eb)));
                vals[in->dst_local] = (VirVal){ .sym = vs, .width = ew, .is_signed = es, .is_bool = eb,
                                                .is_slice = 1, .is_vec = 1, .slice_len = "(_ bv0 64)",
                                                .slice_base = "(_ bv0 64)", .vec_cap = "(_ bv0 64)",
                                                .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
                break;
            }

            case MIR_OP_VEC_CAPACITY:
                if (in->dst_local < lc && in->has_src_path && in->src_path.proj_count == 0 &&
                    in->src_path.root_local < lc && vals[in->src_path.root_local].is_vec) {
                    vals[in->dst_local] = (VirVal){ .sym = vals[in->src_path.root_local].vec_cap,
                                                    .width = 64, .is_signed = 1, .valid = 1 };
                } else goto unsupp;
                break;

            case MIR_OP_VEC_RESERVE: {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !vals[in->dst_path.root_local].is_vec || !in->has_src_path || in->src_path.root_local >= lc ||
                    !vals[in->src_path.root_local].valid) goto unsupp;
                uint32_t vl = in->dst_path.root_local;
                const char *req = vals[in->src_path.root_local].sym;
                const char *nc = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite (bvult %s %s) %s %s))",
                                            nc, vals[vl].vec_cap, req, req, vals[vl].vec_cap));
                vals[vl].vec_cap = nc;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    vals[in->dst_local] = (VirVal){ .sym = "true", .width = 1, .is_bool = 1, .valid = 1 };
                break;
            }

            case MIR_OP_VEC_PUSH: {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !vals[in->dst_path.root_local].is_vec || !in->has_src_path || in->src_path.root_local >= lc ||
                    !vals[in->src_path.root_local].valid) goto unsupp;
                uint32_t vl = in->dst_path.root_local;
                const char *olen = vals[vl].slice_len;
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_OVERFLOW, vir_fmt(arena, "vec_push=%s", olen), pc,
                       entry_vals, vals, vir_fmt(arena, "(bvult %s (_ bv18446744073709551615 64))", olen), pc_assume);
                const char *na = vir_fmt(arena, "_s%u", seq++);
                const char *nl = vir_fmt(arena, "_s%u", seq++);
                const char *nc = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (store %s %s %s))",
                                            na, vir_arr_sort_str(arena, vals[vl].width, vals[vl].is_bool),
                                            vals[vl].sym, olen, vals[in->src_path.root_local].sym));
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (bvadd %s (_ bv1 64)))", nl, olen));
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite (bvult %s %s) %s %s))",
                                            nc, vals[vl].vec_cap, nl, nl, vals[vl].vec_cap));
                vals[vl].sym = na; vals[vl].slice_len = nl; vals[vl].vec_cap = nc;
                break;
            }

            case MIR_OP_VEC_POP: {
                if (!in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc ||
                    !vals[in->src_path.root_local].is_vec) goto unsupp;
                uint32_t vl = in->src_path.root_local;
                const char *olen = vals[vl].slice_len;
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_SUB, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, vir_fmt(arena, "vec_pop=%s", olen), pc,
                       entry_vals, vals, vir_fmt(arena, "(bvugt %s (_ bv0 64))", olen), pc_assume);
                const char *nl = vir_fmt(arena, "_s%u", seq++);
                const char *ev = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (bvsub %s (_ bv1 64)))", nl, olen));
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (select %s %s))",
                                            ev, vir_sort_str(arena, mode, vals[vl].width, vals[vl].is_bool),
                                            vals[vl].sym, nl));
                vals[vl].slice_len = nl;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    vals[in->dst_local] = (VirVal){ .sym = ev, .width = vals[vl].width,
                                                    .is_signed = vals[vl].is_signed, .is_bool = vals[vl].is_bool, .valid = 1 };
                break;
            }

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
                if (!lv.valid || !rv.valid || lv.width != rv.width) goto unsupp;
                if (lv.is_bool && rv.is_bool) {
                    if (in->op != MIR_OP_WRAP_BINOP) goto unsupp;
                    const char *bop = (in->sub_op == MIR_BIN_AND) ? "and"
                                    : (in->sub_op == MIR_BIN_OR)  ? "or"
                                    : (in->sub_op == MIR_BIN_XOR) ? "xor" : NULL;
                    if (!bop) goto unsupp;
                    const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Bool (%s %s %s))",
                                                res_sym, bop, lv.sym, rv.sym));
                    vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                    break;
                }
                if (lv.is_bool || rv.is_bool) goto unsupp;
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
                    const char *slo = vir_smt_signed_min(arena, w);
                    const char *shi = vir_smt_signed_max(arena, w);
                    const char *uhi = vir_smt_unsigned_max(arena, w);
                    if (in->sub_op == MIR_BIN_ADD) {
                        expr = vir_fmt(arena, "(+ %s %s)", lv.sym, rv.sym);
                        if (is_chk) {
                            const char *pred = sgn
                                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", slo, expr, expr, shi)
                                : vir_fmt(arena, "(<= %s %s)", expr, uhi);
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                                   in->line, in->col, VIR_OB_OVERFLOW, opsig, pc, entry_vals, vals, pred, ob_assume);
                        }
                    } else if (in->sub_op == MIR_BIN_SUB) {
                        expr = vir_fmt(arena, "(- %s %s)", lv.sym, rv.sym);
                        if (is_chk) {
                            const char *pred = sgn
                                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", slo, expr, expr, shi)
                                : vir_fmt(arena, "(>= %s 0)", expr);
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                                   in->line, in->col, sgn ? VIR_OB_OVERFLOW : VIR_OB_UNDERFLOW, opsig, pc, entry_vals, vals, pred, ob_assume);
                        }
                    } else if (in->sub_op == MIR_BIN_MUL) {
                        expr = vir_fmt(arena, "(* %s %s)", lv.sym, rv.sym);
                        if (is_chk) {
                            const char *pred = sgn
                                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", slo, expr, expr, shi)
                                : vir_fmt(arena, "(<= %s %s)", expr, uhi);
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
                        const char *pred = sgn
                            ? vir_fmt(arena, "(= (bvmul ((_ sign_extend %u) %s) ((_ sign_extend %u) %s)) ((_ sign_extend %u) (bvmul %s %s)))",
                                      w, lv.sym, w, rv.sym, w, lv.sym, rv.sym)
                            : vir_fmt(arena, "(= ((_ extract %u %u) (bvmul ((_ zero_extend %u) %s) ((_ zero_extend %u) %s))) (_ bv0 %u))",
                                      2u * w - 1u, w, w, lv.sym, w, rv.sym, w);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_OVERFLOW, opsig, pc, entry_vals, vals, pred, ob_assume);
                    } else if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_DIV0, opsig, pc, entry_vals, vals,
                               vir_fmt(arena, "(distinct %s (_ bv0 %u))", rv.sym, w), ob_assume);
                        if (sgn) {
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                                   in->line, in->col, VIR_OB_INT_MIN_DIV, opsig, pc, entry_vals, vals,
                                   vir_fmt(arena, "(not (and (= %s %s) (= %s %s)))",
                                           lv.sym, vir_bv_min_signed_str(arena, w),
                                           rv.sym, vir_bv_all_ones_str(arena, w)), ob_assume);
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
                            pred = vir_fmt(arena, "(and (<= %s %s) (<= %s %s))",
                                           vir_smt_signed_min(arena, dw), sv.sym, sv.sym, vir_smt_signed_max(arena, dw));
                        } else {
                            pred = vir_fmt(arena, "(and (<= 0 %s) (<= %s %s))",
                                           sv.sym, sv.sym, vir_smt_unsigned_max(arena, dw));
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

            case MIR_OP_ENUM_CONSTRUCT: {
                if (in->dst_local >= lc || in->variant_index > 1) goto unsupp;
                const MirType *dt = fn->locals[in->dst_local].type;
                if (dt && dt->kind == MIR_TY_OPTION) {
                    const char *tag_s = (mode == VIR_ARITH_MATH_INT)
                        ? (in->variant_index == 1 ? "1" : "0")
                        : (in->variant_index == 1 ? "(_ bv1 64)" : "(_ bv0 64)");
                    VirVal ov = { .sym = tag_s, .width = 64, .is_signed = 1, .is_option = 1, .valid = 1 };
                    if (in->variant_index == 1) {
                        if (in->arg_count != 1 || in->args[0].path.proj_count > 0 ||
                            in->args[0].path.root_local >= lc || !vals[in->args[0].path.root_local].valid) goto unsupp;
                        VirVal pv = vals[in->args[0].path.root_local];
                        VirVal *pvc = arena_alloc(arena, sizeof(VirVal)); *pvc = pv;
                        ov.res_ok = pv.sym; ov.ok_w = pv.width; ov.ok_sgn = pv.is_signed; ov.ok_bool = pv.is_bool;
                        ov.ok_val = pvc;
                    } else if (in->arg_count != 0) goto unsupp;
                    vals[in->dst_local] = ov;
                    break;
                }
                if (in->arg_count != 1 || !dt || dt->kind != MIR_TY_RESULT) goto unsupp;
                if (in->args[0].path.proj_count > 0 || in->args[0].path.root_local >= lc ||
                    !vals[in->args[0].path.root_local].valid) goto unsupp;
                VirVal pv = vals[in->args[0].path.root_local];
                if (pv.is_result || pv.is_option) goto unsupp;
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
                vals[in->dst_local] = rv;
                break;
            }
            case MIR_OP_ENUM_TAG: {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.proj_count > 0 ||
                    in->src_path.root_local >= lc) goto unsupp;
                VirVal sv = vals[in->src_path.root_local];
                if (!sv.valid || (!sv.is_result && !sv.is_option)) goto unsupp;
                vals[in->dst_local] = (VirVal){ .sym = sv.sym, .width = 64, .is_signed = 1, .valid = 1 };
                break;
            }
            case MIR_OP_ENUM_PAYLOAD: {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || in->variant_index > 1) goto unsupp;
                VirVal sv = vals[in->src_path.root_local];
                if (!sv.valid || (!sv.is_result && !sv.is_option)) goto unsupp;
                if (in->variant_index == 1 && sv.ok_val)
                    vals[in->dst_local] = *sv.ok_val;
                else if (in->variant_index == 1 && sv.res_ok)
                    vals[in->dst_local] = (VirVal){ .sym = sv.res_ok, .width = sv.ok_w,
                                                    .is_signed = sv.ok_sgn, .is_bool = sv.ok_bool, .valid = 1 };
                else if (in->variant_index == 0 && sv.is_result && sv.err_val)
                    vals[in->dst_local] = *sv.err_val;
                else if (in->variant_index == 0 && sv.is_result && sv.res_err)
                    vals[in->dst_local] = (VirVal){ .sym = sv.res_err, .width = sv.err_w,
                                                    .is_signed = sv.err_sgn, .is_bool = sv.err_bool, .valid = 1 };
                else goto unsupp;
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
                DxVar *cv = arena_alloc(arena, sizeof(DxVar) * (callee->param_count + 4));
                DxSubst *cs = arena_alloc(arena, sizeof(DxSubst) * (callee->param_count * (2u + VIR_SCALAR_ARR_MAX * 2u) + 6u));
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
                        int cp_has_ret = 0;
                        for (uint32_t pi2 = 0; pi2 < callee->param_count; ++pi2)
                            if (callee->params[pi2].name && !strcmp(callee->params[pi2].name, "ret")) cp_has_ret = 1;
                        if (!cp_has_ret) cv[cvc++] = (DxVar){ .name = "ret", .sort = rs, .mir_type = callee->ret_type };
                        cv[cvc++] = (DxVar){ .name = "return", .sort = rs, .mir_type = callee->ret_type };
                        DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                        nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = ret_sym; nd->sort = rs;
                        if (!cp_has_ret) cs[csc++] = (DxSubst){ .name = "ret", .expr = nd };
                        cs[csc++] = (DxSubst){ .name = "return", .expr = nd };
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
                    !wkyvir_mir_func_may_fault(callee)) {
                    if (!callee->ensures_expr && ret_sym && callee->ret_type && callee->ret_type->kind != MIR_TY_VOID) {
                        DxSort rs;
                        dx_sort_from_mir_type(callee->ret_type, mode == VIR_ARITH_MATH_INT, &rs);
                        int cp_has_ret = 0;
                        for (uint32_t pi2 = 0; pi2 < callee->param_count; ++pi2)
                            if (callee->params[pi2].name && !strcmp(callee->params[pi2].name, "ret")) cp_has_ret = 1;
                        if (!cp_has_ret) cv[cvc++] = (DxVar){ .name = "ret", .sort = rs, .mir_type = callee->ret_type };
                        cv[cvc++] = (DxVar){ .name = "return", .sort = rs, .mir_type = callee->ret_type };
                        DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                        nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = ret_sym; nd->sort = rs;
                        if (!cp_has_ret) cs[csc++] = (DxSubst){ .name = "ret", .expr = nd };
                        cs[csc++] = (DxSubst){ .name = "return", .expr = nd };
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
                build_env_subst_res_val(arena, fn, entry_vals, 0, rsym, valid_ret,
                                        valid_ret ? &vals[t->ret_path.root_local] : NULL, NULL,
                                        post_syms, vals, mode, &ev, &evc, &es, &esc);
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
                int is_res_r = (valid_ret && vals[t->ret_path.root_local].is_result);
                if (is_res_r && !vals[t->ret_path.root_local].res_ok) {
                    /* Guaranteed err(...) return; skip @ensures_ok. */
                } else {
                    const char *rsym = is_res_r ? vals[t->ret_path.root_local].res_ok
                                                : (valid_ret ? vals[t->ret_path.root_local].sym : NULL);
                    const char *use_pc = is_res_r
                        ? vir_fmt(arena, "(and %s (= %s %s))", pc, vals[t->ret_path.root_local].sym,
                                  mode == VIR_ARITH_MATH_INT ? "1" : "(_ bv1 64)")
                        : pc;
                    const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                        post_syms[pi] = NULL;
                        if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                            fn->params[pi].local_id < lc && vals[fn->params[pi].local_id].valid)
                            post_syms[pi] = vals[fn->params[pi].local_id].sym;
                    }
                    DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                    const VirVal *rval_p = is_res_r ? vals[t->ret_path.root_local].ok_val
                                                    : (valid_ret ? &vals[t->ret_path.root_local] : NULL);
                    build_env_subst_res_val(arena, fn, entry_vals, 0, rsym, valid_ret, rval_p, NULL,
                                            post_syms, vals, mode, &ev, &evc, &es, &esc);
                    DxNode *ens_ok = NULL; int esc_err = 0;
                    if (!dx_parse_and_check(arena, mod, fn->ensures_ok_expr, ev, evc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &ens_ok, NULL, &esc_err, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    const char *opsig = valid_ret ? vir_fmt(arena, "ok_ret=%s", rsym) : "ok_ret=void";
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 1u, MIR_OP_NOP, MIR_BIN_ADD,
                           is_res_r ? vals[t->ret_path.root_local].ok_w : (valid_ret ? vals[t->ret_path.root_local].width : 0),
                           is_res_r ? vals[t->ret_path.root_local].ok_sgn : (valid_ret ? vals[t->ret_path.root_local].is_signed : 0),
                           t->line, t->col, VIR_OB_ENSURES, opsig, use_pc, entry_vals, vals,
                           vir_dx_to_str(arena, ens_ok, es, esc), pc_assume);
                }
            }
            if (has_ret && vals[t->ret_path.root_local].is_result &&
                vals[t->ret_path.root_local].res_err &&
                fn->ensures_err_expr && fn->ensures_err_expr[0]) {
                VirVal rv = vals[t->ret_path.root_local];
                const char *use_pc = vir_fmt(arena, "(and %s (= %s %s))", pc, rv.sym,
                                             mode == VIR_ARITH_MATH_INT ? "0" : "(_ bv0 64)");
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && vals[fn->params[pi].local_id].valid)
                        post_syms[pi] = vals[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_res_val(arena, fn, entry_vals, 0, rv.res_err, 1, rv.err_val,
                                        (fn->ret_type && fn->ret_type->kind == MIR_TY_RESULT) ? fn->ret_type->error : NULL,
                                        post_syms, vals, mode, &ev, &evc, &es, &esc);
                DxNode *ens_err = NULL; int esc_err = 0;
                if (!dx_parse_and_check(arena, mod, fn->ensures_err_expr, ev, evc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &ens_err, NULL, &esc_err, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 2u, MIR_OP_NOP, MIR_BIN_ADD,
                       rv.err_w, rv.err_sgn, t->line, t->col, VIR_OB_FAULT_ENSURES,
                       vir_fmt(arena, "err_ret=%s", rv.res_err), use_pc, entry_vals, vals,
                       vir_dx_to_str(arena, ens_err, es, esc), pc_assume);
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
                int is_res_r = (valid_ret && vals[t->ret_path.root_local].is_result);
                const char *rsym = is_res_r ? vals[t->ret_path.root_local].res_err
                                            : (valid_ret ? vals[t->ret_path.root_local].sym : NULL);
                if (is_res_r && !rsym) valid_ret = 0;
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && vals[fn->params[pi].local_id].valid)
                        post_syms[pi] = vals[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_res(arena, fn, entry_vals, 0, rsym, valid_ret,
                                    (fn->ret_type && fn->ret_type->kind == MIR_TY_RESULT) ? fn->ret_type->error : NULL,
                                    post_syms, vals, mode, &ev, &evc, &es, &esc);
                DxNode *ens_err = NULL; int esc_err = 0;
                if (!dx_parse_and_check(arena, mod, fn->ensures_err_expr, ev, evc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &ens_err, NULL, &esc_err, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                const char *opsig = valid_ret ? vir_fmt(arena, "err_ret=%s", rsym) : "err_ret=void";
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + fn->param_count, MIR_OP_NOP, MIR_BIN_ADD,
                       is_res_r ? vals[t->ret_path.root_local].err_w : (valid_ret ? vals[t->ret_path.root_local].width : 0),
                       is_res_r ? vals[t->ret_path.root_local].err_sgn : (valid_ret ? vals[t->ret_path.root_local].is_signed : 0),
                       t->line, t->col, VIR_OB_FAULT_ENSURES, opsig, pc, entry_vals, vals,
                       vir_dx_to_str(arena, ens_err, es, esc), pc_assume);
            }
        } else if (t->kind == MIR_TERM_BR && t->target < nb) {
            int be_li = wkyvir_find_backedge_loop(loops, lcnt, bi, t->target);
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
                int be_li = wkyvir_find_backedge_loop(loops, lcnt, bi, d);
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

