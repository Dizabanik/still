#include "contract_check_internal.h"

static const DxSort slice_len_sort = { .kind = DX_SORT_BV, .width = 64, .is_signed = 1 };

static int is_scalar_res_payload(const MirType *pty, DxSort *out) {
    if (!pty) return 0;
    if (pty->kind == MIR_TY_VOID || pty->kind == MIR_TY_STRUCT ||
        pty->kind == MIR_TY_VIEW_SLICE || pty->kind == MIR_TY_STRIDE ||
        pty->kind == MIR_TY_ARRAY || pty->kind == MIR_TY_VEC ||
        pty->kind == MIR_TY_VIEW_REF || pty->kind == MIR_TY_OWNER ||
        pty->kind == MIR_TY_OPTION || pty->kind == MIR_TY_RESULT)
        return 0;
    return contract_val_sort(pty, out) &&
           (out->kind == DX_SORT_BV || out->kind == DX_SORT_BOOL || out->kind == DX_SORT_FLOAT);
}

static const ResNonScalarSnap *alloc_fresh_res_nonscalar(Arena *arena, const MirModule *mod,
                                                         FILE *df, uint32_t *seq_p,
                                                         const MirType *pty, const char *pfx) {
    if (!pty) return NULL;
    if (pty->kind == MIR_TY_STRUCT && pty->name) {
        const MirStruct *st = mir_find_struct(mod, pty->name);
        if (!st || st->field_count == 0) return NULL;
        ResFieldSnap *fs = arena_alloc(arena, sizeof(*fs) * st->field_count);
        uint32_t fc = 0;
        for (uint32_t i = 0; i < st->field_count; ++i) {
            DxSort ds = {0};
            if (!st->fields[i].name || !contract_val_sort(st->fields[i].type, &ds) ||
                (ds.kind != DX_SORT_BV && ds.kind != DX_SORT_BOOL && ds.kind != DX_SORT_FLOAT))
                continue;
            char *sy = fmt_arena(arena, "%s_f%u", pfx, (*seq_p)++);
            fprintf(df, "(declare-const %s ", sy);
            dx_emit_sort(df, ds);
            fputs(")\n", df);
            fs[fc++] = (ResFieldSnap){ .field_name = st->fields[i].name, .sym = sy, .sort = ds };
        }
        if (fc == 0) return NULL;
        ResNonScalarSnap *sn = arena_alloc(arena, sizeof(*sn));
        memset(sn, 0, sizeof(*sn));
        sn->fields = fs;
        sn->field_count = fc;
        return sn;
    }
    if (pty->kind == MIR_TY_VIEW_SLICE && pty->inner) {
        DxSort es = {0};
        if (!contract_val_sort(pty->inner, &es) ||
            (es.kind != DX_SORT_BV && es.kind != DX_SORT_BOOL && es.kind != DX_SORT_FLOAT))
            return NULL;
        char *ls = fmt_arena(arena, "%s_ln%u", pfx, (*seq_p)++);
        char *as = fmt_arena(arena, "%s_ar%u", pfx, (*seq_p)++);
        fprintf(df, "(declare-const %s (_ BitVec 64))\n", ls);
        fprintf(df, "(declare-const %s ", as);
        emit_smt_arr_sort(df, es);
        fputs(")\n", df);
        ResNonScalarSnap *sn = arena_alloc(arena, sizeof(*sn));
        memset(sn, 0, sizeof(*sn));
        sn->is_slice = 1;
        sn->slice_len = ls;
        sn->arr_sym = as;
        sn->arr_base = "(_ bv0 64)";
        sn->elem_sort = es;
        return sn;
    }
    uint64_t alen = 0; DxSort aes = {0};
    if (contract_scalar_arr_info(pty, &alen, &aes)) {
        ResNonScalarSnap *sn = arena_alloc(arena, sizeof(*sn));
        memset(sn, 0, sizeof(*sn));
        sn->is_arr = 1;
        sn->arr_len = alen;
        sn->elem_sort = aes;
        if (alen > CONTRACT_SCALAR_ARR_MAX) {
            char *as = fmt_arena(arena, "%s_ar%u", pfx, (*seq_p)++);
            fprintf(df, "(declare-const %s ", as);
            emit_smt_arr_sort(df, aes);
            fputs(")\n", df);
            sn->is_smt_arr = 1;
            sn->arr_sym = as;
        } else {
            for (uint64_t k = 0; k < alen; ++k) {
                char *es = fmt_arena(arena, "%s_e%u", pfx, (*seq_p)++);
                fprintf(df, "(declare-const %s ", es);
                dx_emit_sort(df, aes);
                fputs(")\n", df);
                sn->elems[k] = es;
            }
        }
        return sn;
    }
    return NULL;
}

static void bind_res_nonscalar_subst(Arena *arena, SubstVec *sv, const ResNonScalarSnap *sn,
                                     int bind_ret_alias) {
    if (!sn) return;
    if (sn->field_count > 0) {
        for (uint32_t i = 0; i < sn->field_count; ++i) {
            substvec_push(sv, fmt_arena(arena, "return__%s", sn->fields[i].field_name),
                          sn->fields[i].sym, sn->fields[i].sort);
            if (bind_ret_alias)
                substvec_push(sv, fmt_arena(arena, "ret__%s", sn->fields[i].field_name),
                              sn->fields[i].sym, sn->fields[i].sort);
        }
    } else if (sn->is_slice) {
        if (sn->slice_len) {
            substvec_push(sv, "return__len", sn->slice_len, slice_len_sort);
            if (bind_ret_alias) substvec_push(sv, "ret__len", sn->slice_len, slice_len_sort);
        }
        if (sn->arr_sym) {
            substvec_push_slice(sv, "return", sn->arr_sym,
                                sn->arr_base ? sn->arr_base : "(_ bv0 64)", sn->elem_sort);
            if (bind_ret_alias)
                substvec_push_slice(sv, "ret", sn->arr_sym,
                                    sn->arr_base ? sn->arr_base : "(_ bv0 64)", sn->elem_sort);
        }
    } else if (sn->is_arr) {
        if (sn->is_smt_arr && sn->arr_sym) {
            substvec_push(sv, "return", sn->arr_sym, sn->elem_sort);
            if (bind_ret_alias) substvec_push(sv, "ret", sn->arr_sym, sn->elem_sort);
        } else if (!sn->is_smt_arr) {
            int all_ok = 1;
            for (uint64_t k = 0; k < sn->arr_len; ++k) if (!sn->elems[k]) { all_ok = 0; break; }
            if (all_ok) {
                substvec_push_arr(sv, "return", sn->elems, sn->arr_len, sn->elem_sort);
                if (bind_ret_alias)
                    substvec_push_arr(sv, "ret", sn->elems, sn->arr_len, sn->elem_sort);
            }
        }
    }
}

static const char *known_slice_len(Arena *arena, const MirFunc *fn, const SymVal *state,
                                   const MirPath *path) {
    if (!path || path->root_local >= fn->local_count) return NULL;
    if (path->proj_count == 1 && path->projs[0].kind == MIR_PROJ_FIELD &&
        path->projs[0].field_index < 2 && state[path->root_local].has_tuple_lens) {
        return path->projs[0].field_index == 0 ? state[path->root_local].tuple_len0
                                               : state[path->root_local].tuple_len1;
    }
    if (path->proj_count) return NULL;
    const MirType *ty = fn->locals[path->root_local].type;
    if (ty && ty->kind == MIR_TY_ARRAY)
        return fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)ty->array_len);
    SymVal value = state[path->root_local];
    if (ty && ty->kind == MIR_TY_VEC && value.has_vec_meta && value.vec_len)
        return value.vec_len;
    return ty && (ty->kind == MIR_TY_VIEW_SLICE || ty->kind == MIR_TY_STRIDE) &&
        value.valid && value.is_slice_len ? value.sym : NULL;
}

static const char *slice_range_endpoint(Arena *arena, const SymVal *state, uint32_t lc,
                                        const MirPath *path) {
    if (path->proj_count || path->root_local >= lc) return NULL;
    SymVal index = state[path->root_local];
    index.sort.is_signed = 1; /* MIR_OP_SLICE_SUB sign-extends narrow endpoints. */
    return coerce_sym_bv(arena, index, slice_len_sort);
}

static const char *sym_slice_clamp(Arena *arena, const char *value, const char *length, int unsigned_value) {
    if (unsigned_value)
        return fmt_arena(arena, "(ite (bvugt %s %s) %s %s)", value, length, length, value);
    return fmt_arena(arena, "(ite (bvslt %s (_ bv0 64)) (_ bv0 64) (ite (bvsgt %s %s) %s %s))",
                     value, value, length, length, value);
}

static const char *sym_utf8_boundary(Arena *arena, const char *bytes, const char *index, const char *length) {
    const char *interior = bytes
        ? fmt_arena(arena, "(not (= (bvand (select %s %s) (_ bv192 8)) (_ bv128 8)))", bytes, index)
        : "false";
    return fmt_arena(arena, "(or (= %s (_ bv0 64)) (= %s %s) %s)", index, index, length, interior);
}

static const char *sym_vec_len(const MirFunc *fn, const SymVal *state, const MirPath *path) {
    if (!path || path->proj_count || path->root_local >= fn->local_count) return NULL;
    const MirType *ty = fn->locals[path->root_local].type;
    SymVal value = state[path->root_local];
    return ty && ty->kind == MIR_TY_VEC && value.has_vec_meta ? value.vec_len : NULL;
}

static int vec_scalar_elem_sort(const MirType *vty, DxSort *es_out) {
    if (!vty || vty->kind != MIR_TY_VEC || !vty->inner) return 0;
    DxSort es;
    if (!contract_val_sort(vty->inner, &es) ||
        (es.kind != DX_SORT_BV && es.kind != DX_SORT_BOOL && es.kind != DX_SORT_FLOAT))
        return 0;
    if (es_out) *es_out = es;
    return 1;
}

static const char *sym_vec_cap(const MirFunc *fn, const SymVal *state, const MirPath *path) {
    if (!path || path->proj_count || path->root_local >= fn->local_count) return NULL;
    const MirType *ty = fn->locals[path->root_local].type;
    SymVal value = state[path->root_local];
    return ty && ty->kind == MIR_TY_VEC && value.has_vec_meta ? value.vec_cap : NULL;
}

static int is_meta_copy_kind(const SymVal *sv, MirTypeKind kind) {
    if (!sv) return 0;
    return (sv->is_slice_len && (kind == MIR_TY_VIEW_SLICE || kind == MIR_TY_STRIDE)) ||
           (sv->is_checked_view && kind == MIR_TY_OPTION) ||
           (sv->is_result_val && kind == MIR_TY_RESULT) ||
           (sv->has_tuple_lens && kind == MIR_TY_STRUCT) ||
           (sv->has_vec_meta && kind == MIR_TY_VEC) ||
           (sv->slice_arr_sym && kind == MIR_TY_VIEW_SLICE);
}

static int slice_param_sort(const MirFunc *fn, const MirParam *param, DxSort *elem_sort);

static void emit_rollback_obligations(Arena *arena, const MirFunc *fn, uint32_t lc,
                                      const SymVal *state, const int *pvar_valid,
                                      const TrackedField *tfields, uint32_t tf_count, const SymVal *fstate,
                                      const ScalarArr *sarrs, uint32_t sa_count, const SymVal *astate,
                                      const char *rb_pc, uint32_t line, uint32_t col,
                                      Obligation **obs_p, uint32_t *ob_cnt_p, uint32_t *ob_cap_p) {
    uint32_t pc = fn->param_count;
    for (uint32_t pi = 0; pi < pc; ++pi) {
        if (fn->params[pi].mode != MIR_MODE_MUT) continue;
        uint32_t lid = fn->params[pi].local_id;
        if (fn->params[pi].type && fn->params[pi].type->kind == MIR_TY_STRUCT) {
            for (uint32_t fi = 0; fi < tf_count; ++fi) {
                if (tfields[fi].local_id != lid) continue;
                const char *cond_s = fstate[fi].valid
                    ? fmt_arena(arena, "(= %s %s)", fstate[fi].sym, tfields[fi].entry_sym)
                    : "false";
                if (*ob_cnt_p == *ob_cap_p) {
                    uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                    Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                    if (!no) abort();
                    *obs_p = no; *ob_cap_p = nc;
                }
                (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                    .pc = rb_pc, .cond = cond_s, .line = line, .col = col, .kind = "rollback",
                    .expr = fmt_arena(arena, "%s.%s == old(%s.%s)",
                                      tfields[fi].param_name, tfields[fi].field_name,
                                      tfields[fi].param_name, tfields[fi].field_name),
                    .desc = fmt_arena(arena,
                                      "@strong_fault_rollback violated: '%s.%s' not restored to entry state on fault exit",
                                      tfields[fi].param_name, tfields[fi].field_name),
                    .hint = "add an `errdefer` restoring the field before mutating it"
                };
            }
            for (uint32_t si = 0; si < sa_count; ++si) {
                if (sarrs[si].local_id != lid || !sarrs[si].has_field_idx) continue;
                if (sarrs[si].is_smt_arr) {
                    SymVal ev = astate[sarrs[si].elem_off];
                    const char *cond_s = ev.valid
                        ? fmt_arena(arena, "(= %s %s)", ev.sym, sarrs[si].entry_arr_sym)
                        : "false";
                    if (*ob_cnt_p == *ob_cap_p) {
                        uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                        Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                        if (!no) abort();
                        *obs_p = no; *ob_cap_p = nc;
                    }
                    (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                        .pc = rb_pc, .cond = cond_s, .line = line, .col = col, .kind = "rollback",
                        .expr = fmt_arena(arena, "%s.%s == old(%s.%s)",
                                          fn->params[pi].name, sarrs[si].field_name,
                                          fn->params[pi].name, sarrs[si].field_name),
                        .desc = fmt_arena(arena,
                                          "@strong_fault_rollback violated: '%s.%s' not restored to entry state on fault exit",
                                          fn->params[pi].name, sarrs[si].field_name),
                        .hint = "add an `errdefer` restoring the array field before mutating it"
                    };
                } else {
                    for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                        SymVal ev = astate[sarrs[si].elem_off + k];
                        const char *cond_s = ev.valid
                            ? fmt_arena(arena, "(= %s %s)", ev.sym, sarrs[si].entry_elems[k])
                            : "false";
                        if (*ob_cnt_p == *ob_cap_p) {
                            uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                            Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                            if (!no) abort();
                            *obs_p = no; *ob_cap_p = nc;
                        }
                        (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                            .pc = rb_pc, .cond = cond_s, .line = line, .col = col, .kind = "rollback",
                            .expr = fmt_arena(arena, "%s.%s[%llu] == old(%s.%s[%llu])",
                                              fn->params[pi].name, sarrs[si].field_name, (unsigned long long)k,
                                              fn->params[pi].name, sarrs[si].field_name, (unsigned long long)k),
                            .desc = fmt_arena(arena,
                                              "@strong_fault_rollback violated: '%s.%s[%llu]' not restored to entry state on fault exit",
                                              fn->params[pi].name, sarrs[si].field_name, (unsigned long long)k),
                            .hint = "add an `errdefer` restoring the array field before mutating it"
                        };
                    }
                }
            }
        } else if (contract_scalar_arr_info(fn->params[pi].type, NULL, NULL) ||
                   slice_param_sort(fn, &fn->params[pi], NULL)) {
            for (uint32_t si = 0; si < sa_count; ++si) {
                if (sarrs[si].has_field_idx || sarrs[si].local_id != lid) continue;
                if (sarrs[si].is_smt_arr) {
                    SymVal ev = astate[sarrs[si].elem_off];
                    const char *cond_s = ev.valid
                        ? fmt_arena(arena, "(= %s %s)", ev.sym, sarrs[si].entry_arr_sym)
                        : "false";
                    if (*ob_cnt_p == *ob_cap_p) {
                        uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                        Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                        if (!no) abort();
                        *obs_p = no; *ob_cap_p = nc;
                    }
                    (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                        .pc = rb_pc, .cond = cond_s, .line = line, .col = col, .kind = "rollback",
                        .expr = fmt_arena(arena, "%s == old(%s)", fn->params[pi].name, fn->params[pi].name),
                        .desc = fmt_arena(arena,
                                          "@strong_fault_rollback violated: '%s' not restored to entry state on fault exit%s",
                                          fn->params[pi].name,
                                          ev.valid ? "" : " (the verifier does not model rollback for bulk or unmodeled slice writes)"),
                        .hint = "add an `errdefer` restoring the modified elements before mutating them"
                    };
                } else {
                    for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                        SymVal ev = astate[sarrs[si].elem_off + k];
                        const char *cond_s = ev.valid
                            ? fmt_arena(arena, "(= %s %s)", ev.sym, sarrs[si].entry_elems[k])
                            : "false";
                        if (*ob_cnt_p == *ob_cap_p) {
                            uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                            Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                            if (!no) abort();
                            *obs_p = no; *ob_cap_p = nc;
                        }
                        (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                            .pc = rb_pc, .cond = cond_s, .line = line, .col = col, .kind = "rollback",
                            .expr = fmt_arena(arena, "%s[%llu] == old(%s[%llu])",
                                              fn->params[pi].name, (unsigned long long)k,
                                              fn->params[pi].name, (unsigned long long)k),
                            .desc = fmt_arena(arena,
                                              "@strong_fault_rollback violated: '%s[%llu]' not restored to entry state on fault exit",
                                              fn->params[pi].name, (unsigned long long)k),
                            .hint = "add an `errdefer` restoring the array element before mutating it"
                        };
                    }
                }
            }
        } else if (lid < lc) {
            const char *esym = fmt_arena(arena, "v_%s", fn->params[pi].name);
            const char *cond_s = pvar_valid[pi] && state[lid].valid
                ? fmt_arena(arena, "(= %s %s)", state[lid].sym, esym)
                : "false";
            if (*ob_cnt_p == *ob_cap_p) {
                uint32_t nc = *ob_cap_p ? *ob_cap_p * 2 : 32;
                Obligation *no = realloc(*obs_p, sizeof(*no) * nc);
                if (!no) abort();
                *obs_p = no; *ob_cap_p = nc;
            }
            (*obs_p)[(*ob_cnt_p)++] = (Obligation){
                .pc = rb_pc, .cond = cond_s, .line = line, .col = col, .kind = "rollback",
                .expr = fmt_arena(arena, "%s == old(%s)", fn->params[pi].name, fn->params[pi].name),
                .desc = fmt_arena(arena,
                                  "@strong_fault_rollback violated: mut parameter '%s' not restored to entry state on fault exit",
                                  fn->params[pi].name),
                .hint = pvar_valid[pi] ? "add an `errdefer` restoring the mut parameter on error exits"
                                       : "the verifier does not model rollback for this parameter type"
            };
        }
    }
}

static void invalidate_slice_src(SymVal *state, uint32_t lc, SymVal *astate,
                                 const ScalarArr *sarrs, uint32_t sa_count, uint32_t sa_idx) {
    if (sa_idx == UINT32_MAX) {
        for (uint32_t si = 0; si < sa_count; ++si) {
            if (sarrs[si].is_smt_arr) {
                astate[sarrs[si].elem_off].valid = 0;
            } else {
                for (uint64_t k = 0; k < sarrs[si].len; ++k)
                    astate[sarrs[si].elem_off + k].valid = 0;
            }
        }
        for (uint32_t li = 0; li < lc; ++li) {
            state[li].slice_arr_sym = NULL;
            state[li].slice_base_off = NULL;
            state[li].slice_src_sa = UINT32_MAX;
            state[li].checked_view_arr_sym = NULL;
            state[li].checked_view_base_off = NULL;
            state[li].checked_view_src_sa = UINT32_MAX;
            state[li].has_mut_frame = 0;
            state[li].mut_frame_sa = UINT32_MAX;
            state[li].mut_frame_arr_sym = NULL;
            state[li].mut_frame_lo = NULL;
            state[li].mut_frame_len = NULL;
        }
        return;
    }
    if (sa_idx < sa_count) {
        const ScalarArr *sa = &sarrs[sa_idx];
        if (sa->is_smt_arr) {
            astate[sa->elem_off].valid = 0;
        } else {
            for (uint64_t k = 0; k < sa->len; ++k)
                astate[sa->elem_off + k].valid = 0;
        }
    }
    for (uint32_t li = 0; li < lc; ++li) {
        if (state[li].slice_src_sa == sa_idx) {
            state[li].slice_arr_sym = NULL;
            state[li].slice_base_off = NULL;
            state[li].slice_src_sa = UINT32_MAX;
        }
        if (state[li].checked_view_src_sa == sa_idx) {
            state[li].checked_view_arr_sym = NULL;
            state[li].checked_view_base_off = NULL;
            state[li].checked_view_src_sa = UINT32_MAX;
        }
        if (state[li].has_mut_frame && state[li].mut_frame_sa == sa_idx) {
            state[li].has_mut_frame = 0;
            state[li].mut_frame_sa = UINT32_MAX;
            state[li].mut_frame_arr_sym = NULL;
            state[li].mut_frame_lo = NULL;
            state[li].mut_frame_len = NULL;
        }
    }
}

static void invalidate_mut_origin(SymVal *state, uint32_t lc, SymVal *astate,
                                  const ScalarArr *sarrs, uint32_t sa_count, uint32_t rl) {
    if (rl >= lc) {
        invalidate_slice_src(state, lc, astate, sarrs, sa_count, UINT32_MAX);
        return;
    }
    int matched = 0;
    for (uint32_t si = 0; si < sa_count; ++si) {
        if (sarrs[si].local_id == rl) {
            invalidate_slice_src(state, lc, astate, sarrs, sa_count, si);
            matched = 1;
        }
    }
    if (state[rl].slice_arr_sym && state[rl].slice_src_sa != UINT32_MAX) {
        invalidate_slice_src(state, lc, astate, sarrs, sa_count, state[rl].slice_src_sa);
        matched = 1;
    }
    if (state[rl].checked_view_arr_sym && state[rl].checked_view_src_sa != UINT32_MAX) {
        invalidate_slice_src(state, lc, astate, sarrs, sa_count, state[rl].checked_view_src_sa);
        matched = 1;
    }
    if (state[rl].has_mut_frame && state[rl].mut_frame_sa != UINT32_MAX) {
        invalidate_slice_src(state, lc, astate, sarrs, sa_count, state[rl].mut_frame_sa);
        matched = 1;
    }
    (void)matched;
    state[rl].slice_arr_sym = NULL;
    state[rl].slice_base_off = NULL;
    state[rl].slice_src_sa = UINT32_MAX;
    state[rl].checked_view_arr_sym = NULL;
    state[rl].has_mut_frame = 0;
    state[rl].mut_frame_sa = UINT32_MAX;
    state[rl].mut_frame_arr_sym = NULL;
    state[rl].mut_frame_lo = NULL;
    state[rl].mut_frame_len = NULL;
    state[rl].has_vec_arr = 0;
    state[rl].vec_arr_sym = NULL;
    state[rl].checked_view_base_off = NULL;
    state[rl].checked_view_src_sa = UINT32_MAX;
}

static const char *materialize_slice_arr(Arena *arena, FILE *df, uint32_t *sym_seq,
                                         const ScalarArr *sa, const SymVal *astate) {
    if (sa->is_smt_arr)
        return astate[sa->elem_off].valid ? astate[sa->elem_off].sym : NULL;
    if (!contract_arr_all_valid(astate, sa) || sa->len == 0) return NULL;
    char *name = fmt_arena(arena, "_sma%u", (*sym_seq)++);
    fprintf(df, "(define-fun %s () ", name);
    emit_smt_arr_sort(df, sa->elem_sort);
    fputc(' ', df);
    for (uint64_t k = sa->len; k > 0; --k) fputs("(store ", df);
    emit_smt_arr_zero(df, sa->elem_sort);
    for (uint64_t k = 0; k < sa->len; ++k)
        fprintf(df, " (_ bv%llu 64) %s)", (unsigned long long)k, astate[sa->elem_off + k].sym);
    fputs(")\n", df);
    return name;
}

static int slice_meta_from_src(Arena *arena, FILE *df, uint32_t *sym_seq,
                               const MirFunc *fn, const SymVal *state,
                               const ScalarArr *sarrs, uint32_t sa_count,
                               const SymVal *astate, const MirPath *src_path,
                               const char **arr_out, DxSort *esort_out,
                               const char **base_off_out, uint32_t *src_sa_out) {
    *arr_out = NULL;
    *base_off_out = NULL;
    *src_sa_out = UINT32_MAX;
    if (!src_path || src_path->proj_count || src_path->root_local >= fn->local_count) return 0;
    int sa_idx = find_scalar_arr(sarrs, sa_count, src_path->root_local);
    if (sa_idx >= 0) {
        const char *asym = materialize_slice_arr(arena, df, sym_seq, &sarrs[sa_idx], astate);
        if (!asym) return 0;
        *arr_out = asym;
        *esort_out = sarrs[sa_idx].elem_sort;
        *base_off_out = "(_ bv0 64)";
        *src_sa_out = (uint32_t)sa_idx;
        return 1;
    }
    SymVal sv = state[src_path->root_local];
    if (sv.slice_arr_sym) {
        *arr_out = sv.slice_arr_sym;
        *esort_out = sv.slice_elem_sort;
        *base_off_out = sv.slice_base_off ? sv.slice_base_off : "(_ bv0 64)";
        *src_sa_out = sv.slice_src_sa;
        return 1;
    }
    if (sv.has_vec_arr && sv.vec_arr_sym) {
        *arr_out = sv.vec_arr_sym;
        *esort_out = sv.vec_elem_sort;
        *base_off_out = "(_ bv0 64)";
        *src_sa_out = UINT32_MAX;
        return 1;
    }
    return 0;
}

static int sym_resolve_dyn_range(Arena *arena, const TrackedField *tfields, uint32_t tf_count,
                                 const SymVal *fstate, const MirPath *rng_path,
                                 const char *base, int is_clamp, int is_vec,
                                 const char **lo_out, const char **end_out,
                                 const char **bounds_out, const char **has_step_out,
                                 const char **removed_out) {
    if (!rng_path || rng_path->proj_count || !base) return 0;
    const char *syms[4] = {NULL, NULL, NULL, NULL};
    for (uint32_t fi = 0; fi < 4; ++fi) {
        int tfi = find_tracked_field(tfields, tf_count, rng_path->root_local, fi);
        if (tfi < 0 || !fstate[tfi].valid) return 0;
        syms[fi] = fstate[tfi].sym;
    }
    const char *zero = "(_ bv0 64)";
    const char *one = "(_ bv1 64)";
    const char *rs = syms[0], *re = syms[1], *rstep = syms[2], *rf = syms[3];
    const char *has_s = fmt_arena(arena, "(not (= (bvand %s (_ bv%u 64)) %s))", rf, MIR_SLICE_START, zero);
    const char *has_e = fmt_arena(arena, "(not (= (bvand %s (_ bv%u 64)) %s))", rf, MIR_SLICE_END, zero);
    const char *s_rel = fmt_arena(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_s, rf, MIR_SLICE_START_FROM_END, zero);
    const char *e_rel = fmt_arena(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_e, rf, MIR_SLICE_END_FROM_END, zero);
    const char *is_inc = fmt_arena(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_e, rf, MIR_SLICE_INCLUSIVE, zero);
    const char *is_cnt = fmt_arena(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_e, rf, MIR_SLICE_COUNT, zero);
    const char *has_step = fmt_arena(arena, "(not (= (bvand %s (_ bv%u 64)) %s))", rf, MIR_SLICE_STEP, zero);
    const char *non_unit_step = fmt_arena(arena, "(and %s (not (= %s %s)))", has_step, rstep, one);
    const char *zero_step = fmt_arena(arena, "(and %s (= %s %s))", has_step, rstep, zero);
    const char *u_lo = fmt_arena(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_s, rf, MIR_SLICE_UNSIGNED_START, zero);
    const char *u_hi = fmt_arena(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_e, rf, MIR_SLICE_UNSIGNED_END, zero);
    const char *lo0 = fmt_arena(arena, "(ite %s %s %s)", has_s, rs, zero);
    const char *hi0 = fmt_arena(arena, "(ite %s %s %s)", has_e, re, base);
    const char *s_ok = fmt_arena(arena, "(=> %s (bvule %s %s))", s_rel, lo0, base);
    const char *s_off = is_clamp
        ? fmt_arena(arena, "(ite %s %s %s)", u_lo, sym_slice_clamp(arena, lo0, base, 1), sym_slice_clamp(arena, lo0, base, 0))
        : lo0;
    const char *lo = fmt_arena(arena, "(ite %s (bvsub %s %s) %s)", s_rel, base, s_off, lo0);
    const char *u_lo_abs = fmt_arena(arena, "(and %s (not %s))", u_lo, s_rel);
    const char *e_ok = fmt_arena(arena, "(=> %s (bvule %s %s))", e_rel, hi0, base);
    const char *hi_abs = is_clamp
        ? fmt_arena(arena, "(ite %s (ite (and (not %s) (bvslt %s %s)) %s (ite (ite %s (bvugt %s %s) (bvsgt %s %s)) (_ bv18446744073709551615 64) (bvsub %s %s))) %s)",
                    e_rel, u_hi, hi0, zero, base, u_hi, hi0, base, hi0, base, base, hi0, hi0)
        : fmt_arena(arena, "(ite %s (bvsub %s %s) %s)", e_rel, base, hi0, hi0);
    const char *u_hi_abs = fmt_arena(arena, "(and %s (not %s))", u_hi, e_rel);
    if (is_clamp) {
        lo = fmt_arena(arena, "(ite %s %s %s)", u_lo_abs, sym_slice_clamp(arena, lo, base, 1), sym_slice_clamp(arena, lo, base, 0));
        const char *avail = fmt_arena(arena, "(bvsub %s %s)", base, lo);
        const char *hi_cnt = fmt_arena(arena, "(bvadd %s (ite %s %s %s))", lo, u_hi_abs,
                                       sym_slice_clamp(arena, hi_abs, avail, 1), sym_slice_clamp(arena, hi_abs, avail, 0));
        const char *below = fmt_arena(arena, "(ite %s (bvult %s %s) (bvslt %s %s))", u_hi_abs, hi_abs, base, hi_abs, base);
        const char *hi_adj = fmt_arena(arena, "(ite (and %s %s) (bvadd %s %s) %s)", is_inc, below, hi_abs, one, hi_abs);
        const char *hi_rng = fmt_arena(arena, "(ite %s %s %s)", u_hi_abs,
                                       sym_slice_clamp(arena, hi_adj, base, 1), sym_slice_clamp(arena, hi_adj, base, 0));
        hi_rng = fmt_arena(arena, "(ite (bvult %s %s) %s %s)", hi_rng, lo, lo, hi_rng);
        *lo_out = lo;
        *end_out = fmt_arena(arena, "(ite %s %s %s)", is_cnt, hi_cnt, hi_rng);
        *bounds_out = is_vec == 1 ? fmt_arena(arena, "(not %s)", non_unit_step)
                    : is_vec == 2 ? fmt_arena(arena, "(not %s)", zero_step) : "true";
    } else {
        const char *avail = fmt_arena(arena, "(bvsub %s %s)", base, lo);
        const char *cnt_ok = fmt_arena(arena, "(bvule %s %s)", hi_abs, avail);
        const char *inc_ok = fmt_arena(arena, "(and (bvult %s %s) (bvule %s %s))", hi_abs, base, lo, hi_abs);
        const char *exc_ok = fmt_arena(arena, "(and (bvule %s %s) (bvule %s %s))", hi_abs, base, lo, hi_abs);
        const char *hi_ok = fmt_arena(arena, "(ite %s %s (ite %s %s %s))", is_cnt, cnt_ok, is_inc, inc_ok, exc_ok);
        const char *end_v = fmt_arena(arena, "(ite %s (bvadd %s %s) (ite %s (bvadd %s %s) %s))",
                                      is_cnt, lo, hi_abs, is_inc, hi_abs, one, hi_abs);
        const char *b = fmt_arena(arena, "(and %s %s (bvule %s %s) %s)", s_ok, e_ok, lo, base, hi_ok);
        *lo_out = lo;
        *end_out = end_v;
        *bounds_out = is_vec == 1 ? fmt_arena(arena, "(and %s (not %s))", b, non_unit_step)
                    : is_vec == 2 ? fmt_arena(arena, "(and %s (not %s))", b, zero_step) : b;
    }
    if (removed_out) {
        const char *span = fmt_arena(arena, "(bvsub %s %s)", *end_out, *lo_out);
        const char *mag = fmt_arena(arena, "(ite (bvslt %s %s) (bvneg %s) %s)", rstep, zero, rstep, rstep);
        const char *safe_mag = fmt_arena(arena, "(ite (= %s %s) %s %s)", mag, zero, one, mag);
        const char *strided = fmt_arena(arena, "(ite (= %s %s) %s (bvadd %s (bvudiv (bvsub %s %s) %s)))",
                                        span, zero, zero, one, span, one, safe_mag);
        *removed_out = fmt_arena(arena, "(ite %s %s %s)", non_unit_step, strided, span);
    }
    *has_step_out = non_unit_step;
    return 1;
}

static int slice_param_sort(const MirFunc *fn, const MirParam *param, DxSort *elem_sort) {
    const MirType *ty = param->type;
    if (fn->is_unsafe || fn->assurance.has_unsafe ||
        !ty || ty->kind != MIR_TY_VIEW_SLICE)
        return 0;
    if (!((ty->access == MIR_ORIGIN_READ && param->mode == MIR_MODE_READ) ||
          (ty->access == MIR_ORIGIN_MUT && param->mode == MIR_MODE_MUT)))
        return 0;
    DxSort sort;
    if (!contract_val_sort(ty->inner, &sort) ||
        (sort.kind != DX_SORT_BOOL && (sort.kind != DX_SORT_BV ||
            (ty->inner->kind != MIR_TY_CHAR &&
             (ty->inner->kind < MIR_TY_I8 || ty->inner->kind > MIR_TY_U64)))))
        return 0;
    if (elem_sort) *elem_sort = sort;
    return 1;
}

static int dx_node_indexes_var(const DxNode *node, const char *name) {
    if (!node || !name) return 0;
    if (node->kind == DX_INDEX && node->lhs && node->lhs->kind == DX_VAR &&
        !node->lhs->is_raw_smt && node->lhs->name && !strcmp(node->lhs->name, name))
        return 1;
    return dx_node_indexes_var(node->cond, name) ||
           dx_node_indexes_var(node->lhs, name) ||
           dx_node_indexes_var(node->rhs, name);
}

static int dynamic_indexes_bound_ex(const DxNode *node, const ScalarArr *arrays, uint32_t count,
                                    int allow_ret, int allow_post, int ret_shadowed, int ret_is_slice) {
    if (!node) return 1;
    if (node->kind == DX_INDEX && node->lhs && node->lhs->mir_type &&
        (node->lhs->mir_type->kind == MIR_TY_VIEW_SLICE || node->lhs->mir_type->kind == MIR_TY_VEC)) {
        int tracked = 0;
        if (node->lhs->kind == DX_VAR && node->lhs->name && node->lhs->mir_type->kind == MIR_TY_VIEW_SLICE) {
            if (allow_ret && ret_is_slice &&
                (!strcmp(node->lhs->name, "return") || (!ret_shadowed && !strcmp(node->lhs->name, "ret")))) {
                tracked = 1;
            } else {
                for (uint32_t i = 0; i < count; ++i) {
                    if (arrays[i].entry_len_sym &&
                        (!strcmp(arrays[i].name, node->lhs->name) ||
                         (allow_post && arrays[i].is_mut_param &&
                          !strncmp(node->lhs->name, "post_", 5) &&
                          !strcmp(arrays[i].name, node->lhs->name + 5)))) {
                        tracked = 1;
                        break;
                    }
                }
            }
        }
        if (!tracked) return 0;
    }
    return dynamic_indexes_bound_ex(node->cond, arrays, count, allow_ret, allow_post, ret_shadowed, ret_is_slice) &&
           dynamic_indexes_bound_ex(node->lhs, arrays, count, allow_ret, allow_post, ret_shadowed, ret_is_slice) &&
           dynamic_indexes_bound_ex(node->rhs, arrays, count, allow_ret, allow_post, ret_shadowed, ret_is_slice);
}

WkyContractStatus verify_func_body(Arena *arena, MirModule *mod,
                                          MirFunc *fn,
                                          const ContractCallGraph *cg,
                                          int fn_idx,
                                          int eff_no_abort,
                                          int eff_total,
                                          int refine_loops, int *can_refine,
                                          unsigned char *cand_proved,
                                          unsigned char *cand_proved_req,
                                          int *cand_depth_proved,
                                          const uint32_t *inst_off,
                                          uint32_t *obs_checked_out,
                                          char proof_digest_out[65],
                                          WkyContractDiag *diag_out,
                                          char *err_buf, size_t err_cap) {
    if (fn->is_extern || fn->block_count == 0) {
        still_sha256_hex((const unsigned char *)"empty_ok", 8, proof_digest_out);
        return WKY_CONTRACT_OK;
    }
    int check_no_abort = eff_no_abort || fn->assurance.is_no_abort || fn->assurance.is_boundary;
    int check_total = eff_total || fn->assurance.is_total;
    int is_unannotated_caller = (!check_no_abort && !check_total &&
                                 !fn->requires_expr && !fn->ensures_expr &&
                                 !fn->ensures_ok_expr && !fn->ensures_err_expr &&
                                 !fn->decreases_expr && !fn->assurance.is_strong_fault_rollback);
    const char *na_chain = (!fn->assurance.is_no_abort && !fn->assurance.is_boundary && eff_no_abort)
                               ? cg_format_chain(arena, cg, fn_idx, cg->na_pred) : NULL;
    const char *tot_chain = (!fn->assurance.is_total && eff_total)
                                ? cg_format_chain(arena, cg, fn_idx, cg->tot_pred) : NULL;

    uint32_t nb = fn->block_count;
    NaturalLoop *loops = NULL;
    uint32_t loop_cnt = 0;
    char loop_err[512] = "";
    int lrc = detect_natural_loops(arena, mod, fn, check_total, is_unannotated_caller,
                                   refine_loops, can_refine, &loops, &loop_cnt, loop_err, sizeof(loop_err));
    if (lrc < 0) {
        format_contract_error(err_buf, err_cap, mod, fn->name, fn->line, fn->col,
                              loop_err[0] ? loop_err : "invalid loop @invariant/@decreases contract",
                              NULL,
                              "fix loop @invariant(...) / @decreases(...) syntax and ensure @total loops specify @decreases(...)");
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "loop", loop_err, NULL,
                             "add a valid boolean @invariant(...) and integer @decreases(...)");
        return WKY_CONTRACT_VIOLATED;
    }
    if (lrc == 0) {
        format_contract_error(err_buf, err_cap, mod, fn->name, fn->line, fn->col,
                              "loop detected inside contracted function; add @invariant(...) (and @decreases(...) for @total) or use a canonical counted for-loop (fail-closed)",
                              NULL,
                              "annotate `while`/`for` with `@invariant(...)` and `@decreases(...)`, or use a canonical counted `for` loop");
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "loop", "unverified loop", NULL,
                             "annotate the loop with @invariant(...) and @decreases(...)");
        return WKY_CONTRACT_UNSUPPORTED_LOOP;
    }

    unsigned char *color = arena_alloc(arena, nb);
    uint32_t *post = arena_alloc(arena, sizeof(*post) * nb);
    memset(color, 0, nb);
    uint32_t post_n = 0;
    if (!dfs_topo_skip(fn, 0, color, loops, loop_cnt, post, &post_n)) {
        format_contract_error(err_buf, err_cap, mod, fn->name, fn->line, fn->col,
                              "loop detected inside contracted function; irreducible loop CFG is not supported (fail-closed)",
                              NULL,
                              "use structured `while` / `for` loops with `@invariant(...)`");
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "loop", "irreducible loop", NULL,
                             "use structured while/for loops");
        return WKY_CONTRACT_UNSUPPORTED_LOOP;
    }
    uint32_t *topo = arena_alloc(arena, sizeof(*topo) * post_n);
    for (uint32_t i = 0; i < post_n; ++i) topo[i] = post[post_n - 1 - i];

    char *decls = NULL;
    size_t dsz = 0;
    FILE *df = open_memstream(&decls, &dsz);
    if (!df) {
        snprintf(err_buf, err_cap, "open_memstream failed");
        return WKY_CONTRACT_SOLVER_ERROR;
    }
    uint32_t pc = fn->param_count;
    int has_smt_arr = (fn->ret_type && fn->ret_type->kind == MIR_TY_VIEW_SLICE) ? 1 : 0;
    for (uint32_t i = 0; i < pc && !has_smt_arr; ++i) {
        const MirType *pt = fn->params[i].type;
        uint64_t alen = 0;
        if (slice_param_sort(fn, &fn->params[i], NULL) ||
            contract_scalar_arr_info(pt, &alen, NULL) ||
            vec_scalar_elem_sort(pt, NULL))
            has_smt_arr = 1;
        else if (pt && pt->kind == MIR_TY_STRUCT && pt->name) {
            const MirStruct *st = mir_find_struct(mod, pt->name);
            if (st && !st->is_opaque) {
                for (uint32_t fi = 0; fi < st->field_count; ++fi)
                    if (contract_scalar_arr_info(st->fields[fi].type, &alen, NULL) && alen > CONTRACT_SCALAR_ARR_MAX)
                        has_smt_arr = 1;
            }
        }
    }
    for (uint32_t li = 0; li < fn->local_count && !has_smt_arr; ++li) {
        const MirType *lt = fn->locals[li].type;
        uint64_t alen = 0;
        if (contract_scalar_arr_info(lt, &alen, NULL) || vec_scalar_elem_sort(lt, NULL))
            has_smt_arr = 1;
        else if (lt && lt->kind == MIR_TY_STRUCT && lt->name) {
            const MirStruct *st = mir_find_struct(mod, lt->name);
            if (st && !st->is_opaque) {
                for (uint32_t fi = 0; fi < st->field_count; ++fi)
                    if (contract_scalar_arr_info(st->fields[fi].type, &alen, NULL) && alen > CONTRACT_SCALAR_ARR_MAX)
                        has_smt_arr = 1;
            }
        }
    }
    fputs(has_smt_arr ? "(set-logic QF_AUFBV)\n" : "(set-logic QF_UFBV)\n", df);

    DxVarVec pvars_v = {0};
    ScalarArrList sal = {0};
    int *pvar_valid = pc ? arena_alloc(arena, sizeof(int) * pc) : NULL;
    uint32_t *pvar_dx_idx = pc ? arena_alloc(arena, sizeof(uint32_t) * pc) : NULL;
    for (uint32_t i = 0; i < pc; ++i) {
        DxSort s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        uint64_t sal_len = 0; DxSort sal_es = {0};
        int is_slice = slice_param_sort(fn, &fn->params[i], &sal_es);
        if (is_slice || contract_scalar_arr_info(fn->params[i].type, &sal_len, &sal_es)) {
            pvar_valid[i] = 0;
            pvar_dx_idx[i] = pvars_v.count;
            dxvarvec_push(&pvars_v, (DxVar){ .name = fn->params[i].name, .sort = s, .mir_type = fn->params[i].type });
            int is_sa = is_slice || sal_len > CONTRACT_SCALAR_ARR_MAX;
            ScalarArr sa = {
                .local_id = fn->params[i].local_id, .len = sal_len, .name = fn->params[i].name,
                .elem_sort = sal_es, .is_smt_arr = is_sa, .is_param = 1,
                .is_mut_param = (fn->params[i].mode == MIR_MODE_MUT || fn->params[i].mode == MIR_MODE_OUT)
            };
            if (is_sa) {
                char *asym = fmt_arena(arena, "v_%s", fn->params[i].name);
                sa.entry_arr_sym = asym;
                fprintf(df, "(declare-const %s ", asym);
                emit_smt_arr_sort(df, sal_es);
                fputs(")\n", df);
                if (is_slice) {
                    sa.entry_len_sym = fmt_arena(arena, "v_%s__len", fn->params[i].name);
                    fprintf(df, "(declare-const %s (_ BitVec 64))\n", sa.entry_len_sym);
                    fprintf(df, "(assert (bvsge %s (_ bv0 64)))\n", sa.entry_len_sym);
                }
            } else {
                for (uint64_t k = 0; k < sal_len; ++k) {
                    char *es = fmt_arena(arena, "v_%s__el%llu", fn->params[i].name, (unsigned long long)k);
                    sa.entry_elems[k] = es;
                    fprintf(df, "(declare-const %s ", es);
                    dx_emit_sort(df, sal_es);
                    fputs(")\n", df);
                }
            }
            sal_push(&sal, sa);
            continue;
        }
        if (fn->params[i].type && (fn->params[i].type->kind == MIR_TY_VIEW_SLICE ||
                                   fn->params[i].type->kind == MIR_TY_STRIDE ||
                                   fn->params[i].type->kind == MIR_TY_VEC)) {
            pvar_valid[i] = 0;
            pvar_dx_idx[i] = pvars_v.count;
            dxvarvec_push(&pvars_v, (DxVar){.name = fn->params[i].name, .sort = s, .mir_type = fn->params[i].type});
            fprintf(df, "(declare-const v_%s__len (_ BitVec 64))\n", fn->params[i].name);
            fprintf(df, "(assert (bvsge v_%s__len (_ bv0 64)))\n", fn->params[i].name);
            if (fn->params[i].type->kind == MIR_TY_VEC) {
                fprintf(df, "(declare-const v_%s__cap (_ BitVec 64))\n", fn->params[i].name);
                fprintf(df, "(assert (bvuge v_%s__cap v_%s__len))\n", fn->params[i].name, fn->params[i].name);
                DxSort ves;
                if (vec_scalar_elem_sort(fn->params[i].type, &ves)) {
                    fprintf(df, "(declare-const v_%s ", fn->params[i].name);
                    emit_smt_arr_sort(df, ves);
                    fputs(")\n", df);
                }
            }
            continue;
        }
        if (!contract_val_sort(fn->params[i].type, &s)) {
            pvar_valid[i] = 0;
            pvar_dx_idx[i] = UINT32_MAX;
            continue;
        }
        pvar_valid[i] = 1;
        pvar_dx_idx[i] = pvars_v.count;
        dxvarvec_push(&pvars_v, (DxVar){ .name = fn->params[i].name, .sort = s, .mir_type = fn->params[i].type });
        fprintf(df, "(declare-const v_%s ", fn->params[i].name);
        dx_emit_sort(df, s);
        fputs(")\n", df);
        if (fn->params[i].type && fn->params[i].type->kind == MIR_TY_ENUM && fn->params[i].type->name) {
            const MirEnum *en = mir_find_enum(mod, fn->params[i].type->name);
            if (en && en->variant_count > 0 && en->variant_count <= 256) {
                int all_unit = 1;
                for (uint32_t vi = 0; vi < en->variant_count; ++vi)
                    if (en->variants[vi].payload_count != 0) { all_unit = 0; break; }
                if (all_unit) {
                    fputs("(assert (or", df);
                    for (uint32_t vi = 0; vi < en->variant_count; ++vi)
                        fprintf(df, " (= v_%s (_ bv%llu 64))", fn->params[i].name, (unsigned long long)en->variants[vi].tag);
                    fputs("))\n", df);
                }
            }
        }
    }
    DxVar *pvars = pvars_v.items;
    uint32_t dx_pc = pvars_v.count;

    DxSort ret_sort = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    if (fn->ret_type && fn->ret_type->kind != MIR_TY_VOID)
        contract_val_sort(fn->ret_type, &ret_sort);
    DxSort ok_ret_sort = ret_sort, err_ret_sort = ret_sort;
    int is_result_ret = (fn->ret_type && fn->ret_type->kind == MIR_TY_RESULT);
    int ok_ret_void = 0, err_ret_void = 0;
    if (is_result_ret) {
        if (!fn->ret_type->inner || fn->ret_type->inner->kind == MIR_TY_VOID)
            ok_ret_void = 1;
        else
            (void)contract_val_sort(fn->ret_type->inner, &ok_ret_sort);
        if (!fn->ret_type->error || fn->ret_type->error->kind == MIR_TY_VOID)
            err_ret_void = 1;
        else
            (void)contract_val_sort(fn->ret_type->error, &err_ret_sort);
    }

    DxNode *req_node = NULL, *ens_node = NULL, *ens_ok_node = NULL, *ens_err_node = NULL;
    DecTuple fn_dec_tuple = {0};
    if (fn->requires_expr || fn->ensures_expr || fn->ensures_ok_expr || fn->ensures_err_expr) {
        if (!dx_compile_func_contracts(arena, mod, fn, 0, err_buf, err_cap)) {
            free(pvars_v.items); fclose(df); free(decls);
            const char *ck = fn->requires_expr ? "requires" : "ensures";
            const char *ce = fn->requires_expr ? fn->requires_expr
                                               : (fn->ensures_expr ? fn->ensures_expr : "");
            record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                 ck, ce, NULL, err_buf);
            return WKY_CONTRACT_VIOLATED;
        }
        req_node = fn->req_ast;
        ens_node = fn->ens_ast;
        ens_ok_node = fn->ens_ok_ast;
        ens_err_node = fn->ens_err_ast;
        dx_emit_undef_decls(df, req_node);
        dx_emit_undef_decls(df, ens_node);
        dx_emit_undef_decls(df, ens_ok_node);
        dx_emit_undef_decls(df, ens_err_node);
        int ret_shadowed_chk = 0;
        for (uint32_t pi = 0; pi < pc; ++pi)
            if (fn->params[pi].name && !strcmp(fn->params[pi].name, "ret")) { ret_shadowed_chk = 1; break; }
        int ret_is_slice_ok = 0;
        if (fn->ret_type && fn->ret_type->kind == MIR_TY_VIEW_SLICE) {
            DxSort r_es = {0};
            if (contract_val_sort(fn->ret_type->inner, &r_es) &&
                (r_es.kind == DX_SORT_BOOL || (r_es.kind == DX_SORT_BV &&
                    (fn->ret_type->inner->kind == MIR_TY_CHAR ||
                     (fn->ret_type->inner->kind >= MIR_TY_I8 && fn->ret_type->inner->kind <= MIR_TY_U64)))))
                ret_is_slice_ok = 1;
        }
        if (!dynamic_indexes_bound_ex(req_node, sal.items, sal.count, 0, 0, ret_shadowed_chk, ret_is_slice_ok) ||
            !dynamic_indexes_bound_ex(ens_node, sal.items, sal.count, 1, 1, ret_shadowed_chk, ret_is_slice_ok) ||
            !dynamic_indexes_bound_ex(ens_ok_node, sal.items, sal.count, 1, 1, ret_shadowed_chk, ret_is_slice_ok) ||
            !dynamic_indexes_bound_ex(ens_err_node, sal.items, sal.count, 0, 1, ret_shadowed_chk, ret_is_slice_ok)) {
            free(sal.items); free(pvars_v.items); fclose(df); free(decls);
            snprintf(err_buf, err_cap, "%s: contracts can index fixed arrays, scalar slice parameters, and returned scalar slices", fn->name);
            return WKY_CONTRACT_VIOLATED;
        }
        if (req_node && dx_has_post(req_node)) {
            free(pvars_v.items); fclose(df); free(decls);
            snprintf(err_buf, err_cap, "%s: post(...) is only allowed in @ensures(...), not @requires(...)",
                     fn->name);
            return WKY_CONTRACT_VIOLATED;
        }
        if (!fn->assurance.is_lemma && !fn->assurance.is_proof_fn && !fn->assurance.is_spec_fn) {
            int ret_shadowed = 0;
            for (uint32_t pi = 0; pi < pc; ++pi)
                if (fn->params[pi].name && !strcmp(fn->params[pi].name, "ret")) { ret_shadowed = 1; break; }
            const char *wfile = (mod && mod->source_file) ? mod->source_file
                              : (mod && mod->name ? mod->name : "<wky>");
            if (ens_node && fn->ensures_expr && !dx_mentions_any_output_ex(ens_node, ret_shadowed)) {
                fprintf(stderr,
                        "warning: %s:%u:%u: %s: @ensures(%s) does not constrain the return value or any mut/out parameter\n",
                        wfile, fn->line, fn->col, fn->name, fn->ensures_expr);
            }
            if (ens_ok_node && fn->ensures_ok_expr && !dx_mentions_any_output_ex(ens_ok_node, ret_shadowed)) {
                fprintf(stderr,
                        "warning: %s:%u:%u: %s: @ensures_ok(%s) does not constrain the return value or any mut/out parameter\n",
                        wfile, fn->line, fn->col, fn->name, fn->ensures_ok_expr);
            }
        }
    }
    if (fn->decreases_expr) {
        if (!parse_decreases_tuple(arena, mod, fn->decreases_expr, pvars, dx_pc,
                                   &fn_dec_tuple, err_buf, err_cap)) {
            free(pvars_v.items); fclose(df); free(decls);
            record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                 "termination", fn->decreases_expr, NULL, err_buf);
            return WKY_CONTRACT_VIOLATED;
        }
    }
    if (cand_depth_proved) *cand_depth_proved = 0;

    DxVarVec fvars_v = {0};
    /* Dynamically collect all flattened field/post symbols (never truncates). */
    {
        uint32_t fcap = 64;
        DxVar *tmp = malloc(sizeof(*tmp) * fcap);
        while (tmp) {
            uint32_t fc = 0;
            dx_collect_fields(arena, req_node, tmp, &fc, fcap);
            dx_collect_fields(arena, ens_node, tmp, &fc, fcap);
            dx_collect_fields(arena, ens_ok_node, tmp, &fc, fcap);
            dx_collect_fields(arena, ens_err_node, tmp, &fc, fcap);
            for (uint32_t di = 0; di < fn_dec_tuple.count; ++di)
                dx_collect_fields(arena, fn_dec_tuple.nodes[di], tmp, &fc, fcap);
            if (fc < fcap) {
                for (uint32_t i = 0; i < fc; ++i) dxvarvec_push(&fvars_v, tmp[i]);
                break;
            }
            if (fcap > (UINT32_MAX / 2u)) {
                free(tmp); free(pvars_v.items); fclose(df); free(decls);
                snprintf(err_buf, err_cap, "%s: contract field collection overflow (fail-closed)", fn->name);
                return WKY_CONTRACT_SOLVER_ERROR;
            }
            fcap *= 2;
            DxVar *nt = realloc(tmp, sizeof(*nt) * fcap);
            if (!nt) {
                free(tmp); free(pvars_v.items); fclose(df); free(decls);
                snprintf(err_buf, err_cap, "%s: out of memory collecting contract fields (fail-closed)", fn->name);
                return WKY_CONTRACT_SOLVER_ERROR;
            }
            tmp = nt;
        }
        free(tmp);
    }
    DxVar *fvars = fvars_v.items;
    uint32_t fcount = fvars_v.count;
    for (uint32_t i = 0; i < fcount; ++i) {
        if (strncmp(fvars[i].name, "post_", 5) == 0) {
            const char *rest = fvars[i].name + 5;
            const char *sep = strstr(rest, "__");
            size_t plen = sep ? (size_t)(sep - rest) : strlen(rest);
            int ok_mut_out = 0;
            for (uint32_t pi = 0; pi < pc; ++pi) {
                if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                    strlen(fn->params[pi].name) == plen &&
                    strncmp(fn->params[pi].name, rest, plen) == 0) {
                    ok_mut_out = 1;
                    break;
                }
            }
            if (!ok_mut_out) {
                free(fvars_v.items); free(pvars_v.items); fclose(df); free(decls);
                snprintf(err_buf, err_cap,
                         "%s: post(%.*s...) requires a `mut` or `out` parameter",
                         fn->name, (int)plen, rest);
                return WKY_CONTRACT_VIOLATED;
            }
            continue;
        }
        if (fvars[i].mir_type && fvars[i].mir_type->kind == MIR_TY_ARRAY) continue;
        int slice_len_declared = 0;
        for (uint32_t pi = 0; pi < pc; ++pi) {
            const MirType *param = fn->params[pi].type;
            if (param && (param->kind == MIR_TY_VIEW_SLICE || param->kind == MIR_TY_STRIDE ||
                          param->kind == MIR_TY_VEC) &&
                (!strcmp(fmt_arena(arena, "%s__len", fn->params[pi].name), fvars[i].name) ||
                 (param->kind == MIR_TY_VEC &&
                  !strcmp(fmt_arena(arena, "%s__cap", fn->params[pi].name), fvars[i].name)))) {
                slice_len_declared = 1;
                break;
            }
        }
        if (slice_len_declared) continue;
        fprintf(df, "(declare-const v_%s ", fvars[i].name);
        dx_emit_sort(df, fvars[i].sort);
        fputs(")\n", df);
    }

    /* Dynamically track scalar/bool/float fields of param structs, local structs,
     * global structs, AND fixed-size arrays [N]S (N <= 64) of structs! */
    TrackedFieldList tfl = {0};
    for (uint32_t pi = 0; pi < pc; ++pi) {
        const MirType *pt = fn->params[pi].type;
        if (pt && pt->kind == MIR_TY_ARRAY && pt->inner && pt->inner->kind == MIR_TY_STRUCT &&
            pt->array_len <= 64 && mir_type_has_inv(mod, pt)) {
            const MirStruct *st = mir_find_struct(mod, pt->inner->name);
            if (!st || st->is_opaque) continue;
            for (uint64_t ei = 0; ei < pt->array_len; ++ei) {
                for (uint32_t fi = 0; fi < st->field_count; ++fi) {
                    DxSort fs;
                    if (!contract_val_sort(st->fields[fi].type, &fs) ||
                        (fs.kind != DX_SORT_BV && fs.kind != DX_SORT_BOOL && fs.kind != DX_SORT_FLOAT))
                        continue;
                    char *esym = fmt_arena(arena, "v_%s_%llu__%s", fn->params[pi].name,
                                           (unsigned long long)ei, st->fields[fi].name);
                    fprintf(df, "(declare-const %s ", esym);
                    dx_emit_sort(df, fs);
                    fputs(")\n", df);
                    tfl_push(&tfl, (TrackedField){
                        .local_id = fn->params[pi].local_id, .field_idx = fi,
                        .has_elem_idx = 1, .elem_idx = ei,
                        .param_name = fn->params[pi].name, .field_name = st->fields[fi].name,
                        .entry_sym = esym, .sort = fs,
                        .is_mut_param = (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT),
                        .is_param = 1
                    });
                }
            }
            continue;
        }
        if (!pt || pt->kind != MIR_TY_STRUCT || !pt->name) continue;
        const MirStruct *st = mir_find_struct(mod, pt->name);
        if (!st || st->is_opaque) continue;
        for (uint32_t fi = 0; fi < st->field_count; ++fi) {
            uint64_t f_alen = 0; DxSort f_aes = {0};
            if (contract_scalar_arr_info(st->fields[fi].type, &f_alen, &f_aes)) {
                char *flat = fmt_arena(arena, "%s__%s", fn->params[pi].name, st->fields[fi].name);
                int is_sa = (f_alen > CONTRACT_SCALAR_ARR_MAX);
                ScalarArr sa = {
                    .local_id = fn->params[pi].local_id, .len = f_alen, .name = flat,
                    .elem_sort = f_aes, .is_smt_arr = is_sa, .is_param = 1,
                    .is_mut_param = (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT),
                    .has_field_idx = 1, .field_idx = fi, .field_name = st->fields[fi].name
                };
                if (is_sa) {
                    char *asym = fmt_arena(arena, "v_%s", flat);
                    sa.entry_arr_sym = asym;
                    fprintf(df, "(declare-const %s ", asym);
                    emit_smt_arr_sort(df, f_aes);
                    fputs(")\n", df);
                } else {
                    for (uint64_t k = 0; k < f_alen; ++k) {
                        char *es = fmt_arena(arena, "v_%s__el%llu", flat, (unsigned long long)k);
                        sa.entry_elems[k] = es;
                        fprintf(df, "(declare-const %s ", es);
                        dx_emit_sort(df, f_aes);
                        fputs(")\n", df);
                    }
                }
                sal_push(&sal, sa);
                continue;
            }
            DxSort fs;
            if (!contract_val_sort(st->fields[fi].type, &fs) ||
                (fs.kind != DX_SORT_BV && fs.kind != DX_SORT_BOOL && fs.kind != DX_SORT_FLOAT))
                continue;
            char *flat = fmt_arena(arena, "%s__%s", fn->params[pi].name, st->fields[fi].name);
            int already_decl = 0;
            for (uint32_t k = 0; k < fcount; ++k) {
                if (!strcmp(fvars[k].name, flat)) { already_decl = 1; break; }
            }
            char *esym = fmt_arena(arena, "v_%s", flat);
            if (!already_decl) {
                fprintf(df, "(declare-const %s ", esym);
                dx_emit_sort(df, fs);
                fputs(")\n", df);
            }
            tfl_push(&tfl, (TrackedField){
                .local_id = fn->params[pi].local_id, .field_idx = fi,
                .param_name = fn->params[pi].name, .field_name = st->fields[fi].name,
                .entry_sym = esym, .sort = fs,
                .is_mut_param = (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT),
                .is_param = 1
            });
        }
    }
    for (uint32_t li = 0; li < fn->local_count; ++li) {
        const MirLocal *loc = &fn->locals[li];
        if (loc->is_param || !loc->type) continue;
        const MirType *lt = loc->type;
        uint64_t sal_len = 0; DxSort sal_es = {0};
        if (contract_scalar_arr_info(lt, &sal_len, &sal_es)) {
            int is_sa = (sal_len > CONTRACT_SCALAR_ARR_MAX);
            ScalarArr sa = {
                .local_id = li, .len = sal_len, .name = loc->name,
                .elem_sort = sal_es, .is_smt_arr = is_sa, .is_param = loc->is_global ? 1 : 0, .is_mut_param = 0
            };
            if (loc->is_global) {
                if (is_sa) {
                    char *asym = fmt_arena(arena, "_gla%u", li);
                    sa.entry_arr_sym = asym;
                    fprintf(df, "(declare-const %s ", asym);
                    emit_smt_arr_sort(df, sal_es);
                    fputs(")\n", df);
                } else {
                    for (uint64_t k = 0; k < sal_len; ++k) {
                        char *es = fmt_arena(arena, "_gla%u_%llu", li, (unsigned long long)k);
                        sa.entry_elems[k] = es;
                        fprintf(df, "(declare-const %s ", es);
                        dx_emit_sort(df, sal_es);
                        fputs(")\n", df);
                    }
                }
            }
            sal_push(&sal, sa);
            continue;
        }
        if (lt->kind == MIR_TY_ARRAY && lt->inner && lt->inner->kind == MIR_TY_STRUCT &&
            lt->array_len <= 64 && mir_type_has_inv(mod, lt)) {
            const MirStruct *st = mir_find_struct(mod, lt->inner->name);
            if (!st || st->is_opaque) continue;
            for (uint64_t ei = 0; ei < lt->array_len; ++ei) {
                for (uint32_t fi = 0; fi < st->field_count; ++fi) {
                    DxSort fs;
                    if (!contract_val_sort(st->fields[fi].type, &fs) ||
                        (fs.kind != DX_SORT_BV && fs.kind != DX_SORT_BOOL && fs.kind != DX_SORT_FLOAT))
                        continue;
                    char *esym = NULL;
                    if (loc->is_global) {
                        esym = fmt_arena(arena, "_gl%u_%llu_%u", li, (unsigned long long)ei, fi);
                        fprintf(df, "(declare-const %s ", esym);
                        dx_emit_sort(df, fs);
                        fputs(")\n", df);
                    }
                    tfl_push(&tfl, (TrackedField){
                        .local_id = li, .field_idx = fi,
                        .has_elem_idx = 1, .elem_idx = ei,
                        .param_name = loc->name, .field_name = st->fields[fi].name,
                        .entry_sym = esym, .sort = fs,
                        .is_mut_param = 0, .is_param = loc->is_global ? 1 : 0
                    });
                }
            }
            continue;
        }
        if (lt->kind != MIR_TY_STRUCT || !lt->name) continue;
        const MirStruct *st = mir_find_struct(mod, lt->name);
        if (!st || st->is_opaque) continue;
        for (uint32_t fi = 0; fi < st->field_count; ++fi) {
            uint64_t f_alen = 0; DxSort f_aes = {0};
            if (contract_scalar_arr_info(st->fields[fi].type, &f_alen, &f_aes)) {
                int is_sa = (f_alen > CONTRACT_SCALAR_ARR_MAX);
                ScalarArr sa = {
                    .local_id = li, .len = f_alen,
                    .name = fmt_arena(arena, "%s__%s", loc->name, st->fields[fi].name),
                    .elem_sort = f_aes, .is_smt_arr = is_sa, .is_param = loc->is_global ? 1 : 0, .is_mut_param = 0,
                    .has_field_idx = 1, .field_idx = fi, .field_name = st->fields[fi].name
                };
                if (loc->is_global) {
                    if (is_sa) {
                        char *asym = fmt_arena(arena, "_gla%u_%u", li, fi);
                        sa.entry_arr_sym = asym;
                        fprintf(df, "(declare-const %s ", asym);
                        emit_smt_arr_sort(df, f_aes);
                        fputs(")\n", df);
                    } else {
                        for (uint64_t k = 0; k < f_alen; ++k) {
                            char *es = fmt_arena(arena, "_gla%u_%u_%llu", li, fi, (unsigned long long)k);
                            sa.entry_elems[k] = es;
                            fprintf(df, "(declare-const %s ", es);
                            dx_emit_sort(df, f_aes);
                            fputs(")\n", df);
                        }
                    }
                }
                sal_push(&sal, sa);
                continue;
            }
            DxSort fs;
            if (!contract_val_sort(st->fields[fi].type, &fs) ||
                (fs.kind != DX_SORT_BV && fs.kind != DX_SORT_BOOL && fs.kind != DX_SORT_FLOAT))
                continue;
            char *esym = NULL;
            if (loc->is_global) {
                esym = fmt_arena(arena, "_gl%u_%u", li, fi);
                fprintf(df, "(declare-const %s ", esym);
                dx_emit_sort(df, fs);
                fputs(")\n", df);
            }
            tfl_push(&tfl, (TrackedField){
                .local_id = li, .field_idx = fi,
                .param_name = loc->name, .field_name = st->fields[fi].name,
                .entry_sym = esym, .sort = fs,
                .is_mut_param = 0, .is_param = loc->is_global ? 1 : 0
            });
        }
    }
    TrackedField *tfields = tfl.items;
    uint32_t tf_count = tfl.count;
    ScalarArr *sarrs = sal.items;
    uint32_t sa_count = sal.count;
    uint32_t sa_elems = sal.total_elems;

    SubstVec req_sv = {0};
    for (uint32_t si = 0; si < sa_count; ++si) {
        if (!sarrs[si].is_param || !sarrs[si].name) continue;
        push_arr_entry_subst(arena, &req_sv, sarrs[si].name, &sarrs[si]);
    }

    QuantAssumVec qassums = {0};
    typedef struct {
        const char *arr_sym;
        const char *len_sym;
        const char *needle_sym;
        const char *cnt_sym;
        const char *pc_sym;
    } SortCountSnap;
    typedef struct {
        const char *prev_arr;
        const char *next_arr;
        const char *lo_sym;
        const char *hi_sym;
    } SortPermEdge;
    SortCountSnap *sc_snaps = NULL;
    uint32_t sc_cnt = 0, sc_cap = 0;
    SortPermEdge *sp_edges = NULL;
    uint32_t sp_cnt = 0, sp_cap = 0;
    StrVec idx_terms = {0};
    strvec_push_unique(&idx_terms, "(_ bv0 64)");
    strvec_push_unique(&idx_terms, "(_ bv1 64)");
    size_t pre_req_decls_len = 0;
    size_t req_decls_len = 0;
    if (req_node) {
        fflush(df);
        pre_req_decls_len = dsz;
        if (dx_has_forall(req_node) && !dx_has_exists(req_node)) {
            DxSubst *rs_cp = clone_substs_arena(arena, req_sv.subs, req_sv.count);
            qavec_push(&qassums, (QuantAssum){
                .is_prefix_arr = 0, .pc_sym = "true",
                .node = req_node, .subs = rs_cp, .sub_cnt = req_sv.count
            });
            collect_dx_index_terms(arena, req_node, req_sv.subs, req_sv.count, &idx_terms);
            const char *seed_t[2] = { "(_ bv0 64)", "(_ bv1 64)" };
            char qerr[256] = "";
            if (!dx_instantiate_forall_assume(arena, req_node, "v_", req_sv.subs, req_sv.count,
                                              "true", seed_t, 2, df, qerr, sizeof(qerr))) {
                strvec_free(&idx_terms); free(qassums.items);
                substvec_free(&req_sv); free(sal.items); free(tfl.items); free(fvars_v.items); free(pvars_v.items);
                fclose(df); free(decls);
                format_contract_error(err_buf, err_cap, mod, fn->name, fn->line, fn->col,
                                      qerr[0] ? qerr : "invalid forall(...) in @requires", NULL,
                                      "place forall(...) at top level or inside '&&'");
                return WKY_CONTRACT_VIOLATED;
            }
        } else if (dx_has_exists(req_node)) {
            const char *exs[16]; uint32_t exc = 0;
            uint32_t rseq = 900000u;
            char qerr[256] = "";
            if (!dx_skolemize_exists_assume(arena, req_node, "v_", req_sv.subs, req_sv.count,
                                            "true", df, &rseq, exs, &exc, 16, qerr, sizeof(qerr))) {
                strvec_free(&idx_terms); free(qassums.items);
                substvec_free(&req_sv); free(sal.items); free(tfl.items); free(fvars_v.items); free(pvars_v.items);
                fclose(df); free(decls);
                format_contract_error(err_buf, err_cap, mod, fn->name, fn->line, fn->col,
                                      qerr[0] ? qerr : "invalid exists(...) in @requires", NULL,
                                      "place exists(...) at top level or inside '&&'");
                return WKY_CONTRACT_VIOLATED;
            }
            for (uint32_t ei = 0; ei < exc; ++ei)
                strvec_push_unique(&idx_terms, exs[ei]);
        } else {
            fputs("(assert ", df);
            dx_emit_smt(df, req_node, "v_", req_sv.subs, req_sv.count);
            fputs(")\n", df);
        }
        fflush(df);
        req_decls_len = dsz;
    }
    const char **fn_dec_smts = NULL;
    if (fn_dec_tuple.count > 0) {
        fn_dec_smts = arena_alloc(arena, sizeof(*fn_dec_smts) * fn_dec_tuple.count);
        for (uint32_t di = 0; di < fn_dec_tuple.count; ++di)
            fn_dec_smts[di] = dx_to_smt_measure66_str(arena, fn_dec_tuple.nodes[di], NULL, 0);
    }

    StrVec uf_names = {0};

    EdgeState **in_edges = arena_alloc(arena, sizeof(*in_edges) * nb);
    uint32_t *in_cap = arena_alloc(arena, sizeof(*in_cap) * nb);
    uint32_t *in_cnt = arena_alloc(arena, sizeof(*in_cnt) * nb);
    memset(in_edges, 0, sizeof(*in_edges) * nb);
    memset(in_cap, 0, sizeof(*in_cap) * nb);
    memset(in_cnt, 0, sizeof(*in_cnt) * nb);

    Obligation *obs = NULL;
    uint32_t ob_cnt = 0, ob_cap = 0;
    uint32_t qa_last_q = 0, qa_last_i = 0;
    int qa_emitting = 0;
    #define PUSH_OB_EX(pc_s, cond_s, ln, cl, knd, ex, dsc, hnt) do { \
        if (!qa_emitting && qassums.count > 0 && idx_terms.count > 0 && \
            (qassums.count != qa_last_q || idx_terms.count != qa_last_i)) { \
            qa_emitting = 1; \
            emit_quant_assums_at(arena, df, qassums.items, qassums.count, \
                                 idx_terms.items, idx_terms.count, 1, err_buf, err_cap); \
            qa_last_q = qassums.count; \
            qa_last_i = idx_terms.count; \
            qa_emitting = 0; \
        } \
        fflush(df); \
        if (ob_cnt == ob_cap) { \
            uint32_t nc = ob_cap ? ob_cap * 2 : 32; \
            Obligation *no = realloc(obs, sizeof(*no) * nc); \
            if (!no) { fclose(df); free(decls); free(obs); snprintf(err_buf, err_cap, "OOM"); return WKY_CONTRACT_SOLVER_ERROR; } \
            obs = no; ob_cap = nc; \
        } \
        obs[ob_cnt++] = (Obligation){ .pc = (pc_s), .cond = (cond_s), .line = (ln), .col = (cl), \
                                      .kind = (knd), .expr = (ex), .desc = (dsc), .hint = (hnt), \
                                      .decl_len = dsz }; \
    } while (0)

    uint32_t sym_seq = 0;
    uint32_t lc = fn->local_count;

    for (uint32_t ti = 0; ti < post_n; ++ti) {
        uint32_t bi = topo[ti];
        const MirBlock *blk = &fn->blocks[bi];
        SymVal *state = lc ? arena_alloc(arena, sizeof(*state) * lc) : NULL;
        if (lc) {
            memset(state, 0, sizeof(*state) * lc);
            for (uint32_t li = 0; li < lc; ++li) {
                state[li].slice_src_sa = UINT32_MAX;
                state[li].checked_view_src_sa = UINT32_MAX;
                state[li].mut_frame_sa = UINT32_MAX;
            }
        }
        SymVal *fstate = tf_count ? arena_alloc(arena, sizeof(*fstate) * tf_count) : NULL;
        if (tf_count) memset(fstate, 0, sizeof(*fstate) * tf_count);
        SymVal *astate = sa_elems ? arena_alloc(arena, sizeof(*astate) * sa_elems) : NULL;
        if (sa_elems) memset(astate, 0, sizeof(*astate) * sa_elems);
        unsigned char *mut_loan = lc ? arena_alloc(arena, sizeof(*mut_loan) * lc) : NULL;
        if (lc) memset(mut_loan, 0, lc);

        const char *pc_sym = "true";
        if (bi == 0) {
            for (uint32_t pi = 0; pi < pc; ++pi) {
                if (!pvar_valid[pi]) continue;
                uint32_t lid = fn->params[pi].local_id;
                if (lid < lc) {
                    state[lid] = (SymVal){
                        .sym = fmt_arena(arena, "v_%s", fn->params[pi].name),
                        .sort = pvars[pvar_dx_idx[pi]].sort,
                        .valid = 1
                    };
                }
            }
            for (uint32_t fi = 0; fi < tf_count; ++fi) {
                if (!tfields[fi].is_param) continue;
                fstate[fi] = (SymVal){
                    .sym = tfields[fi].entry_sym,
                    .sort = tfields[fi].sort,
                    .valid = 1
                };
            }
            for (uint32_t pi = 0; pi < pc; ++pi) {
                if (!fn->params[pi].type) continue;
                MirTypeKind pk = fn->params[pi].type->kind;
                if (pk != MIR_TY_VIEW_SLICE && pk != MIR_TY_STRIDE && pk != MIR_TY_VEC) continue;
                const char *vlen_s = fmt_arena(arena, "v_%s__len", fn->params[pi].name);
                if (pk == MIR_TY_VEC) {
                    DxSort ves = {0};
                    int hva = vec_scalar_elem_sort(fn->params[pi].type, &ves);
                    state[fn->params[pi].local_id] = (SymVal){
                        .sym = vlen_s, .sort = slice_len_sort, .valid = 0,
                        .has_vec_meta = 1,
                        .vec_len = vlen_s,
                        .vec_cap = fmt_arena(arena, "v_%s__cap", fn->params[pi].name),
                        .has_vec_arr = hva,
                        .vec_arr_sym = hva ? fmt_arena(arena, "v_%s", fn->params[pi].name) : NULL,
                        .vec_elem_sort = ves,
                        .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX,
                        .mut_frame_sa = UINT32_MAX
                    };
                } else {
                    state[fn->params[pi].local_id] = (SymVal){
                        .sym = vlen_s, .sort = slice_len_sort, .valid = 1, .is_slice_len = 1
                    };
                }
            }
            for (uint32_t si = 0; si < sa_count; ++si) {
                if (!sarrs[si].is_param) continue;
                if (sarrs[si].entry_len_sym) {
                    state[sarrs[si].local_id] = (SymVal){
                        .sym = sarrs[si].entry_len_sym,
                        .sort = slice_len_sort, .valid = 1, .is_slice_len = 1,
                        .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX,
                        .mut_frame_sa = UINT32_MAX
                    };
                }
                if (sarrs[si].is_smt_arr) {
                    astate[sarrs[si].elem_off] = (SymVal){
                        .sym = sarrs[si].entry_arr_sym,
                        .sort = sarrs[si].elem_sort,
                        .valid = 1,
                        .is_smt_arr = 1
                    };
                } else {
                    for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                        astate[sarrs[si].elem_off + k] = (SymVal){
                            .sym = sarrs[si].entry_elems[k],
                            .sort = sarrs[si].elem_sort,
                            .valid = 1
                        };
                    }
                }
            }
            /* Assume struct @inv on non-out params and globals at entry (checked at all callers/constructors). */
            for (uint32_t pi = 0; pi < pc; ++pi) {
                if (fn->params[pi].mode == MIR_MODE_OUT) continue;
                if (fn->params[pi].refinement_name && fn->params[pi].local_id < lc &&
                    state[fn->params[pi].local_id].valid) {
                    emit_refinement_cond(arena, mod, fn->params[pi].refinement_name,
                                         state[fn->params[pi].local_id], df, &obs, &ob_cnt, &ob_cap,
                                         "true", 1, fn->line, fn->col, "param entry", err_buf, err_cap);
                }
                emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, "true",
                               fn->params[pi].local_id, fn->params[pi].type, 0, 0,
                               tfields, tf_count, fstate, 1, fn->line, fn->col, "param entry");
            }
            /* Seed known global initializers: all scalar globals in __wky_globals_init (which
             * runs once before user code), plus immutable const globals in every function. */
            int is_globals_init = (fn->name && !strcmp(fn->name, "__wky_globals_init"));
            for (uint32_t li = 0; li < lc; ++li) {
                if (!fn->locals[li].is_global || !fn->locals[li].name || state[li].valid) continue;
                const MirGlobal *g = NULL;
                for (const MirGlobal *gg = mod->globals; gg; gg = gg->next) {
                    if (gg->name && !strcmp(gg->name, fn->locals[li].name)) { g = gg; break; }
                }
                if (!g) continue;
                if (!is_globals_init && !(g->is_const && g->init_kind != 0)) continue;
                DxSort gs;
                if (!contract_val_sort(fn->locals[li].type, &gs)) continue;
                if (gs.kind == DX_SORT_BOOL &&
                    (g->init_kind == 1 || (is_globals_init && g->init_kind == 0))) {
                    int bval = (g->init_kind == 1) ? (g->init_int != 0) : 0;
                    state[li] = (SymVal){ .sym = bval ? "true" : "false", .sort = gs, .valid = 1 };
                } else if (gs.kind == DX_SORT_BV &&
                           (g->init_kind == 1 || (is_globals_init && g->init_kind == 0))) {
                    uint32_t w = gs.width ? gs.width : 64u;
                    const char *csym = NULL;
                    if (g->init_kind == 0) {
                        csym = fmt_arena(arena, "(_ bv0 %u)", w);
                    } else if (w == 128u && g->has_init_int_hi) {
                        unsigned __int128 uv = (((unsigned __int128)g->init_int_hi) << 64) |
                                               (unsigned __int128)(uint64_t)g->init_int;
                        char buf[48]; char *p = buf + sizeof(buf) - 1; *p = '\0';
                        if (uv == 0) *--p = '0';
                        else while (uv > 0) { *--p = (char)('0' + (uv % 10u)); uv /= 10u; }
                        csym = fmt_arena(arena, "(_ bv%s 128)", p);
                    } else {
                        uint64_t uval = (uint64_t)g->init_int;
                        if (w < 64u) uval &= ((1ULL << w) - 1ULL);
                        else if (w == 128u && gs.is_signed && g->init_int < 0) {
                            unsigned __int128 uv = (unsigned __int128)(__int128)g->init_int;
                            char buf[48]; char *p = buf + sizeof(buf) - 1; *p = '\0';
                            while (uv > 0) { *--p = (char)('0' + (uv % 10u)); uv /= 10u; }
                            csym = fmt_arena(arena, "(_ bv%s 128)", p);
                        }
                        if (!csym) csym = fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)uval, w);
                    }
                    state[li] = (SymVal){ .sym = csym, .sort = gs, .valid = 1 };
                }
            }
            for (uint32_t li = 0; li < lc; ++li) {
                if (fn->locals[li].is_global && mir_type_has_inv(mod, fn->locals[li].type)) {
                    emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, "true",
                                   li, fn->locals[li].type, 0, 0,
                                   tfields, tf_count, fstate, 1, fn->line, fn->col, "global entry");
                }
            }
            if (req_node) {
                fflush(df);
                req_decls_len = dsz;
            }
        } else if (in_cnt[bi] == 0) {
            continue; /* unreachable */
        } else if (in_cnt[bi] == 1) {
            pc_sym = in_edges[bi][0].cond;
            if (lc) memcpy(state, in_edges[bi][0].exit_state, sizeof(*state) * lc);
            if (tf_count) memcpy(fstate, in_edges[bi][0].exit_fields, sizeof(*fstate) * tf_count);
            if (sa_elems && in_edges[bi][0].exit_arrs) memcpy(astate, in_edges[bi][0].exit_arrs, sizeof(*astate) * sa_elems);
            if (lc && in_edges[bi][0].exit_mut_loan) memcpy(mut_loan, in_edges[bi][0].exit_mut_loan, lc);
        } else {
            uint32_t ec = in_cnt[bi];
            char *pc_name = fmt_arena(arena, "_pc_b%u", bi);
            fprintf(df, "(define-fun %s () Bool (or", pc_name);
            for (uint32_t ei = 0; ei < ec; ++ei) fprintf(df, " %s", in_edges[bi][ei].cond);
            fputs("))\n", df);
            pc_sym = pc_name;

            for (uint32_t li = 0; li < lc; ++li) {
                int all_valid = 1, all_same = 1;
                SymVal first = in_edges[bi][0].exit_state[li];
                const char *checked_view_len = first.checked_view_len;
                const char *checked_opt_i64 = first.checked_opt_i64;
                const char *checked_tlen0 = first.checked_tuple_len0;
                const char *checked_tlen1 = first.checked_tuple_len1;
                const char *split_l = first.split_left_len;
                const char *split_r = first.split_right_len;
                int is_checked_split = first.is_checked_split;
                const char *cv_arr = first.checked_view_arr_sym;
                DxSort cv_esort = first.checked_view_elem_sort;
                const char *cv_off = first.checked_view_base_off;
                uint32_t cv_sa = first.checked_view_src_sa;
                int saw_nonzero_opt = 0;
                int opt_meta_init = 0;
                int res_ok_init = 0, res_ok_valid = 1, res_ok_same = 1;
                const char *res_ok_sym0 = NULL;
                DxSort res_ok_sort = {0};
                int res_err_init = 0, res_err_valid = 1, res_err_same = 1;
                const char *res_err_sym0 = NULL;
                DxSort res_err_sort = {0};
                for (uint32_t ei = 0; ei < ec; ++ei) {
                    SymVal ev = in_edges[bi][ei].exit_state[li];
                    if (!ev.valid) { all_valid = 0; break; }
                    if (ev.sym != first.sym && strcmp(ev.sym, first.sym) != 0) all_same = 0;
                    if (!dx_sorts_equal(ev.sort, first.sort) || ev.is_slice_len != first.is_slice_len ||
                        ev.is_checked_view != first.is_checked_view ||
                        ev.is_result_val != first.is_result_val) {
                        all_valid = 0;
                        break;
                    }
                    if (ev.is_result_val) {
                        int is_err_tag = ev.sym && !strcmp(ev.sym, "(_ bv0 64)");
                        int is_ok_tag = ev.sym && !strcmp(ev.sym, "(_ bv1 64)");
                        if (!is_err_tag) {
                            if (!ev.res_ok_valid || !ev.res_ok_sym) {
                                res_ok_valid = 0;
                            } else if (!res_ok_init) {
                                res_ok_init = 1;
                                res_ok_sym0 = ev.res_ok_sym;
                                res_ok_sort = ev.res_ok_sort;
                            } else if (!dx_sorts_equal(ev.res_ok_sort, res_ok_sort)) {
                                res_ok_valid = 0;
                            } else if (ev.res_ok_sym != res_ok_sym0 && strcmp(ev.res_ok_sym, res_ok_sym0) != 0) {
                                res_ok_same = 0;
                            }
                        }
                        if (!is_ok_tag) {
                            if (!ev.res_err_valid || !ev.res_err_sym) {
                                res_err_valid = 0;
                            } else if (!res_err_init) {
                                res_err_init = 1;
                                res_err_sym0 = ev.res_err_sym;
                                res_err_sort = ev.res_err_sort;
                            } else if (!dx_sorts_equal(ev.res_err_sort, res_err_sort)) {
                                res_err_valid = 0;
                            } else if (ev.res_err_sym != res_err_sym0 && strcmp(ev.res_err_sym, res_err_sym0) != 0) {
                                res_err_same = 0;
                            }
                        }
                    }
                    if (ev.is_checked_view) {
                        int is_none = ev.sym && !strcmp(ev.sym, "(_ bv0 64)");
                        if (!is_none) {
                            saw_nonzero_opt = 1;
                            if (!opt_meta_init) {
                                opt_meta_init = 1;
                                checked_view_len = ev.checked_view_len;
                                checked_opt_i64 = ev.checked_opt_i64;
                                checked_tlen0 = ev.checked_tuple_len0;
                                checked_tlen1 = ev.checked_tuple_len1;
                                split_l = ev.split_left_len;
                                split_r = ev.split_right_len;
                                is_checked_split = ev.is_checked_split;
                                cv_arr = ev.checked_view_arr_sym;
                                cv_esort = ev.checked_view_elem_sort;
                                cv_off = ev.checked_view_base_off;
                                cv_sa = ev.checked_view_src_sa;
                            } else {
                                if (ev.checked_view_len != checked_view_len) checked_view_len = NULL;
                                if (ev.checked_opt_i64 != checked_opt_i64) checked_opt_i64 = NULL;
                                if (ev.checked_tuple_len0 != checked_tlen0) checked_tlen0 = NULL;
                                if (ev.checked_tuple_len1 != checked_tlen1) checked_tlen1 = NULL;
                                if (ev.is_checked_split != is_checked_split ||
                                    ev.split_left_len != split_l || ev.split_right_len != split_r) {
                                    is_checked_split = 0; split_l = NULL; split_r = NULL;
                                }
                                if (ev.checked_view_arr_sym != cv_arr ||
                                    !dx_sorts_equal(ev.checked_view_elem_sort, cv_esort) ||
                                    ev.checked_view_base_off != cv_off ||
                                    ev.checked_view_src_sa != cv_sa) {
                                    cv_arr = NULL; cv_off = NULL; cv_sa = UINT32_MAX;
                                }
                            }
                        }
                    } else {
                        if (ev.checked_view_len != checked_view_len) checked_view_len = NULL;
                        checked_opt_i64 = NULL;
                        checked_tlen0 = NULL;
                        checked_tlen1 = NULL;
                        is_checked_split = 0; split_l = NULL; split_r = NULL;
                        cv_arr = NULL; cv_off = NULL; cv_sa = UINT32_MAX;
                    }
                }
                if (first.is_checked_view && !saw_nonzero_opt) {
                    checked_view_len = NULL; checked_opt_i64 = NULL;
                    checked_tlen0 = NULL; checked_tlen1 = NULL;
                    is_checked_split = 0; split_l = NULL; split_r = NULL;
                    cv_arr = NULL; cv_off = NULL; cv_sa = UINT32_MAX;
                }
                /* Merge slice backing array metadata (compatible iff same array/sort/src_sa). */
                const char *m_sarr = first.slice_arr_sym;
                DxSort m_sesort = first.slice_elem_sort;
                uint32_t m_ssa = first.slice_src_sa;
                const char *m_soff = first.slice_base_off;
                int soff_same = 1;
                if (all_valid && m_sarr) {
                    for (uint32_t ei = 0; ei < ec; ++ei) {
                        SymVal ev = in_edges[bi][ei].exit_state[li];
                        if (!ev.slice_arr_sym || strcmp(ev.slice_arr_sym, m_sarr) != 0 ||
                            !dx_sorts_equal(ev.slice_elem_sort, m_sesort) ||
                            ev.slice_src_sa != m_ssa || !ev.slice_base_off) {
                            m_sarr = NULL; m_soff = NULL; m_ssa = UINT32_MAX; break;
                        }
                        if (strcmp(ev.slice_base_off, m_soff) != 0) soff_same = 0;
                    }
                    if (m_sarr && !soff_same) {
                        char *oname = fmt_arena(arena, "_so%u", sym_seq++);
                        fprintf(df, "(define-fun %s () (_ BitVec 64) ", oname);
                        for (uint32_t ei = 0; ei + 1 < ec; ++ei)
                            fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, in_edges[bi][ei].exit_state[li].slice_base_off);
                        fputs(in_edges[bi][ec - 1].exit_state[li].slice_base_off, df);
                        for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                        fputs(")\n", df);
                        m_soff = oname;
                    }
                } else {
                    m_sarr = NULL; m_soff = NULL; m_ssa = UINT32_MAX;
                }
                if (all_valid) {
                    if (all_same) {
                        state[li] = first;
                    } else {
                        char *mname = fmt_arena(arena, "_m%u", sym_seq++);
                        fprintf(df, "(define-fun %s () ", mname);
                        dx_emit_sort(df, first.sort);
                        fputc(' ', df);
                        for (uint32_t ei = 0; ei + 1 < ec; ++ei)
                            fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, in_edges[bi][ei].exit_state[li].sym);
                        fputs(in_edges[bi][ec - 1].exit_state[li].sym, df);
                        for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                        fputs(")\n", df);
                        state[li] = first;
                        state[li].sym = mname;
                    }
                    state[li].checked_view_len = checked_view_len;
                    state[li].checked_opt_i64 = checked_opt_i64;
                    state[li].checked_tuple_len0 = checked_tlen0;
                    state[li].checked_tuple_len1 = checked_tlen1;
                    state[li].is_checked_split = is_checked_split;
                    state[li].split_left_len = split_l;
                    state[li].split_right_len = split_r;
                    state[li].checked_view_arr_sym = cv_arr;
                    state[li].checked_view_elem_sort = cv_esort;
                    state[li].checked_view_base_off = cv_off;
                    state[li].checked_view_src_sa = cv_sa;
                    state[li].slice_arr_sym = m_sarr;
                    state[li].slice_elem_sort = m_sesort;
                    state[li].slice_base_off = m_soff;
                    state[li].slice_src_sa = m_ssa;
                    state[li].has_mut_frame = 0;
                    state[li].mut_frame_sa = UINT32_MAX;
                    if (first.is_result_val) {
                        state[li].is_result_val = 1;
                        if (res_ok_init && res_ok_valid) {
                            const char *mok = res_ok_sym0;
                            if (!res_ok_same) {
                                char *onm = fmt_arena(arena, "_rokm%u", sym_seq++);
                                fprintf(df, "(define-fun %s () ", onm);
                                dx_emit_sort(df, res_ok_sort);
                                fputc(' ', df);
                                for (uint32_t ei = 0; ei + 1 < ec; ++ei) {
                                    SymVal ev = in_edges[bi][ei].exit_state[li];
                                    const char *arm = (ev.res_ok_valid && ev.res_ok_sym &&
                                                       dx_sorts_equal(ev.res_ok_sort, res_ok_sort))
                                                          ? ev.res_ok_sym
                                                          : res_ok_sym0;
                                    fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, arm);
                                }
                                SymVal ev_last = in_edges[bi][ec - 1].exit_state[li];
                                const char *larm = (ev_last.res_ok_valid && ev_last.res_ok_sym &&
                                                    dx_sorts_equal(ev_last.res_ok_sort, res_ok_sort))
                                                       ? ev_last.res_ok_sym
                                                       : res_ok_sym0;
                                fputs(larm, df);
                                for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                                fputs(")\n", df);
                                mok = onm;
                            }
                            state[li].res_ok_sym = mok;
                            state[li].res_ok_sort = res_ok_sort;
                            state[li].res_ok_valid = 1;
                        } else {
                            state[li].res_ok_sym = NULL;
                            state[li].res_ok_valid = 0;
                        }
                        if (res_err_init && res_err_valid) {
                            const char *merr = res_err_sym0;
                            if (!res_err_same) {
                                char *enm = fmt_arena(arena, "_rerrm%u", sym_seq++);
                                fprintf(df, "(define-fun %s () ", enm);
                                dx_emit_sort(df, res_err_sort);
                                fputc(' ', df);
                                for (uint32_t ei = 0; ei + 1 < ec; ++ei) {
                                    SymVal ev = in_edges[bi][ei].exit_state[li];
                                    const char *arm = (ev.res_err_valid && ev.res_err_sym &&
                                                       dx_sorts_equal(ev.res_err_sort, res_err_sort))
                                                          ? ev.res_err_sym
                                                          : res_err_sym0;
                                    fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, arm);
                                }
                                SymVal ev_last = in_edges[bi][ec - 1].exit_state[li];
                                const char *larm = (ev_last.res_err_valid && ev_last.res_err_sym &&
                                                    dx_sorts_equal(ev_last.res_err_sort, res_err_sort))
                                                       ? ev_last.res_err_sym
                                                       : res_err_sym0;
                                fputs(larm, df);
                                for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                                fputs(")\n", df);
                                merr = enm;
                            }
                            state[li].res_err_sym = merr;
                            state[li].res_err_sort = res_err_sort;
                            state[li].res_err_valid = 1;
                        } else {
                            state[li].res_err_sym = NULL;
                            state[li].res_err_valid = 0;
                        }
                    } else {
                        state[li].is_result_val = 0;
                        state[li].res_ok_sym = NULL; state[li].res_ok_valid = 0;
                        state[li].res_err_sym = NULL; state[li].res_err_valid = 0;
                    }
                }
                /* Merge vec length/capacity metadata independently of scalar `valid`. */
                int all_vec = 1, vl_same = 1, vc_same = 1;
                const char *vl0 = first.vec_len, *vc0 = first.vec_cap;
                for (uint32_t ei = 0; ei < ec; ++ei) {
                    SymVal ev = in_edges[bi][ei].exit_state[li];
                    if (!ev.has_vec_meta || !ev.vec_len || !ev.vec_cap) { all_vec = 0; break; }
                    if (strcmp(ev.vec_len, vl0) != 0) vl_same = 0;
                    if (strcmp(ev.vec_cap, vc0) != 0) vc_same = 0;
                }
                if (all_vec) {
                    const char *mvl = vl0, *mvc = vc0;
                    if (!vl_same) {
                        char *nm = fmt_arena(arena, "_vl%u", sym_seq++);
                        fprintf(df, "(define-fun %s () (_ BitVec 64) ", nm);
                        for (uint32_t ei = 0; ei + 1 < ec; ++ei)
                            fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, in_edges[bi][ei].exit_state[li].vec_len);
                        fputs(in_edges[bi][ec - 1].exit_state[li].vec_len, df);
                        for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                        fputs(")\n", df);
                        mvl = nm;
                    }
                    if (!vc_same) {
                        char *nm = fmt_arena(arena, "_vc%u", sym_seq++);
                        fprintf(df, "(define-fun %s () (_ BitVec 64) ", nm);
                        for (uint32_t ei = 0; ei + 1 < ec; ++ei)
                            fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, in_edges[bi][ei].exit_state[li].vec_cap);
                        fputs(in_edges[bi][ec - 1].exit_state[li].vec_cap, df);
                        for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                        fputs(")\n", df);
                        mvc = nm;
                    }
                    state[li].has_vec_meta = 1;
                    state[li].vec_len = mvl;
                    state[li].vec_cap = mvc;
                    int all_va = (first.has_vec_arr && first.vec_arr_sym != NULL);
                    int va_same = 1;
                    const char *va0 = first.vec_arr_sym;
                    DxSort ves0 = first.vec_elem_sort;
                    for (uint32_t ei = 0; ei < ec && all_va; ++ei) {
                        SymVal ev = in_edges[bi][ei].exit_state[li];
                        if (!ev.has_vec_arr || !ev.vec_arr_sym || !dx_sorts_equal(ev.vec_elem_sort, ves0))
                            all_va = 0;
                        else if (strcmp(ev.vec_arr_sym, va0) != 0)
                            va_same = 0;
                    }
                    if (all_va) {
                        const char *mva = va0;
                        if (!va_same) {
                            char *nm = fmt_arena(arena, "_vam%u", sym_seq++);
                            fprintf(df, "(define-fun %s () ", nm);
                            emit_smt_arr_sort(df, ves0);
                            fputc(' ', df);
                            for (uint32_t ei = 0; ei + 1 < ec; ++ei)
                                fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, in_edges[bi][ei].exit_state[li].vec_arr_sym);
                            fputs(in_edges[bi][ec - 1].exit_state[li].vec_arr_sym, df);
                            for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                            fputs(")\n", df);
                            mva = nm;
                        }
                        state[li].has_vec_arr = 1;
                        state[li].vec_arr_sym = mva;
                        state[li].vec_elem_sort = ves0;
                    } else {
                        state[li].has_vec_arr = 0;
                        state[li].vec_arr_sym = NULL;
                    }
                } else {
                    state[li].has_vec_arr = 0;
                    state[li].vec_arr_sym = NULL;
                }
                /* Merge tuple slice-length metadata independently of scalar `valid`. */
                int all_tup = 1, tl0_same = 1, tl1_same = 1;
                const char *tl0 = first.tuple_len0, *tl1 = first.tuple_len1;
                for (uint32_t ei = 0; ei < ec; ++ei) {
                    SymVal ev = in_edges[bi][ei].exit_state[li];
                    if (!ev.has_tuple_lens || !ev.tuple_len0 || !ev.tuple_len1) { all_tup = 0; break; }
                    if (strcmp(ev.tuple_len0, tl0) != 0) tl0_same = 0;
                    if (strcmp(ev.tuple_len1, tl1) != 0) tl1_same = 0;
                }
                if (all_tup) {
                    const char *mt0 = tl0, *mt1 = tl1;
                    if (!tl0_same) {
                        char *nm = fmt_arena(arena, "_tl%u", sym_seq++);
                        fprintf(df, "(define-fun %s () (_ BitVec 64) ", nm);
                        for (uint32_t ei = 0; ei + 1 < ec; ++ei)
                            fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, in_edges[bi][ei].exit_state[li].tuple_len0);
                        fputs(in_edges[bi][ec - 1].exit_state[li].tuple_len0, df);
                        for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                        fputs(")\n", df);
                        mt0 = nm;
                    }
                    if (!tl1_same) {
                        char *nm = fmt_arena(arena, "_tr%u", sym_seq++);
                        fprintf(df, "(define-fun %s () (_ BitVec 64) ", nm);
                        for (uint32_t ei = 0; ei + 1 < ec; ++ei)
                            fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, in_edges[bi][ei].exit_state[li].tuple_len1);
                        fputs(in_edges[bi][ec - 1].exit_state[li].tuple_len1, df);
                        for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                        fputs(")\n", df);
                        mt1 = nm;
                    }
                    state[li].has_tuple_lens = 1;
                    state[li].tuple_len0 = mt0;
                    state[li].tuple_len1 = mt1;
                }
            }
            if (lc) {
                for (uint32_t li = 0; li < lc; ++li) {
                    unsigned char any_loan = 0;
                    for (uint32_t ei = 0; ei < ec; ++ei) {
                        if (in_edges[bi][ei].exit_mut_loan && in_edges[bi][ei].exit_mut_loan[li]) {
                            any_loan = 1;
                            break;
                        }
                    }
                    mut_loan[li] = any_loan;
                }
            }
            for (uint32_t fi = 0; fi < tf_count; ++fi) {
                int all_valid = 1, all_same = 1;
                SymVal first = in_edges[bi][0].exit_fields[fi];
                for (uint32_t ei = 0; ei < ec; ++ei) {
                    SymVal ev = in_edges[bi][ei].exit_fields[fi];
                    if (!ev.valid) { all_valid = 0; break; }
                    if (ev.sym != first.sym && strcmp(ev.sym, first.sym) != 0) all_same = 0;
                    if (!dx_sorts_equal(ev.sort, first.sort)) { all_valid = 0; break; }
                }
                if (!all_valid) continue;
                if (all_same) {
                    fstate[fi] = first;
                } else {
                    char *mname = fmt_arena(arena, "_fm%u", sym_seq++);
                    fprintf(df, "(define-fun %s () ", mname);
                    dx_emit_sort(df, first.sort);
                    fputc(' ', df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei)
                        fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, in_edges[bi][ei].exit_fields[fi].sym);
                    fputs(in_edges[bi][ec - 1].exit_fields[fi].sym, df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                    fputs(")\n", df);
                    fstate[fi] = (SymVal){ .sym = mname, .sort = first.sort, .valid = 1 };
                }
            }
            for (uint32_t ai = 0; ai < sa_elems; ++ai) {
                int all_valid = 1, all_same = 1;
                SymVal first = in_edges[bi][0].exit_arrs[ai];
                for (uint32_t ei = 0; ei < ec; ++ei) {
                    SymVal ev = in_edges[bi][ei].exit_arrs[ai];
                    if (!ev.valid) { all_valid = 0; break; }
                    if (ev.sym != first.sym && strcmp(ev.sym, first.sym) != 0) all_same = 0;
                    if (!dx_sorts_equal(ev.sort, first.sort) || ev.is_smt_arr != first.is_smt_arr) {
                        all_valid = 0; break;
                    }
                }
                if (!all_valid) continue;
                if (all_same) {
                    astate[ai] = first;
                } else {
                    char *mname = fmt_arena(arena, "_am%u", sym_seq++);
                    fprintf(df, "(define-fun %s () ", mname);
                    if (first.is_smt_arr) emit_smt_arr_sort(df, first.sort);
                    else dx_emit_sort(df, first.sort);
                    fputc(' ', df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei)
                        fprintf(df, "(ite %s %s ", in_edges[bi][ei].cond, in_edges[bi][ei].exit_arrs[ai].sym);
                    fputs(in_edges[bi][ec - 1].exit_arrs[ai].sym, df);
                    for (uint32_t ei = 0; ei + 1 < ec; ++ei) fputc(')', df);
                    fputs(")\n", df);
                    astate[ai] = (SymVal){ .sym = mname, .sort = first.sort, .valid = 1, .is_smt_arr = first.is_smt_arr };
                }
            }
        }

        /* Loop header handling:
         * - LOOP_CANONICAL: snapshot entry value of iv (executed specially after hdr insts)
         * - LOOP_ANNOTATED: check @invariant base case on pre-header state, havoc mod_locals,
         *   assume @invariant on havoced state, snapshot 66-bit @decreases measure, then
         *   execute hdr_bb normally!
         * - LOOP_UNMODELED_CALLER: havoc mod_locals with Inv = true, execute hdr_bb normally. */
        int hdr_loop_idx = find_loop_by_hdr(loops, loop_cnt, bi);
        SymVal loop_lo_val = {0};
        if (hdr_loop_idx >= 0) {
            NaturalLoop *lp = &loops[hdr_loop_idx];
            if (lp->kind == LOOP_CANONICAL) {
                uint32_t iv = lp->iv_local;
                if (iv < lc) loop_lo_val = state[iv];
            } else if (lp->kind == LOOP_ANNOTATED) {
                uint32_t hdr_ln = blk->term.line ? blk->term.line : fn->line;
                SubstVec pre_sv = {0};
                if (build_loop_substs(arena, lc, lp, state, tfields, tf_count, fstate,
                                      sarrs, sa_count, astate, lp->inv_node, &pre_sv)) {
                    if (dx_has_forall(lp->inv_node)) {
                        DxQuantOblig *qobs = NULL; uint32_t qcnt = 0, qcap = 0;
                        DxDefinedOb *ldefs = NULL; uint32_t ldcnt = 0, ldcap = 0;
                        const char **sks = NULL; uint32_t skc = 0, skcap = 0;
                        char qerr[256] = "";
                        if (!dx_skolemize_forall_dyn(arena, lp->inv_node, "v_", pre_sv.subs, pre_sv.count,
                                                     df, &sym_seq, "true", &qobs, &qcnt, &qcap,
                                                     &ldefs, &ldcnt, &ldcap, &sks, &skc, &skcap, qerr, sizeof(qerr))) {
                            PUSH_OB_EX(pc_sym, "false", hdr_ln, blk->term.col, "loop_invariant", lp->inv_expr,
                                       fmt_arena(arena, "invalid forall in loop @invariant(%s): %s", lp->inv_expr, qerr),
                                       "keep forall(...) at top level, inside '&&', or on one side of '||' / implication");
                        } else {
                            if (qassums.count > 0) {
                                StrVec all_t = {0};
                                for (uint32_t si = 0; si < skc; ++si) strvec_push_unique(&all_t, sks[si]);
                                for (uint32_t ti2 = 0; ti2 < idx_terms.count; ++ti2) strvec_push_unique(&all_t, idx_terms.items[ti2]);
                                collect_dx_index_terms(arena, lp->inv_node, pre_sv.subs, pre_sv.count, &all_t);
                                emit_quant_assums_at(arena, df, qassums.items, qassums.count, all_t.items, all_t.count, 1, err_buf, err_cap);
                                strvec_free(&all_t);
                            }
                            for (uint32_t di = 0; di < ldcnt; ++di) {
                                const char *gpc = (!strcmp(ldefs[di].guard_smt, "true"))
                                                      ? pc_sym : fmt_arena(arena, "(and %s %s)", pc_sym, ldefs[di].guard_smt);
                                PUSH_OB_EX(gpc, ldefs[di].smt_pred, hdr_ln, blk->term.col, ldefs[di].kind, lp->inv_expr,
                                           fmt_arena(arena, "%s (loop @invariant(%s))", ldefs[di].desc, lp->inv_expr),
                                           "guard division/modulo/shift/index inside loop @invariant(...)");
                            }
                            for (uint32_t qi = 0; qi < qcnt; ++qi) {
                                const char *gpc = (!strcmp(qobs[qi].guard_smt, "true"))
                                                      ? pc_sym : fmt_arena(arena, "(and %s %s)", pc_sym, qobs[qi].guard_smt);
                                PUSH_OB_EX(gpc, qobs[qi].cond_smt, hdr_ln, blk->term.col, "loop_invariant", lp->inv_expr,
                                           fmt_arena(arena, "loop @invariant(%s) may not hold on loop entry", lp->inv_expr),
                                           "establish the loop invariant before entering the loop");
                            }
                        }
                        free(qobs); free(sks);
                    } else {
                        if (qassums.count > 0) {
                            StrVec all_t = {0};
                            for (uint32_t ti2 = 0; ti2 < idx_terms.count; ++ti2) strvec_push_unique(&all_t, idx_terms.items[ti2]);
                            collect_dx_index_terms(arena, lp->inv_node, pre_sv.subs, pre_sv.count, &all_t);
                            emit_quant_assums_at(arena, df, qassums.items, qassums.count, all_t.items, all_t.count, 1, err_buf, err_cap);
                            strvec_free(&all_t);
                        }
                        DxDefinedOb *ldefs = NULL; uint32_t ldcnt = 0;
                        dx_collect_definedness(arena, lp->inv_node, "v_", pre_sv.subs, pre_sv.count, "true", &ldefs, &ldcnt);
                        for (uint32_t di = 0; di < ldcnt; ++di) {
                            const char *gpc = (!strcmp(ldefs[di].guard_smt, "true"))
                                                  ? pc_sym : fmt_arena(arena, "(and %s %s)", pc_sym, ldefs[di].guard_smt);
                            PUSH_OB_EX(gpc, ldefs[di].smt_pred, hdr_ln, blk->term.col, ldefs[di].kind, lp->inv_expr,
                                       fmt_arena(arena, "%s (loop @invariant(%s))", ldefs[di].desc, lp->inv_expr),
                                       "guard division/modulo/shift/index inside loop @invariant(...)");
                        }
                        char *inv_pre = dx_to_smt_str(arena, lp->inv_node, pre_sv.subs, pre_sv.count);
                        PUSH_OB_EX(pc_sym, inv_pre, hdr_ln, blk->term.col, "loop_invariant", lp->inv_expr,
                                   fmt_arena(arena, "loop @invariant(%s) may not hold on loop entry", lp->inv_expr),
                                   "establish the loop invariant before entering the loop");
                    }
                } else {
                    PUSH_OB_EX(pc_sym, "false", hdr_ln, blk->term.col, "loop_invariant", lp->inv_expr,
                               fmt_arena(arena, "loop @invariant(%s) references uninitialized/unmodeled state on entry",
                                         lp->inv_expr),
                               "initialize all variables used in @invariant(...) before the loop");
                }
                substvec_free(&pre_sv);
                /* Check struct @inv on loop-modified locals before havoc. */
                for (uint32_t li = 0; li < lc; ++li) {
                    if (lp->mod_locals[li] && mir_type_has_inv(mod, fn->locals[li].type))
                        emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                       li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                       0, hdr_ln, blk->term.col, "loop entry");
                }
                /* Snapshot canonical loop bounds & entry state BEFORE havoc so user hints
                 * strictly add to inferred canonical loop bounds and accumulators. */
                SymVal canon_lo_val = {0};
                SymVal canon_hi_val = {0};
                SymVal *canon_entry_state = NULL;
                if (lp->is_canon_total_ok) {
                    if (lp->iv_local < lc) canon_lo_val = state[lp->iv_local];
                    if (lp->hi_local < lc) {
                        canon_hi_val = state[lp->hi_local];
                        if (!canon_hi_val.valid) {
                            DxSort ivs;
                            if (bv_int_sort(fn->locals[lp->iv_local].type, &ivs) && ivs.kind == DX_SORT_BV) {
                                for (uint32_t hi_i = 0; hi_i < blk->inst_count; ++hi_i) {
                                    const MirInst *hin = &blk->insts[hi_i];
                                    if (hin->dst_local != lp->hi_local) continue;
                                    if (hin->op == MIR_OP_CONST_INT && !hin->has_int_imm_hi) {
                                        DxSort hs = ivs;
                                        bv_int_sort(fn->locals[lp->hi_local].type, &hs);
                                        uint64_t mask = (hs.width >= 64) ? ~0ULL : ((1ULL << hs.width) - 1ULL);
                                        canon_hi_val = (SymVal){
                                            .sym = fmt_arena(arena, "(_ bv%llu %u)",
                                                             (unsigned long long)((uint64_t)hin->int_imm & mask), hs.width),
                                            .sort = hs, .valid = 1
                                        };
                                    } else if ((hin->op == MIR_OP_COPY || hin->op == MIR_OP_LOAD) &&
                                               hin->has_src_path && hin->src_path.proj_count == 0 &&
                                               hin->src_path.root_local < lc &&
                                               !lp->mod_locals[hin->src_path.root_local] &&
                                               state[hin->src_path.root_local].valid) {
                                        canon_hi_val = state[hin->src_path.root_local];
                                    }
                                }
                            }
                        }
                    }
                    canon_entry_state = lc ? arena_alloc(arena, sizeof(*canon_entry_state) * lc) : NULL;
                    if (lc) memcpy(canon_entry_state, state, sizeof(*canon_entry_state) * lc);
                }
                /* Havoc ONLY mod_locals & their tracked fields (automatic framing for unmodified outer vars!). */
                for (uint32_t li = 0; li < lc; ++li) {
                    if (!lp->mod_locals[li]) continue;
                    const MirType *lty = fn->locals[li].type;
                    if (lty && (lty->kind == MIR_TY_VIEW_SLICE || lty->kind == MIR_TY_STRIDE) &&
                        state[li].valid && state[li].is_slice_len) {
                        /* Only preserve length when `li` is a parameter slice never reassigned wholesale inside the loop. */
                        int whole_rebound = 0;
                        if (!fn->locals[li].is_param) whole_rebound = 1;
                        for (uint32_t lbi = 0; lbi < nb && !whole_rebound; ++lbi) {
                            if (!lp->in_loop[lbi]) continue;
                            for (uint32_t lii = 0; lii < fn->blocks[lbi].inst_count; ++lii) {
                                const MirInst *lin = &fn->blocks[lbi].insts[lii];
                                if (lin->is_ghost || lin->op == MIR_OP_END_LOAN || lin->op == MIR_OP_END_SCOPE) continue;
                                if (lin->dst_local == li) { whole_rebound = 1; break; }
                                if ((lin->op == MIR_OP_STORE || lin->op == MIR_OP_REINIT) &&
                                    lin->has_dst_path && lin->dst_path.root_local == li &&
                                    lin->dst_path.proj_count == 0) { whole_rebound = 1; break; }
                            }
                        }
                        if (!whole_rebound) {
                            state[li].slice_arr_sym = NULL;
                            state[li].slice_base_off = NULL;
                            state[li].slice_src_sa = UINT32_MAX;
                            state[li].checked_view_arr_sym = NULL;
                            state[li].checked_view_base_off = NULL;
                            state[li].checked_view_src_sa = UINT32_MAX;
                            state[li].has_mut_frame = 0;
                            state[li].mut_frame_sa = UINT32_MAX;
                            continue;
                        }
                    }
                    if (lty && lty->kind == MIR_TY_VEC) {
                        char *lvl = fmt_arena(arena, "_lvl%u", sym_seq++);
                        char *lvc = fmt_arena(arena, "_lvc%u", sym_seq++);
                        fprintf(df, "(declare-const %s (_ BitVec 64))\n", lvl);
                        fprintf(df, "(declare-const %s (_ BitVec 64))\n", lvc);
                        fprintf(df, "(assert (and (bvsge %s (_ bv0 64)) (and (bvsge %s (_ bv0 64)) (bvuge %s %s))))\n",
                                lvl, lvc, lvc, lvl);
                        state[li] = (SymVal){
                            .has_vec_meta = 1, .vec_len = lvl, .vec_cap = lvc,
                            .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX,
                            .mut_frame_sa = UINT32_MAX
                        };
                        continue;
                    }
                    DxSort ls;
                    if (contract_val_sort(lty, &ls) &&
                        (ls.kind == DX_SORT_BV || ls.kind == DX_SORT_BOOL || ls.kind == DX_SORT_FLOAT)) {
                        char *lv = fmt_arena(arena, "_lv%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", lv);
                        dx_emit_sort(df, ls);
                        fputs(")\n", df);
                        state[li] = (SymVal){ .sym = lv, .sort = ls, .valid = 1 };
                    } else {
                        state[li].valid = 0;
                    }
                }
                for (uint32_t fi = 0; fi < tf_count; ++fi) {
                    if ((lp->writes_borrowed_range && tfields[fi].has_elem_idx) ||
                        (tfields[fi].local_id < lc && lp->mod_locals[tfields[fi].local_id])) {
                        char *lfv = fmt_arena(arena, "_lfv%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", lfv);
                        dx_emit_sort(df, tfields[fi].sort);
                        fputs(")\n", df);
                        fstate[fi] = (SymVal){ .sym = lfv, .sort = tfields[fi].sort, .valid = 1 };
                    }
                }
                for (uint32_t si = 0; si < sa_count; ++si) {
                    if (lp->writes_borrowed_range ||
                        (sarrs[si].local_id < lc && lp->mod_locals[sarrs[si].local_id])) {
                        if (sarrs[si].is_smt_arr) {
                            char *lav = fmt_arena(arena, "_lav%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", lav);
                            emit_smt_arr_sort(df, sarrs[si].elem_sort);
                            fputs(")\n", df);
                            astate[sarrs[si].elem_off] = (SymVal){ .sym = lav, .sort = sarrs[si].elem_sort, .valid = 1, .is_smt_arr = 1 };
                        } else {
                            for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                                char *lav = fmt_arena(arena, "_lav%u", sym_seq++);
                                fprintf(df, "(declare-const %s ", lav);
                                dx_emit_sort(df, sarrs[si].elem_sort);
                                fputs(")\n", df);
                                astate[sarrs[si].elem_off + k] = (SymVal){ .sym = lav, .sort = sarrs[si].elem_sort, .valid = 1 };
                            }
                        }
                    }
                }
                for (uint32_t li = 0; li < lc; ++li) {
                    if (lp->mod_locals[li] && mir_type_has_inv(mod, fn->locals[li].type))
                        emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                       li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                       1, hdr_ln, blk->term.col, "loop havoc");
                }
                SubstVec hdr_sv = {0};
                if (build_loop_substs(arena, lc, lp, state, tfields, tf_count, fstate,
                                      sarrs, sa_count, astate, lp->inv_node, &hdr_sv)) {
                    if (dx_has_forall(lp->inv_node)) {
                        DxSubst *hs_cp = clone_substs_arena(arena, hdr_sv.subs, hdr_sv.count);
                        qavec_push(&qassums, (QuantAssum){
                            .is_prefix_arr = 0, .pc_sym = pc_sym,
                            .node = lp->inv_node, .subs = hs_cp, .sub_cnt = hdr_sv.count
                        });
                        collect_dx_index_terms(arena, lp->inv_node, hdr_sv.subs, hdr_sv.count, &idx_terms);
                    } else {
                        char *inv_hdr = dx_to_smt_str(arena, lp->inv_node, hdr_sv.subs, hdr_sv.count);
                        char *hpc = fmt_arena(arena, "_linv%u", sym_seq++);
                        fprintf(df, "(define-fun %s () Bool (and %s %s))\n", hpc, pc_sym, inv_hdr);
                        pc_sym = hpc;
                    }
                }
                substvec_free(&hdr_sv);
                if (lp->is_canon_total_ok && canon_entry_state) {
                    const char *chint = build_canon_loop_hdr_hint(arena, fn, df, &sym_seq, lp,
                                                                  canon_lo_val, canon_hi_val,
                                                                  canon_entry_state, state,
                                                                  hdr_ln, mod->explain_facts);
                    if (chint) {
                        char *hpc = fmt_arena(arena, "_linvc%u", sym_seq++);
                        fprintf(df, "(define-fun %s () Bool (and %s %s))\n", hpc, pc_sym, chint);
                        pc_sym = hpc;
                    }
                }
                if (lp->dec_tuple.count > 0) {
                    lp->entry_dec_smt = arena_alloc(arena, sizeof(const char *) * lp->dec_tuple.count);
                    for (uint32_t di = 0; di < lp->dec_tuple.count; ++di) {
                        SubstVec dec_sv = {0};
                        if (build_loop_substs(arena, lc, lp, state, tfields, tf_count, fstate,
                                              sarrs, sa_count, astate, lp->dec_tuple.nodes[di], &dec_sv)) {
                            lp->entry_dec_smt[di] = dx_to_smt_measure66_str(arena, lp->dec_tuple.nodes[di],
                                                                            dec_sv.subs, dec_sv.count);
                        } else {
                            lp->entry_dec_smt[di] = NULL;
                        }
                        substvec_free(&dec_sv);
                    }
                }
                if (lp->is_canon_total_ok && lp->iv_local < lc && state[lp->iv_local].valid) {
                    lp->canon_iv_entry_sym = state[lp->iv_local].sym;
                    if (mod->explain_facts) {
                        fprintf(stdout, "[fact] %s:%u: induction var '%s' increases monotonically toward '%s' (source: canonical counted loop)\n",
                                fn->name, hdr_ln,
                                fn->locals[lp->iv_local].name ? fn->locals[lp->iv_local].name : "i",
                                lp->hi_local < lc && fn->locals[lp->hi_local].name ? fn->locals[lp->hi_local].name : "hi");
                    }
                }
            } else if (lp->kind == LOOP_UNMODELED_CALLER) {
                for (uint32_t li = 0; li < lc; ++li) {
                    if (!lp->mod_locals[li]) continue;
                    DxSort ls;
                    if (contract_val_sort(fn->locals[li].type, &ls) &&
                        (ls.kind == DX_SORT_BV || ls.kind == DX_SORT_BOOL || ls.kind == DX_SORT_FLOAT)) {
                        char *lv = fmt_arena(arena, "_lu%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", lv);
                        dx_emit_sort(df, ls);
                        fputs(")\n", df);
                        state[li] = (SymVal){ .sym = lv, .sort = ls, .valid = 1 };
                    } else {
                        state[li].valid = 0;
                    }
                }
                for (uint32_t fi = 0; fi < tf_count; ++fi) {
                    if ((lp->writes_borrowed_range && tfields[fi].has_elem_idx) ||
                        (tfields[fi].local_id < lc && lp->mod_locals[tfields[fi].local_id])) {
                        char *lfv = fmt_arena(arena, "_lfu%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", lfv);
                        dx_emit_sort(df, tfields[fi].sort);
                        fputs(")\n", df);
                        fstate[fi] = (SymVal){ .sym = lfv, .sort = tfields[fi].sort, .valid = 1 };
                    }
                }
                for (uint32_t si = 0; si < sa_count; ++si) {
                    if (lp->writes_borrowed_range ||
                        (sarrs[si].local_id < lc && lp->mod_locals[sarrs[si].local_id])) {
                        if (sarrs[si].is_smt_arr) {
                            char *lav = fmt_arena(arena, "_lau%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", lav);
                            emit_smt_arr_sort(df, sarrs[si].elem_sort);
                            fputs(")\n", df);
                            astate[sarrs[si].elem_off] = (SymVal){ .sym = lav, .sort = sarrs[si].elem_sort, .valid = 1, .is_smt_arr = 1 };
                        } else {
                            for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                                char *lav = fmt_arena(arena, "_lau%u", sym_seq++);
                                fprintf(df, "(declare-const %s ", lav);
                                dx_emit_sort(df, sarrs[si].elem_sort);
                                fputs(")\n", df);
                                astate[sarrs[si].elem_off + k] = (SymVal){ .sym = lav, .sort = sarrs[si].elem_sort, .valid = 1 };
                            }
                        }
                    }
                }
            }
        }

        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            int is_ghost_proof = (in->is_ghost && in->op == MIR_OP_CALL && in->callee_name &&
                                  mir_find_func(mod, in->callee_name) &&
                                  mir_find_func(mod, in->callee_name)->assurance.is_proof_fn);
            if (in->is_ghost && !is_ghost_proof) continue;
            uint32_t flat_i = inst_off[bi] + ii;

            /* Phase 1.7 Coverage matrix gate: reject unverified opcodes in verified builds. */
            const WkyMirOpCoverage *cov = wky_mir_opcode_coverage(in->op);
            if (!cov) {
                PUSH_OB_EX(pc_sym, "false", in->line, in->col, "coverage", "unknown opcode",
                           "MIR opcode has no coverage matrix row (fail-closed)",
                           "add a row in k_mir_cov with obligations and tests");
            } else if ((check_no_abort || check_total || fn->assurance.is_boundary || mod->strict_cert) &&
                       cov->status == WKY_COV_REJECTED_IN_VERIFIED) {
                PUSH_OB_EX(pc_sym, "false", in->line, in->col, "coverage", cov->name,
                           fmt_arena(arena, "%s function cannot execute '%s': %s",
                                     check_total ? "@total" : "@no_abort", cov->name, cov->obligations),
                           "call a statically known function directly instead of an indirect callback");
            }

            /* Check array/vec/slice index projections under @no_abort and track bounds proof. */
            uint32_t proj_idx_cnt = 0;
            int all_idx_proved = 1;
            {
                const MirPath *paths[3] = {
                    in->has_dst_path ? &in->dst_path : NULL,
                    in->has_src_path ? &in->src_path : NULL,
                    in->has_src2_path ? &in->src2_path : NULL
                };
                for (int pk = 0; pk < 3; ++pk) {
                    const MirPath *p = paths[pk];
                    if (!p || p->proj_count == 0 || p->root_local >= lc) continue;
                    const MirType *pty = fn->locals[p->root_local].type;
                    for (uint32_t pj = 0; pj < p->proj_count && pty; ++pj) {
                        const MirProj *pr = &p->projs[pj];
                        if (pr->kind == MIR_PROJ_FIELD) {
                            if (pty->kind == MIR_TY_VIEW_REF || pty->kind == MIR_TY_OWNER) pty = pty->inner;
                            const MirStruct *ms = (pty && pty->kind == MIR_TY_STRUCT && pty->name)
                                                      ? mir_find_struct(mod, pty->name) : NULL;
                            pty = (ms && pr->field_index < ms->field_count) ? ms->fields[pr->field_index].type : NULL;
                        } else if (pr->kind == MIR_PROJ_DEREF) {
                            pty = pty->inner;
                        } else if (pr->kind == MIR_PROJ_INDEX) {
                            proj_idx_cnt++;
                            if (pty->kind == MIR_TY_VIEW_REF && pty->inner) pty = pty->inner;
                            if ((pty->kind == MIR_TY_ARRAY || pty->kind == MIR_TY_SIMD) && pty->array_len > 0) {
                                if ((pr->index_expr.kind == MIR_SYM_LOCAL ||
                                     pr->index_expr.kind == MIR_SYM_AFFINE) &&
                                    pr->index_expr.local_id < lc &&
                                    state[pr->index_expr.local_id].valid &&
                                    idx_terms.count < 24u) {
                                    const char *tsym = resolve_sym_idx64(arena, lc, state, &pr->index_expr);
                                    if (tsym) strvec_push_unique(&idx_terms, tsym);
                                }
                                if (!check_no_abort) {
                                    all_idx_proved = 0;
                                } else if (pr->index_expr.kind == MIR_SYM_CONST) {
                                    if (pr->index_expr.value < 0 ||
                                        (uint64_t)pr->index_expr.value >= pty->array_len) {
                                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "bounds",
                                                   fmt_arena(arena, "idx < %llu", (unsigned long long)pty->array_len),
                                                   "constant array index out of bounds under @no_abort",
                                                   "ensure the constant index is strictly less than the array length");
                                        all_idx_proved = 0;
                                    }
                                } else if ((pr->index_expr.kind == MIR_SYM_LOCAL ||
                                            pr->index_expr.kind == MIR_SYM_AFFINE) &&
                                           pr->index_expr.local_id < lc &&
                                           state[pr->index_expr.local_id].valid) {
                                    DxSort u64s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                                    const char *isym = coerce_sym_bv(arena, state[pr->index_expr.local_id], u64s);
                                    if (isym) {
                                        if (pr->index_expr.kind == MIR_SYM_AFFINE) {
                                            if (pr->index_expr.scale != 1)
                                                isym = fmt_arena(arena, "(bvmul %s (_ bv%llu 64))",
                                                                 isym, (unsigned long long)(uint64_t)pr->index_expr.scale);
                                            if (pr->index_expr.value != 0)
                                                isym = fmt_arena(arena, "(bvadd %s (_ bv%llu 64))",
                                                                 isym, (unsigned long long)(uint64_t)pr->index_expr.value);
                                        }
                                        if (idx_terms.count < 24u)
                                            strvec_push_unique(&idx_terms, isym);
                                        PUSH_OB_EX(pc_sym,
                                                   fmt_arena(arena, "(bvult %s (_ bv%llu 64))",
                                                             isym, (unsigned long long)pty->array_len),
                                                   in->line, in->col, "bounds",
                                                   fmt_arena(arena, "0 <= idx < %llu", (unsigned long long)pty->array_len),
                                                   "array index may be out of bounds under @no_abort",
                                                   "add `@requires(idx < N)` or guard the index before accessing the array");
                                    } else {
                                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "bounds", "idx < N",
                                                   "array index sort unmodeled under @no_abort",
                                                   "use a fixed-width integer index (i32/i64/u32/u64)");
                                        all_idx_proved = 0;
                                    }
                                } else {
                                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "bounds", "idx < N",
                                               "dynamic array index unmodeled; cannot prove bounds under @no_abort",
                                               "bind the index to a bounded local or canonical counted loop variable");
                                    all_idx_proved = 0;
                                }
                            } else if ((pty->kind == MIR_TY_VIEW_SLICE || pty->kind == MIR_TY_STRIDE ||
                                        pty->kind == MIR_TY_VEC) && pj == 0 &&
                                       fn->locals[p->root_local].type->kind == pty->kind) {
                                const char *ix = resolve_sym_idx64(arena, lc, state, &pr->index_expr);
                                if (ix && idx_terms.count < 24u) strvec_push_unique(&idx_terms, ix);
                                MirPath slice = mir_path_local(p->root_local);
                                const char *length = known_slice_len(arena, fn, state, &slice);
                                int tracked = find_scalar_arr(sarrs, sa_count, p->root_local) >= 0;
                                if (check_no_abort && (length || tracked)) {
                                    const char *fits = ix && length
                                        ? fmt_arena(arena, "(and (bvsge %s (_ bv0 64)) (bvult %s %s))",
                                                    ix, ix, length) : "false";
                                    PUSH_OB_EX(pc_sym, fits, in->line, in->col, "bounds",
                                               pty->kind == MIR_TY_VEC ? "idx < vec.len" : "idx < slice.len",
                                               pty->kind == MIR_TY_VEC
                                                   ? "vec index may be out of bounds under @no_abort"
                                                   : "slice index may be out of bounds under @no_abort",
                                               pty->kind == MIR_TY_VEC
                                                   ? "require a nonnegative index below the vec length or guard the access"
                                                   : "require a nonnegative index below the slice length or guard the access");
                                    if (!ix || !length) all_idx_proved = 0;
                                } else {
                                    if (check_no_abort) {
                                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "bounds",
                                                   pty->kind == MIR_TY_VEC ? "idx < vec.len" : "idx < slice.len",
                                                   pty->kind == MIR_TY_VEC
                                                       ? "vec length unmodeled; cannot prove bounds under @no_abort"
                                                       : "slice length unmodeled; cannot prove bounds under @no_abort",
                                                   "guard the access with an explicit length check or @requires(...)");
                                    }
                                    all_idx_proved = 0;
                                }
                            } else {
                                if (check_no_abort) {
                                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "bounds", "idx < len",
                                               "indexed storage bounds are unmodeled; cannot prove safety under @no_abort",
                                               "copy into a local slice/vec/array variable and guard the index before accessing");
                                }
                                all_idx_proved = 0;
                            }
                            pty = pty->inner;
                        }
                    }
                }
            }

            uint32_t exact_slice_op_sa = UINT32_MAX;
            switch (in->op) {
            case MIR_OP_END_LOAN:
            case MIR_OP_END_SCOPE:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    mut_loan[in->dst_local] = 0;
                break;
            case MIR_OP_NOP:
            case MIR_OP_ORIGIN_JOIN:
            case MIR_OP_LOOP_INDEX:
            case MIR_OP_GHOST:
            case MIR_OP_ASSERT:
            case MIR_OP_ASSUME:
            case MIR_OP_LINEARIZE:
            case MIR_OP_FREE:
#define HAVOC_ALL_GLOBALS(reason_line, reason_col) do { \
    for (uint32_t _li = 0; _li < lc; ++_li) { \
        if (!fn->locals[_li].is_global) continue; \
        DxSort _gs; \
        if (contract_val_sort(fn->locals[_li].type, &_gs) && \
            (_gs.kind == DX_SORT_BV || _gs.kind == DX_SORT_BOOL || _gs.kind == DX_SORT_FLOAT)) { \
            char *_ghv = fmt_arena(arena, "_ghv%u", sym_seq++); \
            fprintf(df, "(declare-const %s ", _ghv); \
            dx_emit_sort(df, _gs); \
            fputs(")\n", df); \
            state[_li] = (SymVal){ .sym = _ghv, .sort = _gs, .valid = 1 }; \
        } else { \
            state[_li].valid = 0; \
        } \
        for (uint32_t _fi = 0; _fi < tf_count; ++_fi) { \
            if (tfields[_fi].local_id != _li) continue; \
            char *_gfhv = fmt_arena(arena, "_gfhv%u", sym_seq++); \
            fprintf(df, "(declare-const %s ", _gfhv); \
            dx_emit_sort(df, tfields[_fi].sort); \
            fputs(")\n", df); \
            fstate[_fi] = (SymVal){ .sym = _gfhv, .sort = tfields[_fi].sort, .valid = 1 }; \
        } \
        for (uint32_t _gsa = 0; _gsa < sa_count; ++_gsa) { \
            if (sarrs[_gsa].local_id != _li) continue; \
            if (sarrs[_gsa].is_smt_arr) { \
                char *_gahv = fmt_arena(arena, "_gahv%u", sym_seq++); \
                fprintf(df, "(declare-const %s ", _gahv); \
                emit_smt_arr_sort(df, sarrs[_gsa].elem_sort); \
                fputs(")\n", df); \
                astate[sarrs[_gsa].elem_off] = (SymVal){ .sym = _gahv, .sort = sarrs[_gsa].elem_sort, .valid = 1, .is_smt_arr = 1 }; \
            } else { \
                for (uint64_t _k = 0; _k < sarrs[_gsa].len; ++_k) { \
                    char *_gahv = fmt_arena(arena, "_gahv%u", sym_seq++); \
                    fprintf(df, "(declare-const %s ", _gahv); \
                    dx_emit_sort(df, sarrs[_gsa].elem_sort); \
                    fputs(")\n", df); \
                    astate[sarrs[_gsa].elem_off + _k] = (SymVal){ .sym = _gahv, .sort = sarrs[_gsa].elem_sort, .valid = 1 }; \
                } \
            } \
        } \
        if (mir_type_has_inv(mod, fn->locals[_li].type)) { \
            (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym, \
                                 _li, fn->locals[_li].type, 0, 0, tfields, tf_count, fstate, \
                                 1, (reason_line), (reason_col), "post-drop global"); \
        } \
    } \
} while (0)

            case MIR_OP_DROP:
                if (in->has_src_path &&
                    mir_type_has_impure_destructor(mod, mir_resolve_path_type(mod, fn, &in->src_path)))
                    HAVOC_ALL_GLOBALS(in->line, in->col);
                break;

            case MIR_OP_LOCK_ACQUIRE:
            case MIR_OP_LOCK_RELEASE:
            case MIR_OP_ATOMIC_LOAD:
            case MIR_OP_ATOMIC_STORE:
            case MIR_OP_ATOMIC_CAS:
            case MIR_OP_ATOMIC_RMW:
            case MIR_OP_ATOMIC_FENCE:
            case MIR_OP_ATOMIC_WAIT:
            case MIR_OP_ATOMIC_NOTIFY:
            case MIR_OP_SEND:
            case MIR_OP_CHAN_RECV:
            case MIR_OP_CANCEL_CHECK:
            case MIR_OP_REQUEST_CANCEL:
            case MIR_OP_TASK_SPAWN:
            case MIR_OP_TASK_SCOPE_JOIN: {
                /* Phase 6: Check @inv before lock release; havoc all shared mut/out params
                 * and globals across every lock/atomic/sync/suspension point so stale facts
                 * can never leak across thread interference; re-assume @inv on lock acquire. */
                if (in->op == MIR_OP_LOCK_RELEASE) {
                    for (uint32_t pi = 0; pi < pc; ++pi) {
                        if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                        uint32_t lid = fn->params[pi].local_id;
                        if (lid < lc && mir_type_has_inv(mod, fn->params[pi].type)) {
                            (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                                 lid, fn->params[pi].type, 0, 0, tfields, tf_count, fstate,
                                                 0, in->line, in->col, "lock release");
                        }
                    }
                    for (uint32_t li = 0; li < lc; ++li) {
                        if (fn->locals[li].is_global && mir_type_has_inv(mod, fn->locals[li].type)) {
                            (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                                 li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                                 0, in->line, in->col, "global at lock release");
                        }
                    }
                }
                for (uint32_t li = 0; li < lc; ++li) {
                    int is_mut_p = 0;
                    for (uint32_t pi = 0; pi < pc; ++pi) {
                        if (fn->params[pi].local_id == li &&
                            (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT)) {
                            is_mut_p = 1;
                            break;
                        }
                    }
                    if (!is_mut_p && !fn->locals[li].is_global) continue;
                    DxSort hs;
                    if (contract_val_sort(fn->locals[li].type, &hs) &&
                        (hs.kind == DX_SORT_BV || hs.kind == DX_SORT_BOOL || hs.kind == DX_SORT_FLOAT)) {
                        char *hv = fmt_arena(arena, "_shv%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", hv);
                        dx_emit_sort(df, hs);
                        fputs(")\n", df);
                        state[li] = (SymVal){ .sym = hv, .sort = hs, .valid = 1 };
                    } else {
                        state[li].valid = 0;
                    }
                    for (uint32_t fi = 0; fi < tf_count; ++fi) {
                        if (tfields[fi].local_id != li) continue;
                        char *fhv = fmt_arena(arena, "_sfhv%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", fhv);
                        dx_emit_sort(df, tfields[fi].sort);
                        fputs(")\n", df);
                        fstate[fi] = (SymVal){ .sym = fhv, .sort = tfields[fi].sort, .valid = 1 };
                    }
                    for (uint32_t sa = 0; sa < sa_count; ++sa) {
                        if (sarrs[sa].local_id != li) continue;
                        if (sarrs[sa].is_smt_arr) {
                            char *ahv = fmt_arena(arena, "_sahv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", ahv);
                            emit_smt_arr_sort(df, sarrs[sa].elem_sort);
                            fputs(")\n", df);
                            astate[sarrs[sa].elem_off] = (SymVal){ .sym = ahv, .sort = sarrs[sa].elem_sort, .valid = 1, .is_smt_arr = 1 };
                        } else {
                            for (uint64_t k = 0; k < sarrs[sa].len; ++k) {
                                char *ahv = fmt_arena(arena, "_sahv%u", sym_seq++);
                                fprintf(df, "(declare-const %s ", ahv);
                                dx_emit_sort(df, sarrs[sa].elem_sort);
                                fputs(")\n", df);
                                astate[sarrs[sa].elem_off + k] = (SymVal){ .sym = ahv, .sort = sarrs[sa].elem_sort, .valid = 1 };
                            }
                        }
                    }
                    if ((in->op == MIR_OP_LOCK_ACQUIRE || in->op == MIR_OP_LOCK_RELEASE ||
                         in->op == MIR_OP_ATOMIC_LOAD || in->op == MIR_OP_ATOMIC_STORE ||
                         in->op == MIR_OP_ATOMIC_CAS || in->op == MIR_OP_ATOMIC_RMW ||
                         in->op == MIR_OP_ATOMIC_FENCE || in->op == MIR_OP_ATOMIC_WAIT ||
                         in->op == MIR_OP_ATOMIC_NOTIFY || in->op == MIR_OP_SEND ||
                         in->op == MIR_OP_CHAN_RECV || in->op == MIR_OP_CANCEL_CHECK ||
                         in->op == MIR_OP_REQUEST_CANCEL || in->op == MIR_OP_TASK_SPAWN ||
                         in->op == MIR_OP_TASK_SCOPE_JOIN) &&
                        mir_type_has_inv(mod, fn->locals[li].type)) {
                        (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                             li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                             1, in->line, in->col, "closed invariant after sync");
                    }
                }
                if (in->op == MIR_OP_ATOMIC_CAS && in->cas_has_expected_out && in->has_src_path) {
                    uint32_t elid = in->src_path.root_local;
                    if (elid < lc) {
                        DxSort es;
                        if (contract_val_sort(fn->locals[elid].type, &es) &&
                            (es.kind == DX_SORT_BV || es.kind == DX_SORT_BOOL || es.kind == DX_SORT_FLOAT)) {
                            char *ehv = fmt_arena(arena, "_casexp%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", ehv);
                            dx_emit_sort(df, es);
                            fputs(")\n", df);
                            state[elid] = (SymVal){ .sym = ehv, .sort = es, .valid = 1 };
                        }
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (contract_val_sort(fn->locals[in->dst_local].type, &ds) &&
                        (ds.kind == DX_SORT_BV || ds.kind == DX_SORT_BOOL || ds.kind == DX_SORT_FLOAT)) {
                        char *hv = fmt_arena(arena, "_sync%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", hv);
                        dx_emit_sort(df, ds);
                        fputs(")\n", df);
                        state[in->dst_local] = (SymVal){ .sym = hv, .sort = ds, .valid = 1 };
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                }
                break;
            }
            case MIR_OP_TASK_SCOPE_BEGIN:
            case MIR_OP_FREEZE:
            case MIR_OP_SIMD_SPLAT:
            case MIR_OP_SIMD_IOTA:
            case MIR_OP_SIMD_LOAD:
            case MIR_OP_SIMD_MASKED_LOAD:
            case MIR_OP_SIMD_STORE:
            case MIR_OP_SIMD_MASKED_STORE:
            case MIR_OP_SIMD_BINOP:
            case MIR_OP_SIMD_CMP:
            case MIR_OP_SIMD_UNOP:
            case MIR_OP_SIMD_SELECT:
            case MIR_OP_SIMD_WIDE:
            case MIR_OP_SIMD_NARROW:
            case MIR_OP_SIMD_SHUFFLE:
            case MIR_OP_SIMD_TBL:
            case MIR_OP_SIMD_GATHER:
            case MIR_OP_SIMD_SCATTER:
            case MIR_OP_SIMD_REDUCE:
            case MIR_OP_SIMD_UNZIP:
            case MIR_OP_SIMD_TARGET_INTRIN:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    state[in->dst_local].valid = 0;
                break;

            case MIR_OP_CONST_STR:
                if (in->dst_local < lc)
                    state[in->dst_local] = (SymVal){
                        .sym = fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)in->str_len),
                        .sort = slice_len_sort, .valid = 1, .is_slice_len = 1
                    };
                break;

            case MIR_OP_CONST_INT:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (bv_int_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_BV) {
                        if (in->has_int_imm_hi || ds.width == 128u) {
                            unsigned __int128 uv = in->has_int_imm_hi
                                ? ((((unsigned __int128)in->int_imm_hi) << 64) | (unsigned __int128)(uint64_t)in->int_imm)
                                : (ds.is_signed ? (unsigned __int128)(__int128)in->int_imm
                                                : (unsigned __int128)(uint64_t)in->int_imm);
                            char dbuf[48];
                            char *dp = dbuf + sizeof(dbuf) - 1;
                            *dp = '\0';
                            if (uv == 0) *--dp = '0';
                            else while (uv > 0) { *--dp = (char)('0' + (uv % 10u)); uv /= 10u; }
                            state[in->dst_local] = (SymVal){
                                .sym = fmt_arena(arena, "(_ bv%s %u)", dp, ds.width),
                                .sort = ds, .valid = 1
                            };
                        } else {
                            uint64_t uv = (uint64_t)in->int_imm;
                            if (ds.width < 64) uv &= ((1ULL << ds.width) - 1ULL);
                            state[in->dst_local] = (SymVal){
                                .sym = fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)uv, ds.width),
                                .sort = ds, .valid = 1
                            };
                        }
                    } else if (ds.kind == DX_SORT_BOOL) {
                        state[in->dst_local] = (SymVal){
                            .sym = in->int_imm ? "true" : "false",
                            .sort = ds, .valid = 1
                        };
                    }
                }
                break;

            case MIR_OP_CONST_BOOL:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    state[in->dst_local] = (SymVal){
                        .sym = in->int_imm ? "true" : "false",
                        .sort = (DxSort){ .kind = DX_SORT_BOOL }, .valid = 1
                    };
                }
                break;

            case MIR_OP_CONST_FLOAT:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (contract_val_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_FLOAT) {
                        char *fnm = fmt_arena(arena, "_fl%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", fnm);
                        dx_emit_sort(df, ds);
                        fputs(")\n", df);
                        state[in->dst_local] = (SymVal){ .sym = fnm, .sort = ds, .valid = 1 };
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                }
                break;

            case MIR_OP_CONST_NULL:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (bv_int_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_BV) {
                        state[in->dst_local] = (SymVal){
                            .sym = fmt_arena(arena, "(_ bv0 %u)", ds.width),
                            .sort = ds, .valid = 1
                        };
                    } else if (contract_val_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_BOOL) {
                        state[in->dst_local] = (SymVal){ .sym = "false", .sort = ds, .valid = 1 };
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                    for (uint32_t fi = 0; fi < tf_count; ++fi) {
                        if (tfields[fi].local_id != in->dst_local) continue;
                        if (tfields[fi].sort.kind == DX_SORT_BV) {
                            fstate[fi] = (SymVal){
                                .sym = fmt_arena(arena, "(_ bv0 %u)", tfields[fi].sort.width),
                                .sort = tfields[fi].sort, .valid = 1
                            };
                        } else if (tfields[fi].sort.kind == DX_SORT_BOOL) {
                            fstate[fi] = (SymVal){ .sym = "false", .sort = tfields[fi].sort, .valid = 1 };
                        } else {
                            char *fnm = fmt_arena(arena, "_fz%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", fnm);
                            dx_emit_sort(df, tfields[fi].sort);
                            fputs(")\n", df);
                            fstate[fi] = (SymVal){ .sym = fnm, .sort = tfields[fi].sort, .valid = 1 };
                        }
                    }
                    for (uint32_t si = 0; si < sa_count; ++si) {
                        if (sarrs[si].local_id != in->dst_local) continue;
                        if (sarrs[si].is_smt_arr) {
                            if (sarrs[si].elem_sort.kind == DX_SORT_BV || sarrs[si].elem_sort.kind == DX_SORT_BOOL) {
                                char *az = fmt_arena(arena, "_az%u", sym_seq++);
                                fprintf(df, "(define-fun %s () ", az);
                                emit_smt_arr_sort(df, sarrs[si].elem_sort);
                                fputc(' ', df);
                                emit_smt_arr_zero(df, sarrs[si].elem_sort);
                                fputs(")\n", df);
                                astate[sarrs[si].elem_off] = (SymVal){
                                    .sym = az, .sort = sarrs[si].elem_sort, .valid = 1, .is_smt_arr = 1
                                };
                            } else {
                                char *az = fmt_arena(arena, "_az%u", sym_seq++);
                                fprintf(df, "(declare-const %s ", az);
                                emit_smt_arr_sort(df, sarrs[si].elem_sort);
                                fputs(")\n", df);
                                astate[sarrs[si].elem_off] = (SymVal){
                                    .sym = az, .sort = sarrs[si].elem_sort, .valid = 1, .is_smt_arr = 1
                                };
                            }
                        } else {
                            for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                                if (sarrs[si].elem_sort.kind == DX_SORT_BV) {
                                    astate[sarrs[si].elem_off + k] = (SymVal){
                                        .sym = fmt_arena(arena, "(_ bv0 %u)", sarrs[si].elem_sort.width),
                                        .sort = sarrs[si].elem_sort, .valid = 1
                                    };
                                } else if (sarrs[si].elem_sort.kind == DX_SORT_BOOL) {
                                    astate[sarrs[si].elem_off + k] = (SymVal){
                                        .sym = "false", .sort = sarrs[si].elem_sort, .valid = 1
                                    };
                                } else {
                                    char *az = fmt_arena(arena, "_az%u", sym_seq++);
                                    fprintf(df, "(declare-const %s ", az);
                                    dx_emit_sort(df, sarrs[si].elem_sort);
                                    fputs(")\n", df);
                                    astate[sarrs[si].elem_off + k] = (SymVal){
                                        .sym = az, .sort = sarrs[si].elem_sort, .valid = 1
                                    };
                                }
                            }
                        }
                    }
                }
                break;

            case MIR_OP_COPY:
            case MIR_OP_LOAD:
            case MIR_OP_MOVE:
                if (proj_idx_cnt > 0 && check_no_abort && all_idx_proved)
                    cand_proved[flat_i] = 1;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    int tf_idx = -1;
                    int sa_src = -1;
                    const MirSymExpr *sa_ix = NULL;
                    if (in->has_src_path && in->src_path.proj_count == 1 &&
                        in->src_path.projs[0].kind == MIR_PROJ_FIELD) {
                        tf_idx = find_tracked_field(tfields, tf_count,
                                                    in->src_path.root_local,
                                                    in->src_path.projs[0].field_index);
                    } else if (in->has_src_path && in->src_path.proj_count == 1 &&
                               in->src_path.projs[0].kind == MIR_PROJ_INDEX) {
                        sa_src = find_scalar_arr(sarrs, sa_count, in->src_path.root_local);
                        sa_ix = &in->src_path.projs[0].index_expr;
                    } else if (in->has_src_path && in->src_path.proj_count == 2 &&
                               in->src_path.projs[0].kind == MIR_PROJ_FIELD &&
                               in->src_path.projs[1].kind == MIR_PROJ_INDEX) {
                        sa_src = find_scalar_arr_field(sarrs, sa_count,
                                                       in->src_path.root_local,
                                                       in->src_path.projs[0].field_index);
                        sa_ix = &in->src_path.projs[1].index_expr;
                    }
                    if (sa_src >= 0 && sa_ix) {
                        const ScalarArr *sa = &sarrs[sa_src];
                        const MirSymExpr *ix = sa_ix;
                        DxSort ds;
                        int has_ds = contract_val_sort(fn->locals[in->dst_local].type, &ds);
                        if (sa->is_smt_arr) {
                            const char *isym = (ix->kind == MIR_SYM_CONST && ix->value >= 0)
                                ? fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)ix->value)
                                : resolve_sym_idx64(arena, lc, state, ix);
                            if (astate[sa->elem_off].valid && isym && has_ds) {
                                char *an = fmt_arena(arena, "_ar%u", sym_seq++);
                                fprintf(df, "(define-fun %s () ", an);
                                dx_emit_sort(df, sa->elem_sort);
                                fprintf(df, " (select %s %s))\n", astate[sa->elem_off].sym, isym);
                                SymVal av = { .sym = an, .sort = sa->elem_sort, .valid = 1 };
                                const char *c = coerce_sym_bv(arena, av, ds);
                                state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                                         : (SymVal){ .valid = 0 };
                            } else {
                                state[in->dst_local].valid = 0;
                            }
                        } else if (ix->kind == MIR_SYM_CONST && ix->value >= 0 && (uint64_t)ix->value < sa->len) {
                            SymVal ev = astate[sa->elem_off + (uint64_t)ix->value];
                            const char *c = (ev.valid && has_ds) ? coerce_sym_bv(arena, ev, ds) : NULL;
                            state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                                     : (SymVal){ .valid = 0 };
                        } else if (contract_arr_all_valid(astate, sa) && has_ds) {
                            const char *isym = resolve_sym_idx64(arena, lc, state, ix);
                            if (isym) {
                                char *an = fmt_arena(arena, "_ar%u", sym_seq++);
                                fprintf(df, "(define-fun %s () ", an);
                                dx_emit_sort(df, sa->elem_sort);
                                fputc(' ', df);
                                for (uint64_t k = 0; k + 1 < sa->len; ++k)
                                    fprintf(df, "(ite (= %s (_ bv%llu 64)) %s ",
                                            isym, (unsigned long long)k, astate[sa->elem_off + k].sym);
                                fputs(astate[sa->elem_off + sa->len - 1].sym, df);
                                for (uint64_t k = 0; k + 1 < sa->len; ++k) fputc(')', df);
                                fputs(")\n", df);
                                SymVal av = { .sym = an, .sort = sa->elem_sort, .valid = 1 };
                                const char *c = coerce_sym_bv(arena, av, ds);
                                state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                                         : (SymVal){ .valid = 0 };
                            } else {
                                state[in->dst_local].valid = 0;
                            }
                        } else {
                            state[in->dst_local].valid = 0;
                        }
                    } else if (sa_src < 0 && sa_ix && in->src_path.proj_count == 1 &&
                               in->src_path.projs[0].kind == MIR_PROJ_INDEX &&
                               in->src_path.root_local < lc &&
                               state[in->src_path.root_local].has_vec_arr &&
                               state[in->src_path.root_local].vec_arr_sym) {
                        SymVal vsv = state[in->src_path.root_local];
                        DxSort ds;
                        int has_ds = contract_val_sort(fn->locals[in->dst_local].type, &ds);
                        const char *isym = (sa_ix->kind == MIR_SYM_CONST && sa_ix->value >= 0)
                            ? fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)sa_ix->value)
                            : resolve_sym_idx64(arena, lc, state, sa_ix);
                        if (isym && has_ds) {
                            char *an = fmt_arena(arena, "_var%u", sym_seq++);
                            fprintf(df, "(define-fun %s () ", an);
                            dx_emit_sort(df, vsv.vec_elem_sort);
                            fprintf(df, " (select %s %s))\n", vsv.vec_arr_sym, isym);
                            strvec_push_unique(&idx_terms, isym);
                            SymVal av = { .sym = an, .sort = vsv.vec_elem_sort, .valid = 1 };
                            const char *c = coerce_sym_bv(arena, av, ds);
                            state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                                     : (SymVal){ .valid = 0 };
                        } else {
                            state[in->dst_local].valid = 0;
                        }
                    } else if (sa_src < 0 && sa_ix && in->src_path.proj_count == 1 &&
                               in->src_path.projs[0].kind == MIR_PROJ_INDEX &&
                               in->src_path.root_local < lc &&
                               state[in->src_path.root_local].slice_arr_sym &&
                               state[in->src_path.root_local].slice_base_off) {
                        SymVal ssv = state[in->src_path.root_local];
                        DxSort ds;
                        int has_ds = contract_val_sort(fn->locals[in->dst_local].type, &ds);
                        const char *isym = (sa_ix->kind == MIR_SYM_CONST && sa_ix->value >= 0)
                            ? fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)sa_ix->value)
                            : resolve_sym_idx64(arena, lc, state, sa_ix);
                        if (isym && has_ds) {
                            char *an = fmt_arena(arena, "_sar%u", sym_seq++);
                            fprintf(df, "(define-fun %s () ", an);
                            dx_emit_sort(df, ssv.slice_elem_sort);
                            fprintf(df, " (select %s (bvadd %s %s)))\n",
                                    ssv.slice_arr_sym, ssv.slice_base_off, isym);
                            strvec_push_unique(&idx_terms,
                                fmt_arena(arena, "(bvadd %s %s)", ssv.slice_base_off, isym));
                            SymVal av = { .sym = an, .sort = ssv.slice_elem_sort, .valid = 1 };
                            const char *c = coerce_sym_bv(arena, av, ds);
                            state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                                     : (SymVal){ .valid = 0 };
                        } else {
                            state[in->dst_local].valid = 0;
                        }
                    } else if (in->has_src_path && in->src_path.proj_count == 1 &&
                               in->src_path.projs[0].kind == MIR_PROJ_FIELD &&
                               in->src_path.root_local < lc &&
                               state[in->src_path.root_local].has_tuple_lens &&
                               in->src_path.projs[0].field_index < 2) {
                        const char *tlen = in->src_path.projs[0].field_index == 0
                            ? state[in->src_path.root_local].tuple_len0
                            : state[in->src_path.root_local].tuple_len1;
                        state[in->dst_local] = (SymVal){ .sym = tlen, .sort = slice_len_sort,
                                                         .valid = tlen != NULL, .is_slice_len = 1 };
                    } else if (tf_idx >= 0 && fstate[tf_idx].valid) {
                        DxSort ds;
                        SymVal sv = fstate[tf_idx];
                        if (contract_val_sort(fn->locals[in->dst_local].type, &ds)) {
                            const char *c = coerce_sym_bv(arena, sv, ds);
                            state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                                     : (SymVal){ .valid = 0 };
                        } else {
                            state[in->dst_local] = sv;
                        }
                    } else if (in->has_src_path && in->src_path.proj_count == 0 &&
                               in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                        DxSort ds;
                        SymVal sv = state[in->src_path.root_local];
                        MirTypeKind kind = fn->locals[in->dst_local].type->kind;
                        if (is_meta_copy_kind(&sv, kind)) {
                            state[in->dst_local] = sv;
                        } else if (contract_val_sort(fn->locals[in->dst_local].type, &ds)) {
                            const char *c = coerce_sym_bv(arena, sv, ds);
                            state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                                     : (SymVal){ .valid = 0 };
                        } else {
                            state[in->dst_local] = sv;
                        }
                    } else if (in->has_src_path && in->src_path.proj_count == 0 &&
                               in->src_path.root_local < lc &&
                               is_meta_copy_kind(&state[in->src_path.root_local],
                                                 fn->locals[in->dst_local].type->kind)) {
                        state[in->dst_local] = state[in->src_path.root_local];
                    } else {
                        DxSort ds;
                        if (contract_val_sort(fn->locals[in->dst_local].type, &ds) &&
                            (ds.kind == DX_SORT_BV || ds.kind == DX_SORT_BOOL || ds.kind == DX_SORT_FLOAT)) {
                            char *un = fmt_arena(arena, "_u%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", un);
                            dx_emit_sort(df, ds);
                            fputs(")\n", df);
                            state[in->dst_local] = (SymVal){ .sym = un, .sort = ds, .valid = 1 };
                        } else {
                            state[in->dst_local].valid = 0;
                        }
                    }
                    /* Propagate tracked fields on whole-struct copy/move. */
                    if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc) {
                        mut_loan[in->dst_local] = mut_loan[in->src_path.root_local];
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != in->dst_local) continue;
                            int si = find_tracked_field(tfields, tf_count,
                                                        in->src_path.root_local,
                                                        tfields[fi].field_idx);
                            if (si >= 0) fstate[fi] = fstate[si];
                            else fstate[fi].valid = 0;
                        }
                        for (uint32_t dsi = 0; dsi < sa_count; ++dsi) {
                            if (sarrs[dsi].local_id != in->dst_local) continue;
                            int ssi = sarrs[dsi].has_field_idx
                                ? find_scalar_arr_field(sarrs, sa_count, in->src_path.root_local, sarrs[dsi].field_idx)
                                : find_scalar_arr(sarrs, sa_count, in->src_path.root_local);
                            if (sarrs[dsi].is_smt_arr) {
                                if (ssi >= 0 && sarrs[ssi].is_smt_arr && sarrs[dsi].len == sarrs[ssi].len &&
                                    dx_sorts_equal(sarrs[dsi].elem_sort, sarrs[ssi].elem_sort))
                                    astate[sarrs[dsi].elem_off] = astate[sarrs[ssi].elem_off];
                                else
                                    astate[sarrs[dsi].elem_off].valid = 0;
                            } else if (ssi >= 0 && sarrs[dsi].len == sarrs[ssi].len &&
                                dx_sorts_equal(sarrs[dsi].elem_sort, sarrs[ssi].elem_sort)) {
                                for (uint64_t k = 0; k < sarrs[dsi].len; ++k)
                                    astate[sarrs[dsi].elem_off + k] = astate[sarrs[ssi].elem_off + k];
                            } else {
                                for (uint64_t k = 0; k < sarrs[dsi].len; ++k)
                                    astate[sarrs[dsi].elem_off + k].valid = 0;
                            }
                        }
                    } else {
                        mut_loan[in->dst_local] = 0;
                        for (uint32_t fi = 0; fi < tf_count; ++fi)
                            if (tfields[fi].local_id == in->dst_local) fstate[fi].valid = 0;
                        for (uint32_t dsi = 0; dsi < sa_count; ++dsi) {
                            if (sarrs[dsi].local_id != in->dst_local) continue;
                            if (sarrs[dsi].is_smt_arr) {
                                astate[sarrs[dsi].elem_off].valid = 0;
                            } else {
                                for (uint64_t k = 0; k < sarrs[dsi].len; ++k)
                                    astate[sarrs[dsi].elem_off + k].valid = 0;
                            }
                        }
                    }
                }
                break;

            case MIR_OP_STORE:
            case MIR_OP_REINIT:
                if (proj_idx_cnt > 0 && check_no_abort && all_idx_proved)
                    cand_proved[flat_i] = 1;
                if (in->has_dst_path && in->dst_path.proj_count == 2 &&
                    in->dst_path.projs[0].kind == MIR_PROJ_INDEX &&
                    in->dst_path.projs[1].kind == MIR_PROJ_FIELD) {
                    if (in->dst_path.projs[0].index_expr.kind == MIR_SYM_CONST &&
                        in->dst_path.projs[0].index_expr.value >= 0) {
                        uint64_t ei = (uint64_t)in->dst_path.projs[0].index_expr.value;
                        int tf_idx = find_tracked_field_elem(tfields, tf_count, in->dst_path.root_local,
                                                             in->dst_path.projs[1].field_index, 1, ei);
                        if (tf_idx >= 0) {
                            if (in->has_src_path && in->src_path.proj_count == 0 &&
                                in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                                const char *c = coerce_sym_bv(arena, state[in->src_path.root_local],
                                                              tfields[tf_idx].sort);
                                fstate[tf_idx] = c ? (SymVal){ .sym = c, .sort = tfields[tf_idx].sort, .valid = 1 }
                                                   : (SymVal){ .valid = 0 };
                            } else {
                                fstate[tf_idx].valid = 0;
                            }
                        }
                    } else {
                        /* Dynamic array-of-struct element write invalidates tracked fields conservatively. */
                        for (uint32_t fi = 0; fi < tf_count; ++fi)
                            if (tfields[fi].local_id == in->dst_path.root_local &&
                                tfields[fi].has_elem_idx &&
                                tfields[fi].field_idx == in->dst_path.projs[1].field_index)
                                fstate[fi].valid = 0;
                    }
                } else if (in->has_dst_path && in->dst_path.proj_count == 2 &&
                           in->dst_path.projs[0].kind == MIR_PROJ_FIELD &&
                           in->dst_path.projs[1].kind == MIR_PROJ_INDEX) {
                        int dsa = find_scalar_arr_field(sarrs, sa_count, in->dst_path.root_local,
                                                    in->dst_path.projs[0].field_index);
                    if (dsa >= 0) {
                        const ScalarArr *sa = &sarrs[dsa];
                        const MirSymExpr *ix = &in->dst_path.projs[1].index_expr;
                        const char *vsym = NULL;
                        if (in->has_src_path && in->src_path.proj_count == 0 &&
                            in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                            vsym = coerce_sym_bv(arena, state[in->src_path.root_local], sa->elem_sort);
                        }
                        if (sa->is_smt_arr) {
                            const char *isym = (ix->kind == MIR_SYM_CONST && ix->value >= 0)
                                ? fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)ix->value)
                                : resolve_sym_idx64(arena, lc, state, ix);
                            SymVal prev = astate[sa->elem_off];
                            if (vsym && isym && prev.valid) {
                                char *aw = fmt_arena(arena, "_aw%u", sym_seq++);
                                fprintf(df, "(define-fun %s () ", aw);
                                emit_smt_arr_sort(df, sa->elem_sort);
                                fprintf(df, " (store %s %s %s))\n", prev.sym, isym, vsym);
                                astate[sa->elem_off] = (SymVal){ .sym = aw, .sort = sa->elem_sort, .valid = 1, .is_smt_arr = 1 };
                            } else {
                                astate[sa->elem_off].valid = 0;
                            }
                        } else if (ix->kind == MIR_SYM_CONST && ix->value >= 0 && (uint64_t)ix->value < sa->len) {
                            astate[sa->elem_off + (uint64_t)ix->value] =
                                vsym ? (SymVal){ .sym = vsym, .sort = sa->elem_sort, .valid = 1 }
                                     : (SymVal){ .valid = 0 };
                        } else {
                            const char *isym = vsym ? resolve_sym_idx64(arena, lc, state, ix) : NULL;
                            for (uint64_t k = 0; k < sa->len; ++k) {
                                SymVal prev = astate[sa->elem_off + k];
                                if (isym && prev.valid) {
                                    char *aw = fmt_arena(arena, "_aw%u", sym_seq++);
                                    fprintf(df, "(define-fun %s () ", aw);
                                    dx_emit_sort(df, sa->elem_sort);
                                    fprintf(df, " (ite (= %s (_ bv%llu 64)) %s %s))\n",
                                            isym, (unsigned long long)k, vsym, prev.sym);
                                    astate[sa->elem_off + k] = (SymVal){ .sym = aw, .sort = sa->elem_sort, .valid = 1 };
                                } else {
                                    astate[sa->elem_off + k].valid = 0;
                                }
                            }
                        }
                    }
                } else if (in->has_dst_path && in->dst_path.proj_count == 1 &&
                    in->dst_path.projs[0].kind == MIR_PROJ_FIELD) {
                    if (in->dst_path.root_local < lc &&
                        in->dst_path.projs[0].field_index < 2 &&
                        fn->locals[in->dst_path.root_local].type &&
                        fn->locals[in->dst_path.root_local].type->kind == MIR_TY_STRUCT &&
                        fn->locals[in->dst_path.root_local].type->name &&
                        !strncmp(fn->locals[in->dst_path.root_local].type->name, "$$tuple$$", 9) &&
                        in->has_src_path && in->src_path.proj_count == 0) {
                        const char *slen = known_slice_len(arena, fn, state, &in->src_path);
                        if (slen) {
                            state[in->dst_path.root_local].has_tuple_lens = 1;
                            if (in->dst_path.projs[0].field_index == 0)
                                state[in->dst_path.root_local].tuple_len0 = slen;
                            else
                                state[in->dst_path.root_local].tuple_len1 = slen;
                        }
                    }
                    int tf_idx = find_tracked_field(tfields, tf_count,
                                                    in->dst_path.root_local,
                                                    in->dst_path.projs[0].field_index);
                    if (tf_idx >= 0) {
                        if (in->has_src_path && in->src_path.proj_count == 0 &&
                            in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                            const char *c = coerce_sym_bv(arena, state[in->src_path.root_local],
                                                          tfields[tf_idx].sort);
                            fstate[tf_idx] = c ? (SymVal){ .sym = c, .sort = tfields[tf_idx].sort, .valid = 1 }
                                               : (SymVal){ .valid = 0 };
                        } else {
                            char *hv = fmt_arena(arena, "_fhv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", hv);
                            dx_emit_sort(df, tfields[tf_idx].sort);
                            fputs(")\n", df);
                            fstate[tf_idx] = (SymVal){ .sym = hv, .sort = tfields[tf_idx].sort, .valid = 1 };
                        }
                    } else {
                        int dsa = find_scalar_arr_field(sarrs, sa_count,
                                                        in->dst_path.root_local,
                                                        in->dst_path.projs[0].field_index);
                        if (dsa >= 0) {
                            int ssa = -1;
                            if (in->has_src_path && in->src_path.root_local < lc) {
                                if (in->src_path.proj_count == 0)
                                    ssa = find_scalar_arr(sarrs, sa_count, in->src_path.root_local);
                                else if (in->src_path.proj_count == 1 && in->src_path.projs[0].kind == MIR_PROJ_FIELD)
                                    ssa = find_scalar_arr_field(sarrs, sa_count, in->src_path.root_local,
                                                                in->src_path.projs[0].field_index);
                            }
                            if (sarrs[dsa].is_smt_arr) {
                                if (ssa >= 0 && sarrs[ssa].is_smt_arr && sarrs[dsa].len == sarrs[ssa].len &&
                                    dx_sorts_equal(sarrs[dsa].elem_sort, sarrs[ssa].elem_sort))
                                    astate[sarrs[dsa].elem_off] = astate[sarrs[ssa].elem_off];
                                else
                                    astate[sarrs[dsa].elem_off].valid = 0;
                            } else if (ssa >= 0 && sarrs[dsa].len == sarrs[ssa].len &&
                                dx_sorts_equal(sarrs[dsa].elem_sort, sarrs[ssa].elem_sort)) {
                                for (uint64_t k = 0; k < sarrs[dsa].len; ++k)
                                    astate[sarrs[dsa].elem_off + k] = astate[sarrs[ssa].elem_off + k];
                            } else {
                                for (uint64_t k = 0; k < sarrs[dsa].len; ++k)
                                    astate[sarrs[dsa].elem_off + k].valid = 0;
                            }
                        }
                    }
                } else if (in->has_dst_path && in->dst_path.proj_count == 1 &&
                           in->dst_path.projs[0].kind == MIR_PROJ_INDEX) {
                    int dsa = find_scalar_arr(sarrs, sa_count, in->dst_path.root_local);
                    if (dsa >= 0) {
                        const ScalarArr *sa = &sarrs[dsa];
                        const MirSymExpr *ix = &in->dst_path.projs[0].index_expr;
                        const char *vsym = NULL;
                        if (in->has_src_path && in->src_path.proj_count == 0 &&
                            in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                            vsym = coerce_sym_bv(arena, state[in->src_path.root_local], sa->elem_sort);
                        }
                        if (sa->is_smt_arr) {
                            const char *isym = (ix->kind == MIR_SYM_CONST && ix->value >= 0)
                                ? fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)ix->value)
                                : resolve_sym_idx64(arena, lc, state, ix);
                            SymVal prev = astate[sa->elem_off];
                            if (vsym && isym && prev.valid) {
                                char *aw = fmt_arena(arena, "_aw%u", sym_seq++);
                                fprintf(df, "(define-fun %s () ", aw);
                                emit_smt_arr_sort(df, sa->elem_sort);
                                fprintf(df, " (store %s %s %s))\n", prev.sym, isym, vsym);
                                astate[sa->elem_off] = (SymVal){ .sym = aw, .sort = sa->elem_sort, .valid = 1, .is_smt_arr = 1 };
                            } else {
                                astate[sa->elem_off].valid = 0;
                            }
                        } else if (ix->kind == MIR_SYM_CONST && ix->value >= 0 && (uint64_t)ix->value < sa->len) {
                            astate[sa->elem_off + (uint64_t)ix->value] =
                                vsym ? (SymVal){ .sym = vsym, .sort = sa->elem_sort, .valid = 1 }
                                     : (SymVal){ .valid = 0 };
                        } else {
                            const char *isym = vsym ? resolve_sym_idx64(arena, lc, state, ix) : NULL;
                            for (uint64_t k = 0; k < sa->len; ++k) {
                                SymVal prev = astate[sa->elem_off + k];
                                if (isym && prev.valid) {
                                    char *aw = fmt_arena(arena, "_aw%u", sym_seq++);
                                    fprintf(df, "(define-fun %s () ", aw);
                                    dx_emit_sort(df, sa->elem_sort);
                                    fprintf(df, " (ite (= %s (_ bv%llu 64)) %s %s))\n",
                                            isym, (unsigned long long)k, vsym, prev.sym);
                                    astate[sa->elem_off + k] = (SymVal){ .sym = aw, .sort = sa->elem_sort, .valid = 1 };
                                } else {
                                    astate[sa->elem_off + k].valid = 0;
                                }
                            }
                        }
                    } else if (in->dst_path.root_local < lc &&
                               fn->locals[in->dst_path.root_local].type &&
                               fn->locals[in->dst_path.root_local].type->kind == MIR_TY_VEC) {
                        uint32_t vlid = in->dst_path.root_local;
                        SymVal *vsv = &state[vlid];
                        const MirSymExpr *ix = &in->dst_path.projs[0].index_expr;
                        const char *vsym = NULL;
                        if (vsv->has_vec_arr && vsv->vec_arr_sym &&
                            in->has_src_path && in->src_path.proj_count == 0 &&
                            in->src_path.root_local < lc && state[in->src_path.root_local].valid)
                            vsym = coerce_sym_bv(arena, state[in->src_path.root_local], vsv->vec_elem_sort);
                        const char *isym = vsym ? ((ix->kind == MIR_SYM_CONST && ix->value >= 0)
                            ? fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)ix->value)
                            : resolve_sym_idx64(arena, lc, state, ix)) : NULL;
                        if (vsym && isym && vsv->has_vec_arr && vsv->vec_arr_sym) {
                            char *aw = fmt_arena(arena, "_vaw%u", sym_seq++);
                            fprintf(df, "(define-fun %s () ", aw);
                            emit_smt_arr_sort(df, vsv->vec_elem_sort);
                            fprintf(df, " (store %s %s %s))\n", vsv->vec_arr_sym, isym, vsym);
                            vsv->vec_arr_sym = aw;
                            strvec_push_unique(&idx_terms, isym);
                        } else {
                            vsv->has_vec_arr = 0;
                            vsv->vec_arr_sym = NULL;
                        }
                    } else if (in->dst_path.projs[0].index_expr.kind == MIR_SYM_CONST &&
                               in->dst_path.projs[0].index_expr.value >= 0 &&
                               in->has_src_path && in->src_path.proj_count == 0 &&
                               in->src_path.root_local < lc) {
                        uint64_t ei = (uint64_t)in->dst_path.projs[0].index_expr.value;
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != in->dst_path.root_local ||
                                !tfields[fi].has_elem_idx || tfields[fi].elem_idx != ei) continue;
                            int si = find_tracked_field(tfields, tf_count,
                                                        in->src_path.root_local,
                                                        tfields[fi].field_idx);
                            if (si >= 0) fstate[fi] = fstate[si];
                            else fstate[fi].valid = 0;
                        }
                    }
                } else if (in->has_dst_path && in->dst_path.proj_count == 0 &&
                           in->dst_path.root_local < lc) {
                    uint32_t dl = in->dst_path.root_local;
                    if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                        DxSort ds;
                        SymVal sv = state[in->src_path.root_local];
                        MirTypeKind kind = fn->locals[dl].type->kind;
                        if (is_meta_copy_kind(&sv, kind)) {
                            state[dl] = sv;
                        } else if (contract_val_sort(fn->locals[dl].type, &ds)) {
                            const char *c = coerce_sym_bv(arena, sv, ds);
                            state[dl] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                          : (SymVal){ .valid = 0 };
                        } else {
                            state[dl].valid = 0;
                        }
                    } else if (in->has_src_path && in->src_path.proj_count == 0 &&
                               in->src_path.root_local < lc &&
                               is_meta_copy_kind(&state[in->src_path.root_local],
                                                 fn->locals[dl].type->kind)) {
                        state[dl] = state[in->src_path.root_local];
                    } else {
                        state[dl].valid = 0;
                    }
                    if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc) {
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != dl) continue;
                            int si = find_tracked_field(tfields, tf_count,
                                                        in->src_path.root_local,
                                                        tfields[fi].field_idx);
                            if (si >= 0) fstate[fi] = fstate[si];
                            else fstate[fi].valid = 0;
                        }
                        for (uint32_t dsi = 0; dsi < sa_count; ++dsi) {
                            if (sarrs[dsi].local_id != dl) continue;
                            int ssi = sarrs[dsi].has_field_idx
                                ? find_scalar_arr_field(sarrs, sa_count, in->src_path.root_local, sarrs[dsi].field_idx)
                                : find_scalar_arr(sarrs, sa_count, in->src_path.root_local);
                            if (sarrs[dsi].is_smt_arr) {
                                if (ssi >= 0 && sarrs[ssi].is_smt_arr && sarrs[dsi].len == sarrs[ssi].len &&
                                    dx_sorts_equal(sarrs[dsi].elem_sort, sarrs[ssi].elem_sort))
                                    astate[sarrs[dsi].elem_off] = astate[sarrs[ssi].elem_off];
                                else
                                    astate[sarrs[dsi].elem_off].valid = 0;
                            } else if (ssi >= 0 && sarrs[dsi].len == sarrs[ssi].len &&
                                dx_sorts_equal(sarrs[dsi].elem_sort, sarrs[ssi].elem_sort)) {
                                for (uint64_t k = 0; k < sarrs[dsi].len; ++k)
                                    astate[sarrs[dsi].elem_off + k] = astate[sarrs[ssi].elem_off + k];
                            } else {
                                for (uint64_t k = 0; k < sarrs[dsi].len; ++k)
                                    astate[sarrs[dsi].elem_off + k].valid = 0;
                            }
                        }
                    } else {
                        for (uint32_t fi = 0; fi < tf_count; ++fi)
                            if (tfields[fi].local_id == dl) fstate[fi].valid = 0;
                        for (uint32_t dsi = 0; dsi < sa_count; ++dsi) {
                            if (sarrs[dsi].local_id != dl) continue;
                            if (sarrs[dsi].is_smt_arr) {
                                astate[sarrs[dsi].elem_off].valid = 0;
                            } else {
                                for (uint64_t k = 0; k < sarrs[dsi].len; ++k)
                                    astate[sarrs[dsi].elem_off + k].valid = 0;
                            }
                        }
                    }
                }
                if (in->has_dst_path && in->dst_path.root_local < lc &&
                    fn->locals[in->dst_path.root_local].is_global &&
                    mir_type_has_inv(mod, fn->locals[in->dst_path.root_local].type)) {
                    emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                   in->dst_path.root_local,
                                   fn->locals[in->dst_path.root_local].type,
                                   0, 0, tfields, tf_count, fstate, 0,
                                   in->line, in->col, "global store");
                }
                break;

            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
                    in->has_src_path && in->src_path.proj_count == 0 &&
                    in->has_src2_path && in->src2_path.proj_count == 0) {
                    DxSort ds;
                    if (contract_val_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_FLOAT) {
                        /* IEEE floating-point arithmetic (+, -, *, /, %) never aborts/traps in Whisky. */
                        char *ft = fmt_arena(arena, "_fop%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", ft);
                        dx_emit_sort(df, ds);
                        fputs(")\n", df);
                        state[in->dst_local] = (SymVal){ .sym = ft, .sort = ds, .valid = 1 };
                        break;
                    }
                    if (!bv_int_sort(fn->locals[in->dst_local].type, &ds) || !is_bv_scalar(ds)) {
                        if (ds.kind == DX_SORT_BOOL &&
                            (in->sub_op == MIR_BIN_AND || in->sub_op == MIR_BIN_OR || in->sub_op == MIR_BIN_XOR)) {
                            SymVal lv = state[in->src_path.root_local];
                            SymVal rv = state[in->src2_path.root_local];
                            const char *ls = coerce_sym_bv(arena, lv, ds);
                            const char *rs = coerce_sym_bv(arena, rv, ds);
                            if (ls && rs) {
                                const char *bop = in->sub_op == MIR_BIN_AND ? "and" :
                                                  in->sub_op == MIR_BIN_OR  ? "or"  : "distinct";
                                char *t = fmt_arena(arena, "_t%u", sym_seq++);
                                fprintf(df, "(define-fun %s () Bool (%s %s %s))\n", t, bop, ls, rs);
                                state[in->dst_local] = (SymVal){ .sym = t, .sort = ds, .valid = 1 };
                            } else {
                                state[in->dst_local].valid = 0;
                            }
                        } else {
                            state[in->dst_local].valid = 0;
                        }
                        break;
                    }
                    const char *ls = coerce_sym_bv(arena, state[in->src_path.root_local], ds);
                    const char *rs = coerce_sym_bv(arena, state[in->src2_path.root_local], ds);
                    if (!ls || !rs) {
                        if (check_no_abort && in->op == MIR_OP_CHECKED_BINOP) {
                            PUSH_OB_EX(pc_sym, "false", in->line, in->col,
                                       (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) ? "div0" : "overflow",
                                       "checked arithmetic",
                                       fmt_arena(arena, "%s (line %u): cannot prove checked arithmetic will not overflow or trap (unknown operand)",
                                                 fn->name, in->line),
                                       "ensure operands are bounded or use wrapping +% / -% / *%");
                        }
                        state[in->dst_local].valid = 0;
                        break;
                    }
                    uint32_t w = ds.width;
                    int sgn = ds.is_signed;
                    const char *op = "bvadd";
                    switch (in->sub_op) {
                    case MIR_BIN_ADD: op = "bvadd"; break;
                    case MIR_BIN_SUB: op = "bvsub"; break;
                    case MIR_BIN_MUL: op = "bvmul"; break;
                    case MIR_BIN_DIV: op = sgn ? "bvsdiv" : "bvudiv"; break;
                    case MIR_BIN_MOD: op = sgn ? "bvsrem" : "bvurem"; break;
                    case MIR_BIN_AND: op = "bvand"; break;
                    case MIR_BIN_OR:  op = "bvor";  break;
                    case MIR_BIN_XOR: op = "bvxor"; break;
                    case MIR_BIN_SHL: op = "bvshl"; break;
                    case MIR_BIN_SHR: op = sgn ? "bvashr" : "bvlshr"; break;
                    default: break;
                    }
                    char *t = fmt_arena(arena, "_t%u", sym_seq++);
                    fprintf(df, "(define-fun %s () (_ BitVec %u) (%s %s %s))\n", t, w, op, ls, rs);
                    if (in->sub_op == MIR_BIN_MOD && !sgn) {
                        /* Euclidean remainder tautology (BitVec.umod_lt in Lean stdlib):
                         * avoids 32/64-bit divider bit-blasting timeout in Z3/cvc5 (e.g. gcd). */
                        fprintf(df, "(assert (=> (distinct %s (_ bv0 %u)) (bvult %s %s)))\n",
                                rs, w, t, rs);
                    }
                    if (check_no_abort && in->op == MIR_OP_CHECKED_BINOP) {
                        int emitted_safety = 0;
                        if (in->sub_op == MIR_BIN_ADD) {
                            emitted_safety = 1;
                            if (sgn) {
                                const char *ml = bv_msb(arena, ls, w), *mr = bv_msb(arena, rs, w), *mt = bv_msb(arena, t, w);
                                PUSH_OB_EX(pc_sym, fmt_arena(arena, "(not (and (= %s %s) (distinct %s %s)))", ml, mr, mt, ml),
                                           in->line, in->col, "overflow", "signed add no-overflow",
                                           na_chain ? fmt_arena(arena, "checked signed ADD may overflow under @no_abort (call chain: %s)", na_chain)
                                                    : "checked signed ADD may overflow under @no_abort",
                                           "add a `@requires(...)` bound (e.g., for positive values `rhs <= MAX - lhs`) or guard before adding");
                            } else {
                                PUSH_OB_EX(pc_sym, fmt_arena(arena, "(not (bvult %s %s))", t, ls),
                                           in->line, in->col, "overflow", "unsigned add no-overflow",
                                           na_chain ? fmt_arena(arena, "checked unsigned ADD may overflow under @no_abort (call chain: %s)", na_chain)
                                                    : "checked unsigned ADD may overflow under @no_abort",
                                           "add `@requires(rhs <= MAX - lhs)` (or guard with `if (rhs <= MAX - lhs)`) before adding");
                            }
                        } else if (in->sub_op == MIR_BIN_SUB) {
                            emitted_safety = 1;
                            if (sgn) {
                                const char *ml = bv_msb(arena, ls, w), *mr = bv_msb(arena, rs, w), *mt = bv_msb(arena, t, w);
                                PUSH_OB_EX(pc_sym, fmt_arena(arena, "(not (and (distinct %s %s) (distinct %s %s)))", ml, mr, mt, ml),
                                           in->line, in->col, "overflow", "signed sub no-overflow",
                                           na_chain ? fmt_arena(arena, "checked signed SUB may overflow under @no_abort (call chain: %s)", na_chain)
                                                    : "checked signed SUB may overflow under @no_abort",
                                           "add `@requires(...)` range bounds before subtracting");
                            } else {
                                PUSH_OB_EX(pc_sym, fmt_arena(arena, "(not (bvult %s %s))", ls, rs),
                                           in->line, in->col, "overflow", "unsigned sub no-underflow",
                                           na_chain ? fmt_arena(arena, "checked unsigned SUB may underflow under @no_abort (call chain: %s)", na_chain)
                                                    : "checked unsigned SUB may underflow under @no_abort",
                                           "require `lhs >= rhs` before unsigned subtraction");
                            }
                        } else if (in->sub_op == MIR_BIN_MUL) {
                            emitted_safety = 1;
                            if (sgn) {
                                PUSH_OB_EX(pc_sym,
                                           fmt_arena(arena, "(= (bvmul ((_ sign_extend %u) %s) ((_ sign_extend %u) %s)) ((_ sign_extend %u) %s))",
                                                     w, ls, w, rs, w, t),
                                           in->line, in->col, "overflow", "signed mul no-overflow",
                                           na_chain ? fmt_arena(arena, "checked signed MUL may overflow under @no_abort (call chain: %s)", na_chain)
                                                    : "checked signed MUL may overflow under @no_abort",
                                           "bound operands via `@requires(...)` or widen before multiplying");
                            } else {
                                PUSH_OB_EX(pc_sym,
                                           fmt_arena(arena, "(= ((_ extract %u %u) (bvmul ((_ zero_extend %u) %s) ((_ zero_extend %u) %s))) (_ bv0 %u))",
                                                     2 * w - 1, w, w, ls, w, rs, w),
                                           in->line, in->col, "overflow", "unsigned mul no-overflow",
                                           na_chain ? fmt_arena(arena, "checked unsigned MUL may overflow under @no_abort (call chain: %s)", na_chain)
                                                    : "checked unsigned MUL may overflow under @no_abort",
                                           "bound operands via `@requires(...)` or widen before multiplying");
                            }
                        } else if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
                            emitted_safety = 1;
                            PUSH_OB_EX(pc_sym, fmt_arena(arena, "(distinct %s (_ bv0 %u))", rs, w),
                                       in->line, in->col, "div0", "divisor != 0",
                                       na_chain ? fmt_arena(arena, "division/modulo by zero possible under @no_abort (call chain: %s)", na_chain)
                                                : "division/modulo by zero possible under @no_abort",
                                       "add `@requires(d != 0)` or guard against zero divisor");
                            if (sgn) {
                                PUSH_OB_EX(pc_sym,
                                           fmt_arena(arena, "(not (and (= %s %s) (= %s %s)))",
                                                     ls, bv_min_signed(arena, w), rs, bv_all_ones(arena, w)),
                                           in->line, in->col, "div_overflow", "!(lhs == INT_MIN && rhs == -1)",
                                           na_chain ? fmt_arena(arena, "signed division/modulo INT_MIN / -1 overflow possible under @no_abort (call chain: %s)", na_chain)
                                                    : "signed division/modulo INT_MIN / -1 overflow possible under @no_abort",
                                           "add `@requires(!(a == INT_MIN && d == -1))` (or `d != -1` / `a > INT_MIN`)");
                            }
                        }
                        if (emitted_safety && (proj_idx_cnt == 0 || all_idx_proved))
                            cand_proved[flat_i] = 1;
                    } else if (check_no_abort && in->op == MIR_OP_WRAP_BINOP &&
                               (in->sub_op == MIR_BIN_SHL || in->sub_op == MIR_BIN_SHR)) {
                        PUSH_OB_EX(pc_sym, fmt_arena(arena, "(bvult %s (_ bv%u %u))", rs, w, w),
                                   in->line, in->col, "shift",
                                   fmt_arena(arena, "shift < %u", w),
                                   "shift count >= bit width (poison/UB) possible under @no_abort",
                                   "mask shift count or add `@requires(s < bit_width)`");
                        if (proj_idx_cnt == 0 || all_idx_proved)
                            cand_proved[flat_i] = 1;
                    }
                    state[in->dst_local] = (SymVal){ .sym = t, .sort = ds, .valid = 1 };
                } else if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    state[in->dst_local].valid = 0;
                }
                break;

            case MIR_OP_CMP:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
                    in->has_src_path && in->src_path.proj_count == 0 &&
                    in->has_src2_path && in->src2_path.proj_count == 0) {
                    SymVal lv = state[in->src_path.root_local];
                    SymVal rv = state[in->src2_path.root_local];
                    if (!lv.valid || !rv.valid) { state[in->dst_local].valid = 0; break; }
                    if (lv.sort.kind == DX_SORT_BOOL && rv.sort.kind == DX_SORT_BOOL) {
                        const char *cop = in->sub_op == MIR_CMP_EQ ? "=" : "distinct";
                        char *t = fmt_arena(arena, "_c%u", sym_seq++);
                        fprintf(df, "(define-fun %s () Bool (%s %s %s))\n", t, cop, lv.sym, rv.sym);
                        state[in->dst_local] = (SymVal){ .sym = t, .sort = (DxSort){ .kind = DX_SORT_BOOL }, .valid = 1 };
                        break;
                    }
                    if (lv.sort.kind == DX_SORT_FLOAT || rv.sort.kind == DX_SORT_FLOAT) {
                        char *t = fmt_arena(arena, "_fc%u", sym_seq++);
                        fprintf(df, "(declare-const %s Bool)\n", t);
                        state[in->dst_local] = (SymVal){ .sym = t, .sort = (DxSort){ .kind = DX_SORT_BOOL }, .valid = 1 };
                        break;
                    }
                    DxSort cs = lv.sort;
                    const char *rs = coerce_sym_bv(arena, rv, cs);
                    if (!rs || cs.kind != DX_SORT_BV) { state[in->dst_local].valid = 0; break; }
                    int sgn = cs.is_signed;
                    const char *cop = "=";
                    switch (in->sub_op) {
                    case MIR_CMP_EQ: cop = "="; break;
                    case MIR_CMP_NE: cop = "distinct"; break;
                    case MIR_CMP_LT: cop = sgn ? "bvslt" : "bvult"; break;
                    case MIR_CMP_LE: cop = sgn ? "bvsle" : "bvule"; break;
                    case MIR_CMP_GT: cop = sgn ? "bvsgt" : "bvugt"; break;
                    case MIR_CMP_GE: cop = sgn ? "bvsge" : "bvuge"; break;
                    default: break;
                    }
                    char *t = fmt_arena(arena, "_c%u", sym_seq++);
                    fprintf(df, "(define-fun %s () Bool (%s %s %s))\n", t, cop, lv.sym, rs);
                    state[in->dst_local] = (SymVal){ .sym = t, .sort = (DxSort){ .kind = DX_SORT_BOOL }, .valid = 1 };
                }
                break;

            case MIR_OP_UNOP:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (contract_val_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_FLOAT) {
                        char *t = fmt_arena(arena, "_fu%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", t);
                        dx_emit_sort(df, ds);
                        fputs(")\n", df);
                        state[in->dst_local] = (SymVal){ .sym = t, .sort = ds, .valid = 1 };
                    } else if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc && state[in->src_path.root_local].valid &&
                        bv_int_sort(fn->locals[in->dst_local].type, &ds)) {
                        const char *sv = coerce_sym_bv(arena, state[in->src_path.root_local], ds);
                        if (sv && ds.kind == DX_SORT_BOOL && in->sub_op == MIR_UN_NOT) {
                            char *t = fmt_arena(arena, "_u%u", sym_seq++);
                            fprintf(df, "(define-fun %s () Bool (not %s))\n", t, sv);
                            state[in->dst_local] = (SymVal){ .sym = t, .sort = ds, .valid = 1 };
                        } else if (sv && ds.kind == DX_SORT_BV &&
                                   (in->sub_op == MIR_UN_BNOT || in->sub_op == MIR_UN_NEG)) {
                            char *t = fmt_arena(arena, "_u%u", sym_seq++);
                            fprintf(df, "(define-fun %s () (_ BitVec %u) (%s %s))\n",
                                    t, ds.width, in->sub_op == MIR_UN_BNOT ? "bvnot" : "bvneg", sv);
                            state[in->dst_local] = (SymVal){ .sym = t, .sort = ds, .valid = 1 };
                        } else {
                            state[in->dst_local].valid = 0;
                        }
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                }
                break;

            case MIR_OP_CAST:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    const char *fits = NULL;
                    if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc &&
                        contract_val_sort(fn->locals[in->dst_local].type, &ds)) {
                        SymVal source = state[in->src_path.root_local];
                        if (ds.kind == DX_SORT_FLOAT || source.sort.kind == DX_SORT_FLOAT) {
                            /* Float<->Int/Float: MIR_CAST_CHECKED stays fits=NULL (fails closed under @no_abort);
                             * MIR_CAST_LOSSY (fptosi.sat/fptoui.sat) and MIR_CAST_PLAIN (int->float/float->float) never trap. */
                            char *fc = fmt_arena(arena, "_fcst%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", fc);
                            dx_emit_sort(df, ds);
                            fputs(")\n", df);
                            state[in->dst_local] = (SymVal){ .sym = fc, .sort = ds, .valid = 1 };
                        } else {
                            const char *c = coerce_sym_bv(arena, source, ds);
                            SymVal converted = { .sym = c, .sort = ds, .valid = c != NULL };
                            if (in->int_imm == MIR_CAST_CHECKED && check_no_abort && c &&
                                source.sort.kind == DX_SORT_BV && ds.kind == DX_SORT_BV) {
                                uint32_t width = source.sort.width > ds.width ? source.sort.width : ds.width;
                                DxSort wide = { .kind = DX_SORT_BV, .width = width + 1, .is_signed = 1 };
                                const char *lhs = coerce_sym_bv(arena, source, wide);
                                const char *rhs = coerce_sym_bv(arena, converted, wide);
                                if (lhs && rhs) fits = fmt_arena(arena, "(= %s %s)", lhs, rhs);
                            }
                            state[in->dst_local] = converted;
                        }
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                    if (in->int_imm == MIR_CAST_CHECKED && check_no_abort) {
                        PUSH_OB_EX(pc_sym, fits ? fits : "false", in->line, in->col,
                                   "overflow", "numeric conversion is in range",
                                   "checked numeric conversion may fail under @no_abort",
                                   "guard the conversion or require that its operand fits the destination");
                        if (fits) cand_proved[flat_i] = 1;
                    }
                }
                break;

            case MIR_OP_FINISH_STRUCT:
                if (in->has_src_path && in->src_path.root_local < lc) {
                    emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                   in->src_path.root_local,
                                   fn->locals[in->src_path.root_local].type,
                                   0, 0, tfields, tf_count, fstate, 0,
                                   in->line, in->col, "construction");
                }
                break;

            case MIR_OP_GLOBAL_STORE:
                if (in->has_dst_path && in->dst_path.root_local < lc) {
                    uint32_t gl = in->dst_path.root_local;
                    if (in->dst_path.proj_count == 0) {
                        if (in->has_src_path && in->src_path.proj_count == 0 &&
                            in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                            DxSort gs;
                            SymVal sv = state[in->src_path.root_local];
                            if (contract_val_sort(fn->locals[gl].type, &gs)) {
                                const char *cs = coerce_sym_bv(arena, sv, gs);
                                state[gl] = cs ? (SymVal){ .sym = cs, .sort = gs, .valid = 1 }
                                               : (SymVal){ .valid = 0 };
                            } else {
                                state[gl].valid = 0;
                            }
                        } else {
                            state[gl].valid = 0;
                        }
                    }
                    if (in->dst_path.proj_count == 0 && in->has_src_path &&
                        in->src_path.proj_count == 0 && in->src_path.root_local < lc) {
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != gl) continue;
                            int si = find_tracked_field_elem(tfields, tf_count,
                                                             in->src_path.root_local,
                                                             tfields[fi].field_idx,
                                                             tfields[fi].has_elem_idx,
                                                             tfields[fi].elem_idx);
                            if (si >= 0) fstate[fi] = fstate[si];
                            else fstate[fi].valid = 0;
                        }
                        for (uint32_t dsi = 0; dsi < sa_count; ++dsi) {
                            if (sarrs[dsi].local_id != gl) continue;
                            int ssi = sarrs[dsi].has_field_idx
                                ? find_scalar_arr_field(sarrs, sa_count, in->src_path.root_local, sarrs[dsi].field_idx)
                                : find_scalar_arr(sarrs, sa_count, in->src_path.root_local);
                            if (sarrs[dsi].is_smt_arr) {
                                if (ssi >= 0 && sarrs[ssi].is_smt_arr && sarrs[dsi].len == sarrs[ssi].len &&
                                    dx_sorts_equal(sarrs[dsi].elem_sort, sarrs[ssi].elem_sort))
                                    astate[sarrs[dsi].elem_off] = astate[sarrs[ssi].elem_off];
                                else
                                    astate[sarrs[dsi].elem_off].valid = 0;
                            } else if (ssi >= 0 && sarrs[dsi].len == sarrs[ssi].len &&
                                       dx_sorts_equal(sarrs[dsi].elem_sort, sarrs[ssi].elem_sort)) {
                                for (uint64_t k = 0; k < sarrs[dsi].len; ++k)
                                    astate[sarrs[dsi].elem_off + k] = astate[sarrs[ssi].elem_off + k];
                            } else {
                                for (uint64_t k = 0; k < sarrs[dsi].len; ++k)
                                    astate[sarrs[dsi].elem_off + k].valid = 0;
                            }
                        }
                    } else if (in->dst_path.proj_count == 1 &&
                               in->dst_path.projs[0].kind == MIR_PROJ_FIELD) {
                        int tfi = find_tracked_field(tfields, tf_count, gl,
                                                     in->dst_path.projs[0].field_index);
                        if (tfi >= 0) {
                            if (in->has_src_path && in->src_path.proj_count == 0 &&
                                in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                                const char *c = coerce_sym_bv(arena, state[in->src_path.root_local],
                                                              tfields[tfi].sort);
                                fstate[tfi] = c ? (SymVal){ .sym = c, .sort = tfields[tfi].sort, .valid = 1 }
                                                : (SymVal){ .valid = 0 };
                            } else {
                                fstate[tfi].valid = 0;
                            }
                        } else {
                            int dsa = find_scalar_arr_field(sarrs, sa_count, gl,
                                                            in->dst_path.projs[0].field_index);
                            if (dsa >= 0) {
                                if (sarrs[dsa].is_smt_arr) {
                                    astate[sarrs[dsa].elem_off].valid = 0;
                                } else {
                                    for (uint64_t k = 0; k < sarrs[dsa].len; ++k)
                                        astate[sarrs[dsa].elem_off + k].valid = 0;
                                }
                            } else {
                                for (uint32_t fi = 0; fi < tf_count; ++fi)
                                    if (tfields[fi].local_id == gl) fstate[fi].valid = 0;
                                for (uint32_t dsi = 0; dsi < sa_count; ++dsi) {
                                    if (sarrs[dsi].local_id != gl) continue;
                                    if (sarrs[dsi].is_smt_arr) astate[sarrs[dsi].elem_off].valid = 0;
                                    else for (uint64_t k = 0; k < sarrs[dsi].len; ++k) astate[sarrs[dsi].elem_off + k].valid = 0;
                                }
                            }
                        }
                    } else if (in->dst_path.proj_count == 2 &&
                               in->dst_path.projs[0].kind == MIR_PROJ_INDEX &&
                               in->dst_path.projs[1].kind == MIR_PROJ_FIELD) {
                        if (in->dst_path.projs[0].index_expr.kind == MIR_SYM_CONST &&
                            in->dst_path.projs[0].index_expr.value >= 0) {
                            uint64_t ei = (uint64_t)in->dst_path.projs[0].index_expr.value;
                            int tfi = find_tracked_field_elem(tfields, tf_count, gl,
                                                              in->dst_path.projs[1].field_index, 1, ei);
                            if (tfi >= 0) {
                                if (in->has_src_path && in->src_path.proj_count == 0 &&
                                    in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                                    const char *c = coerce_sym_bv(arena, state[in->src_path.root_local],
                                                                  tfields[tfi].sort);
                                    fstate[tfi] = c ? (SymVal){ .sym = c, .sort = tfields[tfi].sort, .valid = 1 }
                                                    : (SymVal){ .valid = 0 };
                                } else {
                                    fstate[tfi].valid = 0;
                                }
                            }
                        } else {
                            for (uint32_t fi = 0; fi < tf_count; ++fi)
                                if (tfields[fi].local_id == gl && tfields[fi].has_elem_idx &&
                                    tfields[fi].field_idx == in->dst_path.projs[1].field_index)
                                    fstate[fi].valid = 0;
                        }
                    } else if (in->dst_path.proj_count == 1 &&
                               in->dst_path.projs[0].kind == MIR_PROJ_INDEX) {
                        int dsa = find_scalar_arr(sarrs, sa_count, gl);
                        if (dsa >= 0) {
                            const ScalarArr *sa = &sarrs[dsa];
                            const MirSymExpr *ix = &in->dst_path.projs[0].index_expr;
                            const char *vsym = (in->has_src_path && in->src_path.proj_count == 0 &&
                                                in->src_path.root_local < lc && state[in->src_path.root_local].valid)
                                                   ? coerce_sym_bv(arena, state[in->src_path.root_local], sa->elem_sort)
                                                   : NULL;
                            if (sa->is_smt_arr) {
                                const char *isym = (ix->kind == MIR_SYM_CONST && ix->value >= 0)
                                    ? fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)ix->value)
                                    : resolve_sym_idx64(arena, lc, state, ix);
                                SymVal prev = astate[sa->elem_off];
                                if (vsym && isym && prev.valid) {
                                    char *aw = fmt_arena(arena, "_gaw%u", sym_seq++);
                                    fprintf(df, "(define-fun %s () ", aw);
                                    emit_smt_arr_sort(df, sa->elem_sort);
                                    fprintf(df, " (store %s %s %s))\n", prev.sym, isym, vsym);
                                    astate[sa->elem_off] = (SymVal){ .sym = aw, .sort = sa->elem_sort, .valid = 1, .is_smt_arr = 1 };
                                } else {
                                    astate[sa->elem_off].valid = 0;
                                }
                            } else if (ix->kind == MIR_SYM_CONST && ix->value >= 0 && (uint64_t)ix->value < sa->len) {
                                astate[sa->elem_off + (uint64_t)ix->value] =
                                    vsym ? (SymVal){ .sym = vsym, .sort = sa->elem_sort, .valid = 1 }
                                         : (SymVal){ .valid = 0 };
                            } else {
                                const char *isym = vsym ? resolve_sym_idx64(arena, lc, state, ix) : NULL;
                                for (uint64_t k = 0; k < sa->len; ++k) {
                                    SymVal prev = astate[sa->elem_off + k];
                                    if (isym && prev.valid) {
                                        char *aw = fmt_arena(arena, "_gaw%u", sym_seq++);
                                        fprintf(df, "(define-fun %s () ", aw);
                                        dx_emit_sort(df, sa->elem_sort);
                                        fprintf(df, " (ite (= %s (_ bv%llu 64)) %s %s))\n",
                                                isym, (unsigned long long)k, vsym, prev.sym);
                                        astate[sa->elem_off + k] = (SymVal){ .sym = aw, .sort = sa->elem_sort, .valid = 1 };
                                    } else {
                                        astate[sa->elem_off + k].valid = 0;
                                    }
                                }
                            }
                        } else if (in->dst_path.projs[0].index_expr.kind == MIR_SYM_CONST &&
                            in->dst_path.projs[0].index_expr.value >= 0 &&
                            in->has_src_path && in->src_path.proj_count == 0 &&
                            in->src_path.root_local < lc) {
                            uint64_t ei = (uint64_t)in->dst_path.projs[0].index_expr.value;
                            for (uint32_t fi = 0; fi < tf_count; ++fi) {
                                if (tfields[fi].local_id != gl ||
                                    !tfields[fi].has_elem_idx || tfields[fi].elem_idx != ei) continue;
                                int si = find_tracked_field(tfields, tf_count,
                                                            in->src_path.root_local,
                                                            tfields[fi].field_idx);
                                if (si >= 0) fstate[fi] = fstate[si];
                                else fstate[fi].valid = 0;
                            }
                        } else {
                            for (uint32_t fi = 0; fi < tf_count; ++fi)
                                if (tfields[fi].local_id == gl) fstate[fi].valid = 0;
                        }
                    } else {
                        for (uint32_t fi = 0; fi < tf_count; ++fi)
                            if (tfields[fi].local_id == gl) fstate[fi].valid = 0;
                        for (uint32_t dsi = 0; dsi < sa_count; ++dsi) {
                            if (sarrs[dsi].local_id != gl) continue;
                            if (sarrs[dsi].is_smt_arr) astate[sarrs[dsi].elem_off].valid = 0;
                            else for (uint64_t k = 0; k < sarrs[dsi].len; ++k) astate[sarrs[dsi].elem_off + k].valid = 0;
                        }
                    }
                    emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                   gl, fn->locals[gl].type, 0, 0, tfields, tf_count, fstate,
                                   0, in->line, in->col, "global store");
                }
                break;

            case MIR_OP_FUNC_ADDR:
                if (in->callee_name) {
                    const MirFunc *target = mir_find_func(mod, in->callee_name);
                    int t_has_inv_param = 0;
                    if (target) {
                        for (uint32_t pi = 0; pi < target->param_count; ++pi) {
                            if (target->params[pi].mode != MIR_MODE_OUT &&
                                mir_type_has_inv(mod, target->params[pi].type)) {
                                t_has_inv_param = 1;
                                break;
                            }
                        }
                    }
                    if (target && !target->is_extern &&
                        (target->requires_expr || t_has_inv_param) &&
                        !wky_mir_func_requires_is_runtime_evaluable(arena, mod, target)) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "requires", target->name,
                                   fmt_arena(arena, "cannot take function pointer to '%s': precondition/invariant is not runtime-evaluable",
                                             target->name),
                                   "use a runtime-evaluable @requires/@inv or call the function directly");
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    state[in->dst_local].valid = 0;
                break;

            case MIR_OP_CALL_INDIRECT:
            case MIR_OP_BOX_LAMBDA_CALL: {
                if (check_no_abort) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "no_abort", "indirect call",
                               "@no_abort function cannot invoke unverified indirect callback/function pointer",
                               "call a statically known @no_abort function directly");
                }
                if (check_total) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "termination", "indirect call",
                               "@total function cannot invoke unverified indirect callback/function pointer",
                               "call a statically known terminating function directly");
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    state[in->dst_local].valid = 0;
                if (in->op == MIR_OP_BOX_LAMBDA_CALL && in->has_src_path && in->src_path.root_local < lc) {
                    uint32_t srl = in->src_path.root_local;
                    state[srl].valid = 0;
                    invalidate_mut_origin(state, lc, astate, sarrs, sa_count, srl);
                }
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    if ((in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT) &&
                        in->args[ai].path.root_local < lc) {
                        uint32_t rl = in->args[ai].path.root_local;
                        state[rl].valid = 0;
                        invalidate_mut_origin(state, lc, astate, sarrs, sa_count, rl);
                        for (uint32_t fi = 0; fi < tf_count; ++fi)
                            if (tfields[fi].local_id == rl) fstate[fi].valid = 0;
                        for (uint32_t asa = 0; asa < sa_count; ++asa) {
                            if (sarrs[asa].local_id != rl) continue;
                            if (sarrs[asa].is_smt_arr) astate[sarrs[asa].elem_off].valid = 0;
                            else for (uint64_t k = 0; k < sarrs[asa].len; ++k) astate[sarrs[asa].elem_off + k].valid = 0;
                        }
                    }
                }
                break;
            }

            case MIR_OP_BOX_LAMBDA_NEW: {
                if (in->int_imm > 0 && check_no_abort && !fn->assurance.is_fallible_alloc && !fn->assurance.is_abort_on_oom) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "no_abort", "box_lambda allocation",
                               "allocating box_lambda may trap on OOM under @no_abort",
                               "use a zero-cost generic `where F: lambda<...>` or mark @abort_on_oom");
                }
                if (in->has_src_path && in->src_path.root_local < lc) {
                    const MirType *st = fn->locals[in->src_path.root_local].type;
                    if (st && st->kind == MIR_TY_STRUCT) {
                        const MirStruct *ls = mir_find_struct(mod, st->name);
                        if (ls && ls->lambda_has_mut_borrow)
                            invalidate_slice_src(state, lc, astate, sarrs, sa_count, UINT32_MAX);
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    state[in->dst_local].valid = 0;
                break;
            }

            case MIR_OP_CALL: {
                const MirFunc *callee = in->callee_name ? mir_find_func(mod, in->callee_name) : NULL;
                int callee_idx = (callee && !callee->is_extern) ? cg_find_func(cg, callee->name) : -1;
                int is_rec_edge = cg_is_recursive_edge(cg, fn_idx, callee_idx);
                int trusted_runtime = mir_trust_runtime_builtin(mod, callee);

                /* Transitive @no_abort / @total checks on extern, @partial, @abort_on_oom, @draft callees. */
                if (check_no_abort && callee) {
                    if (callee->is_extern && !callee->is_stdc_builtin && !trusted_runtime &&
                        !callee->assurance.is_no_abort) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "no_abort", callee->name,
                                   na_chain
                                       ? fmt_arena(arena, "@no_abort function cannot call unverified extern function '%s' (call chain: %s -> %s)",
                                                   callee->name, na_chain, callee->name)
                                       : fmt_arena(arena, "@no_abort function cannot call unverified extern function '%s'",
                                                   callee->name),
                                   "remove the extern call or mark an audited wrapper @no_abort");
                    } else if (!callee->is_extern && (callee->assurance.is_abort_on_oom || callee->assurance.is_draft)) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "no_abort", callee->name,
                                   na_chain
                                       ? fmt_arena(arena, "@no_abort function cannot call @abort_on_oom/@draft function '%s' (call chain: %s -> %s)",
                                                   callee->name, na_chain, callee->name)
                                       : fmt_arena(arena, "@no_abort function cannot call @abort_on_oom/@draft function '%s'",
                                                   callee->name),
                                   "remove @abort_on_oom/@draft from the callee");
                    }
                }
                if (check_total && callee) {
                    if (callee->is_extern && !callee->is_stdc_builtin && !trusted_runtime &&
                        !callee->assurance.is_total) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "termination", callee->name,
                                   tot_chain
                                       ? fmt_arena(arena, "@total function cannot call unverified extern function '%s' (call chain: %s -> %s)",
                                                   callee->name, tot_chain, callee->name)
                                       : fmt_arena(arena, "@total function cannot call unverified extern function '%s'",
                                                   callee->name),
                                   "avoid unverified extern calls inside @total boundaries");
                    } else if (!callee->is_extern && callee->assurance.is_boundary && !callee->assurance.is_total) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "termination", callee->name,
                                   tot_chain
                                       ? fmt_arena(arena, "@total function cannot call @partial function '%s' (call chain: %s -> %s)",
                                                   callee->name, tot_chain, callee->name)
                                       : fmt_arena(arena, "@total function cannot call @partial function '%s'",
                                                   callee->name),
                                   "make the callee total or remove @total from the caller");
                    }
                }

                /* Check struct @inv on every non-out argument and every global before the call! */
                int all_arg_inv_ok = 1;
                if (callee) {
                    for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                        int is_out_a = (in->args[ai].mode == MIR_MODE_OUT) ||
                                       (ai < callee->param_count && callee->params[ai].mode == MIR_MODE_OUT);
                        if (is_out_a) continue;
                        uint32_t rl = in->args[ai].path.root_local;
                        if (rl < lc && in->args[ai].path.proj_count == 0 &&
                            mir_type_has_inv(mod, fn->locals[rl].type)) {
                            if (!emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                                rl, fn->locals[rl].type, 0, 0, tfields, tf_count, fstate,
                                                0, in->line, in->col, "call argument"))
                                all_arg_inv_ok = 0;
                        }
                    }
                    for (uint32_t li = 0; li < lc; ++li) {
                        if (fn->locals[li].is_global && mir_type_has_inv(mod, fn->locals[li].type)) {
                            (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                                 li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                                 0, in->line, in->col, "global before call");
                        }
                    }
                }

                SubstVec call_sv = {0};
                DxVarVec c_pvars_v = {0};
                uint32_t c_pc = callee ? callee->param_count : 0;
                int args_ok = (callee != NULL && in->arg_count == callee->param_count);
                if (args_ok) {
                    for (uint32_t ai = 0; ai < c_pc; ++ai) {
                        DxSort as;
                        if (!contract_val_sort(callee->params[ai].type, &as)) {
                            args_ok = 0;
                            break;
                        }
                        dxvarvec_push(&c_pvars_v, (DxVar){
                            .name = callee->params[ai].name,
                            .sort = as,
                            .mir_type = callee->params[ai].type,
                            .is_mut_param = (callee->params[ai].mode == MIR_MODE_MUT || callee->params[ai].mode == MIR_MODE_OUT)
                        });
                        int is_out_p = (callee->params[ai].mode == MIR_MODE_OUT || in->args[ai].mode == MIR_MODE_OUT);
                        const MirPath *ap = &in->args[ai].path;
                        const MirType *pt = callee->params[ai].type;
                        if (pt->kind == MIR_TY_VIEW_SLICE) {
                            int si = ap->proj_count == 0 && ap->root_local < lc
                                ? find_scalar_arr(sarrs, sa_count, ap->root_local) : -1;
                            if (si >= 0 && sarrs[si].entry_len_sym) {
                                if (contract_arr_all_valid(astate, &sarrs[si]))
                                    push_arr_state_subst(arena, &call_sv, callee->params[ai].name, astate, &sarrs[si]);
                            }
                            const char *len = known_slice_len(arena, fn, state, ap);
                            if (len)
                                substvec_push(&call_sv, fmt_arena(arena, "%s__len", callee->params[ai].name),
                                              len, slice_len_sort);
                            continue;
                        }
                        if (pt->kind == MIR_TY_VEC) {
                            const char *vlen = sym_vec_len(fn, state, ap);
                            const char *vcap = sym_vec_cap(fn, state, ap);
                            if (vlen)
                                substvec_push(&call_sv, fmt_arena(arena, "%s__len", callee->params[ai].name),
                                              vlen, slice_len_sort);
                            if (vcap)
                                substvec_push(&call_sv, fmt_arena(arena, "%s__cap", callee->params[ai].name),
                                              vcap, slice_len_sort);
                            continue;
                        }
                        uint64_t pt_alen = 0; DxSort pt_aes = {0};
                        if (contract_scalar_arr_info(pt, &pt_alen, &pt_aes)) {
                            int asa = (ap->proj_count == 0 && ap->root_local < lc)
                                          ? find_scalar_arr(sarrs, sa_count, ap->root_local) : -1;
                            if (asa >= 0 && sarrs[asa].len == pt_alen &&
                                dx_sorts_equal(sarrs[asa].elem_sort, pt_aes) &&
                                contract_arr_all_valid(astate, &sarrs[asa])) {
                                push_arr_state_subst(arena, &call_sv, callee->params[ai].name, astate, &sarrs[asa]);
                            } else if (is_out_p) {
                                if (pt_alen > CONTRACT_SCALAR_ARR_MAX) {
                                    char *ou = fmt_arena(arena, "_outae%u", sym_seq++);
                                    fprintf(df, "(declare-const %s ", ou);
                                    emit_smt_arr_sort(df, pt_aes);
                                    fputs(")\n", df);
                                    substvec_push(&call_sv, callee->params[ai].name, ou, pt_aes);
                                } else {
                                    const char **oels = arena_alloc(arena, sizeof(*oels) * pt_alen);
                                    for (uint64_t k = 0; k < pt_alen; ++k) {
                                        char *ou = fmt_arena(arena, "_outae%u", sym_seq++);
                                        fprintf(df, "(declare-const %s ", ou);
                                        dx_emit_sort(df, pt_aes);
                                        fputs(")\n", df);
                                        oels[k] = ou;
                                    }
                                    substvec_push_arr(&call_sv, callee->params[ai].name, oels, pt_alen, pt_aes);
                                }
                            }
                            continue;
                        }
                        if (pt && pt->kind == MIR_TY_STRUCT) {
                            if (ap->proj_count == 0 && ap->root_local < lc) {
                                for (uint32_t fi = 0; fi < tf_count; ++fi) {
                                    if (tfields[fi].local_id != ap->root_local || tfields[fi].has_elem_idx) continue;
                                    const char *fsym = fstate[fi].valid ? fstate[fi].sym : NULL;
                                    if (!fsym && is_out_p) {
                                        char *ou = fmt_arena(arena, "_outpre%u", sym_seq++);
                                        fprintf(df, "(declare-const %s ", ou);
                                        dx_emit_sort(df, tfields[fi].sort);
                                        fputs(")\n", df);
                                        fsym = ou;
                                    }
                                    if (!fsym) continue;
                                    substvec_push(&call_sv,
                                                  fmt_arena(arena, "%s__%s", callee->params[ai].name, tfields[fi].field_name),
                                                  fsym, tfields[fi].sort);
                                }
                                for (uint32_t si = 0; si < sa_count; ++si) {
                                    if (!sarrs[si].has_field_idx || sarrs[si].local_id != ap->root_local) continue;
                                    char *fnm = fmt_arena(arena, "%s__%s", callee->params[ai].name, sarrs[si].field_name);
                                    if (contract_arr_all_valid(astate, &sarrs[si])) {
                                        push_arr_state_subst(arena, &call_sv, fnm, astate, &sarrs[si]);
                                    } else if (is_out_p) {
                                        if (sarrs[si].is_smt_arr) {
                                            char *ou = fmt_arena(arena, "_outae%u", sym_seq++);
                                            fprintf(df, "(declare-const %s ", ou);
                                            emit_smt_arr_sort(df, sarrs[si].elem_sort);
                                            fputs(")\n", df);
                                            substvec_push(&call_sv, fnm, ou, sarrs[si].elem_sort);
                                        } else {
                                            const char **oels = arena_alloc(arena, sizeof(*oels) * sarrs[si].len);
                                            for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                                                char *ou = fmt_arena(arena, "_outae%u", sym_seq++);
                                                fprintf(df, "(declare-const %s ", ou);
                                                dx_emit_sort(df, sarrs[si].elem_sort);
                                                fputs(")\n", df);
                                                oels[k] = ou;
                                            }
                                            substvec_push_arr(&call_sv, fnm, oels, sarrs[si].len, sarrs[si].elem_sort);
                                        }
                                    }
                                }
                            }
                        } else {
                            SymVal av = {0};
                            if (ap->proj_count == 0 && ap->root_local < lc) {
                                av = state[ap->root_local];
                            } else if (ap->proj_count == 1 && ap->projs[0].kind == MIR_PROJ_FIELD) {
                                int tfi = find_tracked_field(tfields, tf_count, ap->root_local,
                                                             ap->projs[0].field_index);
                                if (tfi >= 0) av = fstate[tfi];
                            }
                            const char *cs = av.valid ? coerce_sym_bv(arena, av, as) : NULL;
                            if (!cs && is_out_p) {
                                char *ou = fmt_arena(arena, "_outpre%u", sym_seq++);
                                fprintf(df, "(declare-const %s ", ou);
                                dx_emit_sort(df, as);
                                fputs(")\n", df);
                                cs = ou;
                            }
                            if (cs) substvec_push(&call_sv, callee->params[ai].name, cs, as);
                            if (callee->params[ai].refinement_name && callee->params[ai].mode != MIR_MODE_OUT) {
                                emit_refinement_cond(arena, mod, callee->params[ai].refinement_name, av,
                                                     df, &obs, &ob_cnt, &ob_cap, pc_sym, 0,
                                                     in->line, in->col, "call argument", err_buf, err_cap);
                            }
                        }
                    }
                }
                uint32_t pre_sub_cnt = call_sv.count;

                /* 1. Check callee @requires(...) (or verified private-helper inferred domain)
                 *    on pre-call state (fail closed if any referenced arg unmodeled). */
                int req_discharged_here = 1;
                int creq_is_v2 = callee ? callee->assurance.is_contract_v2 : 0;
                const char *creq_expr = callee ? callee_effective_req(callee, &creq_is_v2) : NULL;
                int creq_is_inferred = (callee && (!callee->requires_expr || !callee->requires_expr[0]) &&
                                        creq_expr != NULL);
                if (callee && creq_expr) {
                    req_discharged_here = 0;
                    if (!args_ok) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "requires", creq_expr,
                                   fmt_arena(arena, "cannot verify callee '%s' %s(%s) on unmodeled call arguments (fail-closed)",
                                             callee->name, creq_is_inferred ? "inferred requires" : "@requires", creq_expr),
                                   "ensure arguments passed to the callee are tracked scalars satisfying its precondition");
                        if (creq_is_inferred)
                            record_inferred_call_site((MirModule *)mod, fn->name, callee->name,
                                                      in->line, in->col, bi, ii, creq_expr,
                                                      "unmodeled arguments", 0, 1);
                    } else {
                        DxNode *creq = NULL;
                        int esc = 0;
                        if (dx_parse_and_check_v2(arena, mod, creq_expr, c_pvars_v.items, c_pvars_v.count,
                                                  0, 0, 1, 0, &creq, NULL, &esc, err_buf, err_cap) &&
                            dx_refs_all_bound(creq, call_sv.subs, pre_sub_cnt)) {
                            char *req_s = dx_to_smt_str(arena, creq, call_sv.subs, pre_sub_cnt);
                            const char *state_note = creq_is_inferred
                                ? fmt_arena(arena, "args=%u, pred=%s", in->arg_count, creq_expr)
                                : NULL;
                            const char *inf_why = (creq_is_inferred && callee->inferred_summary &&
                                                   callee->inferred_summary->inferred_req_reason)
                                ? fmt_arena(arena, " for %s", callee->inferred_summary->inferred_req_reason)
                                : "";
                            const char *inf_chain = creq_is_inferred
                                ? fmt_arena(arena, " [call chain: %s -> %s]", fn->name,
                                            (callee->inferred_summary &&
                                             callee->inferred_summary->inferred_req_chain)
                                                ? callee->inferred_summary->inferred_req_chain
                                                : callee->name)
                                : "";
                            const char *inf_hint = (creq_is_inferred && callee->inferred_summary &&
                                                    callee->inferred_summary->inferred_req_hint)
                                ? callee->inferred_summary->inferred_req_hint
                                : "establish the callee's precondition before the call (state may have changed at an earlier call)";
                            PUSH_OB_EX(pc_sym, req_s, in->line, in->col, "requires", creq_expr,
                                       fmt_arena(arena, "callee '%s' %s(%s)%s may be violated%s",
                                                 callee->name, creq_is_inferred ? "inferred requires" : "@requires",
                                                 creq_expr, inf_why, inf_chain),
                                       inf_hint);
                            req_discharged_here = 1;
                            if (creq_is_inferred)
                                record_inferred_call_site((MirModule *)mod, fn->name, callee->name,
                                                          in->line, in->col, bi, ii, creq_expr,
                                                          state_note, -1, 0);
                        } else {
                            PUSH_OB_EX(pc_sym, "false", in->line, in->col, "requires", creq_expr,
                                       fmt_arena(arena, "callee '%s' %s(%s) could not be checked on unmodeled/complex arguments (fail-closed)",
                                                 callee->name, creq_is_inferred ? "inferred requires" : "@requires", creq_expr),
                                       "pass tracked scalar/struct arguments satisfying the callee's precondition");
                            if (creq_is_inferred)
                                record_inferred_call_site((MirModule *)mod, fn->name, callee->name,
                                                          in->line, in->col, bi, ii, creq_expr,
                                                          "unmodeled precondition", 0, 1);
                        }
                    }
                } else if (callee && callee->inferred_summary && callee->inferred_summary->verified_under_req) {
                    record_inferred_call_site((MirModule *)mod, fn->name, callee->name,
                                              in->line, in->col, bi, ii, "true", "", -1, 0);
                }
                if (cand_proved_req && callee && !callee->is_extern && req_discharged_here && all_arg_inv_ok) {
                    cand_proved_req[flat_i] = 1;
                }

                /* 2. Check well-founded termination on direct & mutual recursion SCCs (supports lexicographic tuples)! */
                int recursion_ok = 1;
                if (is_rec_edge && !(fn->lean_term_proved && callee && callee->lean_term_proved) &&
                    (check_total || check_no_abort || fn->ensures_expr ||
                     fn->decreases_expr || (callee && callee->decreases_expr))) {
                    if (!fn->decreases_expr || fn_dec_tuple.count == 0 ||
                        !callee || !callee->decreases_expr) {
                        recursion_ok = 0;
                        const char *rec_hint = (mod->lean_fallback_mode == WKY_LEAN_FALLBACK_OFF &&
                                                mir_func_has_nested_recursion(fn, cg, (uint32_t)fn_idx))
                            ? "nested recursion detected; pass `--lean-fallback=auto` to emit a Lean 4 model and verify termination via Lean proof"
                            : "add `@decreases(...)` with a non-negative integer measure (or tuple) that strictly decreases on every recursive call";
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "termination", "decreases",
                                   fmt_arena(arena,
                                             "recursive call to '%s' requires @decreases(...) termination measure on all functions in the recursion cycle (fail-closed)",
                                             callee ? callee->name : "?"),
                                   rec_hint);
                    } else if (!args_ok) {
                        recursion_ok = 0;
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "termination", callee->decreases_expr,
                                   fmt_arena(arena, "cannot verify recursive call to '%s' @decreases(%s) on unmodeled arguments (fail-closed)",
                                             callee->name, callee->decreases_expr),
                                   "pass modeled integer arguments to recursive calls");
                    } else {
                        DecTuple cdec = {0};
                        if (!parse_decreases_tuple(arena, mod, callee->decreases_expr,
                                                   c_pvars_v.items, c_pvars_v.count, &cdec, err_buf, err_cap) ||
                            cdec.count != fn_dec_tuple.count) {
                            recursion_ok = 0;
                            PUSH_OB_EX(pc_sym, "false", in->line, in->col, "termination", callee->decreases_expr,
                                       fmt_arena(arena, "recursive call to '%s' @decreases(%s) could not be matched against caller tuple (fail-closed)",
                                                 callee->name, callee->decreases_expr),
                                       "ensure all functions in the recursion cycle share the same @decreases(...) tuple arity");
                        } else {
                            int all_bound = 1;
                            const char **next_smts = arena_alloc(arena, sizeof(const char *) * cdec.count);
                            for (uint32_t di = 0; di < cdec.count; ++di) {
                                if (!dx_refs_all_bound(cdec.nodes[di], call_sv.subs, pre_sub_cnt)) {
                                    all_bound = 0; break;
                                }
                                next_smts[di] = dx_to_smt_measure66_str(arena, cdec.nodes[di], call_sv.subs, pre_sub_cnt);
                            }
                            if (!all_bound) {
                                recursion_ok = 0;
                                PUSH_OB_EX(pc_sym, "false", in->line, in->col, "termination", callee->decreases_expr,
                                           fmt_arena(arena, "recursive call to '%s' @decreases(%s) references unmodeled arguments (fail-closed)",
                                                     callee->name, callee->decreases_expr),
                                           "pass modeled integer arguments to recursive calls");
                            } else {
                                for (uint32_t di = 0; di < cdec.count; ++di) {
                                    PUSH_OB_EX(pc_sym, fmt_arena(arena, "(bvsge %s (_ bv0 66))", fn_dec_smts[di]),
                                               in->line, in->col, "termination", fn->decreases_expr,
                                               fmt_arena(arena, "termination measure @decreases(%s) may be negative",
                                                         fn->decreases_expr),
                                               "ensure every @decreases(...) component is always >= 0");
                                    PUSH_OB_EX(pc_sym, fmt_arena(arena, "(bvsge %s (_ bv0 66))", next_smts[di]),
                                               in->line, in->col, "termination", callee->decreases_expr,
                                               fmt_arena(arena, "recursive call to '%s' @decreases(%s) may be negative",
                                                         callee->name, callee->decreases_expr),
                                               "ensure every @decreases(...) component is always >= 0");
                                }
                                const char *lex_lt = build_lex_lt_smt(arena, next_smts, fn_dec_smts, cdec.count);
                                PUSH_OB_EX(pc_sym, lex_lt, in->line, in->col, "termination", callee->decreases_expr,
                                           fmt_arena(arena, "recursive call to '%s' does not strictly decrease @decreases(%s)",
                                                     callee->name, callee->decreases_expr),
                                           "ensure recursive calls strictly reduce the @decreases(...) measure lexicographically");
                            }
                        }
                    }
                }

                /* 3. Bind return value symbol (if non-void). */
                const char *rsym = NULL;
                DxSort ret_ds = { .kind = DX_SORT_UNKNOWN };
                int has_ret_sym = 0;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (contract_val_sort(fn->locals[in->dst_local].type, &ds) &&
                        (ds.kind == DX_SORT_BV || ds.kind == DX_SORT_BOOL || ds.kind == DX_SORT_FLOAT)) {
                        if (args_ok && !is_rec_edge && callee && callee->assurance.is_pure &&
                            callee->assurance.is_deterministic &&
                            callee->assurance.fuel == 0 && !callee->ensures_expr &&
                            c_pc > 0 && pre_sub_cnt >= c_pc) {
                            int all_param_bound = 1;
                            const char **uf_args = arena_alloc(arena, sizeof(const char *) * c_pc);
                            for (uint32_t ai = 0; ai < c_pc; ++ai) {
                                uf_args[ai] = NULL;
                                for (uint32_t si = 0; si < pre_sub_cnt; ++si) {
                                    if (!strcmp(call_sv.subs[si].name, callee->params[ai].name)) {
                                        uf_args[ai] = call_sv.subs[si].expr->name;
                                        break;
                                    }
                                }
                                if (!uf_args[ai]) { all_param_bound = 0; break; }
                            }
                            if (all_param_bound) {
                                if (!strvec_contains(&uf_names, callee->name)) {
                                    strvec_push_unique(&uf_names, callee->name);
                                    fprintf(df, "(declare-fun uf_%s (", callee->name);
                                    for (uint32_t ai = 0; ai < c_pc; ++ai) {
                                        if (ai) fputc(' ', df);
                                        dx_emit_sort(df, c_pvars_v.items[ai].sort);
                                    }
                                    fputs(") ", df);
                                    dx_emit_sort(df, ds);
                                    fputs(")\n", df);
                                }
                                char *buf = NULL; size_t bsz = 0;
                                FILE *bf = open_memstream(&buf, &bsz);
                                if (bf) {
                                    fprintf(bf, "(uf_%s", callee->name);
                                    for (uint32_t ai = 0; ai < c_pc; ++ai)
                                        fprintf(bf, " %s", uf_args[ai]);
                                    fputc(')', bf);
                                    fclose(bf);
                                    rsym = arena_strdup(arena, buf);
                                    free(buf);
                                }
                            }
                        }
                        if (!rsym) {
                            char *rn = fmt_arena(arena, "_r%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", rn);
                            dx_emit_sort(df, ds);
                            fputs(")\n", df);
                            rsym = rn;
                        }
                        state[in->dst_local] = (SymVal){ .sym = rsym, .sort = ds, .valid = 1 };
                        ret_ds = ds;
                        has_ret_sym = 1;
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                    /* Havoc returned struct fields and assume callee's return @inv! */
                    for (uint32_t fi = 0; fi < tf_count; ++fi) {
                        if (tfields[fi].local_id != in->dst_local) continue;
                        char *fhv = fmt_arena(arena, "_rfh%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", fhv);
                        dx_emit_sort(df, tfields[fi].sort);
                        fputs(")\n", df);
                        fstate[fi] = (SymVal){ .sym = fhv, .sort = tfields[fi].sort, .valid = 1 };
                    }
                    int rdsa = find_scalar_arr(sarrs, sa_count, in->dst_local);
                    if (rdsa >= 0) {
                        if (sarrs[rdsa].is_smt_arr) {
                            char *ahv = fmt_arena(arena, "_rah%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", ahv);
                            emit_smt_arr_sort(df, sarrs[rdsa].elem_sort);
                            fputs(")\n", df);
                            astate[sarrs[rdsa].elem_off] = (SymVal){ .sym = ahv, .sort = sarrs[rdsa].elem_sort, .valid = 1, .is_smt_arr = 1 };
                        } else {
                            for (uint64_t k = 0; k < sarrs[rdsa].len; ++k) {
                                char *ahv = fmt_arena(arena, "_rah%u", sym_seq++);
                                fprintf(df, "(declare-const %s ", ahv);
                                dx_emit_sort(df, sarrs[rdsa].elem_sort);
                                fputs(")\n", df);
                                astate[sarrs[rdsa].elem_off + k] = (SymVal){ .sym = ahv, .sort = sarrs[rdsa].elem_sort, .valid = 1 };
                            }
                        }
                    }
                    if (mir_type_has_inv(mod, fn->locals[in->dst_local].type)) {
                        emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                       in->dst_local, fn->locals[in->dst_local].type, 0, 0,
                                       tfields, tf_count, fstate, 1, in->line, in->col, "call return");
                    }
                    if (args_ok && recursion_ok && callee && !callee->is_extern &&
                        !callee->assurance.is_draft && callee->ret_refinement && has_ret_sym &&
                        (mod->verify_all || callee->assurance.is_no_abort ||
                         callee->assurance.is_boundary || callee->assurance.is_spec_fn ||
                         callee->assurance.is_proof_fn || callee->assurance.is_strong_fault_rollback ||
                         callee->requires_expr || callee->ensures_expr ||
                         callee->ensures_ok_expr || callee->ensures_err_expr || eff_no_abort)) {
                        emit_refinement_cond(arena, mod, callee->ret_refinement, state[in->dst_local],
                                             df, &obs, &ob_cnt, &ob_cap, pc_sym, 1,
                                             in->line, in->col, "call return", err_buf, err_cap);
                    }
                }

                /* 4. Havoc all `mut`/`out` arguments into fresh post-call symbols, bind `post_<param>`, and assume @inv! */
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    const MirType *arg_ty = mir_resolve_path_type(mod, fn, &in->args[ai].path);
                    int is_mut_view_arg = arg_ty &&
                        (arg_ty->kind == MIR_TY_VIEW_SLICE || arg_ty->kind == MIR_TY_STRIDE ||
                         arg_ty->kind == MIR_TY_VIEW_REF) &&
                        arg_ty->access == MIR_ORIGIN_MUT;
                    int is_mut_arg = (in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT) ||
                                     is_mut_view_arg ||
                                     (callee && ai < callee->param_count &&
                                      (callee->params[ai].mode == MIR_MODE_MUT || callee->params[ai].mode == MIR_MODE_OUT));
                    if (!is_mut_arg || in->args[ai].path.root_local >= lc) continue;
                    const MirPath *ap = &in->args[ai].path;
                    uint32_t rl = ap->root_local;
                    const char *pname = (callee && ai < callee->param_count) ? callee->params[ai].name : NULL;
                    if (ap->proj_count == 1 && ap->projs[0].kind == MIR_PROJ_FIELD) {
                        int tfi = find_tracked_field(tfields, tf_count, rl, ap->projs[0].field_index);
                        int asa = (tfi < 0) ? find_scalar_arr_field(sarrs, sa_count, rl, ap->projs[0].field_index) : -1;
                        if (tfi >= 0) {
                            char *fhv = fmt_arena(arena, "_fhv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", fhv);
                            dx_emit_sort(df, tfields[tfi].sort);
                            fputs(")\n", df);
                            fstate[tfi] = (SymVal){ .sym = fhv, .sort = tfields[tfi].sort, .valid = 1 };
                            if (pname)
                                substvec_push(&call_sv, fmt_arena(arena, "post_%s", pname), fhv, tfields[tfi].sort);
                        } else if (asa >= 0) {
                            if (sarrs[asa].is_smt_arr) {
                                char *ahv = fmt_arena(arena, "_ahv%u", sym_seq++);
                                fprintf(df, "(declare-const %s ", ahv);
                                emit_smt_arr_sort(df, sarrs[asa].elem_sort);
                                fputs(")\n", df);
                                astate[sarrs[asa].elem_off] = (SymVal){ .sym = ahv, .sort = sarrs[asa].elem_sort, .valid = 1, .is_smt_arr = 1 };
                                if (pname)
                                    substvec_push(&call_sv, fmt_arena(arena, "post_%s", pname), ahv, sarrs[asa].elem_sort);
                            } else {
                                const char **pels = arena_alloc(arena, sizeof(*pels) * sarrs[asa].len);
                                for (uint64_t k = 0; k < sarrs[asa].len; ++k) {
                                    char *ahv = fmt_arena(arena, "_ahv%u", sym_seq++);
                                    fprintf(df, "(declare-const %s ", ahv);
                                    dx_emit_sort(df, sarrs[asa].elem_sort);
                                    fputs(")\n", df);
                                    astate[sarrs[asa].elem_off + k] = (SymVal){ .sym = ahv, .sort = sarrs[asa].elem_sort, .valid = 1 };
                                    pels[k] = ahv;
                                }
                                if (pname)
                                    substvec_push_arr(&call_sv, fmt_arena(arena, "post_%s", pname), pels, sarrs[asa].len, sarrs[asa].elem_sort);
                            }
                        } else {
                            /* Nested struct field or untracked sub-field: havoc all fields/arrays of root conservatively. */
                            for (uint32_t fi = 0; fi < tf_count; ++fi)
                                if (tfields[fi].local_id == rl) fstate[fi].valid = 0;
                            for (uint32_t si = 0; si < sa_count; ++si) {
                                if (sarrs[si].local_id != rl) continue;
                                if (sarrs[si].is_smt_arr) astate[sarrs[si].elem_off].valid = 0;
                                else for (uint64_t k = 0; k < sarrs[si].len; ++k) astate[sarrs[si].elem_off + k].valid = 0;
                            }
                        }
                    } else if (ap->proj_count == 0) {
                        DxSort ms;
                        if (contract_val_sort(fn->locals[rl].type, &ms) &&
                            (!fn->locals[rl].type ||
                             (fn->locals[rl].type->kind != MIR_TY_VIEW_SLICE &&
                              fn->locals[rl].type->kind != MIR_TY_STRIDE &&
                              fn->locals[rl].type->kind != MIR_TY_VEC)) &&
                            (ms.kind == DX_SORT_BV || ms.kind == DX_SORT_BOOL || ms.kind == DX_SORT_FLOAT)) {
                            char *hv = fmt_arena(arena, "_hv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", hv);
                            dx_emit_sort(df, ms);
                            fputs(")\n", df);
                            state[rl] = (SymVal){ .sym = hv, .sort = ms, .valid = 1 };
                            if (pname && (!callee->params[ai].type ||
                                          (callee->params[ai].type->kind != MIR_TY_STRUCT &&
                                           callee->params[ai].type->kind != MIR_TY_VIEW_SLICE &&
                                           callee->params[ai].type->kind != MIR_TY_STRIDE &&
                                           callee->params[ai].type->kind != MIR_TY_VEC &&
                                           !contract_scalar_arr_info(callee->params[ai].type, NULL, NULL))))
                                substvec_push(&call_sv, fmt_arena(arena, "post_%s", pname), hv, ms);
                        } else if (fn->locals[rl].type &&
                                   (fn->locals[rl].type->kind == MIR_TY_VIEW_SLICE ||
                                    fn->locals[rl].type->kind == MIR_TY_STRIDE) &&
                                   state[rl].valid && state[rl].is_slice_len) {
                            /* Passing a slice/stride mut can modify its elements, never its length. */
                            invalidate_mut_origin(state, lc, astate, sarrs, sa_count, rl);
                        } else if (fn->locals[rl].type && fn->locals[rl].type->kind == MIR_TY_VEC) {
                            invalidate_mut_origin(state, lc, astate, sarrs, sa_count, rl);
                            char *vhlen = fmt_arena(arena, "_vhl%u", sym_seq++);
                            char *vhcap = fmt_arena(arena, "_vhc%u", sym_seq++);
                            fprintf(df, "(declare-const %s (_ BitVec 64))\n", vhlen);
                            fprintf(df, "(declare-const %s (_ BitVec 64))\n", vhcap);
                            fprintf(df, "(assert (and (bvsge %s (_ bv0 64)) (and (bvsge %s (_ bv0 64)) (bvuge %s %s))))\n",
                                    vhlen, vhcap, vhcap, vhlen);
                            state[rl].valid = 0;
                            state[rl].has_vec_meta = 1;
                            state[rl].vec_len = vhlen;
                            state[rl].vec_cap = vhcap;
                            state[rl].has_vec_arr = 0;
                            state[rl].vec_arr_sym = NULL;
                            if (pname) {
                                substvec_push(&call_sv, fmt_arena(arena, "post_%s__len", pname), vhlen, slice_len_sort);
                                substvec_push(&call_sv, fmt_arena(arena, "post_%s__cap", pname), vhcap, slice_len_sort);
                            }
                        } else {
                            invalidate_mut_origin(state, lc, astate, sarrs, sa_count, rl);
                            state[rl].valid = 0;
                            state[rl].has_vec_meta = 0;
                            state[rl].vec_len = NULL;
                            state[rl].vec_cap = NULL;
                        }
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != rl) continue;
                            char *fhv = fmt_arena(arena, "_fhv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", fhv);
                            dx_emit_sort(df, tfields[fi].sort);
                            fputs(")\n", df);
                            fstate[fi] = (SymVal){ .sym = fhv, .sort = tfields[fi].sort, .valid = 1 };
                            if (pname && !tfields[fi].has_elem_idx &&
                                callee->params[ai].type && callee->params[ai].type->kind == MIR_TY_STRUCT)
                                substvec_push(&call_sv,
                                              fmt_arena(arena, "post_%s__%s", pname, tfields[fi].field_name),
                                              fhv, tfields[fi].sort);
                        }
                        for (uint32_t asa = 0; asa < sa_count; ++asa) {
                            if (sarrs[asa].local_id != rl) continue;
                            if (sarrs[asa].is_smt_arr) {
                                char *ahv = fmt_arena(arena, "_ahv%u", sym_seq++);
                                fprintf(df, "(declare-const %s ", ahv);
                                emit_smt_arr_sort(df, sarrs[asa].elem_sort);
                                fputs(")\n", df);
                                astate[sarrs[asa].elem_off] = (SymVal){ .sym = ahv, .sort = sarrs[asa].elem_sort, .valid = 1, .is_smt_arr = 1 };
                                if (pname) {
                                    const char *psn = sarrs[asa].has_field_idx
                                        ? fmt_arena(arena, "post_%s__%s", pname, sarrs[asa].field_name)
                                        : fmt_arena(arena, "post_%s", pname);
                                    substvec_push(&call_sv, psn, ahv, sarrs[asa].elem_sort);
                                    if (sarrs[asa].entry_len_sym) {
                                        const char *clen = (rl < lc && state[rl].valid && state[rl].is_slice_len)
                                                               ? state[rl].sym
                                                               : sarrs[asa].entry_len_sym;
                                        substvec_push(&call_sv, fmt_arena(arena, "post_%s__len", pname),
                                                      clen, slice_len_sort);
                                    }
                                }
                            } else {
                                const char **pels = arena_alloc(arena, sizeof(*pels) * sarrs[asa].len);
                                for (uint64_t k = 0; k < sarrs[asa].len; ++k) {
                                    char *ahv = fmt_arena(arena, "_ahv%u", sym_seq++);
                                    fprintf(df, "(declare-const %s ", ahv);
                                    dx_emit_sort(df, sarrs[asa].elem_sort);
                                    fputs(")\n", df);
                                    astate[sarrs[asa].elem_off + k] = (SymVal){ .sym = ahv, .sort = sarrs[asa].elem_sort, .valid = 1 };
                                    pels[k] = ahv;
                                }
                                if (pname) {
                                    const char *psn = sarrs[asa].has_field_idx
                                        ? fmt_arena(arena, "post_%s__%s", pname, sarrs[asa].field_name)
                                        : fmt_arena(arena, "post_%s", pname);
                                    substvec_push_arr(&call_sv, psn, pels, sarrs[asa].len, sarrs[asa].elem_sort);
                                }
                            }
                        }
                        if (mir_type_has_inv(mod, fn->locals[rl].type)) {
                            emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                           rl, fn->locals[rl].type, 0, 0, tfields, tf_count, fstate,
                                           1, in->line, in->col, "post-call mut/out");
                        }
                        if (args_ok && recursion_ok && callee && !callee->is_extern &&
                            !callee->assurance.is_draft && ai < callee->param_count &&
                            callee->params[ai].refinement_name && state[rl].valid &&
                            (mod->verify_all || callee->assurance.is_no_abort ||
                             callee->assurance.is_boundary || callee->assurance.is_spec_fn ||
                             callee->assurance.is_proof_fn || callee->assurance.is_strong_fault_rollback ||
                             callee->requires_expr || callee->ensures_expr ||
                             callee->ensures_ok_expr || callee->ensures_err_expr || eff_no_abort)) {
                            emit_refinement_cond(arena, mod, callee->params[ai].refinement_name, state[rl],
                                                 df, &obs, &ob_cnt, &ob_cap, pc_sym, 1,
                                                 in->line, in->col, "post-call mut/out", err_buf, err_cap);
                        }
                    } else {
                        state[rl].valid = 0;
                        for (uint32_t fi = 0; fi < tf_count; ++fi)
                            if (tfields[fi].local_id == rl) fstate[fi].valid = 0;
                        for (uint32_t asa = 0; asa < sa_count; ++asa) {
                            if (sarrs[asa].local_id != rl) continue;
                            if (sarrs[asa].is_smt_arr) astate[sarrs[asa].elem_off].valid = 0;
                            else for (uint64_t k = 0; k < sarrs[asa].len; ++k) astate[sarrs[asa].elem_off + k].valid = 0;
                        }
                    }
                }

                /* 4b. Conservatively havoc ALL global locals & tracked global fields across calls
                 *     (unless callee is pure), then re-assume their @inv. */
                if (!callee || !callee->assurance.is_pure) {
                    for (uint32_t li = 0; li < lc; ++li) {
                        if (!fn->locals[li].is_global) continue;
                        DxSort gs;
                        if (contract_val_sort(fn->locals[li].type, &gs) &&
                            (gs.kind == DX_SORT_BV || gs.kind == DX_SORT_BOOL || gs.kind == DX_SORT_FLOAT)) {
                            char *ghv = fmt_arena(arena, "_ghv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", ghv);
                            dx_emit_sort(df, gs);
                            fputs(")\n", df);
                            state[li] = (SymVal){ .sym = ghv, .sort = gs, .valid = 1 };
                        } else {
                            state[li].valid = 0;
                        }
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != li) continue;
                            char *gfhv = fmt_arena(arena, "_gfhv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", gfhv);
                            dx_emit_sort(df, tfields[fi].sort);
                            fputs(")\n", df);
                            fstate[fi] = (SymVal){ .sym = gfhv, .sort = tfields[fi].sort, .valid = 1 };
                        }
                        for (uint32_t gsa = 0; gsa < sa_count; ++gsa) {
                            if (sarrs[gsa].local_id != li) continue;
                            if (sarrs[gsa].is_smt_arr) {
                                char *gahv = fmt_arena(arena, "_gahv%u", sym_seq++);
                                fprintf(df, "(declare-const %s ", gahv);
                                emit_smt_arr_sort(df, sarrs[gsa].elem_sort);
                                fputs(")\n", df);
                                astate[sarrs[gsa].elem_off] = (SymVal){ .sym = gahv, .sort = sarrs[gsa].elem_sort, .valid = 1, .is_smt_arr = 1 };
                            } else {
                                for (uint64_t k = 0; k < sarrs[gsa].len; ++k) {
                                    char *gahv = fmt_arena(arena, "_gahv%u", sym_seq++);
                                    fprintf(df, "(declare-const %s ", gahv);
                                    dx_emit_sort(df, sarrs[gsa].elem_sort);
                                    fputs(")\n", df);
                                    astate[sarrs[gsa].elem_off + k] = (SymVal){ .sym = gahv, .sort = sarrs[gsa].elem_sort, .valid = 1 };
                                }
                            }
                        }
                        if (mir_type_has_inv(mod, fn->locals[li].type)) {
                            (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                                 li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                                 1, in->line, in->col, "post-call global");
                        }
                    }
                }

                /* 5. Assume callee @ensures(...) (or verified inferred summary postcondition)
                 *    for BOTH void and non-void callees (including post(...)!).
                 *    NEVER assume @ensures if recursion check failed (prevents circular proof cheating!). */
                int cens_is_v2 = callee ? callee->assurance.is_contract_v2 : 0;
                const char *cens_expr = callee ? callee_effective_ens(callee, &cens_is_v2) : NULL;
                if (args_ok && recursion_ok && callee && cens_expr) {
                    DxVarVec cqv = {0};
                    for (uint32_t i = 0; i < c_pvars_v.count; ++i) dxvarvec_push(&cqv, c_pvars_v.items[i]);
                    if (has_ret_sym && callee->ret_type && callee->ret_type->kind != MIR_TY_VOID) {
                        int cp_has_ret = 0;
                        for (uint32_t pi2 = 0; pi2 < callee->param_count; ++pi2)
                            if (callee->params[pi2].name && !strcmp(callee->params[pi2].name, "ret")) cp_has_ret = 1;
                        if (!cp_has_ret) {
                            dxvarvec_push(&cqv, (DxVar){ .name = "ret", .sort = ret_ds, .mir_type = callee->ret_type });
                            substvec_push(&call_sv, "ret", rsym, ret_ds);
                        }
                        dxvarvec_push(&cqv, (DxVar){ .name = "return", .sort = ret_ds, .mir_type = callee->ret_type });
                        substvec_push(&call_sv, "return", rsym, ret_ds);
                    }
                    DxNode *cens = NULL;
                    int esc = 0;
                    if (dx_parse_and_check_v2(arena, mod, cens_expr, cqv.items, cqv.count,
                                              0, 0, 1, cens_is_v2,
                                              &cens, NULL, &esc, err_buf, err_cap) &&
                        dx_refs_all_bound(cens, call_sv.subs, call_sv.count)) {
                        if (dx_has_forall(cens)) {
                            qavec_push(&qassums, (QuantAssum){
                                .pc_sym = pc_sym,
                                .node = cens,
                                .subs = clone_substs_arena(arena, call_sv.subs, call_sv.count),
                                .sub_cnt = call_sv.count
                            });
                        } else {
                            char *ens_s = dx_to_smt_str(arena, cens, call_sv.subs, call_sv.count);
                            fprintf(df, "(assert (=> %s %s))\n", pc_sym, ens_s);
                        }
                    }
                    free(cqv.items);
                }
                /* 5b. Outcome-specific @ensures_ok at call sites: assume ONLY when callee cannot fault. */
                if (args_ok && recursion_ok && callee && callee->ensures_ok_expr &&
                    !mir_func_may_fault(callee) &&
                    (!callee->ret_type || callee->ret_type->kind != MIR_TY_RESULT)) {
                    DxVarVec cqv = {0};
                    for (uint32_t i = 0; i < c_pvars_v.count; ++i) dxvarvec_push(&cqv, c_pvars_v.items[i]);
                    if (has_ret_sym && callee->ret_type && callee->ret_type->kind != MIR_TY_VOID) {
                        int cp_has_ret = 0;
                        for (uint32_t pi2 = 0; pi2 < callee->param_count; ++pi2)
                            if (callee->params[pi2].name && !strcmp(callee->params[pi2].name, "ret")) cp_has_ret = 1;
                        if (!cp_has_ret) dxvarvec_push(&cqv, (DxVar){ .name = "ret", .sort = ret_ds, .mir_type = callee->ret_type });
                        dxvarvec_push(&cqv, (DxVar){ .name = "return", .sort = ret_ds, .mir_type = callee->ret_type });
                        if (!callee->ensures_expr) {
                            if (!cp_has_ret) substvec_push(&call_sv, "ret", rsym, ret_ds);
                            substvec_push(&call_sv, "return", rsym, ret_ds);
                        }
                    }
                    DxNode *cok = NULL;
                    int esc = 0;
                    if (dx_parse_and_check_v2(arena, mod, callee->ensures_ok_expr, cqv.items, cqv.count,
                                              0, 0, 1, callee->assurance.is_contract_v2,
                                              &cok, NULL, &esc, err_buf, err_cap) &&
                        dx_refs_all_bound(cok, call_sv.subs, call_sv.count)) {
                        if (dx_has_forall(cok)) {
                            qavec_push(&qassums, (QuantAssum){
                                .pc_sym = pc_sym,
                                .node = cok,
                                .subs = clone_substs_arena(arena, call_sv.subs, call_sv.count),
                                .sub_cnt = call_sv.count
                            });
                        } else {
                            char *ok_s = dx_to_smt_str(arena, cok, call_sv.subs, call_sv.count);
                            fprintf(df, "(assert (=> %s %s))\n", pc_sym, ok_s);
                        }
                    }
                    free(cqv.items);
                }
                /* 5c. Guarded outcome-specific @ensures_ok / @ensures_err for result<T, E> callees. */
                if (callee && callee->ret_type && callee->ret_type->kind == MIR_TY_RESULT &&
                    in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    char *tag_sym = fmt_arena(arena, "_rtag%u", sym_seq++);
                    fprintf(df, "(declare-const %s (_ BitVec 64))\n", tag_sym);
                    fprintf(df, "(assert (=> %s (or (= %s (_ bv0 64)) (= %s (_ bv1 64)))))\n",
                            pc_sym, tag_sym, tag_sym);
                    SymVal rsv = {
                        .sym = tag_sym, .sort = slice_len_sort, .valid = 1,
                        .is_result_val = 1,
                        .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                    };
                    DxSort ok_ds = { .kind = DX_SORT_UNKNOWN }, err_ds = { .kind = DX_SORT_UNKNOWN };
                    if (callee->ret_type->inner && callee->ret_type->inner->kind != MIR_TY_VOID) {
                        if (is_scalar_res_payload(callee->ret_type->inner, &ok_ds)) {
                            char *osym = fmt_arena(arena, "_rok%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", osym);
                            dx_emit_sort(df, ok_ds);
                            fputs(")\n", df);
                            rsv.res_ok_sym = osym;
                            rsv.res_ok_sort = ok_ds;
                            rsv.res_ok_valid = 1;
                        } else {
                            rsv.res_ok_ns = alloc_fresh_res_nonscalar(arena, mod, df, &sym_seq,
                                                                      callee->ret_type->inner, "_rok");
                        }
                    }
                    if (callee->ret_type->error && callee->ret_type->error->kind != MIR_TY_VOID) {
                        if (is_scalar_res_payload(callee->ret_type->error, &err_ds)) {
                            char *esym = fmt_arena(arena, "_rerr%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", esym);
                            dx_emit_sort(df, err_ds);
                            fputs(")\n", df);
                            rsv.res_err_sym = esym;
                            rsv.res_err_sort = err_ds;
                            rsv.res_err_valid = 1;
                        } else {
                            rsv.res_err_ns = alloc_fresh_res_nonscalar(arena, mod, df, &sym_seq,
                                                                       callee->ret_type->error, "_rerr");
                        }
                    }
                    if (args_ok && recursion_ok && !callee->assurance.is_draft) {
                        int cp_has_ret = 0;
                        for (uint32_t pi2 = 0; pi2 < callee->param_count; ++pi2)
                            if (callee->params[pi2].name && !strcmp(callee->params[pi2].name, "ret")) cp_has_ret = 1;
                        uint32_t saved_sub_cnt = call_sv.count;
                        for (int oi = 0; oi < 2; ++oi) {
                            const char *cexpr = (oi == 0) ? callee->ensures_ok_expr : callee->ensures_err_expr;
                            if (!cexpr || !cexpr[0]) continue;
                            MirType *pty = (oi == 0) ? callee->ret_type->inner : callee->ret_type->error;
                            int pvalid = (oi == 0) ? rsv.res_ok_valid : rsv.res_err_valid;
                            const char *psym = (oi == 0) ? rsv.res_ok_sym : rsv.res_err_sym;
                            DxSort pds = (oi == 0) ? rsv.res_ok_sort : rsv.res_err_sort;
                            DxVarVec oqv = {0};
                            for (uint32_t i = 0; i < c_pvars_v.count; ++i) dxvarvec_push(&oqv, c_pvars_v.items[i]);
                            call_sv.count = saved_sub_cnt;
                            if (pty && pty->kind != MIR_TY_VOID && pvalid) {
                                if (!cp_has_ret) {
                                    dxvarvec_push(&oqv, (DxVar){ .name = "ret", .sort = pds, .mir_type = pty });
                                    substvec_push(&call_sv, "ret", psym, pds);
                                }
                                dxvarvec_push(&oqv, (DxVar){ .name = "return", .sort = pds, .mir_type = pty });
                                substvec_push(&call_sv, "return", psym, pds);
                            } else if (pty && pty->kind != MIR_TY_VOID) {
                                const ResNonScalarSnap *ns = (oi == 0) ? rsv.res_ok_ns : rsv.res_err_ns;
                                DxSort u_ds = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                                (void)dx_sort_from_mir_type(pty, 0, &u_ds);
                                if (!cp_has_ret)
                                    dxvarvec_push(&oqv, (DxVar){ .name = "ret", .sort = u_ds, .mir_type = pty });
                                dxvarvec_push(&oqv, (DxVar){ .name = "return", .sort = u_ds, .mir_type = pty });
                                if (ns) bind_res_nonscalar_subst(arena, &call_sv, ns, !cp_has_ret);
                            }
                            DxNode *cn = NULL;
                            int esc = 0;
                            if (dx_parse_and_check_v2(arena, mod, cexpr, oqv.items, oqv.count,
                                                      0, 0, 1, callee->assurance.is_contract_v2,
                                                      &cn, NULL, &esc, err_buf, err_cap) &&
                                dx_refs_all_bound(cn, call_sv.subs, call_sv.count)) {
                                const char *op_pc = fmt_arena(arena, "(and %s (= %s (_ bv%d 64)))",
                                                              pc_sym, tag_sym, oi == 0 ? 1 : 0);
                                if (dx_has_forall(cn)) {
                                    qavec_push(&qassums, (QuantAssum){
                                        .pc_sym = op_pc,
                                        .node = cn,
                                        .subs = clone_substs_arena(arena, call_sv.subs, call_sv.count),
                                        .sub_cnt = call_sv.count
                                    });
                                } else {
                                    char *cs = dx_to_smt_str(arena, cn, call_sv.subs, call_sv.count);
                                    fprintf(df, "(assert (=> %s %s))\n", op_pc, cs);
                                }
                            }
                            call_sv.count = saved_sub_cnt;
                            free(oqv.items);
                        }
                    }
                    state[in->dst_local] = rsv;
                }
                free(c_pvars_v.items);
                substvec_free(&call_sv);
                break;
            }

            case MIR_OP_VEC_NEW:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ves = {0};
                    int hva = vec_scalar_elem_sort(fn->locals[in->dst_local].type, &ves);
                    char *va = NULL;
                    if (hva) {
                        va = fmt_arena(arena, "_va%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", va);
                        emit_smt_arr_sort(df, ves);
                        fputs(")\n", df);
                    }
                    state[in->dst_local] = (SymVal){
                        .has_vec_meta = 1,
                        .vec_len = "(_ bv0 64)",
                        .vec_cap = "(_ bv0 64)",
                        .has_vec_arr = hva,
                        .vec_arr_sym = va,
                        .vec_elem_sort = ves,
                        .slice_src_sa = UINT32_MAX,
                        .checked_view_src_sa = UINT32_MAX,
                        .mut_frame_sa = UINT32_MAX
                    };
                }
                break;

            case MIR_OP_VEC_CAPACITY:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    const char *cap = in->has_src_path ? sym_vec_cap(fn, state, &in->src_path) : NULL;
                    if (!cap && in->has_src_path && !in->src_path.proj_count && in->src_path.root_local < lc) {
                        uint32_t rl = in->src_path.root_local;
                        const MirType *rty = fn->locals[rl].type;
                        if (rty && rty->kind == MIR_TY_VEC) {
                            char *vc = fmt_arena(arena, "_vcap%u", sym_seq++);
                            fprintf(df, "(declare-const %s (_ BitVec 64))\n", vc);
                            fprintf(df, "(assert (bvsge %s (_ bv0 64)))\n", vc);
                            state[rl].has_vec_meta = 1;
                            state[rl].vec_cap = vc;
                            if (state[rl].vec_len)
                                fprintf(df, "(assert (bvuge %s %s))\n", vc, state[rl].vec_len);
                            cap = vc;
                        }
                    }
                    state[in->dst_local] = (SymVal){
                        .sym = cap, .sort = slice_len_sort, .valid = cap != NULL
                    };
                }
                break;

            case MIR_OP_VEC_POP: {
                uint32_t vlid = (in->has_src_path && !in->src_path.proj_count && in->src_path.root_local < lc)
                    ? in->src_path.root_local : MIR_NO_LOCAL;
                const char *vlen = (vlid != MIR_NO_LOCAL) ? sym_vec_len(fn, state, &in->src_path) : NULL;
                const char *vcap = (vlid != MIR_NO_LOCAL) ? sym_vec_cap(fn, state, &in->src_path) : NULL;
                const char *old_arr = (vlid != MIR_NO_LOCAL && state[vlid].has_vec_arr) ? state[vlid].vec_arr_sym : NULL;
                DxSort ves = (vlid != MIR_NO_LOCAL) ? state[vlid].vec_elem_sort : (DxSort){0};
                if (check_no_abort) {
                    const char *ne = vlen ? fmt_arena(arena, "(bvugt %s (_ bv0 64))", vlen) : "false";
                    PUSH_OB_EX(pc_sym, ne, in->line, in->col, "bounds", "vec_pop non-empty",
                               "vec_pop may trap on empty Vec under @no_abort",
                               "prove v.len > 0 via if (vec_len(v) > 0) or @requires, or use std_vec_pop");
                    if (vlen) cand_proved[flat_i] = 1;
                }
                const char *nlen = vlen ? fmt_arena(arena, "(bvsub %s (_ bv1 64))", vlen) : NULL;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (old_arr && nlen && contract_val_sort(fn->locals[in->dst_local].type, &ds)) {
                        char *pv = fmt_arena(arena, "_vp%u", sym_seq++);
                        fprintf(df, "(define-fun %s () ", pv);
                        dx_emit_sort(df, ves);
                        fprintf(df, " (select %s %s))\n", old_arr, nlen);
                        strvec_push_unique(&idx_terms, nlen);
                        const char *c = coerce_sym_bv(arena, (SymVal){ .sym = pv, .sort = ves, .valid = 1 }, ds);
                        state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1,
                                                             .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX, .mut_frame_sa = UINT32_MAX }
                                                 : (SymVal){ .valid = 0, .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX, .mut_frame_sa = UINT32_MAX };
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                }
                if (vlid != MIR_NO_LOCAL) {
                    if (nlen && vcap) {
                        state[vlid].has_vec_meta = 1;
                        state[vlid].vec_len = nlen;
                        state[vlid].vec_cap = vcap;
                    } else {
                        state[vlid].has_vec_meta = 0;
                        state[vlid].vec_len = NULL;
                        state[vlid].vec_cap = NULL;
                        state[vlid].has_vec_arr = 0;
                        state[vlid].vec_arr_sym = NULL;
                    }
                    state[vlid].valid = 0;
                }
                break;
            }

            case MIR_OP_SLICE_LEN:
                if (in->dst_local < lc) {
                    const char *len = in->has_src_path ? known_slice_len(arena, fn, state, &in->src_path) : NULL;
                    if (!len && in->has_src_path && !in->src_path.proj_count && in->src_path.root_local < lc) {
                        uint32_t rl = in->src_path.root_local;
                        const MirType *rty = fn->locals[rl].type;
                        if (rty && rty->kind == MIR_TY_VEC) {
                            char *vl = fmt_arena(arena, "_vlen%u", sym_seq++);
                            fprintf(df, "(declare-const %s (_ BitVec 64))\n", vl);
                            fprintf(df, "(assert (bvsge %s (_ bv0 64)))\n", vl);
                            state[rl].has_vec_meta = 1;
                            state[rl].vec_len = vl;
                            if (state[rl].vec_cap)
                                fprintf(df, "(assert (bvuge %s %s))\n", state[rl].vec_cap, vl);
                            len = vl;
                        } else if (rty && (rty->kind == MIR_TY_VIEW_SLICE || rty->kind == MIR_TY_STRIDE)) {
                            char *sl = fmt_arena(arena, "_slen%u", sym_seq++);
                            fprintf(df, "(declare-const %s (_ BitVec 64))\n", sl);
                            fprintf(df, "(assert (bvsge %s (_ bv0 64)))\n", sl);
                            state[rl].sym = sl;
                            state[rl].sort = slice_len_sort;
                            state[rl].valid = 1;
                            state[rl].is_slice_len = 1;
                            len = sl;
                        }
                    }
                    state[in->dst_local] = (SymVal){ .sym = len, .sort = slice_len_sort, .valid = len != NULL };
                }
                break;

            case MIR_OP_ENUM_CONSTRUCT:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    const MirType *dt = fn->locals[in->dst_local].type;
                    if (dt && dt->kind == MIR_TY_OPTION && in->variant_index == 0) {
                        state[in->dst_local] = (SymVal){
                            .sym = "(_ bv0 64)", .sort = slice_len_sort, .valid = 1,
                            .is_checked_view = 1,
                            .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                        };
                    } else if (dt && dt->kind == MIR_TY_OPTION && in->variant_index == 1 &&
                               in->arg_count == 1 && in->args[0].path.proj_count == 0 &&
                               in->args[0].path.root_local < lc &&
                               state[in->args[0].path.root_local].has_tuple_lens) {
                        SymVal psv = state[in->args[0].path.root_local];
                        state[in->dst_local] = (SymVal){
                            .sym = "(_ bv1 64)", .sort = slice_len_sort, .valid = 1,
                            .is_checked_view = 1,
                            .checked_tuple_len0 = psv.tuple_len0,
                            .checked_tuple_len1 = psv.tuple_len1,
                            .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                        };
                    } else if (dt && dt->kind == MIR_TY_RESULT && in->variant_index <= 1) {
                        SymVal rval = {
                            .sym = in->variant_index == 1 ? "(_ bv1 64)" : "(_ bv0 64)",
                            .sort = slice_len_sort, .valid = 1,
                            .is_result_val = 1,
                            .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                        };
                        const MirType *pty = (in->variant_index == 1) ? dt->inner : dt->error;
                        DxSort psort = { .kind = DX_SORT_UNKNOWN };
                        if (in->arg_count == 1 && pty && pty->kind != MIR_TY_VOID) {
                            if (is_scalar_res_payload(pty, &psort)) {
                                SymVal psv = {0};
                                if (in->args[0].path.proj_count == 0 && in->args[0].path.root_local < lc) {
                                    psv = state[in->args[0].path.root_local];
                                } else if (in->args[0].path.proj_count == 1 &&
                                           in->args[0].path.projs[0].kind == MIR_PROJ_FIELD) {
                                    int tfi = find_tracked_field(tfields, tf_count,
                                                                 in->args[0].path.root_local,
                                                                 in->args[0].path.projs[0].field_index);
                                    if (tfi >= 0) psv = fstate[tfi];
                                }
                                const char *cs = (psv.valid && !psv.is_slice_len &&
                                                  !psv.is_checked_view && !psv.is_result_val)
                                                     ? coerce_sym_bv(arena, psv, psort)
                                                     : NULL;
                                if (cs) {
                                    if (in->variant_index == 1) {
                                        rval.res_ok_sym = cs; rval.res_ok_sort = psort; rval.res_ok_valid = 1;
                                    } else {
                                        rval.res_err_sym = cs; rval.res_err_sort = psort; rval.res_err_valid = 1;
                                    }
                                }
                            } else if (in->args[0].path.proj_count == 0 && in->args[0].path.root_local < lc) {
                                uint32_t plid = in->args[0].path.root_local;
                                ResNonScalarSnap *ns = NULL;
                                if (pty->kind == MIR_TY_STRUCT) {
                                    uint32_t fc = 0;
                                    for (uint32_t fi = 0; fi < tf_count; ++fi)
                                        if (tfields[fi].local_id == plid && !tfields[fi].has_elem_idx && fstate[fi].valid)
                                            fc++;
                                    if (fc > 0) {
                                        ResFieldSnap *fs = arena_alloc(arena, sizeof(*fs) * fc);
                                        uint32_t fk = 0;
                                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                                            if (tfields[fi].local_id == plid && !tfields[fi].has_elem_idx && fstate[fi].valid)
                                                fs[fk++] = (ResFieldSnap){ .field_name = tfields[fi].field_name,
                                                                           .sym = fstate[fi].sym, .sort = tfields[fi].sort };
                                        }
                                        ns = arena_alloc(arena, sizeof(*ns)); memset(ns, 0, sizeof(*ns));
                                        ns->fields = fs; ns->field_count = fc;
                                    }
                                } else if (pty->kind == MIR_TY_VIEW_SLICE) {
                                    const char *slen = known_slice_len(arena, fn, state, &in->args[0].path);
                                    const char *sarr = NULL, *sbase = NULL;
                                    DxSort ses = {0}; uint32_t ssa = UINT32_MAX;
                                    int hm = slice_meta_from_src(arena, df, &sym_seq, fn, state, sarrs, sa_count,
                                                                 astate, &in->args[0].path, &sarr, &ses, &sbase, &ssa);
                                    if (slen || hm) {
                                        ns = arena_alloc(arena, sizeof(*ns)); memset(ns, 0, sizeof(*ns));
                                        ns->is_slice = 1; ns->slice_len = slen;
                                        if (hm) { ns->arr_sym = sarr; ns->arr_base = sbase; ns->elem_sort = ses; }
                                    }
                                } else if (contract_scalar_arr_info(pty, NULL, NULL)) {
                                    int sa_i = find_scalar_arr(sarrs, sa_count, plid);
                                    if (sa_i >= 0) {
                                        const ScalarArr *sa = &sarrs[sa_i];
                                        ns = arena_alloc(arena, sizeof(*ns)); memset(ns, 0, sizeof(*ns));
                                        ns->is_arr = 1; ns->arr_len = sa->len; ns->elem_sort = sa->elem_sort;
                                        ns->is_smt_arr = sa->is_smt_arr;
                                        if (sa->is_smt_arr && astate[sa->elem_off].valid)
                                            ns->arr_sym = astate[sa->elem_off].sym;
                                        else if (!sa->is_smt_arr) {
                                            for (uint64_t k = 0; k < sa->len; ++k)
                                                if (astate[sa->elem_off + k].valid)
                                                    ns->elems[k] = astate[sa->elem_off + k].sym;
                                        }
                                    }
                                }
                                if (ns) {
                                    if (in->variant_index == 1) rval.res_ok_ns = ns;
                                    else rval.res_err_ns = ns;
                                }
                            }
                        }
                        state[in->dst_local] = rval;
                    } else if (dt && dt->kind == MIR_TY_ENUM && in->arg_count == 0) {
                        state[in->dst_local] = (SymVal){
                            .sym = fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)in->int_imm),
                            .sort = slice_len_sort, .valid = 1,
                            .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                        };
                    } else {
                        state[in->dst_local] = (SymVal){
                            .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                        };
                    }
                }
                break;

            case MIR_OP_ENUM_TAG:
            case MIR_OP_ENUM_PAYLOAD: {
                if (in->dst_local >= lc) break;
                SymVal value = { .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX };
                if (in->has_src_path && !in->src_path.proj_count && in->src_path.root_local < lc) {
                    SymVal option = state[in->src_path.root_local];
                    const MirType *src_ty = fn->locals[in->src_path.root_local].type;
                    if (in->op == MIR_OP_ENUM_TAG && option.valid && src_ty &&
                        (src_ty->kind == MIR_TY_ENUM || src_ty->kind == MIR_TY_RESULT)) {
                        value = (SymVal){ .sym = option.sym, .sort = slice_len_sort, .valid = 1,
                                          .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX };
                    } else if (in->op == MIR_OP_ENUM_PAYLOAD && src_ty && src_ty->kind == MIR_TY_RESULT &&
                               option.valid && option.is_result_val) {
                        int want_ok = (in->variant_index == 1);
                        const ResNonScalarSnap *ns = want_ok ? option.res_ok_ns : option.res_err_ns;
                        if (want_ok ? option.res_ok_valid : option.res_err_valid) {
                            const char *ps = want_ok ? option.res_ok_sym : option.res_err_sym;
                            DxSort pds = want_ok ? option.res_ok_sort : option.res_err_sort;
                            DxSort dds = {0};
                            if (is_scalar_res_payload(fn->locals[in->dst_local].type, &dds)) {
                                SymVal tmp_p = { .sym = ps, .sort = pds, .valid = 1 };
                                const char *cs = coerce_sym_bv(arena, tmp_p, dds);
                                if (cs)
                                    value = (SymVal){ .sym = cs, .sort = dds, .valid = 1,
                                                      .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX };
                            } else {
                                value = (SymVal){ .sym = ps, .sort = pds, .valid = 1,
                                                  .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX };
                            }
                        } else if (ns && ns->is_slice) {
                            value = (SymVal){
                                .sym = ns->slice_len, .sort = slice_len_sort,
                                .valid = (ns->slice_len != NULL), .is_slice_len = (ns->slice_len != NULL),
                                .slice_arr_sym = ns->arr_sym, .slice_base_off = ns->arr_base,
                                .slice_elem_sort = ns->elem_sort,
                                .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                            };
                        } else if (ns && ns->field_count > 0) {
                            for (uint32_t fi = 0; fi < tf_count; ++fi) {
                                if (tfields[fi].local_id != in->dst_local || tfields[fi].has_elem_idx) continue;
                                for (uint32_t si = 0; si < ns->field_count; ++si) {
                                    if (tfields[fi].field_name && ns->fields[si].field_name &&
                                        !strcmp(tfields[fi].field_name, ns->fields[si].field_name)) {
                                        fstate[fi] = (SymVal){ .sym = ns->fields[si].sym,
                                                               .sort = ns->fields[si].sort, .valid = 1 };
                                        break;
                                    }
                                }
                            }
                        } else if (ns && ns->is_arr) {
                            int sa_i = find_scalar_arr(sarrs, sa_count, in->dst_local);
                            if (sa_i >= 0 && sarrs[sa_i].len == ns->arr_len) {
                                if (ns->is_smt_arr && ns->arr_sym) {
                                    astate[sarrs[sa_i].elem_off] = (SymVal){
                                        .sym = ns->arr_sym, .sort = ns->elem_sort, .valid = 1, .is_smt_arr = 1
                                    };
                                } else if (!ns->is_smt_arr && !sarrs[sa_i].is_smt_arr) {
                                    for (uint64_t k = 0; k < ns->arr_len; ++k) {
                                        if (ns->elems[k])
                                            astate[sarrs[sa_i].elem_off + k] = (SymVal){
                                                .sym = ns->elems[k], .sort = ns->elem_sort, .valid = 1
                                            };
                                    }
                                }
                            }
                        }
                    } else if (option.valid && option.is_checked_view) {
                        if (in->op == MIR_OP_ENUM_TAG) {
                            value = (SymVal){ .sym = option.sym, .sort = slice_len_sort, .valid = 1,
                                              .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX };
                        } else if (in->variant_index == 1 && option.checked_view_len) {
                            value = (SymVal){
                                .sym = option.checked_view_len, .sort = slice_len_sort,
                                .valid = 1, .is_slice_len = 1,
                                .slice_arr_sym = option.checked_view_arr_sym,
                                .slice_elem_sort = option.checked_view_elem_sort,
                                .slice_base_off = option.checked_view_base_off,
                                .slice_src_sa = option.checked_view_src_sa,
                                .checked_view_src_sa = UINT32_MAX
                            };
                        } else if (in->variant_index == 1 && option.checked_opt_i64) {
                            value = (SymVal){
                                .sym = option.checked_opt_i64, .sort = slice_len_sort, .valid = 1,
                                .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                            };
                        } else if (in->variant_index == 1 &&
                                   (option.is_checked_split || option.checked_tuple_len0 || option.checked_tuple_len1)) {
                            value = (SymVal){
                                .has_tuple_lens = 1,
                                .tuple_len0 = option.is_checked_split ? option.split_left_len : option.checked_tuple_len0,
                                .tuple_len1 = option.is_checked_split ? option.split_right_len : option.checked_tuple_len1,
                                .is_checked_split = option.is_checked_split,
                                .split_left_len = option.split_left_len,
                                .split_right_len = option.split_right_len,
                                .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                            };
                        }
                    }
                }
                state[in->dst_local] = value;
                break;
            }

            case MIR_OP_SLICE_SUB: {
                unsigned flags = (unsigned)in->int_imm;
                const char *base = in->has_src_path ? known_slice_len(arena, fn, state, &in->src_path) : NULL;
                const char *zero = "(_ bv0 64)";
                const char *bounds = "false";
                const char *length = NULL;
                const char *eff_lo = NULL;
                int exact_bounds = 1;
                if (flags & MIR_SLICE_DYN_RANGE) {
                    const char *dlo = NULL, *dend = NULL, *dbounds = NULL, *dhstep = NULL;
                    if (base && !in->is_unchecked &&
                        sym_resolve_dyn_range(arena, tfields, tf_count, fstate, &in->src2_path,
                                              base, (flags & MIR_SLICE_CLAMP) != 0, 0,
                                              &dlo, &dend, &dbounds, &dhstep, NULL)) {
                        bounds = !(flags & MIR_SLICE_STEP)
                            ? fmt_arena(arena, "(and %s (not %s))", dbounds, dhstep)
                            : dbounds;
                        eff_lo = dlo;
                        length = fmt_arena(arena, "(bvsub %s %s)", dend, dlo);
                        if (in->cast_type)
                            bounds = fmt_arena(arena, "(and %s (= %s (_ bv%llu 64)))",
                                               bounds, length, (unsigned long long)in->cast_type->array_len);
                        if (flags & MIR_SLICE_UTF8) {
                            int array = in->src_path.proj_count ? -1 : find_scalar_arr(sarrs, sa_count, in->src_path.root_local);
                            const char *bytes = array >= 0 && sarrs[array].entry_len_sym &&
                                sarrs[array].elem_sort.kind == DX_SORT_BV && sarrs[array].elem_sort.width == 8 &&
                                astate[sarrs[array].elem_off].valid ? astate[sarrs[array].elem_off].sym : NULL;
                            exact_bounds = bytes != NULL;
                            bounds = fmt_arena(arena, "(and %s %s %s)", bounds,
                                sym_utf8_boundary(arena, bytes, dlo, base),
                                flags & MIR_SLICE_ELEMENT ? "true" : sym_utf8_boundary(arena, bytes, dend, base));
                        }
                    }
                } else {
                    int unsigned_lo = (flags & MIR_SLICE_UNSIGNED_START) != 0;
                    int unsigned_hi = (flags & MIR_SLICE_UNSIGNED_END) != 0;
                    const char *lo = (flags & MIR_SLICE_START)
                        ? slice_range_endpoint(arena, state, lc, &in->src2_path) : zero;
                    const char *hi = (flags & MIR_SLICE_END) && in->arg_count
                        ? slice_range_endpoint(arena, state, lc, &in->args[0].path) : base;
                    eff_lo = lo;
                    if (base && lo && hi && !in->is_unchecked) {
                        const char *lo_ok = "true", *hi_ok = "true";
                        int inclusive = (flags & (MIR_SLICE_INCLUSIVE | MIR_SLICE_END)) ==
                                        (MIR_SLICE_INCLUSIVE | MIR_SLICE_END);
                        if (flags & MIR_SLICE_START_FROM_END) {
                            lo_ok = fmt_arena(arena, "(bvule %s %s)", lo, base);
                            const char *offset = (flags & MIR_SLICE_CLAMP) ? sym_slice_clamp(arena, lo, base, unsigned_lo) : lo;
                            lo = fmt_arena(arena, "(bvsub %s %s)", base, offset);
                            unsigned_lo = 0;
                        }
                        if (flags & MIR_SLICE_END_FROM_END) {
                            hi_ok = fmt_arena(arena, "(bvule %s %s)", hi, base);
                            const char *from_end = fmt_arena(arena, "(bvsub %s %s)", base, hi);
                            if (flags & MIR_SLICE_CLAMP) {
                                const char *below = unsigned_hi ? "false" : fmt_arena(arena, "(bvslt %s %s)", hi, zero);
                                hi = fmt_arena(arena, "(ite %s %s (ite (%s %s %s) (_ bv18446744073709551615 64) %s))",
                                               below, base, unsigned_hi ? "bvugt" : "bvsgt", hi, base, from_end);
                            } else {
                                hi = from_end;
                            }
                            unsigned_hi = 0;
                        }
                        const char *end;
                        if (flags & MIR_SLICE_CLAMP) {
                            lo = sym_slice_clamp(arena, lo, base, unsigned_lo);
                            if (flags & MIR_SLICE_COUNT) {
                                const char *available = fmt_arena(arena, "(bvsub %s %s)", base, lo);
                                end = fmt_arena(arena, "(bvadd %s %s)", lo, sym_slice_clamp(arena, hi, available, unsigned_hi));
                            } else {
                                if (inclusive)
                                    hi = fmt_arena(arena, "(ite (%s %s %s) (bvadd %s (_ bv1 64)) %s)",
                                                   unsigned_hi ? "bvult" : "bvslt", hi, base, hi, hi);
                                hi = sym_slice_clamp(arena, hi, base, unsigned_hi);
                                end = fmt_arena(arena, "(ite (bvult %s %s) %s %s)", hi, lo, lo, hi);
                            }
                            bounds = "true";
                        } else if (flags & MIR_SLICE_COUNT) {
                            bounds = fmt_arena(arena, "(and %s (bvule %s %s) (bvule %s (bvsub %s %s)))",
                                               lo_ok, lo, base, hi, base, lo);
                            end = fmt_arena(arena, "(bvadd %s %s)", lo, hi);
                        } else {
                            bounds = fmt_arena(arena, "(and %s %s (bvule %s %s) (%s %s %s))",
                                               lo_ok, hi_ok, lo, hi, inclusive ? "bvult" : "bvule", hi, base);
                            end = inclusive ? fmt_arena(arena, "(bvadd %s (_ bv1 64))", hi) : hi;
                        }
                        eff_lo = lo;
                        length = (!strcmp(lo, zero) && !strcmp(end, base))
                            ? base : fmt_arena(arena, "(bvsub %s %s)", end, lo);
                        if (in->cast_type)
                            bounds = fmt_arena(arena, "(and %s (= %s (_ bv%llu 64)))",
                                               bounds, length, (unsigned long long)in->cast_type->array_len);
                        if (flags & MIR_SLICE_UTF8) {
                            int array = in->src_path.proj_count ? -1 : find_scalar_arr(sarrs, sa_count, in->src_path.root_local);
                            const char *bytes = array >= 0 && sarrs[array].entry_len_sym &&
                                sarrs[array].elem_sort.kind == DX_SORT_BV && sarrs[array].elem_sort.width == 8 &&
                                astate[sarrs[array].elem_off].valid ? astate[sarrs[array].elem_off].sym : NULL;
                            exact_bounds = bytes != NULL;
                            bounds = fmt_arena(arena, "(and %s %s %s)", bounds,
                                sym_utf8_boundary(arena, bytes, lo, base),
                                flags & MIR_SLICE_ELEMENT ? "true" : sym_utf8_boundary(arena, bytes, end, base));
                        }
                        if (flags & MIR_SLICE_STEP) {
                            const char *step = slice_range_endpoint(arena, state, lc, &in->args[in->arg_count - 1].path);
                            if (step) {
                                const char *magnitude = fmt_arena(arena, "(ite (bvslt %s %s) (bvneg %s) %s)",
                                                                  step, zero, step, step);
                                bounds = fmt_arena(arena, "(and %s (not (= %s %s)))", bounds, step, zero);
                                length = fmt_arena(arena, "(ite (= %s %s) %s (bvadd (_ bv1 64) (bvudiv (bvsub %s (_ bv1 64)) %s)))",
                                                   length, zero, zero, length, magnitude);
                            } else {
                                bounds = "false";
                                length = NULL;
                            }
                        }
                    }
                }
                if (check_no_abort && !(flags & MIR_SLICE_OPTION)) {
                    PUSH_OB_EX(pc_sym, bounds, in->line, in->col, "bounds", "valid slice range",
                               "subslice operation may trap under @no_abort",
                               "establish valid range endpoints, required length, and UTF-8 boundaries where applicable");
                    if (exact_bounds && !(flags & MIR_SLICE_DYN_RANGE) && strcmp(bounds, "false") != 0)
                        cand_proved[flat_i] = 1;
                }
                const MirType *dty = in->dst_local < lc ? fn->locals[in->dst_local].type : NULL;
                const MirType *view_ty = ((flags & MIR_SLICE_OPTION) && dty && dty->kind == MIR_TY_OPTION) ? dty->inner : dty;
                int is_mut_sub = ((flags & MIR_SLICE_WRITE_TARGET) != 0) ||
                    (view_ty && (view_ty->kind == MIR_TY_VIEW_SLICE || view_ty->kind == MIR_TY_STRIDE ||
                                 view_ty->kind == MIR_TY_VIEW_REF) &&
                     view_ty->access == MIR_ORIGIN_MUT);
                const char *src_arr = NULL, *src_base = NULL;
                DxSort src_esort = {0};
                uint32_t src_sa = UINT32_MAX;
                int mf_ok = 0;
                uint32_t mf_sa = UINT32_MAX;
                const char *mf_arr_sym = NULL, *mf_lo = NULL, *mf_len = NULL;
                const char *mf_elems[CONTRACT_SCALAR_ARR_MAX];
                memset(mf_elems, 0, sizeof(mf_elems));
                if (is_mut_sub) {
                    if (!(flags & MIR_SLICE_OPTION) && !(flags & MIR_SLICE_STEP) &&
                        !(flags & MIR_SLICE_ELEMENT) && !(flags & MIR_SLICE_DYN_RANGE) &&
                        !in->is_unchecked && eff_lo && length &&
                        in->has_src_path && in->src_path.proj_count == 0 && in->src_path.root_local < lc) {
                        uint32_t srl = in->src_path.root_local;
                        int msi = find_scalar_arr(sarrs, sa_count, srl);
                        if (msi >= 0 && contract_arr_all_valid(astate, &sarrs[msi])) {
                            mf_ok = 1;
                            mf_sa = (uint32_t)msi;
                            mf_lo = eff_lo;
                            mf_len = length;
                            if (sarrs[msi].is_smt_arr) {
                                mf_arr_sym = astate[sarrs[msi].elem_off].sym;
                            } else {
                                for (uint64_t k = 0; k < sarrs[msi].len; ++k)
                                    mf_elems[k] = astate[sarrs[msi].elem_off + k].sym;
                            }
                        } else if (state[srl].has_mut_frame && state[srl].mut_frame_sa < sa_count) {
                            mf_ok = 1;
                            mf_sa = state[srl].mut_frame_sa;
                            mf_lo = strcmp(state[srl].mut_frame_lo, zero) != 0
                                        ? fmt_arena(arena, "(bvadd %s %s)", state[srl].mut_frame_lo, eff_lo)
                                        : eff_lo;
                            mf_len = length;
                            mf_arr_sym = state[srl].mut_frame_arr_sym;
                            memcpy(mf_elems, state[srl].mut_frame_elems, sizeof(mf_elems));
                        }
                    }
                    if (in->has_src_path && in->src_path.root_local < lc)
                        invalidate_mut_origin(state, lc, astate, sarrs, sa_count, in->src_path.root_local);
                    else
                        invalidate_slice_src(state, lc, astate, sarrs, sa_count, UINT32_MAX);
                } else if (in->has_src_path && eff_lo && !(flags & MIR_SLICE_STEP) && !(flags & MIR_SLICE_ELEMENT) && !in->is_unchecked) {
                    if (slice_meta_from_src(arena, df, &sym_seq, fn, state, sarrs, sa_count, astate,
                                            &in->src_path, &src_arr, &src_esort, &src_base, &src_sa)) {
                        if (src_base && strcmp(src_base, zero) != 0)
                            src_base = fmt_arena(arena, "(bvadd %s %s)", src_base, eff_lo);
                        else
                            src_base = eff_lo;
                    }
                }
                if (in->dst_local >= lc) break;
                if ((flags & MIR_SLICE_OPTION) && length && exact_bounds) {
                    state[in->dst_local] = (SymVal){
                        .sym = fmt_arena(arena, "(ite %s (_ bv1 64) %s)", bounds, zero),
                        .sort = slice_len_sort, .valid = 1, .is_checked_view = 1,
                        .checked_view_len = (flags & MIR_SLICE_ELEMENT) ? NULL : length,
                        .checked_view_arr_sym = (flags & MIR_SLICE_ELEMENT) ? NULL : src_arr,
                        .checked_view_elem_sort = src_esort,
                        .checked_view_base_off = (flags & MIR_SLICE_ELEMENT) ? NULL : src_base,
                        .checked_view_src_sa = (flags & MIR_SLICE_ELEMENT) ? UINT32_MAX : src_sa,
                        .slice_src_sa = UINT32_MAX
                    };
                } else {
                    state[in->dst_local] = (SymVal){
                        .sym = length, .sort = slice_len_sort,
                        .valid = length != NULL && !(flags & MIR_SLICE_OPTION),
                        .is_slice_len = 1,
                        .slice_arr_sym = (flags & MIR_SLICE_OPTION) ? NULL : src_arr,
                        .slice_elem_sort = src_esort,
                        .slice_base_off = (flags & MIR_SLICE_OPTION) ? NULL : src_base,
                        .slice_src_sa = (flags & MIR_SLICE_OPTION) ? UINT32_MAX : src_sa,
                        .checked_view_src_sa = UINT32_MAX,
                        .has_mut_frame = mf_ok,
                        .mut_frame_sa = mf_sa,
                        .mut_frame_arr_sym = mf_arr_sym,
                        .mut_frame_lo = mf_lo,
                        .mut_frame_len = mf_len
                    };
                    if (mf_ok)
                        memcpy(state[in->dst_local].mut_frame_elems, mf_elems, sizeof(mf_elems));
                }
                break;
            }

            case MIR_OP_SLICE_SPLIT: {
                unsigned flags = (unsigned)in->int_imm;
                int optional = (flags & MIR_SLICE_OPTION) != 0;
                int tuple_out = optional || (flags & MIR_SLICE_TUPLE) != 0;
                const char *base = in->has_src_path ? known_slice_len(arena, fn, state, &in->src_path) : NULL;
                const char *offset = slice_range_endpoint(arena, state, lc, &in->src2_path);
                const char *point = NULL, *bounds = "false", *rest = NULL;
                int exact_bounds = 1;
                if (base && offset) {
                    point = (flags & MIR_SLICE_START_FROM_END)
                        ? fmt_arena(arena, "(bvsub %s %s)", base, offset) : offset;
                    rest = fmt_arena(arena, "(bvsub %s %s)", base, point);
                    bounds = fmt_arena(arena, "(bvule %s %s)", offset, base);
                    if (flags & MIR_SLICE_UTF8) {
                        int array = in->src_path.proj_count ? -1 : find_scalar_arr(sarrs, sa_count, in->src_path.root_local);
                        const char *bytes = array >= 0 && sarrs[array].entry_len_sym &&
                            astate[sarrs[array].elem_off].valid ? astate[sarrs[array].elem_off].sym : NULL;
                        exact_bounds = bytes != NULL;
                        bounds = fmt_arena(arena, "(and %s %s)", bounds, sym_utf8_boundary(arena, bytes, point, base));
                    }
                }
                if (check_no_abort && !optional) {
                    PUSH_OB_EX(pc_sym, bounds, in->line, in->col, "bounds", "valid split index",
                               "split_at may trap under @no_abort", "establish a valid split index");
                    if (exact_bounds && base && offset && strcmp(bounds, "false") != 0)
                        cand_proved[flat_i] = 1;
                }
                const MirType *dty = in->dst_local < lc ? fn->locals[in->dst_local].type : NULL;
                const MirType *pair_ty = optional && dty && dty->kind == MIR_TY_OPTION ? dty->inner : dty;
                const MirStruct *pst = tuple_out && pair_ty && pair_ty->kind == MIR_TY_STRUCT
                    ? mir_find_struct(mod, pair_ty->name) : NULL;
                const MirType *vty = pst && pst->field_count == 2 ? pst->fields[0].type : dty;
                int is_mut_split = vty && (vty->kind == MIR_TY_VIEW_SLICE || vty->kind == MIR_TY_STRIDE ||
                                           vty->kind == MIR_TY_VIEW_REF) && vty->access == MIR_ORIGIN_MUT;
                const char *src_arr = NULL, *src_base = NULL;
                DxSort src_esort = {0};
                uint32_t src_sa = UINT32_MAX;
                if (is_mut_split) {
                    if (in->has_src_path && in->src_path.root_local < lc)
                        invalidate_mut_origin(state, lc, astate, sarrs, sa_count, in->src_path.root_local);
                    else
                        invalidate_slice_src(state, lc, astate, sarrs, sa_count, UINT32_MAX);
                } else if (!tuple_out && point && in->has_src_path) {
                    slice_meta_from_src(arena, df, &sym_seq, fn, state, sarrs, sa_count, astate,
                                        &in->src_path, &src_arr, &src_esort, &src_base, &src_sa);
                }
                if (optional) {
                    if (in->dst_local < lc) {
                        if (point && rest && exact_bounds) {
                            state[in->dst_local] = (SymVal){
                                .sym = fmt_arena(arena, "(ite %s (_ bv1 64) (_ bv0 64))", bounds),
                                .sort = slice_len_sort, .valid = 1, .is_checked_view = 1,
                                .is_checked_split = 1, .split_left_len = point, .split_right_len = rest,
                                .checked_tuple_len0 = point, .checked_tuple_len1 = rest,
                                .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                            };
                        } else {
                            state[in->dst_local] = (SymVal){
                                .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                            };
                        }
                    }
                } else if (tuple_out) {
                    if (in->dst_local < lc) {
                        state[in->dst_local] = (SymVal){
                            .has_tuple_lens = point != NULL && rest != NULL,
                            .tuple_len0 = point, .tuple_len1 = rest,
                            .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                        };
                    }
                } else {
                    const char *r_base = (src_arr && point)
                        ? ((src_base && strcmp(src_base, "(_ bv0 64)") != 0)
                           ? fmt_arena(arena, "(bvadd %s %s)", src_base, point) : point)
                        : NULL;
                    if (in->dst_local < lc)
                        state[in->dst_local] = (SymVal){
                            .sym = point, .sort = slice_len_sort,
                            .valid = point != NULL, .is_slice_len = 1,
                            .slice_arr_sym = src_arr, .slice_elem_sort = src_esort,
                            .slice_base_off = src_arr ? src_base : NULL, .slice_src_sa = src_sa,
                            .checked_view_src_sa = UINT32_MAX
                        };
                    if (in->dst_path.root_local < lc)
                        state[in->dst_path.root_local] = (SymVal){
                            .sym = rest, .sort = slice_len_sort,
                            .valid = rest != NULL, .is_slice_len = 1,
                            .slice_arr_sym = src_arr, .slice_elem_sort = src_esort,
                            .slice_base_off = r_base, .slice_src_sa = src_sa,
                            .checked_view_src_sa = UINT32_MAX
                        };
                }
                break;
            }

            case MIR_OP_SLICE_COPY:
            case MIR_OP_SLICE_FILL:
            case MIR_OP_SLICE_SORT:
                if (in->op == MIR_OP_SLICE_FILL) {
                    if (in->has_dst_path && in->dst_path.proj_count == 0 && in->dst_path.root_local < lc) {
                        uint32_t dl = in->dst_path.root_local;
                        SymVal dsv = state[dl];
                        if (dsv.has_mut_frame && dsv.mut_frame_sa < sa_count &&
                            in->has_src_path && in->src_path.proj_count == 0 &&
                            in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                            const ScalarArr *sa = &sarrs[dsv.mut_frame_sa];
                            const char *vs = coerce_sym_bv(arena, state[in->src_path.root_local], sa->elem_sort);
                            if (vs) {
                                const char *f_lo = dsv.mut_frame_lo;
                                const char *f_hi = !strcmp(f_lo, "(_ bv0 64)")
                                    ? dsv.mut_frame_len : fmt_arena(arena, "(bvadd %s %s)", f_lo, dsv.mut_frame_len);
                                const char *f_ne = fmt_arena(arena, "(bvuge %s %s)", f_hi, f_lo);
                                if (sa->is_smt_arr && dsv.mut_frame_arr_sym) {
                                    char *na = fmt_arena(arena, "_sfw%u", sym_seq++);
                                    fprintf(df, "(declare-const %s ", na);
                                    emit_smt_arr_sort(df, sa->elem_sort);
                                    fputs(")\n", df);
                                    qavec_push(&qassums, (QuantAssum){
                                        .is_prefix_arr = 1, .pc_sym = pc_sym,
                                        .dst_exit_sym = na,
                                        .dst_entry_sym = dsv.mut_frame_arr_sym,
                                        .lo_sym = f_lo, .hi_excl_sym = f_hi,
                                        .non_empty_sym = f_ne,
                                        .val_sym = vs,
                                        .elem_sort = sa->elem_sort
                                    });
                                    astate[sa->elem_off] = (SymVal){
                                        .sym = na, .sort = sa->elem_sort, .valid = 1, .is_smt_arr = 1
                                    };
                                    exact_slice_op_sa = dsv.mut_frame_sa;
                                } else if (!sa->is_smt_arr) {
                                    for (uint64_t k = 0; k < sa->len; ++k) {
                                        if (!dsv.mut_frame_elems[k]) { astate[sa->elem_off + k].valid = 0; continue; }
                                        char *ne = fmt_arena(arena, "_sfwe%u", sym_seq++);
                                        fprintf(df, "(define-fun %s () ", ne);
                                        dx_emit_sort(df, sa->elem_sort);
                                        fprintf(df, " (ite (and %s (and (bvule %s (_ bv%llu 64)) (bvult (_ bv%llu 64) %s))) %s %s))\n",
                                                f_ne, f_lo, (unsigned long long)k, (unsigned long long)k,
                                                f_hi, vs, dsv.mut_frame_elems[k]);
                                        astate[sa->elem_off + k] = (SymVal){
                                            .sym = ne, .sort = sa->elem_sort, .valid = 1
                                        };
                                    }
                                    exact_slice_op_sa = dsv.mut_frame_sa;
                                }
                            }
                        }
                        state[dl].has_mut_frame = 0;
                    }
                    break;
                }
                if (in->op == MIR_OP_SLICE_SORT) {
                    if (in->has_dst_path && in->dst_path.proj_count == 0 && in->dst_path.root_local < lc) {
                        uint32_t dl = in->dst_path.root_local;
                        SymVal dsv = state[dl];
                        int handled_sort = 0;
                        if (dsv.has_mut_frame && dsv.mut_frame_sa < sa_count) {
                            const ScalarArr *sa = &sarrs[dsv.mut_frame_sa];
                            if (sa->elem_sort.kind == DX_SORT_BV || sa->elem_sort.kind == DX_SORT_BOOL) {
                                const char *f_lo = dsv.mut_frame_lo;
                                const char *f_hi = !strcmp(f_lo, "(_ bv0 64)")
                                    ? dsv.mut_frame_len : fmt_arena(arena, "(bvadd %s %s)", f_lo, dsv.mut_frame_len);
                                if (sa->is_smt_arr && dsv.mut_frame_arr_sym) {
                                    char *na = fmt_arena(arena, "_ssr%u", sym_seq++);
                                    fprintf(df, "(declare-const %s ", na);
                                    emit_smt_arr_sort(df, sa->elem_sort);
                                    fputs(")\n", df);
                                    if (sp_cnt == sp_cap) {
                                        sp_cap = sp_cap ? sp_cap * 2u : 8u;
                                        SortPermEdge *ne = arena_alloc(arena, sizeof(*ne) * sp_cap);
                                        if (sp_cnt) memcpy(ne, sp_edges, sizeof(*ne) * sp_cnt);
                                        sp_edges = ne;
                                    }
                                    sp_edges[sp_cnt++] = (SortPermEdge){
                                        .prev_arr = dsv.mut_frame_arr_sym, .next_arr = na,
                                        .lo_sym = f_lo, .hi_sym = f_hi
                                    };
                                    qavec_push(&qassums, (QuantAssum){
                                        .is_sorted_arr = 1, .pc_sym = pc_sym,
                                        .dst_exit_sym = na,
                                        .dst_entry_sym = dsv.mut_frame_arr_sym,
                                        .lo_sym = f_lo, .hi_excl_sym = f_hi,
                                        .elem_sort = sa->elem_sort
                                    });
                                    astate[sa->elem_off] = (SymVal){
                                        .sym = na, .sort = sa->elem_sort, .valid = 1, .is_smt_arr = 1
                                    };
                                    exact_slice_op_sa = dsv.mut_frame_sa;
                                    handled_sort = 1;
                                } else if (!sa->is_smt_arr) {
                                    const char *ns[CONTRACT_SCALAR_ARR_MAX];
                                    for (uint64_t k = 0; k < sa->len; ++k) {
                                        char *ne = fmt_arena(arena, "_ssre%u", sym_seq++);
                                        fprintf(df, "(declare-const %s ", ne);
                                        dx_emit_sort(df, sa->elem_sort);
                                        fputs(")\n", df);
                                        ns[k] = ne;
                                        if (dsv.mut_frame_elems[k]) {
                                            fprintf(df, "(assert (=> (and %s (or (bvult (_ bv%llu 64) %s) (bvuge (_ bv%llu 64) %s))) (= %s %s)))\n",
                                                    pc_sym, (unsigned long long)k, f_lo,
                                                    (unsigned long long)k, f_hi, ne, dsv.mut_frame_elems[k]);
                                        }
                                        astate[sa->elem_off + k] = (SymVal){
                                            .sym = ne, .sort = sa->elem_sort, .valid = 1
                                        };
                                    }
                                    for (uint64_t k = 0; k + 1 < sa->len; ++k) {
                                        const char *in_p = fmt_arena(arena, "(and (bvule %s (_ bv%llu 64)) (bvult (_ bv%llu 64) %s))",
                                                                     f_lo, (unsigned long long)k,
                                                                     (unsigned long long)(k + 1), f_hi);
                                        if (sa->elem_sort.kind == DX_SORT_BV)
                                            fprintf(df, "(assert (=> (and %s %s) (%s %s %s)))\n",
                                                    pc_sym, in_p, sa->elem_sort.is_signed ? "bvsle" : "bvule",
                                                    ns[k], ns[k + 1]);
                                        else
                                            fprintf(df, "(assert (=> (and %s %s) (=> %s %s)))\n",
                                                    pc_sym, in_p, ns[k], ns[k + 1]);
                                    }
                                    exact_slice_op_sa = dsv.mut_frame_sa;
                                    handled_sort = 1;
                                }
                            }
                        } else {
                            int sa_i = find_scalar_arr(sarrs, sa_count, dl);
                            const char *slen = known_slice_len(arena, fn, state, &in->dst_path);
                            if (sa_i >= 0 && slen &&
                                (sarrs[sa_i].elem_sort.kind == DX_SORT_BV || sarrs[sa_i].elem_sort.kind == DX_SORT_BOOL)) {
                                const ScalarArr *sa = &sarrs[sa_i];
                                if (sa->is_smt_arr) {
                                    char *na = fmt_arena(arena, "_ssr%u", sym_seq++);
                                    fprintf(df, "(declare-const %s ", na);
                                    emit_smt_arr_sort(df, sa->elem_sort);
                                    fputs(")\n", df);
                                    if (astate[sa->elem_off].valid && astate[sa->elem_off].sym) {
                                        if (sp_cnt == sp_cap) {
                                            sp_cap = sp_cap ? sp_cap * 2u : 8u;
                                            SortPermEdge *ne = arena_alloc(arena, sizeof(*ne) * sp_cap);
                                            if (sp_cnt) memcpy(ne, sp_edges, sizeof(*ne) * sp_cnt);
                                            sp_edges = ne;
                                        }
                                        sp_edges[sp_cnt++] = (SortPermEdge){
                                            .prev_arr = astate[sa->elem_off].sym, .next_arr = na,
                                            .lo_sym = "(_ bv0 64)", .hi_sym = slen
                                        };
                                    }
                                    qavec_push(&qassums, (QuantAssum){
                                        .is_sorted_arr = 1, .pc_sym = pc_sym,
                                        .dst_exit_sym = na,
                                        .dst_entry_sym = NULL,
                                        .lo_sym = "(_ bv0 64)", .hi_excl_sym = slen,
                                        .elem_sort = sa->elem_sort
                                    });
                                    astate[sa->elem_off] = (SymVal){
                                        .sym = na, .sort = sa->elem_sort, .valid = 1, .is_smt_arr = 1
                                    };
                                    exact_slice_op_sa = (uint32_t)sa_i;
                                    handled_sort = 1;
                                } else if (!sa->is_smt_arr) {
                                    const char *ns[CONTRACT_SCALAR_ARR_MAX];
                                    for (uint64_t k = 0; k < sa->len; ++k) {
                                        char *ne = fmt_arena(arena, "_ssre%u", sym_seq++);
                                        fprintf(df, "(declare-const %s ", ne);
                                        dx_emit_sort(df, sa->elem_sort);
                                        fputs(")\n", df);
                                        ns[k] = ne;
                                        astate[sa->elem_off + k] = (SymVal){
                                            .sym = ne, .sort = sa->elem_sort, .valid = 1
                                        };
                                    }
                                    for (uint64_t k = 0; k + 1 < sa->len; ++k) {
                                        if (sa->elem_sort.kind == DX_SORT_BV)
                                            fprintf(df, "(assert (=> %s (%s %s %s)))\n",
                                                    pc_sym, sa->elem_sort.is_signed ? "bvsle" : "bvule",
                                                    ns[k], ns[k + 1]);
                                        else
                                            fprintf(df, "(assert (=> %s (=> %s %s)))\n",
                                                    pc_sym, ns[k], ns[k + 1]);
                                    }
                                    exact_slice_op_sa = (uint32_t)sa_i;
                                    handled_sort = 1;
                                }
                            }
                        }
                        state[dl].has_mut_frame = 0;
                        if (!handled_sort)
                            invalidate_mut_origin(state, lc, astate, sarrs, sa_count, dl);
                    }
                    break;
                }
                if (in->op == MIR_OP_SLICE_COPY) {
                    const char *dst = known_slice_len(arena, fn, state, &in->dst_path);
                    const char *src = known_slice_len(arena, fn, state, &in->src_path);
                    const char *src_arr = NULL, *src_base = NULL;
                    DxSort src_esort = {0};
                    uint32_t src_sa = UINT32_MAX;
                    int has_src_meta = in->has_src_path
                        ? slice_meta_from_src(arena, df, &sym_seq, fn, state, sarrs, sa_count, astate,
                                              &in->src_path, &src_arr, &src_esort, &src_base, &src_sa)
                        : 0;
                    (void)src_sa;
                    int fallible_cp = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc);
                    int unverified_dtor = 0;
                    if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                        if (dst && src) {
                            state[in->dst_local] = (SymVal){
                                .sym = fmt_arena(arena, "(ite (= %s %s) (_ bv1 64) (_ bv0 64))", dst, src),
                                .sort = slice_len_sort, .valid = 1, .is_checked_view = 1,
                                .checked_opt_i64 = dst,
                                .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                            };
                        } else {
                            state[in->dst_local] = (SymVal){
                                .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                            };
                        }
                    } else if (check_no_abort) {
                        const char *equal = dst && src ? fmt_arena(arena, "(= %s %s)", dst, src) : "false";
                        PUSH_OB_EX(pc_sym, equal, in->line, in->col, "bounds", "equal slice lengths",
                                   "slice copy may trap for different lengths under @no_abort",
                                   "establish that the source and destination ranges have equal lengths");
                        const MirType *dty = in->has_dst_path ? mir_resolve_path_type(mod, fn, &in->dst_path) : NULL;
                        if (dty && dty->inner && mir_type_has_unverified_destructor(mod, fn, dty->inner)) {
                            unverified_dtor = 1;
                            PUSH_OB_EX(pc_sym, "false", in->line, in->col, "bounds", "destructor safety",
                                       "slice copy overwrites elements with unverified destructors under @no_abort",
                                       "mark the struct @destroy function @no_abort");
                        }
                        if (dty && dty->inner && mir_type_has_impure_destructor(mod, dty->inner))
                            HAVOC_ALL_GLOBALS(in->line, in->col);
                        if (!fallible_cp && dst && src && !unverified_dtor)
                            cand_proved[flat_i] = 1;
                    }
                    if (in->has_dst_path && in->dst_path.proj_count == 0 && in->dst_path.root_local < lc) {
                        uint32_t dl = in->dst_path.root_local;
                        SymVal dsv = state[dl];
                        if (has_src_meta && src_arr && dsv.has_mut_frame && dsv.mut_frame_sa < sa_count &&
                            dst && src && dx_sorts_equal(src_esort, sarrs[dsv.mut_frame_sa].elem_sort)) {
                            const ScalarArr *sa = &sarrs[dsv.mut_frame_sa];
                            const char *f_lo = dsv.mut_frame_lo;
                            const char *f_hi = fmt_arena(arena, "(bvadd %s %s)", f_lo, dsv.mut_frame_len);
                            const char *f_ne = fmt_arena(arena, "(and (= %s %s) (bvuge %s %s))", dst, src, f_hi, f_lo);
                            const char *sb = src_base ? src_base : "(_ bv0 64)";
                            if (sa->is_smt_arr && dsv.mut_frame_arr_sym) {
                                char *na = fmt_arena(arena, "_scw%u", sym_seq++);
                                fprintf(df, "(declare-const %s ", na);
                                emit_smt_arr_sort(df, sa->elem_sort);
                                fputs(")\n", df);
                                qavec_push(&qassums, (QuantAssum){
                                    .is_prefix_arr = 1, .pc_sym = pc_sym,
                                    .dst_exit_sym = na,
                                    .dst_entry_sym = dsv.mut_frame_arr_sym,
                                    .lo_sym = f_lo, .hi_excl_sym = f_hi,
                                    .non_empty_sym = f_ne,
                                    .is_copy = 1,
                                    .src_entry_sym = src_arr,
                                    .src_base_off = sb,
                                    .dst_base_off = f_lo,
                                    .elem_sort = sa->elem_sort
                                });
                                astate[sa->elem_off] = (SymVal){
                                    .sym = na, .sort = sa->elem_sort, .valid = 1, .is_smt_arr = 1
                                };
                                exact_slice_op_sa = dsv.mut_frame_sa;
                            } else if (!sa->is_smt_arr) {
                                for (uint64_t k = 0; k < sa->len; ++k) {
                                    if (!dsv.mut_frame_elems[k]) { astate[sa->elem_off + k].valid = 0; continue; }
                                    const char *sk = fmt_arena(arena, "(bvadd %s (bvsub (_ bv%llu 64) %s))",
                                                               sb, (unsigned long long)k, f_lo);
                                    char *ne = fmt_arena(arena, "_scwe%u", sym_seq++);
                                    fprintf(df, "(define-fun %s () ", ne);
                                    dx_emit_sort(df, sa->elem_sort);
                                    fprintf(df, " (ite (and %s (and (bvule %s (_ bv%llu 64)) (bvult (_ bv%llu 64) %s))) (select %s %s) %s))\n",
                                            f_ne, f_lo, (unsigned long long)k, (unsigned long long)k,
                                            f_hi, src_arr, sk, dsv.mut_frame_elems[k]);
                                    astate[sa->elem_off + k] = (SymVal){
                                        .sym = ne, .sort = sa->elem_sort, .valid = 1
                                    };
                                }
                                exact_slice_op_sa = dsv.mut_frame_sa;
                            }
                        }
                        state[dl].has_mut_frame = 0;
                    }
                    if (in->dst_local != MIR_NO_LOCAL) {
                        const MirType *sty = in->has_src_path ? mir_resolve_path_type(mod, fn, &in->src_path) : NULL;
                        if (check_no_abort && sty && sty->inner && mir_type_has_unverified_destructor(mod, fn, sty->inner))
                            PUSH_OB_EX(pc_sym, "false", in->line, in->col, "bounds", "destructor safety",
                                       "try_copy_from drops elements with unverified destructors under @no_abort",
                                       "mark the struct @destroy function @no_abort");
                        if (sty && sty->inner && mir_type_has_impure_destructor(mod, sty->inner))
                            HAVOC_ALL_GLOBALS(in->line, in->col);
                    }
                }
                break;

            case MIR_OP_RANGE_GUARD:
                if (check_no_abort) {
                    uint32_t src = in->src_path.root_local;
                    const char *test = src < lc && state[src].valid && !in->src_path.proj_count ? state[src].sym : "false";
                    if (in->int_imm & MIR_SLICE_UTF8) {
                        const char *length = known_slice_len(arena, fn, state, &in->src_path);
                        const char *index = slice_range_endpoint(arena, state, lc, &in->src2_path);
                        int array = in->src_path.proj_count ? -1 : find_scalar_arr(sarrs, sa_count, src);
                        const char *bytes = array >= 0 && sarrs[array].entry_len_sym &&
                            astate[sarrs[array].elem_off].valid ? astate[sarrs[array].elem_off].sym : NULL;
                        test = length && index ? sym_utf8_boundary(arena, bytes, index, length) : "false";
                    }
                    PUSH_OB_EX(pc_sym, test, in->line, in->col, "bounds", "valid iteration range",
                               "iteration range guard may trap under @no_abort", NULL);
                    if (strcmp(test, "false") != 0)
                        cand_proved[flat_i] = 1;
                }
                break;

            case MIR_OP_SLICE_COMPARE:
                if (in->dst_local < lc) {
                    SymVal res = { .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX };
                    int is_eq_kind = (in->int_imm != 0 || in->sub_op == MIR_CMP_EQ || in->sub_op == MIR_CMP_NE);
                    if (is_eq_kind && in->has_src_path && in->has_src2_path) {
                        const char *la = NULL, *lb = NULL, *ra = NULL, *rb = NULL;
                        DxSort ls = {0}, rs = {0};
                        uint32_t lsa = UINT32_MAX, rsa = UINT32_MAX;
                        const char *ll = known_slice_len(arena, fn, state, &in->src_path);
                        const char *rl = known_slice_len(arena, fn, state, &in->src2_path);
                        if (ll && rl &&
                            slice_meta_from_src(arena, df, &sym_seq, fn, state, sarrs, sa_count, astate,
                                                &in->src_path, &la, &ls, &lb, &lsa) &&
                            slice_meta_from_src(arena, df, &sym_seq, fn, state, sarrs, sa_count, astate,
                                                &in->src2_path, &ra, &rs, &rb, &rsa) &&
                            dx_sorts_equal(ls, rs) && ls.kind != DX_SORT_FLOAT) {
                            char *csym = fmt_arena(arena, "_sceq%u", sym_seq++);
                            fprintf(df, "(declare-const %s Bool)\n", csym);
                            int is_ne = (in->int_imm == 0 && in->sub_op == MIR_CMP_NE);
                            const char *eq_true = is_ne ? fmt_arena(arena, "(not %s)", csym) : csym;
                            const char *ep = fmt_arena(arena, "(and %s %s)", pc_sym, eq_true);
                            fprintf(df, "(assert (=> %s (= %s %s)))\n", ep, ll, rl);
                            qavec_push(&qassums, (QuantAssum){
                                .is_eq_arr = 1, .pc_sym = ep,
                                .src_entry_sym = la, .src_base_off = lb ? lb : "(_ bv0 64)",
                                .dst_entry_sym = ra, .dst_base_off = rb ? rb : "(_ bv0 64)",
                                .hi_excl_sym = ll, .elem_sort = ls
                            });
                            res = (SymVal){ .sym = csym, .sort = (DxSort){ .kind = DX_SORT_BOOL }, .valid = 1,
                                            .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX };
                        }
                    }
                    state[in->dst_local] = res;
                }
                break;

            case MIR_OP_SLICE_QUERY:
                if (in->dst_local < lc) {
                    SymVal res = { .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX };
                    const char *arr = NULL, *base = NULL;
                    DxSort es = {0};
                    uint32_t sa_i = UINT32_MAX;
                    const char *slen = in->has_src_path ? known_slice_len(arena, fn, state, &in->src_path) : NULL;
                    if (slen && in->has_src2_path && !in->src2_path.proj_count &&
                        in->src2_path.root_local < lc && state[in->src2_path.root_local].valid &&
                        slice_meta_from_src(arena, df, &sym_seq, fn, state, sarrs, sa_count, astate,
                                            &in->src_path, &arr, &es, &base, &sa_i) &&
                        (es.kind == DX_SORT_BV || es.kind == DX_SORT_BOOL)) {
                        const char *needle = coerce_sym_bv(arena, state[in->src2_path.root_local], es);
                        const char *b0 = base ? base : "(_ bv0 64)";
                        if (needle) {
                            if (in->int_imm == MIR_SLICE_CONTAINS) {
                                char *csym = fmt_arena(arena, "_scn%u", sym_seq++);
                                char *wsym = fmt_arena(arena, "_sqw%u", sym_seq++);
                                fprintf(df, "(declare-const %s Bool)\n", csym);
                                fprintf(df, "(declare-const %s (_ BitVec 64))\n", wsym);
                                fprintf(df, "(assert (=> (and %s %s) (and (bvult %s %s) (= (select %s (bvadd %s %s)) %s))))\n",
                                        pc_sym, csym, wsym, slen, arr, b0, wsym, needle);
                                qavec_push(&qassums, (QuantAssum){
                                    .is_ne_needle = 1,
                                    .pc_sym = fmt_arena(arena, "(and %s (not %s))", pc_sym, csym),
                                    .src_entry_sym = arr, .src_base_off = b0,
                                    .hi_excl_sym = slen, .val_sym = needle, .elem_sort = es
                                });
                                strvec_push_unique(&idx_terms, wsym);
                                res = (SymVal){ .sym = csym, .sort = (DxSort){ .kind = DX_SORT_BOOL }, .valid = 1,
                                                .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX };
                            } else if (in->int_imm == MIR_SLICE_FIND) {
                                char *tsym = fmt_arena(arena, "_sfnd%u", sym_seq++);
                                char *isym = fmt_arena(arena, "_sfi%u", sym_seq++);
                                fprintf(df, "(declare-const %s (_ BitVec 64))\n", tsym);
                                fprintf(df, "(declare-const %s (_ BitVec 64))\n", isym);
                                fprintf(df, "(assert (=> %s (or (= %s (_ bv0 64)) (= %s (_ bv1 64)))))\n",
                                        pc_sym, tsym, tsym);
                                fprintf(df, "(assert (=> (and %s (= %s (_ bv1 64))) (and (bvult %s %s) (= (select %s (bvadd %s %s)) %s))))\n",
                                        pc_sym, tsym, isym, slen, arr, b0, isym, needle);
                                qavec_push(&qassums, (QuantAssum){
                                    .is_ne_needle = 1,
                                    .pc_sym = fmt_arena(arena, "(and %s (= %s (_ bv0 64)))", pc_sym, tsym),
                                    .src_entry_sym = arr, .src_base_off = b0,
                                    .hi_excl_sym = slen, .val_sym = needle, .elem_sort = es
                                });
                                strvec_push_unique(&idx_terms, isym);
                                res = (SymVal){ .sym = tsym, .sort = slice_len_sort, .valid = 1,
                                                .is_checked_view = 1, .checked_opt_i64 = isym,
                                                .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX };
                            } else if (in->int_imm == MIR_SLICE_COUNT_MATCHES) {
                                char *cnts = fmt_arena(arena, "_scnt%u", sym_seq++);
                                fprintf(df, "(declare-const %s (_ BitVec 64))\n", cnts);
                                fprintf(df, "(assert (=> %s (bvule %s %s)))\n", pc_sym, cnts, slen);
                                /* Permutation invariance: sorting preserves count(needle) across whole-slice sort chains. */
                                const char *cur_a = arr;
                                for (uint32_t depth = 0; depth < 16 && cur_a; ++depth) {
                                    for (uint32_t si = 0; si < sc_cnt; ++si) {
                                        if (sc_snaps[si].arr_sym && !strcmp(sc_snaps[si].arr_sym, cur_a) &&
                                            sc_snaps[si].len_sym && !strcmp(sc_snaps[si].len_sym, slen) &&
                                            sc_snaps[si].needle_sym && !strcmp(sc_snaps[si].needle_sym, needle)) {
                                            fprintf(df, "(assert (=> (and %s %s) (= %s %s)))\n",
                                                    pc_sym, sc_snaps[si].pc_sym, cnts, sc_snaps[si].cnt_sym);
                                        }
                                    }
                                    const char *prev_a = NULL;
                                    for (uint32_t pi = 0; pi < sp_cnt; ++pi) {
                                        const SortPermEdge *pe = &sp_edges[pi];
                                        if (pe->next_arr && !strcmp(pe->next_arr, cur_a) &&
                                            pe->prev_arr && pe->lo_sym && pe->hi_sym &&
                                            !strcmp(pe->lo_sym, b0) &&
                                            (!strcmp(pe->hi_sym, slen) ||
                                             !strcmp(pe->hi_sym, fmt_arena(arena, "(bvadd %s %s)", b0, slen)))) {
                                            prev_a = pe->prev_arr;
                                            break;
                                        }
                                    }
                                    cur_a = prev_a;
                                }
                                if (sc_cnt == sc_cap) {
                                    sc_cap = sc_cap ? sc_cap * 2u : 8u;
                                    SortCountSnap *nsn = arena_alloc(arena, sizeof(*nsn) * sc_cap);
                                    if (sc_cnt) memcpy(nsn, sc_snaps, sizeof(*nsn) * sc_cnt);
                                    sc_snaps = nsn;
                                }
                                sc_snaps[sc_cnt++] = (SortCountSnap){
                                    .arr_sym = arr, .len_sym = slen, .needle_sym = needle,
                                    .cnt_sym = cnts, .pc_sym = pc_sym
                                };
                                qavec_push(&qassums, (QuantAssum){
                                    .is_ne_needle = 1,
                                    .pc_sym = fmt_arena(arena, "(and %s (= %s (_ bv0 64)))", pc_sym, cnts),
                                    .src_entry_sym = arr, .src_base_off = b0,
                                    .hi_excl_sym = slen, .val_sym = needle, .elem_sort = es
                                });
                                res = (SymVal){ .sym = cnts, .sort = slice_len_sort, .valid = 1,
                                                .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX };
                            }
                        }
                    }
                    state[in->dst_local] = res;
                }
                break;

            case MIR_OP_VEC_EDIT: {
                unsigned kind = (unsigned)in->int_imm & MIR_VEC_EDIT_KIND_MASK;
                unsigned flags = (unsigned)in->int_imm >> MIR_VEC_EDIT_RANGE_SHIFT;
                int fallible = (in->dst_local != MIR_NO_LOCAL);
                uint32_t vlid = (in->has_dst_path && !in->dst_path.proj_count && in->dst_path.root_local < lc)
                    ? in->dst_path.root_local : MIR_NO_LOCAL;
                const char *vlen = (vlid != MIR_NO_LOCAL) ? sym_vec_len(fn, state, &in->dst_path) : NULL;
                const char *vcap = (vlid != MIR_NO_LOCAL) ? sym_vec_cap(fn, state, &in->dst_path) : NULL;
                const char *bounds = "false";
                const char *new_len = NULL;
                const char *fits_cap = "false";
                const char *lo = NULL, *hi = NULL;
                const char *zero = "(_ bv0 64)";
                const char *added = NULL;
                if (kind == MIR_VEC_DRAIN) added = zero;
                else if (kind == MIR_VEC_INSERT) added = "(_ bv1 64)";
                else if (in->has_src_path) added = known_slice_len(arena, fn, state, &in->src_path);
                if (flags & MIR_SLICE_DYN_RANGE) {
                    const char *dlo = NULL, *dend = NULL, *dbounds = NULL, *dhstep = NULL, *drem = NULL;
                    if (vlen && added && in->arg_count == 1 &&
                        sym_resolve_dyn_range(arena, tfields, tf_count, fstate, &in->args[0].path,
                                              vlen, 0, kind == MIR_VEC_DRAIN ? 2 : 1,
                                              &dlo, &dend, &dbounds, &dhstep, &drem)) {
                        lo = dlo;
                        hi = dend;
                        bounds = dbounds;
                        const char *rem = (kind == MIR_VEC_DRAIN && drem)
                            ? fmt_arena(arena, "(bvsub %s %s)", vlen, drem)
                            : fmt_arena(arena, "(bvsub %s (bvsub %s %s))", vlen, hi, lo);
                        new_len = (kind == MIR_VEC_DRAIN) ? rem : fmt_arena(arena, "(bvadd %s %s)", rem, added);
                        if (vcap)
                            fits_cap = fmt_arena(arena, "(and %s (bvule %s %s))", bounds, new_len, vcap);
                    }
                } else {
                    unsigned next_arg = 0;
                    lo = (flags & MIR_SLICE_START) && next_arg < in->arg_count
                        ? slice_range_endpoint(arena, state, lc, &in->args[next_arg++].path)
                        : (kind == MIR_VEC_EXTEND ? vlen : zero);
                    hi = (flags & MIR_SLICE_END) && next_arg < in->arg_count
                        ? slice_range_endpoint(arena, state, lc, &in->args[next_arg++].path)
                        : vlen;
                    const char *step_s = (flags & MIR_SLICE_STEP) && next_arg < in->arg_count
                        ? slice_range_endpoint(arena, state, lc, &in->args[next_arg++].path)
                        : NULL;
                    if (vlen && lo && hi && added && (!(flags & MIR_SLICE_STEP) || step_s)) {
                        const char *ok_parts = "true";
                        if (flags & MIR_SLICE_START_FROM_END) {
                            ok_parts = fmt_arena(arena, "(and %s (bvule %s %s))", ok_parts, lo, vlen);
                            lo = fmt_arena(arena, "(bvsub %s %s)", vlen, lo);
                        }
                        if (flags & MIR_SLICE_END_FROM_END) {
                            ok_parts = fmt_arena(arena, "(and %s (bvule %s %s))", ok_parts, hi, vlen);
                            hi = fmt_arena(arena, "(bvsub %s %s)", vlen, hi);
                        }
                        if (kind == MIR_VEC_INSERT) hi = lo;
                        if (flags & MIR_SLICE_COUNT) {
                            ok_parts = fmt_arena(arena, "(and %s (bvule %s %s) (bvule %s (bvsub %s %s)))",
                                                 ok_parts, lo, vlen, hi, vlen, lo);
                            hi = fmt_arena(arena, "(bvadd %s %s)", lo, hi);
                        } else if ((flags & (MIR_SLICE_INCLUSIVE | MIR_SLICE_END)) ==
                                   (MIR_SLICE_INCLUSIVE | MIR_SLICE_END)) {
                            ok_parts = fmt_arena(arena, "(and %s (bvult %s %s) (bvule %s %s))",
                                                 ok_parts, hi, vlen, lo, hi);
                            hi = fmt_arena(arena, "(bvadd %s (_ bv1 64))", hi);
                        }
                        const char *rem = NULL;
                        if (step_s) {
                            if (kind == MIR_VEC_DRAIN) {
                                const char *one = "(_ bv1 64)";
                                const char *step_nz = fmt_arena(arena, "(distinct %s %s)", step_s, zero);
                                const char *step_neg = fmt_arena(arena, "(bvslt %s %s)", step_s, zero);
                                const char *abs_step = fmt_arena(arena, "(ite %s (bvneg %s) %s)", step_neg, step_s, step_s);
                                const char *span = fmt_arena(arena, "(bvsub %s %s)", hi, lo);
                                const char *removed = fmt_arena(arena, "(ite (= %s %s) %s (bvadd %s (bvudiv (bvsub %s %s) %s)))",
                                                                lo, hi, zero, one, span, one, abs_step);
                                ok_parts = fmt_arena(arena, "(and %s %s)", ok_parts, step_nz);
                                rem = fmt_arena(arena, "(bvsub %s %s)", vlen, removed);
                            } else {
                                ok_parts = fmt_arena(arena, "(and %s (= %s (_ bv1 64)))", ok_parts, step_s);
                            }
                        }
                        bounds = fmt_arena(arena, "(and %s (bvule %s %s) (bvule %s %s))",
                                           ok_parts, lo, hi, hi, vlen);
                        if (!rem)
                            rem = fmt_arena(arena, "(bvsub %s (bvsub %s %s))", vlen, hi, lo);
                        new_len = fmt_arena(arena, "(bvadd %s %s)", rem, added);
                        if (vcap)
                            fits_cap = fmt_arena(arena, "(and %s (bvule %s %s))", bounds, new_len, vcap);
                    }
                }
                if (in->has_dst_path) {
                    const MirType *vty = mir_resolve_path_type(mod, fn, &in->dst_path);
                    int may_drop_elem = fallible ? (kind != MIR_VEC_EXTEND || in->has_src_path)
                                                 : (kind == MIR_VEC_DRAIN || kind == MIR_VEC_SPLICE);
                    if (check_no_abort && may_drop_elem && vty && vty->inner &&
                        mir_type_has_unverified_destructor(mod, fn, vty->inner)) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "bounds", "destructor safety",
                                   "vec edit drops elements with unverified destructors under @no_abort",
                                   "mark the struct @destroy function @no_abort");
                    }
                    if (may_drop_elem && vty && vty->inner && mir_type_has_impure_destructor(mod, vty->inner))
                        HAVOC_ALL_GLOBALS(in->line, in->col);
                }
#undef HAVOC_ALL_GLOBALS
                if (fallible) {
                    if (fn->assurance.is_strong_fault_rollback) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "rollback", "vec edit",
                                   "cannot verify rollback of vec edit under @strong_fault_rollback", NULL);
                    }
                    const char *ok_sym = NULL;
                    if (kind == MIR_VEC_DRAIN && vlen && lo && hi) {
                        ok_sym = bounds;
                    } else {
                        char *ov = fmt_arena(arena, "_ve%u", sym_seq++);
                        fprintf(df, "(declare-const %s Bool)\n", ov);
                        if (vlen && lo && hi && added) {
                            fprintf(df, "(assert (=> %s %s))\n", ov, bounds);
                            if (vcap)
                                fprintf(df, "(assert (=> %s (bvule %s (_ bv9223372036854775807 64))))\n", ov, new_len);
                        }
                        ok_sym = ov;
                    }
                    if (vlid != MIR_NO_LOCAL) {
                        if (vlen && new_len) {
                            const char *next_l = fmt_arena(arena, "(ite %s %s %s)", ok_sym, new_len, vlen);
                            const char *next_c = vcap;
                            if (kind != MIR_VEC_DRAIN && vcap) {
                                char *gc = fmt_arena(arena, "_vcg%u", sym_seq++);
                                fprintf(df, "(declare-const %s (_ BitVec 64))\n", gc);
                                fprintf(df, "(assert (bvuge %s %s))\n", gc, new_len);
                                next_c = fmt_arena(arena, "(ite %s (ite (bvugt %s %s) %s %s) %s)",
                                                   ok_sym, new_len, vcap, gc, vcap, vcap);
                            }
                            state[vlid].has_vec_meta = (next_c != NULL);
                            state[vlid].vec_len = next_l;
                            state[vlid].vec_cap = next_c;
                            if (state[vlid].has_vec_arr && state[vlid].vec_arr_sym &&
                                lo && hi && added && !(flags & MIR_SLICE_STEP)) {
                                const char *ins_v = NULL, *s_arr = NULL, *s_base = NULL;
                                DxSort s_es = {0}; uint32_t s_sa = UINT32_MAX;
                                int ve_ok = (kind == MIR_VEC_DRAIN);
                                if (kind == MIR_VEC_INSERT && in->has_src_path && !in->src_path.proj_count &&
                                    in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                                    ins_v = coerce_sym_bv(arena, state[in->src_path.root_local], state[vlid].vec_elem_sort);
                                    ve_ok = (ins_v != NULL);
                                } else if ((kind == MIR_VEC_EXTEND || kind == MIR_VEC_SPLICE) && in->has_src_path) {
                                    if (slice_meta_from_src(arena, df, &sym_seq, fn, state, sarrs, sa_count, astate,
                                                            &in->src_path, &s_arr, &s_es, &s_base, &s_sa) &&
                                        dx_sorts_equal(s_es, state[vlid].vec_elem_sort))
                                        ve_ok = 1;
                                }
                                (void)s_sa;
                                if (ve_ok) {
                                    char *na = fmt_arena(arena, "_vae%u", sym_seq++);
                                    fprintf(df, "(declare-const %s ", na);
                                    emit_smt_arr_sort(df, state[vlid].vec_elem_sort);
                                    fputs(")\n", df);
                                    qavec_push(&qassums, (QuantAssum){
                                        .is_vec_edit = 1,
                                        .pc_sym = fmt_arena(arena, "(and %s %s)", pc_sym, ok_sym),
                                        .dst_exit_sym = na,
                                        .dst_entry_sym = state[vlid].vec_arr_sym,
                                        .lo_sym = lo, .hi_excl_sym = hi,
                                        .ve_added_sym = added, .ve_new_len_sym = new_len,
                                        .ve_insert_val = ins_v,
                                        .src_entry_sym = s_arr, .src_base_off = s_base,
                                        .elem_sort = state[vlid].vec_elem_sort
                                    });
                                    char *ma = fmt_arena(arena, "_vam%u", sym_seq++);
                                    fprintf(df, "(define-fun %s () ", ma);
                                    emit_smt_arr_sort(df, state[vlid].vec_elem_sort);
                                    fprintf(df, " (ite %s %s %s))\n", ok_sym, na, state[vlid].vec_arr_sym);
                                    state[vlid].vec_arr_sym = ma;
                                } else {
                                    state[vlid].has_vec_arr = 0;
                                    state[vlid].vec_arr_sym = NULL;
                                }
                            } else {
                                state[vlid].has_vec_arr = 0;
                                state[vlid].vec_arr_sym = NULL;
                            }
                        } else {
                            state[vlid].has_vec_meta = 0;
                            state[vlid].vec_len = NULL;
                            state[vlid].vec_cap = NULL;
                            state[vlid].has_vec_arr = 0;
                            state[vlid].vec_arr_sym = NULL;
                        }
                        state[vlid].valid = 0;
                    }
                    if (in->dst_local < lc) {
                        state[in->dst_local] = (SymVal){
                            .sym = fmt_arena(arena, "(ite %s (_ bv1 64) (_ bv0 64))", ok_sym),
                            .sort = slice_len_sort, .valid = 1, .is_checked_view = 1,
                            .checked_opt_i64 = new_len,
                            .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                        };
                    }
                } else {
                    if (fn->assurance.is_strong_fault_rollback) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "rollback", "vec edit",
                                   "cannot verify rollback of vec edit under @strong_fault_rollback", NULL);
                    } else if (check_no_abort) {
                        const MirType *vty = in->has_dst_path ? mir_resolve_path_type(mod, fn, &in->dst_path) : NULL;
                        int dtor_bad = (kind == MIR_VEC_DRAIN || kind == MIR_VEC_SPLICE) && vty && vty->inner &&
                                       mir_type_has_unverified_destructor(mod, fn, vty->inner);
                        if (kind == MIR_VEC_DRAIN) {
                            PUSH_OB_EX(pc_sym, bounds, in->line, in->col, "bounds", "valid drain range",
                                       "vec drain range may trap under @no_abort",
                                       "prove 0 <= lo <= hi <= vec_len(v) or use try_drain");
                            if (!dtor_bad && strcmp(bounds, "false") != 0 && !(flags & MIR_SLICE_DYN_RANGE))
                                cand_proved[flat_i] = 1;
                        } else {
                            PUSH_OB_EX(pc_sym, fits_cap, in->line, in->col, "bounds", "vec edit within bounds and capacity",
                                       "vec edit may trap or reallocate under @no_abort",
                                       "prove bounds and new_len <= vec_capacity(v) via vec_try_reserve, or use try_splice/try_insert/try_extend");
                            if (!dtor_bad && strcmp(fits_cap, "false") != 0 && !(flags & MIR_SLICE_DYN_RANGE))
                                cand_proved[flat_i] = 1;
                        }
                    }
                    if (vlid != MIR_NO_LOCAL) {
                        if (vlen && new_len && vcap) {
                            state[vlid].has_vec_meta = 1;
                            state[vlid].vec_len = new_len;
                            state[vlid].vec_cap = vcap;
                            if (state[vlid].has_vec_arr && state[vlid].vec_arr_sym &&
                                lo && hi && added && !(flags & MIR_SLICE_STEP)) {
                                const char *ins_v = NULL, *s_arr = NULL, *s_base = NULL;
                                DxSort s_es = {0}; uint32_t s_sa = UINT32_MAX;
                                int ve_ok = (kind == MIR_VEC_DRAIN);
                                if (kind == MIR_VEC_INSERT && in->has_src_path && !in->src_path.proj_count &&
                                    in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                                    ins_v = coerce_sym_bv(arena, state[in->src_path.root_local], state[vlid].vec_elem_sort);
                                    ve_ok = (ins_v != NULL);
                                } else if ((kind == MIR_VEC_EXTEND || kind == MIR_VEC_SPLICE) && in->has_src_path) {
                                    if (slice_meta_from_src(arena, df, &sym_seq, fn, state, sarrs, sa_count, astate,
                                                            &in->src_path, &s_arr, &s_es, &s_base, &s_sa) &&
                                        dx_sorts_equal(s_es, state[vlid].vec_elem_sort))
                                        ve_ok = 1;
                                }
                                (void)s_sa;
                                if (ve_ok) {
                                    char *na = fmt_arena(arena, "_vae%u", sym_seq++);
                                    fprintf(df, "(declare-const %s ", na);
                                    emit_smt_arr_sort(df, state[vlid].vec_elem_sort);
                                    fputs(")\n", df);
                                    qavec_push(&qassums, (QuantAssum){
                                        .is_vec_edit = 1, .pc_sym = pc_sym,
                                        .dst_exit_sym = na,
                                        .dst_entry_sym = state[vlid].vec_arr_sym,
                                        .lo_sym = lo, .hi_excl_sym = hi,
                                        .ve_added_sym = added, .ve_new_len_sym = new_len,
                                        .ve_insert_val = ins_v,
                                        .src_entry_sym = s_arr, .src_base_off = s_base,
                                        .elem_sort = state[vlid].vec_elem_sort
                                    });
                                    state[vlid].vec_arr_sym = na;
                                } else {
                                    state[vlid].has_vec_arr = 0;
                                    state[vlid].vec_arr_sym = NULL;
                                }
                            } else {
                                state[vlid].has_vec_arr = 0;
                                state[vlid].vec_arr_sym = NULL;
                            }
                        } else {
                            state[vlid].has_vec_meta = 0;
                            state[vlid].vec_len = NULL;
                            state[vlid].vec_cap = NULL;
                            state[vlid].has_vec_arr = 0;
                            state[vlid].vec_arr_sym = NULL;
                        }
                        state[vlid].valid = 0;
                    }
                }
                break;
            }

            case MIR_OP_VEC_PUSH: {
                uint32_t vlid = (in->has_dst_path && !in->dst_path.proj_count && in->dst_path.root_local < lc)
                    ? in->dst_path.root_local : MIR_NO_LOCAL;
                const char *vlen = (vlid != MIR_NO_LOCAL) ? sym_vec_len(fn, state, &in->dst_path) : NULL;
                const char *vcap = (vlid != MIR_NO_LOCAL) ? sym_vec_cap(fn, state, &in->dst_path) : NULL;
                int proved_no_grow = 0;
                if (check_no_abort && !fn->assurance.is_abort_on_oom) {
                    const char *room = (vlen && vcap) ? fmt_arena(arena, "(bvult %s %s)", vlen, vcap) : "false";
                    PUSH_OB_EX(pc_sym, room, in->line, in->col, "allocation", "vec_push",
                               "trapping `vec_push` may abort on capacity overflow or OOM under @no_abort/--verify-all",
                               "prove v.len < v.cap via `vec_try_reserve` or opt out with @abort_on_oom outside --strict-cert");
                    if (vlen && vcap) {
                        cand_proved[flat_i] = 1;
                        proved_no_grow = 1;
                    }
                }
                if (vlid != MIR_NO_LOCAL && vlen && vcap) {
                    const char *nlen = fmt_arena(arena, "(bvadd %s (_ bv1 64))", vlen);
                    const char *ncap = vcap;
                    if (!proved_no_grow) {
                        char *gc = fmt_arena(arena, "_vcg%u", sym_seq++);
                        fprintf(df, "(declare-const %s (_ BitVec 64))\n", gc);
                        fprintf(df, "(assert (bvuge %s %s))\n", gc, nlen);
                        ncap = fmt_arena(arena, "(ite (bvult %s %s) %s %s)", vlen, vcap, vcap, gc);
                    }
                    const char *narr = NULL;
                    if (state[vlid].has_vec_arr && state[vlid].vec_arr_sym &&
                        in->has_src_path && !in->src_path.proj_count &&
                        in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                        const char *vs = coerce_sym_bv(arena, state[in->src_path.root_local], state[vlid].vec_elem_sort);
                        if (vs) {
                            char *va = fmt_arena(arena, "_vap%u", sym_seq++);
                            fprintf(df, "(define-fun %s () ", va);
                            emit_smt_arr_sort(df, state[vlid].vec_elem_sort);
                            fprintf(df, " (store %s %s %s))\n", state[vlid].vec_arr_sym, vlen, vs);
                            narr = va;
                            strvec_push_unique(&idx_terms, vlen);
                        }
                    }
                    state[vlid].valid = 0;
                    state[vlid].has_vec_meta = 1;
                    state[vlid].vec_len = nlen;
                    state[vlid].vec_cap = ncap;
                    if (narr) {
                        state[vlid].vec_arr_sym = narr;
                    } else {
                        state[vlid].has_vec_arr = 0;
                        state[vlid].vec_arr_sym = NULL;
                    }
                } else if (in->has_dst_path && in->dst_path.root_local < lc) {
                    uint32_t dl = in->dst_path.root_local;
                    state[dl].valid = 0;
                    state[dl].has_vec_meta = 0;
                    state[dl].vec_len = NULL;
                    state[dl].vec_cap = NULL;
                    state[dl].has_vec_arr = 0;
                    state[dl].vec_arr_sym = NULL;
                }
                break;
            }

            case MIR_OP_ALLOC: {
                int is_try = in->callee_name &&
                    (!strcmp(in->callee_name, "try_own") || !strcmp(in->callee_name, "try_heap"));
                const MirType *dmt = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                                         ? fn->locals[in->dst_local].type : NULL;
                int is_rc = dmt && (dmt->kind == MIR_TY_SHARED || dmt->kind == MIR_TY_ATOMIC_SHARED);
                if (check_no_abort && !fn->assurance.is_abort_on_oom && (!is_try || is_rc)) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "allocation",
                               in->callee_name ? in->callee_name : "alloc",
                               "trapping `own(n)` / `heap(n)` / `shared` allocation may abort on OOM under @no_abort/--verify-all",
                               "use `try_own(n)` / `try_heap(n)` returning null on OOM or opt out with @abort_on_oom outside --strict-cert");
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    state[in->dst_local].valid = 0;
                break;
            }

            case MIR_OP_VEC_RESERVE:
                if ((check_no_abort && !fn->assurance.is_abort_on_oom && in->dst_local == MIR_NO_LOCAL) ||
                    fn->assurance.is_strong_fault_rollback) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "allocation", "vec reserve",
                               "cannot verify trapping allocation or rollback of vec capacity",
                               "use `bool ok = vec_try_reserve(v, n);` outside @strong_fault_rollback");
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    char *vr = fmt_arena(arena, "_vr%u", sym_seq++);
                    fprintf(df, "(declare-const %s Bool)\n", vr);
                    state[in->dst_local] = (SymVal){
                        .sym = vr, .sort = { .kind = DX_SORT_BOOL }, .valid = 1,
                        .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX
                    };
                    if (in->has_dst_path && !in->dst_path.proj_count && in->dst_path.root_local < lc) {
                        uint32_t vlid = in->dst_path.root_local;
                        const char *vlen = sym_vec_len(fn, state, &in->dst_path);
                        const char *vcap = sym_vec_cap(fn, state, &in->dst_path);
                        const char *req = in->has_src_path ? slice_range_endpoint(arena, state, lc, &in->src_path) : NULL;
                        if (vlen && vcap && req) {
                            state[vlid].has_vec_meta = 1;
                            state[vlid].vec_len = vlen;
                            state[vlid].vec_cap = fmt_arena(arena, "(ite %s (ite (bvugt %s %s) %s %s) %s)",
                                                            vr, req, vcap, req, vcap, vcap);
                        } else {
                            state[vlid].has_vec_meta = 0;
                            state[vlid].vec_len = NULL;
                            state[vlid].vec_cap = NULL;
                            state[vlid].has_vec_arr = 0;
                            state[vlid].vec_arr_sym = NULL;
                        }
                    }
                } else if (in->has_dst_path && !in->dst_path.proj_count && in->dst_path.root_local < lc) {
                    uint32_t vlid = in->dst_path.root_local;
                    const char *vlen = sym_vec_len(fn, state, &in->dst_path);
                    const char *vcap = sym_vec_cap(fn, state, &in->dst_path);
                    const char *req = in->has_src_path ? slice_range_endpoint(arena, state, lc, &in->src_path) : NULL;
                    if (vlen && vcap && req) {
                        state[vlid].has_vec_meta = 1;
                        state[vlid].vec_len = vlen;
                        state[vlid].vec_cap = fmt_arena(arena, "(ite (bvugt %s %s) %s %s)",
                                                        req, vcap, req, vcap);
                    } else {
                        state[vlid].has_vec_meta = 0;
                        state[vlid].vec_len = NULL;
                        state[vlid].vec_cap = NULL;
                        state[vlid].has_vec_arr = 0;
                        state[vlid].vec_arr_sym = NULL;
                    }
                }
                break;

            case MIR_OP_FIELD_MOVE:
                if (in->has_src_path && in->src_path.root_local < lc) {
                    uint32_t rl = in->src_path.root_local;
                    if (fn->locals[rl].is_global || mir_type_has_inv(mod, fn->locals[rl].type)) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "invariant", "field move",
                                   fmt_arena(arena,
                                             "partial field move on %s '%s' is not yet modeled under verified contracts (fail-closed)",
                                             fn->locals[rl].is_global ? "global" : "@inv struct",
                                             fn->locals[rl].name ? fn->locals[rl].name : "?"),
                                   "move or copy the whole value or avoid moving fields out of global/@inv values");
                    }
                    state[rl].valid = 0;
                    for (uint32_t fi = 0; fi < tf_count; ++fi)
                        if (tfields[fi].local_id == rl) fstate[fi].valid = 0;
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    state[in->dst_local].valid = 0;
                    mut_loan[in->dst_local] = 0;
                }
                break;

            case MIR_OP_LOAN_READ:
            case MIR_OP_SUBVIEW: {
                int is_mut_subview = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
                                      in->op == MIR_OP_SUBVIEW &&
                                      fn->locals[in->dst_local].type &&
                                      fn->locals[in->dst_local].type->access == MIR_ORIGIN_MUT);
                if (!is_mut_subview) {
                    if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                        const char *len = in->has_src_path &&
                            fn->locals[in->dst_local].type->kind == MIR_TY_VIEW_SLICE
                            ? known_slice_len(arena, fn, state, &in->src_path) : NULL;
                        state[in->dst_local] = (SymVal){ .sym = len, .sort = slice_len_sort,
                            .valid = len != NULL, .is_slice_len = 1 };
                        mut_loan[in->dst_local] = 0;
                    }
                    break;
                }
                /* Fall through semantically to mutable loan handling! */
            }
            /* fallthrough */
            case MIR_OP_LOAN_MUT: {
                const char *mlen = NULL;
                if (in->has_src_path &&
                    in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
                    fn->locals[in->dst_local].type &&
                    fn->locals[in->dst_local].type->kind == MIR_TY_VIEW_SLICE) {
                    mlen = known_slice_len(arena, fn, state, &in->src_path);
                }
                if (!in->has_src_path || in->src_path.root_local >= lc) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "invariant", "with (mut ...) origin",
                               "mutable borrow has missing or unresolved origin (fail-closed)",
                               "borrow a named local directly without unresolved aliasing");
                    for (uint32_t li = 0; li < lc; ++li) state[li].valid = 0;
                    for (uint32_t fi = 0; fi < tf_count; ++fi) fstate[fi].valid = 0;
                    invalidate_slice_src(state, lc, astate, sarrs, sa_count, UINT32_MAX);
                } else {
                    uint32_t rl = in->src_path.root_local;
                    if (fn->locals[rl].is_global || mir_type_has_inv(mod, fn->locals[rl].type) || mut_loan[rl]) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "invariant", "with (mut ...) alias",
                                   fmt_arena(arena,
                                             "mutable borrow projection (`with (mut ...)`) on %s '%s' is not yet modeled under verified contracts (fail-closed)",
                                             mut_loan[rl] ? "nested mutable loan" :
                                             fn->locals[rl].is_global ? "global" : "@inv struct",
                                             fn->locals[rl].name ? fn->locals[rl].name : "?"),
                                   "mutate the value directly or via a helper taking `mut` until Phase 2.3 open/closed invariants land");
                    }
                    state[rl].valid = 0;
                    for (uint32_t fi = 0; fi < tf_count; ++fi)
                        if (tfields[fi].local_id == rl) fstate[fi].valid = 0;
                    /* A mutable view may write any element: forget array contents & derived snapshots too. */
                    invalidate_mut_origin(state, lc, astate, sarrs, sa_count, rl);
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    state[in->dst_local] = (SymVal){
                        .sym = mlen, .sort = slice_len_sort,
                        .valid = mlen != NULL, .is_slice_len = (mlen != NULL),
                        .slice_src_sa = UINT32_MAX, .checked_view_src_sa = UINT32_MAX,
                        .mut_frame_sa = UINT32_MAX
                    };
                    mut_loan[in->dst_local] = 1;
                    for (uint32_t fi = 0; fi < tf_count; ++fi)
                        if (tfields[fi].local_id == in->dst_local) fstate[fi].valid = 0;
                }
                break;
            }

            case MIR_OP_MUT_PAIR:
                if (!in->has_src_path || in->src_path.root_local >= lc) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "invariant", "arr.pair origin",
                               "arr.pair(i, j) has missing or unresolved origin (fail-closed)",
                               "invoke arr.pair on a concrete local/parameter array");
                    for (uint32_t li = 0; li < lc; ++li) state[li].valid = 0;
                    for (uint32_t fi = 0; fi < tf_count; ++fi) fstate[fi].valid = 0;
                    invalidate_slice_src(state, lc, astate, sarrs, sa_count, UINT32_MAX);
                } else {
                    uint32_t rl = in->src_path.root_local;
                    if (fn->locals[rl].is_global || mir_type_has_inv(mod, fn->locals[rl].type) || mut_loan[rl]) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "invariant", "arr.pair alias",
                                   "arr.pair(i, j) on global, @inv array, or nested mutable loan is not yet modeled (fail-closed)",
                                   "use a plain local/parameter array without @inv until Phase 2.3");
                    }
                    state[rl].valid = 0;
                    for (uint32_t fi = 0; fi < tf_count; ++fi)
                        if (tfields[fi].local_id == rl) fstate[fi].valid = 0;
                    invalidate_mut_origin(state, lc, astate, sarrs, sa_count, rl);
                }
                if (check_no_abort && in->has_src2_path) {
                    MirPath jp = mir_path_local((uint32_t)in->int_imm);
                    SymVal iv = in->src2_path.root_local < lc ? state[in->src2_path.root_local] : (SymVal){0};
                    SymVal jv = jp.root_local < lc ? state[jp.root_local] : (SymVal){0};
                    if (!iv.valid || !jv.valid) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "disjoint_pair", "i != j",
                                   "arr.pair(i, j) indices are unmodeled; cannot prove i != j under @no_abort",
                                   "add `@requires(i != j)` before calling `arr.pair(i, j)`");
                    } else {
                        const char *js = coerce_sym_bv(arena, jv, iv.sort);
                        if (!js) {
                            PUSH_OB_EX(pc_sym, "false", in->line, in->col, "disjoint_pair", "i != j",
                                       "arr.pair(i, j) index sort mismatch under @no_abort",
                                       "use matching integer types for both pair indices");
                        } else {
                            PUSH_OB_EX(pc_sym, fmt_arena(arena, "(distinct %s %s)", iv.sym, js),
                                       in->line, in->col, "disjoint_pair", "i != j",
                                       "arr.pair(i, j) may alias (must prove i != j under @no_abort)",
                                       "add `@requires(i != j)` or guard with `if (i != j)`");
                            if (proj_idx_cnt == 0 || all_idx_proved)
                                cand_proved[flat_i] = 1;
                        }
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    state[in->dst_local].valid = 0;
                    mut_loan[in->dst_local] = 1;
                }
                break;

            case MIR_OP_INTRINSIC:
                if (check_no_abort && in->callee_name &&
                    (!strcmp(in->callee_name, "min") || !strcmp(in->callee_name, "max")) &&
                    in->arg_count >= 1) {
                    const char *slen = known_slice_len(arena, fn, state, &in->args[0].path);
                    const char *non_empty = slen ? fmt_arena(arena, "(bvugt %s (_ bv0 64))", slen) : "false";
                    PUSH_OB_EX(pc_sym, non_empty, in->line, in->col, "bounds", "non-empty slice for min/max",
                               "min/max on a possibly empty slice may trap under @no_abort",
                               "guard with `if (s.len > 0)` or require `s.len > 0`");
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (contract_val_sort(fn->locals[in->dst_local].type, &ds) &&
                        (ds.kind == DX_SORT_BV || ds.kind == DX_SORT_BOOL || ds.kind == DX_SORT_FLOAT)) {
                        char *un = fmt_arena(arena, "_u%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", un);
                        dx_emit_sort(df, ds);
                        fputs(")\n", df);
                        state[in->dst_local] = (SymVal){ .sym = un, .sort = ds, .valid = 1 };
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                }
                break;

            default:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (contract_val_sort(fn->locals[in->dst_local].type, &ds) &&
                        (ds.kind == DX_SORT_BV || ds.kind == DX_SORT_BOOL || ds.kind == DX_SORT_FLOAT)) {
                        char *un = fmt_arena(arena, "_u%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", un);
                        dx_emit_sort(df, ds);
                        fputs(")\n", df);
                        state[in->dst_local] = (SymVal){ .sym = un, .sort = ds, .valid = 1 };
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                }
                break;
            }
            /* A write through a view may change tracked elements of its backing array.
             * Direct element stores on an exclusive `mut []T` param were already modeled via (store ...);
             * invalidate only derived sub-slice snapshots on that parameter. */
            if ((sa_elems || tf_count || lc) && inst_may_write_borrowed_range(mod, fn, in)) {
                int exact_mut_param_store = 0;
                int exact_mut_call = 0;
                if (in->op == MIR_OP_CALL && in->callee_name) {
                    const MirFunc *ec = mir_find_func(mod, in->callee_name);
                    int ret_mut_v = ec && ec->ret_type &&
                        ((ec->ret_type->kind == MIR_TY_VIEW_REF || ec->ret_type->kind == MIR_TY_VIEW_SLICE ||
                          ec->ret_type->kind == MIR_TY_STRIDE) && ec->ret_type->access == MIR_ORIGIN_MUT);
                    if (!ret_mut_v && ec && ec->ret_type && ec->ret_type->kind == MIR_TY_OPTION &&
                        ec->ret_type->inner && ec->ret_type->inner->access == MIR_ORIGIN_MUT &&
                        (ec->ret_type->inner->kind == MIR_TY_VIEW_REF ||
                         ec->ret_type->inner->kind == MIR_TY_VIEW_SLICE ||
                         ec->ret_type->inner->kind == MIR_TY_STRIDE))
                        ret_mut_v = 1;
                    if (!ret_mut_v && ec && ec->ret_type && ec->ret_type->kind == MIR_TY_RESULT &&
                        ec->ret_type->inner && ec->ret_type->inner->access == MIR_ORIGIN_MUT &&
                        (ec->ret_type->inner->kind == MIR_TY_VIEW_REF ||
                         ec->ret_type->inner->kind == MIR_TY_VIEW_SLICE ||
                         ec->ret_type->inner->kind == MIR_TY_STRIDE))
                        ret_mut_v = 1;
                    if (ec && !ec->is_extern && !ret_mut_v) {
                        exact_mut_call = 1;
                        for (uint32_t ai = 0; ai < in->arg_count && exact_mut_call; ++ai) {
                            const MirType *aty = mir_resolve_path_type(mod, fn, &in->args[ai].path);
                            int is_mv = aty &&
                                (aty->kind == MIR_TY_VIEW_SLICE || aty->kind == MIR_TY_STRIDE ||
                                 aty->kind == MIR_TY_VIEW_REF) &&
                                aty->access == MIR_ORIGIN_MUT;
                            int is_ma = (in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT) ||
                                        is_mv ||
                                        (ai < ec->param_count &&
                                         (ec->params[ai].mode == MIR_MODE_MUT || ec->params[ai].mode == MIR_MODE_OUT));
                            if (!is_ma) continue;
                            const MirPath *ap = &in->args[ai].path;
                            uint32_t rl = ap->root_local;
                            if (ap->proj_count != 0 || rl >= lc || mut_loan[rl] || fn->locals[rl].is_global) {
                                exact_mut_call = 0;
                                break;
                            }
                            if (state[rl].slice_arr_sym || state[rl].checked_view_arr_sym || state[rl].has_mut_frame) {
                                exact_mut_call = 0;
                                break;
                            }
                            const MirType *rty = fn->locals[rl].type;
                            int is_owned_or_mut_param =
                                (fn->locals[rl].is_param &&
                                 (fn->locals[rl].param_mode == MIR_MODE_MUT ||
                                  fn->locals[rl].param_mode == MIR_MODE_OUT ||
                                  (rty && (rty->kind == MIR_TY_VIEW_SLICE || rty->kind == MIR_TY_STRIDE) &&
                                   rty->access == MIR_ORIGIN_MUT))) ||
                                (rty && (rty->kind == MIR_TY_ARRAY || rty->kind == MIR_TY_VEC));
                            if (!is_owned_or_mut_param) {
                                exact_mut_call = 0;
                                break;
                            }
                            for (uint32_t aj = 0; aj < ai; ++aj) {
                                if (in->args[aj].path.root_local == rl) {
                                    exact_mut_call = 0;
                                    break;
                                }
                            }
                        }
                    }
                }
                if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                    in->has_dst_path && in->dst_path.proj_count == 1 &&
                    in->dst_path.projs[0].kind == MIR_PROJ_INDEX) {
                    int dsa = find_scalar_arr(sarrs, sa_count, in->dst_path.root_local);
                    if (dsa >= 0 && fn->locals[sarrs[dsa].local_id].is_param &&
                        fn->locals[sarrs[dsa].local_id].param_mode == MIR_MODE_MUT &&
                        !mut_loan[sarrs[dsa].local_id]) {
                        exact_mut_param_store = 1;
                        for (uint32_t li = 0; li < lc; ++li) {
                            if (state[li].slice_src_sa == (uint32_t)dsa) {
                                state[li].slice_arr_sym = NULL;
                                state[li].slice_base_off = NULL;
                                state[li].slice_src_sa = UINT32_MAX;
                            }
                            if (state[li].checked_view_src_sa == (uint32_t)dsa) {
                                state[li].checked_view_arr_sym = NULL;
                                state[li].checked_view_base_off = NULL;
                                state[li].checked_view_src_sa = UINT32_MAX;
                            }
                        }
                    }
                }
                if (exact_slice_op_sa != UINT32_MAX) {
                    for (uint32_t li = 0; li < lc; ++li) {
                        if (state[li].slice_src_sa == exact_slice_op_sa) {
                            state[li].slice_arr_sym = NULL;
                            state[li].slice_base_off = NULL;
                            state[li].slice_src_sa = UINT32_MAX;
                        }
                        if (state[li].checked_view_src_sa == exact_slice_op_sa) {
                            state[li].checked_view_arr_sym = NULL;
                            state[li].checked_view_base_off = NULL;
                            state[li].checked_view_src_sa = UINT32_MAX;
                        }
                        if (state[li].has_mut_frame && state[li].mut_frame_sa == exact_slice_op_sa) {
                            state[li].has_mut_frame = 0;
                            state[li].mut_frame_sa = UINT32_MAX;
                            state[li].mut_frame_arr_sym = NULL;
                            state[li].mut_frame_lo = NULL;
                            state[li].mut_frame_len = NULL;
                        }
                    }
                } else if (!exact_mut_param_store && !exact_mut_call) {
                    invalidate_slice_src(state, lc, astate, sarrs, sa_count, UINT32_MAX);
                    for (uint32_t fi = 0; fi < tf_count; ++fi)
                        if (tfields[fi].has_elem_idx) fstate[fi].valid = 0;
                }
            }
            /* Refinement type enforcement on every write to a refined local. */
            if (in->op != MIR_OP_NOP && in->op != MIR_OP_END_SCOPE && in->op != MIR_OP_DROP &&
                in->op != MIR_OP_LOAN_READ && in->op != MIR_OP_LOAN_MUT && in->op != MIR_OP_END_LOAN &&
                in->op != MIR_OP_ASSERT) {
                uint32_t rdst = MIR_NO_LOCAL;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) rdst = in->dst_local;
                else if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                         in->has_dst_path && in->dst_path.proj_count == 0 && in->dst_path.root_local < lc)
                    rdst = in->dst_path.root_local;
                if (rdst != MIR_NO_LOCAL && fn->locals[rdst].refinement_name) {
                    emit_refinement_cond(arena, mod, fn->locals[rdst].refinement_name, state[rdst],
                                         df, &obs, &ob_cnt, &ob_cap, pc_sym, 0,
                                         in->line, in->col, "assignment/init", err_buf, err_cap);
                }
            }
        }

        const MirTerm *t = &blk->term;
        /* Canonical counted loop header emits havoced inductive body edge + havoced exit edge! */
        if (hdr_loop_idx >= 0 && loops[hdr_loop_idx].kind == LOOP_CANONICAL) {
            NaturalLoop *lp = &loops[hdr_loop_idx];
            uint32_t iv = lp->iv_local;
            DxSort iv_sort;
            bv_int_sort(fn->locals[iv].type, &iv_sort);
            const char *lo_s = coerce_sym_bv(arena, loop_lo_val, iv_sort);
            const char *hi_s = (lp->hi_local < lc) ? coerce_sym_bv(arena, state[lp->hi_local], iv_sort) : NULL;
            if (!lo_s || !hi_s) {
                fclose(df); free(decls); free(obs);
                format_contract_error(err_buf, err_cap, mod, fn->name, t->line ? t->line : fn->line, t->col,
                                      "loop detected inside contracted function; inductive loop invariant verification is not yet supported (fail-closed)",
                                      NULL,
                                      "ensure loop start and upper bound are modeled integer expressions");
                return WKY_CONTRACT_UNSUPPORTED_LOOP;
            }
            int asc = (lp->step_const > 0);
            const char *le_op = iv_sort.is_signed ? "bvsle" : "bvule";
            const char *cmp_op_s = (lp->cmp_op == MIR_CMP_LT)
                                       ? (iv_sort.is_signed ? "bvslt" : "bvult")
                                   : (lp->cmp_op == MIR_CMP_LE)
                                       ? le_op
                                   : (lp->cmp_op == MIR_CMP_GT)
                                       ? (iv_sort.is_signed ? "bvsgt" : "bvugt")
                                       : (iv_sort.is_signed ? "bvsge" : "bvuge");

            /* 1. Body & Exit states: havoc mod_locals & tracked fields. */
            SymVal *bstate = lc ? arena_alloc(arena, sizeof(*bstate) * lc) : NULL;
            if (lc) memcpy(bstate, state, sizeof(*bstate) * lc);
            SymVal *bfstate = tf_count ? arena_alloc(arena, sizeof(*bfstate) * tf_count) : NULL;
            if (tf_count) memcpy(bfstate, fstate, sizeof(*bfstate) * tf_count);
            SymVal *bastate = sa_elems ? arena_alloc(arena, sizeof(*bastate) * sa_elems) : NULL;
            if (sa_elems) memcpy(bastate, astate, sizeof(*bastate) * sa_elems);
            SymVal *estate = lc ? arena_alloc(arena, sizeof(*estate) * lc) : NULL;
            if (lc) memcpy(estate, state, sizeof(*estate) * lc);
            SymVal *efstate = tf_count ? arena_alloc(arena, sizeof(*efstate) * tf_count) : NULL;
            if (tf_count) memcpy(efstate, fstate, sizeof(*efstate) * tf_count);
            SymVal *eastate = sa_elems ? arena_alloc(arena, sizeof(*eastate) * sa_elems) : NULL;
            if (sa_elems) memcpy(eastate, astate, sizeof(*eastate) * sa_elems);
            for (uint32_t li = 0; li < lc; ++li) {
                if (!lp->mod_locals[li]) continue;
                /* Writing elements through a slice/stride (`buf[i] = ...`) never changes its length. */
                if (fn->locals[li].type &&
                    (fn->locals[li].type->kind == MIR_TY_VIEW_SLICE ||
                     fn->locals[li].type->kind == MIR_TY_STRIDE) &&
                    state[li].valid && state[li].is_slice_len) {
                    int whole_written = 0;
                    for (uint32_t lbi = 0; lbi < nb && !whole_written; ++lbi) {
                        if (!lp->in_loop[lbi]) continue;
                        for (uint32_t lii = 0; lii < fn->blocks[lbi].inst_count; ++lii) {
                            const MirInst *lin = &fn->blocks[lbi].insts[lii];
                            if (lin->is_ghost || lin->op == MIR_OP_END_LOAN || lin->op == MIR_OP_END_SCOPE) continue;
                            if (lin->dst_local == li) { whole_written = 1; break; }
                            if ((lin->op == MIR_OP_STORE || lin->op == MIR_OP_REINIT) &&
                                lin->has_dst_path && lin->dst_path.root_local == li &&
                                lin->dst_path.proj_count == 0) { whole_written = 1; break; }
                            if (lin->op == MIR_OP_CALL || lin->op == MIR_OP_CALL_INDIRECT ||
                                lin->op == MIR_OP_BOX_LAMBDA_CALL) {
                                for (uint32_t ai = 0; ai < lin->arg_count; ++ai) {
                                    if ((lin->args[ai].mode == MIR_MODE_MUT || lin->args[ai].mode == MIR_MODE_OUT) &&
                                        lin->args[ai].path.root_local == li &&
                                        lin->args[ai].path.proj_count == 0) {
                                        /* Even passing a slice mut cannot change its fat-pointer length. */
                                    }
                                }
                            }
                        }
                    }
                    if (!whole_written) {
                        bstate[li].slice_arr_sym = NULL;
                        bstate[li].slice_base_off = NULL;
                        bstate[li].slice_src_sa = UINT32_MAX;
                        bstate[li].checked_view_arr_sym = NULL;
                        bstate[li].checked_view_base_off = NULL;
                        bstate[li].checked_view_src_sa = UINT32_MAX;
                        estate[li].slice_arr_sym = NULL;
                        estate[li].slice_base_off = NULL;
                        estate[li].slice_src_sa = UINT32_MAX;
                        estate[li].checked_view_arr_sym = NULL;
                        estate[li].checked_view_base_off = NULL;
                        estate[li].checked_view_src_sa = UINT32_MAX;
                        continue;
                    }
                }
                DxSort ls;
                if (contract_val_sort(fn->locals[li].type, &ls) &&
                    (ls.kind == DX_SORT_BV || ls.kind == DX_SORT_BOOL || ls.kind == DX_SORT_FLOAT)) {
                    char *lv = fmt_arena(arena, "_lv%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", lv);
                    dx_emit_sort(df, ls);
                    fputs(")\n", df);
                    bstate[li] = (SymVal){ .sym = lv, .sort = ls, .valid = 1 };
                    char *lx = fmt_arena(arena, "_lx%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", lx);
                    dx_emit_sort(df, ls);
                    fputs(")\n", df);
                    estate[li] = (SymVal){ .sym = lx, .sort = ls, .valid = 1 };
                } else {
                    bstate[li].valid = 0;
                    estate[li].valid = 0;
                }
            }
            for (uint32_t fi = 0; fi < tf_count; ++fi) {
                if ((lp->writes_borrowed_range && tfields[fi].has_elem_idx) ||
                    (tfields[fi].local_id < lc && lp->mod_locals[tfields[fi].local_id])) {
                    char *lfv = fmt_arena(arena, "_lfv%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", lfv);
                    dx_emit_sort(df, tfields[fi].sort);
                    fputs(")\n", df);
                    bfstate[fi] = (SymVal){ .sym = lfv, .sort = tfields[fi].sort, .valid = 1 };
                    char *lfx = fmt_arena(arena, "_lfx%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", lfx);
                    dx_emit_sort(df, tfields[fi].sort);
                    fputs(")\n", df);
                    efstate[fi] = (SymVal){ .sym = lfx, .sort = tfields[fi].sort, .valid = 1 };
                }
            }
            for (uint32_t si = 0; si < sa_count; ++si) {
                if (lp->writes_borrowed_range ||
                    (sarrs[si].local_id < lc && lp->mod_locals[sarrs[si].local_id])) {
                    if (sarrs[si].is_smt_arr) {
                        char *lav = fmt_arena(arena, "_lav%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", lav);
                        emit_smt_arr_sort(df, sarrs[si].elem_sort);
                        fputs(")\n", df);
                        bastate[sarrs[si].elem_off] = (SymVal){ .sym = lav, .sort = sarrs[si].elem_sort, .valid = 1, .is_smt_arr = 1 };
                        char *lax = fmt_arena(arena, "_lax%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", lax);
                        emit_smt_arr_sort(df, sarrs[si].elem_sort);
                        fputs(")\n", df);
                        eastate[sarrs[si].elem_off] = (SymVal){ .sym = lax, .sort = sarrs[si].elem_sort, .valid = 1, .is_smt_arr = 1 };
                    } else {
                        for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                            char *lav = fmt_arena(arena, "_lav%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", lav);
                            dx_emit_sort(df, sarrs[si].elem_sort);
                            fputs(")\n", df);
                            bastate[sarrs[si].elem_off + k] = (SymVal){ .sym = lav, .sort = sarrs[si].elem_sort, .valid = 1 };
                            char *lax = fmt_arena(arena, "_lax%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", lax);
                            dx_emit_sort(df, sarrs[si].elem_sort);
                            fputs(")\n", df);
                            eastate[sarrs[si].elem_off + k] = (SymVal){ .sym = lax, .sort = sarrs[si].elem_sort, .valid = 1 };
                        }
                    }
                }
            }
            lp->canon_iv_entry_sym = bstate[iv].sym;

            /* Generalized multi-accumulator inference: arbitrary step/delta, `<`/`<=`/`>`/`>=`,
             * countdown loops, mixed widths, multi-block `if`/`else` & early-exit DAG bounds. */
            uint32_t inf_acc_cap = lc ? lc : 1u;
            InferredCanonAcc *inf_accs = arena_alloc(arena, sizeof(*inf_accs) * inf_acc_cap);
            uint32_t inf_acc_cnt = infer_canon_loop_accs(arena, fn, lp, state, inf_accs, inf_acc_cap);
            const char *extra_bcond = NULL, *extra_econd = NULL;
            emit_canon_loop_acc_formulas(arena, fn, lp, lo_s, hi_s, iv_sort,
                                         state, bstate, estate, inf_accs, inf_acc_cnt,
                                         pc_sym, t->line ? t->line : fn->line, t->col,
                                         mod->explain_facts, &obs, &ob_cnt, &ob_cap,
                                         &extra_bcond, &extra_econd);

            /* Canonical single-block array prefix/reverse-write inference (dst[i|C-i|hi-1-i] = const/inv or src[same]). */
            const char *prefix_bcond = NULL;
            const char *prefix_econd = NULL;
            StrVec small_pfx_asserts = {0};
            int body_reaches_step = (lp->body_bb < nb &&
                                     fn->blocks[lp->body_bb].term.kind == MIR_TERM_BR &&
                                     fn->blocks[lp->body_bb].term.target == lp->step_bb);
            if (!body_reaches_step && lp->cmp_op == MIR_CMP_LE && lp->body_bb < nb &&
                fn->blocks[lp->body_bb].term.kind == MIR_TERM_BR) {
                uint32_t mid_bb = fn->blocks[lp->body_bb].term.target;
                if (mid_bb < nb && mid_bb != lp->body_bb && lp->in_loop[mid_bb] &&
                    fn->blocks[mid_bb].term.kind == MIR_TERM_COND_BR &&
                    ((fn->blocks[mid_bb].term.target == lp->step_bb &&
                      fn->blocks[mid_bb].term.else_target == lp->exit_bb) ||
                     (fn->blocks[mid_bb].term.target == lp->exit_bb &&
                      fn->blocks[mid_bb].term.else_target == lp->step_bb))) {
                    int mid_pure = 1;
                    for (uint32_t mii = 0; mii < fn->blocks[mid_bb].inst_count; ++mii) {
                        MirOpcode mop = fn->blocks[mid_bb].insts[mii].op;
                        uint32_t mdst = fn->blocks[mid_bb].insts[mii].dst_local;
                        if (fn->blocks[mid_bb].insts[mii].is_ghost) continue;
                        if (mdst != MIR_NO_LOCAL &&
                            (mdst == iv || find_scalar_arr(sarrs, sa_count, mdst) >= 0)) {
                            mid_pure = 0;
                            break;
                        }
                        if (mop != MIR_OP_NOP && mop != MIR_OP_CMP &&
                            mop != MIR_OP_CONST_INT && mop != MIR_OP_CONST_BOOL &&
                            mop != MIR_OP_COPY && mop != MIR_OP_LOAD &&
                            mop != MIR_OP_END_LOAN && mop != MIR_OP_END_SCOPE) {
                            mid_pure = 0;
                            break;
                        }
                    }
                    if (mid_pure) body_reaches_step = 1;
                }
            }
            uint64_t lp_step_abs = (uint64_t)(asc ? lp->step_const : -lp->step_const);
            int is_diamond_pfx = 0;
            uint32_t diam_tbb = 0, diam_ebb = 0;
            if (!body_reaches_step && lp->body_bb < nb &&
                fn->blocks[lp->body_bb].term.kind == MIR_TERM_COND_BR) {
                uint32_t tb = fn->blocks[lp->body_bb].term.target;
                uint32_t eb = fn->blocks[lp->body_bb].term.else_target;
                if (tb < nb && eb < nb && lp->in_loop[tb] && lp->in_loop[eb]) {
                    uint32_t t_dst = (fn->blocks[tb].term.kind == MIR_TERM_BR) ? fn->blocks[tb].term.target : UINT32_MAX;
                    uint32_t e_dst = (eb == lp->step_bb) ? lp->step_bb
                                   : (fn->blocks[eb].term.kind == MIR_TERM_BR ? fn->blocks[eb].term.target : UINT32_MAX);
                    int tb_ok = (t_dst == lp->step_bb);
                    if (!tb_ok && t_dst < nb && lp->in_loop[t_dst] && t_dst != tb &&
                        fn->blocks[t_dst].term.kind == MIR_TERM_BR &&
                        fn->blocks[t_dst].term.target == lp->step_bb) {
                        int m_empty = 1;
                        for (uint32_t mi = 0; mi < fn->blocks[t_dst].inst_count; ++mi) {
                            MirOpcode mo = fn->blocks[t_dst].insts[mi].op;
                            if (!fn->blocks[t_dst].insts[mi].is_ghost &&
                                mo != MIR_OP_NOP && mo != MIR_OP_END_LOAN && mo != MIR_OP_END_SCOPE) {
                                m_empty = 0; break;
                            }
                        }
                        if (m_empty && (e_dst == t_dst || e_dst == lp->step_bb || t_dst == eb)) {
                            tb_ok = 1;
                            if (e_dst == t_dst || t_dst == eb) e_dst = lp->step_bb;
                        }
                    }
                    int eb_ok = (e_dst == lp->step_bb);
                    if (tb_ok && eb_ok && tb != lp->body_bb && eb != lp->body_bb) {
                        is_diamond_pfx = 1;
                        diam_tbb = tb;
                        diam_ebb = eb;
                    }
                }
            }
            if (lp_step_abs >= 1u && (!iv_sort.is_signed || iv_sort.width <= 64u) &&
                ((asc && (lp->cmp_op == MIR_CMP_LT || lp->cmp_op == MIR_CMP_LE)) ||
                 (!asc && (lp->cmp_op == MIR_CMP_GT || lp->cmp_op == MIR_CMP_GE))) &&
                (body_reaches_step || is_diamond_pfx)) {
                typedef struct {
                    int dst_sa, src_sa, is_cp, has_c;
                    uint64_t cv;
                    uint32_t inv_l;
                    int d_rk, s_rk;
                    uint64_t d_rc, s_rc;
                    const char *d_off, *s_off;
                    int is_lin;
                    const char *lin_slope, *lin_off;
                    const char *cond_op, *cond_rhs;
                    int cond_neg;
                    int branch_id;
                } LoopPfxWrite;
                LoopPfxWrite *pws = NULL;
                uint32_t pw_cnt = 0, pw_cap = 0;

                const MirBlock *bb = &fn->blocks[lp->body_bb];
                int *alias_l = lc ? arena_alloc(arena, sizeof(int) * lc) : NULL;
                int *c_kind = lc ? arena_alloc(arena, sizeof(int) * lc) : NULL;
                uint64_t *c_val = lc ? arena_alloc(arena, sizeof(uint64_t) * lc) : NULL;
                int *src_arr_l = lc ? arena_alloc(arena, sizeof(int) * lc) : NULL;
                int *src_arr_rk = lc ? arena_alloc(arena, sizeof(int) * lc) : NULL;
                uint64_t *src_arr_rc = lc ? arena_alloc(arena, sizeof(uint64_t) * lc) : NULL;
                const char **src_arr_off = lc ? arena_alloc(arena, sizeof(const char *) * lc) : NULL;
                int *rev_kind = lc ? arena_alloc(arena, sizeof(int) * lc) : NULL;
                uint64_t *rev_const = lc ? arena_alloc(arena, sizeof(uint64_t) * lc) : NULL;
                const char **off_sym = lc ? arena_alloc(arena, sizeof(const char *) * lc) : NULL;
                int *lin_ok = lc ? arena_alloc(arena, sizeof(int) * lc) : NULL;
                const char **lin_slope = lc ? arena_alloc(arena, sizeof(const char *) * lc) : NULL;
                const char **lin_off = lc ? arena_alloc(arena, sizeof(const char *) * lc) : NULL;
                int *is_hi_m1 = lc ? arena_alloc(arena, sizeof(int) * lc) : NULL;
                const char **hi_len_sym = lc ? arena_alloc(arena, sizeof(const char *) * lc) : NULL;
                for (uint32_t li = 0; li < lc; ++li) {
                    alias_l[li] = (int)li; c_kind[li] = 0; c_val[li] = 0;
                    src_arr_l[li] = -1; src_arr_rk[li] = 0; src_arr_rc[li] = 0; src_arr_off[li] = NULL;
                    rev_kind[li] = 0; rev_const[li] = 0; off_sym[li] = NULL;
                    lin_ok[li] = 0; lin_slope[li] = NULL; lin_off[li] = NULL;
                    is_hi_m1[li] = 0; hi_len_sym[li] = NULL;
                }
                if (iv < lc) {
                    lin_ok[iv] = 1;
                    lin_slope[iv] = "(_ bv1 64)";
                    lin_off[iv] = "(_ bv0 64)";
                }
                DxSort u64s_pre = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                const char *hi_u64_pre = coerce_sym_bv(arena, state[lp->hi_local], u64s_pre);
                int body_ok = 1;
                const char *diam_op = NULL, *diam_rhs = NULL;
                uint32_t scan_bbs[3];
                int scan_branch[3];
                const char *scan_op[3] = { NULL, NULL, NULL };
                const char *scan_rhs[3] = { NULL, NULL, NULL };
                int scan_neg[3] = { 0, 0, 0 };
                uint32_t n_scan = 0;
                scan_bbs[n_scan] = lp->body_bb; scan_branch[n_scan] = 0; n_scan++;
                if (is_diamond_pfx) {
                    scan_bbs[n_scan] = diam_tbb; scan_branch[n_scan] = 1; n_scan++;
                    if (diam_ebb != lp->step_bb) {
                        scan_bbs[n_scan] = diam_ebb; scan_branch[n_scan] = 2; n_scan++;
                    }
                }
                /* Save bb-level state before scanning branches so tbb cannot leak into ebb. */
                int *sv_alias = NULL, *sv_ck = NULL, *sv_sal = NULL, *sv_srk = NULL, *sv_rk = NULL, *sv_lok = NULL, *sv_hm1 = NULL;
                uint64_t *sv_cv = NULL, *sv_src = NULL, *sv_rc = NULL;
                const char **sv_soff = NULL, **sv_off = NULL, **sv_lsl = NULL, **sv_lof = NULL, **sv_hls = NULL;
                if (is_diamond_pfx && lc) {
                    sv_alias = arena_alloc(arena, sizeof(int) * lc);
                    sv_ck = arena_alloc(arena, sizeof(int) * lc);
                    sv_cv = arena_alloc(arena, sizeof(uint64_t) * lc);
                    sv_sal = arena_alloc(arena, sizeof(int) * lc);
                    sv_srk = arena_alloc(arena, sizeof(int) * lc);
                    sv_src = arena_alloc(arena, sizeof(uint64_t) * lc);
                    sv_soff = arena_alloc(arena, sizeof(const char *) * lc);
                    sv_rk = arena_alloc(arena, sizeof(int) * lc);
                    sv_rc = arena_alloc(arena, sizeof(uint64_t) * lc);
                    sv_off = arena_alloc(arena, sizeof(const char *) * lc);
                    sv_lok = arena_alloc(arena, sizeof(int) * lc);
                    sv_lsl = arena_alloc(arena, sizeof(const char *) * lc);
                    sv_lof = arena_alloc(arena, sizeof(const char *) * lc);
                    sv_hm1 = arena_alloc(arena, sizeof(int) * lc);
                    sv_hls = arena_alloc(arena, sizeof(const char *) * lc);
                }
                for (uint32_t sb_i = 0; sb_i < n_scan && body_ok; ++sb_i) {
                    if (sb_i == 1 && is_diamond_pfx) {
                        if (!diam_op || !diam_rhs) { body_ok = 0; break; }
                        if (lc) {
                            memcpy(sv_alias, alias_l, sizeof(int) * lc);
                            memcpy(sv_ck, c_kind, sizeof(int) * lc);
                            memcpy(sv_cv, c_val, sizeof(uint64_t) * lc);
                            memcpy(sv_sal, src_arr_l, sizeof(int) * lc);
                            memcpy(sv_srk, src_arr_rk, sizeof(int) * lc);
                            memcpy(sv_src, src_arr_rc, sizeof(uint64_t) * lc);
                            memcpy(sv_soff, src_arr_off, sizeof(const char *) * lc);
                            memcpy(sv_rk, rev_kind, sizeof(int) * lc);
                            memcpy(sv_rc, rev_const, sizeof(uint64_t) * lc);
                            memcpy(sv_off, off_sym, sizeof(const char *) * lc);
                            memcpy(sv_lok, lin_ok, sizeof(int) * lc);
                            memcpy(sv_lsl, lin_slope, sizeof(const char *) * lc);
                            memcpy(sv_lof, lin_off, sizeof(const char *) * lc);
                            memcpy(sv_hm1, is_hi_m1, sizeof(int) * lc);
                            memcpy(sv_hls, hi_len_sym, sizeof(const char *) * lc);
                        }
                        scan_op[1] = diam_op; scan_rhs[1] = diam_rhs; scan_neg[1] = 0;
                    } else if (sb_i == 2 && is_diamond_pfx) {
                        if (lc) {
                            memcpy(alias_l, sv_alias, sizeof(int) * lc);
                            memcpy(c_kind, sv_ck, sizeof(int) * lc);
                            memcpy(c_val, sv_cv, sizeof(uint64_t) * lc);
                            memcpy(src_arr_l, sv_sal, sizeof(int) * lc);
                            memcpy(src_arr_rk, sv_srk, sizeof(int) * lc);
                            memcpy(src_arr_rc, sv_src, sizeof(uint64_t) * lc);
                            memcpy(src_arr_off, sv_soff, sizeof(const char *) * lc);
                            memcpy(rev_kind, sv_rk, sizeof(int) * lc);
                            memcpy(rev_const, sv_rc, sizeof(uint64_t) * lc);
                            memcpy(off_sym, sv_off, sizeof(const char *) * lc);
                            memcpy(lin_ok, sv_lok, sizeof(int) * lc);
                            memcpy(lin_slope, sv_lsl, sizeof(const char *) * lc);
                            memcpy(lin_off, sv_lof, sizeof(const char *) * lc);
                            memcpy(is_hi_m1, sv_hm1, sizeof(int) * lc);
                            memcpy(hi_len_sym, sv_hls, sizeof(const char *) * lc);
                        }
                        scan_op[2] = diam_op; scan_rhs[2] = diam_rhs; scan_neg[2] = 1;
                    }
                    const MirBlock *cblk = &fn->blocks[scan_bbs[sb_i]];
                    for (uint32_t ii = 0; ii < cblk->inst_count && body_ok; ++ii) {
                        const MirInst *in = &cblk->insts[ii];
                        if (in->is_ghost || in->op == MIR_OP_NOP || in->op == MIR_OP_END_LOAN ||
                            in->op == MIR_OP_END_SCOPE) continue;
                        if (in->op == MIR_OP_CONST_INT && !in->has_int_imm_hi && in->dst_local < lc) {
                            c_kind[in->dst_local] = 1; c_val[in->dst_local] = (uint64_t)in->int_imm;
                            continue;
                        }
                        if (in->op == MIR_OP_CONST_BOOL && in->dst_local < lc) {
                            c_kind[in->dst_local] = 2; c_val[in->dst_local] = in->int_imm ? 1ULL : 0ULL;
                            continue;
                        }
                        if (in->op == MIR_OP_SLICE_LEN && in->dst_local < lc && in->has_src_path) {
                            const char *klen = known_slice_len(arena, fn, state, &in->src_path);
                            if (klen) { hi_len_sym[in->dst_local] = klen; continue; }
                        }
                        if (is_diamond_pfx && sb_i == 0 && in->op == MIR_OP_CMP &&
                            in->dst_local == bb->term.cond_local &&
                            in->has_src_path && !in->src_path.proj_count && in->src_path.root_local < lc &&
                            in->has_src2_path && !in->src2_path.proj_count && in->src2_path.root_local < lc) {
                            uint32_t cl1 = in->src_path.root_local, cl2 = in->src2_path.root_local;
                            int l1_iv = ((uint32_t)alias_l[cl1] == iv);
                            int l2_iv = ((uint32_t)alias_l[cl2] == iv);
                            if (l1_iv != l2_iv) {
                                uint32_t other = l1_iv ? cl2 : cl1;
                                const char *osym = NULL;
                                if (c_kind[other] == 1)
                                    osym = fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)c_val[other]);
                                else if (other < lc && !lp->mod_locals[other] && state[other].valid)
                                    osym = coerce_sym_bv(arena, state[other], u64s_pre);
                                if (osym) {
                                    int is_sgn = iv_sort.is_signed;
                                    const char *op_s = NULL;
                                    switch (in->sub_op) {
                                    case MIR_CMP_EQ: op_s = "="; break;
                                    case MIR_CMP_NE: op_s = "distinct"; break;
                                    case MIR_CMP_LT: op_s = l1_iv ? (is_sgn ? "bvslt" : "bvult") : (is_sgn ? "bvsgt" : "bvugt"); break;
                                    case MIR_CMP_LE: op_s = l1_iv ? (is_sgn ? "bvsle" : "bvule") : (is_sgn ? "bvsge" : "bvuge"); break;
                                    case MIR_CMP_GT: op_s = l1_iv ? (is_sgn ? "bvsgt" : "bvugt") : (is_sgn ? "bvslt" : "bvult"); break;
                                    case MIR_CMP_GE: op_s = l1_iv ? (is_sgn ? "bvsge" : "bvuge") : (is_sgn ? "bvsle" : "bvule"); break;
                                    default: break;
                                    }
                                    if (op_s) { diam_op = op_s; diam_rhs = osym; continue; }
                                }
                            }
                            body_ok = 0; break;
                        }
                        if ((in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP) &&
                            (in->sub_op == MIR_BIN_ADD || in->sub_op == MIR_BIN_SUB || in->sub_op == MIR_BIN_MUL) &&
                            in->dst_local < lc &&
                            in->has_src_path && !in->src_path.proj_count && in->src_path.root_local < lc &&
                            in->has_src2_path && !in->src2_path.proj_count && in->src2_path.root_local < lc) {
                            uint32_t l1 = in->src_path.root_local, l2 = in->src2_path.root_local;
                            DxSort bds = {0};
                            int has_bds = bv_int_sort(fn->locals[in->dst_local].type, &bds);
                            int safe_math = (in->op == MIR_OP_CHECKED_BINOP) || (has_bds && bds.width == 64u);
                            if (in->sub_op == MIR_BIN_SUB) {
                                int l1_is_hi = ((uint32_t)alias_l[l1] == lp->hi_local) ||
                                               (hi_len_sym[l1] && ((hi_u64_pre && !strcmp(hi_len_sym[l1], hi_u64_pre)) ||
                                                                   (state[lp->hi_local].valid && state[lp->hi_local].sym &&
                                                                    !strcmp(hi_len_sym[l1], state[lp->hi_local].sym))));
                                if (asc && lp->cmp_op == MIR_CMP_LT && l1_is_hi && c_kind[l2] == 1 && c_val[l2] == 1ULL) {
                                    is_hi_m1[in->dst_local] = 1;
                                    continue;
                                }
                                if ((uint32_t)alias_l[l2] == iv && c_kind[l1] == 1 && c_val[l1] < UINT64_MAX) {
                                    rev_kind[in->dst_local] = 1;
                                    rev_const[in->dst_local] = c_val[l1];
                                    if (safe_math) {
                                        lin_ok[in->dst_local] = 1;
                                        lin_slope[in->dst_local] = "(bvneg (_ bv1 64))";
                                        lin_off[in->dst_local] = fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)c_val[l1]);
                                    }
                                    continue;
                                }
                                if (asc && lp->cmp_op == MIR_CMP_LT && (uint32_t)alias_l[l2] == iv && is_hi_m1[l1]) {
                                    rev_kind[in->dst_local] = 2;
                                    rev_const[in->dst_local] = 0;
                                    continue;
                                }
                            }
                            if (safe_math && has_bds && bds.width <= 64u) {
                                const char *v1s = (c_kind[l1] == 1)
                                    ? fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)c_val[l1])
                                    : ((!lp->mod_locals[l1] && state[l1].valid) ? coerce_sym_bv(arena, state[l1], u64s_pre) : NULL);
                                const char *v2s = (c_kind[l2] == 1)
                                    ? fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)c_val[l2])
                                    : ((!lp->mod_locals[l2] && state[l2].valid) ? coerce_sym_bv(arena, state[l2], u64s_pre) : NULL);
                                if (in->sub_op == MIR_BIN_ADD && (uint32_t)alias_l[l1] == iv && v2s) {
                                    off_sym[in->dst_local] = v2s;
                                    lin_ok[in->dst_local] = 1;
                                    lin_slope[in->dst_local] = "(_ bv1 64)";
                                    lin_off[in->dst_local] = v2s;
                                    continue;
                                }
                                if (in->sub_op == MIR_BIN_ADD && (uint32_t)alias_l[l2] == iv && v1s) {
                                    off_sym[in->dst_local] = v1s;
                                    lin_ok[in->dst_local] = 1;
                                    lin_slope[in->dst_local] = "(_ bv1 64)";
                                    lin_off[in->dst_local] = v1s;
                                    continue;
                                }
                                if (lin_ok[l1] && v2s) {
                                    lin_ok[in->dst_local] = 1;
                                    if (in->sub_op == MIR_BIN_ADD) {
                                        lin_slope[in->dst_local] = lin_slope[l1];
                                        lin_off[in->dst_local] = fmt_arena(arena, "(bvadd %s %s)", lin_off[l1], v2s);
                                    } else if (in->sub_op == MIR_BIN_SUB) {
                                        lin_slope[in->dst_local] = lin_slope[l1];
                                        lin_off[in->dst_local] = fmt_arena(arena, "(bvsub %s %s)", lin_off[l1], v2s);
                                    } else {
                                        lin_slope[in->dst_local] = fmt_arena(arena, "(bvmul %s %s)", lin_slope[l1], v2s);
                                        lin_off[in->dst_local] = fmt_arena(arena, "(bvmul %s %s)", lin_off[l1], v2s);
                                    }
                                    continue;
                                }
                                if (v1s && lin_ok[l2]) {
                                    lin_ok[in->dst_local] = 1;
                                    if (in->sub_op == MIR_BIN_ADD) {
                                        lin_slope[in->dst_local] = lin_slope[l2];
                                        lin_off[in->dst_local] = fmt_arena(arena, "(bvadd %s %s)", v1s, lin_off[l2]);
                                    } else if (in->sub_op == MIR_BIN_SUB) {
                                        lin_slope[in->dst_local] = fmt_arena(arena, "(bvneg %s)", lin_slope[l2]);
                                        lin_off[in->dst_local] = fmt_arena(arena, "(bvsub %s %s)", v1s, lin_off[l2]);
                                    } else {
                                        lin_slope[in->dst_local] = fmt_arena(arena, "(bvmul %s %s)", v1s, lin_slope[l2]);
                                        lin_off[in->dst_local] = fmt_arena(arena, "(bvmul %s %s)", v1s, lin_off[l2]);
                                    }
                                    continue;
                                }
                            }
                        }
                        if ((in->op == MIR_OP_COPY || in->op == MIR_OP_LOAD || in->op == MIR_OP_MOVE) &&
                            in->dst_local < lc && in->has_src_path) {
                            if (in->src_path.proj_count == 0 && in->src_path.root_local < lc) {
                                uint32_t sl0 = in->src_path.root_local;
                                alias_l[in->dst_local] = alias_l[sl0];
                                c_kind[in->dst_local] = c_kind[sl0];
                                c_val[in->dst_local] = c_val[sl0];
                                src_arr_l[in->dst_local] = src_arr_l[sl0];
                                src_arr_rk[in->dst_local] = src_arr_rk[sl0];
                                src_arr_rc[in->dst_local] = src_arr_rc[sl0];
                                src_arr_off[in->dst_local] = src_arr_off[sl0];
                                rev_kind[in->dst_local] = rev_kind[sl0];
                                rev_const[in->dst_local] = rev_const[sl0];
                                off_sym[in->dst_local] = off_sym[sl0];
                                lin_ok[in->dst_local] = lin_ok[sl0];
                                lin_slope[in->dst_local] = lin_slope[sl0];
                                lin_off[in->dst_local] = lin_off[sl0];
                                is_hi_m1[in->dst_local] = is_hi_m1[sl0];
                                hi_len_sym[in->dst_local] = hi_len_sym[sl0];
                                continue;
                            }
                            int ssa = -1; const MirSymExpr *six = NULL;
                            if (in->src_path.proj_count == 1 && in->src_path.projs[0].kind == MIR_PROJ_INDEX) {
                                ssa = find_scalar_arr(sarrs, sa_count, in->src_path.root_local);
                                six = &in->src_path.projs[0].index_expr;
                            } else if (in->src_path.proj_count == 2 &&
                                       in->src_path.projs[0].kind == MIR_PROJ_FIELD &&
                                       in->src_path.projs[1].kind == MIR_PROJ_INDEX) {
                                ssa = find_scalar_arr_field(sarrs, sa_count, in->src_path.root_local,
                                                            in->src_path.projs[0].field_index);
                                six = &in->src_path.projs[1].index_expr;
                            }
                            if (ssa >= 0 && six && !lp->mod_locals[sarrs[ssa].local_id]) {
                                if (six->kind == MIR_SYM_LOCAL && six->local_id < lc) {
                                    uint32_t sx = six->local_id;
                                    if ((uint32_t)alias_l[sx] == iv) {
                                        src_arr_l[in->dst_local] = ssa;
                                        src_arr_rk[in->dst_local] = 0; src_arr_rc[in->dst_local] = 0; src_arr_off[in->dst_local] = NULL;
                                        continue;
                                    } else if (rev_kind[sx] != 0) {
                                        src_arr_l[in->dst_local] = ssa;
                                        src_arr_rk[in->dst_local] = rev_kind[sx]; src_arr_rc[in->dst_local] = rev_const[sx]; src_arr_off[in->dst_local] = NULL;
                                        continue;
                                    } else if (off_sym[sx] != NULL) {
                                        src_arr_l[in->dst_local] = ssa;
                                        src_arr_rk[in->dst_local] = 0; src_arr_rc[in->dst_local] = 0; src_arr_off[in->dst_local] = off_sym[sx];
                                        continue;
                                    }
                                } else if (six->kind == MIR_SYM_AFFINE && six->scale == 1 &&
                                           six->value >= 0 && six->local_id < lc &&
                                           (uint32_t)alias_l[six->local_id] == iv) {
                                    src_arr_l[in->dst_local] = ssa;
                                    src_arr_rk[in->dst_local] = 0; src_arr_rc[in->dst_local] = 0;
                                    src_arr_off[in->dst_local] = six->value
                                        ? fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)(uint64_t)six->value)
                                        : NULL;
                                    continue;
                                } else if (six->kind == MIR_SYM_AFFINE && six->scale == -1 &&
                                           six->value >= 0 && six->local_id < lc &&
                                           (uint32_t)alias_l[six->local_id] == iv) {
                                    src_arr_l[in->dst_local] = ssa;
                                    src_arr_rk[in->dst_local] = 1; src_arr_rc[in->dst_local] = (uint64_t)six->value;
                                    src_arr_off[in->dst_local] = NULL;
                                    continue;
                                }
                            }
                        }
                        if (in->op == MIR_OP_CAST && in->dst_local < lc &&
                            in->has_src_path && in->src_path.proj_count == 0 && in->src_path.root_local < lc) {
                            DxSort dst_cs, src_cs;
                            if (bv_int_sort(fn->locals[in->dst_local].type, &dst_cs) &&
                                bv_int_sort(fn->locals[in->src_path.root_local].type, &src_cs)) {
                                uint32_t sl0 = in->src_path.root_local;
                                if (dst_cs.width >= src_cs.width) {
                                    int c_safe = (!src_cs.is_signed || dst_cs.is_signed ||
                                                  (src_cs.width < 64 && c_val[sl0] < (1ULL << (src_cs.width - 1))) ||
                                                  (src_cs.width == 64 && c_val[sl0] < (1ULL << 63)));
                                    if (c_safe) { c_kind[in->dst_local] = c_kind[sl0]; c_val[in->dst_local] = c_val[sl0]; }
                                    alias_l[in->dst_local] = alias_l[sl0];
                                    rev_kind[in->dst_local] = rev_kind[sl0]; rev_const[in->dst_local] = rev_const[sl0];
                                    off_sym[in->dst_local] = off_sym[sl0];
                                    is_hi_m1[in->dst_local] = is_hi_m1[sl0]; hi_len_sym[in->dst_local] = hi_len_sym[sl0];
                                }
                                if (lin_ok[sl0]) {
                                    lin_ok[in->dst_local] = 1;
                                    lin_slope[in->dst_local] = lin_slope[sl0];
                                    lin_off[in->dst_local] = lin_off[sl0];
                                }
                                continue;
                            }
                        }
                        if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                            in->has_dst_path && in->has_src_path && in->src_path.proj_count == 0 &&
                            in->src_path.root_local < lc) {
                            int dsa = -1; const MirSymExpr *dix = NULL;
                            if (in->dst_path.proj_count == 1 && in->dst_path.projs[0].kind == MIR_PROJ_INDEX) {
                                dsa = find_scalar_arr(sarrs, sa_count, in->dst_path.root_local);
                                dix = &in->dst_path.projs[0].index_expr;
                            } else if (in->dst_path.proj_count == 2 &&
                                       in->dst_path.projs[0].kind == MIR_PROJ_FIELD &&
                                       in->dst_path.projs[1].kind == MIR_PROJ_INDEX) {
                                dsa = find_scalar_arr_field(sarrs, sa_count, in->dst_path.root_local,
                                                            in->dst_path.projs[0].field_index);
                                dix = &in->dst_path.projs[1].index_expr;
                            }
                            if (dsa >= 0 && dix &&
                                ((dix->kind == MIR_SYM_LOCAL && dix->local_id < lc) ||
                                 (dix->kind == MIR_SYM_AFFINE && (dix->scale == 1 || dix->scale == -1) &&
                                  dix->value >= 0 && dix->local_id < lc))) {
                                int d_is_iv = 0, d_rk = 0;
                                uint64_t d_rc = 0;
                                const char *d_off = NULL;
                                if (dix->kind == MIR_SYM_LOCAL) {
                                    uint32_t dx = dix->local_id;
                                    d_is_iv = ((uint32_t)alias_l[dx] == iv);
                                    d_rk = d_is_iv ? 0 : rev_kind[dx];
                                    d_rc = (d_rk == 1) ? rev_const[dx] : 0;
                                    d_off = (d_is_iv || d_rk != 0) ? NULL : off_sym[dx];
                                } else if (dix->scale == 1 && (uint32_t)alias_l[dix->local_id] == iv) {
                                    d_is_iv = (dix->value == 0);
                                    d_off = dix->value
                                        ? fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)(uint64_t)dix->value)
                                        : NULL;
                                } else if (dix->scale == -1 && (uint32_t)alias_l[dix->local_id] == iv) {
                                    d_rk = 1;
                                    d_rc = (uint64_t)dix->value;
                                }
                                if (!d_is_iv && d_rk == 0 && !d_off) { body_ok = 0; break; }
                                int dup = 0;
                                for (uint32_t k = 0; k < pw_cnt; ++k)
                                    if (pws[k].dst_sa == dsa && pws[k].branch_id == scan_branch[sb_i]) dup = 1;
                                if (dup) { body_ok = 0; break; }
                                uint32_t sl = in->src_path.root_local;
                                uint32_t sroot = (uint32_t)alias_l[sl];
                                LoopPfxWrite pw = {
                                    .dst_sa = dsa, .src_sa = -1, .d_rk = d_rk, .d_rc = d_rc, .d_off = d_off,
                                    .cond_op = scan_op[sb_i], .cond_rhs = scan_rhs[sb_i], .cond_neg = scan_neg[sb_i],
                                    .branch_id = scan_branch[sb_i]
                                };
                                int accepted = 0;
                                if (c_kind[sl] != 0) {
                                    pw.has_c = c_kind[sl]; pw.cv = c_val[sl]; accepted = 1;
                                } else if (src_arr_l[sl] >= 0 &&
                                           sarrs[src_arr_l[sl]].local_id != sarrs[dsa].local_id &&
                                           dx_sorts_equal(sarrs[src_arr_l[sl]].elem_sort, sarrs[dsa].elem_sort)) {
                                    int s_rk = src_arr_rk[sl]; uint64_t s_rc = src_arr_rc[sl];
                                    const char *s_off = src_arr_off[sl];
                                    int same_map = (s_rk == d_rk && s_rc == d_rc && !s_off && !d_off);
                                    int off_map = (s_rk == 0 && d_rk == 0 && (s_off || d_off));
                                    int rev_map = ((s_rk == 0 && !s_off && (d_rk == 1 || d_rk == 2)) ||
                                                   (d_rk == 0 && !d_off && (s_rk == 1 || s_rk == 2)));
                                    if (same_map || off_map || rev_map) {
                                        pw.is_cp = 1; pw.src_sa = src_arr_l[sl];
                                        pw.s_rk = s_rk; pw.s_rc = s_rc; pw.s_off = s_off;
                                        accepted = 1;
                                    }
                                } else if (d_is_iv && lin_ok[sl] && sarrs[dsa].elem_sort.kind == DX_SORT_BV) {
                                    pw.is_lin = 1; pw.lin_slope = lin_slope[sl]; pw.lin_off = lin_off[sl];
                                    accepted = 1;
                                } else if (sroot < lc && !lp->mod_locals[sroot] && state[sroot].valid) {
                                    pw.inv_l = sroot; accepted = 1;
                                }
                                if (accepted) {
                                    if (pw_cnt == pw_cap) {
                                        uint32_t nc = pw_cap ? pw_cap * 2u : 16u;
                                        LoopPfxWrite *np = realloc(pws, sizeof(*np) * nc);
                                        if (!np) abort();
                                        pws = np; pw_cap = nc;
                                    }
                                    pws[pw_cnt++] = pw;
                                    continue;
                                }
                            }
                        }
                        body_ok = 0;
                    }
                }
                if (body_ok && pw_cnt > 0) {
                    DxSort u64s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
                    const char *lo_u64 = coerce_sym_bv(arena, loop_lo_val, u64s);
                    const char *hi_u64 = coerce_sym_bv(arena, state[lp->hi_local], u64s);
                    if (lo_u64 && hi_u64) {
                        const char *range_lo = NULL, *range_hi = NULL, *non_empty_base = NULL, *step_anchor = NULL;
                        const char *g_hi = "true";
                        if (asc) {
                            range_lo = lo_u64;
                            range_hi = (lp->cmp_op == MIR_CMP_LT) ? hi_u64 : fmt_arena(arena, "(bvadd %s (_ bv1 64))", hi_u64);
                            if (lp->cmp_op == MIR_CMP_LE)
                                g_hi = fmt_arena(arena, "(bvult %s (_ bv%llu 64))", hi_u64, (unsigned long long)UINT64_MAX);
                            non_empty_base = fmt_arena(arena, "(bvult %s %s)", range_lo, range_hi);
                        } else {
                            /* Countdown: loop_lo_val is start, state[hi_local] is stop (> or >=). */
                            range_lo = (lp->cmp_op == MIR_CMP_GT) ? fmt_arena(arena, "(bvadd %s (_ bv1 64))", hi_u64) : hi_u64;
                            range_hi = fmt_arena(arena, "(bvadd %s (_ bv1 64))", lo_u64);
                            g_hi = fmt_arena(arena, "(bvult %s (_ bv%llu 64))", lo_u64, (unsigned long long)UINT64_MAX);
                            if (lp->cmp_op == MIR_CMP_GT)
                                g_hi = fmt_arena(arena, "(and %s (bvult %s (_ bv%llu 64)))", g_hi, hi_u64, (unsigned long long)UINT64_MAX);
                            non_empty_base = (lp->cmp_op == MIR_CMP_GT)
                                ? fmt_arena(arena, "(bvugt %s %s)", lo_u64, hi_u64)
                                : fmt_arena(arena, "(bvuge %s %s)", lo_u64, hi_u64);
                            if (lp_step_abs > 1u) step_anchor = lo_u64;
                        }
                        if (lp_step_abs > 1u) {
                            int step_wraps = 0;
                            for (uint32_t si_b = 0; si_b < fn->blocks[lp->step_bb].inst_count; ++si_b) {
                                if (fn->blocks[lp->step_bb].insts[si_b].op == MIR_OP_WRAP_BINOP)
                                    step_wraps = 1;
                            }
                            if (step_wraps) {
                                const char *lim_s = fmt_arena(arena, "(_ bv%llu 64)",
                                                              (unsigned long long)(UINT64_MAX - lp_step_abs));
                                const char *gs = asc
                                    ? fmt_arena(arena, "(or (not %s) (bvule (bvsub %s (_ bv1 64)) %s))",
                                                non_empty_base, range_hi, lim_s)
                                    : fmt_arena(arena, "(or (not %s) (bvuge %s (_ bv%llu 64)))",
                                                non_empty_base, range_lo, (unsigned long long)lp_step_abs);
                                g_hi = !strcmp(g_hi, "true") ? gs : fmt_arena(arena, "(and %s %s)", g_hi, gs);
                            }
                        }
                        if (loop_lo_val.sort.is_signed) {
                            const char *gl = fmt_arena(arena, "(bvsge %s (_ bv0 %u))", loop_lo_val.sym, loop_lo_val.sort.width);
                            g_hi = !strcmp(g_hi, "true") ? gl : fmt_arena(arena, "(and %s %s)", g_hi, gl);
                        }
                        if (state[lp->hi_local].sort.is_signed) {
                            const char *gh = fmt_arena(arena, "(bvsge %s (_ bv0 %u))", state[lp->hi_local].sym, state[lp->hi_local].sort.width);
                            g_hi = !strcmp(g_hi, "true") ? gh : fmt_arena(arena, "(and %s %s)", g_hi, gh);
                        }
                        const char *iv_b_u64 = (asc && lp->cmp_op == MIR_CMP_LE && !is_diamond_pfx && lp_step_abs == 1u)
                                                   ? coerce_sym_bv(arena, bstate[iv], u64s) : NULL;
                        const char *b_non_empty_base = iv_b_u64 ? fmt_arena(arena, "(bvult %s %s)", lo_u64, iv_b_u64) : NULL;
                        char *bp_sym = (iv_b_u64 != NULL) ? fmt_arena(arena, "_lind%u", sym_seq++) : NULL;
                        if (bp_sym) prefix_bcond = bp_sym;
                        char *ep_sym = fmt_arena(arena, "_lpfx%u", sym_seq++);
                        prefix_econd = ep_sym;
                        for (uint32_t k = 0; k < pw_cnt; ++k) {
                            const LoopPfxWrite *pw = &pws[k];
                            const ScalarArr *dsa = &sarrs[pw->dst_sa];
                            if (!contract_arr_all_valid(astate, dsa)) continue;
                            const char *eff_lo = range_lo, *eff_hi = range_hi, *eff_non_empty = non_empty_base;
                            const char *b_eff_lo = lo_u64, *b_eff_hi = iv_b_u64, *b_eff_ne = NULL;
                            const char *eff_g = g_hi;
                            const char *src_rev_sum = NULL;
                            const char *dst_base_off = pw->d_off, *src_base_off = pw->s_off;
                            if (pw->d_rk == 1) {
                                uint64_t c1 = pw->d_rc + 1ULL;
                                const char *cs = fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)pw->d_rc);
                                const char *c1s = fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)c1);
                                eff_lo = fmt_arena(arena, "(bvsub %s %s)", c1s, range_hi);
                                eff_hi = fmt_arena(arena, "(bvsub %s %s)", c1s, range_lo);
                                if (iv_b_u64) { b_eff_lo = fmt_arena(arena, "(bvsub %s %s)", c1s, iv_b_u64); b_eff_hi = eff_hi; b_eff_ne = b_non_empty_base; }
                                const char *gr = fmt_arena(arena, "(or (not %s) (bvule (bvsub %s (_ bv1 64)) %s))", non_empty_base, range_hi, cs);
                                eff_g = !strcmp(eff_g, "true") ? gr : fmt_arena(arena, "(and %s %s)", eff_g, gr);
                                if (pw->is_cp && pw->s_rk == 0) src_rev_sum = cs;
                            } else if (pw->d_rk == 2) {
                                eff_lo = "(_ bv0 64)";
                                eff_hi = fmt_arena(arena, "(bvsub %s %s)", range_hi, range_lo);
                                if (pw->is_cp && pw->s_rk == 0) src_rev_sum = fmt_arena(arena, "(bvsub %s (_ bv1 64))", hi_u64);
                            } else if (pw->d_off) {
                                eff_lo = fmt_arena(arena, "(bvadd %s %s)", range_lo, pw->d_off);
                                eff_hi = fmt_arena(arena, "(bvadd %s %s)", range_hi, pw->d_off);
                                const char *gr = fmt_arena(arena, "(or (not %s) (bvule (bvsub %s (_ bv1 64)) (bvsub (_ bv%llu 64) %s)))",
                                                           non_empty_base, range_hi, (unsigned long long)UINT64_MAX, pw->d_off);
                                eff_g = !strcmp(eff_g, "true") ? gr : fmt_arena(arena, "(and %s %s)", eff_g, gr);
                            } else if (pw->is_cp && pw->s_rk == 1) {
                                const char *cs = fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)pw->s_rc);
                                const char *gr = fmt_arena(arena, "(or (not %s) (bvule (bvsub %s (_ bv1 64)) %s))", non_empty_base, range_hi, cs);
                                eff_g = !strcmp(eff_g, "true") ? gr : fmt_arena(arena, "(and %s %s)", eff_g, gr);
                                src_rev_sum = cs;
                            } else if (pw->is_cp && pw->s_rk == 2) {
                                src_rev_sum = fmt_arena(arena, "(bvsub %s (_ bv1 64))", hi_u64);
                            }
                            /* When a single branch modifies an array inside a diamond, keep the prior
                             * branch's symbolic array as entry for the second branch? Wait: each branch
                             * writes at disjoint indices (cond vs !cond), so entry->exit per index is exact
                             * ONLY if dst_exit_sym matches the same array symbol when both branches write dst!
                             * For diamond writes to the same array, emit both guarded facts directly against
                             * eastate[dsa] -> astate[dsa]. */
                            const char *val_s = NULL, *src_en = NULL;
                            if (pw->is_cp) {
                                const ScalarArr *ssa = &sarrs[pw->src_sa];
                                if (!contract_arr_all_valid(astate, ssa)) continue;
                                if (dsa->is_smt_arr) {
                                    src_en = materialize_slice_arr(arena, df, &sym_seq, ssa, astate);
                                    if (!src_en) continue;
                                } else if (!dsa->is_smt_arr && (ssa->is_smt_arr || dsa->len == ssa->len)) {
                                    const char *sm_src = materialize_slice_arr(arena, df, &sym_seq, ssa, astate);
                                    for (uint64_t ei = 0; ei < dsa->len; ++ei) {
                                        const char *esym = fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)ei);
                                        const char *in_r = fmt_arena(arena, "(and %s (and (bvule %s %s) (bvult %s %s)))",
                                                                     eff_non_empty, eff_lo, esym, esym, eff_hi);
                                        if (lp_step_abs > 1u) {
                                            const char *df_s = step_anchor
                                                ? fmt_arena(arena, "(bvsub %s %s)", step_anchor, esym)
                                                : fmt_arena(arena, "(bvsub %s %s)", esym, eff_lo);
                                            in_r = fmt_arena(arena, "(and %s (= (bvurem %s (_ bv%llu 64)) (_ bv0 64)))",
                                                             in_r, df_s, (unsigned long long)lp_step_abs);
                                        }
                                        if (pw->cond_op && pw->cond_rhs) {
                                            const char *cp = fmt_arena(arena, "(%s %s %s)", pw->cond_op, esym, pw->cond_rhs);
                                            if (pw->cond_neg) cp = fmt_arena(arena, "(not %s)", cp);
                                            in_r = fmt_arena(arena, "(and %s %s)", in_r, cp);
                                        }
                                        const char *sk = esym;
                                        if (src_rev_sum) sk = fmt_arena(arena, "(bvsub %s %s)", src_rev_sum, esym);
                                        else {
                                            if (dst_base_off && strcmp(dst_base_off, "(_ bv0 64)") != 0)
                                                sk = fmt_arena(arena, "(bvsub %s %s)", sk, dst_base_off);
                                            if (src_base_off && strcmp(src_base_off, "(_ bv0 64)") != 0)
                                                sk = fmt_arena(arena, "(bvadd %s %s)", src_base_off, sk);
                                        }
                                        const char *sv_expr = (!ssa->is_smt_arr && !src_rev_sum && !dst_base_off && !src_base_off)
                                            ? astate[ssa->elem_off + ei].sym
                                            : (sm_src ? fmt_arena(arena, "(select %s %s)", sm_src, sk) : NULL);
                                        if (!sv_expr) continue;
                                        const char *eq = pw->branch_id > 0
                                            ? fmt_arena(arena, "(=> %s (= %s %s))", in_r, eastate[dsa->elem_off + ei].sym, sv_expr)
                                            : fmt_arena(arena, "(= %s (ite %s %s %s))",
                                                        eastate[dsa->elem_off + ei].sym, in_r, sv_expr, astate[dsa->elem_off + ei].sym);
                                        if (strcmp(eff_g, "true") != 0)
                                            strvec_push_unique(&small_pfx_asserts, fmt_arena(arena, "(assert (=> (and %s %s) %s))\n", ep_sym, eff_g, eq));
                                        else
                                            strvec_push_unique(&small_pfx_asserts, fmt_arena(arena, "(assert (=> %s %s))\n", ep_sym, eq));
                                        if (bp_sym && b_eff_hi && pw->branch_id == 0) {
                                            const char *bin_r = b_eff_ne
                                                ? fmt_arena(arena, "(and %s (and (bvule %s %s) (bvult %s %s)))", b_eff_ne, b_eff_lo, esym, esym, b_eff_hi)
                                                : fmt_arena(arena, "(and (bvule %s %s) (bvult %s %s))", b_eff_lo, esym, esym, b_eff_hi);
                                            const char *beq = fmt_arena(arena, "(= %s (ite %s %s %s))",
                                                                        bastate[dsa->elem_off + ei].sym, bin_r, sv_expr, astate[dsa->elem_off + ei].sym);
                                            if (strcmp(eff_g, "true") != 0)
                                                strvec_push_unique(&small_pfx_asserts, fmt_arena(arena, "(assert (=> (and %s %s) %s))\n", bp_sym, eff_g, beq));
                                            else
                                                strvec_push_unique(&small_pfx_asserts, fmt_arena(arena, "(assert (=> %s %s))\n", bp_sym, beq));
                                        }
                                    }
                                    continue;
                                } else {
                                    continue;
                                }
                            } else if (pw->has_c == 1 && dsa->elem_sort.kind == DX_SORT_BV) {
                                uint64_t m = dsa->elem_sort.width >= 64 ? ~0ULL : ((1ULL << dsa->elem_sort.width) - 1ULL);
                                val_s = fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)(pw->cv & m), dsa->elem_sort.width);
                            } else if (pw->has_c == 2 && dsa->elem_sort.kind == DX_SORT_BOOL) {
                                val_s = pw->cv ? "true" : "false";
                            } else if (!pw->is_lin) {
                                val_s = coerce_sym_bv(arena, state[pw->inv_l], dsa->elem_sort);
                            }
                            if (!pw->is_cp && !pw->is_lin && !val_s) continue;
                            if (dsa->is_smt_arr) {
                                qavec_push(&qassums, (QuantAssum){
                                    .is_prefix_arr = 1, .pc_sym = ep_sym,
                                    .dst_exit_sym = eastate[dsa->elem_off].sym,
                                    .dst_entry_sym = astate[dsa->elem_off].sym,
                                    .lo_sym = eff_lo, .hi_excl_sym = eff_hi,
                                    .non_empty_sym = eff_non_empty,
                                    .guard_sym = eff_g,
                                    .is_copy = pw->is_cp,
                                    .src_entry_sym = src_en,
                                    .src_base_off = src_base_off,
                                    .dst_base_off = dst_base_off,
                                    .src_rev_sum = src_rev_sum,
                                    .step_abs = lp_step_abs > 1u ? lp_step_abs : 0u,
                                    .step_anchor_sym = step_anchor,
                                    .idx_cond_op = pw->cond_op,
                                    .idx_cond_rhs = pw->cond_rhs,
                                    .idx_cond_neg = pw->cond_neg,
                                    .is_partial_guard = (pw->branch_id > 0),
                                    .is_linear_fill = pw->is_lin,
                                    .lin_slope_sym = pw->lin_slope,
                                    .lin_offset_sym = pw->lin_off,
                                    .lin_cast_w = pw->is_lin ? dsa->elem_sort.width : 0u,
                                    .val_sym = val_s,
                                    .elem_sort = dsa->elem_sort
                                });
                                if (bp_sym && b_eff_hi && pw->branch_id == 0) {
                                    qavec_push(&qassums, (QuantAssum){
                                        .is_prefix_arr = 1, .pc_sym = bp_sym,
                                        .dst_exit_sym = bastate[dsa->elem_off].sym,
                                        .dst_entry_sym = astate[dsa->elem_off].sym,
                                        .lo_sym = b_eff_lo, .hi_excl_sym = b_eff_hi,
                                        .non_empty_sym = b_eff_ne,
                                        .guard_sym = eff_g,
                                        .is_copy = pw->is_cp,
                                        .src_entry_sym = src_en,
                                        .src_base_off = src_base_off,
                                        .dst_base_off = dst_base_off,
                                        .src_rev_sum = src_rev_sum,
                                        .is_linear_fill = pw->is_lin,
                                        .lin_slope_sym = pw->lin_slope,
                                        .lin_offset_sym = pw->lin_off,
                                        .lin_cast_w = pw->is_lin ? dsa->elem_sort.width : 0u,
                                        .val_sym = val_s,
                                        .elem_sort = dsa->elem_sort
                                    });
                                }
                            } else {
                                for (uint64_t ei = 0; ei < dsa->len; ++ei) {
                                    const char *esym = fmt_arena(arena, "(_ bv%llu 64)", (unsigned long long)ei);
                                    const char *in_r = fmt_arena(arena, "(and %s (and (bvule %s %s) (bvult %s %s)))",
                                                                 eff_non_empty, eff_lo, esym, esym, eff_hi);
                                    if (lp_step_abs > 1u) {
                                        const char *df_s = step_anchor
                                            ? fmt_arena(arena, "(bvsub %s %s)", step_anchor, esym)
                                            : fmt_arena(arena, "(bvsub %s %s)", esym, eff_lo);
                                        in_r = fmt_arena(arena, "(and %s (= (bvurem %s (_ bv%llu 64)) (_ bv0 64)))",
                                                         in_r, df_s, (unsigned long long)lp_step_abs);
                                    }
                                    if (pw->cond_op && pw->cond_rhs) {
                                        const char *cp = fmt_arena(arena, "(%s %s %s)", pw->cond_op, esym, pw->cond_rhs);
                                        if (pw->cond_neg) cp = fmt_arena(arena, "(not %s)", cp);
                                        in_r = fmt_arena(arena, "(and %s %s)", in_r, cp);
                                    }
                                    const char *ev_rhs = val_s;
                                    if (pw->is_lin) {
                                        const char *raw_v = fmt_arena(arena, "(bvadd %s (bvmul %s %s))",
                                                                      pw->lin_off, pw->lin_slope, esym);
                                        uint32_t cw = dsa->elem_sort.width;
                                        ev_rhs = (cw > 0 && cw < 64u)
                                            ? fmt_arena(arena, "((_ extract %u 0) %s)", cw - 1u, raw_v)
                                            : (cw > 64u ? fmt_arena(arena, "((_ %s %u) %s)",
                                                                    dsa->elem_sort.is_signed ? "sign_extend" : "zero_extend",
                                                                    cw - 64u, raw_v)
                                                        : raw_v);
                                    }
                                    const char *eq = pw->branch_id > 0
                                        ? fmt_arena(arena, "(=> %s (= %s %s))", in_r, eastate[dsa->elem_off + ei].sym, ev_rhs)
                                        : fmt_arena(arena, "(= %s (ite %s %s %s))",
                                                    eastate[dsa->elem_off + ei].sym, in_r, ev_rhs, astate[dsa->elem_off + ei].sym);
                                    if (strcmp(eff_g, "true") != 0)
                                        strvec_push_unique(&small_pfx_asserts, fmt_arena(arena, "(assert (=> (and %s %s) %s))\n", ep_sym, eff_g, eq));
                                    else
                                        strvec_push_unique(&small_pfx_asserts, fmt_arena(arena, "(assert (=> %s %s))\n", ep_sym, eq));
                                    if (bp_sym && b_eff_hi && pw->branch_id == 0) {
                                        const char *bin_r = b_eff_ne
                                            ? fmt_arena(arena, "(and %s (and (bvule %s %s) (bvult %s %s)))", b_eff_ne, b_eff_lo, esym, esym, b_eff_hi)
                                            : fmt_arena(arena, "(and (bvule %s %s) (bvult %s %s))", b_eff_lo, esym, esym, b_eff_hi);
                                        const char *beq = fmt_arena(arena, "(= %s (ite %s %s %s))",
                                                                    bastate[dsa->elem_off + ei].sym, bin_r, ev_rhs, astate[dsa->elem_off + ei].sym);
                                        if (strcmp(eff_g, "true") != 0)
                                            strvec_push_unique(&small_pfx_asserts, fmt_arena(arena, "(assert (=> (and %s %s) %s))\n", bp_sym, eff_g, beq));
                                        else
                                            strvec_push_unique(&small_pfx_asserts, fmt_arena(arena, "(assert (=> %s %s))\n", bp_sym, beq));
                                    }
                                }
                            }
                        }
                    }
                }
                free(pws);
            }

            int lp_step_wraps = 0;
            for (uint32_t si_b = 0; si_b < fn->blocks[lp->step_bb].inst_count; ++si_b) {
                if (fn->blocks[lp->step_bb].insts[si_b].op == MIR_OP_WRAP_BINOP)
                    lp_step_wraps = 1;
            }
            const char *iv_bound_b = asc
                ? fmt_arena(arena, "(%s %s %s)", le_op, lo_s, bstate[iv].sym)
                : fmt_arena(arena, "(%s %s %s)", le_op, bstate[iv].sym, lo_s);
            if (lp_step_abs > 1u && !iv_sort.is_signed &&
                (!lp_step_wraps || (lp_step_abs & (lp_step_abs - 1u)) == 0u) &&
                (iv_sort.width <= 64u || lp_step_abs <= UINT64_MAX)) {
                const char *st_bv = fmt_arena(arena, "(_ bv%llu %u)",
                                              (unsigned long long)lp_step_abs, iv_sort.width);
                const char *z_bv = fmt_arena(arena, "(_ bv0 %u)", iv_sort.width);
                const char *diff_bv = asc
                    ? fmt_arena(arena, "(bvsub %s %s)", bstate[iv].sym, lo_s)
                    : fmt_arena(arena, "(bvsub %s %s)", lo_s, bstate[iv].sym);
                iv_bound_b = fmt_arena(arena, "(and %s (= (bvurem %s %s) %s))",
                                       iv_bound_b, diff_bv, st_bv, z_bv);
            }
            char *bcond = prefix_bcond ? (char *)prefix_bcond : fmt_arena(arena, "_lind%u", sym_seq++);
            if (extra_bcond) {
                fprintf(df, "(define-fun %s () Bool (and %s (and %s (and (%s %s %s) %s))))\n",
                        bcond, pc_sym, iv_bound_b, cmp_op_s, bstate[iv].sym, hi_s, extra_bcond);
            } else {
                fprintf(df, "(define-fun %s () Bool (and %s (and %s (%s %s %s))))\n",
                        bcond, pc_sym, iv_bound_b, cmp_op_s, bstate[iv].sym, hi_s);
            }
            {
                uint32_t dst_b = lp->body_bb;
                if (in_cnt[dst_b] == in_cap[dst_b]) {
                    uint32_t nc = in_cap[dst_b] ? in_cap[dst_b] * 2 : 4;
                    EdgeState *ne = arena_alloc(arena, sizeof(*ne) * nc);
                    if (in_cnt[dst_b]) memcpy(ne, in_edges[dst_b], sizeof(*ne) * in_cnt[dst_b]);
                    in_edges[dst_b] = ne;
                    in_cap[dst_b] = nc;
                }
                unsigned char *mlsnap = lc ? arena_alloc(arena, lc) : NULL;
                if (lc) memcpy(mlsnap, mut_loan, lc);
                in_edges[dst_b][in_cnt[dst_b]++] = (EdgeState){
                    .from_bb = bi, .cond = bcond, .exit_state = bstate, .exit_fields = bfstate,
                    .exit_arrs = bastate, .exit_mut_loan = mlsnap
                };
            }

            char *econd = prefix_econd ? (char *)prefix_econd : fmt_arena(arena, "_lexit%u", sym_seq++);
            if (extra_econd) {
                fprintf(df, "(define-fun %s () Bool (and %s (and (not (%s %s %s)) %s)))\n",
                        econd, pc_sym, cmp_op_s, estate[iv].sym, hi_s, extra_econd);
            } else {
                fprintf(df, "(define-fun %s () Bool (and %s (not (%s %s %s))))\n",
                        econd, pc_sym, cmp_op_s, estate[iv].sym, hi_s);
            }
            for (uint32_t pi_a = 0; pi_a < small_pfx_asserts.count; ++pi_a)
                fputs(small_pfx_asserts.items[pi_a], df);
            strvec_free(&small_pfx_asserts);
            {
                uint32_t dst_b = lp->exit_bb;
                if (in_cnt[dst_b] == in_cap[dst_b]) {
                    uint32_t nc = in_cap[dst_b] ? in_cap[dst_b] * 2 : 4;
                    EdgeState *ne = arena_alloc(arena, sizeof(*ne) * nc);
                    if (in_cnt[dst_b]) memcpy(ne, in_edges[dst_b], sizeof(*ne) * in_cnt[dst_b]);
                    in_edges[dst_b] = ne;
                    in_cap[dst_b] = nc;
                }
                unsigned char *mlsnap = lc ? arena_alloc(arena, lc) : NULL;
                if (lc) memcpy(mlsnap, mut_loan, lc);
                in_edges[dst_b][in_cnt[dst_b]++] = (EdgeState){
                    .from_bb = bi, .cond = econd, .exit_state = estate, .exit_fields = efstate,
                    .exit_arrs = eastate, .exit_mut_loan = mlsnap
                };
            }
            continue;
        }

        if (t->kind == MIR_TERM_FAULT_RET) {
            /* Check struct @inv on mut/out params and globals on fault exits. */
            for (uint32_t pi = 0; pi < pc; ++pi) {
                if (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) {
                    uint32_t lid = fn->params[pi].local_id;
                    if (lid < lc && mir_type_has_inv(mod, fn->params[pi].type)) {
                        (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                             lid, fn->params[pi].type, 0, 0, tfields, tf_count, fstate,
                                             0, t->line, t->col, "fault return param");
                    }
                }
            }
            for (uint32_t li = 0; li < lc; ++li) {
                if (fn->locals[li].is_global && mir_type_has_inv(mod, fn->locals[li].type)) {
                    (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                         li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                         0, t->line, t->col, "fault return global");
                }
            }
            if (fn->assurance.is_strong_fault_rollback) {
                emit_rollback_obligations(arena, fn, lc, state, pvar_valid,
                                          tfields, tf_count, fstate,
                                          sarrs, sa_count, astate,
                                          pc_sym, t->line, t->col,
                                          &obs, &ob_cnt, &ob_cap);
            }
            if (t->has_ret_path) {
                MirTypeKind rk_fc = fn->ret_type ? fn->ret_type->kind : MIR_TY_VOID;
                if (rk_fc != MIR_TY_RESULT && rk_fc != MIR_TY_FAULT) {
                    DxSort esort;
                    if (t->ret_path.proj_count == 0 && t->ret_path.root_local < lc &&
                        state[t->ret_path.root_local].valid &&
                        bv_int_sort(fn->ret_type, &esort) && esort.kind == DX_SORT_BV) {
                        const char *cs = coerce_sym_bv(arena, state[t->ret_path.root_local], esort);
                        if (cs) {
                            PUSH_OB_EX(pc_sym, fmt_arena(arena, "(distinct %s (_ bv0 %u))", cs, esort.width),
                                       t->line, t->col, "fault_code", "err_code != 0",
                                       "err(code) error code may be 0 (forging ok(0) forbidden)",
                                       "return a strictly non-zero error code inside err(...)");
                        } else {
                            PUSH_OB_EX(pc_sym, "false", t->line, t->col, "fault_code", "err_code != 0",
                                       "err(code) error code sort unmodeled (must be non-zero)",
                                       "pass a modeled non-zero integer to err(...)");
                        }
                    } else {
                        PUSH_OB_EX(pc_sym, "false", t->line, t->col, "fault_code", "err_code != 0",
                                   "err(code) error code is unmodeled; cannot prove non-zero",
                                   "pass a modeled non-zero integer to err(...)");
                    }
                }
            }
            MirTypeKind rk = fn->ret_type ? fn->ret_type->kind : MIR_TY_VOID;
            int is_tagged_err = (rk == MIR_TY_RESULT || rk == MIR_TY_FAULT ||
                                 (fn->unique_mod_expr && strcmp(fn->unique_mod_expr, "OkEq") == 0));
            if (ens_node && !is_tagged_err) {
                PUSH_OB_EX(pc_sym, "false", t->line, t->col, "ensures", fn->ensures_expr,
                           fmt_arena(arena, "`return err(...)` cannot bypass @ensures(%s) on non-result/fault function",
                                     fn->ensures_expr),
                           "annotate with `@unique_mod(OkEq)` or return a normal value satisfying @ensures");
            }
            if (ens_err_node) {
                SubstVec rsv = {0};
                for (uint32_t pi = 0; pi < pc; ++pi) {
                    if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                    uint32_t lid = fn->params[pi].local_id;
                    if (fn->params[pi].type && fn->params[pi].type->kind == MIR_TY_STRUCT) continue;
                    if (contract_scalar_arr_info(fn->params[pi].type, NULL, NULL)) continue;
                    if (slice_param_sort(fn, &fn->params[pi], NULL)) continue;
                    DxSort psort;
                    if (!contract_val_sort(fn->params[pi].type, &psort)) continue;
                    const char *psym = (lid < lc && state[lid].valid) ? coerce_sym_bv(arena, state[lid], psort) : NULL;
                    if (!psym) {
                        char *pu = fmt_arena(arena, "_post_eu%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", pu);
                        dx_emit_sort(df, psort);
                        fputs(")\n", df);
                        psym = pu;
                    }
                    substvec_push(&rsv, fmt_arena(arena, "post_%s", fn->params[pi].name), psym, psort);
                }
                for (uint32_t fi = 0; fi < tf_count; ++fi) {
                    if (!tfields[fi].is_mut_param || tfields[fi].has_elem_idx) continue;
                    const char *fsym = fstate[fi].valid ? fstate[fi].sym : NULL;
                    if (!fsym) {
                        char *pu = fmt_arena(arena, "_post_efu%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", pu);
                        dx_emit_sort(df, tfields[fi].sort);
                        fputs(")\n", df);
                        fsym = pu;
                    }
                    substvec_push(&rsv,
                                  fmt_arena(arena, "post_%s__%s", tfields[fi].param_name, tfields[fi].field_name),
                                  fsym, tfields[fi].sort);
                }
                for (uint32_t si = 0; si < sa_count; ++si) {
                    if (!sarrs[si].is_param || !sarrs[si].name) continue;
                    push_arr_entry_subst(arena, &rsv, sarrs[si].name, &sarrs[si]);
                    if (!sarrs[si].is_mut_param) continue;
                    if (sarrs[si].is_smt_arr) {
                        SymVal ev = astate[sarrs[si].elem_off];
                        const char *psym = ev.valid ? ev.sym : NULL;
                        if (!psym) {
                            char *pu = fmt_arena(arena, "_post_eae%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", pu);
                            emit_smt_arr_sort(df, sarrs[si].elem_sort);
                            fputs(")\n", df);
                            psym = pu;
                        }
                        substvec_push(&rsv, fmt_arena(arena, "post_%s", sarrs[si].name), psym, sarrs[si].elem_sort);
                        if (sarrs[si].entry_len_sym) {
                            uint32_t slid = sarrs[si].local_id;
                            const char *cur_len = (slid < lc && state[slid].valid && state[slid].is_slice_len)
                                                      ? state[slid].sym
                                                      : sarrs[si].entry_len_sym;
                            substvec_push(&rsv, fmt_arena(arena, "post_%s__len", sarrs[si].name),
                                          cur_len, slice_len_sort);
                        }
                    } else {
                        const char **pels = arena_alloc(arena, sizeof(*pels) * sarrs[si].len);
                        for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                            SymVal ev = astate[sarrs[si].elem_off + k];
                            if (ev.valid) { pels[k] = ev.sym; continue; }
                            char *pu = fmt_arena(arena, "_post_eae%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", pu);
                            dx_emit_sort(df, sarrs[si].elem_sort);
                            fputs(")\n", df);
                            pels[k] = pu;
                        }
                        substvec_push_arr(&rsv, fmt_arena(arena, "post_%s", sarrs[si].name),
                                          pels, sarrs[si].len, sarrs[si].elem_sort);
                    }
                }
                int err_is_void = (!fn->ret_type || fn->ret_type->kind == MIR_TY_VOID ||
                                   (is_result_ret && err_ret_void));
                DxSort use_err_sort = is_result_ret ? err_ret_sort : ret_sort;
                const char *err_rs = NULL;
                int err_bound = 0, err_mismatch = 0;
                if (!err_is_void) {
                    if (t->has_ret_path && t->ret_path.proj_count == 0 && t->ret_path.root_local < lc) {
                        SymVal rv = state[t->ret_path.root_local];
                        if (is_result_ret && rv.is_result_val) {
                            if (rv.res_err_valid && rv.res_err_sym) {
                                SymVal tmp_e = { .sym = rv.res_err_sym, .sort = rv.res_err_sort, .valid = 1 };
                                err_rs = coerce_sym_bv(arena, tmp_e, use_err_sort);
                                if (!err_rs) err_mismatch = 1;
                                else err_bound = 2;
                            }
                        } else if (rv.valid) {
                            err_rs = coerce_sym_bv(arena, rv, use_err_sort);
                            if (!err_rs) err_mismatch = 1;
                            else err_bound = 2;
                        }
                    }
                    if (!err_rs && !err_mismatch) {
                        char *ret_u = fmt_arena(arena, "_ret_eu%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", ret_u);
                        dx_emit_sort(df, use_err_sort);
                        fputs(")\n", df);
                        err_rs = ret_u;
                        err_bound = 1;
                    }
                    if (err_rs) {
                        int p_has_ret = 0;
                        for (uint32_t pi2 = 0; pi2 < pc; ++pi2)
                            if (fn->params[pi2].name && !strcmp(fn->params[pi2].name, "ret")) p_has_ret = 1;
                        if (!p_has_ret) substvec_push(&rsv, "ret", err_rs, use_err_sort);
                        substvec_push(&rsv, "return", err_rs, use_err_sort);
                    }
                }
                if (err_mismatch) {
                    PUSH_OB_EX(pc_sym, "false", t->line, t->col, "ensures_err", fn->ensures_err_expr,
                               "return type mismatch checking @ensures_err",
                               "match the err(...) value type with the function signature");
                } else if (dx_has_forall(ens_err_node)) {
                    DxQuantOblig *qobs = NULL; uint32_t qcnt = 0, qcap = 0;
                    DxDefinedOb *edefs = NULL; uint32_t edcnt = 0, edcap = 0;
                    const char **sks = NULL; uint32_t skc = 0, skcap = 0;
                    char qerr[256] = "";
                    if (!dx_skolemize_forall_dyn(arena, ens_err_node, "v_", rsv.subs, rsv.count,
                                                 df, &sym_seq, "true", &qobs, &qcnt, &qcap,
                                                 &edefs, &edcnt, &edcap, &sks, &skc, &skcap, qerr, sizeof(qerr))) {
                        PUSH_OB_EX(pc_sym, "false", t->line, t->col, "ensures_err", fn->ensures_err_expr,
                                   fmt_arena(arena, "invalid forall in @ensures_err(%s): %s", fn->ensures_err_expr, qerr),
                                   "place forall(...) at top level, inside '&&', or on one side of '||' / implication");
                    } else {
                        if (qassums.count > 0) {
                            StrVec all_t = {0};
                            for (uint32_t si = 0; si < skc; ++si) strvec_push_unique(&all_t, sks[si]);
                            for (uint32_t ti2 = 0; ti2 < idx_terms.count; ++ti2) strvec_push_unique(&all_t, idx_terms.items[ti2]);
                            collect_dx_index_terms(arena, ens_err_node, rsv.subs, rsv.count, &all_t);
                            emit_quant_assums_at(arena, df, qassums.items, qassums.count, all_t.items, all_t.count, 1, err_buf, err_cap);
                            strvec_free(&all_t);
                        }
                        for (uint32_t di = 0; di < edcnt; ++di) {
                            const char *gpc = (!strcmp(edefs[di].guard_smt, "true"))
                                                  ? pc_sym : fmt_arena(arena, "(and %s %s)", pc_sym, edefs[di].guard_smt);
                            PUSH_OB_EX(gpc, edefs[di].smt_pred, t->line, t->col, edefs[di].kind, fn->ensures_err_expr,
                                       fmt_arena(arena, "%s (@ensures_err(%s))", edefs[di].desc, fn->ensures_err_expr),
                                       "guard division/modulo/shift/index inside @ensures_err(...)");
                        }
                        for (uint32_t qi = 0; qi < qcnt; ++qi) {
                            const char *gpc = (!strcmp(qobs[qi].guard_smt, "true"))
                                                  ? pc_sym : fmt_arena(arena, "(and %s %s)", pc_sym, qobs[qi].guard_smt);
                            PUSH_OB_EX(gpc, qobs[qi].cond_smt, t->line, t->col, "ensures_err", fn->ensures_err_expr,
                                       fmt_arena(arena, "error postcondition @ensures_err(%s) may be violated", fn->ensures_err_expr),
                                       "fix error rollback/value or adjust @requires(...)");
                        }
                    }
                    free(qobs); free(sks);
                } else {
                    if (qassums.count > 0) {
                        StrVec all_t = {0};
                        for (uint32_t ti2 = 0; ti2 < idx_terms.count; ++ti2) strvec_push_unique(&all_t, idx_terms.items[ti2]);
                        collect_dx_index_terms(arena, ens_err_node, rsv.subs, rsv.count, &all_t);
                        emit_quant_assums_at(arena, df, qassums.items, qassums.count, all_t.items, all_t.count, 1, err_buf, err_cap);
                        strvec_free(&all_t);
                    }
                    DxDefinedOb *edefs = NULL; uint32_t edcnt = 0;
                    dx_collect_definedness(arena, ens_err_node, "v_", rsv.subs, rsv.count, "true", &edefs, &edcnt);
                    for (uint32_t di = 0; di < edcnt; ++di) {
                        const char *gpc = (!strcmp(edefs[di].guard_smt, "true"))
                                              ? pc_sym
                                              : fmt_arena(arena, "(and %s %s)", pc_sym, edefs[di].guard_smt);
                        PUSH_OB_EX(gpc, edefs[di].smt_pred, t->line, t->col, edefs[di].kind, fn->ensures_err_expr,
                                   fmt_arena(arena, "%s (@ensures_err(%s))", edefs[di].desc, fn->ensures_err_expr),
                                   "guard division/modulo/shift/index inside @ensures_err(...)");
                    }
                    char *es = dx_to_smt_str(arena, ens_err_node, rsv.subs, rsv.count);
                    PUSH_OB_EX(pc_sym, es, t->line, t->col, "ensures_err", fn->ensures_err_expr,
                               err_bound == 1
                                   ? fmt_arena(arena, "error postcondition @ensures_err(%s) violated on unmodeled fault return",
                                               fn->ensures_err_expr)
                                   : fmt_arena(arena, "error postcondition @ensures_err(%s) may be violated",
                                               fn->ensures_err_expr),
                               err_bound == 1
                                   ? "return a modeled error value satisfying @ensures_err"
                                   : "fix error rollback/value or adjust @requires(...)");
                }
                substvec_free(&rsv);
            }
        } else if (t->kind == MIR_TERM_RET) {
            /* Check refinement type on returned value. */
            if (fn->ret_refinement && t->has_ret_path && t->ret_path.proj_count == 0 &&
                t->ret_path.root_local < lc) {
                emit_refinement_cond(arena, mod, fn->ret_refinement, state[t->ret_path.root_local],
                                     df, &obs, &ob_cnt, &ob_cap, pc_sym, 0,
                                     t->line, t->col, "return value", err_buf, err_cap);
            }
            /* Check struct @inv on return value, mut/out params, and globals on normal exit. */
            if (t->has_ret_path && t->ret_path.proj_count == 0 && t->ret_path.root_local < lc &&
                mir_type_has_inv(mod, fn->ret_type)) {
                (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                     t->ret_path.root_local, fn->ret_type, 0, 0,
                                     tfields, tf_count, fstate, 0, t->line, t->col, "return value");
            }
            for (uint32_t pi = 0; pi < pc; ++pi) {
                if (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) {
                    uint32_t lid = fn->params[pi].local_id;
                    if (lid < lc && mir_type_has_inv(mod, fn->params[pi].type)) {
                        (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                             lid, fn->params[pi].type, 0, 0, tfields, tf_count, fstate,
                                             0, t->line, t->col, "return param");
                    }
                }
            }
            for (uint32_t li = 0; li < lc; ++li) {
                if (fn->locals[li].is_global && mir_type_has_inv(mod, fn->locals[li].type)) {
                    (void)emit_local_inv(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap, pc_sym,
                                         li, fn->locals[li].type, 0, 0, tfields, tf_count, fstate,
                                         0, t->line, t->col, "return global");
                }
            }
            int res_tag_state = 3; /* 0=err, 1=ok, 2=symbolic, 3=unmodeled */
            SymVal res_ret_sv = {0};
            const MirType *res_ret_ty = NULL;
            if (is_result_ret && t->has_ret_path && t->ret_path.proj_count == 0 &&
                t->ret_path.root_local < lc) {
                res_ret_sv = state[t->ret_path.root_local];
                res_ret_ty = fn->locals[t->ret_path.root_local].type;
                if (res_ret_ty && res_ret_ty->kind != MIR_TY_RESULT) {
                    res_tag_state = 1;
                } else if (res_ret_sv.valid && res_ret_sv.is_result_val && res_ret_sv.sym) {
                    if (!strcmp(res_ret_sv.sym, "(_ bv1 64)")) res_tag_state = 1;
                    else if (!strcmp(res_ret_sv.sym, "(_ bv0 64)")) res_tag_state = 0;
                    else res_tag_state = 2;
                }
            }
            if (fn->assurance.is_strong_fault_rollback && is_result_ret && res_tag_state != 1) {
                const char *rb_pc = (res_tag_state == 2)
                                        ? fmt_arena(arena, "(and %s (= %s (_ bv0 64)))", pc_sym, res_ret_sv.sym)
                                        : pc_sym;
                emit_rollback_obligations(arena, fn, lc, state, pvar_valid,
                                          tfields, tf_count, fstate,
                                          sarrs, sa_count, astate,
                                          rb_pc, t->line, t->col,
                                          &obs, &ob_cnt, &ob_cap);
            }
            if (ens_node || ens_ok_node || (is_result_ret && ens_err_node)) {
                SubstVec rsv = {0};

                for (uint32_t pi = 0; pi < pc; ++pi) {
                    if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                    uint32_t lid = fn->params[pi].local_id;
                    if (fn->params[pi].type && fn->params[pi].type->kind == MIR_TY_VEC) {
                        uint32_t vlid = fn->params[pi].local_id;
                        DxSort ls = slice_len_sort;
                        const char *vlen = (vlid < lc && state[vlid].vec_len) ? state[vlid].vec_len : NULL;
                        const char *vcap = (vlid < lc && state[vlid].vec_cap) ? state[vlid].vec_cap : NULL;
                        if (!vlen) {
                            char *pu = fmt_arena(arena, "_post_evl%u", sym_seq++);
                            fprintf(df, "(declare-const %s (_ BitVec 64))\n", pu);
                            vlen = pu;
                        }
                        if (!vcap) {
                            char *pu = fmt_arena(arena, "_post_evc%u", sym_seq++);
                            fprintf(df, "(declare-const %s (_ BitVec 64))\n", pu);
                            vcap = pu;
                        }
                        substvec_push(&rsv, fmt_arena(arena, "post_%s__len", fn->params[pi].name), vlen, ls);
                        substvec_push(&rsv, fmt_arena(arena, "post_%s__cap", fn->params[pi].name), vcap, ls);
                        continue;
                    }
                    if (fn->params[pi].type && fn->params[pi].type->kind == MIR_TY_STRUCT) continue;
                    if (contract_scalar_arr_info(fn->params[pi].type, NULL, NULL)) continue;
                    if (slice_param_sort(fn, &fn->params[pi], NULL)) continue;
                    DxSort psort;
                    if (!contract_val_sort(fn->params[pi].type, &psort)) continue;
                    const char *psym = NULL;
                    if (lid < lc && state[lid].valid)
                        psym = coerce_sym_bv(arena, state[lid], psort);
                    if (!psym) {
                        char *pu = fmt_arena(arena, "_post_u%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", pu);
                        dx_emit_sort(df, psort);
                        fputs(")\n", df);
                        psym = pu;
                    }
                    substvec_push(&rsv, fmt_arena(arena, "post_%s", fn->params[pi].name), psym, psort);
                }
                for (uint32_t fi = 0; fi < tf_count; ++fi) {
                    if (!tfields[fi].is_mut_param || tfields[fi].has_elem_idx) continue;
                    const char *fsym = fstate[fi].valid ? fstate[fi].sym : NULL;
                    if (!fsym) {
                        char *pu = fmt_arena(arena, "_post_fu%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", pu);
                        dx_emit_sort(df, tfields[fi].sort);
                        fputs(")\n", df);
                        fsym = pu;
                    }
                    substvec_push(&rsv,
                                  fmt_arena(arena, "post_%s__%s", tfields[fi].param_name, tfields[fi].field_name),
                                  fsym, tfields[fi].sort);
                }
                for (uint32_t si = 0; si < sa_count; ++si) {
                    if (!sarrs[si].is_param || !sarrs[si].name) continue;
                    push_arr_entry_subst(arena, &rsv, sarrs[si].name, &sarrs[si]);
                    if (!sarrs[si].is_mut_param) continue;
                    if (sarrs[si].is_smt_arr) {
                        SymVal ev = astate[sarrs[si].elem_off];
                        const char *psym = ev.valid ? ev.sym : NULL;
                        if (!psym) {
                            char *pu = fmt_arena(arena, "_post_ae%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", pu);
                            emit_smt_arr_sort(df, sarrs[si].elem_sort);
                            fputs(")\n", df);
                            psym = pu;
                        }
                        substvec_push(&rsv, fmt_arena(arena, "post_%s", sarrs[si].name), psym, sarrs[si].elem_sort);
                        if (sarrs[si].entry_len_sym) {
                            uint32_t slid = sarrs[si].local_id;
                            const char *cur_len = (slid < lc && state[slid].valid && state[slid].is_slice_len)
                                                      ? state[slid].sym
                                                      : sarrs[si].entry_len_sym;
                            substvec_push(&rsv, fmt_arena(arena, "post_%s__len", sarrs[si].name),
                                          cur_len, slice_len_sort);
                        }
                    } else {
                        const char **pels = arena_alloc(arena, sizeof(*pels) * sarrs[si].len);
                        for (uint64_t k = 0; k < sarrs[si].len; ++k) {
                            SymVal ev = astate[sarrs[si].elem_off + k];
                            if (ev.valid) { pels[k] = ev.sym; continue; }
                            char *pu = fmt_arena(arena, "_post_ae%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", pu);
                            dx_emit_sort(df, sarrs[si].elem_sort);
                            fputs(")\n", df);
                            pels[k] = pu;
                        }
                        substvec_push_arr(&rsv, fmt_arena(arena, "post_%s", sarrs[si].name),
                                          pels, sarrs[si].len, sarrs[si].elem_sort);
                    }
                }

                const DxNode *p_nodes[3] = { ens_node, ens_ok_node, is_result_ret ? ens_err_node : NULL };
                const char *p_exprs[3] = { fn->ensures_expr, fn->ensures_ok_expr, fn->ensures_err_expr };
                const char *p_kinds[3] = { "ensures", "ensures_ok", "ensures_err" };
                const char *p_labels[3] = { "@ensures", "@ensures_ok", "@ensures_err" };
                int p_has_ret = 0;
                for (uint32_t pi2 = 0; pi2 < pc; ++pi2)
                    if (fn->params[pi2].name && !strcmp(fn->params[pi2].name, "ret")) p_has_ret = 1;
                int ret_bound = 0;
                const char *ret_sym_use = NULL;
                int ret_mismatch = 0;
                int ret_slice_bound = 0;
                const char *ret_arr_sym = NULL, *ret_arr_base = NULL;
                DxSort ret_arr_sort = {0};
                if (!is_result_ret && fn->ret_type && fn->ret_type->kind != MIR_TY_VOID) {
                    if (!t->has_ret_path || t->ret_path.proj_count != 0 ||
                        t->ret_path.root_local >= lc || !state[t->ret_path.root_local].valid) {
                        char *ret_u = fmt_arena(arena, "_ret_u%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", ret_u);
                        dx_emit_sort(df, ret_sort);
                        fputs(")\n", df);
                        ret_sym_use = ret_u;
                        ret_bound = 1;
                    } else {
                        const char *rs = coerce_sym_bv(arena, state[t->ret_path.root_local], ret_sort);
                        if (!rs) ret_mismatch = 1;
                        else { ret_sym_use = rs; ret_bound = 2; }
                    }
                    if ((fn->ret_type->kind == MIR_TY_VIEW_SLICE || fn->ret_type->kind == MIR_TY_STRIDE) &&
                        t->has_ret_path) {
                        const char *length = known_slice_len(arena, fn, state, &t->ret_path);
                        if (length) {
                            substvec_push(&rsv, "return__len", length, slice_len_sort);
                            if (!p_has_ret) substvec_push(&rsv, "ret__len", length, slice_len_sort);
                        }
                        if (fn->ret_type->kind == MIR_TY_VIEW_SLICE &&
                            (dx_node_indexes_var(ens_node, "return") || dx_node_indexes_var(ens_ok_node, "return") ||
                             (!p_has_ret && (dx_node_indexes_var(ens_node, "ret") || dx_node_indexes_var(ens_ok_node, "ret"))))) {
                            const char *rarr = NULL, *rbase = NULL;
                            DxSort resort = {0};
                            uint32_t rsa = UINT32_MAX;
                            if (!slice_meta_from_src(arena, df, &sym_seq, fn, state, sarrs, sa_count, astate,
                                                     &t->ret_path, &rarr, &resort, &rbase, &rsa)) {
                                if (contract_val_sort(fn->ret_type->inner, &resort)) {
                                    char *ru = fmt_arena(arena, "_ret_arr_u%u", sym_seq++);
                                    fprintf(df, "(declare-const %s ", ru);
                                    emit_smt_arr_sort(df, resort);
                                    fputs(")\n", df);
                                    rarr = ru;
                                    rbase = "(_ bv0 64)";
                                }
                            }
                            if (rarr) {
                                ret_arr_sym = rarr;
                                ret_arr_base = rbase;
                                ret_arr_sort = resort;
                                substvec_push_slice(&rsv, "return", rarr, rbase, resort);
                                if (!p_has_ret) substvec_push_slice(&rsv, "ret", rarr, rbase, resort);
                                ret_slice_bound = 1;
                            }
                        }
                    }
                    if (ret_sym_use && !ret_slice_bound) {
                        if (!p_has_ret) substvec_push(&rsv, "ret", ret_sym_use, ret_sort);
                        substvec_push(&rsv, "return", ret_sym_use, ret_sort);
                    }
                    if (fn->ret_type->kind == MIR_TY_STRUCT && t->has_ret_path &&
                        t->ret_path.proj_count == 0 && t->ret_path.root_local < lc) {
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != t->ret_path.root_local ||
                                tfields[fi].has_elem_idx || !fstate[fi].valid) continue;
                            substvec_push(&rsv,
                                          fmt_arena(arena, "return__%s", tfields[fi].field_name),
                                          fstate[fi].sym, tfields[fi].sort);
                            if (!p_has_ret)
                                substvec_push(&rsv,
                                              fmt_arena(arena, "ret__%s", tfields[fi].field_name),
                                              fstate[fi].sym, tfields[fi].sort);
                        }
                    }
                } else if (is_result_ret && ens_node) {
                    if (!t->has_ret_path || t->ret_path.proj_count != 0 ||
                        t->ret_path.root_local >= lc || !state[t->ret_path.root_local].valid) {
                        char *ret_u = fmt_arena(arena, "_ret_u%u", sym_seq++);
                        fprintf(df, "(declare-const %s ", ret_u);
                        dx_emit_sort(df, ret_sort);
                        fputs(")\n", df);
                        ret_sym_use = ret_u;
                        ret_bound = 1;
                    } else {
                        const char *rs = coerce_sym_bv(arena, state[t->ret_path.root_local], ret_sort);
                        if (!rs) ret_mismatch = 1;
                        else { ret_sym_use = rs; ret_bound = 2; }
                    }
                }
                (void)ret_arr_sym; (void)ret_arr_base; (void)ret_arr_sort;
                uint32_t post_ob_start = ob_cnt;
                const char *post_model_decls = NULL;
                {
                    char *mdb = NULL; size_t mdsz = 0;
                    FILE *mdf = open_memstream(&mdb, &mdsz);
                    if (mdf) {
                        for (uint32_t pi_m = 0; pi_m < pc; ++pi_m) {
                            if ((fn->params[pi_m].mode != MIR_MODE_MUT && fn->params[pi_m].mode != MIR_MODE_OUT) ||
                                !fn->params[pi_m].name) continue;
                            uint32_t lid = fn->params[pi_m].local_id;
                            if (lid >= lc || !state[lid].valid) continue;
                            if (fn->params[pi_m].type && fn->params[pi_m].type->kind == MIR_TY_STRUCT) continue;
                            if (contract_scalar_arr_info(fn->params[pi_m].type, NULL, NULL)) continue;
                            if (slice_param_sort(fn, &fn->params[pi_m], NULL)) continue;
                            DxSort psort;
                            if (!contract_val_sort(fn->params[pi_m].type, &psort)) continue;
                            fprintf(mdf, "(declare-const v_post_%s ", fn->params[pi_m].name);
                            dx_emit_sort(mdf, psort);
                            fprintf(mdf, ")\n(assert (= v_post_%s %s))\n", fn->params[pi_m].name, state[lid].sym);
                        }
                        fclose(mdf);
                        if (mdsz > 0 && mdb) post_model_decls = arena_strdup(arena, mdb);
                        free(mdb);
                    }
                }
                uint32_t base_rsv_cnt = rsv.count;
                for (int pi_e = 0; pi_e < 3; ++pi_e) {
                    if (!p_nodes[pi_e]) continue;
                    rsv.count = base_rsv_cnt;
                    const char *use_pc = pc_sym;
                    int use_is_void = (!fn->ret_type || fn->ret_type->kind == MIR_TY_VOID);
                    DxSort use_ret_sort = ret_sort;
                    const char *use_ret_sym = ret_sym_use;
                    int use_ret_bound = ret_bound;
                    int use_ret_mismatch = ret_mismatch;
                    if (is_result_ret) {
                        if (pi_e == 0) {
                            if (use_ret_sym) {
                                if (!p_has_ret) substvec_push(&rsv, "ret", use_ret_sym, use_ret_sort);
                                substvec_push(&rsv, "return", use_ret_sym, use_ret_sort);
                            }
                        } else if (pi_e == 1) {
                            if (res_tag_state == 0) continue;
                            if (res_tag_state == 2)
                                use_pc = fmt_arena(arena, "(and %s (= %s (_ bv1 64)))", pc_sym, res_ret_sv.sym);
                            use_is_void = ok_ret_void;
                            use_ret_sort = ok_ret_sort;
                            use_ret_sym = NULL;
                            use_ret_bound = 0;
                            use_ret_mismatch = 0;
                            if (!use_is_void) {
                                if (res_tag_state == 1 && res_ret_ty && res_ret_ty->kind != MIR_TY_RESULT && res_ret_sv.valid) {
                                    use_ret_sym = coerce_sym_bv(arena, res_ret_sv, use_ret_sort);
                                    if (!use_ret_sym) use_ret_mismatch = 1;
                                    else use_ret_bound = 2;
                                } else if (res_ret_sv.is_result_val && res_ret_sv.res_ok_valid && res_ret_sv.res_ok_sym) {
                                    SymVal tmp_o = { .sym = res_ret_sv.res_ok_sym, .sort = res_ret_sv.res_ok_sort, .valid = 1 };
                                    use_ret_sym = coerce_sym_bv(arena, tmp_o, use_ret_sort);
                                    if (!use_ret_sym) use_ret_mismatch = 1;
                                    else use_ret_bound = 2;
                                } else if (res_ret_sv.is_result_val && res_ret_sv.res_ok_ns) {
                                    bind_res_nonscalar_subst(arena, &rsv, res_ret_sv.res_ok_ns, !p_has_ret);
                                    use_ret_bound = 2;
                                } else {
                                    char *ret_u = fmt_arena(arena, "_ret_ou%u", sym_seq++);
                                    fprintf(df, "(declare-const %s ", ret_u);
                                    dx_emit_sort(df, use_ret_sort);
                                    fputs(")\n", df);
                                    use_ret_sym = ret_u;
                                    use_ret_bound = 1;
                                }
                                if (use_ret_sym) {
                                    if (!p_has_ret) substvec_push(&rsv, "ret", use_ret_sym, use_ret_sort);
                                    substvec_push(&rsv, "return", use_ret_sym, use_ret_sort);
                                }
                            }
                        } else {
                            if (res_tag_state == 1) continue;
                            if (res_tag_state == 2)
                                use_pc = fmt_arena(arena, "(and %s (= %s (_ bv0 64)))", pc_sym, res_ret_sv.sym);
                            use_is_void = err_ret_void;
                            use_ret_sort = err_ret_sort;
                            use_ret_sym = NULL;
                            use_ret_bound = 0;
                            use_ret_mismatch = 0;
                            if (!use_is_void) {
                                if (res_ret_sv.is_result_val && res_ret_sv.res_err_valid && res_ret_sv.res_err_sym) {
                                    SymVal tmp_e = { .sym = res_ret_sv.res_err_sym, .sort = res_ret_sv.res_err_sort, .valid = 1 };
                                    use_ret_sym = coerce_sym_bv(arena, tmp_e, use_ret_sort);
                                    if (!use_ret_sym) use_ret_mismatch = 1;
                                    else use_ret_bound = 2;
                                } else if (res_ret_sv.is_result_val && res_ret_sv.res_err_ns) {
                                    bind_res_nonscalar_subst(arena, &rsv, res_ret_sv.res_err_ns, !p_has_ret);
                                    use_ret_bound = 2;
                                } else {
                                    char *ret_u = fmt_arena(arena, "_ret_eu%u", sym_seq++);
                                    fprintf(df, "(declare-const %s ", ret_u);
                                    dx_emit_sort(df, use_ret_sort);
                                    fputs(")\n", df);
                                    use_ret_sym = ret_u;
                                    use_ret_bound = 1;
                                }
                                if (use_ret_sym) {
                                    if (!p_has_ret) substvec_push(&rsv, "ret", use_ret_sym, use_ret_sort);
                                    substvec_push(&rsv, "return", use_ret_sym, use_ret_sort);
                                }
                            }
                        }
                    }
                    if (dx_has_exists(p_nodes[pi_e]) && !dx_has_forall(p_nodes[pi_e])) {
                        StrVec all_t = {0};
                        for (uint32_t ti2 = 0; ti2 < idx_terms.count; ++ti2) strvec_push_unique(&all_t, idx_terms.items[ti2]);
                        collect_dx_index_terms(arena, p_nodes[pi_e], rsv.subs, rsv.count, &all_t);
                        if (use_ret_sym && use_ret_sort.kind == DX_SORT_BV)
                            strvec_push_unique(&all_t, use_ret_sort.width == 64 ? use_ret_sym
                                                                                : fmt_arena(arena, "((_ zero_extend %u) %s)", 64u - use_ret_sort.width, use_ret_sym));
                        if (qassums.count > 0)
                            emit_quant_assums_at(arena, df, qassums.items, qassums.count, all_t.items, all_t.count, 1, err_buf, err_cap);
                        char *ex_cond = NULL;
                        char qerr[256] = "";
                        if (!dx_emit_exists_witness_or(arena, p_nodes[pi_e], "v_", rsv.subs, rsv.count,
                                                       all_t.items, all_t.count, &ex_cond, qerr, sizeof(qerr))) {
                            PUSH_OB_EX(use_pc, "false", t->line, t->col, p_kinds[pi_e], p_exprs[pi_e],
                                       fmt_arena(arena, "invalid exists in %s(%s): %s", p_labels[pi_e], p_exprs[pi_e], qerr),
                                       "place exists(...) at top level or inside '&&'/'||' (use Lean otherwise)");
                        } else {
                            PUSH_OB_EX(use_pc, ex_cond, t->line, t->col, p_kinds[pi_e], p_exprs[pi_e],
                                       fmt_arena(arena, "existential postcondition %s(%s) could not find a witness", p_labels[pi_e], p_exprs[pi_e]),
                                       "ensure a touched index, endpoint, or return value witnesses the exists(...), or prove it in Lean");
                        }
                        strvec_free(&all_t);
                        continue;
                    }
                    if (dx_has_forall(p_nodes[pi_e])) {
                        DxQuantOblig *qobs = NULL; uint32_t qcnt = 0, qcap = 0;
                        DxDefinedOb *defs = NULL; uint32_t dcnt = 0, dcap = 0;
                        const char **sks = NULL; uint32_t skc = 0, skcap = 0;
                        char qerr[256] = "";
                        if (!dx_skolemize_forall_dyn(arena, p_nodes[pi_e], "v_", rsv.subs, rsv.count,
                                                     df, &sym_seq, "true", &qobs, &qcnt, &qcap,
                                                     &defs, &dcnt, &dcap, &sks, &skc, &skcap, qerr, sizeof(qerr))) {
                            PUSH_OB_EX(use_pc, "false", t->line, t->col, p_kinds[pi_e], p_exprs[pi_e],
                                       fmt_arena(arena, "invalid forall in %s(%s): %s", p_labels[pi_e], p_exprs[pi_e], qerr),
                                       "place forall(...) at top level, inside '&&', or on one side of '||' / implication (use Lean for negated/disjunctive quantifiers)");
                        } else {
                            if (qassums.count > 0) {
                                StrVec all_t = {0};
                                for (uint32_t si = 0; si < skc; ++si) {
                                    strvec_push_unique(&all_t, sks[si]);
                                    for (uint32_t ri = 0; ri < rsv.count; ++ri) {
                                        if (rsv.subs[ri].expr && rsv.subs[ri].expr->arr_base_off &&
                                            (!strcmp(rsv.subs[ri].name, "return") || !strcmp(rsv.subs[ri].name, "ret"))) {
                                            strvec_push_unique(&all_t,
                                                fmt_arena(arena, "(bvadd %s %s)", rsv.subs[ri].expr->arr_base_off, sks[si]));
                                            break;
                                        }
                                    }
                                }
                                for (uint32_t ti2 = 0; ti2 < idx_terms.count; ++ti2) strvec_push_unique(&all_t, idx_terms.items[ti2]);
                                collect_dx_index_terms(arena, p_nodes[pi_e], rsv.subs, rsv.count, &all_t);
                                emit_quant_assums_at(arena, df, qassums.items, qassums.count, all_t.items, all_t.count, 1, err_buf, err_cap);
                                strvec_free(&all_t);
                            }
                            for (uint32_t di = 0; di < dcnt; ++di) {
                                const char *gpc = (!strcmp(defs[di].guard_smt, "true"))
                                                      ? use_pc : fmt_arena(arena, "(and %s %s)", use_pc, defs[di].guard_smt);
                                PUSH_OB_EX(gpc, defs[di].smt_pred, t->line, t->col, defs[di].kind, p_exprs[pi_e],
                                           fmt_arena(arena, "%s (%s)", defs[di].desc, p_exprs[pi_e]),
                                           "guard division/modulo/shift/index inside the specification expression");
                            }
                            if (use_ret_mismatch) {
                                PUSH_OB_EX(use_pc, "false", t->line, t->col, p_kinds[pi_e], p_exprs[pi_e],
                                           fmt_arena(arena, "return type mismatch checking %s", p_labels[pi_e]),
                                           "match the return expression type with the function signature");
                            } else {
                                for (uint32_t qi = 0; qi < qcnt; ++qi) {
                                    const char *gpc = (!strcmp(qobs[qi].guard_smt, "true"))
                                                          ? use_pc : fmt_arena(arena, "(and %s %s)", use_pc, qobs[qi].guard_smt);
                                    PUSH_OB_EX(gpc, qobs[qi].cond_smt, t->line, t->col, p_kinds[pi_e], p_exprs[pi_e],
                                               fmt_arena(arena, "postcondition %s(%s) may be violated", p_labels[pi_e], p_exprs[pi_e]),
                                               "fix the implementation or strengthen @requires(...) / loop invariants");
                                }
                            }
                        }
                        free(qobs); free(sks);
                        continue;
                    }
                    if (qassums.count > 0) {
                        StrVec all_t = {0};
                        for (uint32_t ti2 = 0; ti2 < idx_terms.count; ++ti2) strvec_push_unique(&all_t, idx_terms.items[ti2]);
                        collect_dx_index_terms(arena, p_nodes[pi_e], rsv.subs, rsv.count, &all_t);
                        emit_quant_assums_at(arena, df, qassums.items, qassums.count, all_t.items, all_t.count, 1, err_buf, err_cap);
                        strvec_free(&all_t);
                    }
                    {
                        DxDefinedOb *defs = NULL; uint32_t dcnt = 0;
                        dx_collect_definedness(arena, p_nodes[pi_e], "v_", rsv.subs, rsv.count, "true", &defs, &dcnt);
                        for (uint32_t di = 0; di < dcnt; ++di) {
                            const char *gpc = (!strcmp(defs[di].guard_smt, "true"))
                                                  ? use_pc
                                                  : fmt_arena(arena, "(and %s %s)", use_pc, defs[di].guard_smt);
                            PUSH_OB_EX(gpc, defs[di].smt_pred, t->line, t->col, defs[di].kind, p_exprs[pi_e],
                                       fmt_arena(arena, "%s (%s)", defs[di].desc, p_exprs[pi_e]),
                                       "guard division/modulo/shift/index inside the specification expression");
                        }
                    }
                    if (use_is_void) {
                        char *es = dx_to_smt_str(arena, p_nodes[pi_e], rsv.subs, rsv.count);
                        PUSH_OB_EX(use_pc, es, t->line, t->col, p_kinds[pi_e], p_exprs[pi_e],
                                   fmt_arena(arena, "postcondition %s(%s) may be violated", p_labels[pi_e], p_exprs[pi_e]),
                                   "fix the function implementation or strengthen @requires(...) to satisfy the postcondition");
                    } else if (use_ret_mismatch) {
                        PUSH_OB_EX(use_pc, "false", t->line, t->col, p_kinds[pi_e], p_exprs[pi_e],
                                   fmt_arena(arena, "return type mismatch checking %s", p_labels[pi_e]),
                                   "match the return expression type with the function signature");
                    } else if (use_ret_bound == 1) {
                        char *es = dx_to_smt_str(arena, p_nodes[pi_e], rsv.subs, rsv.count);
                        PUSH_OB_EX(use_pc, es, t->line, t->col, p_kinds[pi_e], p_exprs[pi_e],
                                   fmt_arena(arena, "postcondition %s(%s) violated on unmodeled return value",
                                             p_labels[pi_e], p_exprs[pi_e]),
                                   "return a modeled scalar value that satisfies the postcondition");
                    } else {
                        char *es = dx_to_smt_str(arena, p_nodes[pi_e], rsv.subs, rsv.count);
                        PUSH_OB_EX(use_pc, es, t->line, t->col, p_kinds[pi_e], p_exprs[pi_e],
                                   fmt_arena(arena, "postcondition %s(%s) may be violated", p_labels[pi_e], p_exprs[pi_e]),
                                   "fix the return value or add preconditions in @requires(...)");
                    }
                }
                if (post_model_decls) {
                    for (uint32_t oi_m = post_ob_start; oi_m < ob_cnt; ++oi_m)
                        obs[oi_m].model_decls = post_model_decls;
                }
                substvec_free(&rsv);
            }
        } else if (t->kind == MIR_TERM_BR && t->target < nb) {
            int be_li = find_backedge_loop(loops, loop_cnt, bi, t->target);
            if (be_li >= 0) {
                NaturalLoop *blp = &loops[be_li];
                uint32_t bln = t->line ? t->line : fn->line;
                check_loop_backedge(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap,
                                    pc_sym, blp, state, tfields, tf_count, fstate,
                                    sarrs, sa_count, astate,
                                    qassums.items, qassums.count, idx_terms.items, idx_terms.count, &sym_seq,
                                    check_total, bln, t->col, err_buf, err_cap);
            } else {
                uint32_t dst_b = t->target;
                if (in_cnt[dst_b] == in_cap[dst_b]) {
                    uint32_t nc = in_cap[dst_b] ? in_cap[dst_b] * 2 : 4;
                    EdgeState *ne = arena_alloc(arena, sizeof(*ne) * nc);
                    if (in_cnt[dst_b]) memcpy(ne, in_edges[dst_b], sizeof(*ne) * in_cnt[dst_b]);
                    in_edges[dst_b] = ne;
                    in_cap[dst_b] = nc;
                }
                SymVal *snap = lc ? arena_alloc(arena, sizeof(*snap) * lc) : NULL;
                if (lc) memcpy(snap, state, sizeof(*snap) * lc);
                SymVal *fsnap = tf_count ? arena_alloc(arena, sizeof(*fsnap) * tf_count) : NULL;
                if (tf_count) memcpy(fsnap, fstate, sizeof(*fsnap) * tf_count);
                SymVal *asnap = sa_elems ? arena_alloc(arena, sizeof(*asnap) * sa_elems) : NULL;
                if (sa_elems) memcpy(asnap, astate, sizeof(*asnap) * sa_elems);
                unsigned char *mlsnap = lc ? arena_alloc(arena, lc) : NULL;
                if (lc) memcpy(mlsnap, mut_loan, lc);
                in_edges[dst_b][in_cnt[dst_b]++] = (EdgeState){
                    .from_bb = bi, .cond = pc_sym, .exit_state = snap, .exit_fields = fsnap,
                    .exit_arrs = asnap, .exit_mut_loan = mlsnap
                };
            }
        } else if (t->kind == MIR_TERM_COND_BR) {
            const char *cs = (t->cond_local < lc && state[t->cond_local].valid)
                                 ? coerce_sym_bv(arena, state[t->cond_local], (DxSort){ .kind = DX_SORT_BOOL })
                                 : NULL;
            if (!cs) {
                char *uc = fmt_arena(arena, "_uc%u", sym_seq++);
                fprintf(df, "(declare-const %s Bool)\n", uc);
                cs = uc;
            }
            char *tcond = fmt_arena(arena, "_e%u", sym_seq++);
            char *econd = fmt_arena(arena, "_e%u", sym_seq++);
            fprintf(df, "(define-fun %s () Bool (and %s %s))\n", tcond, pc_sym, cs);
            fprintf(df, "(define-fun %s () Bool (and %s (not %s)))\n", econd, pc_sym, cs);
            uint32_t targets[2] = { t->target, t->else_target };
            const char *conds[2] = { tcond, econd };
            for (int k = 0; k < 2; ++k) {
                uint32_t dst_b = targets[k];
                if (dst_b >= nb) continue;
                int be_li = find_backedge_loop(loops, loop_cnt, bi, dst_b);
                if (be_li >= 0) {
                    NaturalLoop *blp = &loops[be_li];
                    uint32_t bln = t->line ? t->line : fn->line;
                    check_loop_backedge(arena, mod, fn, df, &obs, &ob_cnt, &ob_cap,
                                        conds[k], blp, state, tfields, tf_count, fstate,
                                        sarrs, sa_count, astate,
                                        qassums.items, qassums.count, idx_terms.items, idx_terms.count, &sym_seq,
                                        check_total, bln, t->col, err_buf, err_cap);
                    continue;
                }
                if (in_cnt[dst_b] == in_cap[dst_b]) {
                    uint32_t nc = in_cap[dst_b] ? in_cap[dst_b] * 2 : 4;
                    EdgeState *ne = arena_alloc(arena, sizeof(*ne) * nc);
                    if (in_cnt[dst_b]) memcpy(ne, in_edges[dst_b], sizeof(*ne) * in_cnt[dst_b]);
                    in_edges[dst_b] = ne;
                    in_cap[dst_b] = nc;
                }
                SymVal *snap = lc ? arena_alloc(arena, sizeof(*snap) * lc) : NULL;
                if (lc) memcpy(snap, state, sizeof(*snap) * lc);
                SymVal *fsnap = tf_count ? arena_alloc(arena, sizeof(*fsnap) * tf_count) : NULL;
                if (tf_count) memcpy(fsnap, fstate, sizeof(*fsnap) * tf_count);
                SymVal *asnap = sa_elems ? arena_alloc(arena, sizeof(*asnap) * sa_elems) : NULL;
                if (sa_elems) memcpy(asnap, astate, sizeof(*asnap) * sa_elems);
                unsigned char *mlsnap = lc ? arena_alloc(arena, lc) : NULL;
                if (lc) memcpy(mlsnap, mut_loan, lc);
                in_edges[dst_b][in_cnt[dst_b]++] = (EdgeState){
                    .from_bb = bi, .cond = conds[k], .exit_state = snap, .exit_fields = fsnap,
                    .exit_arrs = asnap, .exit_mut_loan = mlsnap
                };
            }
        }
    }

    if (cand_depth_proved && fn->assurance.max_depth > 0) {
        int in_rec_cc = (cg && fn_idx >= 0 &&
                         (cg->self_loop[fn_idx] || cg->scc_size[cg->scc_id[fn_idx]] > 1));
        if (in_rec_cc) {
            if (fn->assurance.max_depth < 2u || !fn->decreases_expr || fn_dec_tuple.count != 1) {
                PUSH_OB_EX("true", "false", fn->line, fn->col, "depth",
                           fn->decreases_expr ? fn->decreases_expr : "@max_depth",
                           fmt_arena(arena,
                                     "recursive @max_depth(%llu) on '%s' requires >= 2 frames and a single integer @decreases(...) measure (fail-closed)",
                                     (unsigned long long)fn->assurance.max_depth, fn->name),
                           "provide a single non-negative integer @decreases(...) measure and @max_depth(K >= 2)");
            } else if (!fn_dec_smts || !fn_dec_smts[0]) {
                PUSH_OB_EX("true", "false", fn->line, fn->col, "depth", fn->decreases_expr,
                           fmt_arena(arena,
                                     "recursive @max_depth(%llu) measure '%s' on '%s' references unmodeled entry parameters",
                                     (unsigned long long)fn->assurance.max_depth, fn->decreases_expr, fn->name),
                           "express @decreases(...) over tracked integer parameters");
            } else {
                int scc_ok = 1;
                uint32_t sid = cg->scc_id[fn_idx];
                for (uint32_t u = 0; u < cg->nf; ++u) {
                    if (cg->scc_id[u] != sid) continue;
                    const MirFunc *pf = cg->fns[u];
                    if (!pf->decreases_expr || !pf->decreases_expr[0] || strchr(pf->decreases_expr, ',') != NULL) {
                        scc_ok = 0;
                        PUSH_OB_EX("true", "false", pf->line, pf->col, "depth", "@max_depth",
                                   fmt_arena(arena,
                                             "mutual recursion peer '%s' in @max_depth(%llu) cycle lacks a single integer @decreases(...)",
                                             pf->name, (unsigned long long)fn->assurance.max_depth),
                                   "annotate every function in the recursive SCC with a single integer @decreases(...)");
                    }
                }
                if (scc_ok) {
                    unsigned long long k_bound = fn->assurance.max_depth;
                    if (k_bound > (1ULL << 62)) {
                        PUSH_OB_EX("true", "false", fn->line, fn->col, "depth", "@max_depth",
                                   "recursive @max_depth exceeds verifiable 62-bit measure bound",
                                   "choose a smaller @max_depth constant");
                    } else {
                        const char *pred = fmt_arena(arena,
                                                     "(and (bvsge %s (_ bv0 66)) (bvslt %s (_ bv%llu 66)))",
                                                     fn_dec_smts[0], fn_dec_smts[0], k_bound);
                        PUSH_OB_EX("true", pred, fn->line, fn->col, "depth",
                                   fmt_arena(arena, "0 <= %s && %s < %llu", fn->decreases_expr, fn->decreases_expr, k_bound),
                                   fmt_arena(arena,
                                             "recursive @max_depth(%llu) on '%s' is not established by @requires (entry measure '%s' may reach >= %llu)",
                                             k_bound, fn->name, fn->decreases_expr, k_bound),
                                   fmt_arena(arena, "add `@requires(%s < %llu)` (or increase @max_depth)",
                                             fn->decreases_expr, k_bound));
                        *cand_depth_proved = 1;
                    }
                }
            }
        } else {
            uint32_t nf = cg ? cg->nf : 1;
            const MirFunc **stk = calloc(nf + 4u, sizeof(*stk));
            unsigned long long dmax = 0;
            int arc = stk ? cc_static_call_depth(mod, fn, stk, 0, &dmax) : -1;
            free(stk);
            if (arc < 0) {
                PUSH_OB_EX("true", "false", fn->line, fn->col, "depth", "@max_depth",
                           fmt_arena(arena, "cannot establish @max_depth(%llu) on '%s' due to indirect call or depth overflow",
                                     (unsigned long long)fn->assurance.max_depth, fn->name),
                           "remove indirect calls inside @max_depth functions");
            } else if (arc == 0) {
                PUSH_OB_EX("true", "false", fn->line, fn->col, "depth", "@max_depth",
                           fmt_arena(arena, "cannot establish @max_depth(%llu) on '%s' because it calls into a recursive cycle",
                                     (unsigned long long)fn->assurance.max_depth, fn->name),
                           "bound the recursive callee or annotate this entry with a proved @decreases measure");
            } else if (dmax > fn->assurance.max_depth) {
                PUSH_OB_EX("true", "false", fn->line, fn->col, "depth", "@max_depth",
                           fmt_arena(arena, "static call depth %llu of '%s' exceeds @max_depth(%llu)",
                                     dmax, fn->name, (unsigned long long)fn->assurance.max_depth),
                           "reduce nested call depth or increase @max_depth");
            } else {
                *cand_depth_proved = 1;
            }
        }
    }
    fclose(df);

    /* Shared spec well-definedness check for @requires (checked BEFORE asserting @requires). */
    if (req_node && pre_req_decls_len > 0) {
        DxDefinedOb *rdefs = NULL; uint32_t rdcnt = 0, rdcap = 0;
        if (dx_has_forall(req_node)) {
            char *pbuf = NULL; size_t pbsz = 0;
            FILE *pf = open_memstream(&pbuf, &pbsz);
            if (pf) {
                fwrite(decls, 1, pre_req_decls_len, pf);
                DxQuantOblig dummy_q[16]; uint32_t dummy_qc = 0;
                uint32_t rseq = sym_seq + 100000u;
                char qerr[256] = "";
                if (dx_skolemize_forall(arena, req_node, "v_", req_sv.subs, req_sv.count,
                                        pf, &rseq, "true", dummy_q, &dummy_qc, 16,
                                        &rdefs, &rdcnt, &rdcap, NULL, NULL, 0, qerr, sizeof(qerr))) {
                    fclose(pf);
                    if (rdcnt > 0) {
                        Obligation *robs = arena_alloc(arena, sizeof(*robs) * rdcnt);
                        for (uint32_t di = 0; di < rdcnt; ++di) {
                            robs[di] = (Obligation){
                                .pc = rdefs[di].guard_smt, .cond = rdefs[di].smt_pred,
                                .line = fn->line, .col = fn->col,
                                .kind = rdefs[di].kind, .expr = fn->requires_expr,
                                .desc = fmt_arena(arena, "%s (@requires(%s))", rdefs[di].desc, fn->requires_expr),
                                .hint = "guard division/modulo/shift/index inside @requires(...) using short-circuit `&&`"
                            };
                        }
                        WkyContractStatus rst = run_obligations_z3(arena, mod, pbuf, robs, rdcnt,
                                                                   fn->name, obs_checked_out, proof_digest_out,
                                                                   diag_out, err_buf, err_cap);
                        free(pbuf);
                        if (rst != WKY_CONTRACT_OK) {
                            strvec_free(&idx_terms); free(qassums.items);
                            substvec_free(&req_sv); free(sal.items); free(tfl.items); free(fvars_v.items); free(pvars_v.items);
                            strvec_free(&uf_names); free(decls); free(obs);
                            return rst;
                        }
                    } else {
                        free(pbuf);
                    }
                } else {
                    fclose(pf); free(pbuf);
                }
            }
        } else {
            dx_collect_definedness(arena, req_node, "v_", req_sv.subs, req_sv.count, "true", &rdefs, &rdcnt);
            if (rdcnt > 0) {
                Obligation *robs = arena_alloc(arena, sizeof(*robs) * rdcnt);
                for (uint32_t di = 0; di < rdcnt; ++di) {
                    robs[di] = (Obligation){
                        .pc = rdefs[di].guard_smt, .cond = rdefs[di].smt_pred,
                        .line = fn->line, .col = fn->col,
                        .kind = rdefs[di].kind, .expr = fn->requires_expr,
                        .desc = fmt_arena(arena, "%s (@requires(%s))", rdefs[di].desc, fn->requires_expr),
                        .hint = "guard division/modulo/shift/index inside @requires(...) using short-circuit `&&`"
                    };
                }
                char *pre_req = arena_alloc(arena, pre_req_decls_len + 1u);
                memcpy(pre_req, decls, pre_req_decls_len);
                pre_req[pre_req_decls_len] = '\0';
                WkyContractStatus rst = run_obligations_z3(arena, mod, pre_req, robs, rdcnt,
                                                           fn->name, obs_checked_out, proof_digest_out,
                                                           diag_out, err_buf, err_cap);
                if (rst != WKY_CONTRACT_OK) {
                    strvec_free(&idx_terms); free(qassums.items);
                    substvec_free(&req_sv); free(sal.items); free(tfl.items); free(fvars_v.items); free(pvars_v.items);
                    strvec_free(&uf_names); free(decls); free(obs);
                    return rst;
                }
            }
        }
    }
    /* Shared contradictory/vacuous @requires check (matching Vir). */
    if (req_node && req_decls_len > 0) {
        char *rraw = malloc(req_decls_len + 1u);
        char *rsmt = malloc(req_decls_len + 32u);
        if (rraw && rsmt) {
            memcpy(rraw, decls, req_decls_len);
            rraw[req_decls_len] = '\0';
            const char *hdr = "";
            const char *body = rraw;
            size_t blen = req_decls_len;
            if (!strncmp(rraw, "(set-logic QF_", 14)) {
                const char *nl = strchr(rraw, '\n');
                size_t skip = nl ? (size_t)(nl - rraw) + 1u : 0u;
                if (skip && (strstr(rraw + skip, " Int") || strstr(rraw + skip, "bv2nat") ||
                             strstr(rraw + skip, "ubv_to_int") || strstr(rraw + skip, "sbv_to_int") ||
                             strstr(rraw + skip, "int2bv"))) {
                    hdr = "(set-logic ALL)\n";
                    body = rraw + skip;
                    blen = req_decls_len - skip;
                } else if (!strncmp(rraw, "(set-logic QF_UFBV)\n", 20) &&
                           !strstr(rraw + 20, "(declare-fun ") &&
                           !strstr(rraw + 20, "FloatingPoint") &&
                           !strstr(rraw + 20, "Array") &&
                           !strstr(rraw + 20, "fp.")) {
                    hdr = "(set-logic QF_BV)\n";
                    body = rraw + 20;
                    blen = req_decls_len - 20;
                }
            }
            size_t hlen = strlen(hdr);
            memcpy(rsmt, hdr, hlen);
            memcpy(rsmt + hlen, body, blen);
            memcpy(rsmt + hlen + blen, "(check-sat)\n", 13);
            free(rraw);
            int is_unsat = 0, is_sat = 0;
            char serr[512] = "";
            if (mod->strict_cert) {
                WkyAletheReport srep = {0};
                WkyAletheStatus sst = wky_cvc5_cpc_prove_and_check(arena, rsmt, NULL, 1, &srep, serr, sizeof(serr));
                is_unsat = (sst == WKY_ALETHE_OK);
                is_sat = (sst == WKY_ALETHE_SAT);
            } else {
                WkyZ3Status zs = wky_z3_check_smt(rsmt, NULL, 0, serr, sizeof(serr));
                is_unsat = (zs == WKY_Z3_UNSAT);
                is_sat = (zs == WKY_Z3_SAT);
            }
            free(rsmt);
            if (is_unsat) {
                snprintf(err_buf, err_cap,
                         "%s: contradictory/unsatisfiable @requires(%s) [contradictory_assumptions]",
                         fn->name, fn->requires_expr);
                record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                     "requires", fn->requires_expr, NULL,
                                     "remove contradictory constraints in @requires(...) so at least one valid input exists");
                substvec_free(&req_sv); free(sal.items); free(tfl.items); free(fvars_v.items); free(pvars_v.items);
                strvec_free(&idx_terms); free(qassums.items);
                strvec_free(&uf_names); free(decls); free(obs);
                return WKY_CONTRACT_VIOLATED;
            }
            if (!is_sat) {
                snprintf(err_buf, err_cap,
                         "%s: could not verify @requires(%s) satisfiability (fail-closed): %s",
                         fn->name, fn->requires_expr, serr);
                record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                     "solver", serr, NULL,
                                     "simplify @requires(...) or verify solver configuration");
                substvec_free(&req_sv); free(sal.items); free(tfl.items); free(fvars_v.items); free(pvars_v.items);
                strvec_free(&idx_terms); free(qassums.items);
                strvec_free(&uf_names); free(decls); free(obs);
                return WKY_CONTRACT_SOLVER_ERROR;
            }
        }
    }

    WkyContractStatus st = run_obligations_z3(arena, mod, decls, obs, ob_cnt,
                                              fn->name, obs_checked_out, proof_digest_out,
                                              diag_out, err_buf, err_cap);
    strvec_free(&idx_terms);
    free(qassums.items);
    substvec_free(&req_sv);
    free(sal.items);
    free(tfl.items);
    free(fvars_v.items);
    free(pvars_v.items);
    strvec_free(&uf_names);
    free(decls);
    free(obs);
    #undef PUSH_OB_EX
    return st;
}

