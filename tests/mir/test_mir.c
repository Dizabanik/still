#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/mir.h"
#include "still/package.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static int has_diag(const MirDiagList *d, MirDiagCode code) {
    for (const MirDiagnostic *it = d->head; it; it = it->next) {
        if (it->code == code) return 1;
    }
    return 0;
}

static void assert_ok(MirModule *m, MirFunc *fn, const char *label) {
    MirDiagList diags;
    mir_diag_init(&diags, m->arena);
    int ok = mir_verify_func(m, fn, &diags);
    if (!ok) {
        fprintf(stderr, "FAIL (expected ok): %s\n", label);
        for (const MirDiagnostic *d = diags.head; d; d = d->next)
            fprintf(stderr, "  [%d] %s: %s\n", (int)d->code, d->func_name, d->message);
    }
    assert(ok && diags.count == 0);
}

static void assert_err(MirModule *m, MirFunc *fn, MirDiagCode code, const char *label) {
    MirDiagList diags;
    mir_diag_init(&diags, m->arena);
    int ok = mir_verify_func(m, fn, &diags);
    if (ok || !has_diag(&diags, code)) {
        fprintf(stderr, "FAIL (expected err %d): %s (ok=%d count=%u)\n",
                (int)code, label, ok, diags.count);
        for (const MirDiagnostic *d = diags.head; d; d = d->next)
            fprintf(stderr, "  got [%d] %s: %s\n", (int)d->code, d->func_name, d->message);
    }
    assert(!ok && has_diag(&diags, code));
}

static void test_transitive_types(void) {
    Arena a; arena_init(&a, 32768);
    MirModule *m = mir_module_new(&a, "types");
    MirType *u8 = mir_type_prim(m, MIR_TY_U8);
    MirType *i32 = mir_type_prim(m, MIR_TY_I32);
    MirType *read_slice = mir_type_view_slice(m, MIR_ORIGIN_READ, u8);
    MirType *mut_slice = mir_type_view_slice(m, MIR_ORIGIN_MUT, u8);
    MirType *own_i32 = mir_type_owner(m, i32);
    MirType *fault = mir_type_fault(m, "Oom");

    /* Reverse declaration order: Outer before Inner. */
    MirField outer_fields[] = { { "items", mir_type_vec(m, mir_type_struct(m, "Inner", 0)), -1 } };
    MirStruct *outer = mir_add_struct(m, "Outer", 0, outer_fields, 1);
    assert(!outer->is_view);

    MirField inner_fields[] = { { "text", read_slice, -1 } };
    MirStruct *inner = mir_add_struct(m, "Inner", 0, inner_fields, 1);
    assert(inner->is_view);
    assert(outer->is_view); /* propagated transitively! */

    assert(mir_type_is_copy(m, read_slice));
    assert(!mir_type_is_copy(m, mut_slice));
    assert(!mir_type_is_copy(m, own_i32));
    assert(!mir_type_is_copy(m, fault));
    assert(!mir_type_is_copy(m, mir_type_vec(m, i32)));
    assert(mir_type_contains_owner(m, own_i32));
    assert(mir_type_is_view(m, mir_type_owner(m, mir_type_struct(m, "Outer", 0))));
    arena_free(&a);
}

static void test_disjoint_solver(void) {
    Arena a; arena_init(&a, 16384);
    MirSymExpr i = mir_sym_local(0), j = mir_sym_local(1), k = mir_sym_local(2);
    assert(mir_sym_prove_ne(&i, &i, NULL) == 0);
    MirSymExpr e0 = mir_sym_affine(0, 2, 0), e1 = mir_sym_affine(1, 2, 1);
    assert(mir_sym_prove_ne(&e0, &e1, NULL) == 1); /* even vs odd */

    /* Extreme int64 values must not overflow signed arithmetic under UBSan. */
    MirSymExpr hi = mir_sym_affine(0, 1, INT64_MAX);
    MirSymExpr lo = mir_sym_affine(0, 1, INT64_MIN);
    assert(mir_sym_prove_ne(&hi, &lo, NULL) == 1);

    /* Transitivity: i < k && k <= j => i != j */
    MirFact f2 = { .kind = MIR_FACT_LE, .lhs = k, .rhs = j, .next = NULL };
    MirFact f1 = { .kind = MIR_FACT_LT, .lhs = i, .rhs = k, .next = &f2 };
    assert(mir_sym_prove_ne(&i, &j, &f1) == 1);
    assert(mir_sym_prove_ne(&i, &j, NULL) == -1);

    /* Disjoint fields vs overlapping prefix */
    MirPath root = mir_path_local(5);
    MirPath sf0 = mir_path_field(&a, root, 0);
    MirPath sf1 = mir_path_field(&a, root, 1);
    assert(mir_paths_disjoint(&sf0, &sf1, NULL) == 1);
    assert(mir_paths_disjoint(&root, &sf0, NULL) == 0);
    arena_free(&a);
}

static void test_ownership_and_partial_moves(void) {
    Arena a; arena_init(&a, 65536);
    MirModule *m = mir_module_new(&a, "own");
    MirType *i32 = mir_type_prim(m, MIR_TY_I32);
    MirType *own = mir_type_owner(m, i32);
    MirField fields[] = { { "a", own, -1 }, { "b", own, -1 } };
    mir_add_struct(m, "Pair", 0, fields, 2);
    MirType *pair_ty = mir_type_struct(m, "Pair", 0);

    /* 1. Double move rejected */
    {
        MirFunc *fn = mir_add_func(m, "double_move", i32, 1);
        uint32_t x = mir_add_local(m, fn, "x", own, 1, MIR_MODE_TAKE, 1);
        uint32_t y = mir_add_local(m, fn, "y", own, 0, MIR_MODE_COPY, 2);
        uint32_t z = mir_add_local(m, fn, "z", own, 0, MIR_MODE_COPY, 3);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_MOVE, .line = 2, .dst_local = y, .has_src_path = 1, .src_path = mir_path_local(x) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_MOVE, .line = 3, .dst_local = z, .has_src_path = 1, .src_path = mir_path_local(x) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET, .line = 4 };
        assert_err(m, fn, MIR_ERR_OWNERSHIP, "double_move");
    }

    /* 2. Field move keeps sibling live, blocks whole struct move until reinit */
    {
        MirFunc *fn = mir_add_func(m, "partial_ok", i32, 1);
        uint32_t p = mir_add_local(m, fn, "p", pair_ty, 1, MIR_MODE_TAKE, 1);
        uint32_t t = mir_add_local(m, fn, "t", own, 0, MIR_MODE_COPY, 2);
        uint32_t u = mir_add_local(m, fn, "u", own, 0, MIR_MODE_COPY, 3);
        uint32_t v = mir_add_local(m, fn, "v", own, 0, MIR_MODE_COPY, 4);
        uint32_t w = mir_add_local(m, fn, "w", pair_ty, 0, MIR_MODE_COPY, 5);
        uint32_t bb = mir_add_block(m, fn, "entry");
        MirPath pf0 = mir_path_field(&a, mir_path_local(p), 0);
        MirPath pf1 = mir_path_field(&a, mir_path_local(p), 1);
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_FIELD_MOVE, .line = 2, .dst_local = t, .has_src_path = 1, .src_path = pf0 });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_FIELD_MOVE, .line = 3, .dst_local = u, .has_src_path = 1, .src_path = pf1 });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_ALLOC, .line = 4, .dst_local = v });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_REINIT, .line = 4, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1, .dst_path = pf0, .has_src_path = 1, .src_path = mir_path_local(t) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_REINIT, .line = 4, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1, .dst_path = pf1, .has_src_path = 1, .src_path = mir_path_local(u) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_MOVE, .line = 5, .dst_local = w, .has_src_path = 1, .src_path = mir_path_local(p) });
        (void)v;
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET, .line = 6 };
        assert_ok(m, fn, "partial_ok");
    }

    {
        MirFunc *fn = mir_add_func(m, "partial_bad", i32, 1);
        uint32_t p = mir_add_local(m, fn, "p", pair_ty, 1, MIR_MODE_TAKE, 1);
        uint32_t t = mir_add_local(m, fn, "t", own, 0, MIR_MODE_COPY, 2);
        uint32_t w = mir_add_local(m, fn, "w", pair_ty, 0, MIR_MODE_COPY, 3);
        uint32_t bb = mir_add_block(m, fn, "entry");
        MirPath pf0 = mir_path_field(&a, mir_path_local(p), 0);
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_FIELD_MOVE, .line = 2, .dst_local = t, .has_src_path = 1, .src_path = pf0 });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_MOVE, .line = 3, .dst_local = w, .has_src_path = 1, .src_path = mir_path_local(p) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET, .line = 4 };
        assert_err(m, fn, MIR_ERR_OWNERSHIP, "partial_bad");
    }

    /* 3. Loop double-move rejected vs move+break accepted */
    {
        MirFunc *fn = mir_add_func(m, "loop_double_move", i32, 1);
        uint32_t x = mir_add_local(m, fn, "x", own, 1, MIR_MODE_TAKE, 1);
        uint32_t c = mir_add_local(m, fn, "c", mir_type_prim(m, MIR_TY_BOOL), 1, MIR_MODE_COPY, 1);
        uint32_t y = mir_add_local(m, fn, "y", own, 0, MIR_MODE_COPY, 2);
        uint32_t b0 = mir_add_block(m, fn, "entry");
        uint32_t bh = mir_add_block(m, fn, "hdr");
        uint32_t bb = mir_add_block(m, fn, "body");
        uint32_t be = mir_add_block(m, fn, "exit");
        fn->blocks[b0].term = (MirTerm){ .kind = MIR_TERM_BR, .target = bh };
        fn->blocks[bh].term = (MirTerm){ .kind = MIR_TERM_COND_BR, .cond_local = c, .target = bb, .else_target = be };
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_MOVE, .line = 2, .dst_local = y, .has_src_path = 1, .src_path = mir_path_local(x) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_BR, .target = bh };
        fn->blocks[be].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_err(m, fn, MIR_ERR_OWNERSHIP, "loop_double_move");
    }

    /* 4. Conditional branch move followed by use */
    {
        MirFunc *fn = mir_add_func(m, "branch_maybe_move", i32, 1);
        uint32_t x = mir_add_local(m, fn, "x", own, 1, MIR_MODE_TAKE, 1);
        uint32_t c = mir_add_local(m, fn, "c", mir_type_prim(m, MIR_TY_BOOL), 1, MIR_MODE_COPY, 1);
        uint32_t y = mir_add_local(m, fn, "y", own, 0, MIR_MODE_COPY, 2);
        uint32_t b0 = mir_add_block(m, fn, "entry");
        uint32_t bt = mir_add_block(m, fn, "then");
        uint32_t bm = mir_add_block(m, fn, "merge");
        fn->blocks[b0].term = (MirTerm){ .kind = MIR_TERM_COND_BR, .cond_local = c, .target = bt, .else_target = bm };
        mir_emit(m, fn, bt, (MirInst){ .op = MIR_OP_MOVE, .line = 2, .dst_local = y, .has_src_path = 1, .src_path = mir_path_local(x) });
        fn->blocks[bt].term = (MirTerm){ .kind = MIR_TERM_BR, .target = bm };
        mir_emit(m, fn, bm, (MirInst){ .op = MIR_OP_DROP, .line = 3, .dst_local = MIR_NO_LOCAL, .has_src_path = 1, .src_path = mir_path_local(x) });
        fn->blocks[bm].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_err(m, fn, MIR_ERR_OWNERSHIP, "branch_maybe_move");
    }

    /* 5. Call exclusivity with SMT path fact i != j vs without */
    {
        MirFunc *fn = mir_add_func(m, "swap_fact_ok", i32, 1);
        uint32_t arr = mir_add_local(m, fn, "arr", mir_type_vec(m, i32), 1, MIR_MODE_MUT, 1);
        uint32_t ii = mir_add_local(m, fn, "i", i32, 1, MIR_MODE_COPY, 1);
        uint32_t jj = mir_add_local(m, fn, "j", i32, 1, MIR_MODE_COPY, 1);
        uint32_t c = mir_add_local(m, fn, "c", mir_type_prim(m, MIR_TY_BOOL), 0, MIR_MODE_COPY, 2);
        uint32_t b0 = mir_add_block(m, fn, "entry");
        uint32_t bt = mir_add_block(m, fn, "then");
        uint32_t be = mir_add_block(m, fn, "else");
        mir_emit(m, fn, b0, (MirInst){ .op = MIR_OP_CMP, .sub_op = MIR_CMP_NE, .dst_local = c,
                                       .has_src_path = 1, .src_path = mir_path_local(ii),
                                       .has_src2_path = 1, .src2_path = mir_path_local(jj) });
        MirFact *ne = arena_alloc(&a, sizeof(*ne));
        *ne = (MirFact){ .kind = MIR_FACT_NE, .lhs = mir_sym_local(ii), .rhs = mir_sym_local(jj) };
        fn->blocks[b0].term = (MirTerm){ .kind = MIR_TERM_COND_BR, .cond_local = c,
                                         .target = bt, .else_target = be, .then_fact = ne };
        MirCallArg args[2] = {
            { .path = mir_path_index(&a, mir_path_local(arr), mir_sym_local(ii)), .mode = MIR_MODE_MUT },
            { .path = mir_path_index(&a, mir_path_local(arr), mir_sym_local(jj)), .mode = MIR_MODE_MUT }
        };
        mir_emit(m, fn, bt, (MirInst){ .op = MIR_OP_CALL, .line = 3, .dst_local = MIR_NO_LOCAL,
                                       .callee_name = "swap_elem", .args = args, .arg_count = 2 });
        fn->blocks[bt].term = (MirTerm){ .kind = MIR_TERM_RET };
        fn->blocks[be].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_ok(m, fn, "swap_fact_ok");
    }

    {
        MirFunc *fn = mir_add_func(m, "swap_no_fact_bad", i32, 1);
        uint32_t arr = mir_add_local(m, fn, "arr", mir_type_vec(m, i32), 1, MIR_MODE_MUT, 1);
        uint32_t ii = mir_add_local(m, fn, "i", i32, 1, MIR_MODE_COPY, 1);
        uint32_t jj = mir_add_local(m, fn, "j", i32, 1, MIR_MODE_COPY, 1);
        uint32_t bb = mir_add_block(m, fn, "entry");
        MirCallArg args[2] = {
            { .path = mir_path_index(&a, mir_path_local(arr), mir_sym_local(ii)), .mode = MIR_MODE_MUT },
            { .path = mir_path_index(&a, mir_path_local(arr), mir_sym_local(jj)), .mode = MIR_MODE_MUT }
        };
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_CALL, .line = 2, .dst_local = MIR_NO_LOCAL,
                                       .callee_name = "swap_elem", .args = args, .arg_count = 2 });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_err(m, fn, MIR_ERR_EXCLUSIVITY, "swap_no_fact_bad");
    }

    /* 6. Reentrancy closure: callback capturing active mut root rejected */
    {
        MirFunc *fn = mir_add_func(m, "reentrant_cb", i32, 1);
        uint32_t map = mir_add_local(m, fn, "map", mir_type_vec(m, i32), 1, MIR_MODE_MUT, 1);
        uint32_t cb = mir_add_local(m, fn, "cb", i32, 1, MIR_MODE_COPY, 1);
        uint32_t bb = mir_add_block(m, fn, "entry");
        uint32_t caps[1] = { map };
        MirCallArg args[2] = {
            { .path = mir_path_local(map), .mode = MIR_MODE_MUT },
            { .path = mir_path_local(cb), .mode = MIR_MODE_COPY, .is_callback_capture = 1,
              .capture_roots = caps, .capture_root_count = 1 }
        };
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_CALL, .line = 2, .dst_local = MIR_NO_LOCAL,
                                       .callee_name = "for_each", .args = args, .arg_count = 2 });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_err(m, fn, MIR_ERR_REENTRANCY, "reentrant_cb");
    }

    arena_free(&a);
}

static void test_origins_vec_views_and_boundaries(void) {
    Arena a; arena_init(&a, 65536);
    MirModule *m = mir_module_new(&a, "origins");
    MirType *u8 = mir_type_prim(m, MIR_TY_U8);
    MirType *i32 = mir_type_prim(m, MIR_TY_I32);
    MirType *rslice = mir_type_view_slice(m, MIR_ORIGIN_READ, u8);
    MirType *mslice = mir_type_view_slice(m, MIR_ORIGIN_MUT, u8);
    MirType *vec_r = mir_type_vec(m, rslice);
    MirType *vec_m = mir_type_vec(m, mslice);
    MirType *own_u8 = mir_type_owner(m, u8);

    /* Callee for transitive holds test: collect(read src, mut out holds(src)) */
    MirFunc *collect = mir_add_func(m, "collect", mir_type_prim(m, MIR_TY_VOID), 1);
    {
        uint32_t src = mir_add_local(m, collect, "src", own_u8, 1, MIR_MODE_READ, 1);
        uint32_t out = mir_add_local(m, collect, "out", vec_r, 1, MIR_MODE_MUT, 1);
        uint32_t ev = mir_add_local(m, collect, "ev", rslice, 0, MIR_MODE_COPY, 2);
        uint32_t bb = mir_add_block(m, collect, "entry");
        mir_emit(m, collect, bb, (MirInst){ .op = MIR_OP_SUBVIEW, .line = 2, .dst_local = ev,
                                            .has_src_path = 1, .src_path = mir_path_local(src) });
        mir_emit(m, collect, bb, (MirInst){ .op = MIR_OP_VEC_PUSH, .line = 3, .dst_local = MIR_NO_LOCAL,
                                            .has_dst_path = 1, .dst_path = mir_path_local(out),
                                            .has_src_path = 1, .src_path = mir_path_local(ev) });
        collect->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET };
        MirHoldsDep hd = { .dst_param = 1, .src_param = 0, .dst_slot = -1 };
        mir_set_holds_deps(m, collect, &hd, 1);
        assert_ok(m, collect, "collect_decl");
    }

    /* 1. Multi-owner Vec<TokenView>: locks BOTH input and other; NLL unlocks after last use */
    {
        MirFunc *fn = mir_add_func(m, "multi_owner_vec_bad", i32, 1);
        uint32_t in1 = mir_add_local(m, fn, "in1", own_u8, 1, MIR_MODE_TAKE, 1);
        uint32_t in2 = mir_add_local(m, fn, "in2", own_u8, 1, MIR_MODE_TAKE, 1);
        uint32_t v = mir_add_local(m, fn, "v", vec_r, 0, MIR_MODE_COPY, 2);
        uint32_t s1 = mir_add_local(m, fn, "s1", rslice, 0, MIR_MODE_COPY, 3);
        uint32_t s2 = mir_add_local(m, fn, "s2", rslice, 0, MIR_MODE_COPY, 4);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_NEW, .dst_local = v });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_SUBVIEW, .dst_local = s1, .has_src_path = 1, .src_path = mir_path_local(in1) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_PUSH, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1, .dst_path = mir_path_local(v), .has_src_path = 1, .src_path = mir_path_local(s1) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_SUBVIEW, .dst_local = s2, .has_src_path = 1, .src_path = mir_path_local(in2) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_PUSH, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1, .dst_path = mir_path_local(v), .has_src_path = 1, .src_path = mir_path_local(s2) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_DROP, .line = 6, .dst_local = MIR_NO_LOCAL, .has_src_path = 1, .src_path = mir_path_local(in2) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_POP, .line = 7, .dst_local = s1, .has_src_path = 1, .src_path = mir_path_local(v) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_err(m, fn, MIR_ERR_ORIGIN_LOCK, "multi_owner_vec_bad");
    }

    /* 2. Overwrite narrows origins: v = Vec::new() unlocks in1! */
    {
        MirFunc *fn = mir_add_func(m, "overwrite_narrows_ok", i32, 1);
        uint32_t in1 = mir_add_local(m, fn, "in1", own_u8, 1, MIR_MODE_TAKE, 1);
        uint32_t v = mir_add_local(m, fn, "v", vec_r, 0, MIR_MODE_COPY, 2);
        uint32_t v2 = mir_add_local(m, fn, "v2", vec_r, 0, MIR_MODE_COPY, 3);
        uint32_t s1 = mir_add_local(m, fn, "s1", rslice, 0, MIR_MODE_COPY, 4);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_NEW, .dst_local = v });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_SUBVIEW, .dst_local = s1, .has_src_path = 1, .src_path = mir_path_local(in1) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_PUSH, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1, .dst_path = mir_path_local(v), .has_src_path = 1, .src_path = mir_path_local(s1) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_NEW, .dst_local = v2 });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_STORE, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1, .dst_path = mir_path_local(v), .has_src_path = 1, .src_path = mir_path_local(v2) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_DROP, .line = 6, .dst_local = MIR_NO_LOCAL, .has_src_path = 1, .src_path = mir_path_local(in1) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_POP, .line = 7, .dst_local = s1, .has_src_path = 1, .src_path = mir_path_local(v) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_ok(m, fn, "overwrite_narrows_ok");
    }

    /* 3. Self-invalidating push rejected */
    {
        MirFunc *fn = mir_add_func(m, "self_push_bad", i32, 1);
        uint32_t v = mir_add_local(m, fn, "v", vec_r, 0, MIR_MODE_COPY, 1);
        uint32_t s = mir_add_local(m, fn, "s", rslice, 0, MIR_MODE_COPY, 2);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_NEW, .dst_local = v });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_SUBVIEW, .dst_local = s, .has_src_path = 1, .src_path = mir_path_index(&a, mir_path_local(v), mir_sym_const(0)) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_PUSH, .line = 3, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1, .dst_path = mir_path_local(v), .has_src_path = 1, .src_path = mir_path_local(s) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_err(m, fn, MIR_ERR_ORIGIN_LOCK, "self_push_bad");
    }

    /* 4. Returning local view rejected */
    {
        MirFunc *fn = mir_add_func(m, "escape_local_bad", rslice, 1);
        uint32_t tmp = mir_add_local(m, fn, "tmp", own_u8, 0, MIR_MODE_COPY, 1);
        uint32_t s = mir_add_local(m, fn, "s", rslice, 0, MIR_MODE_COPY, 2);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_ALLOC, .dst_local = tmp });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_SUBVIEW, .dst_local = s, .has_src_path = 1, .src_path = mir_path_local(tmp) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET, .line = 3, .has_ret_path = 1, .ret_path = mir_path_local(s) };
        assert_err(m, fn, MIR_ERR_ORIGIN_ESCAPE, "escape_local_bad");
    }

    /* 5. Transitive holds locks caller's src until out's last use */
    {
        MirFunc *fn = mir_add_func(m, "transitive_holds_bad", i32, 1);
        uint32_t src = mir_add_local(m, fn, "src", own_u8, 1, MIR_MODE_TAKE, 1);
        uint32_t out = mir_add_local(m, fn, "out", vec_r, 0, MIR_MODE_COPY, 2);
        uint32_t tmp = mir_add_local(m, fn, "tmp", rslice, 0, MIR_MODE_COPY, 3);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_NEW, .dst_local = out });
        MirCallArg args[2] = {
            { .path = mir_path_local(src), .mode = MIR_MODE_READ },
            { .path = mir_path_local(out), .mode = MIR_MODE_MUT }
        };
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_CALL, .line = 2, .dst_local = MIR_NO_LOCAL,
                                       .callee_name = "collect", .args = args, .arg_count = 2 });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_DROP, .line = 3, .dst_local = MIR_NO_LOCAL, .has_src_path = 1, .src_path = mir_path_local(src) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_POP, .line = 4, .dst_local = tmp, .has_src_path = 1, .src_path = mir_path_local(out) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_err(m, fn, MIR_ERR_ORIGIN_LOCK, "transitive_holds_bad");
    }

    /* 5b. Boundary from(...) checks */
    {
        MirFunc *fn = mir_add_func(m, "single_from_ok", rslice, 1);
        uint32_t s = mir_add_local(m, fn, "s", own_u8, 1, MIR_MODE_READ, 1);
        uint32_t v = mir_add_local(m, fn, "v", rslice, 0, MIR_MODE_COPY, 2);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_SUBVIEW, .dst_local = v, .has_src_path = 1, .src_path = mir_path_local(s) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET, .has_ret_path = 1, .ret_path = mir_path_local(v) };
        assert_ok(m, fn, "single_from_ok");
    }
    {
        MirFunc *fn = mir_add_func(m, "multi_no_from_bad", rslice, 1);
        uint32_t a1 = mir_add_local(m, fn, "a", own_u8, 1, MIR_MODE_READ, 1);
        mir_add_local(m, fn, "b", own_u8, 1, MIR_MODE_READ, 1);
        uint32_t v = mir_add_local(m, fn, "v", rslice, 0, MIR_MODE_COPY, 2);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_SUBVIEW, .dst_local = v, .has_src_path = 1, .src_path = mir_path_local(a1) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET, .has_ret_path = 1, .ret_path = mir_path_local(v) };
        assert_err(m, fn, MIR_ERR_ORIGIN_BOUNDARY, "multi_no_from_bad");
    }
    {
        MirFunc *fn = mir_add_func(m, "multi_wrong_from_bad", rslice, 1);
        mir_add_local(m, fn, "a", own_u8, 1, MIR_MODE_READ, 1);
        uint32_t b1 = mir_add_local(m, fn, "b", own_u8, 1, MIR_MODE_READ, 1);
        uint32_t v = mir_add_local(m, fn, "v", rslice, 0, MIR_MODE_COPY, 2);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_SUBVIEW, .dst_local = v, .has_src_path = 1, .src_path = mir_path_local(b1) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET, .has_ret_path = 1, .ret_path = mir_path_local(v) };
        MirFromDep d0 = { .param_index = 0, .ret_slot = -1 };
        mir_set_from_deps(m, fn, &d0, 1);
        assert_err(m, fn, MIR_ERR_ORIGIN_BOUNDARY, "multi_wrong_from_bad");
    }
    {
        MirFunc *fn = mir_add_func(m, "missing_holds_bad", mir_type_prim(m, MIR_TY_VOID), 1);
        uint32_t src = mir_add_local(m, fn, "src", own_u8, 1, MIR_MODE_READ, 1);
        uint32_t out = mir_add_local(m, fn, "out", vec_r, 1, MIR_MODE_MUT, 1);
        uint32_t ev = mir_add_local(m, fn, "ev", rslice, 0, MIR_MODE_COPY, 2);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_SUBVIEW, .dst_local = ev, .has_src_path = 1, .src_path = mir_path_local(src) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_PUSH, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1, .dst_path = mir_path_local(out), .has_src_path = 1, .src_path = mir_path_local(ev) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_err(m, fn, MIR_ERR_ORIGIN_BOUNDARY, "missing_holds_bad");
    }
    {
        MirFunc *fn = mir_add_func(m, "send_owned_ok", mir_type_prim(m, MIR_TY_VOID), 1);
        uint32_t o = mir_add_local(m, fn, "o", own_u8, 0, MIR_MODE_COPY, 1);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_ALLOC, .dst_local = o });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_SEND, .dst_local = MIR_NO_LOCAL, .has_src_path = 1, .src_path = mir_path_local(o) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_ok(m, fn, "send_owned_ok");
    }

    /* Regression: loading a scalar field from a mut view must NOT inherit its borrow origin. */
    {
        MirField sfields[] = { { "len", i32, -1 } };
        mir_add_struct(m, "BufHeader", 0, sfields, 1);
        MirType *hdr_mut = mir_type_view_ref(m, MIR_ORIGIN_MUT, mir_type_struct(m, "BufHeader", 0));
        MirFunc *fn = mir_add_func(m, "scalar_load_no_borrow_ok", i32, 1);
        uint32_t s = mir_add_local(m, fn, "s", hdr_mut, 1, MIR_MODE_MUT, 1);
        uint32_t n = mir_add_local(m, fn, "n", i32, 0, MIR_MODE_COPY, 2);
        uint32_t bb = mir_add_block(m, fn, "entry");
        MirPath len_p = mir_path_field(&a, mir_path_local(s), 0);
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_LOAD, .dst_local = n, .has_src_path = 1, .src_path = len_p });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_STORE, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1, .dst_path = len_p, .has_src_path = 1, .src_path = mir_path_local(n) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET, .has_ret_path = 1, .ret_path = mir_path_local(n) };
        assert_ok(m, fn, "scalar_load_no_borrow_ok");
    }

    /* Regression: mut view parameter reading/mutating its own elements must not self-lock. */
    {
        MirFunc *fn = mir_add_func(m, "mut_param_self_access_ok", mir_type_prim(m, MIR_TY_VOID), 1);
        uint32_t buf = mir_add_local(m, fn, "buf", mslice, 1, MIR_MODE_MUT, 1);
        uint32_t val = mir_add_local(m, fn, "val", u8, 0, MIR_MODE_COPY, 2);
        uint32_t bb = mir_add_block(m, fn, "entry");
        MirPath elem = mir_path_index(&a, mir_path_local(buf), mir_sym_const(0));
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_LOAD, .dst_local = val, .has_src_path = 1, .src_path = elem });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_STORE, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1, .dst_path = elem, .has_src_path = 1, .src_path = mir_path_local(val) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_ok(m, fn, "mut_param_self_access_ok");
    }

    /* 6. Per-field slot(0)/slot(1) lets caller extract slot(0) and drop source of slot(1) */
    {
        MirField pfields[] = {
            { "first", rslice, 0 },
            { "second", rslice, 1 }
        };
        mir_add_struct(m, "PairView", 1, pfields, 2);
        MirType *pv_ty = mir_type_struct(m, "PairView", 1);
        MirFunc *fn = mir_add_func(m, "slot_narrow_ok", i32, 1);
        uint32_t a1 = mir_add_local(m, fn, "a1", own_u8, 1, MIR_MODE_TAKE, 1);
        uint32_t b1 = mir_add_local(m, fn, "b1", own_u8, 1, MIR_MODE_TAKE, 1);
        uint32_t pair = mir_add_local(m, fn, "pair", pv_ty, 0, MIR_MODE_COPY, 2);
        uint32_t va = mir_add_local(m, fn, "va", rslice, 0, MIR_MODE_COPY, 3);
        uint32_t vb = mir_add_local(m, fn, "vb", rslice, 0, MIR_MODE_COPY, 4);
        uint32_t x = mir_add_local(m, fn, "x", rslice, 0, MIR_MODE_COPY, 5);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_CONST_NULL, .dst_local = pair, .is_static_origin = 1 });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_SUBVIEW, .dst_local = va, .has_src_path = 1, .src_path = mir_path_local(a1) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_STORE, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1,
                                       .dst_path = mir_path_field(&a, mir_path_local(pair), 0),
                                       .has_src_path = 1, .src_path = mir_path_local(va) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_SUBVIEW, .dst_local = vb, .has_src_path = 1, .src_path = mir_path_local(b1) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_STORE, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1,
                                       .dst_path = mir_path_field(&a, mir_path_local(pair), 1),
                                       .has_src_path = 1, .src_path = mir_path_local(vb) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_LOAD, .dst_local = x, .has_src_path = 1,
                                       .src_path = mir_path_field(&a, mir_path_local(pair), 0) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_DROP, .line = 6, .dst_local = MIR_NO_LOCAL, .has_src_path = 1, .src_path = mir_path_local(b1) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_SEND, .line = 7, .dst_local = MIR_NO_LOCAL, .has_src_path = 1, .src_path = mir_path_local(x) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET };
        /* Only MIR_ERR_SEND_ORIGIN should fire (NO MIR_ERR_ORIGIN_LOCK on b1!). */
        MirDiagList diags;
        mir_diag_init(&diags, m->arena);
        int ok = mir_verify_func(m, fn, &diags);
        assert(!ok && has_diag(&diags, MIR_ERR_SEND_ORIGIN) && !has_diag(&diags, MIR_ERR_ORIGIN_LOCK));
    }

    /* 7. Vec<mut Elem>: loop-injective OK, duplicate push site in same loop BAD, const in loop BAD */
    {
        MirFunc *fn = mir_add_func(m, "vec_mut_loop_ok", i32, 1);
        uint32_t buf = mir_add_local(m, fn, "buf", mir_type_vec(m, u8), 1, MIR_MODE_MUT, 1);
        uint32_t out = mir_add_local(m, fn, "out", vec_m, 0, MIR_MODE_COPY, 2);
        uint32_t idx = mir_add_local(m, fn, "i", i32, 0, MIR_MODE_COPY, 3);
        uint32_t cond = mir_add_local(m, fn, "c", mir_type_prim(m, MIR_TY_BOOL), 1, MIR_MODE_COPY, 1);
        uint32_t el = mir_add_local(m, fn, "el", mslice, 0, MIR_MODE_COPY, 4);
        uint32_t b0 = mir_add_block(m, fn, "entry");
        uint32_t bh = mir_add_block(m, fn, "hdr");
        uint32_t bb = mir_add_block(m, fn, "body");
        uint32_t be = mir_add_block(m, fn, "exit");
        mir_emit(m, fn, b0, (MirInst){ .op = MIR_OP_VEC_NEW, .dst_local = out });
        mir_emit(m, fn, b0, (MirInst){ .op = MIR_OP_LOOP_INDEX, .dst_local = idx });
        fn->blocks[b0].term = (MirTerm){ .kind = MIR_TERM_BR, .target = bh };
        fn->blocks[bh].term = (MirTerm){ .kind = MIR_TERM_COND_BR, .cond_local = cond, .target = bb, .else_target = be };
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_LOAN_MUT, .dst_local = el, .has_src_path = 1,
                                       .src_path = mir_path_index(&a, mir_path_local(buf), mir_sym_local(idx)) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_PUSH, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1,
                                       .dst_path = mir_path_local(out), .has_src_path = 1, .src_path = mir_path_local(el) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_BR, .target = bh };
        fn->blocks[be].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_ok(m, fn, "vec_mut_loop_ok");
    }

    {
        MirFunc *fn = mir_add_func(m, "vec_mut_loop_dup_site_bad", i32, 1);
        uint32_t buf = mir_add_local(m, fn, "buf", mir_type_vec(m, u8), 1, MIR_MODE_MUT, 1);
        uint32_t out = mir_add_local(m, fn, "out", vec_m, 0, MIR_MODE_COPY, 2);
        uint32_t idx = mir_add_local(m, fn, "i", i32, 0, MIR_MODE_COPY, 3);
        uint32_t cond = mir_add_local(m, fn, "c", mir_type_prim(m, MIR_TY_BOOL), 1, MIR_MODE_COPY, 1);
        uint32_t el1 = mir_add_local(m, fn, "el1", mslice, 0, MIR_MODE_COPY, 4);
        uint32_t el2 = mir_add_local(m, fn, "el2", mslice, 0, MIR_MODE_COPY, 5);
        uint32_t b0 = mir_add_block(m, fn, "entry");
        uint32_t bh = mir_add_block(m, fn, "hdr");
        uint32_t bb = mir_add_block(m, fn, "body");
        uint32_t be = mir_add_block(m, fn, "exit");
        mir_emit(m, fn, b0, (MirInst){ .op = MIR_OP_VEC_NEW, .dst_local = out });
        mir_emit(m, fn, b0, (MirInst){ .op = MIR_OP_LOOP_INDEX, .dst_local = idx });
        fn->blocks[b0].term = (MirTerm){ .kind = MIR_TERM_BR, .target = bh };
        fn->blocks[bh].term = (MirTerm){ .kind = MIR_TERM_COND_BR, .cond_local = cond, .target = bb, .else_target = be };
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_LOAN_MUT, .dst_local = el1, .has_src_path = 1,
                                       .src_path = mir_path_index(&a, mir_path_local(buf), mir_sym_local(idx)) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_PUSH, .line = 4, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1,
                                       .dst_path = mir_path_local(out), .has_src_path = 1, .src_path = mir_path_local(el1) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_LOAN_MUT, .dst_local = el2, .has_src_path = 1,
                                       .src_path = mir_path_index(&a, mir_path_local(buf), mir_sym_local(idx)) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_PUSH, .line = 5, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1,
                                       .dst_path = mir_path_local(out), .has_src_path = 1, .src_path = mir_path_local(el2) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_BR, .target = bh };
        fn->blocks[be].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_err(m, fn, MIR_ERR_DISJOINTNESS, "vec_mut_loop_dup_site_bad");
    }

    {
        MirFunc *fn = mir_add_func(m, "vec_mut_const_loop_bad", i32, 1);
        uint32_t buf = mir_add_local(m, fn, "buf", mir_type_vec(m, u8), 1, MIR_MODE_MUT, 1);
        uint32_t out = mir_add_local(m, fn, "out", vec_m, 0, MIR_MODE_COPY, 2);
        uint32_t cond = mir_add_local(m, fn, "c", mir_type_prim(m, MIR_TY_BOOL), 1, MIR_MODE_COPY, 1);
        uint32_t el = mir_add_local(m, fn, "el", mslice, 0, MIR_MODE_COPY, 3);
        uint32_t b0 = mir_add_block(m, fn, "entry");
        uint32_t bh = mir_add_block(m, fn, "hdr");
        uint32_t bb = mir_add_block(m, fn, "body");
        uint32_t be = mir_add_block(m, fn, "exit");
        mir_emit(m, fn, b0, (MirInst){ .op = MIR_OP_VEC_NEW, .dst_local = out });
        fn->blocks[b0].term = (MirTerm){ .kind = MIR_TERM_BR, .target = bh };
        fn->blocks[bh].term = (MirTerm){ .kind = MIR_TERM_COND_BR, .cond_local = cond, .target = bb, .else_target = be };
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_LOAN_MUT, .dst_local = el, .has_src_path = 1,
                                       .src_path = mir_path_index(&a, mir_path_local(buf), mir_sym_const(0)) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_PUSH, .line = 3, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1,
                                       .dst_path = mir_path_local(out), .has_src_path = 1, .src_path = mir_path_local(el) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_BR, .target = bh };
        fn->blocks[be].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_err(m, fn, MIR_ERR_DISJOINTNESS, "vec_mut_const_loop_bad");
    }

    arena_free(&a);
}

static void test_hygiene_and_hashing(void) {
    Arena a; arena_init(&a, 32768);
    MirModule *m = mir_module_new(&a, "hyg");
    MirType *i32 = mir_type_prim(m, MIR_TY_I32);
    MirType *u8 = mir_type_prim(m, MIR_TY_U8);
    MirType *rslice = mir_type_view_slice(m, MIR_ORIGIN_READ, u8);

    /* Ghost flowing into return rejected */
    {
        MirFunc *fn = mir_add_func(m, "ghost_leak", i32, 1);
        uint32_t g = mir_add_local(m, fn, "g", mir_type_prim(m, MIR_TY_MATH_INT), 0, MIR_MODE_COPY, 1);
        fn->locals[g].is_ghost = 1;
        uint32_t bb = mir_add_block(m, fn, "entry");
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET, .line = 2, .has_ret_path = 1, .ret_path = mir_path_local(g) };
        assert_err(m, fn, MIR_ERR_HYGIENE, "ghost_leak");
    }

    /* Fault creation blocked outside trusted runtime */
    {
        MirFunc *fn = mir_add_func(m, "forge_fault", mir_type_fault(m, "Oom"), 1);
        uint32_t f = mir_add_local(m, fn, "f", mir_type_fault(m, "Oom"), 0, MIR_MODE_COPY, 1);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_FAULT_CREATE, .line = 1, .dst_local = f });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET, .has_ret_path = 1, .ret_path = mir_path_local(f) };
        assert_err(m, fn, MIR_ERR_HYGIENE, "forge_fault");

        MirFunc *rt = mir_add_func(m, "__wky_runtime_oom", mir_type_fault(m, "Oom"), 1);
        uint32_t rf = mir_add_local(m, rt, "f", mir_type_fault(m, "Oom"), 0, MIR_MODE_COPY, 1);
        uint32_t rbb = mir_add_block(m, rt, "entry");
        mir_emit(m, rt, rbb, (MirInst){ .op = MIR_OP_FAULT_CREATE, .line = 1, .dst_local = rf });
        rt->blocks[rbb].term = (MirTerm){ .kind = MIR_TERM_RET, .has_ret_path = 1, .ret_path = mir_path_local(rf) };
        assert_ok(m, rt, "trusted_fault_ok");
    }

    /* Hash changes when from(...) or space constants change */
    {
        MirFunc *fn = mir_add_func(m, "pick", rslice, 1);
        mir_add_local(m, fn, "a", rslice, 1, MIR_MODE_READ, 1);
        mir_add_local(m, fn, "b", rslice, 1, MIR_MODE_READ, 1);
        uint32_t bb = mir_add_block(m, fn, "entry");
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET, .has_ret_path = 1, .ret_path = mir_path_local(0) };
        MirFromDep d0[1] = { { 0, -1 } };
        mir_set_from_deps(m, fn, d0, 1);
        fn->assurance.space_c0 = 64;
        char h1[65], h2[65], h3[65], h4[65];
        mir_hash_func(m, fn, h1);
        mir_hash_func(m, fn, h2);
        assert(!strcmp(h1, h2)); /* deterministic */

        MirFromDep d01[2] = { { 0, -1 }, { 1, -1 } };
        mir_set_from_deps(m, fn, d01, 2);
        mir_hash_func(m, fn, h3);
        assert(strcmp(h1, h3) != 0); /* widening from() changes hash */

        fn->assurance.space_c0 = 65;
        mir_hash_func(m, fn, h4);
        assert(strcmp(h3, h4) != 0); /* loosening C0 changes hash */
    }

    arena_free(&a);
}

static void write_tmp(const char *path, const char *content) {
    FILE *f = fopen(path, "wb");
    assert(f != NULL);
    assert(fwrite(content, 1, strlen(content), f) == strlen(content));
    assert(fclose(f) == 0);
}

static void test_package_manifests(void) {
    char spec_path[] = "/tmp/wky_test_spec_XXXXXX";
    int fd1 = mkstemp(spec_path); assert(fd1 >= 0); close(fd1);
    write_tmp(spec_path,
              "[package]\n"
              "name = \"ringbuf-spec\"\n"
              "version = \"0.1.0\"\n"
              "kind = \"spec\"\n"
              "entry = \"src/spec.wky\"\n"
              "[dependencies]\n"
              "math-spec = \"../math-spec\"\n");
    Arena a; arena_init(&a, 16384);
    WkyPackage pkg; char err[256] = "";
    assert(wky_package_load(&a, spec_path, &pkg, err, sizeof(err)) == 1);
    assert(!strcmp(pkg.name, "ringbuf-spec") && pkg.kind == WKY_PKG_SPEC && pkg.dep_count == 1);

    /* Spec depending on impl must be rejected */
    write_tmp(spec_path,
              "[package]\n"
              "name = \"ringbuf-spec\"\n"
              "version = \"0.1.0\"\n"
              "kind = \"spec\"\n"
              "entry = \"src/spec.wky\"\n"
              "[dependencies]\n"
              "evil-impl = \"../evil-impl\"\n");
    assert(wky_package_load(&a, spec_path, &pkg, err, sizeof(err)) == 0);

    /* Impl missing package.spec must be rejected */
    write_tmp(spec_path,
              "[package]\n"
              "name = \"ringbuf-impl\"\n"
              "version = \"0.1.0\"\n"
              "kind = \"impl\"\n"
              "entry = \"src/lib.wky\"\n");
    assert(wky_package_load(&a, spec_path, &pkg, err, sizeof(err)) == 0);

    /* Entry escaping package root must be rejected */
    write_tmp(spec_path,
              "[package]\n"
              "name = \"ringbuf-impl\"\n"
              "version = \"0.1.0\"\n"
              "kind = \"impl\"\n"
              "entry = \"../outside.wky\"\n"
              "spec = \"../ringbuf-spec/wky.toml\"\n");
    assert(wky_package_load(&a, spec_path, &pkg, err, sizeof(err)) == 0);

    /* Valid impl manifest */
    write_tmp(spec_path,
              "[package]\n"
              "name = \"ringbuf-impl\"\n"
              "version = \"0.1.0\"\n"
              "kind = \"impl\"\n"
              "entry = \"src/lib.wky\"\n"
              "spec = \"../ringbuf-spec/wky.toml\"\n");
    assert(wky_package_load(&a, spec_path, &pkg, err, sizeof(err)) == 1);
    assert(pkg.kind == WKY_PKG_IMPL && strlen(pkg.manifest_hash_hex) == 64);

    unlink(spec_path);
    arena_free(&a);
}

int main(void) {
    test_transitive_types();
    test_disjoint_solver();
    test_ownership_and_partial_moves();
    test_origins_vec_views_and_boundaries();
    test_hygiene_and_hashing();
    test_package_manifests();
    puts("PASS: mir-core (types, disjoint, ownership, partial-moves, exclusivity, reentrancy, origin-sets, slots, transitive-holds, vec-mut, hygiene, hash, packages)");
    return 0;
}
