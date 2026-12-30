#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/asm_gate.h"
#include "still/concurrency_check.h"
#include "still/holdout.h"
#include "still/mesi_meter.h"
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
    MirField outer_fields[] = { { .name = "items", .type = mir_type_vec(m, mir_type_struct(m, "Inner", 0)) } };
    MirStruct *outer = mir_add_struct(m, "Outer", 0, 0, outer_fields, 1);
    assert(!outer->is_view);

    MirField inner_fields[] = { { .name = "text", .type = read_slice } };
    MirStruct *inner = mir_add_struct(m, "Inner", 0, 0, inner_fields, 1);
    assert(inner->is_view);
    assert(outer->is_view); /* propagated transitively! */
    assert(outer->is_unique); /* Vec makes Outer unique transitively! */

    /* Declaration-level unique struct (scalar field only -> move-only, no heap drop!) */
    MirField fd_fields[] = { { .name = "fd", .type = i32 } };
    MirStruct *fd_s = mir_add_struct(m, "Fd", 0, 1, fd_fields, 1);
    assert(fd_s->is_unique);
    assert(!mir_type_is_copy(m, mir_type_struct(m, "Fd", 0)));
    assert(!mir_type_has_heap_drop(m, mir_type_struct(m, "Fd", 0)));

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
    MirField fields[] = { { .name = "a", .type = own }, { .name = "b", .type = own } };
    mir_add_struct(m, "Pair", 0, 1, fields, 2);
    MirType *pair_ty = mir_type_struct(m, "Pair", 0);

    /* 1. Double move rejected */
    {
        MirFunc *fn = mir_add_func(m, "double_move", mir_type_prim(m, MIR_TY_VOID), 1);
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
        MirFunc *fn = mir_add_func(m, "partial_ok", mir_type_prim(m, MIR_TY_VOID), 1);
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
        MirFunc *fn = mir_add_func(m, "partial_bad", mir_type_prim(m, MIR_TY_VOID), 1);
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
        MirFunc *fn = mir_add_func(m, "loop_double_move", mir_type_prim(m, MIR_TY_VOID), 1);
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
        MirFunc *fn = mir_add_func(m, "branch_maybe_move", mir_type_prim(m, MIR_TY_VOID), 1);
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
        MirFunc *fn = mir_add_func(m, "swap_fact_ok", mir_type_prim(m, MIR_TY_VOID), 1);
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
        MirFunc *fn = mir_add_func(m, "swap_no_fact_bad", mir_type_prim(m, MIR_TY_VOID), 1);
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
        MirFunc *fn = mir_add_func(m, "reentrant_cb", mir_type_prim(m, MIR_TY_VOID), 1);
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
        MirHoldsDep hd = { .dst_param = 1, .src_param = 0 };
        mir_set_holds_deps(m, collect, &hd, 1);
        assert_ok(m, collect, "collect_decl");
    }

    /* 1. Multi-owner vec(TokenView): locks BOTH input and other; NLL unlocks after last use */
    {
        MirFunc *fn = mir_add_func(m, "multi_owner_vec_bad", mir_type_prim(m, MIR_TY_VOID), 1);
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
        MirFunc *fn = mir_add_func(m, "overwrite_narrows_ok", mir_type_prim(m, MIR_TY_VOID), 1);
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
        MirFunc *fn = mir_add_func(m, "self_push_bad", mir_type_prim(m, MIR_TY_VOID), 1);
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
        MirFunc *fn = mir_add_func(m, "transitive_holds_bad", mir_type_prim(m, MIR_TY_VOID), 1);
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
        MirFromDep d0 = { .param_index = 0 };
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
        MirField sfields[] = { { .name = "len", .type = i32 } };
        mir_add_struct(m, "BufHeader", 0, 0, sfields, 1);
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

    /* 6. Two-slot origin back-propagation catches UAF through dead `mut` borrow! */
    {
        MirFunc *fn = mir_add_func(m, "two_slot_uaf_caught", mir_type_prim(m, MIR_TY_VOID), 1);
        uint32_t outer = mir_add_local(m, fn, "outer", vec_r, 0, MIR_MODE_COPY, 1);
        uint32_t local_buf = mir_add_local(m, fn, "local_buf", own_u8, 0, MIR_MODE_COPY, 2);
        uint32_t view_l = mir_add_local(m, fn, "v", rslice, 0, MIR_MODE_COPY, 3);
        uint32_t r = mir_add_local(m, fn, "r", mir_type_view_ref(m, MIR_ORIGIN_MUT, vec_r), 0, MIR_MODE_MUT, 4);
        uint32_t popped = mir_add_local(m, fn, "popped", rslice, 0, MIR_MODE_COPY, 7);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_NEW, .dst_local = outer });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_ALLOC, .dst_local = local_buf, .int_imm = 8 });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_SUBVIEW, .dst_local = view_l, .has_src_path = 1, .src_path = mir_path_local(local_buf) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_LOAN_MUT, .dst_local = r, .has_src_path = 1, .src_path = mir_path_local(outer), .is_scoped_suspend = 1 });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_PUSH, .line = 5, .dst_local = MIR_NO_LOCAL, .has_dst_path = 1,
                                     .dst_path = mir_path_deref(&a, mir_path_local(r)),
                                     .has_src_path = 1, .src_path = mir_path_local(view_l) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_END_SCOPE, .line = 6, .dst_local = r });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_END_SCOPE, .line = 6, .dst_local = local_buf });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_POP, .line = 7, .dst_local = popped, .has_src_path = 1, .src_path = mir_path_local(outer) });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_err(m, fn, MIR_ERR_ORIGIN_LOCK, "two_slot_uaf_caught");
    }

    /* 7. Scoped `mut` reborrow suspension rejects outer access inside `with` scope */
    {
        MirFunc *fn = mir_add_func(m, "scoped_suspend_bad", i32, 1);
        uint32_t x = mir_add_local(m, fn, "x", i32, 1, MIR_MODE_MUT, 1);
        uint32_t inner = mir_add_local(m, fn, "inner", i32, 0, MIR_MODE_MUT, 2);
        uint32_t tmp = mir_add_local(m, fn, "tmp", i32, 0, MIR_MODE_COPY, 3);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_LOAN_MUT, .dst_local = inner, .has_src_path = 1, .src_path = mir_path_local(x), .is_scoped_suspend = 1 });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_LOAD, .line = 3, .dst_local = tmp, .has_src_path = 1, .src_path = mir_path_local(x) });
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_END_SCOPE, .dst_local = inner });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET, .has_ret_path = 1, .ret_path = mir_path_local(tmp) };
        assert_err(m, fn, MIR_ERR_EXCLUSIVITY, "scoped_suspend_bad");
    }

    /* 8. vec(mut Elem) rejected unconditionally under read-only view law */
    {
        MirFunc *fn = mir_add_func(m, "vec_mut_forbidden", mir_type_prim(m, MIR_TY_VOID), 1);
        uint32_t out = mir_add_local(m, fn, "out", vec_m, 0, MIR_MODE_COPY, 1);
        uint32_t bb = mir_add_block(m, fn, "entry");
        mir_emit(m, fn, bb, (MirInst){ .op = MIR_OP_VEC_NEW, .dst_local = out });
        fn->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET };
        assert_err(m, fn, MIR_ERR_ORIGIN_BOUNDARY, "vec_mut_forbidden");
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
        MirFromDep d0[1] = { { 0 } };
        mir_set_from_deps(m, fn, d0, 1);
        fn->assurance.space_c0 = 64;
        char h1[65], h2[65], h3[65], h4[65];
        mir_hash_func(m, fn, h1);
        mir_hash_func(m, fn, h2);
        assert(!strcmp(h1, h2)); /* deterministic */

        MirFromDep d01[2] = { { 0 }, { 1 } };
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

static void test_asm_gate_x86_and_arm64(void) {
    Arena a;
    arena_init(&a, 32768);
    WkyAsmReport rep;
    char err[512] = "";

    /* x86-64 clean leaf + call chain = 16 + 40 = 56 bytes */
    const char *x86_ok =
        "file format elf64-x86-64\n"
        "0000000000000000 <entry>:\n"
        "   0: 55               pushq %rbp\n"
        "   1: 48 83 ec 20      subq $0x20, %rsp\n"
        "   5: e8 00 00 00 00   callq 0x0 <leaf>\n"
        "   a: c3               retq\n"
        "0000000000000010 <leaf>:\n"
        "  10: 48 83 ec 10      subq $0x10, %rsp\n"
        "  14: c3               retq\n";
    assert(wky_asm_gate_check_text(&a, x86_ok, WKY_ASM_ARCH_X86_64, NULL, 64, 1, &rep, err, sizeof(err)) == WKY_ASM_OK);
    assert(rep.worst_stack_bytes == 56);
    assert(wky_asm_gate_check_text(&a, x86_ok, WKY_ASM_ARCH_X86_64, NULL, 32, 0, &rep, err, sizeof(err)) == WKY_ASM_STACK_EXCEEDED);

    /* x86-64 transitive 2-hop trap: entry -> mid -> leaf(ud2) */
    const char *x86_trap =
        "0000000000000000 <entry>:\n"
        "   0: e8 00 00 00 00 callq 0x0 <mid>\n"
        "   5: c3             retq\n"
        "0000000000000010 <mid>:\n"
        "  10: e8 00 00 00 00 callq 0x0 <leaf>\n"
        "  15: c3             retq\n"
        "0000000000000020 <leaf>:\n"
        "  20: 0f 0b          ud2\n";
    assert(wky_asm_gate_check_text(&a, x86_trap, WKY_ASM_ARCH_X86_64, NULL, 65536, 0, &rep, err, sizeof(err)) == WKY_ASM_TRAP_FOUND);

    /* entry inlined an arithmetic helper and separately calls mid. Only
     * the latter reaches leaf's trap. Losing attribution must fail closed. */
    {
        MirInst body = {.op = MIR_OP_CHECKED_BINOP};
        MirBlock block = {.insts = &body, .inst_count = 1};
        MirFunc helper = {.name = "arithmetic", .blocks = &block, .block_count = 1};
        helper.assurance.is_no_abort = 1;
        MirInst calls[] = {{.op = MIR_OP_CALL, .callee_name = helper.name},
                           {.op = MIR_OP_CALL, .callee_name = "mid"}};
        MirBlock outer = {.insts = calls, .inst_count = 2};
        MirFunc entry = {.name = "entry", .blocks = &outer, .block_count = 1, .next = &helper};
        MirModule mod = {.funcs = &entry};
        assert(wky_asm_gate_check_text(&a, x86_trap, WKY_ASM_ARCH_X86_64, &mod, 65536, 0,
                                       &rep, err, sizeof(err)) == WKY_ASM_OK);
        outer.inst_count = 1;
        assert(wky_asm_gate_check_text(&a, x86_trap, WKY_ASM_ARCH_X86_64, &mod, 65536, 0,
                                       &rep, err, sizeof(err)) == WKY_ASM_TRAP_FOUND);
        outer.inst_count = 2;
        body = calls[1];
        assert(wky_asm_gate_check_text(&a, x86_trap, WKY_ASM_ARCH_X86_64, &mod, 65536, 0,
                                       &rep, err, sizeof(err)) == WKY_ASM_TRAP_FOUND);
    }

    /* x86-64 dynamic alloca, indirect call, recursion, CT violations */
    assert(wky_asm_gate_check_text(&a, "0 <f>:\n 0: 48 29 c4 subq %rax, %rsp\n", WKY_ASM_ARCH_X86_64, NULL, 65536, 0, &rep, err, sizeof(err)) == WKY_ASM_DYNAMIC_ALLOCA);
    assert(wky_asm_gate_check_text(&a, "0 <f>:\n 0: ff d0 callq *%rax\n", WKY_ASM_ARCH_X86_64, NULL, 65536, 0, &rep, err, sizeof(err)) == WKY_ASM_INDIRECT_CALL);
    assert(wky_asm_gate_check_text(&a, "0 <f>:\n 0: e8 00 callq 0 <f>\n", WKY_ASM_ARCH_X86_64, NULL, 65536, 0, &rep, err, sizeof(err)) == WKY_ASM_RECURSION);
    assert(wky_asm_gate_check_text(&a, "0 <f>:\n 0: 48 f7 f9 idivq %rcx\n", WKY_ASM_ARCH_X86_64, NULL, 65536, 1, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);
    assert(wky_asm_gate_check_text(&a, "0 <f>:\n 0: f3 a4 rep movsb\n", WKY_ASM_ARCH_X86_64, NULL, 65536, 1, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);

    /* ARM64 brk, sdiv, blr, dynamic sub sp, stp pre-index stack calc */
    const char *arm_ok =
        "0000000000000000 <_entry>:\n"
        "   0: a9be7bfd stp x29, x30, [sp, #-32]!\n"
        "   4: d10103ff sub sp, sp, #0x40\n"
        "   8: d65f03c0 ret\n";
    assert(wky_asm_gate_check_text(&a, arm_ok, WKY_ASM_ARCH_ARM64, NULL, 128, 1, &rep, err, sizeof(err)) == WKY_ASM_OK);
    assert(rep.worst_stack_bytes == 96);
    assert(wky_asm_gate_check_text(&a, "0 <_f>:\n 0: d4200020 brk #0x1\n", WKY_ASM_ARCH_ARM64, NULL, 65536, 0, &rep, err, sizeof(err)) == WKY_ASM_TRAP_FOUND);
    assert(wky_asm_gate_check_text(&a, "0 <_f>:\n 0: 9ac10c00 sdiv x0, x0, x1\n", WKY_ASM_ARCH_ARM64, NULL, 65536, 1, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);
    assert(wky_asm_gate_check_text(&a, "0 <_f>:\n 0: d63f0100 blr x8\n", WKY_ASM_ARCH_ARM64, NULL, 65536, 0, &rep, err, sizeof(err)) == WKY_ASM_INDIRECT_CALL);
    assert(wky_asm_gate_check_text(&a, "0 <_f>:\n 0: cb2863ff sub sp, sp, x8\n", WKY_ASM_ARCH_ARM64, NULL, 65536, 0, &rep, err, sizeof(err)) == WKY_ASM_DYNAMIC_ALLOCA);

    /* Part 2: compiler-synthesized CT-unsafe helper calls (memcpy, memset, __udivti3) */
    assert(wky_asm_gate_check_text(&a, "0 <_f>:\n 0: 94000000 bl _memcpy\n", WKY_ASM_ARCH_ARM64, NULL, 65536, 1, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);
    assert(wky_asm_gate_check_text(&a, "0 <f>:\n 0: e8 00 callq 0 <__udivti3>\n", WKY_ASM_ARCH_X86_64, NULL, 65536, 1, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);

    /* Phase 3: x86-64 DOITM CFG parity (lfence dominance, tail-call ban, stack/XMM/GPR scrubbing) */
    {
        const char *x86_ct_ok =
            "file format elf64-x86-64\n"
            "0000000000000000 <sec_x86>:\n"
            "   0: 55                 pushq %rbp\n"
            "   1: 48 89 e5           movq %rsp, %rbp\n"
            "   4: 48 83 ec 10        subq $0x10, %rsp\n"
            "   8: 0f ae e8           lfence\n"
            "   b: 48 89 7d f8        movq %rdi, -8(%rbp)\n"
            "   f: 48 8b 4d f8        movq -8(%rbp), %rcx\n"
            "  13: 66 48 0f 6e c1     movq %rcx, %xmm0\n"
            "  18: 48 89 c8           movq %rcx, %rax\n"
            "  1b: 66 0f ef c0        pxor %xmm0, %xmm0\n"
            "  1f: 48 31 c9           xorq %rcx, %rcx\n"
            "  22: 48 c7 45 f8 00     movq $0, -8(%rbp)\n"
            "  27: c9                 leaveq\n"
            "  28: c3                 retq\n";
        assert(wky_asm_gate_check_text(&a, x86_ct_ok, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_OK);

        /* Missing lfence */
        const char *x86_no_lfence =
            "0 <f>:\n 0: 48 89 f8 movq %rdi, %rax\n 3: c3 retq\n";
        assert(wky_asm_gate_check_text(&a, x86_no_lfence, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);

        /* External tail-call jump bypasses scrubbing */
        const char *x86_tail =
            "0 <f>:\n 0: 0f ae e8 lfence\n 3: e9 00 00 00 00 jmpq 0 <helper>\n";
        assert(wky_asm_gate_check_text(&a, x86_tail, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);

        /* Unscrubbed caller-saved GPR %rcx */
        const char *x86_dirty_gpr =
            "0 <f>:\n 0: 0f ae e8 lfence\n 3: 48 89 f9 movq %rdi, %rcx\n 6: 48 89 c8 movq %rcx, %rax\n 9: c3 retq\n";
        assert(wky_asm_gate_check_text(&a, x86_dirty_gpr, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);

        /* Early-return branch skips XMM0 scrub */
        const char *x86_dirty_xmm =
            "0 <f>:\n"
            "   0: 0f ae e8           lfence\n"
            "   3: 66 48 0f 6e c7     movq %rdi, %xmm0\n"
            "   8: 48 85 f6           testq %rsi, %rsi\n"
            "   b: 74 05              je 0x12\n"
            "   d: 66 0f ef c0        pxor %xmm0, %xmm0\n"
            "  11: c3                 retq\n"
            "  12: c3                 retq\n";
        assert(wky_asm_gate_check_text(&a, x86_dirty_xmm, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);

        /* Early-return branch skips stack scrub */
        const char *x86_dirty_stk =
            "0 <f>:\n"
            "   0: 55                 pushq %rbp\n"
            "   1: 48 89 e5           movq %rsp, %rbp\n"
            "   4: 0f ae e8           lfence\n"
            "   7: 48 89 7d f8        movq %rdi, -8(%rbp)\n"
            "   b: 48 85 f6           testq %rsi, %rsi\n"
            "   e: 74 08              je 0x18\n"
            "  10: 48 c7 45 f8 00     movq $0, -8(%rbp)\n"
            "  17: c3                 retq\n"
            "  18: c3                 retq\n";
        assert(wky_asm_gate_check_text(&a, x86_dirty_stk, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);

        /* Phase 3.5: void-returning @secret functions must also scrub x0 (ARM64) and rax (x86-64). */
        {
            MirModule *vm = mir_module_new(&a, "void_sec");
            MirFunc *vf = mir_add_func(vm, "wipe", mir_type_prim(vm, MIR_TY_VOID), 1);
            vf->assurance.is_secret = 1;
            vf->assurance.is_boundary = 1;

            const char *arm_void_dirty_x0 =
                "0 <_wipe>:\n"
                "   0: d503415f msr DIT, #0x1\n"
                "   4: d5033fdf isb\n"
                "   8: 8b010000 add x0, x0, x1\n"
                "   c: d65f03c0 ret\n";
            assert(wky_asm_gate_check_text(&a, arm_void_dirty_x0, WKY_ASM_ARCH_ARM64, vm, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);
            const char *arm_void_clean_x0 =
                "0 <_wipe>:\n"
                "   0: d503415f msr DIT, #0x1\n"
                "   4: d5033fdf isb\n"
                "   8: 8b010000 add x0, x0, x1\n"
                "   c: aa1f03e0 mov x0, xzr\n"
                "  10: d65f03c0 ret\n";
            assert(wky_asm_gate_check_text(&a, arm_void_clean_x0, WKY_ASM_ARCH_ARM64, vm, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_OK);

            const char *x86_void_dirty_rax =
                "0 <wipe>:\n"
                "   0: 0f ae e8     lfence\n"
                "   3: 48 89 f8     movq %rdi, %rax\n"
                "   6: c3           retq\n";
            assert(wky_asm_gate_check_text(&a, x86_void_dirty_rax, WKY_ASM_ARCH_X86_64, vm, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);
            const char *x86_void_clean_rax =
                "0 <wipe>:\n"
                "   0: 0f ae e8     lfence\n"
                "   3: 48 89 f8     movq %rdi, %rax\n"
                "   6: 48 31 c0     xorq %rax, %rax\n"
                "   9: c3           retq\n";
            assert(wky_asm_gate_check_text(&a, x86_void_clean_rax, WKY_ASM_ARCH_X86_64, vm, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_OK);
        }

        /* Phase 3.5: x86-64 AVX/AVX-512 upper lane (ymm0..15 / zmm0..31) & vzeroupper tracking. */
        {
            /* Legacy SSE pxor %xmm0 leaves upper ymm0 lane dirty -> REJECT */
            const char *avx_legacy_only =
                "0 <f>:\n"
                "   0: 0f ae e8           lfence\n"
                "   3: c5 f5 d4 c0        vpaddq %ymm0, %ymm1, %ymm0\n"
                "   7: 66 0f ef c0        pxor %xmm0, %xmm0\n"
                "   b: c3                 retq\n";
            assert(wky_asm_gate_check_text(&a, avx_legacy_only, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);

            /* vzeroupper alone leaves lower xmm0 dirty -> REJECT */
            const char *avx_vzu_only =
                "0 <f>:\n"
                "   0: 0f ae e8           lfence\n"
                "   3: c5 f5 d4 c0        vpaddq %ymm0, %ymm1, %ymm0\n"
                "   7: c5 f8 77           vzeroupper\n"
                "   a: c3                 retq\n";
            assert(wky_asm_gate_check_text(&a, avx_vzu_only, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);

            /* Full-width VEX vpxor + vzeroupper -> PASS */
            const char *avx_vpxor_ok =
                "0 <f>:\n"
                "   0: 0f ae e8           lfence\n"
                "   3: c5 f5 d4 c0        vpaddq %ymm0, %ymm1, %ymm0\n"
                "   7: c5 fd ef c0        vpxor %ymm0, %ymm0, %ymm0\n"
                "   b: c5 f8 77           vzeroupper\n"
                "   e: c3                 retq\n";
            assert(wky_asm_gate_check_text(&a, avx_vpxor_ok, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_OK);

            /* Legacy pxor + vzeroupper clears both lower & upper lanes of ymm0 -> PASS */
            const char *avx_sse_plus_vzu_ok =
                "0 <f>:\n"
                "   0: 0f ae e8           lfence\n"
                "   3: c5 f5 d4 c0        vpaddq %ymm0, %ymm1, %ymm0\n"
                "   7: 66 0f ef c0        pxor %xmm0, %xmm0\n"
                "   b: c5 f8 77           vzeroupper\n"
                "   e: c3                 retq\n";
            assert(wky_asm_gate_check_text(&a, avx_sse_plus_vzu_ok, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_OK);

            /* zmm20 is NOT cleared by vzeroupper -> REJECT; EVEX vpxorq %zmm20 clears it -> PASS */
            const char *avx512_zmm20_bad =
                "0 <f>:\n"
                "   0: 0f ae e8           lfence\n"
                "   3: 62 e1 fd 48 d4 e0  vpaddq %zmm0, %zmm0, %zmm20\n"
                "   9: c5 f8 77           vzeroupper\n"
                "   c: c3                 retq\n";
            assert(wky_asm_gate_check_text(&a, avx512_zmm20_bad, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);

            const char *avx512_zmm20_ok =
                "0 <f>:\n"
                "   0: 0f ae e8           lfence\n"
                "   3: 62 e1 fd 48 d4 e0  vpaddq %zmm0, %zmm0, %zmm20\n"
                "   9: 62 a1 dd 40 ef e4  vpxorq %zmm20, %zmm20, %zmm20\n"
                "   f: c3                 retq\n";
            assert(wky_asm_gate_check_text(&a, avx512_zmm20_ok, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_OK);

            /* AVX-512 merge-masked vpxord {%k1} does NOT guarantee full scrubbing -> REJECT */
            const char *avx512_masked_bad =
                "0 <f>:\n"
                "   0: 0f ae e8           lfence\n"
                "   3: 62 f1 fd 48 d4 c0  vpaddq %zmm0, %zmm0, %zmm0{%k1}\n"
                "   9: 62 f1 fd 49 ef c0  vpxorq %zmm0, %zmm0, %zmm0{%k1}\n"
                "   f: c3                 retq\n";
            assert(wky_asm_gate_check_text(&a, avx512_masked_bad, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);

            /* Partial 8-bit `xor %al, %al` does NOT scrub upper 56 bits of %rax on void @secret -> REJECT */
            MirModule *vm3 = mir_module_new(&a, "void_part");
            MirFunc *vf3 = mir_add_func(vm3, "wipe_part", mir_type_prim(vm3, MIR_TY_VOID), 1);
            vf3->assurance.is_secret = 1;
            const char *x86_partial_al_bad =
                "0 <wipe_part>:\n"
                "   0: 0f ae e8           lfence\n"
                "   3: 48 89 f8           movq %rdi, %rax\n"
                "   6: 30 c0              xor %al, %al\n"
                "   8: c3                 retq\n";
            assert(wky_asm_gate_check_text(&a, x86_partial_al_bad, WKY_ASM_ARCH_X86_64, vm3, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);

            /* AVX-512 opmask registers k0..k7: vpcmp* / kmov* dirty k1/k3/k7;
             * vzeroupper does NOT clear k-regs; only unmasked kxor{b,w,d,q} %kN, %kN, %kN scrubs them! */
            const char *avx512_k1_dirty =
                "0 <f>:\n"
                "   0: 0f ae e8           lfence\n"
                "   3: 62 f3 f5 48 1f c8 00 vpcmpq $0, %zmm0, %zmm1, %k1\n"
                "   a: c3                 retq\n";
            assert(wky_asm_gate_check_text(&a, avx512_k1_dirty, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);
            assert(strstr(err, "opmask") != NULL);

            const char *avx512_k1_vzu_bad =
                "0 <f>:\n"
                "   0: 0f ae e8           lfence\n"
                "   3: 62 f3 f5 48 1f c8 00 vpcmpq $0, %zmm0, %zmm1, %k1\n"
                "   a: c5 f8 77           vzeroupper\n"
                "   d: c3                 retq\n";
            assert(wky_asm_gate_check_text(&a, avx512_k1_vzu_bad, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);

            const char *avx512_k3_kmov_bad =
                "0 <f>:\n"
                "   0: 0f ae e8           lfence\n"
                "   3: c4 e1 fb 92 d8     kmovq %rax, %k3\n"
                "   8: c3                 retq\n";
            assert(wky_asm_gate_check_text(&a, avx512_k3_kmov_bad, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);

            const char *avx512_k1_masked_zero_bad =
                "0 <f>:\n"
                "   0: 0f ae e8           lfence\n"
                "   3: 62 f3 f5 48 1f c8 00 vpcmpq $0, %zmm0, %zmm1, %k1\n"
                "   a: c5 f4 47 c9        kxorw %k1, %k1, %k1{%k2}\n"
                "   e: c3                 retq\n";
            assert(wky_asm_gate_check_text(&a, avx512_k1_masked_zero_bad, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);

            const char *avx512_k1_ok =
                "0 <f>:\n"
                "   0: 0f ae e8           lfence\n"
                "   3: 62 f3 f5 48 1f c8 00 vpcmpq $0, %zmm0, %zmm1, %k1\n"
                "   a: c5 f4 47 c9        kxorw %k1, %k1, %k1\n"
                "   e: c3                 retq\n";
            assert(wky_asm_gate_check_text(&a, avx512_k1_ok, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_OK);

            /* Early exit branch skipping kxorq %k7 -> REJECT across CFG */
            const char *avx512_k7_early_ret_bad =
                "0 <f>:\n"
                "   0: 0f ae e8           lfence\n"
                "   3: c4 e1 fb 92 f8     kmovq %rax, %k7\n"
                "   8: 74 06              je 10 <f+0x10>\n"
                "   a: c4 e1 c4 47 ff     kxorq %k7, %k7, %k7\n"
                "   f: c3                 retq\n"
                "  10: c3                 retq\n";
            assert(wky_asm_gate_check_text(&a, avx512_k7_early_ret_bad, WKY_ASM_ARCH_X86_64, NULL, 65536, 3, &rep, err, sizeof(err)) == WKY_ASM_CT_VIOLATION);
        }
    }

    /* Part 2: bounded recursion with @decreases + @max_depth passes stack check ONLY when depth_bound_proved */
    {
        MirModule *rm = mir_module_new(&a, "rec");
        MirFunc *rf = mir_add_func(rm, "fact", mir_type_prim(rm, MIR_TY_U64), 1);
        rf->assurance.is_boundary = 1;
        rf->decreases_expr = "n";
        rf->assurance.max_depth = 8;
        rf->depth_bound_proved = 0;
        const char *rec_asm =
            "0000000000000000 <_fact>:\n"
            "   0: a9be7bfd stp x29, x30, [sp, #-32]!\n"
            "   4: 94000000 bl 0 <_fact>\n"
            "   8: d65f03c0 ret\n";
        assert(wky_asm_gate_check_text(&a, rec_asm, WKY_ASM_ARCH_ARM64, rm, 512, 0, &rep, err, sizeof(err)) == WKY_ASM_RECURSION);
        rf->depth_bound_proved = 1;
        assert(wky_asm_gate_check_text(&a, rec_asm, WKY_ASM_ARCH_ARM64, rm, 512, 0, &rep, err, sizeof(err)) == WKY_ASM_OK);
        assert(rep.worst_stack_bytes == 256); /* 32 * 8 */
        assert(wky_asm_gate_check_text(&a, rec_asm, WKY_ASM_ARCH_ARM64, rm, 128, 0, &rep, err, sizeof(err)) == WKY_ASM_STACK_EXCEEDED);
        /* Overflow check: huge max_depth * frame_bytes must fail closed instead of wrapping uint64_t */
        rf->assurance.max_depth = UINT64_MAX;
        assert(wky_asm_gate_check_text(&a, rec_asm, WKY_ASM_ARCH_ARM64, rm, UINT64_MAX, 0, &rep, err, sizeof(err)) == WKY_ASM_STACK_EXCEEDED);
    }

    arena_free(&a);
}

static void test_holdout_rolling_window(void) {
    char state_path[] = "/tmp/wky_holdout_XXXXXX";
    int fd = mkstemp(state_path); assert(fd >= 0); close(fd);
    unlink(state_path); /* start fresh */
    WkyHoldoutDecision d;
    char err[256] = "";
    assert(wky_holdout_check_and_record(state_path, "repoA", "ringbuf::next", 1000, 3600, 3, &d, err, sizeof(err)) == WKY_HOLDOUT_ALLOW && d.attempts_in_window == 1);
    assert(wky_holdout_check_and_record(state_path, "repoA", "ringbuf::next", 1100, 3600, 3, &d, err, sizeof(err)) == WKY_HOLDOUT_ALLOW && d.attempts_in_window == 2);
    assert(wky_holdout_check_and_record(state_path, "repoA", "ringbuf::next", 1200, 3600, 3, &d, err, sizeof(err)) == WKY_HOLDOUT_ALLOW && d.attempts_in_window == 3);
    /* 4th attempt inside rolling window denied AND corpus rotated! */
    assert(wky_holdout_check_and_record(state_path, "repoA", "ringbuf::next", 1300, 3600, 3, &d, err, sizeof(err)) == WKY_HOLDOUT_RATE_LIMITED && d.rotated == 1 && d.corpus_epoch == 1);
    /* Independent boundary is unaffected */
    assert(wky_holdout_check_and_record(state_path, "repoA", "other::fn", 1300, 3600, 3, &d, err, sizeof(err)) == WKY_HOLDOUT_ALLOW && d.attempts_in_window == 1);
    /* Window expiry resets attempts and rotates corpus epoch */
    assert(wky_holdout_check_and_record(state_path, "repoA", "ringbuf::next", 5000, 3600, 3, &d, err, sizeof(err)) == WKY_HOLDOUT_ALLOW && d.attempts_in_window == 1 && d.corpus_epoch == 2);
    unlink(state_path);
}

static void test_phase4_concurrency_mir_core(void) {
    Arena a;
    arena_init(&a, 65536);
    MirModule *m = mir_module_new(&a, "conc_core");
    /* 1. mir_type_is_send: Shared<u64> non-Send, AtomicShared<u64> Send, struct with Shared non-Send */
    MirType *u64_t = mir_type_prim(m, MIR_TY_U64);
    MirType *sh_t = mir_type_shared(m, u64_t, 0);
    MirType *ash_t = mir_type_shared(m, u64_t, 1);
    MirType *vw_t = mir_type_view_slice(m, MIR_ORIGIN_READ, u64_t);
    assert(mir_type_is_send(m, u64_t) == 1);
    assert(mir_type_is_send(m, ash_t) == 1);
    assert(mir_type_is_send(m, sh_t) == 0);
    assert(mir_type_is_send(m, vw_t) == 0);
    assert(mir_type_is_send(m, mir_type_shared(m, sh_t, 1)) == 0); /* AtomicShared<Shared<u64>> non-Send! */

    /* 2. Direct MIR lock inversion caught by wky_concurrency_verify_module */
    MirFunc *f = mir_add_func(m, "bad_inv", mir_type_prim(m, MIR_TY_VOID), 1);
    f->assurance.effect_mask = WKY_EFF_SYNC;
    uint32_t bb = mir_add_block(m, f, "entry");
    mir_emit(m, f, bb, (MirInst){ .op = MIR_OP_LOCK_ACQUIRE, .line = 2, .dst_local = MIR_NO_LOCAL, .lock_level = 2 });
    mir_emit(m, f, bb, (MirInst){ .op = MIR_OP_LOCK_ACQUIRE, .line = 3, .dst_local = MIR_NO_LOCAL, .lock_level = 1 });
    mir_emit(m, f, bb, (MirInst){ .op = MIR_OP_LOCK_RELEASE, .line = 4, .dst_local = MIR_NO_LOCAL, .lock_level = 1 });
    mir_emit(m, f, bb, (MirInst){ .op = MIR_OP_LOCK_RELEASE, .line = 5, .dst_local = MIR_NO_LOCAL, .lock_level = 2 });
    f->blocks[bb].term = (MirTerm){ .kind = MIR_TERM_RET, .line = 6 };
    WkyConcReport crep;
    char err[256] = "";
    assert(wky_concurrency_verify_module(&a, m, &crep, err, sizeof(err)) == WKY_CONC_DEADLOCK_ORDER);

    /* 3. Direct 4-core MESI simulation determinism check under ASan+UBSan */
    MirModule *mm = mir_module_new(&a, "mesi_core");
    MirField sf[1] = {{ .name = "w", .type = u64_t }};
    MirStruct *st = mir_add_struct(mm, "AlignedSlot", 0, 1, sf, 1);
    st->align_bytes = 64;
    MirFunc *mf = mir_add_func(mm, "sh_op", u64_t, 1);
    mf->assurance.progress_class = WKY_PROG_SHARDED;
    mf->assurance.progress_shards = 16;
    mf->assurance.shard_struct_name = "AlignedSlot";
    uint32_t p_key = mir_add_local(mm, mf, "key", u64_t, 1, MIR_MODE_COPY, 1);
    uint32_t c15 = mir_add_local(mm, mf, "c15", u64_t, 0, MIR_MODE_COPY, 1);
    uint32_t s = mir_add_local(mm, mf, "s", u64_t, 0, MIR_MODE_COPY, 1);
    uint32_t b0 = mir_add_block(mm, mf, "entry");
    mir_emit(mm, mf, b0, (MirInst){ .op = MIR_OP_CONST_INT, .dst_local = c15, .int_imm = 15 });
    mir_emit(mm, mf, b0, (MirInst){ .op = MIR_OP_WRAP_BINOP, .sub_op = MIR_BIN_AND, .dst_local = s,
        .has_src_path = 1, .src_path = mir_path_local(p_key),
        .has_src2_path = 1, .src2_path = mir_path_local(c15) });
    mir_emit(mm, mf, b0, (MirInst){ .op = MIR_OP_LOCK_ACQUIRE, .dst_local = MIR_NO_LOCAL, .lock_level = 1,
        .has_src_path = 1, .src_path = mir_path_local(s) });
    mir_emit(mm, mf, b0, (MirInst){ .op = MIR_OP_LOCK_RELEASE, .dst_local = MIR_NO_LOCAL, .lock_level = 1,
        .has_src_path = 1, .src_path = mir_path_local(s) });
    mf->blocks[b0].term = (MirTerm){ .kind = MIR_TERM_RET, .has_ret_path = 1, .ret_path = mir_path_local(s) };
    WkyMesiConfig mc = { .cores = 4, .ops_per_core = 128, .seed = 777, .min_scaling = 2.5, .max_skew = 2.0, .enforce_false_sharing = 1 };
    WkyMesiReport mr1, mr2;
    assert(wky_mesi_meter_func(mm, "sh_op", &mc, &mr1, err, sizeof(err)) == WKY_MESI_OK);
    assert(wky_mesi_meter_func(mm, "sh_op", &mc, &mr2, err, sizeof(err)) == WKY_MESI_OK);
    assert(mr1.cycles_multi == mr2.cycles_multi && mr1.false_sharing_events == 0 && mr1.scaling_efficiency >= 2.5);
    arena_free(&a);
}

int main(void) {
    test_transitive_types();
    test_disjoint_solver();
    test_ownership_and_partial_moves();
    test_origins_vec_views_and_boundaries();
    test_hygiene_and_hashing();
    test_package_manifests();
    test_asm_gate_x86_and_arm64();
    test_holdout_rolling_window();
    test_phase4_concurrency_mir_core();
    puts("PASS: mir-core (unique-struct, two-slot origins, scoped-suspend, no-vec-mut, asm-gate, holdout, phase4-concurrency)");
    return 0;
}
