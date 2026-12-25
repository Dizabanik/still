#include "still/arena.h"
#include "still/mir.h"
#include "still/vir.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static MirFunc *build_sdiv_func(Arena *arena, MirModule *mod) {
    MirType *ti32 = mir_type_prim(mod, MIR_TY_I32);
    MirFunc *fn = mir_add_func(mod, "safe_div", ti32, 1);
    fn->requires_expr = "b != 0 && !(a == -2147483648 && b == -1)";
    fn->ensures_expr = "ret == a / b";
    uint32_t la = mir_add_local(mod, fn, "a", ti32, 1, MIR_MODE_COPY, 1);
    uint32_t lb = mir_add_local(mod, fn, "b", ti32, 1, MIR_MODE_COPY, 1);
    uint32_t lres = mir_add_local(mod, fn, "_res", ti32, 0, MIR_MODE_COPY, 1);
    uint32_t bid = mir_add_block(mod, fn, "entry");

    MirInst div_in = {0};
    div_in.op = MIR_OP_CHECKED_BINOP;
    div_in.sub_op = MIR_BIN_DIV;
    div_in.dst_local = lres;
    div_in.has_src_path = 1; div_in.src_path = mir_path_local(la);
    div_in.has_src2_path = 1; div_in.src2_path = mir_path_local(lb);
    div_in.line = 1; div_in.col = 1;
    mir_emit(mod, fn, bid, div_in);

    fn->blocks[bid].term.kind = MIR_TERM_RET;
    fn->blocks[bid].term.has_ret_path = 1;
    fn->blocks[bid].term.ret_path = mir_path_local(lres);
    (void)arena;
    return fn;
}

static MirFunc *build_loop_func(Arena *arena, MirModule *mod) {
    MirType *ti32 = mir_type_prim(mod, MIR_TY_I32);
    MirFunc *fn = mir_add_func(mod, "loop_fn", ti32, 1);
    uint32_t lx = mir_add_local(mod, fn, "x", ti32, 1, MIR_MODE_COPY, 1);
    uint32_t bid = mir_add_block(mod, fn, "entry");
    fn->blocks[bid].term.kind = MIR_TERM_BR;
    fn->blocks[bid].term.target = bid;
    (void)lx; (void)arena;
    return fn;
}

static VirObligation *clone_obs(Arena *arena, const VirObligation *src, uint32_t n) {
    VirObligation *dst = arena_alloc(arena, sizeof(*dst) * (n ? n : 1));
    if (n) memcpy(dst, src, sizeof(*dst) * n);
    return dst;
}

static void mark_all_discharged(VirObligation *obs, uint32_t n) {
    for (uint32_t i = 0; i < n; ++i) {
        obs[i].status = VIR_OB_VERIFIED_CPC_ETHOS;
        memset(obs[i].proof_digest, 'a', 64);
        obs[i].proof_digest[64] = '\0';
    }
}

int main(void) {
    Arena arena;
    arena_init(&arena, 1024 * 1024);
    MirModule *mod = mir_module_new(&arena, "vir_manifest_test.wky");
    MirFunc *fn = build_sdiv_func(&arena, mod);

    char err[512] = "";
    VirFunc vf = {0};
    assert(vir_lower_func(&arena, mod, fn, VIR_ARITH_BV, &vf, err, sizeof(err)));
    assert(vf.ob_count == 5); /* div0 + int_min_div + 2x @ensures(a/b) definedness + ensures */

    VirObligation *exp = NULL;
    uint32_t exp_cnt = 0;
    assert(vir_extract_expected_obligations(&arena, mod, fn, VIR_ARITH_BV, &exp, &exp_cnt, err, sizeof(err)));
    assert(exp_cnt == 5);

    /* 0. Baseline valid manifest accepted (both pre-discharge and post-discharge). */
    assert(vir_validate_manifest(exp, exp_cnt, vf.obs, vf.ob_count, vf.mir_sha256, 0, err, sizeof(err)) == VIR_VAL_OK);
    VirObligation *ok_obs = clone_obs(&arena, vf.obs, vf.ob_count);
    mark_all_discharged(ok_obs, vf.ob_count);
    assert(vir_validate_manifest(exp, exp_cnt, ok_obs, vf.ob_count, vf.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_OK);

    /* 1. Missing obligation rejected (drop div0). */
    assert(vir_validate_manifest(exp, exp_cnt, ok_obs + 1, vf.ob_count - 1, vf.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_MISSING_OB);

    /* 2. Correct ID with incorrect predicate rejected. */
    VirObligation *bad_pred = clone_obs(&arena, ok_obs, vf.ob_count);
    bad_pred[0].predicate = "true";
    assert(vir_validate_manifest(exp, exp_cnt, bad_pred, vf.ob_count, vf.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_PREDICATE_MISMATCH);

    /* 3. Correct predicate with incorrect path condition rejected. */
    VirObligation *bad_pc = clone_obs(&arena, ok_obs, vf.ob_count);
    bad_pc[0].path_cond = "false";
    assert(vir_validate_manifest(exp, exp_cnt, bad_pc, vf.ob_count, vf.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_PATH_COND_MISMATCH);

    /* 4a. Duplicated obligation rejected. */
    VirObligation *dup_obs = clone_obs(&arena, ok_obs, vf.ob_count);
    dup_obs[1] = dup_obs[0];
    assert(vir_validate_manifest(exp, exp_cnt, dup_obs, vf.ob_count, vf.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_DUPLICATE_OB);

    /* 4b. Substituted obligation (unknown ID & changed operand sig) rejected. */
    VirObligation *sub_id = clone_obs(&arena, ok_obs, vf.ob_count);
    sub_id[0].oid = "safe_div:bb0:i0:fake";
    assert(vir_validate_manifest(exp, exp_cnt, sub_id, vf.ob_count, vf.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_SUBSTITUTED_OB);
    VirObligation *sub_op = clone_obs(&arena, ok_obs, vf.ob_count);
    sub_op[0].operands_sig = "lhs=v_b:i32,rhs=v_a:i32";
    assert(vir_validate_manifest(exp, exp_cnt, sub_op, vf.ob_count, vf.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_SUBSTITUTED_OB);

    /* 5. Stale proof evidence (MIR digest mismatch) rejected. */
    VirObligation *stale = clone_obs(&arena, ok_obs, vf.ob_count);
    stale[0].mir_sha256[0] = (stale[0].mir_sha256[0] == '0') ? '1' : '0';
    assert(vir_validate_manifest(exp, exp_cnt, stale, vf.ob_count, vf.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_STALE_EVIDENCE);

    /* 6. Unapproved assumption source rejected. */
    VirObligation *bad_assume = clone_obs(&arena, ok_obs, vf.ob_count);
    bad_assume[0].assumption_mask |= (1u << 15);
    assert(vir_validate_manifest(exp, exp_cnt, bad_assume, vf.ob_count, vf.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_UNAPPROVED_ASSUMPTION);

    /* 7. State digest mismatch rejected. */
    VirObligation *bad_state = clone_obs(&arena, ok_obs, vf.ob_count);
    bad_state[0].state_digest[0] = (bad_state[0].state_digest[0] == '0') ? '1' : '0';
    assert(vir_validate_manifest(exp, exp_cnt, bad_state, vf.ob_count, vf.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_STATE_MISMATCH);

    /* 8. Timeout/unresolved obligation MUST NOT pass require_discharged=1. */
    VirObligation *tmo = clone_obs(&arena, ok_obs, vf.ob_count);
    tmo[0].status = VIR_OB_TIMEOUT_UNRESOLVED;
    assert(vir_validate_manifest(exp, exp_cnt, tmo, vf.ob_count, vf.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_UNRESOLVED_OB);

    /* 9. Signed div in MATH_INT mode fails closed (Euclidean != truncating). */
    VirFunc vf_mi = {0};
    assert(!vir_lower_func(&arena, mod, fn, VIR_ARITH_MATH_INT, &vf_mi, err, sizeof(err)));
    assert(strstr(err, "VIR_ARITH_BV") != NULL);

    /* 10. Loop without @invariant fails closed in M1 subset. */
    MirFunc *lfn = build_loop_func(&arena, mod);
    VirFunc vf_lp = {0};
    assert(!vir_lower_func(&arena, mod, lfn, VIR_ARITH_BV, &vf_lp, err, sizeof(err)));
    assert(strstr(err, "@invariant") != NULL);

    /* 11. Ghost-state leak into executable return fails closed. */
    MirType *ti32 = mir_type_prim(mod, MIR_TY_I32);
    MirFunc *gfn = mir_add_func(mod, "ghost_ret", ti32, 1);
    uint32_t lg = mir_add_local(mod, gfn, "g", ti32, 1, MIR_MODE_COPY, 1);
    gfn->locals[lg].is_ghost = 1;
    uint32_t gbb = mir_add_block(mod, gfn, "entry");
    gfn->blocks[gbb].term.kind = MIR_TERM_RET;
    gfn->blocks[gbb].term.has_ret_path = 1;
    gfn->blocks[gbb].term.ret_path = mir_path_local(lg);
    VirFunc vf_gh = {0};
    assert(!vir_lower_func(&arena, mod, gfn, VIR_ARITH_BV, &vf_gh, err, sizeof(err)));
    assert(strstr(err, "ghost") != NULL);

    /* 12. Phase 4 M3 manifest checks: direct call @requires, struct @inv, and
     *     @strong_fault_rollback frame obligations on MIR_TERM_FAULT_RET. */
    MirField pfields[2] = {
        { .name = "lo", .type = ti32, .is_pub = 1, .line = 1 },
        { .name = "hi", .type = ti32, .is_pub = 1, .line = 2 }
    };
    MirStruct *pair_st = mir_add_struct(mod, "Pair", 0, 0, pfields, 2);
    pair_st->inv_expr = "lo <= hi";
    MirType *tpair = mir_type_struct(mod, "Pair", 0);
    MirType *tbool = mir_type_prim(mod, MIR_TY_BOOL);

    MirFunc *callee = mir_add_func(mod, "pair_step", mir_type_prim(mod, MIR_TY_VOID), 10);
    callee->requires_expr = "p.hi < 1000";
    callee->ensures_expr = "post(p.hi) == old(p.hi) + 1 && post(p.lo) == old(p.lo)";
    mir_add_local(mod, callee, "p", tpair, 1, MIR_MODE_MUT, 10);
    uint32_t cb0 = mir_add_block(mod, callee, "entry");
    callee->blocks[cb0].term.kind = MIR_TERM_RET;

    MirFunc *m3 = mir_add_func(mod, "m3_tx", ti32, 20);
    m3->requires_expr = "p.hi < 1000";
    m3->assurance.is_strong_fault_rollback = 1;
    uint32_t lp = mir_add_local(mod, m3, "p", tpair, 1, MIR_MODE_MUT, 20);
    uint32_t lf = mir_add_local(mod, m3, "fail", tbool, 1, MIR_MODE_COPY, 20);
    uint32_t lold_hi = mir_add_local(mod, m3, "old_hi", ti32, 0, MIR_MODE_COPY, 21);
    uint32_t ltmp_lo = mir_add_local(mod, m3, "tmp_lo", ti32, 0, MIR_MODE_COPY, 22);
    uint32_t lzero = mir_add_local(mod, m3, "z", ti32, 0, MIR_MODE_COPY, 23);
    uint32_t lerr = mir_add_local(mod, m3, "ec", ti32, 0, MIR_MODE_COPY, 24);
    uint32_t bb0 = mir_add_block(mod, m3, "entry");
    uint32_t bb_ok = mir_add_block(mod, m3, "ok");
    uint32_t bb_err = mir_add_block(mod, m3, "err");

    /* entry: save old_hi = p.hi; cond_br fail -> err, ok */
    MirInst ld_hi = {0};
    ld_hi.op = MIR_OP_LOAD;
    ld_hi.dst_local = lold_hi;
    ld_hi.has_src_path = 1;
    ld_hi.src_path = mir_path_field(&arena, mir_path_local(lp), 1);
    ld_hi.line = 21; ld_hi.col = 5;
    mir_emit(mod, m3, bb0, ld_hi);
    m3->blocks[bb0].term.kind = MIR_TERM_COND_BR;
    m3->blocks[bb0].term.cond_local = lf;
    m3->blocks[bb0].term.target = bb_err;
    m3->blocks[bb0].term.else_target = bb_ok;

    /* ok: call pair_step(mut p); return 0 */
    MirInst call_in = {0};
    call_in.op = MIR_OP_CALL;
    call_in.callee_name = "pair_step";
    call_in.dst_local = MIR_NO_LOCAL;
    call_in.arg_count = 1;
    call_in.args = arena_alloc(&arena, sizeof(*call_in.args));
    memset(call_in.args, 0, sizeof(*call_in.args));
    call_in.args[0].path = mir_path_local(lp);
    call_in.args[0].mode = MIR_MODE_MUT;
    call_in.line = 25; call_in.col = 5;
    mir_emit(mod, m3, bb_ok, call_in);
    MirInst cz = {0};
    cz.op = MIR_OP_CONST_INT; cz.dst_local = lzero; cz.int_imm = 0; cz.line = 26; cz.col = 5;
    mir_emit(mod, m3, bb_ok, cz);
    m3->blocks[bb_ok].term.kind = MIR_TERM_RET;
    m3->blocks[bb_ok].term.has_ret_path = 1;
    m3->blocks[bb_ok].term.ret_path = mir_path_local(lzero);

    /* err: mutate p.hi = p.lo; restore p.hi = old_hi; fault_ret 1 */
    MirInst ld_lo = {0};
    ld_lo.op = MIR_OP_LOAD; ld_lo.dst_local = ltmp_lo;
    ld_lo.has_src_path = 1; ld_lo.src_path = mir_path_field(&arena, mir_path_local(lp), 0);
    ld_lo.line = 28; ld_lo.col = 5;
    mir_emit(mod, m3, bb_err, ld_lo);
    MirInst st_lo = {0};
    st_lo.op = MIR_OP_STORE;
    st_lo.has_dst_path = 1; st_lo.dst_path = mir_path_field(&arena, mir_path_local(lp), 1);
    st_lo.has_src_path = 1; st_lo.src_path = mir_path_local(ltmp_lo);
    st_lo.line = 28; st_lo.col = 5;
    mir_emit(mod, m3, bb_err, st_lo);
    MirInst st_hi = {0};
    st_hi.op = MIR_OP_STORE;
    st_hi.has_dst_path = 1; st_hi.dst_path = mir_path_field(&arena, mir_path_local(lp), 1);
    st_hi.has_src_path = 1; st_hi.src_path = mir_path_local(lold_hi);
    st_hi.line = 29; st_hi.col = 5;
    mir_emit(mod, m3, bb_err, st_hi);
    MirInst ce = {0};
    ce.op = MIR_OP_CONST_INT; ce.dst_local = lerr; ce.int_imm = 1; ce.line = 30; ce.col = 5;
    mir_emit(mod, m3, bb_err, ce);
    m3->blocks[bb_err].term.kind = MIR_TERM_FAULT_RET;
    m3->blocks[bb_err].term.has_ret_path = 1;
    m3->blocks[bb_err].term.ret_path = mir_path_local(lerr);

    VirFunc vf3 = {0};
    assert(vir_lower_func(&arena, mod, m3, VIR_ARITH_BV, &vf3, err, sizeof(err)));
    VirObligation *exp3 = NULL;
    uint32_t exp3_cnt = 0;
    assert(vir_extract_expected_obligations(&arena, mod, m3, VIR_ARITH_BV, &exp3, &exp3_cnt, err, sizeof(err)));
    assert(exp3_cnt == vf3.ob_count && exp3_cnt >= 5);

    int idx_req = -1, idx_inv = -1, idx_rb = -1;
    for (uint32_t i = 0; i < vf3.ob_count; ++i) {
        if (vf3.obs[i].kind == VIR_OB_REQUIRES && idx_req < 0) idx_req = (int)i;
        if (vf3.obs[i].kind == VIR_OB_STRUCT_INV && idx_inv < 0) idx_inv = (int)i;
        if (vf3.obs[i].kind == VIR_OB_FAULT_ENSURES && idx_rb < 0) idx_rb = (int)i;
    }
    assert(idx_req >= 0 && idx_inv >= 0 && idx_rb >= 0);

    VirObligation *ok3 = clone_obs(&arena, vf3.obs, vf3.ob_count);
    mark_all_discharged(ok3, vf3.ob_count);
    assert(vir_validate_manifest(exp3, exp3_cnt, ok3, vf3.ob_count, vf3.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_OK);

    /* 12a. Missing call-precondition, struct-inv, or rollback frame obligation rejected. */
    uint32_t drop_idxs[3] = { (uint32_t)idx_req, (uint32_t)idx_inv, (uint32_t)idx_rb };
    for (int d = 0; d < 3; ++d) {
        VirObligation *less = arena_alloc(&arena, sizeof(*less) * (vf3.ob_count - 1));
        uint32_t k = 0;
        for (uint32_t i = 0; i < vf3.ob_count; ++i)
            if (i != drop_idxs[d]) less[k++] = ok3[i];
        assert(vir_validate_manifest(exp3, exp3_cnt, less, vf3.ob_count - 1, vf3.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_MISSING_OB);
    }

    /* 12b. Exact same oid/block/inst/op/operands/pc/state/assumptions/mir_sha with wrong predicate rejected. */
    for (int d = 0; d < 3; ++d) {
        VirObligation *wp = clone_obs(&arena, ok3, vf3.ob_count);
        wp[drop_idxs[d]].predicate = "true";
        assert(vir_validate_manifest(exp3, exp3_cnt, wp, vf3.ob_count, vf3.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_PREDICATE_MISMATCH);
    }

    /* 12c. Wrong path condition on rollback frame obligation rejected. */
    VirObligation *bad_rb_pc = clone_obs(&arena, ok3, vf3.ob_count);
    bad_rb_pc[idx_rb].path_cond = "true";
    assert(vir_validate_manifest(exp3, exp3_cnt, bad_rb_pc, vf3.ob_count, vf3.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_PATH_COND_MISMATCH);

    /* 12d. Stale MIR digest on call-precondition rejected. */
    VirObligation *stale_req = clone_obs(&arena, ok3, vf3.ob_count);
    stale_req[idx_req].mir_sha256[0] = (stale_req[idx_req].mir_sha256[0] == '0') ? '1' : '0';
    assert(vir_validate_manifest(exp3, exp3_cnt, stale_req, vf3.ob_count, vf3.mir_sha256, 1, err, sizeof(err)) == VIR_VAL_STALE_EVIDENCE);

    arena_free(&arena);
    printf("test_vir_manifest: ALL PASS (manifest semantics + 8 M0 negative checks + M3 call/inv/rollback checks + unannotated loop + ghost leak)\n");
    return 0;
}
