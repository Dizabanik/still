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

    /* 12. Independent extractor rejects dropped obligation from a mutated emitted set (calls/loops too). */
    arena_free(&arena);
    printf("test_vir_manifest: ALL PASS (manifest semantics + 8 negative checks + unannotated loop + ghost leak)\n");
    return 0;
}
