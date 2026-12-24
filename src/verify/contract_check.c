#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/contract_check.h"
#include "still/alethe_carcara.h"
#include "still/delta_expr.h"
#include "still/diagnostics.h"
#include "support/sha256.h"
#include <ctype.h>
#include <errno.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

typedef struct {
    const char *sym;
    DxSort sort;
    int valid;
} SymVal;

typedef struct {
    const char *pc;
    const char *cond;
    uint32_t line;
    uint32_t col;
    const char *kind;
    const char *expr;
    const char *desc;
    const char *hint;
} Obligation;

typedef struct {
    uint32_t local_id;
    uint32_t field_idx;
    const char *param_name;
    const char *field_name;
    const char *entry_sym;
    DxSort sort;
    int is_mut_param;
} TrackedField;

typedef struct {
    uint32_t from_bb;
    const char *cond;
    SymVal *exit_state;
    SymVal *exit_fields;
} EdgeState;

typedef struct {
    uint32_t hdr_bb;
    uint32_t step_bb;
    uint32_t body_bb;
    uint32_t exit_bb;
    uint32_t iv_local;
    uint32_t hi_local;
    MirSubOp cmp_op;       /* MIR_CMP_LT or MIR_CMP_LE */
    int64_t step_const;    /* positive step constant (> 0) */
    unsigned char *in_loop;   /* [block_count] */
    unsigned char *mod_locals;/* [local_count] */
} CountedLoop;

static int find_tracked_field(const TrackedField *tfs, uint32_t count,
                              uint32_t local_id, uint32_t field_idx) {
    for (uint32_t i = 0; i < count; ++i)
        if (tfs[i].local_id == local_id && tfs[i].field_idx == field_idx) return (int)i;
    return -1;
}

static char *fmt_arena(Arena *arena, const char *fmt, ...) {
    char stack_buf[512];
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(stack_buf, sizeof(stack_buf), fmt, ap);
    va_end(ap);
    if (n < 0) { va_end(ap2); return ""; }
    if ((size_t)n < sizeof(stack_buf)) {
        va_end(ap2);
        return arena_strdup(arena, stack_buf);
    }
    char *out = arena_alloc(arena, (size_t)n + 1);
    vsnprintf(out, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    return out;
}

static char *read_source_file_line(const char *file, uint32_t line) {
    if (!file || line == 0) return NULL;
    FILE *f = fopen(file, "rb");
    if (!f) return NULL;
    char buf[512];
    uint32_t cur = 0;
    while (fgets(buf, sizeof(buf), f)) {
        cur++;
        if (cur == line) {
            size_t len = strlen(buf);
            while (len > 0 && (buf[len - 1] == '\n' || buf[len - 1] == '\r')) buf[--len] = '\0';
            fclose(f);
            return strdup(buf);
        }
    }
    fclose(f);
    return NULL;
}

static uint32_t resolve_diag_col(const char *file, uint32_t line, uint32_t raw_col) {
    if (raw_col > 0) return raw_col;
    if (line == 0) return 1;
    char *src = read_source_file_line(file, line);
    if (!src) return 1;
    uint32_t c = 1;
    while (src[c - 1] == ' ' || src[c - 1] == '\t') c++;
    free(src);
    return c;
}

static void record_contract_diag(Arena *arena, WkyContractDiag *diag_out,
                                 const MirModule *mod, const char *func_name,
                                 uint32_t line, uint32_t col,
                                 const char *kind, const char *expr,
                                 const char *ce, const char *hint) {
    if (!diag_out) return;
    const char *file = (mod && mod->source_file) ? mod->source_file
                     : (mod && mod->name ? mod->name : "<wky>");
    diag_out->file = file ? arena_strdup(arena, file) : "<wky>";
    diag_out->line = line;
    diag_out->col = resolve_diag_col(file, line, col);
    diag_out->func_name = func_name ? arena_strdup(arena, func_name) : "";
    diag_out->kind = kind ? arena_strdup(arena, kind) : "contract";
    diag_out->expr = expr ? arena_strdup(arena, expr) : "";
    diag_out->counterexample = (ce && *ce) ? arena_strdup(arena, ce) : NULL;
    diag_out->hint = (hint && *hint) ? arena_strdup(arena, hint) : NULL;
}

static void format_contract_error(char *err_buf, size_t err_cap,
                                  const MirModule *mod, const char *func_name,
                                  uint32_t line, uint32_t col,
                                  const char *desc, const char *ce, const char *hint) {
    if (!err_buf || !err_cap) return;
    const char *file = (mod && mod->source_file) ? mod->source_file
                     : (mod && mod->name ? mod->name : "<wky>");
    uint32_t uline = line;
    uint32_t ucol = resolve_diag_col(file, line, col);
    char *snippet = uline > 0 ? read_source_file_line(file, uline) : NULL;
    const char *trim_snip = snippet ? snippet : "";
    while (*trim_snip == ' ' || *trim_snip == '\t') trim_snip++;
    size_t pos = 0;
    if (uline > 0) {
        pos += (size_t)snprintf(err_buf + pos, err_cap - pos,
                                "%s:%u:%u: %s (line %u): %s",
                                file, uline, ucol, func_name, uline, desc);
    } else {
        pos += (size_t)snprintf(err_buf + pos, err_cap - pos,
                                "%s: %s: %s", file, func_name, desc);
    }
    if (ce && *ce && pos + 8 < err_cap)
        pos += (size_t)snprintf(err_buf + pos, err_cap - pos, " (counterexample: %s)", ce);
    if (trim_snip[0] && pos + 16 < err_cap)
        pos += (size_t)snprintf(err_buf + pos, err_cap - pos, "\n  | %s", trim_snip);
    if (hint && *hint && pos + 16 < err_cap)
        (void)snprintf(err_buf + pos, err_cap - pos, "\n  hint: %s", hint);
    free(snippet);
}

static int bv_int_sort(const MirType *t, DxSort *out) {
    return dx_sort_from_mir_type(t, 0, out) &&
           (out->kind == DX_SORT_BV || out->kind == DX_SORT_BOOL || out->kind == DX_SORT_INT);
}

static int is_bv_scalar(DxSort s) {
    return s.kind == DX_SORT_BV;
}

static const char *coerce_sym_bv(Arena *arena, SymVal sv, DxSort target) {
    if (!sv.valid) return NULL;
    if (dx_sorts_equal(sv.sort, target)) return sv.sym;
    if (sv.sort.kind == DX_SORT_BV && target.kind == DX_SORT_BV) {
        if (target.width > sv.sort.width) {
            return fmt_arena(arena, "((_ %s %u) %s)",
                             sv.sort.is_signed ? "sign_extend" : "zero_extend",
                             target.width - sv.sort.width, sv.sym);
        }
        if (target.width < sv.sort.width) {
            return fmt_arena(arena, "((_ extract %u 0) %s)", target.width - 1, sv.sym);
        }
        return sv.sym; /* same width signedness cast */
    }
    if (sv.sort.kind == DX_SORT_BOOL && target.kind == DX_SORT_BV) {
        return fmt_arena(arena, "(ite %s (_ bv1 %u) (_ bv0 %u))",
                         sv.sym, target.width, target.width);
    }
    if (sv.sort.kind == DX_SORT_BV && target.kind == DX_SORT_BOOL) {
        return fmt_arena(arena, "(distinct %s (_ bv0 %u))", sv.sym, sv.sort.width);
    }
    return NULL;
}

static const char *bv_msb(Arena *arena, const char *e, uint32_t w) {
    return fmt_arena(arena, "((_ extract %u %u) %s)", w - 1, w - 1, e);
}

static const char *bv_min_signed(Arena *arena, uint32_t w) {
    uint64_t val = (w == 64) ? (1ULL << 63) : (1ULL << (w - 1));
    return fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)val, w);
}

static const char *bv_all_ones(Arena *arena, uint32_t w) {
    uint64_t val = (w == 64) ? UINT64_MAX : ((1ULL << w) - 1ULL);
    return fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)val, w);
}

/* =========================================================================
 * Canonical Counted `for`-Loop Detection (Soundness-First Inductive Rules)
 * ========================================================================= */

typedef struct {
    uint32_t src;
    uint32_t dst;
} BackEdge;

static void dfs_collect_backedges(const MirFunc *fn, uint32_t bb,
                                  unsigned char *color,
                                  BackEdge *edges, uint32_t *edge_cnt, uint32_t max_edges) {
    color[bb] = 1;
    const MirTerm *t = &fn->blocks[bb].term;
    uint32_t succs[2];
    uint32_t sc = 0;
    if (t->kind == MIR_TERM_BR && t->target < fn->block_count) succs[sc++] = t->target;
    else if (t->kind == MIR_TERM_COND_BR) {
        if (t->target < fn->block_count) succs[sc++] = t->target;
        if (t->else_target < fn->block_count && t->else_target != t->target)
            succs[sc++] = t->else_target;
    }
    for (uint32_t i = 0; i < sc; ++i) {
        uint32_t nx = succs[i];
        if (color[nx] == 1) {
            if (*edge_cnt < max_edges)
                edges[(*edge_cnt)++] = (BackEdge){ .src = bb, .dst = nx };
        } else if (color[nx] == 0) {
            dfs_collect_backedges(fn, nx, color, edges, edge_cnt, max_edges);
        }
    }
    color[bb] = 2;
}

static int is_verified_backedge(const CountedLoop *loops, uint32_t loop_cnt,
                                uint32_t src, uint32_t dst) {
    for (uint32_t i = 0; i < loop_cnt; ++i)
        if (loops[i].step_bb == src && loops[i].hdr_bb == dst) return 1;
    return 0;
}

static int find_loop_by_hdr(const CountedLoop *loops, uint32_t loop_cnt, uint32_t hdr) {
    for (uint32_t i = 0; i < loop_cnt; ++i)
        if (loops[i].hdr_bb == hdr) return (int)i;
    return -1;
}

static int dfs_topo_skip(const MirFunc *fn, uint32_t bb, unsigned char *color,
                         const CountedLoop *loops, uint32_t loop_cnt,
                         uint32_t *post, uint32_t *post_n) {
    color[bb] = 1;
    const MirTerm *t = &fn->blocks[bb].term;
    uint32_t succs[2];
    uint32_t sc = 0;
    if (t->kind == MIR_TERM_BR && t->target < fn->block_count) succs[sc++] = t->target;
    else if (t->kind == MIR_TERM_COND_BR) {
        if (t->target < fn->block_count) succs[sc++] = t->target;
        if (t->else_target < fn->block_count && t->else_target != t->target)
            succs[sc++] = t->else_target;
    }
    for (uint32_t i = 0; i < sc; ++i) {
        uint32_t nx = succs[i];
        if (is_verified_backedge(loops, loop_cnt, bb, nx)) continue;
        if (color[nx] == 1) return 0; /* unverified back-edge -> fail closed! */
        if (color[nx] == 0 && !dfs_topo_skip(fn, nx, color, loops, loop_cnt, post, post_n))
            return 0;
    }
    color[bb] = 2;
    post[(*post_n)++] = bb;
    return 1;
}

static int inst_writes_local(const MirInst *in, uint32_t lid) {
    if (in->dst_local == lid &&
        in->op != MIR_OP_END_LOAN && in->op != MIR_OP_END_SCOPE &&
        in->op != MIR_OP_LOOP_INDEX && in->op != MIR_OP_VEC_PUSH)
        return 1;
    if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT ||
         in->op == MIR_OP_GLOBAL_STORE || in->op == MIR_OP_ATOMIC_STORE ||
         in->op == MIR_OP_ATOMIC_CAS || in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE) &&
        in->has_dst_path && in->dst_path.root_local == lid)
        return 1;
    if (in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT) {
        for (uint32_t a = 0; a < in->arg_count; ++a) {
            if ((in->args[a].mode == MIR_MODE_MUT || in->args[a].mode == MIR_MODE_OUT) &&
                in->args[a].path.root_local == lid)
                return 1;
        }
    }
    return 0;
}

static void record_inst_mod_locals(const MirFunc *fn, const MirInst *in, unsigned char *mod) {
    uint32_t lc = fn->local_count;
    if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
        in->op != MIR_OP_END_LOAN && in->op != MIR_OP_END_SCOPE &&
        in->op != MIR_OP_LOOP_INDEX)
        mod[in->dst_local] = 1;
    if (in->has_dst_path && in->dst_path.root_local < lc &&
        (in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT ||
         in->op == MIR_OP_GLOBAL_STORE || in->op == MIR_OP_ATOMIC_STORE ||
         in->op == MIR_OP_ATOMIC_CAS || in->op == MIR_OP_VEC_PUSH || in->op == MIR_OP_VEC_RESERVE))
        mod[in->dst_path.root_local] = 1;
    if (in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT) {
        for (uint32_t a = 0; a < in->arg_count; ++a) {
            if ((in->args[a].mode == MIR_MODE_MUT || in->args[a].mode == MIR_MODE_OUT) &&
                in->args[a].path.root_local < lc)
                mod[in->args[a].path.root_local] = 1;
        }
    }
}

static int detect_canonical_loops(Arena *arena, const MirFunc *fn,
                                  CountedLoop **loops_out, uint32_t *loop_cnt_out) {
    *loops_out = NULL;
    *loop_cnt_out = 0;
    uint32_t nb = fn->block_count;
    uint32_t lc = fn->local_count;
    if (nb == 0) return 1;

    unsigned char *color = arena_alloc(arena, nb);
    memset(color, 0, nb);
    BackEdge bes[32];
    uint32_t be_cnt = 0;
    dfs_collect_backedges(fn, 0, color, bes, &be_cnt, 32);
    if (be_cnt == 0) return 1;

    CountedLoop *loops = arena_alloc(arena, sizeof(*loops) * be_cnt);
    memset(loops, 0, sizeof(*loops) * be_cnt);

    for (uint32_t li = 0; li < be_cnt; ++li) {
        uint32_t step_bb = bes[li].src;
        uint32_t hdr_bb = bes[li].dst;
        for (uint32_t k = 0; k < li; ++k)
            if (loops[k].hdr_bb == hdr_bb) return 0; /* multiple back-edges to same header */

        /* 1. Find preheader predecessor(s) of hdr_bb and verify MIR_OP_LOOP_INDEX. */
        uint32_t pre_cnt = 0;
        uint32_t iv = MIR_NO_LOCAL;
        for (uint32_t bi = 0; bi < nb; ++bi) {
            if (bi == step_bb) continue;
            const MirTerm *bt = &fn->blocks[bi].term;
            int jumps_to_hdr = (bt->kind == MIR_TERM_BR && bt->target == hdr_bb) ||
                               (bt->kind == MIR_TERM_COND_BR &&
                                (bt->target == hdr_bb || bt->else_target == hdr_bb));
            if (!jumps_to_hdr) continue;
            pre_cnt++;
            uint32_t found_iv = MIR_NO_LOCAL;
            for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
                if (fn->blocks[bi].insts[ii].op == MIR_OP_LOOP_INDEX)
                    found_iv = fn->blocks[bi].insts[ii].dst_local;
            }
            if (found_iv == MIR_NO_LOCAL || found_iv >= lc) return 0;
            if (iv == MIR_NO_LOCAL) iv = found_iv;
            else if (iv != found_iv) return 0;
        }
        if (pre_cnt == 0 || iv == MIR_NO_LOCAL) return 0;
        DxSort iv_sort;
        if (!bv_int_sort(fn->locals[iv].type, &iv_sort) || iv_sort.kind != DX_SORT_BV)
            return 0;

        /* 2. Inspect hdr_bb: must be COND_BR driven by `iv < hi` or `iv <= hi`. */
        const MirBlock *hb = &fn->blocks[hdr_bb];
        if (hb->term.kind != MIR_TERM_COND_BR ||
            hb->term.target >= nb || hb->term.else_target >= nb)
            return 0;
        uint32_t cond_l = hb->term.cond_local;
        MirSubOp cmp_op = MIR_CMP_EQ;
        uint32_t hi_local = MIR_NO_LOCAL;
        int found_cmp = 0;
        for (uint32_t ii = 0; ii < hb->inst_count; ++ii) {
            const MirInst *in = &hb->insts[ii];
            if (in->is_ghost || in->op == MIR_OP_NOP) continue;
            if (in->op == MIR_OP_CONST_INT || in->op == MIR_OP_CONST_BOOL) continue;
            if ((in->op == MIR_OP_COPY || in->op == MIR_OP_LOAD) &&
                in->has_src_path && in->src_path.proj_count == 0) continue;
            if (in->op == MIR_OP_CMP && in->dst_local == cond_l &&
                (in->sub_op == MIR_CMP_LT || in->sub_op == MIR_CMP_LE) &&
                in->has_src_path && in->src_path.proj_count == 0 &&
                in->has_src2_path && in->src2_path.proj_count == 0 &&
                in->src_path.root_local == iv &&
                in->src2_path.root_local < lc) {
                cmp_op = in->sub_op;
                hi_local = in->src2_path.root_local;
                found_cmp = 1;
                continue;
            }
            return 0; /* non-canonical op inside loop header */
        }
        if (!found_cmp) return 0;

        /* 3. Compute natural loop body blocks by reverse-BFS from step_bb stopping at hdr_bb. */
        unsigned char *in_loop = arena_alloc(arena, nb);
        memset(in_loop, 0, nb);
        in_loop[hdr_bb] = 1;
        in_loop[step_bb] = 1;
        uint32_t *q = arena_alloc(arena, sizeof(*q) * nb);
        uint32_t qh = 0, qt = 0;
        if (step_bb != hdr_bb) q[qt++] = step_bb;
        while (qh < qt) {
            uint32_t cur = q[qh++];
            for (uint32_t bi = 0; bi < nb; ++bi) {
                if (in_loop[bi]) continue;
                const MirTerm *bt = &fn->blocks[bi].term;
                int reaches = (bt->kind == MIR_TERM_BR && bt->target == cur) ||
                              (bt->kind == MIR_TERM_COND_BR &&
                               (bt->target == cur || bt->else_target == cur));
                if (reaches) {
                    in_loop[bi] = 1;
                    q[qt++] = bi;
                }
            }
        }
        uint32_t body_bb = hb->term.target;
        uint32_t exit_bb = hb->term.else_target;
        if (!in_loop[body_bb] || in_loop[exit_bb]) return 0;

        /* 4. Verify step_bb does `iv = iv + step_c` (step_c > 0) and body never writes iv. */
        const MirBlock *sb = &fn->blocks[step_bb];
        if (sb->term.kind != MIR_TERM_BR || sb->term.target != hdr_bb) return 0;
        int64_t step_c = 0;
        uint32_t step_res_local = MIR_NO_LOCAL;
        int stored_iv = 0;
        for (uint32_t ii = 0; ii < sb->inst_count; ++ii) {
            const MirInst *in = &sb->insts[ii];
            if (in->is_ghost || in->op == MIR_OP_NOP || in->op == MIR_OP_END_LOAN ||
                in->op == MIR_OP_END_SCOPE) continue;
            if (in->op == MIR_OP_CONST_INT) continue;
            if ((in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP) &&
                in->sub_op == MIR_BIN_ADD &&
                in->has_src_path && in->src_path.proj_count == 0 &&
                in->src_path.root_local == iv &&
                in->has_src2_path && in->src2_path.proj_count == 0) {
                /* Find positive constant defining src2 in step_bb. */
                uint32_t c_lid = in->src2_path.root_local;
                int found_c = 0;
                for (int k = (int)ii - 1; k >= 0; --k) {
                    if (sb->insts[k].op == MIR_OP_CONST_INT && sb->insts[k].dst_local == c_lid) {
                        step_c = sb->insts[k].int_imm;
                        found_c = 1;
                        break;
                    }
                }
                if (!found_c || step_c <= 0) return 0;
                step_res_local = in->dst_local;
                continue;
            }
            if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                in->has_dst_path && in->dst_path.proj_count == 0 &&
                in->dst_path.root_local == iv &&
                in->has_src_path && in->src_path.proj_count == 0 &&
                in->src_path.root_local == step_res_local) {
                stored_iv = 1;
                continue;
            }
            if ((in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE) &&
                in->dst_local == iv && in->has_src_path && in->src_path.proj_count == 0 &&
                in->src_path.root_local == step_res_local) {
                stored_iv = 1;
                continue;
            }
            return 0; /* unexpected instruction in step_bb */
        }
        if (!stored_iv || step_c <= 0) return 0;

        /* Collect all modified locals inside loop (b != hdr_bb) and forbid mutating iv in body. */
        unsigned char *mod_locals = arena_alloc(arena, lc ? lc : 1);
        memset(mod_locals, 0, lc ? lc : 1);
        mod_locals[iv] = 1;
        for (uint32_t bi = 0; bi < nb; ++bi) {
            if (!in_loop[bi] || bi == hdr_bb) continue;
            const MirBlock *blk = &fn->blocks[bi];
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                if (in->is_ghost) continue;
                if (bi != step_bb && inst_writes_local(in, iv)) return 0;
                record_inst_mod_locals(fn, in, mod_locals);
            }
        }
        /* Reject if hi_local is mutated inside the loop! */
        if (hi_local < lc && mod_locals[hi_local]) {
            /* Allowed ONLY if hi_local is freshly defined as a constant in hdr_bb! */
            int hi_is_hdr_const = 0;
            for (uint32_t ii = 0; ii < hb->inst_count; ++ii) {
                if (hb->insts[ii].op == MIR_OP_CONST_INT && hb->insts[ii].dst_local == hi_local) {
                    hi_is_hdr_const = 1;
                    break;
                }
            }
            if (!hi_is_hdr_const) return 0;
        }

        loops[li] = (CountedLoop){
            .hdr_bb = hdr_bb, .step_bb = step_bb, .body_bb = body_bb, .exit_bb = exit_bb,
            .iv_local = iv, .hi_local = hi_local, .cmp_op = cmp_op, .step_const = step_c,
            .in_loop = in_loop, .mod_locals = mod_locals
        };
    }

    /* Forbid overlapping / nested loops: two distinct loops may not share blocks. */
    for (uint32_t i = 0; i < be_cnt; ++i) {
        for (uint32_t j = i + 1; j < be_cnt; ++j) {
            for (uint32_t bi = 0; bi < nb; ++bi)
                if (loops[i].in_loop[bi] && loops[j].in_loop[bi]) return 0;
        }
    }

    *loops_out = loops;
    *loop_cnt_out = be_cnt;
    return 1;
}

/* =========================================================================
 * Per-Function Content-Addressed Merkle VC Cache (`.wky-cache/shards/`)
 * ========================================================================= */

static int vc_mkdir_p(const char *path) {
    char tmp[1024];
    size_t len = strlen(path);
    if (len == 0 || len >= sizeof(tmp)) return 0;
    memcpy(tmp, path, len + 1);
    for (char *p = tmp + 1; *p; ++p) {
        if (*p == '/') {
            *p = '\0';
            if (mkdir(tmp, 0755) != 0 && errno != EEXIST) return 0;
            *p = '/';
        }
    }
    if (mkdir(tmp, 0755) != 0 && errno != EEXIST) return 0;
    return 1;
}

static int cmp_cstr_ptr(const void *a, const void *b) {
    const char *sa = *(const char *const *)a;
    const char *sb = *(const char *const *)b;
    return strcmp(sa ? sa : "", sb ? sb : "");
}

static void collect_structs_from_type(const MirModule *mod, const MirType *t,
                                      const char **names, uint32_t *cnt, uint32_t cap,
                                      uint32_t depth) {
    if (!t || depth > 16) return;
    if (t->kind == MIR_TY_STRUCT && t->name) {
        for (uint32_t i = 0; i < *cnt; ++i)
            if (!strcmp(names[i], t->name)) return;
        if (*cnt < cap) names[(*cnt)++] = t->name;
        const MirStruct *s = mir_find_struct(mod, t->name);
        if (s) {
            for (uint32_t fi = 0; fi < s->field_count; ++fi)
                collect_structs_from_type(mod, s->fields[fi].type, names, cnt, cap, depth + 1);
        }
        return;
    }
    if (t->inner) collect_structs_from_type(mod, t->inner, names, cnt, cap, depth + 1);
    if (t->error) collect_structs_from_type(mod, t->error, names, cnt, cap, depth + 1);
}

static void collect_spec_refs_in_expr(const MirModule *mod, const char *expr,
                                      const char **spec_fns, uint32_t *cnt, uint32_t cap) {
    if (!expr) return;
    const char *p = expr;
    while (*p) {
        if (isalpha((unsigned char)*p) || *p == '_') {
            const char *s = p;
            while (*p && (isalnum((unsigned char)*p) || *p == '_')) p++;
            size_t len = (size_t)(p - s);
            const char *q = p;
            while (*q == ' ' || *q == '\t') q++;
            if (*q == '(' && len > 0 && len < 128) {
                char nm[128];
                memcpy(nm, s, len);
                nm[len] = '\0';
                const MirFunc *sf = mir_find_func(mod, nm);
                if (sf) {
                    int seen = 0;
                    for (uint32_t k = 0; k < *cnt; ++k)
                        if (!strcmp(spec_fns[k], sf->name)) { seen = 1; break; }
                    if (!seen && *cnt < cap) spec_fns[(*cnt)++] = sf->name;
                }
            }
        } else {
            p++;
        }
    }
}

/* Compute per-function Merkle VC cache key:
 *   SHA-256( header[checker_ver, mode, draft, cpc_sig, cpc_tree, solver_id]
 *          + fn normalized MIR body (no line/col, no proof_flags)
 *          + sorted direct callee SIGNATURES & CONTRACTS ONLY (NEVER opaque callee bodies!)
 *          + full bodies ONLY for transparent `@fuel(N)` callees & referenced spec/logical_size fns
 *          + sorted transitively referenced MirStruct definitions (fields, @inv, @align) ) */
static void compute_func_vc_key(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                char out_hex[65]) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) { memset(out_hex, '0', 64); out_hex[64] = '\0'; return; }

    const char *mode_s = mod->strict_cert ? "cvc5_cpc_ethos" : "z3_qfbv";
    const char *solver_s = mod->strict_cert ? "cvc5-1.5.0+ethos-0.3.0" : "z3-bv";
    int is_draft = (mod->draft_mode || fn->assurance.is_draft) ? 1 : 0;
    fprintf(f, "wky_vc_key v1\nchecker_ver=%u\nmode=%s\nsolver=%s\ndraft=%d\ncpc_sig=%s\ncpc_tree=%s\n",
            WKY_MIR_CHECKER_VERSION, mode_s, solver_s, is_draft,
            WKY_CPC_SIG_SHA256, WKY_CPC_TREE_SHA256);

    /* 1. Function's own normalized MIR body (line/col stripped by mir_print_func). */
    char *fbody = mir_print_func(arena, fn);
    fprintf(f, "---FN_BODY---\n%s", fbody);

    /* 2. Direct callee SIGNATURES & CONTRACTS ONLY (NEVER opaque callee bodies!). */
    const char *callees[256];
    uint32_t callee_cnt = 0;
    const char *spec_bodies[64];
    uint32_t spec_body_cnt = 0;
    const char *structs[128];
    uint32_t struct_cnt = 0;

    for (uint32_t pi = 0; pi < fn->param_count; ++pi)
        collect_structs_from_type(mod, fn->params[pi].type, structs, &struct_cnt, 128, 0);
    collect_structs_from_type(mod, fn->ret_type, structs, &struct_cnt, 128, 0);
    for (uint32_t li = 0; li < fn->local_count; ++li)
        collect_structs_from_type(mod, fn->locals[li].type, structs, &struct_cnt, 128, 0);

    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_CALL && in->callee_name) {
                int seen = 0;
                for (uint32_t k = 0; k < callee_cnt; ++k)
                    if (!strcmp(callees[k], in->callee_name)) { seen = 1; break; }
                if (!seen && callee_cnt < 256) callees[callee_cnt++] = in->callee_name;
            }
        }
    }
    if (callee_cnt > 1) qsort(callees, callee_cnt, sizeof(callees[0]), cmp_cstr_ptr);
    fprintf(f, "---CALLEE_SIGS---\n");
    for (uint32_t k = 0; k < callee_cnt; ++k) {
        const MirFunc *cf = mir_find_func(mod, callees[k]);
        if (cf) {
            char *csig = mir_print_func_sig(arena, cf);
            fputs(csig, f);
            for (uint32_t pi = 0; pi < cf->param_count; ++pi)
                collect_structs_from_type(mod, cf->params[pi].type, structs, &struct_cnt, 128, 0);
            collect_structs_from_type(mod, cf->ret_type, structs, &struct_cnt, 128, 0);
            /* Transparent `@fuel(N)` spec helpers expose their body to callers. */
            if (cf->assurance.fuel > 0) {
                int seen = 0;
                for (uint32_t s = 0; s < spec_body_cnt; ++s)
                    if (!strcmp(spec_bodies[s], cf->name)) { seen = 1; break; }
                if (!seen && spec_body_cnt < 64) spec_bodies[spec_body_cnt++] = cf->name;
            }
        } else {
            fprintf(f, "extern_missing %s\n", callees[k]);
        }
    }

    /* Any spec helper referenced inside @requires / @ensures / @unique_mod / @logical_size. */
    collect_spec_refs_in_expr(mod, fn->requires_expr, spec_bodies, &spec_body_cnt, 64);
    collect_spec_refs_in_expr(mod, fn->ensures_expr, spec_bodies, &spec_body_cnt, 64);
    collect_spec_refs_in_expr(mod, fn->unique_mod_expr, spec_bodies, &spec_body_cnt, 64);
    if (fn->assurance.logical_size_fn) {
        const MirFunc *lf = mir_find_func(mod, fn->assurance.logical_size_fn);
        fprintf(f, "---LOGICAL_SIZE---\n");
        if (lf) fputs(mir_print_func(arena, lf), f);
        else fprintf(f, "missing %s\n", fn->assurance.logical_size_fn);
    }
    if (spec_body_cnt > 0) {
        if (spec_body_cnt > 1) qsort(spec_bodies, spec_body_cnt, sizeof(spec_bodies[0]), cmp_cstr_ptr);
        fprintf(f, "---SPEC_FN_BODIES---\n");
        for (uint32_t k = 0; k < spec_body_cnt; ++k) {
            const MirFunc *sf = mir_find_func(mod, spec_bodies[k]);
            if (sf) fputs(mir_print_func(arena, sf), f);
        }
    }

    if (struct_cnt > 1) qsort(structs, struct_cnt, sizeof(structs[0]), cmp_cstr_ptr);
    fprintf(f, "---STRUCTS---\n");
    for (uint32_t k = 0; k < struct_cnt; ++k) {
        const MirStruct *s = mir_find_struct(mod, structs[k]);
        if (s) fputs(mir_print_struct(arena, s), f);
    }

    fclose(f);
    still_sha256_hex((const unsigned char *)buf, sz, out_hex);
    free(buf);
}

static uint32_t count_func_insts(const MirFunc *fn) {
    uint32_t n = 0;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) n += fn->blocks[bi].inst_count;
    return n;
}

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static int is_valid_hex64(const char *s) {
    if (!s || strlen(s) != 64) return 0;
    for (int i = 0; i < 64; ++i)
        if (hex_nibble(s[i]) < 0) return 0;
    return 1;
}

/* Returns: 1 = verified cache HIT (and populates cand_proved), 0 = MISS, -1 = TAMPERED/CORRUPT (fail-closed). */
static int vc_cache_try_load(const char *cache_dir, const char *key_hex,
                             const MirModule *mod, const MirFunc *fn,
                             uint32_t total_insts, unsigned char *cand_proved,
                             char proof_digest_out[65],
                             char *err_buf, size_t err_cap) {
    char path[1024];
    snprintf(path, sizeof(path), "%s/%s.wvc", cache_dir, key_hex);
    FILE *f = fopen(path, "rb");
    if (!f) return 0; /* normal cache miss */

    fseek(f, 0, SEEK_END);
    long fsz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (fsz <= 0 || fsz > 1024 * 1024) {
        fclose(f);
        snprintf(err_buf, err_cap, "VC cache shard integrity FAILED (invalid size in '%s')", path);
        return -1;
    }
    char *raw = malloc((size_t)fsz + 1);
    if (!raw) { fclose(f); return 0; }
    size_t got = fread(raw, 1, (size_t)fsz, f);
    fclose(f);
    raw[got] = '\0';

    /* Locate `mac=` line at end and authenticate all preceding bytes + key_hex. */
    char *mac_line = strstr(raw, "\nmac=");
    if (!mac_line) {
        free(raw);
        snprintf(err_buf, err_cap, "VC cache shard integrity FAILED (missing MAC in '%s')", path);
        return -1;
    }
    size_t payload_len = (size_t)(mac_line - raw) + 1; /* include trailing '\n' before mac= */
    char file_mac[128] = "";
    {
        const char *mp = mac_line + 5;
        size_t mi = 0;
        while (mp[mi] && mp[mi] != '\n' && mp[mi] != '\r' && mi + 1 < sizeof(file_mac)) {
            file_mac[mi] = mp[mi];
            mi++;
        }
        file_mac[mi] = '\0';
    }
    if (!is_valid_hex64(file_mac)) {
        free(raw);
        snprintf(err_buf, err_cap, "VC cache shard integrity FAILED (malformed MAC in '%s')", path);
        return -1;
    }
    char *auth_buf = malloc(payload_len + 65);
    if (!auth_buf) { free(raw); return 0; }
    memcpy(auth_buf, raw, payload_len);
    memcpy(auth_buf + payload_len, key_hex, 64);
    char expect_mac[65];
    still_sha256_hex((const unsigned char *)auth_buf, payload_len + 64, expect_mac);
    free(auth_buf);
    if (strcmp(expect_mac, file_mac) != 0) {
        free(raw);
        snprintf(err_buf, err_cap,
                 "VC cache shard integrity FAILED (MAC mismatch / tampered shard '%s')", path);
        return -1;
    }

    /* Parse and cross-check every pinned field. */
    raw[payload_len] = '\0';
    const char *expect_mode = mod->strict_cert ? "cvc5_cpc_ethos" : "z3_qfbv";
    int saw_hdr = 0, saw_key = 0, saw_mode = 0, saw_ver = 0, saw_cpc = 0;
    int saw_status = 0, saw_func = 0, saw_insts = 0, saw_mask = 0, saw_proof = 0;
    uint32_t expected_mask_bytes = (total_insts + 7u) / 8u;
    if (cand_proved && total_insts) memset(cand_proved, 0, total_insts);

    char *cur = raw;
    while (*cur) {
        char *nl = strchr(cur, '\n');
        if (nl) *nl = '\0';
        if (!strcmp(cur, "wky_vc_shard v1")) {
            saw_hdr = 1;
        } else if (!strncmp(cur, "key=", 4)) {
            if (strcmp(cur + 4, key_hex) != 0) goto tamper;
            saw_key = 1;
        } else if (!strncmp(cur, "mode=", 5)) {
            if (strcmp(cur + 5, expect_mode) != 0) goto tamper;
            saw_mode = 1;
        } else if (!strncmp(cur, "checker_ver=", 12)) {
            if ((uint32_t)strtoul(cur + 12, NULL, 10) != WKY_MIR_CHECKER_VERSION) goto tamper;
            saw_ver = 1;
        } else if (!strncmp(cur, "cpc_tree=", 9)) {
            if (strcmp(cur + 9, WKY_CPC_TREE_SHA256) != 0) goto tamper;
            saw_cpc = 1;
        } else if (!strncmp(cur, "status=", 7)) {
            if (strcmp(cur + 7, "OK") != 0) goto tamper;
            saw_status = 1;
        } else if (!strncmp(cur, "func=", 5)) {
            if (strcmp(cur + 5, fn->name) != 0) goto tamper;
            saw_func = 1;
        } else if (!strncmp(cur, "total_insts=", 12)) {
            if ((uint32_t)strtoul(cur + 12, NULL, 10) != total_insts) goto tamper;
            saw_insts = 1;
        } else if (!strncmp(cur, "proof_digest=", 13)) {
            if (!is_valid_hex64(cur + 13)) goto tamper;
            if (proof_digest_out) {
                memcpy(proof_digest_out, cur + 13, 64);
                proof_digest_out[64] = '\0';
            }
            saw_proof = 1;
        } else if (!strncmp(cur, "trap_free_hex=", 14)) {
            const char *hx = cur + 14;
            if (strlen(hx) != (size_t)expected_mask_bytes * 2u) goto tamper;
            for (uint32_t bi = 0; bi < expected_mask_bytes; ++bi) {
                int hi = hex_nibble(hx[bi * 2]);
                int lo = hex_nibble(hx[bi * 2 + 1]);
                if (hi < 0 || lo < 0) goto tamper;
                unsigned char byte_val = (unsigned char)((hi << 4) | lo);
                for (uint32_t bit = 0; bit < 8; ++bit) {
                    uint32_t idx = bi * 8u + bit;
                    if (idx < total_insts && cand_proved && (byte_val & (1u << bit)))
                        cand_proved[idx] = 1;
                }
            }
            saw_mask = 1;
        }
        if (!nl) break;
        cur = nl + 1;
    }

    free(raw);
    if (!saw_hdr || !saw_key || !saw_mode || !saw_ver || !saw_cpc ||
        !saw_status || !saw_func || !saw_insts || !saw_mask || !saw_proof) {
        snprintf(err_buf, err_cap, "VC cache shard integrity FAILED (incomplete fields in '%s')", path);
        return -1;
    }
    return 1;

tamper:
    free(raw);
    snprintf(err_buf, err_cap,
             "VC cache shard integrity FAILED (field mismatch / tampered shard '%s')", path);
    return -1;
}

static int vc_cache_save(const char *cache_dir, const char *key_hex,
                         const MirModule *mod, const MirFunc *fn,
                         uint32_t total_insts, const unsigned char *cand_proved,
                         const char proof_digest[65]) {
    if (!vc_mkdir_p(cache_dir)) return 0;
    const char *mode_s = mod->strict_cert ? "cvc5_cpc_ethos" : "z3_qfbv";
    uint32_t mask_bytes = (total_insts + 7u) / 8u;
    char *mask_hex = malloc((size_t)mask_bytes * 2u + 1u);
    if (!mask_hex) return 0;
    static const char hex[] = "0123456789abcdef";
    int allow_flags = (!mod->draft_mode && !fn->assurance.is_draft);
    for (uint32_t bi = 0; bi < mask_bytes; ++bi) {
        unsigned char b = 0;
        if (allow_flags && cand_proved) {
            for (uint32_t bit = 0; bit < 8; ++bit) {
                uint32_t idx = bi * 8u + bit;
                if (idx < total_insts && cand_proved[idx]) b |= (unsigned char)(1u << bit);
            }
        }
        mask_hex[bi * 2]     = hex[(b >> 4) & 0xF];
        mask_hex[bi * 2 + 1] = hex[b & 0xF];
    }
    mask_hex[mask_bytes * 2u] = '\0';

    char *payload = NULL;
    size_t psz = 0;
    FILE *pf = open_memstream(&payload, &psz);
    if (!pf) { free(mask_hex); return 0; }
    fprintf(pf,
            "wky_vc_shard v1\n"
            "key=%s\n"
            "mode=%s\n"
            "checker_ver=%u\n"
            "cpc_tree=%s\n"
            "status=OK\n"
            "func=%s\n"
            "total_insts=%u\n"
            "trap_free_hex=%s\n"
            "proof_digest=%s\n",
            key_hex, mode_s, WKY_MIR_CHECKER_VERSION, WKY_CPC_TREE_SHA256,
            fn->name, total_insts, mask_hex, proof_digest);
    fclose(pf);
    free(mask_hex);

    char *auth_buf = malloc(psz + 65);
    if (!auth_buf) { free(payload); return 0; }
    memcpy(auth_buf, payload, psz);
    memcpy(auth_buf + psz, key_hex, 64);
    char mac_hex[65];
    still_sha256_hex((const unsigned char *)auth_buf, psz + 64, mac_hex);
    free(auth_buf);

    char final_path[1024], tmp_path[1100];
    snprintf(final_path, sizeof(final_path), "%s/%s.wvc", cache_dir, key_hex);
    snprintf(tmp_path, sizeof(tmp_path), "%s/.%s.tmp.%ld", cache_dir, key_hex, (long)getpid());
    FILE *wf = fopen(tmp_path, "wb");
    if (!wf) { free(payload); return 0; }
    int ok = (fwrite(payload, 1, psz, wf) == psz) &&
             (fprintf(wf, "mac=%s\n", mac_hex) > 0);
    if (fclose(wf) != 0) ok = 0;
    free(payload);
    if (!ok) { unlink(tmp_path); return 0; }
    if (rename(tmp_path, final_path) != 0) { unlink(tmp_path); return 0; }
    return 1;
}

static char *dx_to_smt_str(Arena *arena, const DxNode *n,
                           const DxSubst *substs, uint32_t subst_cnt) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *mf = open_memstream(&buf, &sz);
    if (!mf) return "false";
    dx_emit_smt(mf, n, "v_", substs, subst_cnt);
    fclose(mf);
    char *res = arena_strdup(arena, buf);
    free(buf);
    return res;
}

static WkyContractStatus run_obligations_z3(Arena *arena,
                                            const MirModule *mod,
                                            const char *decls_and_defs,
                                            const Obligation *obs, uint32_t ob_count,
                                            const char *func_name,
                                            char proof_digest_out[65],
                                            WkyContractDiag *diag_out,
                                            char *err_buf, size_t err_cap) {
    if (ob_count == 0) {
        still_sha256_hex((const unsigned char *)"trivial_ok", 10, proof_digest_out);
        return WKY_CONTRACT_OK;
    }
    char *smt = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&smt, &sz);
    if (!f) {
        snprintf(err_buf, err_cap, "open_memstream failed");
        return WKY_CONTRACT_SOLVER_ERROR;
    }
    fputs(decls_and_defs, f);
    if (ob_count == 1) {
        fprintf(f, "(assert (and %s (not %s)))\n(check-sat)\n", obs[0].pc, obs[0].cond);
    } else {
        fputs("(assert (or", f);
        for (uint32_t i = 0; i < ob_count; ++i) {
            fprintf(f, " (and %s (not %s))", obs[i].pc, obs[i].cond);
        }
        fputs("))\n(check-sat)\n", f);
    }
    fclose(f);

    still_sha256_hex((const unsigned char *)smt, sz, proof_digest_out);

    const char *dump_vc = getenv("WKY_DUMP_VC_SMT");
    if (dump_vc && *dump_vc) {
        FILE *df = fopen(dump_vc, "w");
        if (df) { fputs(smt, df); fclose(df); }
    }

    if (mod->strict_cert) {
        WkyAletheReport arep;
        char aerr[512] = "";
        WkyAletheStatus ast = wky_cvc5_cpc_prove_and_check(arena, smt, NULL, 1, &arep, aerr, sizeof(aerr));
        free(smt);
        if (ast == WKY_ALETHE_OK) return WKY_CONTRACT_OK;
        if (ast != WKY_ALETHE_SAT) {
            snprintf(err_buf, err_cap, "%s: --strict-cert certified cvc5 CPC->Ethos check failed: %s",
                     func_name, aerr);
            record_contract_diag(arena, diag_out, mod, func_name, 0, 0, "solver", aerr, NULL,
                                 "ensure cvc5 1.5.0, ethos 0.3.0, and pinned Cpc.eo are intact");
            return WKY_CONTRACT_SOLVER_ERROR;
        }
    } else {
        WkyZ3Status zs = wky_z3_check_smt(smt, NULL, 0, err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_UNSAT) return WKY_CONTRACT_OK;
        if (zs == WKY_Z3_ERROR) return WKY_CONTRACT_SOLVER_ERROR;
    }

    /* At least one obligation failed: pinpoint exact failing obligation + counterexample. */
    for (uint32_t i = 0; i < ob_count; ++i) {
        smt = NULL; sz = 0;
        f = open_memstream(&smt, &sz);
        if (!f) {
            snprintf(err_buf, err_cap, "open_memstream failed");
            return WKY_CONTRACT_SOLVER_ERROR;
        }
        fputs(decls_and_defs, f);
        fprintf(f, "(assert (and %s (not %s)))\n(check-sat)\n(get-model)\n",
                obs[i].pc, obs[i].cond);
        fclose(f);
        char ce[512] = "";
        WkyZ3Status zs = wky_z3_check_smt(smt, ce, sizeof(ce), err_buf, err_cap);
        free(smt);
        if (zs == WKY_Z3_ERROR) return WKY_CONTRACT_SOLVER_ERROR;
        if (zs == WKY_Z3_SAT) {
            format_contract_error(err_buf, err_cap, mod, func_name,
                                  obs[i].line, obs[i].col, obs[i].desc, ce, obs[i].hint);
            record_contract_diag(arena, diag_out, mod, func_name,
                                 obs[i].line, obs[i].col,
                                 obs[i].kind, obs[i].expr ? obs[i].expr : obs[i].desc,
                                 ce, obs[i].hint);
            return WKY_CONTRACT_VIOLATED;
        }
    }
    snprintf(err_buf, err_cap, "%s: combined contract query was sat but no single obligation matched", func_name);
    return WKY_CONTRACT_SOLVER_ERROR;
}

static WkyContractStatus verify_func_body(Arena *arena, MirModule *mod,
                                          MirFunc *fn,
                                          unsigned char *cand_proved,
                                          const uint32_t *inst_off,
                                          char proof_digest_out[65],
                                          WkyContractDiag *diag_out,
                                          char *err_buf, size_t err_cap) {
    if (fn->is_extern || fn->block_count == 0) {
        still_sha256_hex((const unsigned char *)"empty_ok", 8, proof_digest_out);
        return WKY_CONTRACT_OK;
    }
    uint32_t nb = fn->block_count;
    CountedLoop *loops = NULL;
    uint32_t loop_cnt = 0;
    if (!detect_canonical_loops(arena, fn, &loops, &loop_cnt)) {
        format_contract_error(err_buf, err_cap, mod, fn->name, fn->line, fn->col,
                              "loop detected inside contracted function; inductive loop invariant verification is not yet supported (fail-closed)",
                              NULL,
                              "use a canonical counted `for (i64 i = 0; i < N; i = i + 1)` loop or discharge via @proof_shard(lean)");
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "loop", "unverified loop", NULL,
                             "use a canonical counted for-loop or @proof_shard(lean)");
        return WKY_CONTRACT_UNSUPPORTED_LOOP;
    }

    unsigned char *color = arena_alloc(arena, nb);
    uint32_t *post = arena_alloc(arena, sizeof(*post) * nb);
    memset(color, 0, nb);
    uint32_t post_n = 0;
    if (!dfs_topo_skip(fn, 0, color, loops, loop_cnt, post, &post_n)) {
        format_contract_error(err_buf, err_cap, mod, fn->name, fn->line, fn->col,
                              "loop detected inside contracted function; inductive loop invariant verification is not yet supported (fail-closed)",
                              NULL,
                              "nested or irregular loops are fail-closed");
        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                             "loop", "irregular/nested loop", NULL,
                             "flatten into a single canonical counted for-loop");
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
    fputs("(set-logic QF_UFBV)\n", df);

    DxVar pvars[17];
    uint32_t pc = fn->param_count < 16 ? fn->param_count : 16;
    for (uint32_t i = 0; i < pc; ++i) {
        DxSort s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
        if (!bv_int_sort(fn->params[i].type, &s)) {
            fclose(df); free(decls);
            snprintf(err_buf, err_cap, "%s: unsupported parameter type for '%s' in contract verifier",
                     fn->name, fn->params[i].name);
            return WKY_CONTRACT_VIOLATED;
        }
        pvars[i] = (DxVar){ .name = fn->params[i].name, .sort = s, .mir_type = fn->params[i].type };
        fprintf(df, "(declare-const v_%s ", fn->params[i].name);
        dx_emit_sort(df, s);
        fputs(")\n", df);
    }

    DxSort ret_sort = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    if (fn->ret_type && fn->ret_type->kind != MIR_TY_VOID)
        bv_int_sort(fn->ret_type, &ret_sort);

    DxNode *req_node = NULL, *ens_node = NULL;
    if (fn->requires_expr) {
        int esc = 0;
        if (!dx_parse_and_check(arena, mod, fn->requires_expr, pvars, pc, 0, 0, 1,
                                &req_node, NULL, &esc, err_buf, err_cap)) {
            fclose(df); free(decls);
            record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                 "requires", fn->requires_expr, NULL, err_buf);
            return WKY_CONTRACT_VIOLATED;
        }
        if (dx_has_post(req_node)) {
            fclose(df); free(decls);
            snprintf(err_buf, err_cap, "%s: post(...) is only allowed in @ensures(...), not @requires(...)",
                     fn->name);
            return WKY_CONTRACT_VIOLATED;
        }
    }
    if (fn->ensures_expr) {
        DxVar qvars[17];
        memcpy(qvars, pvars, sizeof(DxVar) * pc);
        qvars[pc] = (DxVar){ .name = "ret", .sort = ret_sort, .mir_type = fn->ret_type };
        int esc = 0;
        if (!dx_parse_and_check(arena, mod, fn->ensures_expr, qvars, pc + 1, 0, 0, 1,
                                &ens_node, NULL, &esc, err_buf, err_cap)) {
            fclose(df); free(decls);
            record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                 "ensures", fn->ensures_expr, NULL, err_buf);
            return WKY_CONTRACT_VIOLATED;
        }
    }

    DxVar fvars[64];
    uint32_t fcount = 0;
    dx_collect_fields(arena, req_node, fvars, &fcount, 64);
    dx_collect_fields(arena, ens_node, fvars, &fcount, 64);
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
                fclose(df); free(decls);
                snprintf(err_buf, err_cap,
                         "%s: post(%.*s...) requires a `mut` or `out` parameter",
                         fn->name, (int)plen, rest);
                return WKY_CONTRACT_VIOLATED;
            }
            continue;
        }
        fprintf(df, "(declare-const v_%s ", fvars[i].name);
        dx_emit_sort(df, fvars[i].sort);
        fputs(")\n", df);
    }

    TrackedField tfields[128];
    uint32_t tf_count = 0;
    for (uint32_t pi = 0; pi < pc; ++pi) {
        const MirType *pt = fn->params[pi].type;
        if (!pt || pt->kind != MIR_TY_STRUCT || !pt->name) continue;
        const MirStruct *st = mir_find_struct(mod, pt->name);
        if (!st || st->is_opaque) continue;
        for (uint32_t fi = 0; fi < st->field_count && tf_count < 128; ++fi) {
            DxSort fs;
            if (!bv_int_sort(st->fields[fi].type, &fs) ||
                (fs.kind != DX_SORT_BV && fs.kind != DX_SORT_BOOL))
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
            tfields[tf_count++] = (TrackedField){
                .local_id = fn->params[pi].local_id,
                .field_idx = fi,
                .param_name = fn->params[pi].name,
                .field_name = st->fields[fi].name,
                .entry_sym = esym,
                .sort = fs,
                .is_mut_param = (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT)
            };
        }
    }

    if (req_node) {
        fputs("(assert ", df);
        dx_emit_smt(df, req_node, "v_", NULL, 0);
        fputs(")\n", df);
    }

    const char *uf_names[64];
    uint32_t uf_count = 0;

    EdgeState **in_edges = arena_alloc(arena, sizeof(*in_edges) * nb);
    uint32_t *in_cap = arena_alloc(arena, sizeof(*in_cap) * nb);
    uint32_t *in_cnt = arena_alloc(arena, sizeof(*in_cnt) * nb);
    memset(in_edges, 0, sizeof(*in_edges) * nb);
    memset(in_cap, 0, sizeof(*in_cap) * nb);
    memset(in_cnt, 0, sizeof(*in_cnt) * nb);

    Obligation *obs = NULL;
    uint32_t ob_cnt = 0, ob_cap = 0;
    #define PUSH_OB_EX(pc_s, cond_s, ln, cl, knd, ex, dsc, hnt) do { \
        if (ob_cnt == ob_cap) { \
            uint32_t nc = ob_cap ? ob_cap * 2 : 32; \
            Obligation *no = realloc(obs, sizeof(*no) * nc); \
            if (!no) { fclose(df); free(decls); free(obs); snprintf(err_buf, err_cap, "OOM"); return WKY_CONTRACT_SOLVER_ERROR; } \
            obs = no; ob_cap = nc; \
        } \
        obs[ob_cnt++] = (Obligation){ .pc = (pc_s), .cond = (cond_s), .line = (ln), .col = (cl), \
                                      .kind = (knd), .expr = (ex), .desc = (dsc), .hint = (hnt) }; \
    } while (0)

    uint32_t sym_seq = 0;
    uint32_t lc = fn->local_count;
    int check_no_abort = fn->assurance.is_no_abort || fn->assurance.is_boundary;

    for (uint32_t ti = 0; ti < post_n; ++ti) {
        uint32_t bi = topo[ti];
        const MirBlock *blk = &fn->blocks[bi];
        SymVal *state = lc ? arena_alloc(arena, sizeof(*state) * lc) : NULL;
        if (lc) memset(state, 0, sizeof(*state) * lc);
        SymVal *fstate = tf_count ? arena_alloc(arena, sizeof(*fstate) * tf_count) : NULL;
        if (tf_count) memset(fstate, 0, sizeof(*fstate) * tf_count);

        const char *pc_sym = "true";
        if (bi == 0) {
            for (uint32_t pi = 0; pi < pc; ++pi) {
                uint32_t lid = fn->params[pi].local_id;
                if (lid < lc) {
                    state[lid] = (SymVal){
                        .sym = fmt_arena(arena, "v_%s", fn->params[pi].name),
                        .sort = pvars[pi].sort,
                        .valid = 1
                    };
                }
            }
            for (uint32_t fi = 0; fi < tf_count; ++fi) {
                fstate[fi] = (SymVal){
                    .sym = tfields[fi].entry_sym,
                    .sort = tfields[fi].sort,
                    .valid = 1
                };
            }
        } else if (in_cnt[bi] == 0) {
            continue; /* unreachable */
        } else if (in_cnt[bi] == 1) {
            pc_sym = in_edges[bi][0].cond;
            if (lc) memcpy(state, in_edges[bi][0].exit_state, sizeof(*state) * lc);
            if (tf_count) memcpy(fstate, in_edges[bi][0].exit_fields, sizeof(*fstate) * tf_count);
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
                for (uint32_t ei = 0; ei < ec; ++ei) {
                    SymVal ev = in_edges[bi][ei].exit_state[li];
                    if (!ev.valid) { all_valid = 0; break; }
                    if (ev.sym != first.sym && strcmp(ev.sym, first.sym) != 0) all_same = 0;
                    if (!dx_sorts_equal(ev.sort, first.sort)) { all_valid = 0; break; }
                }
                if (!all_valid) continue;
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
                    state[li] = (SymVal){ .sym = mname, .sort = first.sort, .valid = 1 };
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
        }

        /* If this block is a canonical counted loop header, snapshot entry value of iv! */
        int hdr_loop_idx = find_loop_by_hdr(loops, loop_cnt, bi);
        SymVal loop_lo_val = {0};
        if (hdr_loop_idx >= 0) {
            uint32_t iv = loops[hdr_loop_idx].iv_local;
            if (iv < lc) loop_lo_val = state[iv];
        }

        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->is_ghost) continue;
            uint32_t flat_i = inst_off[bi] + ii;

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
                            if (pty->kind == MIR_TY_ARRAY && pty->array_len > 0) {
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
                            } else {
                                /* Vec / Slice length not yet modeled in BV SMT -> keep runtime bounds check! */
                                all_idx_proved = 0;
                            }
                            pty = pty->inner;
                        }
                    }
                }
            }

            switch (in->op) {
            case MIR_OP_NOP:
            case MIR_OP_END_LOAN:
            case MIR_OP_END_SCOPE:
            case MIR_OP_ORIGIN_JOIN:
            case MIR_OP_LOOP_INDEX:
            case MIR_OP_GHOST:
            case MIR_OP_ASSERT:
            case MIR_OP_ASSUME:
            case MIR_OP_LINEARIZE:
            case MIR_OP_LOCK_ACQUIRE:
            case MIR_OP_LOCK_RELEASE:
            case MIR_OP_ATOMIC_LOAD:
            case MIR_OP_ATOMIC_STORE:
            case MIR_OP_ATOMIC_CAS:
            case MIR_OP_FREE:
            case MIR_OP_DROP:
                break;

            case MIR_OP_CONST_INT:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (bv_int_sort(fn->locals[in->dst_local].type, &ds) && ds.kind == DX_SORT_BV) {
                        uint64_t uv = (uint64_t)in->int_imm;
                        if (ds.width < 64) uv &= ((1ULL << ds.width) - 1ULL);
                        state[in->dst_local] = (SymVal){
                            .sym = fmt_arena(arena, "(_ bv%llu %u)", (unsigned long long)uv, ds.width),
                            .sort = ds, .valid = 1
                        };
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

            case MIR_OP_COPY:
            case MIR_OP_LOAD:
            case MIR_OP_MOVE:
                if (proj_idx_cnt > 0 && check_no_abort && all_idx_proved)
                    cand_proved[flat_i] = 1;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    int tf_idx = -1;
                    if (in->has_src_path && in->src_path.proj_count == 1 &&
                        in->src_path.projs[0].kind == MIR_PROJ_FIELD) {
                        tf_idx = find_tracked_field(tfields, tf_count,
                                                    in->src_path.root_local,
                                                    in->src_path.projs[0].field_index);
                    }
                    if (tf_idx >= 0 && fstate[tf_idx].valid) {
                        DxSort ds;
                        SymVal sv = fstate[tf_idx];
                        if (bv_int_sort(fn->locals[in->dst_local].type, &ds)) {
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
                        if (bv_int_sort(fn->locals[in->dst_local].type, &ds)) {
                            const char *c = coerce_sym_bv(arena, sv, ds);
                            state[in->dst_local] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                                     : (SymVal){ .valid = 0 };
                        } else {
                            state[in->dst_local] = sv;
                        }
                    } else {
                        DxSort ds;
                        if (bv_int_sort(fn->locals[in->dst_local].type, &ds) &&
                            (ds.kind == DX_SORT_BV || ds.kind == DX_SORT_BOOL)) {
                            char *un = fmt_arena(arena, "_u%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", un);
                            dx_emit_sort(df, ds);
                            fputs(")\n", df);
                            state[in->dst_local] = (SymVal){ .sym = un, .sort = ds, .valid = 1 };
                        } else {
                            state[in->dst_local].valid = 0;
                        }
                    }
                }
                break;

            case MIR_OP_STORE:
            case MIR_OP_REINIT:
                if (proj_idx_cnt > 0 && check_no_abort && all_idx_proved)
                    cand_proved[flat_i] = 1;
                if (in->has_dst_path && in->dst_path.proj_count == 1 &&
                    in->dst_path.projs[0].kind == MIR_PROJ_FIELD) {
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
                    }
                } else if (in->has_dst_path && in->dst_path.proj_count == 0 &&
                           in->dst_path.root_local < lc) {
                    uint32_t dl = in->dst_path.root_local;
                    if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc && state[in->src_path.root_local].valid) {
                        DxSort ds;
                        if (bv_int_sort(fn->locals[dl].type, &ds)) {
                            const char *c = coerce_sym_bv(arena, state[in->src_path.root_local], ds);
                            state[dl] = c ? (SymVal){ .sym = c, .sort = ds, .valid = 1 }
                                          : (SymVal){ .valid = 0 };
                        } else {
                            state[dl].valid = 0;
                        }
                    } else {
                        state[dl].valid = 0;
                    }
                }
                break;

            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
                    in->has_src_path && in->src_path.proj_count == 0 &&
                    in->has_src2_path && in->src2_path.proj_count == 0) {
                    DxSort ds;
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
                    if (!ls || !rs) { state[in->dst_local].valid = 0; break; }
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
                    if (check_no_abort && in->op == MIR_OP_CHECKED_BINOP) {
                        int emitted_safety = 0;
                        if (in->sub_op == MIR_BIN_ADD) {
                            emitted_safety = 1;
                            if (sgn) {
                                const char *ml = bv_msb(arena, ls, w), *mr = bv_msb(arena, rs, w), *mt = bv_msb(arena, t, w);
                                PUSH_OB_EX(pc_sym, fmt_arena(arena, "(not (and (= %s %s) (distinct %s %s)))", ml, mr, mt, ml),
                                           in->line, in->col, "overflow", "signed add no-overflow",
                                           "checked signed ADD may overflow under @no_abort",
                                           "add a `@requires(...)` upper/lower bound or guard before adding");
                            } else {
                                PUSH_OB_EX(pc_sym, fmt_arena(arena, "(not (bvult %s %s))", t, ls),
                                           in->line, in->col, "overflow", "unsigned add no-overflow",
                                           "checked unsigned ADD may overflow under @no_abort",
                                           "add `@requires(...)` bound or use bitwise wrapping arithmetic");
                            }
                        } else if (in->sub_op == MIR_BIN_SUB) {
                            emitted_safety = 1;
                            if (sgn) {
                                const char *ml = bv_msb(arena, ls, w), *mr = bv_msb(arena, rs, w), *mt = bv_msb(arena, t, w);
                                PUSH_OB_EX(pc_sym, fmt_arena(arena, "(not (and (distinct %s %s) (distinct %s %s)))", ml, mr, mt, ml),
                                           in->line, in->col, "overflow", "signed sub no-overflow",
                                           "checked signed SUB may overflow under @no_abort",
                                           "add `@requires(...)` range bounds before subtracting");
                            } else {
                                PUSH_OB_EX(pc_sym, fmt_arena(arena, "(not (bvult %s %s))", ls, rs),
                                           in->line, in->col, "overflow", "unsigned sub no-underflow",
                                           "checked unsigned SUB may underflow under @no_abort",
                                           "require `lhs >= rhs` before unsigned subtraction");
                            }
                        } else if (in->sub_op == MIR_BIN_MUL) {
                            emitted_safety = 1;
                            if (sgn) {
                                PUSH_OB_EX(pc_sym,
                                           fmt_arena(arena, "(= (bvmul ((_ sign_extend %u) %s) ((_ sign_extend %u) %s)) ((_ sign_extend %u) %s))",
                                                     w, ls, w, rs, w, t),
                                           in->line, in->col, "overflow", "signed mul no-overflow",
                                           "checked signed MUL may overflow under @no_abort",
                                           "bound operands via `@requires(...)` or widen before multiplying");
                            } else {
                                PUSH_OB_EX(pc_sym,
                                           fmt_arena(arena, "(= ((_ extract %u %u) (bvmul ((_ zero_extend %u) %s) ((_ zero_extend %u) %s))) (_ bv0 %u))",
                                                     2 * w - 1, w, w, ls, w, rs, w),
                                           in->line, in->col, "overflow", "unsigned mul no-overflow",
                                           "checked unsigned MUL may overflow under @no_abort",
                                           "bound operands via `@requires(...)` or widen before multiplying");
                            }
                        } else if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
                            emitted_safety = 1;
                            PUSH_OB_EX(pc_sym, fmt_arena(arena, "(distinct %s (_ bv0 %u))", rs, w),
                                       in->line, in->col, "div0", "divisor != 0",
                                       "division/modulo by zero possible under @no_abort",
                                       "add `@requires(d != 0)` or guard against zero divisor");
                            if (sgn) {
                                PUSH_OB_EX(pc_sym,
                                           fmt_arena(arena, "(not (and (= %s %s) (= %s %s)))",
                                                     ls, bv_min_signed(arena, w), rs, bv_all_ones(arena, w)),
                                           in->line, in->col, "div_overflow", "!(lhs == INT_MIN && rhs == -1)",
                                           "signed division/modulo INT_MIN / -1 overflow possible under @no_abort",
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
                    if (in->has_src_path && in->src_path.proj_count == 0 &&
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
                        bv_int_sort(fn->locals[in->dst_local].type, &ds)) {
                        SymVal source = state[in->src_path.root_local];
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
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                    if (in->int_imm == MIR_CAST_CHECKED && check_no_abort) {
                        PUSH_OB_EX(pc_sym, fits ? fits : "false", in->line, in->col,
                                   "overflow", "numeric conversion is in range",
                                   "checked numeric conversion may fail under @no_abort",
                                   "guard the conversion or require that its operand fits the destination");
                    }
                }
                break;

            case MIR_OP_CALL: {
                const MirFunc *callee = in->callee_name ? mir_find_func(mod, in->callee_name) : NULL;
                DxSubst call_substs[16];
                DxVar c_pvars[17];
                uint32_t c_pc = (callee && callee->param_count < 16) ? callee->param_count : 0;
                int args_ok = (callee != NULL && in->arg_count == callee->param_count);
                if (args_ok) {
                    for (uint32_t ai = 0; ai < c_pc; ++ai) {
                        DxSort as;
                        if (!bv_int_sort(callee->params[ai].type, &as) ||
                            in->args[ai].path.proj_count != 0 ||
                            in->args[ai].path.root_local >= lc ||
                            !state[in->args[ai].path.root_local].valid) {
                            args_ok = 0; break;
                        }
                        c_pvars[ai] = (DxVar){ .name = callee->params[ai].name, .sort = as, .mir_type = callee->params[ai].type };
                        const char *cs = coerce_sym_bv(arena, state[in->args[ai].path.root_local], as);
                        if (!cs) { args_ok = 0; break; }
                        DxNode *an = arena_alloc(arena, sizeof(*an));
                        memset(an, 0, sizeof(*an));
                        an->kind = DX_VAR;
                        an->name = cs;
                        an->is_raw_smt = 1;
                        an->sort = as;
                        call_substs[ai] = (DxSubst){ .name = callee->params[ai].name, .expr = an };
                    }
                }
                if (callee && callee->requires_expr) {
                    if (!args_ok) {
                        PUSH_OB_EX(pc_sym, "false", in->line, in->col, "requires", callee->requires_expr,
                                   fmt_arena(arena, "cannot verify callee '%s' @requires(%s) on unmodeled call arguments (fail-closed)",
                                             callee->name, callee->requires_expr),
                                   "ensure arguments passed to the callee are tracked scalars satisfying its @requires");
                    } else {
                        DxNode *creq = NULL;
                        int esc = 0;
                        if (dx_parse_and_check(arena, mod, callee->requires_expr, c_pvars, c_pc,
                                               0, 0, 1, &creq, NULL, &esc, err_buf, err_cap)) {
                            char *req_s = dx_to_smt_str(arena, creq, call_substs, c_pc);
                            PUSH_OB_EX(pc_sym, req_s, in->line, in->col, "requires", callee->requires_expr,
                                       fmt_arena(arena, "callee '%s' @requires(%s) may be violated",
                                                 callee->name, callee->requires_expr),
                                       "establish the callee's @requires condition before the call");
                        } else {
                            PUSH_OB_EX(pc_sym, "false", in->line, in->col, "requires", callee->requires_expr,
                                       fmt_arena(arena, "callee '%s' @requires(%s) could not be checked (fail-closed)",
                                                 callee->name, callee->requires_expr),
                                       "simplify the callee's @requires expression to the decidable contract fragment");
                        }
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (bv_int_sort(fn->locals[in->dst_local].type, &ds) &&
                        (ds.kind == DX_SORT_BV || ds.kind == DX_SORT_BOOL)) {
                        const char *rsym = NULL;
                        if (args_ok && callee && callee->assurance.is_pure &&
                            callee->assurance.is_deterministic &&
                            callee->assurance.fuel == 0 && !callee->ensures_expr && c_pc > 0) {
                            int seen = 0;
                            for (uint32_t ui = 0; ui < uf_count; ++ui)
                                if (!strcmp(uf_names[ui], callee->name)) { seen = 1; break; }
                            if (!seen && uf_count < 64) {
                                uf_names[uf_count++] = callee->name;
                                fprintf(df, "(declare-fun uf_%s (", callee->name);
                                for (uint32_t ai = 0; ai < c_pc; ++ai) {
                                    if (ai) fputc(' ', df);
                                    dx_emit_sort(df, c_pvars[ai].sort);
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
                                    fprintf(bf, " %s", call_substs[ai].expr->name);
                                fputc(')', bf);
                                fclose(bf);
                                rsym = arena_strdup(arena, buf);
                                free(buf);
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
                        if (args_ok && callee->ensures_expr) {
                            DxVar cqvars[17];
                            memcpy(cqvars, c_pvars, sizeof(DxVar) * c_pc);
                            cqvars[c_pc] = (DxVar){ .name = "ret", .sort = ds, .mir_type = callee->ret_type };
                            DxNode *rn = arena_alloc(arena, sizeof(*rn));
                            memset(rn, 0, sizeof(*rn));
                            rn->kind = DX_VAR;
                            rn->name = rsym;
                            rn->is_raw_smt = 1;
                            rn->sort = ds;
                            call_substs[c_pc] = (DxSubst){ .name = "ret", .expr = rn };
                            DxNode *cens = NULL;
                            int esc = 0;
                            if (dx_parse_and_check(arena, mod, callee->ensures_expr, cqvars, c_pc + 1,
                                                   0, 0, 1, &cens, NULL, &esc, err_buf, err_cap)) {
                                char *ens_s = dx_to_smt_str(arena, cens, call_substs, c_pc + 1);
                                fprintf(df, "(assert (=> %s %s))\n", pc_sym, ens_s);
                            }
                        }
                    } else {
                        state[in->dst_local].valid = 0;
                    }
                }
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    int is_mut_arg = (in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT) ||
                                     (callee && ai < callee->param_count &&
                                      (callee->params[ai].mode == MIR_MODE_MUT || callee->params[ai].mode == MIR_MODE_OUT));
                    if (is_mut_arg && in->args[ai].path.root_local < lc) {
                        uint32_t rl = in->args[ai].path.root_local;
                        DxSort ms;
                        if (bv_int_sort(fn->locals[rl].type, &ms)) {
                            char *hv = fmt_arena(arena, "_hv%u", sym_seq++);
                            fprintf(df, "(declare-const %s ", hv);
                            dx_emit_sort(df, ms);
                            fputs(")\n", df);
                            state[rl] = (SymVal){ .sym = hv, .sort = ms, .valid = 1 };
                        } else {
                            state[rl].valid = 0;
                        }
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id == rl) {
                                char *fhv = fmt_arena(arena, "_fhv%u", sym_seq++);
                                fprintf(df, "(declare-const %s ", fhv);
                                dx_emit_sort(df, tfields[fi].sort);
                                fputs(")\n", df);
                                fstate[fi] = (SymVal){ .sym = fhv, .sort = tfields[fi].sort, .valid = 1 };
                            }
                        }
                    }
                }
                break;
            }

            case MIR_OP_VEC_RESERVE:
                if ((check_no_abort && in->dst_local == MIR_NO_LOCAL) ||
                    fn->assurance.is_strong_fault_rollback) {
                    PUSH_OB_EX(pc_sym, "false", in->line, in->col, "allocation", "vec reserve",
                               "cannot verify trapping allocation or rollback of vec capacity",
                               "reserve capacity outside the contracted body");
                }
                if (in->dst_local < lc) state[in->dst_local].valid = 0;
                break;

            case MIR_OP_MUT_PAIR:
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
                }
                break;

            default:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    DxSort ds;
                    if (bv_int_sort(fn->locals[in->dst_local].type, &ds) &&
                        (ds.kind == DX_SORT_BV || ds.kind == DX_SORT_BOOL)) {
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
        }

        const MirTerm *t = &blk->term;
        /* Canonical counted loop header emits havoced inductive body edge + havoced exit edge! */
        if (hdr_loop_idx >= 0) {
            const CountedLoop *lp = &loops[hdr_loop_idx];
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
            const char *le_op = iv_sort.is_signed ? "bvsle" : "bvule";
            const char *cmp_op_s = (lp->cmp_op == MIR_CMP_LT)
                                       ? (iv_sort.is_signed ? "bvslt" : "bvult")
                                       : le_op;

            /* 1. Body edge: havoc all mod_locals & tracked fields; assume lo <= iv_body (<|<=) hi. */
            SymVal *bstate = lc ? arena_alloc(arena, sizeof(*bstate) * lc) : NULL;
            if (lc) memcpy(bstate, state, sizeof(*bstate) * lc);
            SymVal *bfstate = tf_count ? arena_alloc(arena, sizeof(*bfstate) * tf_count) : NULL;
            if (tf_count) memcpy(bfstate, fstate, sizeof(*bfstate) * tf_count);
            for (uint32_t li = 0; li < lc; ++li) {
                if (!lp->mod_locals[li]) continue;
                DxSort ls;
                if (bv_int_sort(fn->locals[li].type, &ls) &&
                    (ls.kind == DX_SORT_BV || ls.kind == DX_SORT_BOOL)) {
                    char *lv = fmt_arena(arena, "_lv%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", lv);
                    dx_emit_sort(df, ls);
                    fputs(")\n", df);
                    bstate[li] = (SymVal){ .sym = lv, .sort = ls, .valid = 1 };
                } else {
                    bstate[li].valid = 0;
                }
            }
            for (uint32_t fi = 0; fi < tf_count; ++fi) {
                if (tfields[fi].local_id < lc && lp->mod_locals[tfields[fi].local_id]) {
                    char *lfv = fmt_arena(arena, "_lfv%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", lfv);
                    dx_emit_sort(df, tfields[fi].sort);
                    fputs(")\n", df);
                    bfstate[fi] = (SymVal){ .sym = lfv, .sort = tfields[fi].sort, .valid = 1 };
                }
            }
            char *bcond = fmt_arena(arena, "_lind%u", sym_seq++);
            fprintf(df, "(define-fun %s () Bool (and %s (and (%s %s %s) (%s %s %s))))\n",
                    bcond, pc_sym, le_op, lo_s, bstate[iv].sym, cmp_op_s, bstate[iv].sym, hi_s);
            {
                uint32_t dst_b = lp->body_bb;
                if (in_cnt[dst_b] == in_cap[dst_b]) {
                    uint32_t nc = in_cap[dst_b] ? in_cap[dst_b] * 2 : 4;
                    EdgeState *ne = arena_alloc(arena, sizeof(*ne) * nc);
                    if (in_cnt[dst_b]) memcpy(ne, in_edges[dst_b], sizeof(*ne) * in_cnt[dst_b]);
                    in_edges[dst_b] = ne;
                    in_cap[dst_b] = nc;
                }
                in_edges[dst_b][in_cnt[dst_b]++] = (EdgeState){
                    .from_bb = bi, .cond = bcond, .exit_state = bstate, .exit_fields = bfstate
                };
            }

            /* 2. Exit edge: havoc all mod_locals & tracked fields; assume !(iv_exit (<|<=) hi). */
            SymVal *estate = lc ? arena_alloc(arena, sizeof(*estate) * lc) : NULL;
            if (lc) memcpy(estate, state, sizeof(*estate) * lc);
            SymVal *efstate = tf_count ? arena_alloc(arena, sizeof(*efstate) * tf_count) : NULL;
            if (tf_count) memcpy(efstate, fstate, sizeof(*efstate) * tf_count);
            for (uint32_t li = 0; li < lc; ++li) {
                if (!lp->mod_locals[li]) continue;
                DxSort ls;
                if (bv_int_sort(fn->locals[li].type, &ls) &&
                    (ls.kind == DX_SORT_BV || ls.kind == DX_SORT_BOOL)) {
                    char *lv = fmt_arena(arena, "_lx%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", lv);
                    dx_emit_sort(df, ls);
                    fputs(")\n", df);
                    estate[li] = (SymVal){ .sym = lv, .sort = ls, .valid = 1 };
                } else {
                    estate[li].valid = 0;
                }
            }
            for (uint32_t fi = 0; fi < tf_count; ++fi) {
                if (tfields[fi].local_id < lc && lp->mod_locals[tfields[fi].local_id]) {
                    char *lfv = fmt_arena(arena, "_lfx%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", lfv);
                    dx_emit_sort(df, tfields[fi].sort);
                    fputs(")\n", df);
                    efstate[fi] = (SymVal){ .sym = lfv, .sort = tfields[fi].sort, .valid = 1 };
                }
            }
            char *econd = fmt_arena(arena, "_lexit%u", sym_seq++);
            fprintf(df, "(define-fun %s () Bool (and %s (not (%s %s %s))))\n",
                    econd, pc_sym, cmp_op_s, estate[iv].sym, hi_s);
            {
                uint32_t dst_b = lp->exit_bb;
                if (in_cnt[dst_b] == in_cap[dst_b]) {
                    uint32_t nc = in_cap[dst_b] ? in_cap[dst_b] * 2 : 4;
                    EdgeState *ne = arena_alloc(arena, sizeof(*ne) * nc);
                    if (in_cnt[dst_b]) memcpy(ne, in_edges[dst_b], sizeof(*ne) * in_cnt[dst_b]);
                    in_edges[dst_b] = ne;
                    in_cap[dst_b] = nc;
                }
                in_edges[dst_b][in_cnt[dst_b]++] = (EdgeState){
                    .from_bb = bi, .cond = econd, .exit_state = estate, .exit_fields = efstate
                };
            }
            continue;
        }

        if (t->kind == MIR_TERM_FAULT_RET) {
            if (fn->assurance.is_strong_fault_rollback) {
                for (uint32_t pi = 0; pi < pc; ++pi) {
                    if (fn->params[pi].mode != MIR_MODE_MUT) continue;
                    uint32_t lid = fn->params[pi].local_id;
                    if (fn->params[pi].type && fn->params[pi].type->kind == MIR_TY_STRUCT) {
                        for (uint32_t fi = 0; fi < tf_count; ++fi) {
                            if (tfields[fi].local_id != lid) continue;
                            const char *cond_s = fstate[fi].valid
                                ? fmt_arena(arena, "(= %s %s)", fstate[fi].sym, tfields[fi].entry_sym)
                                : "false";
                            PUSH_OB_EX(pc_sym, cond_s, t->line, t->col, "rollback",
                                       fmt_arena(arena, "%s.%s == old(%s.%s)",
                                                 tfields[fi].param_name, tfields[fi].field_name,
                                                 tfields[fi].param_name, tfields[fi].field_name),
                                       fmt_arena(arena,
                                                 "@strong_fault_rollback violated: '%s.%s' not restored to entry state on fault exit",
                                                 tfields[fi].param_name, tfields[fi].field_name),
                                       "add an `errdefer` restoring the field before mutating it");
                        }
                    } else if (lid < lc) {
                        const char *esym = fmt_arena(arena, "v_%s", fn->params[pi].name);
                        const char *cond_s = state[lid].valid
                            ? fmt_arena(arena, "(= %s %s)", state[lid].sym, esym)
                            : "false";
                        PUSH_OB_EX(pc_sym, cond_s, t->line, t->col, "rollback",
                                   fmt_arena(arena, "%s == old(%s)", fn->params[pi].name, fn->params[pi].name),
                                   fmt_arena(arena,
                                             "@strong_fault_rollback violated: mut parameter '%s' not restored to entry state on fault exit",
                                             fn->params[pi].name),
                                   "add an `errdefer` restoring the mut parameter on error exits");
                    }
                }
            }
            if (t->has_ret_path) {
                DxSort esort;
                if (t->ret_path.proj_count == 0 && t->ret_path.root_local < lc &&
                    state[t->ret_path.root_local].valid &&
                    bv_int_sort(fn->ret_type, &esort) && esort.kind == DX_SORT_BV) {
                    const char *cs = coerce_sym_bv(arena, state[t->ret_path.root_local], esort);
                    if (cs) {
                        PUSH_OB_EX(pc_sym, fmt_arena(arena, "(distinct %s (_ bv0 %u))", cs, esort.width),
                                   t->line, t->col, "fault_code", "err_code != 0",
                                   "Err(code) error code may be 0 (forging Ok(0) forbidden)",
                                   "return a strictly non-zero error code inside Err(...)");
                    } else {
                        PUSH_OB_EX(pc_sym, "false", t->line, t->col, "fault_code", "err_code != 0",
                                   "Err(code) error code sort unmodeled (must be non-zero)",
                                   "pass a modeled non-zero integer to Err(...)");
                    }
                } else {
                    PUSH_OB_EX(pc_sym, "false", t->line, t->col, "fault_code", "err_code != 0",
                               "Err(code) error code is unmodeled; cannot prove non-zero",
                               "pass a modeled non-zero integer to Err(...)");
                }
            }
            MirTypeKind rk = fn->ret_type ? fn->ret_type->kind : MIR_TY_VOID;
            int is_tagged_err = (rk == MIR_TY_RESULT || rk == MIR_TY_FAULT ||
                                 (fn->unique_mod_expr && strcmp(fn->unique_mod_expr, "OkEq") == 0));
            if (ens_node && !is_tagged_err) {
                PUSH_OB_EX(pc_sym, "false", t->line, t->col, "ensures", fn->ensures_expr,
                           fmt_arena(arena, "`return Err(...)` cannot bypass @ensures(%s) on non-Result/Fault function",
                                     fn->ensures_expr),
                           "annotate with `@unique_mod(OkEq)` or return a normal value satisfying @ensures");
            }
        } else if (t->kind == MIR_TERM_RET && ens_node) {
            DxSubst rsubs[160];
            DxNode rnodes[160];
            uint32_t rsub_cnt = 0;

            for (uint32_t pi = 0; pi < pc && rsub_cnt < 158; ++pi) {
                if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                uint32_t lid = fn->params[pi].local_id;
                if (fn->params[pi].type && fn->params[pi].type->kind == MIR_TY_STRUCT) continue;
                const char *psym = NULL;
                if (lid < lc && state[lid].valid)
                    psym = coerce_sym_bv(arena, state[lid], pvars[pi].sort);
                if (!psym) {
                    char *pu = fmt_arena(arena, "_post_u%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", pu);
                    dx_emit_sort(df, pvars[pi].sort);
                    fputs(")\n", df);
                    psym = pu;
                }
                rnodes[rsub_cnt] = (DxNode){
                    .kind = DX_VAR, .name = psym, .is_raw_smt = 1, .sort = pvars[pi].sort
                };
                rsubs[rsub_cnt] = (DxSubst){
                    .name = fmt_arena(arena, "post_%s", fn->params[pi].name),
                    .expr = &rnodes[rsub_cnt]
                };
                rsub_cnt++;
            }
            for (uint32_t fi = 0; fi < tf_count && rsub_cnt < 158; ++fi) {
                if (!tfields[fi].is_mut_param) continue;
                const char *fsym = fstate[fi].valid ? fstate[fi].sym : NULL;
                if (!fsym) {
                    char *pu = fmt_arena(arena, "_post_fu%u", sym_seq++);
                    fprintf(df, "(declare-const %s ", pu);
                    dx_emit_sort(df, tfields[fi].sort);
                    fputs(")\n", df);
                    fsym = pu;
                }
                rnodes[rsub_cnt] = (DxNode){
                    .kind = DX_VAR, .name = fsym, .is_raw_smt = 1, .sort = tfields[fi].sort
                };
                rsubs[rsub_cnt] = (DxSubst){
                    .name = fmt_arena(arena, "post_%s__%s", tfields[fi].param_name, tfields[fi].field_name),
                    .expr = &rnodes[rsub_cnt]
                };
                rsub_cnt++;
            }

            if (!fn->ret_type || fn->ret_type->kind == MIR_TY_VOID) {
                char *es = dx_to_smt_str(arena, ens_node, rsubs, rsub_cnt);
                PUSH_OB_EX(pc_sym, es, t->line, t->col, "ensures", fn->ensures_expr,
                           fmt_arena(arena, "postcondition @ensures(%s) may be violated", fn->ensures_expr),
                           "fix the function implementation or strengthen @requires(...) to satisfy @ensures");
            } else if (!t->has_ret_path || t->ret_path.proj_count != 0 ||
                       t->ret_path.root_local >= lc || !state[t->ret_path.root_local].valid) {
                char *ret_u = fmt_arena(arena, "_ret_u%u", sym_seq++);
                fprintf(df, "(declare-const %s ", ret_u);
                dx_emit_sort(df, ret_sort);
                fputs(")\n", df);
                rnodes[rsub_cnt] = (DxNode){ .kind = DX_VAR, .name = ret_u, .is_raw_smt = 1, .sort = ret_sort };
                rsubs[rsub_cnt] = (DxSubst){ .name = "ret", .expr = &rnodes[rsub_cnt] };
                rsub_cnt++;
                char *es = dx_to_smt_str(arena, ens_node, rsubs, rsub_cnt);
                PUSH_OB_EX(pc_sym, es, t->line, t->col, "ensures", fn->ensures_expr,
                           fmt_arena(arena, "postcondition @ensures(%s) violated on unmodeled return value",
                                     fn->ensures_expr),
                           "return a modeled scalar value that satisfies @ensures");
            } else {
                const char *rs = coerce_sym_bv(arena, state[t->ret_path.root_local], ret_sort);
                if (!rs) {
                    PUSH_OB_EX(pc_sym, "false", t->line, t->col, "ensures", fn->ensures_expr,
                               "return type mismatch checking @ensures",
                               "match the return expression type with the function signature");
                } else {
                    rnodes[rsub_cnt] = (DxNode){ .kind = DX_VAR, .name = rs, .is_raw_smt = 1, .sort = ret_sort };
                    rsubs[rsub_cnt] = (DxSubst){ .name = "ret", .expr = &rnodes[rsub_cnt] };
                    rsub_cnt++;
                    char *es = dx_to_smt_str(arena, ens_node, rsubs, rsub_cnt);
                    PUSH_OB_EX(pc_sym, es, t->line, t->col, "ensures", fn->ensures_expr,
                               fmt_arena(arena, "postcondition @ensures(%s) may be violated", fn->ensures_expr),
                               "fix the return value or add preconditions in @requires(...)");
                }
            }
        } else if (t->kind == MIR_TERM_BR && t->target < nb) {
            if (!is_verified_backedge(loops, loop_cnt, bi, t->target)) {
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
                in_edges[dst_b][in_cnt[dst_b]++] = (EdgeState){
                    .from_bb = bi, .cond = pc_sym, .exit_state = snap, .exit_fields = fsnap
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
                if (dst_b >= nb || is_verified_backedge(loops, loop_cnt, bi, dst_b)) continue;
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
                in_edges[dst_b][in_cnt[dst_b]++] = (EdgeState){
                    .from_bb = bi, .cond = conds[k], .exit_state = snap, .exit_fields = fsnap
                };
            }
        }
    }
    fclose(df);

    WkyContractStatus st = run_obligations_z3(arena, mod, decls, obs, ob_cnt,
                                              fn->name, proof_digest_out,
                                              diag_out, err_buf, err_cap);
    free(decls);
    free(obs);
    #undef PUSH_OB_EX
    return st;
}

static void apply_proved_flags(MirModule *mod, MirFunc *fn,
                               const unsigned char *cand_proved,
                               const uint32_t *inst_off,
                               uint32_t *proved_cnt_out) {
    /* Hard soundness invariant: NEVER set MIR_INSN_PROVED_TRAP_FREE under --draft or @draft! */
    if (mod->draft_mode || fn->assurance.is_draft) return;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            if (cand_proved[inst_off[bi] + ii]) {
                blk->insts[ii].proof_flags |= MIR_INSN_PROVED_TRAP_FREE;
                if (proved_cnt_out) (*proved_cnt_out)++;
            }
        }
    }
}

WkyContractStatus wky_verify_module_contracts_ex(Arena *arena,
                                                 MirModule *mod,
                                                 int verify_all_contracted,
                                                 const WkyContractCacheOpts *cache_opts,
                                                 WkyContractCacheStats *stats_out,
                                                 WkyContractDiag *diag_out,
                                                 char *err_buf, size_t err_cap) {
    WkyContractCacheStats stats = {0};
    if (diag_out) memset(diag_out, 0, sizeof(*diag_out));
    mod->contracts_verified = 0;

    /* Always clear any stale per-instruction proof flags before verification. */
    for (MirFunc *fn = mod->funcs; fn; fn = fn->next) {
        for (uint32_t bi = 0; bi < fn->block_count; ++bi)
            for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii)
                fn->blocks[bi].insts[ii].proof_flags &= ~MIR_INSN_PROVED_TRAP_FREE;
    }

    int use_cache = (cache_opts ? cache_opts->enable_cache : 1);
    const char *env_nocache = getenv("WKY_NO_VC_CACHE");
    if (env_nocache && env_nocache[0] == '1') use_cache = 0;
    const char *dump_vc = getenv("WKY_DUMP_VC_SMT");
    if (dump_vc && *dump_vc) use_cache = 0;
    const char *cache_dir = (cache_opts && cache_opts->cache_dir && cache_opts->cache_dir[0])
                                ? cache_opts->cache_dir
                                : getenv("WKY_VC_CACHE_DIR");
    if (!cache_dir || !*cache_dir) cache_dir = ".wky-cache/shards";

    int cpc_pin_verified = 0;
    char trivial_digest[65];
    still_sha256_hex((const unsigned char *)"trivial_ok", 10, trivial_digest);
    char empty_digest[65];
    still_sha256_hex((const unsigned char *)"empty_ok", 8, empty_digest);

    for (MirFunc *fn = mod->funcs; fn; fn = fn->next) {
        if (fn->is_extern) continue;
        int should_verify = fn->assurance.is_boundary ||
                            fn->assurance.is_strong_fault_rollback ||
                            (verify_all_contracted &&
                             (fn->requires_expr || fn->ensures_expr || fn->assurance.is_no_abort));
        if (!should_verify) continue;
        stats.funcs_checked++;

        uint32_t total_insts = count_func_insts(fn);
        uint32_t *inst_off = fn->block_count ? arena_alloc(arena, sizeof(*inst_off) * fn->block_count) : NULL;
        uint32_t acc = 0;
        for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
            inst_off[bi] = acc;
            acc += fn->blocks[bi].inst_count;
        }
        unsigned char *cand_proved = total_insts ? arena_alloc(arena, total_insts) : NULL;
        if (cand_proved) memset(cand_proved, 0, total_insts);

        char key_hex[65] = "";
        if (use_cache) {
            char hit_proof[65] = "";
            compute_func_vc_key(arena, mod, fn, key_hex);
            int cr = vc_cache_try_load(cache_dir, key_hex, mod, fn,
                                       total_insts, cand_proved, hit_proof, err_buf, err_cap);
            if (cr < 0) {
                stats.cache_tampered++;
                record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                     "cache", key_hex, NULL,
                                     "delete corrupted shard or run with --no-vc-cache");
                if (stats_out) *stats_out = stats;
                return WKY_CONTRACT_SOLVER_ERROR;
            }
            if (cr > 0) {
                /* Under --strict-cert, ALWAYS verify live on-disk Cpc.eo tree pin ONCE before
                 * accepting any non-trivial cached proof shard! If Cpc.eo is tampered, fail
                 * closed immediately; if Cpc.eo isn't found on PATH, reject the cache hit and
                 * fall through to the fresh cvc5+ethos path (which fails closed cleanly). */
                int pin_ok = 1;
                if (mod->strict_cert && !cpc_pin_verified &&
                    strcmp(hit_proof, trivial_digest) != 0 &&
                    strcmp(hit_proof, empty_digest) != 0) {
                    char sig_path[1024] = "", root_h[65] = "", tree_h[65] = "", pin_err[512] = "";
                    if (!wky_cpc_find_sig_path(NULL, sig_path, sizeof(sig_path))) {
                        pin_ok = 0; /* do not accept cache hit without verifying live Cpc.eo */
                    } else if (!wky_cpc_verify_sig_pin(sig_path, root_h, tree_h, pin_err, sizeof(pin_err))) {
                        snprintf(err_buf, err_cap, "--strict-cert Cpc.eo pin verification FAILED: %s", pin_err);
                        record_contract_diag(arena, diag_out, mod, fn->name, fn->line, fn->col,
                                             "pin", "Cpc.eo SHA-256 tree pin", NULL, pin_err);
                        if (stats_out) *stats_out = stats;
                        return WKY_CONTRACT_SOLVER_ERROR;
                    } else {
                        cpc_pin_verified = 1;
                    }
                }
                if (pin_ok) {
                    stats.cache_hits++;
                    apply_proved_flags(mod, fn, cand_proved, inst_off, &stats.insns_proved_trap_free);
                    continue;
                }
            }
        }

        stats.cache_misses++;
        char proof_digest[65] = "";
        WkyContractStatus st = verify_func_body(arena, mod, fn, cand_proved, inst_off,
                                                proof_digest, diag_out, err_buf, err_cap);
        if (st != WKY_CONTRACT_OK) {
            /* Fail-closed: clear any flags set on earlier functions in this module too. */
            for (MirFunc *rf = mod->funcs; rf; rf = rf->next)
                for (uint32_t bi = 0; bi < rf->block_count; ++bi)
                    for (uint32_t ii = 0; ii < rf->blocks[bi].inst_count; ++ii)
                        rf->blocks[bi].insts[ii].proof_flags &= ~MIR_INSN_PROVED_TRAP_FREE;
            if (stats_out) *stats_out = stats;
            return st;
        }
        apply_proved_flags(mod, fn, cand_proved, inst_off, &stats.insns_proved_trap_free);
        if (use_cache && key_hex[0]) {
            if (vc_cache_save(cache_dir, key_hex, mod, fn, total_insts, cand_proved, proof_digest))
                stats.cache_writes++;
        }
    }

    if (!mod->draft_mode) mod->contracts_verified = 1;
    if (stats_out) *stats_out = stats;
    return WKY_CONTRACT_OK;
}

WkyContractStatus wky_verify_module_contracts(Arena *arena,
                                              MirModule *mod,
                                              int verify_all_contracted,
                                              char *err_buf, size_t err_cap) {
    return wky_verify_module_contracts_ex(arena, mod, verify_all_contracted,
                                          NULL, NULL, NULL, err_buf, err_cap);
}
