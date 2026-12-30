#include "mir_verify_internal.h"
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int valid;
    int rank;
    int64_t dims[8];
    const char *syms[8];
} TensorShape;

static TensorShape shape_from_type(const MirType *t) {
    TensorShape s;
    memset(&s, 0, sizeof(s));
    if (!t || t->kind != MIR_TY_TENSOR || !t->has_tensor_shape || t->shape_tuple_var)
        return s;
    if (t->shape_rank < 0 || t->shape_rank > 8) return s;
    s.valid = 1;
    s.rank = t->shape_rank;
    for (int i = 0; i < s.rank; ++i) {
        s.dims[i] = t->shape_dims[i];
        s.syms[i] = t->shape_syms[i];
    }
    return s;
}

static int dims_compatible(int64_t a, const char *sa, int64_t b, const char *sb) {
    if (a >= 0 && b >= 0) return a == b;
    (void)sa;
    (void)sb;
    return 1;
}

static int shapes_exact_match(const TensorShape *expected, const TensorShape *actual,
                              int *bad_axis, int64_t *exp_d, int64_t *got_d) {
    if (!expected->valid || !actual->valid) return 1;
    if (expected->rank != actual->rank) {
        *bad_axis = -1;
        *exp_d = expected->rank;
        *got_d = actual->rank;
        return 0;
    }
    for (int i = 0; i < expected->rank; ++i) {
        if (!dims_compatible(expected->dims[i], expected->syms[i],
                             actual->dims[i], actual->syms[i])) {
            *bad_axis = i;
            *exp_d = expected->dims[i];
            *got_d = actual->dims[i];
            return 0;
        }
    }
    return 1;
}

static int check_broadcast(const TensorShape *a, const TensorShape *b,
                           TensorShape *out, int *bad_axis, int64_t *ad, int64_t *bd) {
    memset(out, 0, sizeof(*out));
    if (!a->valid || !b->valid) return 1;
    int r = a->rank > b->rank ? a->rank : b->rank;
    if (r > 8) return 1;
    out->valid = 1;
    out->rank = r;
    for (int i = 0; i < r; ++i) {
        int ia = a->rank - 1 - i;
        int ib = b->rank - 1 - i;
        int io = r - 1 - i;
        int64_t da = ia >= 0 ? a->dims[ia] : 1;
        int64_t db = ib >= 0 ? b->dims[ib] : 1;
        const char *sa = ia >= 0 ? a->syms[ia] : NULL;
        const char *sb = ib >= 0 ? b->syms[ib] : NULL;
        if (da == 1) { out->dims[io] = db; out->syms[io] = sb; continue; }
        if (db == 1) { out->dims[io] = da; out->syms[io] = sa; continue; }
        if (da >= 0 && db >= 0 && da != db) {
            *bad_axis = io; *ad = da; *bd = db;
            return 0;
        }
        out->dims[io] = da >= 0 ? da : db;
        out->syms[io] = sa ? sa : sb;
    }
    return 1;
}

static int check_matmul(const TensorShape *a, const TensorShape *b,
                        TensorShape *out, char *msg, size_t msg_cap) {
    memset(out, 0, sizeof(*out));
    if (!a->valid || !b->valid) return 1;
    if (!a->rank || !b->rank) {
        snprintf(msg, msg_cap, "tensor matmul shape mismatch: both operands must have rank at least one");
        return 0;
    }
    if (a->rank == 1 && b->rank == 1) {
        if (a->dims[0] >= 0 && b->dims[0] >= 0 && a->dims[0] != b->dims[0]) {
            snprintf(msg, msg_cap,
                     "tensor matmul shape mismatch: [%lld] @ [%lld] (inner dim %lld != %lld)",
                     (long long)a->dims[0], (long long)b->dims[0],
                     (long long)a->dims[0], (long long)b->dims[0]);
            return 0;
        }
        out->valid = 1;
        out->rank = 0;
        return 1;
    }
    int a1 = (a->rank == 1), b1 = (b->rank == 1);
    int64_t ak = a->dims[a->rank - 1];
    int64_t bk = b1 ? b->dims[0] : b->dims[b->rank - 2];
    if (ak >= 0 && bk >= 0 && ak != bk) {
        snprintf(msg, msg_cap,
                 "tensor matmul shape mismatch: inner dimensions %lld and %lld do not match",
                 (long long)ak, (long long)bk);
        return 0;
    }
    int ab = a1 ? 0 : a->rank - 2;
    int bb = b1 ? 0 : b->rank - 2;
    int ob = ab > bb ? ab : bb;
    int orank = ob + (a1 ? 0 : 1) + (b1 ? 0 : 1);
    if (orank > 8) return 1;
    for (int i = 0; i < ob; ++i) {
        int ia = ab - 1 - i, ib = bb - 1 - i, io = ob - 1 - i;
        int64_t da = ia >= 0 ? a->dims[ia] : 1;
        int64_t db = ib >= 0 ? b->dims[ib] : 1;
        if (da >= 0 && db >= 0 && da != 1 && db != 1 && da != db) {
            snprintf(msg, msg_cap,
                     "tensor matmul batch dimension mismatch at axis %d: %lld vs %lld",
                     io, (long long)da, (long long)db);
            return 0;
        }
        out->dims[io] = (da == 1) ? db : (db == 1 ? da : (da >= 0 ? da : db));
        out->syms[io] = (ia >= 0 && a->syms[ia]) ? a->syms[ia] : (ib >= 0 ? b->syms[ib] : NULL);
    }
    int pos = ob;
    if (!a1) { out->dims[pos] = a->dims[a->rank - 2]; out->syms[pos] = a->syms[a->rank - 2]; pos++; }
    if (!b1) { out->dims[pos] = b->dims[b->rank - 1]; out->syms[pos] = b->syms[b->rank - 1]; pos++; }
    out->rank = pos;
    out->valid = 1;
    return 1;
}

typedef struct {
    char name[64];
    int64_t size;
} EinAxisBind;

typedef struct {
    char subs[8][64];
    int sub_count;
    int is_merged;
} EinAxis;

static int parse_ein_side(const char *spec, EinAxis axes[8], int *axis_count, char *err, size_t err_cap) {
    *axis_count = 0;
    if (!spec) return 0;
    const char *p = spec;
    while (*p) {
        while (*p == ' ' || *p == '\t' || *p == ',') p++;
        if (!*p) break;
        if (*axis_count >= 8) {
            if (err && err_cap) snprintf(err, err_cap, "ein specification exceeds 8 axes");
            return 0;
        }
        EinAxis *ax = &axes[*axis_count];
        memset(ax, 0, sizeof(*ax));
        if (*p == '(') {
            ax->is_merged = 1;
            p++;
            while (*p && *p != ')') {
                while (*p == ' ' || *p == '\t' || *p == ',') p++;
                if (*p == ')') break;
                const char *ns = p;
                while (*p && (isalnum((unsigned char)*p) || *p == '_')) p++;
                size_t nl = (size_t)(p - ns);
                if (nl == 0 || nl >= 64 || ax->sub_count >= 8) {
                    if (err && err_cap) snprintf(err, err_cap, "ein axis name invalid or exceeds 63 characters");
                    return 0;
                }
                memcpy(ax->subs[ax->sub_count], ns, nl);
                ax->subs[ax->sub_count][nl] = '\0';
                ax->sub_count++;
            }
            if (*p == ')') p++;
        } else {
            const char *ns = p;
            while (*p && (isalnum((unsigned char)*p) || *p == '_')) p++;
            size_t nl = (size_t)(p - ns);
            if (nl == 0 || nl >= 64) {
                if (err && err_cap) snprintf(err, err_cap, "ein axis name invalid or exceeds 63 characters");
                return 0;
            }
            memcpy(ax->subs[0], ns, nl);
            ax->subs[0][nl] = '\0';
            ax->sub_count = 1;
        }
        (*axis_count)++;
    }
    return 1;
}

static int find_bind(EinAxisBind *bs, int n, const char *name) {
    for (int i = 0; i < n; ++i)
        if (!strcmp(bs[i].name, name)) return i;
    return -1;
}

static int verify_ein_call(const char *eq, const TensorShape *sa, const TensorShape *sb,
                           int is_binary, TensorShape *out, char *msg, size_t msg_cap) {
    memset(out, 0, sizeof(*out));
    if (!eq) return 1;
    const char *eqp = strchr(eq, '=');
    if (!eqp) return 1;
    char lhs_s[512], r1_s[512], r2_s[512] = "";
    size_t ll = (size_t)(eqp - eq);
    if (ll >= sizeof(lhs_s)) {
        snprintf(msg, msg_cap, "ein left-hand side exceeds 511 characters");
        return 0;
    }
    memcpy(lhs_s, eq, ll); lhs_s[ll] = '\0';
    const char *rhs = eqp + 1;
    const char *star = is_binary ? strchr(rhs, '*') : NULL;
    if (star) {
        size_t l1 = (size_t)(star - rhs);
        if (l1 >= sizeof(r1_s) || strlen(star + 1) >= sizeof(r2_s)) {
            snprintf(msg, msg_cap, "ein right-hand side exceeds 511 characters");
            return 0;
        }
        memcpy(r1_s, rhs, l1); r1_s[l1] = '\0';
        memcpy(r2_s, star + 1, strlen(star + 1) + 1u);
    } else {
        if (strlen(rhs) >= sizeof(r1_s)) {
            snprintf(msg, msg_cap, "ein right-hand side exceeds 511 characters");
            return 0;
        }
        memcpy(r1_s, rhs, strlen(rhs) + 1u);
    }
    EinAxis la[8], ra1[8], ra2[8];
    int lc = 0, rc1 = 0, rc2 = 0;
    if (!parse_ein_side(lhs_s, la, &lc, msg, msg_cap) ||
        !parse_ein_side(r1_s, ra1, &rc1, msg, msg_cap)) return 0;
    if (is_binary && !parse_ein_side(r2_s, ra2, &rc2, msg, msg_cap)) return 0;

    if (sa && sa->valid && sa->rank != rc1) {
        snprintf(msg, msg_cap, "ein rank mismatch on first operand: spec has %d axes, tensor has %d",
                 rc1, sa->rank);
        return 0;
    }
    if (is_binary && sb && sb->valid && sb->rank != rc2) {
        snprintf(msg, msg_cap, "ein rank mismatch on second operand: spec has %d axes, tensor has %d",
                 rc2, sb->rank);
        return 0;
    }

    EinAxisBind binds[32];
    int bc = 0;
    for (int i = 0; i < rc1; ++i) {
        if (!ra1[i].is_merged) {
            int64_t dim = (sa && sa->valid) ? sa->dims[i] : -1;
            int idx = find_bind(binds, bc, ra1[i].subs[0]);
            if (idx < 0 && bc < 32) {
                memcpy(binds[bc].name, ra1[i].subs[0], sizeof(binds[bc].name));
                binds[bc].size = dim;
                bc++;
            } else if (idx >= 0) {
                if (binds[idx].size >= 0 && dim >= 0 && binds[idx].size != dim) {
                    snprintf(msg, msg_cap, "ein axis '%.63s' size mismatch: %lld vs %lld",
                             ra1[i].subs[0], (long long)binds[idx].size, (long long)dim);
                    return 0;
                }
                if (binds[idx].size < 0) binds[idx].size = dim;
            }
        } else {
            for (int k = 0; k < ra1[i].sub_count; ++k) {
                if (find_bind(binds, bc, ra1[i].subs[k]) < 0 && bc < 32) {
                    memcpy(binds[bc].name, ra1[i].subs[k], sizeof(binds[bc].name));
                    binds[bc].size = -1;
                    bc++;
                }
            }
        }
    }
    if (is_binary) {
        for (int i = 0; i < rc2; ++i) {
            if (!ra2[i].is_merged) {
                int64_t dim = (sb && sb->valid) ? sb->dims[i] : -1;
                int idx = find_bind(binds, bc, ra2[i].subs[0]);
                if (idx < 0 && bc < 32) {
                    memcpy(binds[bc].name, ra2[i].subs[0], sizeof(binds[bc].name));
                    binds[bc].size = dim;
                    bc++;
                } else if (idx >= 0) {
                    if (binds[idx].size >= 0 && dim >= 0 && binds[idx].size != dim) {
                        snprintf(msg, msg_cap, "ein axis '%.63s' size mismatch: %lld vs %lld",
                                 ra2[i].subs[0], (long long)binds[idx].size, (long long)dim);
                        return 0;
                    }
                    if (binds[idx].size < 0) binds[idx].size = dim;
                }
            } else {
                for (int k = 0; k < ra2[i].sub_count; ++k) {
                    if (find_bind(binds, bc, ra2[i].subs[k]) < 0 && bc < 32) {
                        memcpy(binds[bc].name, ra2[i].subs[k], sizeof(binds[bc].name));
                        binds[bc].size = -1;
                        bc++;
                    }
                }
            }
        }
    }

    out->valid = 1;
    out->rank = lc;
    for (int i = 0; i < lc; ++i) {
        int64_t prod = 1;
        int all_known = 1;
        for (int k = 0; k < la[i].sub_count; ++k) {
            int idx = find_bind(binds, bc, la[i].subs[k]);
            if (idx < 0) {
                snprintf(msg, msg_cap, "ein output axis '%s' does not appear on the right-hand side",
                         la[i].subs[k]);
                return 0;
            }
            if (binds[idx].size >= 0) prod *= binds[idx].size;
            else all_known = 0;
        }
        out->dims[i] = all_known ? prod : -1;
        out->syms[i] = NULL;
    }
    return 1;
}

typedef struct {
    const char *name;
    int64_t size;
} CallShapeBinding;

static int verify_call_tensor_shapes(const MirModule *m, const MirFunc *fn, const MirInst *in,
                                     const TensorShape *shapes, MirDiagList *diags) {
    const MirFunc *callee = in->tensor_signature ? in->tensor_signature : mir_find_func(m, in->callee_name);
    if (!callee || callee->is_extern || callee->param_count != in->arg_count) return 1;
    CallShapeBinding *bindings = NULL;
    size_t binding_count = 0;
    int ok = 1;
    for (uint32_t i = 0; i < in->arg_count; ++i) {
        if (callee->params[i].mode == MIR_MODE_OUT) continue;
        TensorShape expected = shape_from_type(callee->params[i].type);
        if (!expected.valid) continue;
        const MirPath *path = &in->args[i].path;
        if (path->root_local >= fn->local_count) continue;
        TensorShape actual = path->proj_count
            ? shape_from_type(mir_resolve_path_type(m, fn, path)) : shapes[path->root_local];
        if (!actual.valid) continue;
        int axis;
        int64_t need, got;
        char msg[256];
        if (!shapes_exact_match(&expected, &actual, &axis, &need, &got)) {
            if (axis < 0)
                snprintf(msg, sizeof(msg), "tensor argument rank mismatch calling '%s' for '%s': expected %lld, got %lld",
                         callee->name, callee->params[i].name, (long long)need, (long long)got);
            else
                snprintf(msg, sizeof(msg), "tensor argument shape mismatch calling '%s' for '%s' at axis %d: expected %lld, got %lld",
                         callee->name, callee->params[i].name, axis, (long long)need, (long long)got);
            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name, msg, NULL);
            ok = 0;
            continue;
        }
        for (axis = 0; axis < expected.rank; ++axis) {
            const char *sym = expected.syms[axis];
            got = actual.dims[axis];
            if (!sym || got < 0) continue;
            if (!bindings) {
                bindings = calloc((size_t)in->arg_count * 8, sizeof(*bindings));
                if (!bindings) {
                    mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name,
                                 "out of memory checking tensor argument shapes", NULL);
                    return 0;
                }
            }
            size_t j = 0;
            while (j < binding_count && strcmp(bindings[j].name, sym)) ++j;
            if (j == binding_count) {
                bindings[binding_count++] = (CallShapeBinding){sym, got};
            } else if (bindings[j].size != got) {
                snprintf(msg, sizeof(msg), "tensor argument shape mismatch calling '%s': dimension '%s' is %lld and %lld",
                         callee->name, sym, (long long)bindings[j].size, (long long)got);
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name, msg, NULL);
                ok = 0;
            }
        }
    }
    free(bindings);
    return ok;
}

static int call_arg_changes_tensor(const MirFunc *fn, const MirCallArg *arg) {
    uint32_t local = arg->path.root_local;
    return (arg->mode == MIR_MODE_MUT || arg->mode == MIR_MODE_OUT) &&
           local < fn->local_count && !arg->path.proj_count &&
           fn->locals[local].type && fn->locals[local].type->kind == MIR_TY_TENSOR;
}

static void find_reassigned_tensors(const MirFunc *fn, unsigned char *reassigned) {
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *block = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < block->inst_count; ++ii) {
            const MirInst *in = &block->insts[ii];
            uint32_t loc = in->dst_path.root_local;
            if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) && in->has_dst_path &&
                !in->dst_path.proj_count && loc < fn->local_count &&
                fn->locals[loc].type && fn->locals[loc].type->kind == MIR_TY_TENSOR)
                reassigned[loc] = 1;
            if (in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT || in->op == MIR_OP_BOX_LAMBDA_CALL)
                for (uint32_t ai = 0; ai < in->arg_count; ++ai)
                    if (call_arg_changes_tensor(fn, &in->args[ai]))
                        reassigned[in->args[ai].path.root_local] = 1;
        }
    }
}

static int verify_func_tensors(const MirModule *m, const MirFunc *fn, MirDiagList *diags) {
    if (!fn || fn->is_extern || !fn->local_count || !fn->block_count) return 1;
    int has_tensor = (fn->ret_type && fn->ret_type->kind == MIR_TY_TENSOR);
    for (uint32_t i = 0; i < fn->local_count && !has_tensor; ++i)
        if (fn->locals[i].type && fn->locals[i].type->kind == MIR_TY_TENSOR)
            has_tensor = 1;
    if (!has_tensor) return 1;

    int ok = 1;
    TensorShape *shapes = calloc(fn->local_count, sizeof(*shapes));
    const char **str_consts = calloc(fn->local_count, sizeof(*str_consts));
    unsigned char *reassigned = calloc(fn->local_count, 1);
    if (!shapes || !str_consts || !reassigned) {
        free(shapes);
        free(str_consts);
        free(reassigned);
        mir_diag_add(diags, MIR_ERR_STRUCTURAL, fn->line, fn->name, "out of memory checking tensor shapes", NULL);
        return 0;
    }
    find_reassigned_tensors(fn, reassigned);

    for (uint32_t i = 0; i < fn->local_count; ++i)
        shapes[i] = shape_from_type(fn->locals[i].type);

    TensorShape ret_exp = shape_from_type(fn->ret_type);
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        // A reassigned tensor may have arrived along any predecessor.
        // Keep only shape facts established in this block for such locals.
        if (bi != 0)
            for (uint32_t i = 0; i < fn->local_count; ++i)
                if (reassigned[i]) shapes[i].valid = 0;
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op == MIR_OP_CONST_STR && in->dst_local < fn->local_count) {
                str_consts[in->dst_local] = in->str_imm;
                continue;
            }
            if ((in->op == MIR_OP_COPY || in->op == MIR_OP_LOAD || in->op == MIR_OP_MOVE) &&
                in->dst_local < fn->local_count && in->has_src_path && in->src_path.proj_count == 0 &&
                in->src_path.root_local < fn->local_count) {
                TensorShape src_s = shapes[in->src_path.root_local];
                TensorShape dst_ann = shape_from_type(fn->locals[in->dst_local].type);
                int bad_ax = 0; int64_t ed = 0, gd = 0;
                if (dst_ann.valid && src_s.valid && !shapes_exact_match(&dst_ann, &src_s, &bad_ax, &ed, &gd)) {
                    char msg[256];
                    if (bad_ax < 0)
                        snprintf(msg, sizeof(msg), "tensor rank mismatch for '%s': expected rank %lld, got rank %lld",
                                 fn->locals[in->dst_local].name, (long long)ed, (long long)gd);
                    else
                        snprintf(msg, sizeof(msg), "tensor shape mismatch for '%s' at axis %d: expected %lld, got %lld",
                                 fn->locals[in->dst_local].name, bad_ax, (long long)ed, (long long)gd);
                    mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name, msg, NULL);
                    ok = 0;
                } else {
                    shapes[in->dst_local] = src_s;
                }
                continue;
            }
            if (in->op == MIR_OP_STORE && in->has_dst_path && in->dst_path.proj_count == 0 &&
                in->dst_path.root_local < fn->local_count && in->has_src_path &&
                in->src_path.proj_count == 0 && in->src_path.root_local < fn->local_count) {
                TensorShape src_s = shapes[in->src_path.root_local];
                TensorShape dst_ann = shape_from_type(fn->locals[in->dst_path.root_local].type);
                int bad_ax = 0; int64_t ed = 0, gd = 0;
                if (dst_ann.valid && src_s.valid && !shapes_exact_match(&dst_ann, &src_s, &bad_ax, &ed, &gd)) {
                    char msg[256];
                    if (bad_ax < 0)
                        snprintf(msg, sizeof(msg), "tensor rank mismatch assigning '%s': expected rank %lld, got rank %lld",
                                 fn->locals[in->dst_path.root_local].name, (long long)ed, (long long)gd);
                    else
                        snprintf(msg, sizeof(msg), "tensor shape mismatch assigning '%s' at axis %d: expected %lld, got %lld",
                                 fn->locals[in->dst_path.root_local].name, bad_ax, (long long)ed, (long long)gd);
                    mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name, msg, NULL);
                    ok = 0;
                } else {
                    shapes[in->dst_path.root_local] = src_s;
                }
                continue;
            }
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const char *cn = in->callee_name;
                if (!verify_call_tensor_shapes(m, fn, in, shapes, diags)) ok = 0;
                if ((!strcmp(cn, "wky_tensor_matmul") && in->arg_count == 2) ||
                    (!strcmp(cn, "wky_tensor_matmul_at") && in->arg_count == 3)) {
                    TensorShape out; char msg[256] = "";
                    const TensorShape *sa = &shapes[in->args[0].path.root_local];
                    const TensorShape *sb = &shapes[in->args[1].path.root_local];
                    if (!check_matmul(sa, sb, &out, msg, sizeof(msg))) {
                        mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name, msg, NULL);
                        ok = 0;
                    } else if (in->dst_local < fn->local_count && out.valid) {
                        shapes[in->dst_local] = out;
                    }
                } else if ((!strcmp(cn, "wky_tensor_add") || !strcmp(cn, "wky_tensor_sub") ||
                            !strcmp(cn, "wky_tensor_mul") || !strcmp(cn, "wky_tensor_div")) &&
                           in->arg_count == 2) {
                    TensorShape out; int bad_ax = 0; int64_t ad = 0, bd = 0;
                    const TensorShape *sa = &shapes[in->args[0].path.root_local];
                    const TensorShape *sb = &shapes[in->args[1].path.root_local];
                    if (!check_broadcast(sa, sb, &out, &bad_ax, &ad, &bd)) {
                        char msg[256];
                        snprintf(msg, sizeof(msg),
                                 "tensor broadcast shape mismatch at axis %d: %lld vs %lld",
                                 bad_ax, (long long)ad, (long long)bd);
                        mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name, msg, NULL);
                        ok = 0;
                    } else if (in->dst_local < fn->local_count && out.valid) {
                        shapes[in->dst_local] = out;
                    }
                } else if ((!strcmp(cn, "wky_tensor_ein1") && in->arg_count >= 2) ||
                           (!strcmp(cn, "wky_tensor_ein2") && in->arg_count >= 3)) {
                    int is_bin = !strcmp(cn, "wky_tensor_ein2");
                    const char *eq = (in->args[0].path.root_local < fn->local_count)
                                         ? str_consts[in->args[0].path.root_local] : NULL;
                    const TensorShape *sa = &shapes[in->args[1].path.root_local];
                    const TensorShape *sb = is_bin ? &shapes[in->args[2].path.root_local] : NULL;
                    TensorShape out; char msg[256] = "";
                    if (!verify_ein_call(eq, sa, sb, is_bin, &out, msg, sizeof(msg))) {
                        mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name, msg, NULL);
                        ok = 0;
                    } else if (in->dst_local < fn->local_count && out.valid) {
                        shapes[in->dst_local] = out;
                    }
                } else if (in->dst_local < fn->local_count && in->arg_count >= 1 &&
                           (!strncmp(cn, "wky_f_relu", 10) || !strncmp(cn, "wky_f_gelu", 10) ||
                            !strncmp(cn, "wky_f_silu", 10) || !strncmp(cn, "wky_f_sigmoid", 13) ||
                            !strncmp(cn, "wky_f_softplus", 14) || !strncmp(cn, "wky_f_tanh", 10) ||
                            !strncmp(cn, "wky_f_softmax", 13) || !strncmp(cn, "wky_f_log_softmax", 17) ||
                            !strcmp(cn, "wky_tensor_neg") || !strcmp(cn, "wky_tensor_sqrt") ||
                            !strcmp(cn, "wky_tensor_exp") || !strcmp(cn, "wky_tensor_log") ||
                            !strcmp(cn, "wky_tensor_abs") || !strcmp(cn, "wky_tensor_sin") ||
                            !strcmp(cn, "wky_tensor_cos") || !strcmp(cn, "wky_tensor_tanh") ||
                            !strcmp(cn, "wky_tensor_clone") || !strcmp(cn, "wky_tensor_detach") ||
                            !strcmp(cn, "wky_tensor_to") || !strcmp(cn, "wky_tensor_add_scalar") ||
                            !strcmp(cn, "wky_tensor_sub_scalar") || !strcmp(cn, "wky_tensor_rsub_scalar") ||
                            !strcmp(cn, "wky_tensor_mul_scalar") || !strcmp(cn, "wky_tensor_div_scalar") ||
                            !strcmp(cn, "wky_tensor_rdiv_scalar") || !strcmp(cn, "wky_tensor_apply_kernel1_f32") ||
                            !strcmp(cn, "wky_tensor_apply_kernel1_f64"))) {
                    uint32_t sidx = (!strcmp(cn, "wky_tensor_rsub_scalar") || !strcmp(cn, "wky_tensor_rdiv_scalar")) ? 1u : 0u;
                    if (sidx < in->arg_count && shapes[in->args[sidx].path.root_local].valid)
                        shapes[in->dst_local] = shapes[in->args[sidx].path.root_local];
                }
            }
            if (in->op == MIR_OP_CALL || in->op == MIR_OP_CALL_INDIRECT || in->op == MIR_OP_BOX_LAMBDA_CALL)
                for (uint32_t ai = 0; ai < in->arg_count; ++ai)
                    if (call_arg_changes_tensor(fn, &in->args[ai]))
                        shapes[in->args[ai].path.root_local].valid = 0;
        }
        if (blk->term.kind == MIR_TERM_RET && blk->term.has_ret_path &&
            blk->term.ret_path.proj_count == 0 && blk->term.ret_path.root_local < fn->local_count &&
            ret_exp.valid) {
            TensorShape got = shapes[blk->term.ret_path.root_local];
            int bad_ax = 0; int64_t ed = 0, gd = 0;
            if (got.valid && !shapes_exact_match(&ret_exp, &got, &bad_ax, &ed, &gd)) {
                char msg[256];
                if (bad_ax < 0)
                    snprintf(msg, sizeof(msg), "return tensor rank mismatch: expected rank %lld, got rank %lld",
                             (long long)ed, (long long)gd);
                else
                    snprintf(msg, sizeof(msg), "return tensor shape mismatch at axis %d: expected %lld, got %lld",
                             bad_ax, (long long)ed, (long long)gd);
                mir_diag_add(diags, MIR_ERR_STRUCTURAL, blk->term.line, fn->name, msg, NULL);
                ok = 0;
            }
        }
    }
    free(shapes);
    free(str_consts);
    free(reassigned);
    return ok;
}

int mir_verify_tensor_shapes(MirModule *m, MirDiagList *diags) {
    if (!m || !m->uses_torch) return 1;
    int ok = 1;
    for (MirFunc *fn = m->funcs; fn; fn = fn->next) {
        if (!verify_func_tensors(m, fn, diags)) ok = 0;
    }
    return ok;
}
