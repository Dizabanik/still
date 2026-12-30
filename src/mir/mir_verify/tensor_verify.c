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

typedef struct SubmodDictEntry {
    const char *key;
    struct SubmodSpec *spec;
} SubmodDictEntry;

typedef struct SubmodSpec {
    int kind; /* 0=none, 1=linear, 2=embedding, 3=preserve, 4=conv, 5=user_fwd, 6=seq, 7=dict */
    int64_t in_dim;
    int64_t out_dim;
    int spatial_rank;
    int64_t kernel;
    int64_t stride;
    int64_t pad;
    int64_t dil;
    const MirFunc *user_fwd;
    struct SubmodSpec *seq_steps;
    size_t seq_len;
    SubmodDictEntry *dict_entries;
    size_t dict_len;
} SubmodSpec;

typedef struct ModelSubmodEntry {
    const char *model_name;
    const char *field_name;
    int may_be_overridden;
    int ambiguous;
    SubmodSpec spec;
} ModelSubmodEntry;

typedef struct ModelBaseEntry {
    const char *model_name;
    const char *base_name;
} ModelBaseEntry;

typedef struct {
    ModelSubmodEntry *items;
    size_t count;
    size_t cap;
    ModelBaseEntry *bases;
    size_t base_count;
    size_t base_cap;
    SubmodSpec **owned_seqs;
    size_t owned_seq_count;
    size_t owned_seq_cap;
    SubmodDictEntry **owned_dicts;
    size_t owned_dict_count;
    size_t owned_dict_cap;
} SubmodRegistry;

static void submod_registry_free(SubmodRegistry *reg) {
    if (!reg) return;
    for (size_t i = 0; i < reg->owned_seq_count; ++i)
        free(reg->owned_seqs[i]);
    free(reg->owned_seqs);
    for (size_t i = 0; i < reg->owned_dict_count; ++i)
        free(reg->owned_dicts[i]);
    free(reg->owned_dicts);
    free(reg->items);
    free(reg->bases);
    memset(reg, 0, sizeof(*reg));
}

static SubmodSpec *submod_alloc_seq(SubmodRegistry *reg, const SubmodSpec *steps, size_t len) {
    if (!len) return NULL;
    if (reg->owned_seq_count == reg->owned_seq_cap) {
        size_t ncap = reg->owned_seq_cap ? reg->owned_seq_cap * 2 : 16;
        SubmodSpec **np = realloc(reg->owned_seqs, ncap * sizeof(*np));
        if (!np) return NULL;
        reg->owned_seqs = np;
        reg->owned_seq_cap = ncap;
    }
    SubmodSpec *copy = calloc(len, sizeof(*copy));
    if (!copy) return NULL;
    memcpy(copy, steps, len * sizeof(*copy));
    reg->owned_seqs[reg->owned_seq_count++] = copy;
    return copy;
}

static SubmodDictEntry *submod_alloc_dict(SubmodRegistry *reg, const char *const *keys,
                                          const SubmodSpec *specs, size_t len) {
    if (!len) return NULL;
    SubmodSpec *copies = submod_alloc_seq(reg, specs, len);
    if (!copies) return NULL;
    if (reg->owned_dict_count == reg->owned_dict_cap) {
        size_t ncap = reg->owned_dict_cap ? reg->owned_dict_cap * 2 : 16;
        SubmodDictEntry **np = realloc(reg->owned_dicts, ncap * sizeof(*np));
        if (!np) return NULL;
        reg->owned_dicts = np;
        reg->owned_dict_cap = ncap;
    }
    SubmodDictEntry *entries = calloc(len, sizeof(*entries));
    if (!entries) return NULL;
    for (size_t i = 0; i < len; ++i)
        entries[i] = (SubmodDictEntry){ .key = keys[i], .spec = &copies[i] };
    reg->owned_dicts[reg->owned_dict_count++] = entries;
    return entries;
}

static ModelSubmodEntry *submod_find(SubmodRegistry *reg, const char *model_name, const char *field_name) {
    if (!reg || !model_name || !field_name) return NULL;
    for (size_t i = 0; i < reg->count; ++i) {
        if (!strcmp(reg->items[i].model_name, model_name) &&
            !strcmp(reg->items[i].field_name, field_name))
            return &reg->items[i];
    }
    return NULL;
}

static ModelSubmodEntry *submod_upsert(SubmodRegistry *reg, const char *model_name, const char *field_name) {
    ModelSubmodEntry *ex = submod_find(reg, model_name, field_name);
    if (ex) return ex;
    if (reg->count == reg->cap) {
        size_t ncap = reg->cap ? reg->cap * 2 : 32;
        ModelSubmodEntry *np = realloc(reg->items, ncap * sizeof(*np));
        if (!np) return NULL;
        reg->items = np;
        reg->cap = ncap;
    }
    ex = &reg->items[reg->count++];
    memset(ex, 0, sizeof(*ex));
    ex->model_name = model_name;
    ex->field_name = field_name;
    return ex;
}

static const char *submod_find_base(const SubmodRegistry *reg, const char *model_name) {
    if (!reg || !model_name) return NULL;
    for (size_t i = 0; i < reg->base_count; ++i) {
        if (!strcmp(reg->bases[i].model_name, model_name))
            return reg->bases[i].base_name;
    }
    return NULL;
}

static void submod_set_base(SubmodRegistry *reg, const char *model_name, const char *base_name) {
    if (!reg || !model_name || !base_name || !strcmp(model_name, base_name)) return;
    if (submod_find_base(reg, model_name)) return;
    if (reg->base_count == reg->base_cap) {
        size_t ncap = reg->base_cap ? reg->base_cap * 2 : 16;
        ModelBaseEntry *np = realloc(reg->bases, ncap * sizeof(*np));
        if (!np) return;
        reg->bases = np;
        reg->base_cap = ncap;
    }
    reg->bases[reg->base_count++] = (ModelBaseEntry){ model_name, base_name };
}

static int fn_is_model_ctor(const MirFunc *fn, char *model_out, size_t cap) {
    if (!fn || fn->is_extern || !fn->name || !fn->ret_type ||
        fn->ret_type->kind != MIR_TY_NN_MODULE || !fn->ret_type->name)
        return 0;
    size_t ml = strlen(fn->ret_type->name);
    if (ml + 5 >= cap) return 0;
    if (strncmp(fn->name, fn->ret_type->name, ml) != 0 || strcmp(fn->name + ml, "__new") != 0)
        return 0;
    memcpy(model_out, fn->ret_type->name, ml + 1);
    return 1;
}

static int is_preserve_nn_ctor(const char *cn) {
    static const char *const kPreserve[] = {
        "wky_nn_relu", "wky_nn_gelu", "wky_nn_silu", "wky_nn_tanh", "wky_nn_sigmoid",
        "wky_nn_mish", "wky_nn_selu", "wky_nn_elu", "wky_nn_celu", "wky_nn_leaky_relu",
        "wky_nn_hardtanh", "wky_nn_hardswish", "wky_nn_hardsigmoid", "wky_nn_softplus",
        "wky_nn_softsign", "wky_nn_log_sigmoid", "wky_nn_relu6", "wky_nn_softmax",
        "wky_nn_log_softmax", "wky_nn_dropout", "wky_nn_dropout1d", "wky_nn_dropout2d",
        "wky_nn_dropout3d", "wky_nn_alpha_dropout", "wky_nn_identity",
        "wky_nn_layernorm", "wky_nn_rmsnorm", "wky_nn_groupnorm",
        "wky_nn_batchnorm1d", "wky_nn_batchnorm2d", "wky_nn_batchnorm3d",
        "wky_nn_instancenorm1d", "wky_nn_instancenorm2d", "wky_nn_instancenorm3d",
        NULL
    };
    for (int i = 0; kPreserve[i]; ++i)
        if (!strcmp(cn, kPreserve[i])) return 1;
    return 0;
}

static int apply_submod_shape(const SubmodSpec *spec, const char *field_name,
                              const TensorShape *in_s, TensorShape *out_s,
                              char *msg, size_t msg_cap) {
    memset(out_s, 0, sizeof(*out_s));
    if (!spec || !spec->kind || !in_s || !in_s->valid) return 1;
    const char *label = field_name ? field_name : "submodule";
    switch (spec->kind) {
    case 1: /* nn.Linear */
        if (in_s->rank < 1) {
            snprintf(msg, msg_cap, "tensor rank mismatch calling Linear submodule '%s': expected rank >= 1, got 0", label);
            return 0;
        }
        if (spec->in_dim >= 0 && in_s->dims[in_s->rank - 1] >= 0 &&
            in_s->dims[in_s->rank - 1] != spec->in_dim) {
            snprintf(msg, msg_cap,
                     "tensor shape mismatch calling Linear submodule '%s' at axis %d: expected %lld, got %lld",
                     label, in_s->rank - 1, (long long)spec->in_dim, (long long)in_s->dims[in_s->rank - 1]);
            return 0;
        }
        *out_s = *in_s;
        out_s->dims[out_s->rank - 1] = spec->out_dim >= 0 ? spec->out_dim : -1;
        out_s->syms[out_s->rank - 1] = NULL;
        return 1;
    case 2: /* nn.Embedding */
        if (in_s->rank < 8) {
            *out_s = *in_s;
            out_s->dims[out_s->rank] = spec->out_dim >= 0 ? spec->out_dim : -1;
            out_s->syms[out_s->rank] = NULL;
            out_s->rank++;
        }
        return 1;
    case 3: /* shape-preserving layer */
        *out_s = *in_s;
        return 1;
    case 4: { /* nn.Conv1d/2d/3d */
        int exp_rank = spec->spatial_rank + 2;
        if (in_s->rank != exp_rank) {
            snprintf(msg, msg_cap,
                     "tensor rank mismatch calling Conv%dd submodule '%s': expected rank %d, got rank %d",
                     spec->spatial_rank, label, exp_rank, in_s->rank);
            return 0;
        }
        if (spec->in_dim >= 0 && in_s->dims[1] >= 0 && in_s->dims[1] != spec->in_dim) {
            snprintf(msg, msg_cap,
                     "tensor shape mismatch calling Conv%dd submodule '%s' at channel axis 1: expected %lld, got %lld",
                     spec->spatial_rank, label, (long long)spec->in_dim, (long long)in_s->dims[1]);
            return 0;
        }
        *out_s = *in_s;
        out_s->dims[1] = spec->out_dim >= 0 ? spec->out_dim : -1;
        out_s->syms[1] = NULL;
        for (int s = 0; s < spec->spatial_rank; ++s) {
            int ax = 2 + s;
            int64_t l = in_s->dims[ax];
            if (l >= 0 && spec->kernel > 0 && spec->stride > 0 && spec->pad >= 0 && spec->dil > 0) {
                int64_t num = l + 2 * spec->pad - spec->dil * (spec->kernel - 1) - 1;
                if (num < 0) {
                    snprintf(msg, msg_cap,
                             "tensor shape mismatch calling Conv%dd submodule '%s' at axis %d: input size %lld is smaller than kernel %lld",
                             spec->spatial_rank, label, ax, (long long)l, (long long)spec->kernel);
                    return 0;
                }
                out_s->dims[ax] = num / spec->stride + 1;
            } else {
                out_s->dims[ax] = -1;
            }
            out_s->syms[ax] = NULL;
        }
        return 1;
    }
    case 5: { /* user model forward */
        const MirFunc *fwd = spec->user_fwd;
        if (!fwd || fwd->param_count != 2) return 1;
        TensorShape exp_in = shape_from_type(fwd->params[1].type);
        int bad_ax = 0; int64_t ed = 0, gd = 0;
        if (exp_in.valid && !shapes_exact_match(&exp_in, in_s, &bad_ax, &ed, &gd)) {
            if (bad_ax < 0)
                snprintf(msg, msg_cap, "tensor rank mismatch calling submodule '%s': expected rank %lld, got rank %lld",
                         label, (long long)ed, (long long)gd);
            else
                snprintf(msg, msg_cap, "tensor shape mismatch calling submodule '%s' at axis %d: expected %lld, got %lld",
                         label, bad_ax, (long long)ed, (long long)gd);
            return 0;
        }
        TensorShape exp_out = shape_from_type(fwd->ret_type);
        if (exp_out.valid) {
            *out_s = exp_out;
            for (int i = 0; i < out_s->rank; ++i) {
                if (out_s->dims[i] < 0 && out_s->syms[i] && exp_in.valid) {
                    for (int j = 0; j < exp_in.rank; ++j) {
                        if (exp_in.syms[j] && !strcmp(out_s->syms[i], exp_in.syms[j]) && in_s->dims[j] >= 0) {
                            out_s->dims[i] = in_s->dims[j];
                            break;
                        }
                    }
                }
                out_s->syms[i] = NULL;
            }
        }
        return 1;
    }
    case 6: { /* sequential list of submodules */
        TensorShape cur = *in_s;
        for (size_t i = 0; i < spec->seq_len; ++i) {
            if (!cur.valid) return 1;
            TensorShape next;
            if (!apply_submod_shape(&spec->seq_steps[i], label, &cur, &next, msg, msg_cap))
                return 0;
            cur = next;
        }
        *out_s = cur;
        return 1;
    }
    default:
        return 1;
    }
}

static void build_submod_registry(const MirModule *m, SubmodRegistry *reg) {
    memset(reg, 0, sizeof(*reg));
    if (!m) return;
    /* Pass 1: discover model inheritance edges (`D__new` calls `B__new`). */
    for (const MirFunc *fn = m->funcs; fn; fn = fn->next) {
        char mname[256];
        if (!fn_is_model_ctor(fn, mname, sizeof(mname)) || !fn->block_count) continue;
        const MirBlock *entry = &fn->blocks[0];
        for (uint32_t ii = 0; ii < entry->inst_count; ++ii) {
            const MirInst *in = &entry->insts[ii];
            if (in->op == MIR_OP_CALL && in->callee_name) {
                const MirFunc *ce = mir_find_func(m, in->callee_name);
                char bname[256];
                if (ce && fn_is_model_ctor(ce, bname, sizeof(bname)) && strcmp(bname, mname)) {
                    submod_set_base(reg, fn->ret_type->name, ce->ret_type->name);
                    break;
                }
            }
        }
    }
    /* Pass 2: collect overridden fields and mark them along ancestor chains. */
    for (const MirFunc *fn = m->funcs; fn; fn = fn->next) {
        char mname[256];
        if (!fn_is_model_ctor(fn, mname, sizeof(mname)) || !fn->block_count) continue;
        const char **strs = calloc(fn->local_count ? fn->local_count : 1, sizeof(*strs));
        if (!strs) return;
        for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
            const MirBlock *blk = &fn->blocks[bi];
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                if (in->op == MIR_OP_CONST_STR && in->dst_local < fn->local_count) {
                    strs[in->dst_local] = in->str_imm;
                } else if (in->op == MIR_OP_CALL && in->callee_name &&
                           !strcmp(in->callee_name, "wky_module_mark_overridden") &&
                           in->arg_count >= 2 && in->args[1].path.root_local < fn->local_count) {
                    const char *fld = strs[in->args[1].path.root_local];
                    if (!fld) continue;
                    const char *cur = fn->ret_type->name;
                    for (int depth = 0; cur && depth < 32; ++depth) {
                        ModelSubmodEntry *e = submod_upsert(reg, cur, fld);
                        if (e) e->may_be_overridden = 1;
                        cur = submod_find_base(reg, cur);
                    }
                }
            }
        }
        free(strs);
    }
    /* Pass 3: extract submodule specs registered inside each `<Model>__new`. */
    for (const MirFunc *fn = m->funcs; fn; fn = fn->next) {
        char mname[256];
        if (!fn_is_model_ctor(fn, mname, sizeof(mname)) || !fn->block_count) continue;
        uint32_t lc = fn->local_count;
        if (!lc) continue;
        unsigned char *has_i = calloc(lc, 1);
        int64_t *val_i = calloc(lc, sizeof(*val_i));
        const char **strs = calloc(lc, sizeof(*strs));
        SubmodSpec *locals = calloc(lc, sizeof(*locals));
        SubmodSpec (*seq_buf)[16] = calloc(lc, sizeof(*seq_buf));
        size_t *seq_cnt = calloc(lc, sizeof(*seq_cnt));
        unsigned char *seq_bad = calloc(lc, 1);
        const char *(*dict_keys)[16] = calloc(lc, sizeof(*dict_keys));
        SubmodSpec (*dict_vals)[16] = calloc(lc, sizeof(*dict_vals));
        size_t *dict_cnt = calloc(lc, sizeof(*dict_cnt));
        unsigned char *dict_bad = calloc(lc, 1);
        if (!has_i || !val_i || !strs || !locals || !seq_buf || !seq_cnt || !seq_bad ||
            !dict_keys || !dict_vals || !dict_cnt || !dict_bad) {
            free(has_i); free(val_i); free(strs); free(locals);
            free(seq_buf); free(seq_cnt); free(seq_bad);
            free(dict_keys); free(dict_vals); free(dict_cnt); free(dict_bad);
            return;
        }
        /* Pre-seed non-overridden fields from direct base model(s) (if already scanned or simple chain). */
        uint32_t self_local = MIR_NO_LOCAL;
        for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
            const MirBlock *blk = &fn->blocks[bi];
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                if (in->op == MIR_OP_CONST_INT && in->dst_local < lc) {
                    has_i[in->dst_local] = 1;
                    val_i[in->dst_local] = in->int_imm;
                } else if (in->op == MIR_OP_CONST_STR && in->dst_local < lc) {
                    strs[in->dst_local] = in->str_imm;
                } else if ((in->op == MIR_OP_COPY || in->op == MIR_OP_LOAD || in->op == MIR_OP_MOVE ||
                            in->op == MIR_OP_CAST) &&
                           in->dst_local < lc && in->has_src_path && !in->src_path.proj_count &&
                           in->src_path.root_local < lc) {
                    has_i[in->dst_local] = has_i[in->src_path.root_local];
                    val_i[in->dst_local] = val_i[in->src_path.root_local];
                    strs[in->dst_local] = strs[in->src_path.root_local];
                    locals[in->dst_local] = locals[in->src_path.root_local];
                } else if (in->op == MIR_OP_CALL && in->callee_name) {
                    const char *cn = in->callee_name;
                    if (!strcmp(cn, "wky_module_new") && in->dst_local < lc) {
                        if (self_local == MIR_NO_LOCAL) self_local = in->dst_local;
                    } else if (!strcmp(cn, "wky_nn_linear") && in->arg_count >= 2 && in->dst_local < lc) {
                        uint32_t a0 = in->args[0].path.root_local;
                        uint32_t a1 = in->args[1].path.root_local;
                        locals[in->dst_local] = (SubmodSpec){
                            .kind = 1,
                            .in_dim = (a0 < lc && has_i[a0] && val_i[a0] >= 0) ? val_i[a0] : -1,
                            .out_dim = (a1 < lc && has_i[a1] && val_i[a1] >= 0) ? val_i[a1] : -1
                        };
                    } else if (!strcmp(cn, "wky_nn_embedding") && in->arg_count >= 2 && in->dst_local < lc) {
                        uint32_t a1 = in->args[1].path.root_local;
                        locals[in->dst_local] = (SubmodSpec){
                            .kind = 2,
                            .in_dim = -1,
                            .out_dim = (a1 < lc && has_i[a1] && val_i[a1] >= 0) ? val_i[a1] : -1
                        };
                    } else if (is_preserve_nn_ctor(cn) && in->dst_local < lc) {
                        locals[in->dst_local] = (SubmodSpec){ .kind = 3 };
                    } else if ((!strcmp(cn, "wky_nn_conv1d") || !strcmp(cn, "wky_nn_conv2d") ||
                                !strcmp(cn, "wky_nn_conv2d_ex") || !strcmp(cn, "wky_nn_conv3d")) &&
                               in->arg_count >= 5 && in->dst_local < lc) {
                        int sr = !strcmp(cn, "wky_nn_conv1d") ? 1 : (!strcmp(cn, "wky_nn_conv3d") ? 3 : 2);
                        int is_ex = !strcmp(cn, "wky_nn_conv2d_ex");
                        uint32_t a0 = in->args[0].path.root_local;
                        uint32_t a1 = in->args[1].path.root_local;
                        uint32_t a2 = in->args[2].path.root_local;
                        uint32_t a3 = in->args[3].path.root_local;
                        uint32_t a4 = in->args[4].path.root_local;
                        int64_t dil = 1;
                        if (is_ex && in->arg_count >= 6) {
                            uint32_t a5 = in->args[5].path.root_local;
                            dil = (a5 < lc && has_i[a5] && val_i[a5] > 0) ? val_i[a5] : -1;
                        }
                        locals[in->dst_local] = (SubmodSpec){
                            .kind = 4,
                            .spatial_rank = sr,
                            .in_dim = (a0 < lc && has_i[a0] && val_i[a0] >= 0) ? val_i[a0] : -1,
                            .out_dim = (a1 < lc && has_i[a1] && val_i[a1] >= 0) ? val_i[a1] : -1,
                            .kernel = (a2 < lc && has_i[a2] && val_i[a2] > 0) ? val_i[a2] : -1,
                            .stride = (a3 < lc && has_i[a3] && val_i[a3] > 0) ? val_i[a3] : -1,
                            .pad = (a4 < lc && has_i[a4] && val_i[a4] >= 0) ? val_i[a4] : -1,
                            .dil = dil
                        };
                    } else if (!strcmp(cn, "wky_module_register_submodule_idx") && in->arg_count >= 3) {
                        uint32_t ml = in->args[0].path.root_local;
                        uint32_t il = in->args[1].path.root_local;
                        uint32_t sl = in->args[2].path.root_local;
                        if (bi == 0 && ml < lc && il < lc && sl < lc && has_i[il] &&
                            val_i[il] == (int64_t)seq_cnt[ml] && seq_cnt[ml] < 16 && !seq_bad[ml]) {
                            SubmodSpec sp = locals[sl];
                            if (sp.kind == 0 && seq_cnt[sl] > 0 && !seq_bad[sl]) {
                                SubmodSpec *steps = submod_alloc_seq(reg, seq_buf[sl], seq_cnt[sl]);
                                if (steps) sp = (SubmodSpec){ .kind = 6, .seq_steps = steps, .seq_len = seq_cnt[sl] };
                            } else if (sp.kind == 0 && dict_cnt[sl] > 0 && !dict_bad[sl]) {
                                SubmodDictEntry *entries = submod_alloc_dict(reg, dict_keys[sl], dict_vals[sl], dict_cnt[sl]);
                                if (entries) sp = (SubmodSpec){ .kind = 7, .dict_entries = entries, .dict_len = dict_cnt[sl] };
                            }
                            if (sp.kind != 0) seq_buf[ml][seq_cnt[ml]++] = sp;
                            else seq_bad[ml] = 1;
                        } else if (ml < lc) {
                            seq_bad[ml] = 1;
                        }
                    } else if (!strcmp(cn, "wky_module_register_submodule") && in->arg_count >= 3) {
                        uint32_t ml = in->args[0].path.root_local;
                        uint32_t nl = in->args[1].path.root_local;
                        uint32_t sl = in->args[2].path.root_local;
                        const char *fld = (nl < lc) ? strs[nl] : NULL;
                        if (fld && sl < lc) {
                            SubmodSpec sp = locals[sl];
                            if (sp.kind == 0 && seq_cnt[sl] > 0 && !seq_bad[sl]) {
                                SubmodSpec *steps = submod_alloc_seq(reg, seq_buf[sl], seq_cnt[sl]);
                                if (steps) sp = (SubmodSpec){ .kind = 6, .seq_steps = steps, .seq_len = seq_cnt[sl] };
                            } else if (sp.kind == 0 && dict_cnt[sl] > 0 && !dict_bad[sl]) {
                                SubmodDictEntry *entries = submod_alloc_dict(reg, dict_keys[sl], dict_vals[sl], dict_cnt[sl]);
                                if (entries) sp = (SubmodSpec){ .kind = 7, .dict_entries = entries, .dict_len = dict_cnt[sl] };
                            }
                            if (ml == self_local) {
                                if (sp.kind != 0) {
                                    ModelSubmodEntry *e = submod_upsert(reg, fn->ret_type->name, fld);
                                    if (e && !e->may_be_overridden) {
                                        if (e->spec.kind != 0) e->ambiguous = 1;
                                        else e->spec = sp;
                                    }
                                }
                            } else if (bi == 0 && ml < lc && !dict_bad[ml] && sp.kind != 0 && dict_cnt[ml] < 16) {
                                int dup = 0;
                                for (size_t di = 0; di < dict_cnt[ml]; ++di)
                                    if (!strcmp(dict_keys[ml][di], fld)) { dup = 1; break; }
                                if (dup) dict_bad[ml] = 1;
                                else {
                                    dict_keys[ml][dict_cnt[ml]] = fld;
                                    dict_vals[ml][dict_cnt[ml]] = sp;
                                    dict_cnt[ml]++;
                                }
                            } else if (ml < lc && ml != self_local) {
                                dict_bad[ml] = 1;
                            }
                        } else if (ml < lc && ml != self_local) {
                            dict_bad[ml] = 1;
                        }
                    } else if (in->dst_local < lc) {
                        const MirFunc *ce = mir_find_func(m, cn);
                        char sub_mname[256];
                        if (ce && fn_is_model_ctor(ce, sub_mname, sizeof(sub_mname))) {
                            if (self_local == MIR_NO_LOCAL && !strcmp(sub_mname, submod_find_base(reg, fn->ret_type->name) ? submod_find_base(reg, fn->ret_type->name) : ""))
                                self_local = in->dst_local;
                            char fwd_name[280];
                            snprintf(fwd_name, sizeof(fwd_name), "%s__forward", sub_mname);
                            const MirFunc *fwd = mir_find_func(m, fwd_name);
                            if (fwd && !fwd->is_extern && fwd->param_count == 2)
                                locals[in->dst_local] = (SubmodSpec){ .kind = 5, .user_fwd = fwd };
                        }
                    }
                }
            }
        }
        free(has_i); free(val_i); free(strs); free(locals);
        free(seq_buf); free(seq_cnt); free(seq_bad);
        free(dict_keys); free(dict_vals); free(dict_cnt); free(dict_bad);
    }
}

static int verify_func_tensors(const MirModule *m, const MirFunc *fn,
                               SubmodRegistry *reg, MirDiagList *diags) {
    if (!fn || fn->is_extern || !fn->local_count || !fn->block_count) return 1;
    int has_tensor = (fn->ret_type && fn->ret_type->kind == MIR_TY_TENSOR);
    for (uint32_t i = 0; i < fn->local_count && !has_tensor; ++i)
        if (fn->locals[i].type && fn->locals[i].type->kind == MIR_TY_TENSOR)
            has_tensor = 1;
    if (!has_tensor) return 1;

    int ok = 1;
    TensorShape *shapes = calloc(fn->local_count, sizeof(*shapes));
    SubmodSpec *submods = calloc(fn->local_count, sizeof(*submods));
    const char **submod_names = calloc(fn->local_count, sizeof(*submod_names));
    const char **str_consts = calloc(fn->local_count, sizeof(*str_consts));
    unsigned char *has_int = calloc(fn->local_count, 1);
    int64_t *val_int = calloc(fn->local_count, sizeof(*val_int));
    unsigned char *reassigned = calloc(fn->local_count, 1);
    if (!shapes || !submods || !submod_names || !str_consts || !has_int || !val_int || !reassigned) {
        free(shapes);
        free(submods);
        free(submod_names);
        free(str_consts);
        free(has_int);
        free(val_int);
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
            if (in->op == MIR_OP_CONST_INT && in->dst_local < fn->local_count) {
                has_int[in->dst_local] = 1;
                val_int[in->dst_local] = in->int_imm;
                continue;
            }
            if (in->op == MIR_OP_CONST_STR && in->dst_local < fn->local_count) {
                str_consts[in->dst_local] = in->str_imm;
                continue;
            }
            if ((in->op == MIR_OP_COPY || in->op == MIR_OP_LOAD || in->op == MIR_OP_MOVE) &&
                in->dst_local < fn->local_count && in->has_src_path && in->src_path.proj_count == 0 &&
                in->src_path.root_local < fn->local_count) {
                TensorShape src_s = shapes[in->src_path.root_local];
                submods[in->dst_local] = submods[in->src_path.root_local];
                submod_names[in->dst_local] = submod_names[in->src_path.root_local];
                has_int[in->dst_local] = has_int[in->src_path.root_local];
                val_int[in->dst_local] = val_int[in->src_path.root_local];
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
                submods[in->dst_path.root_local] = submods[in->src_path.root_local];
                submod_names[in->dst_path.root_local] = submod_names[in->src_path.root_local];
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
                if (!strcmp(cn, "wky_module_get_submodule") && in->arg_count >= 2 &&
                    in->dst_local < fn->local_count) {
                    uint32_t ml = in->args[0].path.root_local;
                    uint32_t nl = in->args[1].path.root_local;
                    const MirType *mt = (ml < fn->local_count) ? fn->locals[ml].type : NULL;
                    const char *fld = (nl < fn->local_count) ? str_consts[nl] : NULL;
                    if (ml < fn->local_count && submods[ml].kind == 7 && fld) {
                        for (size_t di = 0; di < submods[ml].dict_len; ++di) {
                            if (submods[ml].dict_entries[di].key &&
                                !strcmp(submods[ml].dict_entries[di].key, fld) &&
                                submods[ml].dict_entries[di].spec) {
                                submods[in->dst_local] = *submods[ml].dict_entries[di].spec;
                                submod_names[in->dst_local] = fld;
                                break;
                            }
                        }
                    } else if (mt && mt->kind == MIR_TY_NN_MODULE && mt->name && fld) {
                        const char *cur_m = mt->name;
                        for (int depth = 0; cur_m && depth < 32; ++depth) {
                            ModelSubmodEntry *e = submod_find(reg, cur_m, fld);
                            if (e) {
                                if (!e->may_be_overridden && !e->ambiguous && e->spec.kind != 0) {
                                    submods[in->dst_local] = e->spec;
                                    submod_names[in->dst_local] = fld;
                                }
                                break;
                            }
                            cur_m = submod_find_base(reg, cur_m);
                        }
                    }
                } else if (!strcmp(cn, "wky_module_get_child_at") && in->arg_count >= 2 &&
                           in->dst_local < fn->local_count) {
                    uint32_t sl = in->args[0].path.root_local;
                    uint32_t il = in->args[1].path.root_local;
                    if (sl < fn->local_count && il < fn->local_count &&
                        submods[sl].kind == 6 && has_int[il] &&
                        val_int[il] >= 0 && (size_t)val_int[il] < submods[sl].seq_len) {
                        submods[in->dst_local] = submods[sl].seq_steps[(size_t)val_int[il]];
                        submod_names[in->dst_local] = submod_names[sl];
                    }
                } else if (!strcmp(cn, "wky_module_call_forward") && in->arg_count >= 2) {
                    uint32_t sl = in->args[0].path.root_local;
                    uint32_t xl = in->args[1].path.root_local;
                    if (sl < fn->local_count && xl < fn->local_count && submods[sl].kind != 0 &&
                        shapes[xl].valid) {
                        TensorShape out; char msg[256] = "";
                        if (!apply_submod_shape(&submods[sl], submod_names[sl], &shapes[xl], &out, msg, sizeof(msg))) {
                            mir_diag_add(diags, MIR_ERR_STRUCTURAL, in->line, fn->name, msg, NULL);
                            ok = 0;
                        } else if (in->dst_local < fn->local_count && out.valid) {
                            shapes[in->dst_local] = out;
                        }
                    }
                } else if ((!strcmp(cn, "wky_tensor_matmul") && in->arg_count == 2) ||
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
    free(submods);
    free(submod_names);
    free(str_consts);
    free(has_int);
    free(val_int);
    free(reassigned);
    return ok;
}

int mir_verify_tensor_shapes(MirModule *m, MirDiagList *diags) {
    if (!m || !m->uses_torch) return 1;
    SubmodRegistry reg;
    build_submod_registry(m, &reg);
    int ok = 1;
    for (MirFunc *fn = m->funcs; fn; fn = fn->next) {
        if (!verify_func_tensors(m, fn, &reg, diags)) ok = 0;
    }
    submod_registry_free(&reg);
    return ok;
}
