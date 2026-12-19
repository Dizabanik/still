#include "still/mir.h"

/* Normalize simple affine forms (scale * local + offset) into __int128 so
 * extreme int64 constants can never trigger signed overflow UB. */
typedef struct {
    int is_const;
    int is_affine;
    uint32_t local_id;
    __int128 scale;
    __int128 offset;
} AffineForm;

static int normalize_affine(const MirSymExpr *e, AffineForm *out, unsigned depth) {
    if (!e || depth > 32) return 0;
    switch (e->kind) {
    case MIR_SYM_CONST:
        *out = (AffineForm){ .is_const = 1, .is_affine = 1, .offset = (__int128)e->value };
        return 1;
    case MIR_SYM_LOCAL:
        *out = (AffineForm){ .is_affine = 1, .local_id = e->local_id, .scale = 1, .offset = 0 };
        return 1;
    case MIR_SYM_AFFINE:
        if (e->scale == 0) {
            *out = (AffineForm){ .is_const = 1, .is_affine = 1, .offset = (__int128)e->value };
            return 1;
        }
        *out = (AffineForm){ .is_affine = 1, .local_id = e->local_id,
                             .scale = (__int128)e->scale, .offset = (__int128)e->value };
        return 1;
    case MIR_SYM_ADD_CONST:
        if (!e->lhs || !normalize_affine(e->lhs, out, depth + 1)) return 0;
        out->offset += (__int128)e->value;
        return 1;
    case MIR_SYM_MUL_CONST:
        if (!e->lhs || !normalize_affine(e->lhs, out, depth + 1)) return 0;
        if (e->scale == 0) {
            *out = (AffineForm){ .is_const = 1, .is_affine = 1, .offset = 0 };
            return 1;
        }
        out->scale *= (__int128)e->scale;
        out->offset *= (__int128)e->scale;
        return 1;
    case MIR_SYM_UNKNOWN:
        return 0;
    }
    return 0;
}

static int sym_matches_fact_pair(const MirSymExpr *a, const MirSymExpr *b,
                                 const MirSymExpr *fa, const MirSymExpr *fb) {
    return (mir_sym_equal(a, fa) && mir_sym_equal(b, fb)) ||
           (mir_sym_equal(a, fb) && mir_sym_equal(b, fa));
}

static int facts_imply_lt(const MirSymExpr *a, const MirSymExpr *b, const MirFact *facts) {
    for (const MirFact *f = facts; f; f = f->next) {
        if (f->kind == MIR_FACT_LT && mir_sym_equal(&f->lhs, a) && mir_sym_equal(&f->rhs, b))
            return 1;
    }
    return 0;
}

int mir_sym_prove_ne(const MirSymExpr *a, const MirSymExpr *b, const MirFact *facts) {
    if (!a || !b) return -1;
    if (a->kind == MIR_SYM_UNKNOWN || b->kind == MIR_SYM_UNKNOWN) return -1;

    AffineForm fa = {0}, fb = {0};
    int na = normalize_affine(a, &fa, 0);
    int nb = normalize_affine(b, &fb, 0);

    if (na && nb) {
        if (fa.is_const && fb.is_const) {
            return fa.offset != fb.offset ? 1 : 0;
        }
        if (!fa.is_const && !fb.is_const && fa.local_id == fb.local_id && fa.scale == fb.scale) {
            return fa.offset != fb.offset ? 1 : 0;
        }
        /* Modular congruence: (k*i + c1) != (k*j + c2) when (c1 - c2) mod k != 0. */
        if (!fa.is_const && !fb.is_const && fa.scale != 0 && fa.scale == fb.scale) {
            __int128 k = fa.scale < 0 ? -fa.scale : fa.scale;
            if (k > 1) {
                __int128 diff = fa.offset - fb.offset;
                __int128 rem = diff % k;
                if (rem != 0) return 1;
            }
        }
        if (!fa.is_const && !fb.is_const && fa.local_id == fb.local_id &&
            fa.scale == fb.scale && fa.offset == fb.offset) {
            return 0;
        }
    }

    if (mir_sym_equal(a, b)) return 0;

    for (const MirFact *f = facts; f; f = f->next) {
        if (f->kind == MIR_FACT_NE && sym_matches_fact_pair(a, b, &f->lhs, &f->rhs))
            return 1;
        if (f->kind == MIR_FACT_LT && sym_matches_fact_pair(a, b, &f->lhs, &f->rhs))
            return 1;
    }

    /* Transitivity of `<` over a single intermediate expression: a < m && m <= b => a != b. */
    for (const MirFact *f1 = facts; f1; f1 = f1->next) {
        if (f1->kind == MIR_FACT_LT && mir_sym_equal(&f1->lhs, a)) {
            for (const MirFact *f2 = facts; f2; f2 = f2->next) {
                if ((f2->kind == MIR_FACT_LT || f2->kind == MIR_FACT_LE) &&
                    mir_sym_equal(&f2->lhs, &f1->rhs) && mir_sym_equal(&f2->rhs, b))
                    return 1;
            }
        }
        if (f1->kind == MIR_FACT_LT && mir_sym_equal(&f1->lhs, b)) {
            for (const MirFact *f2 = facts; f2; f2 = f2->next) {
                if ((f2->kind == MIR_FACT_LT || f2->kind == MIR_FACT_LE) &&
                    mir_sym_equal(&f2->lhs, &f1->rhs) && mir_sym_equal(&f2->rhs, a))
                    return 1;
            }
        }
    }

    /* Antisymmetry of `<=` combined with strict shift: a <= m && m + c == b (c > 0). */
    if (na && nb && !fa.is_const && !fb.is_const && fa.scale == 1 && fb.scale == 1) {
        MirSymExpr base_a = mir_sym_local(fa.local_id);
        MirSymExpr base_b = mir_sym_local(fb.local_id);
        if (fa.offset > fb.offset && facts_imply_lt(&base_b, &base_a, facts)) return 1;
        if (fb.offset > fa.offset && facts_imply_lt(&base_a, &base_b, facts)) return 1;
    }

    return -1;
}

int mir_paths_disjoint(const MirPath *a, const MirPath *b, const MirFact *facts) {
    if (!a || !b) return -1;
    if (a->root_local != b->root_local) return 1;

    uint32_t common = a->proj_count < b->proj_count ? a->proj_count : b->proj_count;
    for (uint32_t i = 0; i < common; ++i) {
        const MirProj *pa = &a->projs[i];
        const MirProj *pb = &b->projs[i];
        if (pa->kind == MIR_PROJ_FIELD && pb->kind == MIR_PROJ_FIELD) {
            if (pa->field_index != pb->field_index) return 1;
            continue;
        }
        if (pa->kind == MIR_PROJ_INDEX && pb->kind == MIR_PROJ_INDEX) {
            int ne = mir_sym_prove_ne(&pa->index_expr, &pb->index_expr, facts);
            if (ne == 1) return 1;
            if (ne == 0) continue;
            return -1;
        }
        if (pa->kind == MIR_PROJ_DEREF && pb->kind == MIR_PROJ_DEREF) {
            continue;
        }
        /* Mixed projection kinds on the same root cannot be assumed disjoint. */
        return -1;
    }

    /* One path is a prefix of the other (including exact equality). */
    return 0;
}

int mir_paths_may_overlap(const MirPath *a, const MirPath *b, const MirFact *facts) {
    return mir_paths_disjoint(a, b, facts) != 1;
}
