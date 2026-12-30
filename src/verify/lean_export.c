#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include "still/lean_export.h"
#include "still/delta_expr.h"
#include "support/sha256.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int lean_type_supported(const MirModule *mod, const MirType *t, int depth);

static const char *lean_type_str(const MirModule *mod, const MirType *t, char buf[160]) {
    if (!t) return "Unit";
    switch (t->kind) {
    case MIR_TY_VOID:     return "Unit";
    case MIR_TY_BOOL:     return "Bool";
    case MIR_TY_MATH_INT: return "Int";
    case MIR_TY_I8:       return "Int8";
    case MIR_TY_I16:      return "Int16";
    case MIR_TY_I32:      return "Int32";
    case MIR_TY_I64:      return "Int64";
    case MIR_TY_I128:     return "BitVec 128";
    case MIR_TY_U8:       return "BitVec 8";
    case MIR_TY_U16:      return "BitVec 16";
    case MIR_TY_U32:      return "BitVec 32";
    case MIR_TY_U64:      return "BitVec 64";
    case MIR_TY_U128:     return "BitVec 128";
    case MIR_TY_CHAR:     return "BitVec 32";
    case MIR_TY_STRUCT:
        if (t->name) {
            snprintf(buf, 160, "%s", t->name);
            return buf;
        }
        return "Unit";
    case MIR_TY_ARRAY: {
        char ebuf[160];
        const char *es = lean_type_str(mod, t->inner, ebuf);
        int paren = strchr(es, ' ') != NULL;
        snprintf(buf, 160, "Vector %s%s%s %llu",
                 paren ? "(" : "", es, paren ? ")" : "",
                 (unsigned long long)t->array_len);
        return buf;
    }
    default:
        snprintf(buf, 160, "BitVec 64");
        return buf;
    }
}

static int lean_type_supported(const MirModule *mod, const MirType *t, int depth) {
    if (!t) return 1;
    if (depth > 8) return 0;
    switch (t->kind) {
    case MIR_TY_VOID:
    case MIR_TY_BOOL:
    case MIR_TY_MATH_INT:
    case MIR_TY_I8:
    case MIR_TY_I16:
    case MIR_TY_I32:
    case MIR_TY_I64:
    case MIR_TY_I128:
    case MIR_TY_U8:
    case MIR_TY_U16:
    case MIR_TY_U32:
    case MIR_TY_U64:
    case MIR_TY_U128:
    case MIR_TY_CHAR:
        return 1;
    case MIR_TY_ARRAY:
        return t->inner && t->array_len > 0 && lean_type_supported(mod, t->inner, depth + 1);
    case MIR_TY_STRUCT: {
        if (!mod || !t->name) return 0;
        const MirStruct *st = mir_find_struct(mod, t->name);
        if (!st || st->field_count == 0) return 0;
        for (uint32_t i = 0; i < st->field_count; ++i)
            if (!lean_type_supported(mod, st->fields[i].type, depth + 1)) return 0;
        return 1;
    }
    default:
        return 0;
    }
}

static void lean_emit_tuple_type(FILE *f, const char *const *parts, uint32_t n) {
    if (n == 0) { fputs("Unit", f); return; }
    if (n == 1) { fputs(parts[0], f); return; }
    fputc('(', f);
    for (uint32_t i = 0; i < n; ++i) {
        if (i) fputs(" × ", f);
        int wrap = (strchr(parts[i], ' ') != NULL && parts[i][0] != '(');
        if (wrap) fputc('(', f);
        fputs(parts[i], f);
        if (wrap) fputc(')', f);
    }
    fputc(')', f);
}

/* Emit right-associated Lean pair projection `.1`, `.2.1`, `.2.2.1`, ... for element `idx` of `n`. */
static void lean_emit_tuple_proj(FILE *f, const char *base, uint32_t idx, uint32_t n) {
    fputs(base, f);
    if (n <= 1) return;
    for (uint32_t k = 0; k < idx; ++k) fputs(".2", f);
    if (idx + 1 < n) fputs(".1", f);
}

typedef struct {
    const MirStruct **items;
    uint32_t count;
    uint32_t cap;
} LeanStructVec;

static void lean_collect_structs(const MirModule *mod, const MirType *t, LeanStructVec *out, int depth) {
    if (!mod || !t || depth > 8) return;
    if (t->kind == MIR_TY_ARRAY || t->kind == MIR_TY_RESULT) {
        lean_collect_structs(mod, t->inner, out, depth + 1);
        if (t->kind == MIR_TY_RESULT) lean_collect_structs(mod, t->error, out, depth + 1);
        return;
    }
    if (t->kind != MIR_TY_STRUCT || !t->name) return;
    const MirStruct *st = mir_find_struct(mod, t->name);
    if (!st) return;
    for (uint32_t i = 0; i < out->count; ++i)
        if (out->items[i] == st) return;
    /* Emit dependencies before dependents (topological order). */
    for (uint32_t i = 0; i < st->field_count; ++i)
        lean_collect_structs(mod, st->fields[i].type, out, depth + 1);
    if (out->count == out->cap) {
        uint32_t nc = out->cap ? out->cap * 2u : 8u;
        const MirStruct **ni = realloc(out->items, sizeof(*ni) * nc);
        if (!ni) return;
        out->items = ni;
        out->cap = nc;
    }
    out->items[out->count++] = st;
}

static void emit_lean_prop(FILE *f, const DxNode *n);

static void fmt_u128_dec(unsigned __int128 v, char buf[48]) {
    if (v == 0) { buf[0] = '0'; buf[1] = '\0'; return; }
    char tmp[48];
    int n = 0;
    while (v > 0 && n < 47) {
        tmp[n++] = (char)('0' + (unsigned)(v % 10u));
        v /= 10u;
    }
    for (int i = 0; i < n; ++i) buf[i] = tmp[n - 1 - i];
    buf[n] = '\0';
}

static void emit_lean_val(FILE *f, const DxNode *n);

static int lean_lit_fits_bv(const DxNode *n, DxSort target) {
    if (!n || target.kind != DX_SORT_BV || target.width == 0) return 0;
    unsigned __int128 mag = 0;
    int neg = 0;
    if (n->kind == DX_INT) {
        mag = n->has_uval_hi
                  ? ((((unsigned __int128)n->uval_hi) << 64) | (unsigned __int128)n->uval)
                  : (unsigned __int128)n->uval;
    } else if (n->kind == DX_UNOP && n->op == DOP_NEG && n->lhs && n->lhs->kind == DX_INT) {
        neg = 1;
        mag = n->lhs->has_uval_hi
                  ? ((((unsigned __int128)n->lhs->uval_hi) << 64) | (unsigned __int128)n->lhs->uval)
                  : (unsigned __int128)n->lhs->uval;
    } else {
        return 0;
    }
    if (!target.is_signed) {
        if (neg && mag != 0) return 0;
        if (target.width >= 128u) return 1;
        return mag < (((unsigned __int128)1) << target.width);
    }
    unsigned __int128 lim = (((unsigned __int128)1) << (target.width - 1u));
    return neg ? (mag <= lim) : (mag < lim);
}

static void emit_lean_raw_int_as(FILE *f, const DxNode *n, DxSort hint) {
    unsigned __int128 uv = n->has_uval_hi
        ? ((((unsigned __int128)n->uval_hi) << 64) | (unsigned __int128)n->uval)
        : (unsigned __int128)n->uval;
    char dbuf[48];
    fmt_u128_dec(uv, dbuf);
    if (hint.is_signed && hint.width != 128u)
        fprintf(f, "(%s : Int%u)", dbuf, hint.width);
    else
        fprintf(f, "(BitVec.ofNat %u %s)", hint.width, dbuf);
}

static void emit_lean_val_as(FILE *f, const DxNode *n, DxSort hint) {
    if (n && n->sort.kind == DX_SORT_LIT_INT && hint.kind == DX_SORT_BV &&
        lean_lit_fits_bv(n, hint)) {
        if (n->kind == DX_INT) {
            emit_lean_raw_int_as(f, n, hint);
            return;
        }
        if (n->kind == DX_UNOP && n->op == DOP_NEG && n->lhs && n->lhs->kind == DX_INT) {
            fputs("(-", f);
            emit_lean_raw_int_as(f, n->lhs, hint);
            fputc(')', f);
            return;
        }
    }
    emit_lean_val(f, n);
}

static int lean_is_sint_type(DxSort s) {
    return s.kind == DX_SORT_BV && s.is_signed && s.width != 128u;
}

static void emit_lean_as_bv(FILE *f, const DxNode *n) {
    emit_lean_val(f, n);
    if (n && lean_is_sint_type(n->sort)) fputs(".toBitVec", f);
}

static void emit_lean_as_int(FILE *f, const DxNode *n) {
    if (!n) { fputs("(0 : Int)", f); return; }
    if (n->kind == DX_INT) {
        unsigned __int128 uv = n->has_uval_hi
            ? ((((unsigned __int128)n->uval_hi) << 64) | (unsigned __int128)n->uval)
            : (unsigned __int128)n->uval;
        char dbuf[48];
        fmt_u128_dec(uv, dbuf);
        fprintf(f, "(%s : Int)", dbuf);
        return;
    }
    if (n->kind == DX_UNOP && n->op == DOP_NEG && n->lhs && n->lhs->kind == DX_INT) {
        unsigned __int128 uv = n->lhs->has_uval_hi
            ? ((((unsigned __int128)n->lhs->uval_hi) << 64) | (unsigned __int128)n->lhs->uval)
            : (unsigned __int128)n->lhs->uval;
        char dbuf[48];
        fmt_u128_dec(uv, dbuf);
        fprintf(f, "(-(%s : Int))", dbuf);
        return;
    }
    if (n->sort.kind == DX_SORT_INT) {
        emit_lean_val(f, n);
        return;
    }
    if (n->sort.kind == DX_SORT_BV) {
        if (n->sort.is_signed) {
            fputs("(", f);
            emit_lean_as_bv(f, n);
            fputs(").toInt", f);
        } else {
            fputs("(Int.ofNat (", f);
            emit_lean_val(f, n);
            fputs(").toNat)", f);
        }
        return;
    }
    emit_lean_val(f, n);
}

static void emit_lean_index_nat(FILE *f, const DxNode *idx) {
    if (!idx) { fputs("0", f); return; }
    if (idx->kind == DX_INT && !idx->has_uval_hi) {
        fprintf(f, "%llu", (unsigned long long)idx->uval);
        return;
    }
    fputc('(', f);
    emit_lean_val(f, idx);
    fputs(").toNat", f);
}

static void emit_lean_val(FILE *f, const DxNode *n) {
    if (!n) { fputs("0", f); return; }
    switch (n->kind) {
    case DX_BOOL:
        fputs(n->uval ? "true" : "false", f);
        break;
    case DX_INT: {
        unsigned __int128 uv = n->has_uval_hi
            ? ((((unsigned __int128)n->uval_hi) << 64) | (unsigned __int128)n->uval)
            : (unsigned __int128)n->uval;
        char dbuf[48];
        fmt_u128_dec(uv, dbuf);
        uint32_t w = n->sort.width ? n->sort.width : (n->has_uval_hi ? 128u : 64u);
        if (n->sort.kind == DX_SORT_INT) {
            fputs(dbuf, f);
        } else if (n->sort.is_signed && w != 128u) {
            fprintf(f, "(%s : Int%u)", dbuf, w);
        } else {
            fprintf(f, "(BitVec.ofNat %u %s)", w, dbuf);
        }
        break;
    }
    case DX_VAR:
        fputs(n->name, f);
        break;
    case DX_FIELD:
        emit_lean_val(f, n->lhs);
        fprintf(f, ".%s", n->field);
        break;
    case DX_INDEX:
        emit_lean_val(f, n->lhs);
        fputc('[', f);
        emit_lean_index_nat(f, n->rhs);
        fputs("]!", f);
        break;
    case DX_ITE:
        fputs("(if ", f);
        if (n->cond &&
            ((n->cond->kind == DX_BINOP &&
              ((n->cond->op >= DOP_EQ && n->cond->op <= DOP_GE) ||
               n->cond->op == DOP_AND || n->cond->op == DOP_OR)) ||
             (n->cond->kind == DX_UNOP && n->cond->op == DOP_NOT))) {
            emit_lean_prop(f, n->cond);
        } else {
            emit_lean_val(f, n->cond);
        }
        fputs(" then ", f);
        emit_lean_val(f, n->lhs);
        fputs(" else ", f);
        emit_lean_val(f, n->rhs);
        fputc(')', f);
        break;
    case DX_CAST:
        if (n->sort.kind == DX_SORT_BV && n->lhs && n->lhs->sort.kind == DX_SORT_BV) {
            if (lean_is_sint_type(n->sort))
                fprintf(f, "(Int%u.ofBitVec (BitVec.%s %u ",
                        n->sort.width,
                        n->lhs->sort.is_signed ? "signExtend" : "zeroExtend", n->sort.width);
            else
                fprintf(f, "(BitVec.%s %u ",
                        n->lhs->sort.is_signed ? "signExtend" : "zeroExtend", n->sort.width);
            emit_lean_as_bv(f, n->lhs);
            fputs(lean_is_sint_type(n->sort) ? "))" : ")", f);
        } else {
            emit_lean_val(f, n->lhs);
        }
        break;
    case DX_UNOP:
        if (n->op == DOP_NOT) { fputs("(!", f); emit_lean_val(f, n->lhs); fputc(')', f); }
        else if (n->op == DOP_BNOT) { fputs("(~~~", f); emit_lean_val(f, n->lhs); fputc(')', f); }
        else { fputs("(-", f); emit_lean_val(f, n->lhs); fputc(')', f); }
        break;
    case DX_BINOP: {
        if (n->lhs && n->lhs->sort.kind == DX_SORT_BV && n->lhs->sort.width == 128u && n->lhs->sort.is_signed) {
            if (n->op == DOP_DIV) {
                fputs("(BitVec.sdiv ", f);
                emit_lean_val(f, n->lhs); fputc(' ', f); emit_lean_val(f, n->rhs);
                fputc(')', f);
                break;
            }
            if (n->op == DOP_MOD) {
                fputs("(BitVec.srem ", f);
                emit_lean_val(f, n->lhs); fputc(' ', f); emit_lean_val(f, n->rhs);
                fputc(')', f);
                break;
            }
            if (n->op == DOP_SHR) {
                fputs("(BitVec.sshiftRight ", f);
                emit_lean_val(f, n->lhs); fputs(" (", f); emit_lean_val(f, n->rhs);
                fputs(").toNat)", f);
                break;
            }
        }
        const char *op = "+";
        switch (n->op) {
        case DOP_BOR:  op = "|||"; break;
        case DOP_BXOR: op = "^^^"; break;
        case DOP_BAND: op = "&&&"; break;
        case DOP_SHL:  op = "<<<"; break;
        case DOP_SHR:  op = ">>>"; break;
        case DOP_ADD:  op = "+"; break;
        case DOP_SUB:  op = "-"; break;
        case DOP_MUL:  op = "*"; break;
        case DOP_DIV:  op = "/"; break;
        case DOP_MOD:  op = "%"; break;
        case DOP_OR:   op = "||"; break;
        case DOP_AND:  op = "&&"; break;
        default:       op = "=="; break;
        }
        fputc('(', f);
        emit_lean_val(f, n->lhs);
        fprintf(f, " %s ", op);
        emit_lean_val(f, n->rhs);
        fputc(')', f);
        break;
    }
    case DX_FORALL:
    case DX_EXISTS:
        fputs(n->kind == DX_FORALL ? "(∀ " : "(∃ ", f);
        fputs(n->name ? n->name : "_i", f);
        fputs(" : ", f);
        if (n->cond && n->cond->sort.kind == DX_SORT_INT) fputs("Int", f);
        else fputs("BitVec 64", f);
        fputs(", (", f);
        emit_lean_val(f, n->cond);
        fputs(" ≤ ", f);
        fputs(n->name ? n->name : "_i", f);
        fputs(" ∧ ", f);
        fputs(n->name ? n->name : "_i", f);
        fputs(n->uval ? " ≤ " : " < ", f);
        emit_lean_val(f, n->lhs);
        fputs(n->kind == DX_FORALL ? ") → " : ") ∧ ", f);
        emit_lean_prop(f, n->rhs);
        fputc(')', f);
        break;
    case DX_SEQ_EMPTY:
        fputs("[]", f);
        break;
    case DX_SEQ_CONTENTS:
        emit_lean_val(f, n->lhs);
        fputs(".toList", f);
        break;
    case DX_SEQ_LEN:
        fputs("(List.length ", f);
        emit_lean_val(f, n->lhs);
        fputc(')', f);
        break;
    case DX_SEQ_SLICE:
        fputs("(List.take (", f);
        emit_lean_val(f, n->rhs);
        fputs(" - ", f);
        emit_lean_val(f, n->lhs);
        fputs(") (List.drop ", f);
        emit_lean_val(f, n->lhs);
        fputc(' ', f);
        emit_lean_val(f, n->cond);
        fputs("))", f);
        break;
    case DX_SEQ_CONCAT:
        fputc('(', f);
        emit_lean_val(f, n->lhs);
        fputs(" ++ ", f);
        emit_lean_val(f, n->rhs);
        fputc(')', f);
        break;
    case DX_SEQ_PUSH:
        fputc('(', f);
        emit_lean_val(f, n->lhs);
        fputs(" ++ [", f);
        emit_lean_val(f, n->rhs);
        fputs("])", f);
        break;
    }
}

static void emit_lean_prop(FILE *f, const DxNode *n) {
    if (!n) { fputs("True", f); return; }
    if (n->kind == DX_BOOL) {
        fputs(n->uval ? "True" : "False", f);
        return;
    }
    if (n->kind == DX_UNOP && n->op == DOP_NOT) {
        fputs("(¬ ", f);
        emit_lean_prop(f, n->lhs);
        fputc(')', f);
        return;
    }
    if (n->kind == DX_ITE) {
        fputs("(if ", f);
        emit_lean_val(f, n->cond);
        fputs(" then ", f);
        emit_lean_prop(f, n->lhs);
        fputs(" else ", f);
        emit_lean_prop(f, n->rhs);
        fputc(')', f);
        return;
    }
    if (n->kind == DX_BINOP) {
        if (n->op == DOP_AND) {
            fputc('(', f); emit_lean_prop(f, n->lhs); fputs(" ∧ ", f); emit_lean_prop(f, n->rhs); fputc(')', f);
            return;
        }
        if (n->op == DOP_OR) {
            fputc('(', f); emit_lean_prop(f, n->lhs); fputs(" ∨ ", f); emit_lean_prop(f, n->rhs); fputc(')', f);
            return;
        }
        int is_bv_sgn = ((n->lhs && n->lhs->sort.kind == DX_SORT_BV && n->lhs->sort.is_signed) ||
                         (n->rhs && n->rhs->sort.kind == DX_SORT_BV && n->rhs->sort.is_signed));
        DxSort chint = (n->lhs && n->lhs->sort.kind == DX_SORT_BV)
                           ? n->lhs->sort
                           : ((n->rhs && n->rhs->sort.kind == DX_SORT_BV)
                                  ? n->rhs->sort
                                  : (DxSort){ .kind = DX_SORT_UNKNOWN });
        int lhs_wide = (n->lhs && n->lhs->sort.kind == DX_SORT_LIT_INT &&
                        chint.kind == DX_SORT_BV && !lean_lit_fits_bv(n->lhs, chint));
        int rhs_wide = (n->rhs && n->rhs->sort.kind == DX_SORT_LIT_INT &&
                        chint.kind == DX_SORT_BV && !lean_lit_fits_bv(n->rhs, chint));
        int bv_mismatch = (n->lhs && n->rhs &&
                           n->lhs->sort.kind == DX_SORT_BV && n->rhs->sort.kind == DX_SORT_BV &&
                           (n->lhs->sort.width != n->rhs->sort.width ||
                            n->lhs->sort.is_signed != n->rhs->sort.is_signed));
        if ((lhs_wide || rhs_wide || bv_mismatch) && n->op >= DOP_EQ && n->op <= DOP_GE) {
            const char *op = "=";
            switch (n->op) {
            case DOP_EQ: op = "="; break;
            case DOP_NE: op = "≠"; break;
            case DOP_LT: op = "<"; break;
            case DOP_LE: op = "≤"; break;
            case DOP_GT: op = ">"; break;
            case DOP_GE: op = "≥"; break;
            default: break;
            }
            fputc('(', f);
            emit_lean_as_int(f, n->lhs);
            fprintf(f, " %s ", op);
            emit_lean_as_int(f, n->rhs);
            fputc(')', f);
            return;
        }
        if (is_bv_sgn && n->op >= DOP_LT && n->op <= DOP_GE) {
            int swap = (n->op == DOP_GT || n->op == DOP_GE);
            const char *fn = (n->op == DOP_LT || n->op == DOP_GT) ? "BitVec.slt" : "BitVec.sle";
            const char *suf = (chint.width == 128u) ? "" : ".toBitVec";
            fprintf(f, "(%s ", fn);
            emit_lean_val_as(f, swap ? n->rhs : n->lhs, chint);
            fputs(suf, f);
            fputc(' ', f);
            emit_lean_val_as(f, swap ? n->lhs : n->rhs, chint);
            fputs(suf, f);
            fputs(" = true)", f);
            return;
        }
        const char *op = "=";
        switch (n->op) {
        case DOP_EQ: op = "="; break;
        case DOP_NE: op = "≠"; break;
        case DOP_LT: op = "<"; break;
        case DOP_LE: op = "≤"; break;
        case DOP_GT: op = ">"; break;
        case DOP_GE: op = "≥"; break;
        default:
            fputc('(', f); emit_lean_val(f, n); fputs(" = true)", f);
            return;
        }
        fputc('(', f);
        emit_lean_val_as(f, n->lhs, chint);
        fprintf(f, " %s ", op);
        emit_lean_val_as(f, n->rhs, chint);
        fputc(')', f);
        return;
    }
    if (n->kind == DX_FORALL || n->kind == DX_EXISTS) {
        fputs(n->kind == DX_FORALL ? "(∀ " : "(∃ ", f);
        fputs(n->name ? n->name : "_i", f);
        fputs(" : ", f);
        if (n->cond && n->cond->sort.kind == DX_SORT_INT) fputs("Int", f);
        else fputs("BitVec 64", f);
        fputs(", (", f);
        emit_lean_val(f, n->cond);
        fputs(" ≤ ", f);
        fputs(n->name ? n->name : "_i", f);
        fputs(" ∧ ", f);
        fputs(n->name ? n->name : "_i", f);
        fputs(n->uval ? " ≤ " : " < ", f);
        emit_lean_val(f, n->lhs);
        fputs(n->kind == DX_FORALL ? ") → " : ") ∧ ", f);
        emit_lean_prop(f, n->rhs);
        fputc(')', f);
        return;
    }
    fputc('(', f);
    emit_lean_val(f, n);
    fputs(" = true)", f);
}

static int lean_dx_uses_var(const DxNode *n, const char *name) {
    if (!n || !name) return 0;
    if (n->kind == DX_VAR) return n->name && !strcmp(n->name, name);
    if (n->kind == DX_FORALL || n->kind == DX_EXISTS) {
        if (lean_dx_uses_var(n->cond, name) || lean_dx_uses_var(n->lhs, name)) return 1;
        if (n->name && !strcmp(n->name, name)) return 0;
        return lean_dx_uses_var(n->rhs, name);
    }
    return lean_dx_uses_var(n->cond, name) ||
           lean_dx_uses_var(n->lhs, name) ||
           lean_dx_uses_var(n->rhs, name);
}

static int lean_dx_all_bound(const DxNode *n, const DxVar *vars, uint32_t vc, const char **bad_out) {
    if (!n) return 1;
    switch (n->kind) {
    case DX_BOOL:
    case DX_INT:
        return 1;
    case DX_VAR:
        for (uint32_t i = 0; i < vc; ++i) {
            if (vars[i].name && n->name && !strcmp(vars[i].name, n->name)) return 1;
        }
        if (bad_out) *bad_out = n->name ? n->name : "?";
        return 0;
    case DX_CAST:
    case DX_UNOP:
    case DX_FIELD:
        return lean_dx_all_bound(n->lhs, vars, vc, bad_out);
    case DX_INDEX:
    case DX_BINOP:
        return lean_dx_all_bound(n->lhs, vars, vc, bad_out) &&
               lean_dx_all_bound(n->rhs, vars, vc, bad_out);
    case DX_ITE:
        return lean_dx_all_bound(n->cond, vars, vc, bad_out) &&
               lean_dx_all_bound(n->lhs, vars, vc, bad_out) &&
               lean_dx_all_bound(n->rhs, vars, vc, bad_out);
    case DX_FORALL:
    case DX_EXISTS: {
        if (!lean_dx_all_bound(n->cond, vars, vc, bad_out) ||
            !lean_dx_all_bound(n->lhs, vars, vc, bad_out))
            return 0;
        DxVar *nv = malloc(sizeof(*nv) * ((size_t)vc + 1u));
        if (!nv) return 0;
        if (vc) memcpy(nv, vars, sizeof(*nv) * vc);
        nv[vc] = (DxVar){ .name = n->name };
        int ok = lean_dx_all_bound(n->rhs, nv, vc + 1u, bad_out);
        free(nv);
        return ok;
    }
    case DX_SEQ_EMPTY:
        return 1;
    case DX_SEQ_CONTENTS:
    case DX_SEQ_LEN:
        return lean_dx_all_bound(n->lhs, vars, vc, bad_out);
    case DX_SEQ_CONCAT:
    case DX_SEQ_PUSH:
        return lean_dx_all_bound(n->lhs, vars, vc, bad_out) &&
               lean_dx_all_bound(n->rhs, vars, vc, bad_out);
    case DX_SEQ_SLICE:
        return lean_dx_all_bound(n->cond, vars, vc, bad_out) &&
               lean_dx_all_bound(n->lhs, vars, vc, bad_out) &&
               lean_dx_all_bound(n->rhs, vars, vc, bad_out);
    }
    return 0;
}

void wky_lean_emit_dx_prop(FILE *f, const DxNode *n) { emit_lean_prop(f, n); }
int wky_lean_dx_uses_var(const DxNode *n, const char *name) { return lean_dx_uses_var(n, name); }
int wky_lean_dx_all_bound(const DxNode *n, const DxVar *vars, uint32_t vc,
                          const char **bad_out) {
    return lean_dx_all_bound(n, vars, vc, bad_out);
}

static DxSort lean_sort_for_mir(const MirType *t) {
    DxSort s = { .kind = DX_SORT_BV, .width = 64, .is_signed = 0 };
    if (t && dx_sort_from_mir_type(t, 0, &s)) return s;
    return s;
}

static void lean_emit_spec_defs(Arena *arena, FILE *mf, const MirModule *spec_mod,
                                LeanStructVec *structs) {
    char tbuf[160];
    for (const MirFunc *sf = spec_mod->funcs; sf; sf = sf->next) {
        if (!(sf->assurance.is_spec_fn || sf->assurance.is_math_fn)) continue;
        if (!sf->spec_body_expr || !sf->spec_body_expr[0]) continue;
        if (strstr(sf->spec_body_expr, "match")) continue;
        int ok_sig = lean_type_supported(spec_mod, sf->ret_type, 0);
        for (uint32_t i = 0; i < sf->param_count && ok_sig; ++i)
            if (!lean_type_supported(spec_mod, sf->params[i].type, 0)) ok_sig = 0;
        if (!ok_sig) continue;
        uint32_t pc = sf->param_count;
        DxVar *svars = pc ? arena_alloc(arena, sizeof(*svars) * pc) : NULL;
        for (uint32_t i = 0; i < pc; ++i)
            svars[i] = (DxVar){ .name = sf->params[i].name,
                                .sort = lean_sort_for_mir(sf->params[i].type),
                                .mir_type = sf->params[i].type };
        DxNode *bn = NULL;
        int esc = 0;
        char perr[256] = "";
        int req_bool = (sf->ret_type && sf->ret_type->kind == MIR_TY_BOOL);
        if (!dx_parse_and_check(arena, spec_mod, sf->spec_body_expr, svars, pc,
                                sf->assurance.is_math_fn ? 1 : 0, 0, req_bool,
                                &bn, NULL, &esc, perr, sizeof(perr)))
            continue;
        const char *ub = NULL;
        if (!lean_dx_all_bound(bn, svars, pc, &ub)) continue;
        for (uint32_t i = 0; i < pc; ++i) lean_collect_structs(spec_mod, sf->params[i].type, structs, 0);
        lean_collect_structs(spec_mod, sf->ret_type, structs, 0);
        fprintf(mf, "def %s", sf->name);
        for (uint32_t i = 0; i < pc; ++i)
            fprintf(mf, " (%s : %s)", sf->params[i].name, lean_type_str(spec_mod, sf->params[i].type, tbuf));
        fprintf(mf, " : %s :=\n  ", lean_type_str(spec_mod, sf->ret_type, tbuf));
        if (req_bool) emit_lean_val(mf, bn);
        else emit_lean_val(mf, bn);
        fputs("\n\n", mf);
    }
}

int wky_emit_lean_challenge(Arena *arena,
                            const MirModule *spec_mod,
                            int only_lean_shards,
                            const char *out_path,
                            char out_digest_hex[65],
                            char *err_buf, size_t err_cap) {
    char *defs_body = NULL;
    size_t defs_sz = 0;
    FILE *mf = open_memstream(&defs_body, &defs_sz);
    if (!mf) {
        snprintf(err_buf, err_cap, "open_memstream failed in lean_export");
        return 0;
    }

    LeanStructVec structs = {0};
    char *spec_body = NULL;
    size_t spec_sz = 0;
    FILE *sf_stream = open_memstream(&spec_body, &spec_sz);
    if (sf_stream) {
        lean_emit_spec_defs(arena, sf_stream, spec_mod, &structs);
        fclose(sf_stream);
    }

    uint32_t emitted = 0;
    for (const MirFunc *fn = spec_mod->funcs; fn; fn = fn->next) {
        int is_lean = fn->assurance.proof_shard && !strcmp(fn->assurance.proof_shard, "lean");
        if (!only_lean_shards ? !(fn->assurance.is_boundary || is_lean) : !is_lean)
            continue;
        int is_result = (fn->ret_type && fn->ret_type->kind == MIR_TY_RESULT);
        int has_ok = (fn->ensures_ok_expr && fn->ensures_ok_expr[0]);
        int has_err = (fn->ensures_err_expr && fn->ensures_err_expr[0]);
        int has_err_outcome = (is_result || has_err);

        const MirType *ok_ty = is_result ? fn->ret_type->inner : fn->ret_type;
        const MirType *err_ty = is_result
                                    ? (fn->ret_type->error ? fn->ret_type->error : mir_type_prim((MirModule *)spec_mod, MIR_TY_I32))
                                    : mir_type_prim((MirModule *)spec_mod, MIR_TY_I32);
        if (!lean_type_supported(spec_mod, ok_ty, 0) ||
            (has_err_outcome && !lean_type_supported(spec_mod, err_ty, 0))) {
            fclose(mf); free(defs_body); free(spec_body); free(structs.items);
            snprintf(err_buf, err_cap,
                     "lean-export: '%s' uses an unsupported return type in Challenge.lean export (fail-closed)",
                     fn->name);
            return 0;
        }
        lean_collect_structs(spec_mod, ok_ty, &structs, 0);
        if (has_err_outcome) lean_collect_structs(spec_mod, err_ty, &structs, 0);

        uint32_t pc = fn->param_count;
        uint32_t mut_cnt = 0;
        uint32_t *mut_idx = pc ? arena_alloc(arena, sizeof(*mut_idx) * pc) : NULL;
        for (uint32_t i = 0; i < pc; ++i) {
            if (!lean_type_supported(spec_mod, fn->params[i].type, 0)) {
                fclose(mf); free(defs_body); free(spec_body); free(structs.items);
                snprintf(err_buf, err_cap,
                         "lean-export: '%s' param '%s' has unsupported type in Challenge.lean export (fail-closed)",
                         fn->name, fn->params[i].name ? fn->params[i].name : "?");
                return 0;
            }
            lean_collect_structs(spec_mod, fn->params[i].type, &structs, 0);
            if (fn->params[i].mode == MIR_MODE_MUT || fn->params[i].mode == MIR_MODE_OUT)
                mut_idx[mut_cnt++] = i;
        }

        uint32_t qcap = pc + mut_cnt + 2u;
        DxVar *pvars = pc ? arena_alloc(arena, sizeof(*pvars) * pc) : NULL;
        DxVar *ok_qvars = arena_alloc(arena, sizeof(*ok_qvars) * qcap);
        DxVar *err_qvars = arena_alloc(arena, sizeof(*err_qvars) * qcap);
        for (uint32_t i = 0; i < pc; ++i) {
            int is_m = (fn->params[i].mode == MIR_MODE_MUT || fn->params[i].mode == MIR_MODE_OUT);
            pvars[i] = (DxVar){ .name = fn->params[i].name,
                                .sort = lean_sort_for_mir(fn->params[i].type),
                                .mir_type = fn->params[i].type,
                                .is_mut_param = is_m };
        }
        uint32_t ok_qc = 0, err_qc = 0;
        for (uint32_t i = 0; i < pc; ++i) {
            ok_qvars[ok_qc++] = pvars[i];
            err_qvars[err_qc++] = pvars[i];
        }
        for (uint32_t m = 0; m < mut_cnt; ++m) {
            const MirParam *mp = &fn->params[mut_idx[m]];
            char *pnm = arena_alloc(arena, strlen(mp->name) + 6u);
            sprintf(pnm, "post_%s", mp->name);
            DxVar pv = { .name = pnm, .sort = lean_sort_for_mir(mp->type), .mir_type = mp->type };
            ok_qvars[ok_qc++] = pv;
            err_qvars[err_qc++] = pv;
        }
        ok_qvars[ok_qc++] = (DxVar){ .name = "ret", .sort = lean_sort_for_mir(ok_ty), .mir_type = ok_ty };
        err_qvars[err_qc++] = (DxVar){ .name = "ret", .sort = lean_sort_for_mir(err_ty), .mir_type = err_ty };

        DxNode *req_n = NULL, *ens_n = NULL, *ok_n = NULL, *err_n = NULL;
        int esc = 0;
        int v2 = fn->assurance.is_contract_v2;
        const char *req_s = fn->requires_expr ? fn->requires_expr : "true";
        const char *ens_s = fn->ensures_expr ? fn->ensures_expr : "true";
        if (!dx_parse_and_check_v2(arena, spec_mod, req_s, pvars, pc, 0, 0, 1, 0, &req_n, NULL, &esc, err_buf, err_cap) ||
            !dx_parse_and_check_v2(arena, spec_mod, ens_s, ok_qvars, ok_qc, 0, 0, 1, v2, &ens_n, NULL, &esc, err_buf, err_cap) ||
            (has_ok && !dx_parse_and_check_v2(arena, spec_mod, fn->ensures_ok_expr, ok_qvars, ok_qc, 0, 0, 1, v2, &ok_n, NULL, &esc, err_buf, err_cap)) ||
            (has_err && !dx_parse_and_check_v2(arena, spec_mod, fn->ensures_err_expr, err_qvars, err_qc, 0, 0, 1, v2, &err_n, NULL, &esc, err_buf, err_cap))) {
            fclose(mf); free(defs_body); free(spec_body); free(structs.items);
            return 0;
        }
        const char *unbound_v = NULL;
        if (!lean_dx_all_bound(req_n, pvars, pc, &unbound_v) ||
            !lean_dx_all_bound(ens_n, ok_qvars, ok_qc, &unbound_v) ||
            (has_ok && !lean_dx_all_bound(ok_n, ok_qvars, ok_qc, &unbound_v)) ||
            (has_err && !lean_dx_all_bound(err_n, err_qvars, err_qc, &unbound_v))) {
            fclose(mf); free(defs_body); free(spec_body); free(structs.items);
            snprintf(err_buf, err_cap,
                     "lean-export: '%s' references unbound variable '%s' in Challenge.lean export (fail-closed)",
                     fn->name, unbound_v ? unbound_v : "?");
            return 0;
        }

        char tbuf[160], ok_tbuf[160], err_tbuf[160];
        const char *ok_ts = lean_type_str(spec_mod, ok_ty, ok_tbuf);
        const char *err_ts = lean_type_str(spec_mod, err_ty, err_tbuf);
        char base_ret_buf[360];
        if (has_err_outcome)
            snprintf(base_ret_buf, sizeof(base_ret_buf), "Except %s%s%s %s%s%s",
                     strchr(err_ts, ' ') ? "(" : "", err_ts, strchr(err_ts, ' ') ? ")" : "",
                     strchr(ok_ts, ' ') ? "(" : "", ok_ts, strchr(ok_ts, ' ') ? ")" : "");
        else
            snprintf(base_ret_buf, sizeof(base_ret_buf), "%s", ok_ts);

        int include_base_ret = (has_err_outcome || !ok_ty || ok_ty->kind != MIR_TY_VOID || mut_cnt == 0);
        uint32_t ret_parts_cnt = (include_base_ret ? 1u : 0u) + mut_cnt;
        const char **ret_parts = arena_alloc(arena, sizeof(*ret_parts) * (ret_parts_cnt ? ret_parts_cnt : 1u));
        uint32_t rp = 0;
        if (include_base_ret) ret_parts[rp++] = arena_strdup(arena, base_ret_buf);
        for (uint32_t m = 0; m < mut_cnt; ++m)
            ret_parts[rp++] = arena_strdup(arena, lean_type_str(spec_mod, fn->params[mut_idx[m]].type, tbuf));

        char *full_ret_ts = NULL; size_t fr_sz = 0;
        FILE *frf = open_memstream(&full_ret_ts, &fr_sz);
        lean_emit_tuple_type(frf, ret_parts, ret_parts_cnt);
        fclose(frf);

        fprintf(mf, "-- wky-src: %s:%u:%u fn=%s\n",
                spec_mod->source_file ? spec_mod->source_file : "<wky>",
                fn->line, fn->col ? fn->col : 1u, fn->name);
        fprintf(mf, "def %s_pre", fn->name);
        for (uint32_t i = 0; i < pc; ++i)
            fprintf(mf, " (%s%s : %s)",
                    lean_dx_uses_var(req_n, fn->params[i].name) ? "" : "_",
                    fn->params[i].name, lean_type_str(spec_mod, fn->params[i].type, tbuf));
        fputs(" : Prop :=\n  ", mf);
        emit_lean_prop(mf, req_n);
        fputs("\n\n", mf);

        if (has_ok || has_err_outcome) {
            fprintf(mf, "def %s_ok_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i) {
                int used = (fn->ensures_expr && has_ok)
                               ? (lean_dx_uses_var(ens_n, fn->params[i].name) || lean_dx_uses_var(ok_n, fn->params[i].name))
                               : lean_dx_uses_var(has_ok ? ok_n : ens_n, fn->params[i].name);
                fprintf(mf, " (%s%s : %s)", used ? "" : "_",
                        fn->params[i].name, lean_type_str(spec_mod, fn->params[i].type, tbuf));
            }
            for (uint32_t m = 0; m < mut_cnt; ++m) {
                const char *pnm = ok_qvars[pc + m].name;
                int used = (fn->ensures_expr && has_ok)
                               ? (lean_dx_uses_var(ens_n, pnm) || lean_dx_uses_var(ok_n, pnm))
                               : lean_dx_uses_var(has_ok ? ok_n : ens_n, pnm);
                fprintf(mf, " (%s%s : %s)", used ? "" : "_",
                        pnm, lean_type_str(spec_mod, fn->params[mut_idx[m]].type, tbuf));
            }
            int r_used = (fn->ensures_expr && has_ok)
                             ? (lean_dx_uses_var(ens_n, "ret") || lean_dx_uses_var(ok_n, "ret"))
                             : lean_dx_uses_var(has_ok ? ok_n : ens_n, "ret");
            fprintf(mf, " (%sret : %s) : Prop :=\n  ", r_used ? "" : "_", ok_ts);
            if (fn->ensures_expr && has_ok) {
                fputc('(', mf); emit_lean_prop(mf, ens_n); fputs(" ∧ ", mf); emit_lean_prop(mf, ok_n); fputc(')', mf);
            } else if (has_ok) emit_lean_prop(mf, ok_n);
            else emit_lean_prop(mf, ens_n);
            fputs("\n\n", mf);
        }
        if (has_err_outcome) {
            fprintf(mf, "def %s_err_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i)
                fprintf(mf, " (%s%s : %s)",
                        (has_err && lean_dx_uses_var(err_n, fn->params[i].name)) ? "" : "_",
                        fn->params[i].name, lean_type_str(spec_mod, fn->params[i].type, tbuf));
            for (uint32_t m = 0; m < mut_cnt; ++m) {
                const char *pnm = err_qvars[pc + m].name;
                fprintf(mf, " (%s%s : %s)",
                        (has_err && lean_dx_uses_var(err_n, pnm)) ? "" : "_",
                        pnm, lean_type_str(spec_mod, fn->params[mut_idx[m]].type, tbuf));
            }
            fprintf(mf, " (%sret : %s) : Prop :=\n  ",
                    (has_err && lean_dx_uses_var(err_n, "ret")) ? "" : "_", err_ts);
            if (has_err) emit_lean_prop(mf, err_n);
            else fputs("True", mf);
            fputs("\n\n", mf);

            fprintf(mf, "def %s_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i)
                fprintf(mf, " (%s : %s)", fn->params[i].name, lean_type_str(spec_mod, fn->params[i].type, tbuf));
            fprintf(mf, " (res : %s) : Prop :=\n  match ", full_ret_ts);
            lean_emit_tuple_proj(mf, "res", 0, ret_parts_cnt);
            fputs(" with\n", mf);
            fprintf(mf, "  | Except.ok v => %s_ok_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
            for (uint32_t m = 0; m < mut_cnt; ++m) {
                fputc(' ', mf);
                lean_emit_tuple_proj(mf, "res", 1u + m, ret_parts_cnt);
            }
            fputs(" v\n", mf);
            fprintf(mf, "  | Except.error e => %s_err_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
            for (uint32_t m = 0; m < mut_cnt; ++m) {
                fputc(' ', mf);
                lean_emit_tuple_proj(mf, "res", 1u + m, ret_parts_cnt);
            }
            fputs(" e\n\n", mf);
        } else if (mut_cnt > 0) {
            fprintf(mf, "def %s_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i)
                fprintf(mf, " (%s : %s)", fn->params[i].name, lean_type_str(spec_mod, fn->params[i].type, tbuf));
            fprintf(mf, " (res : %s) : Prop :=\n", full_ret_ts);
            if (include_base_ret) {
                fputs("  let ret := ", mf);
                lean_emit_tuple_proj(mf, "res", 0, ret_parts_cnt);
                fputc('\n', mf);
            }
            for (uint32_t m = 0; m < mut_cnt; ++m) {
                fprintf(mf, "  let %s := ", ok_qvars[pc + m].name);
                lean_emit_tuple_proj(mf, "res", (include_base_ret ? 1u : 0u) + m, ret_parts_cnt);
                fputc('\n', mf);
            }
            fputs("  ", mf);
            if (has_ok) {
                fprintf(mf, "%s_ok_post", fn->name);
                for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
                for (uint32_t m = 0; m < mut_cnt; ++m) fprintf(mf, " %s", ok_qvars[pc + m].name);
                fputs(include_base_ret ? " ret" : " ()", mf);
            } else {
                emit_lean_prop(mf, ens_n);
            }
            fputs("\n\n", mf);
        } else {
            fprintf(mf, "def %s_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i) {
                int used = has_ok || lean_dx_uses_var(ens_n, fn->params[i].name);
                fprintf(mf, " (%s%s : %s)", used ? "" : "_",
                        fn->params[i].name, lean_type_str(spec_mod, fn->params[i].type, tbuf));
            }
            int r_used = has_ok || lean_dx_uses_var(ens_n, "ret");
            fprintf(mf, " (%sret : %s) : Prop :=\n  ", r_used ? "" : "_", ok_ts);
            if (has_ok) {
                fprintf(mf, "%s_ok_post", fn->name);
                for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
                fputs(" ret", mf);
            } else {
                emit_lean_prop(mf, ens_n);
            }
            fputs("\n\n", mf);
        }

        fprintf(mf, "def %s_spec_ok (impl :", fn->name);
        for (uint32_t i = 0; i < pc; ++i)
            fprintf(mf, " %s →", lean_type_str(spec_mod, fn->params[i].type, tbuf));
        fprintf(mf, " %s) : Prop :=\n  ", full_ret_ts);
        if (pc > 0) {
            fputs("∀", mf);
            for (uint32_t i = 0; i < pc; ++i)
                fprintf(mf, " (%s : %s)", fn->params[i].name, lean_type_str(spec_mod, fn->params[i].type, tbuf));
            fputs(", ", mf);
        }
        fprintf(mf, "%s_pre", fn->name);
        for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
        fprintf(mf, " → %s_post", fn->name);
        for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
        fprintf(mf, " (impl");
        for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
        fputs(")\n\n", mf);

        if (!fn->unique_mod_expr) {
            fprintf(mf, "def %s_unique : Prop :=\n  ∀", fn->name);
            for (uint32_t i = 0; i < pc; ++i)
                fprintf(mf, " (%s : %s)", fn->params[i].name, lean_type_str(spec_mod, fn->params[i].type, tbuf));
            fprintf(mf, " (y1 y2 : %s), %s_pre", full_ret_ts, fn->name);
            for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
            fprintf(mf, " → %s_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
            fprintf(mf, " y1 → %s_post", fn->name);
            for (uint32_t i = 0; i < pc; ++i) fprintf(mf, " %s", fn->params[i].name);
            fputs(" y2 → y1 = y2\n\n", mf);
        }
        free(full_ret_ts);
        emitted++;
    }
    fclose(mf);

    /* Assemble final Challenge.lean: header -> structs -> spec fns -> boundaries -> end. */
    char *body = NULL;
    size_t body_sz = 0;
    FILE *out = open_memstream(&body, &body_sz);
    if (!out) {
        free(defs_body); free(spec_body); free(structs.items);
        snprintf(err_buf, err_cap, "open_memstream failed in lean_export");
        return 0;
    }
    fprintf(out, "namespace Whisky.Challenge\n");
    fprintf(out, "/- CheckerVersionID: %u cpc_tree=%s -/\n\n",
            WKY_MIR_CHECKER_VERSION, WKY_CPC_TREE_SHA256);
    for (uint32_t si = 0; si < structs.count; ++si) {
        const MirStruct *st = structs.items[si];
        char fbuf[160];
        fprintf(out, "structure %s where\n", st->name);
        for (uint32_t fi = 0; fi < st->field_count; ++fi)
            fprintf(out, "  %s : %s\n", st->fields[fi].name,
                    lean_type_str(spec_mod, st->fields[fi].type, fbuf));
        fputs("  deriving Inhabited, DecidableEq\n\n", out);
    }
    if (spec_body && spec_sz > 0) fwrite(spec_body, 1, spec_sz, out);
    if (defs_body && defs_sz > 0) fwrite(defs_body, 1, defs_sz, out);
    fputs("end Whisky.Challenge\n", out);
    fclose(out);

    free(defs_body);
    free(spec_body);
    free(structs.items);

    still_sha256_hex((const unsigned char *)body, body_sz, out_digest_hex);
    if (out_path) {
        FILE *wf = fopen(out_path, "w");
        if (!wf) {
            free(body);
            snprintf(err_buf, err_cap, "cannot write Lean challenge file '%s'", out_path);
            return 0;
        }
        fprintf(wf, "-- Auto-generated by Whisky wky-lean-export (DO NOT EDIT)\n"
                    "-- ChallengeSHA256: %s\n"
                    "-- Boundaries: %u\n\n", out_digest_hex, emitted);
        fputs(body, wf);
        if (fclose(wf) != 0) {
            free(body);
            snprintf(err_buf, err_cap, "failed closing Lean challenge file '%s'", out_path);
            return 0;
        }
    }
    free(body);
    return 1;
}
