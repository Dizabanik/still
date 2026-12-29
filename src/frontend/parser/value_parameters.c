#include "internal.h"
#include "still/delta_check.h"
#include <ctype.h>
#include <inttypes.h>

int parser_is_value_parameter(Parser *p, const char *name) {
    int index = parser_type_parameter_index(p, name);
    return index >= 0 && (p->value_parameters & (1u << index));
}

int parser_generic_parameters(Parser *p, char **names, unsigned *values, const char *description) {
    *values = 0;
    parser_consume(p, TOK_LANGLE, "Expected '<' before generic parameters");
    int count = 0;
    do {
        if (count == 8) {
            parser_report_error_code(p, STILL_E_ARITY, "%s", description);
            break;
        }
        int comptime = parser_keyword(p, "comptime");
        if (comptime) parser_advance(p);
        if (p->cur.type == TOK_U64) {
            *values |= 1u << count;
            parser_advance(p);
        } else if (comptime || p->cur.type != TOK_IDENTIFIER) {
            parser_report_error_code(p, STILL_E_TYPE, "compile-time value parameters must have type u64");
            break;
        }
        const char *name = p->cur.text;
        parser_consume(p, TOK_IDENTIFIER, "Expected generic parameter name");
        if (p->had_error) break;
        for (int i = 0; i < count; ++i)
            if (!strcmp(names[i], name))
                parser_report_error_code(p, STILL_E_SCOPE, "duplicate %s parameter '%s'",
                    (*values & (1u << count)) ? "value" : "type", name);
        names[count++] = (char *)name;
        if (p->cur.type != TOK_COMMA) break;
        parser_advance(p);
    } while (!p->had_error);
    parser_consume_type_end(p);
    return count;
}

static ValueExpr *new_value(Parser *p, ValueExprKind kind, uint64_t value, const char *key) {
    ValueExpr *expr = arena_alloc(p->arena, sizeof(*expr));
    *expr = (ValueExpr){.kind = kind, .value = value, .key = key};
    return expr;
}

static ValueExpr *literal(Parser *p, uint64_t value) {
    char text[32];
    snprintf(text, sizeof(text), "%" PRIu64, value);
    return new_value(p, VALUE_LITERAL, value, arena_strdup(p->arena, text));
}

static int read_uint(const char *text, uint64_t *value) {
    unsigned base = 10;
    if (text[0] == '0') {
        if (text[1] == 'x' || text[1] == 'X') { base = 16; text += 2; }
        else if (text[1] == 'o' || text[1] == 'O') { base = 8; text += 2; }
        else if (text[1] == 'b' || text[1] == 'B') { base = 2; text += 2; }
    }
    *value = 0;
    int digits = 0;
    for (; *text; ++text) {
        if (*text == '_') continue;
        unsigned char ch = (unsigned char)*text;
        unsigned digit = isdigit(ch) ? (unsigned)(ch - '0') : (unsigned)(tolower(ch) - 'a' + 10);
        if (digit >= base || *value > (UINT64_MAX - digit) / base) return 0;
        *value = *value * base + digit;
        ++digits;
    }
    return digits > 0;
}

static ValueExpr *parse_value(Parser *, unsigned, unsigned);

static ValueExpr *parse_atom(Parser *p, unsigned depth) {
    if (depth >= 64) {
        parser_report_error_code(p, STILL_E_TYPE, "compile-time value expression is nested too deeply");
        return NULL;
    }
    if (p->cur.type == TOK_LPAREN) {
        parser_advance(p);
        ValueExpr *expr = parse_value(p, 0, depth + 1);
        parser_consume(p, TOK_RPAREN, "Expected ')' in compile-time value expression");
        return expr;
    }
    if (p->cur.type == TOK_INT_LIT) {
        uint64_t value;
        if (!read_uint(p->cur.text, &value))
            parser_report_error_code(p, STILL_E_TYPE, "compile-time integer literal is outside u64");
        parser_advance(p);
        return literal(p, value);
    }
    if (parser_keyword(p, "alignof")) {
        parser_advance(p);
        parser_consume(p, TOK_LPAREN, "Expected '(' after alignof");
        size_t start = p->cur.pos;
        Type *type = parser_type(p);
        size_t end = p->cur.pos;
        parser_consume(p, TOK_RPAREN, "Expected ')' after alignment type");
        if (p->had_error || end < start || end - start > 4096) return NULL;
        char *name = arena_alloc(p->arena, end - start + 1);
        memcpy(name, p->lexer->src + start, end - start);
        name[end - start] = 0;
        ValueExpr *expr = new_value(p, VALUE_ALIGNOF, 0, parser_qualified_name(p, "alignof(", name, ")"));
        expr->type = type;
        return expr;
    }
    if (p->cur.type == TOK_IDENTIFIER) {
        const char *name = p->cur.text;
        parser_advance(p);
        int colon = p->cur.type == TOK_COLON && lexer_peek(p->lexer).type == TOK_COLON;
        if (colon || p->cur.type == TOK_DOT) {
            parser_advance(p);
            if (colon) parser_advance(p);
            const char *member = p->cur.text;
            parser_consume(p, TOK_IDENTIFIER, "Expected associated constant name");
            if (p->had_error) return NULL;
            ValueExpr *expr = new_value(p, VALUE_ASSOCIATED, 0, parser_qualified_name(p, name, "::", member));
            expr->qualifier = name;
            expr->member = member;
            uint64_t value;
            if (parser_value_evaluate(p, expr, &value)) return literal(p, value);
            if (colon && (p->reading_interface || parser_type_parameter_index(p, name) >= 0)) return expr;
        } else {
            if (parser_is_value_parameter(p, name)) {
                Type *bound = parser_type_binding(p, name);
                if (bound && bound->is_const_param && !bound->value_expr) return literal(p, bound->const_val);
                return new_value(p, VALUE_PARAMETER, 0, name);
            }
            ASTNode *decl = parser_find_decl(p, name);
            if (decl && (decl->type == NODE_VAR_DECL || decl->type == NODE_CONST_DECL) &&
                decl->data.var_decl.is_const && decl->data.var_decl.init && decl->data.var_decl.init->type == NODE_LITERAL) {
                ASTNode *init = decl->data.var_decl.init;
                TypeKind kind = init->data_type->kind;
                if (kind >= TYPE_I8 && kind <= TYPE_U64 &&
                    (kind == TYPE_U64 || init->data.literal.i64_val >= 0))
                    return literal(p, (uint64_t)init->data.literal.i64_val);
            }
        }
        parser_report_error_code(p, STILL_E_TYPE, "array length or generic argument '%s' must be a nonnegative compile-time integer", name);
        return NULL;
    }
    parser_report_error(p, "Expected a compile-time integer expression");
    return NULL;
}

static unsigned precedence(TokenType op) {
    if (op == TOK_PLUS || op == TOK_MINUS) return 1;
    if (op == TOK_STAR || op == TOK_SLASH || op == TOK_PERCENT) return 2;
    return 0;
}

static ValueExpr *parse_value(Parser *p, unsigned minimum, unsigned depth) {
    ValueExpr *left = parse_atom(p, depth);
    while (!p->had_error && left && precedence(p->cur.type) > minimum) {
        Token op = p->cur;
        parser_advance(p);
        ValueExpr *right = parse_value(p, precedence(op.type), depth + 1);
        if (!right) return NULL;
        ValueExprKind kind = op.type == TOK_PLUS ? VALUE_ADD : op.type == TOK_MINUS ? VALUE_SUB :
            op.type == TOK_STAR ? VALUE_MUL : op.type == TOK_SLASH ? VALUE_DIV : VALUE_REM;
        if ((kind == VALUE_ADD || kind == VALUE_MUL) && strcmp(left->key, right->key) > 0) {
            ValueExpr *tmp = left;
            left = right;
            right = tmp;
        }
        size_t length = strlen(left->key) + strlen(right->key) + 4;
        if (length > 4096) {
            parser_report_error_code(p, STILL_E_TYPE, "compile-time value expression is too large");
            return NULL;
        }
        char *key = arena_alloc(p->arena, length);
        snprintf(key, length, "(%s%c%s)", left->key, op.text[0], right->key);
        ValueExpr *combined = new_value(p, kind, 0, key);
        combined->left = left;
        combined->right = right;
        uint64_t value;
        left = parser_value_evaluate(p, combined, &value) ? literal(p, value) : combined;
    }
    return left;
}

ValueExpr *parser_value_expression(Parser *p) {
    return parse_value(p, 0, 0);
}

static uint64_t value_alignof(Parser *p, const Type *type, unsigned depth) {
    if (!type || depth >= 64) return 0;
    switch (type->kind) {
    case TYPE_VOID: case TYPE_BOOL: case TYPE_CHAR: case TYPE_I8: case TYPE_U8: return 1;
    case TYPE_I16: case TYPE_U16: case TYPE_F16: case TYPE_BF16: return 2;
    case TYPE_I32: case TYPE_U32: case TYPE_F32: return 4;
    case TYPE_I64: case TYPE_U64: case TYPE_F64: case TYPE_OWNER: case TYPE_HEAP:
    case TYPE_SHARED: case TYPE_ATOMIC_SHARED: case TYPE_ATOMIC: case TYPE_PTR: case TYPE_AMP:
    case TYPE_REF: case TYPE_SLICE: case TYPE_VEC: case TYPE_CALLBACK: return 8;
    case TYPE_I128: case TYPE_U128: return 16;
    case TYPE_ARRAY: case TYPE_OPTION:
        return value_alignof(p, type->inner, depth + 1);
    case TYPE_RESULT: {
        uint64_t ok = value_alignof(p, type->inner, depth + 1);
        uint64_t err = value_alignof(p, type->error, depth + 1);
        return ok && err ? (ok > err ? ok : err) : 0;
    }
    case TYPE_ENUM:
        for (int i = 0; i < p->enum_count; ++i) {
            if (strcmp(type->name, p->enums[i].name)) continue;
            for (int j = 0; j < p->enums[i].variant_count; ++j)
                if (p->enums[i].variants[j].payload_count) return 8;
            return 4;
        }
        return 0;
    case TYPE_STRUCT: {
        Type *bound = parser_type_binding(p, type->name);
        if (bound && bound != type) return value_alignof(p, bound, depth + 1);
        for (int i = 0; i < p->struct_name_count; ++i) {
            if (strcmp(type->name, p->struct_names[i])) continue;
            ASTNode *struct_node = p->struct_nodes[i];
            if (struct_node->data.struct_decl.is_c_layout || !struct_node->data.struct_decl.is_complete)
                return 0;
            uint64_t alignment = struct_node->data.struct_decl.align_bytes > 0
                ? (uint64_t)struct_node->data.struct_decl.align_bytes : 1;
            for (ASTNode *field = struct_node->data.struct_decl.fields; field; field = field->next) {
                uint64_t a = value_alignof(p, field->data_type, depth + 1);
                if (!a) return 0;
                if (a > alignment) alignment = a;
            }
            return alignment;
        }
        return 0;
    }
    default:
        return 0;
    }
}

static int associated_value(Parser *p, const ValueExpr *expr, uint64_t *out) {
    const char *owner = expr->qualifier;
    const ASTNode *impl = p->active_impl;
    int requirement = impl && impl->type == NODE_IMPL_BLOCK && impl->data.impl.interface_name &&
        !strcmp(impl->data.impl.interface_name, owner);
    Type *bound = parser_type_binding(p, owner);
    if (requirement) owner = impl->data.impl.struct_name;
    else if (bound && bound->name) {
        owner = bound->name;
        parser_require_impls(p, owner);
    }
    const char *name = parser_qualified_name(p, owner, "__", expr->member);
    ASTNode *decl = parser_associated_constant(p, name);
    if (!decl || !decl->data.var_decl.init || decl->data.var_decl.init->type != NODE_LITERAL) return 0;
    if (!requirement && !wky_member_visible(decl, p->cur_module)) {
        parser_report_error_code(p, STILL_E_SCOPE, "private associated constant in compile-time expression");
        return 0;
    }
    ASTNode *init = decl->data.var_decl.init;
    TypeKind kind = init->data_type->kind;
    if (kind < TYPE_I8 || kind > TYPE_U64 || (kind != TYPE_U64 && init->data.literal.i64_val < 0))
        return 0;
    *out = (uint64_t)init->data.literal.i64_val;
    return 1;
}

int parser_value_evaluate(Parser *p, const ValueExpr *expr, uint64_t *out) {
    if (!expr || p->had_error) return 0;
    if (expr->kind == VALUE_LITERAL) { *out = expr->value; return 1; }
    if (expr->kind == VALUE_ASSOCIATED) return associated_value(p, expr, out);
    if (expr->kind == VALUE_ALIGNOF) {
        *out = value_alignof(p, expr->type, 0);
        return *out != 0;
    }
    if (expr->kind == VALUE_PARAMETER) {
        Type *binding = parser_type_binding(p, expr->key);
        if (!binding || !binding->is_const_param || binding->value_expr) return 0;
        *out = binding->const_val;
        return 1;
    }
    uint64_t left, right;
    if (!parser_value_evaluate(p, expr->left, &left) ||
        !parser_value_evaluate(p, expr->right, &right)) return 0;
    switch (expr->kind) {
    case VALUE_ADD:
        if (!__builtin_add_overflow(left, right, out)) return 1;
        break;
    case VALUE_SUB:
        if (left >= right) { *out = left - right; return 1; }
        break;
    case VALUE_MUL:
        if (!__builtin_mul_overflow(left, right, out)) return 1;
        break;
    case VALUE_DIV:
    case VALUE_REM:
        if (right) { *out = expr->kind == VALUE_DIV ? left / right : left % right; return 1; }
        parser_report_error_code(p, STILL_E_TYPE, "division by zero in compile-time expression '%s'", expr->key);
        return 0;
    default:
        return 0;
    }
    parser_report_error_code(p, STILL_E_TYPE, "negative result or u64 overflow in compile-time expression '%s'", expr->key);
    return 0;
}

long parser_value_size(Parser *p, const ValueExpr *expr) {
    uint64_t value;
    if (!parser_value_evaluate(p, expr, &value)) return 0;
    if (value > LONG_MAX) {
        parser_report_error_code(p, STILL_E_TYPE, "array length '%s' exceeds the supported size", expr->key);
        return 0;
    }
    return (long)value;
}

Type *parser_value_argument(Parser *p) {
    ValueExpr *value = parser_value_expression(p);
    Type *type = arena_alloc(p->arena, sizeof(*type));
    *type = (Type){.kind = TYPE_U64, .is_const_param = 1};
    if (!parser_value_evaluate(p, value, &type->const_val)) type->value_expr = value;
    return type;
}

int parser_generic_arguments(Parser *p, Type **arguments, const char *description) {
    parser_consume(p, TOK_LANGLE, "Expected '<' before generic arguments");
    int count = 0;
    while (!p->had_error && p->cur.type != TOK_RANGLE && p->cur.type != TOK_SHR &&
           p->cur.type != TOK_REQ && p->cur.type != TOK_EOF) {
        if (count == 8) {
            parser_report_error_code(p, STILL_E_ARITY, "%s", description);
            break;
        }
        Token first = p->cur;
        if (first.type == TOK_LPAREN) {
            Lexer look = *p->lexer;
            do { first = lexer_next(&look); } while (first.type == TOK_LPAREN);
        }
        int value = first.type == TOK_INT_LIT ||
            (first.type == TOK_IDENTIFIER && parser_is_value_parameter(p, first.text));
        arguments[count++] = value ? parser_value_argument(p) : parser_type(p);
        if (p->cur.type != TOK_COMMA) break;
        parser_advance(p);
    }
    parser_consume_type_end(p);
    return count;
}

ValueConstraint *parser_value_constraint(Parser *p) {
    Token start = p->cur;
    ValueConstraint *constraint = arena_alloc(p->arena, sizeof(*constraint));
    constraint->file = p->cur_module;
    constraint->line = start.line;
    if (parser_keyword(p, "is_pow2")) {
        parser_advance(p);
        parser_consume(p, TOK_LPAREN, "Expected '(' after is_pow2");
        constraint->left = parser_value_expression(p);
        constraint->operator = "is_pow2";
        parser_consume(p, TOK_RPAREN, "Expected ')' after is_pow2 operand");
        return constraint;
    }
    constraint->left = parser_value_expression(p);
    switch (p->cur.type) {
    case TOK_LANGLE: case TOK_RANGLE: case TOK_LEQ: case TOK_REQ: case TOK_ISEQ: case TOK_NOTEQ:
        constraint->operator = p->cur.text;
        parser_advance(p);
        break;
    default:
        parser_report_error_code(p, STILL_E_TYPE, "Expected a comparison in value constraint");
        return constraint;
    }
    constraint->right = parser_value_expression(p);
    return constraint;
}

static int value_comparison(uint64_t left, const char *op, uint64_t right) {
    if (!strcmp(op, "is_pow2")) return left && !(left & (left - 1));
    if (!strcmp(op, "==")) return left == right;
    if (!strcmp(op, "!=")) return left != right;
    if (!strcmp(op, "<")) return left < right;
    if (!strcmp(op, "<=")) return left <= right;
    if (!strcmp(op, ">")) return left > right;
    return left >= right;
}

int parser_evaluate_value_constraint(Parser *p, const ValueConstraint *c, int *out) {
    uint64_t left, right = 0;
    if (!parser_value_evaluate(p, c->left, &left) ||
        (c->right && !parser_value_evaluate(p, c->right, &right))) return 0;
    *out = value_comparison(left, c->operator, right);
    return 1;
}

static const char *constraint_text(Parser *p, const ValueConstraint *c) {
    if (!c->right) return parser_qualified_name(p, "is_pow2(", c->left->key, ")");
    return parser_qualified_name(p, c->left->key, " ",
        parser_qualified_name(p, c->operator, " ", c->right->key));
}

int parser_check_value_constraints(Parser *p, const ValueConstraint *list, const char *instance) {
    for (const ValueConstraint *c = list; c && !p->had_error; c = c->next) {
        uint64_t left, right = 0;
        if (!parser_value_evaluate(p, c->left, &left) ||
            (c->right && !parser_value_evaluate(p, c->right, &right))) {
            if (!p->had_error)
                parser_report_error_code(p, STILL_E_TYPE, "unresolved value constraint on '%s'", instance);
            return 0;
        }
        if (!value_comparison(left, c->operator, right)) {
            parser_report_error_code(p, STILL_E_TYPE, "%s violates 'where %s' (%s:%d)",
                                     instance, constraint_text(p, c), c->file, c->line);
            return 0;
        }
    }
    return !p->had_error;
}

void parser_validate_value_constraints(Parser *p, const ValueConstraint *list, int count) {
    uint64_t lower[8] = {0}, upper[8];
    unsigned powers_of_two = 0;
    int needs_solver = 0;
    for (int i = 0; i < count; ++i) upper[i] = UINT64_MAX;
    for (const ValueConstraint *c = list; c && !p->had_error; c = c->next) {
        unsigned i;
        uint64_t left, right = 0;
        int lhs_literal = parser_value_evaluate(p, c->left, &left);
        int rhs_literal = !c->right || parser_value_evaluate(p, c->right, &right);
        if (lhs_literal && rhs_literal) {
            if (!value_comparison(left, c->operator, right))
                parser_report_error_code(p, STILL_E_TYPE, "unsatisfiable 'where %s'", constraint_text(p, c));
            continue;
        }
        const ValueExpr *symbol = c->left;
        const char *op = c->operator;
        if (lhs_literal && c->right) {
            symbol = c->right;
            right = left;
            if (!strcmp(op, "<")) op = ">";
            else if (!strcmp(op, ">")) op = "<";
            else if (!strcmp(op, "<=")) op = ">=";
            else if (!strcmp(op, ">=")) op = "<=";
        } else if (!rhs_literal) {
            needs_solver = 1;
            continue;
        }
        if (symbol->kind != VALUE_PARAMETER) {
            needs_solver = 1;
            continue;
        }
        if (!strcmp(op, "!=")) needs_solver = 1;
        int index = parser_type_parameter_index(p, symbol->key);
        if (index < 0 || index >= count) continue;
        i = (unsigned)index;
        if (!strcmp(op, "is_pow2")) powers_of_two |= 1u << i;
        if (!strcmp(op, "==") || !strcmp(op, ">") || !strcmp(op, ">=")) {
            if (!strcmp(op, ">") && __builtin_add_overflow(right, 1, &right)) goto impossible;
            if (right > lower[i]) lower[i] = right;
        }
        if (!strcmp(op, "==") || !strcmp(op, "<") || !strcmp(op, "<=")) {
            if (!strcmp(op, "<") && __builtin_sub_overflow(right, 1, &right)) goto impossible;
            if (right < upper[i]) upper[i] = right;
        }
        if (lower[i] <= upper[i]) continue;
impossible:
        parser_report_error_code(p, STILL_E_TYPE, "unsatisfiable value constraints on '%s' (at %s:%d)",
                                 symbol->key, c->file, c->line);
    }
    for (int i = 0; i < count && !p->had_error; ++i) {
        if (!(powers_of_two & (1u << i))) continue;
        unsigned bit = 0;
        while (bit < 64 && (UINT64_C(1) << bit) < lower[i]) ++bit;
        if (bit == 64 || (UINT64_C(1) << bit) > upper[i])
            parser_report_error_code(p, STILL_E_TYPE, "unsatisfiable power-of-two constraint on '%s'", p->type_parameters[i]);
    }
    if (needs_solver && !p->had_error) {
        char error[512] = "solver unavailable";
        int inhabited = wky_generic_domain_satisfiable(list, p->type_parameters, (unsigned)count,
                                                      p->value_parameters, error, sizeof(error));
        if (inhabited == 0) parser_report_error_code(p, STILL_E_TYPE, "unsatisfiable compile-time value constraints");
        else if (inhabited == -2)
            parser_report_error_code(p, STILL_E_TYPE, "compile-time value constraint satisfiability is unresolved: %s", error);
    }
}

const char *parser_specialize_contract(Parser *p, const char *expression) {
    if (!expression || !p->value_parameters || !p->type_bindings) return expression;
    size_t size = strlen(expression);
    if (size > (SIZE_MAX - 1) / 22) return expression;
    char *result = arena_alloc(p->arena, size * 22 + 1);
    char *out = result;
    for (const char *cursor = expression; *cursor;) {
        if (isdigit((unsigned char)*cursor)) {
            do { *out++ = *cursor++; }
            while (isalnum((unsigned char)*cursor) || *cursor == '_');
            continue;
        }
        if (!isalpha((unsigned char)*cursor) && *cursor != '_') {
            *out++ = *cursor++;
            continue;
        }
        const char *start = cursor++;
        while (isalnum((unsigned char)*cursor) || *cursor == '_') ++cursor;
        size_t length = (size_t)(cursor - start);
        int index = 0;
        while (index < p->type_parameter_count &&
               (!(p->value_parameters & (1u << index)) ||
                strlen(p->type_parameters[index]) != length ||
                strncmp(start, p->type_parameters[index], length))) ++index;
        const char *before = start;
        while (before > expression && isspace((unsigned char)before[-1])) --before;
        if (index < p->type_parameter_count && (before == expression || before[-1] != '.')) {
            const char *after = cursor;
            while (isspace((unsigned char)*after)) ++after;
            if (!strncmp(after, "in", 2) && !isalnum((unsigned char)after[2]) && after[2] != '_') {
                parser_report_error_code(p, STILL_E_SCOPE, "quantifier index '%s' shadows a compile-time value",
                                         p->type_parameters[index]);
                return expression;
            }
            out += sprintf(out, "%" PRIu64, p->type_bindings[index]->const_val);
        } else {
            memcpy(out, start, length);
            out += length;
        }
    }
    *out = '\0';
    return result;
}
