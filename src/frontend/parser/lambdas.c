#include "internal.h"
#include <ctype.h>

static int is_lambda_clause_kw(const char *w) {
    return w && (!strcmp(w, "requires") || !strcmp(w, "ensures"));
}

static Type *make_void_type(Parser *p) {
    Type *vt = arena_alloc(p->arena, sizeof(*vt));
    vt->kind = TYPE_VOID;
    return vt;
}

static int type_is_definitely_view(Parser *p, Type *t, int depth) {
    if (!t || depth > 16) return 0;
    if (t->kind == TYPE_REF || t->kind == TYPE_SLICE || t->kind == TYPE_STRIDE) return 1;
    if (t->kind == TYPE_OPTION) return type_is_definitely_view(p, t->inner, depth + 1);
    if (t->kind == TYPE_RESULT)
        return type_is_definitely_view(p, t->inner, depth + 1) ||
               type_is_definitely_view(p, t->error, depth + 1);
    if (t->kind == TYPE_ARRAY) return type_is_definitely_view(p, t->inner, depth + 1);
    if (t->kind == TYPE_STRUCT && t->name) {
        for (int i = 0; i < p->struct_name_count; ++i) {
            if (!strcmp(p->struct_names[i], t->name)) {
                ASTNode *sd = p->struct_nodes[i];
                if (sd && sd->data.struct_decl.is_view) return 1;
                for (ASTNode *f = sd ? sd->data.struct_decl.fields : NULL; f; f = f->next)
                    if (type_is_definitely_view(p, f->data_type, depth + 1)) return 1;
                break;
            }
        }
    }
    return 0;
}

static int type_is_definitely_non_copy(Parser *p, Type *t, int depth) {
    if (!t || depth > 16) return 0;
    switch (t->kind) {
    case TYPE_VEC:
    case TYPE_OWNER:
    case TYPE_HEAP:
    case TYPE_SHARED:
    case TYPE_ATOMIC_SHARED:
    case TYPE_ATOMIC:
    case TYPE_BOX_LAMBDA:
    case TYPE_RESOURCE:
        return 1;
    case TYPE_REF:
    case TYPE_SLICE:
    case TYPE_STRIDE:
        return t->origin_access == 2;
    case TYPE_ARRAY:
    case TYPE_OPTION:
        return type_is_definitely_non_copy(p, t->inner, depth + 1);
    case TYPE_RESULT:
        return type_is_definitely_non_copy(p, t->inner, depth + 1) ||
               type_is_definitely_non_copy(p, t->error, depth + 1);
    case TYPE_STRUCT:
        if (t->name) {
            for (int i = 0; i < p->struct_name_count; ++i) {
                if (!strcmp(p->struct_names[i], t->name)) {
                    ASTNode *sd = p->struct_nodes[i];
                    if (sd && (sd->data.struct_decl.is_unique || sd->data.struct_decl.is_opaque ||
                               sd->data.struct_decl.destructor))
                        return 1;
                    for (ASTNode *f = sd ? sd->data.struct_decl.fields : NULL; f; f = f->next)
                        if (type_is_definitely_non_copy(p, f->data_type, depth + 1)) return 1;
                    break;
                }
            }
        }
        return 0;
    default:
        return 0;
    }
}

static int is_ident_char(char c) {
    return isalnum((unsigned char)c) || c == '_';
}

/* Rewrite standalone capture identifiers in a lambda's requires/ensures clauses
 * to `__self.<name>` or `(*__self.<name>)`, respecting parameter shadowing. */
static const char *rewrite_lambda_contract(Parser *p, const char *raw,
                                           LambdaCapture *caps, ASTNode *params) {
    if (!raw || !*raw || !caps) return raw;
    size_t len = strlen(raw);
    size_t cap = len * 2 + 64;
    char *out = arena_alloc(p->arena, cap);
    size_t oi = 0;
    for (size_t i = 0; i < len;) {
        if (raw[i] == '"' || raw[i] == '\'') {
            char q = raw[i];
            if (oi + 2 >= cap) { cap *= 2; char *g = arena_alloc(p->arena, cap); memcpy(g, out, oi); out = g; }
            out[oi++] = raw[i++];
            while (i < len) {
                if (oi + 2 >= cap) { cap *= 2; char *g = arena_alloc(p->arena, cap); memcpy(g, out, oi); out = g; }
                if (raw[i] == '\\' && i + 1 < len) { out[oi++] = raw[i++]; out[oi++] = raw[i++]; continue; }
                char ch = raw[i++];
                out[oi++] = ch;
                if (ch == q) break;
            }
            continue;
        }
        if (isalpha((unsigned char)raw[i]) || raw[i] == '_') {
            size_t s = i;
            while (i < len && is_ident_char(raw[i])) i++;
            size_t wl = i - s;
            int is_member = (s > 0 && raw[s - 1] == '.');
            int shadowed = 0;
            if (!is_member) {
                for (ASTNode *a = params; a; a = a->next) {
                    if (a->data.var_decl.name && strlen(a->data.var_decl.name) == wl &&
                        !strncmp(a->data.var_decl.name, raw + s, wl)) {
                        shadowed = 1;
                        break;
                    }
                }
            }
            LambdaCapture *hit = NULL;
            if (!is_member && !shadowed) {
                for (LambdaCapture *c = caps; c; c = c->next) {
                    if (c->name && strlen(c->name) == wl && !strncmp(c->name, raw + s, wl)) {
                        hit = c;
                        break;
                    }
                }
            }
            if (hit) {
                const char *prefix = (hit->kind == LAMBDA_CAP_REF || hit->kind == LAMBDA_CAP_MUT)
                                         ? "(*__self." : "__self.";
                const char *suffix = (hit->kind == LAMBDA_CAP_REF || hit->kind == LAMBDA_CAP_MUT)
                                         ? ")" : "";
                size_t need = strlen(prefix) + wl + strlen(suffix) + 1;
                if (oi + need >= cap) {
                    cap = (cap + need) * 2;
                    char *g = arena_alloc(p->arena, cap);
                    memcpy(g, out, oi);
                    out = g;
                }
                size_t pl = strlen(prefix);
                memcpy(out + oi, prefix, pl); oi += pl;
                memcpy(out + oi, raw + s, wl); oi += wl;
                size_t sl = strlen(suffix);
                if (sl) { memcpy(out + oi, suffix, sl); oi += sl; }
            } else {
                if (oi + wl + 1 >= cap) {
                    cap = (cap + wl) * 2;
                    char *g = arena_alloc(p->arena, cap);
                    memcpy(g, out, oi);
                    out = g;
                }
                memcpy(out + oi, raw + s, wl);
                oi += wl;
            }
            continue;
        }
        if (oi + 2 >= cap) { cap *= 2; char *g = arena_alloc(p->arena, cap); memcpy(g, out, oi); out = g; }
        out[oi++] = raw[i++];
    }
    out[oi] = '\0';
    return out;
}

int parser_looks_like_lambda(Parser *p) {
    if (p->cur.type != TOK_LBRACKET) return 0;
    Lexer look = *p->lexer;
    int bdepth = 1, pdepth = 0, cdepth = 0;
    for (;;) {
        Token t = lexer_next(&look);
        if (t.type == TOK_EOF || t.type == TOK_ERROR) return 0;
        if (t.type == TOK_LBRACKET) bdepth++;
        else if (t.type == TOK_RBRACKET) {
            bdepth--;
            if (bdepth == 0) {
                Token next = lexer_next(&look);
                return next.type == TOK_LPAREN;
            }
        } else if (t.type == TOK_LPAREN) pdepth++;
        else if (t.type == TOK_RPAREN) {
            if (pdepth == 0) return 0;
            pdepth--;
        } else if (t.type == TOK_LBRACE) cdepth++;
        else if (t.type == TOK_RBRACE) {
            if (cdepth == 0) return 0;
            cdepth--;
        } else if (t.type == TOK_SEMICOLON && cdepth == 0) {
            return 0;
        }
    }
}

static void record_pending_lambda_decl(Parser *p, ASTNode *decl) {
    if (!decl) return;
    if (PARSER_GROW(p, pending_lambda_decls, p->pending_lambda_count + 1))
        p->pending_lambda_decls[p->pending_lambda_count++] = decl;
}

void parser_flush_pending_lambdas(Parser *p) {
    if (!p->prog_tail || p->pending_lambda_count <= 0) return;
    for (int i = 0; i < p->pending_lambda_count; ++i) {
        ASTNode *d = p->pending_lambda_decls[i];
        d->next = NULL;
        **p->prog_tail = d;
        *p->prog_tail = &d->next;
    }
    p->pending_lambda_count = 0;
}

ASTNode *parser_lambda_struct_decl(Parser *p, const char *name) {
    if (!name || strncmp(name, "$$lambda_", 9) != 0) return NULL;
    for (int i = p->struct_name_count - 1; i >= 0; --i) {
        if (p->struct_names[i] && !strcmp(p->struct_names[i], name)) {
            ASTNode *sd = p->struct_nodes[i];
            if (sd && sd->type == NODE_STRUCT_DECL && sd->data.struct_decl.is_lambda)
                return sd;
            return NULL;
        }
    }
    return NULL;
}

int parser_is_lambda_struct_name(Parser *p, const char *name, ASTNode **decl_out) {
    ASTNode *sd = parser_lambda_struct_decl(p, name);
    if (decl_out) *decl_out = sd;
    return sd != NULL;
}

static void parse_lambda_sig_body(Parser *p, Type *out_type, TypeRequirement *out_req) {
    Type *ret_ty = parser_type(p);
    parser_consume(p, TOK_LPAREN, "Expected '(' in lambda signature type");
    Type *params[16];
    int modes[16];
    int pc = 0;
    while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
        if (pc == 16) {
            parser_report_error_code(p, STILL_E_ARITY, "lambda types support up to 16 parameters");
            break;
        }
        int mode = 0;
        if (p->cur.type == TOK_MUT) { mode = 2; parser_advance(p); }
        else if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "take")) { mode = 3; parser_advance(p); }
        else if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "out")) { mode = 4; parser_advance(p); }
        Type *pt = parser_type(p);
        if (mode == 2 && (pt->kind == TYPE_SLICE || pt->kind == TYPE_REF) && !pt->origin_access)
            pt->origin_access = 2;
        params[pc] = pt;
        modes[pc] = mode;
        pc++;
        if (p->cur.type == TOK_COMMA) parser_advance(p);
        else break;
    }
    parser_consume(p, TOK_RPAREN, "Expected ')' after lambda parameter types");
    parser_consume_type_end(p);
    int lkind = 0;
    if (p->cur.type == TOK_MUT) {
        Token nxt = lexer_peek(p->lexer);
        /* Distinguish `box_lambda<void(i32)> mut f` from `mut` modifier only when followed by ident/comma/rparen/semi/rangle */
        if (nxt.type == TOK_IDENTIFIER || nxt.type == TOK_COMMA || nxt.type == TOK_RPAREN ||
            nxt.type == TOK_SEMICOLON || nxt.type == TOK_LBRACE || nxt.type == TOK_PLUS ||
            nxt.type == TOK_ASSIGN || nxt.type == TOK_RANGLE || nxt.type == TOK_SHR) {
            lkind = 1;
            parser_advance(p);
        }
    } else if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "once")) {
        lkind = 2;
        parser_advance(p);
    }
    if (out_type) {
        out_type->kind = TYPE_BOX_LAMBDA;
        out_type->inner = ret_ty;
        out_type->lambda_kind = lkind;
        out_type->argument_count = pc;
        if (pc) {
            out_type->arguments = arena_alloc(p->arena, (size_t)pc * sizeof(*out_type->arguments));
            for (int i = 0; i < pc; ++i) {
                out_type->arguments[i] = params[i];
                out_type->fn_param_modes[i] = modes[i];
            }
        }
    }
    if (out_req) {
        out_req->is_lambda_bound = 1;
        out_req->lambda_kind = lkind;
        out_req->fn_ret = ret_ty;
        out_req->fn_param_count = pc;
        for (int i = 0; i < pc; ++i) {
            out_req->fn_params[i] = params[i];
            out_req->fn_param_modes[i] = modes[i];
        }
    }
}

Type *parser_parse_box_lambda_type(Parser *p, int has_effects, unsigned effect_mask) {
    Type *t = arena_alloc(p->arena, sizeof(*t));
    memset(t, 0, sizeof(*t));
    parser_advance(p); /* box_lambda */
    parser_advance(p); /* '<' */
    t->has_effect_bound = has_effects;
    t->effect_bound = effect_mask;
    parse_lambda_sig_body(p, t, NULL);
    return t;
}

int parser_parse_lambda_bound(Parser *p, TypeRequirement *req, int has_effects, unsigned effect_mask) {
    parser_advance(p); /* lambda */
    parser_advance(p); /* '<' */
    req->interface_name = "lambda";
    req->lambda_has_effects = has_effects;
    req->lambda_effect_mask = effect_mask;
    parse_lambda_sig_body(p, NULL, req);
    return 1;
}

static ParserSignature *find_fn_sig(Parser *p, const char *name) {
    if (!name) return NULL;
    for (int i = p->fn_sig_count - 1; i >= 0; --i) {
        if (p->fn_sigs[i].name && !strcmp(p->fn_sigs[i].name, name))
            return &p->fn_sigs[i];
    }
    return NULL;
}

static ASTNode *make_self_field_access(Parser *p, const char *self_name,
                                       const ParserLambdaCapture *cap, int line) {
    ASTNode *self_ref = arena_alloc(p->arena, sizeof(*self_ref));
    self_ref->type = NODE_VAR_REF;
    self_ref->line = line;
    self_ref->data.var_ref.name = (char *)self_name;
    Type *st = arena_alloc(p->arena, sizeof(*st));
    st->kind = TYPE_STRUCT;
    st->name = (char *)p->active_lambda->struct_name;
    self_ref->data_type = st;

    ASTNode *mem = arena_alloc(p->arena, sizeof(*mem));
    mem->type = NODE_MEMBER_ACCESS;
    mem->line = line;
    mem->data.member_access.object = self_ref;
    mem->data.member_access.member = (char *)cap->field_name;
    if (cap->kind == LAMBDA_CAP_REF || cap->kind == LAMBDA_CAP_MUT) {
        Type *rt = arena_alloc(p->arena, sizeof(*rt));
        rt->kind = TYPE_REF;
        rt->inner = cap->type;
        rt->origin_access = (cap->kind == LAMBDA_CAP_MUT) ? 2 : 0;
        mem->data_type = rt;

        ASTNode *deref = arena_alloc(p->arena, sizeof(*deref));
        deref->type = NODE_DEREF;
        deref->line = line;
        deref->data.deref.expr = mem;
        deref->data_type = cap->type;
        return deref;
    }
    mem->data_type = cap->type;
    return mem;
}

ASTNode *parser_try_rewrite_lambda_capture_ref(Parser *p, const char *name, int line) {
    ParserLambdaScope *ls = p->active_lambda;
    if (!ls || !name || !strcmp(name, ls->self_name)) return NULL;
    /* Check if shadowed by parameter or local declared inside this lambda. */
    for (int i = p->decl_count - 1; i >= ls->decl_floor; --i) {
        if (p->decls[i].name && !strcmp(p->decls[i].name, name))
            return NULL;
    }
    for (int ci = 0; ci < ls->capture_count; ++ci) {
        if (ls->captures[ci].name && !strcmp(ls->captures[ci].name, name)) {
            return make_self_field_access(p, ls->self_name, &ls->captures[ci], line);
        }
    }
    /* Reject uncaptured local variables from enclosing function(s). */
    for (int i = ls->decl_floor - 1; i >= p->fn_decl_floor; --i) {
        if (p->decls[i].name && !strcmp(p->decls[i].name, name)) {
            ASTNode *d = p->decls[i].node;
            if (d && (d->type == NODE_VAR_DECL || d->type == NODE_CONST_DECL)) {
                parser_report_error_code(p, STILL_E_SCOPE,
                    "cannot use local variable '%s' in lambda without capturing it", name);
            }
            return NULL;
        }
    }
    return NULL;
}

int parser_lambda_check_capture_mut(Parser *p, ASTNode *target) {
    ParserLambdaScope *ls = p->active_lambda;
    if (!ls || !target) return 0;
    /* Peel index / member accesses to reach the root capture expression. */
    ASTNode *cur = target;
    while (cur) {
        if (cur->type == NODE_INDEX) cur = cur->data.index.object;
        else if (cur->type == NODE_SLICE_INDEX) cur = cur->data.slice_index.object;
        else if (cur->type == NODE_MEMBER_ACCESS) {
            if (cur->data.member_access.object &&
                cur->data.member_access.object->type == NODE_VAR_REF &&
                cur->data.member_access.object->data.var_ref.name &&
                !strcmp(cur->data.member_access.object->data.var_ref.name, ls->self_name)) {
                const char *fld = cur->data.member_access.member;
                for (int ci = 0; ci < ls->capture_count; ++ci) {
                    if (!strcmp(ls->captures[ci].field_name, fld)) {
                        if (ls->captures[ci].kind == LAMBDA_CAP_REF) {
                            parser_report_error_code(p, STILL_E_TYPE,
                                "cannot mutate read-only borrowed capture '%s'", ls->captures[ci].name);
                            return 1;
                        }
                        if (ls->captures[ci].kind != LAMBDA_CAP_MUT && !ls->is_mutable) {
                            parser_report_error_code(p, STILL_E_TYPE,
                                "cannot mutate by-value capture '%s' in non-mutable lambda; add 'mutable'",
                                ls->captures[ci].name);
                            return 1;
                        }
                        return 0;
                    }
                }
            }
            cur = cur->data.member_access.object;
        } else if (cur->type == NODE_DEREF) {
            ASTNode *inner = cur->data.deref.expr;
            if (inner && inner->type == NODE_MEMBER_ACCESS &&
                inner->data.member_access.object &&
                inner->data.member_access.object->type == NODE_VAR_REF &&
                !strcmp(inner->data.member_access.object->data.var_ref.name, ls->self_name)) {
                const char *fld = inner->data.member_access.member;
                for (int ci = 0; ci < ls->capture_count; ++ci) {
                    if (!strcmp(ls->captures[ci].field_name, fld)) {
                        if (ls->captures[ci].kind == LAMBDA_CAP_REF) {
                            parser_report_error_code(p, STILL_E_TYPE,
                                "cannot mutate read-only borrowed capture '%s'", ls->captures[ci].name);
                            return 1;
                        }
                        return 0;
                    }
                }
            }
            cur = inner;
        } else {
            break;
        }
    }
    return 0;
}

void parser_note_lambda_return(Parser *p, Type *t, int is_void) {
    ParserLambdaScope *ls = p->active_lambda;
    if (!ls) return;
    if (is_void) {
        ls->has_void_return = 1;
        return;
    }
    if (!t) return;
    if (ls->ret_type_count < 16) ls->ret_types[ls->ret_type_count++] = t;
}

ASTNode *parser_try_rewrite_lambda_call(Parser *p, ASTNode *callee, ASTNode *args, int line) {
    if (!callee) return NULL;
    Type *ct = parser_deduce_node_type(p, callee);
    if (!ct) return NULL;
    if (ct->kind == TYPE_BOX_LAMBDA) {
        ASTNode *call = arena_alloc(p->arena, sizeof(*call));
        call->type = NODE_CALL;
        call->line = line;
        call->data.call.callee = callee;
        call->data.call.args = args;
        call->data_type = ct->inner;
        return call;
    }
    if (ct->kind == TYPE_STRUCT && ct->name) {
        ASTNode *sd = parser_lambda_struct_decl(p, ct->name);
        if (!sd) return NULL;
        const char *target_fn = sd->data.struct_decl.lambda_call_fn;
        int self_mode = -1;
        if (callee->type == NODE_VAR_REF && callee->data.var_ref.name &&
            p->active_lambda_substs && p->active_lambda_subst_count > 0) {
            for (int si = 0; si < p->active_lambda_subst_count; ++si) {
                if (p->active_lambda_substs[si].param_name &&
                    !strcmp(p->active_lambda_substs[si].param_name, callee->data.var_ref.name)) {
                    target_fn = p->active_lambda_substs[si].call_fn;
                    self_mode = (p->active_lambda_substs[si].req_kind == 2) ? 3
                                : ((p->active_lambda_substs[si].req_kind == 1) ? 2 : 0);
                    break;
                }
            }
        }
        ASTNode *call = arena_alloc(p->arena, sizeof(*call));
        call->type = NODE_CALL;
        call->line = line;
        ASTNode *fn_ref = arena_alloc(p->arena, sizeof(*fn_ref));
        fn_ref->type = NODE_VAR_REF;
        fn_ref->line = line;
        fn_ref->data.var_ref.name = (char *)target_fn;
        call->data.call.callee = fn_ref;
        if (self_mode >= 0 || sd->data.struct_decl.fields != NULL ||
            sd->data.struct_decl.lambda_kind == 2) {
            int lkind = sd->data.struct_decl.lambda_kind;
            callee->arg_mode = (self_mode >= 0) ? self_mode : ((lkind == 2) ? 3 : ((lkind == 1) ? 2 : 0));
            callee->next = args;
            call->data.call.args = callee;
        } else {
            call->data.call.args = args;
        }
        ParserSignature *sig = find_fn_sig(p, target_fn);
        call->data_type = sig ? sig->ret : make_void_type(p);
        return call;
    }
    return NULL;
}

ASTNode *parser_lambda(Parser *p) {
    Token start = p->cur;
    parser_advance(p); /* '[' */

    LambdaCapture *cap_head = NULL, **cap_tail = &cap_head;
    int cap_count = 0;
    int has_mut_borrow = 0;
    int has_ref_or_view = 0;
    int has_non_copy = 0;

    while (!p->had_error && p->cur.type != TOK_RBRACKET && p->cur.type != TOK_EOF) {
        if (p->cur.type == TOK_ASSIGN) {
            parser_report_error_code(p, STILL_E_TYPE,
                "implicit capture default '[=]' is not supported; list captures explicitly");
            return NULL;
        }
        if (p->cur.type == TOK_AMP) {
            Token nx = lexer_peek(p->lexer);
            if (nx.type == TOK_RBRACKET || nx.type == TOK_COMMA) {
                parser_report_error_code(p, STILL_E_TYPE,
                    "implicit capture default '[&]' is not supported; list captures explicitly");
                return NULL;
            }
        }
        LambdaCaptureKind ckind = LAMBDA_CAP_COPY;
        char *cname = NULL;
        ASTNode *init_expr = NULL;
        Type *ctype = NULL;

        if (p->cur.type == TOK_AMP) {
            parser_advance(p);
            cname = p->cur.text;
            parser_consume(p, TOK_IDENTIFIER, "Expected variable name after '&' in lambda capture");
            ckind = LAMBDA_CAP_REF;
        } else if (p->cur.type == TOK_MUT) {
            parser_advance(p);
            cname = p->cur.text;
            parser_consume(p, TOK_IDENTIFIER, "Expected variable name after 'mut' in lambda capture");
            ckind = LAMBDA_CAP_MUT;
        } else if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "take") &&
                   lexer_peek(p->lexer).type == TOK_IDENTIFIER) {
            parser_advance(p);
            cname = p->cur.text;
            parser_consume(p, TOK_IDENTIFIER, "Expected variable name after 'take' in lambda capture");
            ckind = LAMBDA_CAP_TAKE;
        } else if (p->cur.type == TOK_IDENTIFIER && lexer_peek(p->lexer).type == TOK_ASSIGN) {
            cname = p->cur.text;
            parser_advance(p);
            parser_advance(p); /* '=' */
            ckind = LAMBDA_CAP_INIT;
            if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "take") &&
                lexer_peek(p->lexer).type != TOK_LPAREN) {
                parser_advance(p);
                init_expr = parser_expr(p);
                if (init_expr) init_expr->arg_mode = 3;
            } else {
                init_expr = parser_expr(p);
            }
            ctype = parser_deduce_node_type(p, init_expr);
            if (!ctype && init_expr && init_expr->type == NODE_LITERAL)
                ctype = init_expr->data_type;
            if (!ctype) {
                parser_report_error_code(p, STILL_E_TYPE,
                    "cannot deduce type of lambda capture '%s'", cname);
                return NULL;
            }
        } else if (p->cur.type == TOK_IDENTIFIER) {
            cname = p->cur.text;
            parser_advance(p);
            ckind = LAMBDA_CAP_COPY;
        } else {
            parser_report_error_code(p, STILL_E_TYPE,
                "invalid lambda capture entry near '%s'", p->cur.text ? p->cur.text : "?");
            return NULL;
        }

        for (LambdaCapture *prev = cap_head; prev; prev = prev->next) {
            if (!strcmp(prev->name, cname)) {
                parser_report_error_code(p, STILL_E_SCOPE,
                    "duplicate capture '%s' in lambda", cname);
                return NULL;
            }
        }

        if (ckind != LAMBDA_CAP_INIT) {
            int from_outer_lambda = 0;
            if (p->active_lambda) {
                int shadowed = 0;
                for (int di = p->decl_count - 1; di >= p->active_lambda->decl_floor; --di) {
                    if (p->decls[di].name && !strcmp(p->decls[di].name, cname)) {
                        shadowed = 1;
                        break;
                    }
                }
                if (!shadowed) {
                    for (int ci = 0; ci < p->active_lambda->capture_count; ++ci) {
                        ParserLambdaCapture *oc = &p->active_lambda->captures[ci];
                        if (oc->name && !strcmp(oc->name, cname)) {
                            if (ckind == LAMBDA_CAP_MUT &&
                                (oc->kind == LAMBDA_CAP_REF ||
                                 (oc->kind != LAMBDA_CAP_MUT && !p->active_lambda->is_mutable))) {
                                parser_report_error_code(p, STILL_E_TYPE,
                                    "cannot mutably capture read-only outer capture '%s'", cname);
                                return NULL;
                            }
                            if (ckind == LAMBDA_CAP_COPY && type_is_definitely_non_copy(p, oc->type, 0)) {
                                parser_report_error_code(p, STILL_E_TYPE,
                                    "cannot copy non-Copy outer capture '%s'", cname);
                                return NULL;
                            }
                            ctype = oc->type;
                            init_expr = make_self_field_access(p, p->active_lambda->self_name, oc, start.line);
                            from_outer_lambda = 1;
                            break;
                        }
                    }
                }
            }
            if (!from_outer_lambda) {
                ASTNode *src_decl = parser_find_decl(p, cname);
                if (!src_decl || (src_decl->type != NODE_VAR_DECL && src_decl->type != NODE_CONST_DECL)) {
                    parser_report_error_code(p, STILL_E_SCOPE,
                        "cannot capture unknown local variable '%s'", cname);
                    return NULL;
                }
                ctype = src_decl->data_type;
                if (!ctype && src_decl->data.var_decl.init)
                    ctype = parser_deduce_node_type(p, src_decl->data.var_decl.init);
                if (!ctype) {
                    parser_report_error_code(p, STILL_E_TYPE,
                        "cannot determine type of captured variable '%s'", cname);
                    return NULL;
                }
                if (ckind == LAMBDA_CAP_COPY && type_is_definitely_non_copy(p, ctype, 0)) {
                    parser_report_error_code(p, STILL_E_TYPE,
                        "cannot copy non-Copy variable '%s' into lambda; use '[take %s]', '[&%s]', or '[mut %s]'",
                        cname, cname, cname, cname);
                    return NULL;
                }
                if (ckind == LAMBDA_CAP_MUT &&
                    (src_decl->type == NODE_CONST_DECL || src_decl->data.var_decl.is_const)) {
                    parser_report_error_code(p, STILL_E_TYPE,
                        "cannot mutably capture immutable binding '%s'", cname);
                    return NULL;
                }
                ASTNode *vref = arena_alloc(p->arena, sizeof(*vref));
                vref->type = NODE_VAR_REF;
                vref->line = start.line;
                vref->data.var_ref.name = cname;
                vref->data_type = ctype;
                init_expr = vref;
            }
        }

        if (ckind == LAMBDA_CAP_REF || ckind == LAMBDA_CAP_MUT) has_ref_or_view = 1;
        if (ckind == LAMBDA_CAP_MUT) has_mut_borrow = 1;
        if (type_is_definitely_view(p, ctype, 0)) has_ref_or_view = 1;
        if (ckind == LAMBDA_CAP_TAKE || ckind == LAMBDA_CAP_MUT ||
            type_is_definitely_non_copy(p, ctype, 0))
            has_non_copy = 1;

        LambdaCapture *cap = arena_alloc(p->arena, sizeof(*cap));
        cap->name = cname;
        cap->kind = ckind;
        cap->init_expr = init_expr;
        cap->type = ctype;
        cap->next = NULL;
        *cap_tail = cap;
        cap_tail = &cap->next;
        cap_count++;

        if (p->cur.type == TOK_COMMA) parser_advance(p);
        else break;
    }
    parser_consume(p, TOK_RBRACKET, "Expected ']' after lambda captures");

    /* Parse parameter list `(params)`. */
    parser_consume(p, TOK_LPAREN, "Expected '(' after lambda captures");
    ASTNode *args_head = NULL, **args_tail = &args_head;
    while (!p->had_error && p->cur.type != TOK_RPAREN && p->cur.type != TOK_EOF) {
        int amode = 0;
        if (p->cur.type == TOK_MUT) { amode = 2; parser_advance(p); }
        else if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "take")) { amode = 3; parser_advance(p); }
        else if (p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "out")) { amode = 4; parser_advance(p); }
        Type *pt = parser_type(p);
        if (amode == 2 && (pt->kind == TYPE_SLICE || pt->kind == TYPE_REF) && !pt->origin_access)
            pt->origin_access = 2;
        char *pname = p->cur.text;
        Token ptok = p->cur;
        parser_consume(p, TOK_IDENTIFIER, "Expected lambda parameter name");
        ASTNode *arg = arena_alloc(p->arena, sizeof(*arg));
        arg->type = NODE_VAR_DECL;
        arg->line = ptok.line;
        arg->data_type = pt;
        arg->data.var_decl.name = pname;
        arg->data.var_decl.access_mode = amode;
        *args_tail = arg;
        args_tail = &arg->next;
        if (p->cur.type == TOK_COMMA) parser_advance(p);
        else break;
    }
    parser_consume(p, TOK_RPAREN, "Expected ')' after lambda parameters");

    /* Optional `mutable`/`once` and `-> ret_type` in either order. */
    Type *explicit_ret = NULL;
    int is_mutable = 0, is_once = 0;
    for (;;) {
        if (!p->had_error && !explicit_ret && p->cur.type == TOK_ARROW) {
            parser_advance(p);
            explicit_ret = parser_type(p);
        } else if (!p->had_error && p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "mutable")) {
            is_mutable = 1;
            parser_advance(p);
        } else if (!p->had_error && p->cur.type == TOK_IDENTIFIER && !strcmp(p->cur.text, "once")) {
            is_once = 1;
            parser_advance(p);
        } else {
            break;
        }
    }
    int lambda_kind = is_once ? 2 : ((is_mutable || has_mut_borrow) ? 1 : 0);

    /* Optional attributes & contract clauses (`@effects(...)`, `@noalloc`, `@no_abort`, `@total`, `requires`, `ensures`). */
    int has_explicit_effects = 0;
    unsigned effect_mask = 0;
    int is_noalloc = 0, is_no_abort = 0, is_total = 0;
    int in_attr_list = 0;
    while (!p->had_error && parser_next_attr(p, &in_attr_list)) {
        const char *aname = p->cur.text;
        parser_advance(p);
        if (!strcmp(aname, "effects")) {
            char *raw = parser_capture_attr_expr(p);
            const char *bad = NULL; size_t bad_len = 0;
            unsigned m = parser_parse_effects_mask_ex(raw, &bad, &bad_len);
            if (bad) {
                parser_report_error_code(p, STILL_E_TYPE,
                    "unknown effect '%.*s' in `@effects(...)`", (int)bad_len, bad);
                return NULL;
            }
            has_explicit_effects = 1;
            effect_mask = m;
        } else if (!strcmp(aname, "noalloc")) {
            is_noalloc = 1;
        } else if (!strcmp(aname, "no_abort")) {
            is_no_abort = 1;
        } else if (!strcmp(aname, "total")) {
            is_total = 1;
        } else {
            parser_report_error_code(p, STILL_E_TYPE,
                "unsupported attribute '@%s' on lambda", aname ? aname : "?");
            return NULL;
        }
    }
    p->lexer->in_attr_header = 0;
    p->lexer->attr_after_item = 0;
    p->lexer->expect_attr_name = 0;

    const char *req_expr = NULL, *ens_expr = NULL;
    while (!p->had_error && p->cur.type == TOK_IDENTIFIER && is_lambda_clause_kw(p->cur.text)) {
        const char *kw = p->cur.text;
        parser_advance(p);
        char *raw = parser_capture_bare_clause(p, 0, is_lambda_clause_kw);
        if (!strcmp(kw, "requires")) req_expr = parser_conjoin_expr(p->arena, req_expr, raw);
        else ens_expr = parser_conjoin_expr(p->arena, ens_expr, raw);
    }

    int lid = ++p->lambda_counter;
    char sbuf[64], cbuf[80], bcbuf[80], bdbuf[80], cbbuf[80];
    snprintf(sbuf, sizeof(sbuf), "$$lambda_%d", lid);
    snprintf(cbuf, sizeof(cbuf), "$$lambda_%d__call", lid);
    snprintf(bcbuf, sizeof(bcbuf), "$$lambda_%d__box_call", lid);
    snprintf(bdbuf, sizeof(bdbuf), "$$lambda_%d__box_drop", lid);
    snprintf(cbbuf, sizeof(cbbuf), "$$lambda_%d__cb", lid);
    char *sname = arena_strdup(p->arena, sbuf);
    char *cname = arena_strdup(p->arena, cbuf);
    char *bcname = arena_strdup(p->arena, bcbuf);
    char *bdname = arena_strdup(p->arena, bdbuf);
    char *cbname = (cap_count == 0 && !is_mutable && !is_once) ? arena_strdup(p->arena, cbbuf) : NULL;

    /* Set up lambda body scope. */
    ParserLambdaScope ls;
    memset(&ls, 0, sizeof(ls));
    ls.prev = p->active_lambda;
    ls.decl_floor = p->decl_count;
    ls.is_mutable = is_mutable;
    ls.is_once = is_once;
    ls.lambda_kind = lambda_kind;
    ls.self_name = "__self";
    ls.struct_name = sname;
    if (cap_count > 0) {
        ls.captures = arena_alloc(p->arena, (size_t)cap_count * sizeof(*ls.captures));
        ls.capture_cap = cap_count;
        for (LambdaCapture *c = cap_head; c; c = c->next) {
            ls.captures[ls.capture_count++] = (ParserLambdaCapture){
                .name = c->name,
                .field_name = c->name,
                .kind = c->kind,
                .type = c->type,
                .is_mutable_val = is_mutable && (c->kind == LAMBDA_CAP_COPY ||
                                                 c->kind == LAMBDA_CAP_INIT ||
                                                 c->kind == LAMBDA_CAP_TAKE)
            };
        }
    }

    int saved_decls = p->decl_count;
    for (ASTNode *a = args_head; a; a = a->next) {
        if (PARSER_GROW(p, decls, p->decl_count + 1)) {
            p->decls[p->decl_count].name = a->data.var_decl.name;
            p->decls[p->decl_count].node = a;
            p->decl_count++;
        }
    }

    p->active_lambda = &ls;
    ASTNode *body = parser_block(p);
    p->active_lambda = ls.prev;
    p->decl_count = saved_decls;

    /* Determine return type. */
    Type *ret_type = explicit_ret;
    if (!ret_type) {
        if (ls.ret_type_count == 0) {
            ret_type = make_void_type(p);
        } else if (ls.has_void_return) {
            parser_report_error_code(p, STILL_E_TYPE,
                "inconsistent return types in lambda (void and non-void)");
            return NULL;
        } else {
            ret_type = ls.ret_types[0];
            for (int i = 1; i < ls.ret_type_count; ++i) {
                Type *u = parser_unify_types(p, ret_type, ls.ret_types[i]);
                if (!u) {
                    parser_report_error_code(p, STILL_E_TYPE,
                        "inconsistent return types in lambda");
                    return NULL;
                }
                ret_type = u;
            }
        }
    }

    /* Build anonymous closure struct `$$lambda_N`. */
    ASTNode *sdecl = arena_alloc(p->arena, sizeof(*sdecl));
    sdecl->type = NODE_STRUCT_DECL;
    sdecl->line = start.line;
    sdecl->module_name = p->cur_module;
    sdecl->is_pub = 1;
    sdecl->data.struct_decl.name = sname;
    sdecl->data.struct_decl.is_lambda = 1;
    sdecl->data.struct_decl.lambda_kind = lambda_kind;
    sdecl->data.struct_decl.lambda_has_mut_borrow = has_mut_borrow;
    sdecl->data.struct_decl.is_view = has_ref_or_view;
    sdecl->data.struct_decl.is_unique = (lambda_kind > 0 || has_non_copy);
    sdecl->data.struct_decl.lambda_call_fn = cname;
    sdecl->data.struct_decl.lambda_box_call = bcname;
    sdecl->data.struct_decl.lambda_box_drop = bdname;
    sdecl->data.struct_decl.lambda_cb_fn = cbname;
    sdecl->data.struct_decl.is_complete = 1;

    ASTNode *fhead = NULL, **ftail = &fhead;
    for (LambdaCapture *c = cap_head; c; c = c->next) {
        ASTNode *fld = arena_alloc(p->arena, sizeof(*fld));
        fld->type = NODE_VAR_DECL;
        fld->line = start.line;
        fld->is_pub = 1;
        fld->data.var_decl.name = c->name;
        if (c->kind == LAMBDA_CAP_REF || c->kind == LAMBDA_CAP_MUT) {
            Type *rt = arena_alloc(p->arena, sizeof(*rt));
            rt->kind = TYPE_REF;
            rt->inner = c->type;
            rt->origin_access = (c->kind == LAMBDA_CAP_MUT) ? 2 : 0;
            fld->data_type = rt;
        } else {
            fld->data_type = c->type;
        }
        *ftail = fld;
        ftail = &fld->next;
    }
    sdecl->data.struct_decl.fields = fhead;

    if (PARSER_STRUCTS(p)) {
        p->struct_names[p->struct_name_count] = sname;
        p->struct_nodes[p->struct_name_count] = sdecl;
        p->struct_name_count++;
    }

    /* Build `$$lambda_N__call` function declaration. Always include `__self`
     * when capturing OR `once`, so calling a 0-capture `once` lambda moves it. */
    ASTNode *call_args = args_head;
    if (cap_count > 0 || is_once) {
        ASTNode *self_arg = arena_alloc(p->arena, sizeof(*self_arg));
        self_arg->type = NODE_VAR_DECL;
        self_arg->line = start.line;
        Type *st = arena_alloc(p->arena, sizeof(*st));
        st->kind = TYPE_STRUCT;
        st->name = sname;
        self_arg->data_type = st;
        self_arg->data.var_decl.name = "__self";
        self_arg->data.var_decl.access_mode = (lambda_kind == 2) ? 3 : ((lambda_kind == 1) ? 2 : 0);
        self_arg->next = args_head;
        call_args = self_arg;
    }

    if (cap_count > 0) {
        if (req_expr) req_expr = rewrite_lambda_contract(p, req_expr, cap_head, args_head);
        if (ens_expr) ens_expr = rewrite_lambda_contract(p, ens_expr, cap_head, args_head);
    }

    ASTNode *fdecl = arena_alloc(p->arena, sizeof(*fdecl));
    fdecl->type = NODE_FUNC_DECL;
    fdecl->line = start.line;
    fdecl->module_name = p->cur_module;
    fdecl->is_pub = 1;
    fdecl->data.func.name = cname;
    fdecl->data.func.args = call_args;
    fdecl->data.func.ret_type = ret_type;
    fdecl->data.func.body = body;
    fdecl->data.func.is_inline = 1; /* encourage zero-overhead inlining matching C++20/Rust */
    fdecl->data.func.has_explicit_effects = has_explicit_effects;
    fdecl->data.func.effect_mask = effect_mask;
    fdecl->data.func.is_noalloc = is_noalloc;
    fdecl->data.func.is_no_abort = is_no_abort;
    fdecl->data.func.is_total = is_total;
    fdecl->data.func.requires_expr = req_expr;
    fdecl->data.func.ensures_expr = ens_expr;
    fdecl->data.func.is_contract_v2 = (ens_expr != NULL);

    int np = 0;
    for (ASTNode *a = call_args; a; a = a->next) np++;
    if (PARSER_GROW(p, fn_sigs, p->fn_sig_count + 1)) {
        p->fn_sigs[p->fn_sig_count++] = (ParserSignature){ cname, ret_type, call_args, fdecl, np };
    }
    if (PARSER_GROW(p, decls, p->decl_count + 1)) {
        p->decls[p->decl_count++] = (ParserDeclaration){ cname, fdecl };
    }

    record_pending_lambda_decl(p, sdecl);
    record_pending_lambda_decl(p, fdecl);

    /* Build NODE_LAMBDA expression node typed as `$$lambda_N`. */
    ASTNode *ln = arena_alloc(p->arena, sizeof(*ln));
    ln->type = NODE_LAMBDA;
    ln->line = start.line;
    ln->column = (int)start.posA;
    ln->span_length = (int)start.len;
    ln->module_name = p->cur_module;
    Type *lt = arena_alloc(p->arena, sizeof(*lt));
    lt->kind = TYPE_STRUCT;
    lt->name = sname;
    ln->data_type = lt;
    ln->data.lambda.struct_name = sname;
    ln->data.lambda.call_fn_name = cname;
    ln->data.lambda.box_call_name = bcname;
    ln->data.lambda.box_drop_name = bdname;
    ln->data.lambda.cb_fn_name = cbname;
    ln->data.lambda.captures = cap_head;
    ln->data.lambda.capture_count = cap_count;
    ln->data.lambda.args = args_head;
    ln->data.lambda.ret_type = ret_type;
    ln->data.lambda.is_mutable = is_mutable;
    ln->data.lambda.is_once = is_once;
    ln->data.lambda.lambda_kind = lambda_kind;
    ln->data.lambda.has_explicit_effects = has_explicit_effects;
    ln->data.lambda.effect_mask = effect_mask;
    ln->data.lambda.is_noalloc = is_noalloc;
    ln->data.lambda.is_no_abort = is_no_abort;
    ln->data.lambda.is_total = is_total;
    ln->data.lambda.requires_expr = req_expr;
    ln->data.lambda.ensures_expr = ens_expr;
    ln->data.lambda.body = body;
    return ln;
}

int parser_lambda_infer_from_bound(Parser *p, ASTNode *function, Type *actual,
                                   TypeRequirement *req, Type **bindings) {
    if (!actual || !req || !req->is_lambda_bound) return 0;
    Type *ret_ty = NULL;
    Type *params[16] = {0};
    int pc = 0;

    if (actual->kind == TYPE_STRUCT && actual->name) {
        ASTNode *sd = parser_lambda_struct_decl(p, actual->name);
        if (!sd) return 0;
        ParserSignature *sig = find_fn_sig(p, sd->data.struct_decl.lambda_call_fn);
        if (!sig) return 0;
        ret_ty = sig->ret;
        ASTNode *a = sig->parameters;
        if ((sd->data.struct_decl.fields != NULL || sd->data.struct_decl.lambda_kind == 2) && a)
            a = a->next; /* skip __self */
        for (; a && pc < 16; a = a->next) params[pc++] = a->data_type;
    } else if (actual->kind == TYPE_CALLBACK && actual->name) {
        ret_ty = actual->inner;
        pc = actual->argument_count;
        for (int i = 0; i < pc && i < 16; ++i) params[i] = actual->arguments[i];
    } else {
        return 0;
    }

    if (pc != req->fn_param_count) return 0;
    int changed = 0;
    for (int k = 0; k < pc; ++k) {
        Type *f = req->fn_params[k];
        if (f && f->kind == TYPE_STRUCT && f->name && !f->argument_count && params[k]) {
            for (int i = 0; i < function->data.func.type_param_count; ++i) {
                if (!strcmp(f->name, function->data.func.type_params[i]) && !bindings[i]) {
                    bindings[i] = params[k];
                    changed = 1;
                }
            }
        }
    }
    if (req->fn_ret && req->fn_ret->kind == TYPE_STRUCT && req->fn_ret->name &&
        !req->fn_ret->argument_count && ret_ty) {
        for (int i = 0; i < function->data.func.type_param_count; ++i) {
            if (!strcmp(req->fn_ret->name, function->data.func.type_params[i]) && !bindings[i]) {
                bindings[i] = ret_ty;
                changed = 1;
            }
        }
    }
    return changed;
}

int parser_lambda_satisfies_bound(Parser *p, Type *actual, TypeRequirement *required,
                                  Type **bindings, ASTNode *function) {
    if (!actual || !required || !required->is_lambda_bound) return 0;
    int actual_kind = 0;
    Type *ret_ty = NULL;
    Type *params[16] = {0};
    int modes[16] = {0};
    int pc = 0;
    int has_eff = 0;
    unsigned eff_mask = 0;

    if (actual->kind == TYPE_STRUCT && actual->name) {
        ASTNode *sd = parser_lambda_struct_decl(p, actual->name);
        if (!sd) return 0;
        actual_kind = sd->data.struct_decl.lambda_kind;
        ParserSignature *sig = find_fn_sig(p, sd->data.struct_decl.lambda_call_fn);
        if (!sig) return 0;
        ret_ty = sig->ret;
        if (sig->declaration && sig->declaration->type == NODE_FUNC_DECL) {
            has_eff = sig->declaration->data.func.has_explicit_effects;
            eff_mask = sig->declaration->data.func.effect_mask;
        }
        ASTNode *a = sig->parameters;
        if ((sd->data.struct_decl.fields != NULL || sd->data.struct_decl.lambda_kind == 2) && a)
            a = a->next; /* skip __self */
        for (; a && pc < 16; a = a->next) {
            params[pc] = a->data_type;
            int m = a->data.var_decl.access_mode;
            modes[pc] = (m == 2 || m == 3 || m == 4) ? m : 0;
            pc++;
        }
    } else if (actual->kind == TYPE_CALLBACK && actual->name) {
        actual_kind = 0; /* plain named functions are read-only */
        ret_ty = actual->inner;
        has_eff = actual->has_effect_bound;
        eff_mask = actual->effect_bound;
        pc = actual->argument_count;
        for (int i = 0; i < pc && i < 16; ++i) {
            params[i] = actual->arguments[i];
            modes[i] = actual->fn_param_modes[i];
        }
    } else {
        return 0;
    }

    /* Subsumption: read (0) <= mut (1) <= once (2). */
    if (actual_kind > required->lambda_kind) return 0;
    if (required->lambda_has_effects && has_eff && (eff_mask & ~required->lambda_effect_mask) != 0)
        return 0;
    if (pc != required->fn_param_count) return 0;

    int tpc = function ? function->data.func.type_param_count : 0;
    char **tps = function ? function->data.func.type_params : NULL;
    Type *exp_ret = required->fn_ret
        ? parser_clone_and_subst_type(p->arena, required->fn_ret, tpc, tps, bindings, NULL, NULL)
        : NULL;
    if (exp_ret && exp_ret->kind != TYPE_VOID) {
        if (!ret_ty || !wky_types_same(exp_ret, ret_ty)) return 0;
    } else if (ret_ty && ret_ty->kind != TYPE_VOID) {
        return 0;
    }
    for (int k = 0; k < pc; ++k) {
        Type *exp_p = parser_clone_and_subst_type(p->arena, required->fn_params[k], tpc, tps, bindings, NULL, NULL);
        if (modes[k] != required->fn_param_modes[k]) return 0;
        if (!wky_types_same(exp_p, params[k])) return 0;
    }
    return 1;
}

ASTNode *parser_make_fn_lambda_wrapper(Parser *p, const char *fn_name, int req_kind,
                                       int has_eff, unsigned eff_mask, int line) {
    ParserSignature *sig = find_fn_sig(p, fn_name);
    if (!sig) {
        parser_report_error_code(p, STILL_E_SCOPE,
            "cannot resolve function '%s' for lambda bound wrapper", fn_name ? fn_name : "?");
        return NULL;
    }
    int lid = ++p->lambda_counter;
    char sbuf[64], bcbuf[80], bdbuf[80];
    snprintf(sbuf, sizeof(sbuf), "$$lambda_%d", lid);
    snprintf(bcbuf, sizeof(bcbuf), "$$lambda_%d__box_call", lid);
    snprintf(bdbuf, sizeof(bdbuf), "$$lambda_%d__box_drop", lid);
    char *sname = arena_strdup(p->arena, sbuf);
    char *bcname = arena_strdup(p->arena, bcbuf);
    char *bdname = arena_strdup(p->arena, bdbuf);

    ASTNode *sdecl = arena_alloc(p->arena, sizeof(*sdecl));
    memset(sdecl, 0, sizeof(*sdecl));
    sdecl->type = NODE_STRUCT_DECL;
    sdecl->line = line;
    sdecl->module_name = (sig->declaration && sig->declaration->module_name)
                             ? sig->declaration->module_name : p->cur_module;
    sdecl->is_pub = 1;
    sdecl->data.struct_decl.name = sname;
    sdecl->data.struct_decl.is_lambda = 1;
    sdecl->data.struct_decl.lambda_kind = 0; /* orig fn_name takes no __self while building wrapper */
    sdecl->data.struct_decl.lambda_has_mut_borrow = 0;
    sdecl->data.struct_decl.is_view = 0;
    sdecl->data.struct_decl.is_unique = (req_kind > 0);
    sdecl->data.struct_decl.lambda_call_fn = (char *)fn_name;
    sdecl->data.struct_decl.lambda_box_call = bcname;
    sdecl->data.struct_decl.lambda_box_drop = bdname;
    sdecl->data.struct_decl.lambda_cb_fn = (char *)fn_name;
    sdecl->data.struct_decl.is_complete = 1;

    if (req_kind == 2 || has_eff) {
        const char *wrap = parser_make_lambda_bound_wrapper(p, sdecl, req_kind, has_eff, eff_mask);
        if (!wrap) return NULL;
        sdecl->data.struct_decl.lambda_call_fn = (char *)wrap;
    }
    sdecl->data.struct_decl.lambda_kind = req_kind;

    if (PARSER_STRUCTS(p)) {
        p->struct_names[p->struct_name_count] = sname;
        p->struct_nodes[p->struct_name_count] = sdecl;
        p->struct_name_count++;
    }
    record_pending_lambda_decl(p, sdecl);
    return sdecl;
}

const char *parser_make_lambda_bound_wrapper(Parser *p, ASTNode *lsd, int req_kind,
                                             int has_eff, unsigned eff_mask) {
    if (!lsd || !lsd->data.struct_decl.lambda_call_fn) return NULL;
    const char *orig_name = lsd->data.struct_decl.lambda_call_fn;
    ParserSignature *sig = find_fn_sig(p, orig_name);
    if (!sig) return orig_name;
    int actual_kind = lsd->data.struct_decl.lambda_kind;
    int has_self = (lsd->data.struct_decl.fields != NULL || actual_kind == 2);
    static int s_bw_id = 0;
    char wbuf[128];
    snprintf(wbuf, sizeof(wbuf), "%s__bw_%d", lsd->data.struct_decl.name, ++s_bw_id);
    char *wname = arena_strdup(p->arena, wbuf);

    /* Parameters: always include `__self` so `once` consumes even 0-capture lambdas. */
    ASTNode *self_p = arena_alloc(p->arena, sizeof(*self_p));
    self_p->type = NODE_VAR_DECL;
    self_p->line = lsd->line;
    Type *st = arena_alloc(p->arena, sizeof(*st));
    st->kind = TYPE_STRUCT;
    st->name = lsd->data.struct_decl.name;
    self_p->data_type = st;
    self_p->data.var_decl.name = "__self";
    self_p->data.var_decl.access_mode = (req_kind == 2) ? 3 : ((req_kind == 1) ? 2 : 0);

    ASTNode *params_head = self_p, **params_tail = &self_p->next;
    ASTNode *src_a = has_self && sig->parameters ? sig->parameters->next : sig->parameters;
    ASTNode *cargs_head = NULL, **cargs_tail = &cargs_head;
    if (has_self) {
        ASTNode *sa = arena_alloc(p->arena, sizeof(*sa));
        sa->type = NODE_VAR_REF;
        sa->line = lsd->line;
        sa->data.var_ref.name = "__self";
        sa->data_type = st;
        sa->arg_mode = (actual_kind == 2) ? 3 : ((actual_kind == 1) ? 2 : 0);
        *cargs_tail = sa;
        cargs_tail = &sa->next;
    }
    int np = 1;
    for (ASTNode *a = src_a; a; a = a->next, ++np) {
        ASTNode *pc = arena_alloc(p->arena, sizeof(*pc));
        pc->type = NODE_VAR_DECL;
        pc->line = a->line;
        pc->data_type = a->data_type;
        pc->data.var_decl.name = a->data.var_decl.name;
        pc->data.var_decl.access_mode = a->data.var_decl.access_mode;
        *params_tail = pc;
        params_tail = &pc->next;

        ASTNode *ca = arena_alloc(p->arena, sizeof(*ca));
        ca->type = NODE_VAR_REF;
        ca->line = a->line;
        ca->data.var_ref.name = a->data.var_decl.name;
        ca->data_type = a->data_type;
        ca->arg_mode = a->data.var_decl.access_mode;
        *cargs_tail = ca;
        cargs_tail = &ca->next;
    }

    ASTNode *call = arena_alloc(p->arena, sizeof(*call));
    call->type = NODE_CALL;
    call->line = lsd->line;
    ASTNode *callee = arena_alloc(p->arena, sizeof(*callee));
    callee->type = NODE_VAR_REF;
    callee->line = lsd->line;
    callee->data.var_ref.name = (char *)orig_name;
    call->data.call.callee = callee;
    call->data.call.args = cargs_head;
    call->data_type = sig->ret;

    ASTNode *body = arena_alloc(p->arena, sizeof(*body));
    body->type = NODE_BLOCK;
    if (sig->ret && sig->ret->kind != TYPE_VOID) {
        ASTNode *ret = arena_alloc(p->arena, sizeof(*ret));
        ret->type = NODE_RETURN;
        ret->line = lsd->line;
        ret->data.ret_stmt.expr = call;
        body->data.block.stmts = ret;
    } else {
        body->data.block.stmts = call;
    }

    ASTNode *wf = arena_alloc(p->arena, sizeof(*wf));
    wf->type = NODE_FUNC_DECL;
    wf->line = lsd->line;
    wf->module_name = lsd->module_name;
    wf->is_pub = 1;
    wf->data.func.name = wname;
    wf->data.func.args = params_head;
    wf->data.func.ret_type = sig->ret;
    wf->data.func.body = body;
    wf->data.func.is_inline = 1;
    wf->data.func.has_explicit_effects = has_eff;
    wf->data.func.effect_mask = eff_mask;

    if (PARSER_GROW(p, fn_sigs, p->fn_sig_count + 1))
        p->fn_sigs[p->fn_sig_count++] = (ParserSignature){ wname, sig->ret, params_head, wf, np };
    if (PARSER_GROW(p, decls, p->decl_count + 1))
        p->decls[p->decl_count++] = (ParserDeclaration){ wname, wf };
    record_pending_lambda_decl(p, wf);
    return wname;
}
