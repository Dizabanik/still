#include "still/diagnostics.h"
#include "still/driver.h"
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const char *name;
    const char *kind;
    const char *file;
    int line;
    int column;
    int is_pub;
    int is_c_abi;
    int is_unsafe;
    const char *parent;
} SymbolInfo;

static void node_loc(const ASTNode *node, const char *fallback_file,
                     const char **out_file, int *out_line, int *out_col) {
    const char *file = fallback_file;
    int line = node ? node->line : 1;
    still_diag_location(line, &file, &line);
    *out_file = file ? file : fallback_file;
    *out_line = line > 0 ? line : 1;
    *out_col = (node && node->column > 0) ? node->column : 1;
}

static void emit_symbol_entry(FILE *out, int *first, const SymbolInfo *sym) {
    if (!*first) fputs(",\n    ", out);
    *first = 0;
    fputs("{\"name\":", out); still_diag_json_string(out, sym->name ? sym->name : "");
    fputs(",\"kind\":", out); still_diag_json_string(out, sym->kind);
    fputs(",\"pub\":", out); fputs(sym->is_pub ? "true" : "false", out);
    fputs(",\"c_abi\":", out); fputs(sym->is_c_abi ? "true" : "false", out);
    fputs(",\"unsafe\":", out); fputs(sym->is_unsafe ? "true" : "false", out);
    fputs(",\"parent\":", out);
    if (sym->parent) still_diag_json_string(out, sym->parent);
    else fputs("null", out);
    fputs(",\"file\":", out); still_diag_json_string(out, sym->file ? sym->file : "");
    fprintf(out, ",\"line\":%d,\"column\":%d}", sym->line, sym->column);
}

int emit_symbols_json(ASTNode *root, const char *entry_path) {
    fputs("{\"schema_version\":1,\"symbols\":[\n    ", stdout);
    int first = 1;
    for (ASTNode *node = root ? root->next : NULL; node; node = node->next) {
        const char *file = NULL;
        int line = 1, col = 1;
        node_loc(node, entry_path, &file, &line, &col);
        if (node->type == NODE_FUNC_DECL && node->data.func.name) {
            SymbolInfo sym = {node->data.func.name, "function", file, line, col,
                              node->is_pub, node->data.func.is_c_abi,
                              node->data.func.is_unsafe, NULL};
            emit_symbol_entry(stdout, &first, &sym);
        } else if (node->type == NODE_EXTERN_FN && node->data.extern_fn.name) {
            SymbolInfo sym = {node->data.extern_fn.name, "extern_function", file, line, col,
                              node->is_pub, node->data.extern_fn.is_c_abi, 1, NULL};
            emit_symbol_entry(stdout, &first, &sym);
        } else if (node->type == NODE_STRUCT_DECL && node->data.struct_decl.name) {
            const char *sname = node->data.struct_decl.name;
            SymbolInfo sym = {sname, node->data.struct_decl.is_c_union ? "union" : "struct",
                              file, line, col, node->is_pub,
                              node->data.struct_decl.is_c_layout, 0, NULL};
            emit_symbol_entry(stdout, &first, &sym);
            for (ASTNode *f = node->data.struct_decl.fields; f; f = f->next) {
                const char *ff = NULL;
                int fl = 1, fc = 1;
                node_loc(f, entry_path, &ff, &fl, &fc);
                SymbolInfo fs = {f->data.var_decl.name, "field", ff, fl, fc,
                                 f->is_pub, 0, 0, sname};
                emit_symbol_entry(stdout, &first, &fs);
            }
        } else if (node->type == NODE_IMPL_BLOCK && node->data.impl.struct_name) {
            for (ASTNode *m = node->data.impl.methods; m; m = m->next) {
                if (m->type != NODE_FUNC_DECL || !m->data.func.name) continue;
                const char *mf = NULL;
                int ml = 1, mc = 1;
                node_loc(m, entry_path, &mf, &ml, &mc);
                SymbolInfo ms = {m->data.func.name, "method", mf, ml, mc,
                                 m->is_pub, m->data.func.is_c_abi,
                                 m->data.func.is_unsafe, node->data.impl.struct_name};
                emit_symbol_entry(stdout, &first, &ms);
            }
        } else if (node->type == NODE_ENUM_DECL && node->data.enum_decl.name) {
            const char *ename = node->data.enum_decl.name;
            SymbolInfo sym = {ename, "enum", file, line, col, node->is_pub, 0, 0, NULL};
            emit_symbol_entry(stdout, &first, &sym);
            if (node->data.enum_decl.variants) {
                for (EnumVariant *v = node->data.enum_decl.variants; v; v = v->next) {
                    SymbolInfo vs = {v->name, "variant", file, line, col, node->is_pub, 0, 0, ename};
                    emit_symbol_entry(stdout, &first, &vs);
                }
            } else {
                for (ASTNode *f = node->data.enum_decl.fields; f; f = f->next) {
                    SymbolInfo vs = {f->data.var_decl.name, "variant", file, line, col, node->is_pub, 0, 0, ename};
                    emit_symbol_entry(stdout, &first, &vs);
                }
            }
        } else if (node->type == NODE_ALIAS && node->data.alias.name) {
            SymbolInfo sym = {node->data.alias.name, "alias",
                              file, line, col, node->is_pub, 0, 0, NULL};
            emit_symbol_entry(stdout, &first, &sym);
        } else if ((node->type == NODE_VAR_DECL || node->type == NODE_CONST_DECL) && node->data.var_decl.name) {
            SymbolInfo sym = {node->data.var_decl.name,
                              (node->type == NODE_CONST_DECL || node->data.var_decl.is_const) ? "const" : "global",
                              file, line, col, node->is_pub, 0, 0, NULL};
            emit_symbol_entry(stdout, &first, &sym);
        }
    }
    fputs("\n]}\n", stdout);
    return 0;
}

static int files_match(const char *a, const char *b) {
    if (!a || !b) return 0;
    if (!strcmp(a, b)) return 1;
    char ra[PATH_MAX], rb[PATH_MAX];
    if (realpath(a, ra) && realpath(b, rb) && !strcmp(ra, rb)) return 1;
    return 0;
}

static int parse_def_spec(const char *spec, const char *default_file,
                          char *file_out, size_t file_cap, int *line_out, int *col_out) {
    const char *last_colon = strrchr(spec, ':');
    if (!last_colon || last_colon == spec) return 0;
    char *end = NULL;
    long col = strtol(last_colon + 1, &end, 10);
    if (!end || *end != '\0' || col < 1) return 0;
    const char *prev_colon = last_colon - 1;
    while (prev_colon > spec && *prev_colon != ':') --prev_colon;
    if (*prev_colon == ':') {
        long line = strtol(prev_colon + 1, &end, 10);
        if (!end || end != last_colon || line < 1) return 0;
        size_t flen = (size_t)(prev_colon - spec);
        if (flen == 0 || flen >= file_cap) return 0;
        memcpy(file_out, spec, flen);
        file_out[flen] = '\0';
        *line_out = (int)line;
        *col_out = (int)col;
        return 1;
    }
    long line = strtol(spec, &end, 10);
    if (!end || end != last_colon || line < 1) return 0;
    snprintf(file_out, file_cap, "%s", default_file);
    *line_out = (int)line;
    *col_out = (int)col;
    return 1;
}

static int span_matches(const ASTNode *node, const char *entry_path,
                        const char *target_file, int target_line, int target_col,
                        const char *name) {
    if (!node || !name || !*name) return 0;
    const char *file = NULL;
    int line = 0, col = 0;
    node_loc(node, entry_path, &file, &line, &col);
    if (line != target_line || !files_match(file, target_file)) return 0;
    int len = node->span_length > 0 ? node->span_length : (int)strlen(name);
    return target_col >= col && target_col < col + len;
}

static const char *find_name_at(ASTNode *node, const char *entry_path,
                                const char *target_file, int target_line, int target_col,
                                ASTNode *enclosing_fn, ASTNode **out_fn) {
    if (!node) return NULL;
    const char *found = NULL;
    ASTNode *next_fn = (node->type == NODE_FUNC_DECL) ? node : enclosing_fn;
    switch (node->type) {
    case NODE_VAR_REF:
        if (span_matches(node, entry_path, target_file, target_line, target_col,
                         node->data.var_ref.name)) {
            if (out_fn) *out_fn = enclosing_fn;
            return node->data.var_ref.name;
        }
        break;
    case NODE_CALL:
        found = find_name_at(node->data.call.callee, entry_path, target_file, target_line, target_col, next_fn, out_fn);
        if (found) return found;
        for (ASTNode *a = node->data.call.args; a; a = a->next) {
            found = find_name_at(a, entry_path, target_file, target_line, target_col, next_fn, out_fn);
            if (found) return found;
        }
        break;
    case NODE_MEMBER_ACCESS:
        found = find_name_at(node->data.member_access.object, entry_path, target_file, target_line, target_col, next_fn, out_fn);
        if (found) return found;
        if (span_matches(node, entry_path, target_file, target_line, target_col,
                         node->data.member_access.member)) {
            if (out_fn) *out_fn = enclosing_fn;
            return node->data.member_access.member;
        }
        break;
    case NODE_FUNC_DECL:
        if (span_matches(node, entry_path, target_file, target_line, target_col,
                         node->data.func.name)) {
            if (out_fn) *out_fn = node;
            return node->data.func.name;
        }
        for (ASTNode *p = node->data.func.args; p; p = p->next) {
            found = find_name_at(p, entry_path, target_file, target_line, target_col, next_fn, out_fn);
            if (found) return found;
        }
        for (ASTNode *s = node->data.func.body; s; s = s->next) {
            found = find_name_at(s, entry_path, target_file, target_line, target_col, next_fn, out_fn);
            if (found) return found;
        }
        break;
    case NODE_IMPL_BLOCK:
        for (ASTNode *m = node->data.impl.methods; m; m = m->next) {
            found = find_name_at(m, entry_path, target_file, target_line, target_col, next_fn, out_fn);
            if (found) return found;
        }
        break;
    case NODE_VAR_DECL:
    case NODE_CONST_DECL:
        if (span_matches(node, entry_path, target_file, target_line, target_col,
                         node->data.var_decl.name)) {
            if (out_fn) *out_fn = enclosing_fn;
            return node->data.var_decl.name;
        }
        if (node->data.var_decl.init) {
            found = find_name_at(node->data.var_decl.init, entry_path, target_file, target_line, target_col, next_fn, out_fn);
            if (found) return found;
        }
        break;
    case NODE_RETURN:
        if (node->data.ret_stmt.expr)
            return find_name_at(node->data.ret_stmt.expr, entry_path, target_file, target_line, target_col, next_fn, out_fn);
        break;
    case NODE_BINARY_OP:
        found = find_name_at(node->data.bin_op.left, entry_path, target_file, target_line, target_col, next_fn, out_fn);
        return found ? found : find_name_at(node->data.bin_op.right, entry_path, target_file, target_line, target_col, next_fn, out_fn);
    case NODE_TERNARY:
        found = find_name_at(node->data.ternary.cond, entry_path, target_file, target_line, target_col, next_fn, out_fn);
        if (found) return found;
        found = find_name_at(node->data.ternary.then_expr, entry_path, target_file, target_line, target_col, next_fn, out_fn);
        return found ? found : find_name_at(node->data.ternary.else_expr, entry_path, target_file, target_line, target_col, next_fn, out_fn);
    case NODE_IF:
        found = find_name_at(node->data.if_stmt.cond, entry_path, target_file, target_line, target_col, next_fn, out_fn);
        if (found) return found;
        found = find_name_at(node->data.if_stmt.then_block, entry_path, target_file, target_line, target_col, next_fn, out_fn);
        return found ? found : find_name_at(node->data.if_stmt.else_block, entry_path, target_file, target_line, target_col, next_fn, out_fn);
    case NODE_WHILE:
        found = find_name_at(node->data.while_stmt.cond, entry_path, target_file, target_line, target_col, next_fn, out_fn);
        return found ? found : find_name_at(node->data.while_stmt.body, entry_path, target_file, target_line, target_col, next_fn, out_fn);
    case NODE_BLOCK:
    case NODE_UNSAFE_BLOCK:
    case NODE_UNCHECKED_BLOCK:
        for (ASTNode *s = node->data.block.stmts; s; s = s->next) {
            found = find_name_at(s, entry_path, target_file, target_line, target_col, next_fn, out_fn);
            if (found) return found;
        }
        break;
    case NODE_ASSIGN:
        found = find_name_at(node->data.assign.target, entry_path, target_file, target_line, target_col, next_fn, out_fn);
        return found ? found : find_name_at(node->data.assign.value, entry_path, target_file, target_line, target_col, next_fn, out_fn);
    case NODE_INDEX:
        found = find_name_at(node->data.index.object, entry_path, target_file, target_line, target_col, next_fn, out_fn);
        return found ? found : find_name_at(node->data.index.index, entry_path, target_file, target_line, target_col, next_fn, out_fn);
    default:
        break;
    }
    return NULL;
}

static int find_local_decl(ASTNode *node, const char *name, const char *entry_path,
                           const char **out_file, int *out_line, int *out_col) {
    if (!node) return 0;
    if ((node->type == NODE_VAR_DECL || node->type == NODE_CONST_DECL) && node->data.var_decl.name &&
        !strcmp(node->data.var_decl.name, name)) {
        node_loc(node, entry_path, out_file, out_line, out_col);
        return 1;
    }
    switch (node->type) {
    case NODE_FUNC_DECL:
        for (ASTNode *p = node->data.func.args; p; p = p->next)
            if (find_local_decl(p, name, entry_path, out_file, out_line, out_col)) return 1;
        for (ASTNode *s = node->data.func.body; s; s = s->next)
            if (find_local_decl(s, name, entry_path, out_file, out_line, out_col)) return 1;
        break;
    case NODE_BLOCK:
    case NODE_UNSAFE_BLOCK:
    case NODE_UNCHECKED_BLOCK:
        for (ASTNode *s = node->data.block.stmts; s; s = s->next)
            if (find_local_decl(s, name, entry_path, out_file, out_line, out_col)) return 1;
        break;
    case NODE_IF:
        if (find_local_decl(node->data.if_stmt.then_block, name, entry_path, out_file, out_line, out_col)) return 1;
        if (find_local_decl(node->data.if_stmt.else_block, name, entry_path, out_file, out_line, out_col)) return 1;
        break;
    case NODE_WHILE:
        if (find_local_decl(node->data.while_stmt.body, name, entry_path, out_file, out_line, out_col)) return 1;
        break;
    default:
        break;
    }
    return 0;
}

static int find_identifier_on_line(const char *file_path, int target_line, int target_col,
                                   char *buf, size_t cap) {
    char *text = read_file(file_path);
    const char *p = text;
    int line = 1;
    while (*p && line < target_line) {
        if (*p++ == '\n') ++line;
    }
    if (line != target_line) { free(text); return 0; }
    const char *eol = strchr(p, '\n');
    size_t len = eol ? (size_t)(eol - p) : strlen(p);
    size_t idx = (target_col > 0) ? (size_t)(target_col - 1) : 0;
    if (idx >= len) { free(text); return 0; }
    size_t s = idx, e = idx;
    while (s > 0 && ((p[s-1] >= 'a' && p[s-1] <= 'z') || (p[s-1] >= 'A' && p[s-1] <= 'Z') ||
                     (p[s-1] >= '0' && p[s-1] <= '9') || p[s-1] == '_')) --s;
    while (e < len && ((p[e] >= 'a' && p[e] <= 'z') || (p[e] >= 'A' && p[e] <= 'Z') ||
                       (p[e] >= '0' && p[e] <= '9') || p[e] == '_')) ++e;
    if (e == s || e - s >= cap) { free(text); return 0; }
    memcpy(buf, p + s, e - s);
    buf[e - s] = '\0';
    free(text);
    return 1;
}

int emit_definition_json(ASTNode *root, const char *entry_path, const char *spec) {
    char target_file[PATH_MAX];
    int target_line = 0, target_col = 0;
    if (!parse_def_spec(spec, entry_path, target_file, sizeof(target_file),
                        &target_line, &target_col)) {
        fprintf(stderr, "still: --definition expects [file:]line:col\n");
        return 2;
    }
    ASTNode *enclosing = NULL;
    const char *name = NULL;
    for (ASTNode *node = root ? root->next : NULL; node && !name; node = node->next)
        name = find_name_at(node, entry_path, target_file, target_line, target_col, NULL, &enclosing);
    char fallback[128];
    if (!name && find_identifier_on_line(target_file, target_line, target_col, fallback, sizeof(fallback)))
        name = fallback;
    if (!name) {
        fputs("{\"schema_version\":1,\"found\":false}\n", stdout);
        return 0;
    }
    const char *def_file = NULL, *def_kind = NULL;
    int def_line = 0, def_col = 0;
    if (enclosing && find_local_decl(enclosing, name, entry_path, &def_file, &def_line, &def_col)) {
        def_kind = "local";
    } else {
        for (ASTNode *node = root ? root->next : NULL; node; node = node->next) {
            if (node->type == NODE_FUNC_DECL && node->data.func.name && !strcmp(node->data.func.name, name)) {
                def_kind = "function"; node_loc(node, entry_path, &def_file, &def_line, &def_col); break;
            }
            if (node->type == NODE_EXTERN_FN && node->data.extern_fn.name && !strcmp(node->data.extern_fn.name, name)) {
                def_kind = "extern_function"; node_loc(node, entry_path, &def_file, &def_line, &def_col); break;
            }
            if (node->type == NODE_STRUCT_DECL && node->data.struct_decl.name && !strcmp(node->data.struct_decl.name, name)) {
                def_kind = node->data.struct_decl.is_c_union ? "union" : "struct";
                node_loc(node, entry_path, &def_file, &def_line, &def_col); break;
            }
            if (node->type == NODE_ENUM_DECL && node->data.enum_decl.name && !strcmp(node->data.enum_decl.name, name)) {
                def_kind = "enum"; node_loc(node, entry_path, &def_file, &def_line, &def_col); break;
            }
            if (node->type == NODE_ALIAS && node->data.alias.name && !strcmp(node->data.alias.name, name)) {
                def_kind = "alias"; node_loc(node, entry_path, &def_file, &def_line, &def_col); break;
            }
            if ((node->type == NODE_VAR_DECL || node->type == NODE_CONST_DECL) && node->data.var_decl.name && !strcmp(node->data.var_decl.name, name)) {
                def_kind = (node->type == NODE_CONST_DECL || node->data.var_decl.is_const) ? "const" : "global";
                node_loc(node, entry_path, &def_file, &def_line, &def_col); break;
            }
            if (node->type == NODE_IMPL_BLOCK) {
                for (ASTNode *m = node->data.impl.methods; m; m = m->next) {
                    if (m->type == NODE_FUNC_DECL && m->data.func.name && !strcmp(m->data.func.name, name)) {
                        def_kind = "method"; node_loc(m, entry_path, &def_file, &def_line, &def_col); break;
                    }
                }
                if (def_kind) break;
            }
        }
    }
    if (!def_kind) {
        fputs("{\"schema_version\":1,\"found\":false,\"name\":", stdout);
        still_diag_json_string(stdout, name);
        fputs("}\n", stdout);
        return 0;
    }
    fputs("{\"schema_version\":1,\"found\":true,\"name\":", stdout);
    still_diag_json_string(stdout, name);
    fputs(",\"kind\":", stdout); still_diag_json_string(stdout, def_kind);
    fputs(",\"file\":", stdout); still_diag_json_string(stdout, def_file ? def_file : "");
    fprintf(stdout, ",\"line\":%d,\"column\":%d}\n", def_line, def_col);
    return 0;
}
