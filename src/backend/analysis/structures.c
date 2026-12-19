#include "backend/internal.h"

typedef struct {
    StillCompiler *compiler;
    ASTNode **nodes;
    unsigned char *state;
    size_t count;
} LayoutCheck;

static const char *declaration_name(ASTNode *node) {
    if (node->type==NODE_STRUCT_DECL) return node->data.struct_decl.name;
    if (node->type==NODE_ENUM_DECL) return node->data.enum_decl.name;
    return NULL;
}

static void layout_type(LayoutCheck *check, Type *type, ASTNode *site);

static void layout_declaration(LayoutCheck *check, size_t index, ASTNode *site) {
    StillCompiler *c=check->compiler;
    ASTNode *node=check->nodes[index];
    if (check->state[index]==2) return;
    if (check->state[index]==1) {
        still_error(STILL_E_TYPE,site,"recursive value layout for `%s` has no finite size; use an indirection",declaration_name(node));
        exit(1);
    }
    check->state[index]=1;
    if (node->type==NODE_STRUCT_DECL) {
        for (ASTNode *field=node->data.struct_decl.fields; field; field=field->next)
            layout_type(check,field->data_type,field->line ? field : node);
    } else {
        for (EnumVariant *variant=node->data.enum_decl.variants; variant; variant=variant->next)
            for (int i=0; i<variant->payload_count; ++i)
                layout_type(check,variant->payload_types[i],node);
    }
    check->state[index]=2;
}

static void layout_type(LayoutCheck *check, Type *type, ASTNode *site) {
    if (!type) return;
    StillCompiler *c=check->compiler;
    type=wky_resolve_type(c,type);
    switch (type->kind) {
    case TYPE_STRUCT: case TYPE_ENUM:
        if (!type->name) return;
        for (size_t i=0; i<check->count; ++i)
            if (!strcmp(type->name,declaration_name(check->nodes[i]))) {
                if (check->nodes[i]->type == NODE_STRUCT_DECL && check->nodes[i]->data.struct_decl.is_opaque) {
                    still_error(STILL_E_TYPE,site,"opaque C struct '%s' requires a pointer",type->name);
                    exit(1);
                }
                layout_declaration(check,i,site); return;
            }
        still_error(STILL_E_TYPE,site,"unknown value type `%s` in aggregate layout",type->name); exit(1);
    case TYPE_ARRAY: case TYPE_OPTION: case TYPE_RESULT:
        layout_type(check,type->inner,site);
        layout_type(check,type->error,site);
        return;
    default:
        return; // Pointers and descriptors have fixed storage independent of their referent.
    }
}

static void duplicate_members(StillCompiler *c, ASTNode *structure) {
    for (ASTNode *field=structure->data.struct_decl.fields; field; field=field->next)
        for (ASTNode *previous=structure->data.struct_decl.fields; previous!=field; previous=previous->next)
            if (!strcmp(previous->data.var_decl.name,field->data.var_decl.name)) {
                still_error(STILL_E_TYPE,structure,"duplicate field `%s` on struct `%s`",field->data.var_decl.name,structure->data.struct_decl.name); exit(1);
            }
}

static int c_layout_member(LayoutCheck *check, Type *type, int indirect) {
    type = wky_resolve_type(check->compiler,type);
    if (!type) return 0;
    switch (type->kind) {
    case TYPE_CHAR: case TYPE_BOOL:
    case TYPE_I8: case TYPE_U8: case TYPE_I16: case TYPE_U16:
    case TYPE_I32: case TYPE_U32: case TYPE_I64: case TYPE_U64:
    case TYPE_F32: case TYPE_F64:
        return 1;
    case TYPE_ARRAY:
        return type->array_len > 0 && c_layout_member(check,type->inner,0);
    case TYPE_PTR: {
        Type *pointee = wky_resolve_type(check->compiler,type->inner);
        return !type->borrowed && pointee &&
            (pointee->kind == TYPE_VOID || (pointee->kind != TYPE_ARRAY && c_layout_member(check,pointee,1)));
    }
    case TYPE_CALLBACK:
        return wky_validate_c_callback(check->compiler,type);
    case TYPE_STRUCT:
        for (size_t i = 0; i < check->count; ++i)
            if (check->nodes[i]->type == NODE_STRUCT_DECL && type->name &&
                !strcmp(type->name,check->nodes[i]->data.struct_decl.name))
                return check->nodes[i]->data.struct_decl.is_c_layout &&
                    (indirect || !check->nodes[i]->data.struct_decl.is_opaque);
        return 0;
    default:
        return 0;
    }
}

void wky_validate_structs(StillCompiler *c, ASTNode *root) {
    size_t count=0;
    for (ASTNode *node=root->next; node; node=node->next)
        if (declaration_name(node)) ++count;
    LayoutCheck check={.compiler=c,.count=count,
        .nodes=arena_alloc(c->arena,sizeof(ASTNode*)*(count ? count : 1)),
        .state=arena_alloc(c->arena,count ? count : 1)};
    size_t at=0;
    for (ASTNode *node=root->next; node; node=node->next) {
        const char *name=declaration_name(node);
        if (name) {
            for (size_t i=0; i<at; ++i)
                if (!strcmp(name,declaration_name(check.nodes[i]))) {
                    still_error(STILL_E_TYPE,node,"duplicate type declaration `%s`",name); exit(1);
                }
            check.nodes[at++]=node;
            if (node->type==NODE_STRUCT_DECL) duplicate_members(c,node);
        }
        if (node->type==NODE_IMPL_BLOCK) {
            ASTNode *structure = NULL;
            for (ASTNode *candidate = root->next; candidate; candidate = candidate->next)
                if (candidate->type == NODE_STRUCT_DECL && !strcmp(candidate->data.struct_decl.name,node->data.impl.struct_name)) {
                    structure = candidate;
                    break;
                }
            for (ASTNode *method = node->data.impl.methods; structure && method; method = method->next) {
                if (method->type != NODE_FUNC_DECL) continue;
                Type receiver = {.kind=TYPE_STRUCT,.name=node->data.impl.struct_name};
                if (method->data.func.is_constructor && !wky_types_same(wky_resolve_type(c,method->data.func.ret_type),&receiver)) {
                    still_error(STILL_E_TYPE,method,"constructor must return its enclosing struct"); exit(1);
                }
                if (!method->data.func.is_destructor) continue;
                if (structure->data.struct_decl.destructor) {
                    still_error(STILL_E_TYPE,method,"a struct may declare only one destructor"); exit(1);
                }
                structure->data.struct_decl.destructor = method;
            }
            for (ASTNode *member=node->data.impl.methods; member; member=member->next) {
                if (member->type!=NODE_VAR_DECL) continue;
                for (ASTNode *block=root->next; block; block=block->next) {
                    if (block->type!=NODE_IMPL_BLOCK) continue;
                    for (ASTNode *other=block->data.impl.methods; other; other=other->next)
                        if (other!=member && other->type==NODE_VAR_DECL &&
                            !strcmp(other->data.var_decl.name,member->data.var_decl.name)) {
                            still_error(STILL_E_TYPE,member,"duplicate associated constant `%s`",member->data.var_decl.name); exit(1);
                        }
                }
            }
        }
    }
    for (size_t i = 0; i < count; ++i) {
        ASTNode *node = check.nodes[i];
        if (node->type != NODE_STRUCT_DECL || !node->data.struct_decl.is_c_layout ||
            node->data.struct_decl.is_opaque) continue;
        if (!node->data.struct_decl.fields || node->data.struct_decl.destructor) {
            still_error(STILL_E_TYPE,node,"@c_layout needs a nonempty record without lifecycle hooks"); exit(1);
        }
        for (ASTNode *field = node->data.struct_decl.fields; field; field = field->next)
            if (!c_layout_member(&check,field->data_type,0) || field->data.var_decl.field_default || field->is_embedded) {
                still_error(STILL_E_TYPE,node,"@c_layout fields must be named C scalars, raw C pointers, callbacks, fixed arrays or @c_layout records");
                exit(1);
            }
    }
    for (size_t i=0; i<count; ++i) layout_declaration(&check,i,check.nodes[i]);
}
