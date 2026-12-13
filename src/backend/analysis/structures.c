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
    for (size_t i=0; i<count; ++i) layout_declaration(&check,i,check.nodes[i]);
}
