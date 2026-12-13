#ifndef STILL_MEMBERS_H
#define STILL_MEMBERS_H
#include "still/ast.h"

typedef ASTNode *(*WkyDeclarationLookup)(void *context, const char *name);
typedef ASTNode *(*WkyMethodLookup)(void *context, const char *type, const char *name);
typedef struct {
    ASTNode **fields;
    unsigned depth;
    ASTNode *member;
    unsigned matches;
} WkyMemberPath;

WkyMemberPath wky_resolve_member(Arena *arena, void *context,
    WkyDeclarationLookup struct_lookup, WkyMethodLookup function_lookup,
    const char *struct_name, const char *member, int method);
int wky_member_visible(ASTNode *member, const char *module);
#endif
