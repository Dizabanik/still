#include "still/members.h"
#include <stdio.h>
#include <string.h>

typedef struct MemberSearch {
    ASTNode *structure;
    ASTNode **path;
    unsigned depth;
    struct MemberSearch *next;
} MemberSearch;

int wky_member_visible(ASTNode *member, const char *module) {
    return !member || member->is_pub || !member->module_name || !module ||
        !strcmp(member->module_name, module);
}

/* Resolve a whole breadth level before descending. Two paths to the same
 * declaration still refer to different embedded instances and are ambiguous.
 * Only fields explicitly declared as embedded participate in promotion. */
WkyMemberPath wky_resolve_member(Arena *arena, void *context,
    WkyDeclarationLookup struct_lookup, WkyDeclarationLookup function_lookup,
    const char *struct_name, const char *name, int method) {
    WkyMemberPath result = {0};
    ASTNode *structure = struct_lookup(context, struct_name);
    if (!structure) return result;
    MemberSearch first = {.structure = structure};
    MemberSearch *level = &first;
    while (level) {
        MemberSearch *next_level = NULL, **tail = &next_level;
        for (MemberSearch *entry = level; entry; entry = entry->next) {
            ASTNode *member = NULL;
            if (method) {
                size_t size = strlen(entry->structure->data.struct_decl.name) + strlen(name) + 3;
                char *qualified = arena_alloc(arena, size);
                snprintf(qualified, size, "%s__%s", entry->structure->data.struct_decl.name, name);
                member = function_lookup(context, qualified);
            } else {
                for (ASTNode *field = entry->structure->data.struct_decl.fields; field; field = field->next)
                    if (!strcmp(field->data.var_decl.name, name)) { member = field; break; }
            }
            if (member) {
                ++result.matches;
                result.member = member;
                result.depth = entry->depth + !method;
                result.fields = arena_alloc(arena, sizeof(ASTNode *) * (result.depth ? result.depth : 1));
                if (entry->depth) memcpy(result.fields, entry->path, sizeof(ASTNode *) * entry->depth);
                if (!method) result.fields[entry->depth] = member;
            }
        }
        if (result.matches) return result;
        for (MemberSearch *entry = level; entry; entry = entry->next) {
            for (ASTNode *field = entry->structure->data.struct_decl.fields; field; field = field->next) {
                if (!field->is_embedded || !field->data_type || !field->data_type->name) continue;
                ASTNode *inner = struct_lookup(context, field->data_type->name);
                if (!inner) continue;
                int cycle = inner == structure;
                for (unsigned i = 0; i < entry->depth && !cycle; ++i)
                    cycle = !strcmp(entry->path[i]->data_type->name, field->data_type->name);
                if (cycle) continue; // finite-layout validation reports the source cycle
                MemberSearch *child = arena_alloc(arena, sizeof(*child));
                child->structure = inner; child->depth = entry->depth + 1;
                child->path = arena_alloc(arena, sizeof(ASTNode *) * child->depth);
                if (entry->depth) memcpy(child->path, entry->path, sizeof(ASTNode *) * entry->depth);
                child->path[entry->depth] = field;
                *tail = child; tail = &child->next;
            }
        }
        level = next_level;
    }
    return result;
}
