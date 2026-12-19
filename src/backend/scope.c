#include "backend/internal.h"

// Convert a Whisky identifier (which uses `__` as a path separator inside
// synthesized names) to a dotted path for display. The buffer is arena-
// allocated; the program only calls this from error paths so the lifetime
// is fine.
char *get_var_path(StillCompiler *c, const char *s) {
	if (!s)
		return NULL;
	size_t len = strlen(s);
	char *out = arena_alloc(c->arena, len + 1);
	size_t i = 0, j = 0;
	while (i < len) {
		if (i + 1 < len && s[i] == '_' && s[i + 1] == '_') {
			int at_start = (i == 0);
			int at_end = (i + 2 == len);
			if (!at_start && !at_end) {
				out[j++] = '.';
				i += 2;
				continue;
			}
		}
		out[j++] = s[i++];
	}
	out[j] = '\0';
	return out;
}

const char *resolve_type_name(StillCompiler *c, ASTNode *n) {
	if (n->type == NODE_VAR_REF) {
		Scope *s = scope_find(c, n->data.var_ref.name);
		if (s && s->node && s->node->data_type) {
			Type *t = s->node->data_type;
			while ((t->kind == TYPE_PTR || t->kind == TYPE_AMP) && t->inner)
				t = t->inner;
			if (t->name)
				return t->name;
		}
	}
	if (n->type == NODE_MEMBER_ACCESS)
		return n->data.member_access.member;
	if (n->type == NODE_DEREF)
		return resolve_type_name(c, n->data.deref.expr);
	return "unknown";
}

// Allocate an alloca in the entry block of the current function. Doing the
// alloca at the top of the function (instead of at the use site) is what
// lets mem2reg actually promote it to a register -- so this is a real
// optimization, not a stylistic choice.
LLVMValueRef create_entry_block_alloca(StillCompiler *c, LLVMTypeRef type,
									   const char *name) {
	LLVMBasicBlockRef current_block = LLVMGetInsertBlock(c->builder);
	LLVMBasicBlockRef entry_block = LLVMGetEntryBasicBlock(c->current_func);
	LLVMValueRef first_instr = LLVMGetFirstInstruction(entry_block);
	if (first_instr)
		LLVMPositionBuilderBefore(c->builder, first_instr);
	else
		LLVMPositionBuilderAtEnd(c->builder, entry_block);
	LLVMValueRef alloca_instr = LLVMBuildAlloca(c->builder, type, name);
	unsigned align = 16;
	LLVMTypeRef base_type = type;
	while (LLVMGetTypeKind(base_type) == LLVMArrayTypeKind)
		base_type = LLVMGetElementType(base_type);
	if (LLVMGetTypeKind(base_type) == LLVMStructTypeKind) {
		StructDef *sd = find_struct_def_pub(c, base_type);
		if (sd && sd->declaration->data.struct_decl.align_bytes > 16)
			align = (unsigned)sd->declaration->data.struct_decl.align_bytes;
	}
	LLVMSetAlignment(alloca_instr, align);
	LLVMPositionBuilderAtEnd(c->builder, current_block);
	return alloca_instr;
}

void scope_push(StillCompiler *c, const char *name, LLVMValueRef val,
				LLVMTypeRef type, ASTNode *node) {
	Scope *s = arena_alloc(c->arena, sizeof(Scope));
	s->name = arena_strdup(c->arena, name);
	s->val = val;
	s->type = type;
	s->node = node;
	s->orbit_scope = c->scope_stack;
	s->used = 0;
	s->all_next = c->function_locals;
	c->function_locals = s;
	s->next = c->scope_stack;
	c->scope_stack = s;
}

Scope *scope_find(StillCompiler *c, const char *name) {
	for (Scope *cur = c->scope_stack; cur; cur = cur->next) {
		if (strcmp(cur->name, name) == 0) {
			cur->used = 1;
			return cur;
		}
	}
	return NULL;
}
