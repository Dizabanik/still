#include "backend/internal.h"

void wky_literal_context(StillCompiler *c,ASTNode *n,Type *type) {
    if (n && type && n->type==NODE_MATCH) n->data_type=type;
    if (n && n->type==NODE_CALL && !n->data_type && n->data.call.callee &&
        n->data.call.callee->type==NODE_VAR_REF) {
        const char *name=n->data.call.callee->data.var_ref.name;
        if (!strcmp(name,"own") || !strcmp(name,"try_own") || !strcmp(name,"arena") ||
            !strcmp(name,"arena_new") || !strcmp(name,"try_arena_new") || !strcmp(name,"ok") ||
            !strcmp(name,"err") || !strcmp(name,"some") || !strcmp(name,"none") || !strcmp(name,"make_chan")) n->data_type=type;
    }
	if (!n || n->type!=NODE_STRUCT_LITERAL) return;
	if (!n->data_type) n->data_type=type;
    Type *actual=wky_resolve_type(c,n->data_type);
    wky_check_value_type(c,n,actual);
	if (!actual || (actual->kind!=TYPE_STRUCT && actual->kind!=TYPE_ARRAY)) {
		still_error(STILL_E_TYPE,n,"aggregate literals require a struct or fixed array; use a typed constructor for other values");
		exit(1);
	}
}
LiteralPlan wky_literal_plan(StillCompiler *c,ASTNode *n,LLVMTypeRef type) {
	wky_literal_context(c,n,n->data_type);
	unsigned count=0,fields=LLVMCountStructElementTypes(type),position=0;
	for (StructInitItem *item=n->data.struct_lit.items; item; item=item->next) ++count;
	LiteralPlan plan={.indices=arena_alloc(c->arena,(count ? count : 1)*sizeof(unsigned)),
		.provided=arena_alloc(c->arena,fields ? fields : 1)};
	unsigned at=0;
	StructDef *definition=find_struct_def_pub(c,type);
    if (definition) fields=(unsigned)definition->field_count;
	for (StructInitItem *item=n->data.struct_lit.items; item; item=item->next,++at) {
		if (item->spread_from) {
			if (plan.spread) { still_error(STILL_E_ARGS,n,"a struct initializer permits one spread base"); exit(1); }
			plan.spread=item; continue;
		}
		unsigned index;
		if (item->field_name) index=(unsigned)get_field_index(c,type,item->field_name);
		else {
			while (position<fields && plan.provided[position]) ++position;
			index=position++;
		}
		if (index>=fields) { still_error(STILL_E_ARITY,n,"too many fields in struct initializer"); exit(1); }
		if (definition && !wky_member_visible(definition->fields[index].declaration,n->module_name)) {
			still_error(STILL_E_SCOPE,n,"private field `%s` in struct initializer",definition->fields[index].name); exit(1);
		}
		if (plan.provided[index]) { still_error(STILL_E_ARGS,n,"duplicate field in struct initializer"); exit(1); }
		plan.provided[index]=1; plan.indices[at]=index;
	}
	if (definition && !plan.spread) {
		for (unsigned i=0; i<fields; ++i)
			if (!wky_member_visible(definition->fields[i].declaration,n->module_name)) {
				still_error(STILL_E_SCOPE,n,"private field `%s` requires construction in its declaring module",definition->fields[i].name); exit(1);
			}
	}
	return plan;
}
LLVMValueRef wky_codegen_literal(StillCompiler *c,ASTNode *n) {
	wky_literal_context(c,n,n->data_type);
	LLVMTypeRef type=get_llvm_type(c,n->data_type);
	LLVMValueRef value=LLVMConstNull(type);
	Type *actual=wky_resolve_type(c,n->data_type);
	DeferFrame *saved_defers=c->defer_stack;
	LLVMValueRef guard=NULL;
	if (wky_contains_managed(c,actual,1)) {
		guard=create_entry_block_alloca(c,type,"literal_cleanup");
		LLVMBuildStore(c->builder,value,guard); wky_memory_defer_value(c,guard,actual);
	}
	if (LLVMGetTypeKind(type)==LLVMArrayTypeKind) {
		unsigned index=0,length=LLVMGetArrayLength(type);
		for (StructInitItem *item=n->data.struct_lit.items; item; item=item->next,++index) {
			if ((item->field_name && !item->is_shorthand) || item->spread_from) { still_error(STILL_E_ARGS,n,"array initializers require positional elements"); exit(1); }
			if (index>=length) { still_error(STILL_E_ARITY,n,"too many elements in array initializer"); exit(1); }
			wky_literal_context(c,item->value,actual->inner);
			LLVMValueRef element=codegen_expr(c,item->value);
			element=coerce_value(c,element,wky_expr_type(c,item->value),LLVMGetElementType(type),actual->inner);
			value=LLVMBuildInsertValue(c->builder,value,element,index,"array_element");
			if (guard) LLVMBuildStore(c->builder,value,guard);
		}
		if (guard) LLVMBuildStore(c->builder,LLVMConstNull(type),guard);
		c->defer_stack=saved_defers;
		return value;
	}
    ASTNode *destructor = wky_struct_destructor(c,actual);
	LiteralPlan plan=wky_literal_plan(c,n,type);
    if (destructor && plan.spread) {
        still_error(STILL_E_TYPE,n,"structs with a destructor cannot use spread initialization"); exit(1);
    }
	StructDef *definition=find_struct_def_pub(c,type);
	if (definition && definition->declaration->data.struct_decl.is_c_union) {
		if (plan.spread) { still_error(STILL_E_TYPE,n,"C union initializers do not support spread syntax"); exit(1); }
		unsigned provided_count=0;
		for (StructInitItem *item=n->data.struct_lit.items; item; item=item->next) ++provided_count;
		if (provided_count>1) { still_error(STILL_E_ARGS,n,"C union initializer may specify at most one member"); exit(1); }
		if (provided_count==1) {
			StructInitItem *item=n->data.struct_lit.items;
			unsigned index=plan.indices[0];
			Type *field_type=definition->fields[index].ast_type;
			wky_literal_context(c,item->value,field_type);
			LLVMValueRef field=codegen_expr(c,item->value);
			field=coerce_value(c,field,wky_expr_type(c,item->value),
				definition->fields[index].type,field_type);
			LLVMValueRef slot=create_entry_block_alloca(c,type,"union_init");
			LLVMBuildStore(c->builder,value,slot);
			LLVMBuildStore(c->builder,field,slot);
			value=LLVMBuildLoad2(c->builder,type,slot,"union_value");
		}
		if (guard) LLVMBuildStore(c->builder,LLVMConstNull(type),guard);
		c->defer_stack=saved_defers;
		return value;
	}
	if (plan.spread) {
		wky_literal_context(c,plan.spread->spread_from,actual);
		value=codegen_expr(c,plan.spread->spread_from);
		if (guard) LLVMBuildStore(c->builder,value,guard);
		if (LLVMTypeOf(value)!=type) { still_error(STILL_E_TYPE,n,"spread base must have the same struct type"); exit(1); }
	} else if (definition) {
		for (int i=0; i<definition->field_count; ++i) {
			ASTNode *default_value=definition->fields[i].default_expr;
			if (!default_value || plan.provided[i]) continue;
			wky_literal_context(c,default_value,definition->fields[i].ast_type);
			LLVMValueRef field=codegen_expr(c,default_value);
			field=coerce_value(c,field,wky_expr_type(c,default_value),
				definition->fields[i].type,definition->fields[i].ast_type);
			unsigned elem_i = definition->fields[i].llvm_index;
			value=LLVMBuildInsertValue(c->builder,value,field,elem_i,"default_field");
			if (guard) LLVMBuildStore(c->builder,value,guard);
		}
	}
	unsigned at=0;
	for (StructInitItem *item=n->data.struct_lit.items; item; item=item->next,++at) {
		if (item->spread_from) continue;
		unsigned index=plan.indices[at];
		unsigned llvm_index=definition ? definition->fields[index].llvm_index : index;
		Type *field_type=definition ? definition->fields[index].ast_type : NULL;
        if (plan.spread && wky_contains_managed(c,field_type,1)) {
            LLVMValueRef previous=LLVMBuildExtractValue(c->builder,value,llvm_index,"replaced_field");
			value=LLVMBuildInsertValue(c->builder,value,LLVMConstNull(LLVMTypeOf(previous)),llvm_index,"field_removed");
			if (guard) LLVMBuildStore(c->builder,value,guard);
            LLVMValueRef slot=create_entry_block_alloca(c,LLVMTypeOf(previous),"replaced_field");
            LLVMBuildStore(c->builder,previous,slot);
            wky_memory_cleanup_value(c,slot,field_type);
        }
		wky_literal_context(c,item->value,field_type);
		LLVMValueRef field=codegen_expr(c,item->value);
		field=coerce_value(c,field,wky_expr_type(c,item->value),LLVMStructGetTypeAtIndex(type,llvm_index),field_type);
		value=LLVMBuildInsertValue(c->builder,value,field,llvm_index,"explicit_field");
		if (guard) LLVMBuildStore(c->builder,value,guard);
	}
	if (destructor) {
		value = LLVMBuildInsertValue(c->builder,value,LLVMConstInt(LLVMInt8TypeInContext(c->context),1,0),
		                             LLVMCountStructElementTypes(type)-1,"initialized_struct");
	}
	if (guard) LLVMBuildStore(c->builder,LLVMConstNull(type),guard);
	c->defer_stack=saved_defers;
	return value;
}
