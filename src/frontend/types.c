#include "still/ast.h"
#include <string.h>

int wky_types_same(Type *a, Type *b) {
	while (a && b) {
		if (a->kind != b->kind)
			return 0;
		if (a->is_const_param != b->is_const_param ||
		    (a->is_const_param && a->const_val != b->const_val))
			return 0;
        if (a->value_expr != b->value_expr &&
            (!a->value_expr || !b->value_expr || strcmp(a->value_expr->key, b->value_expr->key)))
            return 0;
		if (a->is_secret != b->is_secret ||
		    ((a->kind == TYPE_PTR || a->kind == TYPE_AMP) && a->borrowed != b->borrowed))
			return 0;
        if ((a->kind == TYPE_REF || a->kind == TYPE_SLICE || a->kind == TYPE_STRIDE) &&
		    a->origin_access != b->origin_access)
			return 0;
		if (a->kind==TYPE_RESULT && !wky_types_same(a->error,b->error)) return 0;
        if (a->kind == TYPE_CALLBACK || a->kind == TYPE_BOX_LAMBDA) {
            if (a->argument_count != b->argument_count) return 0;
            if (a->kind == TYPE_BOX_LAMBDA && a->lambda_kind != b->lambda_kind) return 0;
            if (a->has_effect_bound != b->has_effect_bound ||
                (a->has_effect_bound && a->effect_bound != b->effect_bound)) return 0;
            if (a->kind == TYPE_CALLBACK &&
                (a->name != b->name) && (!a->name || !b->name || strcmp(a->name, b->name) != 0))
                return 0;
            for (int i = 0; i < a->argument_count; ++i)
                if (a->fn_param_modes[i] != b->fn_param_modes[i] ||
                    !wky_types_same(a->arguments[i],b->arguments[i])) return 0;
        }
        if (a->kind == TYPE_STRUCT || a->kind == TYPE_ALIAS || a->kind == TYPE_ENUM ||
			a->kind == TYPE_CHAN || a->kind == TYPE_INTERFACE_BOX || a->kind == TYPE_INTERFACE_VIEW) {
			const char *an = a->name, *bn = b->name;
			if (an != bn && (!an || !bn || strcmp(an, bn) != 0))
				return 0;
			// Structs/chans have no further structure to compare here;
			// the name is the identity.
            if (a->kind == TYPE_CHAN || a->kind == TYPE_ALIAS) return wky_types_same(a->inner, b->inner);
            if (a->argument_count != b->argument_count) return 0;
            for (int i = 0; i < a->argument_count; ++i)
                if (!wky_types_same(a->arguments[i], b->arguments[i])) return 0;
            return 1;
		}
		if (a->kind == TYPE_ARRAY && a->array_len != b->array_len)
			return 0;
		if (a->kind == TYPE_SIMD && (a->array_len != b->array_len || a->is_native_simd != b->is_native_simd))
			return 0;
		if (a->kind == TYPE_SIMD_MASK && (a->array_len != b->array_len || a->is_native_simd != b->is_native_simd))
			return 0;
		if (a->kind == TYPE_TENSOR) {
			if (a->has_tensor_shape && b->has_tensor_shape) {
				if (a->shape_tuple_var || b->shape_tuple_var) return 1;
				if (a->shape_rank != b->shape_rank) return 0;
				for (int i = 0; i < a->shape_rank; ++i) {
					if (a->shape_dims[i] >= 0 && b->shape_dims[i] >= 0 &&
					    a->shape_dims[i] != b->shape_dims[i])
						return 0;
				}
			}
			return 1;
		}
		if (a->kind == TYPE_NN_MODULE) {
			if (!a->name || !b->name) return 1;
			return strcmp(a->name, b->name) == 0;
		}
		if (a->kind == TYPE_OPTIM || a->kind == TYPE_DATALOADER ||
		    a->kind == TYPE_LR_SCHEDULER || a->kind == TYPE_GRAD_SCALER)
			return 1;
		a = a->inner;
		b = b->inner;
	}
	return a == b; // both NULL ends the walk
}
