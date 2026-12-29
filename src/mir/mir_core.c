#include "still/mir.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

MirModule *mir_module_new(Arena *arena, const char *name) {
    MirModule *m = arena_alloc(arena, sizeof(*m));
    memset(m, 0, sizeof(*m));
    m->arena = arena;
    m->name = name ? arena_strdup(arena, name) : "unnamed";
    m->next_type_id = 1;
    return m;
}

static MirType *alloc_type(MirModule *m, MirTypeKind kind) {
    MirType *t = arena_alloc(m->arena, sizeof(*t));
    memset(t, 0, sizeof(*t));
    t->kind = kind;
    t->type_id = m->next_type_id++;
    return t;
}

MirType *mir_type_prim(MirModule *m, MirTypeKind kind) {
    return alloc_type(m, kind);
}

MirType *mir_type_owner(MirModule *m, MirType *inner) {
    MirType *t = alloc_type(m, MIR_TY_OWNER);
    t->inner = inner;
    t->is_view = inner ? inner->is_view : 0;
    t->is_secret = inner ? inner->is_secret : 0;
    return t;
}

MirType *mir_type_heap(MirModule *m, MirType *inner) {
    MirType *t = alloc_type(m, MIR_TY_HEAP);
    t->inner = inner;
    t->is_view = inner ? inner->is_view : 0;
    t->is_secret = inner ? inner->is_secret : 0;
    return t;
}

MirType *mir_type_shared(MirModule *m, MirType *inner, int is_atomic) {
    MirType *t = alloc_type(m, is_atomic ? MIR_TY_ATOMIC_SHARED : MIR_TY_SHARED);
    t->inner = inner;
    t->is_view = inner ? inner->is_view : 0;
    t->is_secret = inner ? inner->is_secret : 0;
    return t;
}

MirType *mir_type_atomic(MirModule *m, MirType *inner) {
    MirType *t = alloc_type(m, MIR_TY_ATOMIC);
    t->inner = inner;
    t->is_view = 0;
    t->is_secret = inner ? inner->is_secret : 0;
    return t;
}

int mir_type_is_atomic_value(const MirType *t) {
    if (!t) return 0;
    switch (t->kind) {
    case MIR_TY_BOOL:
    case MIR_TY_I8:
    case MIR_TY_I16:
    case MIR_TY_I32:
    case MIR_TY_I64:
    case MIR_TY_I128:
    case MIR_TY_U8:
    case MIR_TY_U16:
    case MIR_TY_U32:
    case MIR_TY_U64:
    case MIR_TY_U128:
    case MIR_TY_RAW_PTR:
        return 1;
    default:
        return 0;
    }
}

int mir_type_size_lock_free(const MirType *t) {
    if (!t) return 0;
    const MirType *v = (t->kind == MIR_TY_ATOMIC) ? t->inner : t;
    if (!v) return 0;
    switch (v->kind) {
    case MIR_TY_BOOL:
    case MIR_TY_I8: case MIR_TY_U8:
    case MIR_TY_I16: case MIR_TY_U16:
    case MIR_TY_I32: case MIR_TY_U32:
    case MIR_TY_I64: case MIR_TY_U64:
    case MIR_TY_I128: case MIR_TY_U128:
    case MIR_TY_RAW_PTR:
        return 1;
    default:
        return 0;
    }
}

MirType *mir_type_view_ref(MirModule *m, MirOriginAccess access, MirType *inner) {
    MirType *t = alloc_type(m, MIR_TY_VIEW_REF);
    t->access = access;
    t->inner = inner;
    t->is_view = 1;
    t->is_secret = inner ? inner->is_secret : 0;
    return t;
}

MirType *mir_type_view_slice(MirModule *m, MirOriginAccess access, MirType *inner) {
    MirType *t = alloc_type(m, MIR_TY_VIEW_SLICE);
    t->access = access;
    t->inner = inner;
    t->is_view = 1;
    t->is_secret = inner ? inner->is_secret : 0;
    return t;
}

MirType *mir_type_stride(MirModule *m, MirOriginAccess access, MirType *inner) {
    MirType *t = mir_type_view_slice(m, access, inner);
    t->kind = MIR_TY_STRIDE;
    return t;
}

MirType *mir_type_vec(MirModule *m, MirType *inner) {
    MirType *t = alloc_type(m, MIR_TY_VEC);
    t->inner = inner;
    t->is_view = inner ? inner->is_view : 0;
    t->is_secret = inner ? inner->is_secret : 0;
    return t;
}

MirType *mir_type_array(MirModule *m, MirType *inner, uint64_t len) {
    MirType *t = alloc_type(m, MIR_TY_ARRAY);
    t->inner = inner;
    t->array_len = len;
    t->is_view = inner ? inner->is_view : 0;
    t->is_secret = inner ? inner->is_secret : 0;
    return t;
}

MirType *mir_type_simd(MirModule *m, MirType *elem, uint64_t lanes, int is_native) {
    MirType *t = alloc_type(m, MIR_TY_SIMD);
    t->inner = elem;
    t->array_len = lanes;
    t->is_native_simd = is_native ? 1 : 0;
    t->is_secret = elem ? elem->is_secret : 0;
    return t;
}

MirType *mir_type_simd_mask(MirModule *m, uint64_t lanes, int is_native) {
    MirType *t = alloc_type(m, MIR_TY_SIMD_MASK);
    t->array_len = lanes;
    t->is_native_simd = is_native ? 1 : 0;
    return t;
}

MirType *mir_type_torch_handle(MirModule *m, MirTypeKind kind, const char *name) {
    MirType *t = alloc_type(m, kind);
    if (name) t->name = arena_strdup(m->arena, name);
    return t;
}

int mir_type_is_torch_handle(const MirType *t) {
    return t && (t->kind == MIR_TY_TENSOR || t->kind == MIR_TY_NN_MODULE ||
                 t->kind == MIR_TY_OPTIM || t->kind == MIR_TY_DATALOADER ||
                 t->kind == MIR_TY_LR_SCHEDULER || t->kind == MIR_TY_GRAD_SCALER);
}

static const char *g_wky_simd_target_feature = NULL;

void wky_set_simd_target_feature(const char *feat) {
    g_wky_simd_target_feature = (feat && feat[0]) ? feat : NULL;
}

const char *wky_get_simd_target_feature(void) {
    return g_wky_simd_target_feature;
}

uint32_t wky_simd_native_bytes(const char *target_feature, const char *target_triple) {
    if (target_feature && target_feature[0]) {
        if (strstr(target_feature, "avx512")) return 64u;
        if (strstr(target_feature, "avx2")) return 32u;
        if (strstr(target_feature, "neon") || strstr(target_feature, "sse")) return 16u;
    }
    if (target_triple && (strstr(target_triple, "x86_64") || strstr(target_triple, "amd64")))
        return 16u;
    return 16u;
}

MirType *mir_type_option(MirModule *m, MirType *inner) {
    MirType *t = alloc_type(m, MIR_TY_OPTION);
    t->inner = inner;
    t->is_view = inner ? inner->is_view : 0;
    t->is_secret = inner ? inner->is_secret : 0;
    return t;
}

MirType *mir_type_result(MirModule *m, MirType *ok, MirType *err) {
    MirType *t = alloc_type(m, MIR_TY_RESULT);
    t->inner = ok;
    t->error = err;
    t->is_view = (ok && ok->is_view) || (err && err->is_view);
    t->is_secret = (ok && ok->is_secret) || (err && err->is_secret);
    return t;
}

MirType *mir_type_fault(MirModule *m, const char *kind_name) {
    MirType *t = alloc_type(m, MIR_TY_FAULT);
    t->name = kind_name ? arena_strdup(m->arena, kind_name) : "Unknown";
    return t;
}

MirType *mir_type_struct(MirModule *m, const char *name, int is_view) {
    MirType *t = alloc_type(m, MIR_TY_STRUCT);
    t->name = name ? arena_strdup(m->arena, name) : "anon";
    t->is_view = is_view ? 1 : 0;
    return t;
}

MirType *mir_type_callback(MirModule *m, MirCallbackParam *params, uint32_t count,
                           MirType *ret, uint32_t *ret_from, uint32_t ret_from_count) {
    MirType *t = alloc_type(m, MIR_TY_CALLBACK);
    if (count) {
        t->cb_params = arena_alloc(m->arena, sizeof(*params) * count);
        memcpy(t->cb_params, params, sizeof(*params) * count);
        t->cb_param_count = count;
    }
    t->cb_ret = ret;
    if (ret_from_count) {
        t->cb_ret_from = arena_alloc(m->arena, sizeof(*ret_from) * ret_from_count);
        memcpy(t->cb_ret_from, ret_from, sizeof(*ret_from) * ret_from_count);
        t->cb_ret_from_count = ret_from_count;
    }
    return t;
}

MirType *mir_type_box_lambda(MirModule *m, MirCallbackParam *params, uint32_t count,
                             MirType *ret, int lambda_kind, int has_effect_bound,
                             uint32_t effect_bound) {
    MirType *t = alloc_type(m, MIR_TY_BOX_LAMBDA);
    if (count) {
        t->cb_params = arena_alloc(m->arena, sizeof(*params) * count);
        memcpy(t->cb_params, params, sizeof(*params) * count);
        t->cb_param_count = count;
    }
    t->cb_ret = ret;
    t->lambda_kind = lambda_kind;
    t->has_effect_bound = has_effect_bound;
    t->effect_bound = effect_bound;
    return t;
}

MirStruct *mir_add_struct(MirModule *m, const char *name, int is_view, int is_unique,
                          MirField *fields, uint32_t field_count) {
    MirStruct *s = arena_alloc(m->arena, sizeof(*s));
    memset(s, 0, sizeof(*s));
    s->name = name ? arena_strdup(m->arena, name) : "anon";
    s->is_view = is_view ? 1 : 0;
    s->is_unique = is_unique ? 1 : 0;
    s->struct_id = ++m->struct_count;
    s->inv_ast_mode = -1;
    if (field_count) {
        s->fields = arena_alloc(m->arena, sizeof(*fields) * field_count);
        for (uint32_t i = 0; i < field_count; ++i) {
            s->fields[i].name = fields[i].name ? arena_strdup(m->arena, fields[i].name) : "";
            s->fields[i].type = fields[i].type;
            s->fields[i].is_pub = fields[i].is_pub;
            s->fields[i].line = fields[i].line;
        }
        s->field_count = field_count;
    }
    s->next = m->structs;
    m->structs = s;
    mir_compute_struct_flags(m);
    return s;
}

MirStruct *mir_find_struct(const MirModule *m, const char *name) {
    if (!m || !name) return NULL;
    for (MirStruct *s = m->structs; s; s = s->next) {
        if (!strcmp(s->name, name)) return s;
    }
    return NULL;
}

MirRefinement *mir_add_refinement(MirModule *m, const char *name, MirType *base_type,
                                  const char *pred_expr, uint32_t line) {
    if (!m || !name || !pred_expr) return NULL;
    MirRefinement *r = arena_alloc(m->arena, sizeof(*r));
    memset(r, 0, sizeof(*r));
    r->name = arena_strdup(m->arena, name);
    r->base_type = base_type;
    r->pred_expr = arena_strdup(m->arena, pred_expr);
    r->line = line;
    r->next = m->refinements;
    m->refinements = r;
    m->refinement_count++;
    return r;
}

MirRefinement *mir_find_refinement(const MirModule *m, const char *name) {
    if (!m || !name) return NULL;
    for (MirRefinement *r = m->refinements; r; r = r->next) {
        if (!strcmp(r->name, name)) return r;
    }
    return NULL;
}

MirEnum *mir_add_enum(MirModule *m, const char *name, MirEnumVariant *variants,
                      uint32_t variant_count, int is_pub, uint32_t line) {
    MirEnum *e = arena_alloc(m->arena, sizeof(*e));
    memset(e, 0, sizeof(*e));
    e->name = name ? arena_strdup(m->arena, name) : "anon_enum";
    e->is_pub = is_pub ? 1 : 0;
    e->line = line;
    if (variant_count && variants) {
        e->variants = arena_alloc(m->arena, sizeof(*variants) * variant_count);
        for (uint32_t i = 0; i < variant_count; ++i) {
            e->variants[i] = variants[i];
            e->variants[i].name = variants[i].name ? arena_strdup(m->arena, variants[i].name) : "";
            if (variants[i].payload_count > 0) e->has_payload = 1;
        }
        e->variant_count = variant_count;
    }
    e->next = m->enums;
    m->enums = e;
    m->enum_count++;
    return e;
}

MirEnum *mir_find_enum(const MirModule *m, const char *name) {
    if (!m || !name) return NULL;
    for (MirEnum *e = m->enums; e; e = e->next) {
        if (!strcmp(e->name, name)) return e;
    }
    return NULL;
}

MirEnumVariant *mir_find_enum_variant(const MirEnum *e, const char *variant_name) {
    if (!e || !variant_name) return NULL;
    for (uint32_t i = 0; i < e->variant_count; ++i) {
        if (!strcmp(e->variants[i].name, variant_name)) return &e->variants[i];
    }
    return NULL;
}

static int type_is_view_depth(const MirModule *m, const MirType *t, uint32_t depth) {
    if (!t || depth > 64) return 0;
    if (t->is_view) return 1;
    switch (t->kind) {
    case MIR_TY_VIEW_REF:
    case MIR_TY_VIEW_SLICE:
    case MIR_TY_STRIDE:
        return 1;
    case MIR_TY_OWNER:
    case MIR_TY_HEAP:
    case MIR_TY_SHARED:
    case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_VEC:
    case MIR_TY_ARRAY:
    case MIR_TY_OPTION:
        return type_is_view_depth(m, t->inner, depth + 1);
    case MIR_TY_RESULT:
        return type_is_view_depth(m, t->inner, depth + 1) ||
               type_is_view_depth(m, t->error, depth + 1);
    case MIR_TY_STRUCT: {
        MirStruct *s = mir_find_struct(m, t->name);
        return s ? s->is_view : 0;
    }
    case MIR_TY_ENUM: {
        MirEnum *e = mir_find_enum(m, t->name);
        if (!e) return 0;
        for (uint32_t i = 0; i < e->variant_count; ++i)
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j)
                if (type_is_view_depth(m, e->variants[i].payload_types[j], depth + 1)) return 1;
        return 0;
    }
    default:
        return 0;
    }
}

static int type_is_unique_depth(const MirModule *m, const MirType *t, uint32_t depth) {
    if (!t || depth > 64) return 0;
    switch (t->kind) {
    case MIR_TY_OWNER:
    case MIR_TY_HEAP:
    case MIR_TY_VEC:
    case MIR_TY_FAULT:
    case MIR_TY_ATOMIC:
    case MIR_TY_BOX_LAMBDA:
        return 1;
    case MIR_TY_ARRAY:
    case MIR_TY_OPTION:
        return type_is_unique_depth(m, t->inner, depth + 1);
    case MIR_TY_RESULT:
        return type_is_unique_depth(m, t->inner, depth + 1) ||
               type_is_unique_depth(m, t->error, depth + 1);
    case MIR_TY_STRUCT: {
        MirStruct *s = mir_find_struct(m, t->name);
        return s ? s->is_unique : 0;
    }
    case MIR_TY_ENUM: {
        MirEnum *e = mir_find_enum(m, t->name);
        if (!e) return 0;
        for (uint32_t i = 0; i < e->variant_count; ++i)
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j)
                if (type_is_unique_depth(m, e->variants[i].payload_types[j], depth + 1)) return 1;
        return 0;
    }
    default:
        return 0;
    }
}

void mir_compute_struct_flags(MirModule *m) {
    int changed = 1;
    while (changed) {
        changed = 0;
        for (MirStruct *s = m->structs; s; s = s->next) {
            for (uint32_t i = 0; i < s->field_count; ++i) {
                if (!s->is_view && type_is_view_depth(m, s->fields[i].type, 0)) {
                    s->is_view = 1;
                    changed = 1;
                }
                if (!s->is_unique && type_is_unique_depth(m, s->fields[i].type, 0)) {
                    s->is_unique = 1;
                    changed = 1;
                }
            }
        }
    }
}

int mir_type_is_view(const MirModule *m, const MirType *t) {
    return type_is_view_depth(m, t, 0);
}

int mir_type_is_owner(const MirModule *m, const MirType *t) {
    (void)m;
    return t && (t->kind == MIR_TY_OWNER || t->kind == MIR_TY_HEAP ||
                 t->kind == MIR_TY_VEC || t->kind == MIR_TY_FAULT);
}

int mir_type_is_unique(const MirModule *m, const MirType *t) {
    return type_is_unique_depth(m, t, 0);
}

int mir_type_is_shared(const MirModule *m, const MirType *t) {
    return t && (t->kind == MIR_TY_SHARED || t->kind == MIR_TY_ATOMIC_SHARED);
}

static int type_has_heap_drop_depth(const MirModule *m, const MirType *t, uint32_t depth) {
    if (!t || depth > 64) return 0;
    switch (t->kind) {
    case MIR_TY_OWNER:
    case MIR_TY_HEAP:
    case MIR_TY_SHARED:
    case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_VEC:
    case MIR_TY_BOX_LAMBDA:
    case MIR_TY_TENSOR:
    case MIR_TY_NN_MODULE:
    case MIR_TY_OPTIM:
    case MIR_TY_DATALOADER:
    case MIR_TY_LR_SCHEDULER:
    case MIR_TY_GRAD_SCALER:
        return 1;
    case MIR_TY_ARRAY:
    case MIR_TY_OPTION:
        return type_has_heap_drop_depth(m, t->inner, depth + 1);
    case MIR_TY_RESULT:
        return type_has_heap_drop_depth(m, t->inner, depth + 1) ||
               type_has_heap_drop_depth(m, t->error, depth + 1);
    case MIR_TY_STRUCT: {
        MirStruct *s = mir_find_struct(m, t->name);
        if (!s) return 0;
        if (s->destructor) return 1;
        for (uint32_t i = 0; i < s->field_count; ++i)
            if (type_has_heap_drop_depth(m, s->fields[i].type, depth + 1)) return 1;
        return 0;
    }
    case MIR_TY_ENUM: {
        MirEnum *e = mir_find_enum(m, t->name);
        if (!e) return 0;
        for (uint32_t i = 0; i < e->variant_count; ++i)
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j)
                if (type_has_heap_drop_depth(m, e->variants[i].payload_types[j], depth + 1)) return 1;
        return 0;
    }
    default:
        return 0;
    }
}

int mir_type_has_heap_drop(const MirModule *m, const MirType *t) {
    return type_has_heap_drop_depth(m, t, 0);
}

static int type_has_destructor(const MirModule *m, const MirType *type,
                               const MirStruct *match, const MirType **parents, uint32_t depth) {
    if (!type || depth > 64) return 0;
    for (uint32_t i = 0; i < depth; ++i)
        if (parents[i] == type) return 0;
    parents[depth] = type;
    switch (type->kind) {
    case MIR_TY_ARRAY: case MIR_TY_VEC: case MIR_TY_OPTION:
        return type_has_destructor(m, type->inner, match, parents, depth + 1);
    case MIR_TY_RESULT:
        return type_has_destructor(m, type->inner, match, parents, depth + 1) ||
               type_has_destructor(m, type->error, match, parents, depth + 1);
    case MIR_TY_STRUCT: {
        const MirStruct *s = mir_find_struct(m, type->name);
        if (s && s->destructor && (!match || s == match)) return 1;
        for (uint32_t i = 0; s && i < s->field_count; ++i)
            if (type_has_destructor(m, s->fields[i].type, match, parents, depth + 1)) return 1;
        return 0;
    }
    case MIR_TY_ENUM: {
        const MirEnum *e = mir_find_enum(m, type->name);
        for (uint32_t i = 0; e && i < e->variant_count; ++i)
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j)
                if (type_has_destructor(m, e->variants[i].payload_types[j], match, parents, depth + 1)) return 1;
        return 0;
    }
    default:
        return 0;
    }
}

int mir_type_has_destructor(const MirModule *m, const MirType *type) {
    return mir_type_drops_struct(m, type, NULL);
}

int mir_type_drops_struct(const MirModule *m, const MirType *type, const MirStruct *s) {
    const MirType *parents[65];
    return type_has_destructor(m, type, s, parents, 0);
}

static int type_has_inv_depth(const MirModule *m, const MirType *t, uint32_t depth);

static int struct_has_inv_depth(const MirModule *m, const MirStruct *s, uint32_t depth) {
    if (!m || !s || depth > 64) return 0;
    if (s->inv_expr && s->inv_expr[0] && !s->is_opaque) return 1;
    for (uint32_t i = 0; i < s->field_count; ++i) {
        if (type_has_inv_depth(m, s->fields[i].type, depth + 1)) return 1;
    }
    return 0;
}

static int type_has_inv_depth(const MirModule *m, const MirType *t, uint32_t depth) {
    if (!m || !t || depth > 64) return 0;
    switch (t->kind) {
    case MIR_TY_STRUCT: {
        const MirStruct *s = mir_find_struct(m, t->name);
        return struct_has_inv_depth(m, s, depth + 1);
    }
    case MIR_TY_ARRAY:
    case MIR_TY_VIEW_REF:
    case MIR_TY_VIEW_SLICE:
    case MIR_TY_STRIDE:
    case MIR_TY_VEC:
    case MIR_TY_OWNER:
    case MIR_TY_HEAP:
    case MIR_TY_OPTION:
        return type_has_inv_depth(m, t->inner, depth + 1);
    case MIR_TY_RESULT:
        return type_has_inv_depth(m, t->inner, depth + 1) ||
               type_has_inv_depth(m, t->error, depth + 1);
    default:
        return 0;
    }
}

int mir_struct_has_inv(const MirModule *m, const MirStruct *s) {
    return struct_has_inv_depth(m, s, 0);
}

int mir_type_has_inv(const MirModule *m, const MirType *type) {
    return type_has_inv_depth(m, type, 0);
}

int mir_module_has_inv(const MirModule *m) {
    if (!m) return 0;
    for (const MirStruct *s = m->structs; s; s = s->next) {
        if (s->inv_expr && s->inv_expr[0] && !s->is_opaque) return 1;
    }
    return 0;
}

static int type_contains_owner_depth(const MirModule *m, const MirType *t, uint32_t depth) {
    if (!t || depth > 64) return 0;
    switch (t->kind) {
    case MIR_TY_OWNER:
    case MIR_TY_HEAP:
    case MIR_TY_SHARED:
    case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_VEC:
    case MIR_TY_FAULT:
    case MIR_TY_BOX_LAMBDA:
        return 1;
    case MIR_TY_VIEW_REF:
    case MIR_TY_VIEW_SLICE:
    case MIR_TY_STRIDE:
        return 0;
    case MIR_TY_ARRAY:
    case MIR_TY_OPTION:
        return type_contains_owner_depth(m, t->inner, depth + 1);
    case MIR_TY_RESULT:
        return type_contains_owner_depth(m, t->inner, depth + 1) ||
               type_contains_owner_depth(m, t->error, depth + 1);
    case MIR_TY_STRUCT: {
        MirStruct *s = mir_find_struct(m, t->name);
        if (!s) return 0;
        if (s->is_unique) return 1;
        for (uint32_t i = 0; i < s->field_count; ++i) {
            if (type_contains_owner_depth(m, s->fields[i].type, depth + 1)) return 1;
        }
        return 0;
    }
    case MIR_TY_ENUM: {
        MirEnum *e = mir_find_enum(m, t->name);
        if (!e) return 0;
        for (uint32_t i = 0; i < e->variant_count; ++i)
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j)
                if (type_contains_owner_depth(m, e->variants[i].payload_types[j], depth + 1)) return 1;
        return 0;
    }
    default:
        return 0;
    }
}

int mir_type_contains_owner(const MirModule *m, const MirType *t) {
    return type_contains_owner_depth(m, t, 0);
}

static int type_is_copy_depth(const MirModule *m, const MirType *t, uint32_t depth) {
    if (!t || depth > 64) return 0;
    switch (t->kind) {
    case MIR_TY_OWNER:
    case MIR_TY_HEAP:
    case MIR_TY_SHARED:
    case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_ATOMIC:
    case MIR_TY_VEC:
    case MIR_TY_FAULT:
    case MIR_TY_BOX_LAMBDA:
        return 0;
    case MIR_TY_VIEW_REF:
    case MIR_TY_VIEW_SLICE:
    case MIR_TY_STRIDE:
        return t->access == MIR_ORIGIN_READ;
    case MIR_TY_ARRAY:
    case MIR_TY_OPTION:
        return type_is_copy_depth(m, t->inner, depth + 1);
    case MIR_TY_RESULT:
        return type_is_copy_depth(m, t->inner, depth + 1) &&
               type_is_copy_depth(m, t->error, depth + 1);
    case MIR_TY_STRUCT: {
        MirStruct *s = mir_find_struct(m, t->name);
        if (!s || s->is_opaque || s->is_unique) return 0;
        for (uint32_t i = 0; i < s->field_count; ++i) {
            if (!type_is_copy_depth(m, s->fields[i].type, depth + 1)) return 0;
        }
        return 1;
    }
    case MIR_TY_ENUM: {
        MirEnum *e = mir_find_enum(m, t->name);
        if (!e) return 1;
        for (uint32_t i = 0; i < e->variant_count; ++i)
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j)
                if (!type_is_copy_depth(m, e->variants[i].payload_types[j], depth + 1)) return 0;
        return 1;
    }
    default:
        return 1;
    }
}

int mir_type_is_copy(const MirModule *m, const MirType *t) {
    return type_is_copy_depth(m, t, 0);
}

/* Phase 4 Send law: a value may cross OS threads iff it contains NO borrowed views
 * (checked statically on types AND dynamically via origin==empty), NO single-threaded
 * non-atomic `Shared<T>`, and NO raw pointers. `AtomicShared<T>` is sendable iff `T` is. */
static int type_is_send_depth(const MirModule *m, const MirType *t, uint32_t depth) {
    if (!t || depth > 64) return 0;
    switch (t->kind) {
    case MIR_TY_SHARED:
    case MIR_TY_VIEW_REF:
    case MIR_TY_VIEW_SLICE:
    case MIR_TY_STRIDE:
    case MIR_TY_RAW_PTR:
    case MIR_TY_CALLBACK:
    case MIR_TY_BOX_LAMBDA:
        return 0;
    case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_HEAP:
    case MIR_TY_OWNER:
    case MIR_TY_VEC:
    case MIR_TY_ARRAY:
    case MIR_TY_OPTION:
        return type_is_send_depth(m, t->inner, depth + 1);
    case MIR_TY_ATOMIC:
        return t->inner && t->inner->kind != MIR_TY_RAW_PTR && mir_type_is_atomic_value(t->inner);
    case MIR_TY_RESULT:
        return type_is_send_depth(m, t->inner, depth + 1) &&
               type_is_send_depth(m, t->error, depth + 1);
    case MIR_TY_ENUM: {
        const MirEnum *e = mir_find_enum(m, t->name);
        if (!e) return 0;
        for (uint32_t i = 0; i < e->variant_count; ++i)
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j)
                if (!type_is_send_depth(m, e->variants[i].payload_types[j], depth + 1)) return 0;
        return 1;
    }
    case MIR_TY_STRUCT: {
        MirStruct *s = mir_find_struct(m, t->name);
        if (!s) return 1;
        if (s->is_view || s->is_opaque) return 0;
        if (s->field_count == 2 && !strncmp(s->name, "wky_mutex$$", 11))
            return type_is_send_depth(m, s->fields[1].type, depth + 1);
        for (uint32_t i = 0; i < s->field_count; ++i) {
            if (!type_is_send_depth(m, s->fields[i].type, depth + 1)) return 0;
        }
        return 1;
    }
    default:
        return 1;
    }
}

int mir_type_is_send(const MirModule *m, const MirType *t) {
    return type_is_send_depth(m, t, 0);
}

static int type_contains_atomic_depth(const MirModule *m, const MirType *t, uint32_t depth) {
    if (!t || depth > 64) return 0;
    switch (t->kind) {
    case MIR_TY_ATOMIC:
        return 1;
    case MIR_TY_VIEW_REF:
    case MIR_TY_VIEW_SLICE:
    case MIR_TY_STRIDE:
    case MIR_TY_OWNER:
    case MIR_TY_HEAP:
    case MIR_TY_SHARED:
    case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_VEC:
    case MIR_TY_ARRAY:
    case MIR_TY_OPTION:
        return type_contains_atomic_depth(m, t->inner, depth + 1);
    case MIR_TY_RESULT:
        return type_contains_atomic_depth(m, t->inner, depth + 1) ||
               type_contains_atomic_depth(m, t->error, depth + 1);
    case MIR_TY_STRUCT: {
        MirStruct *s = mir_find_struct(m, t->name);
        if (!s) return 0;
        for (uint32_t i = 0; i < s->field_count; ++i)
            if (type_contains_atomic_depth(m, s->fields[i].type, depth + 1)) return 1;
        return 0;
    }
    case MIR_TY_ENUM: {
        MirEnum *e = mir_find_enum(m, t->name);
        if (!e) return 0;
        for (uint32_t i = 0; i < e->variant_count; ++i)
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j)
                if (type_contains_atomic_depth(m, e->variants[i].payload_types[j], depth + 1)) return 1;
        return 0;
    }
    default:
        return 0;
    }
}

int mir_type_contains_atomic(const MirModule *m, const MirType *t) {
    return type_contains_atomic_depth(m, t, 0);
}

/* Shareable (analogous to Rust Sync): safe to access concurrently via shared
 * read references across parallel/tasks siblings without external locking. */
static int type_is_shareable_depth(const MirModule *m, const MirType *t, uint32_t depth) {
    if (!t || depth > 64) return 0;
    switch (t->kind) {
    case MIR_TY_SHARED:
    case MIR_TY_RAW_PTR:
    case MIR_TY_CALLBACK:
    case MIR_TY_VIEW_REF:
    case MIR_TY_VIEW_SLICE:
    case MIR_TY_STRIDE:
        return 0;
    case MIR_TY_ATOMIC:
        return mir_type_is_atomic_value(t->inner);
    case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_HEAP:
    case MIR_TY_OWNER:
    case MIR_TY_VEC:
    case MIR_TY_ARRAY:
    case MIR_TY_OPTION:
        return type_is_shareable_depth(m, t->inner, depth + 1);
    case MIR_TY_RESULT:
        return type_is_shareable_depth(m, t->inner, depth + 1) &&
               type_is_shareable_depth(m, t->error, depth + 1);
    case MIR_TY_ENUM: {
        const MirEnum *e = mir_find_enum(m, t->name);
        if (!e) return 0;
        for (uint32_t i = 0; i < e->variant_count; ++i)
            for (uint32_t j = 0; j < e->variants[i].payload_count; ++j)
                if (!type_is_shareable_depth(m, e->variants[i].payload_types[j], depth + 1)) return 0;
        return 1;
    }
    case MIR_TY_STRUCT: {
        MirStruct *s = mir_find_struct(m, t->name);
        if (!s || s->is_view || s->is_opaque) return 0;
        if (s->field_count == 2 && !strncmp(s->name, "wky_mutex$$", 11))
            return type_is_send_depth(m, s->fields[1].type, depth + 1);
        for (uint32_t i = 0; i < s->field_count; ++i) {
            if (!type_is_shareable_depth(m, s->fields[i].type, depth + 1)) return 0;
        }
        return 1;
    }
    default:
        return 1;
    }
}

int mir_type_is_shareable(const MirModule *m, const MirType *t) {
    return type_is_shareable_depth(m, t, 0);
}

int mir_types_equal(const MirType *a, const MirType *b) {
    if (a == b) return 1;
    if (!a || !b || a->kind != b->kind) return 0;
    if (a->is_secret != b->is_secret) return 0;
    switch (a->kind) {
    case MIR_TY_VIEW_REF:
    case MIR_TY_VIEW_SLICE:
    case MIR_TY_STRIDE:
        return a->access == b->access && mir_types_equal(a->inner, b->inner);
    case MIR_TY_OWNER:
    case MIR_TY_HEAP:
    case MIR_TY_SHARED:
    case MIR_TY_ATOMIC_SHARED:
    case MIR_TY_ATOMIC:
    case MIR_TY_VEC:
    case MIR_TY_OPTION:
        return mir_types_equal(a->inner, b->inner);
    case MIR_TY_ARRAY:
        return a->array_len == b->array_len && mir_types_equal(a->inner, b->inner);
    case MIR_TY_SIMD:
        return a->array_len == b->array_len && mir_types_equal(a->inner, b->inner);
    case MIR_TY_SIMD_MASK:
        return a->array_len == b->array_len;
    case MIR_TY_TENSOR:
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
    case MIR_TY_NN_MODULE:
        if (!a->name || !b->name) return 1;
        return !strcmp(a->name, b->name);
    case MIR_TY_OPTIM:
    case MIR_TY_DATALOADER:
    case MIR_TY_LR_SCHEDULER:
    case MIR_TY_GRAD_SCALER:
        return 1;
    case MIR_TY_RESULT:
        return mir_types_equal(a->inner, b->inner) && mir_types_equal(a->error, b->error);
    case MIR_TY_STRUCT:
    case MIR_TY_ENUM:
    case MIR_TY_FAULT:
        return a->name && b->name && !strcmp(a->name, b->name);
    case MIR_TY_CALLBACK:
    case MIR_TY_BOX_LAMBDA:
        if (!mir_callback_sig_equal(a, b)) return 0;
        if (a->kind == MIR_TY_BOX_LAMBDA && a->lambda_kind != b->lambda_kind) return 0;
        if (a->has_effect_bound != b->has_effect_bound ||
            (a->has_effect_bound && a->effect_bound != b->effect_bound)) return 0;
        return 1;
    default:
        return 1;
    }
}

int mir_callback_sig_equal(const MirType *a, const MirType *b) {
    if (!a || !b || a->kind != b->kind ||
        (a->kind != MIR_TY_CALLBACK && a->kind != MIR_TY_BOX_LAMBDA)) return 0;
    if (a->cb_param_count != b->cb_param_count ||
        a->cb_ret_from_count != b->cb_ret_from_count ||
        !mir_types_equal(a->cb_ret, b->cb_ret)) return 0;
    for (uint32_t i = 0; i < a->cb_param_count; ++i) {
        if (a->cb_params[i].mode != b->cb_params[i].mode ||
            !mir_types_equal(a->cb_params[i].type, b->cb_params[i].type)) return 0;
    }
    for (uint32_t i = 0; i < a->cb_ret_from_count; ++i) {
        if (a->cb_ret_from[i] != b->cb_ret_from[i]) return 0;
    }
    return 1;
}

const char *mir_type_kind_name(MirTypeKind kind) {
    switch (kind) {
    case MIR_TY_VOID: return "void";
    case MIR_TY_BOOL: return "bool";
    case MIR_TY_CHAR: return "char";
    case MIR_TY_I8: return "i8";
    case MIR_TY_I16: return "i16";
    case MIR_TY_I32: return "i32";
    case MIR_TY_I64: return "i64";
    case MIR_TY_U8: return "u8";
    case MIR_TY_U16: return "u16";
    case MIR_TY_U32: return "u32";
    case MIR_TY_U64: return "u64";
    case MIR_TY_I128: return "i128";
    case MIR_TY_U128: return "u128";
    case MIR_TY_F16: return "f16";
    case MIR_TY_BF16: return "bf16";
    case MIR_TY_F32: return "f32";
    case MIR_TY_F64: return "f64";
    case MIR_TY_MATH_INT: return "Int";
    case MIR_TY_MATH_REAL: return "Real";
    case MIR_TY_OWNER: return "owner";
    case MIR_TY_HEAP: return "heap";
    case MIR_TY_SHARED: return "shared";
    case MIR_TY_ATOMIC_SHARED: return "atomic_shared";
    case MIR_TY_ATOMIC: return "atomic";
    case MIR_TY_VIEW_REF: return "view_ref";
    case MIR_TY_VIEW_SLICE: return "view_slice";
    case MIR_TY_STRIDE: return "stride";
    case MIR_TY_ARRAY: return "array";
    case MIR_TY_VEC: return "vec";
    case MIR_TY_STRUCT: return "struct";
    case MIR_TY_ENUM: return "enum";
    case MIR_TY_OPTION: return "option";
    case MIR_TY_RESULT: return "result";
    case MIR_TY_FAULT: return "fault";
    case MIR_TY_CALLBACK: return "callback";
    case MIR_TY_BOX_LAMBDA: return "box_lambda";
    case MIR_TY_RAW_PTR: return "raw_ptr";
    case MIR_TY_GHOST_SET: return "Set";
    case MIR_TY_GHOST_MAP: return "Map";
    case MIR_TY_SEQ: return "seq";
    case MIR_TY_SIMD: return "simd";
    case MIR_TY_SIMD_MASK: return "mask";
    case MIR_TY_TENSOR: return "tensor";
    case MIR_TY_NN_MODULE: return "nn_module";
    case MIR_TY_OPTIM: return "optim";
    case MIR_TY_DATALOADER: return "dataloader";
    case MIR_TY_LR_SCHEDULER: return "lr_scheduler";
    case MIR_TY_GRAD_SCALER: return "grad_scaler";
    }
    return "unknown";
}

const char *wky_prop_status_str(WkyPropStatus status) {
    switch (status) {
    case WKY_PROP_NOT_REQUESTED:  return "not_requested";
    case WKY_PROP_NOT_APPLICABLE: return "not_applicable";
    case WKY_PROP_VERIFIED:       return "verified";
    case WKY_PROP_TRUSTED:        return "trusted";
    case WKY_PROP_UNSUPPORTED:    return "unsupported";
    case WKY_PROP_UNRESOLVED:     return "unresolved";
    case WKY_PROP_FAILED:         return "failed";
    }
    return "unresolved";
}

MirFunc *mir_add_func(MirModule *m, const char *name, MirType *ret_type, uint32_t line) {
    MirFunc *fn = arena_alloc(m->arena, sizeof(*fn));
    memset(fn, 0, sizeof(*fn));
    fn->name = name ? arena_strdup(m->arena, name) : "anon_fn";
    fn->ret_type = ret_type ? ret_type : mir_type_prim(m, MIR_TY_VOID);
    fn->line = line;
    fn->contracts_ast_mode = -1;
    fn->next = m->funcs;
    m->funcs = fn;
    m->func_count++;
    return fn;
}

MirFunc *mir_find_func(const MirModule *m, const char *name) {
    if (!m || !name) return NULL;
    for (MirFunc *fn = m->funcs; fn; fn = fn->next) {
        if (!strcmp(fn->name, name)) return fn;
    }
    return NULL;
}

uint32_t mir_add_local(MirModule *m, MirFunc *fn, const char *name, MirType *type,
                       int is_param, MirAccessMode mode, int decl_line) {
    if (fn->local_count == fn->local_cap) {
        uint32_t next_cap = fn->local_cap ? fn->local_cap * 2 : 16;
        MirLocal *grown = arena_alloc(m->arena, sizeof(*grown) * next_cap);
        if (fn->local_count) memcpy(grown, fn->locals, sizeof(*grown) * fn->local_count);
        fn->locals = grown;
        fn->local_cap = next_cap;
    }
    uint32_t id = fn->local_count++;
    MirLocal *l = &fn->locals[id];
    memset(l, 0, sizeof(*l));
    l->id = id;
    l->name = name ? arena_strdup(m->arena, name) : "_tmp";
    l->type = type;
    l->param_mode = is_param ? mode : MIR_MODE_COPY;
    l->is_param = is_param ? 1 : 0;
    l->decl_line = decl_line;
    l->decl_col = (int)m->cur_build_col;
    if (is_param) {
        MirParam *params = arena_alloc(m->arena, sizeof(*params) * (fn->param_count + 1));
        if (fn->param_count) memcpy(params, fn->params, sizeof(*params) * fn->param_count);
        params[fn->param_count].local_id = id;
        params[fn->param_count].name = l->name;
        params[fn->param_count].type = type;
        params[fn->param_count].mode = mode;
        fn->params = params;
        fn->param_count++;
    }
    return id;
}

uint32_t mir_add_block(MirModule *m, MirFunc *fn, const char *label) {
    if (fn->block_count == fn->block_cap) {
        uint32_t next_cap = fn->block_cap ? fn->block_cap * 2 : 8;
        MirBlock *grown = arena_alloc(m->arena, sizeof(*grown) * next_cap);
        if (fn->block_count) memcpy(grown, fn->blocks, sizeof(*grown) * fn->block_count);
        fn->blocks = grown;
        fn->block_cap = next_cap;
    }
    uint32_t id = fn->block_count++;
    MirBlock *b = &fn->blocks[id];
    memset(b, 0, sizeof(*b));
    b->id = id;
    b->label = label ? arena_strdup(m->arena, label) : "bb";
    b->loop_ast_mode = -1;
    return id;
}

MirInst *mir_emit(MirModule *m, MirFunc *fn, uint32_t block_id, MirInst inst) {
    MirBlock *b = &fn->blocks[block_id];
    if (b->inst_count == b->inst_cap) {
        uint32_t next_cap = b->inst_cap ? b->inst_cap * 2 : 16;
        MirInst *grown = arena_alloc(m->arena, sizeof(*grown) * next_cap);
        if (b->inst_count) memcpy(grown, b->insts, sizeof(*grown) * b->inst_count);
        b->insts = grown;
        b->inst_cap = next_cap;
    }
    if (!inst.col && m) inst.col = m->cur_build_col;
    if (m && m->emitting_ghost) inst.is_ghost = 1;
    MirInst *slot = &b->insts[b->inst_count++];
    *slot = inst;
    return slot;
}

void mir_set_from_deps(MirModule *m, MirFunc *fn, const MirFromDep *deps, uint32_t count) {
    fn->has_explicit_from = 1;
    fn->from_dep_count = count;
    if (count) {
        fn->from_deps = arena_alloc(m->arena, sizeof(*deps) * count);
        memcpy(fn->from_deps, deps, sizeof(*deps) * count);
    } else {
        fn->from_deps = NULL;
    }
}

void mir_set_holds_deps(MirModule *m, MirFunc *fn, const MirHoldsDep *deps, uint32_t count) {
    fn->holds_dep_count = count;
    if (count) {
        fn->holds_deps = arena_alloc(m->arena, sizeof(*deps) * count);
        memcpy(fn->holds_deps, deps, sizeof(*deps) * count);
    } else {
        fn->holds_deps = NULL;
    }
}

MirSymExpr mir_sym_const(int64_t v) {
    return (MirSymExpr){ .kind = MIR_SYM_CONST, .value = v };
}

MirSymExpr mir_sym_local(uint32_t local_id) {
    return (MirSymExpr){ .kind = MIR_SYM_LOCAL, .local_id = local_id, .scale = 1 };
}

MirSymExpr mir_sym_affine(uint32_t local_id, int64_t scale, int64_t offset) {
    if (scale == 0) return mir_sym_const(offset);
    return (MirSymExpr){ .kind = MIR_SYM_AFFINE, .local_id = local_id, .scale = scale, .value = offset };
}

MirSymExpr mir_sym_unknown(void) {
    return (MirSymExpr){ .kind = MIR_SYM_UNKNOWN };
}

int mir_sym_equal(const MirSymExpr *a, const MirSymExpr *b) {
    if (a->kind != b->kind) return 0;
    switch (a->kind) {
    case MIR_SYM_CONST:
        return a->value == b->value;
    case MIR_SYM_LOCAL:
        return a->local_id == b->local_id;
    case MIR_SYM_AFFINE:
        return a->local_id == b->local_id && a->scale == b->scale && a->value == b->value;
    case MIR_SYM_ADD_CONST:
        return a->value == b->value && a->lhs && b->lhs && mir_sym_equal(a->lhs, b->lhs);
    case MIR_SYM_MUL_CONST:
        return a->scale == b->scale && a->lhs && b->lhs && mir_sym_equal(a->lhs, b->lhs);
    case MIR_SYM_UNKNOWN:
        return 0;
    }
    return 0;
}

MirPath mir_path_local(uint32_t local_id) {
    return (MirPath){ .root_local = local_id, .projs = NULL, .proj_count = 0 };
}

static MirPath path_append(Arena *arena, MirPath base, MirProj proj) {
    MirProj *projs = arena_alloc(arena, sizeof(*projs) * (base.proj_count + 1));
    if (base.proj_count) memcpy(projs, base.projs, sizeof(*projs) * base.proj_count);
    projs[base.proj_count] = proj;
    return (MirPath){ .root_local = base.root_local, .projs = projs, .proj_count = base.proj_count + 1 };
}

MirPath mir_path_field(Arena *arena, MirPath base, uint32_t field_index) {
    return path_append(arena, base, (MirProj){ .kind = MIR_PROJ_FIELD, .field_index = field_index });
}

MirPath mir_path_index(Arena *arena, MirPath base, MirSymExpr idx) {
    return path_append(arena, base, (MirProj){ .kind = MIR_PROJ_INDEX, .index_expr = idx });
}

MirPath mir_path_range(Arena *arena, MirPath base, int64_t start, int64_t end) {
    return path_append(arena, base, (MirProj){
        .kind = MIR_PROJ_RANGE, .index_expr = mir_sym_const(start), .range_end = end
    });
}

MirPath mir_path_deref(Arena *arena, MirPath base) {
    return path_append(arena, base, (MirProj){ .kind = MIR_PROJ_DEREF });
}

static int proj_equal(const MirProj *a, const MirProj *b) {
    if (a->kind != b->kind) return 0;
    switch (a->kind) {
    case MIR_PROJ_FIELD: return a->field_index == b->field_index;
    case MIR_PROJ_INDEX: return mir_sym_equal(&a->index_expr, &b->index_expr);
    case MIR_PROJ_DEREF: return 1;
    case MIR_PROJ_RANGE: return a->index_expr.value == b->index_expr.value && a->range_end == b->range_end;
    }
    return 0;
}

int mir_path_equal(const MirPath *a, const MirPath *b) {
    if (a->root_local != b->root_local || a->proj_count != b->proj_count) return 0;
    for (uint32_t i = 0; i < a->proj_count; ++i) {
        if (!proj_equal(&a->projs[i], &b->projs[i])) return 0;
    }
    return 1;
}

int mir_path_is_prefix(const MirPath *prefix, const MirPath *full) {
    if (prefix->root_local != full->root_local || prefix->proj_count > full->proj_count) return 0;
    for (uint32_t i = 0; i < prefix->proj_count; ++i) {
        if (!proj_equal(&prefix->projs[i], &full->projs[i])) return 0;
    }
    return 1;
}

MirPath mir_path_clone(Arena *arena, const MirPath *src) {
    if (!src->proj_count) return mir_path_local(src->root_local);
    MirProj *projs = arena_alloc(arena, sizeof(*projs) * src->proj_count);
    memcpy(projs, src->projs, sizeof(*projs) * src->proj_count);
    return (MirPath){ .root_local = src->root_local, .projs = projs, .proj_count = src->proj_count };
}

void mir_origin_set_init(MirOriginSet *s) {
    s->items = NULL;
    s->count = 0;
    s->capacity = 0;
}

int mir_origin_equal(const MirOrigin *a, const MirOrigin *b) {
    return a->root_local == b->root_local &&
           a->access == b->access &&
           a->is_alloc_origin == b->is_alloc_origin &&
           mir_path_equal(&a->path, &b->path);
}

int mir_origin_set_add(Arena *arena, MirOriginSet *s, MirOrigin o) {
    for (uint32_t i = 0; i < s->count; ++i) {
        if (mir_origin_equal(&s->items[i], &o)) return 0;
    }
    if (s->count == s->capacity) {
        uint32_t next = s->capacity ? s->capacity * 2 : 4;
        MirOrigin *grown = arena_alloc(arena, sizeof(*grown) * next);
        if (s->count) memcpy(grown, s->items, sizeof(*grown) * s->count);
        s->items = grown;
        s->capacity = next;
    }
    o.path = mir_path_clone(arena, &o.path);
    s->items[s->count++] = o;
    return 1;
}

int mir_origin_set_union(Arena *arena, MirOriginSet *dst, const MirOriginSet *src) {
    int changed = 0;
    for (uint32_t i = 0; i < src->count; ++i) {
        changed |= mir_origin_set_add(arena, dst, src->items[i]);
    }
    return changed;
}

void mir_diag_init(MirDiagList *list, Arena *arena) {
    list->arena = arena;
    list->head = NULL;
    list->tail = NULL;
    list->count = 0;
}

void mir_diag_add_span(MirDiagList *list, MirDiagCode code,
                       uint32_t line, uint32_t col,
                       uint32_t secondary_line, uint32_t secondary_col,
                       const char *secondary_msg,
                       const char *func_name, const char *message, const char *note) {
    if (!list) return;
    MirDiagnostic *d = arena_alloc(list->arena, sizeof(*d));
    memset(d, 0, sizeof(*d));
    d->code = code;
    d->line = line;
    d->col = col;
    d->secondary_line = secondary_line;
    d->secondary_col = secondary_col;
    d->secondary_msg = secondary_msg ? arena_strdup(list->arena, secondary_msg) : NULL;
    d->func_name = func_name ? arena_strdup(list->arena, func_name) : "";
    d->message = message ? arena_strdup(list->arena, message) : "";
    d->note = note ? arena_strdup(list->arena, note) : NULL;
    d->next = NULL;
    if (list->tail) list->tail->next = d;
    else list->head = d;
    list->tail = d;
    list->count++;
}

void mir_diag_add(MirDiagList *list, MirDiagCode code, uint32_t line,
                  const char *func_name, const char *message, const char *note) {
    mir_diag_add_span(list, code, line, 0, 0, 0, NULL, func_name, message, note);
}

int mir_has_incomplete_generic_coverage(const MirModule *module) {
    if (module->generic_struct_template_count) return 1;
    if (!module->generic_functions) return module->generic_func_template_count != 0;
    for (const MirGenericFunction *generic = module->generic_functions; generic; generic = generic->next)
        if (!generic->proved_all) return 1;
    return 0;
}

void mir_effect_mask_format(uint32_t mask, char *buf, size_t cap) {
    if (!buf || cap == 0) return;
    if (mask == 0) {
        snprintf(buf, cap, "none");
        return;
    }
    if ((mask & WKY_EFF_ALL) == WKY_EFF_ALL) {
        snprintf(buf, cap, "all");
        return;
    }
    static const struct { uint32_t bit; const char *name; } kEff[] = {
        { WKY_EFF_ALLOC,    "alloc" },
        { WKY_EFF_STDOUT,   "stdout" },
        { WKY_EFF_STDERR,   "stderr" },
        { WKY_EFF_FS,       "fs" },
        { WKY_EFF_NET,      "net" },
        { WKY_EFF_CLOCK,    "clock" },
        { WKY_EFF_METRICS,  "metrics" },
        { WKY_EFF_FFI,      "ffi" },
        { WKY_EFF_SYNC,     "sync" },
        { WKY_EFF_SYSCALL,  "syscall" },
        { WKY_EFF_BLOCKING, "blocking" },
        { WKY_EFF_GLOBAL,   "global" }
    };
    size_t pos = 0;
    buf[0] = '\0';
    for (size_t i = 0; i < sizeof(kEff) / sizeof(kEff[0]); ++i) {
        if ((mask & kEff[i].bit) == 0) continue;
        if (pos > 0 && pos + 2 < cap) {
            pos += (size_t)snprintf(buf + pos, cap - pos, ", ");
        }
        if (pos + 1 < cap) {
            pos += (size_t)snprintf(buf + pos, cap - pos, "%s", kEff[i].name);
        }
    }
}
