/* SPDX-License-Identifier: Apache-2.0 */
#include "wky_absl_adapter.h"
#include "wky_absl_alloc.hpp"
#include "absl/container/inlined_vector.h"

#include <cstring>
#include <limits>
#include <new>

struct alignas(16) WkyAlignBlock16 {
    unsigned char data[16];
};

static constexpr std::size_t WKY_INLINE_BLOCKS = 8;

using WkySmallVecImpl = absl::InlinedVector<
    WkyAlignBlock16, WKY_INLINE_BLOCKS, WkyAbseilAllocator<WkyAlignBlock16>>;

struct WkyAbslSmallVec {
    WkySmallVecImpl vec;
    WkyColAllocCtx *ctx;
    uint64_t provider_id;
    uint64_t elem_size;
    uint64_t blocks_per_elem;
    uint64_t len;

    WkyAbslSmallVec(WkyColAllocCtx *c, uint64_t esz, uint64_t bpe)
        : vec(WkyAbseilAllocator<WkyAlignBlock16>(c)),
          ctx(c),
          provider_id(wky_col_ctx_provider_id(c)),
          elem_size(esz),
          blocks_per_elem(bpe),
          len(0) {}
};

extern "C" {

int32_t wky_absl_small_vec_create(WkyColAllocCtx *ctx, uint64_t elem_size,
                                  WkyAbslSmallVec **out_vec) {
    if (!ctx || !out_vec || elem_size == 0) return WKY_COL_ERR_INVALID_ARG;
    if (elem_size > UINT64_MAX - 15) return WKY_COL_ERR_SIZE_OVERFLOW;
    uint64_t bpe = (elem_size + 15) / 16;
    *out_vec = nullptr;
    wky_col_ctx_clear_error(ctx);
    void *mem = wky_col_ctx_alloc(ctx, sizeof(WkyAbslSmallVec), alignof(WkyAbslSmallVec));
    if (!mem) return wky_col_ctx_take_error(ctx);
    try {
        *out_vec = ::new (mem) WkyAbslSmallVec(ctx, elem_size, bpe);
        return WKY_COL_OK;
    } catch (const std::bad_alloc &) {
        int32_t err = wky_col_ctx_take_error(ctx);
        wky_col_ctx_free(ctx, mem, sizeof(WkyAbslSmallVec), alignof(WkyAbslSmallVec));
        return err;
    }
}

int32_t wky_absl_small_vec_destroy(WkyAbslSmallVec *vec, WkyColAllocCtx *ctx) {
    if (!vec) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(vec->ctx, vec->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    vec->~WkyAbslSmallVec();
    wky_col_ctx_free(ctx, vec, sizeof(WkyAbslSmallVec), alignof(WkyAbslSmallVec));
    return WKY_COL_OK;
}

uint64_t wky_absl_small_vec_len(const WkyAbslSmallVec *vec) {
    return vec ? vec->len : 0;
}

uint64_t wky_absl_small_vec_cap(const WkyAbslSmallVec *vec) {
    if (!vec || vec->blocks_per_elem == 0) return 0;
    return static_cast<uint64_t>(vec->vec.capacity()) / vec->blocks_per_elem;
}

int32_t wky_absl_small_vec_is_spilled(const WkyAbslSmallVec *vec) {
    if (!vec) return 0;
    return vec->vec.capacity() > WKY_INLINE_BLOCKS ? 1 : 0;
}

int32_t wky_absl_small_vec_reserve(WkyAbslSmallVec *vec, WkyColAllocCtx *ctx, uint64_t total_elems) {
    if (!vec) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(vec->ctx, vec->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    if (total_elems > std::numeric_limits<std::size_t>::max() / vec->blocks_per_elem) {
        return WKY_COL_ERR_SIZE_OVERFLOW;
    }
    std::size_t want_blocks = static_cast<std::size_t>(total_elems * vec->blocks_per_elem);
    if (want_blocks <= vec->vec.capacity()) return WKY_COL_OK;
    wky_col_ctx_clear_error(ctx);
    try {
        vec->vec.reserve(want_blocks);
        return WKY_COL_OK;
    } catch (const std::bad_alloc &) {
        return wky_col_ctx_take_error(ctx);
    }
}

int32_t wky_absl_small_vec_push(WkyAbslSmallVec *vec, WkyColAllocCtx *ctx, const void *elem) {
    if (!vec || !elem) return WKY_COL_ERR_INVALID_ARG;
    if (!wky_col_ctx_provider_ok(vec->ctx, vec->provider_id, ctx)) return WKY_COL_ERR_MISMATCH;
    if (vec->len > UINT64_MAX - 1) return WKY_COL_ERR_SIZE_OVERFLOW;
    uint64_t old_blocks = vec->vec.size();
    if (old_blocks > std::numeric_limits<std::size_t>::max() - vec->blocks_per_elem) {
        return WKY_COL_ERR_SIZE_OVERFLOW;
    }
    std::size_t new_blocks = static_cast<std::size_t>(old_blocks + vec->blocks_per_elem);
    wky_col_ctx_clear_error(ctx);
    try {
        if (new_blocks > vec->vec.capacity()) {
            std::size_t doubled = vec->vec.capacity() * 2;
            vec->vec.reserve(doubled > new_blocks ? doubled : new_blocks);
        }
        WkyAlignBlock16 zero{};
        vec->vec.resize(new_blocks, zero);
        std::memcpy(&vec->vec[static_cast<std::size_t>(old_blocks)], elem, static_cast<std::size_t>(vec->elem_size));
        vec->len += 1;
        return WKY_COL_OK;
    } catch (const std::bad_alloc &) {
        /* Guarantee strong failure preservation: restore logical length and size. */
        vec->vec.resize(static_cast<std::size_t>(old_blocks));
        return wky_col_ctx_take_error(ctx);
    }
}

int32_t wky_absl_small_vec_get(const WkyAbslSmallVec *vec, uint64_t idx, void *out_elem) {
    if (!vec || !out_elem || idx >= vec->len) return WKY_COL_ERR_INVALID_ARG;
    std::size_t off = static_cast<std::size_t>(idx * vec->blocks_per_elem);
    std::memcpy(out_elem, &vec->vec[off], static_cast<std::size_t>(vec->elem_size));
    return WKY_COL_OK;
}

int32_t wky_absl_small_vec_set(WkyAbslSmallVec *vec, uint64_t idx, const void *elem) {
    if (!vec || !elem || idx >= vec->len) return WKY_COL_ERR_INVALID_ARG;
    std::size_t off = static_cast<std::size_t>(idx * vec->blocks_per_elem);
    std::memcpy(&vec->vec[off], elem, static_cast<std::size_t>(vec->elem_size));
    return WKY_COL_OK;
}

int32_t wky_absl_small_vec_pop(WkyAbslSmallVec *vec, void *out_elem) {
    if (!vec || !out_elem || vec->len == 0) return WKY_COL_ERR_NOT_FOUND;
    uint64_t last = vec->len - 1;
    std::size_t off = static_cast<std::size_t>(last * vec->blocks_per_elem);
    std::memcpy(out_elem, &vec->vec[off], static_cast<std::size_t>(vec->elem_size));
    vec->vec.resize(off);
    vec->len = last;
    return WKY_COL_OK;
}

void wky_absl_small_vec_clear(WkyAbslSmallVec *vec) {
    if (!vec) return;
    vec->vec.clear();
    vec->len = 0;
}

const void *wky_absl_small_vec_data(const WkyAbslSmallVec *vec) {
    if (!vec || vec->len == 0) return nullptr;
    return static_cast<const void *>(vec->vec.data());
}

uint64_t wky_absl_small_vec_stride(const WkyAbslSmallVec *vec) {
    if (!vec) return 0;
    return vec->blocks_per_elem * 16;
}

} /* extern "C" */
