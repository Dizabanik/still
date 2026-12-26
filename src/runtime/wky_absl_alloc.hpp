/* SPDX-License-Identifier: Apache-2.0 */
/* Private C++17 allocator forwarding 100% of Abseil allocations through WkyColAllocCtx. */
#ifndef WKY_ABSL_ALLOC_HPP
#define WKY_ABSL_ALLOC_HPP

#include "wky_col_alloc.h"
#include <cstddef>
#include <limits>
#include <new>
#include <type_traits>

template <typename T>
struct WkyAbseilAllocator {
    using value_type = T;
    using is_always_equal = std::false_type;
    using propagate_on_container_copy_assignment = std::true_type;
    using propagate_on_container_move_assignment = std::true_type;
    using propagate_on_container_swap = std::true_type;

    WkyColAllocCtx *ctx = nullptr;

    WkyAbseilAllocator() noexcept = default;
    explicit WkyAbseilAllocator(WkyColAllocCtx *c) noexcept : ctx(c) {}
    template <typename U>
    WkyAbseilAllocator(const WkyAbseilAllocator<U> &other) noexcept : ctx(other.ctx) {}

    T *allocate(std::size_t n) {
        if (!ctx || n > std::numeric_limits<std::size_t>::max() / sizeof(T)) {
            throw std::bad_alloc();
        }
        std::size_t bytes = n * sizeof(T);
        void *p = wky_col_ctx_alloc(ctx, bytes, alignof(T));
        if (!p) {
            throw std::bad_alloc();
        }
        return static_cast<T *>(p);
    }

    void deallocate(T *p, std::size_t n) noexcept {
        if (p) {
            wky_col_ctx_free(ctx, p, n * sizeof(T), alignof(T));
        }
    }

    template <typename U>
    bool operator==(const WkyAbseilAllocator<U> &other) const noexcept {
        return ctx == other.ctx;
    }
    template <typename U>
    bool operator!=(const WkyAbseilAllocator<U> &other) const noexcept {
        return ctx != other.ctx;
    }
};

#endif /* WKY_ABSL_ALLOC_HPP */
