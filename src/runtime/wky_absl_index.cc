/* SPDX-License-Identifier: Apache-2.0 */
#include "wky_collection_index.h"
#include "wky_absl_alloc.hpp"
#include "absl/container/btree_map.h"

#include <cstring>
#include <exception>
#include <functional>
#include <string>
#include <string_view>
#include <utility>

namespace {
using Bytes = std::basic_string<char, std::char_traits<char>, WkyAbseilAllocator<char>>;

struct BytesLess {
    using is_transparent = void;
    bool operator()(std::string_view left, std::string_view right) const { return left < right; }
};

struct WordKey {
    using Stored = uint64_t;
    using Less = std::less<uint64_t>;
    static uint64_t view(WkyIndexKey key) { return key.word; }
    static uint64_t store(WkyIndexKey key, WkyColAllocCtx *) { return key.word; }
    static int32_t copy(Stored key, WkyIndexCursor &cursor, uint8_t *, uint64_t, uint64_t *) {
        cursor.word = key;
        cursor.len = 0;
        return WKY_COL_OK;
    }
};

struct BytesKey {
    using Stored = Bytes;
    using Less = BytesLess;
    static std::string_view view(WkyIndexKey key) {
        return {key.bytes ? reinterpret_cast<const char *>(key.bytes) : "",
                static_cast<std::size_t>(key.len)};
    }
    static Bytes store(WkyIndexKey key, WkyColAllocCtx *ctx) {
        return Bytes(view(key), WkyAbseilAllocator<char>(ctx));
    }
    static int32_t copy(const Stored &key, WkyIndexCursor &cursor, uint8_t *bytes,
                        uint64_t capacity, uint64_t *needed) {
        *needed = key.size();
        if (*needed > capacity) return WKY_COL_ERR_BUFFER_TOO_SMALL;
        if (*needed) std::memcpy(bytes, key.data(), key.size());
        cursor.word = 0;
        cursor.len = *needed;
        return WKY_COL_OK;
    }
};

template <typename Key>
struct BtreeIndex : WkyCollectionIndex {
    using Stored = typename Key::Stored;
    using Less = typename Key::Less;
    using Allocator = WkyAbseilAllocator<std::pair<const Stored, uint64_t>>;
    absl::btree_map<Stored, uint64_t, Less, Allocator> table;
    WkyColAllocCtx *ctx;

    BtreeIndex(int32_t kind, WkyColAllocCtx *ctx)
        : WkyCollectionIndex{&ops, kind}, table(Less{}, Allocator(ctx)), ctx(ctx) {}

    static int32_t find_slot(const WkyCollectionIndex *base, WkyIndexKey key, uint64_t *slot) {
        const auto &table = static_cast<const BtreeIndex *>(base)->table;
        auto it = table.find(Key::view(key));
        if (it == table.end()) return WKY_COL_ERR_NOT_FOUND;
        *slot = it->second;
        return WKY_COL_OK;
    }

    static int32_t put_slot(WkyCollectionIndex *base, WkyIndexKey key, uint64_t slot) {
        auto &index = *static_cast<BtreeIndex *>(base);
        auto it = index.table.find(Key::view(key));
        if (it != index.table.end()) {
            it->second = slot;
            return WKY_COL_OK;
        }
        wky_col_ctx_clear_error(index.ctx);
        bool inserting = false;
        try {
            auto stored = Key::store(key, index.ctx);
            inserting = true;
            index.table.emplace(std::move(stored), slot);
            return WKY_COL_OK;
        } catch (const std::bad_alloc &) {
            // Abseil does not guarantee a valid B-tree after an allocation
            // exception during a split. Key allocation precedes any mutation.
            if (inserting) std::terminate();
            return wky_col_ctx_take_error(index.ctx);
        }
    }

    static int32_t remove_key(WkyCollectionIndex *base, WkyIndexKey key) {
        auto &table = static_cast<BtreeIndex *>(base)->table;
        auto it = table.find(Key::view(key));
        if (it == table.end()) return WKY_COL_ERR_NOT_FOUND;
        table.erase(it);
        return WKY_COL_OK;
    }

    static int32_t lower_bound(const WkyCollectionIndex *base, WkyIndexKey key, uint64_t *slot) {
        const auto &table = static_cast<const BtreeIndex *>(base)->table;
        auto it = table.lower_bound(Key::view(key));
        if (it == table.end()) return WKY_COL_ERR_NOT_FOUND;
        *slot = it->second;
        return WKY_COL_OK;
    }

    static int32_t next(const WkyCollectionIndex *base, WkyIndexCursor *cursor,
                        uint8_t *bytes, uint64_t capacity, uint64_t *needed, uint64_t *slot) {
        const auto &table = static_cast<const BtreeIndex *>(base)->table;
        if (cursor->started && cursor->len > capacity) return WKY_COL_ERR_INVALID_ARG;
        auto it = cursor->started
            ? table.upper_bound(Key::view({cursor->word, bytes, cursor->len}))
            : table.begin();
        if (it == table.end()) return WKY_COL_ERR_NOT_FOUND;
        int32_t status = Key::copy(it->first, *cursor, bytes, capacity, needed);
        if (status == WKY_COL_OK) *slot = it->second;
        return status;
    }

    static void destroy(WkyCollectionIndex *base) {
        auto *index = static_cast<BtreeIndex *>(base);
        WkyColAllocCtx *ctx = index->ctx;
        index->~BtreeIndex();
        wky_col_ctx_free(ctx, index, sizeof(BtreeIndex), alignof(BtreeIndex));
        wky_col_ctx_destroy(ctx);
    }

    static constexpr WkyIndexOps ops = {find_slot, put_slot, remove_key, nullptr, lower_bound, next, destroy, nullptr, nullptr};

    static int32_t create(int32_t kind, WkyCollectionIndex **out) {
        WkyColAllocCtx *ctx = wky_col_ctx_create(0, 0, 0);
        if (!ctx) return WKY_COL_ERR_OOM;
        void *storage = wky_col_ctx_alloc(ctx, sizeof(BtreeIndex), alignof(BtreeIndex));
        if (!storage) {
            int32_t error = wky_col_ctx_take_error(ctx);
            wky_col_ctx_destroy(ctx);
            return error;
        }
        try {
            *out = ::new (storage) BtreeIndex(kind, ctx);
            return WKY_COL_OK;
        } catch (const std::bad_alloc &) {
            int32_t error = wky_col_ctx_take_error(ctx);
            wky_col_ctx_free(ctx, storage, sizeof(BtreeIndex), alignof(BtreeIndex));
            wky_col_ctx_destroy(ctx);
            return error;
        }
    }
};
} // namespace

extern "C" int32_t wky_std_ordered_index_new(int32_t kind, WkyCollectionIndex **out) {
    if (!out) return WKY_COL_ERR_INVALID_ARG;
    *out = nullptr;
    if (kind == WKY_INDEX_WORD) return BtreeIndex<WordKey>::create(kind, out);
    if (kind == WKY_INDEX_BYTES) return BtreeIndex<BytesKey>::create(kind, out);
    return WKY_COL_ERR_INVALID_ARG;
}
