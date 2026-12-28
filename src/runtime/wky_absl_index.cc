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

    /* 4-state cursor between elements (position field):
     *   0 = BEGIN (before first element; also legacy started == 0)
     *   1 = AFTER_KEY (gap right after cursor->key; also legacy started != 0 && position == 0)
     *   2 = BEFORE_KEY (gap right before cursor->key)
     *   3 = END (after last element) */
    static uint64_t decode_state(const WkyIndexCursor *cursor) {
        if (!cursor->started) return 0;
        return cursor->position == 0 ? 1 : cursor->position;
    }

    static int32_t next(const WkyCollectionIndex *base, WkyIndexCursor *cursor,
                        uint8_t *bytes, uint64_t capacity, uint64_t *needed, uint64_t *slot) {
        const auto &table = static_cast<const BtreeIndex *>(base)->table;
        uint64_t st = decode_state(cursor);
        if (st == 3) return WKY_COL_ERR_NOT_FOUND;
        if ((st == 1 || st == 2) && cursor->len > capacity) return WKY_COL_ERR_INVALID_ARG;
        auto it = table.end();
        if (st == 0) {
            it = table.begin();
        } else if (st == 1) {
            it = table.upper_bound(Key::view({cursor->word, bytes, cursor->len}));
        } else if (st == 2) {
            it = table.lower_bound(Key::view({cursor->word, bytes, cursor->len}));
        } else {
            return WKY_COL_ERR_INVALID_ARG;
        }
        if (it == table.end()) {
            cursor->position = 3;
            cursor->started = 1;
            return WKY_COL_ERR_NOT_FOUND;
        }
        WkyIndexCursor tmp = *cursor;
        int32_t status = Key::copy(it->first, tmp, bytes, capacity, needed);
        if (status == WKY_COL_OK) {
            tmp.position = 1;
            tmp.started = 1;
            *cursor = tmp;
            *slot = it->second;
        }
        return status;
    }

    static int32_t prev(const WkyCollectionIndex *base, WkyIndexCursor *cursor,
                        uint8_t *bytes, uint64_t capacity, uint64_t *needed, uint64_t *slot) {
        const auto &table = static_cast<const BtreeIndex *>(base)->table;
        uint64_t st = decode_state(cursor);
        if (st == 0) return WKY_COL_ERR_NOT_FOUND;
        if ((st == 1 || st == 2) && cursor->len > capacity) return WKY_COL_ERR_INVALID_ARG;
        auto it = table.end();
        if (st == 3) {
            if (table.empty()) {
                cursor->position = 0;
                cursor->started = 0;
                return WKY_COL_ERR_NOT_FOUND;
            }
            it = table.end();
            --it;
        } else if (st == 1) {
            auto key_v = Key::view({cursor->word, bytes, cursor->len});
            it = table.lower_bound(key_v);
            if (it == table.end()) {
                if (table.empty()) {
                    cursor->position = 0;
                    cursor->started = 0;
                    return WKY_COL_ERR_NOT_FOUND;
                }
                --it;
            } else if (Less{}(key_v, it->first)) {
                if (it == table.begin()) {
                    cursor->position = 0;
                    cursor->started = 0;
                    return WKY_COL_ERR_NOT_FOUND;
                }
                --it;
            }
        } else if (st == 2) {
            auto key_v = Key::view({cursor->word, bytes, cursor->len});
            it = table.lower_bound(key_v);
            if (it == table.begin()) {
                cursor->position = 0;
                cursor->started = 0;
                return WKY_COL_ERR_NOT_FOUND;
            }
            --it;
        } else {
            return WKY_COL_ERR_INVALID_ARG;
        }
        WkyIndexCursor tmp = *cursor;
        int32_t status = Key::copy(it->first, tmp, bytes, capacity, needed);
        if (status == WKY_COL_OK) {
            tmp.position = 2;
            tmp.started = 1;
            *cursor = tmp;
            *slot = it->second;
        }
        return status;
    }

    static void destroy(WkyCollectionIndex *base) {
        auto *index = static_cast<BtreeIndex *>(base);
        WkyColAllocCtx *ctx = index->ctx;
        index->~BtreeIndex();
        wky_col_ctx_free(ctx, index, sizeof(BtreeIndex), alignof(BtreeIndex));
        wky_col_ctx_destroy(ctx);
    }

    static constexpr WkyIndexOps ops = {find_slot, put_slot, remove_key, nullptr, lower_bound, next, destroy, nullptr, nullptr, prev};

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
