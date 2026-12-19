// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <cstdint>

namespace bench {
class Counter {
    std::uint64_t total;
public:
    explicit Counter(std::uint64_t seed) noexcept : total(seed) {}
    static Counter create_owned(std::uint64_t seed) noexcept { return Counter(seed); }
    std::uint64_t add(std::uint64_t amount) noexcept;
    std::uint64_t add_from(const Counter& mask, std::uint64_t index) noexcept;
    std::uint64_t value() const noexcept { return total; }
};
}

#ifdef WKY_BENCH_IMPLEMENTATION
std::uint64_t bench::Counter::add(std::uint64_t amount) noexcept {
    return total += amount;
}
std::uint64_t bench::Counter::add_from(const Counter& mask, std::uint64_t index) noexcept {
    return total += (index ^ mask.total) & 7;
}
#endif
