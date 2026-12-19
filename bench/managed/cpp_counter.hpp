// SPDX-License-Identifier: Apache-2.0
#pragma once
#include <cstdint>

namespace bench {
class Counter {
    std::uint64_t total;
public:
    explicit Counter(std::uint64_t seed) noexcept : total(seed) {}
    std::uint64_t add(std::uint64_t amount) noexcept;
    std::uint64_t value() const noexcept { return total; }
};
}

#ifdef WKY_BENCH_IMPLEMENTATION
std::uint64_t bench::Counter::add(std::uint64_t amount) noexcept {
    return total += amount;
}
#endif
