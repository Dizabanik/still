// SPDX-License-Identifier: Apache-2.0
#include "cpp_counter.hpp"
#include <cstdlib>
#include <iostream>
#include <memory>

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    std::uint64_t rounds = std::strtoull(argv[1], nullptr, 10);
    std::uint64_t seed = std::strtoull(argv[2], nullptr, 10);
#ifdef WKY_BENCH_CLASS_EXCHANGE
    std::unique_ptr<bench::Counter> counter(new bench::Counter(bench::Counter::create_owned(seed)));
    auto mask = std::make_unique<bench::Counter>(seed);
#else
    auto counter = std::make_unique<bench::Counter>(seed);
#endif
    std::uint64_t checksum = 0;
    for (std::uint64_t i = 0; i < rounds; ++i) {
#ifdef WKY_BENCH_CLASS_EXCHANGE
        checksum += counter->add_from(*mask, i);
#else
        checksum += counter->add((i ^ seed) & 7);
#endif
    }
    std::uint64_t final = counter->value();
    counter.reset();
    std::cout << checksum << ' ' << final << '\n';
}
