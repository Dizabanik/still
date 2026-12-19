// SPDX-License-Identifier: Apache-2.0
#include "cpp_counter.hpp"
#include <cstdlib>
#include <iostream>
#include <memory>

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    std::uint64_t rounds = std::strtoull(argv[1], nullptr, 10);
    std::uint64_t seed = std::strtoull(argv[2], nullptr, 10);
    auto counter = std::make_unique<bench::Counter>(seed);
    std::uint64_t checksum = 0;
    for (std::uint64_t i = 0; i < rounds; ++i)
        checksum += counter->add((i ^ seed) & 7);
    std::uint64_t final = counter->value();
    counter.reset();
    std::cout << checksum << ' ' << final << '\n';
}
