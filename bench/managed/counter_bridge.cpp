// SPDX-License-Identifier: Apache-2.0
#include "cpp_counter.hpp"

using bench::Counter;

// The benchmark runs on one thread. Check that every owned return is released.
static unsigned live;
extern "C" Counter *counter_create(std::uint64_t seed) {
    ++live;
    return new Counter(seed);
}
extern "C" Counter *counter_create_owned(std::uint64_t seed) {
    ++live;
    return new Counter(Counter::create_owned(seed));
}
extern "C" std::uint64_t counter_add(Counter *self, std::uint64_t amount) {
    return self->add(amount);
}
extern "C" std::uint64_t counter_add_from(Counter *self, const Counter *mask, std::uint64_t index) {
    return self->add_from(*mask, index);
}
extern "C" std::uint64_t counter_value(const Counter *self) {
    return self->value();
}
extern "C" void counter_destroy(Counter *self) {
    delete self;
    --live;
}
extern "C" unsigned counter_live() {
    return live;
}
