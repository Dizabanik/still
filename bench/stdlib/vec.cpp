#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

int main(int, char **argv) {
    const auto count = std::strtoll(argv[1], nullptr, 10);
    const auto seed = std::strtoll(argv[2], nullptr, 10);
    std::vector<std::int64_t> values;
    if (std::strtoll(argv[3], nullptr, 10)) values.reserve(count);
    for (std::int64_t i = 0; i < count; ++i) values.push_back((i * 17 + seed) & 65535);
    std::int64_t total = 0;
    for (std::int64_t i = count; i > 0; --i) {
        if (values.empty()) return 1;
        total = (total + i * values.back()) & 2147483647;
        values.pop_back();
    }
    std::cout << total << ' ' << values.size() << '\n';
}
