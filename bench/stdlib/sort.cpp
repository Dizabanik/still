#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

int main(int, char **argv) {
    const auto count = std::strtoll(argv[1], nullptr, 10);
    auto state = std::strtoll(argv[2], nullptr, 10);
    const auto pattern = std::strtoll(argv[3], nullptr, 10);
    std::vector<std::int64_t> values;
    values.reserve(count);
    for (std::int64_t i = 0; i < count; ++i) {
        state = (state * 1103515245 + 12345) & 2147483647;
        values.push_back(pattern == 1 ? i : pattern == 2 ? count - i : pattern == 3 ? state % 8 : state);
    }
    if (std::strtoll(argv[4], nullptr, 10) == 0) std::sort(values.begin(), values.end());
    else std::stable_sort(values.begin(), values.end());
    std::int64_t total = 0;
    for (auto value : values) total = (total * 31 + value) & 2147483647;
    std::cout << total << ' ' << values.size() << '\n';
}
