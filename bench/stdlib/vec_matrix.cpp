#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Integer = std::int64_t;
struct Record { Integer a, b, c, d; };
static_assert(sizeof(Record) == 32);

struct ByteCodec {
    using Item = std::uint8_t;
    static Item encode(Integer value) { return static_cast<Item>(value & 255); }
    static Integer checksum(Item value) { return value; }
};
struct IntegerCodec {
    using Item = Integer;
    static Item encode(Integer value) { return value; }
    static Integer checksum(Item value) { return value; }
};
struct FloatCodec {
    using Item = double;
    static Item encode(Integer value) { return static_cast<double>(value) * 0.25; }
    static Integer checksum(Item value) { return static_cast<Integer>(value * 4.0); }
};
struct RecordCodec {
    using Item = Record;
    static Item encode(Integer value) {
        return {value, value ^ 43690, (value * 3) & 65535, 65535 - value};
    }
    static Integer checksum(Item value) { return value.a + 3 * value.b + 5 * value.c + 7 * value.d; }
};

template<class Codec>
Integer exercise(Integer count, Integer seed, bool reserve, Integer batches) {
    Integer total = 0;
    for (Integer batch = 0; batch < batches; ++batch) {
        std::vector<typename Codec::Item> values;
        if (reserve) values.reserve(count);
        for (Integer i = 0; i < count; ++i) {
            const Integer raw = (i * 17 + seed + (batch & 3)) & 65535;
            values.push_back(Codec::encode(raw));
        }
        for (Integer i = count; i > 0; --i) {
            if (values.empty()) return -1;
            total = (total + i * Codec::checksum(values.back())) & 2147483647;
            values.pop_back();
        }
        if (!values.empty()) return -1;
    }
    return total;
}

int main(int, char **argv) {
    const auto count = std::strtoll(argv[1], nullptr, 10);
    const auto seed = std::strtoll(argv[2], nullptr, 10);
    const bool reserve = std::strtoll(argv[3], nullptr, 10) != 0;
    const auto kind = std::strtoll(argv[4], nullptr, 10);
    const auto batches = std::strtoll(argv[5], nullptr, 10);
    Integer total = -1;
    switch (kind) {
        case 0: total = exercise<ByteCodec>(count, seed, reserve, batches); break;
        case 1: total = exercise<IntegerCodec>(count, seed, reserve, batches); break;
        case 2: total = exercise<FloatCodec>(count, seed, reserve, batches); break;
        case 3: total = exercise<RecordCodec>(count, seed, reserve, batches); break;
    }
    if (total < 0) return 1;
    std::cout << total << ' ' << count * batches << '\n';
}
