#define WKY_BENCH_BORROW_CALLS
#include "semantics_common.h"

typedef struct { uint64_t value; } Small;
typedef struct { uint64_t data[4]; } Large;
typedef uint64_t (*Add)(void *, uint64_t);
typedef struct { WkyRef receiver; const Add *table; } CounterView;
_Static_assert(sizeof(Small) == 8 && sizeof(Large) == 32, "counter ABI");

static uint64_t add_small(void *self, uint64_t amount) {
    return ((Small *)self)->value += amount;
}
static uint64_t add_large(void *self, uint64_t amount) {
    return ((Large *)self)->data[3] += 2 * amount;
}
static const Add small_table[] = {add_small};
static const Add large_table[] = {add_large};

static void *address(WkyRef ref, uint64_t bytes) {
    return __wky_mem_address(ref.descriptor, ref.generation, ref.offset, ref.extent, 0, bytes);
}
static CounterView borrow(WkyRef ref, uint64_t bytes, const Add *table) {
    address(ref, bytes);
    return (CounterView){ref, table};
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    uint64_t rounds = input(argv[1]), seed = input(argv[2]), period = input(argv[3]);
    if (rounds > 100000000 || seed > 65535 || !period || period > 256) return 2;
    WkyRef small = {0}, large = {0};
    if (!__wky_mem_alloc(&small, 1, sizeof(Small)) || !__wky_mem_alloc(&large, 1, sizeof(Large))) abort();
    ((Small *)address(small, sizeof(Small)))->value = seed;
    ((Large *)address(large, sizeof(Large)))->data[3] = seed;
    CounterView views[] = {borrow(small, sizeof(Small), small_table), borrow(large, sizeof(Large), large_table)};
    uint64_t checksum = 0;
    for (uint64_t i = 0; i < rounds; ++i) {
        uint64_t amount = (seed + i) % period + 1;
        CounterView view = views[(seed + i) & 1];
        void *self = __wky_mem_pin(&view.receiver);
        checksum += view.table[0](self, amount);
        __wky_mem_unpin(&view.receiver);
    }
    uint64_t final = ((Small *)address(small, sizeof(Small)))->value + ((Large *)address(large, sizeof(Large)))->data[3];
    __wky_mem_drop(&large);
    __wky_mem_drop(&small);
    report(checksum, final);
}
