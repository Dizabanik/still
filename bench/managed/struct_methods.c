#define WKY_BENCH_BORROW_CALLS
#include "semantics_common.h"
typedef struct { uint64_t value; } CounterState;
typedef struct { CounterState state; } Counter;
_Static_assert(sizeof(Counter) == 8, "counter ABI");
static uint64_t add(Counter *self, uint64_t amount) {
    self->state.value += amount;
    return self->state.value;
}
int main(int argc, char **argv) {
    if (argc != 4) return 2;
    uint64_t rounds = input(argv[1]), seed = input(argv[2]), period = input(argv[3]);
    if (rounds > 100000000 || seed > 65535 || !period || period > 256) return 2;
    WkyRef counter = {0};
    if (!__wky_mem_alloc(&counter, 1, sizeof(Counter))) abort();
    ((Counter *)word(counter))->state.value = seed;
    uint64_t checksum = 0;
    for (uint64_t i = 0; i < rounds; ++i) {
        uint64_t amount = (seed + i) % period + 1;
        checksum += add((Counter *)word(counter), amount);
    }
    uint64_t final = ((Counter *)word(counter))->state.value;
    __wky_mem_drop(&counter);
    report(checksum, final);
}
