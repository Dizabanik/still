// SPDX-License-Identifier: Apache-2.0
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t (*choose_update(void))(uint64_t, uint64_t);

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    uint64_t rounds = strtoull(argv[1], NULL, 10);
    uint64_t state = strtoull(argv[2], NULL, 10);
    uint64_t (*update)(uint64_t, uint64_t) = choose_update();
    for (uint64_t index = 0; index < rounds; ++index)
        state = update(state, index);
    printf("%" PRIu64 "\n", state);
    return 0;
}
