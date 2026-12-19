// SPDX-License-Identifier: Apache-2.0
#include <stdint.h>

static uint64_t update(uint64_t state, uint64_t index) {
    return state + (index & 15);
}

uint64_t (*choose_update(void))(uint64_t, uint64_t) {
    return update;
}
