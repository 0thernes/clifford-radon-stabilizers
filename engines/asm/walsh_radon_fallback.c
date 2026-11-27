/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Portable ISO C11 reference implementation of exact int64 FWHT and odd-Walsh counter,
 * used both for bit-for-bit cross-verification against NASM x86-64 assembly and as fallback on ARM64.
 */

#include <stdint.h>

void fwht_i64_ref(int64_t *buf, uint64_t n) {
    for (uint64_t len = 1; len < n; len <<= 1) {
        uint64_t step = len << 1;
        for (uint64_t i = 0; i < n; i += step) {
            for (uint64_t j = 0; j < len; ++j) {
                int64_t u = buf[i + j];
                int64_t v = buf[i + j + len];
                buf[i + j] = u + v;
                buf[i + j + len] = u - v;
            }
        }
    }
}

uint64_t count_odd_nonzero_ref(const int64_t *buf, uint64_t n) {
    uint64_t count = 0;
    for (uint64_t k = 1; k < n; ++k) {
        count += (uint64_t)(buf[k] & 1LL);
    }
    return count;
}
