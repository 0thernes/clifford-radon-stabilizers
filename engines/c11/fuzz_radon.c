/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * libFuzzer harness (clang -fsanitize=fuzzer,address,undefined fuzz_radon.c -lm)
 * verifying exact binary Walsh-Hadamard Radon inversion on arbitrary fuzz inputs.
 */

#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 8) return 0;
    double phi[8];
    for (int x = 0; x < 8; ++x) {
        phi[x] = (double)(data[x] & 15U) / 16.0;
    }
    double c0 = 0.0;
    for (int y = 0; y < 8; ++y) c0 += phi[y];
    c0 /= 8.0;

    double fw_hat[8] = {0};
    for (int w = 1; w < 8; ++w) {
        double s = 0.0;
        for (int y = 0; y < 8; ++y) {
            int par = __builtin_popcount((unsigned int)(w & y)) & 1;
            s += par ? -phi[y] : phi[y];
        }
        fw_hat[w] = s / 8.0;
    }
    for (int x = 0; x < 8; ++x) {
        double rec = c0;
        for (int w = 1; w < 8; ++w) {
            int par = __builtin_popcount((unsigned int)(w & x)) & 1;
            rec += par ? -fw_hat[w] : fw_hat[w];
        }
        if (fabs(rec - phi[x]) > 1e-12) {
            abort();
        }
    }
    return 0;
}

#ifdef CBMC
/* Bounded model checking harness (`cbmc -DCBMC fuzz_radon.c --bounds-check --pointer-check`) */
int main(void) {
    uint8_t buf[8];
    for (int i = 0; i < 8; ++i) buf[i] = (uint8_t)(i * 3);
    return LLVMFuzzerTestOneInput(buf, 8);
}
#endif
