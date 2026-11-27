/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Exact Integer libFuzzer & Symbolic CBMC Bounded-Model-Checking Harness
 * for Binary (F_2^3) and Ternary (F_3^2) Projective Radon Inversion, plus
 * Exact Z/9Z Ternary 4-Ancilla CCZ_3 Verification (Theorem 3e):
 *
 *   libFuzzer: clang -O2 -g -fsanitize=fuzzer,address,undefined fuzz_radon.c -o fuzz_radon
 *              ./fuzz_radon -runs=100000
 *   CBMC:      cbmc -DCBMC fuzz_radon.c --bounds-check --pointer-check --signed-overflow-check
 */

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

#ifdef CBMC
#include <assert.h>
unsigned char __CPROVER_nondet_uchar(void);
void __CPROVER_assert(int cond, const char *msg);
#define VERIFY_ASSERT(cond, msg) __CPROVER_assert((cond), (msg))
#else
#define VERIFY_ASSERT(cond, msg) \
    do {                         \
        if (!(cond)) abort();    \
    } while (0)
#endif

static inline int popcount_u32(unsigned int x) {
    int c = 0;
    while (x != 0U) {
        c += (int)(x & 1U);
        x >>= 1U;
    }
    return c;
}

/* Exact integer verification of binary F_2^3 Walsh-Radon inversion:
 *   8 * phi[x] == sum_y phi[y] + sum_{w=1..7} (-1)^{popcount(w & x)} * (sum_y (-1)^{popcount(w & y)} phi[y])
 * Holds identically for ALL 8-byte inputs with ZERO floating-point rounding!
 */
static void verify_binary_f2_3_radon_exact(const uint8_t data[8]) {
    int64_t phi[8];
    int64_t sum_all = 0;
    for (int x = 0; x < 8; ++x) {
        phi[x] = (int64_t)data[x];
        sum_all += phi[x];
    }
    int64_t fw[8];
    fw[0] = sum_all;
    for (int w = 1; w < 8; ++w) {
        int64_t s = 0;
        for (int y = 0; y < 8; ++y) {
            int par = popcount_u32((unsigned int)(w & y)) & 1;
            s += par ? -phi[y] : phi[y];
        }
        fw[w] = s;
    }
    for (int x = 0; x < 8; ++x) {
        int64_t rec8 = sum_all;
        for (int w = 1; w < 8; ++w) {
            int par = popcount_u32((unsigned int)(w & x)) & 1;
            rec8 += par ? -fw[w] : fw[w];
        }
        VERIFY_ASSERT(rec8 == 8 * phi[x], "Exact F_2^3 Walsh-Radon inversion identity");
    }
}

/* Exact integer verification of ternary F_3^2 projective Radon inversion (Theorem 2a, p=3, ell=2):
 * Projective directions P^1(F_3): (1,0), (0,1), (1,1), (1,2).
 * Exact identity: sum_{w in P^1(F_3)} R_w(phi)(w . x) == 3 * phi(x) + sum_{y in F_3^2} phi(y)!
 */
static void verify_ternary_f3_2_radon_exact(const uint8_t data[9]) {
    static const int dirs[4][2] = {{1, 0}, {0, 1}, {1, 1}, {1, 2}};
    int64_t phi[9];
    int64_t sum_all = 0;
    for (int idx = 0; idx < 9; ++idx) {
        phi[idx] = (int64_t)data[idx];
        sum_all += phi[idx];
    }
    int64_t radon[4][3];
    for (int d = 0; d < 4; ++d) {
        radon[d][0] = 0;
        radon[d][1] = 0;
        radon[d][2] = 0;
        for (int y0 = 0; y0 < 3; ++y0) {
            for (int y1 = 0; y1 < 3; ++y1) {
                int u = (dirs[d][0] * y0 + dirs[d][1] * y1) % 3;
                radon[d][u] += phi[y0 + 3 * y1];
            }
        }
    }
    for (int x0 = 0; x0 < 3; ++x0) {
        for (int x1 = 0; x1 < 3; ++x1) {
            int64_t lhs = 0;
            for (int d = 0; d < 4; ++d) {
                int u = (dirs[d][0] * x0 + dirs[d][1] * x1) % 3;
                lhs += radon[d][u];
            }
            int64_t rhs = 3 * phi[x0 + 3 * x1] + sum_all;
            VERIFY_ASSERT(lhs == rhs, "Exact F_3^2 projective Radon inversion identity");
        }
    }
}

/* Exact verification of Theorem 3e (p=3) ternary Z/9Z 4-ancilla CCZ_3 identity for symbolic (x,y,z) in F_3^3. */
static void verify_p3_ccz_4ancilla_point(uint8_t bx, uint8_t by, uint8_t bz) {
    int x = (int)(bx % 3U);
    int y = (int)(by % 3U);
    int z = (int)(bz % 3U);
    int xy = (x + y) % 3;
    int xz = (x + z) % 3;
    int yz = (y + z) % 3;
    int xyz = (x + y + z) % 3;
    int lhs = 3 * (x * y * z);
    int rhs = -(x * x * x) - (y * y * y) - (z * z * z)
              + (xy * xy * xy) + (xz * xz * xz) + (yz * yz * yz)
              - (xyz * xyz * xyz);
    int diff = ((lhs - rhs) % 9 + 9) % 9;
    VERIFY_ASSERT(diff == 0, "Exact p=3 4-ancilla Z/9Z CCZ_3 identity");
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 9U) return 0;
    verify_binary_f2_3_radon_exact(data);
    verify_ternary_f3_2_radon_exact(data);
    verify_p3_ccz_4ancilla_point(data[0], data[1], data[2]);
    return 0;
}

#ifdef CBMC
int main(void) {
    /* Fully symbolic nondeterministic verification across ALL 2^72 byte inputs! */
    uint8_t sym_buf[9];
    for (size_t i = 0; i < 9U; ++i) {
        sym_buf[i] = __CPROVER_nondet_uchar();
    }
    verify_binary_f2_3_radon_exact(sym_buf);
    verify_ternary_f3_2_radon_exact(sym_buf);
    verify_p3_ccz_4ancilla_point(sym_buf[0], sym_buf[1], sym_buf[2]);
    return 0;
}
#endif
