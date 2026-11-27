/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Exact Integer libFuzzer & Symbolic CBMC Bounded-Model-Checking Harness
 * for Binary (F_2^3) and Ternary (F_3^2) Projective Radon Inversion, plus
 * Exact Z/9Z Ternary 4-Ancilla CCZ_3 Verification (Theorem 3e):
 *
 *   libFuzzer: clang -O2 -g -fsanitize=fuzzer,address,undefined fuzz_radon.c -o fuzz_radon
 *              ./fuzz_radon -runs=100000
 *   CBMC:      cbmc -DCBMC fuzz_radon.c --bounds-check --pointer-check --signed-overflow-check --unwind 12 --unwinding-assertions
 */

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

#ifdef CBMC
void __CPROVER_assume(int cond);
void __CPROVER_assert(int cond, const char *msg);
/* CBMC 6.x checks `no-body` on undefined callees; an uninitialized local in a
 * defined helper produces a genuinely unconstrained symbolic byte in [0, 255]. */
static unsigned char cbmc_nondet_uchar(void) {
    unsigned char val;
    return val;
}
#define VERIFY_ASSERT(cond, msg) __CPROVER_assert((cond), (msg))
#else
#define VERIFY_ASSERT(cond, msg) \
    do {                         \
        if (!(cond)) abort();    \
    } while (0)
#endif

/* Branchless exact 3-bit popcount for indices in [0, 7] (zero loop unwinding). */
static inline int popcount_3bit(unsigned int x) {
    return (int)((x & 1U) + ((x >> 1U) & 1U) + ((x >> 2U) & 1U));
}

/* Branchless exact reduction modulo 3 for sums in [0, 6]. */
static inline int mod3_small(int s) {
    return (s >= 6) ? (s - 6) : ((s >= 3) ? (s - 3) : s);
}

/* Exact cube u^3 for u in {0, 1, 2}. */
static inline int cube_f3(int u) {
    return (u == 2) ? 8 : u;
}

/* Exact integer verification of binary F_2^3 Walsh-Radon inversion across ALL 2^64 byte vectors:
 *   8 * phi[x] == sum_y phi[y] + sum_{w=1..7} (-1)^{popcount(w & x)} * (sum_y (-1)^{popcount(w & y)} phi[y])
 * Max magnitude <= 8 * 255 = 2040, guaranteed signed-overflow-free in int32_t.
 */
static void verify_binary_f2_3_radon_exact(const uint8_t data[8]) {
    int32_t phi[8];
    int32_t sum_all = 0;
    for (int x = 0; x < 8; ++x) {
        phi[x] = (int32_t)data[x];
        sum_all += phi[x];
    }
    int32_t fw[8];
    fw[0] = sum_all;
    for (int w = 1; w < 8; ++w) {
        int32_t s = 0;
        for (int y = 0; y < 8; ++y) {
            int par = popcount_3bit((unsigned int)(w & y)) & 1;
            s += par ? -phi[y] : phi[y];
        }
        fw[w] = s;
    }
    for (int x = 0; x < 8; ++x) {
        int32_t rec8 = sum_all;
        for (int w = 1; w < 8; ++w) {
            int par = popcount_3bit((unsigned int)(w & x)) & 1;
            rec8 += par ? -fw[w] : fw[w];
        }
        VERIFY_ASSERT(rec8 == 8 * phi[x], "Exact F_2^3 Walsh-Radon inversion identity");
    }
}

/* Exact integer verification of ternary F_3^2 projective Radon inversion (Theorem 2a, p=3, ell=2)
 * across ALL 2^72 byte vectors. Projective directions P^1(F_3): (1,0), (0,1), (1,1), (1,2).
 * Exact identity: sum_{w in P^1(F_3)} R_w(phi)(w . x) == 3 * phi(x) + sum_{y in F_3^2} phi(y).
 * Max magnitude <= 12 * 255 = 3060, guaranteed signed-overflow-free in int32_t.
 */
static void verify_ternary_f3_2_radon_exact(const uint8_t data[9]) {
    static const int dirs[4][2] = {{1, 0}, {0, 1}, {1, 1}, {1, 2}};
    int32_t phi[9];
    int32_t sum_all = 0;
    for (int idx = 0; idx < 9; ++idx) {
        phi[idx] = (int32_t)data[idx];
        sum_all += phi[idx];
    }
    int32_t radon[4][3];
    for (int d = 0; d < 4; ++d) {
        radon[d][0] = 0;
        radon[d][1] = 0;
        radon[d][2] = 0;
        for (int y0 = 0; y0 < 3; ++y0) {
            for (int y1 = 0; y1 < 3; ++y1) {
                int u = mod3_small(dirs[d][0] * y0 + dirs[d][1] * y1);
                radon[d][u] += phi[y0 + 3 * y1];
            }
        }
    }
    for (int x0 = 0; x0 < 3; ++x0) {
        for (int x1 = 0; x1 < 3; ++x1) {
            int32_t lhs = 0;
            for (int d = 0; d < 4; ++d) {
                int u = mod3_small(dirs[d][0] * x0 + dirs[d][1] * x1);
                lhs += radon[d][u];
            }
            int32_t rhs = 3 * phi[x0 + 3 * x1] + sum_all;
            VERIFY_ASSERT(lhs == rhs, "Exact F_3^2 projective Radon inversion identity");
        }
    }
}

/* Exact verification of Theorem 3e (p=3) ternary Z/9Z 4-ancilla CCZ_3 identity for symbolic (x,y,z) in F_3^3. */
static void verify_p3_ccz_4ancilla_point(int x, int y, int z) {
    int xy = mod3_small(x + y);
    int xz = mod3_small(x + z);
    int yz = mod3_small(y + z);
    int xyz = mod3_small(x + y + z);
    int lhs = 3 * x * y * z;
    int rhs = -cube_f3(x) - cube_f3(y) - cube_f3(z)
              + cube_f3(xy) + cube_f3(xz) + cube_f3(yz)
              - cube_f3(xyz);
    int d = lhs - rhs;
    int is_mult9 = (d == -18 || d == -9 || d == 0 || d == 9 || d == 18 || d == 27 || d == 36 || d == 45);
    VERIFY_ASSERT(is_mult9, "Exact p=3 4-ancilla Z/9Z CCZ_3 identity");
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 9U) return 0;
    verify_binary_f2_3_radon_exact(data);
    verify_ternary_f3_2_radon_exact(data);
    verify_p3_ccz_4ancilla_point((int)(data[0] % 3U), (int)(data[1] % 3U), (int)(data[2] % 3U));
    return 0;
}

#ifdef CBMC
int main(void) {
    /* Fully symbolic verification across ALL 2^72 byte vectors + ALL 27 triples of F_3^3! */
    uint8_t sym_buf[9];
    for (size_t i = 0; i < 9U; ++i) {
        sym_buf[i] = cbmc_nondet_uchar();
    }
    verify_binary_f2_3_radon_exact(sym_buf);
    verify_ternary_f3_2_radon_exact(sym_buf);

    uint8_t bx = cbmc_nondet_uchar();
    uint8_t by = cbmc_nondet_uchar();
    uint8_t bz = cbmc_nondet_uchar();
    __CPROVER_assume(bx < 3U && by < 3U && bz < 3U);
    verify_p3_ccz_4ancilla_point((int)bx, (int)by, (int)bz);
    return 0;
}
#endif
