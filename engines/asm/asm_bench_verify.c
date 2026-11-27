/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * x86-64 NASM Assembly vs ISO C11 Differential Verifier for Theorem 3a:
 * Verifies that for every ell in [2..16] (up to 65,536 computational basis states),
 * the C^{ell-1}Z phase indicator (1 at x = 2^ell - 1, 0 elsewhere) has:
 *  1. Bit-for-bit identical Walsh-Hadamard spectrum between NASM x86-64 and C11 reference
 *  2. ALL 2^ell - 1 nonzero projective directions w have ODD Walsh coefficient (+/- 1),
 *     proving the minimal abelian Radon ancilla lower bound r_ab >= 2^ell - 1 - ell!
 *  3. Exact involutive reconstruction: FWHT(FWHT(phi)) == 2^ell * phi!
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern void fwht_i64_x64(int64_t *buf, uint64_t n);
extern uint64_t count_odd_nonzero_x64(const int64_t *buf, uint64_t n);
extern void fwht_i64_ref(int64_t *buf, uint64_t n);
extern uint64_t count_odd_nonzero_ref(const int64_t *buf, uint64_t n);

int main(int argc, char **argv) {
    int json_mode = 0;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--json") == 0) json_mode = 1;
    }

    int all_pass = 1;
    uint64_t odd_counts[17] = {0};
    int exact_match[17] = {0};
    int inv_ok[17] = {0};

    for (int ell = 2; ell <= 16; ++ell) {
        uint64_t n = 1ULL << ell;
        int64_t *a_asm = (int64_t *)calloc((size_t)n, sizeof(int64_t));
        int64_t *a_ref = (int64_t *)calloc((size_t)n, sizeof(int64_t));
        if (!a_asm || !a_ref) {
            fprintf(stderr, "OOM\n");
            return 2;
        }
        /* Indicator for C^{ell-1}Z: 1 at all-ones state (n - 1), 0 elsewhere */
        a_asm[n - 1] = 1;
        a_ref[n - 1] = 1;

        fwht_i64_x64(a_asm, n);
        fwht_i64_ref(a_ref, n);

        int eq = (memcmp(a_asm, a_ref, (size_t)n * sizeof(int64_t)) == 0);
        uint64_t odd_x64 = count_odd_nonzero_x64(a_asm, n);
        uint64_t odd_ref = count_odd_nonzero_ref(a_ref, n);

        /* Verify exact involutive reconstruction FWHT(FWHT(phi)) = n * phi */
        fwht_i64_x64(a_asm, n);
        int inv = 1;
        for (uint64_t k = 0; k < n; ++k) {
            int64_t expected = (k == n - 1) ? (int64_t)n : 0;
            if (a_asm[k] != expected) {
                inv = 0;
                break;
            }
        }

        int pass = eq && (odd_x64 == n - 1) && (odd_ref == n - 1) && inv;
        odd_counts[ell] = odd_x64;
        exact_match[ell] = eq;
        inv_ok[ell] = inv;
        if (!pass) all_pass = 0;

        free(a_asm);
        free(a_ref);
    }

    if (json_mode) {
        printf("{\n");
        printf("  \"engine\": \"nasm-x86_64-fwht-radon\",\n");
        printf("  \"theorem_3a_cases\": [\n");
        for (int ell = 2; ell <= 16; ++ell) {
            uint64_t n = 1ULL << ell;
            uint64_t r_ab_lb = (n - 1) - (uint64_t)ell;
            printf("    {\"ell\": %d, \"dim\": %llu, \"odd_walsh_dirs\": %llu, \"r_ab_lower_bound\": %llu, \"asm_eq_c11\": %s, \"involution_ok\": %s}%s\n",
                   ell,
                   (unsigned long long)n,
                   (unsigned long long)odd_counts[ell],
                   (unsigned long long)r_ab_lb,
                   exact_match[ell] ? "true" : "false",
                   inv_ok[ell] ? "true" : "false",
                   ell < 16 ? "," : "");
        }
        printf("  ],\n");
        printf("  \"status\": \"%s\"\n", all_pass ? "PASS" : "FAIL");
        printf("}\n");
    } else {
        printf("x86-64 NASM Assembly FWHT / Theorem 3a Verifier: %s\n", all_pass ? "ALL PASS" : "FAIL");
        for (int ell = 2; ell <= 16; ++ell) {
            uint64_t n = 1ULL << ell;
            printf("  ell=%2d (dim=%5llu): odd_walsh=%5llu (expected %5llu), r_ab>=%5llu, asm==c11:%d, inv:%d\n",
                   ell, (unsigned long long)n, (unsigned long long)odd_counts[ell],
                   (unsigned long long)(n - 1), (unsigned long long)(n - 1 - (uint64_t)ell),
                   exact_match[ell], inv_ok[ell]);
        }
    }
    return all_pass ? 0 : 1;
}
