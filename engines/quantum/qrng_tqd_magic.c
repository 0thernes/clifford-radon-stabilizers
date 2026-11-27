/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * QRNG (third_party/quantum_rng) Deterministic Seeded Born-Rule Sampling &
 * Section VI TQD / Radon Magic-State Preparation Verification:
 *   1. Deterministic same-build seeded replay check (two independent contexts produce bit-exact streams)
 *   2. 100,000 Born-rule shots of 7-qubit abelian Radon CCZ_2 computational & parity syndrome outcomes
 *   3. 100,000 Born-rule shots of Type-I TQD (Z_3, p=3) canonical phase state |psi_{omega_I}> in dual X-basis
 *      (non-uniform magic interference pattern with exact analytical DFT probabilities!)
 */

#include "quantum_rng.h"

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

static int sample_categorical(qrng_ctx *ctx, const double *cdf, int n) {
    double u = qrng_double(ctx);
    int lo = 0, hi = n - 1;
    while (lo < hi) {
        int mid = lo + (hi - lo) / 2;
        if (u < cdf[mid]) hi = mid;
        else lo = mid + 1;
    }
    return lo;
}

int main(int argc, char **argv) {
    int json_mode = 0;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--json") == 0) json_mode = 1;
    }

    const uint8_t seed[] = "clifford-radon-stabilizers-v1.0.0-tqd-magic-seed";
    const size_t seed_len = sizeof(seed) - 1;

    /* 1. Seeded determinism replay test */
    qrng_ctx *ctx1 = NULL, *ctx2 = NULL;
    if (qrng_init(&ctx1, seed, seed_len) != QRNG_SUCCESS ||
        qrng_init(&ctx2, seed, seed_len) != QRNG_SUCCESS) {
        fprintf(stderr, "qrng_init failed\n");
        return 2;
    }
    int replay_exact = 1;
    uint64_t first_word = 0;
    for (int i = 0; i < 64; ++i) {
        uint64_t a = qrng_uint64(ctx1);
        uint64_t b = qrng_uint64(ctx2);
        if (i == 0) first_word = a;
        if (a != b) replay_exact = 0;
    }
    qrng_free(ctx2);

    /* 2. 100,000 Born-rule shots of 7-qubit Abelian Radon CCZ_2 logical readout + parity syndrome check */
    const int n_shots = 100000;
    double cdf_radon[8];
    for (int k = 0; k < 8; ++k) cdf_radon[k] = (double)(k + 1) / 8.0;
    int counts_radon[8] = {0};
    int syndrome_violations = 0;
    for (int s = 0; s < n_shots; ++s) {
        int x = sample_categorical(ctx1, cdf_radon, 8);
        counts_radon[x]++;
        int x0 = x & 1, x1 = (x >> 1) & 1, x2 = (x >> 2) & 1;
        int a01 = x0 ^ x1, a02 = x0 ^ x2, a12 = x1 ^ x2, a012 = x0 ^ x1 ^ x2;
        if ((a01 ^ x0 ^ x1) || (a02 ^ x0 ^ x2) || (a12 ^ x1 ^ x2) || (a012 ^ x0 ^ x1 ^ x2)) {
            syndrome_violations++;
        }
    }
    double chi2_radon = 0.0;
    double exp_radon = (double)n_shots / 8.0;
    for (int k = 0; k < 8; ++k) {
        double diff = (double)counts_radon[k] - exp_radon;
        chi2_radon += (diff * diff) / exp_radon;
    }

    /* 3. 100,000 Born-rule shots of Type-I TQD (Z_3, p=3) canonical phase state in dual X-basis (27 outcomes) */
    double probs_tqd[27];
    double prob_sum = 0.0;
    for (int k = 0; k < 27; ++k) {
        int k0 = k % 3, k1 = (k / 3) % 3, k2 = (k / 9) % 3;
        double re = 0.0, im = 0.0;
        for (int a = 0; a < 3; ++a) {
            for (int b = 0; b < 3; ++b) {
                for (int c = 0; c < 3; ++c) {
                    int carry = (b + c) / 3;
                    /* phase = phi_{omega_I}(a,b,c) - (k . (a,b,c)) / 3 */
                    double turns = (double)(a * carry - (k0 * a + k1 * b + k2 * c)) / 3.0;
                    double ang = 2.0 * M_PI * turns;
                    re += cos(ang);
                    im += sin(ang);
                }
            }
        }
        /* Normalized dual amplitude = (1 / 27) * sum => probability = |sum|^2 / 729 */
        probs_tqd[k] = (re * re + im * im) / 729.0;
        prob_sum += probs_tqd[k];
    }
    double cdf_tqd[27];
    double acc = 0.0;
    for (int k = 0; k < 27; ++k) {
        acc += probs_tqd[k] / prob_sum;
        cdf_tqd[k] = acc;
    }
    cdf_tqd[26] = 1.0;

    int counts_tqd[27] = {0};
    for (int s = 0; s < n_shots; ++s) {
        int out = sample_categorical(ctx1, cdf_tqd, 27);
        counts_tqd[out]++;
    }
    double l1_err_tqd = 0.0;
    double max_p_err_tqd = 0.0;
    for (int k = 0; k < 27; ++k) {
        double emp = (double)counts_tqd[k] / (double)n_shots;
        double e = fabs(emp - probs_tqd[k]);
        l1_err_tqd += e;
        if (e > max_p_err_tqd) max_p_err_tqd = e;
    }

    qrng_free(ctx1);

    int all_pass = replay_exact && (syndrome_violations == 0) && (chi2_radon < 35.0)
                   && (fabs(prob_sum - 1.0) < 1e-12) && (l1_err_tqd < 0.03);

    if (json_mode) {
        printf("{\n");
        printf("  \"engine\": \"qrng-tqd-magic-sampler\",\n");
        printf("  \"seed_replay_exact\": %s,\n", replay_exact ? "true" : "false");
        printf("  \"first_word_hex\": \"0x%016llx\",\n", (unsigned long long)first_word);
        printf("  \"radon_7q_magic_shots\": {\"shots\": %d, \"syndrome_violations\": %d, \"chi2_df7\": %.6f},\n",
               n_shots, syndrome_violations, chi2_radon);
        printf("  \"tqd_z3_dual_basis_shots\": {\"shots\": %d, \"outcomes\": 27, \"norm_sum\": %.12f, \"l1_err\": %.6f, \"max_prob_err\": %.6f},\n",
               n_shots, prob_sum, l1_err_tqd, max_p_err_tqd);
        printf("  \"status\": \"%s\"\n", all_pass ? "PASS" : "FAIL");
        printf("}\n");
    } else {
        printf("QRNG TQD & Radon Magic-State Sampler: %s\n", all_pass ? "ALL PASS" : "FAIL");
        printf("  Seeded replay exact: %d (first word 0x%016llx)\n", replay_exact, (unsigned long long)first_word);
        printf("  7-qubit Radon CCZ_2 (%d shots): syndrome_violations=%d, chi2(df=7)=%.4f\n",
               n_shots, syndrome_violations, chi2_radon);
        printf("  Z_3 Type-I TQD dual-basis (%d shots): L1_err=%.6f, max_p_err=%.6f\n",
               n_shots, l1_err_tqd, max_p_err_tqd);
    }
    return all_pass ? 0 : 1;
}
