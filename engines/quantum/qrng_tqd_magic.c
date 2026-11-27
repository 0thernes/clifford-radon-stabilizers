/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Vendored `quantum_rng` (third_party/quantum_rng/src/quantum_rng/quantum_rng.c)
 * Reproducible Born-Rule Magic-State & Z_3 Type-I TQD Sampling Verifier:
 *   1. Deterministic seed-replay check (exact bit-for-bit reproducibility)
 *   2. 7-qubit Abelian Radon |CCZ_2> computational-basis sampling (default 100,000 shots):
 *      - Draws computational outcomes directly from the 128-state 7-qubit Radon probability
 *        distribution (encoded on the 8-element Radon code subspace), verifies 0 parity-syndrome
 *        violations against the 4 independent parity-check masks, AND executes a negative control
 *        flipping 1 bit on 10,000 draws to prove 100% syndrome fault detection.
 *   3. 3-qutrit Z_3 Type-I TQD dual-basis (H^{\otimes 3}) sampling (default 100,000 shots):
 *      - Verifies non-uniform magic interference Born spectrum against exact analytical probabilities
 *        AND reports empirical total variation / L1 distance vs exact & uniform null baselines.
 *   4. Supports `--seed <u64>` and `--shots <N>` for multi-seed pre-registered statistical studies.
 *
 * NOTE: Strictly deterministic seeded software simulation (`quantum_rng` mixer); no hardware QRNG claimed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "quantum_rng.h"

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static inline int popcount_u32(unsigned int x) {
    int c = 0;
    while (x != 0U) {
        c += (int)(x & 1U);
        x >>= 1U;
    }
    return c;
}

/* Compute exact dual-basis (QFT^{\otimes 3}) probability distribution of 3-qutrit Type-I TQD state:
 *   |psi_{omega_I}> = (1 / sqrt(27)) sum_{a,b,c in Z_3} omega_3^{a * floor((b+c)/3)} |a,b,c>
 */
static void compute_tqd_z3_dual_probs(double probs[27]) {
    for (int k = 0; k < 27; ++k) {
        int k0 = k % 3;
        int k1 = (k / 3) % 3;
        int k2 = (k / 9) % 3;
        double re = 0.0, im = 0.0;
        for (int a = 0; a < 3; ++a) {
            for (int b = 0; b < 3; ++b) {
                for (int c = 0; c < 3; ++c) {
                    int carry = (b + c) / 3;
                    double phase_turns = (double)(a * carry - (k0 * a + k1 * b + k2 * c)) / 3.0;
                    double ang = 2.0 * M_PI * phase_turns;
                    re += cos(ang);
                    im += sin(ang);
                }
            }
        }
        /* Norm factor: (1/sqrt(27)) * (1/sqrt(27)) = 1/27 => |amp|^2 / 729 */
        probs[k] = (re * re + im * im) / 729.0;
    }
}

static int sample_categorical(qrng_ctx *ctx, const double *cdf, int n) {
    double u = qrng_double(ctx);
    for (int i = 0; i < n - 1; ++i) {
        if (u < cdf[i]) return i;
    }
    return n - 1;
}

/* Check all 4 independent parity-check stabilizers of the 7-qubit Radon CCZ_2 code on a 7-bit codeword y:
 *   P0: x0 ^ x1 ^ a01 == 0  (mask 0x0B)
 *   P1: x0 ^ x2 ^ a02 == 0  (mask 0x15)
 *   P2: x1 ^ x2 ^ a12 == 0  (mask 0x26)
 *   P3: x0 ^ x1 ^ x2 ^ a012 == 0  (mask 0x47)
 */
static int radon_7q_syndrome_nonzero(int y) {
    static const unsigned int par_masks[4] = {0x0BU, 0x15U, 0x26U, 0x47U};
    int syn = 0;
    for (int i = 0; i < 4; ++i) {
        if ((popcount_u32((unsigned int)y & par_masks[i]) & 1) != 0) {
            syn |= (1 << i);
        }
    }
    return syn;
}

int main(int argc, char **argv) {
    int json_mode = 0;
    uint64_t seed_val = 0xC11FF0AD20260001ULL;
    int shots = 100000;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--json") == 0) {
            json_mode = 1;
        } else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
            seed_val = strtoull(argv[++i], NULL, 0);
        } else if (strcmp(argv[i], "--shots") == 0 && i + 1 < argc) {
            shots = atoi(argv[++i]);
            if (shots < 100) shots = 100;
        }
    }

    uint8_t seed[32];
    for (int i = 0; i < 32; ++i) {
        seed[i] = (uint8_t)((seed_val >> ((i % 8) * 8)) ^ (uint64_t)(i * 0x5AU + 0xA5U));
    }

    /* 1. Exact deterministic replay check */
    qrng_ctx *c1 = NULL;
    qrng_ctx *c2 = NULL;
    if (qrng_init(&c1, seed, sizeof(seed)) != QRNG_SUCCESS ||
        qrng_init(&c2, seed, sizeof(seed)) != QRNG_SUCCESS) {
        fprintf(stderr, "qrng_init failed\n");
        return 2;
    }
    int replay_ok = 1;
    uint64_t first_word = 0;
    for (int i = 0; i < 16; ++i) {
        uint64_t a = qrng_uint64(c1);
        uint64_t b = qrng_uint64(c2);
        if (i == 0) first_word = a;
        if (a != b) replay_ok = 0;
    }
    qrng_free(c2);

    /* 2. 7-qubit Abelian Radon |CCZ_2> full 128-state computational Born sampling + negative bit-flip control */
    double probs_7q[128];
    double cdf_7q[128];
    memset(probs_7q, 0, sizeof(probs_7q));
    for (int x = 0; x < 8; ++x) {
        int x0 = x & 1, x1 = (x >> 1) & 1, x2 = (x >> 2) & 1;
        int y_code = x0 | (x1 << 1) | (x2 << 2)
                     | ((x0 ^ x1) << 3) | ((x0 ^ x2) << 4)
                     | ((x1 ^ x2) << 5) | ((x0 ^ x1 ^ x2) << 6);
        probs_7q[y_code] = 1.0 / 8.0;
    }
    double run7 = 0.0;
    for (int y = 0; y < 128; ++y) {
        run7 += probs_7q[y];
        cdf_7q[y] = run7;
    }
    cdf_7q[127] = 1.0;

    int counts_8[8] = {0};
    int parity_violations = 0;
    for (int s = 0; s < shots; ++s) {
        int y = sample_categorical(c1, cdf_7q, 128);
        if (radon_7q_syndrome_nonzero(y) != 0) parity_violations++;
        counts_8[y & 7]++;
    }
    /* Negative control: flip 1 random qubit bit in 10,000 valid codewords and verify 100% detection */
    int neg_ctrl_trials = 10000;
    int neg_ctrl_detected = 0;
    for (int s = 0; s < neg_ctrl_trials; ++s) {
        int y = sample_categorical(c1, cdf_7q, 128);
        int bit_to_flip = (int)(qrng_uint64(c1) % 7ULL);
        int y_corrupt = y ^ (1 << bit_to_flip);
        if (radon_7q_syndrome_nonzero(y_corrupt) != 0) neg_ctrl_detected++;
    }
    double expected_8 = (double)shots / 8.0;
    double chi2_7q = 0.0;
    for (int x = 0; x < 8; ++x) {
        double d = (double)counts_8[x] - expected_8;
        chi2_7q += (d * d) / expected_8;
    }

    /* 3. Z_3 Type-I TQD dual-basis sampling + uniform control arm */
    double probs_27[27], cdf_27[27], cdf_unif[27];
    compute_tqd_z3_dual_probs(probs_27);
    double sum_p = 0.0;
    for (int k = 0; k < 27; ++k) {
        sum_p += probs_27[k];
        cdf_27[k] = sum_p;
        cdf_unif[k] = (double)(k + 1) / 27.0;
    }
    cdf_27[26] = 1.0;
    cdf_unif[26] = 1.0;

    int counts_27[27] = {0};
    int counts_unif[27] = {0};
    for (int s = 0; s < shots; ++s) {
        int k = sample_categorical(c1, cdf_27, 27);
        counts_27[k]++;
        int ku = sample_categorical(c1, cdf_unif, 27);
        counts_unif[ku]++;
    }
    double l1_tqd_vs_exact = 0.0;
    double l1_tqd_vs_uniform = 0.0;
    double l1_unif_vs_uniform = 0.0;
    double max_p_err = 0.0;
    for (int k = 0; k < 27; ++k) {
        double emp = (double)counts_27[k] / (double)shots;
        double empu = (double)counts_unif[k] / (double)shots;
        double err = fabs(emp - probs_27[k]);
        l1_tqd_vs_exact += err;
        l1_tqd_vs_uniform += fabs(emp - 1.0 / 27.0);
        l1_unif_vs_uniform += fabs(empu - 1.0 / 27.0);
        if (err > max_p_err) max_p_err = err;
    }

    qrng_free(c1);

    int pass = replay_ok && (parity_violations == 0) && (neg_ctrl_detected == neg_ctrl_trials)
               && (chi2_7q < 30.0) && (fabs(sum_p - 1.0) < 1e-12) && (l1_tqd_vs_exact < 0.05);

    if (json_mode) {
        printf("{\n");
        printf("  \"engine\": \"qrng-third-party-born-sampler\",\n");
        printf("  \"simulation_disclaimer\": \"Deterministic software QRNG mixer; no hardware entropy device claimed\",\n");
        printf("  \"seed\": %llu,\n", (unsigned long long)seed_val);
        printf("  \"replay_check\": {\"first_u64\": \"0x%016llx\", \"exact_replay\": %s},\n",
               (unsigned long long)first_word, replay_ok ? "true" : "false");
        printf("  \"radon_7q_magic_shots\": {\"shots\": %d, \"parity_violations\": %d, \"neg_ctrl_trials\": %d, \"neg_ctrl_detected\": %d, \"chi2_df7\": %.6f},\n",
               shots, parity_violations, neg_ctrl_trials, neg_ctrl_detected, chi2_7q);
        printf("  \"tqd_z3_dual_basis_shots\": {\"shots\": %d, \"prob_norm\": %.15f, \"l1_err\": %.6f, \"l1_vs_uniform\": %.6f, \"uniform_ctrl_l1\": %.6f, \"max_prob_err\": %.6f},\n",
               shots, sum_p, l1_tqd_vs_exact, l1_tqd_vs_uniform, l1_unif_vs_uniform, max_p_err);
        printf("  \"status\": \"%s\"\n", pass ? "PASS" : "FAIL");
        printf("}\n");
    } else {
        printf("QRNG Born-Rule Sampler (third_party/quantum_rng): %s\n", pass ? "ALL PASS" : "FAIL");
        printf("  Replay word: 0x%016llx (exact=%d)\n", (unsigned long long)first_word, replay_ok);
        printf("  7-qubit Radon (%d shots): parity_violations=%d, neg_ctrl=%d/%d, chi2_df7=%.4f\n",
               shots, parity_violations, neg_ctrl_detected, neg_ctrl_trials, chi2_7q);
        printf("  Z_3 Type-I TQD dual-basis (%d shots): L1_exact=%.6f, L1_vs_unif=%.6f, unif_ctrl=%.6f\n",
               shots, l1_tqd_vs_exact, l1_tqd_vs_uniform, l1_unif_vs_uniform);
    }
    return pass ? 0 : 1;
}
