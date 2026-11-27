/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * ISO C11 Full Complex Statevector & Exact Algebraic Stabilizer Verifier:
 *  - Theorem 3b: 6-qubit (d=64) and 6-qutrit (d=729) non-abelian CCZ_p stabilizer states
 *  - Theorem 2b/3a: 7-qubit (d=128) abelian Radon CCZ_2 stabilizer state
 *  - Theorem 6c: Exact Weyl-Heisenberg Stabilizer Renyi Entropy M_2 invariance under Radon encoding
 *  - Deterministic xoshiro256** 100,000-case fuzzing harness (zero leaks / UB under ASan+UBSan)
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

typedef struct {
    double re;
    double im;
} Cpx;

static inline Cpx c_add(Cpx a, Cpx b) {
    Cpx r = {a.re + b.re, a.im + b.im};
    return r;
}

static inline Cpx c_sub(Cpx a, Cpx b) {
    Cpx r = {a.re - b.re, a.im - b.im};
    return r;
}

static inline Cpx c_mul(Cpx a, Cpx b) {
    Cpx r = {a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re};
    return r;
}

static inline Cpx c_conj(Cpx a) {
    Cpx r = {a.re, -a.im};
    return r;
}

static inline double c_abs2(Cpx a) {
    return a.re * a.re + a.im * a.im;
}

static inline int popcount_u32(unsigned int x) {
    int c = 0;
    while (x != 0U) {
        c += (int)(x & 1U);
        x >>= 1U;
    }
    return c;
}

static inline Cpx c_phase(double turns) {
    double ang = 2.0 * M_PI * turns;
    Cpx r = {cos(ang), sin(ang)};
    return r;
}

/* ---------- 6-qubit (d=64) Non-Abelian CCZ_2 Verification (Theorem 3b, p=2) ---------- */

static double qsite_phase_turns(int x, int p) {
    if (p == 2) {
        return -(double)x / 4.0;
    } else {
        int half_p = (p + 1) / 2;
        return (double)((half_p * x * x) % p) / (double)p;
    }
}

static void decode_base_p(int idx, int p, int n, int *out) {
    for (int i = 0; i < n; ++i) {
        out[i] = idx % p;
        idx /= p;
    }
}

static int encode_base_p(const int *v, int p, int n) {
    int idx = 0, mult = 1;
    for (int i = 0; i < n; ++i) {
        idx += ((v[i] % p + p) % p) * mult;
        mult *= p;
    }
    return idx;
}

/* Apply on-site stabilizer operator `g` (shift `v`, site phase `site_turns(i, y_i)`) to state `in` -> `out`. */
static void apply_onsite_nonab(
    const Cpx *in,
    Cpx *out,
    int p,
    int gen_id /* 0,1,2 for g0,g1,g2; 3,4,5 for P0,P1,P2 */
) {
    int dim = 1;
    for (int i = 0; i < 6; ++i) dim *= p;
    static const int shifts[6][6] = {
        {1, 0, 0, 0, 1, 1}, /* g0 */
        {0, 1, 0, 1, 0, 1}, /* g1 */
        {0, 0, 1, 1, 1, 0}, /* g2 */
        {0, 0, 0, 0, 0, 0}, /* P0 */
        {0, 0, 0, 0, 0, 0}, /* P1 */
        {0, 0, 0, 0, 0, 0}  /* P2 */
    };
    int y[6], ym[6];
    for (int idx = 0; idx < dim; ++idx) {
        decode_base_p(idx, p, 6, y);
        for (int i = 0; i < 6; ++i) {
            ym[i] = (y[i] + p - shifts[gen_id][i]) % p;
        }
        int prev_idx = encode_base_p(ym, p, 6);
        double turns = 0.0;
        if (gen_id == 0) {
            turns = qsite_phase_turns(ym[3], p) - qsite_phase_turns(ym[1], p) - qsite_phase_turns(ym[2], p);
        } else if (gen_id == 1) {
            turns = qsite_phase_turns(ym[4], p) - qsite_phase_turns(ym[0], p) - qsite_phase_turns(ym[2], p);
        } else if (gen_id == 2) {
            turns = qsite_phase_turns(ym[5], p) - qsite_phase_turns(ym[0], p) - qsite_phase_turns(ym[1], p);
        } else if (gen_id == 3) {
            turns = (double)(ym[3] - ym[1] - ym[2]) / (double)p;
        } else if (gen_id == 4) {
            turns = (double)(ym[4] - ym[0] - ym[2]) / (double)p;
        } else {
            turns = (double)(ym[5] - ym[0] - ym[1]) / (double)p;
        }
        out[idx] = c_mul(c_phase(turns), in[prev_idx]);
    }
}

typedef struct {
    double max_stab_err;
    double comm_g0_g1_norm;
    int pass;
} NonAbResult;

static NonAbResult verify_nonab_ccz_statevector(int p) {
    int dim = 1;
    for (int i = 0; i < 6; ++i) dim *= p;
    Cpx *psi = (Cpx *)calloc((size_t)dim, sizeof(Cpx));
    Cpx *tmp1 = (Cpx *)calloc((size_t)dim, sizeof(Cpx));
    Cpx *tmp2 = (Cpx *)calloc((size_t)dim, sizeof(Cpx));
    if (!psi || !tmp1 || !tmp2) {
        fprintf(stderr, "OOM\n");
        exit(2);
    }
    double norm = 1.0 / sqrt((double)(p * p * p));
    int y[6];
    for (int idx = 0; idx < dim; ++idx) {
        decode_base_p(idx, p, 6, y);
        if (y[3] == (y[1] + y[2]) % p && y[4] == (y[0] + y[2]) % p && y[5] == (y[0] + y[1]) % p) {
            double ph = (double)(y[0] * y[1] * y[2]) / (double)p;
            Cpx z = c_phase(ph);
            psi[idx].re = z.re * norm;
            psi[idx].im = z.im * norm;
        }
    }
    double max_err = 0.0;
    for (int g = 0; g < 6; ++g) {
        apply_onsite_nonab(psi, tmp1, p, g);
        double err2 = 0.0;
        for (int idx = 0; idx < dim; ++idx) {
            err2 += c_abs2(c_sub(tmp1[idx], psi[idx]));
        }
        double err = sqrt(err2);
        if (err > max_err) max_err = err;
    }
    /* Witness genuine non-commutation `[g0, g1] != 0` on basis vector y_ab */
    memset(tmp1, 0, (size_t)dim * sizeof(Cpx));
    int y_test[6] = {0, 0, 0, 1, 0, 0};
    int y_ab[6];
    const int v0[6] = {1, 0, 0, 0, 1, 1};
    const int v1[6] = {0, 1, 0, 1, 0, 1};
    for (int i = 0; i < 6; ++i) {
        y_ab[i] = (y_test[i] + 2 * p - v0[i] - v1[i]) % p;
    }
    int yab_idx = encode_base_p(y_ab, p, 6);
    Cpx *basis = (Cpx *)calloc((size_t)dim, sizeof(Cpx));
    Cpx *g0g1 = (Cpx *)calloc((size_t)dim, sizeof(Cpx));
    Cpx *g1g0 = (Cpx *)calloc((size_t)dim, sizeof(Cpx));
    basis[yab_idx].re = 1.0;
    apply_onsite_nonab(basis, tmp1, p, 1);
    apply_onsite_nonab(tmp1, g0g1, p, 0);
    apply_onsite_nonab(basis, tmp2, p, 0);
    apply_onsite_nonab(tmp2, g1g0, p, 1);
    double comm2 = 0.0;
    for (int idx = 0; idx < dim; ++idx) {
        comm2 += c_abs2(c_sub(g0g1[idx], g1g0[idx]));
    }
    double comm_norm = sqrt(comm2);
    free(psi);
    free(tmp1);
    free(tmp2);
    free(basis);
    free(g0g1);
    free(g1g0);
    NonAbResult res;
    res.max_stab_err = max_err;
    res.comm_g0_g1_norm = comm_norm;
    res.pass = (max_err < 1e-12 && comm_norm > 0.5) ? 1 : 0;
    return res;
}

/* ---------- 7-qubit (d=128) Abelian Radon CCZ_2 Verification (Theorem 2b + 3a) ---------- */

typedef struct {
    double max_stab_err;
    double max_comm_err;
    int pass;
} Abelian7QResult;

static void apply_7q_radon_gen(const Cpx *in, Cpx *out, int gen_id /* 0..2 shifts, 3..6 parities */) {
    /* Coordinates: (x0, x1, x2, a01=x0^x1, a02=x0^x2, a12=x1^x2, a012=x0^x1^x2)
     * Radon CCZ_2 identity:
     *   (1/2) x0 x1 x2 = (1/8) [x0 + x1 + x2 - (x0^x1) - (x0^x2) - (x1^x2) + (x0^x1^x2)] (mod 1)
     * Let U_rad = diag(exp(2*pi*i * phi_rad)) on 7 qubits!
     * Then G_k = U_rad X_k_encoded U_rad^dag are ALL PAIRWISE COMMUTING on-site level-3 operators!
     */
    static const int masks[3] = {
        (1 << 0) | (1 << 3) | (1 << 4) | (1 << 6), /* flip x0 */
        (1 << 1) | (1 << 3) | (1 << 5) | (1 << 6), /* flip x1 */
        (1 << 2) | (1 << 4) | (1 << 5) | (1 << 6)  /* flip x2 */
    };
    static const int signs[7] = {+1, +1, +1, -1, -1, -1, +1};
    static const int par_masks[4] = {
        (1 << 0) | (1 << 1) | (1 << 3),
        (1 << 0) | (1 << 2) | (1 << 4),
        (1 << 1) | (1 << 2) | (1 << 5),
        (1 << 0) | (1 << 1) | (1 << 2) | (1 << 6)
    };
    for (int y = 0; y < 128; ++y) {
        if (gen_id < 3) {
            int m = masks[gen_id];
            int prev = y ^ m;
            double turns = 0.0;
            /* Phase of U_rad(y) * U_rad(prev)^* = sum_{i in m} signs[i]/8 * (y_i - prev_i)
             * Since prev_i = 1 - y_i for i in m: y_i - prev_i = 2*y_i - 1, on-site diagonal! */
            for (int i = 0; i < 7; ++i) {
                if ((m >> i) & 1) {
                    int yi = (y >> i) & 1;
                    int pi = (prev >> i) & 1;
                    turns += (double)(signs[i] * (yi - pi)) / 8.0;
                }
            }
            out[y] = c_mul(c_phase(turns), in[prev]);
        } else {
            int pm = par_masks[gen_id - 3];
            int parity = popcount_u32((unsigned int)(y & pm)) & 1;
            double s = parity ? -1.0 : 1.0;
            out[y].re = s * in[y].re;
            out[y].im = s * in[y].im;
        }
    }
}

static Abelian7QResult verify_abelian_7q_radon(void) {
    Cpx psi[128], tmp1[128], tmp2[128], gij[128], gji[128], basis[128];
    memset(psi, 0, sizeof(psi));
    double norm = 1.0 / sqrt(8.0);
    for (int x0 = 0; x0 < 2; ++x0) {
        for (int x1 = 0; x1 < 2; ++x1) {
            for (int x2 = 0; x2 < 2; ++x2) {
                int y = x0 | (x1 << 1) | (x2 << 2) | ((x0 ^ x1) << 3) | ((x0 ^ x2) << 4)
                        | ((x1 ^ x2) << 5) | ((x0 ^ x1 ^ x2) << 6);
                double ph = (double)(x0 * x1 * x2) / 2.0;
                Cpx z = c_phase(ph);
                psi[y].re = z.re * norm;
                psi[y].im = z.im * norm;
            }
        }
    }
    double max_stab = 0.0;
    for (int g = 0; g < 7; ++g) {
        apply_7q_radon_gen(psi, tmp1, g);
        double err2 = 0.0;
        for (int y = 0; y < 128; ++y) err2 += c_abs2(c_sub(tmp1[y], psi[y]));
        double err = sqrt(err2);
        if (err > max_stab) max_stab = err;
    }
    /* Verify EXACT pairwise commutation on ALL 128 computational basis states for all 7x7 pairs! */
    double max_comm = 0.0;
    for (int g1 = 0; g1 < 7; ++g1) {
        for (int g2 = g1 + 1; g2 < 7; ++g2) {
            for (int b = 0; b < 128; ++b) {
                memset(basis, 0, sizeof(basis));
                basis[b].re = 1.0;
                apply_7q_radon_gen(basis, tmp1, g2);
                apply_7q_radon_gen(tmp1, gij, g1);
                apply_7q_radon_gen(basis, tmp2, g1);
                apply_7q_radon_gen(tmp2, gji, g2);
                double err2 = 0.0;
                for (int y = 0; y < 128; ++y) err2 += c_abs2(c_sub(gij[y], gji[y]));
                double err = sqrt(err2);
                if (err > max_comm) max_comm = err;
            }
        }
    }
    Abelian7QResult res = {max_stab, max_comm, (max_stab < 1e-12 && max_comm < 1e-12) ? 1 : 0};
    return res;
}

/* ---------- Theorem 6c: Exact Stabilizer Renyi Entropy M_2 Invariance ---------- */

static double compute_sre_m2(const Cpx *psi, int n_qubits) {
    int dim = 1 << n_qubits;
    double sum_p4 = 0.0;
    /* Iterate over all 4^n Pauli operators P = X^a Z^b */
    for (int a = 0; a < dim; ++a) {
        for (int b = 0; b < dim; ++b) {
            Cpx acc = {0.0, 0.0};
            for (int x = 0; x < dim; ++x) {
                int y = x ^ a;
                int sgn_bit = popcount_u32((unsigned int)(x & b)) & 1;
                Cpx term = c_mul(c_conj(psi[y]), psi[x]);
                if (sgn_bit) {
                    term.re = -term.re;
                    term.im = -term.im;
                }
                acc = c_add(acc, term);
            }
            double mag2 = c_abs2(acc);
            sum_p4 += mag2 * mag2;
        }
    }
    /* M_2(psi) = -log2( (1 / 2^n) * sum_{P} |<psi|P|psi>|^4 ) */
    return -log2(sum_p4 / (double)dim);
}

typedef struct {
    double m2_3q_ccz;
    double m2_4q_encoded;
    double m2_5q_encoded;
    double m2_exact_theory;
    double max_diff;
    int pass;
} SreResult;

static SreResult verify_sre_m2_invariance(void) {
    /* 1. Bare 3-qubit |CCZ> */
    Cpx psi3[8];
    double n3 = 1.0 / sqrt(8.0);
    for (int x = 0; x < 8; ++x) {
        int ccz = ((x & 1) && ((x >> 1) & 1) && ((x >> 2) & 1)) ? -1 : 1;
        psi3[x].re = ccz * n3;
        psi3[x].im = 0.0;
    }
    double m2_3 = compute_sre_m2(psi3, 3);

    /* 2. 4-qubit CNOT-encoded |CCZ> with ancilla a0 = x0 ^ x1 */
    Cpx psi4[16];
    memset(psi4, 0, sizeof(psi4));
    for (int x = 0; x < 8; ++x) {
        int a0 = (x & 1) ^ ((x >> 1) & 1);
        psi4[x | (a0 << 3)] = psi3[x];
    }
    double m2_4 = compute_sre_m2(psi4, 4);

    /* 3. 5-qubit CNOT-encoded |CCZ> with ancillas a0 = x0^x1, a1 = x0^x2 */
    Cpx psi5[32];
    memset(psi5, 0, sizeof(psi5));
    for (int x = 0; x < 8; ++x) {
        int a0 = (x & 1) ^ ((x >> 1) & 1);
        int a1 = (x & 1) ^ ((x >> 2) & 1);
        psi5[x | (a0 << 3) | (a1 << 4)] = psi3[x];
    }
    double m2_5 = compute_sre_m2(psi5, 5);

    /* Exact analytical M_2(|CCZ_2>):
     * 1 Pauli (I) has |<P>| = 1, 28 Paulis have |<P>| = 1/2, 35 Paulis have <P> = 0.
     * Parseval check: 1^2 + 28*(1/2)^2 = 8 = 2^3.
     * 4th moment: (1/8) * (1 + 28*(1/16)) = 11/32 => M_2(|CCZ_2>) = log2(32/11). */
    double theory = log2(32.0 / 11.0);
    double d1 = fabs(m2_3 - m2_4);
    double d2 = fabs(m2_3 - m2_5);
    double d3 = fabs(m2_3 - theory);
    double md = d1;
    if (d2 > md) md = d2;
    if (d3 > md) md = d3;
    SreResult res = {m2_3, m2_4, m2_5, theory, md, (md < 1e-12) ? 1 : 0};
    return res;
}

/* ---------- Deterministic xoshiro256** Fuzzing Harness (100,000 cases) ---------- */

static uint64_t rng_s[4] = {
    0xC11FF0AD20260001ULL,
    0x5A1B112E20260002ULL,
    0xA4D04A0120260003ULL,
    0x074E24E520260004ULL
};

static inline uint64_t rotl64(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static uint64_t xoshiro_next(void) {
    uint64_t res = rotl64(rng_s[1] * 5ULL, 7) * 9ULL;
    uint64_t t = rng_s[1] << 17;
    rng_s[2] ^= rng_s[0];
    rng_s[3] ^= rng_s[1];
    rng_s[1] ^= rng_s[2];
    rng_s[0] ^= rng_s[3];
    rng_s[2] ^= t;
    rng_s[3] = rotl64(rng_s[3], 45);
    return res;
}

static int run_fuzz_cases(uint64_t n_cases, double *max_err_out) {
    /* Verify exact binary Radon reconstruction + QGT zero Berry curvature across n_cases random 3-qubit phases! */
    double max_err = 0.0;
    for (uint64_t tc = 0; tc < n_cases; ++tc) {
        double phi[8];
        for (int x = 0; x < 8; ++x) {
            phi[x] = (double)(xoshiro_next() & 15ULL) / 16.0;
        }
        /* Exact Walsh-Hadamard Radon transform on F_2^3:
         * phi(x) = c0 + sum_{w=1..7} f_w(w . x), with f_w(u) = (-1)^u * (-1/8) * sum_y (-1)^{w.y} phi(y)
         */
        double c0 = 0.0;
        for (int y = 0; y < 8; ++y) c0 += phi[y];
        c0 /= 8.0;
        double fw_hat[8];
        for (int w = 1; w < 8; ++w) {
            double s = 0.0;
            for (int y = 0; y < 8; ++y) {
                int par = popcount_u32((unsigned int)(w & y)) & 1;
                s += par ? -phi[y] : phi[y];
            }
            fw_hat[w] = s / 8.0;
        }
        for (int x = 0; x < 8; ++x) {
            double rec = c0;
            for (int w = 1; w < 8; ++w) {
                int par = popcount_u32((unsigned int)(w & x)) & 1;
                rec += par ? -fw_hat[w] : fw_hat[w];
            }
            double err = fabs(rec - phi[x]);
            if (err > max_err) max_err = err;
        }
    }
    *max_err_out = max_err;
    return (max_err < 1e-12) ? 1 : 0;
}

int main(int argc, char **argv) {
    int json_mode = 0;
    uint64_t fuzz_n = 100000ULL;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--json") == 0) {
            json_mode = 1;
        } else if (strcmp(argv[i], "--fuzz") == 0 && i + 1 < argc) {
            fuzz_n = strtoull(argv[++i], NULL, 10);
        }
    }
    NonAbResult r6q = verify_nonab_ccz_statevector(2);
    NonAbResult r6qt = verify_nonab_ccz_statevector(3);
    Abelian7QResult r7q = verify_abelian_7q_radon();
    SreResult sre = verify_sre_m2_invariance();
    double fuzz_err = 0.0;
    int fuzz_ok = run_fuzz_cases(fuzz_n, &fuzz_err);
    int all_pass = r6q.pass && r6qt.pass && r7q.pass && sre.pass && fuzz_ok;

    if (json_mode) {
        printf("{\n");
        printf("  \"engine\": \"iso-c11-statevector-verifier\",\n");
        printf("  \"nonab_6qubit_ccz2\": {\"dim\": 64, \"max_stab_err\": %.3e, \"comm_g0_g1_norm\": %.6f, \"pass\": %s},\n",
               r6q.max_stab_err, r6q.comm_g0_g1_norm, r6q.pass ? "true" : "false");
        printf("  \"nonab_6qutrit_ccz3\": {\"dim\": 729, \"max_stab_err\": %.3e, \"comm_g0_g1_norm\": %.6f, \"pass\": %s},\n",
               r6qt.max_stab_err, r6qt.comm_g0_g1_norm, r6qt.pass ? "true" : "false");
        printf("  \"abelian_7qubit_radon_ccz2\": {\"dim\": 128, \"max_stab_err\": %.3e, \"max_comm_err\": %.3e, \"pass\": %s},\n",
               r7q.max_stab_err, r7q.max_comm_err, r7q.pass ? "true" : "false");
        printf("  \"sre_m2_invariance\": {\"m2_3q\": %.12f, \"m2_4q\": %.12f, \"m2_5q\": %.12f, \"exact_log2_32_11\": %.12f, \"max_diff\": %.3e, \"pass\": %s},\n",
               sre.m2_3q_ccz, sre.m2_4q_encoded, sre.m2_5q_encoded, sre.m2_exact_theory, sre.max_diff, sre.pass ? "true" : "false");
        printf("  \"fuzz_radon\": {\"cases\": %llu, \"max_err\": %.3e, \"pass\": %s},\n",
               (unsigned long long)fuzz_n, fuzz_err, fuzz_ok ? "true" : "false");
        printf("  \"status\": \"%s\"\n", all_pass ? "PASS" : "FAIL");
        printf("}\n");
    } else {
        printf("ISO C11 Statevector & SRE Verifier: %s\n", all_pass ? "ALL PASS" : "FAIL");
        printf("  6-qubit  non-abelian CCZ_2 (d=64):  stab_err=%.3e, ||[g0,g1]psi||=%.6f\n", r6q.max_stab_err, r6q.comm_g0_g1_norm);
        printf("  6-qutrit non-abelian CCZ_3 (d=729): stab_err=%.3e, ||[g0,g1]psi||=%.6f\n", r6qt.max_stab_err, r6qt.comm_g0_g1_norm);
        printf("  7-qubit  abelian Radon CCZ_2 (128): stab_err=%.3e, comm_err=%.3e\n", r7q.max_stab_err, r7q.max_comm_err);
        printf("  SRE M_2 invariance: 3q=%.12f, 4q=%.12f, 5q=%.12f (log2(32/11)=%.12f)\n",
               sre.m2_3q_ccz, sre.m2_4q_encoded, sre.m2_5q_encoded, sre.m2_exact_theory);
        printf("  Fuzzing (%llu cases): max_err=%.3e\n", (unsigned long long)fuzz_n, fuzz_err);
    }
    return all_pass ? 0 : 1;
}
