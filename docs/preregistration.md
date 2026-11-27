# Pre-Registration Protocol (`docs/preregistration.md`)

This document records the pre-registered experimental and computational verification protocol for **Clifford–Radon Stabilizers** (`v1.1.0`; see [`DEVIATIONS.md`](../DEVIATIONS.md) for the exact log of `v1.0.0` → `v1.1.0` upgrades).

## 1. Deterministic Algebraic Hypotheses (Zero Randomness)
- **Conjecture B.5 (Eqs. 118–119):** Exact Radon reconstruction and single-qudit level preservation across `(p, ℓ) ∈ {(2,2), (2,3), (2,4), (3,2), (3,3), (5,2)}` plus 1,000 derandomized Hypothesis property cases per regime (`test_oracle.py`) and 1,000 deterministic SplitMix64 cases (`engines/rust/`).
- **Exact Modulo-3 Ancilla Complexity (`CCZ_p`):** Exact `r_ab(CCZ_p) = 3` for `p ∈ {7, 13, 19, 31, 37, 43}`, exact `r_ab(CCZ_p) = 4` for `p ∈ {2, 3, 5, 11, 17, 23, 29, 41}` (with explicit `p=2` Walsh–Radon, `p=3` ternary $\mathbb{Z}/9\mathbb{Z}$ cubic inclusion–exclusion, and `p ≥ 5` symmetric polarization witnesses), and universal `r_nonab(CCZ_p) = 3`.
- **Canonical Type-I TQD & 1D Carry SPT:** Exact `level(φ_{ω_I}) = p + 1` vs `level(φ_{ω_III}) = 3`, open segment & simple cycle `L ≥ 3` level `p`, degenerate 2-gon ring `L = 2` level `p - 1`.

## 2. Multi-Seed Monte Carlo / QRNG Statistical Study (`scripts/run_stats_study.py`)
- **Generator:** Deterministic seeded software `quantum_rng` C library (`third_party/quantum_rng`, commit `1a77e77f803c63883349b658361c06401cd8ceb7`). No hardware entropy device is claimed.
- **Seeds & Sample Size:** `N = 20` independent pre-registered seed pairs (`seed_a = 0xC11FF0AD20260001 + i`, `seed_b = 0xC11FF0AD20260001 + 1000 + i`, `i = 0..19`), `20,000` shots per seed per arm (`400,000` total shots per arm).
- **Three Pre-Registered Hypotheses (FWER $\alpha = 0.01$, Holm–Bonferroni correction):**
  1. **`H1` (Magic Interference Signal vs. Uniform Control):** Dual-basis $\mathbb{Z}_3$ Type-I TQD empirical $L_1$ distance from the uniform distribution (`1/27`) strictly exceeds the uniform control arm's empirical $L_1$ distance from uniform (`p_holm < 0.01`, positive paired mean difference and 10,000-resample bootstrap 95% CI excluding 0), while empirical distance to the exact analytical TQD Born spectrum remains `< 0.03`.
  2. **`H2` (7-Qubit Radon Parity-Syndrome Conservation vs. 1-Bit-Flip Fault Arm):** 1-bit-flip corrupted 7-qubit Radon codewords trigger nonzero parity syndrome at rate `1.0` vs. clean codewords at rate `0.0` (`p_holm < 0.01`, exact paired difference `+1.0`).
  3. **`H0_null` (True-Null Calibration Control):** Two independent uniform QRNG arms (`seed_a` vs. `seed_b`) compared on identical $L_1$-from-uniform statistics MUST NOT be spuriously rejected (`p_holm > 0.05`).
- **Statistical Estimators:** Two-sided 10,000-resample paired sign-flip permutation test (`p_raw`), paired mean difference + Cohen's $d_z$, seeded 10,000-resample percentile bootstrap 95% CI (`STAT_RNG_SEED = 20261127`), and Holm–Bonferroni adjusted `p_holm`.
- **Frozen Output Artifact:** `data/stats_study.json` (SHA-256 anchored in `data/MANIFEST.sha256` and `MANIFEST.sha256`).
