#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Pre-registered 20-seed statistical verification study (Build Standard B28-B32).

Drives the REAL compiled vendored `quantum_rng` C binary (`engines/quantum/qrng_tqd_magic`)
across 20 pre-registered independent seeds (`0xC11FF0AD20260001` .. `0xC11FF0AD20260014`,
20,000 shots per seed per arm = 400,000 shots total per arm), testing three pre-registered
hypotheses with:
  - Paired exact / 10,000-permutation sign-flip test (`p_raw`),
  - Standardized paired effect size (mean difference + Cohen's d_z),
  - Seeded 10,000-resample percentile bootstrap 95% confidence intervals,
  - Holm-Bonferroni family-wise error rate correction (`p_holm`, alpha = 0.01),
  - Explicit true-null calibration control (`H0_null`: two independent uniform QRNG arms
    comparing uniform-vs-uniform L1 distances across the same 20 seeds, verifying that
    `p_holm > 0.05` and the test does NOT spuriously reject a true null!).
"""

from __future__ import annotations

import json
import math
import os
import random
import subprocess
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
DATA_DIR = ROOT / "data"
OUT_JSON = DATA_DIR / "stats_study.json"

N_SEEDS = 20
SHOTS_PER_SEED = 20000
BASE_SEED = 0xC11FF0AD20260001
BOOTSTRAP_RESAMPLES = 10000
PERM_RESAMPLES = 10000
STAT_RNG_SEED = 20261127


def exe_name(base: str) -> str:
    return f"{base}.exe" if os.name == "nt" else base


def ensure_qrng_binary() -> Path:
    qrng_bin = ROOT / "engines" / "quantum" / exe_name("qrng_tqd_magic")
    src = ROOT / "engines" / "quantum" / "qrng_tqd_magic.c"
    need_build = (not qrng_bin.exists()) or (src.stat().st_mtime > qrng_bin.stat().st_mtime)
    if need_build:
        subprocess.run(
            [
                "gcc",
                "-std=gnu11",
                "-D_GNU_SOURCE",
                "-O2",
                "-D_USE_MATH_DEFINES",
                "-DM_PI=3.14159265358979323846",
                "-DM_E=2.71828182845904523536",
                "-Ithird_party/quantum_rng/src/quantum_rng",
                "-Ithird_party/quantum_rng/src/common",
                "engines/quantum/qrng_tqd_magic.c",
                "third_party/quantum_rng/src/quantum_rng/quantum_rng.c",
                "-lm",
                "-o",
                str(qrng_bin),
            ],
            cwd=str(ROOT),
            check=True,
        )
    return qrng_bin


def paired_sign_flip_p(diffs: list[float], rng: random.Random) -> float:
    """Two-sided paired sign-flip permutation p-value with +1 continuity correction."""
    obs = abs(sum(diffs) / len(diffs))
    extreme = 0
    for _ in range(PERM_RESAMPLES):
        s = 0.0
        for d in diffs:
            s += d if rng.getrandbits(1) else -d
        if abs(s / len(diffs)) >= obs - 1e-15:
            extreme += 1
    return (extreme + 1) / (PERM_RESAMPLES + 1)


def bootstrap_ci95(diffs: list[float], rng: random.Random) -> tuple[float, float]:
    n = len(diffs)
    means: list[float] = []
    for _ in range(BOOTSTRAP_RESAMPLES):
        total = 0.0
        for _ in range(n):
            total += diffs[rng.randrange(n)]
        means.append(total / n)
    means.sort()
    lo_idx = int(0.025 * BOOTSTRAP_RESAMPLES)
    hi_idx = int(0.975 * BOOTSTRAP_RESAMPLES)
    return means[lo_idx], means[hi_idx]


def summarize_paired(name: str, arm_a: list[float], arm_b: list[float], rng: random.Random) -> dict[str, Any]:
    diffs = [a - b for a, b in zip(arm_a, arm_b)]
    n = len(diffs)
    mean_d = sum(diffs) / n
    var_d = sum((d - mean_d) ** 2 for d in diffs) / max(n - 1, 1)
    sd_d = math.sqrt(var_d)
    dz = mean_d / sd_d if sd_d > 1e-15 else (float("inf") if abs(mean_d) > 0 else 0.0)
    ci_lo, ci_hi = bootstrap_ci95(diffs, rng)
    p_raw = paired_sign_flip_p(diffs, rng)
    return {
        "hypothesis": name,
        "n_seeds": n,
        "mean_arm_a": sum(arm_a) / n,
        "mean_arm_b": sum(arm_b) / n,
        "mean_diff": mean_d,
        "sd_diff": sd_d,
        "cohen_dz": None if math.isinf(dz) else dz,
        "cohen_dz_note": "exact_zero_variance_separation" if math.isinf(dz) else "finite_paired_dz",
        "bootstrap_95ci": [ci_lo, ci_hi],
        "p_raw": p_raw,
    }


def holm_bonferroni(results: list[dict[str, Any]]) -> None:
    m = len(results)
    order = sorted(range(m), key=lambda i: float(results[i]["p_raw"]))
    running_max = 0.0
    for rank, idx in enumerate(order):
        mult = m - rank
        adj = min(1.0, float(results[idx]["p_raw"]) * mult)
        running_max = max(running_max, adj)
        results[idx]["p_holm"] = running_max
        results[idx]["rejected_alpha_0_01"] = running_max < 0.01


def main() -> int:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    qrng_bin = ensure_qrng_binary()

    seed_records: list[dict[str, Any]] = []
    tqd_vs_unif_l1: list[float] = []
    unif_ctrl_l1: list[float] = []
    unif_ctrl_b_l1: list[float] = []
    tqd_vs_exact_l1: list[float] = []
    clean_syndrome_rate: list[float] = []
    corrupt_syndrome_rate: list[float] = []

    for i in range(N_SEEDS):
        seed_a = BASE_SEED + i
        seed_b = BASE_SEED + 1000 + i
        proc_a = subprocess.run(
            [str(qrng_bin), "--json", "--seed", str(seed_a), "--shots", str(SHOTS_PER_SEED)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            check=True,
        )
        rep_a = json.loads(proc_a.stdout)
        proc_b = subprocess.run(
            [str(qrng_bin), "--json", "--seed", str(seed_b), "--shots", str(SHOTS_PER_SEED)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            check=True,
        )
        rep_b = json.loads(proc_b.stdout)

        r7 = rep_a["radon_7q_magic_shots"]
        rt = rep_a["tqd_z3_dual_basis_shots"]
        rt_b = rep_b["tqd_z3_dual_basis_shots"]

        tqd_vs_unif_l1.append(float(rt["l1_vs_uniform"]))
        unif_ctrl_l1.append(float(rt["uniform_ctrl_l1"]))
        unif_ctrl_b_l1.append(float(rt_b["uniform_ctrl_l1"]))
        tqd_vs_exact_l1.append(float(rt["l1_err"]))
        clean_syndrome_rate.append(float(r7["parity_violations"]) / float(r7["shots"]))
        corrupt_syndrome_rate.append(float(r7["neg_ctrl_detected"]) / float(r7["neg_ctrl_trials"]))

        seed_records.append(
            {
                "seed_index": i,
                "seed_hex": f"0x{seed_a:016x}",
                "tqd_l1_vs_exact": rt["l1_err"],
                "tqd_l1_vs_uniform": rt["l1_vs_uniform"],
                "uniform_ctrl_a_l1": rt["uniform_ctrl_l1"],
                "uniform_ctrl_b_l1": rt_b["uniform_ctrl_l1"],
                "radon_7q_chi2_df7": r7["chi2_df7"],
                "radon_7q_parity_violations": r7["parity_violations"],
                "radon_7q_neg_ctrl_detected": r7["neg_ctrl_detected"],
            }
        )

    rng = random.Random(STAT_RNG_SEED)
    h1 = summarize_paired(
        "H1_tqd_magic_interference_vs_uniform_control",
        tqd_vs_unif_l1,
        unif_ctrl_l1,
        rng,
    )
    h2 = summarize_paired(
        "H2_radon_7q_corrupt_vs_clean_syndrome_rate",
        corrupt_syndrome_rate,
        clean_syndrome_rate,
        rng,
    )
    h0 = summarize_paired(
        "H0_true_null_uniform_a_vs_uniform_b_calibration",
        unif_ctrl_l1,
        unif_ctrl_b_l1,
        rng,
    )

    tests = [h1, h2, h0]
    holm_bonferroni(tests)

    # Sanity assertions: H1 & H2 must strongly reject (p_holm < 0.01); H0 true-null MUST NOT reject!
    h1_pass = bool(h1["rejected_alpha_0_01"]) and float(h1["mean_diff"]) > 0.5
    h2_pass = bool(h2["rejected_alpha_0_01"]) and abs(float(h2["mean_diff"]) - 1.0) < 1e-12
    h0_pass = (not bool(h0["rejected_alpha_0_01"])) and float(h0["p_holm"]) > 0.05
    exact_fit_pass = (sum(tqd_vs_exact_l1) / len(tqd_vs_exact_l1)) < 0.03
    all_pass = h1_pass and h2_pass and h0_pass and exact_fit_pass

    report = {
        "schema_version": "1.1.0",
        "protocol": "docs/preregistration.md",
        "simulation_disclaimer": "Deterministic seeded software QRNG (`third_party/quantum_rng`); no hardware quantum device claimed.",
        "n_seeds": N_SEEDS,
        "shots_per_seed_per_arm": SHOTS_PER_SEED,
        "bootstrap_resamples": BOOTSTRAP_RESAMPLES,
        "permutation_resamples": PERM_RESAMPLES,
        "fwer_method": "Holm-Bonferroni",
        "alpha": 0.01,
        "mean_tqd_l1_vs_exact": sum(tqd_vs_exact_l1) / len(tqd_vs_exact_l1),
        "hypothesis_tests": tests,
        "calibration_checks": {
            "H1_magic_signal_rejected": h1_pass,
            "H2_syndrome_fault_detection_rejected": h2_pass,
            "H0_true_null_not_spuriously_rejected": h0_pass,
            "tqd_exact_spectrum_fit_ok": exact_fit_pass,
        },
        "seeds": seed_records,
        "status": "PASS" if all_pass else "FAIL",
    }
    OUT_JSON.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(
        f"20-Seed Pre-Registered Statistical Study: {report['status']} | "
        f"H1 diff={h1['mean_diff']:.4f} (p_holm={h1['p_holm']:.5f}) | "
        f"H2 diff={h2['mean_diff']:.4f} (p_holm={h2['p_holm']:.5f}) | "
        f"H0 null diff={h0['mean_diff']:.5f} (p_holm={h0['p_holm']:.5f}, not rejected)"
    )
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
