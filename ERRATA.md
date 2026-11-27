# Errata & Withdrawal Policy (`ERRATA.md`)

This document records every discovered error, correction, and refinement across public releases of **Clifford–Radon Stabilizers**, following the transparent correction standards of the Defensible Independent AI Research Playbook v1.3.

## Errata Ledger

| ID | Release Affected | Severity | Finding & Correction | Resolution Release |
| :--- | :--- | :--- | :--- | :--- |
| E-001 | `v1.0.0` | Medium (Gap / Unverified Witness) | Figure 1a, `docs/index.html`, and `engines/rust/src/main.rs` displayed `r_ab(CCZ_3) = 4`, whereas `paper/main.tex` Remark 3.2 only proved the 4-ancilla upper bound for primes $p \ge 5$ (since $3 \mid 24$), and Rust did not invoke a constructive 4-ancilla verifier for $p = 3$. **Resolution:** Discovered and machine-checked in Lean 4 (`T3e`: `ccz_four_ancilla_upper`), Rust (`verify_p3_4ancilla_cubic`), C11 CBMC/fuzzer, and Python (`verify_p3_4ancilla_cubic`) the exact ternary $\mathbb{Z}/9\mathbb{Z}$ cubic inclusion–exclusion witness $\frac{xyz}{3} \equiv \frac{1}{9}[-x^3 - y^3 - z^3 + (x+_3 y)^3 + (x+_3 z)^3 + (y+_3 z)^3 - (x+_3 y+_3 z)^3] \pmod 1$ using level-3 gates $\pm u^3/9 \in \mathcal{C}_3^{(3),1}$, alongside `T3f` (`ccz_two_ancilla_impossible`) proving $r_{\mathrm{ab}}(\mathrm{CCZ}_p) \ge 3$ universally. | `v1.1.0` |
| E-002 | `v1.0.0` | Medium (Harness / Statistical Rigor) | `engines/c11/fuzz_radon.c` CBMC entry used a fixed concrete loop instead of `__CPROVER_nondet_uchar()`; `engines/quantum/qrng_tqd_magic.c` checked a tautological XOR parity identity on 1 seed while `repo.yaml` marked `B28`–`B31` as `done` and `B24`/`B44` as `done`. **Resolution:** Rewrote `fuzz_radon.c` with exact `int64_t` symbolic CBMC (`__CPROVER_nondet_uchar()`) + `libFuzzer`; replaced `qrng_tqd_magic.c` syndrome check with full 128-state codeword readout + 10,000-trial 1-bit-flip negative control; executed a pre-registered 20-seed statistical study (`scripts/run_stats_study.py` → `data/stats_study.json`) with paired permutation tests, 10,000-resample bootstrap 95% CIs, Holm–Bonferroni correction, and a true-null calibration control (`H0_null` not rejected); updated `repo.yaml` to pass Draft 2020-12 JSON Schema with honest `B24: n/a` and `B44: partial`. | `v1.1.0` |
| E-003 | `v1.0.0` | Low (Non-Vacuity & Metadata) | `NonVacuity.lean` Pillars 1 & 2 instantiated `T1d`/`T2c` on the zero phase and used trivial character `chi := fun _ => 1` in `intMomentRing`; `CLAIMS.md` cited `0 / 1,900` instead of `0 / 2,000` Mega-Atlas count; `ruff` (77) and `mypy` (9) diagnostics were suppressed in CI. **Resolution:** Upgraded `NonVacuity.lean` to nontrivial level-3 `cczPhase` (`∉ level 2`) and faithful-character group-algebra `faithfulMomentRing` ($\mathbb{Z}[\mathbb{Q}/\mathbb{Z}]$ with `chi (1/2) ≠ chi 0`); added exhaustive `VerifyAllDecls.lean` sweeping every project constant via `Lean.collectAxioms`; fixed all `ruff` and `mypy` diagnostics to 0; updated Mega-Atlas count to `0 / 2,000`. | `v1.1.0` |

## Withdrawal & Retraction Policy

If a soundness defect is ever discovered in any Lean 4 theorem statement or major mathematical claim that invalidates a headline result and cannot be patched cleanly:
1. A prominent notice will be added at the top of `README.md`, `ERRATA.md`, and `CLAIMS.md` within 72 hours.
2. Affected release notes and `0thernes-research-archive` registry entries will be updated transparently without deleting git history.
3. Please report any suspected soundness defect to `0_0@0thernes.art` or via a GitHub Issue tagged `bug` or `error`.
