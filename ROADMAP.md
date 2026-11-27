# Roadmap (`ROADMAP.md`)

## Completed (`v1.0.0` → `v1.1.0`)
- **Zero-Mathlib Lean 4.35.0 Formalization (`v1.1.0`):** 23 Palomar Comparator targets (`T1a`–`T6c` + `T3e` universal 4-ancilla upper bound incl. newly discovered ternary $\mathbb{Z}/9\mathbb{Z}$ cubic identity for $p=3$ + `T3f` universal 2-ancilla impossibility + `T3g` affine-shift obstruction + master conjunction `ALL`), 6 strictly nontrivial non-vacuity witnesses (incl. faithful-character group-algebra `MomentRing`), 8 adversarial refutations, exhaustive `VerifyAllDecls.lean` (`Lean.collectAxioms` sweep across every project constant), and `lean/STATEMENT_FIDELITY.md`.
- **10-Engine Polyglot Suite + Formal & Statistical Verification (`v1.1.0`):** Rust (`#![forbid(unsafe_code)]`), Zig 0.17, ISO C11 (full statevectors + exact symbolic CBMC & `libFuzzer`), C++23, x86-64 NASM Assembly (with `.note.GNU-stack`), Python exact `Fraction` oracle (`1,000` derandomized Hypothesis cases + 8/8 mutation kill rate + Draft 2020-12 `repo.yaml` integrity tests), Moonlab WASM, QGTL, 20-seed pre-registered QRNG statistical study (`data/stats_study.json`), TLA+ exhaustive BFS verifier, and native Eshkol LLVM AD.
- **Publication & Dissemination (`v1.1.0`):** Zero-warning Tectonic AMS-LaTeX white paper (`paper/main.tex`), 4 vector PDF figures, 19/19 bijective live-verified citations, WCAG 2.2 AA Observatory & Blueprint, OpenSSL-verified RFC 3161 + 3-calendar OpenTimestamps proofs, SLSA provenance, and Software Heritage preservation.

## Open Scientific Directions (`v1.2+`)
1. **Bulk 2D Topological Phase Conjecture V.4 (`[OPEN]`):** Extend the 1D Else–Nayak boundary-anomaly vanishing theorem (Theorem 5c) to arbitrary 2D finite-depth local unitaries acting on $\mathcal{D}^{\omega_I}(\mathbb{Z}_p^n)$ lattice Hamiltonians.
2. **Exact Abelian Ancilla Complexity for Higher Arities $\ell \ge 4$ over Odd Primes $p$:** Determine whether cyclotomic $\mathrm{DFT}_m$ collapses generalize Theorem 3c–3f to $C^{\ell-1} Z_p$ when $\ell \mid (p - 1)$.
3. **Composite Qudit Dimensions $d = \prod p_i^{e_i}$:** Extend the finite-field Radon universality and ancilla-complexity classification to non-prime local dimensions.
