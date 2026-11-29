# Limitations & Real-vs-Metaphor Boundaries (`LIMITATIONS.md`)

This document makes every mathematical, formalization, computational, and empirical limitation of **Clifford–Radon Stabilizers** (`v1.1.0`) completely explicit (Build Standard v1.2.0 `B41` & Defensible Independent AI Research Playbook v1.3).

## 1. Mathematical & Open-Problem Boundaries

1. **Bulk 2D Topological Phase Conjecture V.4 Remains `[OPEN]`:**
   Our Lean 4 proofs give the phase decomposition and abstract stabilizer lift for the constructive converse of **Conjecture B.5 (Eqs. 118–119)** of Fechisin et al. (`arXiv:2610.00464v1`), prove the **exact abelian ancilla complexity $r_{\mathrm{ab}}(\mathrm{CCZ}_p) \in \{3, 4\}$** for every prime $p$, prove the **exact level $p + 1$** of the canonical Type-I TQD tetrahedron phase $\varphi_{\omega_I}$, and prove the **complete 1D Else–Nayak Type-I/II boundary-anomaly vanishing for $k \le p - 1$ and sharp carry saturation at $k = p$**. We explicitly do **NOT** claim to prove Conjecture V.4 (Conjecture I.2) for arbitrary alternative 2D lattice Hamiltonians in the same gapped topological phase as $\mathcal{D}^{\omega_I}(\mathbb{Z}_p^n)$ under arbitrary finite-depth local unitaries.
2. **Prime Qudit Dimension $d = p$:**
   All finite-field Radon inversion, DFT-3 collapse, and Else–Nayak boundary theorems assume prime local dimension $p$. Composite qudit dimensions $d = \prod p_i^{e_i}$ (where $\mathbb{Z}/d\mathbb{Z}$ has zero divisors and projective spaces decompose via the Chinese Remainder Theorem) are outside the scope of `v1.1.0`.
3. **Zero Affine Shifts vs. Arbitrary Affine Shifts:**
   Theorem 2b/2c (`conjecture_B5_eq119`, `conjecture_B5_eq118_abelian`) establishes universality with zero affine shifts ($d_b = 0$). Our lower bounds (`T3f`, `T3g`) explicitly rule out arbitrary affine shifts $N_b \cdot x + d_b$ as well.
4. **2-Gon Ring ($L = 2$) Cancellation Is `[EXACT-COMP]`:**
   The degenerate 2-site ring cancellation dropping level from $p$ to $p - 1$ is proved algebraically in `paper/main.tex` (Remark 5.4) and exhaustively checked in Rust, C++23, and Python (`p ∈ {2, 3, 5}`), not formalized inside Lean.

## 2. Formalization Bridges Outside the Lean 4 Kernel

See [`lean/STATEMENT_FIDELITY.md`](lean/STATEMENT_FIDELITY.md) for the exact theorem-by-theorem bridge table. Specifically:

- Fechisin et al. obtain the necessary form of a state (Eq. 117) from their Theorem IV.8. The construction here supplies the converse through the on-site phase decomposition of Eq. 119 and the abelian stabilizer lift of Eq. 118. Lean proves the monomial action over an abstract PhaseRing. Interpreting that action on complex Hilbert space uses the representation argument. [Original conjecture](https://arxiv.org/html/2610.00464v1#A2.E119)
- `QPhase` ($\mathbb{Q}/\mathbb{Z}$) captures diagonal Clifford phases modulo global phase;
- `T5c` proves algebraic phase-function/orbit-sum vanishing in Lean, while its identification with Else–Nayak $H^3(\mathbb{Z}_p^m, U(1))$ group cohomology is a paper proof cross-checked in C++23;
- `T6a` proves the exact $\mathbb{Q}[i]$ QGT–covariance formula after real differentiation, cross-checked against QGTL and native Eshkol LLVM AD;
- `T6c` proves the exact $p^m$ Weyl-moment scaling over any `MomentRing` (inhabited by faithful-character $\mathbb{Z}[\mathbb{Q}/\mathbb{Z}]$ witness `faithfulMomentRing`), while taking $\frac{1}{1-\alpha}\log_p(\cdot)$ over $\mathbb{R}$ is a 1-line paper step.

## 3. Real vs. Metaphor / No Overclaimed Hardware

- **Zero Quantum Hardware Claimed:** Moonlab WASM, QGTL, and `quantum_rng` execute **100% deterministic classical CPU software simulations**. No quantum processor, superconducting/trapped-ion hardware experiment, or physical quantum entropy source is claimed.
- **Zero Computational Speedup Claimed:** This work studies algebraic stabilizer structure and exact ancilla count complexity, not runtime benchmarking or quantum advantage.
- **No Peer Review or External Journal Publication Claimed:** This repository and preprint are independent open research archived with cryptographic hashes, timestamps, and reproducible CI; no peer-reviewed journal acceptance or fabricated DOI is claimed.
- **Independent Human Replication (`B44`):** Currently `partial` — clean-clone reproduction is verified across Linux, macOS, and Windows GitHub Actions runners and author hardware, while independent external third-party human replication is welcomed via [`REPLICATION.md`](REPLICATION.md).
