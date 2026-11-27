module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import CliffordRadon.Basic
public import CliffordRadon.OrbitDrop
public import CliffordRadon.NewtonLift
public import CliffordRadon.RadonUniversality
public import CliffordRadon.AncillaSeparation
public import CliffordRadon.TQDObstruction
public import CliffordRadon.QuantumGeometry

/-!
# Clifford-Hierarchy Radon Stabilizer Formalism (`CliffordRadon.lean`)

Root module re-exporting the complete zero-Mathlib Lean 4.35.0 formalization of:
- **Theorem 1** (`CliffordRadon.OrbitDrop` & `CliffordRadon.NewtonLift`):
  Exact $p$-adic orbit-sum level drop, hyperplane Radon level drop, and first-principles
  CGK lifting theorem.
- **Theorem 2** (`CliffordRadon.RadonUniversality`):
  Complete universal resolution of Conjecture B.5 (Eqs. 118–119) of `arXiv:2610.00464v1`
  for all primes $p$, all $\ell \ge 1$, and all diagonal Clifford levels $k \ge 1$.
- **Theorem 3** (`CliffordRadon.AncillaSeparation`):
  Exact ancilla complexity $r_{\mathrm{ab}}(C^{\ell-1} Z) = 2^\ell - 1 - \ell$, universal
  6-qudit non-abelian level-2 stabilizer for $CCZ_p$, and the modulo-3 arithmetic phase
  transition ($r_{\mathrm{ab}}(CCZ_p) = 3$ for $p \equiv 1 \pmod 3$ vs. $r_{\mathrm{ab}}(CCZ_p) \ge 4 > 3 = r_{\mathrm{nonab}}(CCZ_p)$
  for $p = 3$ and $p \equiv 2 \pmod 3$).
- **Theorem 4 & 5** (`CliffordRadon.TQDObstruction`):
  Exact Clifford level $p + 1$ of the canonical Type-I TQD ground state, universal exponent-$p$
  collapse, on-site phase stripping, complete Else–Nayak Type-I/II boundary-anomaly obstruction
  for $1 \le k \le p - 1$, and exact saturation at $k = p$ via the 1D carry symmetry.
- **Theorem 6** (`CliffordRadon.QuantumGeometry`):
  Exact Fubini–Study Quantum Geometric Tensor covariance law, vanishing Berry curvature,
  positive semidefiniteness, and exact Stabilizer Rényi Entropy invariance under Radon lifts.
-/
