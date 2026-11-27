module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge
public import CliffordRadon

/-!
# Zero-`sorry` Solution Discharging All 20 Palomar Targets (`Solution.lean`)
-/

@[expose] public section

namespace Solution

open Challenge CliffordRadon

theorem prove_t1a : T1aStmt := @p_mul_level_drop
theorem prove_t1b : T1bStmt := @orbit_sum_level_drop
theorem prove_t1c : T1cStmt := @hyperplane_radon_level_drop
theorem prove_t1d : T1dStmt := @cgk_lift_exists
theorem prove_t2a : T2aStmt := @radon_inversion_identity
theorem prove_t2b : T2bStmt := @conjecture_B5_eq119
theorem prove_t2c : T2cStmt := @conjecture_B5_eq118_abelian
theorem prove_t3a : T3aStmt := @qubit_ccz_wh_parity
theorem prove_t3b : T3bStmt := @nonabelian_ccz_6qudit
theorem prove_t3c : T3cStmt := @ccz_mod3_dft_collapse
theorem prove_t3d : T3dStmt := @ccz_mod3_obstruction
theorem prove_t3e : T3eStmt := @ccz_four_ancilla_upper
theorem prove_t3f : T3fStmt := @ccz_two_ancilla_impossible
theorem prove_t3g : T3gStmt := @ccz_mod3_obstruction_affine
theorem prove_t4  : T4Stmt  := @tqd_canonical_exact_level
theorem prove_t5a : T5aStmt := @exponent_p_collapse
theorem prove_t5b : T5bStmt := @onsite_phase_stripping
theorem prove_t5c : T5cStmt := @else_nayak_typeI_typeII_vanishing
theorem prove_t5d : T5dStmt := @else_nayak_k_eq_p_saturation
theorem prove_t6a : T6aStmt := @radon_qgt_exact_covariance
theorem prove_t6b : T6bStmt := @radon_qgt_psd
theorem prove_t6c : T6cStmt := @weyl_moment_lift_invariance

theorem prove_all_clifford_radon_theorems : AllCliffordRadonTheoremsStmt :=
  ⟨prove_t1a, prove_t1b, prove_t1c, prove_t1d,
   prove_t2a, prove_t2b, prove_t2c,
   prove_t3a, prove_t3b, prove_t3c, prove_t3d, prove_t3e, prove_t3f, prove_t3g,
   prove_t4,
   prove_t5a, prove_t5b, prove_t5c, prove_t5d,
   prove_t6a, prove_t6b, prove_t6c⟩

end Solution
