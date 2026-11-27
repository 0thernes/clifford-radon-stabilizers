module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import PalomarSolution
import CliffordRadon.NonVacuity
import CliffordRadon.AdversarialTests

/-!
# Strict Kernel Axiom Audit (`VerifyAxioms.lean`)

Prints exact transitive axiom footprints for all 23 Palomar headline targets
(`T1a`–`T6c`, including `T3e` universal 4-ancilla upper bound, `T3f` universal
2-ancilla impossibility, `T3g` affine-shift mod-3 obstruction, plus `ALL`),
all 6 non-vacuity witnesses (including faithful-character `MomentRing`), and
all 8 adversarial boundary refutations (37 named declarations total). Every
single declaration must depend ONLY on a subset of `{propext, Classical.choice, Quot.sound}`
(zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).
-/

#print axioms CliffordRadon.Palomar.prove_t1a
#print axioms CliffordRadon.Palomar.prove_t1b
#print axioms CliffordRadon.Palomar.prove_t1c
#print axioms CliffordRadon.Palomar.prove_t1d
#print axioms CliffordRadon.Palomar.prove_t2a
#print axioms CliffordRadon.Palomar.prove_t2b
#print axioms CliffordRadon.Palomar.prove_t2c
#print axioms CliffordRadon.Palomar.prove_t3a
#print axioms CliffordRadon.Palomar.prove_t3b
#print axioms CliffordRadon.Palomar.prove_t3c
#print axioms CliffordRadon.Palomar.prove_t3d
#print axioms CliffordRadon.Palomar.prove_t3e
#print axioms CliffordRadon.Palomar.prove_t3f
#print axioms CliffordRadon.Palomar.prove_t3g
#print axioms CliffordRadon.Palomar.prove_t4
#print axioms CliffordRadon.Palomar.prove_t5a
#print axioms CliffordRadon.Palomar.prove_t5b
#print axioms CliffordRadon.Palomar.prove_t5c
#print axioms CliffordRadon.Palomar.prove_t5d
#print axioms CliffordRadon.Palomar.prove_t6a
#print axioms CliffordRadon.Palomar.prove_t6b
#print axioms CliffordRadon.Palomar.prove_t6c
#print axioms CliffordRadon.Palomar.prove_all_clifford_radon_theorems

#print axioms CliffordRadon.faithfulMomentRing_chi_nontriv
#print axioms CliffordRadon.nonvacuity_pillar1_orbit_and_cgk
#print axioms CliffordRadon.nonvacuity_pillar2_conjecture_B5
#print axioms CliffordRadon.nonvacuity_pillar3_ancilla_transition
#print axioms CliffordRadon.nonvacuity_pillar4_5_tqd_and_spt
#print axioms CliffordRadon.nonvacuity_pillar6_qgt_and_sre

#print axioms CliffordRadon.refute_tqd_p2_in_level2
#print axioms CliffordRadon.refute_tqd_p3_in_level3
#print axioms CliffordRadon.refute_ccz2_3ancilla
#print axioms CliffordRadon.refute_ccz3_3ancilla
#print axioms CliffordRadon.refute_ccz5_3ancilla
#print axioms CliffordRadon.refute_qubit_ccz_trivial_direction
#print axioms CliffordRadon.refute_carry_p2_open_constant
#print axioms CliffordRadon.refute_nonabelian_ccz_commutes_p2
