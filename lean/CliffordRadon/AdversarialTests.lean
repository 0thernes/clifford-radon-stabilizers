module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import CliffordRadon.NonVacuity

/-!
# Adversarial Boundary Refutations (`CliffordRadon/AdversarialTests.lean`)

Eight concrete machine-checked negative boundary refutations proving that every sharp
threshold in Theorems 1–6 is genuinely tight (zero slack, zero vacuity):
1. `refute_tqd_p2_in_level2`: Canonical qubit TQD ground state `φ_{ω_I} ∉ 𝒞_d^{(2), 3}`.
2. `refute_tqd_p3_in_level3`: Canonical qutrit TQD ground state `φ_{ω_I} ∉ 𝒞_d^{(3), 3}`.
3. `refute_ccz2_3ancilla`: Qubit `CCZ_2` admits NO 3-ancilla level-3 Eq. (119) decomposition.
4. `refute_ccz3_3ancilla`: Qutrit `CCZ_3` admits NO 3-ancilla level-3 Eq. (119) decomposition.
5. `refute_ccz5_3ancilla`: Ququint `CCZ_5` (`5 ≡ 2 (mod 3)`) admits NO 3-ancilla level-3 Eq. (119) decomposition.
6. `refute_qubit_ccz_trivial_direction`: In ANY Eq. (119) decomposition of `CCZ_2`, NO nonzero
   direction `u ∈ 𝔽_2^3 \ {0}` can carry a trivial gate `f_u(1) ≡ f_u(0) (mod 1)`.
7. `refute_carry_p2_open_constant`: At `k = p = 2, L = 2`, the open-segment carry symmetry
   orbit sum fails to be constant (`orbitSum (0, 1) ≡ 1/2 ≢ 0 ≡ orbitSum (0, 0) (mod 1)`).
8. `refute_nonabelian_ccz_commutes_p2`: Over `faithfulPhaseRing`, the universal 6-qubit
   level-2 stabilizer generators for `CCZ_2` genuinely fail to pairwise commute.
-/

@[expose] public section

namespace CliffordRadon

/-- **Adversarial Refutation 1**: Canonical `p = 2` TQD wavefunction is strictly above level 2. -/
theorem refute_tqd_p2_in_level2 :
    ¬ InDiagClifford 2 3 isPrime_two.pos 2 (tqdTypeIPhase isPrime_two.pos) :=
  (Solution.prove_t4 isPrime_two).2

/-- **Adversarial Refutation 2**: Canonical `p = 3` TQD wavefunction is strictly above level 3. -/
theorem refute_tqd_p3_in_level3 :
    ¬ InDiagClifford 3 3 isPrime_three.pos 3 (tqdTypeIPhase isPrime_three.pos) :=
  (Solution.prove_t4 isPrime_three).2

/-- **Adversarial Refutation 3**: `CCZ_2` (`p = 2`) has NO 3-ancilla level-3 Eq. (119) decomposition. -/
theorem refute_ccz2_3ancilla :
    ¬ ∃ (c0 : QPhase) (N : Fin 3 → Vec 2 3) (f_std f_anc : Fin 3 → Vec 2 1 → QPhase),
      (∀ i : Fin 3, InDiagClifford 2 1 isPrime_two.pos 3 (f_std i)) ∧
      (∀ b : Fin 3, InDiagClifford 2 1 isPrime_two.pos 3 (f_anc b)) ∧
      ∀ x : Vec 2 3,
        QPhase.EqMod1 (cczPhase isPrime_two.pos x)
          (c0 + QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
                QPhase.sumList (List.finRange 3) (fun b => f_anc b (fun _ => vecDot isPrime_two.pos (N b) x))) := by
  rintro ⟨c0, N, f_std, f_anc, h1, h2, h3⟩
  exact Solution.prove_t3d isPrime_two (Or.inr rfl) c0 N f_std f_anc h1 h2 h3

/-- **Adversarial Refutation 4**: `CCZ_3` (`p = 3`) has NO 3-ancilla level-3 Eq. (119) decomposition. -/
theorem refute_ccz3_3ancilla :
    ¬ ∃ (c0 : QPhase) (N : Fin 3 → Vec 3 3) (f_std f_anc : Fin 3 → Vec 3 1 → QPhase),
      (∀ i : Fin 3, InDiagClifford 3 1 isPrime_three.pos 3 (f_std i)) ∧
      (∀ b : Fin 3, InDiagClifford 3 1 isPrime_three.pos 3 (f_anc b)) ∧
      ∀ x : Vec 3 3,
        QPhase.EqMod1 (cczPhase isPrime_three.pos x)
          (c0 + QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
                QPhase.sumList (List.finRange 3) (fun b => f_anc b (fun _ => vecDot isPrime_three.pos (N b) x))) := by
  rintro ⟨c0, N, f_std, f_anc, h1, h2, h3⟩
  exact Solution.prove_t3d isPrime_three (Or.inl rfl) c0 N f_std f_anc h1 h2 h3

/-- **Adversarial Refutation 5**: `CCZ_5` (`p = 5 ≡ 2 (mod 3)`) has NO 3-ancilla level-3 Eq. (119) decomposition. -/
theorem refute_ccz5_3ancilla :
    ¬ ∃ (c0 : QPhase) (N : Fin 3 → Vec 5 3) (f_std f_anc : Fin 3 → Vec 5 1 → QPhase),
      (∀ i : Fin 3, InDiagClifford 5 1 isPrime_five.pos 3 (f_std i)) ∧
      (∀ b : Fin 3, InDiagClifford 5 1 isPrime_five.pos 3 (f_anc b)) ∧
      ∀ x : Vec 5 3,
        QPhase.EqMod1 (cczPhase isPrime_five.pos x)
          (c0 + QPhase.sumList (List.finRange 3) (fun i => f_std i (fun _ => x i)) +
                QPhase.sumList (List.finRange 3) (fun b => f_anc b (fun _ => vecDot isPrime_five.pos (N b) x))) := by
  rintro ⟨c0, N, f_std, f_anc, h1, h2, h3⟩
  exact Solution.prove_t3d isPrime_five (Or.inr rfl) c0 N f_std f_anc h1 h2 h3

/-- **Adversarial Refutation 6**: In ANY Eq. (119) decomposition of `CCZ_2` (`ℓ = 3`),
NO nonzero direction `u ∈ projDirs 2 3` can be dropped (`f u 1 ≡ f u 0`). -/
theorem refute_qubit_ccz_trivial_direction
    (c0 : QPhase) (f : Vec 2 3 → Vec 2 1 → QPhase)
    (hf : ∀ w ∈ projDirs 2 3, InDiagClifford 2 1 (by omega) 3 (f w))
    (hdecomp : ∀ x : Vec 2 3,
      QPhase.EqMod1 (cczQubitPhase 3 x)
        (c0 + QPhase.sumList (projDirs 2 3) (fun w => f w (fun _ => vecDot (by omega) w x)))) :
    ¬ ∃ u ∈ projDirs 2 3, QPhase.EqMod1 (f u (fun _ => ⟨1, by omega⟩)) (f u (fun _ => ⟨0, by omega⟩)) := by
  rintro ⟨u, hu, htriv⟩
  exact (Solution.prove_t3a 3 (by omega) c0 f hf hdecomp u hu).2 htriv

/-- **Adversarial Refutation 7**: At the critical threshold `k = p = 2, L = 2`, the open-segment
carry symmetry orbit sum fails to be constant (violating `k ≤ p - 1` exponent-`p` collapse). -/
theorem refute_carry_p2_open_constant :
    let allOnes : Vec 2 2 := fun _ => ⟨1, by omega⟩
    ¬ (∀ x y : Vec 2 2,
        QPhase.EqMod1 (orbitSum isPrime_two.pos allOnes (carrySegmentPhase isPrime_two.pos) x)
                      (orbitSum isPrime_two.pos allOnes (carrySegmentPhase isPrime_two.pos) y)) := by
  intro allOnes hconst
  have h5d := (Solution.prove_t5d isPrime_two (by omega : (2 : Nat) ≥ 2)).2.2.2.1
  let x01 : Vec 2 2 := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let x00 : Vec 2 2 := fun _ => ⟨0, by omega⟩
  have h1 := h5d x01
  have h2 := h5d x00
  have heq : QPhase.EqMod1 (QPhase.mkFrac ((1 : Int) - 0) 2 isPrime_two.pos)
                           (QPhase.mkFrac ((0 : Int) - 0) 2 isPrime_two.pos) :=
    QPhase.eqMod1_trans (QPhase.eqMod1_symm h1) (QPhase.eqMod1_trans (hconst x01 x00) h2)
  obtain ⟨z, hz⟩ := heq
  change (1 - 0) * (2 : Int) - (0 - 0) * (2 : Int) = z * ((2 : Int) * (2 : Int)) at hz
  omega

/-- **Adversarial Refutation 8**: Over `faithfulPhaseRing`, the 6-qubit level-2 stabilizer
generators for `CCZ_2` genuinely fail to pairwise commute (strictly non-abelian). -/
theorem refute_nonabelian_ccz_commutes_p2 :
    ∃ (gens : List (OnSiteStabOp 2 6 2 isPrime_two.pos)),
      gens.length = 6 ∧
      ¬ (∀ g1 ∈ gens, ∀ g2 ∈ gens, ∀ (ψ : Vec 2 6 → FaithfulPhase) (y : Vec 2 6),
          g1.act faithfulPhaseRing (g2.act faithfulPhaseRing ψ) y =
          g2.act faithfulPhaseRing (g1.act faithfulPhaseRing ψ) y) := by
  obtain ⟨gens, hlen, hring⟩ := Solution.prove_t3b isPrime_two
  obtain ⟨_, _, g1, hg1, g2, hg2, ψt, yt, hnc⟩ := hring FaithfulPhase faithfulPhaseRing
  exact ⟨gens, hlen, fun hcomm => hnc faithfulPhaseRing_one_ne_zero (hcomm g1 hg1 g2 hg2 ψt yt)⟩

end CliffordRadon
